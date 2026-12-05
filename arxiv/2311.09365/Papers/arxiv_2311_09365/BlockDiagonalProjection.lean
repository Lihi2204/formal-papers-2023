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

public import Papers.arxiv_2311_09365.CoreProjection
public import Papers.arxiv_2311_09365.QrActiveReduction
public import Papers.arxiv_2311_09365.SpectralProjection

import Mathlib.Algebra.Order.Star.Real

/-!
# Case C: Block-Diagonal Projection (`G = 0`)

This module formalizes Section 3, Case C (including Footnote 1, `\eqref{eqinner}`, Case C.1,
Case C.2, and the connected core-`LDLT` Case C reduction) of Daniel Porumbel, *Semidefinite
Programming by Projective Cutting Planes* (`arXiv:2311.09365v1`), inside
`namespace Papers.arxiv_2311_09365`.

## Main declarations

* `Papers.arxiv_2311_09365.inColumnImage_mul_of_projBlockD_zero` and
  `Papers.arxiv_2311_09365.projBlockG_eq_zero_of_ker_mul_le`: Footnote 1 characterization of
  `G = 0` via `InColumnImage X (X * D)`.
* `Papers.arxiv_2311_09365.posSemidef_fromBlocks_zero_zero_iff` and
  `Papers.arxiv_2311_09365.sdpRaySet_projBlockD_zero`: block-diagonal semidefiniteness
  `\eqref{eqinner}`.
* `Papers.arxiv_2311_09365.caseC1_unbounded_of_projBlockD_zero`,
  `Papers.arxiv_2311_09365.caseC1_maxSdpStep_and_firstHit_of_projBlockD_zero`, and
  `Papers.arxiv_2311_09365.caseC2_maxSdpStep_zero_and_firstHit_of_projBlockD_zero`: Cases C.1
  (`E ⪰ 0`) and C.2 (`E ⋡ 0`), including lifted first-hit certificates.
* `Papers.arxiv_2311_09365.ldltCaseC1_unbounded`,
  `Papers.arxiv_2311_09365.ldltCaseC1_maxSdpStep_and_firstHit`, and
  `Papers.arxiv_2311_09365.ldltCaseC2_maxSdpStep_zero_and_firstHit`: end-to-end Case C
  theorems for a semidefinite `LDLT` factorization `X.IsSemidefLDLT L p`.

## Source correspondence

* Section 3, Case C, Footnote 1: `mul_eq_of_projBlockD_zero`,
  `ker_le_ker_mul_of_projBlockD_zero`, `inColumnImage_mul_of_projBlockD_zero`,
  `projBlockG_eq_zero_of_ker_mul_le`.
* Section 3, Case C, `\eqref{eqinner}`: `posSemidef_fromBlocks_zero_zero_iff`,
  `posSemidef_projBlockX_add_smul_projBlockD_zero_iff`, `sdpRaySet_projBlockD_zero`.
* Section 3, Case C.1 & Case C.2: `caseC1_unbounded_of_projBlockD_zero`,
  `caseC1_maxSdpStep_and_firstHit_of_projBlockD_zero`,
  `caseC2_maxSdpStep_zero_and_firstHit_of_projBlockD_zero`, and the `ldltCaseC*` theorems.

## Formalization Notes

None in Section 3, Case C.
-/

@[expose] public section

namespace Papers.arxiv_2311_09365

open Matrix

/-! ### 1. Footnote 1: `InColumnImage X (X * D)` and `G = 0` -/

section FootnoteOne

variable {n c m : Type*} [Fintype n] [Fintype c] [Fintype m] [DecidableEq c]

/-- When `X = [K  N] projBlockX [K  N]ᵀ`, `D = [K  N] projBlockD F 0 E [K  N]ᵀ`, and
`Kᵀ * N = 0`, the product `X * D` simplifies to `K * (Kᵀ * K * F) * Kᵀ`. -/
theorem mul_eq_of_projBlockD_zero {K : Matrix n c ℝ} {N : Matrix n m ℝ}
    {F : Matrix c c ℝ} {E : Matrix m m ℝ} {X D : Matrix n n ℝ}
    (horth : Kᵀ * N = 0)
    (hX : X = colConcat K N * projBlockX c m * (colConcat K N)ᵀ)
    (hD : D = colConcat K N * projBlockD F 0 E * (colConcat K N)ᵀ) :
    X * D = K * (Kᵀ * K * F) * Kᵀ := by
  have hX' : X = K * Kᵀ := hX.trans (colConcat_mul_projBlockX_mul_transpose K N)
  have hD' : D = K * F * Kᵀ + N * E * Nᵀ := by
    rw [hD, colConcat_mul_projBlockD_mul_transpose]
    simp
  rw [hX', hD', Matrix.mul_add, Matrix.mul_assoc K Kᵀ (K * F * Kᵀ),
    ← Matrix.mul_assoc Kᵀ (K * F) Kᵀ, ← Matrix.mul_assoc Kᵀ K F,
    Matrix.mul_assoc K Kᵀ (N * E * Nᵀ), ← Matrix.mul_assoc Kᵀ (N * E) Nᵀ,
    ← Matrix.mul_assoc Kᵀ N E, horth, Matrix.zero_mul, Matrix.zero_mul,
    Matrix.mul_zero, add_zero]
  simp only [Matrix.mul_assoc]

/-- Footnote 1 kernel implication: when `G = 0` and `Kᵀ * N = 0`, `X *ᵥ d = 0` implies
`Kᵀ *ᵥ d = 0` and hence `(X * D) *ᵥ d = 0`. -/
theorem ker_le_ker_mul_of_projBlockD_zero {K : Matrix n c ℝ} {N : Matrix n m ℝ}
    {F : Matrix c c ℝ} {E : Matrix m m ℝ} {X D : Matrix n n ℝ}
    (horth : Kᵀ * N = 0)
    (hX : X = colConcat K N * projBlockX c m * (colConcat K N)ᵀ)
    (hD : D = colConcat K N * projBlockD F 0 E * (colConcat K N)ᵀ) :
    ∀ d : n → ℝ, X *ᵥ d = 0 → (X * D) *ᵥ d = 0 := by
  intro d hd
  have hX' : X = K * Kᵀ := hX.trans (colConcat_mul_projBlockX_mul_transpose K N)
  have hKtd : Kᵀ *ᵥ d = 0 := by
    refine dotProduct_self_eq_zero.mp ?_
    have hdot : (Kᵀ *ᵥ d) ⬝ᵥ (Kᵀ *ᵥ d) = d ⬝ᵥ (X *ᵥ d) := by
      rw [hX', ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [hdot, hd, dotProduct_zero]
  rw [mul_eq_of_projBlockD_zero horth hX hD, ← mulVec_mulVec, hKtd, mulVec_zero]

/-- Footnote 1: `X * D` belongs to the column image of `X`, and when `G = 0` its columns are
explicitly generated by `K * (Kᵀ * K * F) * Kᵀ`. -/
theorem inColumnImage_mul_of_projBlockD_zero {K : Matrix n c ℝ} {N : Matrix n m ℝ}
    {F : Matrix c c ℝ} {E : Matrix m m ℝ} {X D : Matrix n n ℝ}
    (horth : Kᵀ * N = 0)
    (hX : X = colConcat K N * projBlockX c m * (colConcat K N)ᵀ)
    (hD : D = colConcat K N * projBlockD F 0 E * (colConcat K N)ᵀ) :
    InColumnImage X (X * D) ∧
      ∀ v : n → ℝ, (X * D) *ᵥ v = X *ᵥ (K *ᵥ (F *ᵥ (Kᵀ *ᵥ v))) := by
  refine ⟨inColumnImage_iff.mpr fun v ↦ ⟨D *ᵥ v, by rw [mulVec_mulVec]⟩, fun v ↦ ?_⟩
  have hX' : X = K * Kᵀ := hX.trans (colConcat_mul_projBlockX_mul_transpose K N)
  rw [mul_eq_of_projBlockD_zero horth hX hD, hX']
  simp only [← mulVec_mulVec, Matrix.mul_assoc]

/-- Converse of Footnote 1: when `K` has full column rank, `N` is orthonormal and orthogonal to
`K`, and `ker X ≤ ker (X * D)`, the off-diagonal coupling block `G` vanishes. -/
theorem projBlockG_eq_zero_of_ker_mul_le [DecidableEq m]
    {K : Matrix n c ℝ} {N : Matrix n m ℝ}
    {F : Matrix c c ℝ} {G : Matrix m c ℝ} {E : Matrix m m ℝ} {X D : Matrix n n ℝ}
    (hK : Function.Injective K.mulVec) (hN : Nᵀ * N = 1) (horth : Kᵀ * N = 0)
    (hX : X = colConcat K N * projBlockX c m * (colConcat K N)ᵀ)
    (hD : D = colConcat K N * projBlockD F G E * (colConcat K N)ᵀ)
    (hker : ∀ d : n → ℝ, X *ᵥ d = 0 → (X * D) *ᵥ d = 0) :
    G = 0 := by
  have hX' : X = K * Kᵀ := hX.trans (colConcat_mul_projBlockX_mul_transpose K N)
  have hD' : D = K * F * Kᵀ + N * E * Nᵀ + K * Gᵀ * Nᵀ + N * G * Kᵀ :=
    hD.trans (colConcat_mul_projBlockD_mul_transpose K N F G E)
  have hKtK_inj : Function.Injective (Kᵀ * K).mulVec := by
    intro x y hxy
    have hsub : (Kᵀ * K) *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have hKx : K *ᵥ (x - y) = 0 := dotProduct_self_eq_zero.mp (by
      have hdot : (K *ᵥ (x - y)) ⬝ᵥ (K *ᵥ (x - y)) = (x - y) ⬝ᵥ ((Kᵀ * K) *ᵥ (x - y)) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]
      rw [hdot, hsub, dotProduct_zero])
    exact sub_eq_zero.mp (hK (by simpa using hKx))
  have hGt : Gᵀ = 0 := by
    refine ext_of_mulVec_eq fun u ↦ ?_
    have hXNu : X *ᵥ (N *ᵥ u) = 0 := by
      rw [hX', ← mulVec_mulVec, mulVec_mulVec u Kᵀ N, horth, zero_mulVec, mulVec_zero]
    have hXDNu := hker (N *ᵥ u) hXNu
    have hXD_eq : X * D =
        K * ((Kᵀ * K) * F) * Kᵀ + K * ((Kᵀ * K) * Gᵀ) * Nᵀ := by
      rw [hX', hD', Matrix.mul_add, Matrix.mul_add, Matrix.mul_add]
      have h1 : K * Kᵀ * (K * F * Kᵀ) = K * ((Kᵀ * K) * F) * Kᵀ := by
        simp only [Matrix.mul_assoc]
      have h2 : K * Kᵀ * (N * E * Nᵀ) = 0 := by
        calc K * Kᵀ * (N * E * Nᵀ)
            = K * ((Kᵀ * N) * E * Nᵀ) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [horth]; simp
      have h3 : K * Kᵀ * (K * Gᵀ * Nᵀ) = K * ((Kᵀ * K) * Gᵀ) * Nᵀ := by
        simp only [Matrix.mul_assoc]
      have h4 : K * Kᵀ * (N * G * Kᵀ) = 0 := by
        calc K * Kᵀ * (N * G * Kᵀ)
            = K * ((Kᵀ * N) * G * Kᵀ) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [horth]; simp
      rw [h1, h2, h3, h4, add_zero, add_zero]
    rw [hXD_eq, add_mulVec, ← mulVec_mulVec, mulVec_mulVec u Kᵀ N,
      horth, zero_mulVec, mulVec_zero, zero_add,
      ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec u Nᵀ N,
      hN, one_mulVec] at hXDNu
    have h2 := hK (show K *ᵥ ((Kᵀ * K) *ᵥ (Gᵀ *ᵥ u)) = K *ᵥ 0 by
      simpa [← mulVec_mulVec] using hXDNu)
    exact hKtK_inj (show (Kᵀ * K) *ᵥ (Gᵀ *ᵥ u) = (Kᵀ * K) *ᵥ (0 *ᵥ u) by simpa using h2)
  simpa using congrArg Matrix.transpose hGt

end FootnoteOne

/-! ### 2. Block-diagonal semidefiniteness (`\eqref{eqinner}`) -/

section BlockDiagSemidef

variable {c m : Type*} [Finite c] [Finite m]

omit [Finite c] [Finite m] in
private lemma fromBlocks_zero_zero_quad [Fintype c] [Fintype m]
    (A : Matrix c c ℝ) (B : Matrix m m ℝ) (w : c ⊕ m → ℝ) :
    w ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ w) =
      (w ∘ Sum.inl) ⬝ᵥ (A *ᵥ (w ∘ Sum.inl)) + (w ∘ Sum.inr) ⬝ᵥ (B *ᵥ (w ∘ Sum.inr)) := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- A block-diagonal real matrix `fromBlocks A 0 0 B` is positive semidefinite iff both `A` and
`B` are positive semidefinite. -/
theorem posSemidef_fromBlocks_zero_zero_iff {A : Matrix c c ℝ} {B : Matrix m m ℝ} :
    (Matrix.fromBlocks A 0 0 B).PosSemidef ↔ A.PosSemidef ∧ B.PosSemidef := by
  let _ : Fintype c := Fintype.ofFinite c
  let _ : Fintype m := Fintype.ofFinite m
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_fromBlocks_iff.mp h.1).1 fun x ↦ ?_
      have hx := h.dotProduct_mulVec_nonneg (Sum.elim x 0)
      simp only [star_trivial] at hx ⊢
      rw [fromBlocks_zero_zero_quad] at hx
      simpa using hx
    · refine PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_fromBlocks_iff.mp h.1).2.2.2 fun y ↦ ?_
      have hy := h.dotProduct_mulVec_nonneg (Sum.elim 0 y)
      simp only [star_trivial] at hy ⊢
      rw [fromBlocks_zero_zero_quad] at hy
      simpa using hy
  · rintro ⟨hA, hB⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_fromBlocks_iff.mpr ⟨hA.1, by simp, by simp, hB.1⟩) fun w ↦ ?_
    simp only [star_trivial, fromBlocks_zero_zero_quad]
    have ha : 0 ≤ (w ∘ Sum.inl) ⬝ᵥ (A *ᵥ (w ∘ Sum.inl)) := by
      simpa using hA.dotProduct_mulVec_nonneg (w ∘ Sum.inl)
    have hb : 0 ≤ (w ∘ Sum.inr) ⬝ᵥ (B *ᵥ (w ∘ Sum.inr)) := by
      simpa using hB.dotProduct_mulVec_nonneg (w ∘ Sum.inr)
    exact add_nonneg ha hb

/-- Block-diagonal pencil semidefiniteness `\eqref{eqinner}`:
`projBlockX c m + t • projBlockD F 0 E ⪰ 0 ↔ 1 + t • F ⪰ 0 ∧ t • E ⪰ 0`. -/
theorem posSemidef_projBlockX_add_smul_projBlockD_zero_iff [DecidableEq c]
    (t : ℝ) (F : Matrix c c ℝ) (E : Matrix m m ℝ) :
    (projBlockX c m + t • projBlockD F 0 E).PosSemidef ↔
      (1 + t • F).PosSemidef ∧ (t • E).PosSemidef := by
  rw [projBlockX_add_smul_projBlockD_zero, posSemidef_fromBlocks_zero_zero_iff]

/-- Ray-set characterization when `G = 0`:
`sdpRaySet (projBlockX c m) (projBlockD F 0 E) = sdpRaySet 1 F ∩ {t | (t • E).PosSemidef}`. -/
theorem sdpRaySet_projBlockD_zero [DecidableEq c]
    (F : Matrix c c ℝ) (E : Matrix m m ℝ) :
    sdpRaySet (projBlockX c m) (projBlockD F 0 E) =
      sdpRaySet 1 F ∩ {t | (t • E).PosSemidef} := by
  ext t
  simp only [mem_sdpRaySet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    posSemidef_projBlockX_add_smul_projBlockD_zero_iff]

end BlockDiagSemidef

/-! ### 3. Case C.1 (`E ⪰ 0`) and Case C.2 (`E ⋡ 0`) -/

section CaseC

variable {n c m : Type*} [Fintype c] [Fintype m] [DecidableEq c]

/-- Case C.1 unbounded ray (`G = 0`, `E.PosSemidef`, `0 ≤ smallestEigenvalue hFh`):
`IsUnboundedSdpRay X D`. -/
theorem caseC1_unbounded_of_projBlockD_zero [Finite n] {M : Matrix n (c ⊕ m) ℝ}
    {F : Matrix c c ℝ} {E : Matrix m m ℝ} {X D : Matrix n n ℝ}
    (hM : Function.Injective M.mulVec)
    (hX : X = M * projBlockX c m * Mᵀ)
    (hD : D = M * projBlockD F 0 E * Mᵀ)
    (hF : F.IsSymm) (hE : E.PosSemidef)
    (hlam : ∀ _ : Nonempty c, 0 ≤ smallestEigenvalue (isHermitian_iff_isSymm.mpr hF)) :
    IsUnboundedSdpRay X D := by
  rw [isUnboundedSdpRay_iff]
  intro t ht
  rw [← mem_sdpRaySet_iff, sdpRaySet_eq_of_congruent hM hX hD, sdpRaySet_projBlockD_zero,
    Set.mem_inter_iff, mem_sdpRaySet_iff, Set.mem_ofPred_eq]
  refine ⟨?_, hE.smul ht⟩
  by_cases hc : Nonempty c
  · have : Nonempty c := hc
    rw [posSemidef_one_add_smul_iff_smallestEigenvalue (isHermitian_iff_isSymm.mpr hF) ht]
    have h0 := hlam hc
    nlinarith
  · have _ : IsEmpty c := not_nonempty_iff.mp hc
    exact PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (isSymm_one.add (hF.smul t))) fun w ↦ by simp

/-- Case C.1 finite maximum step and lifted first-hit vector (`G = 0`, `E.PosSemidef`,
`smallestEigenvalue hFh < 0`): `IsMaxSdpStep X D (-(smallestEigenvalue hFh)⁻¹)` and
`∃ v, IsFirstHitVec X D (-(smallestEigenvalue hFh)⁻¹) v`. -/
theorem caseC1_maxSdpStep_and_firstHit_of_projBlockD_zero [Fintype n] [Nonempty c]
    {M : Matrix n (c ⊕ m) ℝ}
    {F : Matrix c c ℝ} {E : Matrix m m ℝ} {X D : Matrix n n ℝ}
    (hM : Function.Injective M.mulVec)
    (hX : X = M * projBlockX c m * Mᵀ)
    (hD : D = M * projBlockD F 0 E * Mᵀ)
    (hF : F.IsSymm) (hE : E.PosSemidef)
    (hlam : smallestEigenvalue (isHermitian_iff_isSymm.mpr hF) < 0) :
    let hFh := isHermitian_iff_isSymm.mpr hF
    IsMaxSdpStep X D (-(smallestEigenvalue hFh)⁻¹) ∧
      ∃ v : n → ℝ, IsFirstHitVec X D (-(smallestEigenvalue hFh)⁻¹) v := by
  let hFh : F.IsHermitian := isHermitian_iff_isSymm.mpr hF
  let tStar := -(smallestEigenvalue hFh)⁻¹
  have htStar_nonneg : 0 ≤ tStar := neg_nonneg.mpr (inv_nonpos.mpr hlam.le)
  have hmax1 : IsMaxSdpStep (1 : Matrix c c ℝ) F tStar :=
    isMaxSdpStep_one_of_smallestEigenvalue_neg hlam
  have hmax_red : IsMaxSdpStep (projBlockX c m) (projBlockD F 0 E) tStar := by
    refine ⟨?_, ?_⟩
    · rw [sdpRaySet_projBlockD_zero]
      exact ⟨hmax1.1, hE.smul htStar_nonneg⟩
    · intro t ht
      rw [sdpRaySet_projBlockD_zero] at ht
      exact hmax1.2 ht.1
  have hmax : IsMaxSdpStep X D tStar := by
    rw [isMaxSdpStep_def, sdpRaySet_eq_of_congruent hM hX hD]
    exact hmax_red
  refine ⟨hmax, ?_⟩
  obtain ⟨wc, hw_norm, hw_eig, _⟩ := exists_unit_eigenvector_smallestEigenvalue hFh
  have hhit_c : IsFirstHitVec 1 F tStar wc :=
    isFirstHitVec_one_of_neg_eigenvector hlam hw_norm hw_eig
  let w : c ⊕ m → ℝ := Sum.elim wc 0
  have hhit_red : IsFirstHitVec (projBlockX c m) (projBlockD F 0 E) tStar w := by
    rw [isFirstHitVec_iff] at hhit_c ⊢
    refine ⟨?_, ?_⟩
    · have hinner_eq : frobInner (projBlockX c m + tStar • projBlockD F 0 E) (vecMulVec w w) =
          frobInner (1 + tStar • F) (vecMulVec wc wc) := by
        rw [projBlockX_add_smul_projBlockD_zero, frobInner_vecMulVec_self,
          frobInner_vecMulVec_self, fromBlocks_zero_zero_quad]
        simp [w]
      rw [hinner_eq]
      exact hhit_c.1
    · have hinner_d : frobInner (projBlockD F 0 E) (vecMulVec w w) =
          frobInner F (vecMulVec wc wc) := by
        have hpd0 : projBlockD F (0 : Matrix m c ℝ) E = Matrix.fromBlocks F 0 0 E := by
          simp [projBlockD_def]
        rw [hpd0, frobInner_vecMulVec_self, frobInner_vecMulVec_self, fromBlocks_zero_zero_quad]
        simp [w]
      rw [hinner_d]
      exact hhit_c.2
  exact (IsFirstHitVec.exists_lift hM hhit_red hX hD).imp fun _ h ↦ h.2

/-- Case C.2 (`G = 0`, `¬ E.PosSemidef`): every `t > 0` yields a non-PSD matrix, `t* = 0` is
the maximum step size, and there exists an explicit lifted first-hit vector `v`. -/
theorem caseC2_maxSdpStep_zero_and_firstHit_of_projBlockD_zero [Fintype n]
    {M : Matrix n (c ⊕ m) ℝ}
    {F : Matrix c c ℝ} {E : Matrix m m ℝ} {X D : Matrix n n ℝ}
    (hM : Function.Injective M.mulVec)
    (hX : X = M * projBlockX c m * Mᵀ)
    (hD : D = M * projBlockD F 0 E * Mᵀ)
    (hE : E.IsSymm) (hnotE : ¬ E.PosSemidef) :
    (∀ t : ℝ, 0 < t → ¬ (X + t • D).PosSemidef) ∧
      IsMaxSdpStep X D 0 ∧
      ∃ v : n → ℝ, IsFirstHitVec X D 0 v := by
  have hE_herm : E.IsHermitian := isHermitian_iff_isSymm.mpr hE
  have hex_wm : ∃ wm : m → ℝ, wm ⬝ᵥ (E *ᵥ wm) < 0 := by
    by_contra hall
    push Not at hall
    exact hnotE (PosSemidef.of_dotProduct_mulVec_nonneg hE_herm fun wm ↦ by
      simpa using hall wm)
  obtain ⟨wm, hwm⟩ := hex_wm
  let w : c ⊕ m → ℝ := Sum.elim 0 wm
  have hquad_d : frobInner (projBlockD F 0 E) (vecMulVec w w) = wm ⬝ᵥ (E *ᵥ wm) := by
    have hpd0 : projBlockD F (0 : Matrix m c ℝ) E = Matrix.fromBlocks F 0 0 E := by
      simp [projBlockD_def]
    rw [hpd0, frobInner_vecMulVec_self, fromBlocks_zero_zero_quad]
    simp [w]
  have hquad_x : frobInner (projBlockX c m) (vecMulVec w w) = 0 := by
    rw [projBlockX_def, frobInner_vecMulVec_self, fromBlocks_zero_zero_quad]
    simp [w]
  have hquad_red : ∀ t : ℝ,
      frobInner (projBlockX c m + t • projBlockD F 0 E) (vecMulVec w w) =
        t * (wm ⬝ᵥ (E *ᵥ wm)) := by
    intro t
    rw [frobInner_add_left, frobInner_smul_left, hquad_x, hquad_d, zero_add]
  have hnot_psd_red : ∀ t : ℝ, 0 < t →
      ¬ (projBlockX c m + t • projBlockD F 0 E).PosSemidef := by
    intro t ht hpsd
    have hnonneg : 0 ≤ w ⬝ᵥ ((projBlockX c m + t • projBlockD F 0 E) *ᵥ w) := by
      simpa using hpsd.dotProduct_mulVec_nonneg w
    rw [← frobInner_vecMulVec_self, hquad_red t] at hnonneg
    linarith [mul_neg_of_pos_of_neg ht hwm]
  have hnot_psd : ∀ t : ℝ, 0 < t → ¬ (X + t • D).PosSemidef := by
    intro t ht hpsd
    have hmem : t ∈ sdpRaySet X D := hpsd
    rw [sdpRaySet_eq_of_congruent hM hX hD, mem_sdpRaySet_iff] at hmem
    exact hnot_psd_red t ht hmem
  have hmax_red : IsMaxSdpStep (projBlockX c m) (projBlockD F 0 E) 0 := by
    refine ⟨by simpa using posSemidef_projBlockX c m, fun t ht ↦ ?_⟩
    by_contra! hpos
    exact hnot_psd_red t hpos ht
  have hmax : IsMaxSdpStep X D 0 := by
    rw [isMaxSdpStep_def, sdpRaySet_eq_of_congruent hM hX hD]
    exact hmax_red
  have hhit_red : IsFirstHitVec (projBlockX c m) (projBlockD F 0 E) 0 w := by
    rw [isFirstHitVec_iff]
    refine ⟨?_, ?_⟩
    · rw [hquad_red 0, zero_mul]
    · rw [hquad_d]
      exact hwm
  exact ⟨hnot_psd, hmax, (IsFirstHitVec.exists_lift hM hhit_red hX hD).imp fun _ h ↦ h.2⟩

end CaseC

/-! ### 4. End-to-end connected core-`LDLT` Case C -/

section LdltCaseC

variable {n : ℕ}

/-- End-to-end Case C.1 unbounded ray from an `LDLT` factorization `X.IsSemidefLDLT L p`. -/
theorem ldltCaseC1_unbounded {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hLDL : X.IsSemidefLDLT L p) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm)
    (hG : ldltCoreQrBlockG hLDL D = 0)
    (hE : (ldltCoreQrBlockE hLDL D).PosSemidef)
    (hlam : ∀ _ : Nonempty (Fin X.rank),
      0 ≤ smallestEigenvalue (isHermitian_iff_isSymm.mpr
        (isSymm_qrBlockF (mulVec_injective_ldltCoreFactorFin hLDL) hD))) :
    IsUnboundedSdpRay X D := by
  obtain ⟨hM, _, _, hX, hD_eq⟩ := ldltCoreQr_decomp hLDL hD
  rw [hG] at hD_eq
  exact caseC1_unbounded_of_projBlockD_zero hM hX hD_eq
    (isSymm_qrBlockF (mulVec_injective_ldltCoreFactorFin hLDL) hD) hE hlam

/-- End-to-end Case C.1 finite maximum step and first-hit vector from `X.IsSemidefLDLT L p`. -/
theorem ldltCaseC1_maxSdpStep_and_firstHit {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hLDL : X.IsSemidefLDLT L p) (hrank : 0 < X.rank) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm)
    (hG : ldltCoreQrBlockG hLDL D = 0)
    (hE : (ldltCoreQrBlockE hLDL D).PosSemidef)
    (hlam : have : NeZero X.rank := ⟨hrank.ne'⟩
      smallestEigenvalue (isHermitian_iff_isSymm.mpr
        (isSymm_qrBlockF (mulVec_injective_ldltCoreFactorFin hLDL) hD)) < 0) :
    have : NeZero X.rank := ⟨hrank.ne'⟩
    let hFh := isHermitian_iff_isSymm.mpr
      (isSymm_qrBlockF (mulVec_injective_ldltCoreFactorFin hLDL) hD)
    IsMaxSdpStep X D (-(smallestEigenvalue hFh)⁻¹) ∧
      ∃ v : Fin n → ℝ, IsFirstHitVec X D (-(smallestEigenvalue hFh)⁻¹) v := by
  have : NeZero X.rank := ⟨hrank.ne'⟩
  obtain ⟨hM, _, _, hX, hD_eq⟩ := ldltCoreQr_decomp hLDL hD
  rw [hG] at hD_eq
  exact caseC1_maxSdpStep_and_firstHit_of_projBlockD_zero hM hX hD_eq
    (isSymm_qrBlockF (mulVec_injective_ldltCoreFactorFin hLDL) hD) hE hlam

/-- End-to-end Case C.2 (`t* = 0` and first-hit vector) from `X.IsSemidefLDLT L p`. -/
theorem ldltCaseC2_maxSdpStep_zero_and_firstHit {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hLDL : X.IsSemidefLDLT L p) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm)
    (hG : ldltCoreQrBlockG hLDL D = 0)
    (hnotE : ¬ (ldltCoreQrBlockE hLDL D).PosSemidef) :
    (∀ t : ℝ, 0 < t → ¬ (X + t • D).PosSemidef) ∧
      IsMaxSdpStep X D 0 ∧
      ∃ v : Fin n → ℝ, IsFirstHitVec X D 0 v := by
  obtain ⟨hM, _, _, hX, hD_eq⟩ := ldltCoreQr_decomp hLDL hD
  rw [hG] at hD_eq
  exact caseC2_maxSdpStep_zero_and_firstHit_of_projBlockD_zero hM hX hD_eq
    (isSymm_qrBlockE (mulVec_injective_ldltCoreFactorFin hLDL) hD) hnotE

end LdltCaseC

end Papers.arxiv_2311_09365
