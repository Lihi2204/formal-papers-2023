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

public import Papers.arxiv_2311_09365.BlockDiagonalProjection
public import Papers.arxiv_2311_09365.CuttingPlaneLP
public import Papers.arxiv_2311_09365.DualTraceLifts
public import PaperLib.Optimization.Conic.CuttingPlane

import Mathlib.Algebra.Order.Star.Real

/-!
# Case D: General Projection, Tricky Case, Two-Step Separation, and PCP Benchmarks

This module formalizes Section 3, Case D (`\eqref{eqinner2}`, the Case D tricky case, two-step
separation and projection), Appendix Remark 2 (`\label{remCaseD}`, Cases D.1 and D.2), the sharp
repair and concrete counterexample for the Case D tricky-case hit-vector claim, and end-to-end
connected PCP primal-dual benchmarks from Daniel Porumbel, *Semidefinite Programming by
Projective Cutting Planes* (`arXiv:2311.09365v1`), inside `namespace Papers.arxiv_2311_09365`.

## Main declarations

* `Papers.arxiv_2311_09365.sdpRaySet_eq_projBlockD`,
  `Papers.arxiv_2311_09365.isMaxSdpStep_iff_projBlockD`,
  `Papers.arxiv_2311_09365.isUnboundedSdpRay_iff_projBlockD`, and
  `Papers.arxiv_2311_09365.ldltCaseD_sdpRaySet_eq`: Case D reduced-space equivalence
  `\eqref{eqinner2}` and its connection to `X.IsSemidefLDLT L p`.
* `Papers.arxiv_2311_09365.twoByTwo_pivot_not_posSemidef_of_pos`,
  `Papers.arxiv_2311_09365.twoByTwo_pivot_no_strict_hitVec`,
  `Papers.arxiv_2311_09365.isMaxSdpStep_zero_of_diag_zero_offDiag_ne_zero`,
  `Papers.arxiv_2311_09365.no_strict_hitVec_of_posSemidef_blockE`, and
  `Papers.arxiv_2311_09365.erratum1_trickyCase_counterexample`: Case D tricky case (`t* = 0`
  when `E i i = 0` and `G i j ≠ 0`), sharp `E ⪰ 0` non-existence of strict hit vectors, and
  concrete `c = 1, m = 2` counterexample when `E ⋡ 0`.
* `Papers.arxiv_2311_09365.sdpRaySet_add_smul`,
  `Papers.arxiv_2311_09365.not_posSemidef_of_ge_of_not_posSemidef`,
  `Papers.arxiv_2311_09365.twoStep_maxSdpStep_and_firstHit`, and
  `Papers.arxiv_2311_09365.inColumnImage_add_smul_of_posDef`: two-step Case D separation and
  Appendix Remark 2 (`\label{remCaseD}`, D.1 and D.2).
* `Papers.arxiv_2311_09365.pcpProjectionStep_fin_two_benchmark` and
  `Papers.arxiv_2311_09365.pcpOptimal_fin_two_benchmark`: end-to-end connected PCP
  cutting-plane, projection, and strong-duality optimality theorems.

## Source correspondence

* Section 3, Case D, `\eqref{eqinner2}`: `sdpRaySet_eq_projBlockD`, `isMaxSdpStep_iff_projBlockD`,
  `isUnboundedSdpRay_iff_projBlockD`, `ldltCaseD_sdpRaySet_eq`.
* Section 3, Case D tricky case: `twoByTwo_pivot_not_posSemidef_of_pos`,
  `twoByTwo_pivot_no_strict_hitVec`, `isMaxSdpStep_zero_of_diag_zero_offDiag_ne_zero`,
  `no_strict_hitVec_of_posSemidef_blockE`, `erratum1_trickyCase_counterexample`.
* Section 3, Case D two-step projection & Appendix Remark 2:
  `sdpRaySet_add_smul`, `not_posSemidef_of_ge_of_not_posSemidef`,
  `twoStep_maxSdpStep_and_firstHit`, `inColumnImage_add_smul_of_posDef`.

## Formalization Notes

* Section 3, Case D tricky case (`arXiv:2311.09365v1`, p. 11): when `E i i = 0` and `G i j ≠ 0`,
  `t* = 0` is always the maximum step size (`isMaxSdpStep_zero_of_diag_zero_offDiag_ne_zero`),
  and no strict hit vector exists when `E ⪰ 0` (`no_strict_hitVec_of_posSemidef_blockE`, e.g.
  `m = 1` or `E = 0`), but if `m ≥ 2` and `E ⋡ 0` an orthogonal negative-curvature direction in
  `ker Gᵀ` can still yield a strict hit vector (`erratum1_trickyCase_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2311_09365

open Matrix

/-! ### 1. Case D reduced-space equivalence (`\eqref{eqinner2}`) -/

section CaseDEquiv

variable {n c m : Type*} [Fintype c] [Fintype m] [DecidableEq c]

/-- Reduced-space ray-set equivalence `\eqref{eqinner2}` for Case D:
`sdpRaySet X D = sdpRaySet (projBlockX c m) (projBlockD F G E)`. -/
theorem sdpRaySet_eq_projBlockD [Finite n] {M : Matrix n (c ⊕ m) ℝ}
    {F : Matrix c c ℝ} {G : Matrix m c ℝ} {E : Matrix m m ℝ} {X D : Matrix n n ℝ}
    (hM : Function.Injective M.mulVec)
    (hX : X = M * projBlockX c m * Mᵀ)
    (hD : D = M * projBlockD F G E * Mᵀ) :
    sdpRaySet X D = sdpRaySet (projBlockX c m) (projBlockD F G E) :=
  sdpRaySet_eq_of_congruent hM hX hD

/-- Reduced-space maximum-step equivalence `\eqref{eqinner2}` for Case D. -/
theorem isMaxSdpStep_iff_projBlockD [Finite n] {M : Matrix n (c ⊕ m) ℝ}
    {F : Matrix c c ℝ} {G : Matrix m c ℝ} {E : Matrix m m ℝ} {X D : Matrix n n ℝ}
    (hM : Function.Injective M.mulVec)
    (hX : X = M * projBlockX c m * Mᵀ)
    (hD : D = M * projBlockD F G E * Mᵀ) (tStar : ℝ) :
    IsMaxSdpStep X D tStar ↔ IsMaxSdpStep (projBlockX c m) (projBlockD F G E) tStar :=
  isMaxSdpStep_iff_of_congruent hM hX hD

/-- Reduced-space unbounded-ray equivalence `\eqref{eqinner2}` for Case D. -/
theorem isUnboundedSdpRay_iff_projBlockD [Finite n] {M : Matrix n (c ⊕ m) ℝ}
    {F : Matrix c c ℝ} {G : Matrix m c ℝ} {E : Matrix m m ℝ} {X D : Matrix n n ℝ}
    (hM : Function.Injective M.mulVec)
    (hX : X = M * projBlockX c m * Mᵀ)
    (hD : D = M * projBlockD F G E * Mᵀ) :
    IsUnboundedSdpRay X D ↔ IsUnboundedSdpRay (projBlockX c m) (projBlockD F G E) :=
  isUnboundedSdpRay_iff_of_congruent hM hX hD

/-- End-to-end Case D reduced-space ray-set equivalence from an `LDLT` factorization
`X.IsSemidefLDLT L p`. -/
theorem ldltCaseD_sdpRaySet_eq {n : ℕ} {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hLDL : X.IsSemidefLDLT L p) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) :
    sdpRaySet X D =
      sdpRaySet (projBlockX (Fin X.rank) (LdltCoreQrActiveIdx hLDL D))
        (projBlockD (ldltCoreQrBlockF hLDL D) (ldltCoreQrBlockG hLDL D)
          (ldltCoreQrBlockE hLDL D)) := by
  obtain ⟨hM, _, _, hX, hD_eq⟩ := ldltCoreQr_decomp hLDL hD
  exact sdpRaySet_eq_projBlockD hM hX hD_eq

end CaseDEquiv

/-! ### 2. Case D tricky case, sharp `E ⪰ 0` theorem, and Erratum 1 counterexample -/

section CaseDTricky

/-- The `2 × 2` pivot matrix `![![1, t], ![t, 0]]` is not positive semidefinite for any `t > 0`. -/
theorem twoByTwo_pivot_not_posSemidef_of_pos {t : ℝ} (ht : 0 < t) :
    ¬ (Matrix.of ![![(1 : ℝ), t], ![t, 0]]).PosSemidef := by
  intro hpsd
  have hnn : 0 ≤ (![t, (-1 : ℝ)]) ⬝ᵥ
      ((Matrix.of ![![(1 : ℝ), t], ![t, 0]]) *ᵥ ![t, -1]) := by
    simpa using hpsd.dotProduct_mulVec_nonneg ![t, -1]
  have hval : (![t, (-1 : ℝ)]) ⬝ᵥ
      ((Matrix.of ![![(1 : ℝ), t], ![t, 0]]) *ᵥ ![t, -1]) = -(t ^ 2) := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  rw [hval] at hnn
  linarith [sq_pos_of_pos ht]

/-- There is no vector `v : Fin 2 → ℝ` for which `frobInner ![![1, t], ![t, 0]] (vecMulVec v v) < 0`
holds for all `t > 0`. -/
theorem twoByTwo_pivot_no_strict_hitVec :
    ¬ ∃ v : Fin 2 → ℝ, ∀ t : ℝ, 0 < t →
      frobInner (Matrix.of ![![(1 : ℝ), t], ![t, 0]]) (vecMulVec v v) < 0 := by
  rintro ⟨v, hv⟩
  have hformula : ∀ t : ℝ,
      frobInner (Matrix.of ![![(1 : ℝ), t], ![t, 0]]) (vecMulVec v v) =
        v 0 ^ 2 + 2 * t * v 0 * v 1 := by
    intro t
    rw [frobInner_vecMulVec_self]
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  by_cases hv0 : v 0 = 0
  · have hlt := hv 1 zero_lt_one
    rw [hformula 1, hv0] at hlt
    simp at hlt
  · have hv0_pos : 0 < v 0 ^ 2 := sq_pos_of_ne_zero hv0
    let t₀ : ℝ := v 0 ^ 2 / (2 * (|v 0 * v 1| + 1))
    have ht₀_pos : 0 < t₀ := by positivity
    have hlt := hv t₀ ht₀_pos
    rw [hformula t₀] at hlt
    have habs : -(2 * t₀ * |v 0 * v 1|) ≤ 2 * t₀ * v 0 * v 1 := by
      have h1 : -(v 0 * v 1) ≤ |v 0 * v 1| := neg_le_abs (v 0 * v 1)
      nlinarith
    have hbound : 2 * t₀ * |v 0 * v 1| < v 0 ^ 2 := by
      have hden : (|v 0 * v 1| + 1) ≠ 0 := by positivity
      calc 2 * t₀ * |v 0 * v 1|
          = v 0 ^ 2 * (|v 0 * v 1| / (|v 0 * v 1| + 1)) := by
            dsimp [t₀]
            field_simp [hden]
        _ < v 0 ^ 2 * 1 := by
            gcongr
            rw [div_lt_one (by positivity)]
            linarith
        _ = v 0 ^ 2 := mul_one _
    linarith

private lemma projBlock_quad_sum_elim {c m : Type*} [Fintype c] [Fintype m] [DecidableEq c]
    (t : ℝ) (F : Matrix c c ℝ) (G : Matrix m c ℝ) (E : Matrix m m ℝ)
    (u : c → ℝ) (y : m → ℝ) :
    (Sum.elim u y) ⬝ᵥ ((projBlockX c m + t • projBlockD F G E) *ᵥ (Sum.elim u y)) =
      u ⬝ᵥ u + t * (u ⬝ᵥ (F *ᵥ u) + 2 * (y ⬝ᵥ (G *ᵥ u)) + y ⬝ᵥ (E *ᵥ y)) := by
  rw [projBlockX_add_smul_projBlockD]
  have hsym : u ⬝ᵥ (Gᵀ *ᵥ y) = y ⬝ᵥ (G *ᵥ u) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [dotProduct, mulVec, transpose_apply] at hsym
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [mul_left_comm _ t, ← Finset.mul_sum]
  linear_combination t * hsym

/-- Case D tricky case (`t* = 0`): if there exist `i : m` and `j : c` with `E i i = 0` and
`G i j ≠ 0`, then `projBlockX c m + t • projBlockD F G E` is not positive semidefinite for any
`t > 0`, and `IsMaxSdpStep (projBlockX c m) (projBlockD F G E) 0`. -/
theorem isMaxSdpStep_zero_of_diag_zero_offDiag_ne_zero {c m : Type*}
    [Finite c] [Finite m] [DecidableEq c]
    {F : Matrix c c ℝ} {G : Matrix m c ℝ} {E : Matrix m m ℝ}
    (hdiag : ∃ (i : m) (j : c), E i i = 0 ∧ G i j ≠ 0) :
    (∀ t : ℝ, 0 < t → ¬ (projBlockX c m + t • projBlockD F G E).PosSemidef) ∧
      IsMaxSdpStep (projBlockX c m) (projBlockD F G E) 0 := by
  classical
  let _ : Fintype c := Fintype.ofFinite c
  let _ : Fintype m := Fintype.ofFinite m
  obtain ⟨i₀, j₀, hEii, hGij⟩ := hdiag
  have hsmall : ∀ t : ℝ, 0 < t → t * |F j₀ j₀| < 1 →
      ¬ (projBlockX c m + t • projBlockD F G E).PosSemidef := by
    intro t ht htsmall hpsd
    let u : c → ℝ := Pi.single j₀ 1
    let y : m → ℝ := Pi.single i₀ (-2 / (t * G i₀ j₀))
    have hnn : 0 ≤ (Sum.elim u y) ⬝ᵥ
        ((projBlockX c m + t • projBlockD F G E) *ᵥ (Sum.elim u y)) := by
      simpa using hpsd.dotProduct_mulVec_nonneg (Sum.elim u y)
    rw [projBlock_quad_sum_elim] at hnn
    have huu : u ⬝ᵥ u = 1 := by simp [u, dotProduct, Pi.single_apply]
    have huFu : u ⬝ᵥ (F *ᵥ u) = F j₀ j₀ := by simp [u, dotProduct, mulVec, Pi.single_apply]
    have hyGu : y ⬝ᵥ (G *ᵥ u) = (-2 / (t * G i₀ j₀)) * G i₀ j₀ := by
      simp [u, y, dotProduct, mulVec, Pi.single_apply]
    have hyEy : y ⬝ᵥ (E *ᵥ y) = 0 := by
      simp [y, dotProduct, mulVec, Pi.single_apply, hEii]
    rw [huu, huFu, hyGu, hyEy] at hnn
    have htG : t * G i₀ j₀ ≠ 0 := mul_ne_zero ht.ne' hGij
    have hcancel : t * (F j₀ j₀ + 2 * ((-2 / (t * G i₀ j₀)) * G i₀ j₀) + 0) =
        t * F j₀ j₀ - 4 := by
      field_simp [htG]
      ring
    rw [hcancel] at hnn
    have hle : t * F j₀ j₀ ≤ t * |F j₀ j₀| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
    linarith
  have hnot_all : ∀ t : ℝ, 0 < t →
      ¬ (projBlockX c m + t • projBlockD F G E).PosSemidef := by
    intro t ht hpsd
    let s : ℝ := min (t / 2) (1 / (2 * (|F j₀ j₀| + 1)))
    have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
    have hs_le_t : s ≤ t := (min_le_left _ _).trans (by linarith)
    have hs_small : s * |F j₀ j₀| < 1 := by
      have hs_le : s ≤ 1 / (2 * (|F j₀ j₀| + 1)) := min_le_right _ _
      have h1 : s * |F j₀ j₀| ≤ (1 / (2 * (|F j₀ j₀| + 1))) * |F j₀ j₀| :=
        mul_le_mul_of_nonneg_right hs_le (abs_nonneg _)
      have h2 : (1 / (2 * (|F j₀ j₀| + 1))) * |F j₀ j₀| < 1 := by
        rw [one_div_mul_eq_div, div_lt_one (by positivity)]
        linarith [abs_nonneg (F j₀ j₀)]
      linarith
    have hratio_nonneg : 0 ≤ s / t := div_nonneg hs_pos.le ht.le
    have hratio_le_one : s / t ≤ 1 := (div_le_one ht).mpr hs_le_t
    have hcombo : projBlockX c m + s • projBlockD F G E =
        (1 - s / t) • projBlockX c m +
          (s / t) • (projBlockX c m + t • projBlockD F G E) := by
      rw [smul_add, smul_smul, div_mul_cancel₀ s ht.ne', ← add_assoc, ← add_smul,
        sub_add_cancel, one_smul]
    have hs_psd : (projBlockX c m + s • projBlockD F G E).PosSemidef := by
      rw [hcombo]
      exact ((posSemidef_projBlockX c m).smul (sub_nonneg.mpr hratio_le_one)).add
        (hpsd.smul hratio_nonneg)
    exact hsmall s hs_pos hs_small hs_psd
  refine ⟨hnot_all, ⟨by simpa using posSemidef_projBlockX c m, fun t ht ↦ ?_⟩⟩
  by_contra! hpos
  exact hnot_all t hpos ht

/-- Sharp non-existence of strict hit vectors when `E.PosSemidef` (including `E = 0` or `m = 1`
with `E 0 0 = 0`): no `w : c ⊕ m → ℝ` satisfies
`∀ t > 0, frobInner (projBlockX c m + t • projBlockD F G E) (vecMulVec w w) < 0`. -/
theorem no_strict_hitVec_of_posSemidef_blockE {c m : Type*}
    [Fintype c] [Fintype m] [DecidableEq c]
    {F : Matrix c c ℝ} {G : Matrix m c ℝ} {E : Matrix m m ℝ} (hE : E.PosSemidef) :
    ¬ ∃ w : c ⊕ m → ℝ, ∀ t : ℝ, 0 < t →
      frobInner (projBlockX c m + t • projBlockD F G E) (vecMulVec w w) < 0 := by
  rintro ⟨w, hw⟩
  have hdecomp : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
    ext (i | j) <;> rfl
  let u := w ∘ Sum.inl
  let y := w ∘ Sum.inr
  let q := u ⬝ᵥ (F *ᵥ u) + 2 * (y ⬝ᵥ (G *ᵥ u)) + y ⬝ᵥ (E *ᵥ y)
  have hquad : ∀ t : ℝ,
      frobInner (projBlockX c m + t • projBlockD F G E) (vecMulVec w w) =
        u ⬝ᵥ u + t * q := by
    intro t
    rw [frobInner_vecMulVec_self, hdecomp, projBlock_quad_sum_elim]
  by_cases hu : u = 0
  · have hlt := hw 1 zero_lt_one
    rw [hquad 1, hu] at hlt
    have hyEy : 0 ≤ y ⬝ᵥ (E *ᵥ y) := by simpa using hE.dotProduct_mulVec_nonneg y
    simp only [q, hu, dotProduct_zero, mulVec_zero, mul_zero, zero_add, one_mul] at hlt
    linarith
  · have hu_pos : 0 < u ⬝ᵥ u := by
      by_contra! hle
      have h0 : u ⬝ᵥ u = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i))
      exact hu (dotProduct_self_eq_zero.mp h0)
    let t₀ : ℝ := (u ⬝ᵥ u) / (2 * (|q| + 1))
    have ht₀_pos : 0 < t₀ := by positivity
    have hlt := hw t₀ ht₀_pos
    rw [hquad t₀] at hlt
    have habs : -(t₀ * |q|) ≤ t₀ * q := by
      have h1 : -q ≤ |q| := neg_le_abs q
      nlinarith
    have hbound : t₀ * |q| < u ⬝ᵥ u := by
      have hden : (|q| + 1) ≠ 0 := by positivity
      calc t₀ * |q|
          = (u ⬝ᵥ u) * (|q| / (2 * (|q| + 1))) := by
            dsimp [t₀]
            field_simp [hden]
        _ < (u ⬝ᵥ u) * 1 := by
            gcongr
            rw [div_lt_one (by positivity)]
            linarith [abs_nonneg q]
        _ = u ⬝ᵥ u := mul_one _
    linarith

/-- Concrete counterexample (Erratum 1, Section 3 Case D tricky case, `arXiv:2311.09365v1`, p. 11):
for `c = Fin 1`, `m = Fin 2`, `F = 0`, `G = ![![1], ![0]]`, `E = ![![0, 0], ![0, -1]]`, all
tricky-case hypotheses hold (`G ≠ 0`, `E 0 0 = 0`, `G 0 0 ≠ 0`, `IsMaxSdpStep X D 0`), yet
`v = Sum.elim 0 ![0, 1]` is a strict first-hit vector satisfying
`∀ t > 0, frobInner (X + t • D) (vecMulVec v v) < 0`. -/
theorem erratum1_trickyCase_counterexample :
    let F : Matrix (Fin 1) (Fin 1) ℝ := 0
    let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, -1]]
    let X := projBlockX (Fin 1) (Fin 2)
    let D := projBlockD F G E
    let v : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim 0 ![0, 1]
    F.IsSymm ∧ E.IsSymm ∧ G ≠ 0 ∧ E 0 0 = 0 ∧ G 0 0 ≠ 0 ∧
      IsMaxSdpStep X D 0 ∧
      IsFirstHitVec X D 0 v ∧
      ∀ t : ℝ, 0 < t → frobInner (X + t • D) (vecMulVec v v) < 0 := by
  intro F G E X D v
  have hF : F.IsSymm := isSymm_zero
  have hE : E.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E]
  have hGne : G ≠ 0 := by
    intro h0
    have h00 : G 0 0 = (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 0 := congrFun (congrFun h0 0) 0
    simp [G] at h00
  have hE00 : E 0 0 = 0 := by simp [E]
  have hG00 : G 0 0 ≠ 0 := by simp [G]
  have hmax : IsMaxSdpStep X D 0 :=
    (isMaxSdpStep_zero_of_diag_zero_offDiag_ne_zero ⟨0, 0, hE00, hG00⟩).2
  have hquad : ∀ t : ℝ, frobInner (X + t • D) (vecMulVec v v) = -t := by
    intro t
    rw [frobInner_vecMulVec_self]
    change (Sum.elim (0 : Fin 1 → ℝ) ![0, 1]) ⬝ᵥ
      ((projBlockX (Fin 1) (Fin 2) + t • projBlockD F G E) *ᵥ
        (Sum.elim (0 : Fin 1 → ℝ) ![0, 1])) = -t
    rw [projBlock_quad_sum_elim]
    simp [F, G, E, dotProduct, mulVec, Fin.sum_univ_two]
  have hquadD : frobInner D (vecMulVec v v) = -1 := by
    have h1 := hquad 1
    rw [one_smul, frobInner_add_left] at h1
    have h0 := hquad 0
    rw [zero_smul, add_zero] at h0
    linarith
  refine ⟨hF, hE, hGne, hE00, hG00, hmax, ⟨?_, ?_⟩, fun t ht ↦ ?_⟩
  · rw [hquad 0, neg_zero]
  · rw [hquadD]; norm_num
  · rw [hquad t]; exact neg_lt_zero.mpr ht

end CaseDTricky

/-! ### 3. Case D two-step separation + projection and Appendix Remark 2 -/

section CaseDTwoStep

variable {n : Type*}

/-- Ray-set shift along a feasible forward step `t₁ ∈ sdpRaySet X D`:
`sdpRaySet (X + t₁ • D) D = {t₂ | t₁ + t₂ ∈ sdpRaySet X D}`. -/
theorem sdpRaySet_add_smul (X D : Matrix n n ℝ) (t₁ : ℝ) :
    sdpRaySet (X + t₁ • D) D = {t₂ : ℝ | t₁ + t₂ ∈ sdpRaySet X D} := by
  ext t₂
  simp only [mem_sdpRaySet_iff, Set.mem_ofPred_eq, add_smul, add_assoc]

/-- Appendix Remark 2, Case D.1: when `X.PosSemidef` and `0 < t₁`, if
`X + t₁ • D` fails to be positive semidefinite, then `X + t • D` fails to be positive semidefinite
for every `t ≥ t₁`. -/
theorem not_posSemidef_of_ge_of_not_posSemidef {X D : Matrix n n ℝ} (hX : X.PosSemidef)
    {t₁ t : ℝ} (ht₁ : 0 < t₁) (hnot : ¬ (X + t₁ • D).PosSemidef) (hle : t₁ ≤ t) :
    ¬ (X + t • D).PosSemidef := by
  intro hpsd
  have ht : 0 < t := lt_of_lt_of_le ht₁ hle
  have hcombo : X + t₁ • D =
      (1 - t₁ / t) • X + (t₁ / t) • (X + t • D) := by
    rw [smul_add, smul_smul, div_mul_cancel₀ t₁ ht.ne', ← add_assoc, ← add_smul,
      sub_add_cancel, one_smul]
  have hpsd₁ : (X + t₁ • D).PosSemidef := by
    rw [hcombo]
    exact (hX.smul (sub_nonneg.mpr ((div_le_one ht).mpr hle))).add
      (hpsd.smul (div_nonneg ht₁.le ht.le))
  exact hnot hpsd₁

/-- Appendix Remark 2, Case D.2: when `(X + t₁ • D).PosSemidef`, any
maximum step `t₂*` for `(X + t₁ • D, D)` yields the combined maximum step `t* = t₁ + t₂*` for
`(X, D)`, and any first-hit vector `v` at `t₂*` for `(X + t₁ • D, D)` is a first-hit vector at
`t₁ + t₂*` for `(X, D)`. -/
theorem twoStep_maxSdpStep_and_firstHit [Fintype n] {X D : Matrix n n ℝ} {t₁ t₂Star : ℝ}
    (hmax₂ : IsMaxSdpStep (X + t₁ • D) D t₂Star) :
    IsMaxSdpStep X D (t₁ + t₂Star) ∧
      ∀ v : n → ℝ, IsFirstHitVec (X + t₁ • D) D t₂Star v →
        IsFirstHitVec X D (t₁ + t₂Star) v := by
  refine ⟨⟨?_, ?_⟩, fun v hv ↦ ?_⟩
  · have hmem : t₂Star ∈ sdpRaySet (X + t₁ • D) D := hmax₂.1
    rw [sdpRaySet_add_smul, Set.mem_ofPred_eq] at hmem
    exact hmem
  · intro t ht
    have hmem : t - t₁ ∈ sdpRaySet (X + t₁ • D) D := by
      rw [sdpRaySet_add_smul, Set.mem_ofPred_eq]
      simpa [add_sub_cancel] using ht
    linarith [hmax₂.2 hmem]
  · rw [isFirstHitVec_iff] at hv ⊢
    refine ⟨?_, hv.2⟩
    have hexp : X + (t₁ + t₂Star) • D = (X + t₁ • D) + t₂Star • D := by
      rw [add_smul, add_assoc]
    rw [hexp]
    exact hv.1

/-- Column-image restoration in Remark 2, Case D.2: whenever `X + t₁ • D` is positive definite,
`InColumnImage (X + t₁ • D) D` holds automatically. -/
theorem inColumnImage_add_smul_of_posDef [Fintype n] {X D : Matrix n n ℝ} {t₁ : ℝ}
    (hpd : (X + t₁ • D).PosDef) :
    InColumnImage (X + t₁ • D) D :=
  inColumnImage_of_posDef hpd D

end CaseDTwoStep

/-! ### 4. End-to-end connected PCP primal-dual benchmarks -/

section PcpBenchmarks

/-- Connected `2 × 2` PCP projection step benchmark (`k = 1, n = 2`):
for `A 0 = !![1, 0; 0, 2]`, `C = !![2, 0; 0, 3]`, `b 0 = 1`, at `y = 0` with search direction
`d = ![1]`, the exact maximum SDP step is `t* = 3 / 2`, the first-hit vector `v = ![0, 1]` yields
the linear cut `y 0 ≤ 3 / 2`, and inserting that cut tightens `sdpLpOuterSet` to `{y | y 0 ≤ 3 / 2}`
while preserving `sdpFeasibleSet`. -/
theorem pcpProjectionStep_fin_two_benchmark :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0], ![0, 2]]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 3]]
    let b : Fin 1 → ℝ := ![1]
    let y₀ : Fin 1 → ℝ := 0
    let d : Fin 1 → ℝ := ![1]
    let v : Fin 2 → ℝ := ![0, 1]
    let tStar : ℝ := 3 / 2
    IsSdpProgramFeasible A C ∅ y₀ ∧
      IsMaxSdpStep (pcpSlack A C y₀) (-pcpLinearMap A d) tStar ∧
      IsFirstHitVec (pcpSlack A C y₀) (-pcpLinearMap A d) tStar v ∧
      (∀ y : Fin 1 → ℝ, IsSdpProgramFeasible A C ∅ y → y 0 ≤ 3 / 2) ∧
      (∀ y : Fin 1 → ℝ, y ∈ sdpLpOuterSet A C ∅ {v} ↔ y 0 ≤ 3 / 2) ∧
      (b ⬝ᵥ (y₀ + tStar • d) = 3 / 2) := by
  intro A C b y₀ d v tStar
  have hX0 : pcpSlack A C y₀ = C := pcpSlack_zero A C
  have hD0 : -pcpLinearMap A d = Matrix.of ![![-1, 0], ![0, -2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pcpLinearMap_apply, A, d]
  have hpencil : ∀ t : ℝ,
      pcpSlack A C y₀ + t • (-pcpLinearMap A d) =
        Matrix.of ![![2 - t, 0], ![0, 3 - 2 * t]] := by
    intro t
    rw [hX0, hD0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C] <;> ring
  have hpsd_iff : ∀ t : ℝ,
      (pcpSlack A C y₀ + t • (-pcpLinearMap A d)).PosSemidef ↔ t ≤ 3 / 2 := by
    intro t
    rw [hpencil t]
    constructor
    · intro hpsd
      have h11 : 0 ≤ (![0, (1 : ℝ)]) ⬝ᵥ
          ((Matrix.of ![![2 - t, 0], ![0, 3 - 2 * t]]) *ᵥ ![0, 1]) := by
        simpa using hpsd.dotProduct_mulVec_nonneg ![0, 1]
      simp [dotProduct, mulVec, Fin.sum_univ_two] at h11
      linarith
    · intro ht
      have hdiag : Matrix.of ![![2 - t, 0], ![0, 3 - 2 * t]] =
          diagonal ![2 - t, 3 - 2 * t] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [diagonal]
      rw [hdiag]
      refine PosSemidef.diagonal fun i ↦ ?_
      fin_cases i <;> dsimp <;> linarith
  have hfeas0 : IsSdpProgramFeasible A C ∅ y₀ := by
    refine ⟨?_, ?_⟩
    · rw [← add_zero (pcpSlack A C y₀), ← zero_smul ℝ (-pcpLinearMap A d), hpsd_iff 0]
      norm_num
    · rw [isLinearCutFeasible_iff]
      simp
  have hmax : IsMaxSdpStep (pcpSlack A C y₀) (-pcpLinearMap A d) tStar := by
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [mem_sdpRaySet_iff, hpsd_iff]
    · exact (hpsd_iff t).mp ht
  have hhit : IsFirstHitVec (pcpSlack A C y₀) (-pcpLinearMap A d) tStar v := by
    rw [isFirstHitVec_iff, frobInner_vecMulVec_self, frobInner_vecMulVec_self, hpencil tStar, hD0]
    simp [v, tStar, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num
  have hub : ∀ y : Fin 1 → ℝ, IsSdpProgramFeasible A C ∅ y → y 0 ≤ 3 / 2 := by
    intro y hy
    have hnn : 0 ≤ v ⬝ᵥ (pcpSlack A C y *ᵥ v) := by
      simpa using hy.1.dotProduct_mulVec_nonneg v
    simp [v, pcpSlack_apply, A, C, dotProduct, mulVec, Fin.sum_univ_two] at hnn
    linarith
  have hcut_iff : ∀ y : Fin 1 → ℝ,
      y ∈ sdpLpOuterSet A C ∅ {v} ↔ y 0 ≤ 3 / 2 := by
    intro y
    have hval : v ⬝ᵥ (pcpSlack A C y *ᵥ v) = 3 - 2 * y 0 := by
      simp [v, pcpSlack_apply, A, C, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    simp only [mem_sdpLpOuterSet_iff, isLinearCutFeasible_iff, Set.mem_empty_iff_false,
      false_implies, Set.mem_singleton_iff, forall_eq, isSdpLpCutFeasible_iff,
      frobInner_vecMulVec_self, implies_true, true_and, hval]
    constructor <;> intro h <;> linarith
  have hobj : b ⬝ᵥ (y₀ + tStar • d) = 3 / 2 := by
    simp [b, y₀, d, tStar, dotProduct]
  exact ⟨hfeas0, hmax, hhit, hub, hcut_iff, hobj⟩

/-- End-to-end strong-duality optimality certificate for the `2 × 2` PCP benchmark:
the primal iterate `y* = ![3 / 2]` is SDP-feasible (`pcpSlack A C y* ⪰ 0`), the rank-one dual
matrix `Y* = sumOfOuter (fun _ : Fin 1 ↦ 1 / 2) (fun _ : Fin 1 ↦ ![0, 1])` is dual-feasible
(`IsDualSdpFeasible A b Y*`), and `b ⬝ᵥ y* = frobInner C Y* = 3 / 2`. -/
theorem pcpOptimal_fin_two_benchmark :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0], ![0, 2]]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 3]]
    let b : Fin 1 → ℝ := ![1]
    let yStar : Fin 1 → ℝ := ![3 / 2]
    let YStar : Matrix (Fin 2) (Fin 2) ℝ :=
      sumOfOuter (fun _ : Fin 1 ↦ 1 / 2) (fun _ : Fin 1 ↦ ![0, 1])
    IsSdpProgramFeasible A C ∅ yStar ∧
      IsDualSdpFeasible A b YStar ∧
      b ⬝ᵥ yStar = frobInner C YStar ∧
      b ⬝ᵥ yStar = 3 / 2 := by
  intro A C b yStar YStar
  have hprimal : IsSdpProgramFeasible A C ∅ yStar := by
    refine ⟨?_, by rw [isLinearCutFeasible_iff]; simp⟩
    have hdiag : pcpSlack A C yStar = diagonal ![(1 / 2 : ℝ), 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pcpSlack_apply, A, C, yStar, diagonal]; norm_num
    rw [hdiag]
    refine PosSemidef.diagonal fun i ↦ ?_
    fin_cases i
    · simp
    · simp
  have hdual : IsDualSdpFeasible A b YStar := by
    refine isDualSdpFeasible_sumOfOuter (fun _ ↦ by norm_num) fun i ↦ ?_
    fin_cases i
    simp only [sdpCutVec_apply, frobInner_vecMulVec_self, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    simp [A, b, dotProduct, mulVec, Fin.sum_univ_two]
  have hobj : b ⬝ᵥ yStar = 3 / 2 := by
    simp [b, yStar, dotProduct]
  have hdual_obj : frobInner C YStar = 3 / 2 := by
    dsimp only [YStar]
    rw [frobInner_sumOfOuter_eq_sum_sdpCutRhs]
    simp only [sdpCutRhs_def, frobInner_vecMulVec_self, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    simp [C, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num
  exact ⟨hprimal, hdual, hobj.trans hdual_obj.symm, hobj⟩

end PcpBenchmarks

end Papers.arxiv_2311_09365
