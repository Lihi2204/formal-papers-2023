module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaa Ibrahim, Bruno Salvy, "Positivity
   certificates for linear recurrences", arXiv:2306.05930, https://arxiv.org/abs/2306.05930.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05930.Birkhoff
public import Papers.arxiv_2306_05930.Defs
public import Papers.arxiv_2306_05930.Friedland
public import Papers.arxiv_2306_05930.SpectralReduction

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Algorithm `PositivityProof` and Main Decidability Theorem

Formalizes Section 5 (`main.tex:471-513`) and Theorem `theorem:main` (`main.tex:271-280`) of
Ibrahim and Salvy (2023):
1. Steps 2–5 of Algorithm `PositivityProof`:
   - `orient_rational_change_of_basis` and `exists_oriented_rational_conjugate_pow_pos`
     (Steps 2–3, `main.tex:477-481, 496-499`): Perron orientation of `T ∈ GL_d(ℚ)` so that
     `T A^m T⁻¹ > 0` and `v = T e > 0`.
   - `exists_dyadic_radius_coneC_pos` (Step 4, `main.tex:482, 501-502`): dyadic radius
     `r = 1 + 2^{-k} ∈ ℚ_{>1}` with `C_r(v) = T⁻¹ B_r(v) ⊆ ℝ_{>0}^d`.
   - `exists_coneC_invariant_threshold` (Step 5, `main.tex:483, 504-508`): threshold `K ∈ ℕ`
     such that `A(n+m-1) ⋯ A(n)(C_r(v)) ⊆ C_r(v)` for all `n ≥ K`.
2. Steps 6–9 (`positivitySearch`, with the index `j = i, ..., i + m - 1` repaired from the typo
   `j = K, ..., K + m - 1` at `main.tex:487`), soundness (`positivitySearch_sound_positive`,
   `positivitySearch_sound_nonPositive`), and finite termination for generic initial conditions.
3. **Theorem `theorem:main`** (`main_theorem_generic_decidability` and `main_theorem_rational`,
   `main.tex:271-275`).
4. **Companion-matrix corollary** (`pfinite_companion_pos_eigvec`, `main.tex:278-280`) and the
   counterexample (`step1_nongeneric_pos_counterexample`) to the prose termination-biconditional
   remark at `main.tex:276` when `λ < 0` and `U₀` is non-generic.

## Main definitions

- `Papers.arxiv_2306_05930.PositivityOutcome`
- `Papers.arxiv_2306_05930.positivitySearchFrom`
- `Papers.arxiv_2306_05930.positivitySearch`

## Main results

- `Papers.arxiv_2306_05930.orient_rational_change_of_basis`
- `Papers.arxiv_2306_05930.exists_dyadic_radius_coneC_pos`
- `Papers.arxiv_2306_05930.exists_coneC_invariant_threshold`
- `Papers.arxiv_2306_05930.positivitySearch_sound_positive`
- `Papers.arxiv_2306_05930.positivitySearch_sound_nonPositive`
- `Papers.arxiv_2306_05930.main_theorem_generic_decidability`
- `Papers.arxiv_2306_05930.main_theorem_rational`
- `Papers.arxiv_2306_05930.pfinite_companion_pos_eigvec`
- `Papers.arxiv_2306_05930.step1_nongeneric_pos_counterexample`
-/

public section

namespace Papers.arxiv_2306_05930

open scoped BigOperators
open Filter Matrix Polynomial Topology

/-! ### 1. Auxiliary Linear-Algebra and Continuity Helpers -/

private def negGL {d : ℕ} (T : GL (Fin d) ℚ) : GL (Fin d) ℚ :=
  ⟨-T.val, -(T⁻¹ : GL (Fin d) ℚ).val, by simp, by simp⟩

private theorem castMat_neg {ι κ : Type*} (M : Matrix ι κ ℚ) :
    castMat (-M) = -castMat M := by
  ext i j
  simp [castMat_apply]

private theorem mulVec_pow_of_mulVec_eq_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {e : Fin d → ℝ} {lam : ℝ} (hAe : A *ᵥ e = lam • e) (m : ℕ) :
    A ^ m *ᵥ e = lam ^ m • e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAe, smul_smul,
      mul_comm, pow_succ']

private theorem map_pow_ofReal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    (A ^ m).map Complex.ofReal = (A.map Complex.ofReal) ^ m := by
  induction m with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    simp [Matrix.mul_apply]

private theorem exists_eigenvector_of_prod_sub_smul_eq_zero {d : ℕ}
    (f : Module.End ℂ (Fin d → ℂ)) (L : List ℂ) {z : Fin d → ℂ} (hz : z ≠ 0)
    (hprod : (L.map (fun a ↦ f - a • (1 : Module.End ℂ (Fin d → ℂ)))).prod z = 0) :
    ∃ a ∈ L, ∃ y : Fin d → ℂ, y ≠ 0 ∧ f y = a • y := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_apply_eq_self] at hprod
    exact absurd hprod hz
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp] at hprod
    let y : Fin d → ℂ := (L.map (fun b ↦ f - b • (1 : Module.End ℂ (Fin d → ℂ)))).prod z
    by_cases hy : y = 0
    · obtain ⟨b, hb, w, hw, hfw⟩ := ih hy
      exact ⟨b, List.mem_cons_of_mem a hb, w, hw, hfw⟩
    · refine ⟨a, List.mem_cons_self, y, hy, ?_⟩
      have hsub : f y - a • y = 0 := by
        simpa [y] using hprod
      exact sub_eq_zero.mp hsub

private theorem eigenvalue_pow_bound_of_unique_dominant {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hdom : HasUniqueSimpleDominantEigenvalue A lam) (hlam : 0 < lam)
    {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r) {z : Fin d → ℝ} (hz : z ≠ 0)
    (hAz : A ^ m *ᵥ z = r • z) :
    r ≤ lam ^ m := by
  let AC : Matrix (Fin d) (Fin d) ℂ := A.map Complex.ofReal
  let f : Module.End ℂ (Fin d → ℂ) := AC.toLin'
  let zC : Fin d → ℂ := fun i ↦ (z i : ℂ)
  have hzC : zC ≠ 0 := by
    intro h0
    exact hz (funext fun i ↦ Complex.ofReal_injective (by simpa [zC] using congrFun h0 i))
  have hf_pow : ∀ k : ℕ, (f ^ k) = (AC ^ k).toLin' := by
    intro k
    induction k with
    | zero =>
      ext x i
      simp [f]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext x i
      simp [f]
  have hfz : (f ^ m - (r : ℂ) • (1 : Module.End ℂ (Fin d → ℂ))) zC = 0 := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hf_pow,
      Matrix.toLin'_apply]
    have hmul : AC ^ m *ᵥ zC = (r : ℂ) • zC := by
      rw [← map_pow_ofReal]
      ext i
      have hi := congrFun hAz i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        zC] at hi ⊢
      rw [← Complex.ofReal_mul, ← hi]
      simp
    rw [hmul, sub_self]
  let p : ℂ[X] := X ^ m - C (r : ℂ)
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C (r : ℂ) (Nat.pos_iff_ne_zero.mp hm)
  have hp_eq : p = (p.roots.map (fun a ↦ X - C a)).prod :=
    (IsAlgClosed.splits p).eq_prod_roots_of_monic hp_monic
  obtain ⟨L, hL⟩ := Quotient.exists_rep p.roots
  have hp_list : p = (L.map (fun a ↦ X - C a)).prod := by
    rw [hp_eq, ← hL]
    change (Multiset.map (fun a ↦ X - C a) (L : Multiset ℂ)).prod = _
    rw [Multiset.map_coe, Multiset.prod_coe]
  have haeval_p : Polynomial.aeval f p = f ^ m - (r : ℂ) • (1 : Module.End ℂ (Fin d → ℂ)) := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have haeval_prod : Polynomial.aeval f (L.map (fun a ↦ X - C a)).prod =
      (L.map (fun a ↦ f - a • (1 : Module.End ℂ (Fin d → ℂ)))).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    ext a
    simp [Algebra.algebraMap_eq_smul_one]
  have hprod_z : (L.map (fun a ↦ f - a • (1 : Module.End ℂ (Fin d → ℂ)))).prod zC = 0 := by
    rw [← haeval_prod, ← hp_list, haeval_p]
    exact hfz
  obtain ⟨a, haL, y, hy_ne, hfy⟩ := exists_eigenvector_of_prod_sub_smul_eq_zero f L hzC hprod_z
  have ha_mem : a ∈ p.roots := by
    rw [← hL]
    exact Multiset.mem_coe.mpr haL
  have ha_root : p.IsRoot a := (Polynomial.mem_roots hp_monic.ne_zero).mp ha_mem
  have ha_pow : a ^ m = (r : ℂ) := by
    have h0 : a ^ m - (r : ℂ) = 0 := by simpa [p, Polynomial.IsRoot] using ha_root
    exact sub_eq_zero.mp h0
  have ha_char : AC.charpoly.IsRoot a := by
    rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by simpa [Module.End.mem_eigenspace_iff, f] using hfy, hy_ne⟩
  have ha_norm : ‖a‖ ≤ lam := by
    by_cases hEq : a = (lam : ℂ)
    · rw [hEq, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hlam)]
    · have hlt := hdom.norm_lt ha_char hEq
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hlam)] at hlt
      exact le_of_lt hlt
  have hr_eq : r = ‖a‖ ^ m := by
    have hnorm := congrArg norm ha_pow
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)] at hnorm
    exact hnorm.symm
  rw [hr_eq]
  exact pow_le_pow_left₀ (norm_nonneg a) ha_norm m

private theorem tendsto_finset_sum_alg {ι α 𝕜 : Type*} [TopologicalSpace 𝕜] [AddCommMonoid 𝕜]
    [ContinuousAdd 𝕜] {l : Filter α} (s : Finset ι) (f : ι → α → 𝕜) (a : ι → 𝕜)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem tendsto_conj_mat {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℝ)
    {M : ℕ → Matrix (Fin d) (Fin d) ℝ} {M_lim : Matrix (Fin d) (Fin d) ℝ}
    (hlim : Tendsto M atTop (𝓝 M_lim)) :
    Tendsto (fun n ↦ P * M n * Q) atTop (𝓝 (P * M_lim * Q)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  refine tendsto_finset_sum_alg Finset.univ _ _ fun k _ ↦ ?_
  refine (tendsto_finset_sum_alg Finset.univ _ _ fun l _ ↦ ?_).mul tendsto_const_nhds
  exact tendsto_const_nhds.mul ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) l)) k)

private theorem castMat_inv_mul_self {d : ℕ} (T : GL (Fin d) ℚ) :
    castMat (T⁻¹ : GL (Fin d) ℚ).val * castMat T.val = 1 := by
  rw [← castMat_mul, Units.inv_mul T, castMat_one]

private theorem castMat_mul_inv_self {d : ℕ} (T : GL (Fin d) ℚ) :
    castMat T.val * castMat (T⁻¹ : GL (Fin d) ℚ).val = 1 := by
  rw [← castMat_mul, Units.mul_inv T, castMat_one]

/-! ### 2. Algorithm `PositivityProof`: Steps 2–5 (`main.tex:477-483, 496-508`) -/

/-- **Step 3 of Algorithm `PositivityProof` (`main.tex:480-481, 499`)**: if `T ∈ GL_d(ℚ)` and
`m > 0` satisfy `T A^m T⁻¹ > 0`, where `A` has unique simple dominant eigenvalue `lam > 0` and
positive eigenvector `e > 0`, then `T e` is a nonzero multiple of the Perron eigenvector of
`T A^m T⁻¹`; replacing `T` by `-T` if needed yields `T' ∈ GL_d(ℚ)` with both
`T' A^m T'⁻¹ > 0` and `T' e > 0`. -/
theorem orient_rational_change_of_basis {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} {e : Fin d → ℝ}
    (hdom : HasUniqueSimpleDominantEigenvalue A lam) (hlam : 0 < lam)
    (he : VecPos e) (he_eig : A *ᵥ e = lam • e)
    (T : GL (Fin d) ℚ) {m : ℕ} (hm : 0 < m)
    (hpos : MatPos (castMat T.val * A ^ m * castMat (T⁻¹ : GL (Fin d) ℚ).val)) :
    ∃ T' : GL (Fin d) ℚ,
      MatPos (castMat T'.val * A ^ m * castMat (T'⁻¹ : GL (Fin d) ℚ).val) ∧
      VecPos (castMat T'.val *ᵥ e) := by
  let Tℝ : Matrix (Fin d) (Fin d) ℝ := castMat T.val
  let Tinvℝ : Matrix (Fin d) (Fin d) ℝ := castMat (T⁻¹ : GL (Fin d) ℚ).val
  have hLT : Tinvℝ * Tℝ = 1 := castMat_inv_mul_self T
  have hRT : Tℝ * Tinvℝ = 1 := castMat_mul_inv_self T
  let M : Matrix (Fin d) (Fin d) ℝ := Tℝ * A ^ m * Tinvℝ
  obtain ⟨r, hr_pos, v, hv_pos, hMv⟩ := Matrix.exists_mulVec_eq_smul_of_pos hpos.apply
  have hMTe : M *ᵥ (Tℝ *ᵥ e) = lam ^ m • (Tℝ *ᵥ e) := by
    calc M *ᵥ (Tℝ *ᵥ e)
        = (Tℝ * A ^ m * (Tinvℝ * Tℝ)) *ᵥ e := by
            simp only [M, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Tℝ *ᵥ (A ^ m *ᵥ e) := by
            rw [hLT, mul_one, ← Matrix.mulVec_mulVec]
      _ = lam ^ m • (Tℝ *ᵥ e) := by
            rw [mulVec_pow_of_mulVec_eq_smul he_eig m, Matrix.mulVec_smul]
  have hTe_ne : Tℝ *ᵥ e ≠ 0 := by
    intro h0
    have h1 : Tinvℝ *ᵥ (Tℝ *ᵥ e) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hLT, Matrix.one_mulVec] at h1
    have he0 : 0 < e 0 := he.apply 0
    rw [h1, Pi.zero_apply] at he0
    exact lt_irrefl 0 he0
  have hlam_le_r : lam ^ m ≤ r := by
    let zC : Fin d → ℂ := fun i ↦ ((Tℝ *ᵥ e) i : ℂ)
    have hzC_ne : zC ≠ 0 := by
      intro h0
      exact hTe_ne (funext fun i ↦ Complex.ofReal_injective (by simpa [zC] using congrFun h0 i))
    have hMzC : M.map Complex.ofReal *ᵥ zC = ((lam ^ m : ℝ) : ℂ) • zC := by
      ext i
      have hi := congrFun hMTe i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        zC] at hi ⊢
      rw [← Complex.ofReal_mul, ← hi]
      simp
    have hle := Matrix.norm_le_of_mulVec_le_smul (fun i j ↦ le_of_lt (hpos.apply i j))
      hv_pos (le_of_eq hMv) hzC_ne hMzC
    rwa [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (le_of_lt hlam) m)] at hle
  have hr_le_lam : r ≤ lam ^ m := by
    let z : Fin d → ℝ := Tinvℝ *ᵥ v
    have hz_ne : z ≠ 0 := by
      intro h0
      have h1 : Tℝ *ᵥ z = 0 := by rw [h0, Matrix.mulVec_zero]
      dsimp only [z] at h1
      rw [Matrix.mulVec_mulVec, hRT, Matrix.one_mulVec] at h1
      have hv0 : 0 < v 0 := hv_pos 0
      rw [h1, Pi.zero_apply] at hv0
      exact lt_irrefl 0 hv0
    have hAz : A ^ m *ᵥ z = r • z := by
      have h1 : Tinvℝ *ᵥ (M *ᵥ v) = r • z := by
        rw [hMv, Matrix.mulVec_smul]
      calc A ^ m *ᵥ z = ((Tinvℝ * Tℝ) * A ^ m) *ᵥ (Tinvℝ *ᵥ v) := by rw [hLT, one_mul]
        _ = Tinvℝ *ᵥ (M *ᵥ v) := by simp only [M, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = r • z := h1
    exact eigenvalue_pow_bound_of_unique_dominant hdom hlam hm hr_pos hz_ne hAz
  have hr_eq : r = lam ^ m := le_antisymm hr_le_lam hlam_le_r
  rw [← hr_eq] at hMTe
  obtain ⟨c, hc_eq⟩ := Matrix.exists_eq_smul_of_mulVec_eq_smul hpos.apply hv_pos hMv hMTe
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc_eq
    exact hTe_ne hc_eq
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · refine ⟨negGL T, ?_, ?_⟩
    · have hmat : castMat (negGL T).val * A ^ m * castMat ((negGL T)⁻¹ : GL (Fin d) ℚ).val =
          M := by
        change castMat (-T.val) * A ^ m * castMat (-(T⁻¹ : GL (Fin d) ℚ).val) = M
        rw [castMat_neg, castMat_neg, neg_mul, neg_mul, mul_neg, neg_neg]
      rw [hmat]
      exact hpos
    · have hvec : castMat (negGL T).val *ᵥ e = (-c) • v := by
        change castMat (-T.val) *ᵥ e = (-c) • v
        rw [castMat_neg, Matrix.neg_mulVec, hc_eq, neg_smul]
      rw [hvec]
      exact (vecPos_iff.mpr hv_pos).smul (neg_pos.mpr hc_neg)
  · refine ⟨T, hpos, ?_⟩
    rw [show castMat T.val *ᵥ e = c • v from hc_eq]
    exact (vecPos_iff.mpr hv_pos).smul hc_pos

/-- Combined Steps 2–3 of Algorithm `PositivityProof` (`main.tex:477-481`): produces `T ∈ GL_d(ℚ)`
and `m > 0` with both `T A^m T⁻¹ > 0` and `T e > 0`. -/
theorem exists_oriented_rational_conjugate_pow_pos {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ} {e : Fin d → ℝ}
    (hdom : HasUniqueSimpleDominantEigenvalue A lam) (hlam : 0 < lam)
    (he : VecPos e) (he_eig : A *ᵥ e = lam • e) :
    ∃ (T : GL (Fin d) ℚ) (m : ℕ), 0 < m ∧
      MatPos (castMat T.val * A ^ m * castMat (T⁻¹ : GL (Fin d) ℚ).val) ∧
      VecPos (castMat T.val *ᵥ e) := by
  obtain ⟨T₀, m, hm, hpos⟩ := exists_rational_conjugate_pow_pos A lam hdom hlam
  obtain ⟨T, hT_pos, hTe⟩ := orient_rational_change_of_basis hdom hlam he he_eig T₀ hm hpos
  exact ⟨T, m, hm, hT_pos, hTe⟩

/-- **Step 4 of Algorithm `PositivityProof` (`main.tex:482, 501-502`)**: by continuity of `T⁻¹`,
halving `r - 1` starting from `r = 2` (dyadic radius `r = 1 + 2^{-k} > 1`) yields a rational
radius `r > 1` such that `C_r(T e) = T⁻¹ B_r(T e) ⊆ ℝ_{>0}^d`. -/
theorem exists_dyadic_radius_coneC_pos {d : ℕ} [NeZero d]
    (T : GL (Fin d) ℚ) {e : Fin d → ℝ} (he : VecPos e) (hv : VecPos (castMat T.val *ᵥ e)) :
    ∃ k : ℕ,
      let r : ℚ := 1 + (1 / 2 : ℚ) ^ k
      1 < r ∧
      coneC (castMat (T⁻¹ : GL (Fin d) ℚ).val) (castRadius (r : WithTop ℚ))
        (castMat T.val *ᵥ e) ⊆ {x | VecPos x} := by
  let Tℝ : Matrix (Fin d) (Fin d) ℝ := castMat T.val
  let Tinvℝ : Matrix (Fin d) (Fin d) ℝ := castMat (T⁻¹ : GL (Fin d) ℚ).val
  have hLT : Tinvℝ * Tℝ = 1 := castMat_inv_mul_self T
  let v : Fin d → ℝ := Tℝ *ᵥ e
  have hTinv_v : Tinvℝ *ᵥ v = e := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, hLT, Matrix.one_mulVec]
  by_cases hd : 2 ≤ d
  · have hhalf : Tendsto (fun k : ℕ ↦ (1 : ℝ) + (1 / 2 : ℝ) ^ k) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using tendsto_const_nhds.add h0
    have hgen_ev : ∀ S : coneBGenIndex d,
        ∀ᶠ k : ℕ in atTop, VecPos (Tinvℝ *ᵥ coneBGen (1 + (1 / 2 : ℝ) ^ k) v S) := by
      intro S
      have hgen_tend : Tendsto (fun k : ℕ ↦ coneBGen (1 + (1 / 2 : ℝ) ^ k) v S) atTop (𝓝 v) := by
        refine tendsto_pi_nhds.mpr fun i ↦ ?_
        simp only [coneBGen_apply]
        split_ifs
        · simpa using hhalf.mul_const (v i)
        · exact tendsto_const_nhds
      have hmul_tend : Tendsto (fun k : ℕ ↦ Tinvℝ *ᵥ coneBGen (1 + (1 / 2 : ℝ) ^ k) v S)
          atTop (𝓝 e) := by
        rw [← hTinv_v]
        exact (Continuous.matrix_mulVec continuous_const continuous_id |>.tendsto v).comp hgen_tend
      exact hmul_tend.eventually (isOpen_vecPos.mem_nhds he)
    have hall : ∀ᶠ k : ℕ in atTop,
        ∀ S : coneBGenIndex d, VecPos (Tinvℝ *ᵥ coneBGen (1 + (1 / 2 : ℝ) ^ k) v S) :=
      Filter.eventually_all.mpr hgen_ev
    obtain ⟨k, hk⟩ := hall.exists
    refine ⟨k, ?_, ?_⟩
    · have hpow : (0 : ℚ) < (1 / 2 : ℚ) ^ k := by positivity
      linarith
    · have hrad : castRadius ((1 + (1 / 2 : ℚ) ^ k : ℚ) : WithTop ℚ) =
          ((1 + (1 / 2 : ℝ) ^ k : ℝ) : WithTop ℝ) := by
        rw [castRadius_coe]
        push_cast
        rfl
      have hrℝ : (1 : ℝ) < 1 + (1 / 2 : ℝ) ^ k := by
        have : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
        linarith
      rw [hrad]
      exact (coneC_subset_vecPos_iff_generators hd hrℝ hv Tinvℝ).mpr hk
  · have hd1 : d = 1 := by
      have hpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
      omega
    refine ⟨0, by norm_num, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_coneC_iff.mp hx
    change VecPos (Tinvℝ *ᵥ y)
    rw [vecPos_iff]
    intro i
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    have hmul_eq : ∀ u : Fin d → ℝ, (Tinvℝ *ᵥ u) 0 = Tinvℝ 0 0 * u 0 := fun u ↦ by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (0 : Fin d)]
      · intro j _ hj; exfalso; exact hj (Fin.ext (by omega))
      · intro h; exact absurd (Finset.mem_univ 0) h
    have he0 : 0 < Tinvℝ 0 0 * v 0 := by
      rw [← hmul_eq v, hTinv_v]
      exact he.apply 0
    have hTinv00 : 0 < Tinvℝ 0 0 := (mul_pos_iff_of_pos_right (hv.apply 0)).mp he0
    rw [hmul_eq y]
    rw [castRadius_coe] at hy
    exact mul_pos hTinv00 (((mem_coneB_coe.mp hy).1).apply 0)

/-- **Step 5 of Algorithm `PositivityProof` (`main.tex:483, 504-508`)**: by Theorem `thm:key`,
there exists a threshold `K ∈ ℕ` such that for all `n ≥ K`, the `m`-step product
`A(n+m-1) ⋯ A(n)` maps `C_r(T e)` into itself. -/
theorem exists_coneC_invariant_threshold {d : ℕ} [NeZero d]
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {A_lim : Matrix (Fin d) (Fin d) ℝ}
    {lam : ℝ} {e : Fin d → ℝ}
    (hlim : IsPoincareType A A_lim) (he_eig : A_lim *ᵥ e = lam • e)
    (T : GL (Fin d) ℚ) {m : ℕ}
    (hpos : MatPos (castMat T.val * A_lim ^ m * castMat (T⁻¹ : GL (Fin d) ℚ).val))
    (hv : VecPos (castMat T.val *ᵥ e)) {r : ℚ} (hr : 1 < r) :
    ∃ K : ℕ, ∀ n ≥ K,
      ∀ x ∈ coneC (castMat (T⁻¹ : GL (Fin d) ℚ).val) (castRadius (r : WithTop ℚ))
        (castMat T.val *ᵥ e),
        matStepProd A n m *ᵥ x ∈
          coneC (castMat (T⁻¹ : GL (Fin d) ℚ).val) (castRadius (r : WithTop ℚ))
            (castMat T.val *ᵥ e) := by
  let Tℝ : Matrix (Fin d) (Fin d) ℝ := castMat T.val
  let Tinvℝ : Matrix (Fin d) (Fin d) ℝ := castMat (T⁻¹ : GL (Fin d) ℚ).val
  have hLT : Tinvℝ * Tℝ = 1 := castMat_inv_mul_self T
  let B : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n ↦ Tℝ * matStepProd A n m * Tinvℝ
  let B_lim : Matrix (Fin d) (Fin d) ℝ := Tℝ * A_lim ^ m * Tinvℝ
  have hB_lim : IsPoincareType B B_lim :=
    isPoincareType_iff.mpr (tendsto_conj_mat Tℝ Tinvℝ (hlim.tendsto_matStepProd m))
  have hBv : B_lim *ᵥ (Tℝ *ᵥ e) = lam ^ m • (Tℝ *ᵥ e) := by
    calc B_lim *ᵥ (Tℝ *ᵥ e)
        = (Tℝ * A_lim ^ m * (Tinvℝ * Tℝ)) *ᵥ e := by
            simp only [B_lim, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Tℝ *ᵥ (A_lim ^ m *ᵥ e) := by
            rw [hLT, mul_one, ← Matrix.mulVec_mulVec]
      _ = lam ^ m • (Tℝ *ᵥ e) := by
            rw [mulVec_pow_of_mulVec_eq_smul he_eig m, Matrix.mulVec_smul]
  have hrℝ : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨K, hK⟩ := eventually_mapsTo_coneB hB_lim hpos hv hBv hrℝ
  refine ⟨K, fun n hn x hx ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_coneC_iff.mp hx
  rw [castRadius_coe] at hy
  rw [mem_coneC_iff, castRadius_coe]
  refine ⟨B n *ᵥ y, hK n hn y hy, ?_⟩
  calc Tinvℝ *ᵥ (B n *ᵥ y)
      = ((Tinvℝ * Tℝ) * matStepProd A n m * Tinvℝ) *ᵥ y := by
          simp only [B, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = matStepProd A n m *ᵥ (Tinvℝ *ᵥ y) := by
          rw [hLT, one_mul, Matrix.mulVec_mulVec]

/-! ### 3. Algorithm `PositivityProof`: Steps 6–9 Search, Soundness & Termination -/

/-- Return type of Algorithm `PositivityProof` (`main.tex:474`): either a verified positivity
certificate `(T, r, N, m)` or a `nonPositive` verdict. -/
inductive PositivityOutcome (d : ℕ) where
  | positive (cert : PositivityCertificate d)
  | nonPositive

/-- Bounded execution of the search loop in Steps 7–9 of Algorithm `PositivityProof`
(`main.tex:485-488`, with the corrected range `j = i, ..., i + m - 1` at line 487).
Returns `none` if the loop does not halt within `fuel` iterations starting from index `i`. -/
noncomputable def positivitySearchFrom {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (U₀ : Fin d → ℝ) (T : GL (Fin d) ℚ) (m : ℕ) (hm : 0 < m)
    (r : ℚ) (hr : 1 < r) (v : Fin d → ℝ) : ℕ → ℕ → Option (PositivityOutcome d)
  | 0, _ => none
  | fuel + 1, i => by
    classical
    exact if ¬ VecNonneg (matRecSeq A U₀ i) then
      some .nonPositive
    else if ∀ j < m,
        castMat T.val *ᵥ matRecSeq A U₀ (i + j) ∈ coneB (castRadius (r : WithTop ℚ)) v then
      some (.positive ⟨T, (r : WithTop ℚ), WithTop.coe_lt_coe.mpr hr, i, m, hm⟩)
    else
      positivitySearchFrom A U₀ T m hm r hr v fuel (i + 1)

/-- Steps 6–9 of Algorithm `PositivityProof` (`main.tex:484-488`): first checks `U_0, ..., U_K ≥ 0`,
then searches `i = K, K + 1, ...` for either a negative coordinate or `m` consecutive terms
entering `C_r(v)` (`T U_{i+j} ∈ B_r(v)` for `0 ≤ j < m`). -/
noncomputable def positivitySearch {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (U₀ : Fin d → ℝ) (T : GL (Fin d) ℚ) (m : ℕ) (hm : 0 < m)
    (r : ℚ) (hr : 1 < r) (v : Fin d → ℝ) (K fuel : ℕ) : Option (PositivityOutcome d) := by
  classical
  exact if ∀ i ≤ K, VecNonneg (matRecSeq A U₀ i) then
    positivitySearchFrom A U₀ T m hm r hr v fuel K
  else
    some .nonPositive

private theorem positivitySearchFrom_sound_positive {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {A_lim : Matrix (Fin d) (Fin d) ℝ}
    {U₀ : Fin d → ℝ} {lam : ℝ} {e : Fin d → ℝ}
    (hlam : 0 < lam) (he : VecPos e) (he_eig : A_lim *ᵥ e = lam • e)
    (T : GL (Fin d) ℚ) (m : ℕ) (hm : 0 < m) (r : ℚ) (hr : 1 < r)
    (hv : VecPos (castMat T.val *ᵥ e))
    (hconeC : coneC (castMat (T⁻¹ : GL (Fin d) ℚ).val) (castRadius (r : WithTop ℚ))
      (castMat T.val *ᵥ e) ⊆ {x | VecPos x})
    {K : ℕ}
    (hstep : ∀ n ≥ K,
      ∀ x ∈ coneC (castMat (T⁻¹ : GL (Fin d) ℚ).val) (castRadius (r : WithTop ℚ))
        (castMat T.val *ᵥ e),
        matStepProd A n m *ᵥ x ∈
          coneC (castMat (T⁻¹ : GL (Fin d) ℚ).val) (castRadius (r : WithTop ℚ))
            (castMat T.val *ᵥ e)) :
    ∀ (fuel i : ℕ) (cert : PositivityCertificate d),
      K ≤ i →
      (∀ n < i, VecNonneg (matRecSeq A U₀ n)) →
      positivitySearchFrom A U₀ T m hm r hr (castMat T.val *ᵥ e) fuel i = some (.positive cert) →
      IsValidCertificate A A_lim U₀ lam e cert := by
  intro fuel
  induction fuel with
  | zero =>
    intro i cert _ _ h
    simp [positivitySearchFrom] at h
  | succ fuel ih =>
    intro i cert hKi hpre h
    rw [positivitySearchFrom] at h
    by_cases hneg : ¬ VecNonneg (matRecSeq A U₀ i)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hneg)] at h
      cases h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hneg)] at h
      have hnn_i : VecNonneg (matRecSeq A U₀ i) := not_not.mp hneg
      by_cases hmem : ∀ j < m,
          castMat T.val *ᵥ matRecSeq A U₀ (i + j) ∈
            coneB (castRadius (r : WithTop ℚ)) (castMat T.val *ᵥ e)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)] at h
        injection h with hcert
        injection hcert with hcert
        subst hcert
        have hLT : castMat (T⁻¹ : GL (Fin d) ℚ).val * castMat T.val = 1 := by
          rw [← castMat_mul, Units.inv_mul T, castMat_one]
        refine ⟨hlam, he_eig, he, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [PositivityCertificate.matReal_eq_castMat] using hv
        · simpa only [PositivityCertificate.invMatReal_eq_castMat,
            PositivityCertificate.radiusReal_eq_castRadius,
            PositivityCertificate.matReal_eq_castMat] using hconeC
        · intro n hn
          rcases lt_or_eq_of_le hn with hlt | rfl
          · exact hpre n hlt
          · exact hnn_i
        · intro j hj
          rw [PositivityCertificate.invMatReal_eq_castMat,
            PositivityCertificate.radiusReal_eq_castRadius,
            PositivityCertificate.matReal_eq_castMat, mem_coneC_iff]
          refine ⟨castMat T.val *ᵥ matRecSeq A U₀ (i + j), hmem j hj, ?_⟩
          rw [Matrix.mulVec_mulVec, hLT, Matrix.one_mulVec]
        · intro n hn x hx
          rw [PositivityCertificate.invMatReal_eq_castMat,
            PositivityCertificate.radiusReal_eq_castRadius,
            PositivityCertificate.matReal_eq_castMat] at hx ⊢
          exact hstep n (le_trans hKi hn) x hx
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hmem)] at h
        refine ih (i + 1) cert (by omega) ?_ h
        intro n hn
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | rfl
        · exact hpre n hlt
        · exact hnn_i

/-- Soundness of `positivitySearch` when it returns `.positive cert`: `cert` is a valid
positivity certificate, proving `U_n ≥ 0` for all `n` and `U_n > 0` for all `n ≥ cert.N`. -/
theorem positivitySearch_sound_positive {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {A_lim : Matrix (Fin d) (Fin d) ℝ}
    {U₀ : Fin d → ℝ} {lam : ℝ} {e : Fin d → ℝ}
    (hlam : 0 < lam) (he : VecPos e) (he_eig : A_lim *ᵥ e = lam • e)
    (T : GL (Fin d) ℚ) (m : ℕ) (hm : 0 < m) (r : ℚ) (hr : 1 < r)
    (hv : VecPos (castMat T.val *ᵥ e))
    (hconeC : coneC (castMat (T⁻¹ : GL (Fin d) ℚ).val) (castRadius (r : WithTop ℚ))
      (castMat T.val *ᵥ e) ⊆ {x | VecPos x})
    {K fuel : ℕ}
    (hstep : ∀ n ≥ K,
      ∀ x ∈ coneC (castMat (T⁻¹ : GL (Fin d) ℚ).val) (castRadius (r : WithTop ℚ))
        (castMat T.val *ᵥ e),
        matStepProd A n m *ᵥ x ∈
          coneC (castMat (T⁻¹ : GL (Fin d) ℚ).val) (castRadius (r : WithTop ℚ))
            (castMat T.val *ᵥ e))
    {cert : PositivityCertificate d}
    (hres : positivitySearch A U₀ T m hm r hr (castMat T.val *ᵥ e) K fuel =
      some (.positive cert)) :
    IsValidCertificate A A_lim U₀ lam e cert := by
  simp only [positivitySearch] at hres
  split_ifs at hres with hall
  · exact positivitySearchFrom_sound_positive hlam he he_eig T m hm r hr hv hconeC hstep
      fuel K cert le_rfl (fun n hn ↦ hall n (le_of_lt hn)) hres
  · cases hres

private theorem positivitySearchFrom_sound_nonPositive {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {U₀ : Fin d → ℝ}
    (T : GL (Fin d) ℚ) (m : ℕ) (hm : 0 < m) (r : ℚ) (hr : 1 < r) (v : Fin d → ℝ) :
    ∀ (fuel i : ℕ),
      positivitySearchFrom A U₀ T m hm r hr v fuel i = some .nonPositive →
      ∃ n : ℕ, ¬ VecNonneg (matRecSeq A U₀ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i h
    simp [positivitySearchFrom] at h
  | succ fuel ih =>
    intro i h
    rw [positivitySearchFrom] at h
    by_cases hneg : ¬ VecNonneg (matRecSeq A U₀ i)
    · exact ⟨i, hneg⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hneg)] at h
      by_cases hmem : ∀ j < m,
          castMat T.val *ᵥ matRecSeq A U₀ (i + j) ∈ coneB (castRadius (r : WithTop ℚ)) v
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)] at h
        cases h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hmem)] at h
        exact ih (i + 1) h

/-- Soundness of `positivitySearch` when it returns `.nonPositive`: some `U_n` has a negative
coordinate. -/
theorem positivitySearch_sound_nonPositive {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {U₀ : Fin d → ℝ}
    (T : GL (Fin d) ℚ) (m : ℕ) (hm : 0 < m) (r : ℚ) (hr : 1 < r) (v : Fin d → ℝ)
    {K fuel : ℕ}
    (hres : positivitySearch A U₀ T m hm r hr v K fuel = some .nonPositive) :
    ∃ n : ℕ, ¬ VecNonneg (matRecSeq A U₀ n) := by
  simp only [positivitySearch] at hres
  split_ifs at hres with hall
  · exact positivitySearchFrom_sound_nonPositive T m hm r hr v fuel K hres
  · push Not at hall
    obtain ⟨i, _, hi⟩ := hall
    exact ⟨i, hi⟩

private theorem positivitySearchFrom_terminates_of_neg {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {U₀ : Fin d → ℝ}
    (T : GL (Fin d) ℚ) (m : ℕ) (hm : 0 < m) (r : ℚ) (hr : 1 < r) (v : Fin d → ℝ) :
    ∀ (k i : ℕ),
      ¬ VecNonneg (matRecSeq A U₀ (i + k)) →
      ∃ out : PositivityOutcome d,
        positivitySearchFrom A U₀ T m hm r hr v (k + 1) i = some out := by
  intro k
  induction k with
  | zero =>
    intro i hneg
    simp only [add_zero] at hneg
    refine ⟨.nonPositive, ?_⟩
    rw [positivitySearchFrom, ite_eq_left_of_eq_true _ _ (eq_true hneg)]
  | succ k ih =>
    intro i hneg
    rw [positivitySearchFrom]
    by_cases h1 : ¬ VecNonneg (matRecSeq A U₀ i)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      exact ⟨.nonPositive, rfl⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      by_cases h2 : ∀ j < m,
          castMat T.val *ᵥ matRecSeq A U₀ (i + j) ∈ coneB (castRadius (r : WithTop ℚ)) v
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
        exact ⟨.positive ⟨T, (r : WithTop ℚ), WithTop.coe_lt_coe.mpr hr, i, m, hm⟩, rfl⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        have hneg' : ¬ VecNonneg (matRecSeq A U₀ ((i + 1) + k)) := by
          rwa [show (i + 1) + k = i + (k + 1) by omega]
        exact ih (i + 1) hneg'

private theorem positivitySearchFrom_terminates_of_cone {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {U₀ : Fin d → ℝ}
    (T : GL (Fin d) ℚ) (m : ℕ) (hm : 0 < m) (r : ℚ) (hr : 1 < r) (v : Fin d → ℝ) :
    ∀ (k i : ℕ),
      (∀ n : ℕ, VecNonneg (matRecSeq A U₀ n)) →
      (∀ j < m, castMat T.val *ᵥ matRecSeq A U₀ (i + k + j) ∈
        coneB (castRadius (r : WithTop ℚ)) v) →
      ∃ cert : PositivityCertificate d,
        positivitySearchFrom A U₀ T m hm r hr v (k + 1) i = some (.positive cert) := by
  intro k
  induction k with
  | zero =>
    intro i hnn hmem
    simp only [add_zero] at hmem
    refine ⟨⟨T, (r : WithTop ℚ), WithTop.coe_lt_coe.mpr hr, i, m, hm⟩, ?_⟩
    rw [positivitySearchFrom, ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr (hnn i))),
      ite_eq_left_of_eq_true _ _ (eq_true hmem)]
  | succ k ih =>
    intro i hnn hmem
    rw [positivitySearchFrom, ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr (hnn i)))]
    by_cases hnow : ∀ j < m,
        castMat T.val *ᵥ matRecSeq A U₀ (i + j) ∈ coneB (castRadius (r : WithTop ℚ)) v
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnow)]
      exact ⟨⟨T, (r : WithTop ℚ), WithTop.coe_lt_coe.mpr hr, i, m, hm⟩, rfl⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hnow)]
      have hmem' : ∀ j < m,
          castMat T.val *ᵥ matRecSeq A U₀ ((i + 1) + k + j) ∈
            coneB (castRadius (r : WithTop ℚ)) v := by
        intro j hj
        rw [show (i + 1) + k + j = i + (k + 1) + j by omega]
        exact hmem j hj
      exact ih (i + 1) hnn hmem'

/-! ### 4. Main Theorem (`theorem:main`, `main.tex:271-275, 492-513`) -/

/-- **Main Theorem (`theorem:main`, `main.tex:271-275, 492-513`)**:
Let `A(n) ∈ GL_d(ℝ)` be a matrix recurrence of Poincaré type tending to `A_lim`, which has a unique
simple dominant eigenvalue `lam` and a corresponding positive eigenvector `e > 0`. Then there
exists a nonzero Friedland vector `w ∈ ℝ^d` such that for every generic initial condition `U₀`
(`w ⬝ᵥ U₀ ≠ 0`):
1. `(∀ n, U_n ≥ 0) ↔ ∃ cert, IsValidCertificate A A_lim U₀ lam e cert`;
2. either `∃ n, U_n ≱ 0` or `∃ cert, IsValidCertificate A A_lim U₀ lam e cert`;
3. when `lam < 0`, every generic `U₀` satisfies `∃ n, U_n ≱ 0` (justifying Step 1);
4. when `lam > 0`, there exist Steps 2–5 parameters `(T, m, r, K)` (independent of `U₀`) such that
   Algorithm `PositivityProof`'s search loop (`positivitySearch`) terminates in finitely many steps
   for every generic `U₀`, returning `.positive cert` with a valid certificate iff `∀ n, U_n ≥ 0`,
   and `.nonPositive` with a negative-term witness otherwise. -/
theorem main_theorem_generic_decidability {d : ℕ} [NeZero d]
    {A : ℕ → Matrix (Fin d) (Fin d) ℝ} {A_lim : Matrix (Fin d) (Fin d) ℝ}
    {lam : ℝ} {e : Fin d → ℝ}
    (hunit : ∀ n, IsUnit (A n)) (hlim : IsPoincareType A A_lim)
    (hdom : HasUniqueSimpleDominantEigenvalue A_lim lam)
    (he : VecPos e) (he_eig : A_lim *ᵥ e = lam • e) :
    ∃ w : Fin d → ℝ, w ≠ 0 ∧
      (∀ U₀ : Fin d → ℝ, w ⬝ᵥ U₀ ≠ 0 →
        ((∀ n : ℕ, VecNonneg (matRecSeq A U₀ n)) ↔
          ∃ cert : PositivityCertificate d, IsValidCertificate A A_lim U₀ lam e cert) ∧
        ((∃ n : ℕ, ¬ VecNonneg (matRecSeq A U₀ n)) ∨
          ∃ cert : PositivityCertificate d, IsValidCertificate A A_lim U₀ lam e cert)) ∧
      (lam < 0 → ∀ U₀ : Fin d → ℝ, w ⬝ᵥ U₀ ≠ 0 →
        ∃ n : ℕ, ¬ VecNonneg (matRecSeq A U₀ n)) ∧
      (0 < lam →
        ∃ (T : GL (Fin d) ℚ) (m : ℕ) (hm : 0 < m) (r : ℚ) (hr : 1 < r) (K : ℕ),
          ∀ U₀ : Fin d → ℝ, w ⬝ᵥ U₀ ≠ 0 →
            ∃ (fuel : ℕ) (out : PositivityOutcome d),
              positivitySearch A U₀ T m hm r hr (castMat T.val *ᵥ e) K fuel = some out ∧
              (match out with
              | .positive cert => IsValidCertificate A A_lim U₀ lam e cert
              | .nonPositive => ∃ n : ℕ, ¬ VecNonneg (matRecSeq A U₀ n))) := by
  have he_ne : e ≠ 0 := by
    intro h0
    have hpos0 := he.apply 0
    rw [h0, Pi.zero_apply] at hpos0
    exact lt_irrefl 0 hpos0
  let N := matrixMaxSeminorm ℝ d
  have hN : ∀ M, N M = 0 → M = 0 := fun _ h ↦ matrixMaxSeminorm_eq_zero h
  obtain ⟨c, w, hc_pos, hw_ne, hFr⟩ :=
    friedland_theorem_real N hN hunit hlim hdom he_ne he_eig
  have hlam_ne : lam ≠ 0 := hdom.ne_zero
  rcases lt_or_gt_of_ne hlam_ne with hlam_neg | hlam_pos
  · have hnot_pos : ¬ (0 < lam) := not_lt.mpr (le_of_lt hlam_neg)
    simp only [hnot_pos, ↓reduceIte] at hFr
    have hall_neg : ∀ U₀ : Fin d → ℝ, w ⬝ᵥ U₀ ≠ 0 →
        ∃ n : ℕ, ¬ VecNonneg (matRecSeq A U₀ n) := fun U₀ hwU ↦
      exists_not_vecNonneg_of_generic_neg_eig N hc_pos he hFr hwU
    refine ⟨w, hw_ne, fun U₀ hwU ↦ ?_, fun _ ↦ hall_neg, fun hpos ↦ absurd hpos hnot_pos⟩
    obtain ⟨n₀, hn₀⟩ := hall_neg U₀ hwU
    refine ⟨⟨fun hall ↦ absurd (hall n₀) hn₀, fun ⟨cert, hcert⟩ ↦ hcert.vecNonneg_matRecSeq⟩,
      Or.inl ⟨n₀, hn₀⟩⟩
  · simp only [hlam_pos, ↓reduceIte, one_pow, one_div] at hFr
    obtain ⟨T, m, hm, hT_pos, hv⟩ :=
      exists_oriented_rational_conjugate_pow_pos hdom hlam_pos he he_eig
    obtain ⟨k, hr, hconeC⟩ := exists_dyadic_radius_coneC_pos T he hv
    let r : ℚ := 1 + (1 / 2 : ℚ) ^ k
    obtain ⟨K, hstep⟩ :=
      exists_coneC_invariant_threshold hlim he_eig T hT_pos hv hr
    have halgo : ∀ U₀ : Fin d → ℝ, w ⬝ᵥ U₀ ≠ 0 →
        ∃ (fuel : ℕ) (out : PositivityOutcome d),
          positivitySearch A U₀ T m hm r hr (castMat T.val *ᵥ e) K fuel = some out ∧
          (match out with
          | .positive cert => IsValidCertificate A A_lim U₀ lam e cert
          | .nonPositive => ∃ n : ℕ, ¬ VecNonneg (matRecSeq A U₀ n)) := by
      intro U₀ hwU
      by_cases hall_nn : ∀ n : ℕ, VecNonneg (matRecSeq A U₀ n)
      · have hwU_pos : 0 < w ⬝ᵥ U₀ := by
          rcases lt_or_gt_of_ne hwU with hneg | hpos
          · obtain ⟨n₀, hn₀⟩ := exists_not_vecNonneg_of_generic_neg_dot N hc_pos he hFr hneg
            exact absurd (hall_nn n₀) hn₀
          · exact hpos
        obtain ⟨hev_pos, hdist_tend⟩ :=
          tendsto_hilbertDist_of_generic_pos N hc_pos hFr hwU_pos (castMat T.val) hv
        have hrℝ : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos hrℝ
        have hev_dist : ∀ᶠ n in atTop,
            hilbertDist (castMat T.val *ᵥ matRecSeq A U₀ n) (castMat T.val *ᵥ e) <
              Real.log (r : ℝ) :=
          hdist_tend.eventually (gt_mem_nhds hlogr)
        have hev_ball : ∀ᶠ n in atTop,
            castMat T.val *ᵥ matRecSeq A U₀ n ∈
              coneB (castRadius (r : WithTop ℚ)) (castMat T.val *ᵥ e) := by
          filter_upwards [hev_pos, hev_dist] with n hpn hdn
          rw [castRadius_coe]
          exact (mem_coneB_iff_hilbertDist_le (le_of_lt hrℝ) hv).mpr ⟨hpn, le_of_lt hdn⟩
        rw [Filter.eventually_atTop] at hev_ball
        obtain ⟨J, hJ⟩ := hev_ball
        let k₀ : ℕ := max J K - K
        have hmem_k₀ : ∀ j < m,
            castMat T.val *ᵥ matRecSeq A U₀ (K + k₀ + j) ∈
              coneB (castRadius (r : WithTop ℚ)) (castMat T.val *ᵥ e) := by
          intro j _
          exact hJ (K + k₀ + j) (by omega)
        obtain ⟨cert, hcert_res⟩ :=
          positivitySearchFrom_terminates_of_cone T m hm r hr (castMat T.val *ᵥ e) k₀ K
            hall_nn hmem_k₀
        have hsearch : positivitySearch A U₀ T m hm r hr (castMat T.val *ᵥ e) K (k₀ + 1) =
            some (.positive cert) := by
          have hallK : ∀ i ≤ K, VecNonneg (matRecSeq A U₀ i) := fun i _ ↦ hall_nn i
          rw [positivitySearch, ite_eq_left_of_eq_true _ _ (eq_true hallK)]
          exact hcert_res
        refine ⟨k₀ + 1, .positive cert, hsearch, ?_⟩
        exact positivitySearch_sound_positive hlam_pos he he_eig T m hm r hr hv hconeC
          hstep hsearch
      · push Not at hall_nn
        obtain ⟨n₀, hn₀⟩ := hall_nn
        by_cases hinit : ∀ i ≤ K, VecNonneg (matRecSeq A U₀ i)
        · have hK_lt : K < n₀ := by
            by_contra hle
            exact hn₀ (hinit n₀ (not_lt.mp hle))
          let k₀ : ℕ := n₀ - K
          have hn₀_eq : K + k₀ = n₀ := by omega
          have hneg_k₀ : ¬ VecNonneg (matRecSeq A U₀ (K + k₀)) := by rwa [hn₀_eq]
          obtain ⟨out, hout⟩ :=
            positivitySearchFrom_terminates_of_neg T m hm r hr (castMat T.val *ᵥ e) k₀ K hneg_k₀
          have hsearch : positivitySearch A U₀ T m hm r hr (castMat T.val *ᵥ e) K (k₀ + 1) =
              some out := by
            rw [positivitySearch, ite_eq_left_of_eq_true _ _ (eq_true hinit)]
            exact hout
          refine ⟨k₀ + 1, out, hsearch, ?_⟩
          cases out with
          | positive cert =>
            exact positivitySearch_sound_positive hlam_pos he he_eig T m hm r hr hv hconeC
              hstep hsearch
          | nonPositive =>
            exact positivitySearch_sound_nonPositive T m hm r hr (castMat T.val *ᵥ e) hsearch
        · refine ⟨0, .nonPositive, ?_, ⟨n₀, hn₀⟩⟩
          rw [positivitySearch, ite_eq_right_of_eq_false _ _ (eq_false hinit)]
    refine ⟨w, hw_ne, fun U₀ hwU ↦ ?_, fun hneg ↦ absurd hlam_pos (not_lt.mpr (le_of_lt hneg)),
      fun _ ↦ ⟨T, m, hm, r, hr, K, halgo⟩⟩
    obtain ⟨fuel, out, _, hout_sound⟩ := halgo U₀ hwU
    cases out with
    | positive cert =>
      refine ⟨⟨fun _ ↦ ⟨cert, hout_sound⟩, fun ⟨c', hc'⟩ ↦ hc'.vecNonneg_matRecSeq⟩,
        Or.inr ⟨cert, hout_sound⟩⟩
    | nonPositive =>
      obtain ⟨n₀, hn₀⟩ := hout_sound
      refine ⟨⟨fun hall ↦ absurd (hall n₀) hn₀, fun ⟨c', hc'⟩ ↦ hc'.vecNonneg_matRecSeq⟩,
        Or.inl ⟨n₀, hn₀⟩⟩

/-- Direct specialization of `main_theorem_generic_decidability` to rational invertible matrices
`A : ℕ → GL (Fin d) ℚ`, matching the hypothesis `A(n) ∈ GL_d(ℚ)` of `theorem:main`
(`main.tex:271-275`) verbatim. -/
theorem main_theorem_rational {d : ℕ} [NeZero d]
    {A : ℕ → GL (Fin d) ℚ} {A_lim : Matrix (Fin d) (Fin d) ℝ}
    {lam : ℝ} {e : Fin d → ℝ}
    (hlim : IsPoincareType (fun n ↦ castMat (A n).val) A_lim)
    (hdom : HasUniqueSimpleDominantEigenvalue A_lim lam)
    (he : VecPos e) (he_eig : A_lim *ᵥ e = lam • e) :
    ∃ w : Fin d → ℝ, w ≠ 0 ∧
      ∀ U₀ : Fin d → ℝ, w ⬝ᵥ U₀ ≠ 0 →
        ((∀ n : ℕ, VecNonneg (matRecSeq (fun n ↦ castMat (A n).val) U₀ n)) ↔
          ∃ cert : PositivityCertificate d,
            IsValidCertificate (fun n ↦ castMat (A n).val) A_lim U₀ lam e cert) := by
  have hunit : ∀ n, IsUnit (castMat (A n).val) := fun n ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, castMat_det]
    have hdet_ne : (A n).val.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det (Units.mul_inv (A n))
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    exact isUnit_iff_ne_zero.mpr (Rat.cast_ne_zero.mpr hdet_ne)
  obtain ⟨w, hw_ne, hdec, _, _⟩ :=
    main_theorem_generic_decidability hunit hlim hdom he he_eig
  exact ⟨w, hw_ne, fun U₀ hwU ↦ (hdec U₀ hwU).1⟩

/-! ### 5. P-Finite Companion Corollary and Step 1 Non-Generic Counterexample -/

/-- **Companion-matrix positive eigenvector (`main.tex:278-280`)**: if `lam > 0` is an eigenvalue
of the constant companion matrix `constCompanionMatrix c`, then `(1, lam, ..., lam^{d-1})^T` is a
strictly positive right eigenvector of `constCompanionMatrix c` for `lam`. -/
theorem pfinite_companion_pos_eigvec {d : ℕ} [NeZero d]
    (c : Fin d → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hroot : (constCompanionMatrix c).charpoly.IsRoot lam) :
    VecPos (fun i : Fin d ↦ lam ^ i.1) ∧
      constCompanionMatrix c *ᵥ (fun i : Fin d ↦ lam ^ i.1) =
        lam • (fun i : Fin d ↦ lam ^ i.1) := by
  have heig : Module.End.HasEigenvalue (constCompanionMatrix c).toLin' lam :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ lam).mpr (by rwa [Matrix.charpoly_toLin'])
  obtain ⟨v, hv_mem, hv_ne⟩ := heig.exists_hasEigenvector
  have hMv : constCompanionMatrix c *ᵥ v = lam • v := by
    simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hv_mem
  have hv_geom : ∀ k : ℕ, (hk : k < d) → v ⟨k, hk⟩ = lam ^ k * v 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [show (⟨0, hk⟩ : Fin d) = 0 from rfl]
    | succ k ih =>
      intro hk
      have hk' : k < d := Nat.lt_of_succ_lt hk
      have hrow := congrFun hMv ⟨k, hk'⟩
      have hlt : (⟨k, hk'⟩ : Fin d).1 + 1 < d := hk
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
      rw [Finset.sum_eq_single (⟨k + 1, hk⟩ : Fin d)] at hrow
      · simp only [constCompanionMatrix_apply, hlt, ↓reduceIte, one_mul] at hrow
        rw [hrow, ih hk', pow_succ']
        ring
      · intro j _ hj
        have hjne : j.1 ≠ k + 1 := fun h ↦ hj (Fin.ext h)
        simp [constCompanionMatrix_apply, hlt, hjne]
      · intro h
        exact absurd (Finset.mem_univ _) h
  have hv0_ne : v 0 ≠ 0 := by
    intro h0
    apply hv_ne
    ext i
    rw [hv_geom i.1 i.2, h0, mul_zero, Pi.zero_apply]
  have hlast_lt : d - 1 < d := Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) Nat.zero_lt_one
  have hlast_row := congrFun hMv ⟨d - 1, hlast_lt⟩
  have hnot_lt : ¬ ((⟨d - 1, hlast_lt⟩ : Fin d).1 + 1 < d) := by
    change ¬ (d - 1 + 1 < d)
    omega
  simp only [Matrix.mulVec, dotProduct, constCompanionMatrix_apply, hnot_lt, ↓reduceIte,
    Pi.smul_apply, smul_eq_mul] at hlast_row
  have hsum_v : ∑ j : Fin d, c j * v j = (∑ j : Fin d, c j * lam ^ j.1) * v 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hv_geom j.1 j.2]
    ring
  have hrhs_v : lam * v ⟨d - 1, hlast_lt⟩ = lam ^ d * v 0 := by
    rw [hv_geom (d - 1) hlast_lt, ← mul_assoc, ← pow_succ',
      show d - 1 + 1 = d by omega]
  rw [hsum_v, hrhs_v] at hlast_row
  have hpoly : ∑ j : Fin d, c j * lam ^ j.1 = lam ^ d := mul_right_cancel₀ hv0_ne hlast_row
  exact ⟨vecPos_geom hlam, constCompanionMatrix_mulVec_geom c lam hpoly.symm⟩

/-- **Counterexample to the prose remark after `theorem:main` (`main.tex:276`)**:
Line 276 states that Algorithm `PositivityProof` fails to terminate *if and only if* `U₀` is
non-generic and the sequence is positive. However, when the unique simple dominant eigenvalue is
negative (`lam = -2 < 0`) and `U₀` is non-generic, Step 1 (`main.tex:476`) immediately terminates
and returns `Non-positive`, even when `U_n > 0` for all `n`.
Explicit rational witness: `A(n) = [[-5, 3], [-6, 4]] ∈ GL_2(ℚ)`, `lam = -2 < 0`, positive
eigenvector `e = (1, 1)^T`, and non-generic `U₀ = (1, 2)^T`, for which `U_n = (1, 2)^T > 0` for
every `n ∈ ℕ`. -/
theorem step1_nongeneric_pos_counterexample :
    ∃ (A : GL (Fin 2) ℚ) (lam : ℝ) (e U₀ : Fin 2 → ℝ),
      let Aℝ : Matrix (Fin 2) (Fin 2) ℝ := castMat A.val
      IsPoincareType (fun _ ↦ Aℝ) Aℝ ∧
      HasUniqueSimpleDominantEigenvalue Aℝ lam ∧
      lam < 0 ∧
      VecPos e ∧ Aℝ *ᵥ e = lam • e ∧
      ∀ n : ℕ, VecPos (matRecSeq (fun _ ↦ Aℝ) U₀ n) := by
  let Aq : Matrix (Fin 2) (Fin 2) ℚ := !![-5, 3; -6, 4]
  let AqInv : Matrix (Fin 2) (Fin 2) ℚ := !![-2, 3 / 2; -3, 5 / 2]
  have hmul1 : Aq * AqInv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Aq, AqInv, Matrix.mul_apply, Fin.sum_univ_two]
  have hmul2 : AqInv * Aq = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Aq, AqInv, Matrix.mul_apply, Fin.sum_univ_two]
  let A : GL (Fin 2) ℚ := ⟨Aq, AqInv, hmul1, hmul2⟩
  let Aℝ : Matrix (Fin 2) (Fin 2) ℝ := castMat A.val
  let e : Fin 2 → ℝ := ![1, 1]
  let U₀ : Fin 2 → ℝ := ![1, 2]
  refine ⟨A, -2, e, U₀, isPoincareType_iff.mpr tendsto_const_nhds, ?_, by norm_num, ?_, ?_, ?_⟩
  · have hchar : (Aℝ.map Complex.ofReal).charpoly = (X - C (-2 : ℂ)) * (X - C (1 : ℂ)) := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      have h00 : (Aℝ.map Complex.ofReal).charmatrix 0 0 = X - C (-5 : ℂ) := by
        rw [Matrix.charmatrix_apply_eq]; norm_num [Aℝ, A, Aq, castMat_apply]
      have h11 : (Aℝ.map Complex.ofReal).charmatrix 1 1 = X - C (4 : ℂ) := by
        rw [Matrix.charmatrix_apply_eq]; norm_num [Aℝ, A, Aq, castMat_apply]
      have h01 : (Aℝ.map Complex.ofReal).charmatrix 0 1 = -C (3 : ℂ) := by
        rw [Matrix.charmatrix_apply_ne (Aℝ.map Complex.ofReal) (0 : Fin 2) 1 (by decide)]
        norm_num [Aℝ, A, Aq, castMat_apply]
      have h10 : (Aℝ.map Complex.ofReal).charmatrix 1 0 = -C (-6 : ℂ) := by
        rw [Matrix.charmatrix_apply_ne (Aℝ.map Complex.ofReal) (1 : Fin 2) 0 (by decide)]
        norm_num [Aℝ, A, Aq, castMat_apply]
      rw [h00, h11, h01, h10]
      have hC1 : C (-5 : ℂ) * C (4 : ℂ) = C (-20 : ℂ) := by rw [← map_mul]; norm_num
      have hC2 : C (3 : ℂ) * C (-6 : ℂ) = C (-18 : ℂ) := by rw [← map_mul]; norm_num
      have hC3 : C (-2 : ℂ) * C (1 : ℂ) = C (-2 : ℂ) := by rw [← map_mul]; norm_num
      have hC4 : C (-5 : ℂ) + C (4 : ℂ) = C (-1 : ℂ) := by rw [← map_add]; norm_num
      have hC5 : C (-2 : ℂ) + C (1 : ℂ) = C (-1 : ℂ) := by rw [← map_add]; norm_num
      have hC6 : C (-20 : ℂ) - C (-18 : ℂ) = C (-2 : ℂ) := by rw [← map_sub]; norm_num
      linear_combination hC1 - hC2 - hC3 - X * hC4 + X * hC5 + hC6
    rw [hasUniqueSimpleDominantEigenvalue_iff, isUniqueSimpleDominantEigenvalue_iff]
    refine ⟨?_, by norm_num, ?_⟩
    · have hcoe : ((-2 : ℝ) : ℂ) = (-2 : ℂ) := by norm_num
      have h0 : Polynomial.rootMultiplicity (-2 : ℂ) (X - C (1 : ℂ)) = 0 :=
        Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot]; norm_num)
      rw [hchar, hcoe, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C_self, h0, add_zero]
    · intro ν hν hne
      rw [hchar, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero, sub_eq_zero] at hν
      have hν1 : ν = 1 := hν.resolve_left (by simpa using hne)
      rw [hν1]
      norm_num
  · rw [vecPos_iff]
    intro i; fin_cases i <;> norm_num [e]
  · ext i
    fin_cases i <;>
      norm_num [Aℝ, A, Aq, e, castMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hfix : ∀ n : ℕ, matRecSeq (fun _ ↦ Aℝ) U₀ n = U₀ := by
      intro n
      induction n with
      | zero => exact matRecSeq_zero _ _
      | succ n ih =>
        rw [matRecSeq_succ, ih]
        ext i
        fin_cases i <;>
          norm_num [Aℝ, A, Aq, U₀, castMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    intro n
    rw [hfix n, vecPos_iff]
    intro i; fin_cases i <;> norm_num [U₀]

end Papers.arxiv_2306_05930
