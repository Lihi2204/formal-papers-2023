module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leokadia Bialas-Ciez, Dimitri Jordan Kenne,
   Alvise Sommariva, Marco Vianello, "Chebyshev admissible meshes and Lebesgue constants of
   complex polynomial projections", arXiv:2311.06511 (arXiv:2311.06511v1),
   https://arxiv.org/abs/2311.06511v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06511.AdmissibleMeshes
public import Papers.arxiv_2311_06511.LagrangeVandermonde
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Mesh Evaluation of Lebesgue Constants and Rigorous Error Estimates

This module formalizes mesh evaluation bounds, relative and computable absolute error estimates,
quadratic asymptotic rates, and quantitative oversampling guarantees for Lebesgue constants of
complex polynomial projections in `main.tex` (`arXiv:2311.06511v1`)
under standard Lean axioms:

* Two-sided norming-mesh sandwich `‖λ_n‖_{Z_n^m} ≤ ‖L_n‖ ≤ c_m ‖λ_n‖_{Z_n^m}` and defect bound
  `0 ≤ ‖L_n‖ - ‖λ_n‖_{Z_n^m} ≤ (1 - c_m⁻¹) ‖L_n‖ ≤ (c_m - 1) ‖L_n‖`, proved both for general
  degree-`n` norming meshes and for piecewise algebraic/trigonometric Chebyshev boundary meshes on
  compact planar sets satisfying `∂K_out ⊆ Γ ⊆ K`.
* Convergence `c_m → 1` and `‖λ_n‖_{Z_n^m} → ‖L_n‖` as `m → ∞` (for real and integer oversampling
  factors when the sampling operator is independent of `m`).
* Relative error bound `(‖L_n‖ - ‖λ_n‖_{Z_n^m}) / ‖L_n‖ ≤ c_m - 1`, exact cosine ratio formula
  `c_m - 1 = (1 - cos(π / (2m))) / cos(π / (2m))`, non-asymptotic `O(1 / m²)` upper bounds,
  asymptotic equivalence `(c_m - 1) / (π² / (8 m²)) → 1` (`π² / 8 ≈ 1.23`), `< 10%` relative
  error at `m = 4`, computable error `0 ≤ ‖L_n‖ - ‖λ_n‖_{Z_n^m} ≤ (c_m - 1) ‖λ_n‖_{Z_n^m}`,
  and unconditional closed-unit-disk Lagrange instantiation.

## Main declarations

* `Papers.arxiv_2311_06511.IsDegreeLENorming.nonempty`, `.one_le_const`,
  `Papers.arxiv_2311_06511.supNormOn_nodalProjPoly_le_chain`,
  `Papers.arxiv_2311_06511.norm_nodalProjCLM_apply_eq_outerBoundary_and_le_mesh`,
  `Papers.arxiv_2311_06511.norm_nodalProjCLM_le_of_degreeLENorming`
* `Papers.arxiv_2311_06511.lebesgue_norm_sandwich_of_degreeLENorming`,
  `Papers.arxiv_2311_06511.lebesgue_norm_sub_bounds_of_degreeLENorming`,
  `Papers.arxiv_2311_06511.lebesgue_norm_sandwich_piecewiseChebyshevMesh`,
  `Papers.arxiv_2311_06511.lebesgue_norm_error_piecewiseChebyshevMesh`
* `Papers.arxiv_2311_06511.tendsto_chebyshevMeshConst_atTop_one`,
  `Papers.arxiv_2311_06511.tendsto_mesh_lebesgue_norm_atTop`,
  `Papers.arxiv_2311_06511.tendsto_mesh_lebesgue_norm_nat_atTop`,
  `Papers.arxiv_2311_06511.lebesgue_norm_relative_error_le`,
  `Papers.arxiv_2311_06511.chebyshevMeshConst_sub_one_le_pi_sq_div`,
  `Papers.arxiv_2311_06511.tendsto_chebyshevMeshConst_sub_one_div_pi_sq`,
  `Papers.arxiv_2311_06511.pi_sq_div_eight_bounds`,
  `Papers.arxiv_2311_06511.chebyshevMeshConst_four_sub_one_lt_one_tenth`,
  `Papers.arxiv_2311_06511.lebesgue_norm_relative_error_four_lt_one_tenth`,
  `Papers.arxiv_2311_06511.lebesgue_norm_abs_error_le`,
  `Papers.arxiv_2311_06511.unitDisk_lagrange_lebesgue_bounds`

## Source correspondence

`main.tex` (`arXiv:2311.06511v1`):
* Proposition 2, eqs. `\label{lebest}`, `\label{errest}` (`main.tex:251-279`):
  `supNormOn_nodalProjPoly_le_chain`, `norm_nodalProjCLM_apply_eq_outerBoundary_and_le_mesh`,
  `norm_nodalProjCLM_apply_le_of_degreeLENorming`, `norm_nodalProjCLM_le_of_degreeLENorming`,
  `lebesgue_norm_sandwich_of_degreeLENorming`, `lebesgue_norm_sub_bounds_of_degreeLENorming`,
  `lebesgue_norm_sandwich_piecewiseChebyshevMesh`, `lebesgue_norm_error_piecewiseChebyshevMesh`.
* Remark 4, eqs. `\label{asymptotic}`, `\label{absest}` (`main.tex:281-294`):
  `tendsto_chebyshevMeshConst_atTop_one`, `tendsto_mesh_lebesgue_norm_atTop`,
  `tendsto_mesh_lebesgue_norm_nat_atTop`, `chebyshevMeshConst_sub_one_eq`,
  `lebesgue_norm_relative_error_le`, `chebyshevMeshConst_sub_one_le_pi_sq_div`,
  `chebyshevMeshConst_sub_one_le_of_two_le`, `tendsto_chebyshevMeshConst_sub_one_div_pi_sq`,
  `pi_sq_div_eight_bounds`, `chebyshevMeshConst_four_sub_one_lt_one_tenth`,
  `lebesgue_norm_relative_error_four_lt_one_tenth`, `lebesgue_norm_abs_error_of_degreeLENorming`,
  `lebesgue_norm_abs_error_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06511

open Bornology Metric Set Filter Topology Polynomial.Chebyshev
open scoped Polynomial

/-! ### 1. Norming-Mesh Evaluation Bounds for Lebesgue Constants -/

/-- Any degree-`n` norming finite subset `Z` of a nonempty planar set `K` is nonempty. -/
theorem IsDegreeLENorming.nonempty {K : Set ℂ} {n : ℕ} {Z : Finset ℂ} {c : ℝ}
    (hZ : IsDegreeLENorming K n Z c) (hKne : K.Nonempty) : Z.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; rintro rfl
  have h1 : (1 : ℂ[X]) ∈ Polynomial.degreeLE ℂ n := Polynomial.mem_degreeLE.mpr
    (by rw [Polynomial.degree_one]; exact WithBot.coe_le_coe.mpr n.zero_le)
  have hle := (isDegreeLENorming_iff.mp hZ).2 1 h1
  rw [Finset.coe_empty, Set.supNormOn_empty, mul_zero,
    show (1 : ℂ[X]).eval = fun _ : ℂ ↦ (1 : ℂ) from funext fun _ ↦ Polynomial.eval_one,
    Set.supNormOn_const hKne, norm_one] at hle
  linarith

/-- Any degree-`n` norming subset on a nonempty set `K` has norming constant `1 ≤ c`. -/
theorem IsDegreeLENorming.one_le_const {K : Set ℂ} {n : ℕ} {Z : Finset ℂ} {c : ℝ}
    (hZ : IsDegreeLENorming K n Z c) (hKne : K.Nonempty) : 1 ≤ c := by
  have hZne : (Z : Set ℂ).Nonempty := Finset.coe_nonempty.mpr (hZ.nonempty hKne)
  have h1 : (1 : ℂ[X]) ∈ Polynomial.degreeLE ℂ n := Polynomial.mem_degreeLE.mpr
    (by rw [Polynomial.degree_one]; exact WithBot.coe_le_coe.mpr n.zero_le)
  have hle := (isDegreeLENorming_iff.mp hZ).2 1 h1
  rwa [show (1 : ℂ[X]).eval = fun _ : ℂ ↦ (1 : ℂ) from funext fun _ ↦ Polynomial.eval_one,
    Set.supNormOn_const hKne, Set.supNormOn_const hZne, norm_one, mul_one] at hle

/-- Every nodal polynomial projection has strictly positive operator norm `0 < ‖L_n‖`. -/
theorem IsNodalPolyProjection.norm_pos {κ : Type*} {K : Set ℂ} [CompactSpace K] {n : ℕ}
    {s : Finset κ} {ξ : κ → K} {φ : κ → ℂ[X]} (hL : IsNodalPolyProjection K n s ξ φ) :
    0 < ‖nodalProjCLM s ξ φ‖ :=
  lt_of_lt_of_le zero_lt_one hL.one_le_norm

private lemma one_sub_inv_le_sub_one {c : ℝ} (hc1 : 1 ≤ c) : 1 - c⁻¹ ≤ c - 1 := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  refine le_of_mul_le_mul_left ?_ hc_pos
  rw [mul_sub, mul_one, mul_inv_cancel₀ hc_pos.ne']; nlinarith

section DegreeLENorming
variable {κ : Type*} {K : Set ℂ} [CompactSpace K] {n : ℕ} {Z : Finset ℂ} {c : ℝ}
  {s : Finset κ} {ξ : κ → K} {φ : κ → ℂ[X]}

/-- Mesh supremum chain `‖L_n f‖_Z ≤ ‖f‖_Ξ ‖λ_n‖_Z ≤ ‖f‖_K ‖λ_n‖_Z` on any finite mesh `Z`. -/
theorem supNormOn_nodalProjPoly_le_chain
    (Z : Finset ℂ) (s : Finset κ) (ξ : κ → K) (φ : κ → ℂ[X]) (f : C(K, ℂ)) :
    Set.supNormOn (Z : Set ℂ) (nodalProjPoly s ξ φ f).eval ≤
        nodeSupNorm s ξ f * Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) ∧
      nodeSupNorm s ξ f * Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) ≤
        ‖f‖ * Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) := by
  refine ⟨?_, mul_le_mul_of_nonneg_right (nodeSupNorm_le_norm s ξ f)
    (Set.supNormOn_nonneg _ _)⟩
  rcases Z.eq_empty_or_nonempty with rfl | hZne
  · simp [Set.supNormOn_empty]
  · have hbdd := Set.bddAbove_norm_image_of_isCompact Z.finite_toSet.isCompact
      (lebesgueFunction_continuous s φ).continuousOn
    have hnn : 0 ≤ nodeSupNorm s ξ f := by rw [nodeSupNorm_def]; exact NNReal.coe_nonneg _
    refine Set.supNormOn_le (Finset.coe_nonempty.mpr hZne) fun z hz ↦ ?_
    obtain ⟨h₁, h₂, _⟩ := norm_nodalProjPoly_eval_le_chain s ξ φ f z
    have hleb : lebesgueFunction s φ z ≤
        Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) := by
      simpa [Real.norm_of_nonneg (lebesgueFunction_nonneg s φ z)] using
        Set.le_supNormOn hbdd hz
    exact (h₁.trans h₂).trans (mul_le_mul_of_nonneg_left hleb hnn)

/-- Image bound `‖L_n f‖_K ≤ c ‖f‖_K ‖λ_n‖_Z` on any degree-`n` norming subset `Z ⊆ K`. -/
theorem norm_nodalProjCLM_apply_le_of_degreeLENorming (hc : 0 ≤ c)
    (hZ : IsDegreeLENorming K n Z c) (ξ : κ → K)
    (hφ : ∀ j ∈ s, φ j ∈ Polynomial.degreeLE ℂ n) (f : C(K, ℂ)) :
    ‖nodalProjCLM s ξ φ f‖ ≤
      c * ‖f‖ * Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) := by
  rw [nodalProjCLM_def, norm_toContinuousMapOn_eq_supNormOn]
  have h1 := (isDegreeLENorming_iff.mp hZ).2 _ (nodalProjPoly_mem_degreeLE (ξ := ξ) hφ f)
  obtain ⟨h2, h3⟩ := supNormOn_nodalProjPoly_le_chain Z s ξ φ f
  exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hc)).trans_eq (mul_assoc _ _ _).symm

/-- Operator-norm bound `‖L_n‖ ≤ c ‖λ_n‖_Z` for any nodal operator of degree `≤ n` and degree-`n`
norming subset `Z ⊆ K`. -/
theorem norm_nodalProjCLM_le_of_degreeLENorming (hc : 0 ≤ c)
    (hZ : IsDegreeLENorming K n Z c) (ξ : κ → K)
    (hφ : ∀ j ∈ s, φ j ∈ Polynomial.degreeLE ℂ n) :
    ‖nodalProjCLM s ξ φ‖ ≤
      c * Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (Set.supNormOn_nonneg _ _)) fun f ↦
    (norm_nodalProjCLM_apply_le_of_degreeLENorming hc hZ ξ hφ f).trans_eq (by ring)

/-- Two-sided Lebesgue constant sandwich `‖λ_n‖_Z ≤ ‖L_n‖ ≤ c ‖λ_n‖_Z` on any degree-`n` norming
mesh `Z ⊆ K`. -/
theorem lebesgue_norm_sandwich_of_degreeLENorming (hZ : IsDegreeLENorming K n Z c)
    (hL : IsNodalPolyProjection K n s ξ φ) :
    Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) ≤
        ‖nodalProjCLM s ξ φ‖ ∧
      ‖nodalProjCLM s ξ φ‖ ≤
        c * Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) := by
  have hc : 0 ≤ c := zero_le_one.trans (hZ.one_le_const hL.domain_nonempty)
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  refine ⟨?_, norm_nodalProjCLM_le_of_degreeLENorming hc hZ ξ hL.mem_degreeLE⟩
  rw [norm_nodalProjCLM_eq_supNormOn s hL.injOn φ]
  exact Set.supNormOn_mono (isDegreeLENorming_iff.mp hZ).1
    (Set.bddAbove_norm_image_of_isCompact hK
      (lebesgueFunction_continuous s φ).continuousOn)

/-- Operator-norm defect bounds `0 ≤ ‖L_n‖ - ‖λ_n‖_Z ≤ (1 - c⁻¹) ‖L_n‖ ≤ (c - 1) ‖L_n‖` on any
degree-`n` norming mesh `Z ⊆ K`. -/
theorem lebesgue_norm_sub_bounds_of_degreeLENorming (hZ : IsDegreeLENorming K n Z c)
    (hL : IsNodalPolyProjection K n s ξ φ) :
    0 ≤ ‖nodalProjCLM s ξ φ‖ -
        Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) ∧
      ‖nodalProjCLM s ξ φ‖ -
        Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) ≤
        (1 - c⁻¹) * ‖nodalProjCLM s ξ φ‖ ∧
      (1 - c⁻¹) * ‖nodalProjCLM s ξ φ‖ ≤
        (c - 1) * ‖nodalProjCLM s ξ φ‖ ∧
      ‖nodalProjCLM s ξ φ‖ -
        Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) ≤
        (c - 1) * ‖nodalProjCLM s ξ φ‖ := by
  obtain ⟨hlow, hup⟩ := lebesgue_norm_sandwich_of_degreeLENorming hZ hL
  have hc1 : 1 ≤ c := hZ.one_le_const hL.domain_nonempty
  have hinv_le : c⁻¹ * ‖nodalProjCLM s ξ φ‖ ≤
      Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) := by
    rwa [inv_mul_eq_div, div_le_iff₀' (lt_of_lt_of_le zero_lt_one hc1)]
  have hsub_tight : ‖nodalProjCLM s ξ φ‖ -
      Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) ≤
      (1 - c⁻¹) * ‖nodalProjCLM s ξ φ‖ := by linarith
  have htight_le : (1 - c⁻¹) * ‖nodalProjCLM s ξ φ‖ ≤
      (c - 1) * ‖nodalProjCLM s ξ φ‖ :=
    mul_le_mul_of_nonneg_right (one_sub_inv_le_sub_one hc1) (norm_nonneg _)
  exact ⟨sub_nonneg.mpr hlow, hsub_tight, htight_le, hsub_tight.trans htight_le⟩

/-- Relative error bound `0 ≤ (‖L_n‖ - ‖λ_n‖_Z) / ‖L_n‖ ≤ 1 - c⁻¹ ≤ c - 1` on norming mesh `Z`. -/
theorem lebesgue_norm_relative_error_of_degreeLENorming (hZ : IsDegreeLENorming K n Z c)
    (hL : IsNodalPolyProjection K n s ξ φ) :
    0 ≤ (‖nodalProjCLM s ξ φ‖ -
          Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ)) /
          ‖nodalProjCLM s ξ φ‖ ∧
      (‖nodalProjCLM s ξ φ‖ -
          Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ)) /
          ‖nodalProjCLM s ξ φ‖ ≤ 1 - c⁻¹ ∧
      1 - c⁻¹ ≤ c - 1 := by
  obtain ⟨h0, htight, _, _⟩ := lebesgue_norm_sub_bounds_of_degreeLENorming hZ hL
  exact ⟨div_nonneg h0 hL.norm_pos.le, (div_le_iff₀ hL.norm_pos).mpr htight,
    one_sub_inv_le_sub_one (hZ.one_le_const hL.domain_nonempty)⟩

/-- Computable a posteriori absolute error bound `0 ≤ ‖L_n‖ - ‖λ_n‖_Z ≤ (c - 1) ‖λ_n‖_Z` on any
degree-`n` norming mesh `Z ⊆ K`. -/
theorem lebesgue_norm_abs_error_of_degreeLENorming (hZ : IsDegreeLENorming K n Z c)
    (hL : IsNodalPolyProjection K n s ξ φ) :
    0 ≤ ‖nodalProjCLM s ξ φ‖ -
        Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) ∧
      ‖nodalProjCLM s ξ φ‖ -
        Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) ≤
        (c - 1) * Set.supNormOn (Z : Set ℂ) (lebesgueFunction s φ) := by
  obtain ⟨hlow, hup⟩ := lebesgue_norm_sandwich_of_degreeLENorming hZ hL
  exact ⟨sub_nonneg.mpr hlow, by linarith⟩

end DegreeLENorming

/-! ### 2. Piecewise Chebyshev Meshes, Asymptotic Rate, `m = 4` Bound, and Absolute Error -/

/-- Convergence `chebyshevMeshConst m → 1` as `m → ∞` over `ℝ`. -/
theorem tendsto_chebyshevMeshConst_atTop_one :
    Filter.Tendsto chebyshevMeshConst Filter.atTop (𝓝 1) :=
  Polynomial.Chebyshev.tendsto_chebyshevMeshConst_one

/-- Convergence `chebyshevMeshConst (m : ℝ) → 1` as `m → ∞` over `ℕ`. -/
theorem tendsto_chebyshevMeshConst_natCast_atTop_one :
    Filter.Tendsto (fun m : ℕ ↦ chebyshevMeshConst (m : ℝ)) Filter.atTop (𝓝 1) :=
  tendsto_chebyshevMeshConst_atTop_one.comp tendsto_natCast_atTop_atTop

/-- Explicit cosine quotient identity
`chebyshevMeshConst m - 1 = (1 - cos(π / (2m))) / cos(π / (2m))` for `m > 1`. -/
theorem chebyshevMeshConst_sub_one_eq {m : ℝ} (hm : 1 < m) :
    chebyshevMeshConst m - 1 =
      (1 - Real.cos (Real.pi / (2 * m))) / Real.cos (Real.pi / (2 * m)) := by
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * m)) :=
    inv_pos.mp (by rw [← chebyshevMeshConst_def]; exact chebyshevMeshConst_pos hm)
  rw [chebyshevMeshConst_def]; field_simp [hcos_pos.ne']

private lemma one_sub_cos_eq_two_sin_half_sq (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  rw [show Real.cos x = Real.cos (x / 2 + x / 2) by ring_nf, Real.cos_add]
  linarith [Real.cos_sq_add_sin_sq (x / 2), sq (Real.cos (x / 2)), sq (Real.sin (x / 2))]

private lemma one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  rw [one_sub_cos_eq_two_sin_half_sq]
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

/-- Non-asymptotic quadratic upper bound
`chebyshevMeshConst m - 1 ≤ (π² / (8 m²)) / cos(π / (2m))` for all `m > 1`. -/
theorem chebyshevMeshConst_sub_one_le_pi_sq_div {m : ℝ} (hm : 1 < m) :
    chebyshevMeshConst m - 1 ≤
      (Real.pi ^ 2 / (8 * m ^ 2)) / Real.cos (Real.pi / (2 * m)) := by
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * m)) :=
    inv_pos.mp (by rw [← chebyshevMeshConst_def]; exact chebyshevMeshConst_pos hm)
  rw [chebyshevMeshConst_sub_one_eq hm]
  exact div_le_div_of_nonneg_right
    ((one_sub_cos_le_sq_div_two _).trans_eq (by ring)) hcos_pos.le

/-- Explicit uniform `O(1 / m²)` bound `chebyshevMeshConst m - 1 ≤ (√2 π² / 8) / m²` for all
`m ≥ 2`. -/
theorem chebyshevMeshConst_sub_one_le_of_two_le {m : ℝ} (hm : 2 ≤ m) :
    chebyshevMeshConst m - 1 ≤ Real.sqrt 2 * (Real.pi ^ 2 / (8 * m ^ 2)) := by
  have hle_angle : Real.pi / (2 * m) ≤ Real.pi / 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / (2 * m)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hle_angle
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  refine (chebyshevMeshConst_sub_one_le_pi_sq_div (by linarith : 1 < m)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) hcos_pos hcos_ge).trans_eq ?_
  rw [← chebyshevMeshConst_two, chebyshevMeshConst_def, show 2 * (2 : ℝ) = 4 by norm_num,
    div_eq_mul_inv, mul_comm]

/-- **Exact quadratic asymptotic equivalence `c_m - 1 ~ π² / (8 m²)` as `m → ∞`**:
`((chebyshevMeshConst m - 1) / (π² / (8 m²))) → 1` as `m → ∞`. -/
theorem tendsto_chebyshevMeshConst_sub_one_div_pi_sq :
    Filter.Tendsto
      (fun m : ℝ ↦ (chebyshevMeshConst m - 1) / (Real.pi ^ 2 / (8 * m ^ 2)))
      Filter.atTop (𝓝 1) := by
  let y : ℝ → ℝ := fun m ↦ Real.pi / (4 * m)
  have hy0 : Filter.Tendsto y Filter.atTop (𝓝 0) := by
    simpa [y, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 4)
        Filter.tendsto_id)).const_mul Real.pi
  have hy_ne : Filter.Tendsto y Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy0, (Filter.eventually_gt_atTop (0 : ℝ)).mono fun m hm ↦
      Set.mem_compl_singleton_iff.mpr (div_pos Real.pi_pos (by positivity)).ne'⟩
  have hsin_sq : Filter.Tendsto (fun m : ℝ ↦ (Real.sin (y m) / y m) ^ 2) Filter.atTop (𝓝 1) := by
    simpa using (Real.tendsto_sin_div_nhdsNE_zero.comp hy_ne).pow 2
  have hcos : Filter.Tendsto (fun m : ℝ ↦ Real.cos (Real.pi / (2 * m))) Filter.atTop (𝓝 1) := by
    simpa [chebyshevMeshConst_def] using tendsto_chebyshevMeshConst_atTop_one.inv₀ one_ne_zero
  have hlim : Filter.Tendsto
      (fun m : ℝ ↦ (Real.sin (y m) / y m) ^ 2 / Real.cos (Real.pi / (2 * m)))
      Filter.atTop (𝓝 1) := by simpa [Pi.div_def] using hsin_sq.div hcos one_ne_zero
  refine hlim.congr' ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun m hm ↦ ?_)
  dsimp only; symm
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm).ne'
  have hcos_ne : Real.cos (Real.pi / (2 * m)) ≠ 0 :=
    (inv_pos.mp (by rw [← chebyshevMeshConst_def]; exact chebyshevMeshConst_pos hm)).ne'
  have hy_pos : y m ≠ 0 := (div_pos Real.pi_pos (by positivity)).ne'
  rw [chebyshevMeshConst_sub_one_eq hm, one_sub_cos_eq_two_sin_half_sq,
    show Real.pi / (2 * m) / 2 = y m by dsimp only [y]; ring,
    show Real.pi ^ 2 / (8 * m ^ 2) = 2 * y m ^ 2 by dsimp only [y]; field_simp [hm0]; ring]
  field_simp [hcos_ne, hy_pos]

/-- Two-decimal-place enclosure `1.23 < π² / 8 < 1.24` of the leading asymptotic constant. -/
theorem pi_sq_div_eight_bounds :
    (123 : ℝ) / 100 < Real.pi ^ 2 / 8 ∧ Real.pi ^ 2 / 8 < (124 : ℝ) / 100 := by
  constructor <;> nlinarith [Real.pi_gt_d20, Real.pi_lt_d20]

/-- **Quantitative `< 10%` mesh constant bound at `m = 4`**:
`chebyshevMeshConst 4 - 1 < 1 / 10`. -/
theorem chebyshevMeshConst_four_sub_one_lt_one_tenth :
    chebyshevMeshConst 4 - 1 < 1 / 10 := by
  have hcos_pos : 0 < Real.cos (Real.pi / 8) := inv_pos.mp (by
    simpa [chebyshevMeshConst_def, show (2 : ℝ) * 4 = 8 by norm_num] using
      chebyshevMeshConst_pos (by norm_num : (1 : ℝ) < 4))
  have hdouble : 2 * Real.cos (Real.pi / 8) ^ 2 - 1 = Real.sqrt 2 / 2 := by
    have h1 : Real.cos (Real.pi / 4) = Real.cos (Real.pi / 8 + Real.pi / 8) := by ring_nf
    rw [Real.cos_pi_div_four, Real.cos_add] at h1
    linarith [h1, Real.cos_sq_add_sin_sq (Real.pi / 8),
      sq (Real.cos (Real.pi / 8)), sq (Real.sin (Real.pi / 8))]
  have hsq_gt : (10 / 11 : ℝ) ^ 2 < Real.cos (Real.pi / 8) ^ 2 := by
    have hsqrt_gt : (158 : ℝ) < 121 * Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
    linarith
  have hcos_gt : (10 : ℝ) / 11 < Real.cos (Real.pi / 8) := by nlinarith [hcos_pos]
  rw [chebyshevMeshConst_def, show (2 : ℝ) * 4 = 8 by norm_num]
  have hinv_lt : (Real.cos (Real.pi / 8))⁻¹ < 11 / 10 := by
    rw [inv_eq_one_div, div_lt_iff₀ hcos_pos]; linarith
  linarith

section PiecewiseMesh
variable {ι κ : Type*} {K : Set ℂ} [CompactSpace K]
  {J : Finset ι} {arcs : ι → ParametricArc} {n : ℕ}
  {s : Finset κ} {ξ : κ → K} {φ : κ → ℂ[X]}

/-- Maximum-modulus outer-boundary reduction and piecewise Chebyshev mesh bound
`‖L_n f‖_K = ‖L_n f‖_{∂K_out} ≤ c_m ‖L_n f‖_{Z_n^m}` for nodal polynomials of degree `≤ n`. -/
theorem norm_nodalProjCLM_apply_eq_outerBoundary_and_le_mesh (hKne : K.Nonempty)
    (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    (hout : Complex.outerBoundary K ⊆ piecewiseCurveImage J arcs)
    (hn : 1 ≤ n) {m : ℝ} (hm : 1 < m) (ξ : κ → K)
    (hφ : ∀ j ∈ s, φ j ∈ Polynomial.degreeLE ℂ n) (f : C(K, ℂ)) :
    ‖nodalProjCLM s ξ φ f‖ =
        Set.supNormOn (Complex.outerBoundary K) (nodalProjPoly s ξ φ f).eval ∧
      Set.supNormOn (Complex.outerBoundary K) (nodalProjPoly s ξ φ f).eval ≤
        chebyshevMeshConst m * Set.supNormOn (piecewiseChebyshevMesh J arcs m n : Set ℂ)
          (nodalProjPoly s ξ φ f).eval := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let p := nodalProjPoly s ξ φ f
  have hp : p ∈ Polynomial.degreeLE ℂ n := nodalProjPoly_mem_degreeLE (ξ := ξ) hφ f
  refine ⟨by rw [nodalProjCLM_def, norm_toContinuousMapOn_eq_supNormOn,
    Complex.supNormOn_eval_eq_outerBoundary hK hKne p], ?_⟩
  exact (Set.supNormOn_mono hout (Set.bddAbove_norm_image_of_isCompact
    (isCompact_piecewiseCurveImage harcs) p.continuous.continuousOn)).trans
    (supNormOn_piecewiseCurveImage_le_piecewiseChebyshevMesh harcs hn hm hp)

/-- **Piecewise Chebyshev mesh Lebesgue sandwich**: on any compact planar set `K` with outer
boundary on a finite union `Γ ⊆ K` of parametric arcs (`n ≥ 1`, `m > 1`),
`‖λ_n‖_{Z_n^m} ≤ ‖L_n‖ ≤ c_m ‖λ_n‖_{Z_n^m}`. -/
theorem lebesgue_norm_sandwich_piecewiseChebyshevMesh
    (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    (hout : Complex.outerBoundary K ⊆ piecewiseCurveImage J arcs)
    (hsub : piecewiseCurveImage J arcs ⊆ K) (hn : 1 ≤ n) {m : ℝ} (hm : 1 < m)
    (hL : IsNodalPolyProjection K n s ξ φ) :
    Set.supNormOn (piecewiseChebyshevMesh J arcs m n : Set ℂ)
        (lebesgueFunction s φ) ≤ ‖nodalProjCLM s ξ φ‖ ∧
      ‖nodalProjCLM s ξ φ‖ ≤ chebyshevMeshConst m *
        Set.supNormOn (piecewiseChebyshevMesh J arcs m n : Set ℂ)
          (lebesgueFunction s φ) :=
  lebesgue_norm_sandwich_of_degreeLENorming
    (isDegreeLENorming_of_outerBoundary_subset_piecewiseCurve
      (isCompact_iff_compactSpace.mpr inferInstance) harcs hout hsub hn hm) hL

/-- **Piecewise Chebyshev mesh Lebesgue defect bound**: under the piecewise parametric outer
boundary hypotheses (`n ≥ 1`, `m > 1`), `0 ≤ ‖L_n‖ - ‖λ_n‖_{Z_n^m} ≤ (c_m - 1) ‖L_n‖`. -/
theorem lebesgue_norm_error_piecewiseChebyshevMesh
    (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    (hout : Complex.outerBoundary K ⊆ piecewiseCurveImage J arcs)
    (hsub : piecewiseCurveImage J arcs ⊆ K) (hn : 1 ≤ n) {m : ℝ} (hm : 1 < m)
    (hL : IsNodalPolyProjection K n s ξ φ) :
    0 ≤ ‖nodalProjCLM s ξ φ‖ -
        Set.supNormOn (piecewiseChebyshevMesh J arcs m n : Set ℂ)
          (lebesgueFunction s φ) ∧
      ‖nodalProjCLM s ξ φ‖ -
        Set.supNormOn (piecewiseChebyshevMesh J arcs m n : Set ℂ)
          (lebesgueFunction s φ) ≤
        (chebyshevMeshConst m - 1) * ‖nodalProjCLM s ξ φ‖ := by
  obtain ⟨h0, _, _, hup⟩ := lebesgue_norm_sub_bounds_of_degreeLENorming
    (isDegreeLENorming_of_outerBoundary_subset_piecewiseCurve
      (isCompact_iff_compactSpace.mpr inferInstance) harcs hout hsub hn hm) hL
  exact ⟨h0, hup⟩

/-- **Asymptotic convergence of mesh Lebesgue norms (`m : ℝ → ∞`)**: when `(s, ξ, φ)` is
independent of `m`, `‖λ_n‖_{Z_n^m} → ‖L_n‖` as `m → ∞`. -/
theorem tendsto_mesh_lebesgue_norm_atTop (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    (hout : Complex.outerBoundary K ⊆ piecewiseCurveImage J arcs)
    (hsub : piecewiseCurveImage J arcs ⊆ K) (hn : 1 ≤ n)
    (hL : IsNodalPolyProjection K n s ξ φ) :
    Filter.Tendsto
      (fun m : ℝ ↦ Set.supNormOn (piecewiseChebyshevMesh J arcs m n : Set ℂ)
        (lebesgueFunction s φ))
      Filter.atTop (𝓝 ‖nodalProjCLM s ξ φ‖) := by
  have hlow_lim : Filter.Tendsto
      (fun m : ℝ ↦ (chebyshevMeshConst m)⁻¹ * ‖nodalProjCLM s ξ φ‖)
      Filter.atTop (𝓝 ‖nodalProjCLM s ξ φ‖) := by
    simpa [inv_one, one_mul] using
      (tendsto_chebyshevMeshConst_atTop_one.inv₀ one_ne_zero).mul_const
        ‖nodalProjCLM s ξ φ‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
    ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun m hm ↦ ?_)
    ((Filter.eventually_gt_atTop (1 : ℝ)).mono fun m hm ↦
      (lebesgue_norm_sandwich_piecewiseChebyshevMesh harcs hout hsub hn hm hL).1)
  rw [inv_mul_eq_div, div_le_iff₀' (chebyshevMeshConst_pos hm)]
  exact (lebesgue_norm_sandwich_piecewiseChebyshevMesh harcs hout hsub hn hm hL).2

/-- **Integer-sequence convergence of mesh Lebesgue norms (`m : ℕ → ∞`)**: when `(s, ξ, φ)` is
independent of `m`, `‖λ_n‖_{Z_n^m} → ‖L_n‖` along integer oversampling factors `m → ∞`. -/
theorem tendsto_mesh_lebesgue_norm_nat_atTop (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    (hout : Complex.outerBoundary K ⊆ piecewiseCurveImage J arcs)
    (hsub : piecewiseCurveImage J arcs ⊆ K) (hn : 1 ≤ n)
    (hL : IsNodalPolyProjection K n s ξ φ) :
    Filter.Tendsto
      (fun m : ℕ ↦ Set.supNormOn (piecewiseChebyshevMesh J arcs (m : ℝ) n : Set ℂ)
        (lebesgueFunction s φ))
      Filter.atTop (𝓝 ‖nodalProjCLM s ξ φ‖) :=
  (tendsto_mesh_lebesgue_norm_atTop harcs hout hsub hn hL).comp tendsto_natCast_atTop_atTop

/-- **Relative error estimate for mesh Lebesgue constants**: for every `n ≥ 1`, `m > 1`, and
nodal polynomial projection `L_n` (even if the sampling nodes depend on `m`),
`0 ≤ (‖L_n‖ - ‖λ_n‖_{Z_n^m}) / ‖L_n‖ ≤ c_m - 1 = (1 - cos(π / (2m))) / cos(π / (2m))`. -/
theorem lebesgue_norm_relative_error_le (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    (hout : Complex.outerBoundary K ⊆ piecewiseCurveImage J arcs)
    (hsub : piecewiseCurveImage J arcs ⊆ K) (hn : 1 ≤ n) {m : ℝ} (hm : 1 < m)
    (hL : IsNodalPolyProjection K n s ξ φ) :
    0 ≤ (‖nodalProjCLM s ξ φ‖ -
          Set.supNormOn (piecewiseChebyshevMesh J arcs m n : Set ℂ)
            (lebesgueFunction s φ)) / ‖nodalProjCLM s ξ φ‖ ∧
      (‖nodalProjCLM s ξ φ‖ -
          Set.supNormOn (piecewiseChebyshevMesh J arcs m n : Set ℂ)
            (lebesgueFunction s φ)) / ‖nodalProjCLM s ξ φ‖ ≤
        chebyshevMeshConst m - 1 ∧
      chebyshevMeshConst m - 1 =
        (1 - Real.cos (Real.pi / (2 * m))) / Real.cos (Real.pi / (2 * m)) := by
  obtain ⟨h0, h1, h2⟩ := lebesgue_norm_relative_error_of_degreeLENorming
    (isDegreeLENorming_of_outerBoundary_subset_piecewiseCurve
      (isCompact_iff_compactSpace.mpr inferInstance) harcs hout hsub hn hm) hL
  exact ⟨h0, h1.trans h2, chebyshevMeshConst_sub_one_eq hm⟩

/-- **Relative error `< 10%` at `m = 4`**: evaluating the Lebesgue function on `Z_n^4` (`n ≥ 1`)
approximates the Lebesgue constant `‖L_n‖` with relative error strictly less than `1 / 10`. -/
theorem lebesgue_norm_relative_error_four_lt_one_tenth
    (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    (hout : Complex.outerBoundary K ⊆ piecewiseCurveImage J arcs)
    (hsub : piecewiseCurveImage J arcs ⊆ K) (hn : 1 ≤ n)
    (hL : IsNodalPolyProjection K n s ξ φ) :
    0 ≤ (‖nodalProjCLM s ξ φ‖ -
          Set.supNormOn (piecewiseChebyshevMesh J arcs 4 n : Set ℂ)
            (lebesgueFunction s φ)) / ‖nodalProjCLM s ξ φ‖ ∧
      (‖nodalProjCLM s ξ φ‖ -
          Set.supNormOn (piecewiseChebyshevMesh J arcs 4 n : Set ℂ)
            (lebesgueFunction s φ)) / ‖nodalProjCLM s ξ φ‖ < 1 / 10 := by
  obtain ⟨h0, hle, _⟩ :=
    lebesgue_norm_relative_error_le harcs hout hsub hn (by norm_num : (1 : ℝ) < 4) hL
  exact ⟨h0, hle.trans_lt chebyshevMeshConst_four_sub_one_lt_one_tenth⟩

/-- **Computable absolute error estimate on piecewise Chebyshev meshes**: for every `n ≥ 1`,
`m > 1`, and nodal polynomial projection `L_n`,
`0 ≤ ‖L_n‖ - ‖λ_n‖_{Z_n^m} ≤ (c_m - 1) ‖λ_n‖_{Z_n^m}`. -/
theorem lebesgue_norm_abs_error_le (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    (hout : Complex.outerBoundary K ⊆ piecewiseCurveImage J arcs)
    (hsub : piecewiseCurveImage J arcs ⊆ K) (hn : 1 ≤ n) {m : ℝ} (hm : 1 < m)
    (hL : IsNodalPolyProjection K n s ξ φ) :
    0 ≤ ‖nodalProjCLM s ξ φ‖ -
        Set.supNormOn (piecewiseChebyshevMesh J arcs m n : Set ℂ)
          (lebesgueFunction s φ) ∧
      ‖nodalProjCLM s ξ φ‖ -
        Set.supNormOn (piecewiseChebyshevMesh J arcs m n : Set ℂ)
          (lebesgueFunction s φ) ≤
        (chebyshevMeshConst m - 1) *
          Set.supNormOn (piecewiseChebyshevMesh J arcs m n : Set ℂ)
            (lebesgueFunction s φ) :=
  lebesgue_norm_abs_error_of_degreeLENorming
    (isDegreeLENorming_of_outerBoundary_subset_piecewiseCurve
      (isCompact_iff_compactSpace.mpr inferInstance) harcs hout hsub hn hm) hL

end PiecewiseMesh

/-! ### 3. Concrete Instantiation on the Closed Unit Disk -/

/-- The standard trigonometric arc `[0, 2π] → ∂𝔻`, `θ ↦ cos θ + i sin θ`, parametrizing `∂𝔻`. -/
noncomputable def unitCircleParametricArc (kind : ChebyshevNodeKind) : ParametricArc :=
  .trigonometric kind 0 (2 * Real.pi) 1
    (fun θ : ℝ ↦ (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))

/-- Definitional unfolding of `unitCircleParametricArc`. -/
theorem unitCircleParametricArc_def (kind : ChebyshevNodeKind) :
    unitCircleParametricArc kind =
      .trigonometric kind 0 (2 * Real.pi) 1
        (fun θ : ℝ ↦ (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) := by
  rfl

/-- `unitCircleParametricArc kind` is a valid degree-`1` trigonometric arc wrapping
`Complex.outerBoundary (Metric.closedBall 0 1)` inside `Metric.closedBall 0 1`. -/
theorem isParametricArc_unitCircle_and_outerBoundary (kind : ChebyshevNodeKind) :
    IsParametricArc (unitCircleParametricArc kind) ∧
      Complex.outerBoundary (Metric.closedBall (0 : ℂ) 1) ⊆
        piecewiseCurveImage ({()} : Finset Unit) (fun _ ↦ unitCircleParametricArc kind) ∧
      piecewiseCurveImage ({()} : Finset Unit) (fun _ ↦ unitCircleParametricArc kind) ⊆
        Metric.closedBall (0 : ℂ) 1 := by
  have htrig : Complex.IsTrigPolyDegLE 1
      (fun θ : ℝ ↦ (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) :=
    (Complex.isTrigPolyDegLE_cos_sin (le_rfl : 1 ≤ 1) 1 Complex.I).congr fun θ ↦ by
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have harc : IsParametricArc (unitCircleParametricArc kind) := by
    rw [unitCircleParametricArc_def, isParametricArc_trigonometric]
    exact ⟨by positivity, by linarith, le_rfl, htrig⟩
  have himg_sub : piecewiseCurveImage ({()} : Finset Unit)
      (fun _ ↦ unitCircleParametricArc kind) ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro w hw; rw [mem_piecewiseCurveImage_iff] at hw; rcases hw with ⟨_, _, hw⟩
    rw [unitCircleParametricArc_def, ParametricArc.image_trigonometric,
      mem_trigCurveImage_iff] at hw
    rcases hw with ⟨θ, _, rfl⟩
    have hmul : ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
    rw [mem_closedBall_zero_iff, hmul, Complex.norm_exp_ofReal_mul_I]
  refine ⟨harc, ?_, himg_sub⟩
  rw [Complex.outerBoundary_closedBall]; intro w hw; rw [mem_sphere_zero_iff_norm] at hw
  let θ₀ : ℝ := Complex.arg w
  let θ : ℝ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp only [θ]; split_ifs with h0
    · exact ⟨h0, (Complex.arg_le_pi w).trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩
  have hexp_θ : Complex.exp ((θ : ℂ) * Complex.I) = w := by
    have hexp₀ : Complex.exp ((θ₀ : ℂ) * Complex.I) = w := by
      simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
    dsimp only [θ]; split_ifs with h0
    · exact hexp₀
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexp₀,
        show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; rfl,
        Complex.exp_two_pi_mul_I, mul_one]
  rw [mem_piecewiseCurveImage_iff]; refine ⟨(), Finset.mem_singleton_self (), ?_⟩
  rw [unitCircleParametricArc_def, ParametricArc.image_trigonometric, mem_trigCurveImage_iff]
  refine ⟨θ, hθ_mem, ?_⟩
  rw [← hexp_θ, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring

/-- Unconditional existence of `n + 1` distinct interpolation nodes in `Metric.closedBall 0 1`
together with the mesh Lebesgue sandwich, `< 10%` relative error at `m = 4`, and `m → ∞`
convergence for degree-`n` Lagrange interpolation (`n ≥ 1`). -/
theorem unitDisk_lagrange_lebesgue_bounds (kind : ChebyshevNodeKind) {n : ℕ} (hn : 1 ≤ n) :
    ∃ ξ : Fin (n + 1) → Metric.closedBall (0 : ℂ) 1, Function.Injective ξ ∧
      let φ := fun j : Fin (n + 1) ↦ Lagrange.basis Finset.univ (Subtype.val ∘ ξ) j
      let arcs : Unit → ParametricArc := fun _ ↦ unitCircleParametricArc kind
      (Set.supNormOn (piecewiseChebyshevMesh ({()} : Finset Unit) arcs 4 n : Set ℂ)
          (lebesgueFunction Finset.univ φ) ≤
        ‖nodalProjCLM Finset.univ ξ φ‖) ∧
      ((‖nodalProjCLM Finset.univ ξ φ‖ -
          Set.supNormOn (piecewiseChebyshevMesh ({()} : Finset Unit) arcs 4 n : Set ℂ)
            (lebesgueFunction Finset.univ φ)) /
          ‖nodalProjCLM Finset.univ ξ φ‖ < 1 / 10) ∧
      Filter.Tendsto
        (fun m : ℕ ↦
          Set.supNormOn (piecewiseChebyshevMesh ({()} : Finset Unit) arcs (m : ℝ) n : Set ℂ)
            (lebesgueFunction Finset.univ φ))
        Filter.atTop (𝓝 ‖nodalProjCLM Finset.univ ξ φ‖) := by
  let ξ : Fin (n + 1) → Metric.closedBall (0 : ℂ) 1 := fun j ↦
    ⟨((j : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ), mem_closedBall_zero_iff.mpr <| by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr j.isLt.le)⟩
  have hξ : Function.Injective ξ := fun i j hij ↦ by
    have h := Subtype.ext_iff.mp hij; dsimp only [ξ] at h
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact Fin.ext (Nat.cast_injective (R := ℂ) (by rwa [div_left_inj₀ hne] at h))
  obtain ⟨harc, hout, hsub⟩ := isParametricArc_unitCircle_and_outerBoundary kind
  have harcs : ∀ j ∈ ({()} : Finset Unit), IsParametricArc (unitCircleParametricArc kind) :=
    fun _ _ ↦ harc
  have hL := isNodalPolyProjection_lagrange hξ
  exact ⟨ξ, hξ, (lebesgue_norm_sandwich_piecewiseChebyshevMesh harcs hout hsub hn
      (by norm_num : (1 : ℝ) < 4) hL).1,
    (lebesgue_norm_relative_error_four_lt_one_tenth harcs hout hsub hn hL).2,
    tendsto_mesh_lebesgue_norm_nat_atTop harcs hout hsub hn hL⟩

end Papers.arxiv_2311_06511
end
