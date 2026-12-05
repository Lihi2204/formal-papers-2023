module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Ciaci, "On the transfinite
   symmetric strong diameter two property", arXiv:2302.14414, https://arxiv.org/abs/2302.14414v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14414.Defs
public import PaperLib.Analysis.NormedSpace.InjectiveTensorDual
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.Analysis.Normed.Module.TensorProduct.Completion

import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Projective Tensor Products and $\mathrm{SSD2P}_\kappa$

This module formalizes Theorem 2.7 and Remark 2.8 from Section 2.2 of Stefano Ciaci, *On the
transfinite symmetric strong
diameter two property* (`arXiv:2302.14414`):

- `Papers.arxiv_2302_14414.completedProjectiveTensor_hasTransfiniteSSD2P`: preservation of
  $\mathrm{SSD2P}_\kappa$ under completed projective tensor products.
- `Papers.arxiv_2302_14414.IsKappaOctahedral`,
  `Papers.arxiv_2302_14414.IsKappaOctahedral.anti`,
  `Papers.arxiv_2302_14414.HasTransfiniteSSD2P.isKappaOctahedral_predual`,
  `Papers.arxiv_2302_14414.not_isKappaOctahedral_injectiveTensor_lp_one_lp_three_halves`, and
  `Papers.arxiv_2302_14414.not_hasTransfiniteSSD2P_completedProjectiveTensor_lp_infty_lp_three`:
  $\kappa$-octahedrality, duality between $\mathrm{SSD2P}_\kappa$ of $Z^*$ and
  $\kappa$-octahedrality of $Z$ (Ciaci–Langemets–Lissitsin 2022, Theorem 3.2), Ryan's duality
  $\ell_\infty(\kappa) \hat{\otimes}_\pi \ell_3^3 \cong
  (\ell_1(\kappa) \hat{\otimes}_\varepsilon \ell_{3/2}^3)^*$
  (Ryan 2002, Theorem 5.3), and the counterexample showing that $\mathrm{SSD2P}_\kappa$ on a
  single factor does not pass to the projective tensor product.

## Source correspondence

- `main.tex`, `\label{subsection: tensor product}` (lines 242–291).

## Formalization notes

None.
-/

public section

open Filter Metric Set
open scoped Cardinal ENNReal TensorProduct Topology

namespace Papers.arxiv_2302_14414

universe u

/-! ### Theorem 2.7 -/

section ProjectiveTensorProduct

open TauCeti

private lemma exists_pure_tensor_eval_ge {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : StrongDual ℝ (CompletedProjectiveTensor ℝ X Y)} (hφ : ‖φ‖ = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ (x : X) (y : Y), x ∈ Metric.sphere (0 : X) 1 ∧ y ∈ Metric.sphere (0 : Y) 1 ∧
      r ≤ φ ((⟨x ⊗ₜ y⟩ : ProjectiveTensor ℝ X Y) : CompletedProjectiveTensor ℝ X Y) := by
  let B := (CompletedProjectiveTensor.liftIsometry ℝ X Y ℝ).symm φ
  have hB_norm : ‖B‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hφ]
  obtain ⟨wx, hwx⟩ := B.exists_mul_lt_of_lt_opNorm hr0 (by rw [hB_norm]; exact hr1)
  have hwx_pos : 0 < ‖wx‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hwx
  let x : X := ‖wx‖⁻¹ • wx
  have hx_sph : x ∈ Metric.sphere (0 : X) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwx_pos.le),
      inv_mul_cancel₀ hwx_pos.ne']
  have hBx_gt : r < ‖B x‖ := by
    dsimp [x]; rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwx_pos.le),
      mul_comm, lt_mul_inv_iff₀ hwx_pos]; exact hwx
  obtain ⟨wy, hwy⟩ := (B x).exists_mul_lt_of_lt_opNorm hr0 hBx_gt
  have hwy_pos : 0 < ‖wy‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hwy
  let sgn : ℝ := if 0 ≤ B x wy then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  refine ⟨x, (sgn * ‖wy‖⁻¹) • wy, hx_sph, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_mul, Real.norm_eq_abs, hsgn_abs, one_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hwy_pos.le), inv_mul_cancel₀ hwy_pos.ne']
  · have hmul : sgn * B x wy = |B x wy| := by
      dsimp [sgn]; split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    have hlt : r < |B x wy| * ‖wy‖⁻¹ := by
      rw [← Real.norm_eq_abs]; exact (lt_mul_inv_iff₀ hwy_pos).mpr hwy
    rw [← CompletedProjectiveTensor.liftIsometry_symm_apply_apply φ, map_smul, smul_eq_mul,
      mul_comm sgn ‖wy‖⁻¹, mul_assoc, hmul, mul_comm]
    exact hlt.le

private lemma norm_completed_tmul_add_le {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x x' : X} {y y' : Y}
    (hadd_x : x + x' ∈ Metric.closedBall (0 : X) 1)
    (hsub_x : x - x' ∈ Metric.closedBall (0 : X) 1)
    (hadd_y : y + y' ∈ Metric.closedBall (0 : Y) 1)
    (hsub_y : y - y' ∈ Metric.closedBall (0 : Y) 1) :
    ‖((⟨x ⊗ₜ y⟩ : ProjectiveTensor ℝ X Y) : CompletedProjectiveTensor ℝ X Y) +
        ((⟨x' ⊗ₜ y'⟩ : ProjectiveTensor ℝ X Y) : CompletedProjectiveTensor ℝ X Y)‖ ≤ 1 := by
  let ptmul (a : X) (b : Y) : CompletedProjectiveTensor ℝ X Y :=
    (⟨a ⊗ₜ b⟩ : ProjectiveTensor ℝ X Y)
  have hid : ptmul x y + ptmul x' y' =
      (1 / 2 : ℝ) • ptmul (x + x') (y + y') + (1 / 2 : ℝ) • ptmul (x - x') (y - y') := by
    dsimp [ptmul]
    rw [← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_smul,
      ← UniformSpace.Completion.coe_add, ← UniformSpace.Completion.coe_add]
    congr 1; ext
    simp only [ProjectiveTensor.toTensorProduct_add, ProjectiveTensor.toTensorProduct_smul,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub]
    module
  rw [show ((⟨x ⊗ₜ y⟩ : ProjectiveTensor ℝ X Y) : CompletedProjectiveTensor ℝ X Y) +
      ((⟨x' ⊗ₜ y'⟩ : ProjectiveTensor ℝ X Y) : CompletedProjectiveTensor ℝ X Y) =
      ptmul x y + ptmul x' y' from rfl, hid]
  calc ‖(1 / 2 : ℝ) • ptmul (x + x') (y + y') + (1 / 2 : ℝ) • ptmul (x - x') (y - y')‖
      ≤ ‖(1 / 2 : ℝ) • ptmul (x + x') (y + y')‖ +
        ‖(1 / 2 : ℝ) • ptmul (x - x') (y - y')‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖ptmul (x + x') (y + y')‖ +
        (1 / 2 : ℝ) * ‖ptmul (x - x') (y - y')‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * (‖x + x'‖ * ‖y + y'‖) + (1 / 2 : ℝ) * (‖x - x'‖ * ‖y - y'‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (CompletedProjectiveTensor.norm_coe_tmul_le _ _) (by norm_num))
          (mul_le_mul_of_nonneg_left (CompletedProjectiveTensor.norm_coe_tmul_le _ _) (by norm_num))
    _ ≤ (1 / 2 : ℝ) * (1 * 1) + (1 / 2 : ℝ) * (1 * 1) := by
        have h1 : ‖x + x'‖ ≤ 1 := by simpa using hadd_x
        have h2 : ‖y + y'‖ ≤ 1 := by simpa using hadd_y
        have h3 : ‖x - x'‖ ≤ 1 := by simpa using hsub_x
        have h4 : ‖y - y'‖ ≤ 1 := by simpa using hsub_y
        nlinarith [norm_nonneg (x + x'), norm_nonneg (y + y'),
          norm_nonneg (x - x'), norm_nonneg (y - y')]
    _ = 1 := by norm_num

/-- Stability of $\mathrm{SSD2P}_\kappa$ under completed projective tensor products: if Banach
spaces `X` and `Y` enjoy
$\mathrm{SSD2P}_\kappa$, then `TauCeti.CompletedProjectiveTensor ℝ X Y` also enjoys
$\mathrm{SSD2P}_\kappa$. -/
theorem completedProjectiveTensor_hasTransfiniteSSD2P {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {κ : Cardinal.{u}} (hX : HasTransfiniteSSD2P X κ) (hY : HasTransfiniteSSD2P Y κ) :
    HasTransfiniteSSD2P (CompletedProjectiveTensor ℝ X Y) κ := by
  classical
  intro 𝒜 h𝒜 h𝒜card ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨{0}, 0, by simp, fun φ _ ↦ ⟨0, mem_singleton 0, by simp; linarith⟩,
      by simp, fun u hu ↦ by simp [mem_singleton_iff.mp hu], by simp; linarith⟩
  push Not at hε1
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h1ε_lt : 1 - ε < 1 := by linarith
  let r₃ : ℝ := (1 - ε) ^ ((1 : ℝ) / 3)
  let r₂ : ℝ := (1 - ε) ^ ((1 : ℝ) / 2)
  have hr₃_pos : 0 < r₃ := Real.rpow_pos_of_pos h1ε_pos _
  have hr₃_lt : r₃ < 1 := Real.rpow_lt_one h1ε_pos.le h1ε_lt (by norm_num)
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos h1ε_pos _
  have hr₂_lt : r₂ < 1 := Real.rpow_lt_one h1ε_pos.le h1ε_lt (by norm_num)
  have hr₂_mul_r₂ : r₂ * r₂ = 1 - ε := by
    dsimp [r₂]
    rw [← Real.rpow_add h1ε_pos]
    norm_num
  have hr₃_cube : r₃ * (r₃ * r₃) = 1 - ε := by
    dsimp [r₃]
    rw [← Real.rpow_add h1ε_pos, ← Real.rpow_add h1ε_pos]
    norm_num
  have hr₂_le_r₃ : r₂ ≤ r₃ := by
    have hcube_le_sq : r₃ * (r₃ * r₃) ≤ r₃ * r₃ := by nlinarith [sq_nonneg r₃]
    have hsq : r₂ * r₂ ≤ r₃ * r₃ := by
      rw [hr₂_mul_r₂, ← hr₃_cube]; exact hcube_le_sq
    have hpos_sum : 0 < r₃ + r₂ := add_pos hr₃_pos hr₂_pos
    have hprod : (r₃ - r₂) * (r₃ + r₂) = r₃ * r₃ - r₂ * r₂ := by ring
    nlinarith
  let Bform (φ : 𝒜) := (CompletedProjectiveTensor.liftIsometry ℝ X Y ℝ).symm φ.1
  choose xB yB hxB_sph hyB_sph hB_eval using fun φ : 𝒜 ↦
    exists_pure_tensor_eval_ge (by simpa using h𝒜 φ.2) hr₃_pos.le hr₃_lt
  let L₁ (φ : 𝒜) : StrongDual ℝ X := (Bform φ).flip (yB φ)
  have hL₁_norm_ge : ∀ φ : 𝒜, r₃ ≤ ‖L₁ φ‖ := fun φ ↦ by
    have heval : r₃ ≤ L₁ φ (xB φ) := by
      have h1 : L₁ φ (xB φ) = φ.1 ((⟨xB φ ⊗ₜ yB φ⟩ : ProjectiveTensor ℝ X Y) :
          CompletedProjectiveTensor ℝ X Y) :=
        CompletedProjectiveTensor.liftIsometry_symm_apply_apply φ.1 (xB φ) (yB φ)
      rw [h1]
      exact hB_eval φ
    have hx1 : ‖xB φ‖ = 1 := by simpa using hxB_sph φ
    exact heval.trans ((Real.le_norm_self _).trans
      (((L₁ φ).le_opNorm _).trans (by rw [hx1, mul_one])))
  have hL₁_ne : ∀ φ : 𝒜, L₁ φ ≠ 0 := fun φ h0 ↦ by
    have h := hL₁_norm_ge φ; rw [h0, norm_zero] at h; linarith
  let φ' (φ : 𝒜) : StrongDual ℝ X := ‖L₁ φ‖⁻¹ • L₁ φ
  have hφ'_sph : Set.range φ' ⊆ Metric.sphere (0 : StrongDual ℝ X) 1 := by
    rintro _ ⟨φ, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    dsimp [φ']
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hL₁_ne φ))]
  have hφ'_card : #(Set.range φ') < κ := Cardinal.mk_range_le.trans_lt h𝒜card
  obtain ⟨Bx, x, hBx_ball, hBx_norms, hx_ball, hBx_x, hx_norm⟩ :=
    hX (Set.range φ') hφ'_sph hφ'_card (1 - r₃) (sub_pos.mpr hr₃_lt)
  rw [sub_sub_cancel] at hBx_norms hx_norm
  choose x' hx'_B hx'_eval using fun φ : 𝒜 ↦ hBx_norms (φ' φ) ⟨φ, rfl⟩
  have hB_x'yB : ∀ φ : 𝒜, r₃ * r₃ ≤ Bform φ (x' φ) (yB φ) := fun φ ↦ by
    have hev := hx'_eval φ
    dsimp [φ'] at hev
    rw [smul_apply, smul_eq_mul, inv_mul_eq_div,
      le_div_iff₀ (norm_pos_iff.mpr (hL₁_ne φ))] at hev
    have h1 : r₃ * r₃ ≤ r₃ * ‖L₁ φ‖ :=
      mul_le_mul_of_nonneg_left (hL₁_norm_ge φ) hr₃_pos.le
    exact h1.trans hev
  let L₂ (φ : 𝒜) : StrongDual ℝ Y := Bform φ (x' φ)
  have hL₂_norm_ge : ∀ φ : 𝒜, r₃ * r₃ ≤ ‖L₂ φ‖ := fun φ ↦ by
    have hy1 : ‖yB φ‖ = 1 := by simpa using hyB_sph φ
    exact (hB_x'yB φ).trans ((Real.le_norm_self _).trans
      (((L₂ φ).le_opNorm _).trans (by rw [hy1, mul_one])))
  have hL₂_ne : ∀ φ : 𝒜, L₂ φ ≠ 0 := fun φ h0 ↦ by
    have h := hL₂_norm_ge φ; rw [h0, norm_zero] at h; nlinarith
  let φ'' (φ : 𝒜) : StrongDual ℝ Y := ‖L₂ φ‖⁻¹ • L₂ φ
  have hφ''_sph : Set.range φ'' ⊆ Metric.sphere (0 : StrongDual ℝ Y) 1 := by
    rintro _ ⟨φ, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    dsimp [φ'']
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hL₂_ne φ))]
  have hφ''_card : #(Set.range φ'') < κ := Cardinal.mk_range_le.trans_lt h𝒜card
  obtain ⟨By, y, hBy_ball, hBy_norms, hy_ball, hBy_y, hy_norm⟩ :=
    hY (Set.range φ'') hφ''_sph hφ''_card (1 - r₃) (sub_pos.mpr hr₃_lt)
  rw [sub_sub_cancel] at hBy_norms hy_norm
  choose y'' hy''_B hy''_eval using fun φ : 𝒜 ↦ hBy_norms (φ'' φ) ⟨φ, rfl⟩
  let u (φ : 𝒜) : CompletedProjectiveTensor ℝ X Y :=
    ((⟨x' φ ⊗ₜ y'' φ⟩ : ProjectiveTensor ℝ X Y) : CompletedProjectiveTensor ℝ X Y)
  let v : CompletedProjectiveTensor ℝ X Y :=
    ((⟨x ⊗ₜ y⟩ : ProjectiveTensor ℝ X Y) : CompletedProjectiveTensor ℝ X Y)
  refine ⟨Set.range u, v, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨φ, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine (CompletedProjectiveTensor.norm_coe_tmul_le (x' φ) (y'' φ)).trans ?_
    have hx'1 : ‖x' φ‖ ≤ 1 := by simpa using hBx_ball (hx'_B φ)
    have hy''1 : ‖y'' φ‖ ≤ 1 := by simpa using hBy_ball (hy''_B φ)
    nlinarith [norm_nonneg (x' φ), norm_nonneg (y'' φ)]
  · intro φ hφ
    refine ⟨u ⟨φ, hφ⟩, ⟨⟨φ, hφ⟩, rfl⟩, ?_⟩
    have hev := hy''_eval ⟨φ, hφ⟩
    dsimp [φ''] at hev
    rw [smul_apply, smul_eq_mul, inv_mul_eq_div,
      le_div_iff₀ (norm_pos_iff.mpr (hL₂_ne ⟨φ, hφ⟩))] at hev
    have heq : φ (u ⟨φ, hφ⟩) = L₂ ⟨φ, hφ⟩ (y'' ⟨φ, hφ⟩) :=
      (CompletedProjectiveTensor.liftIsometry_symm_apply_apply φ (x' ⟨φ, hφ⟩) (y'' ⟨φ, hφ⟩)).symm
    rw [heq]
    have hprod : 1 - ε ≤ r₃ * ‖L₂ ⟨φ, hφ⟩‖ := by
      rw [← hr₃_cube]
      exact mul_le_mul_of_nonneg_left (hL₂_norm_ge ⟨φ, hφ⟩) hr₃_pos.le
    exact hprod.trans hev
  · rw [mem_closedBall_zero_iff]
    refine (CompletedProjectiveTensor.norm_coe_tmul_le x y).trans ?_
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx_ball
    have hy1 : ‖y‖ ≤ 1 := by simpa using hy_ball
    nlinarith [norm_nonneg x, norm_nonneg y]
  · rintro _ ⟨φ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact norm_completed_tmul_add_le (hBx_x _ (hx'_B φ)).1 (hBx_x _ (hx'_B φ)).2
        (hBy_y _ (hy''_B φ)).1 (hBy_y _ (hy''_B φ)).2
    · rw [mem_closedBall_zero_iff]
      have hneg : -v =
          ((⟨(-x) ⊗ₜ y⟩ : ProjectiveTensor ℝ X Y) : CompletedProjectiveTensor ℝ X Y) := by
        rw [← UniformSpace.Completion.coe_neg]
        congr 1
        ext
        simp [TensorProduct.neg_tmul]
      rw [sub_eq_add_neg, hneg]
      exact norm_completed_tmul_add_le (by simpa [sub_eq_add_neg] using (hBx_x _ (hx'_B φ)).2)
        (by simpa [sub_neg_eq_add] using (hBx_x _ (hx'_B φ)).1)
        (hBy_y _ (hy''_B φ)).1 (hBy_y _ (hy''_B φ)).2
  · have hcross : ‖v‖ = ‖x‖ * ‖y‖ := by
      dsimp [v]
      rw [UniformSpace.Completion.norm_coe, ProjectiveTensor.norm_def,
        TensorProduct.projectiveSeminorm_tmul]
    rw [hcross, ← hr₂_mul_r₂]
    exact mul_le_mul (hr₂_le_r₃.trans hx_norm) (hr₂_le_r₃.trans hy_norm)
      hr₂_pos.le (norm_nonneg x)

end ProjectiveTensorProduct

/-! ### Remark 2.8 -/

section RemarkProjectiveTensor

open TauCeti

/-- A real normed space `Z` is **$\kappa$-octahedral** (Ciaci–Langemets–Lissitsin 2022,
Definition 5.3) if for every subset `A ⊆ S_Z` of cardinality `< κ` and every `ε > 0`, there
exists `y ∈ S_Z` such that `2 - ε ≤ ‖x + y‖` for all `x ∈ A`. -/
def IsKappaOctahedral (Z : Type u) [NormedAddCommGroup Z]
    (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Set Z), A ⊆ Metric.sphere (0 : Z) 1 → #A < κ →
    ∀ ε : ℝ, 0 < ε →
    ∃ y ∈ Metric.sphere (0 : Z) 1,
      ∀ x ∈ A, 2 - ε ≤ ‖x + y‖

/-- $\kappa$-octahedrality is downward monotone in the cardinal `κ`. -/
theorem IsKappaOctahedral.anti {Z : Type u} [NormedAddCommGroup Z]
    {κ₁ κ₂ : Cardinal.{u}} (h : IsKappaOctahedral Z κ₂) (hκ : κ₁ ≤ κ₂) :
    IsKappaOctahedral Z κ₁ :=
  fun A hA hAcard ε hε ↦ h A hA (hAcard.trans_le hκ) ε hε

/-- Ciaci–Langemets–Lissitsin 2022, Theorem 3.2
(cited in `\label{remark: prohective tensor product}`):
if the continuous dual `StrongDual ℝ Z` enjoys $\mathrm{SSD2P}_\kappa$, then `Z` is
$\kappa$-octahedral. -/
theorem HasTransfiniteSSD2P.isKappaOctahedral_predual {Z : Type u}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {κ : Cardinal.{u}}
    (h : HasTransfiniteSSD2P (StrongDual ℝ Z) κ) :
    IsKappaOctahedral Z κ := by
  classical
  intro A hA hAcard ε hε
  let j := NormedSpace.inclusionInDoubleDualLi ℝ (E := Z)
  let A_dd : Set (StrongDual ℝ (StrongDual ℝ Z)) := j '' A
  have hA_dd_sph : A_dd ⊆ Metric.sphere 0 1 := by
    rintro _ ⟨x, hxA, rfl⟩
    rw [mem_sphere_zero_iff_norm, j.norm_map]
    simpa using hA hxA
  have hA_dd_card : #A_dd < κ := (Cardinal.mk_image_eq j.injective).symm ▸ hAcard
  let δ : ℝ := min (ε / 6) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨B_dual, ψ, hB_ball, hB_norms, hψ_ball, hBψ_ball, hψ_norm⟩ :=
    h A_dd hA_dd_sph hA_dd_card δ hδ
  have hψ_pos : 0 < ‖ψ‖ := by
    have : δ ≤ 1 / 2 := min_le_right _ _
    linarith
  let r' : ℝ := 1 - 2 * δ
  have hr'_lt : r' < ‖ψ‖ := by dsimp [r']; linarith
  have hr'_nonneg : 0 ≤ r' := by
    dsimp [r']; have : δ ≤ 1 / 2 := min_le_right _ _; linarith
  obtain ⟨w, hw⟩ := ψ.exists_mul_lt_of_lt_opNorm hr'_nonneg hr'_lt
  have hw_pos : 0 < ‖w‖ := by
    by_contra hle
    have h0 : ‖w‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg w)
    rw [h0, norm_eq_zero.mp h0, map_zero, norm_zero, mul_zero] at hw
    have : δ ≤ 1 / 2 := min_le_right _ _
    linarith
  let sgn : ℝ := if 0 ≤ ψ w then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let y : Z := (sgn * ‖w‖⁻¹) • w
  refine ⟨y, ?_, fun x hxA ↦ ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_mul, Real.norm_eq_abs, hsgn_abs, one_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  · have hmul : sgn * ψ w = |ψ w| := by
      dsimp [sgn]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    have hψy : 1 - 2 * δ ≤ ψ y := by
      have heq : ψ y = |ψ w| * ‖w‖⁻¹ := by
        dsimp [y]; rw [map_smul, smul_eq_mul, mul_comm sgn ‖w‖⁻¹, mul_assoc, hmul, mul_comm]
      have hlt : r' < |ψ w| * ‖w‖⁻¹ := by
        rw [← Real.norm_eq_abs]; exact (lt_mul_inv_iff₀ hw_pos).mpr hw
      dsimp [r'] at hlt
      linarith
    obtain ⟨φ, hφB, hφx⟩ := hB_norms (j x) ⟨x, hxA, rfl⟩
    change 1 - δ ≤ φ x at hφx
    have hx1 : ‖x‖ = 1 := by simpa using hA hxA
    have hy1 : ‖y‖ = 1 := by
      rw [norm_smul, norm_mul, Real.norm_eq_abs, hsgn_abs, one_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hsub_le : ‖φ - ψ‖ ≤ 1 := by simpa using (hBψ_ball φ hφB).2
    have hadd_le : ‖φ + ψ‖ ≤ 1 := by simpa using (hBψ_ball φ hφB).1
    have hψx : -δ ≤ ψ x := by
      have h1 : φ x - ψ x ≤ 1 := by
        calc φ x - ψ x = (φ - ψ) x := rfl
          _ ≤ ‖(φ - ψ) x‖ := Real.le_norm_self _
          _ ≤ ‖φ - ψ‖ * ‖x‖ := (φ - ψ).le_opNorm x
          _ ≤ 1 * 1 := mul_le_mul hsub_le hx1.le (norm_nonneg x) zero_le_one
          _ = 1 := mul_one 1
      linarith
    have hφy : -2 * δ ≤ φ y := by
      have h1 : ψ y - φ y ≤ 1 := by
        calc ψ y - φ y = -((φ - ψ) y) := by simp [sub_eq_add_neg]
          _ ≤ |(φ - ψ) y| := neg_le_abs _
          _ = ‖(φ - ψ) y‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖φ - ψ‖ * ‖y‖ := (φ - ψ).le_opNorm y
          _ ≤ 1 * 1 := mul_le_mul hsub_le hy1.le (norm_nonneg y) zero_le_one
          _ = 1 := mul_one 1
      linarith
    have hδ_le : δ ≤ ε / 6 := min_le_left _ _
    calc 2 - ε ≤ (1 - δ) + (-δ) + (-2 * δ) + (1 - 2 * δ) := by linarith
      _ ≤ φ x + ψ x + φ y + ψ y := by linarith
      _ = (φ + ψ) (x + y) := by simp [map_add]; ring
      _ ≤ ‖(φ + ψ) (x + y)‖ := Real.le_norm_self _
      _ ≤ ‖φ + ψ‖ * ‖x + y‖ := (φ + ψ).le_opNorm _
      _ ≤ 1 * ‖x + y‖ := mul_le_mul_of_nonneg_right hadd_le (norm_nonneg _)
      _ = ‖x + y‖ := one_mul _

scoped instance instFactOneLeThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

scoped instance instFactOneLeThreeHalves : Fact (1 ≤ ((3 : ℝ≥0∞) / 2)) :=
  ⟨(ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num)⟩

scoped instance instHolderConjugateThreeThreeHalves :
    ENNReal.HolderConjugate (3 : ℝ≥0∞) ((3 : ℝ≥0∞) / 2) where
  inv_add_inv_eq_inv := by
    rw [ENNReal.inv_div (by norm_num) (by norm_num), inv_one, inv_eq_one_div, ← ENNReal.add_div,
      show (1 : ℝ≥0∞) + 2 = 3 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]

private lemma three_halves_toReal : ((3 : ℝ≥0∞) / 2).toReal = 3 / 2 := by
  rw [ENNReal.toReal_div]
  norm_num

private lemma tensor_exists_fin_sum {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (t : E ⊗[ℝ] F) :
    ∃ (m : ℕ) (a : Fin m → E) (b : Fin m → F), t = ∑ r : Fin m, a r ⊗ₜ b r := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact ⟨1, fun _ ↦ x, fun _ ↦ y, by simp⟩
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨m₁, a₁, b₁, rfl⟩ := ih₁
    obtain ⟨m₂, a₂, b₂, rfl⟩ := ih₂
    refine ⟨m₁ + m₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_⟩
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

private lemma two_mul_sum_abs_le_hadamard (a b c : ℝ) :
    2 * (|a| + |b| + |c|) ≤
      |a + b + c| + |a - b - c| + |-a + b - c| + |-a - b + c| := by
  rcases le_total 0 a with ha | ha <;>
    rcases le_total 0 b with hb | hb <;>
    rcases le_total 0 c with hc | hc <;>
    simp only [abs_of_nonneg, abs_of_nonpos, ha, hb, hc] <;>
    linarith [le_abs_self (a + b + c), neg_le_abs (a + b + c),
      le_abs_self (a - b - c), neg_le_abs (a - b - c),
      le_abs_self (-a + b - c), neg_le_abs (-a + b - c),
      le_abs_self (-a - b + c), neg_le_abs (-a - b + c)]

private def hadamardSign : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, 1]

private lemma abs_hadamardSign (m : Fin 4) (k : Fin 3) : |hadamardSign m k| = 1 := by
  fin_cases m <;> fin_cases k <;> simp [hadamardSign]

private lemma sum_hadamardSign_abs (a b c : ℝ) :
    2 * (|a| + |b| + |c|) ≤
      ∑ m : Fin 4, |∑ k : Fin 3, hadamardSign m k * ![a, b, c] k| := by
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_three, hadamardSign, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul, neg_one_mul]
  convert two_mul_sum_abs_le_hadamard a b c using 2

private noncomputable def completedProjectiveTensorCongr
    {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (e₁ : E₁ ≃ₗᵢ[ℝ] E₂) (e₂ : F₁ ≃ₗᵢ[ℝ] F₂) :
    CompletedProjectiveTensor ℝ E₁ F₁ ≃ₗᵢ[ℝ] CompletedProjectiveTensor ℝ E₂ F₂ := by
  let f₁ : E₁ →L[ℝ] E₂ := e₁.toLinearIsometry.toContinuousLinearMap
  let f₂ : F₁ →L[ℝ] F₂ := e₂.toLinearIsometry.toContinuousLinearMap
  let g₁ : E₂ →L[ℝ] E₁ := e₁.symm.toLinearIsometry.toContinuousLinearMap
  let g₂ : F₂ →L[ℝ] F₁ := e₂.symm.toLinearIsometry.toContinuousLinearMap
  let fwd := CompletedProjectiveTensor.mapL f₁ f₂
  let bwd := CompletedProjectiveTensor.mapL g₁ g₂
  have hfg₁ : g₁ ∘L f₁ = ContinuousLinearMap.id ℝ E₁ := by ext x; simp [g₁, f₁]
  have hfg₂ : g₂ ∘L f₂ = ContinuousLinearMap.id ℝ F₁ := by ext y; simp [g₂, f₂]
  have hgf₁ : f₁ ∘L g₁ = ContinuousLinearMap.id ℝ E₂ := by ext x; simp [g₁, f₁]
  have hgf₂ : f₂ ∘L g₂ = ContinuousLinearMap.id ℝ F₂ := by ext y; simp [g₂, f₂]
  have hbwd_fwd : bwd ∘L fwd = ContinuousLinearMap.id ℝ (CompletedProjectiveTensor ℝ E₁ F₁) := by
    rw [← CompletedProjectiveTensor.mapL_comp, hfg₁, hfg₂, CompletedProjectiveTensor.mapL_id]
  have hfwd_bwd : fwd ∘L bwd = ContinuousLinearMap.id ℝ (CompletedProjectiveTensor ℝ E₂ F₂) := by
    rw [← CompletedProjectiveTensor.mapL_comp, hgf₁, hgf₂, CompletedProjectiveTensor.mapL_id]
  have hfwd_norm_le : ∀ z, ‖fwd z‖ ≤ ‖z‖ := fun z ↦ by
    have hop : ‖fwd‖ ≤ 1 := by
      refine (CompletedProjectiveTensor.norm_mapL_le f₁ f₂).trans ?_
      have hf1 : ‖f₁‖ ≤ 1 := e₁.toLinearIsometry.norm_toContinuousLinearMap_le
      have hf2 : ‖f₂‖ ≤ 1 := e₂.toLinearIsometry.norm_toContinuousLinearMap_le
      nlinarith [norm_nonneg f₁, norm_nonneg f₂]
    exact (fwd.le_opNorm z).trans (by nlinarith [norm_nonneg z])
  have hbwd_norm_le : ∀ w, ‖bwd w‖ ≤ ‖w‖ := fun w ↦ by
    have hop : ‖bwd‖ ≤ 1 := by
      refine (CompletedProjectiveTensor.norm_mapL_le g₁ g₂).trans ?_
      have hg1 : ‖g₁‖ ≤ 1 := e₁.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      have hg2 : ‖g₂‖ ≤ 1 := e₂.symm.toLinearIsometry.norm_toContinuousLinearMap_le
      nlinarith [norm_nonneg g₁, norm_nonneg g₂]
    exact (bwd.le_opNorm w).trans (by nlinarith [norm_nonneg w])
  exact
    { fwd.toLinearMap with
      invFun := bwd
      left_inv := fun z ↦ by
        have h := DFunLike.congr_fun hbwd_fwd z
        simpa using h
      right_inv := fun w ↦ by
        have h := DFunLike.congr_fun hfwd_bwd w
        simpa using h
      norm_map' := fun z ↦ by
        refine le_antisymm (hfwd_norm_le z) ?_
        have hback : bwd (fwd z) = z := by
          have h := DFunLike.congr_fun hbwd_fwd z
          simpa using h
        calc ‖z‖ = ‖bwd (fwd z)‖ := by rw [hback]
          _ ≤ ‖fwd z‖ := hbwd_norm_le (fwd z) }

private lemma injectiveTensor_lp_one_hasSum_apply {α : Type u} [DecidableEq α]
    (u : InjectiveTensor ℝ (lp (fun _ : α ↦ ℝ) 1)
      (lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2)))
    {m : ℕ} (a : Fin m → lp (fun _ : α ↦ ℝ) 1)
    (b : Fin m → lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2))
    (hu_decomp : u.toTensorProduct = ∑ r : Fin m, a r ⊗ₜ b r)
    (φ : StrongDual ℝ (lp (fun _ : α ↦ ℝ) 1))
    (ψ : StrongDual ℝ (lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2))) :
    HasSum (fun i : α ↦ φ (lp.single 1 i 1) * ψ (∑ r : Fin m, (a r i) • b r))
      (ψ (TensorProduct.contractStrongDual ℝ _ _ u.toTensorProduct φ)) := by
  have h1 : ∀ r : Fin m, HasSum (fun i : α ↦ (φ (lp.single 1 i 1) * a r i) * ψ (b r))
      (φ (a r) * ψ (b r)) := fun r ↦ by
    simpa only [smul_eq_mul, mul_comm (a r _)] using
      (φ.hasSum_smul_lp_single ENNReal.one_ne_top (a r)).mul_right (ψ (b r))
  have h2 := hasSum_sum (s := Finset.univ) (fun r _ ↦ h1 r)
  have hfun : (fun i : α ↦ ∑ r : Fin m, (φ (lp.single 1 i 1) * a r i) * ψ (b r)) =
      fun i : α ↦ φ (lp.single 1 i 1) * ψ (∑ r : Fin m, (a r i) • b r) := by
    ext i
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_assoc]
  have hlim : ∑ r : Fin m, φ (a r) * ψ (b r) =
      ψ (TensorProduct.contractStrongDual ℝ _ _ u.toTensorProduct φ) := by
    rw [hu_decomp, map_sum, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [TensorProduct.contractStrongDual_tmul, map_smul, smul_eq_mul]
  rwa [hfun, hlim] at h2

private lemma injectiveTensor_lp_one_tsum_abs_le {α : Type u}
    (u : InjectiveTensor ℝ (lp (fun _ : α ↦ ℝ) 1)
      (lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2)))
    {m : ℕ} (a : Fin m → lp (fun _ : α ↦ ℝ) 1)
    (b : Fin m → lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2))
    (hu_decomp : u.toTensorProduct = ∑ r : Fin m, a r ⊗ₜ b r)
    {C : ℝ} (hu_norm : ‖u‖ ≤ C)
    (ψ : StrongDual ℝ (lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2))) (hψ : ‖ψ‖ ≤ 1) :
    Summable (fun i : α ↦ |ψ (∑ r : Fin m, (a r i) • b r)|) ∧
      ∑' i : α, |ψ (∑ r : Fin m, (a r i) • b r)| ≤ C := by
  classical
  let yOf (i : α) : lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2) := ∑ r : Fin m, (a r i) • b r
  have hfin : ∀ S : Finset α, ∑ i ∈ S, |ψ (yOf i)| ≤ C := by
    intro S
    let sgn (i : α) : ℝ := if 0 ≤ ψ (yOf i) then 1 else -1
    have hsgn_abs : ∀ i, |sgn i| = 1 := fun i ↦ by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_mul : ∀ i, sgn i * ψ (yOf i) = |ψ (yOf i)| := fun i ↦ by
      dsimp [sgn]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h0)]
    let φS : StrongDual ℝ (lp (fun _ : α ↦ ℝ) 1) :=
      ∑ i ∈ S, sgn i • lp.evalCLM ℝ (fun _ : α ↦ ℝ) 1 i
    have hφS_norm : ‖φS‖ ≤ 1 := by
      refine φS.opNorm_le_bound zero_le_one fun w ↦ ?_
      rw [one_mul, Real.norm_eq_abs]
      have hsum_w : HasSum (fun i : α ↦ ‖w i‖) ‖w‖ := by
        have hs := lp.hasSum_norm (p := (1 : ℝ≥0∞)) (by simp) w
        simpa [ENNReal.toReal_one] using hs
      calc |φS w| = |∑ i ∈ S, sgn i * w i| := by simp [φS, smul_eq_mul]
        _ ≤ ∑ i ∈ S, |sgn i * w i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ S, ‖w i‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, hsgn_abs, one_mul, Real.norm_eq_abs]
        _ ≤ ∑' i : α, ‖w i‖ := hsum_w.summable.sum_le_tsum S (fun _ _ ↦ norm_nonneg _)
        _ = ‖w‖ := hsum_w.tsum_eq
    have hφS_single : ∀ i : α, φS (lp.single 1 i 1) = if i ∈ S then sgn i else 0 := by
      intro i
      dsimp [φS]
      rw [sum_apply]
      simp only [smul_apply, lp.evalCLM_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
      split_ifs with hi
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro hnot; exact absurd hi hnot
      · refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
        simp [hki]
    have heval_eq : ψ (TensorProduct.contractStrongDual ℝ _ _ u.toTensorProduct φS) =
        ∑ i ∈ S, |ψ (yOf i)| := by
      rw [← (injectiveTensor_lp_one_hasSum_apply u a b hu_decomp φS ψ).tsum_eq,
        tsum_eq_sum (s := S)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hφS_single i]; split_ifs; exact hsgn_mul i
      · intro i hi
        rw [hφS_single i]; split_ifs; exact zero_mul _
    calc ∑ i ∈ S, |ψ (yOf i)|
        = ψ (TensorProduct.contractStrongDual ℝ _ _ u.toTensorProduct φS) := heval_eq.symm
      _ ≤ |ψ (TensorProduct.contractStrongDual ℝ _ _ u.toTensorProduct φS)| := le_abs_self _
      _ ≤ ‖ψ‖ * (TensorProduct.injectiveSeminorm ℝ _ _ u.toTensorProduct * ‖φS‖) := by
          rw [← Real.norm_eq_abs]
          exact (ψ.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left
              (TensorProduct.norm_contractStrongDual_apply_le _ _) (norm_nonneg ψ))
      _ ≤ 1 * (‖u‖ * 1) := by rw [← InjectiveTensor.norm_def]; gcongr
      _ ≤ C := by linarith
  exact ⟨summable_of_sum_le (fun _ ↦ abs_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) hfin⟩

private lemma injectiveTensor_lp_one_row_bound {α : Type u} [DecidableEq α] (i₀ : α)
    (u : InjectiveTensor ℝ (lp (fun _ : α ↦ ℝ) 1)
      (lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2)))
    {m : ℕ} (a : Fin m → lp (fun _ : α ↦ ℝ) 1)
    (b : Fin m → lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2))
    (hu_decomp : u.toTensorProduct = ∑ r : Fin m, a r ⊗ₜ b r)
    (hsumm_coord : ∀ k : Fin 3, Summable (fun i : α ↦ |(∑ r : Fin m, (a r i) • b r) k|))
    {δ : ℝ} (hδ : 0 < δ) (hδ_small : δ ≤ (10 : ℝ)⁻¹ ^ (7 : ℕ))
    (hu_norm : ‖u‖ ≤ 1 + δ) (j : Fin 3)
    (hnorm_u_sum : 2 - 3 * δ < ‖(⟨lp.single (E := fun _ : α ↦ ℝ) 1 i₀ 1 ⊗ₜ
      lp.single (E := fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2) j 1⟩ :
      InjectiveTensor ℝ (lp (fun _ : α ↦ ℝ) 1)
        (lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2))) + u‖) :
    1 - 3 * δ ≤ ∑' i : α, (|(∑ r : Fin m, (a r i) • b r) j| +
      (1 / 90 : ℝ) * ∑ k ∈ Finset.univ.erase j, |(∑ r : Fin m, (a r i) • b r) k|) := by
  let E := lp (fun _ : α ↦ ℝ) 1
  let F := lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2)
  let e₀ : E := lp.single (E := fun _ : α ↦ ℝ) 1 i₀ 1
  let bVec (k : Fin 3) : F := lp.single (E := fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2) k 1
  let yOf (i : α) : F := ∑ r : Fin m, (a r i) • b r
  have hne_top : ((3 : ℝ≥0∞) / 2) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have he₀_norm : ‖e₀‖ = 1 := by dsimp [e₀]; rw [lp.norm_single (by norm_num), norm_one]
  have hbVec_norm : ∀ k : Fin 3, ‖bVec k‖ = 1 := fun k ↦ by
    dsimp [bVec]; rw [lp.norm_single (by norm_num), norm_one]
  let u_sum : InjectiveTensor ℝ E F := ⟨e₀ ⊗ₜ bVec j⟩ + u
  have hδ_bound : 3 * δ < 2 := by
    have : δ ≤ 1 / 10 := hδ_small.trans (by norm_num)
    linarith
  have hex_pair : ∃ (φj : StrongDual ℝ E) (ψj : StrongDual ℝ F),
      ‖φj‖ ≤ 1 ∧ ‖ψj‖ ≤ 1 ∧
      2 - 3 * δ < |ψj (TensorProduct.contractStrongDual ℝ E F u_sum.toTensorProduct φj)| := by
    by_contra hnone
    push Not at hnone
    have hle : TensorProduct.injectiveSeminorm ℝ E F u_sum.toTensorProduct ≤ 2 - 3 * δ :=
      (TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one (by linarith)).mpr
        fun φ ψ hφ hψ ↦ by simpa [Real.norm_eq_abs] using hnone φ ψ hφ hψ
    rw [← InjectiveTensor.norm_def] at hle
    exact not_lt_of_ge hle hnorm_u_sum
  obtain ⟨φj, ψj, hφj, hψj, hgt⟩ := hex_pair
  obtain ⟨hsumm_j, _⟩ := injectiveTensor_lp_one_tsum_abs_le u a b hu_decomp hu_norm ψj hψj
  have hsplit : ψj (TensorProduct.contractStrongDual ℝ E F u_sum.toTensorProduct φj) =
      φj e₀ * ψj (bVec j) + ψj (TensorProduct.contractStrongDual ℝ E F u.toTensorProduct φj) := by
    dsimp [u_sum]
    rw [InjectiveTensor.toTensorProduct_add, map_add, add_apply, map_add,
      TensorProduct.contractStrongDual_tmul, map_smul, smul_eq_mul]
  have hterm2 : |ψj (TensorProduct.contractStrongDual ℝ E F u.toTensorProduct φj)| ≤ 1 + δ := by
    calc |ψj (TensorProduct.contractStrongDual ℝ E F u.toTensorProduct φj)|
        ≤ ‖ψj‖ * (TensorProduct.injectiveSeminorm ℝ E F u.toTensorProduct * ‖φj‖) := by
          rw [← Real.norm_eq_abs]
          exact (ψj.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left
              (TensorProduct.norm_contractStrongDual_apply_le _ _) (norm_nonneg ψj))
      _ ≤ 1 * (‖u‖ * 1) := by rw [← InjectiveTensor.norm_def]; gcongr
      _ ≤ 1 + δ := by linarith
  have ha_le : |φj e₀| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (φj.le_opNorm e₀).trans (by rw [he₀_norm, mul_one]; exact hφj)
  have hb_le : |ψj (bVec j)| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (ψj.le_opNorm (bVec j)).trans (by rw [hbVec_norm j, mul_one]; exact hψj)
  rw [hsplit] at hgt
  have habs_tri : |φj e₀ * ψj (bVec j) +
      ψj (TensorProduct.contractStrongDual ℝ E F u.toTensorProduct φj)| ≤
      |φj e₀| * |ψj (bVec j)| +
      |ψj (TensorProduct.contractStrongDual ℝ E F u.toTensorProduct φj)| := by
    rw [← abs_mul]; exact abs_add_le _ _
  have hdiag : 1 - 4 * δ ≤ |ψj (bVec j)| := by
    nlinarith [abs_nonneg (φj e₀), abs_nonneg (ψj (bVec j))]
  have hrow_ge : 1 - 3 * δ ≤ ∑' i : α, |ψj (yOf i)| := by
    have h2 : 1 - 3 * δ ≤ |ψj (TensorProduct.contractStrongDual ℝ E F u.toTensorProduct φj)| := by
      nlinarith [abs_nonneg (φj e₀), abs_nonneg (ψj (bVec j))]
    have hle_tsum : |ψj (TensorProduct.contractStrongDual ℝ E F u.toTensorProduct φj)| ≤
        ∑' i : α, |ψj (yOf i)| := by
      rw [← (injectiveTensor_lp_one_hasSum_apply u a b hu_decomp φj ψj).tsum_eq,
        ← Real.norm_eq_abs]
      have hsumm_prod : Summable (fun i : α ↦ ‖φj (lp.single 1 i 1) * ψj (yOf i)‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hsumm_j
        rw [Real.norm_eq_abs, abs_mul]
        have hφi : |φj (lp.single 1 i 1)| ≤ 1 := by
          rw [← Real.norm_eq_abs]; exact (φj.norm_apply_lp_single_le i).trans hφj
        nlinarith [abs_nonneg (ψj (yOf i))]
      refine (norm_tsum_le_tsum_norm hsumm_prod).trans
        (hsumm_prod.tsum_le_tsum (fun i ↦ ?_) hsumm_j)
      rw [Real.norm_eq_abs, abs_mul]
      have hφi : |φj (lp.single 1 i 1)| ≤ 1 := by
        rw [← Real.norm_eq_abs]; exact (φj.norm_apply_lp_single_le i).trans hφj
      nlinarith [abs_nonneg (ψj (yOf i))]
    exact h2.trans hle_tsum
  have hoff_diag : ∀ k : Fin 3, k ≠ j → |ψj (bVec k)| ≤ 1 / 90 := by
    intro k hkj
    have hcube_sum : ∑ m : Fin 3, |ψj (bVec m)| ^ (3 : ℝ) ≤ 1 := by
      have h3 := ψj.norm_rpow_eq_tsum_norm_lp_single_rpow (p := (3 : ℝ≥0∞)) (q := (3 : ℝ≥0∞) / 2)
        (by norm_num) hne_top
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, tsum_fintype] at h3
      have hpow_le : ‖ψj‖ ^ (3 : ℝ) ≤ (1 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg ψj) hψj (by norm_num)
      rw [Real.one_rpow] at hpow_le
      dsimp [bVec]; linarith
    have hpair : |ψj (bVec j)| ^ (3 : ℝ) + |ψj (bVec k)| ^ (3 : ℝ) ≤
        ∑ m : Fin 3, |ψj (bVec m)| ^ (3 : ℝ) := by
      have hsub : ({j, k} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_pair : ∑ m ∈ ({j, k} : Finset (Fin 3)), |ψj (bVec m)| ^ (3 : ℝ) =
          |ψj (bVec j)| ^ (3 : ℝ) + |ψj (bVec k)| ^ (3 : ℝ) := Finset.sum_pair (Ne.symm hkj)
      rw [← hsum_pair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have h4δ : 0 ≤ 1 - 4 * δ := by
      have : δ ≤ 1 / 10 := hδ_small.trans (by norm_num)
      linarith
    have hdiag_cube : (1 - 4 * δ) ^ (3 : ℝ) ≤ |ψj (bVec j)| ^ (3 : ℝ) :=
      Real.rpow_le_rpow h4δ hdiag (by norm_num)
    have hcube_k : |ψj (bVec k)| ^ (3 : ℕ) ≤ (1 / 90 : ℝ) ^ (3 : ℕ) := by
      have h1 : |ψj (bVec k)| ^ (3 : ℝ) ≤ 1 - (1 - 4 * δ) ^ (3 : ℝ) := by linarith
      have h1' : |ψj (bVec k)| ^ (3 : ℕ) ≤ 1 - (1 - 4 * δ) ^ (3 : ℕ) := by exact_mod_cast h1
      have hδ3 : (1 - 4 * ((10 : ℝ)⁻¹ ^ (7 : ℕ))) ^ (3 : ℕ) ≤ (1 - 4 * δ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have hnum : 1 - (1 - 4 * ((10 : ℝ)⁻¹ ^ (7 : ℕ))) ^ (3 : ℕ) ≤ (1 / 90 : ℝ) ^ (3 : ℕ) := by
        norm_num
      exact h1'.trans ((sub_le_sub_left hδ3 1).trans hnum)
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hcube_k
  have hpoint : ∀ i : α, |ψj (yOf i)| ≤
      |yOf i j| + (1 / 90 : ℝ) * ∑ k ∈ Finset.univ.erase j, |yOf i k| := by
    intro i
    have hexp : yOf i = ∑ c : Fin 3, (yOf i c) • bVec c := by
      ext k
      have hrhs : (↑(∑ c : Fin 3, (yOf i c) • bVec c) : Fin 3 → ℝ) k = yOf i k := by
        rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single k]
        · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            show (bVec k) k = 1 by simp [bVec], mul_one]
        · intro m _ hmk
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            show (bVec m) k = 0 by simp [bVec, Ne.symm hmk], mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      exact hrhs.symm
    have hψ_exp : ψj (yOf i) = ∑ k : Fin 3, yOf i k * ψj (bVec k) := by
      conv_lhs => rw [hexp]
      simp [map_sum, smul_eq_mul]
    rw [hψ_exp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    calc |yOf i j * ψj (bVec j) + ∑ k ∈ Finset.univ.erase j, yOf i k * ψj (bVec k)|
        ≤ |yOf i j * ψj (bVec j)| + |∑ k ∈ Finset.univ.erase j, yOf i k * ψj (bVec k)| :=
          abs_add_le _ _
      _ ≤ |yOf i j| * 1 + ∑ k ∈ Finset.univ.erase j, |yOf i k| * (1 / 90 : ℝ) := by
          rw [abs_mul]
          refine add_le_add
            (mul_le_mul_of_nonneg_left
              ((Real.norm_eq_abs _).symm.trans_le
                ((ψj.le_opNorm (bVec j)).trans (by rw [hbVec_norm j, mul_one]; exact hψj)))
              (abs_nonneg _))
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_))
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (hoff_diag k (Finset.ne_of_mem_erase hk)) (abs_nonneg _)
      _ = |yOf i j| + (1 / 90 : ℝ) * ∑ k ∈ Finset.univ.erase j, |yOf i k| := by
          rw [mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hsumm_rhs : Summable (fun i : α ↦
      |yOf i j| + (1 / 90 : ℝ) * ∑ k ∈ Finset.univ.erase j, |yOf i k|) :=
    (hsumm_coord j).add ((summable_sum fun k _ ↦ hsumm_coord k).mul_left _)
  exact hrow_ge.trans (hsumm_j.tsum_le_tsum hpoint hsumm_rhs)

/-- The 3-basis-vector and 4-Hadamard-functional witness showing that
`CompletedInjectiveTensor ℝ (lp (fun _ : α ↦ ℝ) 1) (lp (fun _ : Fin 3 ↦ ℝ) (3 / 2))`
fails $\kappa$-octahedrality whenever `α` is nonempty and `κ > ℵ₀`. -/
theorem not_isKappaOctahedral_injectiveTensor_lp_one_lp_three_halves {α : Type u} [Nonempty α]
    {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    ¬ IsKappaOctahedral
      (CompletedInjectiveTensor ℝ (lp (fun _ : α ↦ ℝ) 1)
        (lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2))) κ := by
  classical
  intro hoct
  let E := lp (fun _ : α ↦ ℝ) 1
  let F := lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2)
  let Z := CompletedInjectiveTensor ℝ E F
  obtain ⟨i₀⟩ := ‹Nonempty α›
  let e₀ : E := lp.single (E := fun _ : α ↦ ℝ) 1 i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by dsimp [e₀]; rw [lp.norm_single (by norm_num), norm_one]
  let bVec (j : Fin 3) : F := lp.single (E := fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2) j 1
  have hbVec_norm : ∀ j : Fin 3, ‖bVec j‖ = 1 := fun j ↦ by
    dsimp [bVec]; rw [lp.norm_single (by norm_num), norm_one]
  let xTen (j : Fin 3) : Z := ((⟨e₀ ⊗ₜ bVec j⟩ : InjectiveTensor ℝ E F) : Z)
  have hxTen_sph : Set.range xTen ⊆ Metric.sphere (0 : Z) 1 := by
    rintro _ ⟨j, rfl⟩
    rw [mem_sphere_zero_iff_norm, UniformSpace.Completion.norm_coe, InjectiveTensor.norm_def,
      TensorProduct.injectiveSeminorm_tmul, he₀_norm, hbVec_norm j, mul_one]
  have hxTen_card : #(Set.range xTen) < κ :=
    (Cardinal.lt_aleph0_iff_set_finite.mpr (Set.finite_range xTen)).trans hκ
  let δ : ℝ := (10 : ℝ)⁻¹ ^ (7 : ℕ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨y, hy_sph, hy_oct⟩ := hoct (Set.range xTen) hxTen_sph hxTen_card (2 * δ) (by linarith)
  have hy_norm : ‖y‖ = 1 := by simpa using hy_sph
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp
    (UniformSpace.Completion.denseRange_coe y) δ hδ
  have hu_dist : ‖y - (u : Z)‖ < δ := by simpa [dist_eq_norm] using hu
  have hu_norm : ‖u‖ ≤ 1 + δ := by
    calc ‖u‖ = ‖(u : Z)‖ := (UniformSpace.Completion.norm_coe u).symm
      _ = ‖y - (y - (u : Z))‖ := by congr 1; abel
      _ ≤ ‖y‖ + ‖y - (u : Z)‖ := norm_sub_le _ _
      _ ≤ 1 + δ := by rw [hy_norm]; linarith
  obtain ⟨m, a, b, hu_decomp⟩ := tensor_exists_fin_sum u.toTensorProduct
  let yOf (i : α) : F := ∑ r : Fin m, (a r i) • b r
  have hne_top : ((3 : ℝ≥0∞) / 2) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hsumm_a : ∀ r : Fin m, Summable (fun i : α ↦ |a r i|) := fun r ↦ by
    have hs := lp.hasSum_norm (p := (1 : ℝ≥0∞)) (by simp) (a r)
    simpa [ENNReal.toReal_one] using hs.summable
  have hsumm_coord : ∀ k : Fin 3, Summable (fun i : α ↦ |yOf i k|) := fun k ↦
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun i ↦ by
        dsimp [yOf]
        rw [lp.coeFn_sum, Finset.sum_apply]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ ↦ by simp [abs_mul]))
      (summable_sum fun r _ ↦ (hsumm_a r).mul_right |b r k|)
  have hj_bound : ∀ j : Fin 3,
      1 - 3 * δ ≤ ∑' i : α, (|yOf i j| + (1 / 90 : ℝ) * ∑ k ∈ Finset.univ.erase j, |yOf i k|) := by
    intro j
    let u_sum : InjectiveTensor ℝ E F := ⟨e₀ ⊗ₜ bVec j⟩ + u
    have hdist_u : ‖(xTen j + y) - (u_sum : Z)‖ < δ := by
      have heq : (xTen j + y) - (u_sum : Z) = y - (u : Z) := by
        dsimp [xTen, u_sum]; rw [UniformSpace.Completion.coe_add]; abel
      rwa [heq]
    have hnorm_u_sum : 2 - 3 * δ < ‖u_sum‖ := by
      have h1 : 2 - 2 * δ ≤ ‖xTen j + y‖ := hy_oct (xTen j) ⟨j, rfl⟩
      have h2 : ‖xTen j + y‖ ≤ ‖(u_sum : Z)‖ + ‖(xTen j + y) - (u_sum : Z)‖ := by
        calc ‖xTen j + y‖ = ‖(u_sum : Z) + ((xTen j + y) - (u_sum : Z))‖ := by congr 1; abel
          _ ≤ ‖(u_sum : Z)‖ + ‖(xTen j + y) - (u_sum : Z)‖ := norm_add_le _ _
      rw [UniformSpace.Completion.norm_coe] at h2
      linarith
    exact injectiveTensor_lp_one_row_bound i₀ u a b hu_decomp hsumm_coord hδ le_rfl hu_norm j
      hnorm_u_sum
  let S : ℝ := ∑' i : α, (|yOf i 0| + |yOf i 1| + |yOf i 2|)
  have hS_lower : 3 * (1 - 3 * δ) ≤ (46 / 45 : ℝ) * S := by
    have h0 := hj_bound 0
    have h1 := hj_bound 1
    have h2 := hj_bound 2
    have hsum3 : (∑' i : α, (|yOf i 0| + (1 / 90 : ℝ) * ∑ k ∈ Finset.univ.erase 0, |yOf i k|)) +
        (∑' i : α, (|yOf i 1| + (1 / 90 : ℝ) * ∑ k ∈ Finset.univ.erase 1, |yOf i k|)) +
        (∑' i : α, (|yOf i 2| + (1 / 90 : ℝ) * ∑ k ∈ Finset.univ.erase 2, |yOf i k|)) =
        (46 / 45 : ℝ) * S := by
      have he0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
      have he1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
      have he2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
      have heq_pt : ∀ i : α,
          (|yOf i 0| + (1 / 90 : ℝ) * ∑ k ∈ Finset.univ.erase 0, |yOf i k|) +
          (|yOf i 1| + (1 / 90 : ℝ) * ∑ k ∈ Finset.univ.erase 1, |yOf i k|) +
          (|yOf i 2| + (1 / 90 : ℝ) * ∑ k ∈ Finset.univ.erase 2, |yOf i k|) =
          (46 / 45 : ℝ) * (|yOf i 0| + |yOf i 1| + |yOf i 2|) := by
        intro i
        rw [he0, he1, he2]
        simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
        ring
      have hs0 : Summable (fun i : α ↦
          |yOf i 0| + (1 / 90 : ℝ) * ∑ k ∈ Finset.univ.erase 0, |yOf i k|) :=
        (hsumm_coord 0).add ((summable_sum fun k _ ↦ hsumm_coord k).mul_left _)
      have hs1 : Summable (fun i : α ↦
          |yOf i 1| + (1 / 90 : ℝ) * ∑ k ∈ Finset.univ.erase 1, |yOf i k|) :=
        (hsumm_coord 1).add ((summable_sum fun k _ ↦ hsumm_coord k).mul_left _)
      have hs2 : Summable (fun i : α ↦
          |yOf i 2| + (1 / 90 : ℝ) * ∑ k ∈ Finset.univ.erase 2, |yOf i k|) :=
        (hsumm_coord 2).add ((summable_sum fun k _ ↦ hsumm_coord k).mul_left _)
      rw [← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2]
      simp_rw [heq_pt]
      rw [tsum_mul_left]
    linarith
  let cH : ℝ := (3 : ℝ) ^ (-(1 / 3 : ℝ))
  have hcH_pos : 0 < cH := Real.rpow_pos_of_pos (by norm_num) _
  have hmem3 : ∀ m : Fin 4, Memℓp (fun k : Fin 3 ↦ cH * hadamardSign m k) 3 := fun m ↦
    memℓp_gen' (C := ∑ k : Fin 3, ‖cH * hadamardSign m k‖ ^ (3 : ℝ≥0∞).toReal) fun s ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ ↦ by positivity
  let ψH (m : Fin 4) : StrongDual ℝ F :=
    lp.dualEquiv ℝ (Fin 3) 3 ((3 : ℝ≥0∞) / 2) hne_top
      ⟨fun k ↦ cH * hadamardSign m k, hmem3 m⟩
  have hψH_norm : ∀ m : Fin 4, ‖ψH m‖ ≤ 1 := by
    intro m
    dsimp [ψH]
    rw [LinearIsometryEquiv.norm_map]
    have hp_pos : 0 < (3 : ℝ≥0∞).toReal := by norm_num
    let vH : lp (fun _ : Fin 3 ↦ ℝ) 3 := ⟨fun k ↦ cH * hadamardSign m k, hmem3 m⟩
    have hpow : ‖vH‖ ^ (3 : ℝ≥0∞).toReal = 1 := by
      rw [lp.norm_rpow_eq_tsum hp_pos]
      simp only [vH, ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_mul, abs_of_pos hcH_pos,
        abs_hadamardSign, mul_one, tsum_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp [cH]
      rw [← Real.rpow_mul (by norm_num)]
      have hexp : (-(1 / 3 : ℝ)) * (3 : ℝ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]; norm_num
    have hnorm_eq : ‖vH‖ = (‖vH‖ ^ (3 : ℝ)) ^ ((3 : ℝ)⁻¹) :=
      (Real.rpow_rpow_inv (norm_nonneg _) (by norm_num)).symm
    have hpow3 : ‖vH‖ ^ (3 : ℝ) = 1 := by simpa [ENNReal.toReal_ofNat] using hpow
    rw [hpow3, Real.one_rpow] at hnorm_eq
    exact hnorm_eq.le
  have hS_upper : 2 * cH * S ≤ 4 * (1 + δ) := by
    have hm_le : ∀ m : Fin 4, ∑' i : α, |ψH m (yOf i)| ≤ 1 + δ := fun m ↦
      (injectiveTensor_lp_one_tsum_abs_le u a b hu_decomp hu_norm (ψH m) (hψH_norm m)).2
    have hsum4 : ∑ m : Fin 4, ∑' i : α, |ψH m (yOf i)| ≤ 4 * (1 + δ) := by
      calc ∑ m : Fin 4, ∑' i : α, |ψH m (yOf i)|
          ≤ ∑ _m : Fin 4, (1 + δ) := Finset.sum_le_sum fun m _ ↦ hm_le m
        _ = 4 * (1 + δ) := by simp; ring
    have hpt_had : ∀ i : α,
        2 * cH * (|yOf i 0| + |yOf i 1| + |yOf i 2|) ≤ ∑ m : Fin 4, |ψH m (yOf i)| := by
      intro i
      have hψ_val : ∀ m : Fin 4,
          |ψH m (yOf i)| =
            cH * |∑ k : Fin 3, hadamardSign m k * ![yOf i 0, yOf i 1, yOf i 2] k| := by
        intro m
        dsimp [ψH]
        rw [lp.dualEquiv_apply, tsum_fintype]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hlin : cH * hadamardSign m 0 * yOf i 0 + cH * hadamardSign m 1 * yOf i 1 +
            cH * hadamardSign m 2 * yOf i 2 =
            cH * (hadamardSign m 0 * yOf i 0 + hadamardSign m 1 * yOf i 1 +
              hadamardSign m 2 * yOf i 2) := by ring
        rw [hlin, abs_mul, abs_of_pos hcH_pos]
      simp_rw [hψ_val, ← Finset.mul_sum]
      calc 2 * cH * (|yOf i 0| + |yOf i 1| + |yOf i 2|)
          = cH * (2 * (|yOf i 0| + |yOf i 1| + |yOf i 2|)) := by ring
        _ ≤ cH * ∑ m : Fin 4, |∑ k : Fin 3, hadamardSign m k * ![yOf i 0, yOf i 1, yOf i 2] k| :=
            mul_le_mul_of_nonneg_left (sum_hadamardSign_abs _ _ _) hcH_pos.le
    have hsumm_lhs : Summable (fun i : α ↦ 2 * cH * (|yOf i 0| + |yOf i 1| + |yOf i 2|)) :=
      ((hsumm_coord 0).add (hsumm_coord 1) |>.add (hsumm_coord 2)).mul_left _
    have hsumm_rhs : Summable (fun i : α ↦ ∑ m : Fin 4, |ψH m (yOf i)|) :=
      summable_sum fun m _ ↦
        (injectiveTensor_lp_one_tsum_abs_le u a b hu_decomp hu_norm (ψH m) (hψH_norm m)).1
    have htsum_swap : (∑' i : α, ∑ m : Fin 4, |ψH m (yOf i)|) =
        ∑ m : Fin 4, ∑' i : α, |ψH m (yOf i)| :=
      Summable.tsum_finsetSum fun m _ ↦
        (injectiveTensor_lp_one_tsum_abs_le u a b hu_decomp hu_norm (ψH m) (hψH_norm m)).1
    calc 2 * cH * S
        = ∑' i : α, 2 * cH * (|yOf i 0| + |yOf i 1| + |yOf i 2|) := (tsum_mul_left).symm
      _ ≤ ∑' i : α, ∑ m : Fin 4, |ψH m (yOf i)| := hsumm_lhs.tsum_le_tsum hpt_had hsumm_rhs
      _ = ∑ m : Fin 4, ∑' i : α, |ψH m (yOf i)| := htsum_swap
      _ ≤ 4 * (1 + δ) := hsum4
  have hcH_inv : cH * (3 : ℝ) ^ ((1 / 3 : ℝ)) = 1 := by
    dsimp [cH]; rw [← Real.rpow_add (by norm_num)]; norm_num
  have hcomb : 3 * (1 - 3 * δ) * (45 / 46 : ℝ) ≤ 2 * (3 : ℝ) ^ ((1 / 3 : ℝ)) * (1 + δ) := by
    have hS_ge : 3 * (1 - 3 * δ) * (45 / 46 : ℝ) ≤ S := by linarith
    have hS_le : S ≤ 2 * (3 : ℝ) ^ ((1 / 3 : ℝ)) * (1 + δ) := by
      have hmul : (3 : ℝ) ^ ((1 / 3 : ℝ)) * (2 * cH * S) ≤
          (3 : ℝ) ^ ((1 / 3 : ℝ)) * (4 * (1 + δ)) :=
        mul_le_mul_of_nonneg_left hS_upper (by positivity)
      have hrearr : (3 : ℝ) ^ ((1 / 3 : ℝ)) * (2 * cH * S) =
          2 * (cH * (3 : ℝ) ^ ((1 / 3 : ℝ))) * S := by ring
      rw [hrearr, hcH_inv, mul_one] at hmul; linarith
    exact hS_ge.trans hS_le
  have hcube : (3 * (1 - 3 * δ) * (45 / 46 : ℝ)) ^ (3 : ℕ) ≤
      (2 * (3 : ℝ) ^ ((1 / 3 : ℝ)) * (1 + δ)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by dsimp [δ]; norm_num) hcomb 3
  have hrhs_cube : (2 * (3 : ℝ) ^ ((1 / 3 : ℝ)) * (1 + δ)) ^ (3 : ℕ) =
      24 * (1 + δ) ^ (3 : ℕ) := by
    have h3 : ((3 : ℝ) ^ ((1 / 3 : ℝ))) ^ (3 : ℕ) = 3 := by
      have h3r : ((3 : ℝ) ^ ((1 / 3 : ℝ))) ^ (3 : ℝ) = 3 := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      exact_mod_cast h3r
    calc (2 * (3 : ℝ) ^ ((1 / 3 : ℝ)) * (1 + δ)) ^ (3 : ℕ)
        = 8 * ((3 : ℝ) ^ ((1 / 3 : ℝ))) ^ (3 : ℕ) * (1 + δ) ^ (3 : ℕ) := by ring
      _ = 8 * 3 * (1 + δ) ^ (3 : ℕ) := by rw [h3]
      _ = 24 * (1 + δ) ^ (3 : ℕ) := by ring
  rw [hrhs_cube] at hcube
  dsimp [δ] at hcube
  norm_num at hcube

/-- Remark 2.8: requiring only one factor to
enjoy $\mathrm{SSD2P}_\kappa$ does not suffice for the projective tensor product. For every
nonempty index type `α` and every `κ > ℵ₀`, the completed projective tensor product
$\ell_\infty(\alpha) \hat{\otimes}_\pi \ell_3^3$ fails $\mathrm{SSD2P}_\kappa$. -/
theorem not_hasTransfiniteSSD2P_completedProjectiveTensor_lp_infty_lp_three
    {α : Type u} [Nonempty α] {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    ¬ HasTransfiniteSSD2P
      (CompletedProjectiveTensor ℝ (lp (fun _ : α ↦ ℝ) ∞) (lp (fun _ : Fin 3 ↦ ℝ) 3)) κ := by
  intro hssd
  have hne_top : ((3 : ℝ≥0∞) / 2) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have : FiniteDimensional ℝ (lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2)) :=
    FiniteDimensional.of_injective
      { toFun := fun (x : lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2)) i ↦ x i
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (fun _ _ h ↦ Subtype.ext h)
  let eAll := (completedProjectiveTensorCongr
      (lp.dualEquiv ℝ α ∞ 1 ENNReal.one_ne_top)
      (lp.dualEquiv ℝ (Fin 3) 3 ((3 : ℝ≥0∞) / 2) hne_top)).trans
    (PaperLib.CompletedProjectiveTensor.dualInjectiveTensorEquiv ℝ
      (lp (fun _ : α ↦ ℝ) 1) (lp (fun _ : Fin 3 ↦ ℝ) ((3 : ℝ≥0∞) / 2)))
  exact not_isKappaOctahedral_injectiveTensor_lp_one_lp_three_halves hκ
    ((LinearIsometryEquiv.hasTransfiniteSSD2P_iff eAll κ).mp hssd).isKappaOctahedral_predual

end RemarkProjectiveTensor

end Papers.arxiv_2302_14414
