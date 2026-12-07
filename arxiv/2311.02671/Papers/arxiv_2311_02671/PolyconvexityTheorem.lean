module

/- Source paper attribution (adapted work):
   Adapted from: John M. Ball and Christopher L. Horner, "Extension of convex functions
   from a hyperplane to a half-space", arXiv:2311.02671v2,
   https://arxiv.org/abs/2311.02671v2 (Calc. Var. PDE 2024,
   https://doi.org/10.1007/s00526-024-02719-3). Copyright (c) 2023-2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2311_02671.PolyconvexityExamples
public import Papers.arxiv_2311_02671.SmoothExtension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.EReal.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Continuous Polyconvex Representations Finite at the Boundary

This module formalizes the 3D nonlinear elasticity theorem of Ball and Horner
(`arXiv:2311.02671v2`) demonstrating that a smooth polyconvex free-energy density
$\psi : M^{3\times 3}_+ \to [0, \infty)$ satisfying the blow-up condition
$\psi(A) \to \infty$ as $\det A \to 0+$ can admit a convex representation
$g : M^{3\times 3} \times M^{3\times 3} \times [0, \infty) \to [0, \infty]$ that is
jointly continuous up to $\delta = 0$ without requiring $g(A, H, 0) = \infty$ identically
(specifically, $g(\mathbf{1}, \mathbf{1}, 0) < \infty$).

## Main declarations

- `Papers.arxiv_2311_02671.singularMatrixCofactorSet`,
  `Papers.arxiv_2311_02671.isClosed_singularMatrixCofactorSet`,
  `Papers.arxiv_2311_02671.one_one_notMem_singularMatrixCofactorSet`: the closed singular locus
  $V = \{(A, \mathrm{cof}\, A) : \det A = 0\} \subseteq M^{3\times 3} \times M^{3\times 3}$
  and verification that $(\mathbf{1}, \mathbf{1}) \notin V$.
- `Papers.arxiv_2311_02671.polyconvexBoundaryDatum`,
  `Papers.arxiv_2311_02671.convex_epigraph_polyconvexBoundaryDatum`,
  `Papers.arxiv_2311_02671.continuous_polyconvexBoundaryDatum`: the continuous convex barrier
  function $\Phi(A, H) = (r^2 - \|A - \mathbf{1}\|^2)^{-1} + (r^2 - \|H - \mathbf{1}\|^2)^{-1}$
  on $\{\|A - \mathbf{1}\| < r\} \times \{\|H - \mathbf{1}\| < r\}$ (extended by $\infty$
  outside) used as the boundary datum at $\delta = 0$.
- `Papers.arxiv_2311_02671.exists_smooth_polyconvex_blowup_with_finite_boundary_rep`: existence of
  a smooth polyconvex free-energy density $\psi : M^{3\times 3}_+ \to [0, \infty)$ with
  $\psi(A) \ge \|A\|^2$ and $\psi(A) \to \infty$ as $\det A \to 0+$ whose convex
  representation $g$ is continuous on $M^{3\times 3} \times M^{3\times 3} \times [0, \infty)$
  and satisfies $g(\mathbf{1}, \mathbf{1}, 0) \neq \infty$.

## Source correspondence

- Theorem 2 and equation (37) (`main.tex` lines 554–566):
  `Papers.arxiv_2311_02671.singularMatrixCofactorSet`,
  `Papers.arxiv_2311_02671.isClosed_singularMatrixCofactorSet`,
  `Papers.arxiv_2311_02671.polyconvexBoundaryDatum`,
  `Papers.arxiv_2311_02671.exists_smooth_polyconvex_blowup_with_finite_boundary_rep`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal Matrix.Norms.Frobenius ContDiff

namespace Papers.arxiv_2311_02671

/-! ### 1. Singular Matrix-Cofactor Locus -/

/-- The singular matrix-cofactor locus
$V = \{(A, \mathrm{cof}\, A) \in M^{3\times 3} \times M^{3\times 3} : \det A = 0\}$. -/
def singularMatrixCofactorSet :
    Set (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) :=
  {p | p.1.det = 0 ∧ p.2 = cof3 p.1}

/-- Definitional expansion of `singularMatrixCofactorSet`. -/
theorem singularMatrixCofactorSet_def :
    singularMatrixCofactorSet =
      {p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ |
        p.1.det = 0 ∧ p.2 = cof3 p.1} := rfl

@[simp, grind =]
theorem mem_singularMatrixCofactorSet
    {p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ} :
    p ∈ singularMatrixCofactorSet ↔ p.1.det = 0 ∧ p.2 = cof3 p.1 := Iff.rfl

/-- The singular matrix-cofactor locus `singularMatrixCofactorSet` is closed in
$M^{3\times 3} \times M^{3\times 3}$. -/
theorem isClosed_singularMatrixCofactorSet : IsClosed singularMatrixCofactorSet := by
  have hc1 : IsClosed {p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ |
      p.1.det = 0} :=
    isClosed_eq (continuous_fst.matrix_det) continuous_const
  have hc2 : IsClosed {p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ |
      p.2 = cof3 p.1} :=
    isClosed_eq continuous_snd (continuous_cof3.comp continuous_fst)
  exact hc1.inter hc2

/-- The identity pair $(\mathbf{1}, \mathbf{1})$ does not lie in
`singularMatrixCofactorSet`. -/
theorem one_one_notMem_singularMatrixCofactorSet :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ), (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∉
      singularMatrixCofactorSet := by
  simp

/-! ### 2. Continuous Convex Boundary Barrier Function -/

/-- The radial barrier boundary datum
$\Phi(A, H) = (r^2 - \|A - \mathbf{1}\|^2)^{-1} + (r^2 - \|H - \mathbf{1}\|^2)^{-1}$
on $\{\|A - \mathbf{1}\| < r\} \times \{\|H - \mathbf{1}\| < r\}$ and $\infty$ outside. -/
noncomputable def polyconvexBoundaryDatum (r : ℝ)
    (p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) : EReal :=
  if ‖p.1 - 1‖ < r ∧ ‖p.2 - 1‖ < r then
    (((r ^ 2 - ‖p.1 - 1‖ ^ 2)⁻¹ + (r ^ 2 - ‖p.2 - 1‖ ^ 2)⁻¹ : ℝ) : EReal)
  else ⊤

/-- Definitional expansion of `polyconvexBoundaryDatum`. -/
theorem polyconvexBoundaryDatum_def (r : ℝ) :
    polyconvexBoundaryDatum r =
      fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
        if ‖p.1 - 1‖ < r ∧ ‖p.2 - 1‖ < r then
          (((r ^ 2 - ‖p.1 - 1‖ ^ 2)⁻¹ + (r ^ 2 - ‖p.2 - 1‖ ^ 2)⁻¹ : ℝ) : EReal)
        else ⊤ := rfl

@[simp, grind =]
theorem polyconvexBoundaryDatum_apply (r : ℝ)
    (A H : Matrix (Fin 3) (Fin 3) ℝ) :
    polyconvexBoundaryDatum r (A, H) =
      if ‖A - 1‖ < r ∧ ‖H - 1‖ < r then
        (((r ^ 2 - ‖A - 1‖ ^ 2)⁻¹ + (r ^ 2 - ‖H - 1‖ ^ 2)⁻¹ : ℝ) : EReal)
      else ⊤ := rfl

private lemma sub_sq_pos_of_norm_lt {r : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ‖A - 1‖ < r) : 0 < r ^ 2 - ‖A - 1‖ ^ 2 := by
  have hsq : ‖A - 1‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg (A - 1)]
  linarith

/-- Nonnegativity of `polyconvexBoundaryDatum r` everywhere. -/
theorem polyconvexBoundaryDatum_nonneg (r : ℝ)
    (p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) :
    (0 : EReal) ≤ polyconvexBoundaryDatum r p := by
  rcases p with ⟨A, H⟩
  rw [polyconvexBoundaryDatum_apply]
  split_ifs with h
  · rw [EReal.coe_nonneg]
    have h1 : 0 < (r ^ 2 - ‖A - 1‖ ^ 2)⁻¹ := inv_pos.mpr (sub_sq_pos_of_norm_lt h.1)
    have h2 : 0 < (r ^ 2 - ‖H - 1‖ ^ 2)⁻¹ := inv_pos.mpr (sub_sq_pos_of_norm_lt h.2)
    linarith
  · exact le_top

/-- `polyconvexBoundaryDatum r` never takes the value `⊥`. -/
theorem polyconvexBoundaryDatum_ne_bot (r : ℝ)
    (p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) :
    polyconvexBoundaryDatum r p ≠ ⊥ := by
  intro hbot
  have h0 := polyconvexBoundaryDatum_nonneg r p
  rw [hbot] at h0
  exact absurd h0 (by simp)

/-- Explicit finite evaluation of `polyconvexBoundaryDatum r` at $(\mathbf{1}, \mathbf{1})$
for $r > 0$. -/
theorem polyconvexBoundaryDatum_one_one {r : ℝ} (hr : 0 < r) :
    polyconvexBoundaryDatum r
      ((1 : Matrix (Fin 3) (Fin 3) ℝ), (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      ((2 / r ^ 2 : ℝ) : EReal) := by
  rw [polyconvexBoundaryDatum_apply]
  have h0 : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ) - 1‖ = 0 := by simp
  split_ifs with h
  · rw [EReal.coe_eq_coe_iff, h0]
    ring
  · exact absurd ⟨by simpa [h0] using hr, by simpa [h0] using hr⟩ h

private lemma inv_convex_comb_le {s₁ s₂ a b : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * s₁ + b * s₂)⁻¹ ≤ a * s₁⁻¹ + b * s₂⁻¹ := by
  have hden : 0 < a * s₁ + b * s₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hs₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hs₁) (mul_nonneg hb hs₂.le)
  rw [inv_le_iff_one_le_mul₀ hden]
  have hprod : 0 < s₁ * s₂ := mul_pos hs₁ hs₂
  have hid :
      (a * s₁⁻¹ + b * s₂⁻¹) * (a * s₁ + b * s₂) * (s₁ * s₂) - s₁ * s₂ =
        (a + b - 1) * (a + b + 1) * (s₁ * s₂) + a * b * (s₁ - s₂) ^ 2 := by
    have h1 : s₁ ≠ 0 := hs₁.ne'
    have h2 : s₂ ≠ 0 := hs₂.ne'
    field_simp
    ring
  rw [hab, sub_self, zero_mul, zero_mul, zero_add] at hid
  have hnn : 0 ≤ a * b * (s₁ - s₂) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hmul : s₁ * s₂ ≤ (a * s₁⁻¹ + b * s₂⁻¹) * (a * s₁ + b * s₂) * (s₁ * s₂) := by linarith
  exact (le_mul_iff_one_le_left hprod).mp hmul

private lemma barrier_term_convex {r a b : ℝ} {A₁ A₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hA₁ : ‖A₁ - 1‖ < r) (hA₂ : ‖A₂ - 1‖ < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖(a • A₁ + b • A₂) - 1‖ < r ∧
      (r ^ 2 - ‖(a • A₁ + b • A₂) - 1‖ ^ 2)⁻¹ ≤
        a * (r ^ 2 - ‖A₁ - 1‖ ^ 2)⁻¹ + b * (r ^ 2 - ‖A₂ - 1‖ ^ 2)⁻¹ := by
  have hsplit : (a • A₁ + b • A₂) - 1 = a • (A₁ - 1) + b • (A₂ - 1) := by
    calc
      (a • A₁ + b • A₂) - 1 = (a • A₁ + b • A₂) - (a + b) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [hab, one_smul]
      _ = a • (A₁ - 1) + b • (A₂ - 1) := by module
  have hnorm_le : ‖(a • A₁ + b • A₂) - 1‖ ≤ a * ‖A₁ - 1‖ + b * ‖A₂ - 1‖ := by
    rw [hsplit]
    calc
      ‖a • (A₁ - 1) + b • (A₂ - 1)‖ ≤ ‖a • (A₁ - 1)‖ + ‖b • (A₂ - 1)‖ := norm_add_le _ _
      _ = a * ‖A₁ - 1‖ + b * ‖A₂ - 1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hnorm_lt : ‖(a • A₁ + b • A₂) - 1‖ < r := by
    have hcomb_lt : a * ‖A₁ - 1‖ + b * ‖A₂ - 1‖ < r := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1
        simpa using hA₂
      · have h1 : a * ‖A₁ - 1‖ < a * r := mul_lt_mul_of_pos_left hA₁ ha'
        have h2 : b * ‖A₂ - 1‖ ≤ b * r := mul_le_mul_of_nonneg_left hA₂.le hb
        have hr : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
        linarith
    exact lt_of_le_of_lt hnorm_le hcomb_lt
  have hsq_le : ‖(a • A₁ + b • A₂) - 1‖ ^ 2 ≤ a * ‖A₁ - 1‖ ^ 2 + b * ‖A₂ - 1‖ ^ 2 := by
    have h1 : ‖(a • A₁ + b • A₂) - 1‖ ^ 2 ≤ (a * ‖A₁ - 1‖ + b * ‖A₂ - 1‖) ^ 2 := by
      nlinarith [norm_nonneg ((a • A₁ + b • A₂) - 1)]
    have hid :
        a * ‖A₁ - 1‖ ^ 2 + b * ‖A₂ - 1‖ ^ 2 - (a * ‖A₁ - 1‖ + b * ‖A₂ - 1‖) ^ 2 =
          (1 - (a + b)) * (a * ‖A₁ - 1‖ ^ 2 + b * ‖A₂ - 1‖ ^ 2) +
            a * b * (‖A₁ - 1‖ - ‖A₂ - 1‖) ^ 2 := by ring
    rw [hab, sub_self, zero_mul, zero_add] at hid
    have h2 : (a * ‖A₁ - 1‖ + b * ‖A₂ - 1‖) ^ 2 ≤ a * ‖A₁ - 1‖ ^ 2 + b * ‖A₂ - 1‖ ^ 2 := by
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖A₁ - 1‖ - ‖A₂ - 1‖)]
    linarith
  have hs₁ : 0 < r ^ 2 - ‖A₁ - 1‖ ^ 2 := sub_sq_pos_of_norm_lt hA₁
  have hs₂ : 0 < r ^ 2 - ‖A₂ - 1‖ ^ 2 := sub_sq_pos_of_norm_lt hA₂
  have hs_comb : a * (r ^ 2 - ‖A₁ - 1‖ ^ 2) + b * (r ^ 2 - ‖A₂ - 1‖ ^ 2) =
      r ^ 2 - (a * ‖A₁ - 1‖ ^ 2 + b * ‖A₂ - 1‖ ^ 2) := by
    calc
      a * (r ^ 2 - ‖A₁ - 1‖ ^ 2) + b * (r ^ 2 - ‖A₂ - 1‖ ^ 2)
          = (a + b) * r ^ 2 - (a * ‖A₁ - 1‖ ^ 2 + b * ‖A₂ - 1‖ ^ 2) := by ring
      _ = r ^ 2 - (a * ‖A₁ - 1‖ ^ 2 + b * ‖A₂ - 1‖ ^ 2) := by rw [hab, one_mul]
  have hs_pos : 0 < a * (r ^ 2 - ‖A₁ - 1‖ ^ 2) + b * (r ^ 2 - ‖A₂ - 1‖ ^ 2) := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hs₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hs₁) (mul_nonneg hb hs₂.le)
  have hanti : (r ^ 2 - ‖(a • A₁ + b • A₂) - 1‖ ^ 2)⁻¹ ≤
      (a * (r ^ 2 - ‖A₁ - 1‖ ^ 2) + b * (r ^ 2 - ‖A₂ - 1‖ ^ 2))⁻¹ := by
    refine inv_anti₀ hs_pos ?_
    rw [hs_comb]
    linarith
  exact ⟨hnorm_lt, hanti.trans (inv_convex_comb_le hs₁ hs₂ ha hb hab)⟩

/-- Convexity of the real epigraph of `polyconvexBoundaryDatum r`. -/
theorem convex_epigraph_polyconvexBoundaryDatum (r : ℝ) :
    Convex ℝ {q : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) × ℝ |
      polyconvexBoundaryDatum r q.1 ≤ (q.2 : EReal)} := by
  rintro ⟨⟨A₁, H₁⟩, y₁⟩ h₁ ⟨⟨A₂, H₂⟩, y₂⟩ h₂ a b ha hb hab
  change polyconvexBoundaryDatum r (a • A₁ + b • A₂, a • H₁ + b • H₂) ≤
    ((a * y₁ + b * y₂ : ℝ) : EReal)
  change polyconvexBoundaryDatum r (A₁, H₁) ≤ (y₁ : EReal) at h₁
  change polyconvexBoundaryDatum r (A₂, H₂) ≤ (y₂ : EReal) at h₂
  rw [polyconvexBoundaryDatum_apply] at h₁ h₂ ⊢
  split_ifs at h₁ with hb₁
  · split_ifs at h₂ with hb₂
    · rw [EReal.coe_le_coe_iff] at h₁ h₂
      obtain ⟨hA_lt, hA_le⟩ := barrier_term_convex hb₁.1 hb₂.1 ha hb hab
      obtain ⟨hH_lt, hH_le⟩ := barrier_term_convex hb₁.2 hb₂.2 ha hb hab
      split_ifs with hnew
      · rw [EReal.coe_le_coe_iff]
        nlinarith
      · exact absurd ⟨hA_lt, hH_lt⟩ hnew
    · exact absurd h₂ (by simp)
  · exact absurd h₁ (by simp)

private lemma tendsto_barrier_top_of_ge {r : ℝ} (hr : 0 ≤ r)
    {p₀ : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ}
    (hp₀ : r ≤ ‖p₀.1 - 1‖) :
    Tendsto (polyconvexBoundaryDatum r) (𝓝 p₀) (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  intro x
  let M : ℝ := max x 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right x 1)
  have hxM : x ≤ M := le_max_left x 1
  have hcont : Continuous (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      r ^ 2 - ‖q.1 - 1‖ ^ 2) :=
    continuous_const.sub (((continuous_fst.sub continuous_const).norm).pow 2)
  have hlt0 : r ^ 2 - ‖p₀.1 - 1‖ ^ 2 < M⁻¹ := by
    have hsq : r ^ 2 ≤ ‖p₀.1 - 1‖ ^ 2 := by nlinarith
    have hinv : 0 < M⁻¹ := inv_pos.mpr hM_pos
    linarith
  filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hlt0] with q hq
  rcases q with ⟨A, H⟩
  change r ^ 2 - ‖A - 1‖ ^ 2 < M⁻¹ at hq
  rw [polyconvexBoundaryDatum_apply]
  split_ifs with hb
  · rw [EReal.coe_lt_coe_iff]
    have hsA : 0 < r ^ 2 - ‖A - 1‖ ^ 2 := sub_sq_pos_of_norm_lt hb.1
    have hsH : 0 < (r ^ 2 - ‖H - 1‖ ^ 2)⁻¹ := inv_pos.mpr (sub_sq_pos_of_norm_lt hb.2)
    have hM_lt : M < (r ^ 2 - ‖A - 1‖ ^ 2)⁻¹ := (lt_inv_comm₀ hsA hM_pos).mp hq
    linarith
  · exact EReal.coe_lt_top x

/-- Continuity of `polyconvexBoundaryDatum r` as a map into `EReal`. -/
theorem continuous_polyconvexBoundaryDatum (r : ℝ) :
    Continuous (polyconvexBoundaryDatum r) := by
  by_cases hr : r ≤ 0
  · have htop : polyconvexBoundaryDatum r = fun _ ↦ ⊤ := by
      ext ⟨A, H⟩
      rw [polyconvexBoundaryDatum_apply]
      split_ifs with h
      · linarith [norm_nonneg (A - 1), h.1]
      · rfl
    rw [htop]
    exact continuous_const
  have hr_nonneg : 0 ≤ r := le_of_not_ge hr
  rw [continuous_iff_continuousAt]
  rintro ⟨A₀, H₀⟩
  let U : Set (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) :=
    {q | ‖q.1 - 1‖ < r ∧ ‖q.2 - 1‖ < r}
  have hU_open : IsOpen U :=
    (isOpen_lt ((continuous_fst.sub continuous_const).norm) continuous_const).inter
      (isOpen_lt ((continuous_snd.sub continuous_const).norm) continuous_const)
  by_cases hmem : (A₀, H₀) ∈ U
  · have hcont_real : ContinuousOn
        (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
          (r ^ 2 - ‖q.1 - 1‖ ^ 2)⁻¹ + (r ^ 2 - ‖q.2 - 1‖ ^ 2)⁻¹) U := by
      refine (ContinuousOn.inv₀ ?_ ?_).add (ContinuousOn.inv₀ ?_ ?_)
      · exact (continuous_const.sub
          (((continuous_fst.sub continuous_const).norm).pow 2)).continuousOn
      · exact fun q hq ↦ (sub_sq_pos_of_norm_lt hq.1).ne'
      · exact (continuous_const.sub
          (((continuous_snd.sub continuous_const).norm).pow 2)).continuousOn
      · exact fun q hq ↦ (sub_sq_pos_of_norm_lt hq.2).ne'
    have hcont_at : ContinuousAt
        (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
          (((r ^ 2 - ‖q.1 - 1‖ ^ 2)⁻¹ + (r ^ 2 - ‖q.2 - 1‖ ^ 2)⁻¹ : ℝ) : EReal)) (A₀, H₀) :=
      continuous_coe_real_ereal.continuousAt.comp (hcont_real.continuousAt (hU_open.mem_nhds hmem))
    refine hcont_at.congr ?_
    filter_upwards [hU_open.mem_nhds hmem] with q hq
    rcases q with ⟨A, H⟩
    rw [polyconvexBoundaryDatum_apply]
    split_ifs with hnew
    · rfl
    · exact absurd hq hnew
  · have htop : polyconvexBoundaryDatum r (A₀, H₀) = ⊤ := by
      rw [polyconvexBoundaryDatum_apply]
      split_ifs with hnew
      · exact absurd hnew hmem
      · rfl
    rw [ContinuousAt, htop]
    have hnot : ¬ ‖A₀ - 1‖ < r ∨ ¬ ‖H₀ - 1‖ < r := not_and_or.mp hmem
    rcases hnot with hA_ge | hH_ge
    · exact tendsto_barrier_top_of_ge hr_nonneg (not_lt.mp hA_ge)
    · have hswap : Continuous (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
          (q.2, q.1)) := continuous_snd.prodMk continuous_fst
      have hlim := (tendsto_barrier_top_of_ge hr_nonneg (p₀ := (H₀, A₀))
        (not_lt.mp hH_ge)).comp (hswap.tendsto (A₀, H₀))
      refine hlim.congr fun q ↦ ?_
      rcases q with ⟨A, H⟩
      simp only [Function.comp_def, polyconvexBoundaryDatum_apply, and_comm, add_comm]

/-! ### 3. Coordinate Equivalence and Main Polyconvexity Theorem -/

private def matPairIndexEquiv : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ≃ Fin 18 :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

private noncomputable def matPairLinearEquiv :
    (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin 18) where
  toFun p := (WithLp.equiv 2 (Fin 18 → ℝ)).symm fun k ↦
    match matPairIndexEquiv.symm k with
    | Sum.inl (i, j) => p.1 i j
    | Sum.inr (i, j) => p.2 i j
  invFun v :=
    (Matrix.of fun i j ↦ v (matPairIndexEquiv (Sum.inl (i, j))),
     Matrix.of fun i j ↦ v (matPairIndexEquiv (Sum.inr (i, j))))
  left_inv p := by
    rcases p with ⟨A, H⟩
    ext i j <;> simp
  right_inv v := by
    ext k
    rcases h : matPairIndexEquiv.symm k with ⟨i, j⟩ | ⟨i, j⟩
    · have hk : matPairIndexEquiv (Sum.inl (i, j)) = k := by
        rw [← h, Equiv.apply_symm_apply]
      simp [← hk]
    · have hk : matPairIndexEquiv (Sum.inr (i, j)) = k := by
        rw [← h, Equiv.apply_symm_apply]
      simp [← hk]
  map_add' p q := by
    ext k
    rcases h : matPairIndexEquiv.symm k with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [h]
  map_smul' c p := by
    ext k
    rcases h : matPairIndexEquiv.symm k with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [h]

private noncomputable def matPairCLE :
    (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 18) :=
  matPairLinearEquiv.toContinuousLinearEquiv

private theorem contDiff_frobNormSq {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ ‖A‖ ^ 2) := by
  have hsum : (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ ‖A‖ ^ 2) =
      fun A ↦ ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2 := by
    ext A
    rw [Matrix.frobenius_norm_def]
    have hnn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hnn]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  let proj : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact proj.toContinuousLinearMap.contDiff.pow 2

private theorem contDiff_det_three {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A.det) := by
  have hdet : (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A.det) = fun A ↦
      A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 := by
    ext A
    exact Matrix.det_fin_three A
  rw [hdet]
  have e : ∀ i j : Fin 3, ContDiff ℝ n (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A i j) := by
    intro i j
    let proj : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact proj.toContinuousLinearMap.contDiff
  let t1 := ((e 0 0).mul (e 1 1)).mul (e 2 2)
  let t2 := ((e 0 0).mul (e 1 2)).mul (e 2 1)
  let t3 := ((e 0 1).mul (e 1 0)).mul (e 2 2)
  let t4 := ((e 0 1).mul (e 1 2)).mul (e 2 0)
  let t5 := ((e 0 2).mul (e 1 0)).mul (e 2 1)
  let t6 := ((e 0 2).mul (e 1 1)).mul (e 2 0)
  exact ((((t1.sub t2).sub t3).add t4).add t5).sub t6

private lemma convex_epigraph_add_frobNormSq
    {g₀ : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal}
    (hg₀_conv : Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      g₀ p.1 ≤ (p.2 : EReal)})
    (hg₀_nn : ∀ A H δ, 0 ≤ δ → (0 : EReal) ≤ g₀ (A, H, δ))
    (hg₀_neg : ∀ A H δ, δ < 0 → g₀ (A, H, δ) = ⊤) :
    Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      g₀ p.1 + ((‖p.1.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  rintro ⟨⟨A₁, H₁, δ₁⟩, y₁⟩ h₁ ⟨⟨A₂, H₂, δ₂⟩, y₂⟩ h₂ a b ha hb hab
  change g₀ (a • A₁ + b • A₂, a • H₁ + b • H₂, a * δ₁ + b * δ₂) +
    ((‖a • A₁ + b • A₂‖ ^ 2 : ℝ) : EReal) ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
  change g₀ (A₁, H₁, δ₁) + ((‖A₁‖ ^ 2 : ℝ) : EReal) ≤ (y₁ : EReal) at h₁
  change g₀ (A₂, H₂, δ₂) + ((‖A₂‖ ^ 2 : ℝ) : EReal) ≤ (y₂ : EReal) at h₂
  have hfin₁ : g₀ (A₁, H₁, δ₁) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_coe] at h₁
    exact (EReal.coe_lt_top y₁).not_ge h₁
  have hfin₂ : g₀ (A₂, H₂, δ₂) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_coe] at h₂
    exact (EReal.coe_lt_top y₂).not_ge h₂
  have hδ₁ : 0 ≤ δ₁ := not_lt.mp fun hlt ↦ hfin₁ (hg₀_neg A₁ H₁ δ₁ hlt)
  have hδ₂ : 0 ≤ δ₂ := not_lt.mp fun hlt ↦ hfin₂ (hg₀_neg A₂ H₂ δ₂ hlt)
  have hbot₁ : g₀ (A₁, H₁, δ₁) ≠ ⊥ := by
    intro hbot
    have h0 := hg₀_nn A₁ H₁ δ₁ hδ₁
    rw [hbot] at h0
    exact absurd h0 (by simp)
  have hbot₂ : g₀ (A₂, H₂, δ₂) ≠ ⊥ := by
    intro hbot
    have h0 := hg₀_nn A₂ H₂ δ₂ hδ₂
    rw [hbot] at h0
    exact absurd h0 (by simp)
  set z₁ : ℝ := (g₀ (A₁, H₁, δ₁)).toReal
  set z₂ : ℝ := (g₀ (A₂, H₂, δ₂)).toReal
  have hz₁_eq : g₀ (A₁, H₁, δ₁) = (z₁ : EReal) := (EReal.coe_toReal hfin₁ hbot₁).symm
  have hz₂_eq : g₀ (A₂, H₂, δ₂) = (z₂ : EReal) := (EReal.coe_toReal hfin₂ hbot₂).symm
  rw [hz₁_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at h₁
  rw [hz₂_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at h₂
  have hcomb := hg₀_conv (x := ((A₁, H₁, δ₁), z₁)) (le_of_eq hz₁_eq)
    (y := ((A₂, H₂, δ₂), z₂)) (le_of_eq hz₂_eq) ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
  have hnorm_sq : ‖a • A₁ + b • A₂‖ ^ 2 ≤ a * ‖A₁‖ ^ 2 + b * ‖A₂‖ ^ 2 := by
    have h1 : ‖a • A₁ + b • A₂‖ ≤ a * ‖A₁‖ + b * ‖A₂‖ := by
      calc
        ‖a • A₁ + b • A₂‖ ≤ ‖a • A₁‖ + ‖b • A₂‖ := norm_add_le _ _
        _ = a * ‖A₁‖ + b * ‖A₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h2 : ‖a • A₁ + b • A₂‖ ^ 2 ≤ (a * ‖A₁‖ + b * ‖A₂‖) ^ 2 := by
      nlinarith [norm_nonneg (a • A₁ + b • A₂)]
    have hid :
        a * ‖A₁‖ ^ 2 + b * ‖A₂‖ ^ 2 - (a * ‖A₁‖ + b * ‖A₂‖) ^ 2 =
          (1 - (a + b)) * (a * ‖A₁‖ ^ 2 + b * ‖A₂‖ ^ 2) +
            a * b * (‖A₁‖ - ‖A₂‖) ^ 2 := by ring
    rw [hab, sub_self, zero_mul, zero_add] at hid
    have h3 : (a * ‖A₁‖ + b * ‖A₂‖) ^ 2 ≤ a * ‖A₁‖ ^ 2 + b * ‖A₂‖ ^ 2 := by
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖A₁‖ - ‖A₂‖)]
    linarith
  have hcoe_norm : ((‖a • A₁ + b • A₂‖ ^ 2 : ℝ) : EReal) ≤
      ((a * ‖A₁‖ ^ 2 + b * ‖A₂‖ ^ 2 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr hnorm_sq
  have hsum_le : g₀ (a • A₁ + b • A₂, a • H₁ + b • H₂, a * δ₁ + b * δ₂) +
      ((‖a • A₁ + b • A₂‖ ^ 2 : ℝ) : EReal) ≤
      (((a * z₁ + b * z₂) + (a * ‖A₁‖ ^ 2 + b * ‖A₂‖ ^ 2) : ℝ) : EReal) := by
    rw [EReal.coe_add]
    exact add_le_add hcomb hcoe_norm
  exact hsum_le.trans (EReal.coe_le_coe_iff.mpr (by nlinarith))

/-- Existence of a smooth polyconvex free-energy density $\psi : M^{3\times 3}_+ \to [0, \infty)$
satisfying $\psi(A) \ge \|A\|^2$ and $\psi(A) \to \infty$ as $\det A \to 0+$ whose convex
representation $g$ is jointly continuous on $M^{3\times 3} \times M^{3\times 3} \times [0, \infty)$
while taking a finite value $g(\mathbf{1}, \mathbf{1}, 0) \neq \infty$ on the boundary
$\delta = 0$. -/
theorem exists_smooth_polyconvex_blowup_with_finite_boundary_rep :
    ∃ (ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
      (g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal),
      ContDiffOn ℝ ∞ ψ mat3PosDet ∧
      (∀ A ∈ mat3PosDet, 0 ≤ ψ A) ∧
      (∀ A ∈ mat3PosDet, ‖A‖ ^ 2 ≤ ψ A) ∧
      IsPolyconvex3D ψ ∧
      BlowsUpAsDetTendstoZero ψ ∧
      Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
        g p.1 ≤ (p.2 : EReal)} ∧
      ContinuousOn g (univ ×ˢ univ ×ˢ Ici (0 : ℝ)) ∧
      (∀ A H δ, 0 ≤ δ → (0 : EReal) ≤ g (A, H, δ)) ∧
      (∀ A H δ, 0 < δ → g (A, H, δ) ≠ ⊤) ∧
      ContDiffOn ℝ ∞
        (fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ ↦ (g p).toReal)
        (univ ×ˢ univ ×ˢ Ioi (0 : ℝ)) ∧
      (∀ A ∈ mat3PosDet, g (A, cof3 A, A.det) = (ψ A : EReal)) ∧
      g (1, 1, 0) ≠ ⊤ := by
  obtain ⟨r₀, hr₀, hball_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_mat3PosDet (1 : Matrix (Fin 3) (Fin 3) ℝ) (by simp)
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀
  have hball_det : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, ‖A - 1‖ ≤ r → 0 < A.det := by
    intro A hA
    have hdist : dist A 1 < r₀ := by
      rw [dist_eq_norm]
      dsimp only [r] at hA
      linarith
    exact hball_sub hdist
  let Φ : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ → EReal :=
    polyconvexBoundaryDatum r
  let Φ' : EuclideanSpace ℝ (Fin 18) → EReal := fun y ↦ Φ (matPairCLE.symm y)
  have hΦ'_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 18) × ℝ | Φ' p.1 ≤ (p.2 : EReal)} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have hcomb := convex_epigraph_polyconvexBoundaryDatum r
      (x := (matPairCLE.symm p₁.1, p₁.2)) hp₁
      (y := (matPairCLE.symm p₂.1, p₂.2)) hp₂ ha hb hab
    simpa [Φ', mem_ofPred_eq, map_add, map_smul] using hcomb
  have hΦ'_cont : Continuous Φ' :=
    (continuous_polyconvexBoundaryDatum r).comp matPairCLE.symm.continuous
  have hΦ'_bot : ∀ y, Φ' y ≠ ⊥ := fun y ↦ polyconvexBoundaryDatum_ne_bot r _
  have hΦ'_dom : ∃ y₀, Φ' y₀ ≠ ⊤ := by
    refine ⟨matPairCLE (1, 1), ?_⟩
    dsimp only [Φ', Φ]
    rw [matPairCLE.symm_apply_apply, polyconvexBoundaryDatum_one_one hr_pos]
    exact EReal.coe_ne_top _
  obtain ⟨φ, hφ_conv, _, hφ_neg, hφ_bot, hφ_zero, _, hφ_fin_pos, hφ_smooth, hφ_nn, hφ_cont, _⟩ :=
    exists_smooth_convex_halfSpace_extension hΦ'_conv hΦ'_cont.lowerSemicontinuous
      hΦ'_bot hΦ'_dom
  have hΦ'_nn : ∀ y, (0 : EReal) ≤ Φ' y := fun y ↦ polyconvexBoundaryDatum_nonneg r _
  let embed : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) →ₗ[ℝ]
      ℝ × EuclideanSpace ℝ (Fin 18) :=
    { toFun := fun p ↦ (p.2.2, matPairCLE (p.1, p.2.1))
      map_add' := fun p q ↦ Prod.ext rfl (by
        change matPairCLE ((p.1, p.2.1) + (q.1, q.2.1)) =
          matPairCLE (p.1, p.2.1) + matPairCLE (q.1, q.2.1)
        exact map_add matPairCLE _ _)
      map_smul' := fun c p ↦ Prod.ext rfl (by
        change matPairCLE (c • (p.1, p.2.1)) = c • matPairCLE (p.1, p.2.1)
        exact map_smul matPairCLE _ _) }
  have hembed_cont : Continuous embed :=
    (continuous_snd.comp continuous_snd).prodMk
      (matPairCLE.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hembed_smooth : ContDiff ℝ ∞ embed :=
    embed.toContinuousLinearMap.contDiff
  let g₀ : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal :=
    fun p ↦ φ (embed p)
  have hg₀_conv : Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      g₀ p.1 ≤ (p.2 : EReal)} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have hcomb := hφ_conv (x := (embed p₁.1, p₁.2)) hp₁ (y := (embed p₂.1, p₂.2)) hp₂ ha hb hab
    simpa [g₀, mem_ofPred_eq, map_add, map_smul] using hcomb
  have hg₀_nn : ∀ A H δ, 0 ≤ δ → (0 : EReal) ≤ g₀ (A, H, δ) :=
    fun A H δ _ ↦ hφ_nn hΦ'_nn (embed (A, H, δ))
  have hg₀_neg : ∀ A H δ, δ < 0 → g₀ (A, H, δ) = ⊤ :=
    fun A H δ hδ ↦ hφ_neg (embed (A, H, δ)) hδ
  have hg₀_fin_pos : ∀ A H δ, 0 < δ → g₀ (A, H, δ) ≠ ⊤ :=
    fun A H δ hδ ↦ hφ_fin_pos δ hδ (matPairCLE (A, H))
  have hg₀_bot : ∀ p, g₀ p ≠ ⊥ := fun p ↦ hφ_bot (embed p)
  have hg₀_zero : ∀ A H, g₀ (A, H, 0) = Φ (A, H) := by
    intro A H
    dsimp only [g₀, embed, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hφ_zero]
    dsimp only [Φ']
    rw [matPairCLE.symm_apply_apply]
  have hg₀_cont : ContinuousOn g₀ (univ ×ˢ univ ×ˢ Ici (0 : ℝ)) :=
    (hφ_cont hΦ'_cont).comp hembed_cont.continuousOn fun p hp ↦ ⟨hp.2.2, mem_univ _⟩
  have hg₀_smooth : ContDiffOn ℝ ∞ (fun p ↦ (g₀ p).toReal) (univ ×ˢ univ ×ˢ Ioi (0 : ℝ)) :=
    hφ_smooth.comp hembed_smooth.contDiffOn fun p hp ↦ ⟨hp.2.2, mem_univ _⟩
  let g : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ → EReal :=
    fun p ↦ g₀ p + ((‖p.1‖ ^ 2 : ℝ) : EReal)
  let ψ : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun A ↦ (g (A, cof3 A, A.det)).toReal
  have hg_conv : Convex ℝ {p : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ) × ℝ |
      g p.1 ≤ (p.2 : EReal)} :=
    convex_epigraph_add_frobNormSq hg₀_conv hg₀_nn hg₀_neg
  have hg_cont : ContinuousOn g (univ ×ˢ univ ×ˢ Ici (0 : ℝ)) := by
    intro p hp
    have hadd_cont : ContinuousAt (fun q : EReal × EReal ↦ q.1 + q.2)
        (g₀ p, ((‖p.1‖ ^ 2 : ℝ) : EReal)) :=
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
    have hpen_cont : ContinuousWithinAt
        (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ ↦
          ((‖q.1‖ ^ 2 : ℝ) : EReal)) (univ ×ˢ univ ×ˢ Ici (0 : ℝ)) p :=
      (continuous_coe_real_ereal.comp
        ((continuous_norm.comp continuous_fst).pow 2)).continuousWithinAt
    exact ContinuousAt.comp_continuousWithinAt
      (g := fun q : EReal × EReal ↦ q.1 + q.2)
      (f := fun q ↦ (g₀ q, ((‖q.1‖ ^ 2 : ℝ) : EReal)))
      hadd_cont ((hg₀_cont p hp).prodMk hpen_cont)
  have hg_nn : ∀ A H δ, 0 ≤ δ → (0 : EReal) ≤ g (A, H, δ) := by
    intro A H δ hδ
    exact add_nonneg (hg₀_nn A H δ hδ) (EReal.coe_nonneg.mpr (sq_nonneg _))
  have hg_fin_pos : ∀ A H δ, 0 < δ → g (A, H, δ) ≠ ⊤ := by
    intro A H δ hδ
    exact EReal.add_ne_top (hg₀_fin_pos A H δ hδ) (EReal.coe_ne_top _)
  have hg_smooth : ContDiffOn ℝ ∞ (fun p ↦ (g p).toReal) (univ ×ˢ univ ×ˢ Ioi (0 : ℝ)) := by
    have hpen_smooth : ContDiffOn ℝ ∞
        (fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ ↦ ‖p.1‖ ^ 2)
        (univ ×ˢ univ ×ˢ Ioi (0 : ℝ)) :=
      (contDiff_frobNormSq.comp contDiff_fst).contDiffOn
    refine (hg₀_smooth.add hpen_smooth).congr fun p hp ↦ ?_
    dsimp only [g]
    rw [EReal.toReal_add (hg₀_fin_pos p.1 p.2.1 p.2.2 hp.2.2) (hg₀_bot p)
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]
  have hψ_rep : ∀ A ∈ mat3PosDet, g (A, cof3 A, A.det) = (ψ A : EReal) := by
    intro A hA
    have hdet : 0 < A.det := mem_mat3PosDet.mp hA
    have htop : g (A, cof3 A, A.det) ≠ ⊤ := hg_fin_pos A (cof3 A) A.det hdet
    have hbot : g (A, cof3 A, A.det) ≠ ⊥ := by
      intro hbot
      have h0 := hg_nn A (cof3 A) A.det hdet.le
      rw [hbot] at h0
      exact absurd h0 (by simp)
    exact (EReal.coe_toReal htop hbot).symm
  have hψ_smooth : ContDiffOn ℝ ∞ ψ mat3PosDet := by
    let lift : Matrix (Fin 3) (Fin 3) ℝ →
        Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × ℝ :=
      fun A ↦ (A, cof3 A, A.det)
    have hlift_smooth : ContDiff ℝ ∞ lift :=
      contDiff_id.prodMk (contDiff_cof3.prodMk contDiff_det_three)
    exact hg_smooth.comp hlift_smooth.contDiffOn fun A hA ↦
      ⟨mem_univ _, mem_univ _, mem_mat3PosDet.mp hA⟩
  have hψ_nn : ∀ A ∈ mat3PosDet, 0 ≤ ψ A := by
    intro A hA
    exact EReal.toReal_nonneg (hg_nn A (cof3 A) A.det (mem_mat3PosDet.mp hA).le)
  have hψ_ge_sq : ∀ A ∈ mat3PosDet, ‖A‖ ^ 2 ≤ ψ A := by
    intro A hA
    have hdet : 0 < A.det := mem_mat3PosDet.mp hA
    have h0 : ((‖A‖ ^ 2 : ℝ) : EReal) ≤ g (A, cof3 A, A.det) := by
      have h1 := add_le_add_left (hg₀_nn A (cof3 A) A.det hdet.le) ((‖A‖ ^ 2 : ℝ) : EReal)
      rwa [zero_add] at h1
    rw [hψ_rep A hA, EReal.coe_le_coe_iff] at h0
    exact h0
  have hpoly : IsPolyconvex3D ψ :=
    ⟨g, hg_conv,
      fun A H δ hδ hbot ↦ by
        have h0 := hg_nn A H δ hδ
        rw [hbot] at h0
        exact absurd h0 (by simp),
      fun A hA ↦ hψ_rep A (mem_mat3PosDet.mpr hA)⟩
  have hblow : BlowsUpAsDetTendstoZero ψ := by
    by_contra hnot
    rw [blowsUpAsDetTendstoZero_iff] at hnot
    push Not at hnot
    obtain ⟨M, hM⟩ := hnot
    have hseq : ∀ k : ℕ, ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
        0 < A.det ∧ A.det < (1 : ℝ) / ((k : ℝ) + 1) ∧ ψ A < M :=
      fun k ↦ hM ((1 : ℝ) / ((k : ℝ) + 1)) (by positivity)
    choose A hA_pos hA_lt hψ_lt using hseq
    have hA_bdd : ∀ k : ℕ, A k ∈ Metric.closedBall (0 : Matrix (Fin 3) (Fin 3) ℝ) (M + 1) := by
      intro k
      have hsq : ‖A k‖ ^ 2 < M := lt_of_le_of_lt (hψ_ge_sq (A k) (hA_pos k)) (hψ_lt k)
      have hnorm : ‖A k‖ ≤ M + 1 := by nlinarith [norm_nonneg (A k)]
      simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
    obtain ⟨A₀, -, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : Matrix (Fin 3) (Fin 3) ℝ) (M + 1)).tendsto_subseq hA_bdd
    have hdet_zero : A₀.det = 0 := by
      have hdet_cont : Tendsto (fun k ↦ (A (φ k)).det) atTop (𝓝 A₀.det) :=
        (continuous_id.matrix_det.tendsto A₀).comp hφ_lim
      have hdet_squeeze : Tendsto (fun k ↦ (A (φ k)).det) atTop (𝓝 (0 : ℝ)) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
          (fun k ↦ (hA_pos (φ k)).le) (fun k ↦ (hA_lt (φ k)).le)
      exact tendsto_nhds_unique hdet_cont hdet_squeeze
    have hA₀_outside : ¬ ‖A₀ - 1‖ ≤ r := fun hle ↦ (hball_det A₀ hle).ne' hdet_zero
    have hg_top : g (A₀, cof3 A₀, 0) = ⊤ := by
      have hΦ_top : Φ (A₀, cof3 A₀) = ⊤ := by
        dsimp only [Φ]
        rw [polyconvexBoundaryDatum_apply]
        split_ifs with h
        · exact absurd h.1.le hA₀_outside
        · rfl
      dsimp only [g]
      rw [hg₀_zero, hΦ_top, EReal.top_add_coe]
    have hlift_lim : Tendsto (fun k ↦ (A (φ k), cof3 (A (φ k)), (A (φ k)).det))
        atTop (𝓝 (A₀, cof3 A₀, 0)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      refine hφ_lim.prodMk ((continuous_cof3.tendsto A₀).comp hφ_lim |>.prodMk ?_)
      rw [← hdet_zero]
      exact (continuous_id.matrix_det.tendsto A₀).comp hφ_lim
    have hlift_mem : ∀ k : ℕ,
        (A (φ k), cof3 (A (φ k)), (A (φ k)).det) ∈ univ ×ˢ univ ×ˢ Ici (0 : ℝ) :=
      fun k ↦ ⟨mem_univ _, mem_univ _, (hA_pos (φ k)).le⟩
    have hg_lim : Tendsto (fun k ↦ g (A (φ k), cof3 (A (φ k)), (A (φ k)).det))
        atTop (𝓝 ⊤) := by
      rw [← hg_top]
      exact (hg_cont (A₀, cof3 A₀, 0) ⟨mem_univ _, mem_univ _, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlift_lim
          (Eventually.of_forall hlift_mem))
    have hψ_lim : Tendsto (fun k ↦ (ψ (A (φ k)) : EReal)) atTop (𝓝 ⊤) :=
      hg_lim.congr fun k ↦ hψ_rep (A (φ k)) (hA_pos (φ k))
    have hev : ∀ᶠ k in atTop, (M : EReal) < (ψ (A (φ k)) : EReal) :=
      hψ_lim (Ioi_mem_nhds (EReal.coe_lt_top M))
    obtain ⟨k, hk⟩ := hev.exists
    rw [EReal.coe_lt_coe_iff] at hk
    linarith [hψ_lt (φ k)]
  have hg_one_one : g (1, 1, 0) ≠ ⊤ := by
    dsimp only [g]
    rw [hg₀_zero]
    dsimp only [Φ]
    rw [polyconvexBoundaryDatum_one_one hr_pos]
    exact EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  exact ⟨ψ, g, hψ_smooth, hψ_nn, hψ_ge_sq, hpoly, hblow, hg_conv, hg_cont, hg_nn, hg_fin_pos,
    hg_smooth, hψ_rep, hg_one_one⟩

end Papers.arxiv_2311_02671

end
