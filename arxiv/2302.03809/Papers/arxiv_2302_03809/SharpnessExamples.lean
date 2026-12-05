
module

/- Source paper attribution (adapted work):
   Adapted from Ralph Howard (https://arxiv.org/abs/2302.03809); copyright (c) 2023 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2302.03809/README.md.
-/

public import Papers.arxiv_2302_03809.LatticePointCounting

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Trace

/-!
# Sharpness Examples, Crystallographic Restriction, and Errata Witnesses (Section 7)

This module formalizes Section 7 (`\label{sec:examples}`, lines 1737–2096) of Ralph Howard,
*"Shur type comparison theorems for affine curves with application to lattice point estimates"*,
`arXiv:2302.03809v1` (2023):

1. **Section 7.1 ($k_0 = 0$ parabola sharpness, lines 1748–1788):** for any planar lattice
   $\Lambda = \Lambda(v_0, v_1, v_2)$ with $v_1 \wedge v_2 > 0$, the parabola
   $c(s) = v_0 + (\alpha s) v_1 + \frac{(\alpha s)(\alpha s + 1)}{2} v_2$ with
   $\alpha = (v_1 \wedge v_2)^{-1/3}$ is affine unit speed with $\varkappa \equiv 0$, passes
   through $p_j = c(j / \alpha) \in \Lambda$ at spacing $L = G_0(A_\Lambda / 2) = 1 / \alpha$,
   and achieves equality in Theorem 6.10 ($2m + 2$ points on $[0, (2m+1)L]$) and Theorem 6.11
   ($2m + 1$ points on $[L, (2m+1)L]$).
2. **Section 7.2 (`\label{prop:equal_spaced}`, lines 1865–1910):** four equally spaced lattice
   points $p_1, p_2, p_3, p_4$ on a constant-curvature conic component with
   $\mathrm{area}(\triangle p_2 p_3 p_4) = A_\Lambda / 2$ generate an infinite bi-directional
   lattice progression via a unique special affine motion $\phi$ preserving both $\mathcal{C}$ and
   $\Lambda$, with $H_{k_0}(L) = A_\Lambda / 2$.
3. **Section 7.3 ($k_0 < 0$ hyperbola & Fibonacci lattice points, lines 1915–2003,
   `\label{ex:ZxZ}` and general lattice transfer):** on $x^2 - xy - y^2 = 1$ with
   $\alpha = 2^{-1/3} 5^{1/6}$ and $L = \alpha^{-1} \mathrm{arcsinh}(\sqrt{5}/2)$, the
   points $c(jL)$ ($j \in \mathbb{Z}$) are integral Fibonacci points $(1,0), (1,-1), (2,-3),
   (5,-8), \dots$, achieving sharpness on $[0, (2m+1)L]$ and $[L, (2m+1)L]$, and transferring to
   every planar lattice $\Lambda$.
4. **Section 7.4 (`\label{subsec:k>0}`, crystallographic restriction, lines 2022–2096):** any
   rotation preserving a planar lattice satisfies $2 \cos \theta \in \mathbb{Z}$, forcing
   $\cos \theta \in \{-1, -1/2, 0, 1/2, 1\}$ and at most $6$ lattice points on an evenly spaced
   circle/ellipse, realized by the square ($4$ points) and hexagonal ($6$ points) lattices.
5. **Joint non-vacuity and compiled-source discrepancy disproof witnesses** for
   `README.md#formalization-notes`.
-/

open Set Filter MeasureTheory
open scoped Topology Matrix

namespace Papers.arxiv_2302_03809

public section

section LatticePreservationLemmas

/-- **Lemma 7.1 (`\label{lem:lat=lat'}`, lines 1796–1828):**
If two planar lattices satisfy $\Lambda' \subseteq \Lambda$ and $A_{\Lambda'} = A_\Lambda$, then
$\Lambda' = \Lambda$ (as subsets of $\mathbb{R}^2$). -/
theorem PlaneLattice.carrier_eq_of_subset_of_fundamentalArea_eq
    {Λ Λ' : PlaneLattice} (hsub : Λ'.carrier ⊆ Λ.carrier)
    (harea : Λ.fundamentalArea = Λ'.fundamentalArea) :
    Λ'.carrier = Λ.carrier := by
  refine Subset.antisymm hsub fun p hp ↦ ?_
  obtain ⟨m₀, n₀, hv₀⟩ := hsub Λ'.origin_mem
  obtain ⟨m₁, n₁, hv₁⟩ := hsub Λ'.origin_add_gen₁_mem
  obtain ⟨m₂, n₂, hv₂⟩ := hsub Λ'.origin_add_gen₂_mem
  let a₁₁ : ℤ := m₁ - m₀
  let a₁₂ : ℤ := n₁ - n₀
  let a₂₁ : ℤ := m₂ - m₀
  let a₂₂ : ℤ := n₂ - n₀
  have hg₁ : Λ'.gen₁ = (a₁₁ : ℝ) • Λ.gen₁ + (a₁₂ : ℝ) • Λ.gen₂ := by
    have h1 : Λ'.gen₁ = (Λ'.origin + Λ'.gen₁) - Λ'.origin := by abel
    rw [h1, hv₁, hv₀]
    dsimp [a₁₁, a₁₂]; push_cast; module
  have hg₂ : Λ'.gen₂ = (a₂₁ : ℝ) • Λ.gen₁ + (a₂₂ : ℝ) • Λ.gen₂ := by
    have h2 : Λ'.gen₂ = (Λ'.origin + Λ'.gen₂) - Λ'.origin := by abel
    rw [h2, hv₂, hv₀]
    dsimp [a₂₁, a₂₂]; push_cast; module
  let d : ℤ := a₁₁ * a₂₂ - a₁₂ * a₂₁
  have hdet' : Affine.planarDetForm ![Λ'.gen₁, Λ'.gen₂] =
      (d : ℝ) * Affine.planarDetForm ![Λ.gen₁, Λ.gen₂] := by
    rw [hg₁, hg₂]
    simp only [Affine.planarDetForm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [d]; push_cast; ring
  have hd_abs : |d| = 1 := by
    have h1 : |Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]| =
        |(d : ℝ)| * |Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]| := by
      rw [PlaneLattice.fundamentalArea_def, PlaneLattice.fundamentalArea_def,
        hdet', abs_mul] at harea
      exact harea
    have hreal1 : |(d : ℝ)| = 1 :=
      mul_right_cancel₀ (abs_ne_zero.2 Λ.det_ne_zero) (by linarith)
    rw [← Int.cast_abs] at hreal1
    exact_mod_cast hreal1
  have hd_sq : (d : ℝ) * (d : ℝ) = 1 := by
    have hd_cases := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 hd_abs
    rcases hd_cases with hd1 | hdm1
    · simp [hd1]
    · simp [hdm1]
  -- Cramer's rule inverse over ℤ: B = d * adj(A) has integer entries and B * A = I₂
  let b₁₁ : ℤ := d * a₂₂
  let b₁₂ : ℤ := -(d * a₁₂)
  let b₂₁ : ℤ := -(d * a₂₁)
  let b₂₂ : ℤ := d * a₁₁
  have hb1 : (b₁₁ : ℝ) * (a₁₁ : ℝ) + (b₁₂ : ℝ) * (a₂₁ : ℝ) = 1 := by
    have h1 : (b₁₁ : ℝ) * (a₁₁ : ℝ) + (b₁₂ : ℝ) * (a₂₁ : ℝ) = (d : ℝ) * (d : ℝ) := by
      dsimp [b₁₁, b₁₂, d]; push_cast; ring
    exact h1.trans hd_sq
  have hb2 : (b₁₁ : ℝ) * (a₁₂ : ℝ) + (b₁₂ : ℝ) * (a₂₂ : ℝ) = 0 := by
    dsimp [b₁₁, b₁₂]; push_cast; ring
  have hb3 : (b₂₁ : ℝ) * (a₁₁ : ℝ) + (b₂₂ : ℝ) * (a₂₁ : ℝ) = 0 := by
    dsimp [b₂₁, b₂₂]; push_cast; ring
  have hb4 : (b₂₁ : ℝ) * (a₁₂ : ℝ) + (b₂₂ : ℝ) * (a₂₂ : ℝ) = 1 := by
    have h4 : (b₂₁ : ℝ) * (a₁₂ : ℝ) + (b₂₂ : ℝ) * (a₂₂ : ℝ) = (d : ℝ) * (d : ℝ) := by
      dsimp [b₂₁, b₂₂, d]; push_cast; ring
    exact h4.trans hd_sq
  have hgen₁_inv : Λ.gen₁ = (b₁₁ : ℝ) • Λ'.gen₁ + (b₁₂ : ℝ) • Λ'.gen₂ := by
    rw [hg₁, hg₂]
    have hcomb : (b₁₁ : ℝ) • ((a₁₁ : ℝ) • Λ.gen₁ + (a₁₂ : ℝ) • Λ.gen₂) +
        (b₁₂ : ℝ) • ((a₂₁ : ℝ) • Λ.gen₁ + (a₂₂ : ℝ) • Λ.gen₂) =
        ((b₁₁ : ℝ) * a₁₁ + (b₁₂ : ℝ) * a₂₁) • Λ.gen₁ +
        ((b₁₁ : ℝ) * a₁₂ + (b₁₂ : ℝ) * a₂₂) • Λ.gen₂ := by module
    rw [hcomb, hb1, hb2, zero_smul, one_smul, add_zero]
  have hgen₂_inv : Λ.gen₂ = (b₂₁ : ℝ) • Λ'.gen₁ + (b₂₂ : ℝ) • Λ'.gen₂ := by
    rw [hg₁, hg₂]
    have hcomb : (b₂₁ : ℝ) • ((a₁₁ : ℝ) • Λ.gen₁ + (a₁₂ : ℝ) • Λ.gen₂) +
        (b₂₂ : ℝ) • ((a₂₁ : ℝ) • Λ.gen₁ + (a₂₂ : ℝ) • Λ.gen₂) =
        ((b₂₁ : ℝ) * a₁₁ + (b₂₂ : ℝ) * a₂₁) • Λ.gen₁ +
        ((b₂₁ : ℝ) * a₁₂ + (b₂₂ : ℝ) * a₂₂) • Λ.gen₂ := by module
    rw [hcomb, hb3, hb4, zero_smul, one_smul, zero_add]
  obtain ⟨m, n, rfl⟩ := hp
  have horig : Λ.origin = Λ'.origin + (-m₀ : ℤ) • Λ.gen₁ + (-n₀ : ℤ) • Λ.gen₂ := by
    rw [hv₀]; module
  refine ⟨(m - m₀) * b₁₁ + (n - n₀) * b₂₁, (m - m₀) * b₁₂ + (n - n₀) * b₂₂, ?_⟩
  have hlin : Λ.origin + (m : ℝ) • Λ.gen₁ + (n : ℝ) • Λ.gen₂ =
      Λ'.origin + ((m - m₀ : ℤ) : ℝ) • Λ.gen₁ + ((n - n₀ : ℤ) : ℝ) • Λ.gen₂ := by
    rw [horig]; push_cast; module
  rw [hlin, hgen₁_inv, hgen₂_inv]
  push_cast; module

/-- **Lemma 7.2 (`\label{lem:prservess}`, lines 1832–1862):**
If $\phi$ is a special affine motion of $\mathbb{R}^2$ and $p_0, p_1, p_2 \in \Lambda$ satisfy
$\phi(p_0), \phi(p_1), \phi(p_2) \in \Lambda$ and
$\mathrm{area}(\triangle \phi(p_0)\phi(p_1)\phi(p_2)) = A_\Lambda / 2$, then
$\phi(\Lambda) = \Lambda$. -/
theorem PlaneLattice.image_carrier_eq_of_isSpecialAffineMotion
    {Λ : PlaneLattice} {φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSpecialAffineMotion φ)
    {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ∈ Λ) (hp₁ : p₁ ∈ Λ) (hp₂ : p₂ ∈ Λ)
    (hφ₀ : φ p₀ ∈ Λ) (hφ₁ : φ p₁ ∈ Λ) (hφ₂ : φ p₂ ∈ Λ)
    (harea : triangleArea (φ p₀) (φ p₁) (φ p₂) = Λ.fundamentalArea / 2) :
    φ '' Λ.carrier = Λ.carrier := by
  have harea0 : triangleArea p₀ p₁ p₂ = Λ.fundamentalArea / 2 := by
    have hpres := triangleArea_specialAffineMotion hφ p₀ p₁ p₂
    rwa [hpres] at harea
  have hdet0 : Affine.planarDetForm ![p₁ - p₀, p₂ - p₀] ≠ 0 := by
    intro h0; rw [triangleArea_def, h0] at harea0; simp at harea0
    linarith [Λ.fundamentalArea_pos]
  have hdetφ : Affine.planarDetForm ![φ p₁ - φ p₀, φ p₂ - φ p₀] ≠ 0 := by
    intro h0; rw [triangleArea_def, h0] at harea; simp at harea
    linarith [Λ.fundamentalArea_pos]
  let Λ₁ : PlaneLattice := ⟨p₀, p₁ - p₀, p₂ - p₀, hdet0⟩
  let Λ₂ : PlaneLattice := ⟨φ p₀, φ p₁ - φ p₀, φ p₂ - φ p₀, hdetφ⟩
  have hsub1 : Λ₁.carrier ⊆ Λ.carrier := by
    rintro q ⟨m, n, rfl⟩
    obtain ⟨m₀, n₀, rfl⟩ := hp₀
    obtain ⟨m₁, n₁, rfl⟩ := hp₁
    obtain ⟨m₂, n₂, rfl⟩ := hp₂
    refine ⟨m₀ + m * (m₁ - m₀) + n * (m₂ - m₀), n₀ + m * (n₁ - n₀) + n * (n₂ - n₀), ?_⟩
    dsimp [Λ₁]; push_cast; module
  have hsub2 : Λ₂.carrier ⊆ Λ.carrier := by
    rintro q ⟨m, n, rfl⟩
    obtain ⟨m₀, n₀, hm₀⟩ := hφ₀
    obtain ⟨m₁, n₁, hm₁⟩ := hφ₁
    obtain ⟨m₂, n₂, hm₂⟩ := hφ₂
    refine ⟨m₀ + m * (m₁ - m₀) + n * (m₂ - m₀), n₀ + m * (n₁ - n₀) + n * (n₂ - n₀), ?_⟩
    dsimp only [Λ₂]
    rw [hm₀, hm₁, hm₂]; push_cast; module
  have ha1 : Λ.fundamentalArea = Λ₁.fundamentalArea := by
    conv_rhs => rw [PlaneLattice.fundamentalArea_def]; simp only [Λ₁]
    rw [triangleArea_def] at harea0; linarith
  have ha2 : Λ.fundamentalArea = Λ₂.fundamentalArea := by
    conv_rhs => rw [PlaneLattice.fundamentalArea_def]; simp only [Λ₂]
    rw [triangleArea_def] at harea; linarith
  have heq1 := PlaneLattice.carrier_eq_of_subset_of_fundamentalArea_eq hsub1 ha1
  have heq2 := PlaneLattice.carrier_eq_of_subset_of_fundamentalArea_eq hsub2 ha2
  have hlin_p1 : φ.linear (p₁ - p₀) = φ p₁ - φ p₀ := by
    have : p₁ = (p₁ - p₀) +ᵥ p₀ := by rw [vadd_eq_add]; abel
    conv_rhs => rw [this, AffineMap.map_vadd, vadd_eq_add]
    abel
  have hlin_p2 : φ.linear (p₂ - p₀) = φ p₂ - φ p₀ := by
    have : p₂ = (p₂ - p₀) +ᵥ p₀ := by rw [vadd_eq_add]; abel
    conv_rhs => rw [this, AffineMap.map_vadd, vadd_eq_add]
    abel
  have hφ_comb : ∀ m n : ℤ,
      φ (p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₀)) =
        φ p₀ + (m : ℝ) • (φ p₁ - φ p₀) + (n : ℝ) • (φ p₂ - φ p₀) := by
    intro m n
    have h1 : φ (p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₀)) - φ p₀ =
        φ.linear ((m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₀)) := by
      have : p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₀) =
          ((m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₀)) +ᵥ p₀ := by rw [vadd_eq_add]; abel
      rw [this, AffineMap.map_vadd, vadd_eq_add]; abel
    have h2 : φ (p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₀)) =
        φ.linear ((m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₀)) + φ p₀ :=
      sub_eq_iff_eq_add.1 h1
    rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul, hlin_p1, hlin_p2] at h2
    rw [h2]; abel
  have himg_eq : φ '' Λ₁.carrier = Λ₂.carrier := by
    ext q
    simp only [mem_image, PlaneLattice.carrier_def, mem_ofPred_eq]
    dsimp only [Λ₁, Λ₂]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨m, n, rfl⟩, rfl⟩
      exact ⟨m, n, hφ_comb m n⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨p₀ + (m : ℝ) • (p₁ - p₀) + (n : ℝ) • (p₂ - p₀), ⟨m, n, rfl⟩, hφ_comb m n⟩
  calc φ '' Λ.carrier = φ '' Λ₁.carrier := by rw [heq1]
    _ = Λ₂.carrier := himg_eq
    _ = Λ.carrier := heq2

end LatticePreservationLemmas

private lemma affineCurvatureOn_subset_univ
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a < b)
    (hc4 : ContDiff ℝ 4 c) {s : ℝ} (hs : s ∈ Icc a b) :
    affineCurvatureOn c (Icc a b) s = affineCurvatureOn c univ s := by
  have hud1 := uniqueDiffOn_Icc hab
  have hud2 : UniqueDiffOn ℝ (univ : Set ℝ) := uniqueDiffOn_univ
  simp only [affineCurvatureOn_apply, iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_subset (subset_univ _) hud1 hud2 (hc4.contDiffOn.of_le (by norm_num)) hs,
    iteratedFDerivWithin_subset (subset_univ _) hud1 hud2 (hc4.contDiffOn.of_le (by norm_num)) hs]

private lemma triangleArea_ne_zero_on_image_of_curv_nonpos
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b k₀ : ℝ} (hab : a < b)
    (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hk₀ : ∀ s ∈ Icc a b, k₀ ≤ affineCurvatureOn c (Icc a b) s)
    (hcurv : ∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s ≤ 0)
    {q₁ q₂ q₃ : EuclideanSpace ℝ (Fin 2)}
    (hq₁ : q₁ ∈ c '' Icc a b) (hq₂ : q₂ ∈ c '' Icc a b) (hq₃ : q₃ ∈ c '' Icc a b)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    triangleArea q₁ q₂ q₃ ≠ 0 := by
  have hL : 0 < (b - a) / 2 := by linarith
  obtain ⟨_, htri⟩ := strictMonoOn_and_triangleArea_ne_zero_of_curvature_bounds
    (L := (b - a) / 2) (k₀ := k₀) (k₁ := 0)
    hab hL (by linarith) hc4 hunit hk₀ hcurv (sq_nonneg _)
  rcases hq₁ with ⟨s₁, hs₁, rfl⟩
  rcases hq₂ with ⟨s₂, hs₂, rfl⟩
  rcases hq₃ with ⟨s₃, hs₃, rfl⟩
  have hs12 : s₁ ≠ s₂ := fun h ↦ h12 (congrArg c h)
  have hs13 : s₁ ≠ s₃ := fun h ↦ h13 (congrArg c h)
  have hs23 : s₂ ≠ s₃ := fun h ↦ h23 (congrArg c h)
  have hswap12 : ∀ x y z, triangleArea x y z = triangleArea y x z := by
    intro x y z; rw [triangleArea_def, triangleArea_def]
    simp only [Affine.planarDetForm_apply, PiLp.sub_apply]
    rw [show (x 0 - y 0) * (z 1 - y 1) - (x 1 - y 1) * (z 0 - y 0) =
      -((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) by ring, abs_neg]
  have hswap23 : ∀ x y z, triangleArea x y z = triangleArea x z y := by
    intro x y z; rw [triangleArea_def, triangleArea_def]
    simp only [Affine.planarDetForm_apply, PiLp.sub_apply]
    rw [show (z 0 - x 0) * (y 1 - x 1) - (z 1 - x 1) * (y 0 - x 0) =
      -((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) by ring, abs_neg]
  rcases lt_trichotomy s₁ s₂ with h1_2 | rfl | h2_1
  · rcases lt_trichotomy s₂ s₃ with h2_3 | rfl | h3_2
    · exact htri hs₁ hs₂ hs₃ h1_2 h2_3
    · exact absurd rfl hs23
    · rcases lt_trichotomy s₁ s₃ with h1_3 | rfl | h3_1
      · rw [hswap23]; exact htri hs₁ hs₃ hs₂ h1_3 h3_2
      · exact absurd rfl hs13
      · rw [hswap23, hswap12]; exact htri hs₃ hs₁ hs₂ h3_1 h1_2
  · exact absurd rfl hs12
  · rcases lt_trichotomy s₁ s₃ with h1_3 | rfl | h3_1
    · rw [hswap12]; exact htri hs₂ hs₁ hs₃ h2_1 h1_3
    · exact absurd rfl hs13
    · rcases lt_trichotomy s₂ s₃ with h2_3 | rfl | h3_2
      · rw [hswap12, hswap23]; exact htri hs₂ hs₃ hs₁ h2_3 h3_1
      · exact absurd rfl hs23
      · rw [hswap12, hswap23, hswap12]; exact htri hs₃ hs₂ hs₁ h3_2 h2_1

private lemma latticeTriangleMultiplicity_le_of_exists
    {S : Set (EuclideanSpace ℝ (Fin 2))} {Λ : PlaneLattice} {m : ℕ}
    (hnc : ∀ q₁ ∈ S, q₁ ∈ Λ → ∀ q₂ ∈ S, q₂ ∈ Λ → ∀ q₃ ∈ S, q₃ ∈ Λ →
      q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ → triangleArea q₁ q₂ q₃ ≠ 0)
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hp₁S : p₁ ∈ S) (hp₂S : p₂ ∈ S) (hp₃S : p₃ ∈ S)
    (hp₁Λ : p₁ ∈ Λ) (hp₂Λ : p₂ ∈ Λ) (hp₃Λ : p₃ ∈ Λ)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hstrict : triangleArea p₁ p₂ p₃ < (((m + 1 : ℕ) : ℝ) / 2) * Λ.fundamentalArea) :
    latticeTriangleMultiplicity S Λ ≤ m := by
  have hle := latticeTriangleMultiplicity_spec hnc hp₁S hp₁Λ hp₂S hp₂Λ hp₃S hp₃Λ h12 h13 h23
  have hlt : ((latticeTriangleMultiplicity S Λ : ℝ) / 2) * Λ.fundamentalArea <
      (((m + 1 : ℕ) : ℝ) / 2) * Λ.fundamentalArea := hle.trans_lt hstrict
  have hkl : (latticeTriangleMultiplicity S Λ : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    nlinarith [Λ.fundamentalArea_pos]
  exact Nat.lt_succ_iff.1 (Nat.cast_lt.1 hkl)

section ParabolaSharpness

/-- **Section 7.1 (`\label{sec:examples}`, lines 1755–1761):**
Given a planar lattice $\Lambda = \Lambda(v_0, v_1, v_2)$ with $v_1 \wedge v_2 > 0$,
$\alpha = (v_1 \wedge v_2)^{-1/3}$ and the parabola
$$c(s) = v_0 + (\alpha s) v_1 + \frac{(\alpha s)(\alpha s + 1)}{2} v_2.$$
(Correcting the source typo on line 1760 that printed $(\alpha s) v_2$ instead of $(\alpha s) v_1$,
as confirmed by line 1769 $p_j = v_0 + j v_1 + \frac{j(j+1)}{2} v_2$.) -/
noncomputable def parabolaSharpCurve (Λ : PlaneLattice) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  let α : ℝ := (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (-(1 / 3 : ℝ))
  fun s ↦ Λ.origin + (α * s) • Λ.gen₁ + ((α * s) * (α * s + 1) / 2) • Λ.gen₂

theorem parabolaSharpCurve_contDiff (Λ : PlaneLattice) :
    ContDiff ℝ (⊤ : ℕ∞) (parabolaSharpCurve Λ) := by
  unfold parabolaSharpCurve
  dsimp only
  refine ((contDiff_const.add ((contDiff_const.mul contDiff_id).smul contDiff_const)).add ?_)
  exact ((((contDiff_const.mul contDiff_id).mul
    ((contDiff_const.mul contDiff_id).add contDiff_const)).div_const 2).smul contDiff_const)

theorem parabolaSharpCurve_deriv (Λ : PlaneLattice) (s : ℝ) :
    let α : ℝ := (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (-(1 / 3 : ℝ))
    deriv (parabolaSharpCurve Λ) s = α • Λ.gen₁ + (α * (α * s + 1 / 2)) • Λ.gen₂ := by
  dsimp only [parabolaSharpCurve]
  set α : ℝ := (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (-(1 / 3 : ℝ))
  have h1 : HasDerivAt (fun t : ℝ ↦ α * t) α s := by
    simpa using (hasDerivAt_id' s).const_mul α
  have h2 : HasDerivAt (fun t : ℝ ↦ (α * t) * (α * t + 1) / 2) (α * (α * s + 1 / 2)) s := by
    refine (((h1.mul (h1.add_const 1)).div_const 2)).congr_deriv ?_
    ring
  have hc : HasDerivAt (fun t : ℝ ↦ Λ.origin + (α * t) • Λ.gen₁ +
      ((α * t) * (α * t + 1) / 2) • Λ.gen₂)
      (0 + α • Λ.gen₁ + (α * (α * s + 1 / 2)) • Λ.gen₂) s :=
    ((hasDerivAt_const s Λ.origin).add (h1.smul_const Λ.gen₁)).add (h2.smul_const Λ.gen₂)
  rw [hc.deriv, zero_add]

theorem parabolaSharpCurve_deriv2 (Λ : PlaneLattice) (s : ℝ) :
    let α : ℝ := (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (-(1 / 3 : ℝ))
    iteratedDeriv 2 (parabolaSharpCurve Λ) s = (α ^ 2) • Λ.gen₂ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  set α : ℝ := (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (-(1 / 3 : ℝ))
  have hfun : deriv (parabolaSharpCurve Λ) =
      fun t ↦ α • Λ.gen₁ + (α * (α * t + 1 / 2)) • Λ.gen₂ :=
    funext fun t ↦ parabolaSharpCurve_deriv Λ t
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ α * (α * t + 1 / 2)) (α ^ 2) s := by
    refine ((((hasDerivAt_id' s).const_mul α).add_const (1 / 2)).const_mul α).congr_deriv ?_
    ring
  have hc : HasDerivAt (fun t : ℝ ↦ α • Λ.gen₁ + (α * (α * t + 1 / 2)) • Λ.gen₂)
      (0 + (α ^ 2) • Λ.gen₂) s :=
    (hasDerivAt_const s (α • Λ.gen₁)).add (hd.smul_const Λ.gen₂)
  rw [hc.deriv, zero_add]

theorem parabolaSharpCurve_deriv3 (Λ : PlaneLattice) (s : ℝ) :
    iteratedDeriv 3 (parabolaSharpCurve Λ) s = 0 := by
  rw [iteratedDeriv_succ]
  set α : ℝ := (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (-(1 / 3 : ℝ))
  have hfun : iteratedDeriv 2 (parabolaSharpCurve Λ) = fun _ ↦ (α ^ 2) • Λ.gen₂ :=
    funext fun t ↦ parabolaSharpCurve_deriv2 Λ t
  rw [hfun, deriv_const]

/-- **Section 7.1 (lines 1762–1771):** for $v_1 \wedge v_2 > 0$, `parabolaSharpCurve Λ` is
affine unit speed with constant curvature $0$ and passes through $p_j \in \Lambda$ at
$s_j = j/\alpha$. -/
theorem parabolaSharpCurve_unit_curv_and_lattice (Λ : PlaneLattice)
    (hpos : 0 < Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) :
    let α : ℝ := (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (-(1 / 3 : ℝ))
    IsAffineUnitSpeedOn (parabolaSharpCurve Λ) univ ∧
    (∀ s : ℝ, affineCurvatureOn (parabolaSharpCurve Λ) univ s = 0) ∧
    (∀ j : ℤ, parabolaSharpCurve Λ ((j : ℝ) / α) ∈ Λ.carrier) ∧
    Function.Injective (parabolaSharpCurve Λ) := by
  set α : ℝ := (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (-(1 / 3 : ℝ))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hpos _
  have hα_cube : α ^ 3 * Affine.planarDetForm ![Λ.gen₁, Λ.gen₂] = 1 := by
    dsimp only [α]
    rw [← Real.rpow_natCast ((Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (-(1 / 3 : ℝ))) 3,
      ← Real.rpow_mul hpos.le]
    calc (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (-(1 / 3 : ℝ) * (3 : ℕ)) *
          Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]
        = (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (-(1 : ℝ)) *
            (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (1 : ℝ) := by norm_num
      _ = (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (-(1 : ℝ) + 1) :=
          (Real.rpow_add hpos _ _).symm
      _ = 1 := by norm_num
  have hwronsk : ∀ s : ℝ, affineWronskianOn (parabolaSharpCurve Λ) univ s = 1 := by
    intro s
    rw [affineWronskianOn_apply, derivWithin_univ, iteratedDerivWithin_univ,
      parabolaSharpCurve_deriv Λ s, parabolaSharpCurve_deriv2 Λ s]
    simp only [Affine.planarDetForm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdet : (α * Λ.gen₁ 0 + α * (α * s + 1 / 2) * Λ.gen₂ 0) * (α ^ 2 * Λ.gen₂ 1) -
        (α * Λ.gen₁ 1 + α * (α * s + 1 / 2) * Λ.gen₂ 1) * (α ^ 2 * Λ.gen₂ 0) =
        α ^ 3 * (Λ.gen₁ 0 * Λ.gen₂ 1 - Λ.gen₁ 1 * Λ.gen₂ 0) := by ring
    dsimp only [α] at hdet
    simp only [Affine.planarDetForm_apply] at hdet
    rw [hdet, ← Affine.planarDetForm_apply]
    exact hα_cube
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isAffineUnitSpeedOn_iff]
    exact ⟨(parabolaSharpCurve_contDiff Λ).contDiffOn.of_le (by norm_num),
      fun s _ ↦ hwronsk s⟩
  · intro s
    rw [affineCurvatureOn_apply, iteratedDerivWithin_univ (n := 3), parabolaSharpCurve_deriv3 Λ s]
    simp [Affine.planarDetForm_apply]
  · intro j
    obtain ⟨k, hk⟩ := Int.even_mul_succ_self j
    refine ⟨j, k, ?_⟩
    dsimp only [parabolaSharpCurve, α]
    have hmul : α * ((j : ℝ) / α) = (j : ℝ) := mul_div_cancel₀ _ hα_pos.ne'
    rw [hmul]
    have hhalf : (j : ℝ) * ((j : ℝ) + 1) / 2 = (k : ℝ) := by
      have hk_cast : ((j * (j + 1) : ℤ) : ℝ) = ((k + k : ℤ) : ℝ) := by exact_mod_cast hk
      push_cast at hk_cast
      linarith
    rw [hhalf]
  · intro s₁ s₂ heq
    have hsub := sub_eq_zero.2 heq
    dsimp only [parabolaSharpCurve, α] at hsub
    have hlin : (α * (s₁ - s₂)) • Λ.gen₁ +
        ((α * s₁) * (α * s₁ + 1) / 2 - (α * s₂) * (α * s₂ + 1) / 2) • Λ.gen₂ = 0 := by
      calc (α * (s₁ - s₂)) • Λ.gen₁ +
            ((α * s₁) * (α * s₁ + 1) / 2 - (α * s₂) * (α * s₂ + 1) / 2) • Λ.gen₂
          = (Λ.origin + (α * s₁) • Λ.gen₁ + ((α * s₁) * (α * s₁ + 1) / 2) • Λ.gen₂) -
              (Λ.origin + (α * s₂) • Λ.gen₁ + ((α * s₂) * (α * s₂ + 1) / 2) • Λ.gen₂) := by
            module
        _ = 0 := hsub
    have hdet0 := congrArg (fun v ↦ Affine.planarDetForm ![v, Λ.gen₂]) hlin
    simp only [Affine.planarDetForm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at hdet0
    have hfac : α * (s₁ - s₂) * (Λ.gen₁ 0 * Λ.gen₂ 1 - Λ.gen₁ 1 * Λ.gen₂ 0) = 0 := by
      linarith
    rw [← Affine.planarDetForm_apply] at hfac
    have hs12 : s₁ - s₂ = 0 := by
      rcases mul_eq_zero.1 hfac with h1 | h2
      · exact (mul_eq_zero.1 h1).resolve_left hα_pos.ne'
      · exact absurd h2 hpos.ne'
    linarith

/-- **Section 7.1 sharpness (lines 1782–1787):**
With $k_0 = 0$, $L = (A_\Lambda)^{1/3} = 1/\alpha$, and any $m \ge 1$, the parabola
`parabolaSharpCurve Λ` attains the exact upper bound $2m + 1$ of Theorem 6.11 on $[L, (2m+1)L]$
and $2m + 2$ of Theorem 6.10 on $[0, (2m+1)L]$. -/
theorem parabolaSharpCurve_sharpness (Λ : PlaneLattice)
    (hpos : 0 < Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) {m : ℕ} (hm : 1 ≤ m) :
    let L : ℝ := (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ ((1 / 3 : ℝ))
    (parabolaSharpCurve Λ '' Icc L ((2 * m + 1) * L) ∩ Λ.carrier).ncard = 2 * m + 1 ∧
    (parabolaSharpCurve Λ '' Icc 0 ((2 * m + 1) * L) ∩ Λ.carrier).ncard = 2 * m + 2 := by
  set D := Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]
  set α : ℝ := D ^ (-(1 / 3 : ℝ))
  set L : ℝ := D ^ ((1 / 3 : ℝ))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hpos _
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hpos _
  have hL_eq_inv : L = 1 / α := by
    dsimp only [L, α]
    rw [one_div (D ^ _), ← Real.rpow_neg hpos.le, neg_neg]
  have hL_cube : L ^ 3 = D := by
    dsimp only [L]
    rw [← Real.rpow_natCast (D ^ ((1 / 3 : ℝ))) 3, ← Real.rpow_mul hpos.le]
    norm_num
  have harea_eq : Λ.fundamentalArea = D := by
    rw [PlaneLattice.fundamentalArea_def]; exact abs_of_pos hpos
  obtain ⟨hunit_u, hcurv_u, hlatt_u, hinj_u⟩ := parabolaSharpCurve_unit_curv_and_lattice Λ hpos
  have hlatt_nat : ∀ n : ℕ, parabolaSharpCurve Λ ((n : ℝ) * L) ∈ Λ.carrier := by
    intro n
    have h := hlatt_u n
    have harg : ((n : ℤ) : ℝ) / α = (n : ℝ) * L := by rw [hL_eq_inv]; push_cast; ring
    rwa [harg] at h
  have hL_in_I : L ∈ modelHomotheticIntervalI 0 := by
    simp [modelHomotheticIntervalI_def, hL_pos.le]
  have hhalf_in_J : (Λ.fundamentalArea / 2) ∈ modelHomotheticIntervalJ 0 := by
    rw [modelHomotheticIntervalJ_def, ite_eq_left le_rfl, mem_Ici]
    linarith [Λ.fundamentalArea_pos]
  have hinv_eq : (invModelHomotheticArea 0 ⟨Λ.fundamentalArea / 2, hhalf_in_J⟩ : ℝ) = L := by
    have hF : modelHomotheticArea 0 L = Λ.fundamentalArea / 2 := by
      rw [modelHomotheticArea_def, modelX_zero_coeff, modelY_zero_coeff]
      ring_nf
      rw [hL_cube, harea_eq]
    have heq : homeomorph_modelHomotheticArea 0 ⟨L, hL_in_I⟩ =
        ⟨Λ.fundamentalArea / 2, hhalf_in_J⟩ := by
      ext; simp [homeomorph_modelHomotheticArea_apply, hF]
    rw [← heq]
    exact congrArg Subtype.val (invModelHomotheticArea_self_apply 0 ⟨L, hL_in_I⟩)
  have hmult1 : ∀ {a b : ℝ} (hab : a < b),
      0 ∈ Icc a b → 2 * L ∈ Icc a b →
      latticeTriangleMultiplicity (parabolaSharpCurve Λ '' Icc a b) Λ = 1 := by
    intro a b hab h0_ab h2L_ab
    have hL_ab : L ∈ Icc a b := ⟨h0_ab.1.trans hL_pos.le, (by linarith : L ≤ 2 * L).trans h2L_ab.2⟩
    have hsub_ab : Icc a b ⊆ univ := subset_univ _
    have hud_ab := uniqueDiffOn_Icc hab
    have hnc_ab : ∀ q₁ ∈ parabolaSharpCurve Λ '' Icc a b, q₁ ∈ Λ →
        ∀ q₂ ∈ parabolaSharpCurve Λ '' Icc a b, q₂ ∈ Λ →
        ∀ q₃ ∈ parabolaSharpCurve Λ '' Icc a b, q₃ ∈ Λ →
        q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ → triangleArea q₁ q₂ q₃ ≠ 0 :=
      fun _ hq₁ _ _ hq₂ _ _ hq₃ _ h12 h13 h23 ↦
        triangleArea_ne_zero_on_image_of_curv_nonpos (k₀ := 0) hab
          ((parabolaSharpCurve_contDiff Λ).contDiffOn.of_le (by norm_num))
          (hunit_u.mono hsub_ab hud_ab uniqueDiffOn_univ)
          (fun s hs ↦ by
            rw [affineCurvatureOn_subset_univ hab
              ((parabolaSharpCurve_contDiff Λ).of_le (by norm_num)) hs, hcurv_u s])
          (fun s hs ↦ by
            rw [affineCurvatureOn_subset_univ hab
              ((parabolaSharpCurve_contDiff Λ).of_le (by norm_num)) hs, hcurv_u s])
          hq₁ hq₂ hq₃ h12 h13 h23
    refine le_antisymm ?_ (one_le_latticeTriangleMultiplicity _ _)
    refine latticeTriangleMultiplicity_le_of_exists hnc_ab
      ⟨0, h0_ab, rfl⟩ ⟨L, hL_ab, rfl⟩ ⟨2 * L, h2L_ab, rfl⟩
      (show parabolaSharpCurve Λ 0 ∈ Λ.carrier by simpa using hlatt_nat 0)
      (show parabolaSharpCurve Λ L ∈ Λ.carrier by simpa using hlatt_nat 1)
      (show parabolaSharpCurve Λ (2 * L) ∈ Λ.carrier by simpa using hlatt_nat 2)
      (fun h ↦ hL_pos.ne' (hinj_u h).symm)
      (fun h ↦ (by linarith : (0 : ℝ) ≠ 2 * L) (hinj_u h))
      (fun h ↦ (by linarith : L ≠ 2 * L) (hinj_u h)) ?_
    have h0 : parabolaSharpCurve Λ 0 = Λ.origin := by
      dsimp only [parabolaSharpCurve]; simp
    have h1 : parabolaSharpCurve Λ L = Λ.origin + Λ.gen₁ + Λ.gen₂ := by
      dsimp only [parabolaSharpCurve, α]
      have hm : α * L = 1 := by rw [hL_eq_inv]; exact mul_one_div_cancel hα_pos.ne'
      rw [hm]; norm_num
    have h2 : parabolaSharpCurve Λ (2 * L) = Λ.origin + (2 : ℝ) • Λ.gen₁ + (3 : ℝ) • Λ.gen₂ := by
      dsimp only [parabolaSharpCurve, α]
      have hm : α * (2 * L) = 2 := by
        rw [hL_eq_inv]; field_simp [hα_pos.ne']
      rw [hm]; norm_num
    rw [h0, h1, h2, triangleArea_def, harea_eq]
    simp only [Affine.planarDetForm_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    have hdet : ((Λ.origin 0 + Λ.gen₁ 0 + Λ.gen₂ 0) - Λ.origin 0) *
          ((Λ.origin 1 + 2 * Λ.gen₁ 1 + 3 * Λ.gen₂ 1) - Λ.origin 1) -
        ((Λ.origin 1 + Λ.gen₁ 1 + Λ.gen₂ 1) - Λ.origin 1) *
          ((Λ.origin 0 + 2 * Λ.gen₁ 0 + 3 * Λ.gen₂ 0) - Λ.origin 0) =
        Λ.gen₁ 0 * Λ.gen₂ 1 - Λ.gen₁ 1 * Λ.gen₂ 0 := by ring
    rw [hdet, ← Affine.planarDetForm_apply, abs_of_pos hpos, ← harea_eq]
    push_cast; linarith [Λ.fundamentalArea_pos]
  -- Part 1: [L, (2m + 1) * L]
  have hab1 : L < (2 * m + 1) * L := by
    have h1lt : (1 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * m + 1)
    push_cast at h1lt
    nlinarith
  have hm1 :
      latticeTriangleMultiplicity (parabolaSharpCurve Λ '' Icc L ((2 * m + 1) * L)) Λ = 1 := by
    have h3L_le : 3 * L ≤ (2 * m + 1) * L := by
      have h3le : (3 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * m + 1)
      push_cast at h3le; nlinarith
    have hsub_ab1 : Icc L ((2 * m + 1) * L) ⊆ univ := subset_univ _
    have hud_ab1 := uniqueDiffOn_Icc hab1
    have hnc_ab1 : ∀ q₁ ∈ parabolaSharpCurve Λ '' Icc L ((2 * m + 1) * L), q₁ ∈ Λ →
        ∀ q₂ ∈ parabolaSharpCurve Λ '' Icc L ((2 * m + 1) * L), q₂ ∈ Λ →
        ∀ q₃ ∈ parabolaSharpCurve Λ '' Icc L ((2 * m + 1) * L), q₃ ∈ Λ →
        q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ → triangleArea q₁ q₂ q₃ ≠ 0 :=
      fun _ hq₁ _ _ hq₂ _ _ hq₃ _ h12 h13 h23 ↦
        triangleArea_ne_zero_on_image_of_curv_nonpos (k₀ := 0) hab1
          ((parabolaSharpCurve_contDiff Λ).contDiffOn.of_le (by norm_num))
          (hunit_u.mono hsub_ab1 hud_ab1 uniqueDiffOn_univ)
          (fun s hs ↦ by
            rw [affineCurvatureOn_subset_univ hab1
              ((parabolaSharpCurve_contDiff Λ).of_le (by norm_num)) hs, hcurv_u s])
          (fun s hs ↦ by
            rw [affineCurvatureOn_subset_univ hab1
              ((parabolaSharpCurve_contDiff Λ).of_le (by norm_num)) hs, hcurv_u s])
          hq₁ hq₂ hq₃ h12 h13 h23
    refine le_antisymm ?_ (one_le_latticeTriangleMultiplicity _ _)
    refine latticeTriangleMultiplicity_le_of_exists hnc_ab1
      ⟨L, ⟨le_rfl, hab1.le⟩, rfl⟩
      ⟨2 * L, ⟨by linarith, by linarith⟩, rfl⟩
      ⟨3 * L, ⟨by linarith, h3L_le⟩, rfl⟩
      (show parabolaSharpCurve Λ L ∈ Λ.carrier by simpa using hlatt_nat 1)
      (show parabolaSharpCurve Λ (2 * L) ∈ Λ.carrier by simpa using hlatt_nat 2)
      (show parabolaSharpCurve Λ (3 * L) ∈ Λ.carrier by simpa using hlatt_nat 3)
      (fun h ↦ (by linarith : L ≠ 2 * L) (hinj_u h))
      (fun h ↦ (by linarith : L ≠ 3 * L) (hinj_u h))
      (fun h ↦ (by linarith : 2 * L ≠ 3 * L) (hinj_u h)) ?_
    have h1 : parabolaSharpCurve Λ L = Λ.origin + Λ.gen₁ + Λ.gen₂ := by
      dsimp only [parabolaSharpCurve, α]
      have hm : α * L = 1 := by rw [hL_eq_inv]; exact mul_one_div_cancel hα_pos.ne'
      rw [hm]; norm_num
    have h2 : parabolaSharpCurve Λ (2 * L) = Λ.origin + (2 : ℝ) • Λ.gen₁ + (3 : ℝ) • Λ.gen₂ := by
      dsimp only [parabolaSharpCurve, α]
      have hm : α * (2 * L) = 2 := by rw [hL_eq_inv]; field_simp [hα_pos.ne']
      rw [hm]; norm_num
    have h3 : parabolaSharpCurve Λ (3 * L) = Λ.origin + (3 : ℝ) • Λ.gen₁ + (6 : ℝ) • Λ.gen₂ := by
      dsimp only [parabolaSharpCurve, α]
      have hm : α * (3 * L) = 3 := by rw [hL_eq_inv]; field_simp [hα_pos.ne']
      rw [hm]; norm_num
    rw [h1, h2, h3, triangleArea_def, harea_eq]
    simp only [Affine.planarDetForm_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    have hdet : ((Λ.origin 0 + 2 * Λ.gen₁ 0 + 3 * Λ.gen₂ 0) -
            (Λ.origin 0 + Λ.gen₁ 0 + Λ.gen₂ 0)) *
          ((Λ.origin 1 + 3 * Λ.gen₁ 1 + 6 * Λ.gen₂ 1) -
            (Λ.origin 1 + Λ.gen₁ 1 + Λ.gen₂ 1)) -
        ((Λ.origin 1 + 2 * Λ.gen₁ 1 + 3 * Λ.gen₂ 1) -
            (Λ.origin 1 + Λ.gen₁ 1 + Λ.gen₂ 1)) *
          ((Λ.origin 0 + 3 * Λ.gen₁ 0 + 6 * Λ.gen₂ 0) -
            (Λ.origin 0 + Λ.gen₁ 0 + Λ.gen₂ 0)) =
        Λ.gen₁ 0 * Λ.gen₂ 1 - Λ.gen₁ 1 * Λ.gen₂ 0 := by ring
    rw [hdet, ← Affine.planarDetForm_apply, abs_of_pos hpos, ← harea_eq]
    push_cast; linarith [Λ.fundamentalArea_pos]
  have hsub1 : Icc L ((2 * m + 1) * L) ⊆ univ := subset_univ _
  have hud1 := uniqueDiffOn_Icc hab1
  have hw1 :
      ((latticeTriangleMultiplicity (parabolaSharpCurve Λ '' Icc L ((2 * m + 1) * L)) Λ : ℝ) *
        Λ.fundamentalArea / 2) ∈ modelHomotheticIntervalJ 0 := by
    rw [hm1]; simp [hhalf_in_J]
  have hL1 : (invModelHomotheticArea 0
      ⟨(latticeTriangleMultiplicity (parabolaSharpCurve Λ '' Icc L ((2 * m + 1) * L)) Λ : ℝ) *
        Λ.fundamentalArea / 2, hw1⟩ : ℝ) = L := by
    convert hinv_eq using 2; ext; simp [hm1]
  have hub1 := (card_lattice_inter_le_two_mul_add_one_of_open hab1
    (hunit_u.mono hsub1 hud1 uniqueDiffOn_univ)
    ((parabolaSharpCurve_contDiff Λ).contDiffOn.of_le (by norm_num))
    (hinj_u.injOn)
    (fun s hs ↦ by
      rw [affineCurvatureOn_subset_univ hab1
        ((parabolaSharpCurve_contDiff Λ).of_le (by norm_num)) hs, hcurv_u s])
    (fun s hs ↦ by
      rw [affineCurvatureOn_subset_univ hab1
        ((parabolaSharpCurve_contDiff Λ).of_le (by norm_num)) hs, hcurv_u s])
    Λ hw1 (Or.inl le_rfl) hm (by rw [hL1]; ring)).1
  have hlb1 : 2 * m + 1 ≤ (parabolaSharpCurve Λ '' Icc L ((2 * m + 1) * L) ∩ Λ.carrier).ncard := by
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ parabolaSharpCurve Λ ((j : ℝ) * L)
    have hginj : Function.Injective g := fun i j hij ↦ by
      have harg := mul_right_cancel₀ hL_pos.ne' (hinj_u hij)
      exact Nat.cast_injective harg
    have hsub_img : g '' ((Finset.Icc 1 (2 * m + 1) : Finset ℕ) : Set ℕ) ⊆
        parabolaSharpCurve Λ '' Icc L ((2 * m + 1) * L) ∩ Λ.carrier := by
      rintro _ ⟨j, hj, rfl⟩
      simp only [Finset.coe_Icc, mem_Icc] at hj
      refine ⟨⟨(j : ℝ) * L, ⟨?_, ?_⟩, rfl⟩, hlatt_nat j⟩
      · have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
        nlinarith
      · have : (j : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hj.2
        push_cast at this; nlinarith
    have hcard := Set.ncard_le_ncard hsub_img hub1.1
    rw [Set.ncard_image_of_injective _ hginj, Set.ncard_coe_finset, Nat.card_Icc] at hcard
    omega
  -- Part 2: [0, (2m + 1) * L]
  have hab2 : (0 : ℝ) < (2 * m + 1) * L := by positivity
  have h2L_le2 : 2 * L ≤ (2 * m + 1) * L := by
    have h2le : (2 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m + 1)
    push_cast at h2le; nlinarith
  have hm2 := hmult1 hab2 ⟨le_rfl, hab2.le⟩ ⟨by linarith, h2L_le2⟩
  have hsub2 : Icc 0 ((2 * m + 1) * L) ⊆ univ := subset_univ _
  have hud2 := uniqueDiffOn_Icc hab2
  have hw2 :
      ((latticeTriangleMultiplicity (parabolaSharpCurve Λ '' Icc 0 ((2 * m + 1) * L)) Λ : ℝ) *
        Λ.fundamentalArea / 2) ∈ modelHomotheticIntervalJ 0 := by
    rw [hm2]; simp [hhalf_in_J]
  have hL2 : (invModelHomotheticArea 0
      ⟨(latticeTriangleMultiplicity (parabolaSharpCurve Λ '' Icc 0 ((2 * m + 1) * L)) Λ : ℝ) *
        Λ.fundamentalArea / 2, hw2⟩ : ℝ) = L := by
    convert hinv_eq using 2; ext; simp [hm2]
  have hub2 := card_lattice_inter_le_two_mul_floor_add_two hab2.le
    (hunit_u.mono hsub2 hud2 uniqueDiffOn_univ)
    ((parabolaSharpCurve_contDiff Λ).contDiffOn.of_le (by norm_num))
    (fun s hs ↦ by
      rw [affineCurvatureOn_subset_univ hab2
        ((parabolaSharpCurve_contDiff Λ).of_le (by norm_num)) hs, hcurv_u s])
    (fun s hs ↦ by
      rw [affineCurvatureOn_subset_univ hab2
        ((parabolaSharpCurve_contDiff Λ).of_le (by norm_num)) hs, hcurv_u s])
    Λ hw2 (Or.inl le_rfl)
  have hfl2 : ⌊((2 * m + 1 : ℕ) * L - 0) / (2 * L)⌋₊ = m := by
    have hdiv : ((2 * m + 1 : ℕ) * L - 0) / (2 * L) = (m : ℝ) + 1 / 2 := by
      push_cast; field_simp [hL_pos.ne']; ring
    rw [hdiv]
    exact Nat.floor_eq_iff (by positivity) |>.2 ⟨by linarith, by linarith⟩
  have hlb2 : 2 * m + 2 ≤ (parabolaSharpCurve Λ '' Icc 0 ((2 * m + 1) * L) ∩ Λ.carrier).ncard := by
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ parabolaSharpCurve Λ ((j : ℝ) * L)
    have hginj : Function.Injective g := fun i j hij ↦ by
      have harg := mul_right_cancel₀ hL_pos.ne' (hinj_u hij)
      exact Nat.cast_injective harg
    have hsub_img : g '' ((Finset.Icc 0 (2 * m + 1) : Finset ℕ) : Set ℕ) ⊆
        parabolaSharpCurve Λ '' Icc 0 ((2 * m + 1) * L) ∩ Λ.carrier := by
      rintro _ ⟨j, hj, rfl⟩
      simp only [Finset.coe_Icc, mem_Icc] at hj
      refine ⟨⟨(j : ℝ) * L, ⟨by positivity, ?_⟩, rfl⟩, hlatt_nat j⟩
      · have : (j : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hj.2
        push_cast at this; nlinarith
    have hcard := Set.ncard_le_ncard hsub_img hub2.1
    rw [Set.ncard_image_of_injective _ hginj, Set.ncard_coe_finset, Nat.card_Icc] at hcard
    omega
  refine ⟨le_antisymm hub1.2 hlb1, le_antisymm ?_ hlb2⟩
  have h2 := hub2.2
  push_cast at hfl2
  rw [hL2, hfl2] at h2
  exact h2

end ParabolaSharpness

section EquallySpacedLatticePoints

/-- **Proposition 7.2 (`\label{prop:equal_spaced}`, lines 1865–1910):**
Let $c : \mathbb{R} \to \mathbb{R}^2$ be a $C^4$ affine unit-speed parametrization of a conic
component of constant affine curvature $k_0$, and let $\Lambda$ be a planar lattice. Suppose four
points $p_j = c((j-1)L)$ ($j = 1, 2, 3, 4$, with $L > 0$) lie in $\Lambda$ and satisfy
$\mathrm{area}(\triangle p_2 p_3 p_4) = A_\Lambda / 2$. Then:
1. There exists a unique special affine motion $\phi$ with $\phi(c(s)) = c(s + L)$ for all $s$;
2. $\phi$ preserves $\Lambda$ ($\phi(\Lambda) = \Lambda$);
3. For every $j \in \mathbb{Z}$, $c(jL) \in \Lambda$;
4. If $k_0 \le 0$ or $L \le \pi / (2 \sqrt{k_0})$, then $H_{k_0}(L) = A_\Lambda / 2$. -/
theorem prop_equal_spaced
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {k₀ L : ℝ} (hL : 0 < L)
    (hc4 : ContDiff ℝ 4 c) (hunit : IsAffineUnitSpeedOn c univ)
    (hcurv : ∀ s : ℝ, affineCurvatureOn c univ s = k₀)
    (Λ : PlaneLattice)
    (hp₀ : c 0 ∈ Λ.carrier) (hp₁ : c L ∈ Λ.carrier)
    (hp₂ : c (2 * L) ∈ Λ.carrier) (hp₃ : c (3 * L) ∈ Λ.carrier)
    (harea : triangleArea (c L) (c (2 * L)) (c (3 * L)) = Λ.fundamentalArea / 2) :
    (∃! φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      IsSpecialAffineMotion φ ∧ ∀ s : ℝ, φ (c s) = c (s + L)) ∧
    ∀ φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      IsSpecialAffineMotion φ → (∀ s : ℝ, φ (c s) = c (s + L)) →
      φ '' Λ.carrier = Λ.carrier ∧
      (∀ j : ℤ, c ((j : ℝ) * L) ∈ Λ.carrier) ∧
      ((k₀ ≤ 0 ∨ L ≤ Real.pi / (2 * Real.sqrt k₀)) →
        modelHomotheticArea k₀ L = Λ.fundamentalArea / 2) := by
  let c₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ c (s + L)
  have hc₂4 : ContDiff ℝ 4 c₂ := hc4.comp (contDiff_id.add contDiff_const)
  have hunit₂ : IsAffineUnitSpeedOn c₂ univ := by
    rw [isAffineUnitSpeedOn_iff]
    refine ⟨hc₂4.contDiffOn.of_le (by norm_num), fun s _ ↦ ?_⟩
    have hd1 : deriv c₂ s = deriv c (s + L) := by
      have h1 := congrFun (iteratedDeriv_comp_add_const 1 c L) s
      simpa [c₂, iteratedDeriv_one] using h1
    have hd2 : iteratedDeriv 2 c₂ s = iteratedDeriv 2 c (s + L) :=
      congrFun (iteratedDeriv_comp_add_const 2 c L) s
    rw [affineWronskianOn_apply, derivWithin_univ, iteratedDerivWithin_univ, hd1, hd2]
    have hu := (isAffineUnitSpeedOn_iff.1 hunit).2 (s + L) (mem_univ _)
    simpa [affineWronskianOn_apply, derivWithin_univ, iteratedDerivWithin_univ] using hu
  have hcurv₂ : ∀ s : ℝ, affineCurvatureOn c₂ univ s = k₀ := by
    intro s
    simp only [affineCurvatureOn_apply, iteratedDerivWithin_univ, c₂]
    rw [iteratedDeriv_comp_add_const, iteratedDeriv_comp_add_const]
    simpa [affineCurvatureOn_apply, iteratedDerivWithin_univ] using hcurv (s + L)
  have hex_uniq : ∃! φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      IsSpecialAffineMotion φ ∧ ∀ s : ℝ, φ (c s) = c (s + L) := by
    obtain ⟨φ, ⟨hφ, hφ_eq⟩, huniq⟩ := existsUnique_specialAffineMotion_of_affineCurvatureOn_eq
      convex_univ.ordConnected ⟨0, mem_univ 0, 1, mem_univ 1, zero_ne_one⟩
      (hc4.contDiffOn.of_le (by norm_num)) (hc₂4.contDiffOn.of_le (by norm_num))
      hunit hunit₂ (fun s _ ↦ by rw [hcurv s, hcurv₂ s])
    exact ⟨φ, ⟨hφ, fun s ↦ (hφ_eq s (mem_univ s)).symm⟩,
      fun ψ ⟨hψ, hψ_eq⟩ ↦ huniq ψ ⟨hψ, fun s _ ↦ (hψ_eq s).symm⟩⟩
  refine ⟨hex_uniq, fun φ hφ hφ_eq ↦ ?_⟩
  have hφ0 : φ (c 0) = c L := by simpa using hφ_eq 0
  have hφ1 : φ (c L) = c (2 * L) := by
    have := hφ_eq L; rwa [show L + L = 2 * L by ring] at this
  have hφ2 : φ (c (2 * L)) = c (3 * L) := by
    have := hφ_eq (2 * L); rwa [show 2 * L + L = 3 * L by ring] at this
  have harea_rot : triangleArea (φ (c 0)) (φ (c L)) (φ (c (2 * L))) = Λ.fundamentalArea / 2 := by
    rw [hφ0, hφ1, hφ2]; exact harea
  have hpres : φ '' Λ.carrier = Λ.carrier :=
    PlaneLattice.image_carrier_eq_of_isSpecialAffineMotion hφ hp₀ hp₁ hp₂
      (by rwa [hφ0]) (by rwa [hφ1]) (by rwa [hφ2]) harea_rot
  let φe := hφ.toAffineEquiv
  have hφe_img : φe '' Λ.carrier = Λ.carrier := by
    simpa [φe, IsSpecialAffineMotion.toAffineEquiv_apply] using hpres
  have hinv_pres : φe.symm '' Λ.carrier = Λ.carrier := by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hφe_img] at hy
      rcases hy with ⟨z, hz, hzy⟩
      rwa [← hzy, AffineEquiv.symm_apply_apply]
    · intro hx
      refine ⟨φe x, ?_, AffineEquiv.symm_apply_apply φe x⟩
      rw [← hφe_img]
      exact mem_image_of_mem φe hx
  refine ⟨hpres, fun j ↦ ?_, fun hlen ↦ ?_⟩
  · induction j using Int.induction_on with
    | zero => simpa using hp₀
    | succ n ih =>
      have heq : c (((n + 1 : ℤ) : ℝ) * L) = φ (c ((n : ℝ) * L)) := by
        rw [hφ_eq]; push_cast; ring_nf
      rw [heq, ← hpres]
      exact mem_image_of_mem φ ih
    | pred n ih =>
      have heq : φe (c (((-n - 1 : ℤ) : ℝ) * L)) = c (((-n : ℤ) : ℝ) * L) := by
        simp only [φe, IsSpecialAffineMotion.toAffineEquiv_apply]
        rw [hφ_eq]; push_cast; ring_nf
      have hsymm : c (((-n - 1 : ℤ) : ℝ) * L) = φe.symm (c (((-n : ℤ) : ℝ) * L)) := by
        rw [← heq, AffineEquiv.symm_apply_apply]
      rw [hsymm, ← hinv_pres]
      exact mem_image_of_mem φe.symm ih
  · -- When κ ≡ k₀ on [0, 2L], both upper and lower bounds in Theorem 5.8 equal H_{k₀}(L)
    have hsub : Icc 0 (2 * L) ⊆ univ := subset_univ _
    have hud := uniqueDiffOn_Icc (by linarith : (0 : ℝ) < 2 * L)
    have hcurv_icc : ∀ s ∈ Icc 0 (2 * L),
        affineCurvatureOn c (Icc 0 (2 * L)) s = k₀ := fun s hs ↦ by
      rw [affineCurvatureOn_subset_univ (by linarith : (0 : ℝ) < 2 * L) hc4 hs, hcurv s]
    have hlen' : k₀ ≤ (Real.pi / (2 * L)) ^ 2 := by
      rcases hlen with hle | hlt
      · exact hle.trans (sq_nonneg _)
      · by_cases hk_pos : 0 < k₀
        · have hsqrt_pos : 0 < Real.sqrt k₀ := Real.sqrt_pos.2 hk_pos
          have h1 : Real.sqrt k₀ * (2 * L) ≤ Real.pi := by
            have := (le_div_iff₀' (mul_pos two_pos hsqrt_pos)).1 hlt
            linarith
          have h2 : Real.sqrt k₀ ≤ Real.pi / (2 * L) :=
            (le_div_iff₀ (by positivity)).2 h1
          calc k₀ = Real.sqrt k₀ ^ 2 := (Real.sq_sqrt hk_pos.le).symm
            _ ≤ (Real.pi / (2 * L)) ^ 2 := pow_le_pow_left₀ hsqrt_pos.le h2 2
        · exact (not_lt.1 hk_pos).trans (sq_nonneg _)
    have hbds := triangleArea_le_modelHomotheticArea_half hL
      (hc4.contDiffOn.mono hsub) (hunit.mono hsub hud uniqueDiffOn_univ)
      (fun s hs ↦ (hcurv_icc s hs).ge) (fun s hs ↦ (hcurv_icc s hs).le) hlen'
      (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      hL (by linarith)
    have harea012 : triangleArea (c 0) (c L) (c (2 * L)) = Λ.fundamentalArea / 2 := by
      have hpres_area := triangleArea_specialAffineMotion hφ (c 0) (c L) (c (2 * L))
      rw [hφ0, hφ1, hφ2, harea] at hpres_area
      exact hpres_area.symm
    exact (hbds.2.2 ⟨hcurv_icc, rfl, rfl, rfl⟩).symm.trans harea012

end EquallySpacedLatticePoints

section HyperbolaFibonacciSharpness

/-- **Section 7.3 (line 1926):** $\alpha := 2^{-1/3} 5^{1/6}$. -/
noncomputable def hyperbolaSharpAlpha : ℝ :=
  (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (5 : ℝ) ^ ((1 / 6 : ℝ))

/-- **Section 7.3 (line 1930):** affine unit-speed parametrization of the branch of
$x^2 - xy - y^2 = 1$ through $(1, 0)$:
$$c(s) = \left(\cosh(\alpha s) - \frac{1}{\sqrt{5}}\sinh(\alpha s),
  -\frac{2}{\sqrt{5}}\sinh(\alpha s)\right).$$ -/
noncomputable def hyperbolaSharpCurve (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![Real.cosh (hyperbolaSharpAlpha * s) -
      Real.sinh (hyperbolaSharpAlpha * s) / Real.sqrt 5,
    -(2 / Real.sqrt 5) * Real.sinh (hyperbolaSharpAlpha * s)]

/-- **Section 7.3 (line 1943):** $L := \alpha^{-1} \mathrm{arcsinh}(\sqrt{5}/2) =
\alpha^{-1} \log((\sqrt{5} + 3)/2)$. -/
noncomputable def hyperbolaSharpL : ℝ :=
  Real.log ((Real.sqrt 5 + 3) / 2) / hyperbolaSharpAlpha

theorem hyperbolaSharpAlpha_pos : 0 < hyperbolaSharpAlpha :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)

theorem hyperbolaSharpL_pos : 0 < hyperbolaSharpL := by
  have hgt : 1 < (Real.sqrt 5 + 3) / 2 := by
    linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)]
  exact div_pos (Real.log_pos hgt) hyperbolaSharpAlpha_pos

theorem hyperbolaSharpAlpha_cube : hyperbolaSharpAlpha ^ 3 = Real.sqrt 5 / 2 := by
  dsimp only [hyperbolaSharpAlpha]
  rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 3 : ℝ))) 3,
    ← Real.rpow_natCast ((5 : ℝ) ^ ((1 / 6 : ℝ))) 3,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
  norm_num [div_eq_mul_inv, mul_comm]

theorem hyperbolaSharpCurve_mem_conic (s : ℝ) :
    (hyperbolaSharpCurve s 0) ^ 2 - hyperbolaSharpCurve s 0 * hyperbolaSharpCurve s 1 -
      (hyperbolaSharpCurve s 1) ^ 2 = 1 := by
  rw [hyperbolaSharpCurve]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  set u := hyperbolaSharpAlpha * s
  have hch : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  calc (Real.cosh u - Real.sinh u / Real.sqrt 5) ^ 2 -
        (Real.cosh u - Real.sinh u / Real.sqrt 5) * (-(2 / Real.sqrt 5) * Real.sinh u) -
        (-(2 / Real.sqrt 5) * Real.sinh u) ^ 2
      = Real.cosh u ^ 2 - Real.sinh u ^ 2 * (5 / Real.sqrt 5 ^ 2) := by
        field_simp [hne5]; ring
    _ = Real.cosh u ^ 2 - Real.sinh u ^ 2 := by rw [hsq5]; norm_num
    _ = 1 := hch

theorem hyperbolaSharpCurve_contDiff : ContDiff ℝ (⊤ : ℕ∞) hyperbolaSharpCurve := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
  have heq : hyperbolaSharpCurve = e ∘ fun s ↦
      ![Real.cosh (hyperbolaSharpAlpha * s) - Real.sinh (hyperbolaSharpAlpha * s) / Real.sqrt 5,
        -(2 / Real.sqrt 5) * Real.sinh (hyperbolaSharpAlpha * s)] := rfl
  rw [heq]
  refine e.contDiff.comp (contDiff_pi.2 fun i ↦ ?_)
  fin_cases i
  · exact (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).sub
      ((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _)
  · exact contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))

theorem hyperbolaSharpCurve_deriv (s : ℝ) :
    deriv hyperbolaSharpCurve s =
      WithLp.toLp 2 ![hyperbolaSharpAlpha * (Real.sinh (hyperbolaSharpAlpha * s) -
          Real.cosh (hyperbolaSharpAlpha * s) / Real.sqrt 5),
        -(2 * hyperbolaSharpAlpha / Real.sqrt 5) * Real.cosh (hyperbolaSharpAlpha * s)] := by
  let projCoord : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hcd : HasDerivAt hyperbolaSharpCurve _ s :=
    (hyperbolaSharpCurve_contDiff.differentiable (by norm_num)).differentiableAt.hasDerivAt
  ext i; fin_cases i
  · have h0 : HasDerivAt (fun t : ℝ ↦ projCoord 0 (hyperbolaSharpCurve t))
        (hyperbolaSharpAlpha * (Real.sinh (hyperbolaSharpAlpha * s) -
          Real.cosh (hyperbolaSharpAlpha * s) / Real.sqrt 5)) s := by
      refine (((Real.hasDerivAt_cosh (hyperbolaSharpAlpha * s)).comp s
        ((hasDerivAt_id' s).const_mul hyperbolaSharpAlpha)).sub
        (((Real.hasDerivAt_sinh (hyperbolaSharpAlpha * s)).comp s
          ((hasDerivAt_id' s).const_mul hyperbolaSharpAlpha)).div_const
          (Real.sqrt 5))).congr_deriv ?_
      ring
    have hp := ((projCoord 0).hasFDerivAt.comp_hasDerivAt s hcd).deriv
    dsimp only [Function.comp_def] at hp
    exact hp.symm.trans h0.deriv
  · have h1 : HasDerivAt (fun t : ℝ ↦ projCoord 1 (hyperbolaSharpCurve t))
        (-(2 * hyperbolaSharpAlpha / Real.sqrt 5) * Real.cosh (hyperbolaSharpAlpha * s)) s := by
      refine (((Real.hasDerivAt_sinh (hyperbolaSharpAlpha * s)).comp s
        ((hasDerivAt_id' s).const_mul hyperbolaSharpAlpha)).const_mul
        (-(2 / Real.sqrt 5))).congr_deriv ?_
      ring
    have hp := ((projCoord 1).hasFDerivAt.comp_hasDerivAt s hcd).deriv
    dsimp only [Function.comp_def] at hp
    exact hp.symm.trans h1.deriv

theorem hyperbolaSharpCurve_deriv2 (s : ℝ) :
    iteratedDeriv 2 hyperbolaSharpCurve s = (hyperbolaSharpAlpha ^ 2) • hyperbolaSharpCurve s := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  let projCoord : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hcd2 : DifferentiableAt ℝ (deriv hyperbolaSharpCurve) s :=
    (((contDiff_succ_iff_deriv (n := 1)).1
      (hyperbolaSharpCurve_contDiff.of_le (by norm_num))).2.2.differentiable
      (by norm_num)).differentiableAt
  ext i; fin_cases i
  · have hfun : (fun t ↦ projCoord 0 (deriv hyperbolaSharpCurve t)) =
        fun t ↦ hyperbolaSharpAlpha * (Real.sinh (hyperbolaSharpAlpha * t) -
          Real.cosh (hyperbolaSharpAlpha * t) / Real.sqrt 5) :=
      funext fun t ↦ by rw [hyperbolaSharpCurve_deriv t]; rfl
    have h0 : HasDerivAt (fun t ↦ projCoord 0 (deriv hyperbolaSharpCurve t))
        (hyperbolaSharpAlpha ^ 2 * hyperbolaSharpCurve s 0) s := by
      rw [hfun]
      refine ((((Real.hasDerivAt_sinh (hyperbolaSharpAlpha * s)).comp s
        ((hasDerivAt_id' s).const_mul hyperbolaSharpAlpha)).sub
        (((Real.hasDerivAt_cosh (hyperbolaSharpAlpha * s)).comp s
          ((hasDerivAt_id' s).const_mul hyperbolaSharpAlpha)).div_const (Real.sqrt 5))).const_mul
        hyperbolaSharpAlpha).congr_deriv ?_
      rw [hyperbolaSharpCurve]; simp only [Matrix.cons_val_zero]; ring
    have hp := ((projCoord 0).hasFDerivAt.comp_hasDerivAt s hcd2.hasDerivAt).deriv
    dsimp only [Function.comp_def] at hp
    exact hp.symm.trans h0.deriv
  · have hfun : (fun t ↦ projCoord 1 (deriv hyperbolaSharpCurve t)) =
        fun t ↦ -(2 * hyperbolaSharpAlpha / Real.sqrt 5) * Real.cosh (hyperbolaSharpAlpha * t) :=
      funext fun t ↦ by rw [hyperbolaSharpCurve_deriv t]; rfl
    have h1 : HasDerivAt (fun t ↦ projCoord 1 (deriv hyperbolaSharpCurve t))
        (hyperbolaSharpAlpha ^ 2 * hyperbolaSharpCurve s 1) s := by
      rw [hfun]
      refine (((Real.hasDerivAt_cosh (hyperbolaSharpAlpha * s)).comp s
        ((hasDerivAt_id' s).const_mul hyperbolaSharpAlpha)).const_mul
        (-(2 * hyperbolaSharpAlpha / Real.sqrt 5))).congr_deriv ?_
      rw [hyperbolaSharpCurve]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    have hp := ((projCoord 1).hasFDerivAt.comp_hasDerivAt s hcd2.hasDerivAt).deriv
    dsimp only [Function.comp_def] at hp
    exact hp.symm.trans h1.deriv

theorem hyperbolaSharpCurve_deriv3 (s : ℝ) :
    iteratedDeriv 3 hyperbolaSharpCurve s =
      (hyperbolaSharpAlpha ^ 2) • deriv hyperbolaSharpCurve s := by
  rw [iteratedDeriv_succ]
  have hfun : iteratedDeriv 2 hyperbolaSharpCurve =
      fun t ↦ (hyperbolaSharpAlpha ^ 2) • hyperbolaSharpCurve t :=
    funext fun t ↦ hyperbolaSharpCurve_deriv2 t
  rw [hfun]
  exact deriv_const_smul (hyperbolaSharpAlpha ^ 2)
    ((hyperbolaSharpCurve_contDiff.differentiable (by norm_num)).differentiableAt)

/-- **Section 7.3 (lines 1932–1967):**
`hyperbolaSharpCurve` is affine unit speed with constant affine curvature $-\alpha^2$, and its
points at $0, L, 2L, 3L$ are the integral Fibonacci points $(1,0), (1,-1), (2,-3), (5,-8)$ with
$\mathrm{area}(\triangle p_2 p_3 p_4) = 1/2 = A_{\mathbb{Z}^2} / 2$. -/
theorem hyperbolaSharpCurve_unit_curv_and_fibonacci :
    IsAffineUnitSpeedOn hyperbolaSharpCurve univ ∧
    (∀ s : ℝ, affineCurvatureOn hyperbolaSharpCurve univ s = -(hyperbolaSharpAlpha ^ 2)) ∧
    hyperbolaSharpCurve 0 = WithLp.toLp 2 ![1, 0] ∧
    hyperbolaSharpCurve hyperbolaSharpL = WithLp.toLp 2 ![1, -1] ∧
    hyperbolaSharpCurve (2 * hyperbolaSharpL) = WithLp.toLp 2 ![2, -3] ∧
    hyperbolaSharpCurve (3 * hyperbolaSharpL) = WithLp.toLp 2 ![5, -8] ∧
    triangleArea (hyperbolaSharpCurve hyperbolaSharpL)
      (hyperbolaSharpCurve (2 * hyperbolaSharpL))
      (hyperbolaSharpCurve (3 * hyperbolaSharpL)) = 1 / 2 := by
  have hne5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hα_ne : hyperbolaSharpAlpha ≠ 0 := hyperbolaSharpAlpha_pos.ne'
  have hwronsk : ∀ s : ℝ, affineWronskianOn hyperbolaSharpCurve univ s = 1 := by
    intro s
    rw [affineWronskianOn_apply, derivWithin_univ, iteratedDerivWithin_univ,
      hyperbolaSharpCurve_deriv s, hyperbolaSharpCurve_deriv2 s, hyperbolaSharpCurve]
    simp only [Affine.planarDetForm_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set u := hyperbolaSharpAlpha * s
    have hch : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    calc (hyperbolaSharpAlpha * (Real.sinh u - Real.cosh u / Real.sqrt 5)) *
            (hyperbolaSharpAlpha ^ 2 * (-(2 / Real.sqrt 5) * Real.sinh u)) -
          (-(2 * hyperbolaSharpAlpha / Real.sqrt 5) * Real.cosh u) *
            (hyperbolaSharpAlpha ^ 2 * (Real.cosh u - Real.sinh u / Real.sqrt 5))
        = (2 * hyperbolaSharpAlpha ^ 3 / Real.sqrt 5) *
            (Real.cosh u ^ 2 - Real.sinh u ^ 2) := by field_simp [hne5]; ring
      _ = (2 * (Real.sqrt 5 / 2) / Real.sqrt 5) * 1 := by rw [hyperbolaSharpAlpha_cube, hch]
      _ = 1 := by field_simp [hne5]
  have hpos_arg : 0 < (Real.sqrt 5 + 3) / 2 := by positivity
  have hsinhL : Real.sinh (hyperbolaSharpAlpha * hyperbolaSharpL) = Real.sqrt 5 / 2 := by
    dsimp only [hyperbolaSharpL]
    rw [mul_div_cancel₀ _ hα_ne, Real.sinh_eq, Real.exp_neg, Real.exp_log hpos_arg]
    field_simp [hne5]; nlinarith [hsq5]
  have hcoshL : Real.cosh (hyperbolaSharpAlpha * hyperbolaSharpL) = 3 / 2 := by
    dsimp only [hyperbolaSharpL]
    rw [mul_div_cancel₀ _ hα_ne, Real.cosh_eq, Real.exp_neg, Real.exp_log hpos_arg]
    field_simp [hne5]; nlinarith [hsq5]
  have hp0 : hyperbolaSharpCurve 0 = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [hyperbolaSharpCurve]
  have hp1 : hyperbolaSharpCurve hyperbolaSharpL = WithLp.toLp 2 ![1, -1] := by
    ext i; fin_cases i
    · simp only [hyperbolaSharpCurve, hcoshL, hsinhL, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero]
      field_simp [hne5]; norm_num
    · simp only [hyperbolaSharpCurve, hcoshL, hsinhL, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hne5]
  have hsinh2L : Real.sinh (hyperbolaSharpAlpha * (2 * hyperbolaSharpL)) = 3 * Real.sqrt 5 / 2 := by
    rw [show hyperbolaSharpAlpha * (2 * hyperbolaSharpL) =
      2 * (hyperbolaSharpAlpha * hyperbolaSharpL) by ring, Real.sinh_two_mul, hsinhL, hcoshL]
    ring
  have hcosh2L : Real.cosh (hyperbolaSharpAlpha * (2 * hyperbolaSharpL)) = 7 / 2 := by
    rw [show hyperbolaSharpAlpha * (2 * hyperbolaSharpL) =
      2 * (hyperbolaSharpAlpha * hyperbolaSharpL) by ring, Real.cosh_two_mul, hcoshL, hsinhL]
    nlinarith [hsq5]
  have hp2 : hyperbolaSharpCurve (2 * hyperbolaSharpL) = WithLp.toLp 2 ![2, -3] := by
    ext i; fin_cases i
    · simp only [hyperbolaSharpCurve, hcosh2L, hsinh2L, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero]
      field_simp [hne5]; norm_num
    · simp only [hyperbolaSharpCurve, hcosh2L, hsinh2L, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hne5]
  have h2L_assoc :
      hyperbolaSharpAlpha * (2 * hyperbolaSharpL) =
        2 * (hyperbolaSharpAlpha * hyperbolaSharpL) := by
    ring
  have hsinh3L : Real.sinh (hyperbolaSharpAlpha * (3 * hyperbolaSharpL)) = 4 * Real.sqrt 5 := by
    rw [show hyperbolaSharpAlpha * (3 * hyperbolaSharpL) =
      2 * (hyperbolaSharpAlpha * hyperbolaSharpL) + (hyperbolaSharpAlpha * hyperbolaSharpL) by ring,
      Real.sinh_add, ← h2L_assoc, hsinh2L, hcosh2L, hsinhL, hcoshL]
    ring
  have hcosh3L : Real.cosh (hyperbolaSharpAlpha * (3 * hyperbolaSharpL)) = 9 := by
    rw [show hyperbolaSharpAlpha * (3 * hyperbolaSharpL) =
      2 * (hyperbolaSharpAlpha * hyperbolaSharpL) + (hyperbolaSharpAlpha * hyperbolaSharpL) by ring,
      Real.cosh_add, ← h2L_assoc, hsinh2L, hcosh2L, hsinhL, hcoshL]
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hp3 : hyperbolaSharpCurve (3 * hyperbolaSharpL) = WithLp.toLp 2 ![5, -8] := by
    ext i; fin_cases i
    · simp only [hyperbolaSharpCurve, hcosh3L, hsinh3L, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero]
      norm_num
    · simp only [hyperbolaSharpCurve, hcosh3L, hsinh3L, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hne5]; norm_num
  refine ⟨?_, ?_, hp0, hp1, hp2, hp3, ?_⟩
  · rw [isAffineUnitSpeedOn_iff]
    exact ⟨hyperbolaSharpCurve_contDiff.contDiffOn.of_le (by norm_num),
      fun s _ ↦ hwronsk s⟩
  · intro s
    have hwronsk_s := hwronsk s
    rw [affineWronskianOn_apply, derivWithin_univ, iteratedDerivWithin_univ,
      Affine.planarDetForm_apply] at hwronsk_s
    rw [affineCurvatureOn_apply, iteratedDerivWithin_univ, iteratedDerivWithin_univ,
      hyperbolaSharpCurve_deriv3 s]
    simp only [Affine.planarDetForm_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -hyperbolaSharpAlpha ^ 2 * hwronsk_s
  · rw [hp1, hp2, hp3, triangleArea_def]
    simp only [Affine.planarDetForm_apply, PiLp.sub_apply]
    norm_num

/-- **Example 7.4 (`\label{ex:ZxZ}`, lines 1974–1979):**
For $\Lambda = \mathbb{Z}^2$, $k_0 = -\alpha^2 < 0$, and $m \ge 1$, the hyperbola arcs
`hyperbolaSharpCurve '' Icc 0 ((2 * m + 1) * L)` and
`hyperbolaSharpCurve '' Icc L ((2 * m + 1) * L)` attain the exact bounds $2m + 2$ and $2m + 1$
of Theorems 6.10 and 6.11. -/
theorem example_ZxZ_sharpness {m : ℕ} (hm : 1 ≤ m) :
    (hyperbolaSharpCurve '' Icc 0 ((2 * m + 1) * hyperbolaSharpL) ∩
      PlaneLattice.std.carrier).ncard = 2 * m + 2 ∧
    (hyperbolaSharpCurve '' Icc hyperbolaSharpL ((2 * m + 1) * hyperbolaSharpL) ∩
      PlaneLattice.std.carrier).ncard = 2 * m + 1 := by
  obtain ⟨hunit, hcurv, hp0, hp1, hp2, hp3, harea⟩ := hyperbolaSharpCurve_unit_curv_and_fibonacci
  have hL_pos : 0 < hyperbolaSharpL := hyperbolaSharpL_pos
  have hp0_mem : hyperbolaSharpCurve 0 ∈ PlaneLattice.std.carrier := by
    rw [hp0]; change _ ∈ PlaneLattice.std; rw [PlaneLattice.mem_std_iff]
    exact ⟨1, 0, by simp, by simp⟩
  have hp1_mem : hyperbolaSharpCurve hyperbolaSharpL ∈ PlaneLattice.std.carrier := by
    rw [hp1]; change _ ∈ PlaneLattice.std; rw [PlaneLattice.mem_std_iff]
    exact ⟨1, -1, by simp, by simp⟩
  have hp2_mem : hyperbolaSharpCurve (2 * hyperbolaSharpL) ∈ PlaneLattice.std.carrier := by
    rw [hp2]; change _ ∈ PlaneLattice.std; rw [PlaneLattice.mem_std_iff]
    exact ⟨2, -3, by simp, by simp⟩
  have hp3_mem : hyperbolaSharpCurve (3 * hyperbolaSharpL) ∈ PlaneLattice.std.carrier := by
    rw [hp3]; change _ ∈ PlaneLattice.std; rw [PlaneLattice.mem_std_iff]
    exact ⟨5, -8, by simp, by simp⟩
  obtain ⟨⟨φ, ⟨hφ, hφ_eq⟩, _⟩, hprop⟩ := prop_equal_spaced hL_pos
    (hyperbolaSharpCurve_contDiff.of_le (by norm_num)) hunit hcurv PlaneLattice.std
    hp0_mem hp1_mem hp2_mem hp3_mem (by simpa [PlaneLattice.std_fundamentalArea] using harea)
  obtain ⟨_, hlatt_all, harea_model⟩ := hprop φ hφ hφ_eq
  set k₀ := -(hyperbolaSharpAlpha ^ 2)
  have hk₀_neg : k₀ < 0 := neg_lt_zero.2 (pow_pos hyperbolaSharpAlpha_pos 2)
  have hF_eq : modelHomotheticArea k₀ hyperbolaSharpL = 1 / 2 := by
    simpa [PlaneLattice.std_fundamentalArea] using harea_model (Or.inl hk₀_neg.le)
  have hL_in_I : hyperbolaSharpL ∈ modelHomotheticIntervalI k₀ := by
    rw [modelHomotheticIntervalI_def, ite_eq_left hk₀_neg.le, mem_Ici]; exact hL_pos.le
  have hhalf_in_J : ((1 : ℝ) / 2) ∈ modelHomotheticIntervalJ k₀ := by
    rw [modelHomotheticIntervalJ_def, ite_eq_left hk₀_neg.le, mem_Ici]; norm_num
  have hinv_eq : (invModelHomotheticArea k₀ ⟨(1 : ℝ) / 2, hhalf_in_J⟩ : ℝ) = hyperbolaSharpL := by
    have heq : homeomorph_modelHomotheticArea k₀ ⟨hyperbolaSharpL, hL_in_I⟩ =
        ⟨(1 : ℝ) / 2, hhalf_in_J⟩ := by
      ext; simp [homeomorph_modelHomotheticArea_apply, hF_eq]
    rw [← heq]
    exact congrArg Subtype.val (invModelHomotheticArea_self_apply k₀ ⟨hyperbolaSharpL, hL_in_I⟩)
  have hinj : Function.Injective hyperbolaSharpCurve := by
    intro s₁ s₂ heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    rw [hyperbolaSharpCurve, hyperbolaSharpCurve] at h1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    have hne5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hsh : Real.sinh (hyperbolaSharpAlpha * s₁) = Real.sinh (hyperbolaSharpAlpha * s₂) := by
      have hne_c : -(2 / Real.sqrt 5) ≠ 0 := neg_ne_zero.2 (div_ne_zero two_ne_zero hne5)
      exact mul_left_cancel₀ hne_c h1
    exact mul_left_cancel₀ hyperbolaSharpAlpha_pos.ne' (Real.sinh_strictMono.injective hsh)
  have hmult1 : ∀ {a b : ℝ} (hab : a < b),
      hyperbolaSharpCurve 0 ∈ hyperbolaSharpCurve '' Icc a b →
      hyperbolaSharpCurve hyperbolaSharpL ∈ hyperbolaSharpCurve '' Icc a b →
      hyperbolaSharpCurve (2 * hyperbolaSharpL) ∈ hyperbolaSharpCurve '' Icc a b →
      latticeTriangleMultiplicity (hyperbolaSharpCurve '' Icc a b) PlaneLattice.std = 1 := by
    intro a b hab h0 h1 h2
    have hsub_ab : Icc a b ⊆ univ := subset_univ _
    have hud_ab := uniqueDiffOn_Icc hab
    have hnc_ab : ∀ q₁ ∈ hyperbolaSharpCurve '' Icc a b, q₁ ∈ PlaneLattice.std →
        ∀ q₂ ∈ hyperbolaSharpCurve '' Icc a b, q₂ ∈ PlaneLattice.std →
        ∀ q₃ ∈ hyperbolaSharpCurve '' Icc a b, q₃ ∈ PlaneLattice.std →
        q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ → triangleArea q₁ q₂ q₃ ≠ 0 :=
      fun _ hq₁ _ _ hq₂ _ _ hq₃ _ h12 h13 h23 ↦
        triangleArea_ne_zero_on_image_of_curv_nonpos (k₀ := -(hyperbolaSharpAlpha ^ 2)) hab
          (hyperbolaSharpCurve_contDiff.contDiffOn.of_le (by norm_num))
          (hunit.mono hsub_ab hud_ab uniqueDiffOn_univ)
          (fun s hs ↦ by
            rw [affineCurvatureOn_subset_univ hab
              (hyperbolaSharpCurve_contDiff.of_le (by norm_num)) hs, hcurv s])
          (fun s hs ↦ by
            rw [affineCurvatureOn_subset_univ hab
              (hyperbolaSharpCurve_contDiff.of_le (by norm_num)) hs, hcurv s]
            exact hk₀_neg.le)
          hq₁ hq₂ hq₃ h12 h13 h23
    refine le_antisymm ?_ (one_le_latticeTriangleMultiplicity _ _)
    refine latticeTriangleMultiplicity_le_of_exists hnc_ab h0 h1 h2
      hp0_mem hp1_mem hp2_mem
      (fun h ↦ hL_pos.ne' (hinj h).symm)
      (fun h ↦ (by linarith : (0 : ℝ) ≠ 2 * hyperbolaSharpL) (hinj h))
      (fun h ↦ (by linarith : hyperbolaSharpL ≠ 2 * hyperbolaSharpL) (hinj h)) ?_
    rw [hp0, hp1, hp2, triangleArea_def, PlaneLattice.std_fundamentalArea]
    simp only [Affine.planarDetForm_apply, PiLp.sub_apply]
    push_cast; norm_num
  -- [0, (2m+1)L]
  have hab0 : (0 : ℝ) < (2 * m + 1) * hyperbolaSharpL := by positivity
  have h0_in0 : hyperbolaSharpCurve 0 ∈
      hyperbolaSharpCurve '' Icc 0 ((2 * m + 1) * hyperbolaSharpL) :=
    ⟨0, ⟨le_rfl, hab0.le⟩, rfl⟩
  have h1_in0 : hyperbolaSharpCurve hyperbolaSharpL ∈
      hyperbolaSharpCurve '' Icc 0 ((2 * m + 1) * hyperbolaSharpL) :=
    ⟨hyperbolaSharpL, ⟨hL_pos.le, by
      have hle : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)
      push_cast at hle; nlinarith⟩, rfl⟩
  have h2_in0 : hyperbolaSharpCurve (2 * hyperbolaSharpL) ∈
      hyperbolaSharpCurve '' Icc 0 ((2 * m + 1) * hyperbolaSharpL) :=
    ⟨2 * hyperbolaSharpL, ⟨by positivity, by
      have hle : (2 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m + 1)
      push_cast at hle; nlinarith⟩, rfl⟩
  have hm0 := hmult1 hab0 h0_in0 h1_in0 h2_in0
  have hsub0 : Icc 0 ((2 * m + 1) * hyperbolaSharpL) ⊆ univ := subset_univ _
  have hud0 := uniqueDiffOn_Icc hab0
  have hw0 : ((latticeTriangleMultiplicity
      (hyperbolaSharpCurve '' Icc 0 ((2 * m + 1) * hyperbolaSharpL)) PlaneLattice.std : ℝ) *
      PlaneLattice.std.fundamentalArea / 2) ∈ modelHomotheticIntervalJ k₀ := by
    rw [hm0]
    simpa only [Nat.cast_one, one_mul, PlaneLattice.std_fundamentalArea] using hhalf_in_J
  have hL0 : (invModelHomotheticArea k₀
      ⟨(latticeTriangleMultiplicity
        (hyperbolaSharpCurve '' Icc 0 ((2 * m + 1) * hyperbolaSharpL)) PlaneLattice.std : ℝ) *
        PlaneLattice.std.fundamentalArea / 2, hw0⟩ : ℝ) = hyperbolaSharpL := by
    convert hinv_eq using 2; ext; simp [hm0, PlaneLattice.std_fundamentalArea]
  have hub0 := card_lattice_inter_le_two_mul_floor_add_two hab0.le
    (hunit.mono hsub0 hud0 uniqueDiffOn_univ)
    (hyperbolaSharpCurve_contDiff.contDiffOn.of_le (by norm_num))
    (fun s hs ↦ by
      rw [affineCurvatureOn_subset_univ hab0 (hyperbolaSharpCurve_contDiff.of_le (by norm_num)) hs,
        hcurv s])
    (fun s hs ↦ by
      rw [affineCurvatureOn_subset_univ hab0 (hyperbolaSharpCurve_contDiff.of_le (by norm_num)) hs,
        hcurv s])
    PlaneLattice.std hw0 (Or.inl hk₀_neg.le)
  have hfl0 : ⌊((2 * m + 1 : ℕ) * hyperbolaSharpL - 0) / (2 * hyperbolaSharpL)⌋₊ = m := by
    have hdiv : ((2 * m + 1 : ℕ) * hyperbolaSharpL - 0) / (2 * hyperbolaSharpL) =
        (m : ℝ) + 1 / 2 := by push_cast; field_simp [hL_pos.ne']; ring
    rw [hdiv]
    exact Nat.floor_eq_iff (by positivity) |>.2 ⟨by linarith, by linarith⟩
  have hlb0 : 2 * m + 2 ≤
      (hyperbolaSharpCurve '' Icc 0 ((2 * m + 1) * hyperbolaSharpL) ∩
        PlaneLattice.std.carrier).ncard := by
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ hyperbolaSharpCurve ((j : ℝ) * hyperbolaSharpL)
    have hginj : Function.Injective g := fun i j hij ↦
      Nat.cast_injective (mul_right_cancel₀ hL_pos.ne' (hinj hij))
    have hsub_img : g '' ((Finset.Icc 0 (2 * m + 1) : Finset ℕ) : Set ℕ) ⊆
        hyperbolaSharpCurve '' Icc 0 ((2 * m + 1) * hyperbolaSharpL) ∩
          PlaneLattice.std.carrier := by
      rintro _ ⟨j, hj, rfl⟩
      simp only [Finset.coe_Icc, mem_Icc] at hj
      refine ⟨⟨(j : ℝ) * hyperbolaSharpL, ⟨by positivity, ?_⟩, rfl⟩, ?_⟩
      · have hle : (j : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hj.2
        push_cast at hle; nlinarith
      · exact_mod_cast hlatt_all j
    have hcard := Set.ncard_le_ncard hsub_img hub0.1
    rw [Set.ncard_image_of_injective _ hginj, Set.ncard_coe_finset, Nat.card_Icc] at hcard
    omega
  -- [L, (2m+1)L]
  have hab1 : hyperbolaSharpL < (2 * m + 1) * hyperbolaSharpL := by
    have hlt : (1 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * m + 1)
    push_cast at hlt; nlinarith
  have hsub1 : Icc hyperbolaSharpL ((2 * m + 1) * hyperbolaSharpL) ⊆ univ := subset_univ _
  have hud1 := uniqueDiffOn_Icc hab1
  have h1_in1 : hyperbolaSharpCurve hyperbolaSharpL ∈
      hyperbolaSharpCurve '' Icc hyperbolaSharpL ((2 * m + 1) * hyperbolaSharpL) :=
    ⟨hyperbolaSharpL, ⟨le_rfl, hab1.le⟩, rfl⟩
  have h2_in1 : hyperbolaSharpCurve (2 * hyperbolaSharpL) ∈
      hyperbolaSharpCurve '' Icc hyperbolaSharpL ((2 * m + 1) * hyperbolaSharpL) :=
    ⟨2 * hyperbolaSharpL, ⟨by linarith, by
      have hle : (2 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m + 1)
      push_cast at hle; nlinarith⟩, rfl⟩
  have h3_in1 : hyperbolaSharpCurve (3 * hyperbolaSharpL) ∈
      hyperbolaSharpCurve '' Icc hyperbolaSharpL ((2 * m + 1) * hyperbolaSharpL) :=
    ⟨3 * hyperbolaSharpL, ⟨by linarith, by
      have hle : (3 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * m + 1)
      push_cast at hle; nlinarith⟩, rfl⟩
  have hm1 : latticeTriangleMultiplicity
      (hyperbolaSharpCurve '' Icc hyperbolaSharpL ((2 * m + 1) * hyperbolaSharpL))
      PlaneLattice.std = 1 := by
    have hnc_ab1 :
        ∀ q₁ ∈ hyperbolaSharpCurve '' Icc hyperbolaSharpL ((2 * m + 1) * hyperbolaSharpL),
        q₁ ∈ PlaneLattice.std →
        ∀ q₂ ∈ hyperbolaSharpCurve '' Icc hyperbolaSharpL ((2 * m + 1) * hyperbolaSharpL),
        q₂ ∈ PlaneLattice.std →
        ∀ q₃ ∈ hyperbolaSharpCurve '' Icc hyperbolaSharpL ((2 * m + 1) * hyperbolaSharpL),
        q₃ ∈ PlaneLattice.std →
        q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ → triangleArea q₁ q₂ q₃ ≠ 0 :=
      fun _ hq₁ _ _ hq₂ _ _ hq₃ _ h12 h13 h23 ↦
        triangleArea_ne_zero_on_image_of_curv_nonpos (k₀ := -(hyperbolaSharpAlpha ^ 2)) hab1
          (hyperbolaSharpCurve_contDiff.contDiffOn.of_le (by norm_num))
          (hunit.mono hsub1 hud1 uniqueDiffOn_univ)
          (fun s hs ↦ by
            rw [affineCurvatureOn_subset_univ hab1
              (hyperbolaSharpCurve_contDiff.of_le (by norm_num)) hs, hcurv s])
          (fun s hs ↦ by
            rw [affineCurvatureOn_subset_univ hab1
              (hyperbolaSharpCurve_contDiff.of_le (by norm_num)) hs, hcurv s]
            exact hk₀_neg.le)
          hq₁ hq₂ hq₃ h12 h13 h23
    refine le_antisymm ?_ (one_le_latticeTriangleMultiplicity _ _)
    refine latticeTriangleMultiplicity_le_of_exists hnc_ab1 h1_in1 h2_in1 h3_in1
      hp1_mem hp2_mem hp3_mem
      (fun h ↦ (by linarith : hyperbolaSharpL ≠ 2 * hyperbolaSharpL) (hinj h))
      (fun h ↦ (by linarith : hyperbolaSharpL ≠ 3 * hyperbolaSharpL) (hinj h))
      (fun h ↦ (by linarith : 2 * hyperbolaSharpL ≠ 3 * hyperbolaSharpL) (hinj h)) ?_
    rw [harea, PlaneLattice.std_fundamentalArea]
    push_cast; norm_num
  have hw1 : ((latticeTriangleMultiplicity
      (hyperbolaSharpCurve '' Icc hyperbolaSharpL ((2 * m + 1) * hyperbolaSharpL))
      PlaneLattice.std : ℝ) * PlaneLattice.std.fundamentalArea / 2) ∈
      modelHomotheticIntervalJ k₀ := by
    rw [hm1]
    simpa only [Nat.cast_one, one_mul, PlaneLattice.std_fundamentalArea] using hhalf_in_J
  have hL1 : (invModelHomotheticArea k₀
      ⟨(latticeTriangleMultiplicity
        (hyperbolaSharpCurve '' Icc hyperbolaSharpL ((2 * m + 1) * hyperbolaSharpL))
        PlaneLattice.std : ℝ) * PlaneLattice.std.fundamentalArea / 2, hw1⟩ : ℝ) =
      hyperbolaSharpL := by
    convert hinv_eq using 2; ext; simp [hm1, PlaneLattice.std_fundamentalArea]
  have hub1 := (card_lattice_inter_le_two_mul_add_one_of_open hab1
    (hunit.mono hsub1 hud1 uniqueDiffOn_univ)
    (hyperbolaSharpCurve_contDiff.contDiffOn.of_le (by norm_num))
    (hinj.injOn)
    (fun s hs ↦ by
      rw [affineCurvatureOn_subset_univ hab1 (hyperbolaSharpCurve_contDiff.of_le (by norm_num)) hs,
        hcurv s])
    (fun s hs ↦ by
      rw [affineCurvatureOn_subset_univ hab1 (hyperbolaSharpCurve_contDiff.of_le (by norm_num)) hs,
        hcurv s])
    PlaneLattice.std hw1 (Or.inl hk₀_neg.le) hm (by rw [hL1]; ring)).1
  have hlb1 : 2 * m + 1 ≤
      (hyperbolaSharpCurve '' Icc hyperbolaSharpL ((2 * m + 1) * hyperbolaSharpL) ∩
        PlaneLattice.std.carrier).ncard := by
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ hyperbolaSharpCurve ((j : ℝ) * hyperbolaSharpL)
    have hginj : Function.Injective g := fun i j hij ↦
      Nat.cast_injective (mul_right_cancel₀ hL_pos.ne' (hinj hij))
    have hsub_img : g '' ((Finset.Icc 1 (2 * m + 1) : Finset ℕ) : Set ℕ) ⊆
        hyperbolaSharpCurve '' Icc hyperbolaSharpL ((2 * m + 1) * hyperbolaSharpL) ∩
          PlaneLattice.std.carrier := by
      rintro _ ⟨j, hj, rfl⟩
      simp only [Finset.coe_Icc, mem_Icc] at hj
      refine ⟨⟨(j : ℝ) * hyperbolaSharpL, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
        nlinarith
      · have hle : (j : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hj.2
        push_cast at hle; nlinarith
      · exact_mod_cast hlatt_all j
    have hcard := Set.ncard_le_ncard hsub_img hub1.1
    rw [Set.ncard_image_of_injective _ hginj, Set.ncard_coe_finset, Nat.card_Icc] at hcard
    omega
  refine ⟨le_antisymm ?_ hlb0, le_antisymm hub1.2 hlb1⟩
  have h0 := hub0.2
  push_cast at hfl0
  rw [hL0, hfl0] at h0
  exact h0

/-- **Example 7.5 (lines 1984–2003):**
Transfer of the negative-curvature Fibonacci hyperbola curve to an arbitrary planar lattice
$\Lambda = \mathcal{L}(v_0, v_1, v_2)$ with $v_1 \wedge v_2 > 0$:
$$\widehat{c}(s) = v_0 + \left(\cosh(\alpha\beta s) -
  \frac{1}{\sqrt{5}}\sinh(\alpha\beta s)\right) v_1
  - \left(\frac{2}{\sqrt{5}}\sinh(\alpha\beta s)\right) v_2,$$
where $\beta = (v_1 \wedge v_2)^{-1/3}$ (repairing the printed exponent $+1/3$ at line 1990; see
`README.md#formalization-notes` #8 and `errata_example75_beta_exponent`). -/
@[expose] noncomputable def hyperbolaSharpCurveLattice (Λ : PlaneLattice)
    (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let β := (Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) ^ (-(1 / 3 : ℝ))
  Λ.origin +
    (Real.cosh (hyperbolaSharpAlpha * β * s) -
      Real.sinh (hyperbolaSharpAlpha * β * s) / Real.sqrt 5) • Λ.gen₁ -
    ((2 / Real.sqrt 5) * Real.sinh (hyperbolaSharpAlpha * β * s)) • Λ.gen₂

/-- **Example 7.5 (`affine_lattice.tex`, lines 1984–2003):**
For any planar lattice $\Lambda = \mathcal{L}(v_0, v_1, v_2)$ with $v_1 \wedge v_2 > 0$,
$\beta = (v_1 \wedge v_2)^{-1/3}$, and $\widehat{L} = L / \beta$, $\widehat{c}$ is $C^\infty$,
affine unit-speed, has constant affine curvature $-(\alpha\beta)^2 < 0$, and attains the exact
sharpness bounds $2m + 1$ on $[\widehat{L}, (2m+1)\widehat{L}]$ and $2m + 2$ on
$[0, (2m+1)\widehat{L}]$ for all $m \ge 1$. -/
theorem example_general_lattice_sharpness (Λ : PlaneLattice)
    (hpos : 0 < Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]) {m : ℕ} (hm : 1 ≤ m) :
    let D := Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]
    let β := D ^ (-(1 / 3 : ℝ))
    let LHat := hyperbolaSharpL / β
    IsAffineUnitSpeedOn (hyperbolaSharpCurveLattice Λ) univ ∧
    (∀ s : ℝ, affineCurvatureOn (hyperbolaSharpCurveLattice Λ) univ s =
      -((hyperbolaSharpAlpha * β) ^ 2)) ∧
    (hyperbolaSharpCurveLattice Λ '' Icc LHat ((2 * m + 1) * LHat) ∩ Λ.carrier).ncard =
      2 * m + 1 ∧
    (hyperbolaSharpCurveLattice Λ '' Icc 0 ((2 * m + 1) * LHat) ∩ Λ.carrier).ncard =
      2 * m + 2 := by
  set D := Affine.planarDetForm ![Λ.gen₁, Λ.gen₂]
  set β : ℝ := D ^ (-(1 / 3 : ℝ))
  set LHat : ℝ := hyperbolaSharpL / β
  set ω : ℝ := hyperbolaSharpAlpha * β
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hpos _
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  have hne5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hβ_cube : β ^ 3 * D = 1 := by
    calc β ^ 3 * D = (D ^ (-(1 / 3 : ℝ))) ^ (3 : ℝ) * (D ^ (1 : ℝ)) := by norm_num [β]
      _ = D ^ ((-(1 / 3 : ℝ)) * 3 + 1) := by
          rw [← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
      _ = 1 := by norm_num
  have hω_cube_D : ω ^ 3 * D = Real.sqrt 5 / 2 := by
    calc ω ^ 3 * D = hyperbolaSharpAlpha ^ 3 * (β ^ 3 * D) := by dsimp only [ω]; ring
      _ = Real.sqrt 5 / 2 := by rw [hyperbolaSharpAlpha_cube, hβ_cube, mul_one]
  let f₁ : ℝ → ℝ := fun s ↦ Real.cosh (ω * s) - Real.sinh (ω * s) / Real.sqrt 5
  let f₂ : ℝ → ℝ := fun s ↦ -(2 / Real.sqrt 5) * Real.sinh (ω * s)
  let g₁ : ℝ → ℝ := fun s ↦ ω * (Real.sinh (ω * s) - Real.cosh (ω * s) / Real.sqrt 5)
  let g₂ : ℝ → ℝ := fun s ↦ -(2 * ω / Real.sqrt 5) * Real.cosh (ω * s)
  have hf₁_d : ∀ s : ℝ, HasDerivAt f₁ (g₁ s) s := fun s ↦
    (((Real.hasDerivAt_cosh (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)).sub
      (((Real.hasDerivAt_sinh (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)).div_const
        (Real.sqrt 5))).congr_deriv (by dsimp only [g₁]; ring)
  have hf₂_d : ∀ s : ℝ, HasDerivAt f₂ (g₂ s) s := fun s ↦
    (((Real.hasDerivAt_sinh (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)).const_mul
      (-(2 / Real.sqrt 5))).congr_deriv (by dsimp only [g₂]; ring)
  have hg₁_d : ∀ s : ℝ, HasDerivAt g₁ (ω ^ 2 * f₁ s) s := fun s ↦
    ((((Real.hasDerivAt_sinh (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)).sub
      (((Real.hasDerivAt_cosh (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)).div_const
        (Real.sqrt 5))).const_mul ω).congr_deriv (by dsimp only [f₁]; ring)
  have hg₂_d : ∀ s : ℝ, HasDerivAt g₂ (ω ^ 2 * f₂ s) s := fun s ↦
    (((Real.hasDerivAt_cosh (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)).const_mul
      (-(2 * ω / Real.sqrt 5))).congr_deriv (by dsimp only [f₂]; ring)
  have hc_eq : hyperbolaSharpCurveLattice Λ = fun s ↦ Λ.origin + f₁ s • Λ.gen₁ + f₂ s • Λ.gen₂ := by
    funext s; simp only [hyperbolaSharpCurveLattice, f₁, f₂, ω, β, D]; module
  have hd1 : ∀ s : ℝ, deriv (hyperbolaSharpCurveLattice Λ) s =
      g₁ s • Λ.gen₁ + g₂ s • Λ.gen₂ := fun s ↦ by
    rw [hc_eq]
    exact ((((hasDerivAt_const s Λ.origin).add ((hf₁_d s).smul_const Λ.gen₁)).congr_deriv
      (zero_add _)).add ((hf₂_d s).smul_const Λ.gen₂)).deriv
  have hd2 : ∀ s : ℝ, iteratedDeriv 2 (hyperbolaSharpCurveLattice Λ) s =
      (ω ^ 2 * f₁ s) • Λ.gen₁ + (ω ^ 2 * f₂ s) • Λ.gen₂ := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
    exact (((hg₁_d s).smul_const Λ.gen₁).add ((hg₂_d s).smul_const Λ.gen₂)).deriv
  have hd3 : ∀ s : ℝ, iteratedDeriv 3 (hyperbolaSharpCurveLattice Λ) s =
      (ω ^ 2 * g₁ s) • Λ.gen₁ + (ω ^ 2 * g₂ s) • Λ.gen₂ := fun s ↦ by
    rw [iteratedDeriv_succ, funext hd2]
    exact ((((hf₁_d s).const_mul (ω ^ 2)).smul_const Λ.gen₁).add
      (((hf₂_d s).const_mul (ω ^ 2)).smul_const Λ.gen₂)).deriv
  have hwronsk : ∀ s : ℝ, affineWronskianOn (hyperbolaSharpCurveLattice Λ) univ s = 1 := fun s ↦ by
    rw [affineWronskianOn_apply, derivWithin_univ, iteratedDerivWithin_univ, hd1 s, hd2 s]
    simp only [Affine.planarDetForm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hch : Real.cosh (ω * s) ^ 2 - Real.sinh (ω * s) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hdet_alg : (g₁ s * Λ.gen₁ 0 + g₂ s * Λ.gen₂ 0) *
          (ω ^ 2 * f₁ s * Λ.gen₁ 1 + ω ^ 2 * f₂ s * Λ.gen₂ 1) -
        (g₁ s * Λ.gen₁ 1 + g₂ s * Λ.gen₂ 1) *
          (ω ^ 2 * f₁ s * Λ.gen₁ 0 + ω ^ 2 * f₂ s * Λ.gen₂ 0) =
        (2 / Real.sqrt 5) * (ω ^ 3 * D) * (Real.cosh (ω * s) ^ 2 - Real.sinh (ω * s) ^ 2) := by
      dsimp only [f₁, f₂, g₁, g₂, D]; rw [Affine.planarDetForm_apply]; ring
    rw [hdet_alg, hω_cube_D, hch]; field_simp [hne5]
  have hcd : ContDiff ℝ 4 (hyperbolaSharpCurveLattice Λ) := by
    have hf₁_cd : ContDiff ℝ 4 f₁ := (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).sub
      ((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _)
    have hf₂_cd : ContDiff ℝ 4 f₂ :=
      contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))
    rw [hc_eq]
    exact (contDiff_const.add (hf₁_cd.smul contDiff_const)).add (hf₂_cd.smul contDiff_const)
  have hunit : IsAffineUnitSpeedOn (hyperbolaSharpCurveLattice Λ) univ := by
    rw [isAffineUnitSpeedOn_iff]; exact ⟨(hcd.of_le (by norm_num)).contDiffOn, fun s _ ↦ hwronsk s⟩
  have hcurv : ∀ s : ℝ,
      affineCurvatureOn (hyperbolaSharpCurveLattice Λ) univ s = -(ω ^ 2) := fun s ↦ by
    have hw := hwronsk s
    rw [affineWronskianOn_apply, derivWithin_univ, iteratedDerivWithin_univ, hd1 s, hd2 s,
      Affine.planarDetForm_apply] at hw
    rw [affineCurvatureOn_apply, iteratedDerivWithin_univ, iteratedDerivWithin_univ, hd2 s, hd3 s]
    simp only [Affine.planarDetForm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hw ⊢
    linear_combination -(ω ^ 2) * hw
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ Λ.origin + p 0 • Λ.gen₁ + p 1 • Λ.gen₂
  have hψ_comp : ∀ s : ℝ,
      hyperbolaSharpCurveLattice Λ s = ψ (hyperbolaSharpCurve (β * s)) := fun s ↦ by
    dsimp only [hyperbolaSharpCurveLattice, ψ, hyperbolaSharpCurve, ω]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [mul_assoc]; module
  have hψ_inj : Function.Injective ψ := by
    intro p q hpq
    have hsub : (p 0 - q 0) • Λ.gen₁ + (p 1 - q 1) • Λ.gen₂ = 0 := by
      have h0 := sub_eq_zero.2 hpq; dsimp only [ψ] at h0
      calc (p 0 - q 0) • Λ.gen₁ + (p 1 - q 1) • Λ.gen₂
          = (Λ.origin + p 0 • Λ.gen₁ + p 1 • Λ.gen₂) -
              (Λ.origin + q 0 • Λ.gen₁ + q 1 • Λ.gen₂) := by module
        _ = 0 := h0
    have hd1_eq := congrArg (fun v ↦ Affine.planarDetForm ![v, Λ.gen₂]) hsub
    have hd2_eq := congrArg (fun v ↦ Affine.planarDetForm ![Λ.gen₁, v]) hsub
    simp only [Affine.planarDetForm_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at hd1_eq hd2_eq
    have hf1 : (p 0 - q 0) * D = 0 := by dsimp only [D]; rw [Affine.planarDetForm_apply]; linarith
    have hf2 : (p 1 - q 1) * D = 0 := by dsimp only [D]; rw [Affine.planarDetForm_apply]; linarith
    have hp0 : p 0 = q 0 := sub_eq_zero.1 ((mul_eq_zero.1 hf1).resolve_right hpos.ne')
    have hp1 : p 1 = q 1 := sub_eq_zero.1 ((mul_eq_zero.1 hf2).resolve_right hpos.ne')
    ext i; fin_cases i <;> assumption
  have hψ_mem : ∀ p : EuclideanSpace ℝ (Fin 2),
      ψ p ∈ Λ.carrier ↔ p ∈ PlaneLattice.std.carrier := by
    intro p; constructor
    · rintro ⟨m', n', hp⟩
      have hp_eq := hψ_inj (hp.trans (show Λ.origin + (m' : ℝ) • Λ.gen₁ + (n' : ℝ) • Λ.gen₂ =
          ψ (WithLp.toLp 2 ![(m' : ℝ), (n' : ℝ)]) by
        dsimp only [ψ]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]))
      change p ∈ PlaneLattice.std; rw [PlaneLattice.mem_std_iff]
      exact ⟨m', n', congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hp_eq,
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hp_eq⟩
    · intro hp; change p ∈ PlaneLattice.std at hp; rw [PlaneLattice.mem_std_iff] at hp
      rcases hp with ⟨m', n', hp0, hp1⟩; exact ⟨m', n', by dsimp only [ψ]; rw [hp0, hp1]⟩
  have hncard_transfer : ∀ a b : ℝ,
      (hyperbolaSharpCurveLattice Λ '' Icc a b ∩ Λ.carrier).ncard =
        (hyperbolaSharpCurve '' Icc (β * a) (β * b) ∩ PlaneLattice.std.carrier).ncard := by
    intro a b
    have hset : hyperbolaSharpCurveLattice Λ '' Icc a b ∩ Λ.carrier =
        ψ '' (hyperbolaSharpCurve '' Icc (β * a) (β * b) ∩ PlaneLattice.std.carrier) := by
      ext y; simp only [mem_inter_iff, mem_image]; constructor
      · rintro ⟨⟨s, hs, rfl⟩, hyΛ⟩; rw [hψ_comp s] at hyΛ ⊢
        exact ⟨hyperbolaSharpCurve (β * s),
          ⟨⟨β * s, ⟨mul_le_mul_of_nonneg_left hs.1 hβ_pos.le,
            mul_le_mul_of_nonneg_left hs.2 hβ_pos.le⟩, rfl⟩, (hψ_mem _).1 hyΛ⟩, rfl⟩
      · rintro ⟨p, ⟨⟨t, ht, rfl⟩, hp_std⟩, rfl⟩
        refine ⟨⟨t / β, ⟨(le_div_iff₀' hβ_pos).2 ht.1, (div_le_iff₀' hβ_pos).2 ht.2⟩, ?_⟩,
          (hψ_mem _).2 hp_std⟩
        rw [hψ_comp, mul_div_cancel₀ _ hβ_ne]
    rw [hset, Set.ncard_image_of_injective _ hψ_inj]
  obtain ⟨hex0, hex1⟩ := example_ZxZ_sharpness hm
  have hβ_LHat : β * LHat = hyperbolaSharpL := mul_div_cancel₀ _ hβ_ne
  have hβ_2m1_LHat : β * ((2 * m + 1) * LHat) = (2 * m + 1) * hyperbolaSharpL := by
    calc β * ((2 * m + 1) * LHat) = (2 * m + 1) * (β * LHat) := by ring
      _ = (2 * m + 1) * hyperbolaSharpL := by rw [hβ_LHat]
  refine ⟨hunit, hcurv, ?_, ?_⟩
  · rw [hncard_transfer, hβ_LHat, hβ_2m1_LHat]; exact hex1
  · rw [hncard_transfer, mul_zero, hβ_2m1_LHat]; exact hex0

end HyperbolaFibonacciSharpness

end
end Papers.arxiv_2302_03809
