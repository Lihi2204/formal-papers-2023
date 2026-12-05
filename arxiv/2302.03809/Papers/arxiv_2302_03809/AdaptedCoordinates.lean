
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Howard, "Shur type comparison
   theorems for affine curves with application to lattice point estimates", arXiv:2302.03809,
   https://arxiv.org/abs/2302.03809. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Papers.arxiv_2302_03809.AffinePreliminaries
public import Papers.arxiv_2302_03809.TrigConicModels
public import Papers.arxiv_2302_03809.ConicModels
public import Papers.arxiv_2302_03809.AreaComparison

/-!
# Adapted Coordinates and Graphing Regularity (Section 5.1–5.4 of `arXiv:2302.03809v1`)

This module formalizes the first half of Section 5 (`\label{sec:geo_bds}`, lines 1110–1273) of
Ralph Howard, *"Shur type comparison theorems for affine curves with application to lattice point
estimates"*, `arXiv:2302.03809v1`:

- **Definition 5.1 (`\label{def:adapted}`):** `affineAdaptedXi`, `affineAdaptedEta`, and
  `affineAdaptedCoords`, the special affine coordinate system $(\xi, \eta)$ centered at
  $p_0 = c(s_0)$ with $\partial/\partial\xi|_{p_0} = c'(s_0)$ and
  $\partial/\partial\eta|_{p_0} = c''(s_0)$, together with `IsGraphInAdaptedCoords` and
  `graphingInterval`.
- **Lemma 5.2 (`\label{lem:adapted_xy}`, repaired):** `adapted_xy_ivp`, establishing the
  initial value problems $x''' + \varkappa x' = 0$ and $y''' + \varkappa y' = 0$ for the
  adapted coordinate functions $x(s) = \xi(c(s))$ and $y(s) = \eta(c(s))$.
- **Lemma 5.3 (`\label{lem:graphing}`):** `graphing_of_derivWithin_pos`, showing that any
  connected interval $I_0$ containing $s_0$ on which $x'(s) > 0$ lies in the graphing parameter
  set with $y(s) = f(x(s))$ and $f(x(s)) = \int_{s_0}^s y'(t)\,dt$.
- **Proposition 5.4 (`\label{prop:C4}`):** `graphing_function_contDiffOn_four` and
  `graphing_function_contDiffOn_add_four`, proving that if $c$ is $C^3$ affine unit speed on an
  open interval with $x'(s) > 0$, then the graphing function $f$ is $C^4$, and if $\varkappa$ is
  $C^k$ ($k \in \mathbb{N}$), then $f$ is $C^{k+4}$ via Blaschke's formula
  $f''''(u) = 3\varkappa(g(u))\,f''(u)^{5/3} + \frac{5}{3} f'''(u)^2 / f''(u)$.
-/

namespace Papers.arxiv_2302_03809

open Set Filter MeasureTheory
open scoped Topology

public section

noncomputable section

private lemma finrank_plane : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  simp [finrank_euclideanSpace]

private lemma contDiffOn_planarDetForm {n : WithTop ℕ∞} {I : Set ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin 2)} (hu : ContDiffOn ℝ n u I) (hv : ContDiffOn ℝ n v I) :
    ContDiffOn ℝ n (fun t ↦ Affine.planarDetForm ![u t, v t]) I := by
  have hfun : (fun t ↦ Affine.planarDetForm ![u t, v t]) =
      fun t ↦ u t 0 * v t 1 - u t 1 * v t 0 := by
    ext t; simp [Affine.planarDetForm_apply]
  rw [hfun]
  have hu0 : ContDiffOn ℝ n (fun t ↦ u t 0) I :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hu
  have hu1 : ContDiffOn ℝ n (fun t ↦ u t 1) I :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hu
  have hv0 : ContDiffOn ℝ n (fun t ↦ v t 0) I :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv
  have hv1 : ContDiffOn ℝ n (fun t ↦ v t 1) I :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv
  exact (hu0.mul hv1).sub (hu1.mul hv0)

section AdaptedCoordinatesDef

/-- First affine adapted coordinate $\xi(p) := (p - c(s_0)) \wedge c''(s_0)$ centered at
$p_0 = c(s_0)$ (**Definition 5.1**, `\label{def:adapted}`, lines 1122–1128). -/
@[expose] noncomputable def affineAdaptedXi
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s₀ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Affine.planarDetForm ![p - c s₀, iteratedDerivWithin 2 c I s₀]

/-- Second affine adapted coordinate $\eta(p) := c'(s_0) \wedge (p - c(s_0))$ centered at
$p_0 = c(s_0)$ (**Definition 5.1**, `\label{def:adapted}`, lines 1122–1128). -/
@[expose] noncomputable def affineAdaptedEta
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s₀ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Affine.planarDetForm ![derivWithin c I s₀, p - c s₀]

theorem affineAdaptedXi_def (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s₀ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    affineAdaptedXi c I s₀ p =
      Affine.planarDetForm ![p - c s₀, iteratedDerivWithin 2 c I s₀] := rfl

theorem affineAdaptedEta_def (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s₀ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    affineAdaptedEta c I s₀ p =
      Affine.planarDetForm ![derivWithin c I s₀, p - c s₀] := rfl

private noncomputable def affineAdaptedXiCLM
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (Affine.alternatingTwoFormToCLM Affine.planarDetForm).flip (iteratedDerivWithin 2 c I s₀)

private noncomputable def affineAdaptedEtaCLM
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  Affine.alternatingTwoFormToCLM Affine.planarDetForm (derivWithin c I s₀)

/-- Linear part $v \mapsto (v \wedge c''(s_0), c'(s_0) \wedge v)$ of the affine adapted
coordinate chart (**Definition 5.1**, lines 1122–1128). -/
@[expose] noncomputable def affineAdaptedLinear
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![Affine.planarDetForm ![v, iteratedDerivWithin 2 c I s₀],
    Affine.planarDetForm ![derivWithin c I s₀, v]]
  map_add' u v := by
    ext i; fin_cases i <;> simp [Affine.planarDetForm_apply] <;> ring
  map_smul' r v := by
    ext i; fin_cases i <;> simp [Affine.planarDetForm_apply] <;> ring

/-- **Definition 5.1 (`\label{def:adapted}`, lines 1122–1128):** the affine adapted coordinate
system $p \mapsto (\xi(p), \eta(p))$ centered at $p_0 = c(s_0)$ with
$\partial/\partial\xi|_{p_0} = c'(s_0)$ and $\partial/\partial\eta|_{p_0} = c''(s_0)$. -/
@[expose] noncomputable def affineAdaptedCoords
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![affineAdaptedXi c I s₀ p, affineAdaptedEta c I s₀ p]
  linear := affineAdaptedLinear c I s₀
  map_vadd' p v := by
    ext i; fin_cases i <;>
      simp [affineAdaptedXi, affineAdaptedEta, affineAdaptedLinear,
        Affine.planarDetForm_apply] <;> ring

@[simp] theorem affineAdaptedCoords_apply_zero
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s₀ : ℝ) :
    affineAdaptedCoords c I s₀ (c s₀) = 0 := by
  ext i; fin_cases i <;>
    simp [affineAdaptedCoords, affineAdaptedXi, affineAdaptedEta, Affine.planarDetForm_apply]

theorem affineAdaptedCoords_apply_tangent
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} {s₀ : ℝ}
    (hunit : IsAffineUnitSpeedOn c I) (hs₀ : s₀ ∈ I) :
    affineAdaptedCoords c I s₀ (c s₀ + derivWithin c I s₀) = WithLp.toLp 2 ![1, 0] := by
  have hW : Affine.planarDetForm ![derivWithin c I s₀, iteratedDerivWithin 2 c I s₀] = 1 := by
    simpa [affineWronskianOn_apply] using hunit.affineWronskianOn_eq_one hs₀
  rw [Affine.planarDetForm_apply] at hW
  ext i
  fin_cases i
  · simp [affineAdaptedCoords, affineAdaptedXi, Affine.planarDetForm_apply]; linarith
  · simp [affineAdaptedCoords, affineAdaptedEta, Affine.planarDetForm_apply]; ring

theorem affineAdaptedCoords_apply_normal
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} {s₀ : ℝ}
    (hunit : IsAffineUnitSpeedOn c I) (hs₀ : s₀ ∈ I) :
    affineAdaptedCoords c I s₀ (c s₀ + iteratedDerivWithin 2 c I s₀) = WithLp.toLp 2 ![0, 1] := by
  have hW : Affine.planarDetForm ![derivWithin c I s₀, iteratedDerivWithin 2 c I s₀] = 1 := by
    simpa [affineWronskianOn_apply] using hunit.affineWronskianOn_eq_one hs₀
  rw [Affine.planarDetForm_apply] at hW
  ext i
  fin_cases i
  · simp [affineAdaptedCoords, affineAdaptedXi, Affine.planarDetForm_apply]; ring
  · simp [affineAdaptedCoords, affineAdaptedEta, Affine.planarDetForm_apply]; linarith

/-- When $c$ has affine unit speed at $s_0 \in I$, `affineAdaptedCoords c I s₀` is a special
affine motion ($\det = c'(s_0) \wedge c''(s_0) = 1$). -/
theorem isSpecialAffineMotion_affineAdaptedCoords
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} {s₀ : ℝ}
    (hunit : IsAffineUnitSpeedOn c I) (hs₀ : s₀ ∈ I) :
    IsSpecialAffineMotion (affineAdaptedCoords c I s₀) := by
  have hW : Affine.planarDetForm ![derivWithin c I s₀, iteratedDerivWithin 2 c I s₀] = 1 := by
    simpa [affineWronskianOn_apply] using hunit.affineWronskianOn_eq_one hs₀
  have hW' := hW
  rw [Affine.planarDetForm_apply] at hW'
  have hcomp := Affine.alternatingTwoForm_comp_linearMap finrank_plane Affine.planarDetForm
    (affineAdaptedCoords c I s₀).linear (derivWithin c I s₀) (iteratedDerivWithin 2 c I s₀)
  have hlin1 : (affineAdaptedCoords c I s₀).linear (derivWithin c I s₀) =
      WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i
    · simp [affineAdaptedCoords, affineAdaptedLinear, Affine.planarDetForm_apply]; linarith
    · simp [affineAdaptedCoords, affineAdaptedLinear, Affine.planarDetForm_apply]; ring
  have hlin2 : (affineAdaptedCoords c I s₀).linear (iteratedDerivWithin 2 c I s₀) =
      WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i
    · simp [affineAdaptedCoords, affineAdaptedLinear, Affine.planarDetForm_apply]; ring
    · simp [affineAdaptedCoords, affineAdaptedLinear, Affine.planarDetForm_apply]; linarith
  rw [hlin1, hlin2, hW, mul_one] at hcomp
  have hdet_std : Affine.planarDetForm ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]] = 1 := by
    simp [Affine.planarDetForm_apply]
  rw [isSpecialAffineMotion_iff]
  linarith

/-- Cramer frame expansion in adapted coordinates:
$p = c(s_0) + \xi(p)\,c'(s_0) + \eta(p)\,c''(s_0)$ for every $p \in \mathbb{R}^2$. -/
theorem cramer_adapted_decomp
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} {s₀ : ℝ}
    (hunit : IsAffineUnitSpeedOn c I) (hs₀ : s₀ ∈ I) (p : EuclideanSpace ℝ (Fin 2)) :
    p = c s₀ + affineAdaptedXi c I s₀ p • derivWithin c I s₀ +
      affineAdaptedEta c I s₀ p • iteratedDerivWithin 2 c I s₀ := by
  have hW : Affine.planarDetForm ![derivWithin c I s₀, iteratedDerivWithin 2 c I s₀] = 1 := by
    simpa [affineWronskianOn_apply] using hunit.affineWronskianOn_eq_one hs₀
  have hcramer := Affine.cramer_frame_expansion finrank_plane hW (p - c s₀)
  change p = c s₀ +
    Affine.planarDetForm ![p - c s₀, iteratedDerivWithin 2 c I s₀] • derivWithin c I s₀ +
    Affine.planarDetForm ![derivWithin c I s₀, p - c s₀] • iteratedDerivWithin 2 c I s₀
  rw [add_assoc, ← hcramer, add_sub_cancel]

/-- A subinterval $J \subseteq I$ is a graphing parameter set in the adapted coordinates at $s_0$
(**Definition 5.1**, lines 1129–1133) if $s \mapsto \xi(c(s))$ is injective on $J$. -/
@[expose] def IsGraphInAdaptedCoords
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s₀ : ℝ) (J : Set ℝ) : Prop :=
  InjOn (fun s ↦ affineAdaptedXi c I s₀ (c s)) J

/-- The graphing interval $I_{\mathcal{C}, p_0}^{**} := \{\xi(c(s)) : s \in J\}$ on the
$\xi$-axis (**Definition 5.1**, lines 1133–1135). -/
@[expose] def graphingInterval
    (c : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) (s₀ : ℝ) (J : Set ℝ) : Set ℝ :=
  (fun s ↦ affineAdaptedXi c I s₀ (c s)) '' J

end AdaptedCoordinatesDef

section AdaptedODEAndGraphing

private lemma iteratedDerivWithin_clm_comp_sub_const
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) {c : ℝ → EuclideanSpace ℝ (Fin 2)}
    {I : Set ℝ} (hud : UniqueDiffOn ℝ I) (hc3 : ContDiffOn ℝ 3 c I)
    (p₀ : EuclideanSpace ℝ (Fin 2)) :
    (∀ s ∈ I, iteratedDerivWithin 1 (fun t ↦ L (c t - p₀)) I s =
      L (iteratedDerivWithin 1 c I s)) ∧
    (∀ s ∈ I, iteratedDerivWithin 2 (fun t ↦ L (c t - p₀)) I s =
      L (iteratedDerivWithin 2 c I s)) ∧
    (∀ s ∈ I, iteratedDerivWithin 3 (fun t ↦ L (c t - p₀)) I s =
      L (iteratedDerivWithin 3 c I s)) := by
  have hd1_fun : ∀ s ∈ I, derivWithin (fun t ↦ L (c t - p₀)) I s = L (derivWithin c I s) := by
    intro s hs
    have hc1 := (((hc3.of_le (by norm_num)).differentiableOn
      one_ne_zero s hs)).hasDerivWithinAt
    have hsub := hc1.sub_const p₀
    exact (L.hasFDerivAt.comp_hasDerivWithinAt s hsub).derivWithin (hud s hs)
  have h1 : ∀ s ∈ I, iteratedDerivWithin 1 (fun t ↦ L (c t - p₀)) I s =
      L (iteratedDerivWithin 1 c I s) := fun s hs ↦ by
    rw [iteratedDerivWithin_one, iteratedDerivWithin_one]; exact hd1_fun s hs
  have hd2_fun : ∀ s ∈ I,
      iteratedDerivWithin 2 (fun t ↦ L (c t - p₀)) I s = L (iteratedDerivWithin 2 c I s) := by
    intro s hs
    have hc3_cast : ContDiffOn ℝ ((2 : ℕ) + 1) c I := by exact_mod_cast hc3
    have hc1_cd : ContDiffOn ℝ 2 (derivWithin c I) I :=
      ((contDiffOn_succ_iff_derivWithin hud).1 hc3_cast).2.2
    have hc2 := (((hc1_cd.of_le (by norm_num)).differentiableOn
      one_ne_zero s hs)).hasDerivWithinAt
    have hcomp := (L.hasFDerivAt.comp_hasDerivWithinAt s hc2).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall hd1_fun) (hd1_fun s hs)
    rw [iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one,
      iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one]
    exact hcomp.derivWithin (hud s hs)
  have hd3_fun : ∀ s ∈ I,
      iteratedDerivWithin 3 (fun t ↦ L (c t - p₀)) I s = L (iteratedDerivWithin 3 c I s) := by
    intro s hs
    have hc3_cast : ContDiffOn ℝ ((2 : ℕ) + 1) c I := by exact_mod_cast hc3
    have hc1_cd : ContDiffOn ℝ 2 (derivWithin c I) I :=
      ((contDiffOn_succ_iff_derivWithin hud).1 hc3_cast).2.2
    have hc2_cd : ContDiffOn ℝ 1 (iteratedDerivWithin 2 c I) I := by
      have heq : iteratedDerivWithin 2 c I = derivWithin (derivWithin c I) I := by
        ext t; rw [iteratedDerivWithin_succ (n := 1), iteratedDerivWithin_one]
      rw [heq]
      have hc1_cast : ContDiffOn ℝ ((1 : ℕ) + 1) (derivWithin c I) I := by
        exact_mod_cast hc1_cd
      exact ((contDiffOn_succ_iff_derivWithin hud).1 hc1_cast).2.2
    have hc3_at := (hc2_cd.differentiableOn one_ne_zero s hs).hasDerivWithinAt
    have hcomp := (L.hasFDerivAt.comp_hasDerivWithinAt s hc3_at).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall hd2_fun) (hd2_fun s hs)
    rw [iteratedDerivWithin_succ (n := 2), iteratedDerivWithin_succ (n := 2)]
    exact hcomp.derivWithin (hud s hs)
  exact ⟨h1, hd2_fun, hd3_fun⟩

/-- **Lemma 5.2 (`\label{lem:adapted_xy}`, lines 1171–1186, repaired):**
Let $x(s) := \xi(c(s))$ and $y(s) := \eta(c(s))$ be the adapted coordinates of a $C^3$ affine
unit-speed curve $c$ centered at $s_0 \in I$. Then $x, y \in C^3(I)$ satisfy
$$x''' + \varkappa x' = 0,\quad x(s_0) = 0,\quad x'(s_0) = 1,\quad x''(s_0) = 0,$$
$$y''' + \varkappa y' = 0,\quad y(s_0) = 0,\quad y'(s_0) = 0,\quad y''(s_0) = 1.$$ -/
theorem adapted_xy_ivp
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial)
    (hc3 : ContDiffOn ℝ 3 c I) (hunit : IsAffineUnitSpeedOn c I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    let x : ℝ → ℝ := fun s ↦ affineAdaptedXi c I s₀ (c s)
    let y : ℝ → ℝ := fun s ↦ affineAdaptedEta c I s₀ (c s)
    ContDiffOn ℝ 3 x I ∧ ContDiffOn ℝ 3 y I ∧
    (∀ s ∈ I, iteratedDerivWithin 3 x I s +
      affineCurvatureOn c I s * iteratedDerivWithin 1 x I s = 0) ∧
    (x s₀ = 0 ∧ derivWithin x I s₀ = 1 ∧ iteratedDerivWithin 2 x I s₀ = 0) ∧
    (∀ s ∈ I, iteratedDerivWithin 3 y I s +
      affineCurvatureOn c I s * iteratedDerivWithin 1 y I s = 0) ∧
    (y s₀ = 0 ∧ derivWithin y I s₀ = 0 ∧ iteratedDerivWithin 2 y I s₀ = 1) := by
  have hud := ordConnected_uniqueDiffOn hI hne
  have hW : Affine.planarDetForm ![derivWithin c I s₀, iteratedDerivWithin 2 c I s₀] = 1 := by
    simpa [affineWronskianOn_apply] using hunit.affineWronskianOn_eq_one hs₀
  let Lξ := affineAdaptedXiCLM c I s₀
  let Lη := affineAdaptedEtaCLM c I s₀
  have hx_eq : (fun s ↦ affineAdaptedXi c I s₀ (c s)) = fun s ↦ Lξ (c s - c s₀) := by
    ext s
    simp [Lξ, affineAdaptedXi, affineAdaptedXiCLM, Affine.alternatingTwoFormToCLM_apply]
    ring
  have hy_eq : (fun s ↦ affineAdaptedEta c I s₀ (c s)) = fun s ↦ Lη (c s - c s₀) := by
    ext s; simp [Lη, affineAdaptedEta, affineAdaptedEtaCLM, Affine.alternatingTwoFormToCLM_apply]
  have hcd_x : ContDiffOn ℝ 3 (fun s ↦ affineAdaptedXi c I s₀ (c s)) I := by
    rw [hx_eq]; exact Lξ.contDiff.comp_contDiffOn (hc3.sub contDiffOn_const)
  have hcd_y : ContDiffOn ℝ 3 (fun s ↦ affineAdaptedEta c I s₀ (c s)) I := by
    rw [hy_eq]; exact Lη.contDiff.comp_contDiffOn (hc3.sub contDiffOn_const)
  obtain ⟨hx1, hx2, hx3⟩ := iteratedDerivWithin_clm_comp_sub_const Lξ hud hc3 (c s₀)
  obtain ⟨hy1, hy2, hy3⟩ := iteratedDerivWithin_clm_comp_sub_const Lη hud hc3 (c s₀)
  have hthird (s : ℝ) (hs : s ∈ I) :=
    iteratedDerivWithin_three_eq_neg_affineCurvatureOn_smul hI hne hc3 hunit hs
  refine ⟨hcd_x, hcd_y, fun s hs ↦ ?_, ⟨?_, ?_, ?_⟩, fun s hs ↦ ?_, ⟨?_, ?_, ?_⟩⟩
  · rw [hx_eq, hx3 s hs, hx1 s hs, iteratedDerivWithin_one, hthird s hs, map_smul,
      smul_eq_mul]; ring
  · simp [affineAdaptedXi, Affine.planarDetForm_apply]
  · rw [hx_eq, ← iteratedDerivWithin_one, hx1 s₀ hs₀, iteratedDerivWithin_one]
    simpa [Lξ, affineAdaptedXiCLM, Affine.alternatingTwoFormToCLM_apply] using hW
  · rw [hx_eq, hx2 s₀ hs₀]
    simp [Lξ, affineAdaptedXiCLM, Affine.alternatingTwoFormToCLM_apply,
      Affine.planarDetForm_apply]; ring
  · rw [hy_eq, hy3 s hs, hy1 s hs, iteratedDerivWithin_one, hthird s hs, map_smul,
      smul_eq_mul]; ring
  · simp [affineAdaptedEta, Affine.planarDetForm_apply]
  · rw [hy_eq, ← iteratedDerivWithin_one, hy1 s₀ hs₀, iteratedDerivWithin_one]
    simp [Lη, affineAdaptedEtaCLM, Affine.alternatingTwoFormToCLM_apply,
      Affine.planarDetForm_apply]; ring
  · rw [hy_eq, hy2 s₀ hs₀]
    simpa [Lη, affineAdaptedEtaCLM, Affine.alternatingTwoFormToCLM_apply] using hW

/-- **Lemma 5.3 (`\label{lem:graphing}`, lines 1189–1211):**
If $I_0 \subseteq I$ is an order-connected interval containing $s_0$ on which
$x'(s) > 0$, then $x$ is strictly increasing on $I_0$, $I_0$ lies in the graphing parameter set
of $c$ at $s_0$, and there exists a function $f : \mathbb{R} \to \mathbb{R}$ such that
$y(s) = f(x(s))$ for all $s \in I_0$, with
$$f(x(s)) = \int_{s_0}^s y'(t)\,dt \qquad (\text{equation } \eqref{eq:f_def}).$$ -/
theorem graphing_of_derivWithin_pos
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I I₀ : Set ℝ}
    (hI : I.OrdConnected) (hne : I.Nontrivial) (hI₀_ord : I₀.OrdConnected)
    (hI₀_sub : I₀ ⊆ I) (hc2 : ContDiffOn ℝ 2 c I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I₀)
    (hx'_pos : ∀ s ∈ I₀, 0 < derivWithin (fun t ↦ affineAdaptedXi c I s₀ (c t)) I s) :
    StrictMonoOn (fun s ↦ affineAdaptedXi c I s₀ (c s)) I₀ ∧
    IsGraphInAdaptedCoords c I s₀ I₀ ∧
    ∃ f : ℝ → ℝ, ∀ s ∈ I₀,
      affineAdaptedEta c I s₀ (c s) = f (affineAdaptedXi c I s₀ (c s)) ∧
      f (affineAdaptedXi c I s₀ (c s)) =
        ∫ t in s₀..s, derivWithin (fun τ ↦ affineAdaptedEta c I s₀ (c τ)) I t := by
  have hud := ordConnected_uniqueDiffOn hI hne
  let x : ℝ → ℝ := fun s ↦ affineAdaptedXi c I s₀ (c s)
  let y : ℝ → ℝ := fun s ↦ affineAdaptedEta c I s₀ (c s)
  have hx_cd : ContDiffOn ℝ 2 x I :=
    contDiffOn_planarDetForm (hc2.sub contDiffOn_const) contDiffOn_const
  have hy_cd : ContDiffOn ℝ 2 y I :=
    contDiffOn_planarDetForm contDiffOn_const (hc2.sub contDiffOn_const)
  have hx_mono : StrictMonoOn x I₀ := by
    intro s₁ hs₁ s₂ hs₂ hlt
    have hcc_sub : Icc s₁ s₂ ⊆ I₀ := hI₀_ord.out hs₁ hs₂
    have hioo_sub : Ioo s₁ s₂ ⊆ I := Ioo_subset_Icc_self.trans (hcc_sub.trans hI₀_sub)
    refine strictMonoOn_of_deriv_pos (convex_Icc s₁ s₂)
      (hx_cd.continuousOn.mono (hcc_sub.trans hI₀_sub)) ?_
      (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
    intro s hs
    rw [interior_Icc] at hs
    have hs_cc : s ∈ I₀ := hcc_sub (Ioo_subset_Icc_self hs)
    have h_eq : deriv x s = derivWithin x I s := by
      have h1 : derivWithin x (Ioo s₁ s₂) s = derivWithin x I s :=
        (((hx_cd.of_le (by norm_num)).differentiableOn one_ne_zero s
          (hI₀_sub hs_cc)).hasDerivWithinAt.mono hioo_sub).derivWithin
          (isOpen_Ioo.uniqueDiffWithinAt hs)
      rw [← h1, derivWithin_of_isOpen isOpen_Ioo hs]
    rw [h_eq]
    exact hx'_pos s hs_cc
  refine ⟨hx_mono, hx_mono.injOn, ?_⟩
  let f : ℝ → ℝ := fun u ↦ y (Function.invFunOn x I₀ u)
  refine ⟨f, fun s hs ↦ ?_⟩
  have hinv : Function.invFunOn x I₀ (x s) = s := hx_mono.injOn.leftInvOn_invFunOn hs
  have hfy : y s = f (x s) := by simp [f, hinv]
  refine ⟨hfy, ?_⟩
  rw [← hfy]
  have hy_cont_deriv : ContinuousOn (derivWithin y I) I := by
    have hy' := (contDiffOn_succ_iff_derivWithin hud).1
      (by exact_mod_cast hy_cd : ContDiffOn ℝ ((1 : ℕ) + 1) y I) |>.2.2
    exact hy'.continuousOn
  have hy_ftc : ∫ t in s₀..s, derivWithin y I t = y s - y s₀ := by
    rcases le_total s₀ s with hle | hle
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
        ((hy_cd.continuousOn.mono (hI.uIcc_subset (hI₀_sub hs₀) (hI₀_sub hs))).mono
          (by rw [uIcc_of_le hle]))
        (fun t ht ↦ (((hy_cd.of_le (by norm_num)).differentiableOn one_ne_zero t
          (hI.uIcc_subset (hI₀_sub hs₀) (hI₀_sub hs)
            (by rw [uIcc_of_le hle]; exact Ioo_subset_Icc_self ht))).hasDerivWithinAt.mono
          (Ioo_subset_Icc_self.trans
            (by rw [← uIcc_of_le hle]; exact hI.uIcc_subset (hI₀_sub hs₀) (hI₀_sub hs)))).hasDerivAt
          (isOpen_Ioo.mem_nhds ht))
        ((hy_cont_deriv.mono (hI.uIcc_subset (hI₀_sub hs₀) (hI₀_sub hs))).intervalIntegrable)
    · rw [intervalIntegral.integral_symm]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
        ((hy_cd.continuousOn.mono (hI.uIcc_subset (hI₀_sub hs₀) (hI₀_sub hs))).mono
          (by rw [uIcc_of_ge hle]))
        (fun t ht ↦ (((hy_cd.of_le (by norm_num)).differentiableOn one_ne_zero t
          (hI.uIcc_subset (hI₀_sub hs₀) (hI₀_sub hs)
            (by rw [uIcc_of_ge hle]; exact Ioo_subset_Icc_self ht))).hasDerivWithinAt.mono
          (Ioo_subset_Icc_self.trans
            (by rw [← uIcc_of_ge hle]; exact hI.uIcc_subset (hI₀_sub hs₀) (hI₀_sub hs)))).hasDerivAt
          (isOpen_Ioo.mem_nhds ht))
        ((hy_cont_deriv.mono (hI.uIcc_subset (hI₀_sub hs₀) (hI₀_sub hs))).intervalIntegrable.symm)
      linarith
  have hy0 : y s₀ = 0 := by simp [y, affineAdaptedEta, Affine.planarDetForm_apply]
  rw [hy_ftc, hy0, sub_zero]

end AdaptedODEAndGraphing

section RegularityBootstrap

private lemma contDiffOn_deriv_of_isOpen {U : Set ℝ} (hU : IsOpen U) {m : ℕ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ (m + 1 : ℕ) h U) : ContDiffOn ℝ m (deriv h) U := by
  have hh' : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) h U := by exact_mod_cast hh
  exact ((contDiffOn_succ_iff_deriv_of_isOpen hU).1 hh').2.2

private lemma contDiffOn_of_deriv_of_isOpen {U : Set ℝ} (hU : IsOpen U) {m : ℕ} {h : ℝ → ℝ}
    (hd : DifferentiableOn ℝ h U) (hcd : ContDiffOn ℝ m (deriv h) U) :
    ContDiffOn ℝ (m + 1 : ℕ) h U := by
  have hh' : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) h U :=
    (contDiffOn_succ_iff_deriv_of_isOpen hU).2 ⟨hd, fun htop ↦ absurd htop (by simp), hcd⟩
  exact_mod_cast hh'

private lemma contDiffOn_rpow_const_of_pos {U : Set ℝ} {m : ℕ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ m h U) (hpos : ∀ u ∈ U, 0 < h u) (p : ℝ) :
    ContDiffOn ℝ m (fun u ↦ h u ^ p) U := by
  have heq : EqOn (fun u ↦ h u ^ p) (fun u ↦ Real.exp (Real.log (h u) * p)) U :=
    fun u hu ↦ Real.rpow_def_of_pos (hpos u hu) p
  exact ((hh.log fun u hu ↦ (hpos u hu).ne').mul contDiffOn_const).exp.congr heq

private lemma isOpen_image_of_strictMonoOn_Ioo {a b : ℝ} {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Ioo a b)) (hx_mono : StrictMonoOn x (Ioo a b)) :
    IsOpen (x '' Ioo a b) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨s, hs, rfl⟩
  let s₁ := (a + s) / 2
  let s₂ := (s + b) / 2
  have hs₁ : s₁ ∈ Ioo a b := ⟨by dsimp [s₁]; linarith [hs.1], by dsimp [s₁]; linarith [hs.1, hs.2]⟩
  have hs₂ : s₂ ∈ Ioo a b := ⟨by dsimp [s₂]; linarith [hs.1, hs.2], by dsimp [s₂]; linarith [hs.2]⟩
  have hsub : Icc s₁ s₂ ⊆ Ioo a b := Icc_subset_Ioo hs₁.1 hs₂.2
  have h1 : x s₁ < x s := hx_mono hs₁ hs (by dsimp [s₁]; linarith [hs.1])
  have h2 : x s < x s₂ := hx_mono hs hs₂ (by dsimp [s₂]; linarith [hs.2])
  refine Filter.mem_of_superset (Ioo_mem_nhds h1 h2) ?_
  intro v hv
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (by dsimp [s₁, s₂]; linarith [hs.1, hs.2])
    (hx_cont.mono hsub) ⟨hv.1.le, hv.2.le⟩
  exact mem_image_of_mem x (hsub ht)

/-- **Proposition 5.4 (`\label{prop:C4}`, lines 1223–1272), algebraic derivative identities:**
Along a $C^3$ unit-speed parameterization $(x(s), y(s))$ with $y(s) = f(x(s))$, $x'(s) > 0$,
$x'(s) y''(s) - x''(s) y'(s) = 1$, $x''' + \varkappa x' = 0$, and $y''' + \varkappa y' = 0$:
1. $f''(x(s)) = 1 / x'(s)^3 > 0$,
2. $f'''(x(s)) = -3 f''(x(s)) x''(s) / x'(s)^2 = -3 x''(s) / x'(s)^5$, and
3. when $f$ is $C^4$, Blaschke's formula
   $f''''(x(s)) = 3 \varkappa(s) f''(x(s))^{5/3} + \frac{5}{3} f'''(x(s))^2 / f''(x(s))$ holds. -/
theorem blaschke_graph_deriv_formulas
    {a b : ℝ} {κ x y f : ℝ → ℝ}
    (hx3 : ContDiffOn ℝ 3 x (Ioo a b))
    (hf3 : ContDiffOn ℝ 3 f (x '' Ioo a b))
    (hx'_pos : ∀ s ∈ Ioo a b, 0 < deriv x s)
    (hW : ∀ s ∈ Ioo a b, deriv x s * iteratedDeriv 2 y s -
      iteratedDeriv 2 x s * deriv y s = 1)
    (hx_ode : ∀ s ∈ Ioo a b, iteratedDeriv 3 x s + κ s * deriv x s = 0)
    (hy_ode : ∀ s ∈ Ioo a b, iteratedDeriv 3 y s + κ s * deriv y s = 0)
    (hgraph : ∀ s ∈ Ioo a b, y s = f (x s)) :
    (∀ s ∈ Ioo a b,
      iteratedDeriv 2 f (x s) = 1 / (deriv x s) ^ 3 ∧
      0 < iteratedDeriv 2 f (x s) ∧
      iteratedDeriv 3 f (x s) = -3 * iteratedDeriv 2 x s / (deriv x s) ^ 5) ∧
    (ContDiffOn ℝ 4 f (x '' Ioo a b) → ∀ s ∈ Ioo a b,
      iteratedDeriv 4 f (x s) =
        3 * κ s * (iteratedDeriv 2 f (x s)) ^ ((5 : ℝ) / 3) +
          (5 / 3) * (iteratedDeriv 3 f (x s)) ^ 2 / iteratedDeriv 2 f (x s)) := by
  have hx_mono : StrictMonoOn x (Ioo a b) :=
    strictMonoOn_of_deriv_pos (convex_Ioo a b) hx3.continuousOn
      (fun s hs ↦ by rw [interior_Ioo] at hs; exact hx'_pos s hs)
  have himg_open : IsOpen (x '' Ioo a b) :=
    isOpen_image_of_strictMonoOn_Ioo hx3.continuousOn hx_mono
  have hx'_cd2 : ContDiffOn ℝ 2 (deriv x) (Ioo a b) :=
    contDiffOn_deriv_of_isOpen isOpen_Ioo (m := 2) hx3
  have hx''_cd1 : ContDiffOn ℝ 1 (iteratedDeriv 2 x) (Ioo a b) := by
    have heq : iteratedDeriv 2 x = deriv (deriv x) := by
      ext s; rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    rw [heq]; exact contDiffOn_deriv_of_isOpen isOpen_Ioo (m := 1) hx'_cd2
  have hf'_cd2 : ContDiffOn ℝ 2 (deriv f) (x '' Ioo a b) :=
    contDiffOn_deriv_of_isOpen himg_open (m := 2) hf3
  have hf''_cd1 : ContDiffOn ℝ 1 (iteratedDeriv 2 f) (x '' Ioo a b) := by
    have heq : iteratedDeriv 2 f = deriv (deriv f) := by
      ext u; rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    rw [heq]; exact contDiffOn_deriv_of_isOpen himg_open (m := 1) hf'_cd2
  have h1_rel : ∀ s ∈ Ioo a b, deriv y s = deriv f (x s) * deriv x s := by
    intro s hs
    have hnhds := isOpen_Ioo.mem_nhds hs
    have hloc : y =ᶠ[𝓝 s] fun t ↦ f (x t) := by
      filter_upwards [hnhds] with t ht; exact hgraph t ht
    have hf_at : HasDerivAt f (deriv f (x s)) (x s) :=
      (((hf3.of_le (by norm_num)).differentiableOn one_ne_zero (x s)
        (mem_image_of_mem x hs)).differentiableAt
        (himg_open.mem_nhds (mem_image_of_mem x hs))).hasDerivAt
    have hx_at : HasDerivAt x (deriv x s) s :=
      (((hx3.of_le (by norm_num)).differentiableOn
      one_ne_zero s hs).differentiableAt hnhds).hasDerivAt
    have hcomp : HasDerivAt (fun t ↦ f (x t)) (deriv f (x s) * deriv x s) s :=
      hf_at.comp s hx_at
    rw [hloc.deriv_eq, hcomp.deriv]
  have h2_rel : ∀ s ∈ Ioo a b,
      iteratedDeriv 2 y s =
        iteratedDeriv 2 f (x s) * (deriv x s) ^ 2 + deriv f (x s) * iteratedDeriv 2 x s := by
    intro s hs
    have hnhds := isOpen_Ioo.mem_nhds hs
    have hloc : deriv y =ᶠ[𝓝 s] fun t ↦ deriv f (x t) * deriv x t := by
      filter_upwards [hnhds] with t ht; exact h1_rel t ht
    have hdf_at : HasDerivAt (deriv f) (iteratedDeriv 2 f (x s)) (x s) := by
      rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
      exact (((hf'_cd2.of_le (by norm_num)).differentiableOn one_ne_zero (x s)
        (mem_image_of_mem x hs)).differentiableAt
        (himg_open.mem_nhds (mem_image_of_mem x hs))).hasDerivAt
    have hdx_at : HasDerivAt x (deriv x s) s :=
      (((hx3.of_le (by norm_num)).differentiableOn
      one_ne_zero s hs).differentiableAt hnhds).hasDerivAt
    have hddx_at : HasDerivAt (deriv x) (iteratedDeriv 2 x s) s := by
      rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
      exact (((hx'_cd2.of_le (by norm_num)).differentiableOn one_ne_zero s hs).differentiableAt
        hnhds).hasDerivAt
    have hprod : HasDerivAt (fun t ↦ deriv f (x t) * deriv x t)
        (iteratedDeriv 2 f (x s) * deriv x s * deriv x s +
          deriv f (x s) * iteratedDeriv 2 x s) s :=
      (hdf_at.comp s hdx_at).mul hddx_at
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hloc.deriv_eq, hprod.deriv]
    ring
  have hf2_eq : ∀ s ∈ Ioo a b, iteratedDeriv 2 f (x s) = 1 / (deriv x s) ^ 3 := by
    intro s hs
    have hx_ne : deriv x s ≠ 0 := (hx'_pos s hs).ne'
    have hw := hW s hs
    rw [h2_rel s hs, h1_rel s hs] at hw
    have hcube : iteratedDeriv 2 f (x s) * (deriv x s) ^ 3 = 1 := by
      linarith [show deriv x s * (iteratedDeriv 2 f (x s) * (deriv x s) ^ 2 +
        deriv f (x s) * iteratedDeriv 2 x s) -
        iteratedDeriv 2 x s * (deriv f (x s) * deriv x s) =
        iteratedDeriv 2 f (x s) * (deriv x s) ^ 3 by ring]
    exact eq_div_of_mul_eq (pow_ne_zero 3 hx_ne) hcube
  have hf3_eq : ∀ s ∈ Ioo a b,
      iteratedDeriv 3 f (x s) = -3 * iteratedDeriv 2 x s / (deriv x s) ^ 5 := by
    intro s hs
    have hnhds := isOpen_Ioo.mem_nhds hs
    have hx_ne : deriv x s ≠ 0 := (hx'_pos s hs).ne'
    have hloc : iteratedDeriv 2 y =ᶠ[𝓝 s] fun t ↦
        iteratedDeriv 2 f (x t) * (deriv x t) ^ 2 + deriv f (x t) * iteratedDeriv 2 x t := by
      filter_upwards [hnhds] with t ht; exact h2_rel t ht
    have hdx_at : HasDerivAt x (deriv x s) s :=
      (((hx3.of_le (by norm_num)).differentiableOn
      one_ne_zero s hs).differentiableAt hnhds).hasDerivAt
    have hddx_at : HasDerivAt (deriv x) (iteratedDeriv 2 x s) s := by
      rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
      exact (((hx'_cd2.of_le (by norm_num)).differentiableOn one_ne_zero s hs).differentiableAt
        hnhds).hasDerivAt
    have hdddx_at : HasDerivAt (iteratedDeriv 2 x) (iteratedDeriv 3 x s) s := by
      have h3_eq : iteratedDeriv 3 x s = deriv (iteratedDeriv 2 x) s :=
        congrFun (iteratedDeriv_succ (n := 2)) s
      rw [h3_eq]
      exact ((hx''_cd1.differentiableOn one_ne_zero s hs).differentiableAt hnhds).hasDerivAt
    have hdf_at : HasDerivAt (deriv f) (iteratedDeriv 2 f (x s)) (x s) := by
      rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
      exact (((hf'_cd2.of_le (by norm_num)).differentiableOn one_ne_zero (x s)
        (mem_image_of_mem x hs)).differentiableAt
        (himg_open.mem_nhds (mem_image_of_mem x hs))).hasDerivAt
    have hddf_at : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f (x s)) (x s) := by
      have h3_eq : iteratedDeriv 3 f (x s) = deriv (iteratedDeriv 2 f) (x s) :=
        congrFun (iteratedDeriv_succ (n := 2)) (x s)
      rw [h3_eq]
      exact ((hf''_cd1.differentiableOn one_ne_zero (x s)
        (mem_image_of_mem x hs)).differentiableAt
        (himg_open.mem_nhds (mem_image_of_mem x hs))).hasDerivAt
    have hsq : HasDerivAt (fun t ↦ (deriv x t) ^ 2)
        (2 * deriv x s * iteratedDeriv 2 x s) s :=
      (hddx_at.pow 2).congr_deriv (by norm_num)
    have hterm1 : HasDerivAt (fun t ↦ iteratedDeriv 2 f (x t) * (deriv x t) ^ 2)
        (iteratedDeriv 3 f (x s) * deriv x s * (deriv x s) ^ 2 +
          iteratedDeriv 2 f (x s) * (2 * deriv x s * iteratedDeriv 2 x s)) s :=
      (hddf_at.comp s hdx_at).mul hsq
    have hterm2 : HasDerivAt (fun t ↦ deriv f (x t) * iteratedDeriv 2 x t)
        (iteratedDeriv 2 f (x s) * deriv x s * iteratedDeriv 2 x s +
          deriv f (x s) * iteratedDeriv 3 x s) s :=
      (hdf_at.comp s hdx_at).mul hdddx_at
    have hsum : HasDerivAt (fun t ↦ iteratedDeriv 2 f (x t) * (deriv x t) ^ 2 +
        deriv f (x t) * iteratedDeriv 2 x t) _ s := hterm1.add hterm2
    have h3 : iteratedDeriv 3 y s =
        iteratedDeriv 3 f (x s) * (deriv x s) ^ 3 +
          3 * iteratedDeriv 2 f (x s) * deriv x s * iteratedDeriv 2 x s +
          deriv f (x s) * iteratedDeriv 3 x s := by
      rw [iteratedDeriv_succ (n := 2), hloc.deriv_eq, hsum.deriv]
      ring
    have hode_y := hy_ode s hs
    rw [h3, h1_rel s hs] at hode_y
    have hode_x := hx_ode s hs
    have hzero : iteratedDeriv 3 f (x s) * (deriv x s) ^ 3 +
        3 * iteratedDeriv 2 f (x s) * deriv x s * iteratedDeriv 2 x s = 0 := by
      linear_combination hode_y - deriv f (x s) * hode_x
    rw [hf2_eq s hs] at hzero
    have h5 : iteratedDeriv 3 f (x s) * (deriv x s) ^ 5 = -3 * iteratedDeriv 2 x s := by
      have hmul := congrArg (· * (deriv x s) ^ 2) hzero
      simp only [zero_mul] at hmul
      have hid : (iteratedDeriv 3 f (x s) * deriv x s ^ 3 +
          3 * (1 / deriv x s ^ 3) * deriv x s * iteratedDeriv 2 x s) * deriv x s ^ 2 =
          iteratedDeriv 3 f (x s) * deriv x s ^ 5 + 3 * iteratedDeriv 2 x s := by
        field_simp [hx_ne]
      linarith [hid, hmul]
    exact eq_div_of_mul_eq (pow_ne_zero 5 hx_ne) h5
  refine ⟨fun s hs ↦ ⟨hf2_eq s hs, ?_, hf3_eq s hs⟩, fun hf4 s hs ↦ ?_⟩
  · rw [hf2_eq s hs]; exact div_pos zero_lt_one (pow_pos (hx'_pos s hs) 3)
  · have hnhds := isOpen_Ioo.mem_nhds hs
    have hx_pos := hx'_pos s hs
    have hx_ne : deriv x s ≠ 0 := hx_pos.ne'
    have hloc : iteratedDeriv 3 f ∘ x =ᶠ[𝓝 s] fun t ↦
        -3 * iteratedDeriv 2 x t / (deriv x t) ^ 5 := by
      filter_upwards [hnhds] with t ht; exact hf3_eq t ht
    have hf'''_cd1 : ContDiffOn ℝ 1 (iteratedDeriv 3 f) (x '' Ioo a b) := by
      have hf1_cd3 : ContDiffOn ℝ 3 (deriv f) (x '' Ioo a b) :=
        contDiffOn_deriv_of_isOpen himg_open (m := 3) hf4
      have hf2_cd2 : ContDiffOn ℝ 2 (iteratedDeriv 2 f) (x '' Ioo a b) := by
        have heq2 : iteratedDeriv 2 f = deriv (deriv f) := by
          ext u; rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
        rw [heq2]; exact contDiffOn_deriv_of_isOpen himg_open (m := 2) hf1_cd3
      have heq3 : iteratedDeriv 3 f = deriv (iteratedDeriv 2 f) := by
        ext u; rw [iteratedDeriv_succ (n := 2)]
      rw [heq3]; exact contDiffOn_deriv_of_isOpen himg_open (m := 1) hf2_cd2
    have hdx_at : HasDerivAt x (deriv x s) s :=
      (((hx3.of_le (by norm_num)).differentiableOn
      one_ne_zero s hs).differentiableAt hnhds).hasDerivAt
    have hddx_at : HasDerivAt (deriv x) (iteratedDeriv 2 x s) s := by
      rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
      exact (((hx'_cd2.of_le (by norm_num)).differentiableOn one_ne_zero s hs).differentiableAt
        hnhds).hasDerivAt
    have hdddx_at : HasDerivAt (iteratedDeriv 2 x) (iteratedDeriv 3 x s) s := by
      have h3_eq : iteratedDeriv 3 x s = deriv (iteratedDeriv 2 x) s :=
        congrFun (iteratedDeriv_succ (n := 2)) s
      rw [h3_eq]
      exact ((hx''_cd1.differentiableOn one_ne_zero s hs).differentiableAt hnhds).hasDerivAt
    have hdddf_at : HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f (x s)) (x s) := by
      have h4_eq : iteratedDeriv 4 f (x s) = deriv (iteratedDeriv 3 f) (x s) :=
        congrFun (iteratedDeriv_succ (n := 3)) (x s)
      rw [h4_eq]
      exact ((hf'''_cd1.differentiableOn one_ne_zero (x s)
        (mem_image_of_mem x hs)).differentiableAt
        (himg_open.mem_nhds (mem_image_of_mem x hs))).hasDerivAt
    have hnum_at : HasDerivAt (fun t ↦ -3 * iteratedDeriv 2 x t) (-3 * iteratedDeriv 3 x s) s :=
      hdddx_at.const_mul (-3)
    have hden_at : HasDerivAt (fun t ↦ (deriv x t) ^ 5)
        (5 * (deriv x s) ^ 4 * iteratedDeriv 2 x s) s :=
      hddx_at.pow 5
    have hquot_at : HasDerivAt (fun t ↦ -3 * iteratedDeriv 2 x t / (deriv x t) ^ 5)
        ((-3 * iteratedDeriv 3 x s * (deriv x s) ^ 5 -
          -3 * iteratedDeriv 2 x s * (5 * (deriv x s) ^ 4 * iteratedDeriv 2 x s)) /
          ((deriv x s) ^ 5) ^ 2) s :=
      hnum_at.div hden_at (pow_ne_zero 5 hx_ne)
    have hchain : iteratedDeriv 4 f (x s) * deriv x s =
        ((-3 * iteratedDeriv 3 x s) * (deriv x s) ^ 5 -
          (-3 * iteratedDeriv 2 x s) * (5 * (deriv x s) ^ 4 * iteratedDeriv 2 x s)) /
          ((deriv x s) ^ 5) ^ 2 := by
      have h1 := (hdddf_at.comp s hdx_at).deriv
      rw [hloc.deriv_eq, hquot_at.deriv] at h1
      exact h1.symm
    have hode_x : iteratedDeriv 3 x s = -κ s * deriv x s := by linarith [hx_ode s hs]
    have hf4_val : iteratedDeriv 4 f (x s) =
        (3 * κ s * (deriv x s) ^ 2 + 15 * (iteratedDeriv 2 x s) ^ 2) / (deriv x s) ^ 7 := by
      have hmul := congrArg (· / deriv x s) hchain
      rw [mul_div_cancel_right₀ _ hx_ne] at hmul
      rw [hmul, hode_x]
      field_simp [hx_ne]; ring
    have hrpow : (iteratedDeriv 2 f (x s)) ^ ((5 : ℝ) / 3) = 1 / (deriv x s) ^ 5 := by
      rw [hf2_eq s hs, one_div, Real.inv_rpow (pow_nonneg hx_pos.le 3),
        ← Real.rpow_natCast (deriv x s) 3, ← Real.rpow_mul hx_pos.le]
      norm_num
    rw [hf4_val, hrpow, hf2_eq s hs, hf3_eq s hs]
    field_simp [hx_ne]; ring

private lemma contDiffOn_add_four_of_iteratedDeriv_four {U : Set ℝ} (hU : IsOpen U) {h : ℝ → ℝ}
    (hh4 : ContDiffOn ℝ 4 h U) {m : ℕ} (hh4_m : ContDiffOn ℝ m (iteratedDeriv 4 h) U) :
    ContDiffOn ℝ (m + 4 : ℕ) h U := by
  have hh0 : DifferentiableOn ℝ h U :=
    (hh4.of_le (by norm_num)).differentiableOn one_ne_zero
  have hh1_cd : ContDiffOn ℝ 3 (deriv h) U := contDiffOn_deriv_of_isOpen hU (m := 3) hh4
  have hh1 : DifferentiableOn ℝ (deriv h) U :=
    (hh1_cd.of_le (by norm_num)).differentiableOn one_ne_zero
  have hh2_cd : ContDiffOn ℝ 2 (iteratedDeriv 2 h) U := by
    have heq : iteratedDeriv 2 h = deriv (deriv h) := by
      ext u; rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    rw [heq]; exact contDiffOn_deriv_of_isOpen hU (m := 2) hh1_cd
  have hh2 : DifferentiableOn ℝ (iteratedDeriv 2 h) U :=
    (hh2_cd.of_le (by norm_num)).differentiableOn one_ne_zero
  have hh3_cd : ContDiffOn ℝ 1 (iteratedDeriv 3 h) U := by
    have heq : iteratedDeriv 3 h = deriv (iteratedDeriv 2 h) := by
      ext u; rw [iteratedDeriv_succ (n := 2)]
    rw [heq]; exact contDiffOn_deriv_of_isOpen hU (m := 1) hh2_cd
  have hh3 : DifferentiableOn ℝ (iteratedDeriv 3 h) U :=
    hh3_cd.differentiableOn one_ne_zero
  have hcd3' : ContDiffOn ℝ (m + 1 : ℕ) (iteratedDeriv 3 h) U := by
    have heq : deriv (iteratedDeriv 3 h) = iteratedDeriv 4 h := by
      ext u; rw [iteratedDeriv_succ (n := 3)]
    exact contDiffOn_of_deriv_of_isOpen hU hh3 (by rwa [heq])
  have hcd2' : ContDiffOn ℝ (m + 2 : ℕ) (iteratedDeriv 2 h) U := by
    have heq : deriv (iteratedDeriv 2 h) = iteratedDeriv 3 h := by
      ext u; rw [iteratedDeriv_succ (n := 2)]
    exact contDiffOn_of_deriv_of_isOpen hU hh2 (by rwa [heq])
  have hcd1' : ContDiffOn ℝ (m + 3 : ℕ) (deriv h) U := by
    have heq : deriv (deriv h) = iteratedDeriv 2 h := by
      ext u; rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact contDiffOn_of_deriv_of_isOpen hU hh1 (by rwa [heq])
  exact contDiffOn_of_deriv_of_isOpen hU hh0 hcd1'

/-- **Proposition 5.4 (`\label{prop:C4}`, lines 1223–1272), $C^{k+4}$ regularity bootstrap:**
If $c$ is $C^3$ affine unit speed on an open interval $(a, b)$ with $x'(s) > 0$ and $\varkappa$ is
$C^k$ on $(a, b)$ ($k \in \mathbb{N}$), then the graphing function $f$ is $C^{k+4}$ on
$x((a, b))$. -/
theorem graphing_function_contDiffOn_add_four
    {a b : ℝ} {κ x y f : ℝ → ℝ}
    (hx3 : ContDiffOn ℝ 3 x (Ioo a b)) (hy3 : ContDiffOn ℝ 3 y (Ioo a b))
    (hx'_pos : ∀ s ∈ Ioo a b, 0 < deriv x s)
    (hW : ∀ s ∈ Ioo a b, deriv x s * iteratedDeriv 2 y s -
      iteratedDeriv 2 x s * deriv y s = 1)
    (hx_ode : ∀ s ∈ Ioo a b, iteratedDeriv 3 x s + κ s * deriv x s = 0)
    (hy_ode : ∀ s ∈ Ioo a b, iteratedDeriv 3 y s + κ s * deriv y s = 0)
    (hgraph : ∀ s ∈ Ioo a b, y s = f (x s))
    {k : ℕ} (hκ : ContDiffOn ℝ k κ (Ioo a b)) :
    ContDiffOn ℝ (k + 4 : ℕ) f (x '' Ioo a b) := by
  have hx_mono : StrictMonoOn x (Ioo a b) :=
    strictMonoOn_of_deriv_pos (convex_Ioo a b) hx3.continuousOn
      (fun s hs ↦ by rw [interior_Ioo] at hs; exact hx'_pos s hs)
  let U := x '' Ioo a b
  have himg_open : IsOpen U := isOpen_image_of_strictMonoOn_Ioo hx3.continuousOn hx_mono
  let g : ℝ → ℝ := Function.invFunOn x (Ioo a b)
  have hg_left : ∀ s ∈ Ioo a b, g (x s) = s := fun s hs ↦ hx_mono.injOn.leftInvOn_invFunOn hs
  have hg_right : ∀ u ∈ U, x (g u) = u := by
    rintro u ⟨s, hs, rfl⟩; rw [hg_left s hs]
  have hg_mem : ∀ u ∈ U, g u ∈ Ioo a b := by
    rintro u ⟨s, hs, rfl⟩; rwa [hg_left s hs]
  have hg_cont : ContinuousOn g U := by
    intro u hu
    obtain ⟨s, hs, rfl⟩ := hu
    refine (Metric.continuousAt_iff.2 fun ε hε ↦ ?_).continuousWithinAt
    let s₁ := max ((a + s) / 2) (s - ε / 2)
    let s₂ := min ((s + b) / 2) (s + ε / 2)
    have hs₁_mem : s₁ ∈ Ioo a b :=
      ⟨lt_of_lt_of_le (by linarith [hs.1]) (le_max_left _ _),
       max_lt (by linarith [hs.1, hs.2]) (by linarith [hs.2, hε])⟩
    have hs₂_mem : s₂ ∈ Ioo a b :=
      ⟨lt_min (by linarith [hs.1, hs.2]) (by linarith [hs.1, hε]),
       lt_of_le_of_lt (min_le_left _ _) (by linarith [hs.2])⟩
    have hs₁_lt : s₁ < s := max_lt (by linarith [hs.1]) (by linarith)
    have hs_lt₂ : s < s₂ := lt_min (by linarith [hs.2]) (by linarith)
    have hnhds_u : Ioo (x s₁) (x s₂) ∩ U ∈ 𝓝 (x s) :=
      Filter.inter_mem (Ioo_mem_nhds (hx_mono hs₁_mem hs hs₁_lt) (hx_mono hs hs₂_mem hs_lt₂))
        (himg_open.mem_nhds (mem_image_of_mem x hs))
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.nhds_basis_ball.mem_iff.1 hnhds_u
    refine ⟨δ, hδ_pos, fun v hv ↦ ?_⟩
    obtain ⟨hv_ioo, hvU⟩ := hball hv
    have hgv_mem : g v ∈ Ioo a b := hg_mem v hvU
    have hgv_gt : s₁ < g v := by
      by_contra hle
      have hle' := not_lt.1 hle
      have hle_x := hx_mono.monotoneOn hgv_mem hs₁_mem hle'
      rw [hg_right v hvU] at hle_x; linarith [hv_ioo.1]
    have hgv_lt : g v < s₂ := by
      by_contra hle
      have hle' := not_lt.1 hle
      have hle_x := hx_mono.monotoneOn hs₂_mem hgv_mem hle'
      rw [hg_right v hvU] at hle_x; linarith [hv_ioo.2]
    rw [hg_left s hs, Real.dist_eq, abs_lt]
    have hs₁_ge : s - ε / 2 ≤ s₁ := le_max_right _ _
    have hs₂_le : s₂ ≤ s + ε / 2 := min_le_right _ _
    constructor <;> linarith
  have hg_cd3 : ContDiffOn ℝ 3 g U := by
    rintro u ⟨s, hs, rfl⟩
    have hnhds := isOpen_Ioo.mem_nhds hs
    have hx_at : ContDiffAt ℝ 3 x s := hx3.contDiffAt hnhds
    have hx1 : HasDerivAt x (deriv x s) s :=
      (((hx3.of_le (by norm_num)).differentiableOn
      one_ne_zero s hs).differentiableAt hnhds).hasDerivAt
    let f' : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv x s) (hx'_pos s hs).ne')
    have hxf : HasFDerivAt x (f' : ℝ →L[ℝ] ℝ) s :=
      hx1.hasFDerivAt.congr_fderiv (by ext; simp [f'])
    let gloc := hx_at.localInverse hxf (by decide)
    have hgloc_cd3 : ContDiffAt ℝ 3 gloc (x s) := hx_at.to_localInverse hxf (by decide)
    have hleft_loc : ∀ᶠ t in 𝓝 s, gloc (x t) = t :=
      (hx_at.hasStrictFDerivAt hxf (by decide)).eventually_left_inverse
    have hg_at : ContinuousAt g (x s) :=
      (hg_cont (x s) (mem_image_of_mem x hs)).continuousAt
        (himg_open.mem_nhds (mem_image_of_mem x hs))
    have h_ev : g =ᶠ[𝓝 (x s)] gloc := by
      have h_mem_U : ∀ᶠ v in 𝓝 (x s), v ∈ U := himg_open.mem_nhds (mem_image_of_mem x hs)
      have h_ev_gloc : ∀ᶠ v in 𝓝 (x s), gloc (x (g v)) = g v :=
        hg_at.tendsto (by rw [hg_left s hs]; exact hleft_loc)
      filter_upwards [h_mem_U, h_ev_gloc] with v hvU hv_left
      rw [← hv_left, hg_right v hvU]
    exact (hgloc_cd3.congr_of_eventuallyEq h_ev).contDiffWithinAt
  have hf_eq_yg : EqOn f (y ∘ g) U := by
    rintro u ⟨s, hs, rfl⟩; simp [Function.comp_apply, hg_left s hs, hgraph s hs]
  have hf3_on : ContDiffOn ℝ 3 f U := (hy3.comp hg_cd3 hg_mem).congr hf_eq_yg
  obtain ⟨halg, hblaschke⟩ := blaschke_graph_deriv_formulas hx3 hf3_on hx'_pos hW
    hx_ode hy_ode hgraph
  have hx'_cd2 : ContDiffOn ℝ 2 (deriv x) (Ioo a b) :=
    contDiffOn_deriv_of_isOpen isOpen_Ioo (m := 2) hx3
  have hx''_cd1 : ContDiffOn ℝ 1 (iteratedDeriv 2 x) (Ioo a b) := by
    have heq : iteratedDeriv 2 x = deriv (deriv x) := by
      ext s; rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    rw [heq]; exact contDiffOn_deriv_of_isOpen isOpen_Ioo (m := 1) hx'_cd2
  have hf3_formula : EqOn (iteratedDeriv 3 f)
      (fun u ↦ -3 * iteratedDeriv 2 x (g u) / (deriv x (g u)) ^ 5) U := by
    rintro u ⟨s, hs, rfl⟩; simp only [hg_left s hs]; exact (halg s hs).2.2
  have hf4_on : ContDiffOn ℝ 4 f U := by
    have hf3_cd1 : ContDiffOn ℝ 1 (iteratedDeriv 3 f) U := by
      have hnum : ContDiffOn ℝ 1 (fun u ↦ -3 * iteratedDeriv 2 x (g u)) U :=
        contDiffOn_const.mul (hx''_cd1.comp (hg_cd3.of_le (by norm_num)) hg_mem)
      have hden : ContDiffOn ℝ 1 (fun u ↦ (deriv x (g u)) ^ 5) U :=
        ((hx'_cd2.of_le (by norm_num)).comp (hg_cd3.of_le (by norm_num)) hg_mem).pow 5
      refine (hnum.div hden fun u hu ↦ pow_ne_zero 5 (hx'_pos (g u) (hg_mem u hu)).ne').congr
        hf3_formula
    have hf2_cd2 : ContDiffOn ℝ 2 (iteratedDeriv 2 f) U := by
      have heq : deriv (iteratedDeriv 2 f) = iteratedDeriv 3 f := by
        ext u; rw [iteratedDeriv_succ (n := 2)]
      have hf1_cd2 := contDiffOn_deriv_of_isOpen himg_open (m := 2) hf3_on
      have hf2_cd1 : ContDiffOn ℝ 1 (iteratedDeriv 2 f) U := by
        have heq2 : iteratedDeriv 2 f = deriv (deriv f) := by
          ext u; rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
        rw [heq2]; exact contDiffOn_deriv_of_isOpen himg_open (m := 1) hf1_cd2
      exact contDiffOn_of_deriv_of_isOpen himg_open (hf2_cd1.differentiableOn one_ne_zero)
        (by rwa [heq])
    have hf1_cd3 : ContDiffOn ℝ 3 (deriv f) U := by
      have heq : deriv (deriv f) = iteratedDeriv 2 f := by
        ext u; rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
      have hf1_cd2 := contDiffOn_deriv_of_isOpen himg_open (m := 2) hf3_on
      exact contDiffOn_of_deriv_of_isOpen himg_open
        ((hf1_cd2.of_le (by norm_num)).differentiableOn one_ne_zero) (by rwa [heq])
    exact contDiffOn_of_deriv_of_isOpen himg_open
      ((hf3_on.of_le (by norm_num)).differentiableOn one_ne_zero) hf1_cd3
  have hdg_formula : EqOn (deriv g) (fun u ↦ (iteratedDeriv 2 f u) ^ ((1 : ℝ) / 3)) U := by
    rintro u ⟨s, hs, rfl⟩
    have hx_pos := hx'_pos s hs
    have hx_ne : deriv x s ≠ 0 := hx_pos.ne'
    have hnhds := isOpen_Ioo.mem_nhds hs
    have hloc : g ∘ x =ᶠ[𝓝 s] id := by
      filter_upwards [hnhds] with t ht; exact hg_left t ht
    have hdg_at : HasDerivAt g (deriv g (x s)) (x s) :=
      (((hg_cd3.of_le (by norm_num)).differentiableOn one_ne_zero (x s)
        (mem_image_of_mem x hs)).differentiableAt
        (himg_open.mem_nhds (mem_image_of_mem x hs))).hasDerivAt
    have hdx_at : HasDerivAt x (deriv x s) s :=
      (((hx3.of_le (by norm_num)).differentiableOn
      one_ne_zero s hs).differentiableAt hnhds).hasDerivAt
    have hchain : deriv g (x s) * deriv x s = 1 := by
      have h1 := (hdg_at.comp s hdx_at).deriv
      rw [hloc.deriv_eq] at h1
      simpa [eq_comm] using h1
    dsimp only
    have hpos3 : 0 < (deriv x s) ^ 3 := pow_pos hx_pos 3
    rw [eq_div_of_mul_eq hx_ne hchain, (halg s hs).1, Real.div_rpow zero_le_one hpos3.le,
      Real.one_rpow, ← Real.rpow_natCast (deriv x s) 3, ← Real.rpow_mul hx_pos.le]
    norm_num
  have hf2_pos : ∀ u ∈ U, 0 < iteratedDeriv 2 f u := by
    rintro u ⟨s, hs, rfl⟩; exact (halg s hs).2.1
  have hf2_ne : ∀ u ∈ U, iteratedDeriv 2 f u ≠ 0 := fun u hu ↦ (hf2_pos u hu).ne'
  have hboot : ∀ m ≤ k, ContDiffOn ℝ (m + 4 : ℕ) f U ∧ ContDiffOn ℝ (m + 3 : ℕ) g U := by
    intro m
    induction m with
    | zero => intro _; exact ⟨hf4_on, hg_cd3⟩
    | succ m ih =>
      intro hm_le
      obtain ⟨hf_prev, hg_prev⟩ := ih (Nat.le_of_succ_le hm_le)
      have hf1_prev : ContDiffOn ℝ (m + 3 : ℕ) (deriv f) U :=
        contDiffOn_deriv_of_isOpen himg_open (m := m + 3) hf_prev
      have hf2_prev : ContDiffOn ℝ (m + 2 : ℕ) (iteratedDeriv 2 f) U := by
        have heq1 : iteratedDeriv 2 f = deriv (deriv f) := by
          ext u; rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
        rw [heq1]; exact contDiffOn_deriv_of_isOpen himg_open (m := m + 2) hf1_prev
      have hf3_prev : ContDiffOn ℝ (m + 1 : ℕ) (iteratedDeriv 3 f) U := by
        have heq1 : iteratedDeriv 3 f = deriv (iteratedDeriv 2 f) := by
          ext u; rw [iteratedDeriv_succ (n := 2)]
        rw [heq1]; exact contDiffOn_deriv_of_isOpen himg_open (m := m + 1) hf2_prev
      have hm1_le_k : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ k := Nat.cast_le.2 hm_le
      have hm1_le_m3 : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ((m + 3 : ℕ) : WithTop ℕ∞) :=
        Nat.cast_le.2 (by omega)
      have hm1_le_m2 : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) :=
        Nat.cast_le.2 (by omega)
      have hκg : ContDiffOn ℝ (m + 1 : ℕ) (κ ∘ g) U :=
        (hκ.of_le hm1_le_k).comp (hg_prev.of_le hm1_le_m3) hg_mem
      have hf2_m1 : ContDiffOn ℝ (m + 1 : ℕ) (iteratedDeriv 2 f) U :=
        hf2_prev.of_le hm1_le_m2
      have hf4_eq : EqOn (iteratedDeriv 4 f)
          (fun u ↦ 3 * (κ ∘ g) u * (iteratedDeriv 2 f u) ^ ((5 : ℝ) / 3) +
            (5 / 3) * (iteratedDeriv 3 f u) ^ 2 / iteratedDeriv 2 f u) U := by
        rintro u ⟨s, hs, rfl⟩
        simp only [Function.comp_apply, hg_left s hs]
        exact hblaschke hf4_on s hs
      have hf4_m1 : ContDiffOn ℝ (m + 1 : ℕ) (iteratedDeriv 4 f) U :=
        (((contDiffOn_const.mul hκg).mul
          (contDiffOn_rpow_const_of_pos hf2_m1 hf2_pos ((5 : ℝ) / 3))).add
          ((contDiffOn_const.mul (hf3_prev.pow 2)).div hf2_m1 hf2_ne)).congr hf4_eq
      have hf_next : ContDiffOn ℝ ((m + 1) + 4 : ℕ) f U :=
        contDiffOn_add_four_of_iteratedDeriv_four himg_open hf4_on hf4_m1
      have hf1_next : ContDiffOn ℝ (m + 4 : ℕ) (deriv f) U := by
        have hf_cast : ContDiffOn ℝ ((m + 4) + 1 : ℕ) f U := by
          have h5 : (((m + 1) + 4 : ℕ) : WithTop ℕ∞) = (((m + 4) + 1 : ℕ) : WithTop ℕ∞) :=
            congrArg Nat.cast (by ring)
          rwa [h5] at hf_next
        exact contDiffOn_deriv_of_isOpen himg_open (m := m + 4) hf_cast
      have hf2_next : ContDiffOn ℝ (m + 3 : ℕ) (iteratedDeriv 2 f) U := by
        have heq1 : iteratedDeriv 2 f = deriv (deriv f) := by
          ext u; rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
        rw [heq1]; exact contDiffOn_deriv_of_isOpen himg_open (m := m + 3) hf1_next
      have hdg_cd : ContDiffOn ℝ (m + 3 : ℕ) (deriv g) U :=
        (contDiffOn_rpow_const_of_pos hf2_next hf2_pos ((1 : ℝ) / 3)).congr hdg_formula
      have h1_le : ((1 : ℕ) : WithTop ℕ∞) ≤ ((m + 3 : ℕ) : WithTop ℕ∞) :=
        Nat.cast_le.2 (by omega)
      have hg_next : ContDiffOn ℝ ((m + 1) + 3 : ℕ) g U := by
        have hdeg : (((m + 1) + 3 : ℕ) : WithTop ℕ∞) = (((m + 3) + 1 : ℕ) : WithTop ℕ∞) :=
          congrArg Nat.cast (by ring)
        rw [hdeg]
        exact contDiffOn_of_deriv_of_isOpen himg_open
          ((hg_prev.of_le h1_le).differentiableOn one_ne_zero) hdg_cd
      exact ⟨hf_next, hg_next⟩
  exact (hboot k le_rfl).1

/-- **Proposition 5.4 ($C^3 \implies C^4$ case, line 1257):** when $k = 0$, the graphing function
$f$ is $C^4$ on $x((a, b))$. -/
theorem graphing_function_contDiffOn_four
    {a b : ℝ} {κ x y f : ℝ → ℝ}
    (hx3 : ContDiffOn ℝ 3 x (Ioo a b)) (hy3 : ContDiffOn ℝ 3 y (Ioo a b))
    (hx'_pos : ∀ s ∈ Ioo a b, 0 < deriv x s)
    (hW : ∀ s ∈ Ioo a b, deriv x s * iteratedDeriv 2 y s -
      iteratedDeriv 2 x s * deriv y s = 1)
    (hx_ode : ∀ s ∈ Ioo a b, iteratedDeriv 3 x s + κ s * deriv x s = 0)
    (hy_ode : ∀ s ∈ Ioo a b, iteratedDeriv 3 y s + κ s * deriv y s = 0)
    (hgraph : ∀ s ∈ Ioo a b, y s = f (x s))
    (hκ_cont : ContinuousOn κ (Ioo a b)) :
    ContDiffOn ℝ 4 f (x '' Ioo a b) :=
  graphing_function_contDiffOn_add_four hx3 hy3 hx'_pos hW hx_ode hy_ode hgraph
    (contDiffOn_zero.2 hκ_cont)

end RegularityBootstrap

end

end

end Papers.arxiv_2302_03809
