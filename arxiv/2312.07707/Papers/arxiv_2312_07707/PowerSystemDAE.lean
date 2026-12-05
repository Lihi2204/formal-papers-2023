module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Mei, Muhammad Nadeem, MirSaleh
   Bahavarnia, Ahmad F. Taha, "Learning for System Identification of NDAE-modeled Power
   Systems", arXiv:2312.07707 (v1), https://arxiv.org/abs/2312.07707v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2312_07707.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Signal Spaces and Index-1 Power System NDAE Reduction

This module develops the functional-analytic signal space API for $C^1_n([t_1, t_2])$ and
$C^1_n(\mathbb{R}_{\ge 0})$, canonical `ContDiffOn ℝ 1` equivalences, norm axioms and bounded
$C^1$ signal extension on $[0, +\infty)$, and the index-1 nonlinear differential-algebraic
equation (NDAE) reduction to a standard nonlinear ODE via the Implicit Function Theorem for
Sections 1 and 2 of Wenjie Mei, Muhammad Nadeem, MirSaleh Bahavarnia, and Ahmad F. Taha,
*Learning for System Identification of NDAE-modeled Power Systems* (`arXiv:2312.07707v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_07707.isC1OnInterval_iff_derivWithin` and
  `Papers.arxiv_2312_07707.isC1OnNonneg_iff_derivWithin`: characterizations of
  `IsC1OnInterval t₁ t₂ ψ` and `IsC1OnNonneg ψ` via `derivWithin` continuity.
* `Papers.arxiv_2312_07707.norm_toEuclideanLin_le`,
  `Papers.arxiv_2312_07707.norm_le_c1IntervalNorm`,
  `Papers.arxiv_2312_07707.c1IntervalNorm_eq_zero_iff`,
  `Papers.arxiv_2312_07707.c1IntervalNorm_add_le`, and
  `Papers.arxiv_2312_07707.c1IntervalNorm_smul`: Euclidean operator norm bound and norm axioms
  (positive definiteness, triangle inequality, and absolute homogeneity) for `c1IntervalNorm` on
  $C^1_n([t_1, t_2])$.
* `Papers.arxiv_2312_07707.exists_bounded_isC1OnNonneg_extension_of_isC1OnInterval`: smooth
  gluing extension of any finite-horizon signal $s \in C^1_n([r_1, r_2])$ ($0 \le r_1 < r_2$) to a
  uniformly bounded signal $s_{\mathrm{ext}} \in C^1_n(\mathbb{R}_{\ge 0})$.
* `Papers.arxiv_2312_07707.PowerSystemNDAE.exists_local_algebraic_solver_of_strictFDerivAt` and
  `Papers.arxiv_2312_07707.PowerSystemNDAE.isNDAESolutionOn_iff_isReducedNODESolutionOn`:
  local existence and uniqueness of $x_a = \ell(x_d)$ via Mathlib's `ImplicitFunctionData` and
  equivalence between the index-1 NDAE and the reduced nonlinear ODE.
* `Papers.arxiv_2312_07707.ndaeOutput_injective`,
  `Papers.arxiv_2312_07707.norm_sq_ndaeOutput`, and
  `Papers.arxiv_2312_07707.dataCollectionSet_nonempty`: output injectivity, Pythagorean norm
  identity, and nonemptiness of $N_{\eta, T}$.

## Source correspondence

* Section 1, Notation (`l4dc2024-sample.tex`, lines 103–113): `norm_toEuclideanLin_le`,
  `isC1OnInterval_iff_derivWithin`, `isC1OnNonneg_iff_derivWithin`, `norm_le_c1IntervalNorm`,
  `c1IntervalNorm_eq_zero_iff`, `c1IntervalNorm_add_le`, `c1IntervalNorm_smul`,
  `IsC1OnNonneg.isC1OnInterval`, `exists_bounded_isC1OnNonneg_extension_of_isC1OnInterval`.
* Section 2 (`\label{sec:problem_state}`,
  lines 169–202): `toEuclideanLin_descriptorMatrix`,
  `PowerSystemNDAE.isNDAESolutionOn_iff_descriptorMatrix_deriv`,
  `PowerSystemNDAE.isAlgebraicSolver_explicitAlgebraicSolver`,
  `PowerSystemNDAE.eq_explicitAlgebraicSolver_of_tildeG_eq_zero`,
  `PowerSystemNDAE.exists_local_algebraic_solver_of_strictFDerivAt`,
  `PowerSystemNDAE.exists_local_algebraic_solver_of_contDiffAt_g`,
  `PowerSystemNDAE.isNDAESolutionOn_iff_isReducedNODESolutionOn`, `ndaeOutput_injective`,
  `norm_sq_ndaeOutput`, `dataCollectionSet_nonempty`.
-/

public section

namespace Papers.arxiv_2312_07707

open Filter Matrix Set Topology

/-! ### Section 1: Euclidean Operator Norm and $C^1_n$ Signal Spaces -/

/-- The Euclidean norm of `Matrix.toEuclideanLin M x` is bounded by the induced Euclidean operator
norm of `M` times `‖x‖`. -/
theorem norm_toEuclideanLin_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin M x‖ ≤ ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ * ‖x‖ :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm x

/-- Characterization of $C^1_n([t_1, t_2])$ in terms of continuity, differentiability, and
continuous interval derivative on $[t_1, t_2]$. -/
theorem isC1OnInterval_iff_derivWithin {n : ℕ} {t₁ t₂ : ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsC1OnInterval t₁ t₂ ψ ↔
      t₁ < t₂ ∧ ContinuousOn ψ (Set.Icc t₁ t₂) ∧ DifferentiableOn ℝ ψ (Set.Icc t₁ t₂) ∧
        ContinuousOn (fun r ↦ derivWithin ψ (Set.Icc t₁ t₂) r) (Set.Icc t₁ t₂) := by
  rw [isC1OnInterval_iff]
  refine ⟨fun ⟨hlt, h⟩ ↦ ?_, fun ⟨hlt, _, hd, hc'⟩ ↦
    ⟨hlt, (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlt)).mpr ⟨hd, hc'⟩⟩⟩
  obtain ⟨hd, hc'⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlt)).mp h
  exact ⟨hlt, hd.continuousOn, hd, hc'⟩

/-- Characterization of $C^1_n(\mathbb{R}_{\ge 0})$ in terms of continuity, differentiability, and
continuous derivative on $[0, +\infty)$. -/
theorem isC1OnNonneg_iff_derivWithin {n : ℕ} {ψ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsC1OnNonneg ψ ↔
      ContinuousOn ψ (Set.Ici 0) ∧ DifferentiableOn ℝ ψ (Set.Ici 0) ∧
        ContinuousOn (fun r ↦ derivWithin ψ (Set.Ici 0) r) (Set.Ici 0) := by
  rw [isC1OnNonneg_iff, contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  exact ⟨fun ⟨hd, hc'⟩ ↦ ⟨hd.continuousOn, hd, hc'⟩, fun ⟨_, hd, hc'⟩ ↦ ⟨hd, hc'⟩⟩

/-- For $\psi \in C^1_n([t_1, t_2])$, the image of $[t_1, t_2]$ under $r \mapsto \|\psi(r)\|$ is
bounded above by compactness. -/
theorem bddAbove_image_norm_of_isC1OnInterval {n : ℕ} {t₁ t₂ : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} (hψ : IsC1OnInterval t₁ t₂ ψ) :
    BddAbove ((fun r ↦ ‖ψ r‖) '' Set.Icc t₁ t₂) :=
  (isCompact_Icc.image_of_continuousOn (isC1OnInterval_iff_derivWithin.mp hψ).2.1.norm).bddAbove

/-- For $\psi \in C^1_n([t_1, t_2])$, the image of $[t_1, t_2]$ under the norm of the interval
derivative is bounded above by compactness. -/
theorem bddAbove_image_norm_derivWithin_of_isC1OnInterval {n : ℕ} {t₁ t₂ : ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} (hψ : IsC1OnInterval t₁ t₂ ψ) :
    BddAbove ((fun r ↦ ‖derivWithin ψ (Set.Icc t₁ t₂) r‖) '' Set.Icc t₁ t₂) :=
  (isCompact_Icc.image_of_continuousOn
    (isC1OnInterval_iff_derivWithin.mp hψ).2.2.2.norm).bddAbove

/-- Pointwise bound of $\|\psi(r)\|$ on $[t_1, t_2]$ by the supremum over $[t_1, t_2]$. -/
theorem norm_le_sSup_of_mem_Icc {n : ℕ} {t₁ t₂ : ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hψ : IsC1OnInterval t₁ t₂ ψ) {r : ℝ} (hr : r ∈ Set.Icc t₁ t₂) :
    ‖ψ r‖ ≤ sSup ((fun s ↦ ‖ψ s‖) '' Set.Icc t₁ t₂) :=
  le_csSup (bddAbove_image_norm_of_isC1OnInterval hψ) (Set.mem_image_of_mem _ hr)

/-- Pointwise bound of the derivative norm on $[t_1, t_2]$ by its supremum over $[t_1, t_2]$. -/
theorem norm_derivWithin_le_sSup_of_mem_Icc {n : ℕ} {t₁ t₂ : ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hψ : IsC1OnInterval t₁ t₂ ψ) {r : ℝ} (hr : r ∈ Set.Icc t₁ t₂) :
    ‖derivWithin ψ (Set.Icc t₁ t₂) r‖ ≤
      sSup ((fun s ↦ ‖derivWithin ψ (Set.Icc t₁ t₂) s‖) '' Set.Icc t₁ t₂) :=
  le_csSup (bddAbove_image_norm_derivWithin_of_isC1OnInterval hψ) (Set.mem_image_of_mem _ hr)

private theorem sSup_image_norm_nonneg {n : ℕ} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (ψ : ℝ → EuclideanSpace ℝ (Fin n)) : 0 ≤ sSup ((fun r ↦ ‖ψ r‖) '' Set.Icc t₁ t₂) :=
  Real.sSup_nonneg' ⟨‖ψ t₁‖, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hle), norm_nonneg _⟩

private theorem sSup_image_norm_derivWithin_nonneg {n : ℕ} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (ψ : ℝ → EuclideanSpace ℝ (Fin n)) :
    0 ≤ sSup ((fun r ↦ ‖derivWithin ψ (Set.Icc t₁ t₂) r‖) '' Set.Icc t₁ t₂) :=
  Real.sSup_nonneg' ⟨‖derivWithin ψ (Set.Icc t₁ t₂) t₁‖,
    Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hle), norm_nonneg _⟩

/-- Every point value `‖ψ r‖` on $[t_1, t_2]$ is bounded by `c1IntervalNorm t₁ t₂ ψ`. -/
theorem norm_le_c1IntervalNorm {n : ℕ} {t₁ t₂ : ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hψ : IsC1OnInterval t₁ t₂ ψ) {r : ℝ} (hr : r ∈ Set.Icc t₁ t₂) :
    ‖ψ r‖ ≤ c1IntervalNorm t₁ t₂ ψ := by
  have h1 := norm_le_sSup_of_mem_Icc hψ hr
  have h2 := sSup_image_norm_derivWithin_nonneg (isC1OnInterval_iff.mp hψ).1.le ψ
  rw [c1IntervalNorm_def]; linarith

/-- Every derivative value `‖derivWithin ψ (Set.Icc t₁ t₂) r‖` on $[t_1, t_2]$ is bounded by
`c1IntervalNorm t₁ t₂ ψ`. -/
theorem norm_derivWithin_le_c1IntervalNorm {n : ℕ} {t₁ t₂ : ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hψ : IsC1OnInterval t₁ t₂ ψ) {r : ℝ} (hr : r ∈ Set.Icc t₁ t₂) :
    ‖derivWithin ψ (Set.Icc t₁ t₂) r‖ ≤ c1IntervalNorm t₁ t₂ ψ := by
  have h2 := norm_derivWithin_le_sSup_of_mem_Icc hψ hr
  have h1 := sSup_image_norm_nonneg (isC1OnInterval_iff.mp hψ).1.le ψ
  rw [c1IntervalNorm_def]; linarith

/-- The $C^1$ interval norm `c1IntervalNorm t₁ t₂ ψ` is non-negative whenever $t_1 \le t_2$. -/
theorem c1IntervalNorm_nonneg {n : ℕ} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (ψ : ℝ → EuclideanSpace ℝ (Fin n)) : 0 ≤ c1IntervalNorm t₁ t₂ ψ := by
  rw [c1IntervalNorm_def]
  exact add_nonneg (sSup_image_norm_nonneg hle ψ) (sSup_image_norm_derivWithin_nonneg hle ψ)

private theorem image_const_eq_singleton {α β : Type*} {s : Set α} (hs : s.Nonempty) (b : β) :
    (fun _ ↦ b) '' s = {b} := by
  ext y; rcases hs with ⟨x, hx⟩; simp only [Set.mem_image, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨x, hx, h.symm⟩⟩

private theorem sSup_mul_image_of_nonneg {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S)
    {a : ℝ} (ha : 0 ≤ a) : sSup ((fun x ↦ a * x) '' S) = a * sSup S := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have himg : ((fun x : ℝ ↦ (0 : ℝ) * x) '' S) = {0} := by
      simpa only [zero_mul] using image_const_eq_singleton hne (0 : ℝ)
    rw [himg, csSup_singleton, zero_mul]
  · refine le_antisymm (csSup_le (hne.image _) ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hbdd hx) ha_pos.le
    · rw [← le_div_iff₀' ha_pos]
      rcases hbdd with ⟨B, hB⟩
      have hbm : BddAbove ((fun x ↦ a * x) '' S) :=
        ⟨a * B, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hB hx) ha_pos.le⟩
      exact csSup_le hne fun x hx ↦
        (le_div_iff₀' ha_pos).mpr (le_csSup hbm (Set.mem_image_of_mem _ hx))

/-- A constant function belongs to $C^1_n([t_1, t_2])$ when $t_1 < t_2$. -/
theorem isC1OnInterval_const {n : ℕ} {t₁ t₂ : ℝ} (hlt : t₁ < t₂) (c : EuclideanSpace ℝ (Fin n)) :
    IsC1OnInterval t₁ t₂ (fun _ ↦ c) := by
  rw [isC1OnInterval_iff]
  exact ⟨hlt, contDiffOn_const⟩

/-- The $C^1_n([t_1, t_2])$ norm of a constant signal $r \mapsto c$ on $[t_1, t_2]$ ($t_1 < t_2$)
equals $\|c\|$. -/
@[simp] theorem c1IntervalNorm_const {n : ℕ} {t₁ t₂ : ℝ} (hlt : t₁ < t₂)
    (c : EuclideanSpace ℝ (Fin n)) : c1IntervalNorm t₁ t₂ (fun _ ↦ c) = ‖c‖ := by
  have hne : (Set.Icc t₁ t₂).Nonempty := Set.nonempty_Icc.mpr hlt.le
  rw [c1IntervalNorm_def]
  simp [image_const_eq_singleton hne ‖c‖, image_const_eq_singleton hne (0 : ℝ)]

/-- The $C^1_n([t_1, t_2])$ norm of the zero signal on $[t_1, t_2]$ ($t_1 < t_2$) is zero. -/
theorem c1IntervalNorm_zero {n : ℕ} {t₁ t₂ : ℝ} (hlt : t₁ < t₂) :
    c1IntervalNorm t₁ t₂ (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin n))) = 0 := by
  simpa using c1IntervalNorm_const hlt (0 : EuclideanSpace ℝ (Fin n))

/-- Positive definiteness of the $C^1_n([t_1, t_2])$ norm: for $\psi \in C^1_n([t_1, t_2])$,
$\|\psi\|_{[t_1, t_2]} = 0$ if and only if $\psi(r) = 0$ for all $r \in [t_1, t_2]$. -/
theorem c1IntervalNorm_eq_zero_iff {n : ℕ} {t₁ t₂ : ℝ} {ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hψ : IsC1OnInterval t₁ t₂ ψ) :
    c1IntervalNorm t₁ t₂ ψ = 0 ↔ ∀ r ∈ Set.Icc t₁ t₂, ψ r = 0 := by
  refine ⟨fun hzero r hr ↦ norm_le_zero_iff.mp (hzero ▸ norm_le_c1IntervalNorm hψ hr), fun hz ↦ ?_⟩
  have hne : (Set.Icc t₁ t₂).Nonempty := Set.nonempty_Icc.mpr (isC1OnInterval_iff.mp hψ).1.le
  have himg1 : ((fun r ↦ ‖ψ r‖) '' Set.Icc t₁ t₂) = {0} := by
    rw [← image_const_eq_singleton hne (0 : ℝ)]
    exact Set.image_congr fun r hr ↦ by rw [hz r hr, norm_zero]
  have himg2 : ((fun r ↦ ‖derivWithin ψ (Set.Icc t₁ t₂) r‖) '' Set.Icc t₁ t₂) = {0} := by
    rw [← image_const_eq_singleton hne (0 : ℝ)]
    refine Set.image_congr fun r hr ↦ ?_
    have hcongr : Set.EqOn ψ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) (Set.Icc t₁ t₂) := hz
    rw [derivWithin_congr hcongr (hz r hr)]; simp
  rw [c1IntervalNorm_def, himg1, himg2]; simp

/-- Closure of $C^1_n([t_1, t_2])$ under pointwise vector addition. -/
theorem IsC1OnInterval.add {n : ℕ} {t₁ t₂ : ℝ} {ψ φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hψ : IsC1OnInterval t₁ t₂ ψ) (hφ : IsC1OnInterval t₁ t₂ φ) :
    IsC1OnInterval t₁ t₂ (ψ + φ) := by
  rw [isC1OnInterval_iff] at hψ hφ ⊢; exact ⟨hψ.1, hψ.2.add hφ.2⟩

/-- Closure of $C^1_n([t_1, t_2])$ under real scalar multiplication. -/
theorem IsC1OnInterval.smul {n : ℕ} {t₁ t₂ : ℝ} (c : ℝ) {ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hψ : IsC1OnInterval t₁ t₂ ψ) : IsC1OnInterval t₁ t₂ (c • ψ) := by
  rw [isC1OnInterval_iff] at hψ ⊢; exact ⟨hψ.1, contDiffOn_const.smul hψ.2⟩

/-- Triangle inequality for the $C^1_n([t_1, t_2])$ norm:
$\|\psi + \varphi\|_{[t_1, t_2]} \le \|\psi\|_{[t_1, t_2]} + \|\varphi\|_{[t_1, t_2]}$. -/
theorem c1IntervalNorm_add_le {n : ℕ} {t₁ t₂ : ℝ} {ψ φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hψ : IsC1OnInterval t₁ t₂ ψ) (hφ : IsC1OnInterval t₁ t₂ φ) :
    c1IntervalNorm t₁ t₂ (ψ + φ) ≤ c1IntervalNorm t₁ t₂ ψ + c1IntervalNorm t₁ t₂ φ := by
  have hψ' := isC1OnInterval_iff_derivWithin.mp hψ
  have hφ' := isC1OnInterval_iff_derivWithin.mp hφ
  have hne : (Set.Icc t₁ t₂).Nonempty := Set.nonempty_Icc.mpr hψ'.1.le
  have hsup1 : sSup ((fun r ↦ ‖(ψ + φ) r‖) '' Set.Icc t₁ t₂) ≤
      sSup ((fun r ↦ ‖ψ r‖) '' Set.Icc t₁ t₂) + sSup ((fun r ↦ ‖φ r‖) '' Set.Icc t₁ t₂) := by
    refine csSup_le (hne.image _) ?_; rintro _ ⟨r, hr, rfl⟩
    exact (norm_add_le (ψ r) (φ r)).trans
      (add_le_add (norm_le_sSup_of_mem_Icc hψ hr) (norm_le_sSup_of_mem_Icc hφ hr))
  have hsup2 : sSup ((fun r ↦ ‖derivWithin (ψ + φ) (Set.Icc t₁ t₂) r‖) '' Set.Icc t₁ t₂) ≤
      sSup ((fun r ↦ ‖derivWithin ψ (Set.Icc t₁ t₂) r‖) '' Set.Icc t₁ t₂) +
        sSup ((fun r ↦ ‖derivWithin φ (Set.Icc t₁ t₂) r‖) '' Set.Icc t₁ t₂) := by
    refine csSup_le (hne.image _) ?_; rintro _ ⟨r, hr, rfl⟩; dsimp only
    have hderiv : derivWithin (ψ + φ) (Set.Icc t₁ t₂) r =
        derivWithin ψ (Set.Icc t₁ t₂) r + derivWithin φ (Set.Icc t₁ t₂) r :=
      (((hψ'.2.2.1 r hr).hasDerivWithinAt).add ((hφ'.2.2.1 r hr).hasDerivWithinAt)).derivWithin
        (uniqueDiffOn_Icc hψ'.1 r hr)
    rw [hderiv]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_derivWithin_le_sSup_of_mem_Icc hψ hr) (norm_derivWithin_le_sSup_of_mem_Icc hφ hr))
  rw [c1IntervalNorm_def, c1IntervalNorm_def, c1IntervalNorm_def]; linarith

/-- Absolute homogeneity of the $C^1_n([t_1, t_2])$ norm:
$\|c \cdot \psi\|_{[t_1, t_2]} = |c|\,\|\psi\|_{[t_1, t_2]}$. -/
theorem c1IntervalNorm_smul {n : ℕ} {t₁ t₂ : ℝ} (c : ℝ) {ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hψ : IsC1OnInterval t₁ t₂ ψ) :
    c1IntervalNorm t₁ t₂ (c • ψ) = |c| * c1IntervalNorm t₁ t₂ ψ := by
  have hψ' := isC1OnInterval_iff_derivWithin.mp hψ
  have hne : (Set.Icc t₁ t₂).Nonempty := Set.nonempty_Icc.mpr hψ'.1.le
  have himg1 : ((fun r ↦ ‖(c • ψ) r‖) '' Set.Icc t₁ t₂) =
      (fun x ↦ |c| * x) '' ((fun r ↦ ‖ψ r‖) '' Set.Icc t₁ t₂) := by
    rw [← Set.image_comp]; refine Set.image_congr fun r _ ↦ by simp [norm_smul, Real.norm_eq_abs]
  have himg2 : ((fun r ↦ ‖derivWithin (c • ψ) (Set.Icc t₁ t₂) r‖) '' Set.Icc t₁ t₂) =
      (fun x ↦ |c| * x) '' ((fun r ↦ ‖derivWithin ψ (Set.Icc t₁ t₂) r‖) '' Set.Icc t₁ t₂) := by
    rw [← Set.image_comp]; refine Set.image_congr fun r hr ↦ ?_
    have hderiv : derivWithin (c • ψ) (Set.Icc t₁ t₂) r = c • derivWithin ψ (Set.Icc t₁ t₂) r :=
      (((hψ'.2.2.1 r hr).hasDerivWithinAt).const_smul c).derivWithin (uniqueDiffOn_Icc hψ'.1 r hr)
    simp [hderiv, norm_smul, Real.norm_eq_abs]
  rw [c1IntervalNorm_def, c1IntervalNorm_def, himg1, himg2,
    sSup_mul_image_of_nonneg (hne.image _) (bddAbove_image_norm_of_isC1OnInterval hψ)
      (abs_nonneg c),
    sSup_mul_image_of_nonneg (hne.image _) (bddAbove_image_norm_derivWithin_of_isC1OnInterval hψ)
      (abs_nonneg c), mul_add]

/-- Any signal in $C^1_n(\mathbb{R}_{\ge 0})$ restricts to $C^1_n([t_1, t_2])$ when
$0 \le t_1 < t_2$. -/
theorem IsC1OnNonneg.isC1OnInterval {n : ℕ} {ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hψ : IsC1OnNonneg ψ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hlt : t₁ < t₂) :
    IsC1OnInterval t₁ t₂ ψ := by
  rw [isC1OnNonneg_iff] at hψ; rw [isC1OnInterval_iff]
  exact ⟨hlt, hψ.mono fun _ hr ↦ le_trans ht₁ hr.1⟩

/-- Closure of $C^1_n(\mathbb{R}_{\ge 0})$ under pointwise vector addition. -/
theorem IsC1OnNonneg.add {n : ℕ} {ψ φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hψ : IsC1OnNonneg ψ) (hφ : IsC1OnNonneg φ) : IsC1OnNonneg (ψ + φ) := by
  rw [isC1OnNonneg_iff] at hψ hφ ⊢; exact hψ.add hφ

/-- Closure of $C^1_n(\mathbb{R}_{\ge 0})$ under real scalar multiplication. -/
theorem IsC1OnNonneg.smul {n : ℕ} (c : ℝ) {ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hψ : IsC1OnNonneg ψ) : IsC1OnNonneg (c • ψ) := by
  rw [isC1OnNonneg_iff] at hψ ⊢; exact contDiffOn_const.smul hψ

/-- A globally differentiable signal $\psi : \mathbb{R} \to \mathbb{R}^n$ with continuous
derivative $\psi'$ belongs to $C^1_n(\mathbb{R}_{\ge 0})$. -/
theorem isC1OnNonneg_of_hasDerivAt {n : ℕ} {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin n)}
    (hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t) (hcont : Continuous ψ') : IsC1OnNonneg ψ := by
  have hdiff : Differentiable ℝ ψ := fun t ↦ (hderiv t).differentiableAt
  rw [isC1OnNonneg_iff_derivWithin]
  refine ⟨hdiff.continuous.continuousOn, hdiff.differentiableOn, ?_⟩
  exact hcont.continuousOn.congr fun r hr ↦
    (hderiv r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)

/-- Any constant vector signal belongs to $C^1_n(\mathbb{R}_{\ge 0})$. -/
theorem isC1OnNonneg_const {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    IsC1OnNonneg (fun _ : ℝ ↦ c) :=
  isC1OnNonneg_of_hasDerivAt (fun t ↦ hasDerivAt_const t c) continuous_const

/-- The zero signal belongs to $C^1_n(\mathbb{R}_{\ge 0})$. -/
theorem isC1OnNonneg_zero (n : ℕ) : IsC1OnNonneg (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin n))) :=
  isC1OnNonneg_const 0

/-- Every signal $s \in C^1_n([r_1, r_2])$ on a compact subinterval $[r_1, r_2] \subseteq
[0, +\infty)$ ($0 \le r_1 < r_2$) admits a $C^1$ extension $s_{\mathrm{ext}} \in
C^1_n(\mathbb{R}_{\ge 0})$ that is uniformly bounded on $[0, +\infty)$ and coincides with $s$ on
$[r_1, r_2]$. -/
theorem exists_bounded_isC1OnNonneg_extension_of_isC1OnInterval {n : ℕ} {r₁ r₂ : ℝ}
    {s : ℝ → EuclideanSpace ℝ (Fin n)} (hr₁ : 0 ≤ r₁) (hs : IsC1OnInterval r₁ r₂ s) :
    ∃ sExt : ℝ → EuclideanSpace ℝ (Fin n),
      IsC1OnNonneg sExt ∧ (∃ B_s : ℝ, ∀ t ≥ 0, ‖sExt t‖ ≤ B_s) ∧
        ∀ t ∈ Set.Icc r₁ r₂, sExt t = s t := by
  obtain ⟨hlt, _, hdiff, hcont_deriv⟩ := isC1OnInterval_iff_derivWithin.mp hs
  let v₁ : EuclideanSpace ℝ (Fin n) := derivWithin s (Set.Icc r₁ r₂) r₁
  let v₂ : EuclideanSpace ℝ (Fin n) := derivWithin s (Set.Icc r₁ r₂) r₂
  let sLeft : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ s r₁ + (t - r₁) • v₁
  let sRight : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ s r₂ + Real.sin (t - r₂) • v₂
  let sExt : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ if t < r₁ then sLeft t else if r₂ < t then sRight t else s t
  let dRight : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ Real.cos (t - r₂) • v₂
  let dExt : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ if t < r₁ then v₁ else if r₂ < t then dRight t else derivWithin s (Set.Icc r₁ r₂) t
  have hEqIcc : ∀ t ∈ Set.Icc r₁ r₂, sExt t = s t := fun t ht ↦ by
    simp only [sExt, not_lt.mpr ht.1, not_lt.mpr ht.2, ↓reduceIte]
  have hEqLeft : Set.EqOn sExt sLeft (Set.Iic r₁) := fun t (ht : t ≤ r₁) ↦ by
    rcases ht.lt_or_eq with h | h; · simp [sExt, h]
    · subst t; simp [sExt, sLeft, not_lt.mpr hlt.le]
  have hEqRight : Set.EqOn sExt sRight (Set.Ici r₂) := fun t (ht : r₂ ≤ t) ↦ by
    rcases ht.eq_or_lt with h | h
    · subst t; simp [sExt, sRight, not_lt.mpr hlt.le]
    · simp [sExt, not_lt.mpr (hlt.le.trans ht), h]
  have hdEqIcc : Set.EqOn dExt (fun t ↦ derivWithin s (Set.Icc r₁ r₂) t) (Set.Icc r₁ r₂) :=
    fun t ht ↦ by simp only [dExt, not_lt.mpr ht.1, not_lt.mpr ht.2, ↓reduceIte]
  have hdEqLeft : Set.EqOn dExt (fun _ ↦ v₁) (Set.Iic r₁) := fun t (ht : t ≤ r₁) ↦ by
    rcases ht.lt_or_eq with h | h; · simp [dExt, h]
    · subst t; simp [dExt, not_lt.mpr hlt.le, v₁]
  have hdEqRight : Set.EqOn dExt dRight (Set.Ici r₂) := fun t (ht : r₂ ≤ t) ↦ by
    rcases ht.eq_or_lt with h | h
    · subst t; simp [dExt, dRight, not_lt.mpr hlt.le, v₂]
    · simp [dExt, not_lt.mpr (hlt.le.trans ht), h]
  have hderivLeft : ∀ t : ℝ, HasDerivAt sLeft v₁ t := fun t ↦
    ((((hasDerivAt_id' t).sub_const r₁).smul_const v₁).congr_deriv (one_smul ℝ v₁)).const_add
      (s r₁)
  have hderivRight : ∀ t : ℝ, HasDerivAt sRight (dRight t) t := fun t ↦
    ((((hasDerivAt_id' t).sub_const r₂).sin.smul_const v₂).congr_deriv
      (by simp [dRight])).const_add (s r₂)
  have hunion1 : Set.Iic r₁ ∪ Set.Icc r₁ r₂ = Set.Iic r₂ := by
    ext τ; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun h ↦ h.elim (fun hle ↦ hle.trans hlt.le) And.right,
      fun hle ↦ (le_total τ r₁).imp id fun hge ↦ ⟨hge, hle⟩⟩
  have hunion2 : Set.Icc r₁ r₂ ∪ Set.Ici r₂ = Set.Ici r₁ := by
    ext τ; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun h ↦ h.elim And.left fun hge ↦ hlt.le.trans hge,
      fun hge ↦ (le_total τ r₂).imp (fun hle ↦ ⟨hge, hle⟩) id⟩
  have hr1_mem : r₁ ∈ Set.Icc r₁ r₂ := Set.left_mem_Icc.mpr hlt.le
  have hr2_mem : r₂ ∈ Set.Icc r₁ r₂ := Set.right_mem_Icc.mpr hlt.le
  have hderivExt : ∀ t : ℝ, HasDerivAt sExt (dExt t) t := fun t ↦ by
    rcases lt_trichotomy t r₁ with ht1 | hteq | ht1
    · have hev : sExt =ᶠ[𝓝 t] sLeft :=
        Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds ht1) fun τ (hτ : τ < r₁) ↦ hEqLeft hτ.le
      rw [show dExt t = v₁ by simp [dExt, ht1]]; exact (hderivLeft t).congr_of_eventuallyEq hev
    · subst t
      have hd1 := (hderivLeft r₁).hasDerivWithinAt.congr hEqLeft (hEqLeft le_rfl)
      have hd2 := ((hdiff r₁ hr1_mem).hasDerivWithinAt).congr hEqIcc (hEqIcc r₁ hr1_mem)
      rw [hdEqIcc hr1_mem]; exact (hd1.union hd2).hasDerivAt (hunion1 ▸ Iic_mem_nhds hlt)
    · rcases lt_trichotomy t r₂ with ht2 | hteq | ht2
      · have ht_mem : t ∈ Set.Icc r₁ r₂ := ⟨ht1.le, ht2.le⟩
        have hd := ((hdiff t ht_mem).hasDerivWithinAt).congr hEqIcc (hEqIcc t ht_mem)
        rw [hdEqIcc ht_mem]; exact hd.hasDerivAt (Icc_mem_nhds ht1 ht2)
      · subst t
        have hd1 := ((hdiff r₂ hr2_mem).hasDerivWithinAt).congr hEqIcc (hEqIcc r₂ hr2_mem)
        have hdR : dRight r₂ = v₂ := by simp [dRight]
        have hd2 := ((hdR ▸ hderivRight r₂).hasDerivWithinAt).congr hEqRight (hEqRight le_rfl)
        rw [hdEqIcc hr2_mem]; exact (hd1.union hd2).hasDerivAt (hunion2 ▸ Ici_mem_nhds hlt)
      · have hev : sExt =ᶠ[𝓝 t] sRight := Filter.eventuallyEq_of_mem
          (isOpen_Ioi.mem_nhds ht2) fun τ (hτ : r₂ < τ) ↦ hEqRight hτ.le
        rw [hdEqRight ht2.le]; exact (hderivRight t).congr_of_eventuallyEq hev
  have hcont_dRight : Continuous dRight :=
    (Real.continuous_cos.comp (continuous_id.sub continuous_const)).smul continuous_const
  have hcont_dExt : Continuous dExt := by
    rw [continuous_iff_continuousAt]; intro t
    rcases lt_trichotomy t r₁ with ht1 | hteq | ht1
    · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem
        (isOpen_Iio.mem_nhds ht1) fun τ (hτ : τ < r₁) ↦ hdEqLeft hτ.le).symm
    · subst t
      have hc1 := continuousWithinAt_const.congr hdEqLeft (hdEqLeft le_rfl)
      have hc2 := (hcont_deriv r₁ hr1_mem).congr hdEqIcc (hdEqIcc hr1_mem)
      exact (hc1.union hc2).continuousAt (hunion1 ▸ Iic_mem_nhds hlt)
    · rcases lt_trichotomy t r₂ with ht2 | hteq | ht2
      · have ht_mem : t ∈ Set.Icc r₁ r₂ := ⟨ht1.le, ht2.le⟩
        exact ((hcont_deriv t ht_mem).congr hdEqIcc (hdEqIcc ht_mem)).continuousAt
          (Icc_mem_nhds ht1 ht2)
      · subst t
        have hc1 := (hcont_deriv r₂ hr2_mem).congr hdEqIcc (hdEqIcc hr2_mem)
        have hc2 := hcont_dRight.continuousWithinAt.congr hdEqRight (hdEqRight le_rfl)
        exact (hc1.union hc2).continuousAt (hunion2 ▸ Ici_mem_nhds hlt)
      · exact hcont_dRight.continuousAt.congr (Filter.eventuallyEq_of_mem
          (isOpen_Ioi.mem_nhds ht2) fun τ (hτ : r₂ < τ) ↦ hdEqRight hτ.le).symm
  refine ⟨sExt, isC1OnNonneg_of_hasDerivAt hderivExt hcont_dExt,
    ⟨c1IntervalNorm r₁ r₂ s + r₁ * ‖v₁‖, fun t ht0 ↦ ?_⟩, hEqIcc⟩
  have hnonneg_r1 : 0 ≤ r₁ * ‖v₁‖ := mul_nonneg hr₁ (norm_nonneg v₁)
  by_cases ht1 : t < r₁
  · simp only [sExt, sLeft, ht1, ↓reduceIte]
    have htri : ‖s r₁ + (t - r₁) • v₁‖ ≤ ‖s r₁‖ + |t - r₁| * ‖v₁‖ := by
      simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (s r₁) ((t - r₁) • v₁)
    have habs : |t - r₁| ≤ r₁ := by rw [abs_of_neg (sub_neg.mpr ht1)]; linarith
    have hmul : |t - r₁| * ‖v₁‖ ≤ r₁ * ‖v₁‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg v₁)
    linarith [norm_le_c1IntervalNorm hs hr1_mem]
  · by_cases ht2 : r₂ < t
    · simp only [sExt, sRight, ht1, ht2, ↓reduceIte]
      have htri : ‖s r₂ + Real.sin (t - r₂) • v₂‖ ≤ ‖s r₂‖ + |Real.sin (t - r₂)| * ‖v₂‖ := by
        simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (s r₂) (Real.sin (t - r₂) • v₂)
      have hsin : |Real.sin (t - r₂)| * ‖v₂‖ ≤ 1 * ‖v₂‖ :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (t - r₂)) (norm_nonneg v₂)
      rw [c1IntervalNorm_def]
      linarith [norm_le_sSup_of_mem_Icc hs hr2_mem,
        norm_derivWithin_le_sSup_of_mem_Icc hs hr2_mem]
    · have ht_mem : t ∈ Set.Icc r₁ r₂ := ⟨not_lt.mp ht1, not_lt.mp ht2⟩
      rw [hEqIcc t ht_mem]; linarith [norm_le_c1IntervalNorm hs ht_mem]

/-! ### Section 2: Power System NDAE Reduction and Output Collection -/

/-- Because $E_d = I_{n_d}$, the linear operator associated with `descriptorMatrix n_d` acts as
the identity on $\mathbb{R}^{n_d}$. -/
theorem toEuclideanLin_descriptorMatrix {n_d : ℕ} (x_d : EuclideanSpace ℝ (Fin n_d)) :
    Matrix.toEuclideanLin (descriptorMatrix n_d) x_d = x_d := by
  rw [descriptorMatrix_eq_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

namespace PowerSystemNDAE

variable {n_d n_a m n_f n_g : ℕ} (sys : PowerSystemNDAE n_d n_a m n_f n_g)

/-- Under $g(0, 0) = 0$, the algebraic map vanishes at the origin: $\tilde{g}(0, 0) = 0$. -/
theorem tildeG_zero_zero (hg : sys.g 0 0 = 0) : sys.tildeG 0 0 = 0 := by simp [tildeG_apply, hg]

/-- Under $g(0, 0) = 0$, the origin $(0, 0)$ lies on the algebraic manifold $M$. -/
theorem zero_mem_algebraicManifold (hg : sys.g 0 0 = 0) :
    ((0 : EuclideanSpace ℝ (Fin n_d)), (0 : EuclideanSpace ℝ (Fin n_a))) ∈
      sys.algebraicManifold := by
  rw [mem_algebraicManifold_iff]; exact sys.tildeG_zero_zero hg

/-- Under $f(0, 0) = 0$, evaluating $\tilde{f}$ at $(0, 0, 0)$ leaves $w_0 h$. -/
theorem tildeF_zero_zero_eq_smul_h (hf : sys.f 0 0 = 0) :
    sys.tildeF 0 0 0 = sys.w0 • sys.h := by simp [tildeF_apply, hf]

/-- Under $f(0, 0) = 0$ and $w_0 = 0$, $\tilde{f}(0, 0, 0) = 0$. -/
theorem tildeF_zero_zero_zero_of_w0_zero (hf : sys.f 0 0 = 0) (hw : sys.w0 = 0) :
    sys.tildeF 0 0 0 = 0 := by simp [tildeF_apply, hf, hw]

/-- Every NDAE solution trajectory stays within the algebraic manifold $M$ for all $t \in S$. -/
theorem IsNDAESolutionOn.mem_algebraicManifold {S : Set ℝ}
    {x_d : ℝ → EuclideanSpace ℝ (Fin n_d)} {x_a : ℝ → EuclideanSpace ℝ (Fin n_a)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hsol : sys.IsNDAESolutionOn S x_d x_a u)
    {t : ℝ} (ht : t ∈ S) : (x_d t, x_a t) ∈ sys.algebraicManifold := by
  rw [mem_algebraicManifold_iff]; exact ((sys.isNDAESolutionOn_iff.mp hsol) t ht).2

/-- Because $E_d = I_{n_d}$, the dynamic equation $\dot{x}_d(t) =
\tilde{f}(x_d(t), x_a(t), u(t))$ is equivalent to $E_d \dot{x}_d(t) =
\tilde{f}(x_d(t), x_a(t), u(t))$. -/
theorem isNDAESolutionOn_iff_descriptorMatrix_deriv (S : Set ℝ)
    (x_d : ℝ → EuclideanSpace ℝ (Fin n_d)) (x_a : ℝ → EuclideanSpace ℝ (Fin n_a))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    sys.IsNDAESolutionOn S x_d x_a u ↔
      ∀ t ∈ S, ∃ v : EuclideanSpace ℝ (Fin n_d),
        HasDerivAt x_d v t ∧
          Matrix.toEuclideanLin (descriptorMatrix n_d) v = sys.tildeF (x_d t) (x_a t) (u t) ∧
          sys.tildeG (x_d t) (x_a t) = 0 := by
  rw [isNDAESolutionOn_iff]
  refine ⟨fun h t ht ↦ ⟨sys.tildeF (x_d t) (x_a t) (u t), (h t ht).1, by simp, (h t ht).2⟩,
    fun h t ht ↦ ?_⟩
  rcases h t ht with ⟨v, hv, hEd, hg⟩
  rw [toEuclideanLin_descriptorMatrix] at hEd; exact ⟨hEd ▸ hv, hg⟩

/-- For any algebraic solver $\ell$, $(x_d, \ell(x_d))$ lies in the algebraic manifold $M$. -/
theorem IsAlgebraicSolver.mem_algebraicManifold
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    (hℓ : sys.IsAlgebraicSolver ℓ) (x_d : EuclideanSpace ℝ (Fin n_d)) :
    (x_d, ℓ x_d) ∈ sys.algebraicManifold := by
  rw [mem_algebraicManifold_iff]; exact sys.isAlgebraicSolver_iff.mp hℓ x_d

/-- If $x_a \mapsto \tilde{g}(x_d, x_a)$ is injective for each $x_d$, the algebraic solver
$\ell : \mathbb{R}^{n_d} \to \mathbb{R}^{n_a}$ is unique. -/
theorem eq_of_isAlgebraicSolver_of_injective
    {ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    (h₁ : sys.IsAlgebraicSolver ℓ₁) (h₂ : sys.IsAlgebraicSolver ℓ₂)
    (hinj : ∀ x_d, Function.Injective (sys.tildeG x_d)) : ℓ₁ = ℓ₂ := by
  rw [isAlgebraicSolver_iff] at h₁ h₂
  funext x_d; apply hinj x_d; rw [h₁ x_d, h₂ x_d]

/-- When $g(x_d, x_a) = g_0(x_d)$ and $A_a$ is invertible, `explicitAlgebraicSolver` satisfies
$\tilde{g}(x_d, \ell(x_d)) = 0$ identically. -/
theorem isAlgebraicSolver_explicitAlgebraicSolver
    (g₀ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_g))
    (hg : ∀ x_d x_a, sys.g x_d x_a = g₀ x_d) (hAa : IsUnit sys.matAa) :
    sys.IsAlgebraicSolver (sys.explicitAlgebraicSolver g₀) := by
  rw [isAlgebraicSolver_iff]; intro x_d
  have hmul := Matrix.mul_nonsing_inv sys.matAa ((Matrix.isUnit_iff_isUnit_det _).mp hAa)
  rw [tildeG_apply, explicitAlgebraicSolver_apply, hg, map_neg]
  have hcomp : Matrix.toEuclideanLin sys.matAa
      (Matrix.toEuclideanLin sys.matAa⁻¹ (Matrix.toEuclideanLin sys.matCa (g₀ x_d))) =
      Matrix.toEuclideanLin sys.matCa (g₀ x_d) := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec_mulVec,
      ← Matrix.mul_assoc, hmul]
  rw [hcomp, neg_add_cancel]

/-- When $g(x_d, x_a) = g_0(x_d)$ and $A_a$ is invertible, `explicitAlgebraicSolver` is the unique
solution of $\tilde{g}(x_d, x_a) = 0$ for each $x_d$. -/
theorem eq_explicitAlgebraicSolver_of_tildeG_eq_zero
    (g₀ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_g))
    (hg : ∀ x_d x_a, sys.g x_d x_a = g₀ x_d) (hAa : IsUnit sys.matAa)
    {x_d : EuclideanSpace ℝ (Fin n_d)} {x_a : EuclideanSpace ℝ (Fin n_a)}
    (hzero : sys.tildeG x_d x_a = 0) : x_a = sys.explicitAlgebraicSolver g₀ x_d := by
  have hmul := Matrix.nonsing_inv_mul sys.matAa ((Matrix.isUnit_iff_isUnit_det _).mp hAa)
  have h1 : Matrix.toEuclideanLin sys.matAa x_a = -Matrix.toEuclideanLin sys.matCa (g₀ x_d) := by
    rw [tildeG_apply, hg] at hzero; exact eq_neg_of_add_eq_zero_left hzero
  have h2 := congr_arg (Matrix.toEuclideanLin sys.matAa⁻¹) h1
  have hid : Matrix.toEuclideanLin sys.matAa⁻¹ (Matrix.toEuclideanLin sys.matAa x_a) = x_a := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec_mulVec, hmul]
  rw [hid, map_neg] at h2; rwa [explicitAlgebraicSolver_apply]

/-- Construction of Mathlib's `ImplicitFunctionData` for an index-1 NDAE at $(x_{d,0}, x_{a,0})$
where the partial Fréchet derivative of $\tilde{g}$ along $x_a$ is a continuous linear equivalence
`L_a`. -/
private noncomputable def implicitFunctionDataOfStrictFDerivAt
    (x_d₀ : EuclideanSpace ℝ (Fin n_d)) (x_a₀ : EuclideanSpace ℝ (Fin n_a))
    (L : (EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a)) →L[ℝ]
      EuclideanSpace ℝ (Fin n_a))
    (L_a : EuclideanSpace ℝ (Fin n_a) ≃L[ℝ] EuclideanSpace ℝ (Fin n_a))
    (hDeriv : HasStrictFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a) ↦ sys.tildeG p.1 p.2)
      L (x_d₀, x_a₀))
    (hL_a : L.comp (ContinuousLinearMap.inr ℝ
      (EuclideanSpace ℝ (Fin n_d)) (EuclideanSpace ℝ (Fin n_a))) = L_a.toContinuousLinearMap) :
    ImplicitFunctionData ℝ (EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a))
      (EuclideanSpace ℝ (Fin n_a)) (EuclideanSpace ℝ (Fin n_d)) where
  leftFun p := sys.tildeG p.1 p.2
  leftDeriv := L
  rightFun := Prod.fst
  rightDeriv :=
    ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n_d)) (EuclideanSpace ℝ (Fin n_a))
  pt := (x_d₀, x_a₀)
  hasStrictFDerivAt_leftFun := hDeriv
  hasStrictFDerivAt_rightFun := hasStrictFDerivAt_fst
  range_leftDeriv := by
    rw [LinearMap.range_eq_top]; intro y; refine ⟨(0, L_a.symm y), ?_⟩
    simpa using ContinuousLinearMap.ext_iff.mp hL_a (L_a.symm y)
  range_rightDeriv := by rw [LinearMap.range_eq_top]; intro x; exact ⟨(x, 0), rfl⟩
  isCompl_ker := by
    refine IsCompl.of_eq ?_ ?_
    · rw [eq_bot_iff]; rintro ⟨u, v⟩ ⟨hL, hfst⟩
      change u = 0 at hfst; subst hfst
      have hcomp := ContinuousLinearMap.ext_iff.mp hL_a v
      change L (0, v) = L_a v at hcomp; change L (0, v) = 0 at hL; rw [hcomp] at hL
      have hv : v = 0 := L_a.injective (by simpa using hL)
      subst hv; rfl
    · rw [eq_top_iff]; rintro ⟨u, v⟩ -
      let w : EuclideanSpace ℝ (Fin n_a) := L_a.symm (L (u, 0))
      have hw : L (0, w) = L (u, 0) := by
        have hcomp := ContinuousLinearMap.ext_iff.mp hL_a w
        change L (0, w) = L_a w at hcomp; rw [hcomp]; exact L_a.apply_symm_apply (L (u, 0))
      have hp1 : (u, -w) ∈ L.ker := by
        change L (u, -w) = 0
        have hsplit : (u, -w) = (u, 0) - (0, w) := by ext <;> simp
        rw [hsplit, map_sub, hw, sub_self]
      have hp2 : ((0 : EuclideanSpace ℝ (Fin n_d)), v + w) ∈
          (ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (Fin n_d)) (EuclideanSpace ℝ (Fin n_a))).ker := rfl
      have hsum : (u, v) = (u, -w) + (0, v + w) := by ext <;> simp
      rw [hsum]; exact Submodule.add_mem_sup hp1 hp2

/-- **Local Implicit Function Theorem Reduction for Index-1 Power System NDAEs**:
If $\tilde{g}(x_{d,0}, x_{a,0}) = 0$ and $\tilde{g}$ is strictly differentiable at
$(x_{d,0}, x_{a,0})$ with invertible partial derivative `L_a` along $x_a$, then there exists a
local solver $\ell : \mathbb{R}^{n_d} \to \mathbb{R}^{n_a}$ differentiable at $x_{d,0}$ such that
$\ell(x_{d,0}) = x_{a,0}$, $\tilde{g}(x_d, \ell(x_d)) = 0$ near $x_{d,0}$, and $\ell(x_d)$ is the
unique solution of $\tilde{g}(x_d, x_a) = 0$ near $(x_{d,0}, x_{a,0})$. -/
theorem exists_local_algebraic_solver_of_strictFDerivAt
    (x_d₀ : EuclideanSpace ℝ (Fin n_d)) (x_a₀ : EuclideanSpace ℝ (Fin n_a))
    (hG₀ : sys.tildeG x_d₀ x_a₀ = 0)
    (L : (EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a)) →L[ℝ]
      EuclideanSpace ℝ (Fin n_a))
    (L_a : EuclideanSpace ℝ (Fin n_a) ≃L[ℝ] EuclideanSpace ℝ (Fin n_a))
    (hDeriv : HasStrictFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a) ↦ sys.tildeG p.1 p.2)
      L (x_d₀, x_a₀))
    (hL_a : L.comp (ContinuousLinearMap.inr ℝ
      (EuclideanSpace ℝ (Fin n_d)) (EuclideanSpace ℝ (Fin n_a))) = L_a.toContinuousLinearMap) :
    ∃ ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a),
      ℓ x_d₀ = x_a₀ ∧ DifferentiableAt ℝ ℓ x_d₀ ∧
      (∀ᶠ x_d in 𝓝 x_d₀, sys.tildeG x_d (ℓ x_d) = 0) ∧
      (∀ᶠ p in 𝓝 (x_d₀, x_a₀), sys.tildeG p.1 p.2 = 0 → p.2 = ℓ p.1) := by
  let φ := sys.implicitFunctionDataOfStrictFDerivAt x_d₀ x_a₀ L L_a hDeriv hL_a
  let ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a) :=
    fun x_d ↦ (φ.implicitFunction 0 x_d).2
  have hleft : φ.leftFun φ.pt = 0 := hG₀
  have hright : φ.rightFun φ.pt = x_d₀ := rfl
  refine ⟨ℓ, ?_, ?_, ?_, ?_⟩
  · have hpt := φ.implicitFunction_apply_image.self_of_nhds
    rw [hleft, hright] at hpt; exact congr_arg Prod.snd hpt
  · have hdiff := φ.differentiableAt_implicitFunction
    rw [hleft, hright] at hdiff; exact hdiff.snd
  · have hevL := φ.leftFun_implicitFunction; have hevR := φ.rightFun_implicitFunction
    have hprod : φ.prodFun φ.pt = (0, x_d₀) := by rw [φ.prodFun_apply, hleft, hright]
    rw [hprod] at hevL hevR
    have hlim := ((continuous_const :
      Continuous fun _ : EuclideanSpace ℝ (Fin n_d) ↦ (0 : EuclideanSpace ℝ (Fin n_a))).prodMk
      (continuous_id : Continuous fun x_d : EuclideanSpace ℝ (Fin n_d) ↦ x_d)).tendsto (x := x_d₀)
    filter_upwards [hlim.eventually hevL, hlim.eventually hevR] with x_d hxL hxR
    change sys.tildeG (φ.implicitFunction 0 x_d).1 (ℓ x_d) = 0 at hxL
    change (φ.implicitFunction 0 x_d).1 = x_d at hxR; rwa [hxR] at hxL
  · filter_upwards [φ.leftFun_eq_iff_implicitFunction] with p hp hGp
    have heq := hp.mp (hGp.trans hleft.symm)
    rw [hleft] at heq; exact (congr_arg Prod.snd heq).symm

/-- **Index-1 Implicit Function Theorem Reduction from $C^1$ Regularity of $g$**:
If $\tilde{g}(x_{d,0}, x_{a,0}) = 0$, $g$ is continuously differentiable (`ContDiffAt ℝ 1`) at
$(x_{d,0}, x_{a,0})$, and the partial derivative of $\tilde{g}$ along $x_a$ at $(x_{d,0}, x_{a,0})$
is an invertible continuous linear map `L_a`, then there exists a local algebraic solver
$x_a = \ell(x_d)$ near $(x_{d,0}, x_{a,0})$. -/
theorem exists_local_algebraic_solver_of_contDiffAt_g
    (x_d₀ : EuclideanSpace ℝ (Fin n_d)) (x_a₀ : EuclideanSpace ℝ (Fin n_a))
    (hG₀ : sys.tildeG x_d₀ x_a₀ = 0)
    (hg : ContDiffAt ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a) ↦ sys.g p.1 p.2)
      (x_d₀, x_a₀))
    (L_a : EuclideanSpace ℝ (Fin n_a) ≃L[ℝ] EuclideanSpace ℝ (Fin n_a))
    (hL_a :
      ((Matrix.toEuclideanLin sys.matAa).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n_d)) (EuclideanSpace ℝ (Fin n_a))) +
        (Matrix.toEuclideanLin sys.matCa).toContinuousLinearMap.comp
          (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a) ↦
            sys.g p.1 p.2) (x_d₀, x_a₀))).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n_d)) (EuclideanSpace ℝ (Fin n_a))) =
        L_a.toContinuousLinearMap) :
    ∃ ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a),
      ℓ x_d₀ = x_a₀ ∧ DifferentiableAt ℝ ℓ x_d₀ ∧
      (∀ᶠ x_d in 𝓝 x_d₀, sys.tildeG x_d (ℓ x_d) = 0) ∧
      (∀ᶠ p in 𝓝 (x_d₀, x_a₀), sys.tildeG p.1 p.2 = 0 → p.2 = ℓ p.1) := by
  have hgStrict : HasStrictFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a) ↦ sys.g p.1 p.2)
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a) ↦
        sys.g p.1 p.2) (x_d₀, x_a₀)) (x_d₀, x_a₀) :=
    hg.hasStrictFDerivAt (hg.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hAa : HasStrictFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a) ↦
        Matrix.toEuclideanLin sys.matAa p.2)
      ((Matrix.toEuclideanLin sys.matAa).toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n_d)) (EuclideanSpace ℝ (Fin n_a))))
      (x_d₀, x_a₀) :=
    ((Matrix.toEuclideanLin sys.matAa).toContinuousLinearMap.hasStrictFDerivAt).comp
      (x_d₀, x_a₀) hasStrictFDerivAt_snd
  have hCa : HasStrictFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a) ↦
        Matrix.toEuclideanLin sys.matCa (sys.g p.1 p.2))
      ((Matrix.toEuclideanLin sys.matCa).toContinuousLinearMap.comp
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a) ↦
          sys.g p.1 p.2) (x_d₀, x_a₀)))
      (x_d₀, x_a₀) :=
    ((Matrix.toEuclideanLin sys.matCa).toContinuousLinearMap.hasStrictFDerivAt).comp
      (x_d₀, x_a₀) hgStrict
  have hDeriv : HasStrictFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a) ↦ sys.tildeG p.1 p.2)
      ((Matrix.toEuclideanLin sys.matAa).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n_d)) (EuclideanSpace ℝ (Fin n_a))) +
        (Matrix.toEuclideanLin sys.matCa).toContinuousLinearMap.comp
          (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a) ↦
            sys.g p.1 p.2) (x_d₀, x_a₀)))
      (x_d₀, x_a₀) := by
    have hfun : (fun p : EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a) ↦
        sys.tildeG p.1 p.2) =
        (fun p ↦ Matrix.toEuclideanLin sys.matAa p.2) +
          (fun p ↦ Matrix.toEuclideanLin sys.matCa (sys.g p.1 p.2)) := by
      ext p; simp [PowerSystemNDAE.tildeG_apply]
    rw [hfun]
    exact hAa.add hCa
  exact sys.exists_local_algebraic_solver_of_strictFDerivAt x_d₀ x_a₀ hG₀ _ L_a hDeriv hL_a

/-- **Equivalence of Index-1 NDAE Solutions and Reduced NODE Solutions**:
When $\ell$ is an algebraic solver ($\tilde{g}(x_d, \ell(x_d)) = 0$) and $x_a(t) = \ell(x_d(t))$
on $S$, $(x_d, x_a)$ solves the NDAE on $S$ if and only if $x_d$ solves the reduced NODE on $S$. -/
theorem isNDAESolutionOn_iff_isReducedNODESolutionOn
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    (hℓ : sys.IsAlgebraicSolver ℓ) {S : Set ℝ}
    {x_d : ℝ → EuclideanSpace ℝ (Fin n_d)} {x_a : ℝ → EuclideanSpace ℝ (Fin n_a)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hxa : ∀ t ∈ S, x_a t = ℓ (x_d t)) :
    sys.IsNDAESolutionOn S x_d x_a u ↔ sys.IsReducedNODESolutionOn ℓ S x_d u := by
  rw [isAlgebraicSolver_iff] at hℓ; rw [isNDAESolutionOn_iff, isReducedNODESolutionOn_iff]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ⟨?_, hxa t ht ▸ hℓ (x_d t)⟩⟩
  · rw [reducedNODEField_apply, ← hxa t ht]; exact (h t ht).1
  · have hd := h t ht; rwa [reducedNODEField_apply, ← hxa t ht] at hd

end PowerSystemNDAE

/-! ### Section 2 (cont.): Output Vector and Data Collection $N_{\eta, T}$ -/

/-- Projecting the stacked output vector $y = [x_d^\top \; x_a^\top]^\top$ onto the first $n_d$
coordinates recovers $x_d$. -/
@[simp] theorem ndaeOutput_castAdd {n_d n_a : ℕ} (x_d : EuclideanSpace ℝ (Fin n_d))
    (x_a : EuclideanSpace ℝ (Fin n_a)) (i : Fin n_d) :
    ndaeOutput x_d x_a (Fin.castAdd n_a i) = x_d i := by
  rw [ofLp_ndaeOutput, Fin.append_left]

/-- Projecting the stacked output vector $y = [x_d^\top \; x_a^\top]^\top$ onto the last $n_a$
coordinates recovers $x_a$. -/
@[simp] theorem ndaeOutput_natAdd {n_d n_a : ℕ} (x_d : EuclideanSpace ℝ (Fin n_d))
    (x_a : EuclideanSpace ℝ (Fin n_a)) (j : Fin n_a) :
    ndaeOutput x_d x_a (Fin.natAdd n_d j) = x_a j := by
  rw [ofLp_ndaeOutput, Fin.append_right]

/-- Evaluating the stacked NDAE output at $(0, 0)$ yields the zero vector. -/
@[simp] theorem ndaeOutput_zero_zero {n_d n_a : ℕ} :
    ndaeOutput (0 : EuclideanSpace ℝ (Fin n_d)) (0 : EuclideanSpace ℝ (Fin n_a)) = 0 := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- The output map $(x_d, x_a) \mapsto y = [x_d^\top \; x_a^\top]^\top$ is injective. -/
theorem ndaeOutput_injective {n_d n_a : ℕ} :
    Function.Injective
      (fun p : EuclideanSpace ℝ (Fin n_d) × EuclideanSpace ℝ (Fin n_a) ↦ ndaeOutput p.1 p.2) := by
  rintro ⟨x_d₁, x_a₁⟩ ⟨x_d₂, x_a₂⟩ h
  refine Prod.ext (by ext i; simpa using congr_arg (fun v ↦ v (Fin.castAdd n_a i)) h)
    (by ext j; simpa using congr_arg (fun v ↦ v (Fin.natAdd n_d j)) h)

/-- Pythagorean Euclidean norm identity for the stacked output vector:
$\|y\|^2 = \|x_d\|^2 + \|x_a\|^2$. -/
theorem norm_sq_ndaeOutput {n_d n_a : ℕ} (x_d : EuclideanSpace ℝ (Fin n_d))
    (x_a : EuclideanSpace ℝ (Fin n_a)) :
    ‖ndaeOutput x_d x_a‖ ^ 2 = ‖x_d‖ ^ 2 + ‖x_a‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_add]; simp

/-- Whenever the sample count $\eta$ is positive and $T \ge 0$, $N_{\eta, T}$ is nonempty. -/
theorem dataCollectionSet_nonempty {n_d n_a m η : ℕ} [NeZero η] {T : ℝ} (hT : 0 ≤ T)
    (tSample : Fin η → ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_d))
    (x_a : ℝ → EuclideanSpace ℝ (Fin n_a)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    (dataCollectionSet T tSample x_d x_a u).Nonempty :=
  ⟨(ndaeOutput (x_d (tSample 0)) (x_a (tSample 0)), u 0),
    mem_dataCollectionSet_iff.mpr ⟨0, 0, Set.left_mem_Icc.mpr hT, rfl⟩⟩

end Papers.arxiv_2312_07707
