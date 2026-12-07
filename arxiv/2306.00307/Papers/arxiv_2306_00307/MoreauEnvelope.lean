module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianjin Yang, Houman Owhadi, "A Mini-Batch
   Method for Solving Nonlinear PDEs with Gaussian Processes", arXiv:2306.00307v3,
   https://arxiv.org/abs/2306.00307, DOI: https://doi.org/10.1137/23m1576372. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Bilevel.MoreauEnvelope
public import Papers.arxiv_2306_00307.WeakConvexity

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Relaxed Moreau Envelope, Bridge to `paramMoreauEnv`, and Stationarity (`arXiv:2306.00307v3`)

This module formalizes the full-sample relaxed Moreau envelope (Eq. (3.13)), its proximal
mapping (Eq. (3.12)), the repaired Corollary 3.9 (valid for `0 ≤ μ < γ`),
and the Section 3.1 normal-cone stationarity relation (`MinibatchGP.tex:509-510`) in Xianjin Yang
and Houman Owhadi, *A Mini-Batch Method for Solving Nonlinear PDEs with Gaussian Processes*
(`arXiv:2306.00307v3`, `MinibatchGP.tex`):

1. **Full-sample Moreau envelope and proximal mapping**:
   `relaxedMoreauEnv` (via `sInf`), `relaxedProx`, `relaxedMoreauEnv_eq_eval`,
   `relaxedMoreauEnv_le`, and reduction to `reducedFullObj` (Eq. (3.15),
   `relaxedMoreauEnv_eq_reducedFullObj`, `relaxedMoreauEnv_eq_sInf_reducedFullObj`).
2. **Exact convexification bridge to `Optimization.Bilevel.paramMoreauEnv` / `paramProxSol`**:
   for `μ = U_f * H_f < γ`, shifting `ψ(z) := reducedFullObj phi f y lam beta z` to the convex
   potential `ψ̃(z) := ψ(z) + (μ / 2) ‖z‖ ^ 2` identifies `relaxedProx` with
   `Optimization.Bilevel.paramProxSol` at parameter `(γ - μ)⁻¹` and center `(γ / (γ - μ)) • zBar`,
   and `relaxedMoreauEnv` with `Optimization.Bilevel.paramMoreauEnv` minus
   `(γ * μ / (2 * (γ - μ))) * ‖zBar‖ ^ 2`.
3. **Repaired Corollary 3.9 (`0 ≤ μ < γ`) and Section 3.1 `C¹`-smoothness
   (`MinibatchGP.tex:507-508`)**:
   `hasGradientAt_relaxedMoreauEnv`, `differentiable_relaxedMoreauEnv`,
   `continuous_relaxedMoreauEnv`, `norm_relaxedProx_snd_sub_le`,
   `continuous_relaxedProx_snd`, `contDiff_one_relaxedMoreauEnv`,
   `exists_isMinOn_relaxedMoreauEnv`, and `relaxedMoreauEnv_eq_sInf_reducedFullObj`.
4. **Section 3.1 normal-cone stationarity (`MinibatchGP.tex:509-510`)**:
   `exists_normalCone_add_gradient_eq_gradient_relaxedMoreauEnv`, proving that at
   `zHat = (relaxedProx ... gamma zBar).2`, there exists
   `n ∈ Optimization.normalCone (Optimization.productSet X) zHat` with
   `gradient (reducedFullObj phi f y lam beta) zHat + n = gradient (relaxedMoreauEnv ...) zBar`.

## Main declarations

- `relaxedMoreauEnv`, `relaxedProx`, `relaxedProx_snd_mem`, `isMinOn_relaxedProx`,
  `relaxedMoreauEnv_eq_eval`, `relaxedMoreauEnv_le`.
- `relaxedMoreauEnv_eq_reducedFullObj`, `relaxedProx_eq_paramProxSol`,
  `relaxedMoreauEnv_eq_paramMoreauEnv_sub`.
- `hasGradientAt_relaxedMoreauEnv`, `gradient_relaxedMoreauEnv_eq`,
  `differentiable_relaxedMoreauEnv`, `continuous_relaxedMoreauEnv`,
  `norm_relaxedProx_snd_sub_le`, `continuous_relaxedProx_snd`,
  `contDiff_one_relaxedMoreauEnv`, `exists_isMinOn_relaxedMoreauEnv`.
- `exists_normalCone_add_gradient_eq_gradient_relaxedMoreauEnv`.

## Source correspondence

- Equations (3.12) and (3.13) (`MinibatchGP.tex:690-698`): `relaxedProx`, `relaxedMoreauEnv`.
- Corollary 3.9 (`MinibatchGP.tex:710-726`, Eq. (3.15)):
  `relaxedMoreauEnv_eq_reducedFullObj`, `hasGradientAt_relaxedMoreauEnv`,
  `gradient_relaxedMoreauEnv_eq`.
- Section 3.1 (`MinibatchGP.tex:507-508`): `norm_relaxedProx_snd_sub_le`,
  `continuous_relaxedProx_snd`, `contDiff_one_relaxedMoreauEnv`.
- Section 3.1 (`MinibatchGP.tex:509-510`):
  `exists_normalCone_add_gradient_eq_gradient_relaxedMoreauEnv`.

## Formalization Notes

Corollary 3.9 in `MinibatchGP.tex` (`line 712`) states only `γ > 0` instead of
`γ > μ = U_f * H_f`; a counterexample when `0 < γ ≤ μ` is proved in `Counterexamples.lean`. Here
we formalize Corollary 3.9 under the repaired condition `U_f * H_f < γ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00307

open Filter PaperLib Set Topology
open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

/-! ### Full-sample relaxed Moreau envelope and proximal mapping -/

section RelaxedMoreauDefs

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {N : ℕ} {n : Fin N → ℕ}

/-- Full-sample relaxed Moreau envelope `φ_{1/ρ}(zBar)` (`MinibatchGP.tex:695`, Eq. (3.13)):
`inf_{(u, z) ∈ U × X} {φ(u, z) + (ρ / 2) ‖z - zBar‖²}`. -/
def relaxedMoreauEnv
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta rho : ℝ) (zBar : LatentSpace n) : ℝ :=
  sInf ((fun p : U × LatentSpace n ↦
    relaxedObj phi f y lam beta p.1 p.2 + (rho / 2) * ‖p.2 - zBar‖ ^ 2) ''
      (Set.univ ×ˢ Optimization.productSet X))

/-- Definitional unfolding of `relaxedMoreauEnv`. -/
theorem relaxedMoreauEnv_def
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta rho : ℝ) (zBar : LatentSpace n) :
    relaxedMoreauEnv phi f y X lam beta rho zBar =
      sInf ((fun p : U × LatentSpace n ↦
        relaxedObj phi f y lam beta p.1 p.2 + (rho / 2) * ‖p.2 - zBar‖ ^ 2) ''
          (Set.univ ×ˢ Optimization.productSet X)) := by rfl

/-- Full-sample proximal minimizer `(uHat, zHat)` (`MinibatchGP.tex:690`, Eq. (3.12)):
selects a constrained minimizer of `φ(u, z) + (ρ / 2) ‖z - zBar‖²` over
`Set.univ ×ˢ Optimization.productSet X` when one exists, and defaults to `(0, zBar)` otherwise. -/
def relaxedProx
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta rho : ℝ) (zBar : LatentSpace n) : U × LatentSpace n :=
  let obj : U × LatentSpace n → ℝ := fun p ↦
    relaxedObj phi f y lam beta p.1 p.2 + (rho / 2) * ‖p.2 - zBar‖ ^ 2
  @dite (U × LatentSpace n)
    (∃ p ∈ Set.univ ×ˢ Optimization.productSet X, IsMinOn obj (Set.univ ×ˢ Optimization.productSet
    X) p)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h)
    (fun _ ↦ (0, zBar))

/-- Definitional unfolding of `relaxedProx`. -/
theorem relaxedProx_def
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (lam beta rho : ℝ) (zBar : LatentSpace n) :
    relaxedProx phi f y X lam beta rho zBar =
      @dite (U × LatentSpace n)
        (∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
          IsMinOn (fun q ↦ relaxedObj phi f y lam beta q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
            (Set.univ ×ˢ Optimization.productSet X) p)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose h)
        (fun _ ↦ (0, zBar)) := by rfl

/-- Feasibility `(relaxedProx ... zBar).2 ∈ Optimization.productSet X` whenever a minimizer exists.
-/
theorem relaxedProx_snd_mem
    {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {lam beta rho : ℝ} {zBar : LatentSpace n}
    (hex : ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
      IsMinOn (fun q ↦ relaxedObj phi f y lam beta q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p) :
    (relaxedProx phi f y X lam beta rho zBar).2 ∈ Optimization.productSet X := by
  rw [relaxedProx_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).1.2

/-- Optimality of `relaxedProx` whenever a constrained minimizer exists. -/
theorem isMinOn_relaxedProx
    {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {lam beta rho : ℝ} {zBar : LatentSpace n}
    (hex : ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
      IsMinOn (fun q ↦ relaxedObj phi f y lam beta q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p) :
    IsMinOn (fun q ↦ relaxedObj phi f y lam beta q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Optimization.productSet X) (relaxedProx phi f y X lam beta rho zBar) := by
  rw [relaxedProx_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).2

/-- Uniqueness identification for `relaxedProx` when the constrained minimizer is unique. -/
theorem relaxedProx_eq_of_unique
    {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {lam beta rho : ℝ} {zBar : LatentSpace n} {uHat : U} {zHat : LatentSpace n}
    (huniq : ∃! p : U × LatentSpace n, p ∈ Set.univ ×ˢ Optimization.productSet X ∧
      IsMinOn (fun q ↦ relaxedObj phi f y lam beta q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p)
    (hzHat : zHat ∈ Optimization.productSet X)
    (hmin : IsMinOn (fun q ↦ relaxedObj phi f y lam beta q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Optimization.productSet X) (uHat, zHat)) :
    relaxedProx phi f y X lam beta rho zBar = (uHat, zHat) := by
  have hex : ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
      IsMinOn (fun q ↦ relaxedObj phi f y lam beta q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p :=
    ⟨(uHat, zHat), ⟨Set.mem_univ _, hzHat⟩, hmin⟩
  exact huniq.unique ⟨⟨Set.mem_univ _, relaxedProx_snd_mem hex⟩, isMinOn_relaxedProx hex⟩
    ⟨⟨Set.mem_univ _, hzHat⟩, hmin⟩

/-- Exact evaluation formula for `relaxedMoreauEnv` when a constrained minimizer exists. -/
theorem relaxedMoreauEnv_eq_eval
    {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {lam beta rho : ℝ} {zBar : LatentSpace n}
    (hex : ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
      IsMinOn (fun q ↦ relaxedObj phi f y lam beta q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p) :
    relaxedMoreauEnv phi f y X lam beta rho zBar =
      relaxedObj phi f y lam beta (relaxedProx phi f y X lam beta rho zBar).1
          (relaxedProx phi f y X lam beta rho zBar).2 +
        (rho / 2) * ‖(relaxedProx phi f y X lam beta rho zBar).2 - zBar‖ ^ 2 := by
  rw [relaxedMoreauEnv_def]
  set p := relaxedProx phi f y X lam beta rho zBar
  have hp_mem : p ∈ Set.univ ×ˢ Optimization.productSet X :=
    ⟨Set.mem_univ _, relaxedProx_snd_mem hex⟩
  have hp_min := isMinOn_relaxedProx hex
  refine le_antisymm ?_ ?_
  · refine csInf_le ?_ ⟨p, hp_mem, rfl⟩
    refine ⟨relaxedObj phi f y lam beta p.1 p.2 + (rho / 2) * ‖p.2 - zBar‖ ^ 2, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hp_min hq
  · refine le_csInf ⟨_, ⟨p, hp_mem, rfl⟩⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hp_min hq

/-- Upper bound for `relaxedMoreauEnv` by any `(u, z) ∈ Set.univ ×ˢ Optimization.productSet X`. -/
theorem relaxedMoreauEnv_le
    {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {lam beta rho : ℝ} {zBar : LatentSpace n}
    (hex : ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
      IsMinOn (fun q ↦ relaxedObj phi f y lam beta q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p)
    (u : U) {z : LatentSpace n} (hz : z ∈ Optimization.productSet X) :
    relaxedMoreauEnv phi f y X lam beta rho zBar ≤
      relaxedObj phi f y lam beta u z + (rho / 2) * ‖z - zBar‖ ^ 2 := by
  rw [relaxedMoreauEnv_eq_eval hex]
  exact isMinOn_relaxedProx hex (Set.mk_mem_prod (Set.mem_univ u) hz)

/-- Nonnegativity of `relaxedMoreauEnv` whenever `0 ≤ lam`, `0 ≤ beta`, `0 ≤ rho`, and a
constrained minimizer exists. -/
theorem relaxedMoreauEnv_nonneg
    {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {lam beta rho : ℝ} (hlam : 0 ≤ lam) (hbeta : 0 ≤ beta) (hrho : 0 ≤ rho)
    {zBar : LatentSpace n}
    (hex : ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
      IsMinOn (fun q ↦ relaxedObj phi f y lam beta q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p) :
    0 ≤ relaxedMoreauEnv phi f y X lam beta rho zBar := by
  rw [relaxedMoreauEnv_eq_eval hex]
  have h1 : 0 ≤ relaxedObj phi f y lam beta (relaxedProx phi f y X lam beta rho zBar).1
      (relaxedProx phi f y X lam beta rho zBar).2 :=
    relaxedObj_nonneg phi f y hlam hbeta _ _
  have h2 : 0 ≤ (rho / 2) * ‖(relaxedProx phi f y X lam beta rho zBar).2 - zBar‖ ^ 2 := by
    positivity
  linarith

end RelaxedMoreauDefs

/-! ### Reduction to `reducedFullObj` and bridge to `Optimization.Bilevel.paramMoreauEnv` -/

section MoreauBridge

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable {N : ℕ} {n : Fin N → ℕ}

private lemma exists_relaxedProx_min (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) (rho : ℝ)
    (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : ∀ i, ContinuousOn (f i) (X i)) (zBar : LatentSpace n) :
    ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
      IsMinOn (fun q ↦ relaxedObj phi f y lam beta q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p := by
  obtain ⟨uHat, zHat, hzHat, hmin⟩ :=
    exists_isMinOn_relaxedObj hN phi f y hlam hbeta rho zBar hXc hXn hf
  exact ⟨(uHat, zHat), ⟨Set.mem_univ _, hzHat⟩, hmin⟩

/-- Reduction of `relaxedMoreauEnv` and `relaxedProx` to the finite-dimensional objective
`reducedFullObj` (Corollary 3.9, `MinibatchGP.tex:720-723`). -/
theorem relaxedMoreauEnv_eq_reducedFullObj (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) (rho : ℝ)
    (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : ∀ i, ContinuousOn (f i) (X i)) (zBar : LatentSpace n) :
    IsMinOn (fun z ↦ reducedFullObj phi f y lam beta z + (rho / 2) * ‖z - zBar‖ ^ 2)
        (Optimization.productSet X) (relaxedProx phi f y X lam beta rho zBar).2 ∧
      relaxedMoreauEnv phi f y X lam beta rho zBar =
        reducedFullObj phi f y lam beta (relaxedProx phi f y X lam beta rho zBar).2 +
          (rho / 2) * ‖(relaxedProx phi f y X lam beta rho zBar).2 - zBar‖ ^ 2 := by
  have hex := exists_relaxedProx_min hN phi f y hlam hbeta rho hXc hXn hf zBar
  set p := relaxedProx phi f y X lam beta rho zBar
  have hp_mem : p.2 ∈ Optimization.productSet X := relaxedProx_snd_mem hex
  have hp_min : IsMinOn
      (fun q ↦ relaxedObj phi f y lam beta q.1 q.2 + (rho / 2) * ‖q.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Optimization.productSet X) (p.1, p.2) := by
    rw [Prod.mk.eta]
    exact isMinOn_relaxedProx hex
  have hiff := (isMinOn_relaxedObj_iff_reducedFullObj hN hlam hbeta rho zBar hp_mem).mp hp_min
  refine ⟨hiff.2, ?_⟩
  rw [relaxedMoreauEnv_eq_eval hex]
  change relaxedObj phi f y lam beta p.1 p.2 + (rho / 2) * ‖p.2 - zBar‖ ^ 2 =
    reducedFullObj phi f y lam beta p.2 + (rho / 2) * ‖p.2 - zBar‖ ^ 2
  rw [relaxedObj_eq_reducedFullObj_add hN phi f y hlam hbeta p.1 p.2, ← hiff.1]
  simp

/-- Finite-dimensional `sInf` representation of `relaxedMoreauEnv` (Corollary 3.9,
`MinibatchGP.tex:723`):
`φ_{1/ρ}(zBar) = inf_{z ∈ X} {ψ(z) + (ρ / 2) ‖z - zBar‖²}`. -/
theorem relaxedMoreauEnv_eq_sInf_reducedFullObj (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) (rho : ℝ)
    (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : ∀ i, ContinuousOn (f i) (X i)) (zBar : LatentSpace n) :
    relaxedMoreauEnv phi f y X lam beta rho zBar =
      sInf ((fun z : LatentSpace n ↦
        reducedFullObj phi f y lam beta z + (rho / 2) * ‖z - zBar‖ ^ 2) '' Optimization.productSet
        X) := by
  have hred := relaxedMoreauEnv_eq_reducedFullObj hN phi f y hlam hbeta rho hXc hXn hf zBar
  have hex := exists_relaxedProx_min hN phi f y hlam hbeta rho hXc hXn hf zBar
  have hzHat : (relaxedProx phi f y X lam beta rho zBar).2 ∈ Optimization.productSet X :=
    relaxedProx_snd_mem hex
  rw [hred.2]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨_, hzHat, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hred.1 hz
  · refine csInf_le ⟨reducedFullObj phi f y lam beta (relaxedProx phi f y X lam beta rho zBar).2 +
        (rho / 2) * ‖(relaxedProx phi f y X lam beta rho zBar).2 - zBar‖ ^ 2, ?_⟩ ⟨_, hzHat, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hred.1 hz

/-- Convexified full-sample reduced objective `ψ̃(z) = ψ(z) + (μ / 2) ‖z‖²` (with dummy `Unit`
parameter matching `Optimization.Bilevel.paramMoreauEnv`). -/
def shiftedReducedObj
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta mu : ℝ) (_ : Unit) (z : LatentSpace n) : ℝ :=
  reducedFullObj phi f y lam beta z + (mu / 2) * ‖z‖ ^ 2

/-- Definitional unfolding of `shiftedReducedObj`. -/
theorem shiftedReducedObj_def
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta mu : ℝ) (u : Unit) (z : LatentSpace n) :
    shiftedReducedObj phi f y lam beta mu u z =
      reducedFullObj phi f y lam beta z + (mu / 2) * ‖z‖ ^ 2 := by rfl

private lemma convexOn_shiftedReducedObj
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta : ℝ}
    (hlam : 0 ≤ lam) (hbeta : 0 ≤ beta) (hXconv : ∀ i, Convex ℝ (X i))
    (hf : RegularObservations f y X U_f H_f) :
    ConvexOn ℝ (Optimization.productSet X)
      (shiftedReducedObj phi f y lam beta (U_f * H_f) ()) :=
  (PaperLib.Optimization.isWeaklyConvexOn_iff.mp
    (isWeaklyConvexOn_reducedFullObj phi hlam hbeta hXconv hf)).2

private lemma continuousOn_reducedFullObj
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) (y : Fin N → ℝ)
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))) (lam beta : ℝ)
    (hf : ∀ i, ContinuousOn (f i) (X i)) :
    ContinuousOn (reducedFullObj phi f y lam beta) (Optimization.productSet X) := by
  have hcont_lin : Continuous fun z : LatentSpace n ↦
      toFlatVec Finset.univ (restrictBox Finset.univ z) := by
    refine continuous_pi fun p ↦ ?_
    simp_rw [toFlatVec_apply, restrictBox_apply]
    have h1 : Continuous fun z : LatentSpace n ↦ z p.1.1 :=
      (continuous_apply p.1.1).comp (PiLp.continuousLinearEquiv 2 ℝ _).continuous
    have h2 : Continuous fun w : EuclideanSpace ℝ (Fin (n p.1.1)) ↦ w p.2 :=
      (continuous_apply p.2).comp (PiLp.continuousLinearEquiv 2 ℝ _).continuous
    exact h2.comp h1
  have hcont_quad : Continuous fun z : LatentSpace n ↦
      (lam / 2) *
        (toFlatVec Finset.univ (restrictBox Finset.univ z) ⬝ᵥ
          ((gramMatrix phi Finset.univ + (lam * (N : ℝ) / beta) • 1)⁻¹ *ᵥ
            toFlatVec Finset.univ (restrictBox Finset.univ z))) := by
    refine continuous_const.mul ?_
    refine continuous_finsetSum Finset.univ fun p _ ↦ ?_
    refine ((continuous_apply p).comp hcont_lin).mul ?_
    refine continuous_finsetSum Finset.univ fun q _ ↦ ?_
    exact continuous_const.mul ((continuous_apply q).comp hcont_lin)
  have hcont_loss : ContinuousOn
      (fun z : LatentSpace n ↦ (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i (z i) - y i) ^ 2)
      (Optimization.productSet X) := by
    refine ContinuousOn.mul continuousOn_const (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_)
    have hcoord : Continuous fun z : LatentSpace n ↦ z i :=
      (continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℝ _).continuous
    have hmaps : MapsTo (fun z : LatentSpace n ↦ z i) (Optimization.productSet X) (X i) :=
      fun z hz ↦ (Optimization.mem_productSet_iff.mp hz) i
    exact (((hf i).comp hcoord.continuousOn hmaps).sub continuousOn_const).pow 2
  have hfun : reducedFullObj phi f y lam beta =
      fun z ↦
        (lam / 2) *
            (toFlatVec Finset.univ (restrictBox Finset.univ z) ⬝ᵥ
              ((gramMatrix phi Finset.univ + (lam * (N : ℝ) / beta) • 1)⁻¹ *ᵥ
                toFlatVec Finset.univ (restrictBox Finset.univ z))) +
          (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i (z i) - y i) ^ 2 :=
    funext fun z ↦ reducedFullObj_def phi f y lam beta z
  rw [hfun]
  exact hcont_quad.continuousOn.add hcont_loss

private lemma continuousOn_shiftedReducedObj
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) (y : Fin N → ℝ)
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))) (lam beta mu : ℝ)
    (hf : ∀ i, ContinuousOn (f i) (X i)) :
    ContinuousOn (shiftedReducedObj phi f y lam beta mu ()) (Optimization.productSet X) :=
  (continuousOn_reducedFullObj phi f y X lam beta hf).add
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn

private lemma shifted_proxObj_identity {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (ψ : Z → ℝ) {mu gamma : ℝ} (hmu_lt : mu < gamma) (zBar z : Z) :
    (ψ z + (mu / 2) * ‖z‖ ^ 2) +
        (1 / (2 * (gamma - mu)⁻¹)) * ‖z - (gamma / (gamma - mu)) • zBar‖ ^ 2 =
      ψ z + (gamma / 2) * ‖z - zBar‖ ^ 2 + (gamma * mu / (2 * (gamma - mu))) * ‖zBar‖ ^ 2 := by
  have hgm : gamma - mu ≠ 0 := (sub_pos.mpr hmu_lt).ne'
  have h1 : 1 / (2 * (gamma - mu)⁻¹) = (gamma - mu) / 2 := by field_simp [hgm]
  rw [h1, norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp [hgm]
  ring

private lemma shiftedReducedObj_setup
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta gamma : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : U_f * H_f < gamma)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) :
    (Optimization.productSet X).Nonempty ∧
      IsClosed (Optimization.productSet X) ∧
      ConvexOn ℝ (Optimization.productSet X)
        (shiftedReducedObj phi f y lam beta (U_f * H_f) ()) ∧
      ContinuousOn (shiftedReducedObj phi f y lam beta (U_f * H_f) ())
        (Optimization.productSet X) ∧
      0 < (gamma - U_f * H_f)⁻¹ := by
  have hcont : ∀ i, ContinuousOn (f i) (X i) :=
    fun i ↦ ((regularObservations_iff.mp hf).2.2.1 i).continuous.continuousOn
  exact ⟨Optimization.nonempty_productSet_iff.mpr hXn,
    Optimization.isClosed_productSet (fun i ↦ (hXc i).isClosed),
    convexOn_shiftedReducedObj phi hlam.le hbeta.le hXconv hf,
    continuousOn_shiftedReducedObj phi f y X lam beta (U_f * H_f) hcont,
    inv_pos.mpr (sub_pos.mpr hgamma)⟩

/-- Identification of `(relaxedProx ... zBar).2` with `Optimization.Bilevel.paramProxSol`
of the convexified full-sample potential `ψ̃(z) = reducedFullObj ... z + (μ / 2) ‖z‖²` at
parameter `(γ - μ)⁻¹` and center `(γ / (γ - μ)) • zBar`, valid for `μ = U_f * H_f < γ`. -/
theorem relaxedProx_eq_paramProxSol (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta gamma : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : U_f * H_f < gamma)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) (zBar : LatentSpace n) :
    (relaxedProx phi f y X lam beta gamma zBar).2 =
      Optimization.Bilevel.paramProxSol
        (shiftedReducedObj phi f y lam beta (U_f * H_f))
        (Optimization.productSet X) (gamma - U_f * H_f)⁻¹ ()
        ((gamma / (gamma - U_f * H_f)) • zBar) := by
  have hcont : ∀ i, ContinuousOn (f i) (X i) :=
    fun i ↦ ((regularObservations_iff.mp hf).2.2.1 i).continuous.continuousOn
  have hred := relaxedMoreauEnv_eq_reducedFullObj hN phi f y hlam hbeta gamma hXc hXn hcont zBar
  have hex := exists_relaxedProx_min hN phi f y hlam hbeta gamma hXc hXn hcont zBar
  set zHat := (relaxedProx phi f y X lam beta gamma zBar).2
  have hzHat : zHat ∈ Optimization.productSet X := relaxedProx_snd_mem hex
  obtain ⟨hXne, hXcl, hconv, hcont_s, hα⟩ :=
    shiftedReducedObj_setup phi hlam hbeta hgamma hXconv hXc hXn hf
  refine (Optimization.Bilevel.paramProxSol_eq_of_isMinOn hXne hXcl hconv hcont_s hα hzHat
    fun z hz ↦ ?_).symm
  change shiftedReducedObj phi f y lam beta (U_f * H_f) () zHat +
      (1 / (2 * (gamma - U_f * H_f)⁻¹)) * ‖zHat - (gamma / (gamma - U_f * H_f)) • zBar‖ ^ 2 ≤
    shiftedReducedObj phi f y lam beta (U_f * H_f) () z +
      (1 / (2 * (gamma - U_f * H_f)⁻¹)) * ‖z - (gamma / (gamma - U_f * H_f)) • zBar‖ ^ 2
  simp only [shiftedReducedObj]
  rw [shifted_proxObj_identity (reducedFullObj phi f y lam beta) hgamma zBar zHat,
    shifted_proxObj_identity (reducedFullObj phi f y lam beta) hgamma zBar z]
  have hmin : reducedFullObj phi f y lam beta zHat + gamma / 2 * ‖zHat - zBar‖ ^ 2 ≤
      reducedFullObj phi f y lam beta z + gamma / 2 * ‖z - zBar‖ ^ 2 := hred.1 hz
  linarith

/-- Exact value identity bridging `relaxedMoreauEnv` to `Optimization.Bilevel.paramMoreauEnv`
for `U_f * H_f < γ`. -/
theorem relaxedMoreauEnv_eq_paramMoreauEnv_sub (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta gamma : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : U_f * H_f < gamma)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) (zBar : LatentSpace n) :
    relaxedMoreauEnv phi f y X lam beta gamma zBar =
      Optimization.Bilevel.paramMoreauEnv
          (shiftedReducedObj phi f y lam beta (U_f * H_f))
          (Optimization.productSet X) (gamma - U_f * H_f)⁻¹ ()
          ((gamma / (gamma - U_f * H_f)) • zBar) -
        (gamma * (U_f * H_f) / (2 * (gamma - U_f * H_f))) * ‖zBar‖ ^ 2 := by
  have hcont : ∀ i, ContinuousOn (f i) (X i) :=
    fun i ↦ ((regularObservations_iff.mp hf).2.2.1 i).continuous.continuousOn
  have hred := relaxedMoreauEnv_eq_reducedFullObj hN phi f y hlam hbeta gamma hXc hXn hcont zBar
  obtain ⟨hXne, hXcl, hconv, hcont_s, hα⟩ :=
    shiftedReducedObj_setup phi hlam hbeta hgamma hXconv hXc hXn hf
  rw [Optimization.Bilevel.paramMoreauEnv_eq_eval hXne hXcl hconv hcont_s hα
    ((gamma / (gamma - U_f * H_f)) • zBar)]
  rw [← relaxedProx_eq_paramProxSol hN phi hlam hbeta hgamma hXconv hXc hXn hf zBar]
  dsimp [shiftedReducedObj]
  rw [shifted_proxObj_identity (reducedFullObj phi f y lam beta) hgamma zBar _, hred.2]
  ring

/-- **Repaired Corollary 3.9** (`MinibatchGP.tex:710-726`): for `U_f * H_f < γ`,
`relaxedMoreauEnv phi f y X lam beta gamma` is Fréchet differentiable everywhere on `LatentSpace n`
with gradient `γ • (zBar - (relaxedProx phi f y X lam beta gamma zBar).2)`. -/
theorem hasGradientAt_relaxedMoreauEnv (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta gamma : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : U_f * H_f < gamma)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) (zBar : LatentSpace n) :
    HasGradientAt (relaxedMoreauEnv phi f y X lam beta gamma)
      (gamma • (zBar - (relaxedProx phi f y X lam beta gamma zBar).2)) zBar := by
  obtain ⟨hXne, hXcl, hconv, hcont_s, hα⟩ :=
    shiftedReducedObj_setup phi hlam hbeta hgamma hXconv hXc hXn hf
  set mu := U_f * H_f
  have hgm : gamma - mu ≠ 0 := (sub_pos.mpr hgamma).ne'
  have heq : relaxedMoreauEnv phi f y X lam beta gamma =
      fun z ↦
        Optimization.Bilevel.paramMoreauEnv
            (shiftedReducedObj phi f y lam beta mu) (Optimization.productSet X) (gamma - mu)⁻¹ ()
            ((gamma / (gamma - mu)) • z) -
          (gamma * mu / (2 * (gamma - mu))) * ‖z‖ ^ 2 :=
    funext fun z ↦
      relaxedMoreauEnv_eq_paramMoreauEnv_sub hN phi hlam hbeta hgamma hXconv hXc hXn hf z
  rw [heq]
  have hg1_at := (Optimization.Bilevel.hasGradientAt_paramMoreauEnv_right hXne hXcl hconv hcont_s
    hα ((gamma / (gamma - mu)) • zBar)).hasFDerivAt
  have hlin : HasFDerivAt (fun z : LatentSpace n ↦ (gamma / (gamma - mu)) • z)
      ((gamma / (gamma - mu)) • ContinuousLinearMap.id ℝ (LatentSpace n)) zBar :=
    (hasFDerivAt_id zBar).const_smul (gamma / (gamma - mu))
  have hg1 : HasFDerivAt
      (fun z : LatentSpace n ↦
        Optimization.Bilevel.paramMoreauEnv
          (shiftedReducedObj phi f y lam beta mu) (Optimization.productSet X) (gamma - mu)⁻¹ ()
          ((gamma / (gamma - mu)) • z))
      (innerSL ℝ ((gamma / (gamma - mu)) • ((1 / (gamma - mu)⁻¹) •
        ((gamma / (gamma - mu)) • zBar -
          Optimization.Bilevel.paramProxSol
            (shiftedReducedObj phi f y lam beta mu) (Optimization.productSet X) (gamma - mu)⁻¹ ()
            ((gamma / (gamma - mu)) • zBar)))))
      zBar := by
    refine (hg1_at.comp zBar hlin).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      real_inner_smul_left, real_inner_smul_right]
  have hg2 : HasFDerivAt (fun z : LatentSpace n ↦ (gamma * mu / (2 * (gamma - mu))) * ‖z‖ ^ 2)
      (innerSL ℝ ((gamma * mu / (gamma - mu)) • zBar)) zBar := by
    have hnorm := (hasStrictFDerivAt_norm_sq zBar).hasFDerivAt.const_mul
      (gamma * mu / (2 * (gamma - mu)))
    refine hnorm.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
    field_simp [hgm]
    ring
  refine (hg1.sub hg2).congr_fderiv ?_
  rw [← relaxedProx_eq_paramProxSol hN phi hlam hbeta hgamma hXconv hXc hXn hf zBar]
  ext v
  simp only [sub_apply, innerSL_apply_apply, ← inner_sub_left]
  congr 1
  rw [one_div, inv_inv]
  set zHat := (relaxedProx phi f y X lam beta gamma zBar).2
  rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, sub_right_comm, ← sub_smul]
  have hc1 : gamma / (gamma - mu) * (gamma - mu) * (gamma / (gamma - mu)) -
      gamma * mu / (gamma - mu) = gamma := by
    field_simp [hgm]
  have hc2 : gamma / (gamma - mu) * (gamma - mu) = gamma := by
    field_simp [hgm]
  rw [hc1, hc2, ← smul_sub]

/-- Exact gradient formula:
`gradient (relaxedMoreauEnv phi f y X lam beta gamma) zBar = γ • (zBar - (relaxedProx ...).2)`. -/
theorem gradient_relaxedMoreauEnv_eq (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta gamma : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : U_f * H_f < gamma)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) (zBar : LatentSpace n) :
    gradient (relaxedMoreauEnv phi f y X lam beta gamma) zBar =
      gamma • (zBar - (relaxedProx phi f y X lam beta gamma zBar).2) :=
  (hasGradientAt_relaxedMoreauEnv hN phi hlam hbeta hgamma hXconv hXc hXn hf zBar).gradient

/-- Global differentiability of `relaxedMoreauEnv phi f y X lam beta gamma` when `U_f * H_f < γ`. -/
theorem differentiable_relaxedMoreauEnv (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta gamma : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : U_f * H_f < gamma)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) :
    Differentiable ℝ (relaxedMoreauEnv phi f y X lam beta gamma) := fun zBar ↦
  (hasGradientAt_relaxedMoreauEnv hN phi hlam hbeta hgamma hXconv hXc hXn hf zBar).differentiableAt

/-- Global continuity of `relaxedMoreauEnv phi f y X lam beta gamma` when `U_f * H_f < γ`. -/
theorem continuous_relaxedMoreauEnv (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta gamma : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : U_f * H_f < gamma)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) :
    Continuous (relaxedMoreauEnv phi f y X lam beta gamma) :=
  (differentiable_relaxedMoreauEnv hN phi hlam hbeta hgamma hXconv hXc hXn hf).continuous

/-- Lipschitz continuity of the proximal map `zBar ↦ (relaxedProx ... zBar).2` with constant
`γ / (γ - U_f * H_f)` when `U_f * H_f < γ`. -/
theorem norm_relaxedProx_snd_sub_le (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta gamma : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : U_f * H_f < gamma)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) (z₁ z₂ : LatentSpace n) :
    ‖(relaxedProx phi f y X lam beta gamma z₁).2 -
      (relaxedProx phi f y X lam beta gamma z₂).2‖ ≤
      (gamma / (gamma - U_f * H_f)) * ‖z₁ - z₂‖ := by
  obtain ⟨hXne, hXcl, hconv, hcont_s, hα⟩ :=
    shiftedReducedObj_setup phi hlam hbeta hgamma hXconv hXc hXn hf
  rw [relaxedProx_eq_paramProxSol hN phi hlam hbeta hgamma hXconv hXc hXn hf z₁,
    relaxedProx_eq_paramProxSol hN phi hlam hbeta hgamma hXconv hXc hXn hf z₂]
  have hlip := Optimization.Bilevel.norm_paramProxSol_sub_le_right hXne hXcl hconv hcont_s hα
    ((gamma / (gamma - U_f * H_f)) • z₁) ((gamma / (gamma - U_f * H_f)) • z₂)
  have hgm : 0 < gamma - U_f * H_f := sub_pos.mpr hgamma
  have hf_tuple := regularObservations_iff.mp hf
  have hg_nonneg : 0 ≤ gamma := (mul_nonneg hf_tuple.1 hf_tuple.2.1).trans hgamma.le
  have hcoef : 0 ≤ gamma / (gamma - U_f * H_f) := div_nonneg hg_nonneg hgm.le
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hcoef] at hlip
  exact hlip

/-- Global continuity of the proximal map `zBar ↦ (relaxedProx ... zBar).2` when
`U_f * H_f < γ`. -/
theorem continuous_relaxedProx_snd (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta gamma : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : U_f * H_f < gamma)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) :
    Continuous fun zBar : LatentSpace n ↦ (relaxedProx phi f y X lam beta gamma zBar).2 := by
  rw [Metric.continuous_iff]
  intro z₀ ε hε
  set C := gamma / (gamma - U_f * H_f)
  have hf_tuple := regularObservations_iff.mp hf
  have hC : 0 < C :=
    div_pos ((mul_nonneg hf_tuple.1 hf_tuple.2.1).trans_lt hgamma) (sub_pos.mpr hgamma)
  refine ⟨ε / C, div_pos hε hC, fun z hz ↦ ?_⟩
  rw [dist_eq_norm] at hz ⊢
  calc ‖(relaxedProx phi f y X lam beta gamma z).2 -
        (relaxedProx phi f y X lam beta gamma z₀).2‖
      ≤ C * ‖z - z₀‖ :=
        norm_relaxedProx_snd_sub_le hN phi hlam hbeta hgamma hXconv hXc hXn hf z z₀
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hz hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Global `C¹`-smoothness of `relaxedMoreauEnv phi f y X lam beta gamma` when
`U_f * H_f < γ`. -/
theorem contDiff_one_relaxedMoreauEnv (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta gamma : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : U_f * H_f < gamma)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) :
    ContDiff ℝ 1 (relaxedMoreauEnv phi f y X lam beta gamma) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_relaxedMoreauEnv hN phi hlam hbeta hgamma hXconv hXc hXn hf, ?_⟩
  have hfderiv : fderiv ℝ (relaxedMoreauEnv phi f y X lam beta gamma) =
      fun zBar : LatentSpace n ↦
        (InnerProductSpace.toDual ℝ (LatentSpace n))
          (gamma • (zBar - (relaxedProx phi f y X lam beta gamma zBar).2)) := by
    funext zBar
    exact (hasGradientAt_relaxedMoreauEnv hN phi hlam hbeta hgamma hXconv hXc hXn hf
      zBar).hasFDerivAt.fderiv
  rw [hfderiv]
  have hcont_sub : Continuous fun zBar : LatentSpace n ↦
      zBar - (relaxedProx phi f y X lam beta gamma zBar).2 :=
    continuous_id.sub (continuous_relaxedProx_snd hN phi hlam hbeta hgamma hXconv hXc hXn hf)
  exact (InnerProductSpace.toDual ℝ (LatentSpace n)).continuous.comp (hcont_sub.const_smul gamma)

/-- Existence of a global constrained minimizer of `relaxedMoreauEnv` over
`Optimization.productSet X` (justifying `min_{z ∈ X} φ_{1/ρ}(z)` in Theorem 3.10). -/
theorem exists_isMinOn_relaxedMoreauEnv (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta rho : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hrho : U_f * H_f < rho)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) :
    ∃ zStar ∈ Optimization.productSet X,
      IsMinOn (relaxedMoreauEnv phi f y X lam beta rho) (Optimization.productSet X) zStar :=
  (isCompact_productSet hXc).exists_isMinOn (Optimization.nonempty_productSet_iff.mpr hXn)
    (continuous_relaxedMoreauEnv hN phi hlam hbeta hrho hXconv hXc hXn hf).continuousOn

end MoreauBridge

/-! ### Section 3.1 normal-cone stationarity identity -/

section NormalConeStationarity

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable {N : ℕ} {n : Fin N → ℕ}

private lemma differentiable_reducedFullObj
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} (y : Fin N → ℝ)
    (lam beta : ℝ) (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i)) :
    Differentiable ℝ (reducedFullObj phi f y lam beta) := by
  have hlin : Differentiable ℝ (fun z : LatentSpace n ↦
      toFlatVec Finset.univ (restrictBox Finset.univ z)) := by
    rw [differentiable_pi]
    intro p
    simp_rw [toFlatVec_apply, restrictBox_apply]
    have h1 : Differentiable ℝ (fun z : LatentSpace n ↦ z p.1.1) :=
      ((ContinuousLinearMap.proj (R := ℝ) p.1.1).comp
        (PiLp.continuousLinearEquiv 2 ℝ
          (fun j : Fin N ↦ EuclideanSpace ℝ (Fin (n j)))).toContinuousLinearMap).differentiable
    have h2 : Differentiable ℝ (fun w : EuclideanSpace ℝ (Fin (n p.1.1)) ↦ w p.2) :=
      ((ContinuousLinearMap.proj (R := ℝ) p.2).comp
        (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin (n p.1.1) ↦ ℝ)).toContinuousLinearMap).differentiable
    exact h2.comp h1
  have hquad : Differentiable ℝ (fun z : LatentSpace n ↦
      (lam / 2) *
        (toFlatVec Finset.univ (restrictBox Finset.univ z) ⬝ᵥ
          ((gramMatrix phi Finset.univ + (lam * (N : ℝ) / beta) • 1)⁻¹ *ᵥ
            toFlatVec Finset.univ (restrictBox Finset.univ z)))) := by
    refine (differentiable_const _).mul ?_
    refine Differentiable.fun_sum fun p _ ↦ ?_
    have hp : Differentiable ℝ (fun z : LatentSpace n ↦
        toFlatVec Finset.univ (restrictBox Finset.univ z) p) :=
      differentiable_pi.mp hlin p
    have hq : Differentiable ℝ (fun z : LatentSpace n ↦
        ((gramMatrix phi Finset.univ + (lam * (N : ℝ) / beta) • 1)⁻¹ *ᵥ
          toFlatVec Finset.univ (restrictBox Finset.univ z)) p) := by
      simp only [Matrix.mulVec, dotProduct]
      refine Differentiable.fun_sum fun q _ ↦ ?_
      exact (differentiable_const _).mul (differentiable_pi.mp hlin q)
    exact fun z ↦ (hp z).mul (hq z)
  have hloss : Differentiable ℝ (fun z : LatentSpace n ↦
      (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i (z i) - y i) ^ 2) := by
    refine (differentiable_const _).mul (Differentiable.fun_sum fun i _ ↦ ?_)
    have hcoord : Differentiable ℝ (fun z : LatentSpace n ↦ z i) :=
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ
          (fun j : Fin N ↦ EuclideanSpace ℝ (Fin (n j)))).toContinuousLinearMap).differentiable
    exact (((hf i).differentiable one_ne_zero).comp hcoord |>.sub
      (differentiable_const _)).pow 2
  have hfun : reducedFullObj phi f y lam beta =
      fun z ↦
        (lam / 2) *
            (toFlatVec Finset.univ (restrictBox Finset.univ z) ⬝ᵥ
              ((gramMatrix phi Finset.univ + (lam * (N : ℝ) / beta) • 1)⁻¹ *ᵥ
                toFlatVec Finset.univ (restrictBox Finset.univ z))) +
          (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i (z i) - y i) ^ 2 :=
    funext fun z ↦ reducedFullObj_def phi f y lam beta z
  rw [hfun]
  exact hquad.add hloss

private lemma normalCone_of_isMinOn_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) {g : E → ℝ} {grad : E} {zHat : E}
    (hzHat : zHat ∈ Ω) (hmin : IsMinOn g Ω zHat) (hg : HasFDerivAt g (innerSL ℝ grad) zHat) :
    -grad ∈ Optimization.normalCone Ω zHat := by
  rw [Optimization.mem_normalCone_iff]
  refine ⟨hzHat, fun z hz ↦ ?_⟩
  rw [inner_neg_left, neg_nonpos]
  let k : ℝ → ℝ := fun t ↦ g (zHat + t • (z - zHat))
  have hk_d : HasDerivAt k ⟪grad, z - zHat⟫_ℝ (0 : ℝ) := by
    have hline : HasDerivAt (fun t : ℝ ↦ zHat + t • (z - zHat)) (z - zHat) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - zHat)).const_add zHat
    have h0 : zHat + (0 : ℝ) • (z - zHat) = zHat := by simp
    have hh0 : HasFDerivAt g (innerSL ℝ grad) (zHat + (0 : ℝ) • (z - zHat)) :=
      h0.symm ▸ hg
    exact hh0.comp_hasDerivAt (0 : ℝ) hline
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hk_d.hasDerivWithinAt
  have hge : ∀ t ∈ Ioo (0 : ℝ) 1, (0 : ℝ) ≤ slope k 0 t := fun t ht ↦ by
    have hmem : zHat + t • (z - zHat) ∈ Ω := by
      rw [show zHat + t • (z - zHat) = (1 - t) • zHat + t • z by module]
      exact hΩ hzHat hz (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hm : g zHat ≤ g (zHat + t • (z - zHat)) := hmin hmem
    simp only [slope_def_field, k, sub_zero, zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.mpr hm) ht.1.le
  exact ge_of_tendsto hslope (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hge)

/-- **Section 3.1 normal-cone stationarity** (`MinibatchGP.tex:509-510`):
for `zHat = (relaxedProx phi f y X lam beta gamma zBar).2`, there exists a normal vector
`n ∈ Optimization.normalCone (Optimization.productSet X) zHat` such that
`gradient (reducedFullObj phi f y lam beta) zHat + n = gradient (relaxedMoreauEnv ...) zBar`,
whence `‖gradient (reducedFullObj ...) zHat + n‖ = ‖gradient (relaxedMoreauEnv ...) zBar‖`. -/
theorem exists_normalCone_add_gradient_eq_gradient_relaxedMoreauEnv (hN : 0 < N)
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta gamma : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : U_f * H_f < gamma)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) (zBar : LatentSpace n) :
    let zHat := (relaxedProx phi f y X lam beta gamma zBar).2
    ∃ n_cone ∈ Optimization.normalCone (Optimization.productSet X) zHat,
      gradient (reducedFullObj phi f y lam beta) zHat + n_cone =
        gradient (relaxedMoreauEnv phi f y X lam beta gamma) zBar := by
  intro zHat
  have hf_tuple := regularObservations_iff.mp hf
  have hcont : ∀ i, ContinuousOn (f i) (X i) := fun i ↦ (hf_tuple.2.2.1 i).continuous.continuousOn
  have hex := exists_relaxedProx_min hN phi f y hlam hbeta gamma hXc hXn hcont zBar
  have hzHat : zHat ∈ Optimization.productSet X := relaxedProx_snd_mem hex
  have hred := relaxedMoreauEnv_eq_reducedFullObj hN phi f y hlam hbeta gamma hXc hXn hcont zBar
  have hdiff_ψ := differentiable_reducedFullObj phi y lam beta hf_tuple.2.2.1 zHat
  have hgrad_ψ : HasFDerivAt (reducedFullObj phi f y lam beta)
      (innerSL ℝ (gradient (reducedFullObj phi f y lam beta) zHat)) zHat := by
    refine hdiff_ψ.hasGradientAt.hasFDerivAt.congr_fderiv ?_
    ext v
    simp
  have hgrad_prox : HasFDerivAt (fun z : LatentSpace n ↦ (gamma / 2) * ‖z - zBar‖ ^ 2)
      (innerSL ℝ (gamma • (zHat - zBar))) zHat := by
    have hn : HasFDerivAt (fun z : LatentSpace n ↦ ‖z - zBar‖ ^ 2)
        (innerSL ℝ ((2 : ℝ) • (zHat - zBar))) zHat := by
      have hc := (hasStrictFDerivAt_norm_sq (zHat - zBar)).hasFDerivAt.comp zHat
        ((hasFDerivAt_id zHat).sub_const zBar)
      refine hc.congr_fderiv ?_
      ext v; simp
    refine (hn.const_mul (gamma / 2)).congr_fderiv ?_
    ext v; simp; ring
  have hsum : HasFDerivAt
      (fun z : LatentSpace n ↦ reducedFullObj phi f y lam beta z + (gamma / 2) * ‖z - zBar‖ ^ 2)
      (innerSL ℝ (gradient (reducedFullObj phi f y lam beta) zHat + gamma • (zHat - zBar)))
      zHat := by
    refine (hgrad_ψ.add hgrad_prox).congr_fderiv ?_
    ext v
    simp
  have hnc := normalCone_of_isMinOn_hasFDerivAt
    (Optimization.convex_productSet hXconv) hzHat hred.1 hsum
  refine ⟨-(gradient (reducedFullObj phi f y lam beta) zHat + gamma • (zHat - zBar)), hnc, ?_⟩
  rw [gradient_relaxedMoreauEnv_eq hN phi hlam hbeta hgamma hXconv hXc hXn hf zBar]
  module

end NormalConeStationarity

end Papers.arxiv_2306_00307
