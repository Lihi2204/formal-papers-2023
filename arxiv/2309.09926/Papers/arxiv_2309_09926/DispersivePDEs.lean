module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan,
   "Exponential approximation space reconstruction WENO scheme for dispersive PDEs",
   arXiv:2309.09926, https://arxiv.org/abs/2309.09926, DOI: https://doi.org/10.1002/mma.9720.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.KortewegDeVries.ConservationLaws
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Prototype Dispersive PDEs, SSP-RK3 Time Stepping, Discrete Norms, and Tension Categories

Formalization of the 1D and 2D prototype dispersive PDEs, KdV and Rosenau–Hyman $K(n,n)$
solution predicates, conservative method-of-lines semidiscretization, third-order SSP-RK3 time
integration, CFL time-step bounds, discrete $L^\infty$/$L^1$ norms, and tension parameter
classification from Appendix A (`arXiv:2309.09926`).

## Main declarations

- **PDE predicates (`lines 117–138`)**:
  `Papers.arxiv_2309_09926.IsPrototypeDispersiveSolOn`,
  `Papers.arxiv_2309_09926.IsPrototypeDispersiveSol`,
  `Papers.arxiv_2309_09926.IsPrototypeDispersiveSol2DOn`,
  `Papers.arxiv_2309_09926.IsPrototypeDispersiveSol2D`,
  `Papers.arxiv_2309_09926.IsKdVSol`,
  `Papers.arxiv_2309_09926.isKdVSol_iff_tauCeti`,
  `Papers.arxiv_2309_09926.isKdVSol_iff_prototype`,
  `Papers.arxiv_2309_09926.IsZeroDispKdVSol`,
  `Papers.arxiv_2309_09926.isZeroDispKdVSol_iff_tauCeti`,
  `Papers.arxiv_2309_09926.IsRosenauHymanSolOn`.
- **MOL, SSP-RK3, CFL, discrete norms (`lines 177, 682–715`)**:
  `Papers.arxiv_2309_09926.molSemidiscreteRhs`,
  `Papers.arxiv_2309_09926.molSemidiscreteRhs_sum_Icc`,
  `Papers.arxiv_2309_09926.sspRk3Step`,
  `Papers.arxiv_2309_09926.sspRk3Step_eq_stages`,
  `Papers.arxiv_2309_09926.sspRk3Step_eq_forwardEuler`,
  `Papers.arxiv_2309_09926.sspRk3Step_strong_stability`,
  `Papers.arxiv_2309_09926.sspRk3Step_const`,
  `Papers.arxiv_2309_09926.sspRk3Step_eq_stageOut_and_isOrderThree`,
  `Papers.arxiv_2309_09926.cflTimeStepBound`,
  `Papers.arxiv_2309_09926.defaultCFL`,
  `Papers.arxiv_2309_09926.discreteLInfNorm`,
  `Papers.arxiv_2309_09926.discreteL1Norm`.
- **Tension categories (`lines 1273–1279`)**:
  `Papers.arxiv_2309_09926.TensionCategory`,
  `Papers.arxiv_2309_09926.classifyTensionParam`.

## Source correspondence

`Dispersive_LR.tex`: `\label{eqn:A}` (117–123), `\label{KdV}`
(125–128), `\label{eqn0b}` (134–137), MOL (177), `\label{eqn:TVD}` (685–692), `\label{timestep}`
(694–697), discrete error norms (712), Appendix A (1273–1279). (Benchmark Examples 1–6 and
Erratum 7 appear in `LinearKdVBenchmarks.lean` and `CompactonBenchmarks.lean`.)

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2309_09926

/-! ### 1. Classical PDE Solution Predicates and Bridges -/

section PdePredicates

/-- Classical solution predicate for $u_t + f(u)_x + g(u)_{xxx} = 0$ on `Ω × T`. -/
def IsPrototypeDispersiveSolOn (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω T : Set ℝ) : Prop :=
  ∀ t ∈ T, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ u s x) t ∧
      ContDiffAt ℝ 1 (fun y ↦ f (u t y)) x ∧
      ContDiffAt ℝ 3 (fun y ↦ g (u t y)) x ∧
      deriv (fun s ↦ u s x) t + deriv (fun y ↦ f (u t y)) x +
        iteratedDeriv 3 (fun y ↦ g (u t y)) x = 0

lemma isPrototypeDispersiveSolOn_def (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Ω T : Set ℝ) :
    IsPrototypeDispersiveSolOn f g u Ω T =
      (∀ t ∈ T, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
          ContDiffAt ℝ 1 (fun y ↦ f (u t y)) x ∧
          ContDiffAt ℝ 3 (fun y ↦ g (u t y)) x ∧
          deriv (fun s ↦ u s x) t + deriv (fun y ↦ f (u t y)) x +
            iteratedDeriv 3 (fun y ↦ g (u t y)) x = 0) := by rfl

@[simp, grind =] lemma isPrototypeDispersiveSolOn_iff {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {Ω T : Set ℝ} :
    IsPrototypeDispersiveSolOn f g u Ω T ↔
      ∀ t ∈ T, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
          ContDiffAt ℝ 1 (fun y ↦ f (u t y)) x ∧
          ContDiffAt ℝ 3 (fun y ↦ g (u t y)) x ∧
          deriv (fun s ↦ u s x) t + deriv (fun y ↦ f (u t y)) x +
            iteratedDeriv 3 (fun y ↦ g (u t y)) x = 0 := by
  rw [isPrototypeDispersiveSolOn_def]

/-- Domain monotonicity for `IsPrototypeDispersiveSolOn`. -/
theorem IsPrototypeDispersiveSolOn.mono {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {Ω Ω' T T' : Set ℝ} (h : IsPrototypeDispersiveSolOn f g u Ω' T')
    (hΩ : Ω ⊆ Ω') (hT : T ⊆ T') : IsPrototypeDispersiveSolOn f g u Ω T := by
  rw [isPrototypeDispersiveSolOn_iff] at h ⊢
  exact fun t ht x hx ↦ h t (hT ht) x (hΩ hx)

/-- Global classical solution predicate for $u_t + f(u)_x + g(u)_{xxx} = 0$ on `ℝ × ℝ`. -/
def IsPrototypeDispersiveSol (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsPrototypeDispersiveSolOn f g u Set.univ Set.univ

lemma isPrototypeDispersiveSol_def (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsPrototypeDispersiveSol f g u = IsPrototypeDispersiveSolOn f g u Set.univ Set.univ := by rfl

@[simp, grind =] lemma isPrototypeDispersiveSol_iff {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsPrototypeDispersiveSol f g u ↔
      ∀ t x : ℝ,
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
          ContDiffAt ℝ 1 (fun y ↦ f (u t y)) x ∧
          ContDiffAt ℝ 3 (fun y ↦ g (u t y)) x ∧
          deriv (fun s ↦ u s x) t + deriv (fun y ↦ f (u t y)) x +
            iteratedDeriv 3 (fun y ↦ g (u t y)) x = 0 := by
  simp [isPrototypeDispersiveSol_def]

/-- Restriction of a global `IsPrototypeDispersiveSol` to any `Ω × T`. -/
theorem IsPrototypeDispersiveSol.isPrototypeDispersiveSolOn {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsPrototypeDispersiveSol f g u) (Ω T : Set ℝ) :
    IsPrototypeDispersiveSolOn f g u Ω T := by
  rw [isPrototypeDispersiveSol_def] at h
  exact h.mono (Set.subset_univ Ω) (Set.subset_univ T)

/-- Classical solution predicate for the 2D dispersion equation $u_t + u_{xxx} + u_{yyy} = 0$
on `Ωx × Ωy × T`. -/
def IsPrototypeDispersiveSol2DOn (u : ℝ → ℝ → ℝ → ℝ) (Ωx Ωy T : Set ℝ) : Prop :=
  ∀ t ∈ T, ∀ x ∈ Ωx, ∀ y ∈ Ωy,
    DifferentiableAt ℝ (fun s ↦ u s x y) t ∧
      ContDiffAt ℝ 3 (fun ξ ↦ u t ξ y) x ∧
      ContDiffAt ℝ 3 (fun η ↦ u t x η) y ∧
      deriv (fun s ↦ u s x y) t + iteratedDeriv 3 (fun ξ ↦ u t ξ y) x +
        iteratedDeriv 3 (fun η ↦ u t x η) y = 0

lemma isPrototypeDispersiveSol2DOn_def (u : ℝ → ℝ → ℝ → ℝ) (Ωx Ωy T : Set ℝ) :
    IsPrototypeDispersiveSol2DOn u Ωx Ωy T =
      (∀ t ∈ T, ∀ x ∈ Ωx, ∀ y ∈ Ωy,
        DifferentiableAt ℝ (fun s ↦ u s x y) t ∧
          ContDiffAt ℝ 3 (fun ξ ↦ u t ξ y) x ∧
          ContDiffAt ℝ 3 (fun η ↦ u t x η) y ∧
          deriv (fun s ↦ u s x y) t + iteratedDeriv 3 (fun ξ ↦ u t ξ y) x +
            iteratedDeriv 3 (fun η ↦ u t x η) y = 0) := by rfl

@[simp, grind =] lemma isPrototypeDispersiveSol2DOn_iff {u : ℝ → ℝ → ℝ → ℝ}
    {Ωx Ωy T : Set ℝ} :
    IsPrototypeDispersiveSol2DOn u Ωx Ωy T ↔
      ∀ t ∈ T, ∀ x ∈ Ωx, ∀ y ∈ Ωy,
        DifferentiableAt ℝ (fun s ↦ u s x y) t ∧
          ContDiffAt ℝ 3 (fun ξ ↦ u t ξ y) x ∧
          ContDiffAt ℝ 3 (fun η ↦ u t x η) y ∧
          deriv (fun s ↦ u s x y) t + iteratedDeriv 3 (fun ξ ↦ u t ξ y) x +
            iteratedDeriv 3 (fun η ↦ u t x η) y = 0 := by
  rw [isPrototypeDispersiveSol2DOn_def]

/-- Domain monotonicity for `IsPrototypeDispersiveSol2DOn`. -/
theorem IsPrototypeDispersiveSol2DOn.mono {u : ℝ → ℝ → ℝ → ℝ}
    {Ωx Ωx' Ωy Ωy' T T' : Set ℝ} (h : IsPrototypeDispersiveSol2DOn u Ωx' Ωy' T')
    (hx : Ωx ⊆ Ωx') (hy : Ωy ⊆ Ωy') (hT : T ⊆ T') :
    IsPrototypeDispersiveSol2DOn u Ωx Ωy T := by
  rw [isPrototypeDispersiveSol2DOn_iff] at h ⊢
  exact fun t ht x hx' y hy' ↦ h t (hT ht) x (hx hx') y (hy hy')

/-- Global classical solution predicate for $u_t + u_{xxx} + u_{yyy} = 0$ on `ℝ × ℝ × ℝ`. -/
def IsPrototypeDispersiveSol2D (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  IsPrototypeDispersiveSol2DOn u Set.univ Set.univ Set.univ

lemma isPrototypeDispersiveSol2D_def (u : ℝ → ℝ → ℝ → ℝ) :
    IsPrototypeDispersiveSol2D u =
      IsPrototypeDispersiveSol2DOn u Set.univ Set.univ Set.univ := by rfl

@[simp, grind =] lemma isPrototypeDispersiveSol2D_iff {u : ℝ → ℝ → ℝ → ℝ} :
    IsPrototypeDispersiveSol2D u ↔
      ∀ t x y : ℝ,
        DifferentiableAt ℝ (fun s ↦ u s x y) t ∧
          ContDiffAt ℝ 3 (fun ξ ↦ u t ξ y) x ∧
          ContDiffAt ℝ 3 (fun η ↦ u t x η) y ∧
          deriv (fun s ↦ u s x y) t + iteratedDeriv 3 (fun ξ ↦ u t ξ y) x +
            iteratedDeriv 3 (fun η ↦ u t x η) y = 0 := by
  simp [isPrototypeDispersiveSol2D_def]

/-- Restriction of a global `IsPrototypeDispersiveSol2D` to any `Ωx × Ωy × T`. -/
theorem IsPrototypeDispersiveSol2D.isPrototypeDispersiveSol2DOn {u : ℝ → ℝ → ℝ → ℝ}
    (h : IsPrototypeDispersiveSol2D u) (Ωx Ωy T : Set ℝ) :
    IsPrototypeDispersiveSol2DOn u Ωx Ωy T := by
  rw [isPrototypeDispersiveSol2D_def] at h
  exact h.mono (Set.subset_univ Ωx) (Set.subset_univ Ωy) (Set.subset_univ T)

/-- Global classical solution predicate for KdV: $u_t + a u u_x + u_{xxx} = 0$ (`eqn:KdV`). -/
def IsKdVSol (a : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (u t)) ∧
    (∀ t x : ℝ,
      deriv (fun s ↦ u s x) t + a * u t x * deriv (u t) x + iteratedDeriv 3 (u t) x = 0)

lemma isKdVSol_def (a : ℝ) (u : ℝ → ℝ → ℝ) :
    IsKdVSol a u =
      ((∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (u t)) ∧
        (∀ t x : ℝ,
          deriv (fun s ↦ u s x) t + a * u t x * deriv (u t) x +
            iteratedDeriv 3 (u t) x = 0)) := by rfl

@[simp, grind =] lemma isKdVSol_iff {a : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdVSol a u ↔
      (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (u t)) ∧
        (∀ t x : ℝ,
          deriv (fun s ↦ u s x) t + a * u t x * deriv (u t) x +
            iteratedDeriv 3 (u t) x = 0) := by
  rw [isKdVSol_def]

/-- Equivalence between `IsKdVSol a u` and `PaperLib.PDE.IsKdVSolution 1 a u`. -/
theorem isKdVSol_iff_tauCeti (a : ℝ) (u : ℝ → ℝ → ℝ) :
    IsKdVSol a u ↔ PaperLib.PDE.IsKdVSolution 1 a u := by
  rw [isKdVSol_iff, PaperLib.PDE.isKdVSolution_iff]
  constructor <;> rintro ⟨hdt, hC3, hpde⟩ <;> refine ⟨hdt, hC3, fun t x ↦ ?_⟩ <;>
    linarith [hpde t x]

/-- Equivalence between `IsKdVSol a u` and `IsPrototypeDispersiveSol (fun y ↦ (a / 2) * y ^ 2) id u`
whenever each time slice `u t` is `C^3`. -/
theorem isKdVSol_iff_prototype (a : ℝ) {u : ℝ → ℝ → ℝ} (hu : ∀ t : ℝ, ContDiff ℝ 3 (u t)) :
    IsKdVSol a u ↔ IsPrototypeDispersiveSol (fun y ↦ (a / 2) * y ^ 2) id u := by
  have hflux : ∀ t x : ℝ,
      ContDiffAt ℝ 1 (fun y ↦ (a / 2) * u t y ^ 2) x ∧
        deriv (fun y ↦ (a / 2) * u t y ^ 2) x = a * u t x * deriv (u t) x := fun t x ↦ by
    have hf1 : ContDiff ℝ 1 (fun y ↦ (a / 2) * u t y ^ 2) :=
      contDiff_const.mul (((hu t).of_le (by norm_num)).pow 2)
    have hdu : HasDerivAt (u t) (deriv (u t) x) x :=
      ((hu t).differentiable (by norm_num) x).hasDerivAt
    exact ⟨hf1.contDiffAt, (((hdu.pow 2).const_mul (a / 2)).congr_deriv (by ring)).deriv⟩
  rw [isKdVSol_iff, isPrototypeDispersiveSol_iff]
  constructor
  · rintro ⟨hdt, _, hpde⟩ t x
    obtain ⟨hf1, hfd⟩ := hflux t x
    refine ⟨hdt t x, hf1, (hu t).contDiffAt, ?_⟩
    rw [hfd]; exact hpde t x
  · intro hprot
    refine ⟨fun t x ↦ (hprot t x).1, hu, fun t x ↦ ?_⟩
    have hpde := (hprot t x).2.2.2
    rw [(hflux t x).2] at hpde; exact hpde

/-- Global classical solution predicate for the zero-dispersion KdV equation
$u_t + (u^2 / 2)_x + \varepsilon u_{xxx} = 0$. -/
def IsZeroDispKdVSol (ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ t : ℝ, ContDiff ℝ 3 (u t)) ∧
    (∀ t x : ℝ,
      deriv (fun s ↦ u s x) t + deriv (fun y ↦ u t y ^ 2 / 2) x +
        ε * iteratedDeriv 3 (u t) x = 0)

lemma isZeroDispKdVSol_def (ε : ℝ) (u : ℝ → ℝ → ℝ) :
    IsZeroDispKdVSol ε u =
      ((∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (u t)) ∧
        (∀ t x : ℝ,
          deriv (fun s ↦ u s x) t + deriv (fun y ↦ u t y ^ 2 / 2) x +
            ε * iteratedDeriv 3 (u t) x = 0)) := by rfl

@[simp, grind =] lemma isZeroDispKdVSol_iff {ε : ℝ} {u : ℝ → ℝ → ℝ} :
    IsZeroDispKdVSol ε u ↔
      (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
        (∀ t : ℝ, ContDiff ℝ 3 (u t)) ∧
        (∀ t x : ℝ,
          deriv (fun s ↦ u s x) t + deriv (fun y ↦ u t y ^ 2 / 2) x +
            ε * iteratedDeriv 3 (u t) x = 0) := by
  rw [isZeroDispKdVSol_def]

/-- Equivalence between `IsZeroDispKdVSol ε u` and `PaperLib.PDE.IsKdVSolution ε 1 u`. -/
theorem isZeroDispKdVSol_iff_tauCeti (ε : ℝ) (u : ℝ → ℝ → ℝ) :
    IsZeroDispKdVSol ε u ↔ PaperLib.PDE.IsKdVSolution ε 1 u := by
  have hflux : ∀ (hC3 : ∀ t : ℝ, ContDiff ℝ 3 (u t)) (t x : ℝ),
      deriv (fun y ↦ u t y ^ 2 / 2) x = 1 * u t x * deriv (u t) x := fun hC3 t x ↦ by
    have hdu : HasDerivAt (u t) (deriv (u t) x) x :=
      ((hC3 t).differentiable (by norm_num) x).hasDerivAt
    exact (((hdu.pow 2).div_const 2).congr_deriv (by ring)).deriv
  rw [isZeroDispKdVSol_iff, PaperLib.PDE.isKdVSolution_iff]
  constructor <;> rintro ⟨hdt, hC3, hpde⟩ <;> refine ⟨hdt, hC3, fun t x ↦ ?_⟩
  · have h := hpde t x; rw [hflux hC3 t x] at h; linarith
  · have h := hpde t x; rw [hflux hC3 t x]; linarith

/-- Classical solution predicate for the Rosenau–Hyman $K(n,n)$ equation
$u_t + (u^n)_x + (u^n)_{xxx} = 0$ (`eqn0b`) on `Ω × T`. -/
def IsRosenauHymanSolOn (n : ℕ) (u : ℝ → ℝ → ℝ) (Ω T : Set ℝ) : Prop :=
  IsPrototypeDispersiveSolOn (fun y ↦ y ^ n) (fun y ↦ y ^ n) u Ω T

lemma isRosenauHymanSolOn_def (n : ℕ) (u : ℝ → ℝ → ℝ) (Ω T : Set ℝ) :
    IsRosenauHymanSolOn n u Ω T =
      IsPrototypeDispersiveSolOn (fun y ↦ y ^ n) (fun y ↦ y ^ n) u Ω T := by rfl

@[simp, grind =] lemma isRosenauHymanSolOn_iff {n : ℕ} {u : ℝ → ℝ → ℝ} {Ω T : Set ℝ} :
    IsRosenauHymanSolOn n u Ω T ↔
      ∀ t ∈ T, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
          ContDiffAt ℝ 1 (fun y ↦ u t y ^ n) x ∧
          ContDiffAt ℝ 3 (fun y ↦ u t y ^ n) x ∧
          deriv (fun s ↦ u s x) t + deriv (fun y ↦ u t y ^ n) x +
            iteratedDeriv 3 (fun y ↦ u t y ^ n) x = 0 := by
  simp [isRosenauHymanSolOn_def]

/-- Domain monotonicity for `IsRosenauHymanSolOn`. -/
theorem IsRosenauHymanSolOn.mono {n : ℕ} {u : ℝ → ℝ → ℝ} {Ω Ω' T T' : Set ℝ}
    (h : IsRosenauHymanSolOn n u Ω' T') (hΩ : Ω ⊆ Ω') (hT : T ⊆ T') :
    IsRosenauHymanSolOn n u Ω T := by
  rw [isRosenauHymanSolOn_def] at h ⊢
  exact IsPrototypeDispersiveSolOn.mono h hΩ hT

end PdePredicates

/-! ### 2. Method of Lines, SSP-RK3 Time Stepping, CFL Bound, and Discrete Norms -/

section Discretization

/-- Conservative method-of-lines semidiscrete right-hand side at cell `i : ℤ`:
`-(Fhat i - Fhat (i - 1)) / Δx - (Ghat i - Ghat (i - 1)) / Δx ^ 3`. -/
noncomputable def molSemidiscreteRhs (Δx : ℝ) (Fhat Ghat : ℤ → ℝ) (i : ℤ) : ℝ :=
  -(Fhat i - Fhat (i - 1)) / Δx - (Ghat i - Ghat (i - 1)) / Δx ^ 3

lemma molSemidiscreteRhs_def (Δx : ℝ) (Fhat Ghat : ℤ → ℝ) (i : ℤ) :
    molSemidiscreteRhs Δx Fhat Ghat i =
      -(Fhat i - Fhat (i - 1)) / Δx - (Ghat i - Ghat (i - 1)) / Δx ^ 3 := by rfl

@[simp, grind =] lemma molSemidiscreteRhs_apply (Δx : ℝ) (Fhat Ghat : ℤ → ℝ) (i : ℤ) :
    molSemidiscreteRhs Δx Fhat Ghat i =
      -((Fhat i - Fhat (i - 1)) / Δx) - (Ghat i - Ghat (i - 1)) / Δx ^ 3 := by
  rw [molSemidiscreteRhs_def, neg_div]

theorem molSemidiscreteRhs_const (Δx c₁ c₂ : ℝ) (i : ℤ) :
    molSemidiscreteRhs Δx (fun _ ↦ c₁) (fun _ ↦ c₂) i = 0 := by simp

private lemma sum_Icc_sub_pred_int (H : ℤ → ℝ) (iMin : ℤ) (k : ℕ) :
    ∑ i ∈ Finset.Icc iMin (iMin + (k : ℤ)), (H i - H (i - 1)) = H (iMin + k) - H (iMin - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsucc : Finset.Icc iMin (iMin + ((m + 1 : ℕ) : ℤ)) =
        insert (iMin + ((m + 1 : ℕ) : ℤ)) (Finset.Icc iMin (iMin + (m : ℤ))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : iMin + ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc iMin (iMin + (m : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    have hpred : iMin + ((m + 1 : ℕ) : ℤ) - 1 = iMin + (m : ℤ) := by omega
    rw [hsucc, Finset.sum_insert hnot, ih, hpred]
    ring

/-- Exact conservative telescoping of `molSemidiscreteRhs` over `[iMin, iMax]` (`iMin ≤ iMax`). -/
theorem molSemidiscreteRhs_sum_Icc (Δx : ℝ) (Fhat Ghat : ℤ → ℝ) {iMin iMax : ℤ}
    (h : iMin ≤ iMax) :
    ∑ i ∈ Finset.Icc iMin iMax, molSemidiscreteRhs Δx Fhat Ghat i =
      -(Fhat iMax - Fhat (iMin - 1)) / Δx - (Ghat iMax - Ghat (iMin - 1)) / Δx ^ 3 := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
  have hk' : iMax = iMin + (k : ℤ) := by linarith
  subst hk'
  simp_rw [molSemidiscreteRhs_def]
  rw [Finset.sum_sub_distrib]
  simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, sum_Icc_sub_pred_int]

/-- Third-order SSP Runge–Kutta step (`eqn:TVD`), defined via PaperLib's
`shuOsherStages`. -/
noncomputable def sspRk3Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rhs : E → E) (dt : ℝ) (u : E) : E :=
  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs dt u 3

lemma sspRk3Step_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rhs : E → E) (dt : ℝ) (u : E) :
    sspRk3Step rhs dt u = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs dt u 3 := by rfl

private lemma sspRk3_stage_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rhs : E → E) (dt : ℝ) (u : E) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs dt u 1 = u + dt • rhs u := by
  have h := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution rhs dt u) 1).symm
  rw [Fin.sum_univ_three] at h
  simpa [shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
    shuOsherRK3Tableau_matrix_of_le (show (1 : Fin 3) ≤ 2 by decide)] using h

private lemma sspRk3_stage_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rhs : E → E) (dt : ℝ) (u : E) :
    let u₁ := u + dt • rhs u
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta rhs dt u 2 =
      (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • u₁ + (1 / 4 * dt) • rhs u₁ := by
  dsimp only
  have h := (ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution rhs dt u) 2).symm
  rw [Fin.sum_univ_three] at h
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherRK3Tableau_matrix_two_zero,
    shuOsherRK3Tableau_matrix_two_one,
    shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)),
    zero_smul, add_zero, shuOsherStages_zero, sspRk3_stage_one] at h
  rw [h]; module

/-- Explicit three-stage expansion of `sspRk3Step` matching `eqn:TVD`. -/
theorem sspRk3Step_eq_stages {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rhs : E → E) (dt : ℝ) (u : E) :
    let u₁ := u + dt • rhs u
    let u₂ := (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • u₁ + (1 / 4 * dt) • rhs u₁
    sspRk3Step rhs dt u = (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • u₂ + (2 / 3 * dt) • rhs u₂ := by
  dsimp only
  rw [sspRk3Step_def, shuOsherStages_three_eq_stageOut,
    ButcherTableau.stageOut_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherRK3Tableau_weights_zero,
    shuOsherRK3Tableau_weights_one,
    shuOsherRK3Tableau_weights_two,
    shuOsherStages_zero, sspRk3_stage_one, sspRk3_stage_two]
  module

/-- Forward-Euler convex-combination representation of `sspRk3Step`. -/
theorem sspRk3Step_eq_forwardEuler {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rhs : E → E) (dt : ℝ) (u : E) :
    let u₁ := forwardEulerStep rhs dt u
    let u₂ := (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • forwardEulerStep rhs dt u₁
    sspRk3Step rhs dt u =
      (1 / 3 : ℝ) • u + (2 / 3 : ℝ) • forwardEulerStep rhs dt u₂ := by
  dsimp only; rw [sspRk3Step_eq_stages]
  have hu₂ : (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • forwardEulerStep rhs dt
      (forwardEulerStep rhs dt u) =
      (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • (u + dt • rhs u) + (1 / 4 * dt) • rhs (u + dt • rhs u) := by
    simp only [forwardEulerStep_apply]; module
  rw [hu₂, forwardEulerStep_apply]; module

@[simp, grind =] lemma sspRk3Step_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rhs : E → E) (u : E) : sspRk3Step rhs 0 u = u := by
  rw [sspRk3Step_eq_stages]; simp only [zero_smul, add_zero, mul_zero]; module

/-- Equilibrium / constant-state preservation: if `rhs u = 0`, `sspRk3Step rhs dt u = u`. -/
theorem sspRk3Step_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    {rhs : E → E} {u : E} (hrhs : rhs u = 0) (dt : ℝ) : sspRk3Step rhs dt u = u := by
  rw [sspRk3Step_eq_stages]
  have hu₁ : u + dt • rhs u = u := by rw [hrhs, smul_zero, add_zero]
  have hu₂ : (3 / 4 : ℝ) • u + (1 / 4 : ℝ) • (u + dt • rhs u) +
      (1 / 4 * dt) • rhs (u + dt • rhs u) = u := by
    rw [hu₁, hrhs, smul_zero, add_zero]; module
  rw [hu₂, hrhs, smul_zero, add_zero]; module

/-- Strong stability preservation for `sspRk3Step` via `shuOsherRK3_strong_stability`. -/
theorem sspRk3Step_strong_stability {E : Type*} [AddCommGroup E] [Module ℝ E]
    {J : E → ℝ} {rhs : E → E} {τ_FE dt : ℝ} (u : E) (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ w : E,
      J (forwardEulerStep rhs τ w) ≤ J w)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ τ_FE) : J (sspRk3Step rhs dt u) ≤ J u := by
  rw [sspRk3Step_def]
  exact (shuOsherRK3_strong_stability u hJ hFE hdt_nonneg hdt_le).2

/-- Butcher tableau bridge: `sspRk3Step` agrees with the stage readout of `shuOsherRK3Tableau`,
whose stages solve the tableau equations and satisfy the classical order-3 conditions. -/
theorem sspRk3Step_eq_stageOut_and_isOrderThree {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rhs : E → E) (dt : ℝ) (u : E) :
    let Y : Fin 3 → E := fun i ↦ shuOsherStages
      shuOsherRK3Alpha shuOsherRK3Beta rhs dt u i
    sspRk3Step rhs dt u = shuOsherRK3Tableau.stageOut rhs dt u Y ∧
      shuOsherRK3Tableau.IsStageSolution rhs dt u Y ∧
      shuOsherRK3Tableau.IsOrderThree := by
  rw [sspRk3Step_def]
  exact ⟨shuOsherStages_three_eq_stageOut rhs dt u,
    shuOsherRK3Tableau_isStageSolution rhs dt u,
    shuOsherRK3Tableau_isOrderThree⟩

/-- Explicit CFL time-step bound (`eqn:timestep`):
$\min(\mathrm{CFL}\cdot \Delta x^{5/3}/\max |f'(u)|, \mathrm{CFL}\cdot \Delta x^3/\max |g'(u)|)$. -/
noncomputable def cflTimeStepBound (cfl Δx maxF' maxG' : ℝ) : ℝ :=
  min (cfl * Δx ^ ((5 : ℝ) / 3) / maxF') (cfl * Δx ^ 3 / maxG')

lemma cflTimeStepBound_def (cfl Δx maxF' maxG' : ℝ) :
    cflTimeStepBound cfl Δx maxF' maxG' =
      min (cfl * Δx ^ ((5 : ℝ) / 3) / maxF') (cfl * Δx ^ 3 / maxG') := by rfl

/-- Positivity of `cflTimeStepBound` under strictly positive inputs. -/
theorem cflTimeStepBound_pos {cfl Δx maxF' maxG' : ℝ}
    (hcfl : 0 < cfl) (hΔx : 0 < Δx) (hF : 0 < maxF') (hG : 0 < maxG') :
    0 < cflTimeStepBound cfl Δx maxF' maxG' := by
  rw [cflTimeStepBound_def]
  exact lt_min (div_pos (mul_pos hcfl (Real.rpow_pos_of_pos hΔx _)) hF)
    (div_pos (mul_pos hcfl (pow_pos hΔx 3)) hG)

/-- Convective upper bound for `cflTimeStepBound`. -/
theorem cflTimeStepBound_le_convection (cfl Δx maxF' maxG' : ℝ) :
    cflTimeStepBound cfl Δx maxF' maxG' ≤ cfl * Δx ^ ((5 : ℝ) / 3) / maxF' := by
  rw [cflTimeStepBound_def]; exact min_le_left _ _

/-- Dispersive upper bound for `cflTimeStepBound`. -/
theorem cflTimeStepBound_le_dispersion (cfl Δx maxF' maxG' : ℝ) :
    cflTimeStepBound cfl Δx maxF' maxG' ≤ cfl * Δx ^ 3 / maxG' := by
  rw [cflTimeStepBound_def]; exact min_le_right _ _

/-- Any `dt ≤ cflTimeStepBound cfl Δx maxF' maxG'` obeys both CFL bounds
(`0 < maxF'`, `0 < maxG'`). -/
theorem mul_le_of_le_cflTimeStepBound {cfl Δx maxF' maxG' dt : ℝ}
    (hF : 0 < maxF') (hG : 0 < maxG') (hdt : dt ≤ cflTimeStepBound cfl Δx maxF' maxG') :
    dt * maxF' ≤ cfl * Δx ^ ((5 : ℝ) / 3) ∧ dt * maxG' ≤ cfl * Δx ^ 3 :=
  ⟨(le_div_iff₀ hF).mp (hdt.trans (cflTimeStepBound_le_convection cfl Δx maxF' maxG')),
    (le_div_iff₀ hG).mp (hdt.trans (cflTimeStepBound_le_dispersion cfl Δx maxF' maxG'))⟩

/-- Default Courant–Friedrichs–Lewy number `CFL = 0.3 = 3 / 10` (`line 697`). -/
noncomputable def defaultCFL : ℝ := 3 / 10

lemma defaultCFL_def : defaultCFL = 3 / 10 := by rfl

/-- Positivity of `defaultCFL`. -/
theorem defaultCFL_pos : 0 < defaultCFL := by rw [defaultCFL_def]; norm_num

/-- Discrete $L^\infty$ norm $\max_{0 \le i \le N} |f_i - g_i|$ (`line 712`). -/
noncomputable def discreteLInfNorm (N : ℕ) (f g : Fin (N + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |f i - g i|

/-- Discrete $L^1$ norm $\frac{1}{N + 1} \sum_{i=0}^N |f_i - g_i|$ (`line 712`). -/
noncomputable def discreteL1Norm (N : ℕ) (f g : Fin (N + 1) → ℝ) : ℝ :=
  (1 / (N + 1 : ℝ)) * ∑ i : Fin (N + 1), |f i - g i|

lemma discreteLInfNorm_def (N : ℕ) (f g : Fin (N + 1) → ℝ) :
    discreteLInfNorm N f g = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |f i - g i| := by rfl

lemma discreteL1Norm_def (N : ℕ) (f g : Fin (N + 1) → ℝ) :
    discreteL1Norm N f g = (1 / (N + 1 : ℝ)) * ∑ i : Fin (N + 1), |f i - g i| := by rfl

@[simp, grind =] lemma discreteLInfNorm_self (N : ℕ) (f : Fin (N + 1) → ℝ) :
    discreteLInfNorm N f f = 0 := by
  rw [discreteLInfNorm_def]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp)
    ((abs_nonneg (f 0 - f 0)).trans (Finset.le_sup' (fun i ↦ |f i - f i|) (Finset.mem_univ 0)))

@[simp, grind =] lemma discreteL1Norm_self (N : ℕ) (f : Fin (N + 1) → ℝ) :
    discreteL1Norm N f f = 0 := by simp [discreteL1Norm_def]

/-- Symmetry of `discreteLInfNorm`. -/
theorem discreteLInfNorm_comm (N : ℕ) (f g : Fin (N + 1) → ℝ) :
    discreteLInfNorm N f g = discreteLInfNorm N g f := by
  simp only [discreteLInfNorm_def, abs_sub_comm]

/-- Symmetry of `discreteL1Norm`. -/
theorem discreteL1Norm_comm (N : ℕ) (f g : Fin (N + 1) → ℝ) :
    discreteL1Norm N f g = discreteL1Norm N g f := by
  simp only [discreteL1Norm_def, abs_sub_comm]

/-- Nonnegativity of `discreteLInfNorm`. -/
theorem discreteLInfNorm_nonneg (N : ℕ) (f g : Fin (N + 1) → ℝ) :
    0 ≤ discreteLInfNorm N f g := by
  rw [discreteLInfNorm_def]
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun i : Fin (N + 1) ↦ |f i - g i|) (Finset.mem_univ 0))

/-- Nonnegativity of `discreteL1Norm`. -/
theorem discreteL1Norm_nonneg (N : ℕ) (f g : Fin (N + 1) → ℝ) :
    0 ≤ discreteL1Norm N f g := by
  rw [discreteL1Norm_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Every coordinate difference `|f i - g i|` is bounded by `discreteLInfNorm N f g`. -/
theorem abs_sub_le_discreteLInfNorm (N : ℕ) (f g : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    |f i - g i| ≤ discreteLInfNorm N f g := by
  rw [discreteLInfNorm_def]
  exact Finset.le_sup' (fun j : Fin (N + 1) ↦ |f j - g j|) (Finset.mem_univ i)

/-- Norm-domination inequality `discreteL1Norm N f g ≤ discreteLInfNorm N f g`. -/
theorem discreteL1Norm_le_discreteLInfNorm (N : ℕ) (f g : Fin (N + 1) → ℝ) :
    discreteL1Norm N f g ≤ discreteLInfNorm N f g := by
  rw [discreteL1Norm_def]
  have hsum : ∑ i : Fin (N + 1), |f i - g i| ≤ (N + 1 : ℝ) * discreteLInfNorm N f g := by
    calc ∑ i : Fin (N + 1), |f i - g i|
        ≤ ∑ _ : Fin (N + 1), discreteLInfNorm N f g :=
          Finset.sum_le_sum fun i _ ↦ abs_sub_le_discreteLInfNorm N f g i
      _ = (N + 1 : ℝ) * discreteLInfNorm N f g := by simp
  have hpos : (0 : ℝ) < N + 1 := by positivity
  calc (1 / (N + 1 : ℝ)) * ∑ i : Fin (N + 1), |f i - g i|
      ≤ (1 / (N + 1 : ℝ)) * ((N + 1 : ℝ) * discreteLInfNorm N f g) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = discreteLInfNorm N f g := by field_simp [hpos.ne']

/-- Definiteness of `discreteLInfNorm`: `discreteLInfNorm N f g = 0 ↔ f = g`. -/
theorem discreteLInfNorm_eq_zero_iff (N : ℕ) (f g : Fin (N + 1) → ℝ) :
    discreteLInfNorm N f g = 0 ↔ f = g := by
  constructor
  · intro h; ext i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (h ▸ abs_sub_le_discreteLInfNorm N f g i))
  · rintro rfl; simp

/-- Definiteness of `discreteL1Norm`: `discreteL1Norm N f g = 0 ↔ f = g`. -/
theorem discreteL1Norm_eq_zero_iff (N : ℕ) (f g : Fin (N + 1) → ℝ) :
    discreteL1Norm N f g = 0 ↔ f = g := by
  constructor
  · intro h
    rw [discreteL1Norm_def, mul_eq_zero] at h
    have hsum := h.resolve_left (by positivity)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at hsum
    ext i; exact sub_eq_zero.mp (abs_eq_zero.mp (hsum i (Finset.mem_univ i)))
  · rintro rfl; simp

end Discretization

/-! ### 3. Shared Trigonometric and Local Gluing Helpers for Benchmarks -/

section Helpers

theorem hasDerivAt_cos_linear (a b x : ℝ) :
    HasDerivAt (fun y ↦ Real.cos (a * y + b)) (-a * Real.sin (a * x + b)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  refine ((Real.hasDerivAt_cos (a * x + b)).comp x h1).congr_deriv ?_
  ring

theorem hasDerivAt_sin_linear (a b x : ℝ) :
    HasDerivAt (fun y ↦ Real.sin (a * y + b)) (a * Real.cos (a * x + b)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  refine ((Real.hasDerivAt_sin (a * x + b)).comp x h1).congr_deriv ?_
  ring

theorem iteratedDeriv_three_sin_linear (a b x : ℝ) :
    iteratedDeriv 3 (fun y ↦ Real.sin (a * y + b)) x = -a ^ 3 * Real.cos (a * x + b) := by
  have hd1 : deriv (fun y ↦ Real.sin (a * y + b)) = fun y ↦ a * Real.cos (a * y + b) :=
    funext fun y ↦ (hasDerivAt_sin_linear a b y).deriv
  have hd2 : iteratedDeriv 2 (fun y ↦ Real.sin (a * y + b)) =
      fun y ↦ -a ^ 2 * Real.sin (a * y + b) := by
    ext y; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((hasDerivAt_cos_linear a b y).const_mul a).congr_deriv (by ring)).deriv
  rw [iteratedDeriv_succ, hd2]
  exact (((hasDerivAt_sin_linear a b x).const_mul (-a ^ 2)).congr_deriv (by ring)).deriv

theorem deriv_cos_comb (c₀ c₁ c₂ a₁ b₁ a₂ b₂ x : ℝ) :
    deriv (fun y ↦ c₀ + c₁ * Real.cos (a₁ * y + b₁) + c₂ * Real.cos (a₂ * y + b₂)) x =
      -(c₁ * a₁ * Real.sin (a₁ * x + b₁) + c₂ * a₂ * Real.sin (a₂ * x + b₂)) :=
  ((((hasDerivAt_const x c₀).add ((hasDerivAt_cos_linear a₁ b₁ x).const_mul c₁)).add
    ((hasDerivAt_cos_linear a₂ b₂ x).const_mul c₂)).congr_deriv (by ring)).deriv

theorem iteratedDeriv_three_cos_comb (c₀ c₁ c₂ a₁ b₁ a₂ b₂ x : ℝ) :
    iteratedDeriv 3
        (fun y ↦ c₀ + c₁ * Real.cos (a₁ * y + b₁) + c₂ * Real.cos (a₂ * y + b₂)) x =
      c₁ * a₁ ^ 3 * Real.sin (a₁ * x + b₁) + c₂ * a₂ ^ 3 * Real.sin (a₂ * x + b₂) := by
  have hd1 : deriv (fun y ↦ c₀ + c₁ * Real.cos (a₁ * y + b₁) + c₂ * Real.cos (a₂ * y + b₂)) =
      fun y ↦ -(c₁ * a₁ * Real.sin (a₁ * y + b₁) + c₂ * a₂ * Real.sin (a₂ * y + b₂)) :=
    funext (deriv_cos_comb c₀ c₁ c₂ a₁ b₁ a₂ b₂)
  have hd2 : iteratedDeriv 2
      (fun y ↦ c₀ + c₁ * Real.cos (a₁ * y + b₁) + c₂ * Real.cos (a₂ * y + b₂)) =
      fun y ↦ -(c₁ * a₁ ^ 2 * Real.cos (a₁ * y + b₁) +
        c₂ * a₂ ^ 2 * Real.cos (a₂ * y + b₂)) := by
    ext y; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact ((((hasDerivAt_sin_linear a₁ b₁ y).const_mul (c₁ * a₁)).add
      ((hasDerivAt_sin_linear a₂ b₂ y).const_mul (c₂ * a₂))).neg.congr_deriv (by ring)).deriv
  rw [iteratedDeriv_succ, hd2]
  exact ((((hasDerivAt_cos_linear a₁ b₁ x).const_mul (c₁ * a₁ ^ 2)).add
    ((hasDerivAt_cos_linear a₂ b₂ x).const_mul (c₂ * a₂ ^ 2))).neg.congr_deriv (by ring)).deriv

theorem continuous_if_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (ha : f a = 0) (hb : f b = 0) :
    Continuous fun x ↦ if a ≤ x ∧ x ≤ b then f x else 0 := by
  have heq : (fun x : ℝ ↦ if a ≤ x ∧ x ≤ b then f x else 0) =
      fun x : ℝ ↦ if x ∈ Set.Icc a b then f x else 0 := rfl
  rw [heq]
  refine Continuous.if (fun x hx ↦ ?_) hf continuous_const
  rw [Set.ofPred_mem_eq, frontier_Icc hab] at hx
  rcases hx with rfl | rfl <;> assumption

theorem continuous_if_abs_le {r : ℝ} (hr : 0 ≤ r) (m : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hl : f (m - r) = 0) (hr0 : f (m + r) = 0) :
    Continuous fun x ↦ if |x - m| ≤ r then f x else 0 := by
  have heq : (fun x : ℝ ↦ if |x - m| ≤ r then f x else 0) =
      fun x : ℝ ↦ if m - r ≤ x ∧ x ≤ m + r then f x else 0 := by
    ext x
    congr 1
    exact propext (by rw [abs_sub_le_iff]; constructor <;> intro h <;> constructor <;> linarith)
  rw [heq]
  exact continuous_if_Icc (by linarith) hf hl hr0

/-- Local vanishing implies `IsRosenauHymanSolOn n` for `1 ≤ n`. -/
theorem isRosenauHymanSolOn_of_locally_zero {n : ℕ} (hn : 1 ≤ n) {u : ℝ → ℝ → ℝ}
    {Ω T : Set ℝ}
    (hzero : ∀ t ∈ T, ∀ x ∈ Ω, (∀ᶠ s in 𝓝 t, u s x = 0) ∧ (∀ᶠ y in 𝓝 x, u t y = 0)) :
    IsRosenauHymanSolOn n u Ω T := by
  rw [isRosenauHymanSolOn_iff]
  intro t ht x hx
  obtain ⟨hev_t, hev_x⟩ := hzero t ht x hx
  have hev_xn : (fun y ↦ u t y ^ n) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    hev_x.mono fun y hy ↦ by dsimp only; rw [hy, zero_pow (Nat.pos_iff_ne_zero.mp hn)]
  have hdt : HasDerivAt (fun s ↦ u s x) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev_t
  have hcont3 : ContDiffAt ℝ 3 (fun y ↦ u t y ^ n) x :=
    contDiffAt_const.congr_of_eventuallyEq hev_xn
  refine ⟨hdt.differentiableAt, hcont3.of_le (by norm_num), hcont3, ?_⟩
  rw [hdt.deriv, hev_xn.deriv_eq, hev_xn.iteratedDeriv_eq 3]
  simp

end Helpers

/-! ### 4. Tension Parameter Categories (`Appendix A`, lines 1273–1279) -/

section TensionCategories

/-- Appendix A empirical performance category of the tension parameter `z = λ * Δx`. -/
inductive TensionCategory where
  | catA
  | catB
  | catC
  deriving DecidableEq, Repr

/-- Classifier mapping `z = λ * Δx` to `catA` on `[0.02, 0.04]`, `catB` on `[0.06, 0.1]`,
`catC` on `(0.1, ∞)`, and `none` elsewhere. -/
noncomputable def classifyTensionParam (z : ℝ) : Option TensionCategory :=
  if (0.02 : ℝ) ≤ z ∧ z ≤ 0.04 then some .catA
  else if (0.06 : ℝ) ≤ z ∧ z ≤ 0.1 then some .catB
  else if (0.1 : ℝ) < z then some .catC
  else none

lemma classifyTensionParam_def (z : ℝ) :
    classifyTensionParam z =
      if (0.02 : ℝ) ≤ z ∧ z ≤ 0.04 then some .catA
      else if (0.06 : ℝ) ≤ z ∧ z ≤ 0.1 then some .catB
      else if (0.1 : ℝ) < z then some .catC
      else none := by rfl

@[simp, grind =] lemma classifyTensionParam_eq_catA_iff {z : ℝ} :
    classifyTensionParam z = some .catA ↔ (0.02 : ℝ) ≤ z ∧ z ≤ 0.04 := by
  rw [classifyTensionParam_def]
  split_ifs with h1 h2 h3 <;>
    simp only [Option.some.injEq, reduceCtorEq, true_iff, false_iff]
  · exact h1
  · intro _; linarith
  · intro _; linarith
  · exact h1

@[simp, grind =] lemma classifyTensionParam_eq_catB_iff {z : ℝ} :
    classifyTensionParam z = some .catB ↔ (0.06 : ℝ) ≤ z ∧ z ≤ 0.1 := by
  rw [classifyTensionParam_def]
  split_ifs with h1 h2 h3 <;>
    simp only [Option.some.injEq, reduceCtorEq, true_iff, false_iff]
  · intro _; linarith
  · exact h2
  · intro _; linarith
  · exact h2

@[simp, grind =] lemma classifyTensionParam_eq_catC_iff {z : ℝ} :
    classifyTensionParam z = some .catC ↔ (0.1 : ℝ) < z := by
  rw [classifyTensionParam_def]
  split_ifs with h1 h2 h3 <;>
    simp only [Option.some.injEq, reduceCtorEq, true_iff, false_iff]
  · linarith
  · linarith
  · exact h3
  · exact h3

/-- Benchmark tension parameter witnesses for `0.02`, `0.04`, `0.06`, `0.1`, `0.2`, `0.05`. -/
theorem classifyTensionParam_witnesses :
    classifyTensionParam 0.02 = some .catA ∧
      classifyTensionParam 0.04 = some .catA ∧
      classifyTensionParam 0.06 = some .catB ∧
      classifyTensionParam 0.1 = some .catB ∧
      classifyTensionParam 0.2 = some .catC ∧
      classifyTensionParam 0.05 = none := by
  refine ⟨classifyTensionParam_eq_catA_iff.mpr (by norm_num),
    classifyTensionParam_eq_catA_iff.mpr (by norm_num),
    classifyTensionParam_eq_catB_iff.mpr (by norm_num),
    classifyTensionParam_eq_catB_iff.mpr (by norm_num),
    classifyTensionParam_eq_catC_iff.mpr (by norm_num), ?_⟩
  rw [classifyTensionParam_def]; split_ifs <;> try rfl
  all_goals norm_num at *

end TensionCategories

end Papers.arxiv_2309_09926
