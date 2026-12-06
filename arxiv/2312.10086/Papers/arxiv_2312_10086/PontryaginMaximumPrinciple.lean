module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houssine Zine, El Mehdi Lotfi, Delfim F. M.
   Torres, Noura Yousfi, "A Necessary Optimality Condition for Extended Weighted Generalized
   Fractional Optimal Control Problems", arXiv:2312.10086, https://arxiv.org/abs/2312.10086,
   DOI: https://doi.org/10.1016/j.rico.2023.100356. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.WeightedGeneralized

import Papers.arxiv_2312_10086.Preliminaries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Weak Pontryagin Maximum Principle for Extended Weighted Generalized Fractional Optimal Control

Formalizes Section 3 of `arXiv:2312.10086v1` (*A Necessary Optimality
Condition for Extended Weighted Generalized Fractional Optimal Control Problems*):

- **EWGFOCP problem formulation** (Eqs. (10)–(16), lines 279–352): admissible controls
  `IsAdmissibleControl`, admissible state–control
  trajectories `IsAdmissiblePair`, objective functional `ewgfocpObjective`, global minimizers
  `IsEWGFOCPMinimizer`, Hamiltonian `ewgfocpHamiltonian`, augmented functional
  `ewgfocpAugmentedObjective`, Hamiltonian system `SatisfiesHamiltonianSystem`,
  and stationary condition `SatisfiesStationaryCondition`.
- **First variation of the augmented functional** (Eq. (17),
  lines 354–381): `firstVariation_augmentedObjective_eq`.
- **Main theorem (Theorem 2, lines 308–343)**: `necessary_optimality_ewgfocp` (weak Pontryagin
  maximum principle under non-vanishing control sensitivity $\partial f / \partial u \ne 0$).
- **Remark 2 specializations (Eqs. (20)–(22), items 1–3, lines 399–447)**:
  `necessary_optimality_caputoFabrizio`, `necessary_optimality_atanganaBaleanu`, and
  `necessary_optimality_weightedAtanganaBaleanu`.
- **Intended-domain non-vacuity and singular-control counterexample**:
  `ewgfocp_minimizer_witness` and `counterexample_ewgfocp_singular_control`.

## Main declarations

- `Papers.arxiv_2312_10086.IsAdmissibleControl`
- `Papers.arxiv_2312_10086.IsAdmissiblePair`
- `Papers.arxiv_2312_10086.ewgfocpObjective`
- `Papers.arxiv_2312_10086.IsEWGFOCPMinimizer`
- `Papers.arxiv_2312_10086.ewgfocpHamiltonian`
- `Papers.arxiv_2312_10086.ewgfocpAugmentedObjective`
- `Papers.arxiv_2312_10086.SatisfiesHamiltonianSystem`
- `Papers.arxiv_2312_10086.SatisfiesStationaryCondition`
- `Papers.arxiv_2312_10086.firstVariation_augmentedObjective_eq`
- `Papers.arxiv_2312_10086.necessary_optimality_ewgfocp`
- `Papers.arxiv_2312_10086.necessary_optimality_caputoFabrizio`
- `Papers.arxiv_2312_10086.necessary_optimality_atanganaBaleanu`
- `Papers.arxiv_2312_10086.necessary_optimality_weightedAtanganaBaleanu`
- `Papers.arxiv_2312_10086.ewgfocp_minimizer_witness`
- `Papers.arxiv_2312_10086.counterexample_ewgfocp_singular_control`

## Source correspondence

- `main.tex` (Section 3, lines 276–447):
  - Admissible controls $U_{ad}$ (lines 282–285): `IsAdmissibleControl`.
  - Cost functional (Eq. (10), line 291), state equation (Eq. (11), line 296), boundary
    conditions (Eq. (12), line 303): `ewgfocpObjective`, `IsAdmissiblePair`,
    `IsEWGFOCPMinimizer`.
  - Hamiltonian (Eq. (15), line 339) and augmented functional (Eq. (16), line 350):
    `ewgfocpHamiltonian`, `ewgfocpAugmentedObjective`,
    `ewgfocpAugmentedObjective_eq_ewgfocpObjective`.
  - Augmented first variation (Eqs. (17)–(19), lines 354–381):
    `firstVariation_augmentedObjective_eq`.
  - Theorem 2 (lines 308–343):
    `necessary_optimality_ewgfocp`, `SatisfiesHamiltonianSystem`, `SatisfiesStationaryCondition`.
  - Remark 2 (Eqs. (20)–(22), items 1–3, lines 399–447): `necessary_optimality_caputoFabrizio`,
    `necessary_optimality_atanganaBaleanu`, `necessary_optimality_weightedAtanganaBaleanu`.

## Formalization Notes

- **Domain notation in Section 3 (line 283 vs. lines 291–350)**: Line 283 writes
  $u : [0, T] \to U$, whereas Eqs. (10)–(16) and Theorem 2 work on a
  general compact interval $[a, b]$. We formalize the general interval $[a, b]$ ($a < b$), which
  specializes to $[0, T]$ when $a = 0$ and $b = T$.
- **Regularity domain and control sensitivity in Theorem 2 (lines 308–343)**:
  Section 3 assumes $U \subset \mathbb{R}$ is open (line 282), $L, f : [a, b] \times \mathbb{R}
  \times \mathbb{R} \to \mathbb{R}$ are differentiable (lines 305–306, strengthened to
  `ContDiffOn ℝ 1` on `[a, b] × ℝ × ℝ` to justify dominated convergence, the implicit function
  theorem, and continuity of $\lambda$), and the dynamic system is `"assumed to be controllable"`
  (line 300, informal and undefined). Because `IsEWGFOCPMinimizer` does not formalize
  controllability, abnormal (singular) minimizers can arise when $\partial f / \partial u = 0$
  along an optimal trajectory (for example $f(t, x, u) = u^2$, $L(t, x, u) = u$ on $[0, 1]$ with
  $x(0) = x(1) = 0$, whose feasible set is the singleton $\{(0, 0)\}$, yet
  $\partial \mathcal{H} / \partial u = 1 \ne 0$ for every $\lambda$, proved in
  `counterexample_ewgfocp_singular_control`). Assuming pointwise non-vanishing control sensitivity
  $\partial f / \partial u(t, x(t), u(t)) \ne 0$ on $[a, b]$ rules out singular controls and yields
  the continuous costate $\lambda(t) = -(\partial L / \partial u) / (\partial f / \partial u)$
  satisfying both Eq. (13) and Eq. (14).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2312_10086

/-! ### EWGFOCP Problem Definitions (Eqs. (10)–(16)) -/

section ProblemDefinitions

/-- Admissible control predicate $u \in U_{ad}$ on $[a, b]$: $u$ is continuous on $[a, b]$ and
takes values in $U$ throughout $[a, b]$ (Section 3, lines 282–285). -/
@[expose] def IsAdmissibleControl (U : Set ℝ) (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧ ∀ t ∈ Icc a b, u t ∈ U

/-- Definitional equivalence for `IsAdmissibleControl`. -/
@[grind =] theorem isAdmissibleControl_iff {U : Set ℝ} {a b : ℝ} {u : ℝ → ℝ} :
    IsAdmissibleControl U a b u ↔ ContinuousOn u (Icc a b) ∧ ∀ t ∈ Icc a b, u t ∈ U :=
  Iff.rfl

/-- Admissible state–control pair $(x, u)$ for the EWGFOCP (Eqs. (11)–(12),
lines 294–304): $u \in U_{ad}$, $x \in H^1(a, b)$, ${}^R_{a, w} D^{\alpha, \beta} x(t) =
f(t, x(t), u(t))$ on $[a, b]$, and $x(a) = x_a$, $x(b) = x_b$. -/
@[expose] def IsAdmissiblePair (B : ℝ → ℝ) (α β a b : ℝ) (w : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ)
    (U : Set ℝ) (x_a x_b : ℝ) (u x : ℝ → ℝ) : Prop :=
  IsAdmissibleControl U a b u ∧ MemIntervalH1 a b x ∧
    (∀ t ∈ Icc a b, leftWeightedGenFracDeriv B α β a b w x t = f (t, x t, u t)) ∧
    x a = x_a ∧ x b = x_b

/-- Definitional equivalence for `IsAdmissiblePair`. -/
@[grind =] theorem isAdmissiblePair_iff {B : ℝ → ℝ} {α β a b : ℝ} {w : ℝ → ℝ}
    {f : ℝ × ℝ × ℝ → ℝ} {U : Set ℝ} {x_a x_b : ℝ} {u x : ℝ → ℝ} :
    IsAdmissiblePair B α β a b w f U x_a x_b u x ↔
      IsAdmissibleControl U a b u ∧ MemIntervalH1 a b x ∧
        (∀ t ∈ Icc a b, leftWeightedGenFracDeriv B α β a b w x t = f (t, x t, u t)) ∧
        x a = x_a ∧ x b = x_b :=
  Iff.rfl

/-- Cost functional $J[x, u] = \int_a^b L(t, x(t), u(t))\,dt$ (Eq. (10), line 291). -/
@[expose] noncomputable def ewgfocpObjective (L : ℝ × ℝ × ℝ → ℝ) (a b : ℝ) (x u : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, L (t, x t, u t)

/-- Definitional unfolding of `ewgfocpObjective`. -/
lemma ewgfocpObjective_def (L : ℝ × ℝ × ℝ → ℝ) (a b : ℝ) (x u : ℝ → ℝ) :
    ewgfocpObjective L a b x u = ∫ t in a..b, L (t, x t, u t) :=
  rfl

/-- Global minimizer predicate for the EWGFOCP (Eqs. (10)–(12), lines 311–312):
$(x, u)$ is an admissible pair and $J[x, u] \le J[x', u']$ for every admissible pair
$(x', u')$. -/
@[expose] def IsEWGFOCPMinimizer (L : ℝ × ℝ × ℝ → ℝ) (B : ℝ → ℝ) (α β a b : ℝ) (w : ℝ → ℝ)
    (f : ℝ × ℝ × ℝ → ℝ) (U : Set ℝ) (x_a x_b : ℝ) (x u : ℝ → ℝ) : Prop :=
  IsAdmissiblePair B α β a b w f U x_a x_b u x ∧
    ∀ x' u', IsAdmissiblePair B α β a b w f U x_a x_b u' x' →
      ewgfocpObjective L a b x u ≤ ewgfocpObjective L a b x' u'

/-- Definitional equivalence for `IsEWGFOCPMinimizer`. -/
@[grind =] theorem isEWGFOCPMinimizer_iff {L : ℝ × ℝ × ℝ → ℝ} {B : ℝ → ℝ} {α β a b : ℝ}
    {w : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {U : Set ℝ} {x_a x_b : ℝ} {x u : ℝ → ℝ} :
    IsEWGFOCPMinimizer L B α β a b w f U x_a x_b x u ↔
      IsAdmissiblePair B α β a b w f U x_a x_b u x ∧
        ∀ x' u', IsAdmissiblePair B α β a b w f U x_a x_b u' x' →
          ewgfocpObjective L a b x u ≤ ewgfocpObjective L a b x' u' :=
  Iff.rfl

/-- Hamiltonian $\mathcal{H}(t, x, \lambda, u) = L(t, x, u) + \lambda f(t, x, u)$ (Eq. (15),
lines 339–341). -/
@[expose] def ewgfocpHamiltonian (L f : ℝ × ℝ × ℝ → ℝ) (t x lam u : ℝ) : ℝ :=
  L (t, x, u) + lam * f (t, x, u)

/-- Definitional unfolding of `ewgfocpHamiltonian`. -/
lemma ewgfocpHamiltonian_def (L f : ℝ × ℝ × ℝ → ℝ) (t x lam u : ℝ) :
    ewgfocpHamiltonian L f t x lam u = L (t, x, u) + lam * f (t, x, u) :=
  rfl

/-- Augmented performance functional (Eq. (16), lines 350–351):
$J_a[x, \lambda, u] = \int_a^b [\mathcal{H}(t, x(t), \lambda(t), u(t)) -
\lambda(t) f(t, x(t), u(t))]\,dt$. -/
@[expose] noncomputable def ewgfocpAugmentedObjective (L f : ℝ × ℝ × ℝ → ℝ) (a b : ℝ)
    (x lam u : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, (ewgfocpHamiltonian L f t (x t) (lam t) (u t) - lam t * f (t, x t, u t))

/-- Definitional unfolding of `ewgfocpAugmentedObjective`. -/
lemma ewgfocpAugmentedObjective_def (L f : ℝ × ℝ × ℝ → ℝ) (a b : ℝ) (x lam u : ℝ → ℝ) :
    ewgfocpAugmentedObjective L f a b x lam u =
      ∫ t in a..b, (ewgfocpHamiltonian L f t (x t) (lam t) (u t) - lam t * f (t, x t, u t)) :=
  rfl

/-- The augmented functional $J_a[x, \lambda, u]$ coincides identically with $J[x, u]$. -/
theorem ewgfocpAugmentedObjective_eq_ewgfocpObjective (L f : ℝ × ℝ × ℝ → ℝ) (a b : ℝ)
    (x lam u : ℝ → ℝ) :
    ewgfocpAugmentedObjective L f a b x lam u = ewgfocpObjective L a b x u := by
  simp only [ewgfocpAugmentedObjective_def, ewgfocpObjective_def, ewgfocpHamiltonian_def,
    add_sub_cancel_right]

/-- Partial derivative $\partial F / \partial x (t, x, u)$. -/
@[expose]
noncomputable def partialX (F : ℝ × ℝ × ℝ → ℝ) (t x u : ℝ) : ℝ :=
  deriv (fun s ↦ F (t, s, u)) x

/-- Partial derivative $\partial F / \partial u (t, x, u)$. -/
@[expose]
noncomputable def partialU (F : ℝ × ℝ × ℝ → ℝ) (t x u : ℝ) : ℝ :=
  deriv (fun v ↦ F (t, x, v)) u

/-- Partial derivative $\partial \mathcal{H} / \partial x (t, x, \lambda, u)$. -/
noncomputable def hamiltonianPartialX (L f : ℝ × ℝ × ℝ → ℝ) (t x lam u : ℝ) : ℝ :=
  deriv (fun s ↦ ewgfocpHamiltonian L f t s lam u) x

/-- Partial derivative $\partial \mathcal{H} / \partial \lambda (t, x, \lambda, u)$. -/
noncomputable def hamiltonianPartialLam (L f : ℝ × ℝ × ℝ → ℝ) (t x lam u : ℝ) : ℝ :=
  deriv (fun l ↦ ewgfocpHamiltonian L f t x l u) lam

/-- Partial derivative $\partial \mathcal{H} / \partial u (t, x, \lambda, u)$. -/
noncomputable def hamiltonianPartialU (L f : ℝ × ℝ × ℝ → ℝ) (t x lam u : ℝ) : ℝ :=
  deriv (fun v ↦ ewgfocpHamiltonian L f t x lam v) u

private lemma hamiltonianPartialX_eq_of_diff {L f : ℝ × ℝ × ℝ → ℝ} {t x lam u : ℝ}
    (hLx : DifferentiableAt ℝ (fun s ↦ L (t, s, u)) x)
    (hfx : DifferentiableAt ℝ (fun s ↦ f (t, s, u)) x) :
    hamiltonianPartialX L f t x lam u = partialX L t x u + lam * partialX f t x u := by
  unfold hamiltonianPartialX partialX ewgfocpHamiltonian
  rw [deriv_fun_add hLx (hfx.const_mul lam), deriv_const_mul lam hfx]

private lemma hamiltonianPartialU_eq_of_diff {L f : ℝ × ℝ × ℝ → ℝ} {t x lam u : ℝ}
    (hLu : DifferentiableAt ℝ (fun v ↦ L (t, x, v)) u)
    (hfu : DifferentiableAt ℝ (fun v ↦ f (t, x, v)) u) :
    hamiltonianPartialU L f t x lam u = partialU L t x u + lam * partialU f t x u := by
  unfold hamiltonianPartialU partialU ewgfocpHamiltonian
  rw [deriv_fun_add hLu (hfu.const_mul lam), deriv_const_mul lam hfu]

/-- Evaluation of $\partial \mathcal{H} / \partial x$ for $C^1$ functions $L, f$. -/
theorem hamiltonianPartialX_eq {L f : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L) (hf : ContDiff ℝ 1 f)
    (t x lam u : ℝ) :
    hamiltonianPartialX L f t x lam u = partialX L t x u + lam * partialX f t x u :=
  hamiltonianPartialX_eq_of_diff
    ((hL.differentiable one_ne_zero).differentiableAt.comp x
      ((differentiableAt_const t).prodMk (differentiableAt_id.prodMk (differentiableAt_const u))))
    ((hf.differentiable one_ne_zero).differentiableAt.comp x
      ((differentiableAt_const t).prodMk (differentiableAt_id.prodMk (differentiableAt_const u))))

/-- Evaluation of $\partial \mathcal{H} / \partial x$ for functions $C^1$ on
$[a, b] \times \mathbb{R} \times \mathbb{R}$. -/
theorem hamiltonianPartialX_eq_of_contDiffOn {a b : ℝ} {L f : ℝ × ℝ × ℝ → ℝ}
    (hL : ContDiffOn ℝ 1 L (Icc a b ×ˢ univ ×ˢ univ))
    (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ univ ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc a b) (x lam u : ℝ) :
    hamiltonianPartialX L f t x lam u = partialX L t x u + lam * partialX f t x u :=
  hamiltonianPartialX_eq_of_diff
    (((hL.differentiableOn one_ne_zero).comp ((differentiable_const t).prodMk
      (differentiable_id.prodMk (differentiable_const u))).differentiableOn
      fun _ _ ↦ ⟨ht, mem_univ _, mem_univ _⟩).differentiableAt univ_mem)
    (((hf.differentiableOn one_ne_zero).comp ((differentiable_const t).prodMk
      (differentiable_id.prodMk (differentiable_const u))).differentiableOn
      fun _ _ ↦ ⟨ht, mem_univ _, mem_univ _⟩).differentiableAt univ_mem)

/-- Evaluation of $\partial \mathcal{H} / \partial \lambda = f(t, x, u)$. -/
theorem hamiltonianPartialLam_eq (L f : ℝ × ℝ × ℝ → ℝ) (t x lam u : ℝ) :
    hamiltonianPartialLam L f t x lam u = f (t, x, u) := by
  unfold hamiltonianPartialLam ewgfocpHamiltonian
  have hd : HasDerivAt (fun l : ℝ ↦ L (t, x, u) + l * f (t, x, u)) (f (t, x, u)) lam := by
    simpa using ((hasDerivAt_id' lam).mul_const (f (t, x, u))).const_add (L (t, x, u))
  exact hd.deriv

/-- Evaluation of $\partial \mathcal{H} / \partial u$ for $C^1$ functions $L, f$. -/
theorem hamiltonianPartialU_eq {L f : ℝ × ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L) (hf : ContDiff ℝ 1 f)
    (t x lam u : ℝ) :
    hamiltonianPartialU L f t x lam u = partialU L t x u + lam * partialU f t x u :=
  hamiltonianPartialU_eq_of_diff
    ((hL.differentiable one_ne_zero).differentiableAt.comp u
      ((differentiableAt_const t).prodMk ((differentiableAt_const x).prodMk differentiableAt_id)))
    ((hf.differentiable one_ne_zero).differentiableAt.comp u
      ((differentiableAt_const t).prodMk ((differentiableAt_const x).prodMk differentiableAt_id)))

/-- Evaluation of $\partial \mathcal{H} / \partial u$ for functions $C^1$ on
$[a, b] \times \mathbb{R} \times \mathbb{R}$. -/
theorem hamiltonianPartialU_eq_of_contDiffOn {a b : ℝ} {L f : ℝ × ℝ × ℝ → ℝ}
    (hL : ContDiffOn ℝ 1 L (Icc a b ×ˢ univ ×ˢ univ))
    (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ univ ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc a b) (x lam u : ℝ) :
    hamiltonianPartialU L f t x lam u = partialU L t x u + lam * partialU f t x u :=
  hamiltonianPartialU_eq_of_diff
    (((hL.differentiableOn one_ne_zero).comp ((differentiable_const t).prodMk
      ((differentiable_const x).prodMk differentiable_id)).differentiableOn
      fun _ _ ↦ ⟨ht, mem_univ _, mem_univ _⟩).differentiableAt univ_mem)
    (((hf.differentiableOn one_ne_zero).comp ((differentiable_const t).prodMk
      ((differentiable_const x).prodMk differentiable_id)).differentiableOn
      fun _ _ ↦ ⟨ht, mem_univ _, mem_univ _⟩).differentiableAt univ_mem)

/-- Hamiltonian system condition (Eq. (13), lines 318–328). -/
@[expose] def SatisfiesHamiltonianSystem (L : ℝ × ℝ × ℝ → ℝ) (B : ℝ → ℝ) (α β a b : ℝ)
    (w : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ) (x lam u : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc a b,
    leftWeightedGenFracDeriv B α β a b w x t =
      hamiltonianPartialLam L f t (x t) (lam t) (u t) ∧
    w t ^ 2 * rightWeightedGenFracDeriv B α β a b w (fun s ↦ lam s / w s ^ 2) t =
      hamiltonianPartialX L f t (x t) (lam t) (u t)

/-- Definitional equivalence for `SatisfiesHamiltonianSystem`. -/
@[grind =] theorem satisfiesHamiltonianSystem_iff {L : ℝ × ℝ × ℝ → ℝ} {B : ℝ → ℝ}
    {α β a b : ℝ} {w : ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {x lam u : ℝ → ℝ} :
    SatisfiesHamiltonianSystem L B α β a b w f x lam u ↔
      ∀ t ∈ Icc a b,
        leftWeightedGenFracDeriv B α β a b w x t =
          hamiltonianPartialLam L f t (x t) (lam t) (u t) ∧
        w t ^ 2 * rightWeightedGenFracDeriv B α β a b w (fun s ↦ lam s / w s ^ 2) t =
          hamiltonianPartialX L f t (x t) (lam t) (u t) :=
  Iff.rfl

/-- Stationary condition (Eq. (14), lines 331–334). -/
@[expose] def SatisfiesStationaryCondition (L f : ℝ × ℝ × ℝ → ℝ) (a b : ℝ)
    (x lam u : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc a b, hamiltonianPartialU L f t (x t) (lam t) (u t) = 0

/-- Definitional equivalence for `SatisfiesStationaryCondition`. -/
@[grind =] theorem satisfiesStationaryCondition_iff {L f : ℝ × ℝ × ℝ → ℝ} {a b : ℝ}
    {x lam u : ℝ → ℝ} :
    SatisfiesStationaryCondition L f a b x lam u ↔
      ∀ t ∈ Icc a b, hamiltonianPartialU L f t (x t) (lam t) (u t) = 0 :=
  Iff.rfl

end ProblemDefinitions

/-! ### First Variation of the Augmented Functional (Eqs. (17)–(19)) -/

section FirstVariation

private lemma uniqueDiffOn_Icc_prod_univ {a b : ℝ} (hab : a < b) :
    UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set ℝ) ×ˢ (univ : Set ℝ)) :=
  (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_univ.prod uniqueDiffOn_univ)

private lemma continuousOn_partialX_of_contDiffOn {a b : ℝ} (hab : a < b)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ partialX F p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ ×ˢ univ) := by
  let S : Set (ℝ × ℝ × ℝ) := Icc a b ×ˢ univ ×ˢ univ
  have hd : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ fderivWithin ℝ F S p (0, 1, 0)) S :=
    (hF.continuousOn_fderivWithin (uniqueDiffOn_Icc_prod_univ hab) le_rfl).clm_apply
      continuousOn_const
  refine hd.congr fun p hp ↦ ?_
  have hp_fderiv : HasFDerivWithinAt F (fderivWithin ℝ F S p) S p :=
    ((hF.differentiableOn one_ne_zero) p hp).hasFDerivWithinAt
  have hline : HasDerivAt (fun s : ℝ ↦ (p.1, s, p.2.2)) (0, 1, 0) p.2.1 :=
    (hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id' p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
  have hmaps : MapsTo (fun s : ℝ ↦ (p.1, s, p.2.2)) univ S :=
    fun _ _ ↦ ⟨hp.1, mem_univ _, mem_univ _⟩
  have hcomp : HasDerivAt (fun s : ℝ ↦ F (p.1, s, p.2.2)) (fderivWithin ℝ F S p (0, 1, 0)) p.2.1 :=
    hasDerivWithinAt_univ.mp (hp_fderiv.comp_hasDerivWithinAt p.2.1 hline.hasDerivWithinAt hmaps)
  exact hcomp.deriv

private lemma continuousOn_partialU_of_contDiffOn {a b : ℝ} (hab : a < b)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ partialU F p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ ×ˢ univ) := by
  let S : Set (ℝ × ℝ × ℝ) := Icc a b ×ˢ univ ×ˢ univ
  have hd : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ fderivWithin ℝ F S p (0, 0, 1)) S :=
    (hF.continuousOn_fderivWithin (uniqueDiffOn_Icc_prod_univ hab) le_rfl).clm_apply
      continuousOn_const
  refine hd.congr fun p hp ↦ ?_
  have hp_fderiv : HasFDerivWithinAt F (fderivWithin ℝ F S p) S p :=
    ((hF.differentiableOn one_ne_zero) p hp).hasFDerivWithinAt
  have hline : HasDerivAt (fun v : ℝ ↦ (p.1, p.2.1, v)) (0, 0, 1) p.2.2 :=
    (hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id' p.2.2))
  have hmaps : MapsTo (fun v : ℝ ↦ (p.1, p.2.1, v)) univ S :=
    fun _ _ ↦ ⟨hp.1, mem_univ _, mem_univ _⟩
  have hcomp : HasDerivAt (fun v : ℝ ↦ F (p.1, p.2.1, v)) (fderivWithin ℝ F S p (0, 0, 1)) p.2.2 :=
    hasDerivWithinAt_univ.mp (hp_fderiv.comp_hasDerivWithinAt p.2.2 hline.hasDerivWithinAt hmaps)
  exact hcomp.deriv

/-- Integration-by-parts transformation of the first variation $\delta J_a[x, \lambda, u]$
(Eqs. (17)–(19), lines 354–381) for $x, \delta x \in H^1(a, b)$ and
$\lambda, \delta \lambda \in AC([a, b])$. -/
theorem firstVariation_augmentedObjective_eq {L f : ℝ × ℝ × ℝ → ℝ} {B : ℝ → ℝ} {α β a b : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    (hL : ContDiffOn ℝ 1 L (Icc a b ×ˢ univ ×ˢ univ))
    (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ univ ×ˢ univ))
    {w x lam u dx dlam du : ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (Icc a b)) (hwpos : ∀ t ∈ Icc a b, 0 < w t)
    (hx : MemIntervalH1 a b x) (hlam : AbsolutelyContinuousOnInterval lam a b)
    (hu : ContinuousOn u (Icc a b))
    (hdx : MemIntervalH1 a b dx) (hdlam : AbsolutelyContinuousOnInterval dlam a b)
    (hdu : ContinuousOn du (Icc a b)) :
    (∫ t in a..b,
      (hamiltonianPartialX L f t (x t) (lam t) (u t) * dx t +
        (hamiltonianPartialLam L f t (x t) (lam t) (u t) -
          leftWeightedGenFracDeriv B α β a b w x t) * dlam t +
        hamiltonianPartialU L f t (x t) (lam t) (u t) * du t -
        lam t * leftWeightedGenFracDeriv B α β a b w dx t)) =
    ∫ t in a..b,
      ((hamiltonianPartialX L f t (x t) (lam t) (u t) -
          w t ^ 2 * rightWeightedGenFracDeriv B α β a b w (fun s ↦ lam s / w s ^ 2) t) * dx t +
        (hamiltonianPartialLam L f t (x t) (lam t) (u t) -
          leftWeightedGenFracDeriv B α β a b w x t) * dlam t +
        hamiltonianPartialU L f t (x t) (lam t) (u t) * du t) := by
  have hw0 : ∀ t ∈ Icc a b, w t ≠ 0 := fun t ht ↦ (hwpos t ht).ne'
  have hlam_cont : ContinuousOn lam (Icc a b) := uIcc_of_le hab.le ▸ hlam.continuousOn
  have hdlam_cont : ContinuousOn dlam (Icc a b) := uIcc_of_le hab.le ▸ hdlam.continuousOn
  have h_traj : ContinuousOn (fun t ↦ (t, x t, u t)) (Icc a b) :=
    continuousOn_id.prodMk (hx.continuousOn.prodMk hu)
  have h_maps : MapsTo (fun t ↦ (t, x t, u t)) (Icc a b) (Icc a b ×ˢ univ ×ˢ univ) :=
    fun _ ht ↦ ⟨ht, mem_univ _, mem_univ _⟩
  have hHx_c : ContinuousOn (fun t ↦ hamiltonianPartialX L f t (x t) (lam t) (u t)) (Icc a b) :=
    (((continuousOn_partialX_of_contDiffOn hab hL).comp h_traj h_maps).add
      (hlam_cont.mul ((continuousOn_partialX_of_contDiffOn hab hf).comp h_traj h_maps))).congr
      fun t ht ↦ hamiltonianPartialX_eq_of_contDiffOn hL hf ht (x t) (lam t) (u t)
  have hHlam_c : ContinuousOn (fun t ↦ hamiltonianPartialLam L f t (x t) (lam t) (u t)) (Icc a b) :=
    (hf.continuousOn.comp h_traj h_maps).congr fun t _ ↦
      hamiltonianPartialLam_eq L f t (x t) (lam t) (u t)
  have hHu_c : ContinuousOn (fun t ↦ hamiltonianPartialU L f t (x t) (lam t) (u t)) (Icc a b) :=
    (((continuousOn_partialU_of_contDiffOn hab hL).comp h_traj h_maps).add
      (hlam_cont.mul ((continuousOn_partialU_of_contDiffOn hab hf).comp h_traj h_maps))).congr
      fun t ht ↦ hamiltonianPartialU_eq_of_contDiffOn hL hf ht (x t) (lam t) (u t)
  have hDx_c : ContinuousOn (leftWeightedGenFracDeriv B α β a b w x) (Icc a b) :=
    continuousOn_leftWeightedGenFracDeriv hab hβ hw.continuousOn hw0 hx.continuousOn
  have hDdx_c : ContinuousOn (leftWeightedGenFracDeriv B α β a b w dx) (Icc a b) :=
    continuousOn_leftWeightedGenFracDeriv hab hβ hw.continuousOn hw0 hdx.continuousOn
  have hDlam_c : ContinuousOn
      (rightWeightedGenFracDeriv B α β a b w (fun s ↦ lam s / w s ^ 2)) (Icc a b) :=
    continuousOn_rightWeightedGenFracDeriv hab hβ hw.continuousOn hw0
      (hlam_cont.div (hw.continuousOn.pow 2) fun t ht ↦ pow_ne_zero 2 (hw0 t ht))
  have hA : IntervalIntegrable (fun t ↦
      hamiltonianPartialX L f t (x t) (lam t) (u t) * dx t +
      (hamiltonianPartialLam L f t (x t) (lam t) (u t) -
        leftWeightedGenFracDeriv B α β a b w x t) * dlam t +
      hamiltonianPartialU L f t (x t) (lam t) (u t) * du t) volume a b :=
    (((((hHx_c.mul hdx.continuousOn).add ((hHlam_c.sub hDx_c).mul hdlam_cont)).add
      (hHu_c.mul hdu)).mono (by rw [uIcc_of_le hab.le]))).intervalIntegrable
  have hB1 : IntervalIntegrable (fun t ↦ lam t * leftWeightedGenFracDeriv B α β a b w dx t)
      volume a b :=
    (((hlam_cont.mul hDdx_c).mono (by rw [uIcc_of_le hab.le]))).intervalIntegrable
  have hB2 : IntervalIntegrable (fun t ↦
      w t ^ 2 * dx t * rightWeightedGenFracDeriv B α β a b w (fun s ↦ lam s / w s ^ 2) t)
      volume a b :=
    (((((hw.continuousOn.pow 2).mul hdx.continuousOn).mul hDlam_c).mono
      (by rw [uIcc_of_le hab.le]))).intervalIntegrable
  rw [intervalIntegral.integral_sub hA hB1,
    integral_ac_mul_leftWeightedGenFracDeriv hab hα hβ hB hw hwpos hdx hlam,
    ← intervalIntegral.integral_sub hA hB2]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

end FirstVariation

/-! ### Necessary Optimality Condition (Theorem 2) -/

section PontryaginMaximumPrinciple

private lemma hasDerivAt_partialX_of_contDiffOn {a b : ℝ} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc a b) (x u : ℝ) :
    HasDerivAt (fun s ↦ F (t, s, u)) (partialX F t x u) x :=
  (((hF.differentiableOn one_ne_zero).comp
    ((differentiable_const t).prodMk
      (differentiable_id.prodMk (differentiable_const u))).differentiableOn
    fun _ _ ↦ ⟨ht, mem_univ _, mem_univ _⟩).differentiableAt univ_mem).hasDerivAt

private lemma hasDerivAt_partialU_of_contDiffOn {a b : ℝ} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc a b) (x u : ℝ) :
    HasDerivAt (fun v ↦ F (t, x, v)) (partialU F t x u) u :=
  (((hF.differentiableOn one_ne_zero).comp
    ((differentiable_const t).prodMk
      ((differentiable_const x).prodMk differentiable_id)).differentiableOn
    fun _ _ ↦ ⟨ht, mem_univ _, mem_univ _⟩).differentiableAt univ_mem).hasDerivAt

private lemma hasFDerivAt_pair_XU_of_contDiffOn {a b : ℝ} {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc a b) (x u : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ F (t, q.1, q.2))
      (partialX F t x u • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialU F t x u • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, u) := by
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ F (t, q.1, q.2)) (x, u) :=
    ((hF.differentiableOn one_ne_zero).comp
      ((differentiable_const t).prodMk
        (differentiable_fst.prodMk differentiable_snd)).differentiableOn
      fun _ _ ↦ ⟨ht, mem_univ _, mem_univ _⟩).differentiableAt univ_mem
  convert hdiff.hasFDerivAt using 1
  ext
  · have hc : HasDerivAt (fun s : ℝ ↦ F (t, s, u))
        (fderiv ℝ (fun q : ℝ × ℝ ↦ F (t, q.1, q.2)) (x, u) (1, 0)) x := by
      convert (hdiff.hasFDerivAt.comp x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x u))).hasDerivAt using 2
      · rfl
      · change (fderiv ℝ (fun q : ℝ × ℝ ↦ F (t, q.1, q.2)) (x, u)) (1, 0) =
          (fderiv ℝ (fun q : ℝ × ℝ ↦ F (t, q.1, q.2)) (x, u))
            ((1 : ℝ) • (1 : ℝ), (1 : ℝ) • (0 : ℝ))
        simp
    simpa [smul_eq_mul] using
      (hc.deriv.symm.trans (hasDerivAt_partialX_of_contDiffOn hF ht x u).deriv).symm
  · have hc : HasDerivAt (fun v : ℝ ↦ F (t, x, v))
        (fderiv ℝ (fun q : ℝ × ℝ ↦ F (t, q.1, q.2)) (x, u) (0, 1)) u := by
      convert (hdiff.hasFDerivAt.comp u
        ((hasDerivAt_const u x).prodMk (hasDerivAt_id' u))).hasDerivAt using 2
      · rfl
      · change (fderiv ℝ (fun q : ℝ × ℝ ↦ F (t, q.1, q.2)) (x, u)) (0, 1) =
          (fderiv ℝ (fun q : ℝ × ℝ ↦ F (t, q.1, q.2)) (x, u))
            ((1 : ℝ) • (0 : ℝ), (1 : ℝ) • (1 : ℝ))
        simp
    simpa [smul_eq_mul] using
      (hc.deriv.symm.trans (hasDerivAt_partialU_of_contDiffOn hF ht x u).deriv).symm

private lemma exists_sign_on_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hg0 : ∀ t ∈ Icc a b, g t ≠ 0) :
    (∀ t ∈ Icc a b, 0 < g t) ∨ (∀ t ∈ Icc a b, g t < 0) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  rcases lt_trichotomy (g a) 0 with hneg | hzero | hpos
  · right; intro t ht; by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact hg0 t ht heq.symm
    · have hmem : (0 : ℝ) ∈ Icc (g a) (g t) := ⟨hneg.le, hgt.le⟩
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc ht.1 (hg.mono (Icc_subset_Icc_right ht.2)) hmem
      exact hg0 c ⟨hc.1, hc.2.trans ht.2⟩ hgc
  · exact (hg0 a ha hzero).elim
  · left; intro t ht; by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hg0 t ht heq
    · have hmem : (0 : ℝ) ∈ Icc (g t) (g a) := ⟨hlt.le, hpos.le⟩
      obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' ht.1 (hg.mono (Icc_subset_Icc_right ht.2)) hmem
      exact hg0 c ⟨hc.1, hc.2.trans ht.2⟩ hgc

private lemma exists_implicit_control_pos {a b : ℝ} (hab : a < b) {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ univ ×ˢ univ)) {x u dx g : ℝ → ℝ}
    (hx : ContinuousOn x (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (huU : ∀ t ∈ Icc a b, u t ∈ U)
    (hreg : ∀ t ∈ Icc a b, 0 < partialU f t (x t) (u t))
    (hdx : ContinuousOn dx (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ∃ (ε₀ C : ℝ) (uε : ℝ → ℝ → ℝ), 0 < ε₀ ∧ 0 < C ∧
      (∀ t ∈ Icc a b, uε 0 t = u t) ∧
      (∀ ε, |ε| < ε₀ → ContinuousOn (uε ε) (Icc a b)) ∧
      (∀ ε, |ε| < ε₀ → ∀ t ∈ Icc a b,
        uε ε t ∈ U ∧ |uε ε t - u t| ≤ C * |ε| ∧
          f (t, x t + ε * dx t, uε ε t) = f (t, x t, u t) + ε * g t) ∧
      (∀ t ∈ Icc a b, HasDerivAt (fun ε ↦ uε ε t)
        ((g t - partialX f t (x t) (u t) * dx t) / partialU f t (x t) (u t)) 0) := by
  classical
  have hcomp_Icc : IsCompact (Icc a b) := isCompact_Icc
  have hne_Icc : (Icc a b).Nonempty := nonempty_Icc.mpr hab.le
  obtain ⟨δU, hδU_pos, hδU_sub⟩ :=
    (hcomp_Icc.image_of_continuousOn hu).exists_thickening_subset_open hU
      (image_subset_iff.mpr huU)
  obtain ⟨Mx, hMx⟩ := hcomp_Icc.exists_bound_of_continuousOn hx
  obtain ⟨Mu, hMu⟩ := hcomp_Icc.exists_bound_of_continuousOn hu
  obtain ⟨Mdx, hMdx⟩ := hcomp_Icc.exists_bound_of_continuousOn hdx
  obtain ⟨Mg, hMg⟩ := hcomp_Icc.exists_bound_of_continuousOn hg
  simp only [Real.norm_eq_abs] at hMx hMu hMdx hMg
  have hMdx_pos : 0 < Mdx + 1 := by
    have : 0 ≤ Mdx := (abs_nonneg _).trans (hMdx a (left_mem_Icc.mpr hab.le))
    linarith
  have hMg_pos : 0 < Mg + 1 := by
    have : 0 ≤ Mg := (abs_nonneg _).trans (hMg a (left_mem_Icc.mpr hab.le))
    linarith
  have hfu_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ partialU f p.1 p.2.1 p.2.2)
      (Icc a b ×ˢ univ ×ˢ univ) := continuousOn_partialU_of_contDiffOn hab hf
  have hfx_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ partialX f p.1 p.2.1 p.2.2)
      (Icc a b ×ˢ univ ×ˢ univ) := continuousOn_partialX_of_contDiffOn hab hf
  have h_tub : ∀ t ∈ Icc a b, ∃ r > 0, ∀ s ∈ Icc a b, |s - t| < r →
      ∀ ξ v, |ξ - x s| ≤ r → |v - u s| ≤ r →
        partialU f t (x t) (u t) / 2 ≤ partialU f s ξ v := by
    intro t ht
    have hpos : 0 < partialU f t (x t) (u t) := hreg t ht
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousOn_iff.mp hfu_cont (t, x t, u t)
      ⟨ht, mem_univ _, mem_univ _⟩ (partialU f t (x t) (u t) / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, hcx⟩ := Metric.continuousOn_iff.mp hx t ht (δ₁ / 3) (by linarith)
    obtain ⟨δ₃, hδ₃, hcu⟩ := Metric.continuousOn_iff.mp hu t ht (δ₁ / 3) (by linarith)
    refine ⟨min (min (δ₁ / 3) δ₂) δ₃, lt_min (lt_min (by linarith) hδ₂) hδ₃,
      fun s hs hst ξ v hξ hv ↦ ?_⟩
    have hst1 : dist s t < δ₁ / 3 := lt_of_lt_of_le hst ((min_le_left _ _).trans (min_le_left _ _))
    have hst2 : dist s t < δ₂ := lt_of_lt_of_le hst ((min_le_left _ _).trans (min_le_right _ _))
    have hst3 : dist s t < δ₃ := lt_of_lt_of_le hst (min_le_right _ _)
    have hξd : dist ξ (x t) < 2 * (δ₁ / 3) := by
      rw [Real.dist_eq]
      have h1 : |ξ - x s| ≤ δ₁ / 3 := hξ.trans ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : dist (x s) (x t) < δ₁ / 3 := hcx s hs hst2
      rw [Real.dist_eq] at h2
      linarith [abs_sub_le ξ (x s) (x t)]
    have hvd : dist v (u t) < 2 * (δ₁ / 3) := by
      rw [Real.dist_eq]
      have h1 : |v - u s| ≤ δ₁ / 3 := hv.trans ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : dist (u s) (u t) < δ₁ / 3 := hcu s hs hst3
      rw [Real.dist_eq] at h2
      linarith [abs_sub_le v (u s) (u t)]
    have hp : dist (s, ξ, v) (t, x t, u t) < δ₁ := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
    have hdist := hball (s, ξ, v) ⟨hs, mem_univ _, mem_univ _⟩ hp
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.1]
  choose r hr_pos hr_bound using h_tub
  obtain ⟨T, hT_sub⟩ := hcomp_Icc.elim_finite_subcover
    (fun t : Icc a b ↦ Metric.ball t.1 (r t.1 t.2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hr_pos t ht)⟩)
  have hcont_reg : ContinuousOn (fun t ↦ partialU f t (x t) (u t) / 2) (Icc a b) :=
    ((hfu_cont.comp (continuousOn_id.prodMk (hx.prodMk hu))
      fun _ ht ↦ ⟨ht, mem_univ _, mem_univ _⟩).div_const 2)
  obtain ⟨t₀, ht₀, hmin_t₀⟩ := hcomp_Icc.exists_isMinOn hne_Icc hcont_reg
  set m := partialU f t₀ (x t₀) (u t₀) / 2
  have hm_pos : 0 < m := by dsimp [m]; linarith [hreg t₀ ht₀]
  have hT_ne : T.Nonempty := by
    rcases hne_Icc with ⟨t₁, ht₁⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hT_sub ht₁)
    obtain ⟨hkT, _⟩ := mem_iUnion.mp hk
    exact ⟨k, hkT⟩
  set r₀ := min (δU / 2) (T.inf' hT_ne fun k ↦ r k.1 k.2)
  have hr₀_pos : 0 < r₀ := by
    refine lt_min (by linarith) ?_
    rw [Finset.lt_inf'_iff]
    intro k _
    exact hr_pos k.1 k.2
  have hr₀_fu : ∀ s ∈ Icc a b, ∀ ξ v, |ξ - x s| ≤ r₀ → |v - u s| ≤ r₀ →
      m ≤ partialU f s ξ v := by
    intro s hs ξ v hξ hv
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hT_sub hs)
    obtain ⟨hkT, hsk⟩ := mem_iUnion.mp hk
    have hr₀_le : r₀ ≤ r k.1 k.2 :=
      (min_le_right _ _).trans (Finset.inf'_le (fun j : Icc a b ↦ r j.1 j.2) hkT)
    have h1 : partialU f k.1 (x k.1) (u k.1) / 2 ≤ partialU f s ξ v :=
      hr_bound k.1 k.2 s hs (Metric.mem_ball.mp hsk) ξ v (hξ.trans hr₀_le) (hv.trans hr₀_le)
    exact (hmin_t₀ k.2).trans h1
  let K : Set (ℝ × ℝ × ℝ) := Icc a b ×ˢ Icc (-(Mx + r₀)) (Mx + r₀) ×ˢ Icc (-(Mu + r₀)) (Mu + r₀)
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_ne : K.Nonempty := by
    have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    have hMxa : |x a| ≤ Mx := hMx a ha
    have hMua : |u a| ≤ Mu := hMu a ha
    exact ⟨(a, x a, u a), ha,
      ⟨by linarith [(abs_le.mp hMxa).1], by linarith [(abs_le.mp hMxa).2]⟩,
      ⟨by linarith [(abs_le.mp hMua).1], by linarith [(abs_le.mp hMua).2]⟩⟩
  obtain ⟨Lx, hLx⟩ := hK_comp.exists_bound_of_continuousOn
    (hfx_cont.mono fun _ hp ↦ ⟨hp.1, mem_univ _, mem_univ _⟩)
  simp only [Real.norm_eq_abs] at hLx
  have hLx_pos : 0 < Lx + 1 := by
    obtain ⟨p₀, hp₀⟩ := hK_ne
    have : 0 ≤ Lx := (abs_nonneg _).trans (hLx p₀ hp₀)
    linarith
  set C := ((Mg + 1) + (Lx + 1) * (Mdx + 1)) / m
  have hC_pos : 0 < C := div_pos (by positivity) hm_pos
  set ε₀ := min (r₀ / (Mdx + 1)) (r₀ / C)
  have hε₀_pos : 0 < ε₀ := lt_min (div_pos hr₀_pos hMdx_pos) (div_pos hr₀_pos hC_pos)
  have h_memK : ∀ s ∈ Icc a b, ∀ ξ v, |ξ - x s| ≤ r₀ → |v - u s| ≤ r₀ → (s, ξ, v) ∈ K := by
    intro s hs ξ v hξ hv
    have hxs : |x s| ≤ Mx := hMx s hs
    have hus : |u s| ≤ Mu := hMu s hs
    exact ⟨hs,
      ⟨by linarith [(abs_le.mp hxs).1, (abs_le.mp hξ).1],
       by linarith [(abs_le.mp hxs).2, (abs_le.mp hξ).2]⟩,
      ⟨by linarith [(abs_le.mp hus).1, (abs_le.mp hv).1],
       by linarith [(abs_le.mp hus).2, (abs_le.mp hv).2]⟩⟩
  have h_secant : ∀ s ∈ Icc a b, ∀ ξ, |ξ - x s| ≤ r₀ →
      ∀ v₁ v₂, v₁ ∈ Icc (u s - r₀) (u s + r₀) → v₂ ∈ Icc (u s - r₀) (u s + r₀) →
        v₁ ≤ v₂ → m * (v₂ - v₁) ≤ f (s, ξ, v₂) - f (s, ξ, v₁) := by
    intro s hs ξ hξ v₁ v₂ hv₁ hv₂ hv12
    have hmono : MonotoneOn (fun v ↦ f (s, ξ, v) - m * v) (Icc (u s - r₀) (u s + r₀)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (((hf.continuousOn.comp_continuous (continuous_const.prodMk
          (continuous_const.prodMk continuous_id))
          fun _ ↦ ⟨hs, mem_univ _, mem_univ _⟩).sub
          (continuous_const.mul continuous_id)).continuousOn)
        (fun v _ ↦ ((hasDerivAt_partialU_of_contDiffOn hf hs ξ v).sub
          ((hasDerivAt_id' v).const_mul m)).differentiableAt.differentiableWithinAt)
        fun v hv ↦ ?_
      rw [interior_Icc] at hv
      have hvr : |v - u s| ≤ r₀ := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
      have hd : deriv (fun w ↦ f (s, ξ, w) - m * w) v = partialU f s ξ v - m :=
        ((hasDerivAt_partialU_of_contDiffOn hf hs ξ v).sub
          (by simpa using (hasDerivAt_id' v).const_mul m)).deriv
      rw [hd]; linarith [hr₀_fu s hs ξ v hξ hvr]
    have hle := hmono hv₁ hv₂ hv12
    dsimp only at hle; linarith
  have h_solve : ∀ ε, |ε| < ε₀ → ∀ t ∈ Icc a b,
      ∃! v ∈ Icc (u t - r₀) (u t + r₀),
        f (t, x t + ε * dx t, v) = f (t, x t, u t) + ε * g t := by
    intro ε hε t ht
    have hε_dx : |ε * dx t| ≤ r₀ := by
      rw [abs_mul]
      have h1 : |ε| ≤ r₀ / (Mdx + 1) := hε.le.trans (min_le_left _ _)
      have h2 : |dx t| ≤ Mdx + 1 := by linarith [hMdx t ht]
      calc |ε| * |dx t| ≤ (r₀ / (Mdx + 1)) * (Mdx + 1) := by gcongr
        _ = r₀ := div_mul_cancel₀ _ hMdx_pos.ne'
    have hε_C : C * |ε| < r₀ := by
      have h1 : |ε| < r₀ / C := lt_of_lt_of_le hε (min_le_right _ _)
      calc C * |ε| < C * (r₀ / C) := mul_lt_mul_of_pos_left h1 hC_pos
        _ = r₀ := mul_div_cancel₀ _ hC_pos.ne'
    have hfx_lip : |f (t, x t + ε * dx t, u t) - f (t, x t, u t)| ≤ (Lx + 1) * (Mdx + 1) * |ε| := by
      have hbound : ∀ ξ ∈ Icc (min (x t) (x t + ε * dx t)) (max (x t) (x t + ε * dx t)),
          ‖partialX f t ξ (u t)‖ ≤ Lx + 1 := by
        intro ξ hξ
        have hξr : |ξ - x t| ≤ r₀ := by
          rw [abs_le]; rcases le_or_gt 0 (ε * dx t) with hnn | hng
          · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hξ
            have := (abs_le.mp hε_dx).2; constructor <;> linarith [hξ.1, hξ.2]
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hξ
            have := (abs_le.mp hε_dx).1; constructor <;> linarith [hξ.1, hξ.2]
        have hpK := h_memK t ht ξ (u t) hξr (by simp [hr₀_pos.le])
        rw [Real.norm_eq_abs]; linarith [hLx (t, ξ, u t) hpK]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun ξ _ ↦ (hasDerivAt_partialX_of_contDiffOn hf ht ξ (u t)).hasDerivWithinAt) hbound
        (convex_Icc _ _) ⟨inf_le_left, le_sup_left⟩ ⟨inf_le_right, le_sup_right⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hdx_b : |dx t| ≤ Mdx + 1 := by linarith [hMdx t ht]
      calc |f (t, x t + ε * dx t, u t) - f (t, x t, u t)|
          ≤ (Lx + 1) * |(x t + ε * dx t) - x t| := hmvt
        _ = (Lx + 1) * (|ε| * |dx t|) := by rw [add_sub_cancel_left, abs_mul]
        _ ≤ (Lx + 1) * (|ε| * (Mdx + 1)) := by gcongr
        _ = (Lx + 1) * (Mdx + 1) * |ε| := by ring
    have hg_b : |ε * g t| ≤ (Mg + 1) * |ε| := by
      rw [abs_mul]; have : |g t| ≤ Mg + 1 := by linarith [hMg t ht]
      calc |ε| * |g t| ≤ |ε| * (Mg + 1) := by gcongr
        _ = (Mg + 1) * |ε| := by ring
    have hrhs_lt : |f (t, x t + ε * dx t, u t) - f (t, x t, u t)| + |ε * g t| < m * r₀ := by
      calc |f (t, x t + ε * dx t, u t) - f (t, x t, u t)| + |ε * g t|
          ≤ (Lx + 1) * (Mdx + 1) * |ε| + (Mg + 1) * |ε| := add_le_add hfx_lip hg_b
        _ = m * (C * |ε|) := by dsimp [C]; field_simp [hm_pos.ne']; ring
        _ < m * r₀ := mul_lt_mul_of_pos_left hε_C hm_pos
    have hξ_bound : |(x t + ε * dx t) - x t| ≤ r₀ := by simpa [add_sub_cancel_left] using hε_dx
    have hv_lo : u t - r₀ ∈ Icc (u t - r₀) (u t + r₀) := ⟨le_rfl, by linarith⟩
    have hv_mid : u t ∈ Icc (u t - r₀) (u t + r₀) := ⟨by linarith, by linarith⟩
    have hv_hi : u t + r₀ ∈ Icc (u t - r₀) (u t + r₀) := ⟨by linarith, le_rfl⟩
    have h_step1 : m * r₀ ≤ f (t, x t + ε * dx t, u t) - f (t, x t + ε * dx t, u t - r₀) := by
      convert h_secant t ht (x t + ε * dx t) hξ_bound (u t - r₀) (u t) hv_lo hv_mid
        (by linarith) using 1; ring
    have h_step2 : m * r₀ ≤ f (t, x t + ε * dx t, u t + r₀) - f (t, x t + ε * dx t, u t) := by
      convert h_secant t ht (x t + ε * dx t) hξ_bound (u t) (u t + r₀) hv_mid hv_hi
        (by linarith) using 1; ring
    have h_lower : f (t, x t + ε * dx t, u t - r₀) ≤ f (t, x t, u t) + ε * g t := by
      linarith [h_step1, le_abs_self (f (t, x t + ε * dx t, u t) - f (t, x t, u t)),
        neg_le_abs (ε * g t), hrhs_lt]
    have h_upper : f (t, x t, u t) + ε * g t ≤ f (t, x t + ε * dx t, u t + r₀) := by
      linarith [h_step2, neg_le_abs (f (t, x t + ε * dx t, u t) - f (t, x t, u t)),
        le_abs_self (ε * g t), hrhs_lt]
    have hcont_v : ContinuousOn (fun v ↦ f (t, x t + ε * dx t, v)) (Icc (u t - r₀) (u t + r₀)) :=
      (hf.continuousOn.comp_continuous (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))
        fun _ ↦ ⟨ht, mem_univ _, mem_univ _⟩).continuousOn
    obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := intermediate_value_Icc (by linarith : u t - r₀ ≤ u t + r₀)
      hcont_v ⟨h_lower, h_upper⟩
    refine ⟨v₀, ⟨hv₀_mem, hv₀_eq⟩, fun v₁ ⟨hv₁_mem, hv₁_eq⟩ ↦ ?_⟩
    rcases lt_trichotomy v₁ v₀ with hlt | heq | hgt
    · have := h_secant t ht (x t + ε * dx t) hξ_bound v₁ v₀ hv₁_mem hv₀_mem hlt.le
      have : 0 < m * (v₀ - v₁) := mul_pos hm_pos (sub_pos.mpr hlt)
      linarith
    · exact heq
    · have := h_secant t ht (x t + ε * dx t) hξ_bound v₀ v₁ hv₀_mem hv₁_mem hgt.le
      have : 0 < m * (v₁ - v₀) := mul_pos hm_pos (sub_pos.mpr hgt)
      linarith
  let uε : ℝ → ℝ → ℝ := fun ε t ↦
    if h : |ε| < ε₀ ∧ t ∈ Icc a b then Classical.choose (h_solve ε h.1 t h.2) else u t
  have huε_spec : ∀ ε, |ε| < ε₀ → ∀ t ∈ Icc a b,
      uε ε t ∈ Icc (u t - r₀) (u t + r₀) ∧
        f (t, x t + ε * dx t, uε ε t) = f (t, x t, u t) + ε * g t := by
    intro ε hε t ht
    dsimp only [uε]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hε, ht⟩)]
    exact (Classical.choose_spec (h_solve ε hε t ht)).1
  have huε_zero : ∀ t ∈ Icc a b, uε 0 t = u t := by
    intro t ht
    have h0 : |(0 : ℝ)| < ε₀ := by simpa using hε₀_pos
    obtain ⟨_, _, huniq⟩ := h_solve 0 h0 t ht
    have hmem : u t ∈ Icc (u t - r₀) (u t + r₀) := ⟨by linarith, by linarith⟩
    have heq : f (t, x t + 0 * dx t, u t) = f (t, x t, u t) + 0 * g t := by simp
    exact (huniq (uε 0 t) (huε_spec 0 h0 t ht)).trans (huniq (u t) ⟨hmem, heq⟩).symm
  have huε_props : ∀ ε, |ε| < ε₀ → ∀ t ∈ Icc a b,
      uε ε t ∈ U ∧ |uε ε t - u t| ≤ C * |ε| ∧
        f (t, x t + ε * dx t, uε ε t) = f (t, x t, u t) + ε * g t := by
    intro ε hε t ht
    obtain ⟨hmem, heq⟩ := huε_spec ε hε t ht
    have hε_dx : |(x t + ε * dx t) - x t| ≤ r₀ := by
      rw [add_sub_cancel_left, abs_mul]
      have h1 : |ε| ≤ r₀ / (Mdx + 1) := hε.le.trans (min_le_left _ _)
      have h2 : |dx t| ≤ Mdx + 1 := by linarith [hMdx t ht]
      calc |ε| * |dx t| ≤ (r₀ / (Mdx + 1)) * (Mdx + 1) := by gcongr
        _ = r₀ := div_mul_cancel₀ _ hMdx_pos.ne'
    have hfx_lip : |f (t, x t + ε * dx t, u t) - f (t, x t, u t)| ≤ (Lx + 1) * (Mdx + 1) * |ε| := by
      have hbound : ∀ ξ ∈ Icc (min (x t) (x t + ε * dx t)) (max (x t) (x t + ε * dx t)),
          ‖partialX f t ξ (u t)‖ ≤ Lx + 1 := by
        intro ξ hξ
        have hξr : |ξ - x t| ≤ r₀ := by
          rw [abs_le]; rcases le_or_gt 0 (ε * dx t) with hnn | hng
          · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hξ
            have := (abs_le.mp hε_dx).2; constructor <;> linarith [hξ.1, hξ.2]
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hξ
            have := (abs_le.mp hε_dx).1; constructor <;> linarith [hξ.1, hξ.2]
        rw [Real.norm_eq_abs]
        linarith [hLx (t, ξ, u t) (h_memK t ht ξ (u t) hξr (by simp [hr₀_pos.le]))]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun ξ _ ↦ (hasDerivAt_partialX_of_contDiffOn hf ht ξ (u t)).hasDerivWithinAt) hbound
        (convex_Icc _ _) (left_mem_Icc.mpr inf_le_sup) (right_mem_Icc.mpr inf_le_sup)
      rcases le_total (x t) (x t + ε * dx t) with hle | hge
      · rw [min_eq_left hle, max_eq_right hle, Real.norm_eq_abs, Real.norm_eq_abs,
          add_sub_cancel_left, abs_mul] at hmvt
        have hdx_b : |dx t| ≤ Mdx + 1 := by linarith [hMdx t ht]
        calc |f (t, x t + ε * dx t, u t) - f (t, x t, u t)|
            ≤ (Lx + 1) * (|ε| * |dx t|) := hmvt
          _ ≤ (Lx + 1) * (|ε| * (Mdx + 1)) := by gcongr
          _ = (Lx + 1) * (Mdx + 1) * |ε| := by ring
      · rw [min_eq_right hge, max_eq_left hge, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_sub_comm (f (t, x t, u t)), abs_sub_comm (x t), add_sub_cancel_left, abs_mul] at hmvt
        have hdx_b : |dx t| ≤ Mdx + 1 := by linarith [hMdx t ht]
        calc |f (t, x t + ε * dx t, u t) - f (t, x t, u t)|
            ≤ (Lx + 1) * (|ε| * |dx t|) := hmvt
          _ ≤ (Lx + 1) * (|ε| * (Mdx + 1)) := by gcongr
          _ = (Lx + 1) * (Mdx + 1) * |ε| := by ring
    have hg_b : |ε * g t| ≤ (Mg + 1) * |ε| := by
      rw [abs_mul]; have : |g t| ≤ Mg + 1 := by linarith [hMg t ht]
      calc |ε| * |g t| ≤ |ε| * (Mg + 1) := by gcongr
        _ = (Mg + 1) * |ε| := by ring
    have hv_mid : u t ∈ Icc (u t - r₀) (u t + r₀) := ⟨by linarith, by linarith⟩
    have hdiff_bound : |f (t, x t + ε * dx t, uε ε t) - f (t, x t + ε * dx t, u t)| ≤
        m * (C * |ε|) := by
      rw [heq]
      have htri : |f (t, x t, u t) + ε * g t - f (t, x t + ε * dx t, u t)| ≤
          |f (t, x t + ε * dx t, u t) - f (t, x t, u t)| + |ε * g t| := by
        rw [show f (t, x t, u t) + ε * g t - f (t, x t + ε * dx t, u t) =
          ε * g t - (f (t, x t + ε * dx t, u t) - f (t, x t, u t)) by ring]
        exact (abs_sub _ _).trans (by rw [add_comm])
      calc |f (t, x t, u t) + ε * g t - f (t, x t + ε * dx t, u t)|
          ≤ (Lx + 1) * (Mdx + 1) * |ε| + (Mg + 1) * |ε| := htri.trans (add_le_add hfx_lip hg_b)
        _ = m * (C * |ε|) := by dsimp [C]; field_simp [hm_pos.ne']; ring
    have h_lip : |uε ε t - u t| ≤ C * |ε| := by
      rcases le_or_gt (u t) (uε ε t) with hle | hlt
      · have hs := h_secant t ht (x t + ε * dx t) hε_dx (u t) (uε ε t) hv_mid hmem hle
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have hpos_f : 0 ≤ f (t, x t + ε * dx t, uε ε t) - f (t, x t + ε * dx t, u t) := by
          linarith [mul_nonneg hm_pos.le (sub_nonneg.mpr hle)]
        rw [abs_of_nonneg hpos_f] at hdiff_bound
        exact (mul_le_mul_iff_of_pos_left hm_pos).mp (hs.trans hdiff_bound)
      · have hs := h_secant t ht (x t + ε * dx t) hε_dx (uε ε t) (u t) hmem hv_mid hlt.le
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
        have hneg_f : f (t, x t + ε * dx t, uε ε t) - f (t, x t + ε * dx t, u t) ≤ 0 := by
          linarith [mul_nonneg hm_pos.le (sub_nonneg.mpr hlt.le)]
        rw [abs_of_nonpos hneg_f, neg_sub] at hdiff_bound
        exact (mul_le_mul_iff_of_pos_left hm_pos).mp (hs.trans hdiff_bound)
    have hu_in_U : uε ε t ∈ U := by
      apply hδU_sub
      rw [Metric.mem_thickening_iff]
      refine ⟨u t, mem_image_of_mem u ht, ?_⟩
      rw [Real.dist_eq]
      have hvr : |uε ε t - u t| ≤ r₀ := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hr₀_dU : r₀ ≤ δU / 2 := min_le_left _ _
      linarith
    exact ⟨hu_in_U, h_lip, heq⟩
  have huε_cont : ∀ ε, |ε| < ε₀ → ContinuousOn (uε ε) (Icc a b) := by
    intro ε hε
    rw [Metric.continuousOn_iff]
    intro t ht η hη
    obtain ⟨hmem_t, heq_t⟩ := huε_spec ε hε t ht
    have hε_dx : ∀ s ∈ Icc a b, |(x s + ε * dx s) - x s| ≤ r₀ := by
      intro s hs
      rw [add_sub_cancel_left, abs_mul]
      have h1 : |ε| ≤ r₀ / (Mdx + 1) := hε.le.trans (min_le_left _ _)
      have h2 : |dx s| ≤ Mdx + 1 := by linarith [hMdx s hs]
      calc |ε| * |dx s| ≤ (r₀ / (Mdx + 1)) * (Mdx + 1) := by gcongr
        _ = r₀ := div_mul_cancel₀ _ hMdx_pos.ne'
    let ψ : ℝ → ℝ := fun s ↦ f (s, x s + ε * dx s, uε ε t) - (f (s, x s, u s) + ε * g s)
    have hψ_cont : ContinuousOn ψ (Icc a b) :=
      ((hf.continuousOn.comp (continuousOn_id.prodMk
        ((hx.add (continuousOn_const.mul hdx)).prodMk continuousOn_const))
        fun _ hs ↦ ⟨hs, mem_univ _, mem_univ _⟩).sub
        ((hf.continuousOn.comp (continuousOn_id.prodMk (hx.prodMk hu))
          fun _ hs ↦ ⟨hs, mem_univ _, mem_univ _⟩).add
          (continuousOn_const.mul hg)))
    have hψ_t : ψ t = 0 := by simp [ψ, heq_t]
    have hε_C : C * |ε| < r₀ := by
      have h1' : |ε| < r₀ / C := lt_of_lt_of_le hε (min_le_right _ _)
      calc C * |ε| < C * (r₀ / C) := mul_lt_mul_of_pos_left h1' hC_pos
        _ = r₀ := mul_div_cancel₀ _ hC_pos.ne'
    obtain ⟨δ₁, hδ₁, hψ_small⟩ := Metric.continuousOn_iff.mp hψ_cont t ht (m * min η (r₀ / 2))
      (mul_pos hm_pos (lt_min hη (by linarith)))
    obtain ⟨δ₂, hδ₂, hu_small⟩ := Metric.continuousOn_iff.mp hu t ht (r₀ - C * |ε|) (by linarith)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hst ↦ ?_⟩
    have hst1 : dist s t < δ₁ := lt_of_lt_of_le hst (min_le_left _ _)
    have hst2 : dist s t < δ₂ := lt_of_lt_of_le hst (min_le_right _ _)
    have hu_st : |u s - u t| < r₀ - C * |ε| := by simpa [Real.dist_eq] using hu_small s hs hst2
    have hmem_t_in_s : uε ε t ∈ Icc (u s - r₀) (u s + r₀) := by
      have h3 : |uε ε t - u t| ≤ C * |ε| := (huε_props ε hε t ht).2.1
      constructor <;> linarith [(abs_le.mp hu_st.le).1, (abs_le.mp hu_st.le).2,
        (abs_le.mp h3).1, (abs_le.mp h3).2]
    obtain ⟨hmem_s, heq_s⟩ := huε_spec ε hε s hs
    have hψ_s : |ψ s| < m * min η (r₀ / 2) := by
      simpa [Real.dist_eq, hψ_t] using hψ_small s hs hst1
    have hdiff_eq : f (s, x s + ε * dx s, uε ε t) - f (s, x s + ε * dx s, uε ε s) = ψ s := by
      dsimp [ψ]; linarith [heq_s]
    rw [Real.dist_eq]
    rcases le_or_gt (uε ε s) (uε ε t) with hle | hlt
    · have hsec := h_secant s hs (x s + ε * dx s) (hε_dx s hs) (uε ε s) (uε ε t)
        hmem_s hmem_t_in_s hle
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      have hnonneg : 0 ≤ ψ s := by linarith [mul_nonneg hm_pos.le (sub_nonneg.mpr hle)]
      rw [abs_of_nonneg hnonneg] at hψ_s
      rw [hdiff_eq] at hsec
      have hlt_min : uε ε t - uε ε s < min η (r₀ / 2) :=
        (mul_lt_mul_iff_of_pos_left hm_pos).mp (lt_of_le_of_lt hsec hψ_s)
      exact lt_of_lt_of_le hlt_min (min_le_left _ _)
    · have hsec := h_secant s hs (x s + ε * dx s) (hε_dx s hs) (uε ε t) (uε ε s)
        hmem_t_in_s hmem_s hlt.le
      rw [abs_of_pos (sub_pos.mpr hlt)]
      have hnonpos : ψ s ≤ 0 := by linarith [mul_nonneg hm_pos.le (sub_nonneg.mpr hlt.le)]
      rw [abs_of_nonpos hnonpos] at hψ_s
      have hsec' : m * (uε ε s - uε ε t) ≤ -ψ s := by linarith
      have hlt_min : uε ε s - uε ε t < min η (r₀ / 2) :=
        (mul_lt_mul_iff_of_pos_left hm_pos).mp (lt_of_le_of_lt hsec' hψ_s)
      exact lt_of_lt_of_le hlt_min (min_le_left _ _)
  have huε_deriv : ∀ t ∈ Icc a b, HasDerivAt (fun ε ↦ uε ε t)
      ((g t - partialX f t (x t) (u t) * dx t) / partialU f t (x t) (u t)) 0 := by
    intro t ht
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hfu_pos : 0 < partialU f t (x t) (u t) := hreg t ht
    have hF_fd := hasFDerivAt_pair_XU_of_contDiffOn hf ht (x t) (u t)
    have hF_lo := hF_fd.isLittleO
    have hq_tendsto : Tendsto (fun ε : ℝ ↦ (x t + ε * dx t, uε ε t)) (𝓝[≠] 0) (𝓝 (x t, u t)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro η hη
      have hK_pos : 0 < |dx t| + C + 1 := by positivity
      refine ⟨min ε₀ (η / (|dx t| + C + 1)), lt_min hε₀_pos (div_pos hη hK_pos),
        fun {ε} _ hε ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hε
      have hε' : |ε| < ε₀ := lt_of_lt_of_le hε (min_le_left _ _)
      have hlip := (huε_props ε hε' t ht).2.1
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul]
      have h1 : |ε| * |dx t| < η := by
        calc |ε| * |dx t| = |dx t| * |ε| := mul_comm _ _
          _ ≤ (|dx t| + C + 1) * |ε| := by gcongr; linarith
          _ < (|dx t| + C + 1) * (η / (|dx t| + C + 1)) :=
              mul_lt_mul_of_pos_left (lt_of_lt_of_le hε (min_le_right _ _)) hK_pos
          _ = η := mul_div_cancel₀ _ hK_pos.ne'
      have h2 : |uε ε t - u t| < η := by
        calc |uε ε t - u t| ≤ C * |ε| := hlip
          _ ≤ (|dx t| + C + 1) * |ε| := by gcongr; linarith [abs_nonneg (dx t)]
          _ < (|dx t| + C + 1) * (η / (|dx t| + C + 1)) :=
              mul_lt_mul_of_pos_left (lt_of_lt_of_le hε (min_le_right _ _)) hK_pos
          _ = η := mul_div_cancel₀ _ hK_pos.ne'
      exact max_lt h1 h2
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    have hK_pos : 0 < |dx t| + C + 1 := by positivity
    set c := ((η / 2) * partialU f t (x t) (u t)) / (|dx t| + C + 1)
    have hc_pos : 0 < c := div_pos (mul_pos (by linarith) hfu_pos) hK_pos
    have hev_q : ∀ᶠ q in 𝓝 (x t, u t),
        ‖f (t, q.1, q.2) - f (t, x t, u t) -
          (partialX f t (x t) (u t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            partialU f t (x t) (u t) • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - (x t, u t))‖ ≤
          c * ‖q - (x t, u t)‖ :=
      hF_lo.bound hc_pos
    have hev_ε : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        ‖f (t, x t + ε * dx t, uε ε t) - f (t, x t, u t) -
          (partialX f t (x t) (u t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            partialU f t (x t) (u t) • ContinuousLinearMap.snd ℝ ℝ ℝ)
            ((x t + ε * dx t, uε ε t) - (x t, u t))‖ ≤
          c * ‖(x t + ε * dx t, uε ε t) - (x t, u t)‖ :=
      hq_tendsto.eventually hev_q
    have hball_ε : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ε ∈ Metric.ball (0 : ℝ) ε₀ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε₀_pos)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hev_ε.and hball_ε)
    refine ⟨δ, hδ_pos, fun {ε} hε_ne hε_δ ↦ ?_⟩
    obtain ⟨hrem, hε_ball⟩ := hδ_sub ⟨hε_δ, hε_ne⟩
    have hε0 : |ε| < ε₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hε_ball
    obtain ⟨_, hlip, heq⟩ := huε_props ε hε0 t ht
    have hnorm_q : ‖(x t + ε * dx t, uε ε t) - (x t, u t)‖ ≤ (|dx t| + C + 1) * |ε| := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left, Real.norm_eq_abs, abs_mul]
      refine max_le ?_ ?_
      · calc |ε| * |dx t| = |dx t| * |ε| := mul_comm _ _
          _ ≤ (|dx t| + C + 1) * |ε| := by gcongr; linarith
      · calc |uε ε t - u t| ≤ C * |ε| := hlip
          _ ≤ (|dx t| + C + 1) * |ε| := by gcongr; linarith [abs_nonneg (dx t)]
    have hrem_abs : |ε * (g t - partialX f t (x t) (u t) * dx t) -
        partialU f t (x t) (u t) * (uε ε t - u t)| ≤ (η / 2) * partialU f t (x t) (u t) * |ε| := by
      have hlin : (partialX f t (x t) (u t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          partialU f t (x t) (u t) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((x t + ε * dx t, uε ε t) - (x t, u t)) =
          partialX f t (x t) (u t) * (ε * dx t) + partialU f t (x t) (u t) * (uε ε t - u t) := by
        simp [smul_eq_mul]
      rw [heq, hlin, Real.norm_eq_abs] at hrem
      have hring : f (t, x t, u t) + ε * g t - f (t, x t, u t) -
          (partialX f t (x t) (u t) * (ε * dx t) + partialU f t (x t) (u t) * (uε ε t - u t)) =
          ε * (g t - partialX f t (x t) (u t) * dx t) -
            partialU f t (x t) (u t) * (uε ε t - u t) := by ring
      rw [hring] at hrem
      calc |ε * (g t - partialX f t (x t) (u t) * dx t) -
            partialU f t (x t) (u t) * (uε ε t - u t)|
          ≤ c * ‖(x t + ε * dx t, uε ε t) - (x t, u t)‖ := hrem
        _ ≤ c * ((|dx t| + C + 1) * |ε|) := mul_le_mul_of_nonneg_left hnorm_q hc_pos.le
        _ = (η / 2) * partialU f t (x t) (u t) * |ε| := by
            dsimp [c]; field_simp [hK_pos.ne']
    rw [Real.dist_eq, zero_add, huε_zero t ht, smul_eq_mul, inv_mul_eq_div]
    have hε_abs_pos : 0 < |ε| := abs_pos.mpr hε_ne
    have hdenom_pos : 0 < |ε| * partialU f t (x t) (u t) := mul_pos hε_abs_pos hfu_pos
    have hquot : |(uε ε t - u t) / ε -
        (g t - partialX f t (x t) (u t) * dx t) / partialU f t (x t) (u t)| =
        |ε * (g t - partialX f t (x t) (u t) * dx t) -
          partialU f t (x t) (u t) * (uε ε t - u t)| / (|ε| * partialU f t (x t) (u t)) := by
      have hid : (uε ε t - u t) / ε -
          (g t - partialX f t (x t) (u t) * dx t) / partialU f t (x t) (u t) =
          -(ε * (g t - partialX f t (x t) (u t) * dx t) -
            partialU f t (x t) (u t) * (uε ε t - u t)) / (ε * partialU f t (x t) (u t)) := by
        rw [div_sub_div _ _ hε_ne hfu_pos.ne', neg_div]
        ring
      rw [hid, abs_div, abs_neg, abs_mul, abs_of_pos hfu_pos]
    rw [hquot, div_lt_iff₀ hdenom_pos]
    calc |ε * (g t - partialX f t (x t) (u t) * dx t) -
          partialU f t (x t) (u t) * (uε ε t - u t)|
        ≤ (η / 2) * partialU f t (x t) (u t) * |ε| := hrem_abs
      _ < η * (|ε| * partialU f t (x t) (u t)) := by
          have : 0 < |ε| * partialU f t (x t) (u t) := hdenom_pos
          nlinarith
  exact ⟨ε₀, C, uε, hε₀_pos, hC_pos, huε_zero, huε_cont, huε_props, huε_deriv⟩

private lemma exists_implicit_control {a b : ℝ} (hab : a < b) {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ univ ×ˢ univ)) {x u dx g : ℝ → ℝ}
    (hx : ContinuousOn x (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (huU : ∀ t ∈ Icc a b, u t ∈ U)
    (hreg : ∀ t ∈ Icc a b, partialU f t (x t) (u t) ≠ 0)
    (hdx : ContinuousOn dx (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ∃ (ε₀ C : ℝ) (uε : ℝ → ℝ → ℝ), 0 < ε₀ ∧ 0 < C ∧
      (∀ t ∈ Icc a b, uε 0 t = u t) ∧
      (∀ ε, |ε| < ε₀ → ContinuousOn (uε ε) (Icc a b)) ∧
      (∀ ε, |ε| < ε₀ → ∀ t ∈ Icc a b,
        uε ε t ∈ U ∧ |uε ε t - u t| ≤ C * |ε| ∧
          f (t, x t + ε * dx t, uε ε t) = f (t, x t, u t) + ε * g t) ∧
      (∀ t ∈ Icc a b, HasDerivAt (fun ε ↦ uε ε t)
        ((g t - partialX f t (x t) (u t) * dx t) / partialU f t (x t) (u t)) 0) := by
  have hcont_fu : ContinuousOn (fun t ↦ partialU f t (x t) (u t)) (Icc a b) :=
    (continuousOn_partialU_of_contDiffOn hab hf).comp
      (continuousOn_id.prodMk (hx.prodMk hu)) fun _ ht ↦ ⟨ht, mem_univ _, mem_univ _⟩
  rcases exists_sign_on_Icc hab.le hcont_fu hreg with hpos | hneg
  · exact exists_implicit_control_pos hab hU hf hx hu huU hpos hdx hg
  · have hpos' : ∀ t ∈ Icc a b, 0 < partialU (-f) t (x t) (u t) := fun t ht ↦ by
      have hd : HasDerivAt (fun v ↦ (-f) (t, x t, v)) (-partialU f t (x t) (u t)) (u t) :=
        (hasDerivAt_partialU_of_contDiffOn hf ht (x t) (u t)).neg
      unfold partialU; rw [hd.deriv]; linarith [hneg t ht]
    obtain ⟨ε₀, C, uε, hε₀, hC, h0, hcont, hprops, hderiv⟩ :=
      exists_implicit_control_pos hab hU hf.neg hx hu huU hpos' hdx hg.neg
    refine ⟨ε₀, C, uε, hε₀, hC, h0, hcont, fun ε hε t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨huU', hlip', heq'⟩ := hprops ε hε t ht
      refine ⟨huU', hlip', ?_⟩
      simp only [Pi.neg_apply] at heq'
      linarith
    · have hd_t := hderiv t ht
      have hpx : partialX (-f) t (x t) (u t) = -partialX f t (x t) (u t) := by
        have hd := (hasDerivAt_partialX_of_contDiffOn hf ht (x t) (u t)).neg
        unfold partialX
        simp [Pi.neg_apply]
      have hpu : partialU (-f) t (x t) (u t) = -partialU f t (x t) (u t) := by
        have hd := (hasDerivAt_partialU_of_contDiffOn hf ht (x t) (u t)).neg
        unfold partialU
        simp [Pi.neg_apply]
      have hquot : ((-g) t - partialX (-f) t (x t) (u t) * dx t) / partialU (-f) t (x t) (u t) =
          (g t - partialX f t (x t) (u t) * dx t) / partialU f t (x t) (u t) := by
        rw [hpx, hpu, Pi.neg_apply]; field_simp [hreg t ht]; ring
      change HasDerivAt (fun ε ↦ uε ε t)
        (((-g) t - partialX (-f) t (x t) (u t) * dx t) / partialU (-f) t (x t) (u t)) 0 at hd_t
      rwa [hquot] at hd_t

/-- **Necessary optimality condition for the EWGFOCP (Theorem 2, lines 308–343)**:
if $0 \le \alpha < 1$, $\beta > 0$, $B(\alpha) \ne 0$, $w \in C^1([a, b])$ is strictly positive,
$U \subseteq \mathbb{R}$ is open (line 282), $L, f \in C^1([a, b] \times \mathbb{R} \times
\mathbb{R})$ (strengthening differentiability at lines 305–306), $(x, u)$ is a minimizer of
Eqs. (10)–(12), and the control sensitivity $\partial f / \partial u(t, x(t), u(t))$
does not vanish on $[a, b]$ (substituting for the informal controllability assumption at line 300),
then there exists a continuous costate $\lambda$ on $[a, b]$ satisfying the Hamiltonian system and
the stationary condition. -/
theorem necessary_optimality_ewgfocp {L f : ℝ × ℝ × ℝ → ℝ} {B : ℝ → ℝ} {α β a b x_a x_b : ℝ}
    {U : Set ℝ} {w x u : ℝ → ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    (hw : ContDiffOn ℝ 1 w (Icc a b)) (hwpos : ∀ t ∈ Icc a b, 0 < w t)
    (hU : IsOpen U)
    (hL : ContDiffOn ℝ 1 L (Icc a b ×ˢ univ ×ˢ univ))
    (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ univ ×ˢ univ))
    (hmin : IsEWGFOCPMinimizer L B α β a b w f U x_a x_b x u)
    (hreg : ∀ t ∈ Icc a b, partialU f t (x t) (u t) ≠ 0) :
    ∃ lam : ℝ → ℝ, ContinuousOn lam (Icc a b) ∧
      SatisfiesHamiltonianSystem L B α β a b w f x lam u ∧
      SatisfiesStationaryCondition L f a b x lam u := by
  obtain ⟨⟨⟨hu_cont, huU⟩, hx_H1, hdyn, hxa, hxb⟩, hopt⟩ := hmin
  have hw0 : ∀ t ∈ Icc a b, w t ≠ 0 := fun t ht ↦ (hwpos t ht).ne'
  let lam : ℝ → ℝ := fun t ↦ -partialU L t (x t) (u t) / partialU f t (x t) (u t)
  have h_traj : ContinuousOn (fun t ↦ (t, x t, u t)) (Icc a b) :=
    continuousOn_id.prodMk (hx_H1.continuousOn.prodMk hu_cont)
  have h_maps : MapsTo (fun t ↦ (t, x t, u t)) (Icc a b) (Icc a b ×ˢ univ ×ˢ univ) :=
    fun _ ht ↦ ⟨ht, mem_univ _, mem_univ _⟩
  have hlam_cont : ContinuousOn lam (Icc a b) :=
    (((continuousOn_partialU_of_contDiffOn hab hL).comp h_traj h_maps).neg).div
      ((continuousOn_partialU_of_contDiffOn hab hf).comp h_traj h_maps) hreg
  have hSC : SatisfiesStationaryCondition L f a b x lam u := by
    intro t ht
    rw [hamiltonianPartialU_eq_of_contDiffOn hL hf ht]
    dsimp [lam]; field_simp [hreg t ht]; ring
  have hHx_cont : ContinuousOn (fun t ↦ hamiltonianPartialX L f t (x t) (lam t) (u t)) (Icc a b) :=
    (((continuousOn_partialX_of_contDiffOn hab hL).comp h_traj h_maps).add
      (hlam_cont.mul ((continuousOn_partialX_of_contDiffOn hab hf).comp h_traj h_maps))).congr
        fun t ht ↦ hamiltonianPartialX_eq_of_contDiffOn hL hf ht (x t) (lam t) (u t)
  have hDlam_cont : ContinuousOn
      (rightWeightedGenFracDeriv B α β a b w (fun s ↦ lam s / w s ^ 2)) (Icc a b) :=
    continuousOn_rightWeightedGenFracDeriv hab hβ hw.continuousOn hw0
      (hlam_cont.div (hw.continuousOn.pow 2) fun t ht ↦ pow_ne_zero 2 (hw0 t ht))
  have h_orth : ∀ dx : ℝ → ℝ, ContDiff ℝ 1 dx → (∀ t ∉ Ioo a b, dx t = 0) →
      ∫ t in a..b, (hamiltonianPartialX L f t (x t) (lam t) (u t) -
        w t ^ 2 * rightWeightedGenFracDeriv B α β a b w (fun s ↦ lam s / w s ^ 2) t) *
        dx t = 0 := by
    intro dx hdx_cd hdx_supp
    have hdx_H1 : MemIntervalH1 a b dx := memIntervalH1_of_contDiff hdx_cd
    let g : ℝ → ℝ := leftWeightedGenFracDeriv B α β a b w dx
    have hg_cont : ContinuousOn g (Icc a b) :=
      continuousOn_leftWeightedGenFracDeriv hab hβ hw.continuousOn hw0 hdx_H1.continuousOn
    obtain ⟨ε₀, C, uε, hε₀, hC, huε_zero, huε_cont, huε_props, huε_deriv⟩ :=
      exists_implicit_control hab hU hf hx_H1.continuousOn hu_cont huU hreg
        hdx_H1.continuousOn hg_cont
    let xε : ℝ → ℝ → ℝ := fun ε t ↦ x t + ε * dx t
    have hxε_adm : ∀ ε, |ε| < ε₀ → IsAdmissiblePair B α β a b w f U x_a x_b (uε ε) (xε ε) := by
      intro ε hε
      refine ⟨⟨huε_cont ε hε, fun t ht ↦ (huε_props ε hε t ht).1⟩, ?_, ?_, ?_, ?_⟩
      · exact hx_H1.add (hdx_H1.const_smul ε)
      · intro t ht
        have hlin1 : leftWeightedGenFracDeriv B α β a b w (xε ε) t =
            leftWeightedGenFracDeriv B α β a b w x t +
              ε * leftWeightedGenFracDeriv B α β a b w dx t := by
          have heq : xε ε = x + ε • dx := funext fun _ ↦ by simp [xε, smul_eq_mul]
          rw [heq, leftWeightedGenFracDeriv_add hab hα hβ hB hw.continuousOn hw0
            hx_H1.continuousOn (hdx_H1.const_smul ε).continuousOn ht,
            leftWeightedGenFracDeriv_const_smul]
        rw [hlin1, hdyn t ht, (huε_props ε hε t ht).2.2]
      · have : a ∉ Ioo a b := fun h ↦ lt_irrefl a h.1
        simp [xε, hdx_supp a this, hxa]
      · have : b ∉ Ioo a b := fun h ↦ lt_irrefl b h.2
        simp [xε, hdx_supp b this, hxb]
    have h0eq : ewgfocpObjective L a b (xε 0) (uε 0) = ewgfocpObjective L a b x u :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hab.le] at ht
        simp [xε, huε_zero t ht]
    have hloc_min : IsLocalMin (fun ε ↦ ewgfocpObjective L a b (xε ε) (uε ε)) 0 := by
      rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
      refine ⟨Metric.ball 0 ε₀, fun ε hε ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hε₀⟩
      have hε' : |ε| < ε₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hε
      rw [h0eq]
      exact hopt (xε ε) (uε ε) (hxε_adm ε hε')
    let du : ℝ → ℝ := fun t ↦ (g t - partialX f t (x t) (u t) * dx t) / partialU f t (x t) (u t)
    have hdu_cont : ContinuousOn du (Icc a b) :=
      (hg_cont.sub (((continuousOn_partialX_of_contDiffOn hab hf).comp h_traj h_maps).mul
        hdx_H1.continuousOn)).div
        ((continuousOn_partialU_of_contDiffOn hab hf).comp h_traj h_maps) hreg
    let ψ' : ℝ → ℝ := fun t ↦
      partialX L t (x t) (u t) * dx t + partialU L t (x t) (u t) * du t
    have hψ'_cont : ContinuousOn ψ' (Icc a b) :=
      (((continuousOn_partialX_of_contDiffOn hab hL).comp h_traj h_maps).mul
        hdx_H1.continuousOn).add
        (((continuousOn_partialU_of_contDiffOn hab hL).comp h_traj h_maps).mul hdu_cont)
    have h_deriv_obj : HasDerivAt (fun ε ↦ ewgfocpObjective L a b (xε ε) (uε ε))
        (∫ t in a..b, ψ' t) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h_int_eq : ∀ ε : ℝ, |ε| < ε₀ →
          ε⁻¹ • (ewgfocpObjective L a b (xε (0 + ε)) (uε (0 + ε)) -
            ewgfocpObjective L a b (xε 0) (uε 0)) =
          ∫ t in Ioc a b, ε⁻¹ * (L (t, xε ε t, uε ε t) - L (t, x t, u t)) := by
        intro ε hε
        rw [zero_add, smul_eq_mul, h0eq, ewgfocpObjective_def, ewgfocpObjective_def,
          intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
          ← integral_sub, ← integral_const_mul]
        · exact (((hL.continuousOn.comp (continuousOn_id.prodMk
            ((hx_H1.continuousOn.add (continuousOn_const.mul hdx_H1.continuousOn)).prodMk
              (huε_cont ε hε))) h_maps).integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self)
        · exact ((hL.continuousOn.comp h_traj h_maps).integrableOn_compact
            isCompact_Icc).mono_set Ioc_subset_Icc_self
      rw [intervalIntegral.integral_of_le hab.le]
      have h_ev_eq : (fun ε : ℝ ↦ ε⁻¹ • (ewgfocpObjective L a b (xε (0 + ε)) (uε (0 + ε)) -
            ewgfocpObjective L a b (xε 0) (uε 0))) =ᶠ[𝓝[≠] 0]
          fun ε ↦ ∫ t in Ioc a b, ε⁻¹ * (L (t, xε ε t, uε ε t) - L (t, x t, u t)) := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε₀)] with ε hε
        exact h_int_eq ε (by simpa [Metric.mem_ball, Real.dist_eq] using hε)
      rw [tendsto_congr' h_ev_eq]
      obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_H1.continuousOn
      obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
      obtain ⟨Mdx, hMdx⟩ := isCompact_Icc.exists_bound_of_continuousOn hdx_H1.continuousOn
      let KL : Set (ℝ × ℝ × ℝ) := Icc a b ×ˢ
        Icc (-(Mx + (|Mdx| + 1) * ε₀ + 1)) (Mx + (|Mdx| + 1) * ε₀ + 1) ×ˢ
        Icc (-(Mu + C * ε₀ + 1)) (Mu + C * ε₀ + 1)
      have hKL_comp : IsCompact KL := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      have hKL_sub : KL ⊆ Icc a b ×ˢ univ ×ˢ univ := fun _ hp ↦ ⟨hp.1, mem_univ _, mem_univ _⟩
      obtain ⟨ML, hML⟩ := hKL_comp.exists_bound_of_continuousOn
        ((hL.continuousOn_fderivWithin (uniqueDiffOn_Icc_prod_univ hab) le_rfl).mono hKL_sub)
      let Bnd : ℝ := ML * ((|Mdx| + 1) + C)
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Bnd) ?_ ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε₀)] with ε hε
        have hε' : |ε| < ε₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hε
        have hc : ContinuousOn
            (fun t ↦ ε⁻¹ * (L (t, xε ε t, uε ε t) - L (t, x t, u t))) (Icc a b) :=
          continuousOn_const.mul ((hL.continuousOn.comp (continuousOn_id.prodMk
            ((hx_H1.continuousOn.add (continuousOn_const.mul hdx_H1.continuousOn)).prodMk
              (huε_cont ε hε'))) h_maps).sub (hL.continuousOn.comp h_traj h_maps))
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 hε₀)] with ε ⟨hε_ne, hε_b⟩
        have hε' : |ε| < ε₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hε_b
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht_oc
        have ht : t ∈ Icc a b := Ioc_subset_Icc_self ht_oc
        obtain ⟨_, hlip_u, _⟩ := huε_props ε hε' t ht
        have hconv : Convex ℝ KL :=
          (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
        have hp0 : (t, x t, u t) ∈ KL := ⟨ht,
          ⟨by have := (abs_le.mp (hMx t ht)).1; nlinarith [abs_nonneg Mdx],
           by have := (abs_le.mp (hMx t ht)).2; nlinarith [abs_nonneg Mdx]⟩,
          ⟨by have := (abs_le.mp (hMu t ht)).1; nlinarith,
           by have := (abs_le.mp (hMu t ht)).2; nlinarith⟩⟩
        have hp1 : (t, xε ε t, uε ε t) ∈ KL := by
          have h1 : |xε ε t| ≤ Mx + (|Mdx| + 1) * ε₀ + 1 := by
            calc |x t + ε * dx t| ≤ |x t| + |ε| * |dx t| := by
                  simpa [abs_mul] using abs_add_le (x t) (ε * dx t)
              _ ≤ Mx + ε₀ * (|Mdx| + 1) := by
                  have h1x : |x t| ≤ Mx := hMx t ht
                  have h1dx : |dx t| ≤ |Mdx| + 1 :=
                    (hMdx t ht).trans ((le_abs_self Mdx).trans (le_add_of_nonneg_right zero_le_one))
                  have h1eps : |ε| ≤ ε₀ := hε'.le
                  have h1dx_nn : 0 ≤ |dx t| := abs_nonneg _
                  nlinarith
              _ ≤ Mx + (|Mdx| + 1) * ε₀ + 1 := by linarith
          have h2 : |uε ε t| ≤ Mu + C * ε₀ + 1 := by
            calc |uε ε t| ≤ |u t| + |uε ε t - u t| := by
                  simpa using abs_add_le (u t) (uε ε t - u t)
              _ ≤ Mu + C * |ε| := add_le_add (hMu t ht) hlip_u
              _ ≤ Mu + C * ε₀ + 1 := by nlinarith
          exact ⟨ht, abs_le.mp h1, abs_le.mp h2⟩
        have hlip_L := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun p hp ↦ ((hL.differentiableOn one_ne_zero p (hKL_sub hp)).hasFDerivWithinAt.mono
            hKL_sub)) hML hp0 hp1
        have hML_nn : 0 ≤ ML := (norm_nonneg _).trans (hML _ hp0)
        rw [Real.norm_eq_abs] at hlip_L
        rw [Real.norm_eq_abs, abs_mul, abs_inv]
        have hnorm_p : ‖(t, xε ε t, uε ε t) - (t, x t, u t)‖ ≤ ((|Mdx| + 1) + C) * |ε| := by
          rw [Prod.norm_def, Prod.norm_def]
          simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
            xε, add_sub_cancel_left, Real.norm_eq_abs, abs_mul]
          refine max_le (by positivity) (max_le ?_ ?_)
          · have h1 : |ε| * |dx t| ≤ |ε| * (|Mdx| + 1) :=
              mul_le_mul_of_nonneg_left
                ((hMdx t ht).trans ((le_abs_self Mdx).trans (le_add_of_nonneg_right zero_le_one)))
                (abs_nonneg _)
            have h2 : 0 ≤ C * |ε| := mul_nonneg hC.le (abs_nonneg _)
            linarith
          · have h2 : 0 ≤ (|Mdx| + 1) * |ε| := mul_nonneg (by positivity) (abs_nonneg _)
            linarith [hlip_u]
        calc |ε|⁻¹ * |L (t, xε ε t, uε ε t) - L (t, x t, u t)|
            ≤ |ε|⁻¹ * (ML * ‖(t, xε ε t, uε ε t) - (t, x t, u t)‖) := by gcongr
          _ ≤ |ε|⁻¹ * (ML * (((|Mdx| + 1) + C) * |ε|)) := by gcongr
          _ = Bnd := by dsimp [Bnd]; field_simp [abs_ne_zero.mpr hε_ne]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht_oc
        have ht : t ∈ Icc a b := Ioc_subset_Icc_self ht_oc
        have hd_t : HasDerivAt (fun ε ↦ L (t, xε ε t, uε ε t)) (ψ' t) 0 := by
          have hp : HasDerivAt (fun ε : ℝ ↦ (xε ε t, uε ε t)) (dx t, du t) 0 := by
            have hx_d : HasDerivAt (fun ε : ℝ ↦ xε ε t) (dx t) 0 := by
              simpa [xε] using ((hasDerivAt_id' (0 : ℝ)).mul_const (dx t)).const_add (x t)
            exact hx_d.prodMk (huε_deriv t ht)
          have hfd : HasFDerivAt (fun q : ℝ × ℝ ↦ L (t, q.1, q.2))
              (partialX L t (x t) (u t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                partialU L t (x t) (u t) • ContinuousLinearMap.snd ℝ ℝ ℝ)
              (xε 0 t, uε 0 t) := by
            simpa [xε, huε_zero t ht] using hasFDerivAt_pair_XU_of_contDiffOn hL ht (x t) (u t)
          convert hfd.comp_hasDerivAt 0 hp using 1
          · rfl
          · dsimp [ψ']; simp [smul_eq_mul]
        simpa [slope_def_field, huε_zero t ht, xε] using hd_t.tendsto_slope_zero
    have hzero_int : ∫ t in a..b, ψ' t = 0 := hloc_min.hasDerivAt_eq_zero h_deriv_obj
    have hid_int : ∫ t in a..b, ψ' t =
        ∫ t in a..b, (hamiltonianPartialX L f t (x t) (lam t) (u t) * dx t -
          lam t * leftWeightedGenFracDeriv B α β a b w dx t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hab.le] at ht
      rw [hamiltonianPartialX_eq_of_contDiffOn hL hf ht]
      dsimp [ψ', du, lam, g]
      field_simp [hreg t ht]; ring
    have hHx_dx_int : IntervalIntegrable
        (fun t ↦ hamiltonianPartialX L f t (x t) (lam t) (u t) * dx t) volume a b :=
      ((hHx_cont.mul hdx_H1.continuousOn).mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
    have hlam_g_int : IntervalIntegrable
        (fun t ↦ lam t * leftWeightedGenFracDeriv B α β a b w dx t) volume a b :=
      ((hlam_cont.mul hg_cont).mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
    have hwDlam_int : IntervalIntegrable (fun t ↦
        w t ^ 2 * dx t * rightWeightedGenFracDeriv B α β a b w (fun s ↦ lam s / w s ^ 2) t)
        volume a b :=
      ((((hw.continuousOn.pow 2).mul hdx_H1.continuousOn).mul hDlam_cont).mono
        (by rw [uIcc_of_le hab.le])).intervalIntegrable
    rw [hid_int, intervalIntegral.integral_sub hHx_dx_int hlam_g_int,
      integral_mul_leftWeightedGenFracDeriv_of_continuousOn hab hα hβ hB hw.continuousOn hw0
        hlam_cont hdx_H1.continuousOn,
      ← intervalIntegral.integral_sub hHx_dx_int hwDlam_int] at hzero_int
    · refine Eq.trans ?_ hzero_int
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have h_adj_cont : ContinuousOn (fun t ↦
      hamiltonianPartialX L f t (x t) (lam t) (u t) -
        w t ^ 2 * rightWeightedGenFracDeriv B α β a b w (fun s ↦ lam s / w s ^ 2) t) (Icc a b) :=
    hHx_cont.sub ((hw.continuousOn.pow 2).mul hDlam_cont)
  have h_adj := eqOn_zero_Icc_of_integral_mul_contDiff_compactSupport hab h_adj_cont h_orth
  refine ⟨lam, hlam_cont, fun t ht ↦ ⟨?_, ?_⟩, hSC⟩
  · rw [hamiltonianPartialLam_eq]; exact hdyn t ht
  · linarith [h_adj t ht]

end PontryaginMaximumPrinciple

/-! ### Remark 2 Specializations (Eqs. (20)–(22), items 1–3) -/

section Remark2Corollaries

/-- **Remark 2(1) (Eq. (20), lines 405–417)**: weak Caputo–Fabrizio fractional Pontryagin's
maximum principle ($w \equiv 1$ and $\beta = 1$). -/
theorem necessary_optimality_caputoFabrizio {L f : ℝ × ℝ × ℝ → ℝ} {B : ℝ → ℝ} {α a b x_a x_b : ℝ}
    {U : Set ℝ} {x u : ℝ → ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hB : B α ≠ 0)
    (hU : IsOpen U)
    (hL : ContDiffOn ℝ 1 L (Icc a b ×ˢ univ ×ˢ univ))
    (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ univ ×ˢ univ))
    (hmin : IsEWGFOCPMinimizer L B α 1 a b (fun _ ↦ 1) f U x_a x_b x u)
    (hreg : ∀ t ∈ Icc a b, partialU f t (x t) (u t) ≠ 0) :
    ∃ lam : ℝ → ℝ, ContinuousOn lam (Icc a b) ∧
      (∀ t ∈ Icc a b,
        leftWeightedGenFracDeriv B α 1 a b (fun _ ↦ 1) x t =
          hamiltonianPartialLam L f t (x t) (lam t) (u t) ∧
        rightWeightedGenFracDeriv B α 1 a b (fun _ ↦ 1) lam t =
          hamiltonianPartialX L f t (x t) (lam t) (u t)) ∧
      SatisfiesStationaryCondition L f a b x lam u := by
  obtain ⟨lam, hlam_cont, hHS, hSC⟩ := necessary_optimality_ewgfocp hab hα zero_lt_one hB
    contDiffOn_const (fun _ _ ↦ zero_lt_one) hU hL hf hmin hreg
  refine ⟨lam, hlam_cont, fun t ht ↦ ⟨(hHS t ht).1, ?_⟩, hSC⟩
  simpa using (hHS t ht).2

/-- **Remark 2(2) (Eq. (21), lines 419–431)**: weak Atangana–Baleanu fractional Pontryagin's
maximum principle ($w \equiv 1$ and $\beta = \alpha$, for $\alpha \in (0, 1)$). -/
theorem necessary_optimality_atanganaBaleanu {L f : ℝ × ℝ × ℝ → ℝ} {B : ℝ → ℝ} {α a b x_a x_b : ℝ}
    {U : Set ℝ} {x u : ℝ → ℝ}
    (hab : a < b) (hα : α ∈ Ioo 0 1) (hB : B α ≠ 0)
    (hU : IsOpen U)
    (hL : ContDiffOn ℝ 1 L (Icc a b ×ˢ univ ×ˢ univ))
    (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ univ ×ˢ univ))
    (hmin : IsEWGFOCPMinimizer L B α α a b (fun _ ↦ 1) f U x_a x_b x u)
    (hreg : ∀ t ∈ Icc a b, partialU f t (x t) (u t) ≠ 0) :
    ∃ lam : ℝ → ℝ, ContinuousOn lam (Icc a b) ∧
      (∀ t ∈ Icc a b,
        leftWeightedGenFracDeriv B α α a b (fun _ ↦ 1) x t =
          hamiltonianPartialLam L f t (x t) (lam t) (u t) ∧
        rightWeightedGenFracDeriv B α α a b (fun _ ↦ 1) lam t =
          hamiltonianPartialX L f t (x t) (lam t) (u t)) ∧
      SatisfiesStationaryCondition L f a b x lam u := by
  obtain ⟨lam, hlam_cont, hHS, hSC⟩ := necessary_optimality_ewgfocp hab ⟨hα.1.le, hα.2⟩ hα.1 hB
    contDiffOn_const (fun _ _ ↦ zero_lt_one) hU hL hf hmin hreg
  refine ⟨lam, hlam_cont, fun t ht ↦ ⟨(hHS t ht).1, ?_⟩, hSC⟩
  simpa using (hHS t ht).2

/-- **Remark 2(3) (Eq. (22), lines 433–445)**: weak weighted Atangana–Baleanu fractional
Pontryagin's maximum principle ($\beta = \alpha$, for $\alpha \in (0, 1)$). -/
theorem necessary_optimality_weightedAtanganaBaleanu {L f : ℝ × ℝ × ℝ → ℝ} {B : ℝ → ℝ}
    {α a b x_a x_b : ℝ} {U : Set ℝ} {w x u : ℝ → ℝ}
    (hab : a < b) (hα : α ∈ Ioo 0 1) (hB : B α ≠ 0)
    (hw : ContDiffOn ℝ 1 w (Icc a b)) (hwpos : ∀ t ∈ Icc a b, 0 < w t)
    (hU : IsOpen U)
    (hL : ContDiffOn ℝ 1 L (Icc a b ×ˢ univ ×ˢ univ))
    (hf : ContDiffOn ℝ 1 f (Icc a b ×ˢ univ ×ˢ univ))
    (hmin : IsEWGFOCPMinimizer L B α α a b w f U x_a x_b x u)
    (hreg : ∀ t ∈ Icc a b, partialU f t (x t) (u t) ≠ 0) :
    ∃ lam : ℝ → ℝ, ContinuousOn lam (Icc a b) ∧
      SatisfiesHamiltonianSystem L B α α a b w f x lam u ∧
      SatisfiesStationaryCondition L f a b x lam u :=
  necessary_optimality_ewgfocp hab ⟨hα.1.le, hα.2⟩ hα.1 hB hw hwpos hU hL hf hmin hreg

end Remark2Corollaries

/-! ### Non-Vacuity Witness and Singular-Control Counterexample -/

section Witnesses

/-- **Intended-domain non-vacuity witness**: on $[0, 1]$ with $B \equiv 1$, $\alpha = 1/2$,
$\beta = 1$, non-constant weight $w(t) = t + 1$, $L(t, x, u) = \frac{1}{2}(u - 1)^2$, and
$f(t, x, u) = u$, the trajectory $x_*(t) = {}_{0, w} I^{1/2, 1} 1(t)$ with $u_*(t) = 1$
satisfies all hypotheses of `necessary_optimality_ewgfocp` with costate $\lambda \equiv 0$. -/
theorem ewgfocp_minimizer_witness :
    let w : ℝ → ℝ := fun t ↦ t + 1
    let L : ℝ × ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * (p.2.2 - 1) ^ 2
    let f : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.2
    let u₀ : ℝ → ℝ := fun _ ↦ 1
    let x₀ : ℝ → ℝ := leftWeightedGenFracIntegral (fun _ ↦ 1) (1 / 2) 1 0 w u₀
    IsEWGFOCPMinimizer L (fun _ ↦ 1) (1 / 2) 1 0 1 w f univ (x₀ 0) (x₀ 1) x₀ u₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, partialU f t (x₀ t) (u₀ t) ≠ 0) := by
  intro w L f u₀ x₀
  have hw_cd : ContDiffOn ℝ 1 w (Icc 0 1) := (contDiff_id.add contDiff_const).contDiffOn
  have hw_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < w t := fun t ht ↦ by dsimp [w]; linarith [ht.1]
  have hw_ne : ∀ t ∈ Icc (0 : ℝ) 1, w t ≠ 0 := fun t ht ↦ (hw_pos t ht).ne'
  let xPoly : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) + (1 / 2 : ℝ) * (w t)⁻¹ * ((t + 1) ^ 2 / 2 - 1 / 2)
  have hx₀_eq : ∀ t ∈ Icc (0 : ℝ) 1, x₀ t = xPoly t := by
    intro t ht
    dsimp [x₀, u₀, xPoly]
    rw [leftWeightedGenFracIntegral_def, leftWeightedRLIntegral_def]
    have hphi : genFracPhi (fun _ ↦ 1) (1 / 2) = 1 / 2 := by rw [genFracPhi_def]; norm_num
    have hpsi : genFracPsi (fun _ ↦ 1) (1 / 2) = 1 / 2 := by rw [genFracPsi_def]; norm_num
    rw [hphi, hpsi, Real.Gamma_one, inv_one,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
    simp only [sub_self, Real.rpow_zero, one_mul, mul_one]
    have hftc : ∫ s in (0 : ℝ)..t, w s = (t + 1) ^ 2 / 2 - 1 / 2 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun r : ℝ ↦ (r + 1) ^ 2 / 2) (w s) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ (r + 1) ^ 2) (2 * (s + 1) ^ 1 * 1) s :=
          ((hasDerivAt_id' s).add_const 1).pow 2
        simpa [w] using h1.div_const 2
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
      norm_num at hres; exact hres
    rw [hftc]; ring
  have hx₀_H1 : MemIntervalH1 0 1 x₀ := by
    have hcd : ContDiffOn ℝ 1 xPoly (Icc 0 1) := by
      have hinv : ContDiffOn ℝ 1 (fun t ↦ (w t)⁻¹) (Icc 0 1) :=
        fun t ht ↦ (hw_cd t ht).inv (hw_ne t ht)
      have hp2 : ContDiffOn ℝ 1 (fun t : ℝ ↦ (t + 1) ^ 2 / 2 - 1 / 2) (Icc 0 1) :=
        ((((contDiff_id.add contDiff_const).pow 2).div_const 2).sub contDiff_const).contDiffOn
      exact contDiffOn_const.add ((contDiffOn_const.mul hinv).mul hp2)
    have hpoly_H1 := memIntervalH1_of_contDiffOn hcd
    rw [memIntervalH1_iff_w1p zero_lt_one] at hpoly_H1 ⊢
    refine ⟨hpoly_H1.1.congr hx₀_eq, ?_⟩
    obtain ⟨u, hu⟩ := hpoly_H1.2
    exact ⟨u, fun t ↦ (hu t).trans (hx₀_eq t.1 t.2).symm⟩
  refine ⟨⟨⟨⟨continuousOn_const, fun _ _ ↦ mem_univ _⟩, hx₀_H1, ?_, rfl, rfl⟩, ?_⟩, ?_⟩
  · intro t ht
    dsimp [x₀, f, u₀]
    exact leftWeightedGenFracDeriv_leftWeightedGenFracIntegral zero_lt_one
      ⟨by norm_num, by norm_num⟩ zero_lt_one one_ne_zero hw_cd.continuousOn hw_ne
      continuousOn_const ht
  · intro x' u' ⟨⟨hu'_cont, _⟩, _, _, _, _⟩
    have h0 : ewgfocpObjective L 0 1 x₀ u₀ = 0 := by simp [ewgfocpObjective_def, L, u₀]
    rw [h0]
    refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ ?_
    dsimp [L]; positivity
  · intro t _
    have hd : HasDerivAt (fun v : ℝ ↦ f (t, x₀ t, v)) 1 (u₀ t) := hasDerivAt_id' (u₀ t)
    unfold partialU; rw [hd.deriv]; exact one_ne_zero

/-- **Necessity of control sensitivity when controllability is omitted**: on $[0, 1]$ with
$B \equiv 1$, $\alpha = 1/2$, $\beta = 1$, $w \equiv 1$, $U = \mathbb{R}$, $f(t, x, u) = u^2$,
$L(t, x, u) = u$, and $x_a = x_b = 0$, the feasible set is the singleton $\{(0, 0)\}$ (violating
the informal controllability phrase at `main.tex`, line 300, which is not formalized inside
`IsEWGFOCPMinimizer`), so $(0, 0)$ is trivially a global minimizer, yet no costate
$\lambda : \mathbb{R} \to \mathbb{R}$ can satisfy Eq. (14). This witnesses why `hreg`
cannot be dropped from `necessary_optimality_ewgfocp`. -/
theorem counterexample_ewgfocp_singular_control :
    let L : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.2
    let f : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.2 ^ 2
    IsEWGFOCPMinimizer L (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1) f univ 0 0 0 0 ∧
      ¬ ∃ lam : ℝ → ℝ, SatisfiesStationaryCondition L f 0 1 0 lam 0 := by
  intro L f
  refine ⟨⟨⟨⟨continuousOn_const, fun _ _ ↦ mem_univ _⟩,
    memIntervalH1_zero 0 1, ?_, rfl, rfl⟩, ?_⟩, ?_⟩
  · intro t _
    simp [f]
  · intro x' u' ⟨⟨hu'_cont, _⟩, hx'_H1, hdyn', hx'0, hx'1⟩
    have h0 : ewgfocpObjective L 0 1 0 0 = 0 := by simp [ewgfocpObjective_def, L]
    rw [h0]
    have hinv1 : leftWeightedGenFracIntegral (fun _ ↦ 1) (1 / 2) 1 0 (fun _ ↦ 1)
        (fun s ↦ u' s ^ 2) 1 = x' 1 := by
      have hcongr := leftWeightedGenFracIntegral_congrOn (B := fun _ ↦ 1) (α := 1 / 2) (β := 1)
        (a := 0) (b := 1) (w := fun _ ↦ 1) (fun t ht ↦ (hdyn' t ht).symm)
        (right_mem_Icc.mpr zero_le_one)
      rw [hcongr]
      exact leftWeightedGenFracIntegral_leftWeightedGenFracDeriv zero_lt_one
        ⟨by norm_num, by norm_num⟩ zero_lt_one one_ne_zero continuousOn_const
        (fun _ _ ↦ one_ne_zero) hx'_H1.continuousOn (right_mem_Icc.mpr zero_le_one)
    rw [hx'1, leftWeightedGenFracIntegral_caputoFabrizio] at hinv1
    have hphi : genFracPhi (fun _ ↦ 1) (1 / 2) = 1 / 2 := by rw [genFracPhi_def]; norm_num
    have hpsi : genFracPsi (fun _ ↦ 1) (1 / 2) = 1 / 2 := by rw [genFracPsi_def]; norm_num
    rw [hphi, hpsi, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      at hinv1
    have hsq_zero : ∫ s in (0 : ℝ)..1, u' s ^ 2 = 0 := by
      have h1 : 0 ≤ (1 / 2 : ℝ) * u' 1 ^ 2 := by positivity
      have h2 : 0 ≤ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, u' s ^ 2 :=
        mul_nonneg (by norm_num)
          (intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg _)
      linarith
    have hu'_zero : ∀ t ∈ Icc (0 : ℝ) 1, u' t = 0 := by
      intro t ht
      by_contra hne
      have hpos_int : 0 < ∫ s in (0 : ℝ)..1, u' s ^ 2 :=
        intervalIntegral.integral_pos zero_lt_one (hu'_cont.pow 2)
          (fun s _ ↦ sq_nonneg _) ⟨t, ht, sq_pos_of_ne_zero hne⟩
      linarith
    have hobj_zero : ewgfocpObjective L 0 1 x' u' = 0 := by
      rw [ewgfocpObjective_def, intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
        simp [L, hu'_zero t (Ioc_subset_Icc_self ht)]
    linarith
  · rintro ⟨lam, hSC⟩
    have h0 := hSC 0 (left_mem_Icc.mpr zero_le_one)
    dsimp only [L, f] at h0
    simp only [Pi.zero_apply] at h0
    have hL_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := contDiff_snd.comp contDiff_snd
    have hf_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2) := hL_cd.pow 2
    rw [hamiltonianPartialU_eq hL_cd hf_cd] at h0
    have hdL : partialU (fun p : ℝ × ℝ × ℝ ↦ p.2.2) 0 0 0 = 1 := (hasDerivAt_id' (0 : ℝ)).deriv
    have hdf : partialU (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2) 0 0 0 = 0 := by
      have hd : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * (0 : ℝ)) 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      unfold partialU; rw [hd.deriv]; ring
    rw [hdL, hdf] at h0
    linarith

end Witnesses

end Papers.arxiv_2312_10086

