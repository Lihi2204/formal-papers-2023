module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Carlo Morelli, Carmine Giordano, Riccardo Bonalli, Francesco Topputo,
"Characterization of Singular Arcs in Spacecraft Trajectory Optimization", arXiv:2311.04123
(2023-11-07), https://arxiv.org/abs/2311.04123. Original paper copyright (c) 2023 the author(s),
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2311_04123.Problem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Feasible, Optimal, and Singular Extremals and Costate Lemmas

Formalization of feasible and fuel-optimal two-body trajectories, Pontryagin and singular
extremals, planar-to-3D extremal lifting, interval geometry, velocity-costate nonvanishing and
thrust alignment, costate orthogonality, and circular
intended-domain non-vacuity witnesses.

## Main declarations

- `IsFeasibleTwoBodyTrajectory3D`, `IsFeasibleTwoBodyTrajectory2D`,
  `IsPontryaginExtremal3DOn`, `IsPontryaginExtremal2DOn`, `IsOptimalTwoBodyTrajectory3D`,
  `IsOptimalTwoBodyTrajectory2D`, `IsSingularExtremal3DOn`, `IsSingularExtremal2DOn`,
  `IsSingularExtremal2DOn.to3D`: trajectory feasibility, optimality, and singular arcs.
- `interior_nonempty_of_ordConnected_nontrivial`,
  `subset_closure_interior_of_ordConnected_nontrivial`,
  `uniqueDiffOn_of_ordConnected_nontrivial`: interval geometry helpers.
- `IsSingularExtremal3DOn.norm_pv_const`, `IsSingularExtremal3DOn.pv_ne_zero`,
  `IsSingularExtremal3DOn.thrustDir_eq_normalize_pv`, `IsSingularExtremal2DOn.pv_ne_zero`,
  `IsSingularExtremal2DOn.thrustDir_eq_normalize_pv`,
  `IsSingularExtremal3DOn.inner_pv_pr_eq_zero`, `IsSingularExtremal3DOn.hasDerivAt_norm_pv`,
  `IsSingularExtremal2DOn.inner_pv_pr_eq_zero`, `IsSingularExtremal2DOn.hasDerivAt_norm_pv`:
  singular-arc costate lemmas.
- `singularExtremal2D_circular_witness`, `singularExtremal3D_circular_witness`,
  `optimalTwoBodyTrajectory2D_circular_witness`, `optimalTwoBodyTrajectory3D_circular_witness`:
  non-vacuity witnesses on circular two-body motion.

## Source correspondence

- `02_problem.tex` (`arXiv:2311.04123`):
  - Eqs. (46)–(62):
    `IsFeasibleTwoBodyTrajectory3D`, `IsOptimalTwoBodyTrajectory3D`,
    `IsOptimalTwoBodyTrajectory3D.meyerCost_le_iff_mass_ge`.
  - `\label{lemma1}` (lines 108–114): `IsSingularExtremal3DOn.pv_ne_zero`,
    `IsSingularExtremal3DOn.thrustDir_eq_normalize_pv` (and planar versions).
- `03_strategy.tex` (`arXiv:2311.04123`):
  - `\label{lemma2}` (lines 35–54): `IsSingularExtremal3DOn.inner_pv_pr_eq_zero`,
    `IsSingularExtremal3DOn.hasDerivAt_norm_pv` (and planar versions).

## Formalization Notes

- In `02_problem.tex` Eq. (90), singular throttle is written
  `c^* \in (0, 1)`, whereas Pontryagin maximality at `S = 0` allows `c^* \in [0, 1]`
  (used in Section 3 boundary cases).
-/

@[expose] public section

namespace Papers.arxiv_2311_04123

open scoped InnerProductSpace

/-! ### Optimal two-body trajectories & singular extremals -/

section Trajectories

variable {P : SpacecraftParams} {t0 tf m0 : ℝ} {m c pm : ℝ → ℝ}

/-- Feasibility predicate for a 3D low-thrust two-body transfer on `[t0, tf]` (`t0 < tf`). -/
def IsFeasibleTwoBodyTrajectory3D (P : SpacecraftParams) (t0 tf : ℝ)
    (r0 v0 : EuclideanSpace ℝ (Fin 3)) (m0 : ℝ) (rf vf : EuclideanSpace ℝ (Fin 3))
    (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (m c : ℝ → ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  t0 < tf ∧ IsTwoBodyStateSol3D P r v m c n (Set.Icc t0 tf) ∧
    IsAdmissibleControl3D c n (Set.Icc t0 tf) ∧
    r t0 = r0 ∧ v t0 = v0 ∧ m t0 = m0 ∧ r tf = rf ∧ v tf = vf

@[simp, grind =]
lemma isFeasibleTwoBodyTrajectory3D_iff {r0 v0 rf vf : EuclideanSpace ℝ (Fin 3)}
    {r v n : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsFeasibleTwoBodyTrajectory3D P t0 tf r0 v0 m0 rf vf r v m c n ↔
      t0 < tf ∧ IsTwoBodyStateSol3D P r v m c n (Set.Icc t0 tf) ∧
        IsAdmissibleControl3D c n (Set.Icc t0 tf) ∧
        r t0 = r0 ∧ v t0 = v0 ∧ m t0 = m0 ∧ r tf = rf ∧ v tf = vf := Iff.rfl

/-- Feasibility predicate for a planar low-thrust two-body transfer on `[t0, tf]` (`t0 < tf`). -/
def IsFeasibleTwoBodyTrajectory2D (P : SpacecraftParams) (t0 tf : ℝ)
    (r0 v0 : EuclideanSpace ℝ (Fin 2)) (m0 : ℝ) (rf vf : EuclideanSpace ℝ (Fin 2))
    (r v : ℝ → EuclideanSpace ℝ (Fin 2)) (m c : ℝ → ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  t0 < tf ∧ IsTwoBodyStateSol2D P r v m c n (Set.Icc t0 tf) ∧
    IsAdmissibleControl2D c n (Set.Icc t0 tf) ∧
    r t0 = r0 ∧ v t0 = v0 ∧ m t0 = m0 ∧ r tf = rf ∧ v tf = vf

@[simp, grind =]
lemma isFeasibleTwoBodyTrajectory2D_iff {r0 v0 rf vf : EuclideanSpace ℝ (Fin 2)}
    {r v n : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsFeasibleTwoBodyTrajectory2D P t0 tf r0 v0 m0 rf vf r v m c n ↔
      t0 < tf ∧ IsTwoBodyStateSol2D P r v m c n (Set.Icc t0 tf) ∧
        IsAdmissibleControl2D c n (Set.Icc t0 tf) ∧
        r t0 = r0 ∧ v t0 = v0 ∧ m t0 = m0 ∧ r tf = rf ∧ v tf = vf := Iff.rfl

/-- Planar feasible trajectories lift to 3D feasible trajectories via `embed2Dto3D`. -/
theorem IsFeasibleTwoBodyTrajectory2D.to3D {r0 v0 rf vf : EuclideanSpace ℝ (Fin 2)}
    {r v n : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsFeasibleTwoBodyTrajectory2D P t0 tf r0 v0 m0 rf vf r v m c n) :
    IsFeasibleTwoBodyTrajectory3D P t0 tf (embed2Dto3D r0) (embed2Dto3D v0) m0
      (embed2Dto3D rf) (embed2Dto3D vf) (fun t ↦ embed2Dto3D (r t)) (fun t ↦ embed2Dto3D (v t))
      m c (fun t ↦ embed2Dto3D (n t)) := by
  obtain ⟨ht, hst, hadm, hr0, hv0, hm0, hrf, hvf⟩ := h
  refine ⟨ht, hst.to3D, hadm.to3D, ?_, ?_, hm0, ?_, ?_⟩ <;> simp [hr0, hv0, hrf, hvf]

/-- Along any feasible 3D trajectory, spacecraft mass is nonincreasing on `[t0, tf]`. -/
theorem IsFeasibleTwoBodyTrajectory3D.mass_le_initial {r0 v0 rf vf : EuclideanSpace ℝ (Fin 3)}
    {r v n : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsFeasibleTwoBodyTrajectory3D P t0 tf r0 v0 m0 rf vf r v m c n) : m tf ≤ m0 := by
  obtain ⟨ht, hst, hadm, _, _, hm0, _, _⟩ := h
  have hcont : ContinuousOn m (Set.Icc t0 tf) := fun t ht' ↦
    (hst t ht').2.2.2.2.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ m (interior (Set.Icc t0 tf)) := fun t ht' ↦
    (hst t (interior_subset ht')).2.2.2.2.differentiableAt.differentiableWithinAt
  have hderiv_nonpos : ∀ t ∈ interior (Set.Icc t0 tf), deriv m t ≤ 0 := fun t ht' ↦ by
    have htI : t ∈ Set.Icc t0 tf := interior_subset ht'
    rw [(hst t htI).2.2.2.2.deriv]
    have hcoeff : 0 < P.Tmax / (P.Isp * P.g0) := div_pos P.Tmax_pos P.isp_mul_g0_pos
    have hc0 : 0 ≤ c t := (hadm t htI).1.1
    nlinarith
  rw [← hm0]
  exact antitoneOn_of_deriv_nonpos (convex_Icc t0 tf) hcont hdiff hderiv_nonpos
    ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le

/-- Pontryagin extremal predicate in 3D on `I`. -/
def IsPontryaginExtremal3DOn (P : SpacecraftParams) (r v : ℝ → EuclideanSpace ℝ (Fin 3))
    (m c : ℝ → ℝ) (n pr pv : ℝ → EuclideanSpace ℝ (Fin 3)) (pm : ℝ → ℝ) (I : Set ℝ) : Prop :=
  IsTwoBodyStateSol3D P r v m c n I ∧ IsTwoBodyCostateSol3D P r m c pr pv pm I ∧
    IsAdmissibleControl3D c n I ∧
    ∀ t ∈ I, IsHamiltonianMaximizer3D P (r t) (v t) (m t) (c t) (n t) (pr t) (pv t) (pm t)

@[simp, grind =]
lemma isPontryaginExtremal3DOn_iff {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} :
    IsPontryaginExtremal3DOn P r v m c n pr pv pm I ↔
      IsTwoBodyStateSol3D P r v m c n I ∧ IsTwoBodyCostateSol3D P r m c pr pv pm I ∧
        IsAdmissibleControl3D c n I ∧
        ∀ t ∈ I, IsHamiltonianMaximizer3D P (r t) (v t) (m t) (c t) (n t) (pr t) (pv t) (pm t) :=
  Iff.rfl

/-- Pontryagin extremal predicate in 2D on `I`. -/
def IsPontryaginExtremal2DOn (P : SpacecraftParams) (r v : ℝ → EuclideanSpace ℝ (Fin 2))
    (m c : ℝ → ℝ) (n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)) (pm : ℝ → ℝ) (I : Set ℝ) : Prop :=
  IsTwoBodyStateSol2D P r v m c n I ∧ IsTwoBodyCostateSol2D P r m c pr pv pm I ∧
    IsAdmissibleControl2D c n I ∧
    ∀ t ∈ I, IsHamiltonianMaximizer2D P (r t) (v t) (m t) (c t) (n t) (pr t) (pv t) (pm t)

@[simp, grind =]
lemma isPontryaginExtremal2DOn_iff {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} :
    IsPontryaginExtremal2DOn P r v m c n pr pv pm I ↔
      IsTwoBodyStateSol2D P r v m c n I ∧ IsTwoBodyCostateSol2D P r m c pr pv pm I ∧
        IsAdmissibleControl2D c n I ∧
        ∀ t ∈ I, IsHamiltonianMaximizer2D P (r t) (v t) (m t) (c t) (n t) (pr t) (pv t) (pm t) :=
  Iff.rfl

/-- Planar Pontryagin extremals lift to 3D Pontryagin extremals via `embed2Dto3D`. -/
theorem IsPontryaginExtremal2DOn.to3D {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (h : IsPontryaginExtremal2DOn P r v m c n pr pv pm I) :
    IsPontryaginExtremal3DOn P (fun t ↦ embed2Dto3D (r t)) (fun t ↦ embed2Dto3D (v t)) m c
      (fun t ↦ embed2Dto3D (n t)) (fun t ↦ embed2Dto3D (pr t))
      (fun t ↦ embed2Dto3D (pv t)) pm I := by
  obtain ⟨hst, hco, hadm, hmax⟩ := h
  exact ⟨hst.to3D, hco.to3D, hadm.to3D, fun t ht ↦ (hmax t ht).to3D (hst t ht).2.1⟩

/-- Optimal 3D fuel-minimizing two-body trajectory on `[t0, tf]`. -/
def IsOptimalTwoBodyTrajectory3D (P : SpacecraftParams) (t0 tf : ℝ)
    (r0 v0 : EuclideanSpace ℝ (Fin 3)) (m0 : ℝ) (rf vf : EuclideanSpace ℝ (Fin 3))
    (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (m c : ℝ → ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsFeasibleTwoBodyTrajectory3D P t0 tf r0 v0 m0 rf vf r v m c n ∧
    (∀ r' v' m' c' n', IsFeasibleTwoBodyTrajectory3D P t0 tf r0 v0 m0 rf vf r' v' m' c' n' →
      meyerCost m tf ≤ meyerCost m' tf) ∧
    ∃ pr pv pm, IsPontryaginExtremal3DOn P r v m c n pr pv pm (Set.Icc t0 tf)

@[simp, grind =]
lemma isOptimalTwoBodyTrajectory3D_iff {r0 v0 rf vf : EuclideanSpace ℝ (Fin 3)}
    {r v n : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsOptimalTwoBodyTrajectory3D P t0 tf r0 v0 m0 rf vf r v m c n ↔
      IsFeasibleTwoBodyTrajectory3D P t0 tf r0 v0 m0 rf vf r v m c n ∧
        (∀ r' v' m' c' n', IsFeasibleTwoBodyTrajectory3D P t0 tf r0 v0 m0 rf vf r' v' m' c' n' →
          meyerCost m tf ≤ meyerCost m' tf) ∧
        ∃ pr pv pm, IsPontryaginExtremal3DOn P r v m c n pr pv pm (Set.Icc t0 tf) := Iff.rfl

/-- Minimizing the Meyer cost `J = -m(t_f)` is equivalent to maximizing final mass `m(t_f)`. -/
theorem IsOptimalTwoBodyTrajectory3D.meyerCost_le_iff_mass_ge {m' : ℝ → ℝ} :
    meyerCost m tf ≤ meyerCost m' tf ↔ m' tf ≤ m tf := by
  simp only [meyerCost_apply, neg_le_neg_iff]

/-- Optimal planar fuel-minimizing two-body trajectory on `[t0, tf]`. -/
def IsOptimalTwoBodyTrajectory2D (P : SpacecraftParams) (t0 tf : ℝ)
    (r0 v0 : EuclideanSpace ℝ (Fin 2)) (m0 : ℝ) (rf vf : EuclideanSpace ℝ (Fin 2))
    (r v : ℝ → EuclideanSpace ℝ (Fin 2)) (m c : ℝ → ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsFeasibleTwoBodyTrajectory2D P t0 tf r0 v0 m0 rf vf r v m c n ∧
    (∀ r' v' m' c' n', IsFeasibleTwoBodyTrajectory2D P t0 tf r0 v0 m0 rf vf r' v' m' c' n' →
      meyerCost m tf ≤ meyerCost m' tf) ∧
    ∃ pr pv pm, IsPontryaginExtremal2DOn P r v m c n pr pv pm (Set.Icc t0 tf)

@[simp, grind =]
lemma isOptimalTwoBodyTrajectory2D_iff {r0 v0 rf vf : EuclideanSpace ℝ (Fin 2)}
    {r v n : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsOptimalTwoBodyTrajectory2D P t0 tf r0 v0 m0 rf vf r v m c n ↔
      IsFeasibleTwoBodyTrajectory2D P t0 tf r0 v0 m0 rf vf r v m c n ∧
        (∀ r' v' m' c' n', IsFeasibleTwoBodyTrajectory2D P t0 tf r0 v0 m0 rf vf r' v' m' c' n' →
          meyerCost m tf ≤ meyerCost m' tf) ∧
        ∃ pr pv pm, IsPontryaginExtremal2DOn P r v m c n pr pv pm (Set.Icc t0 tf) := Iff.rfl

/-- Singular extremal along a nondegenerate order-connected interval `I` in 3D. -/
def IsSingularExtremal3DOn (P : SpacecraftParams) (r v : ℝ → EuclideanSpace ℝ (Fin 3))
    (m c : ℝ → ℝ) (n pr pv : ℝ → EuclideanSpace ℝ (Fin 3)) (pm : ℝ → ℝ) (I : Set ℝ) : Prop :=
  I.OrdConnected ∧ I.Nontrivial ∧
    IsTwoBodyStateSol3D P r v m c n I ∧ IsTwoBodyCostateSol3D P r m c pr pv pm I ∧
    IsAdmissibleControl3D c n I ∧
    (∀ t ∈ I, IsHamiltonianMaximizer3D P (r t) (v t) (m t) (c t) (n t) (pr t) (pv t) (pm t)) ∧
    (∀ t ∈ I, switchingFun P (m t) (pv t) (pm t) = 0)

@[simp, grind =]
lemma isSingularExtremal3DOn_iff {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} :
    IsSingularExtremal3DOn P r v m c n pr pv pm I ↔
      I.OrdConnected ∧ I.Nontrivial ∧
        IsTwoBodyStateSol3D P r v m c n I ∧ IsTwoBodyCostateSol3D P r m c pr pv pm I ∧
        IsAdmissibleControl3D c n I ∧
        (∀ t ∈ I, IsHamiltonianMaximizer3D P (r t) (v t) (m t) (c t) (n t) (pr t) (pv t) (pm t)) ∧
        (∀ t ∈ I, switchingFun P (m t) (pv t) (pm t) = 0) := Iff.rfl

/-- Singular extremal along a nondegenerate order-connected interval `I` in planar 2D. -/
def IsSingularExtremal2DOn (P : SpacecraftParams) (r v : ℝ → EuclideanSpace ℝ (Fin 2))
    (m c : ℝ → ℝ) (n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)) (pm : ℝ → ℝ) (I : Set ℝ) : Prop :=
  I.OrdConnected ∧ I.Nontrivial ∧
    IsTwoBodyStateSol2D P r v m c n I ∧ IsTwoBodyCostateSol2D P r m c pr pv pm I ∧
    IsAdmissibleControl2D c n I ∧
    (∀ t ∈ I, IsHamiltonianMaximizer2D P (r t) (v t) (m t) (c t) (n t) (pr t) (pv t) (pm t)) ∧
    (∀ t ∈ I, switchingFun2D P (m t) (pv t) (pm t) = 0)

@[simp, grind =]
lemma isSingularExtremal2DOn_iff {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} :
    IsSingularExtremal2DOn P r v m c n pr pv pm I ↔
      I.OrdConnected ∧ I.Nontrivial ∧
        IsTwoBodyStateSol2D P r v m c n I ∧ IsTwoBodyCostateSol2D P r m c pr pv pm I ∧
        IsAdmissibleControl2D c n I ∧
        (∀ t ∈ I, IsHamiltonianMaximizer2D P (r t) (v t) (m t) (c t) (n t) (pr t) (pv t) (pm t)) ∧
        (∀ t ∈ I, switchingFun2D P (m t) (pv t) (pm t) = 0) := Iff.rfl

/-- Every planar singular extremal lifts via `embed2Dto3D` to a genuine 3D singular extremal on
the same interval `I`. -/
theorem IsSingularExtremal2DOn.to3D {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I) :
    IsSingularExtremal3DOn P (fun t ↦ embed2Dto3D (r t)) (fun t ↦ embed2Dto3D (v t)) m c
      (fun t ↦ embed2Dto3D (n t)) (fun t ↦ embed2Dto3D (pr t))
      (fun t ↦ embed2Dto3D (pv t)) pm I := by
  obtain ⟨hord, hnt, hst, hco, hadm, hmax, hsw⟩ := h
  refine ⟨hord, hnt, hst.to3D, hco.to3D, hadm.to3D,
    fun t ht ↦ (hmax t ht).to3D (hst t ht).2.1, fun t ht ↦ ?_⟩
  simpa only [switchingFun_embed2Dto3D] using hsw t ht

/-- Restricting a 3D Pontryagin extremal to a subarc `I_s ⊆ I` where `switchingFun = 0` yields a
3D singular extremal on `I_s`. -/
theorem IsPontryaginExtremal3DOn.singularExtremalOn {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 3)}
    {I I_s : Set ℝ} (hpmp : IsPontryaginExtremal3DOn P r v m c n pr pv pm I)
    (hsub : I_s ⊆ I) (hord : I_s.OrdConnected) (hnt : I_s.Nontrivial)
    (hsw : ∀ t ∈ I_s, switchingFun P (m t) (pv t) (pm t) = 0) :
    IsSingularExtremal3DOn P r v m c n pr pv pm I_s := by
  obtain ⟨hst, hco, hadm, hmax⟩ := hpmp
  exact ⟨hord, hnt, fun t ht ↦ hst t (hsub ht), fun t ht ↦ hco t (hsub ht),
    fun t ht ↦ hadm t (hsub ht), fun t ht ↦ hmax t (hsub ht), hsw⟩

/-- Every optimal 3D trajectory admits Pontryagin costates `(pr, pv, pm)` on `[t0, tf]` yielding a
3D singular extremal on any subarc `I_s ⊆ [t0, tf]` where `switchingFun = 0`. -/
theorem IsOptimalTwoBodyTrajectory3D.singularExtremalOn_of_switchingFun_eq_zero
    {r0 v0 rf vf : EuclideanSpace ℝ (Fin 3)} {r v n : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hopt : IsOptimalTwoBodyTrajectory3D P t0 tf r0 v0 m0 rf vf r v m c n)
    {I_s : Set ℝ} (hsub : I_s ⊆ Set.Icc t0 tf) (hord : I_s.OrdConnected) (hnt : I_s.Nontrivial) :
    ∃ pr pv pm, IsPontryaginExtremal3DOn P r v m c n pr pv pm (Set.Icc t0 tf) ∧
      ((∀ t ∈ I_s, switchingFun P (m t) (pv t) (pm t) = 0) →
        IsSingularExtremal3DOn P r v m c n pr pv pm I_s) := by
  obtain ⟨pr, pv, pm, hpmp⟩ := hopt.2.2
  exact ⟨pr, pv, pm, hpmp, fun hsw ↦ hpmp.singularExtremalOn hsub hord hnt hsw⟩

/-- Every optimal planar trajectory admits Pontryagin costates `(pr, pv, pm)` on `[t0, tf]`
yielding a planar singular extremal on any subarc `I_s ⊆ [t0, tf]` where `switchingFun2D = 0`. -/
theorem IsOptimalTwoBodyTrajectory2D.singularExtremalOn_of_switchingFun_eq_zero
    {r0 v0 rf vf : EuclideanSpace ℝ (Fin 2)} {r v n : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hopt : IsOptimalTwoBodyTrajectory2D P t0 tf r0 v0 m0 rf vf r v m c n)
    {I_s : Set ℝ} (hsub : I_s ⊆ Set.Icc t0 tf) (hord : I_s.OrdConnected) (hnt : I_s.Nontrivial) :
    ∃ pr pv pm, IsPontryaginExtremal2DOn P r v m c n pr pv pm (Set.Icc t0 tf) ∧
      ((∀ t ∈ I_s, switchingFun2D P (m t) (pv t) (pm t) = 0) →
        IsSingularExtremal2DOn P r v m c n pr pv pm I_s) := by
  obtain ⟨pr, pv, pm, hpmp⟩ := hopt.2.2
  obtain ⟨hst, hco, hadm, hmax⟩ := hpmp
  exact ⟨pr, pv, pm, ⟨hst, hco, hadm, hmax⟩, fun hsw ↦ ⟨hord, hnt, fun t ht ↦ hst t (hsub ht),
    fun t ht ↦ hco t (hsub ht), fun t ht ↦ hadm t (hsub ht), fun t ht ↦ hmax t (hsub ht), hsw⟩⟩

end Trajectories

/-! ### Interval geometry, Lemma 1 and Lemma 2 -/

/-- Any nontrivial order-connected subset of `ℝ` has nonempty interior. -/
theorem interior_nonempty_of_ordConnected_nontrivial {I : Set ℝ}
    (hord : I.OrdConnected) (hnt : I.Nontrivial) : (interior I).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := hnt
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨x, hx⟩ := Set.nonempty_Ioo.mpr hlt
    have hsub : Set.Ioo a b ⊆ I := Set.Ioo_subset_Icc_self.trans (hord.out ha hb)
    exact ⟨x, interior_mono hsub (by simpa [isOpen_Ioo.interior_eq] using hx)⟩
  · obtain ⟨x, hx⟩ := Set.nonempty_Ioo.mpr hgt
    have hsub : Set.Ioo b a ⊆ I := Set.Ioo_subset_Icc_self.trans (hord.out hb ha)
    exact ⟨x, interior_mono hsub (by simpa [isOpen_Ioo.interior_eq] using hx)⟩

/-- Every point of a nontrivial order-connected subset of `ℝ` lies in `closure (interior I)`. -/
theorem subset_closure_interior_of_ordConnected_nontrivial {I : Set ℝ}
    (hord : I.OrdConnected) (hnt : I.Nontrivial) : I ⊆ closure (interior I) := by
  intro t ht
  obtain ⟨y, hy, hne⟩ := hnt.exists_ne t
  rcases lt_or_gt_of_ne hne.symm with hty | hyt
  · have hsub : Set.Ioo t y ⊆ interior I :=
      isOpen_Ioo.subset_interior_iff.mpr (Set.Ioo_subset_Icc_self.trans (hord.out ht hy))
    exact closure_mono hsub (by rw [closure_Ioo hty.ne]; exact ⟨le_rfl, hty.le⟩)
  · have hsub : Set.Ioo y t ⊆ interior I :=
      isOpen_Ioo.subset_interior_iff.mpr (Set.Ioo_subset_Icc_self.trans (hord.out hy ht))
    exact closure_mono hsub (by rw [closure_Ioo hyt.ne]; exact ⟨hyt.le, le_rfl⟩)

/-- Every nontrivial order-connected subset of `ℝ` satisfies `UniqueDiffOn`. -/
theorem uniqueDiffOn_of_ordConnected_nontrivial {I : Set ℝ}
    (hord : I.OrdConnected) (hnt : I.Nontrivial) : UniqueDiffOn ℝ I :=
  uniqueDiffOn_convex hord.convex (interior_nonempty_of_ordConnected_nontrivial hord hnt)

private lemma singular_mass_pm_prod_hasDerivAt_zero {P : SpacecraftParams}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {m c : ℝ → ℝ}
    {n pr pv : ℝ → EuclideanSpace ℝ (Fin 3)} {pm : ℝ → ℝ} {I : Set ℝ}
    (h : IsSingularExtremal3DOn P r v m c n pr pv pm I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ (m s / (P.Isp * P.g0)) * pm s) 0 t := by
  obtain ⟨-, -, hst, hco, -, -, hsw⟩ := h
  obtain ⟨-, hm_pos, -, -, hdm⟩ := hst t ht
  obtain ⟨-, -, hdpm, -⟩ := hco t ht
  have hrel : pm t / (P.Isp * P.g0) = ‖pv t‖ / m t := by
    have h0 : P.Tmax * (‖pv t‖ / m t - pm t / (P.Isp * P.g0)) = 0 := by
      calc P.Tmax * (‖pv t‖ / m t - pm t / (P.Isp * P.g0))
          = ‖pv t‖ * (P.Tmax / m t) - pm t * (P.Tmax / (P.Isp * P.g0)) := by ring
        _ = 0 := hsw t ht
    rcases mul_eq_zero.mp h0 with hT | hsub
    · exact False.elim (P.Tmax_ne_zero hT)
    · linarith
  have hmul := (hdm.div_const (P.Isp * P.g0)).mul hdpm
  have hzero : (-(P.Tmax / (P.Isp * P.g0)) * c t / (P.Isp * P.g0)) * pm t +
      (m t / (P.Isp * P.g0)) * (c t * ‖pv t‖ * P.Tmax / m t ^ 2) = 0 := by
    have hm_ne : m t ≠ 0 := hm_pos.ne'
    have hIg_ne : P.Isp * P.g0 ≠ 0 := P.isp_mul_g0_ne_zero
    calc (-(P.Tmax / (P.Isp * P.g0)) * c t / (P.Isp * P.g0)) * pm t +
          (m t / (P.Isp * P.g0)) * (c t * ‖pv t‖ * P.Tmax / m t ^ 2)
        = -(P.Tmax * c t / (P.Isp * P.g0)) * (pm t / (P.Isp * P.g0)) +
            (P.Tmax * c t / (P.Isp * P.g0)) * (‖pv t‖ / m t) := by field_simp [hm_ne, hIg_ne]
      _ = 0 := by rw [hrel]; ring
  rwa [hzero] at hmul

private lemma singular_norm_pv_eq_mass_pm_prod {P : SpacecraftParams}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {m c : ℝ → ℝ}
    {n pr pv : ℝ → EuclideanSpace ℝ (Fin 3)} {pm : ℝ → ℝ} {I : Set ℝ}
    (h : IsSingularExtremal3DOn P r v m c n pr pv pm I) {t : ℝ} (ht : t ∈ I) :
    ‖pv t‖ = (m t / (P.Isp * P.g0)) * pm t := by
  have hm_pos : 0 < m t := (h.2.2.1 t ht).2.1
  have h0 : P.Tmax * (‖pv t‖ / m t - pm t / (P.Isp * P.g0)) = 0 := by
    calc P.Tmax * (‖pv t‖ / m t - pm t / (P.Isp * P.g0))
        = ‖pv t‖ * (P.Tmax / m t) - pm t * (P.Tmax / (P.Isp * P.g0)) := by ring
      _ = 0 := h.2.2.2.2.2.2 t ht
  have hrel : ‖pv t‖ / m t = pm t / (P.Isp * P.g0) := by
    rcases mul_eq_zero.mp h0 with hT | hsub
    · exact False.elim (P.Tmax_ne_zero hT)
    · linarith
  calc ‖pv t‖ = m t * (‖pv t‖ / m t) := by rw [mul_div_cancel₀ _ hm_pos.ne']
    _ = (m t / (P.Isp * P.g0)) * pm t := by rw [hrel]; ring

section SingularLemmas

variable {P : SpacecraftParams} {m c pm : ℝ → ℝ} {I : Set ℝ}

/-- Along any 3D singular extremal on `I`, `‖pv t‖` is constant across all `t ∈ I`. -/
theorem IsSingularExtremal3DOn.norm_pv_const {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSingularExtremal3DOn P r v m c n pr pv pm I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I)
    (ht₂ : t₂ ∈ I) : ‖pv t₁‖ = ‖pv t₂‖ := by
  let g : ℝ → ℝ := fun s ↦ (m s / (P.Isp * P.g0)) * pm s
  have hg_deriv : ∀ t ∈ I, HasDerivAt g 0 t := fun t ht ↦ singular_mass_pm_prod_hasDerivAt_zero h ht
  have hg_diff : DifferentiableOn ℝ g I := fun t ht ↦
    (hg_deriv t ht).differentiableAt.differentiableWithinAt
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial h.1 h.2.1
  have hg_zero : ∀ t ∈ I, fderivWithin ℝ g I t = 0 := fun t ht ↦ by
    rw [(hg_deriv t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hU t ht)]; ext; simp
  rw [singular_norm_pv_eq_mass_pm_prod h ht₁, singular_norm_pv_eq_mass_pm_prod h ht₂]
  exact h.1.convex.is_const_of_fderivWithin_eq_zero hg_diff hg_zero ht₁ ht₂

/-- **Nonvanishing of the velocity costate along 3D singular arcs**: `pv t ≠ 0` at every `t ∈ I`.
-/
theorem IsSingularExtremal3DOn.pv_ne_zero {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSingularExtremal3DOn P r v m c n pr pv pm I) {t : ℝ} (ht : t ∈ I) : pv t ≠ 0 := by
  intro hpv0
  have hpm0 : pm t = 0 := by
    have hsw_t : ‖pv t‖ * (P.Tmax / m t) - pm t * (P.Tmax / (P.Isp * P.g0)) = 0 :=
      h.2.2.2.2.2.2 t ht
    rw [hpv0, norm_zero, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hsw_t
    exact hsw_t.resolve_right (div_pos P.Tmax_pos P.isp_mul_g0_pos).ne'
  have hpv_all : ∀ s ∈ I, pv s = 0 := fun s hs ↦ by
    have hnorm := h.norm_pv_const hs ht; rw [hpv0, norm_zero] at hnorm; exact norm_eq_zero.mp hnorm
  have hderiv0 : HasDerivWithinAt pv 0 I t :=
    (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 3))).hasDerivWithinAt.congr
      hpv_all (hpv_all t ht)
  have hderiv1 : HasDerivWithinAt pv (-pr t) I t := (h.2.2.2.1 t ht).2.1.hasDerivWithinAt
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial h.1 h.2.1
  have hpr0 : pr t = 0 := neg_eq_zero.mp ((hU t ht).eq_deriv I hderiv1 hderiv0)
  exact (h.2.2.2.1 t ht).2.2.2 (Prod.ext hpr0 (Prod.ext hpv0 hpm0))

/-- **Optimal thrust alignment along 3D singular arcs**: `‖pv t‖⁻¹ • pv t` uniquely maximizes
`⟪pv t, ·⟫_ℝ` on the unit sphere, and when `0 < c t`, `n t = ‖pv t‖⁻¹ • pv t`. -/
theorem IsSingularExtremal3DOn.thrustDir_eq_normalize_pv
    {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSingularExtremal3DOn P r v m c n pr pv pm I) {t : ℝ} (ht : t ∈ I) :
    (∀ n' : EuclideanSpace ℝ (Fin 3), ‖n'‖ = 1 →
      (⟪pv t, n'⟫_ℝ = ‖pv t‖ ↔ n' = ‖pv t‖⁻¹ • pv t)) ∧
    (0 < c t → n t = ‖pv t‖⁻¹ • pv t) := by
  have hpv : pv t ≠ 0 := h.pv_ne_zero ht
  exact ⟨fun n' hn' ↦ norm_eq_one_inner_eq_norm_iff hpv hn', fun hc ↦
    (h.2.2.2.2.2.1 t ht).n_eq_normalize_pv_of_c_pos (h.2.2.1 t ht).2.1 hc hpv⟩

/-- **Nonvanishing of the velocity costate along planar singular arcs**: `pv t ≠ 0` on `I`. -/
theorem IsSingularExtremal2DOn.pv_ne_zero {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I) {t : ℝ} (ht : t ∈ I) : pv t ≠ 0 := by
  intro hpv0; apply h.to3D.pv_ne_zero ht; simp [hpv0]

/-- **Optimal thrust alignment along planar singular arcs**: `‖pv t‖⁻¹ • pv t` uniquely maximizes
`⟪pv t, ·⟫_ℝ` on the unit circle, and when `0 < c t`, `n t = ‖pv t‖⁻¹ • pv t`. -/
theorem IsSingularExtremal2DOn.thrustDir_eq_normalize_pv
    {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I) {t : ℝ} (ht : t ∈ I) :
    (∀ n' : EuclideanSpace ℝ (Fin 2), ‖n'‖ = 1 →
      (⟪pv t, n'⟫_ℝ = ‖pv t‖ ↔ n' = ‖pv t‖⁻¹ • pv t)) ∧
    (0 < c t → n t = ‖pv t‖⁻¹ • pv t) := by
  have hpv : pv t ≠ 0 := h.pv_ne_zero ht
  refine ⟨fun n' hn' ↦ norm_eq_one_inner_eq_norm_iff hpv hn', fun hc ↦ ?_⟩
  apply embed2Dto3D_injective
  simpa only [map_smul, norm_embed2Dto3D] using (h.to3D.thrustDir_eq_normalize_pv ht).2 hc

/-- **Perpendicularity of position and velocity costates along 3D singular arcs**:
`⟪pv t, pr t⟫_ℝ = 0` at every `t ∈ I`. -/
theorem IsSingularExtremal3DOn.inner_pv_pr_eq_zero {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSingularExtremal3DOn P r v m c n pr pv pm I) {t : ℝ} (ht : t ∈ I) :
    ⟪pv t, pr t⟫_ℝ = 0 := by
  let g : ℝ → ℝ := fun s ↦ (m s / (P.Isp * P.g0)) * pm s
  have hg_deriv := singular_mass_pm_prod_hasDerivAt_zero h ht
  have hg_sq_deriv : HasDerivAt (fun s ↦ g s * g s) 0 t := by
    convert hg_deriv.mul hg_deriv using 1
    simp only [mul_zero, zero_mul, add_zero]
  have hnorm_sq_eq : ∀ s ∈ I, ‖pv s‖ ^ 2 = g s * g s := fun s hs ↦ by
    rw [sq, singular_norm_pv_eq_mass_pm_prod h hs]
  have hd_const : HasDerivWithinAt (fun s ↦ ‖pv s‖ ^ 2) 0 I t :=
    hg_sq_deriv.hasDerivWithinAt.congr hnorm_sq_eq (hnorm_sq_eq t ht)
  have hd_pv : HasDerivWithinAt (fun s ↦ ‖pv s‖ ^ 2) (2 * ⟪pv t, -pr t⟫_ℝ) I t :=
    (h.2.2.2.1 t ht).2.1.norm_sq.hasDerivWithinAt
  have heq : 2 * ⟪pv t, -pr t⟫_ℝ = 0 :=
    (uniqueDiffOn_of_ordConnected_nontrivial h.1 h.2.1 t ht).eq_deriv I hd_pv hd_const
  rw [inner_neg_right] at heq; linarith

/-- Along any 3D singular extremal on `I`, `HasDerivAt (fun s ↦ ‖pv s‖) 0 t` on `I`. -/
theorem IsSingularExtremal3DOn.hasDerivAt_norm_pv {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSingularExtremal3DOn P r v m c n pr pv pm I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ‖pv s‖) 0 t := by
  have hnorm_sq_ne : ‖pv t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (h.pv_ne_zero ht))
  have hd_sq : HasDerivAt (fun s ↦ ‖pv s‖ ^ 2) 0 t := by
    have h1 := (h.2.2.2.1 t ht).2.1.norm_sq
    rwa [inner_neg_right, h.inner_pv_pr_eq_zero ht, neg_zero, mul_zero] at h1
  simpa only [Real.sqrt_sq (norm_nonneg _), zero_div] using hd_sq.sqrt hnorm_sq_ne

/-- **Perpendicularity of position and velocity costates along planar singular arcs**:
`⟪pv t, pr t⟫_ℝ = 0` at every `t ∈ I`. -/
theorem IsSingularExtremal2DOn.inner_pv_pr_eq_zero {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I) {t : ℝ} (ht : t ∈ I) :
    ⟪pv t, pr t⟫_ℝ = 0 := by
  simpa only [inner_embed2Dto3D] using h.to3D.inner_pv_pr_eq_zero ht

/-- Along any planar singular extremal on `I`, `HasDerivAt (fun s ↦ ‖pv s‖) 0 t` on `I`. -/
theorem IsSingularExtremal2DOn.hasDerivAt_norm_pv {r v n pr pv : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsSingularExtremal2DOn P r v m c n pr pv pm I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ‖pv s‖) 0 t := by
  simpa only [norm_embed2Dto3D] using h.to3D.hasDerivAt_norm_pv ht

end SingularLemmas

/-! ### Intended-domain non-vacuity witnesses on circular two-body motion -/

/-- Unit-radius circular orbital position curve `[cos t, sin t]ᵀ` in `ℝ²`. -/
noncomputable def circPos2D (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t]

/-- Unit-radius circular orbital velocity curve `[-sin t, cos t]ᵀ` in `ℝ²`. -/
noncomputable def circVel2D (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin t, Real.cos t]

private lemma norm_circPos2D (t : ℝ) : ‖circPos2D t‖ = 1 := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  change √(‖Real.cos t‖ ^ 2 + ‖Real.sin t‖ ^ 2) = 1; simp [Real.cos_sq_add_sin_sq]

private lemma norm_circVel2D (t : ℝ) : ‖circVel2D t‖ = 1 := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  change √(‖-Real.sin t‖ ^ 2 + ‖Real.cos t‖ ^ 2) = 1; simp [Real.sin_sq_add_cos_sq]

private lemma hasDerivAt_euclidean_iff {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t :=
  ⟨fun hf i ↦ (PiLp.hasFDerivAt_apply 2 (f t) i).comp_hasDerivAt t hf, fun h ↦ by
    convert (PiLp.hasFDerivAt_toLp 2 (WithLp.ofLp (f t))).comp_hasDerivAt t
      (hasDerivAt_pi.mpr h) <;> rfl⟩

private lemma hasDerivAt_circPos2D (t : ℝ) : HasDerivAt circPos2D (circVel2D t) t := by
  rw [hasDerivAt_euclidean_iff]; intro i; fin_cases i
  · simpa [circPos2D, circVel2D] using Real.hasDerivAt_cos t
  · simpa [circPos2D, circVel2D] using Real.hasDerivAt_sin t

private lemma hasDerivAt_circVel2D (t : ℝ) : HasDerivAt circVel2D (-circPos2D t) t := by
  rw [hasDerivAt_euclidean_iff]; intro i; fin_cases i
  · simpa [circVel2D, circPos2D] using (Real.hasDerivAt_sin t).fun_neg
  · simpa [circVel2D, circPos2D] using Real.hasDerivAt_cos t

private lemma circ_pontryagin2D :
    IsPontryaginExtremal2DOn SpacecraftParams.unit circPos2D circVel2D (fun _ ↦ 1) (fun _ ↦ 0)
      circVel2D circPos2D circVel2D (fun _ ↦ 1) (Set.Icc 0 1) := by
  have hinner : ∀ t, ⟪circPos2D t, circVel2D t⟫_ℝ = 0 := fun t ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, circPos2D, circVel2D, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  refine ⟨fun t _ ↦ ⟨?_, zero_lt_one, hasDerivAt_circPos2D t, ?_, ?_⟩,
    fun t _ ↦ ⟨?_, hasDerivAt_circVel2D t, ?_, ?_⟩,
    fun t _ ↦ ⟨⟨le_rfl, zero_le_one⟩, norm_circVel2D t⟩,
    fun t _ ↦ ⟨⟨le_rfl, zero_le_one⟩, norm_circVel2D t, fun c' hc0 _ n' hn' ↦ ?_⟩⟩
  · intro h0; have h1 : ‖circPos2D t‖ = 0 := by rw [h0, norm_zero]
    linarith [norm_circPos2D t]
  · simpa [norm_circPos2D t] using hasDerivAt_circVel2D t
  · simpa using hasDerivAt_const t (1 : ℝ)
  · simpa [norm_circPos2D t, hinner t] using hasDerivAt_circPos2D t
  · simpa using hasDerivAt_const t (1 : ℝ)
  · intro hzero
    exact one_ne_zero (congrArg
      (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ ↦ x.2.2) hzero)
  · rw [spacecraftHamiltonian2D_eq_add_control_term, spacecraftHamiltonian2D_eq_add_control_term]
    have hcs := forall_norm_eq_one_inner_le_norm (circVel2D t) n' hn'
    rw [norm_circVel2D t] at hcs
    have hcoeff : ⟪circVel2D t, n'⟫_ℝ * (SpacecraftParams.unit.Tmax / 1) -
        1 * (SpacecraftParams.unit.Tmax / (SpacecraftParams.unit.Isp * SpacecraftParams.unit.g0)) ≤
        0 := by
      simp only [SpacecraftParams.unit_Tmax, SpacecraftParams.unit_Isp, SpacecraftParams.unit_g0,
        div_one, mul_one, sub_nonpos]
      exact hcs
    linarith [mul_nonpos_of_nonpos_of_nonneg hcoeff hc0]

/-- Non-vacuity witness for planar singular extremals on unit-radius circular two-body motion. -/
theorem singularExtremal2D_circular_witness :
    IsSingularExtremal2DOn SpacecraftParams.unit circPos2D circVel2D (fun _ ↦ 1) (fun _ ↦ 0)
      circVel2D circPos2D circVel2D (fun _ ↦ 1) (Set.Icc 0 1) := by
  obtain ⟨hst, hco, hadm, hmax⟩ := circ_pontryagin2D
  refine ⟨Set.ordConnected_Icc, ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩,
    hst, hco, hadm, hmax, fun t _ ↦ ?_⟩
  simp [switchingFun2D_def, norm_circVel2D t]

/-- Non-vacuity witness for 3D singular extremals via `embed2Dto3D`. -/
theorem singularExtremal3D_circular_witness :
    IsSingularExtremal3DOn SpacecraftParams.unit (fun t ↦ embed2Dto3D (circPos2D t))
      (fun t ↦ embed2Dto3D (circVel2D t)) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun t ↦ embed2Dto3D (circVel2D t)) (fun t ↦ embed2Dto3D (circPos2D t))
      (fun t ↦ embed2Dto3D (circVel2D t)) (fun _ ↦ 1) (Set.Icc 0 1) :=
  singularExtremal2D_circular_witness.to3D

/-- Non-vacuity witness certifying boundary conditions, global Meyer optimality, and Pontryagin
extremality in planar 2D. -/
theorem optimalTwoBodyTrajectory2D_circular_witness :
    IsOptimalTwoBodyTrajectory2D SpacecraftParams.unit 0 1 (circPos2D 0) (circVel2D 0) 1
      (circPos2D 1) (circVel2D 1) circPos2D circVel2D (fun _ ↦ 1) (fun _ ↦ 0) circVel2D := by
  obtain ⟨hst, _, hadm, _⟩ := circ_pontryagin2D
  refine ⟨⟨zero_lt_one, hst, hadm, rfl, rfl, rfl, rfl, rfl⟩, fun r' v' m' c' n' hfeas' ↦ ?_,
    ⟨circPos2D, circVel2D, fun _ ↦ 1, circ_pontryagin2D⟩⟩
  simpa only [meyerCost_apply, neg_le_neg_iff] using hfeas'.to3D.mass_le_initial

/-- Non-vacuity witness certifying boundary conditions, global Meyer optimality, and Pontryagin
extremality in 3D. -/
theorem optimalTwoBodyTrajectory3D_circular_witness :
    IsOptimalTwoBodyTrajectory3D SpacecraftParams.unit 0 1
      (embed2Dto3D (circPos2D 0)) (embed2Dto3D (circVel2D 0)) 1
      (embed2Dto3D (circPos2D 1)) (embed2Dto3D (circVel2D 1))
      (fun t ↦ embed2Dto3D (circPos2D t)) (fun t ↦ embed2Dto3D (circVel2D t))
      (fun _ ↦ 1) (fun _ ↦ 0) (fun t ↦ embed2Dto3D (circVel2D t)) := by
  obtain ⟨hst, hco, hadm, hmax⟩ := circ_pontryagin2D.to3D
  refine ⟨⟨zero_lt_one, hst, hadm, rfl, rfl, rfl, rfl, rfl⟩, fun r' v' m' c' n' hfeas' ↦ ?_,
    ⟨fun t ↦ embed2Dto3D (circPos2D t), fun t ↦ embed2Dto3D (circVel2D t), fun _ ↦ 1,
      ⟨hst, hco, hadm, hmax⟩⟩⟩
  simpa only [meyerCost_apply, neg_le_neg_iff] using hfeas'.mass_le_initial

end Papers.arxiv_2311_04123
