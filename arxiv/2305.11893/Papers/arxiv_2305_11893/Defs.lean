module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Goloveshkin, A. G. Kudryavtsev, N. N.
   Myagkov, "Solutions of the (3 + 1) dimensional Charney-Obukhov equation for the ocean, Part
   I: case of ``separation'' of variables", arXiv:2305.11893 (v1),
   https://arxiv.org/abs/2305.11893v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarElasticScattering.AnalyticRegularity.Helmholtz
public import PaperLib.Analysis.PrimitiveEquations.SlabGeometry
public import TauCeti.Analysis.Calculus.CoordinateDeriv

/-!
# Core Operators, Predicates, and Ansätze for the Charney–Obukhov Equation

Core differential operators (`\eqref{eq1}`–`\eqref{eq2}`), classical solution predicates, planar
Helmholtz predicates, traveling-wave and ocean-slab domains, and separated/zonal streamfunction
ansätze (`\eqref{eq32}`) from V. A. Goloveshkin, A. G. Kudryavtsev, and N. N. Myagkov, *Solutions of
the (3 + 1) dimensional Charney-Obukhov equation for the ocean, Part I: case of ``separation'' of
variables* (`arXiv:2305.11893v1`).

## Main declarations

- `Papers.arxiv_2305_11893.charneyObukhovOp`,
  `Papers.arxiv_2305_11893.charneyObukhovBCOp`: the (3 + 1)-dimensional nonlinear
  Charney–Obukhov differential operator and flat-bottom / rigid-lid boundary operator.
- `Papers.arxiv_2305_11893.IsCharneyObukhovSolOn`,
  `Papers.arxiv_2305_11893.SatisfiesCharneyObukhovBCOn`: classical $C^3$ solution and $C^2$
  boundary-condition predicates.
- `Papers.arxiv_2305_11893.IsPlanarHelmholtzOn`, `Papers.arxiv_2305_11893.IsPlanarHelmholtz`:
  classical $C^2$ planar Helmholtz predicates on open sets and on `ℝ²`.
- `Papers.arxiv_2305_11893.travelingWaveDomain`, `Papers.arxiv_2305_11893.oceanSlabDomain`,
  `Papers.arxiv_2305_11893.separatedStreamFun`, `Papers.arxiv_2305_11893.zonalStreamFun`:
  traveling-wave preimage domain, physical slab `0 ≤ z ≤ H`, separated streamfunction ansatz, and
  pure zonal background flow.

## Source correspondence

From `main.tex` (`arXiv:2305.11893v1`):
- `\label{eq1}` (lines 57–78): `Papers.arxiv_2305_11893.charneyObukhovOp`,
  `Papers.arxiv_2305_11893.IsCharneyObukhovSolOn`.
- `\label{eq2}` (lines 82–93): `Papers.arxiv_2305_11893.charneyObukhovBCOp`,
  `Papers.arxiv_2305_11893.SatisfiesCharneyObukhovBCOn`,
  `Papers.arxiv_2305_11893.oceanSlabDomain`.
- `\label{eq32}` and introduction (lines 52–53, 376–380):
  `Papers.arxiv_2305_11893.IsPlanarHelmholtzOn`, `Papers.arxiv_2305_11893.IsPlanarHelmholtz`,
  `Papers.arxiv_2305_11893.travelingWaveDomain`,
  `Papers.arxiv_2305_11893.separatedStreamFun`, `Papers.arxiv_2305_11893.zonalStreamFun`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11893

open TauCeti.PDE

/-- The (3 + 1)-dimensional nonlinear Charney–Obukhov potential-vorticity differential operator
(`\eqref{eq1}`). -/
@[expose] def charneyObukhovOp (β : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  TauCeti.coordinateDeriv [0, 0] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w +
    TauCeti.coordinateDeriv [1, 1] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w +
    TauCeti.coordinateDeriv [2, 2] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w +
    TauCeti.coordinateDeriv [0] (fun q ↦ p (t, q)) w *
      (TauCeti.coordinateDeriv [1, 0, 0] (fun q ↦ p (t, q)) w +
       TauCeti.coordinateDeriv [1, 1, 1] (fun q ↦ p (t, q)) w +
       TauCeti.coordinateDeriv [2, 2, 1] (fun q ↦ p (t, q)) w) -
    TauCeti.coordinateDeriv [1] (fun q ↦ p (t, q)) w *
      (TauCeti.coordinateDeriv [0, 0, 0] (fun q ↦ p (t, q)) w +
       TauCeti.coordinateDeriv [1, 1, 0] (fun q ↦ p (t, q)) w +
       TauCeti.coordinateDeriv [2, 2, 0] (fun q ↦ p (t, q)) w) +
    β * TauCeti.coordinateDeriv [0] (fun q ↦ p (t, q)) w

/-- Definitional unfolding of `charneyObukhovOp`. -/
theorem charneyObukhovOp_def (β : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) :
    charneyObukhovOp β p t = fun w ↦
      TauCeti.coordinateDeriv [0, 0] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w +
        TauCeti.coordinateDeriv [1, 1] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w +
        TauCeti.coordinateDeriv [2, 2] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w +
        TauCeti.coordinateDeriv [0] (fun q ↦ p (t, q)) w *
          (TauCeti.coordinateDeriv [1, 0, 0] (fun q ↦ p (t, q)) w +
           TauCeti.coordinateDeriv [1, 1, 1] (fun q ↦ p (t, q)) w +
           TauCeti.coordinateDeriv [2, 2, 1] (fun q ↦ p (t, q)) w) -
        TauCeti.coordinateDeriv [1] (fun q ↦ p (t, q)) w *
          (TauCeti.coordinateDeriv [0, 0, 0] (fun q ↦ p (t, q)) w +
           TauCeti.coordinateDeriv [1, 1, 0] (fun q ↦ p (t, q)) w +
           TauCeti.coordinateDeriv [2, 2, 0] (fun q ↦ p (t, q)) w) +
        β * TauCeti.coordinateDeriv [0] (fun q ↦ p (t, q)) w := rfl

/-- Evaluation formula for `charneyObukhovOp`. -/
@[simp, grind =]
theorem charneyObukhovOp_apply (β : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    charneyObukhovOp β p t w =
      TauCeti.coordinateDeriv [0, 0] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w +
        TauCeti.coordinateDeriv [1, 1] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w +
        TauCeti.coordinateDeriv [2, 2] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w +
        TauCeti.coordinateDeriv [0] (fun q ↦ p (t, q)) w *
          (TauCeti.coordinateDeriv [1, 0, 0] (fun q ↦ p (t, q)) w +
           TauCeti.coordinateDeriv [1, 1, 1] (fun q ↦ p (t, q)) w +
           TauCeti.coordinateDeriv [2, 2, 1] (fun q ↦ p (t, q)) w) -
        TauCeti.coordinateDeriv [1] (fun q ↦ p (t, q)) w *
          (TauCeti.coordinateDeriv [0, 0, 0] (fun q ↦ p (t, q)) w +
           TauCeti.coordinateDeriv [1, 1, 0] (fun q ↦ p (t, q)) w +
           TauCeti.coordinateDeriv [2, 2, 0] (fun q ↦ p (t, q)) w) +
        β * TauCeti.coordinateDeriv [0] (fun q ↦ p (t, q)) w := rfl

/-- The nonlinear flat-bottom / rigid-lid boundary-condition operator (`\eqref{eq2}`). -/
@[expose] def charneyObukhovBCOp (p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  TauCeti.coordinateDeriv [2] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w -
    TauCeti.coordinateDeriv [1] (fun q ↦ p (t, q)) w *
      TauCeti.coordinateDeriv [2, 0] (fun q ↦ p (t, q)) w +
    TauCeti.coordinateDeriv [0] (fun q ↦ p (t, q)) w *
      TauCeti.coordinateDeriv [2, 1] (fun q ↦ p (t, q)) w

/-- Definitional unfolding of `charneyObukhovBCOp`. -/
theorem charneyObukhovBCOp_def (p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) :
    charneyObukhovBCOp p t = fun w ↦
      TauCeti.coordinateDeriv [2] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w -
        TauCeti.coordinateDeriv [1] (fun q ↦ p (t, q)) w *
          TauCeti.coordinateDeriv [2, 0] (fun q ↦ p (t, q)) w +
        TauCeti.coordinateDeriv [0] (fun q ↦ p (t, q)) w *
          TauCeti.coordinateDeriv [2, 1] (fun q ↦ p (t, q)) w := rfl

/-- Evaluation formula for `charneyObukhovBCOp`. -/
@[simp, grind =]
theorem charneyObukhovBCOp_apply (p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    charneyObukhovBCOp p t w =
      TauCeti.coordinateDeriv [2] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w -
        TauCeti.coordinateDeriv [1] (fun q ↦ p (t, q)) w *
          TauCeti.coordinateDeriv [2, 0] (fun q ↦ p (t, q)) w +
        TauCeti.coordinateDeriv [0] (fun q ↦ p (t, q)) w *
          TauCeti.coordinateDeriv [2, 1] (fun q ↦ p (t, q)) w := rfl

/-- Classical $C^3$ solution predicate for the (3 + 1)-dimensional Charney–Obukhov equation on
`U ⊆ ℝ × ℝ³`. -/
@[expose] def IsCharneyObukhovSolOn (β : ℝ) (U : Set (ℝ × EuclideanSpace ℝ (Fin 3)))
    (p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ q ∈ U, ContDiffAt ℝ 3 p q) ∧ ∀ q ∈ U, charneyObukhovOp β p q.1 q.2 = 0

/-- Characterization of `IsCharneyObukhovSolOn`. -/
@[simp, grind =]
theorem isCharneyObukhovSolOn_iff {β : ℝ} {U : Set (ℝ × EuclideanSpace ℝ (Fin 3))}
    {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} :
    IsCharneyObukhovSolOn β U p ↔
      (∀ q ∈ U, ContDiffAt ℝ 3 p q) ∧ ∀ q ∈ U, charneyObukhovOp β p q.1 q.2 = 0 := Iff.rfl

/-- Pointwise $C^3$ regularity projection from `IsCharneyObukhovSolOn`. -/
theorem IsCharneyObukhovSolOn.contDiffAt {β : ℝ} {U : Set (ℝ × EuclideanSpace ℝ (Fin 3))}
    {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} (hp : IsCharneyObukhovSolOn β U p)
    {q : ℝ × EuclideanSpace ℝ (Fin 3)} (hq : q ∈ U) : ContDiffAt ℝ 3 p q := hp.1 q hq

/-- Setwise $C^3$ regularity projection from `IsCharneyObukhovSolOn`. -/
theorem IsCharneyObukhovSolOn.contDiffOn {β : ℝ} {U : Set (ℝ × EuclideanSpace ℝ (Fin 3))}
    {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} (hp : IsCharneyObukhovSolOn β U p) :
    ContDiffOn ℝ 3 p U := fun q hq ↦ (hp.1 q hq).contDiffWithinAt

/-- Pointwise vanishing of `charneyObukhovOp` from `IsCharneyObukhovSolOn`. -/
theorem IsCharneyObukhovSolOn.charneyObukhovOp_eq_zero {β : ℝ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin 3))} {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : IsCharneyObukhovSolOn β U p) {q : ℝ × EuclideanSpace ℝ (Fin 3)} (hq : q ∈ U) :
    charneyObukhovOp β p q.1 q.2 = 0 := hp.2 q hq

/-- Monotonicity of `IsCharneyObukhovSolOn` under subset restriction. -/
theorem IsCharneyObukhovSolOn.mono {β : ℝ} {U V : Set (ℝ × EuclideanSpace ℝ (Fin 3))}
    {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} (hp : IsCharneyObukhovSolOn β U p) (hVU : V ⊆ U) :
    IsCharneyObukhovSolOn β V p :=
  ⟨fun q hq ↦ hp.1 q (hVU hq), fun q hq ↦ hp.2 q (hVU hq)⟩

/-- On an open set `U`, `IsCharneyObukhovSolOn` is equivalent to `ContDiffOn ℝ 3 p U` together
with pointwise vanishing of `charneyObukhovOp`. -/
theorem isCharneyObukhovSolOn_iff_of_isOpen {β : ℝ} {U : Set (ℝ × EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} :
    IsCharneyObukhovSolOn β U p ↔
      ContDiffOn ℝ 3 p U ∧ ∀ q ∈ U, charneyObukhovOp β p q.1 q.2 = 0 := by
  rw [isCharneyObukhovSolOn_iff, and_congr_left_iff]
  intro _
  exact ⟨fun h q hq ↦ (h q hq).contDiffWithinAt, fun h q hq ↦ h.contDiffAt (hU.mem_nhds hq)⟩

/-- Classical $C^2$ flat-bottom (`z = 0`) and rigid-lid (`z = H`) boundary condition predicate. -/
@[expose] def SatisfiesCharneyObukhovBCOn (H : ℝ) (I : Set ℝ)
    (Ωₕ : Set (EuclideanSpace ℝ (Fin 2))) (p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ t ∈ I, ∀ xh ∈ Ωₕ,
    ContDiffAt ℝ 2 p (t, slabJoin xh 0) ∧ ContDiffAt ℝ 2 p (t, slabJoin xh H) ∧
      charneyObukhovBCOp p t (slabJoin xh 0) = 0 ∧ charneyObukhovBCOp p t (slabJoin xh H) = 0

/-- Characterization of `SatisfiesCharneyObukhovBCOn`. -/
@[simp, grind =]
theorem satisfiesCharneyObukhovBCOn_iff {H : ℝ} {I : Set ℝ}
    {Ωₕ : Set (EuclideanSpace ℝ (Fin 2))} {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} :
    SatisfiesCharneyObukhovBCOn H I Ωₕ p ↔
      ∀ t ∈ I, ∀ xh ∈ Ωₕ,
        ContDiffAt ℝ 2 p (t, slabJoin xh 0) ∧ ContDiffAt ℝ 2 p (t, slabJoin xh H) ∧
          charneyObukhovBCOp p t (slabJoin xh 0) = 0 ∧
          charneyObukhovBCOp p t (slabJoin xh H) = 0 := Iff.rfl

/-- Monotonicity of `SatisfiesCharneyObukhovBCOn` under domain restriction. -/
theorem SatisfiesCharneyObukhovBCOn.mono {H : ℝ} {I I' : Set ℝ}
    {Ωₕ Ωₕ' : Set (EuclideanSpace ℝ (Fin 2))} {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : SatisfiesCharneyObukhovBCOn H I Ωₕ p) (hI : I' ⊆ I) (hΩ : Ωₕ' ⊆ Ωₕ) :
    SatisfiesCharneyObukhovBCOn H I' Ωₕ' p :=
  fun t ht xh hxh ↦ hp t (hI ht) xh (hΩ hxh)

/-- Classical $C^2$ planar Helmholtz equation `∂₀² F + ∂₁² F + c F = 0` on open `Ω ⊆ ℝ²`. -/
@[expose] def IsPlanarHelmholtzOn (c : ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiffOn ℝ 2 F Ω ∧
    ∀ w ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      TauCeti.coordinateDeriv [0, 0] F w + TauCeti.coordinateDeriv [1, 1] F w + c * F w = 0

/-- Characterization of `IsPlanarHelmholtzOn`. -/
@[simp, grind =]
theorem isPlanarHelmholtzOn_iff {c : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsPlanarHelmholtzOn c Ω F ↔
      ContDiffOn ℝ 2 F Ω ∧
        ∀ w ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          TauCeti.coordinateDeriv [0, 0] F w + TauCeti.coordinateDeriv [1, 1] F w +
            c * F w = 0 := Iff.rfl

/-- Global planar Helmholtz equation `∂₀² F + ∂₁² F + c F = 0` on all of `ℝ²`. -/
@[expose] def IsPlanarHelmholtz (c : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  IsPlanarHelmholtzOn c ⊤ F

/-- Characterization of `IsPlanarHelmholtz`. -/
@[simp, grind =]
theorem isPlanarHelmholtz_iff {c : ℝ} {F : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsPlanarHelmholtz c F ↔ IsPlanarHelmholtzOn c ⊤ F := Iff.rfl

/-- Restriction of a planar Helmholtz solution to a smaller open set. -/
theorem IsPlanarHelmholtzOn.mono {c : ℝ}
    {Ω Ω' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtzOn c Ω F) (hΩ : Ω' ≤ Ω) :
    IsPlanarHelmholtzOn c Ω' F :=
  ⟨hF.1.mono hΩ, fun w hw ↦ hF.2 w (hΩ hw)⟩

/-- Restriction of a global planar Helmholtz solution to any open set `Ω ⊆ ℝ²`. -/
theorem IsPlanarHelmholtz.isPlanarHelmholtzOn {c : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarHelmholtz c F)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarHelmholtzOn c Ω F :=
  hF.mono le_top

/-- Spacetime preimage domain `{(t, (x, y, z)) | (x - V t, y) ∈ Ω}`. -/
@[expose] def travelingWaveDomain (V : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  {q | WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1] ∈ Ω}

/-- Membership characterization for `travelingWaveDomain`. -/
@[simp, grind =]
theorem mem_travelingWaveDomain {V : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {q : ℝ × EuclideanSpace ℝ (Fin 3)} :
    q ∈ travelingWaveDomain V Ω ↔ WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1] ∈ Ω := Iff.rfl

/-- The traveling-wave domain of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem travelingWaveDomain_univ (V : ℝ) :
    travelingWaveDomain V Set.univ = Set.univ := by
  ext; simp

/-- Physical spacetime ocean slab `{(t, (x, y, z)) | (x - V t, y) ∈ Ω ∧ 0 ≤ z ≤ H}`. -/
@[expose] def oceanSlabDomain (V H : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  travelingWaveDomain V Ω ∩ {q | 0 ≤ q.2 2 ∧ q.2 2 ≤ H}

/-- Membership characterization for `oceanSlabDomain`. -/
@[simp, grind =]
theorem mem_oceanSlabDomain {V H : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {q : ℝ × EuclideanSpace ℝ (Fin 3)} :
    q ∈ oceanSlabDomain V H Ω ↔
      WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1] ∈ Ω ∧ 0 ≤ q.2 2 ∧ q.2 2 ≤ H := Iff.rfl

/-- Inclusion of `oceanSlabDomain V H Ω` into `travelingWaveDomain V Ω`. -/
theorem oceanSlabDomain_subset_travelingWaveDomain (V H : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    oceanSlabDomain V H Ω ⊆ travelingWaveDomain V Ω :=
  Set.inter_subset_left

/-- Separated-variables streamfunction `p(t, x, y, z) = f(z) F(x - V t, y) + U(z) y`
(`\eqref{eq32}`). -/
@[expose] def separatedStreamFun (f U : ℝ → ℝ) (V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  f (q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) + U (q.2 2) * q.2 1

/-- Definitional unfolding of `separatedStreamFun`. -/
theorem separatedStreamFun_def (f U : ℝ → ℝ) (V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    separatedStreamFun f U V F = fun q ↦
      f (q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) + U (q.2 2) * q.2 1 := rfl

/-- Evaluation formula for `separatedStreamFun`. -/
@[simp, grind =]
theorem separatedStreamFun_apply (f U : ℝ → ℝ) (V : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    separatedStreamFun f U V F q =
      f (q.2 2) * F (WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1]) + U (q.2 2) * q.2 1 := rfl

/-- Pure zonal background streamfunction `p(t, x, y, z) = U(z) y`. -/
@[expose] def zonalStreamFun (U : ℝ → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  U (q.2 2) * q.2 1

/-- Definitional unfolding of `zonalStreamFun`. -/
theorem zonalStreamFun_def (U : ℝ → ℝ) :
    zonalStreamFun U = fun q ↦ U (q.2 2) * q.2 1 := rfl

/-- Evaluation formula for `zonalStreamFun`. -/
@[simp, grind =]
theorem zonalStreamFun_apply (U : ℝ → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    zonalStreamFun U q = U (q.2 2) * q.2 1 := rfl

end Papers.arxiv_2305_11893
