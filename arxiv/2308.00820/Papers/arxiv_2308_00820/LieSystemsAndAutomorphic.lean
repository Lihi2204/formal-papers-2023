module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Blanco, F. Jiménez Alburquerque, J. de
   Lucas, C. Sardón, "Geometry preserving numerical methods for physical systems with
   finite-dimensional Lie algebras", arXiv:2308.00820, https://arxiv.org/abs/2308.00820, DOI:
   https://doi.org/10.1007/s00332-023-10000-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.SecondKindCoordinates
public import PaperLib.Geometry.Lie.AutomorphicFlow
public import PaperLib.Geometry.Lie.LieSystem
public import Mathlib.Algebra.Lie.Classical

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Lie Systems, Vessiot--Guldberg Algebras, and Automorphic Reduction

This module formalizes Section 2 (`\S\ref{GeomFun}`, lines 267--572) of
L. Blanco, F. Jiménez Alburquerque, J. de Lucas, and C. Sardón,
*Geometry preserving numerical methods for physical systems with finite-dimensional Lie algebras*
(`arXiv:2308.00820v2`):

* **Section 2.1 (`fundaLie`)**: Exponential scaling `\exp(sa) = \gamma_a(s)`, right-invariant
  vector fields `X^R(A) = M A` on matrix Lie groups `GL(n, ℝ)`, and second-kind coordinate
  decomposition of Lie group actions into ordered compositions of one-parameter generator flows.
* **Section 2.2 (`capLie`)**: Minimal and Vessiot--Guldberg (VG) Lie algebra characterizations of
  Lie systems and first integrals; the 1D Riccati equation (`\eqref{Ric}`), its `sl(2, ℝ)` VG
  Lie algebra, and its three-solution cross-ratio superposition rule (`\eqref{SupRiccati}`); the
  Abel equation `dx/dt = x^2 + a(t) x^3` infinite-dimensional Lie algebra counterexample; and the
  Bernoulli equation (`[Y_1, Y_2] = Y_2`, minimal Lie algebra `⟨Y_1, Y_2⟩ ≤ sl(2, ℝ)`) together
  with the 3-copy diagonal Bernoulli system and its two-solution superposition rule.
* **Section 2.2.1**: Automorphic Lie systems (`Definition \label{rhshat}`), right-translation
  invariance and coset uniqueness (`Proposition \label{Prop:RA}`), action reduction
  (`Proposition \label{prop.accion}`), matrix automorphic ODEs `dY/dt = A(t) Y`
  (`\eqref{sistemaGM}`), and the 7-step reduction theorem (`Definition \label{Metodo7Pasos}`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Bundle Function Manifold NormedSpace Set TauCeti LieGroup LieSystem
open scoped ContDiff LieAlgebra LieGroup Manifold Topology

namespace Papers.arxiv_2308_00820

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Geometric Fundamentals on Lie Groups and Matrix Lie Groups (§2.1) -/

section GeometricFundamentals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **Exponential scaling identity (`\exp(sa) = \gamma_a(s)`):** scaling the Lie algebra
generator `a` by `s` scales the right-invariant vector field by `s`, rescales time along its
integral curve `t ↦ \gamma_a(st)`, and yields `\exp(sa) = \gamma_a(s)`. -/
theorem exp_smul_eq_rightInvariantCurve (a : GroupLieAlgebra I G) (s : ℝ) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    (∀ g : G, mulRightInvariantVectorField (I := I) (s • a) g =
      s • mulRightInvariantVectorField (I := I) a g) ∧
    (∀ t : ℝ, mulRightInvariantIntegralCurve (I := I) (s • a) 1 t =
      mulRightInvariantIntegralCurve (I := I) a 1 (s * t)) ∧
    mulInvariantExp (I := I) (s • a) = mulRightInvariantIntegralCurve (I := I) a 1 s := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  refine ⟨fun g ↦ ?_, fun t ↦ mulRightInvariantIntegralCurve_smul a 1 s t,
    mulInvariantExp_smul_eq_mulRightInvariantIntegralCurve a s⟩
  rw [mulRightInvariantVectorField_apply, mulRightInvariantVectorField_apply, map_smul]; rfl

/-- **Second-kind action composition:** on a left `G`-set `N`, the action of
`secondKindExp v λ = ∏_{α=1}^r \exp(λ_α v_α)` decomposes as the ordered composition of the
individual one-parameter generator flows `x ↦ \exp(λ_α v_α) • x`. -/
theorem secondKindExp_smul_action_eq_foldr [FiniteDimensional ℝ E]
    {N : Type*} [MulAction G N] {r : ℕ}
    (v : Fin r → GroupLieAlgebra I G) (lam : Fin r → ℝ) (x : N) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let T := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint
    secondKindExp (I := I) (G := G) (fun α ↦ T.symm (v α)) lam • x =
      (List.ofFn fun α : Fin r ↦ fun y : N ↦
        mulInvariantExp (I := I) (G := G) (lam α • v α) • y).foldr (fun f acc ↦ f acc) x := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let T := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  dsimp only
  rw [secondKindExp_apply]
  have hexp : ∀ (w : GroupLieAlgebra I G) (s : ℝ),
      lieExp (I := I) (G := G) (s • T.symm w) =
        mulInvariantExp (I := I) (G := G) (s • w) := fun w s ↦ by
    rw [lieExp_eq_mulInvariantExp, map_smul, LinearEquiv.apply_symm_apply]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_smul, List.ofFn_succ, List.foldr_cons,
      hexp (v 0) (lam 0)]
    exact congrArg (fun z ↦ mulInvariantExp (I := I) (G := G) (lam 0 • v 0) • z)
      (ih (v ∘ Fin.succ) (lam ∘ Fin.succ))

/-- Each generator curve `t ↦ \exp(t v_α) • x` in second-kind action composition is an integral
curve of the fundamental vector field `(v_α)_N` starting at `x`. -/
theorem isMIntegralCurve_mulInvariantExp_smul_action
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [MulAction G N] [ContMDiffSMul I I' ∞ G N]
    (v : GroupLieAlgebra I G) (x : N) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    (mulInvariantExp (I := I) (G := G) ((0 : ℝ) • v) • x = x) ∧
    IsTimeDependentIntegralCurve
      (fun _ ↦ fundamentalVectorField (I := I) (G := G) I' v)
      (fun t : ℝ ↦ mulInvariantExp (I := I) (G := G) (t • v) • x) Set.univ := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : ContMDiffSMul I I' 1 G N := ContMDiffSMul.of_le (M := N) ENat.LEInfty.out
  refine ⟨by rw [zero_smul, mulInvariantExp_zero, one_smul], fun t _ ↦ ?_⟩
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I
      (fun s : ℝ ↦ mulInvariantExp (I := I) (G := G) (s • v)) t :=
    (contMDiff_mulInvariantExp_smul (I := I) (G := G) v).mdifferentiableAt (by simp)
  have hac := hasMFDerivAt_action_curve (I := I) (I' := I') hdiff x
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have hlog := rightLogDeriv_mulInvariantExp (I := I) (G := G) v hid
  rw [one_smul] at hlog; rwa [hlog] at hac

end GeometricFundamentals

section MatrixRightInvariant

open Matrix
open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **Matrix right-invariant vector fields (`X^R(A) = M A`):** on `GL(n, ℝ)`, the right-invariant
vector field generated by `M ∈ gl(n, ℝ)` evaluates at `A ∈ GL(n, ℝ)` to `M * A`. -/
theorem generalLinearRightInvariantVectorField_apply
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (A : GL n ℝ) :
    let v : GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) := M
    mulRightInvariantVectorField (I := 𝓘(ℝ, Matrix n n ℝ)) (G := GL n ℝ) v A =
      M * (A : Matrix n n ℝ) := by
  intro v
  obtain ⟨g, ⟨hg0, hgc⟩, _⟩ := existsUnique_automorphicField_units
    (r := 1) (b := fun _ _ ↦ 1) (fun _ ↦ continuous_const) (fun _ ↦ M) A
  have hd_mat : HasDerivAt (fun u : ℝ ↦ (g u : Matrix n n ℝ)) (M * (A : Matrix n n ℝ)) 0 := by
    have h1 := (isTimeDependentIntegralCurve_automorphicField_units_iff
      (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ M)).mp hgc 0 (mem_univ 0)
    simpa [hg0] using h1
  have hmf_g : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix n n ℝ) g 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulRightInvariantVectorField (I := 𝓘(ℝ, Matrix n n ℝ)) (G := GL n ℝ) v A)) := by
    have h0 := hgc 0 (mem_univ 0)
    dsimp only at h0
    have hval : ((LieAlgebroid.tangent 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ)).sectionsEquiv
        (automorphicField (r := 1) (I := 𝓘(ℝ, Matrix n n ℝ)) (G := GL n ℝ)
          (fun _ _ ↦ 1) (fun _ ↦ v) 0)) (g 0) =
        mulRightInvariantVectorField (I := 𝓘(ℝ, Matrix n n ℝ)) (G := GL n ℝ) v A := by
      rw [automorphicField_apply, hg0]; simp
    rwa [hval] at h0
  have hval_mf : HasMFDerivAt 𝓘(ℝ, Matrix n n ℝ) 𝓘(ℝ, Matrix n n ℝ)
      (Units.val : GL n ℝ → Matrix n n ℝ) (g 0)
      (mfderiv 𝓘(ℝ, Matrix n n ℝ) 𝓘(ℝ, Matrix n n ℝ) (Units.val : GL n ℝ → Matrix n n ℝ) (g 0)) :=
    ((Units.contMDiff_val (𝕜 := ℝ) (R := Matrix n n ℝ) (n := ∞)).mdifferentiableAt
      (x := g 0) (by simp)).hasMFDerivAt
  let idA : TangentSpace 𝓘(ℝ, Matrix n n ℝ) A →L[ℝ]
      TangentSpace 𝓘(ℝ, Matrix n n ℝ) (Units.val A) :=
    ContinuousLinearMap.id ℝ (Matrix n n ℝ)
  have hmf_val : mfderiv 𝓘(ℝ, Matrix n n ℝ) 𝓘(ℝ, Matrix n n ℝ)
      (Units.val : GL n ℝ → Matrix n n ℝ) A = idA := by
    have hev : writtenInExtChartAt 𝓘(ℝ, Matrix n n ℝ) 𝓘(ℝ, Matrix n n ℝ) A
        (Units.val : GL n ℝ → Matrix n n ℝ) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, Matrix n n ℝ) A A)] id := by
      filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, Matrix n n ℝ)) A] with X hX
      exact (extChartAt 𝓘(ℝ, Matrix n n ℝ) A).right_inv hX
    have h1 : HasMFDerivAt 𝓘(ℝ, Matrix n n ℝ) 𝓘(ℝ, Matrix n n ℝ)
        (Units.val : GL n ℝ → Matrix n n ℝ) A idA :=
      hasMFDerivWithinAt_univ.mp
        ⟨Units.continuous_val.continuousWithinAt,
          (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq
            (nhdsWithin_le_nhds hev) hev.eq_of_nhds⟩
    exact h1.mfderiv
  have hcomp := hval_mf.comp 0 hmf_g
  rw [hg0, hmf_val] at hcomp
  have hd_vf : HasDerivAt (fun u : ℝ ↦ (g u : Matrix n n ℝ))
      (mulRightInvariantVectorField (I := 𝓘(ℝ, Matrix n n ℝ)) (G := GL n ℝ) v A) 0 :=
    hasDerivAt_iff_hasFDerivAt.mpr (hasMFDerivAt_iff_hasFDerivAt.mp hcomp)
  exact hd_vf.unique hd_mat

end MatrixRightInvariant

/-! ### 2. Minimal Lie Algebras, Riccati, Abel Counterexample, and Bernoulli (§2.2) -/

section MinimalLieAlgebraChar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- **Minimal Lie algebra characterization of Lie systems (§2.2):** a time-dependent vector
field `X` on `N` is a Lie system if and only if its minimal Lie algebra `Lie({X_t}_{t ∈ ℝ})`
is finite-dimensional. -/
theorem isLieSystem_iff_minimalLieAlgebra
    (X : ℝ → (LieAlgebroid.tangent I N).Sections) :
    IsLieSystem X ↔ FiniteDimensional ℝ (minimalLieAlgebra X) :=
  isLieSystem_iff_finiteDimensional_minimalLieAlgebra X

/-- **Minimal Lie algebra characterization of first integrals (§2.2):** a smooth function `f` is
a first integral of every element of `minimalLieAlgebra X` if and only if `f` is a first integral
of `X_t` for every `t ∈ ℝ`. -/
theorem firstIntegral_minimalLieAlgebra_iff [T2Space N]
    (X : ℝ → (LieAlgebroid.tangent I N).Sections) (f : C^∞⟮I, N; ℝ⟯) :
    (∀ V ∈ minimalLieAlgebra X,
      IsFirstIntegral ((LieAlgebroid.tangent I N).sectionsEquiv V) f) ↔
      ∀ t : ℝ, IsFirstIntegral ((LieAlgebroid.tangent I N).sectionsEquiv (X t)) f :=
  forall_isFirstIntegral_minimalLieAlgebra_iff X f

end MinimalLieAlgebraChar

section LieSystemsExamples

private def mkSectionModel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : F → F} (hf : ContDiff ℝ ∞ f) :
    (LieAlgebroid.tangent 𝓘(ℝ, F) F).Sections :=
  (LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv.symm
    ⟨fun x : F ↦ (f x : TangentSpace 𝓘(ℝ, F) x), fun x₀ ↦ by
      rw [← contMDiffWithinAt_univ]
      refine (contMDiffWithinAt_section_iff (E := TangentSpace 𝓘(ℝ, F))
        (s := fun x : F ↦ (f x : TangentSpace 𝓘(ℝ, F) x))).mpr ?_
      simp only [trivializationAt_model_space_apply]
      exact (hf.contMDiff x₀).contMDiffWithinAt⟩

private theorem mkSectionModel_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : F → F} (hf : ContDiff ℝ ∞ f) (x : F) :
    (id (((LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv (mkSectionModel hf)) x) : F) = f x := by
  have h := congrArg (fun S : Cₛ^∞⟮𝓘(ℝ, F); F, TangentSpace 𝓘(ℝ, F)⟯ ↦ (id (S x) : F))
    ((LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv.apply_symm_apply
      ⟨fun y : F ↦ (f y : TangentSpace 𝓘(ℝ, F) y), fun x₀ ↦ by
        rw [← contMDiffWithinAt_univ]
        refine (contMDiffWithinAt_section_iff (E := TangentSpace 𝓘(ℝ, F))
          (s := fun y : F ↦ (f y : TangentSpace 𝓘(ℝ, F) y))).mpr ?_
        simp only [trivializationAt_model_space_apply]
        exact (hf.contMDiff x₀).contMDiffWithinAt⟩)
  exact h

private theorem sectionsEquiv_add_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (U V : (LieAlgebroid.tangent 𝓘(ℝ, F) F).Sections) (x : F) :
    (id (((LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv (U + V)) x) : F) =
      (id (((LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv U) x) : F) +
        (id (((LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv V) x) : F) := by
  have h1 : (LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv (U + V) =
      (LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv U +
        (LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv V := map_add _ U V
  exact congrArg (fun S : Cₛ^∞⟮𝓘(ℝ, F); F, TangentSpace 𝓘(ℝ, F)⟯ ↦ (id (S x) : F)) h1

private theorem sectionsEquiv_smul_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (c : ℝ) (V : (LieAlgebroid.tangent 𝓘(ℝ, F) F).Sections) (x : F) :
    (id (((LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv (c • V)) x) : F) =
      c • (id (((LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv V) x) : F) := by
  have h1 : (LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv (c • V) =
      c • (LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv V :=
    LinearMapClass.map_smul_of_tower (LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv c V
  exact congrArg (fun S : Cₛ^∞⟮𝓘(ℝ, F); F, TangentSpace 𝓘(ℝ, F)⟯ ↦ (id (S x) : F)) h1

private theorem sectionModel_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (V : (LieAlgebroid.tangent 𝓘(ℝ, F) F).Sections) :
    ContDiff ℝ ∞ (fun x : F ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv V) x) : F)) := by
  refine contDiff_iff_contDiffAt.mpr fun x₀ : F ↦ ?_
  have h := ((LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv V).contMDiff x₀
  rw [← contMDiffWithinAt_univ,
    contMDiffWithinAt_section_iff (s := ⇑((LieAlgebroid.tangent 𝓘(ℝ, F) F).sectionsEquiv V)),
    contMDiffWithinAt_univ] at h
  simp only [trivializationAt_model_space_apply] at h
  exact contMDiffAt_iff_contDiffAt.mp h

private theorem section1D_bracket_apply
    (V W : (LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).Sections) (x : ℝ) :
    (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv ⁅V, W⁆) x) : ℝ) =
      (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V) x) : ℝ) *
        deriv (fun y : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv W) y) : ℝ)) x -
      (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv W) x) : ℝ) *
        deriv (fun y : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V) y) : ℝ)) x := by
  rw [LieAlgebroid.sectionsEquiv_lie, LieAlgebroid.tangent_bracket_apply,
    VectorField.mlieBracket_eq_lieBracket]
  change fderiv ℝ (fun y : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv W) y) : ℝ)) x
      (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V) x) : ℝ) -
    fderiv ℝ (fun y : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V) y) : ℝ)) x
      (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv W) x) : ℝ) = _
  rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, smul_eq_mul, smul_eq_mul, mul_comm,
    mul_comm (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv W) x) : ℝ)]

/-- Smooth 1D polynomial vector field `x^k ∂_x` on `ℝ` as a section of `LieAlgebroid.tangent`. -/
def polyVectorField1D (k : ℕ) : (LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).Sections :=
  mkSectionModel (contDiff_id.pow k)

/-- Evaluation of `polyVectorField1D k` at `x : ℝ`. -/
@[simp]
theorem polyVectorField1D_apply (k : ℕ) (x : ℝ) :
    (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (polyVectorField1D k)) x) : ℝ) = x ^ k :=
  mkSectionModel_apply (contDiff_id.pow k) x

/-- Riccati generator `Y_0 = ∂_x` on `ℝ`. -/
def riccatiY0 : (LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).Sections := polyVectorField1D 0

/-- Riccati generator `Y_1 = x ∂_x` on `ℝ`. -/
def riccatiY1 : (LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).Sections := polyVectorField1D 1

/-- Riccati generator `Y_2 = x^2 ∂_x` on `ℝ`. -/
def riccatiY2 : (LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).Sections := polyVectorField1D 2

@[simp] theorem riccatiY0_apply (x : ℝ) :
    (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv riccatiY0) x) : ℝ) = 1 := by
  simp [riccatiY0]

@[simp] theorem riccatiY1_apply (x : ℝ) :
    (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv riccatiY1) x) : ℝ) = x := by
  simp [riccatiY1]

@[simp] theorem riccatiY2_apply (x : ℝ) :
    (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv riccatiY2) x) : ℝ) = x ^ 2 := by
  simp [riccatiY2]

/-- Commutator `[x^2 ∂_x, x^k ∂_x] = (k - 2) x^{k+1} ∂_x` on `ℝ`. -/
theorem lie_polyVectorField1D_two (k : ℕ) :
    ⁅polyVectorField1D 2, polyVectorField1D k⁆ = ((k : ℝ) - 2) • polyVectorField1D (k + 1) := by
  apply (LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv.injective; ext x
  change (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv
      ⁅polyVectorField1D 2, polyVectorField1D k⁆) x) : ℝ) =
    (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv
      (((k : ℝ) - 2) • polyVectorField1D (k + 1))) x) : ℝ)
  rw [section1D_bracket_apply, sectionsEquiv_smul_real, polyVectorField1D_apply,
    polyVectorField1D_apply, polyVectorField1D_apply, smul_eq_mul]
  have hf2 : (fun y : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv
      (polyVectorField1D 2)) y) : ℝ)) = fun y : ℝ ↦ y ^ 2 :=
    funext (polyVectorField1D_apply 2)
  have hfk : (fun y : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv
      (polyVectorField1D k)) y) : ℝ)) = fun y : ℝ ↦ y ^ k :=
    funext (polyVectorField1D_apply k)
  rw [hf2, hfk, (hasDerivAt_pow k x).deriv, (hasDerivAt_pow 2 x).deriv]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_one_sub_one]; ring

/-- Commutator `[x ∂_x, x^k ∂_x] = (k - 1) x^k ∂_x` on `ℝ`. -/
theorem lie_polyVectorField1D_one (k : ℕ) :
    ⁅polyVectorField1D 1, polyVectorField1D k⁆ = ((k : ℝ) - 1) • polyVectorField1D k := by
  apply (LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv.injective; ext x
  change (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv
      ⁅polyVectorField1D 1, polyVectorField1D k⁆) x) : ℝ) =
    (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv
      (((k : ℝ) - 1) • polyVectorField1D k)) x) : ℝ)
  rw [section1D_bracket_apply, sectionsEquiv_smul_real, polyVectorField1D_apply,
    polyVectorField1D_apply, smul_eq_mul]
  have hf1 : (fun y : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv
      (polyVectorField1D 1)) y) : ℝ)) = fun y : ℝ ↦ y ^ 1 :=
    funext (polyVectorField1D_apply 1)
  have hfk : (fun y : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv
      (polyVectorField1D k)) y) : ℝ)) = fun y : ℝ ↦ y ^ k :=
    funext (polyVectorField1D_apply k)
  rw [hf1, hfk, (hasDerivAt_pow k x).deriv, (hasDerivAt_pow 1 x).deriv]
  simp only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_one_sub_one]; ring

/-- **Riccati `sl(2, ℝ)` commutation relations (`\eqref{Ric}`):**
`[Y_0, Y_1] = Y_0`, `[Y_0, Y_2] = 2 Y_1`, `[Y_1, Y_2] = Y_2`. -/
theorem riccati_bracket_relations :
    ⁅riccatiY0, riccatiY1⁆ = riccatiY0 ∧
    ⁅riccatiY0, riccatiY2⁆ = (2 : ℝ) • riccatiY1 ∧
    ⁅riccatiY1, riccatiY2⁆ = riccatiY2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := lie_polyVectorField1D_one 0
    have hsk : ⁅polyVectorField1D 0, polyVectorField1D 1⁆ =
        -⁅polyVectorField1D 1, polyVectorField1D 0⁆ := (lie_skew _ _).symm
    rw [riccatiY0, riccatiY1, hsk, h]; norm_num
  · have h := lie_polyVectorField1D_two 0
    have hsk : ⁅polyVectorField1D 0, polyVectorField1D 2⁆ =
        -⁅polyVectorField1D 2, polyVectorField1D 0⁆ := (lie_skew _ _).symm
    rw [riccatiY0, riccatiY1, riccatiY2, hsk, h, ← neg_smul]; norm_num
  · have h := lie_polyVectorField1D_one 2
    rw [riccatiY1, riccatiY2, h]; norm_num

/-- The three-dimensional Vessiot--Guldberg Lie algebra `V_R = ⟨Y_0, Y_1, Y_2⟩` for Riccati
equations on `ℝ`. -/
def riccatiVGLieAlgebra : LieSubalgebra ℝ (LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).Sections where
  toSubmodule := Submodule.span ℝ {riccatiY0, riccatiY1, riccatiY2}
  lie_mem' {u v} hu hv := by
    change u ∈ Submodule.span ℝ {riccatiY0, riccatiY1, riccatiY2} at hu
    change v ∈ Submodule.span ℝ {riccatiY0, riccatiY1, riccatiY2} at hv
    change _ ∈ Submodule.span ℝ {riccatiY0, riccatiY1, riccatiY2}
    rw [Submodule.mem_span_insert] at hu hv
    rcases hu with ⟨a₀, u₁, hu₁, rfl⟩
    rw [Submodule.mem_span_insert] at hu₁
    rcases hu₁ with ⟨a₁, u₂, hu₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hu₂
    rcases hu₂ with ⟨a₂, rfl⟩
    rcases hv with ⟨b₀, v₁, hv₁, rfl⟩
    rw [Submodule.mem_span_insert] at hv₁
    rcases hv₁ with ⟨b₁, v₂, hv₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hv₂
    rcases hv₂ with ⟨b₂, rfl⟩
    obtain ⟨h01, h02, h12b⟩ := riccati_bracket_relations
    have h10 : ⁅riccatiY1, riccatiY0⁆ = -riccatiY0 := by rw [← lie_skew, h01]
    have h20 : ⁅riccatiY2, riccatiY0⁆ = (-2 : ℝ) • riccatiY1 := by
      rw [← lie_skew, h02, ← neg_smul]
    have h21 : ⁅riccatiY2, riccatiY1⁆ = -riccatiY2 := by rw [← lie_skew, h12b]
    have hexp : ⁅a₀ • riccatiY0 + (a₁ • riccatiY1 + a₂ • riccatiY2),
        b₀ • riccatiY0 + (b₁ • riccatiY1 + b₂ • riccatiY2)⁆ =
        (a₀ * b₁ - a₁ * b₀) • riccatiY0 +
          ((2 * (a₀ * b₂ - a₂ * b₀)) • riccatiY1 + (a₁ * b₂ - a₂ * b₁) • riccatiY2) := by
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h01, h02, h12b, h10, h20, h21,
        smul_zero, zero_add, add_zero, smul_neg, smul_smul]
      module
    rw [hexp]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) ?_
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private def sl2E : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  LieAlgebra.SpecialLinear.single 0 1 (by decide) 1

private def sl2F : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  LieAlgebra.SpecialLinear.single 1 0 (by decide) 1

private def sl2H : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  LieAlgebra.SpecialLinear.singleSubSingle 0 1 1

private theorem sl2_brackets :
    ⁅sl2H, sl2E⁆ = (2 : ℝ) • sl2E ∧ ⁅sl2H, sl2F⁆ = (-2 : ℝ) • sl2F ∧ ⁅sl2E, sl2F⁆ = sl2H := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;>
    rw [LieAlgebra.SpecialLinear.sl_bracket (Fin 2) ℝ] <;>
    fin_cases i <;> fin_cases j <;>
    simp [sl2E, sl2F, sl2H, Matrix.mul_apply, Matrix.single_apply] <;>
    norm_num

private theorem riccatiVGLieAlgebra_decomp (W : riccatiVGLieAlgebra) :
    let a₀ : ℝ := (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv W.1) 0) : ℝ)
    let a₁ : ℝ := deriv (fun x : ℝ ↦
      (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv W.1) x) : ℝ)) 0
    let a₂ : ℝ := (1 / 2 : ℝ) * deriv (deriv (fun x : ℝ ↦
      (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv W.1) x) : ℝ))) 0
    W.1 = a₀ • riccatiY0 + a₁ • riccatiY1 + a₂ • riccatiY2 := by
  rcases W with ⟨W, hW⟩
  change W ∈ Submodule.span ℝ {riccatiY0, riccatiY1, riccatiY2} at hW
  rw [Submodule.mem_span_insert] at hW
  rcases hW with ⟨c₀, w₁, hw₁, rfl⟩
  rw [Submodule.mem_span_insert] at hw₁
  rcases hw₁ with ⟨c₁, w₂, hw₂, rfl⟩
  rw [Submodule.mem_span_singleton] at hw₂
  rcases hw₂ with ⟨c₂, rfl⟩
  have hf : (fun x : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv
      (c₀ • riccatiY0 + (c₁ • riccatiY1 + c₂ • riccatiY2))) x) : ℝ)) =
      fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2 := funext fun x ↦ by
    rw [sectionsEquiv_add_apply, sectionsEquiv_add_apply, sectionsEquiv_smul_real,
      sectionsEquiv_smul_real, sectionsEquiv_smul_real, riccatiY0_apply, riccatiY1_apply,
      riccatiY2_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  have hd1 : deriv (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2) = fun x ↦ c₁ + 2 * c₂ * x := by
    ext x; exact ((hasDerivAt_id x).const_mul c₁ |>.const_add c₀ |>.add
      ((hasDerivAt_pow 2 x).const_mul c₂)).deriv.trans (by simp; ring)
  have hd2 : deriv (fun x : ℝ ↦ c₁ + 2 * c₂ * x) 0 = 2 * c₂ :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c₂) |>.const_add c₁).deriv.trans (by simp)
  dsimp only; rw [congrFun hf 0, hf, hd1, hd2]; simp only [mul_zero, add_zero]; module

private theorem sl2_linComb_entries (a b c : ℝ) :
    let M : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
      a • sl2E + b • (-(1 / 2 : ℝ) • sl2H) + c • (-sl2F)
    M.val 0 1 = a ∧ M.val 0 0 = -(1 / 2 : ℝ) * b ∧ M.val 1 0 = -c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [sl2E, sl2F, sl2H]; ring

private def riccatiToSl2Fun (V : riccatiVGLieAlgebra) : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  let f : ℝ → ℝ := fun x ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V.1) x) : ℝ)
  (f 0) • sl2E + (deriv f 0) • (-(1 / 2 : ℝ) • sl2H) +
    ((1 / 2 : ℝ) * deriv (deriv f) 0) • (-sl2F)

/-- **Explicit Lie algebra isomorphism `V_R ≃ₗ⁅ℝ⁆ sl(2, ℝ)`** for the Riccati VG Lie algebra. -/
def riccatiVGLieAlgebraEquivSl2 :
    riccatiVGLieAlgebra ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  LieEquiv.ofBijective
    { toFun := riccatiToSl2Fun
      map_add' := fun U V ↦ by
        have hsum : (fun x : ℝ ↦
            (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (U + V).1) x) : ℝ)) =
            (fun x : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) x) : ℝ)) +
              (fun x : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V.1) x) : ℝ)) :=
          funext fun x ↦ sectionsEquiv_add_apply U.1 V.1 x
        have hd1 : deriv (fun x : ℝ ↦
            (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (U + V).1) x) : ℝ)) =
            deriv (fun x : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) x) : ℝ)) +
              deriv (fun x : ℝ ↦
                (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V.1) x) : ℝ)) := by
          rw [hsum]; ext x
          exact deriv_add ((sectionModel_contDiff U.1).differentiable (by simp) x)
            ((sectionModel_contDiff V.1).differentiable (by simp) x)
        have hd2 : deriv (deriv (fun x : ℝ ↦
            (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (U + V).1) x) : ℝ))) 0 =
            deriv (deriv (fun x : ℝ ↦
              (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) x) : ℝ))) 0 +
              deriv (deriv (fun x : ℝ ↦
                (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V.1) x) : ℝ))) 0 := by
          rw [hd1]
          exact deriv_add
            (((sectionModel_contDiff U.1).deriv' (n := ∞)).differentiable (by simp) 0)
            (((sectionModel_contDiff V.1).deriv' (n := ∞)).differentiable (by simp) 0)
        dsimp only [riccatiToSl2Fun]
        rw [hd2, congrFun hsum 0, Pi.add_apply, hd1, Pi.add_apply]
        module
      map_smul' := fun c U ↦ by
        have hsc : (fun x : ℝ ↦
            (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (c • U).1) x) : ℝ)) =
            c • (fun x : ℝ ↦
              (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) x) : ℝ)) :=
          funext fun x ↦ sectionsEquiv_smul_real c U.1 x
        have hd1 : deriv (fun x : ℝ ↦
            (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (c • U).1) x) : ℝ)) =
            c • deriv (fun x : ℝ ↦
              (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) x) : ℝ)) := by
          rw [hsc]; ext x
          exact deriv_const_smul c ((sectionModel_contDiff U.1).differentiable (by simp) x)
        have hd2 : deriv (deriv (fun x : ℝ ↦
            (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (c • U).1) x) : ℝ))) 0 =
            c * deriv (deriv (fun x : ℝ ↦
              (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) x) : ℝ))) 0 := by
          rw [hd1, deriv_const_smul c
            (((sectionModel_contDiff U.1).deriv' (n := ∞)).differentiable (by simp) 0),
            smul_eq_mul]
        dsimp only [riccatiToSl2Fun]
        rw [hd2, congrFun hsc 0, Pi.smul_apply, hd1, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          RingHom.id_apply]
        module
      map_lie' := fun {U V} ↦ by
        obtain ⟨h01, h02, h12b⟩ := riccati_bracket_relations
        have h10 : ⁅riccatiY1, riccatiY0⁆ = -riccatiY0 := by rw [← lie_skew, h01]
        have h20 : ⁅riccatiY2, riccatiY0⁆ = (-2 : ℝ) • riccatiY1 := by
          rw [← lie_skew, h02, ← neg_smul]
        have h21 : ⁅riccatiY2, riccatiY1⁆ = -riccatiY2 := by rw [← lie_skew, h12b]
        obtain ⟨hsHE, hsHF, hsEF⟩ := sl2_brackets
        have hsEH : ⁅sl2E, sl2H⁆ = (-2 : ℝ) • sl2E := by
          rw [← lie_skew, hsHE, ← neg_smul]
        have hsFH : ⁅sl2F, sl2H⁆ = (2 : ℝ) • sl2F := by
          rw [← lie_skew, hsHF, ← neg_smul]; norm_num
        have hsFE : ⁅sl2F, sl2E⁆ = -sl2H := by rw [← lie_skew, hsEF]
        set a₀ : ℝ := (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) 0) : ℝ)
        set a₁ : ℝ := deriv (fun x : ℝ ↦
          (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) x) : ℝ)) 0
        set a₂ : ℝ := (1 / 2 : ℝ) * deriv (deriv (fun x : ℝ ↦
          (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) x) : ℝ))) 0
        set b₀ : ℝ := (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V.1) 0) : ℝ)
        set b₁ : ℝ := deriv (fun x : ℝ ↦
          (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V.1) x) : ℝ)) 0
        set b₂ : ℝ := (1 / 2 : ℝ) * deriv (deriv (fun x : ℝ ↦
          (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V.1) x) : ℝ))) 0
        have hU : U.1 = a₀ • riccatiY0 + a₁ • riccatiY1 + a₂ • riccatiY2 :=
          riccatiVGLieAlgebra_decomp U
        have hV : V.1 = b₀ • riccatiY0 + b₁ • riccatiY1 + b₂ • riccatiY2 :=
          riccatiVGLieAlgebra_decomp V
        have hbr : (⁅U, V⁆ : riccatiVGLieAlgebra).1 =
            (a₀ * b₁ - a₁ * b₀) • riccatiY0 + (2 * (a₀ * b₂ - a₂ * b₀)) • riccatiY1 +
              (a₁ * b₂ - a₂ * b₁) • riccatiY2 := by
          change ⁅U.1, V.1⁆ = _
          rw [hU, hV]
          simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h01, h02, h12b, h10, h20, h21,
            smul_zero, zero_add, add_zero, smul_neg, smul_smul]
          module
        have hfbr : (fun x : ℝ ↦
            (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (⁅U, V⁆).1) x) : ℝ)) =
            fun x : ℝ ↦ (a₀ * b₁ - a₁ * b₀) + (2 * (a₀ * b₂ - a₂ * b₀)) * x +
              (a₁ * b₂ - a₂ * b₁) * x ^ 2 := funext fun x ↦ by
          rw [hbr]
          rw [sectionsEquiv_add_apply, sectionsEquiv_add_apply, sectionsEquiv_smul_real,
            sectionsEquiv_smul_real, sectionsEquiv_smul_real, riccatiY0_apply, riccatiY1_apply,
            riccatiY2_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
        have hd1br : deriv (fun x : ℝ ↦ (a₀ * b₁ - a₁ * b₀) + (2 * (a₀ * b₂ - a₂ * b₀)) * x +
            (a₁ * b₂ - a₂ * b₁) * x ^ 2) =
            fun x ↦ (2 * (a₀ * b₂ - a₂ * b₀)) + 2 * (a₁ * b₂ - a₂ * b₁) * x := by
          ext x
          exact ((hasDerivAt_id x).const_mul (2 * (a₀ * b₂ - a₂ * b₀)) |>.const_add _ |>.add
            ((hasDerivAt_pow 2 x).const_mul (a₁ * b₂ - a₂ * b₁))).deriv.trans (by simp; ring)
        have hd2br : deriv (fun x : ℝ ↦ (2 * (a₀ * b₂ - a₂ * b₀)) +
            2 * (a₁ * b₂ - a₂ * b₁) * x) 0 = 2 * (a₁ * b₂ - a₂ * b₁) :=
          ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (a₁ * b₂ - a₂ * b₁)) |>.const_add _).deriv.trans
            (by simp)
        dsimp only [riccatiToSl2Fun]
        rw [congrFun hfbr 0, hfbr, hd1br, hd2br]
        simp only [mul_zero, add_zero, add_lie, lie_add, smul_lie, lie_smul, lie_self, neg_lie,
          lie_neg, hsHE, hsHF, hsEF, hsEH, hsFH, hsFE, smul_zero, zero_add, add_zero, smul_neg,
          neg_neg, smul_smul]
        module }
    ⟨fun U V huv ↦ by
      have huv' : riccatiToSl2Fun U = riccatiToSl2Fun V := huv
      obtain ⟨hU01, hU00, hU10⟩ := sl2_linComb_entries
        (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) 0) : ℝ)
        (deriv (fun x : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) x) : ℝ)) 0)
        ((1 / 2 : ℝ) * deriv (deriv (fun x : ℝ ↦
          (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) x) : ℝ))) 0)
      obtain ⟨hV01, hV00, hV10⟩ := sl2_linComb_entries
        (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V.1) 0) : ℝ)
        (deriv (fun x : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V.1) x) : ℝ)) 0)
        ((1 / 2 : ℝ) * deriv (deriv (fun x : ℝ ↦
          (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V.1) x) : ℝ))) 0)
      have h0 : (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) 0) : ℝ) =
          (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V.1) 0) : ℝ) := by
        have h01 := congrArg (fun M : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ↦ M.val 0 1) huv'
        dsimp only [riccatiToSl2Fun] at h01; linarith
      have h1 : deriv (fun x : ℝ ↦
            (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) x) : ℝ)) 0 =
          deriv (fun x : ℝ ↦
            (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V.1) x) : ℝ)) 0 := by
        have h00 := congrArg (fun M : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ↦ M.val 0 0) huv'
        dsimp only [riccatiToSl2Fun] at h00; linarith
      have h2 : deriv (deriv (fun x : ℝ ↦
          (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv U.1) x) : ℝ))) 0 =
          deriv (deriv (fun x : ℝ ↦
            (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv V.1) x) : ℝ))) 0 := by
        have h10 := congrArg (fun M : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ↦ M.val 1 0) huv'
        dsimp only [riccatiToSl2Fun] at h10; linarith
      ext1; rw [riccatiVGLieAlgebra_decomp U, riccatiVGLieAlgebra_decomp V, h0, h1, h2],
    fun M ↦ by
      have hmem : (M.val 0 1) • riccatiY0 + (-2 * M.val 0 0) • riccatiY1 +
          (-M.val 1 0) • riccatiY2 ∈ riccatiVGLieAlgebra := by
        change _ ∈ Submodule.span ℝ {riccatiY0, riccatiY1, riccatiY2}
        refine Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      refine ⟨⟨_, hmem⟩, ?_⟩
      have hf : (fun x : ℝ ↦ (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv
          ((M.val 0 1) • riccatiY0 + (-2 * M.val 0 0) • riccatiY1 +
            (-M.val 1 0) • riccatiY2)) x) : ℝ)) =
          fun x : ℝ ↦ M.val 0 1 + (-2 * M.val 0 0) * x + (-M.val 1 0) * x ^ 2 := funext fun x ↦ by
        rw [sectionsEquiv_add_apply, sectionsEquiv_add_apply, sectionsEquiv_smul_real,
          sectionsEquiv_smul_real, sectionsEquiv_smul_real, riccatiY0_apply, riccatiY1_apply,
          riccatiY2_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
      have hd1 : deriv (fun x : ℝ ↦ M.val 0 1 + (-2 * M.val 0 0) * x + (-M.val 1 0) * x ^ 2) =
          fun x ↦ (-2 * M.val 0 0) + 2 * (-M.val 1 0) * x := by
        ext x; exact ((hasDerivAt_id x).const_mul (-2 * M.val 0 0) |>.const_add _ |>.add
          ((hasDerivAt_pow 2 x).const_mul (-M.val 1 0))).deriv.trans (by simp; ring)
      have hd2 : deriv (fun x : ℝ ↦ (-2 * M.val 0 0) + 2 * (-M.val 1 0) * x) 0 =
          2 * (-M.val 1 0) :=
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (-M.val 1 0)) |>.const_add _).deriv.trans (by simp)
      change riccatiToSl2Fun ⟨_, hmem⟩ = M
      dsimp only [riccatiToSl2Fun]
      rw [congrFun hf 0, hf, hd1, hd2]
      have htr : M.val 0 0 + M.val 1 1 = 0 := by
        simpa [Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp M.2
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Fin.mk_one, neg_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, sl2E, mul_neg, one_div, sl2H, neg_smul, smul_neg, neg_neg,
          inv_mul_cancel_left₀, sl2F, Fin.zero_eta, AddMemClass.coe_add, SetLike.val_smul,
          LieAlgebra.SpecialLinear.val_single, Matrix.smul_single, smul_eq_mul, mul_one,
          LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.add_apply, one_ne_zero, zero_ne_one,
          and_false, Matrix.single_apply, Matrix.smul_apply, Matrix.sub_apply, and_self, and_true,
          ite_true, ite_false] <;>
        first | (ring_nf; done) | (ring_nf; linarith)⟩

/-- Time-dependent Riccati vector field `X_R(t, x) = b_1(t) + b_2(t) x + b_{12}(t) x^2`
(`\eqref{Ric}`). -/
def riccatiField (b₁ b₂ b₁₂ : ℝ → ℝ) (t : ℝ) : (LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).Sections :=
  b₁ t • riccatiY0 + b₂ t • riccatiY1 + b₁₂ t • riccatiY2

@[simp]
theorem riccatiField_apply (b₁ b₂ b₁₂ : ℝ → ℝ) (t x : ℝ) :
    (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (riccatiField b₁ b₂ b₁₂ t)) x) : ℝ) =
      b₁ t + b₂ t * x + b₁₂ t * x ^ 2 := by
  rw [riccatiField, sectionsEquiv_add_apply, sectionsEquiv_add_apply, sectionsEquiv_smul_real,
    sectionsEquiv_smul_real, sectionsEquiv_smul_real, riccatiY0_apply, riccatiY1_apply,
    riccatiY2_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring

/-- Every Riccati equation is a Lie system with Vessiot--Guldberg Lie algebra `V_R ≃ sl(2, ℝ)`. -/
theorem isLieSystem_riccatiField (b₁ b₂ b₁₂ : ℝ → ℝ) :
    IsLieSystem (riccatiField b₁ b₂ b₁₂) := by
  have hfin : FiniteDimensional ℝ riccatiVGLieAlgebra :=
    FiniteDimensional.of_injective riccatiVGLieAlgebraEquivSl2.toLinearEquiv.toLinearMap
      riccatiVGLieAlgebraEquivSl2.injective
  refine ⟨riccatiVGLieAlgebra, fun t ↦ ?_, hfin⟩
  change _ ∈ Submodule.span ℝ {riccatiY0, riccatiY1, riccatiY2}
  refine Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Cross-ratio superposition formula `\Phi(x_{(1)}, x_{(2)}, x_{(3)}, \rho)` (`\eqref{SupRiccati}`)
for the Riccati equation. -/
def riccatiSuperposition (x : Fin 3 → ℝ) (ρ : ℝ) : ℝ :=
  (x 1 * (x 2 - x 0) + ρ * x 2 * (x 0 - x 1)) / ((x 2 - x 0) + ρ * (x 0 - x 1))

/-- Open non-degenerate domain where `x_{(1)}, x_{(2)}, x_{(3)}` are pairwise distinct and the
Riccati superposition denominator is nonzero. -/
def riccatiSuperpositionDomain : Set ((Fin 3 → ℝ) × ℝ) :=
  {p | p.1 0 ≠ p.1 1 ∧ p.1 1 ≠ p.1 2 ∧ p.1 0 ≠ p.1 2 ∧
    (p.1 2 - p.1 0) + p.2 * (p.1 0 - p.1 1) ≠ 0}

/-- **Riccati cross-ratio superposition (`\eqref{SupRiccati}`):** if `x_{(1)}, x_{(2)}, x_{(3)}`
solve the Riccati ODE on `s` and `(x_{(3)} - x_{(1)}) + ρ (x_{(1)} - x_{(2)}) ≠ 0` on `s`, then
`\Phi(x_{(1)}, x_{(2)}, x_{(3)}, ρ)` solves the same Riccati ODE on `s`. -/
theorem riccatiSuperposition_solves (b₁ b₂ b₁₂ : ℝ → ℝ) {s : Set ℝ}
    {x : Fin 3 → ℝ → ℝ} (ρ : ℝ)
    (hx : ∀ i : Fin 3, IsTimeDependentIntegralCurve
      (fun t ↦ ⇑((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (riccatiField b₁ b₂ b₁₂ t)))
      (x i) s)
    (hden : ∀ t ∈ s, (x 2 t - x 0 t) + ρ * (x 0 t - x 1 t) ≠ 0) :
    IsTimeDependentIntegralCurve
      (fun t ↦ ⇑((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (riccatiField b₁ b₂ b₁₂ t)))
      (fun t ↦ riccatiSuperposition (fun i ↦ x i t) ρ) s := by
  intro t ht
  have hd : ∀ i : Fin 3, HasDerivAt (x i) (b₁ t + b₂ t * x i t + b₁₂ t * (x i t) ^ 2) t := by
    intro i
    have h := (hx i t ht).hasFDerivAt
    dsimp only at h
    have hval : (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (riccatiField b₁ b₂ b₁₂ t))
        (x i t)) : ℝ) = b₁ t + b₂ t * x i t + b₁₂ t * (x i t) ^ 2 :=
      riccatiField_apply b₁ b₂ b₁₂ t (x i t)
    have hf : HasFDerivAt (x i)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (b₁ t + b₂ t * x i t + b₁₂ t * (x i t) ^ 2)) t := by
      change HasFDerivAt (x i) ((1 : ℝ →L[ℝ] ℝ).smulRight
        (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (riccatiField b₁ b₂ b₁₂ t))
          (x i t)) : ℝ)) t at h
      rwa [hval] at h
    exact hasDerivAt_iff_hasFDerivAt.mpr hf
  set u₀ := x 0 t; set u₁ := x 1 t; set u₂ := x 2 t
  set d₀ := b₁ t + b₂ t * u₀ + b₁₂ t * u₀ ^ 2
  set d₁ := b₁ t + b₂ t * u₁ + b₁₂ t * u₁ ^ 2
  set d₂ := b₁ t + b₂ t * u₂ + b₁₂ t * u₂ ^ 2
  have hN : HasDerivAt (fun r ↦ x 1 r * (x 2 r - x 0 r) + ρ * x 2 r * (x 0 r - x 1 r))
      (d₁ * (u₂ - u₀) + u₁ * (d₂ - d₀) + ρ * d₂ * (u₀ - u₁) + ρ * u₂ * (d₀ - d₁)) t := by
    have h1 := (hd 1).fun_mul ((hd 2).fun_sub (hd 0))
    have h2 := ((hd 2).const_mul ρ).fun_mul ((hd 0).fun_sub (hd 1))
    convert h1.fun_add h2 using 1; dsimp only [u₀, u₁, u₂, d₀, d₁, d₂]; ring
  have hD : HasDerivAt (fun r ↦ (x 2 r - x 0 r) + ρ * (x 0 r - x 1 r))
      ((d₂ - d₀) + ρ * (d₀ - d₁)) t :=
    ((hd 2).fun_sub (hd 0)).fun_add (((hd 0).fun_sub (hd 1)).const_mul ρ)
  have hq := hN.div hD (hden t ht)
  have hid : ((d₁ * (u₂ - u₀) + u₁ * (d₂ - d₀) + ρ * d₂ * (u₀ - u₁) + ρ * u₂ * (d₀ - d₁)) *
      ((u₂ - u₀) + ρ * (u₀ - u₁)) -
      (u₁ * (u₂ - u₀) + ρ * u₂ * (u₀ - u₁)) * ((d₂ - d₀) + ρ * (d₀ - d₁))) /
      ((u₂ - u₀) + ρ * (u₀ - u₁)) ^ 2 =
      b₁ t + b₂ t * ((u₁ * (u₂ - u₀) + ρ * u₂ * (u₀ - u₁)) / ((u₂ - u₀) + ρ * (u₀ - u₁))) +
        b₁₂ t * ((u₁ * (u₂ - u₀) + ρ * u₂ * (u₀ - u₁)) / ((u₂ - u₀) + ρ * (u₀ - u₁))) ^ 2 := by
    have hDne : (u₂ - u₀) + ρ * (u₀ - u₁) ≠ 0 := hden t ht
    field_simp [hDne]; dsimp only [d₀, d₁, d₂]; ring
  rw [hid] at hq
  have hmf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r ↦ riccatiSuperposition (fun i ↦ x i r) ρ) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (b₁ t + b₂ t * riccatiSuperposition (fun i ↦ x i t) ρ +
        b₁₂ t * riccatiSuperposition (fun i ↦ x i t) ρ ^ 2)) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hq.hasFDerivAt
  have hval : (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (riccatiField b₁ b₂ b₁₂ t))
      (riccatiSuperposition (fun i ↦ x i t) ρ)) : ℝ) =
      b₁ t + b₂ t * riccatiSuperposition (fun i ↦ x i t) ρ +
        b₁₂ t * riccatiSuperposition (fun i ↦ x i t) ρ ^ 2 :=
    riccatiField_apply b₁ b₂ b₁₂ t _
  change HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r ↦ riccatiSuperposition (fun i ↦ x i r) ρ) t
    ((1 : ℝ →L[ℝ] ℝ).smulRight
      (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (riccatiField b₁ b₂ b₁₂ t))
        (riccatiSuperposition (fun i ↦ x i t) ρ)) : ℝ))
  rwa [hval]

/-- `riccatiSuperposition` is a genuine `IsSuperpositionRule` on `riccatiSuperpositionDomain`. -/
theorem isSuperpositionRule_riccatiField (b₁ b₂ b₁₂ : ℝ → ℝ) :
    IsSuperpositionRule
      (fun t ↦ ⇑((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (riccatiField b₁ b₂ b₁₂ t)))
      riccatiSuperpositionDomain riccatiSuperposition := by
  have hc0 : Continuous (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 0) :=
    (continuous_apply 0).comp continuous_fst
  have hc1 : Continuous (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 1) :=
    (continuous_apply 1).comp continuous_fst
  have hc2 : Continuous (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 2) :=
    (continuous_apply 2).comp continuous_fst
  have hopen : IsOpen riccatiSuperpositionDomain := by
    change IsOpen ({p : (Fin 3 → ℝ) × ℝ | p.1 0 ≠ p.1 1} ∩
      ({p : (Fin 3 → ℝ) × ℝ | p.1 1 ≠ p.1 2} ∩
        ({p : (Fin 3 → ℝ) × ℝ | p.1 0 ≠ p.1 2} ∩
          {p : (Fin 3 → ℝ) × ℝ | (p.1 2 - p.1 0) + p.2 * (p.1 0 - p.1 1) ≠ 0})))
    exact (isOpen_ne_fun hc0 hc1).inter ((isOpen_ne_fun hc1 hc2).inter
      ((isOpen_ne_fun hc0 hc2).inter
        (isOpen_ne_fun ((hc2.sub hc0).add (continuous_snd.mul (hc0.sub hc1))) continuous_const)))
  have hne : riccatiSuperpositionDomain.Nonempty := by
    refine ⟨(![0, 1, 2], 0), ?_⟩
    change (![0, 1, 2] : Fin 3 → ℝ) 0 ≠ (![0, 1, 2] : Fin 3 → ℝ) 1 ∧
      (![0, 1, 2] : Fin 3 → ℝ) 1 ≠ (![0, 1, 2] : Fin 3 → ℝ) 2 ∧
      (![0, 1, 2] : Fin 3 → ℝ) 0 ≠ (![0, 1, 2] : Fin 3 → ℝ) 2 ∧
      ((![0, 1, 2] : Fin 3 → ℝ) 2 - (![0, 1, 2] : Fin 3 → ℝ) 0) +
        (0 : ℝ) * ((![0, 1, 2] : Fin 3 → ℝ) 0 - (![0, 1, 2] : Fin 3 → ℝ) 1) ≠ 0
    norm_num
  have hsmooth : ContMDiffOn ((ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, ℝ) ∞ (fun p : (Fin 3 → ℝ) × ℝ ↦ riccatiSuperposition p.1 p.2)
      riccatiSuperpositionDomain := by
    let Iprod := (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)
    have hp0 : ContMDiff Iprod 𝓘(ℝ, ℝ) ∞ (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 0) :=
      (contMDiff_apply (Ii := fun _ : Fin 3 ↦ 𝓘(ℝ, ℝ)) (i := (0 : Fin 3))).comp contMDiff_fst
    have hp1 : ContMDiff Iprod 𝓘(ℝ, ℝ) ∞ (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 1) :=
      (contMDiff_apply (Ii := fun _ : Fin 3 ↦ 𝓘(ℝ, ℝ)) (i := (1 : Fin 3))).comp contMDiff_fst
    have hp2 : ContMDiff Iprod 𝓘(ℝ, ℝ) ∞ (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 2) :=
      (contMDiff_apply (Ii := fun _ : Fin 3 ↦ 𝓘(ℝ, ℝ)) (i := (2 : Fin 3))).comp contMDiff_fst
    have hnum : ContMDiff Iprod 𝓘(ℝ, ℝ) ∞ (fun p : (Fin 3 → ℝ) × ℝ ↦
        p.1 1 * (p.1 2 - p.1 0) + p.2 * p.1 2 * (p.1 0 - p.1 1)) :=
      (hp1.mul (hp2.sub hp0)).add ((contMDiff_snd.mul hp2).mul (hp0.sub hp1))
    have hden : ContMDiff Iprod 𝓘(ℝ, ℝ) ∞ (fun p : (Fin 3 → ℝ) × ℝ ↦
        (p.1 2 - p.1 0) + p.2 * (p.1 0 - p.1 1)) :=
      (hp2.sub hp0).add (contMDiff_snd.mul (hp0.sub hp1))
    refine hnum.contMDiffOn.div₀ hden.contMDiffOn fun p hp ↦ ?_
    change p.1 0 ≠ p.1 1 ∧ p.1 1 ≠ p.1 2 ∧ p.1 0 ≠ p.1 2 ∧
      (p.1 2 - p.1 0) + p.2 * (p.1 0 - p.1 1) ≠ 0 at hp
    exact hp.2.2.2
  refine ⟨hopen, hne, hsmooth, fun s x ρ hx hD ↦ ?_, ?_⟩
  · refine riccatiSuperposition_solves b₁ b₂ b₁₂ ρ hx fun t ht ↦ ?_
    have hDt := hD t ht
    change x 0 t ≠ x 1 t ∧ x 1 t ≠ x 2 t ∧ x 0 t ≠ x 2 t ∧
      (x 2 t - x 0 t) + ρ * (x 0 t - x 1 t) ≠ 0 at hDt
    exact hDt.2.2.2
  · rintro ⟨x, ρ⟩ hp
    change x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 0 ≠ x 2 ∧
      (x 2 - x 0) + ρ * (x 0 - x 1) ≠ 0 at hp
    rcases hp with ⟨hx01, hx12, hx02, hden⟩
    have hd : HasDerivAt (riccatiSuperposition x)
        ((x 2 - x 0) * (x 0 - x 1) * (x 2 - x 1) /
          ((x 2 - x 0) + ρ * (x 0 - x 1)) ^ 2) ρ := by
      have h1 := ((hasDerivAt_id ρ).mul_const (x 2) |>.mul_const (x 0 - x 1)).const_add
        (x 1 * (x 2 - x 0))
      have h2 := ((hasDerivAt_id ρ).mul_const (x 0 - x 1)).const_add (x 2 - x 0)
      have hq := h1.div h2 hden
      have heq : ((fun x_1 : ℝ ↦ x 1 * (x 2 - x 0) + id x_1 * x 2 * (x 0 - x 1)) /
          fun x_1 : ℝ ↦ x 2 - x 0 + id x_1 * (x 0 - x 1)) = riccatiSuperposition x := rfl
      rw [heq] at hq
      simp only [id_eq] at hq
      convert hq using 1; field_simp [hden]; ring
    set c : ℝ := (x 2 - x 0) * (x 0 - x 1) * (x 2 - x 1) / ((x 2 - x 0) + ρ * (x 0 - x 1)) ^ 2
    have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx02.symm)
      (sub_ne_zero.mpr hx01)) (sub_ne_zero.mpr hx12.symm)) (pow_ne_zero 2 hden)
    have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (riccatiSuperposition x) ρ =
        ContinuousLinearMap.toSpanSingleton ℝ c := hd.hasFDerivAt.hasMFDerivAt.mfderiv
    change Function.Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (riccatiSuperposition x) ρ)
    rw [hmf]
    refine ⟨fun (u v : TangentSpace 𝓘(ℝ, ℝ) ρ)
        (huv : ((id u : ℝ) • c : ℝ) = ((id v : ℝ) • c : ℝ)) ↦ ?_,
      fun (w : TangentSpace 𝓘(ℝ, ℝ) (riccatiSuperposition x ρ)) ↦ ?_⟩
    · simp only [smul_eq_mul] at huv
      exact (mul_right_cancel₀ hc huv : (id u : ℝ) = (id v : ℝ))
    · refine ⟨(id w : ℝ) * c⁻¹, ?_⟩
      change (((id w : ℝ) * c⁻¹) • c : ℝ) = (id w : ℝ)
      rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-! #### Abel Equation Counterexample -/

/-- The family `{x^{k+2} ∂_x : k ∈ ℕ}` is linearly independent over `ℝ`. -/
theorem linearIndependent_polyVectorField1D_ge_two :
    LinearIndependent ℝ (fun k : ℕ ↦ polyVectorField1D (k + 2)) := by
  rw [linearIndependent_iff]
  intro g hg
  rw [Finsupp.linearCombination_apply] at hg
  have hne0 : ∀ y : ℝ, y ≠ 0 → (∑ k ∈ g.support, g k * y ^ k) = 0 := fun y hy ↦ by
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    have hvy := congrArg (fun S : (LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).Sections ↦
      (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv S) y) : ℝ)) hg
    have h0 : (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv 0) y) : ℝ) = 0 :=
      congrArg (fun S : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, TangentSpace 𝓘(ℝ, ℝ)⟯ ↦ (id (S y) : ℝ))
        (map_zero (LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv)
    have hsum : ∀ s : Finset ℕ,
        (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv
          (∑ k ∈ s, g k • polyVectorField1D (k + 2))) y) : ℝ) =
        ∑ k ∈ s, g k * y ^ (k + 2) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact h0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, sectionsEquiv_add_apply, Finset.sum_insert ha, ih]
        simp only [sectionsEquiv_smul_real, polyVectorField1D_apply, smul_eq_mul]
    rw [Finsupp.sum, hsum, h0] at hvy
    simp only [pow_add, ← mul_assoc, ← Finset.sum_mul] at hvy
    exact (mul_eq_zero.mp hvy).resolve_right hy2
  have heval : ∀ x : ℝ, (∑ k ∈ g.support, g k * x ^ k) = 0 := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      have hcont : Continuous (fun y : ℝ ↦ ∑ k ∈ g.support, g k * y ^ k) := by
        classical
        induction g.support using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuous_const.mul (continuous_pow a)).add ih
      have htends : Filter.Tendsto (fun y : ℝ ↦ ∑ k ∈ g.support, g k * y ^ k)
          (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
        tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y hy ↦
          (hne0 y hy).symm)
      have hlim : Filter.Tendsto (fun y : ℝ ↦ ∑ k ∈ g.support, g k * y ^ k)
          (nhdsWithin 0 {0}ᶜ) (nhds (∑ k ∈ g.support, g k * (0 : ℝ) ^ k)) :=
        hcont.continuousAt.continuousWithinAt
      exact tendsto_nhds_unique hlim htends
    · exact hne0 x hx
  let P : Polynomial ℝ := ∑ k ∈ g.support, Polynomial.monomial k (g k)
  have hPeval : ∀ (s : Finset ℕ) (x : ℝ),
      (∑ k ∈ s, Polynomial.monomial k (g k)).eval x = ∑ k ∈ s, g k * x ^ k := fun s x ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.eval_add, Polynomial.eval_monomial, ih,
        Finset.sum_insert ha]
  have hP0 : P = 0 := Polynomial.funext fun x ↦ by
    rw [hPeval, Polynomial.eval_zero]; exact heval x
  have hPcoeff : ∀ (s : Finset ℕ) (m : ℕ),
      (∑ k ∈ s, Polynomial.monomial k (g k)).coeff m = if m ∈ s then g m else 0 := fun s m ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, Polynomial.coeff_monomial, ih]
      by_cases hma : m = a <;> by_cases hms : m ∈ s <;> simp [hma, hms, ha]
  ext m
  have hm := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff m) hP0
  rw [hPcoeff, Polynomial.coeff_zero] at hm
  by_cases hms : m ∈ g.support
  · simpa [hms] using hm
  · exact Finsupp.notMem_support_iff.mp hms

/-- Time-dependent vector field `X_A(t, x) = x^2 + a(t) x^3` for the Abel equation. -/
def abelField (a : ℝ → ℝ) (t : ℝ) : (LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).Sections :=
  polyVectorField1D 2 + a t • polyVectorField1D 3

/-- **Abel equation counterexample:** whenever `a(t)` takes two distinct values `a(t_1) ≠ a(t_2)`,
the minimal Lie algebra of `dx/dt = x^2 + a(t) x^3` contains `{x^{k+2} ∂_x : k ∈ ℕ}` and is
infinite-dimensional, so `abelField a` is not a Lie system. -/
theorem not_isLieSystem_abelField {a : ℝ → ℝ} {t₁ t₂ : ℝ} (ha : a t₁ ≠ a t₂) :
    ¬ IsLieSystem (abelField a) := by
  rw [isLieSystem_iff_finiteDimensional_minimalLieAlgebra]
  intro hfin
  have hdiff : a t₂ - a t₁ ≠ 0 := sub_ne_zero.mpr ha.symm
  have h3 : polyVectorField1D 3 ∈ minimalLieAlgebra (abelField a) := by
    have hsub := (minimalLieAlgebra (abelField a)).sub_mem
      (mem_minimalLieAlgebra_of_time (abelField a) t₂)
      (mem_minimalLieAlgebra_of_time (abelField a) t₁)
    have heq : (a t₂ - a t₁)⁻¹ • (abelField a t₂ - abelField a t₁) = polyVectorField1D 3 := by
      rw [abelField, abelField]
      have h1 : (polyVectorField1D 2 + a t₂ • polyVectorField1D 3) -
          (polyVectorField1D 2 + a t₁ • polyVectorField1D 3) =
          (a t₂ - a t₁) • polyVectorField1D 3 := by rw [sub_smul]; abel
      rw [h1, smul_smul, inv_mul_cancel₀ hdiff, one_smul]
    exact heq ▸ (minimalLieAlgebra (abelField a)).smul_mem (a t₂ - a t₁)⁻¹ hsub
  have h2 : polyVectorField1D 2 ∈ minimalLieAlgebra (abelField a) := by
    have heq : polyVectorField1D 2 = abelField a t₁ - a t₁ • polyVectorField1D 3 := by
      rw [abelField]; abel
    rw [heq]
    exact (minimalLieAlgebra (abelField a)).sub_mem
      (mem_minimalLieAlgebra_of_time (abelField a) t₁)
      ((minimalLieAlgebra (abelField a)).smul_mem (a t₁) h3)
  have hall : ∀ k : ℕ, polyVectorField1D (k + 2) ∈ minimalLieAlgebra (abelField a) := by
    intro k
    induction k with
    | zero => exact h2
    | succ k ih =>
      rcases k with _ | k
      · exact h3
      · have hbr := lie_polyVectorField1D_two (k + 3)
        have hmem := (minimalLieAlgebra (abelField a)).lie_mem h2 ih
        rw [hbr] at hmem
        have hc : ((k + 3 : ℕ) : ℝ) - 2 ≠ 0 := by push_cast; linarith
        have heq : (((k + 3 : ℕ) : ℝ) - 2)⁻¹ • (((k + 3 : ℕ) : ℝ) - 2) •
            polyVectorField1D (k + 3 + 1) = polyVectorField1D (k + 3 + 1) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        have hmem' : polyVectorField1D (k + 3 + 1) ∈ minimalLieAlgebra (abelField a) :=
          heq ▸ (minimalLieAlgebra (abelField a)).smul_mem _ hmem
        simpa only [Nat.add_assoc] using hmem'
  let f : ℕ → minimalLieAlgebra (abelField a) := fun k ↦ ⟨polyVectorField1D (k + 2), hall k⟩
  have hli : LinearIndependent ℝ f :=
    LinearIndependent.of_comp (minimalLieAlgebra (abelField a)).toSubmodule.subtype
      linearIndependent_polyVectorField1D_ge_two
  let N := Module.finrank ℝ (minimalLieAlgebra (abelField a))
  have hcard := (hli.comp (Fin.val : Fin (N + 1) → ℕ) Fin.val_injective).fintype_card_le_finrank
  simp only [Fintype.card_fin, N] at hcard
  omega

/-! #### Bernoulli Equation and 3-Copy Diagonal Bernoulli System -/

/-- Time-dependent Bernoulli vector field `X_B(t, x) = a_1(t) x + a_2(t) x^2` on `ℝ`. -/
def bernoulliField (a₁ a₂ : ℝ → ℝ) (t : ℝ) : (LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).Sections :=
  a₁ t • riccatiY1 + a₂ t • riccatiY2

@[simp]
theorem bernoulliField_apply (a₁ a₂ : ℝ → ℝ) (t x : ℝ) :
    (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (bernoulliField a₁ a₂ t)) x) : ℝ) =
      a₁ t * x + a₂ t * x ^ 2 := by
  rw [bernoulliField, sectionsEquiv_add_apply]
  simp only [sectionsEquiv_smul_real, riccatiY1_apply, riccatiY2_apply, smul_eq_mul]

/-- The two-dimensional Vessiot--Guldberg Lie algebra `V_B = ⟨Y_1, Y_2⟩ ≤ V_R` for Bernoulli
equations. -/
def bernoulliVGLieAlgebra : LieSubalgebra ℝ (LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).Sections where
  toSubmodule := Submodule.span ℝ {riccatiY1, riccatiY2}
  lie_mem' {u v} hu hv := by
    change u ∈ Submodule.span ℝ {riccatiY1, riccatiY2} at hu
    change v ∈ Submodule.span ℝ {riccatiY1, riccatiY2} at hv
    change _ ∈ Submodule.span ℝ {riccatiY1, riccatiY2}
    rw [Submodule.mem_span_insert] at hu hv
    rcases hu with ⟨a₁, u₂, hu₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hu₂
    rcases hu₂ with ⟨a₂, rfl⟩
    rcases hv with ⟨b₁, v₂, hv₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hv₂
    rcases hv₂ with ⟨b₂, rfl⟩
    obtain ⟨_, _, h12⟩ := riccati_bracket_relations
    have h21 : ⁅riccatiY2, riccatiY1⁆ = -riccatiY2 := by rw [← lie_skew, h12]
    have hexp : ⁅a₁ • riccatiY1 + a₂ • riccatiY2, b₁ • riccatiY1 + b₂ • riccatiY2⁆ =
        (0 : ℝ) • riccatiY1 + (a₁ * b₂ - a₂ * b₁) • riccatiY2 := by
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h12, h21, smul_zero, zero_add,
        add_zero, smul_neg, smul_smul]
      module
    rw [hexp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- `V_B ≤ V_R` and every Bernoulli equation is a Lie system. -/
theorem bernoulliVGLieAlgebra_le_riccatiVGLieAlgebra (a₁ a₂ : ℝ → ℝ) :
    bernoulliVGLieAlgebra ≤ riccatiVGLieAlgebra ∧ IsLieSystem (bernoulliField a₁ a₂) := by
  have hle : bernoulliVGLieAlgebra ≤ riccatiVGLieAlgebra := by
    intro u hu
    change u ∈ Submodule.span ℝ {riccatiY0, riccatiY1, riccatiY2}
    exact Submodule.span_mono (by intro x hx; simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢; tauto) hu
  have hfinR : FiniteDimensional ℝ riccatiVGLieAlgebra :=
    FiniteDimensional.of_injective riccatiVGLieAlgebraEquivSl2.toLinearEquiv.toLinearMap
      riccatiVGLieAlgebraEquivSl2.injective
  have hfinB : FiniteDimensional ℝ bernoulliVGLieAlgebra :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  refine ⟨hle, bernoulliVGLieAlgebra, fun t ↦ ?_, hfinB⟩
  change _ ∈ Submodule.span ℝ {riccatiY1, riccatiY2}
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- For `(a_1(t), a_2(t)) = (\cos t, \sin t)`, the minimal Lie algebra of the Bernoulli equation
equals `V_B = ⟨Y_1, Y_2⟩`. -/
theorem minimalLieAlgebra_bernoulliField_cos_sin :
    minimalLieAlgebra (bernoulliField Real.cos Real.sin) = bernoulliVGLieAlgebra := by
  apply le_antisymm
  · rw [minimalLieAlgebra_le_iff]
    intro t
    change bernoulliField Real.cos Real.sin t ∈ Submodule.span ℝ {riccatiY1, riccatiY2}
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro u hu
    change u ∈ Submodule.span ℝ {riccatiY1, riccatiY2} at hu
    rw [Submodule.mem_span_insert] at hu
    rcases hu with ⟨c₁, u₂, hu₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hu₂
    rcases hu₂ with ⟨c₂, rfl⟩
    have hY1 : riccatiY1 ∈ minimalLieAlgebra (bernoulliField Real.cos Real.sin) := by
      have h0 : bernoulliField Real.cos Real.sin 0 = riccatiY1 := by
        simp [bernoulliField]
      exact h0 ▸ mem_minimalLieAlgebra_of_time _ 0
    have hY2 : riccatiY2 ∈ minimalLieAlgebra (bernoulliField Real.cos Real.sin) := by
      have hpi2 : bernoulliField Real.cos Real.sin (Real.pi / 2) = riccatiY2 := by
        simp [bernoulliField]
      exact hpi2 ▸ mem_minimalLieAlgebra_of_time _ (Real.pi / 2)
    exact (minimalLieAlgebra _).add_mem
      ((minimalLieAlgebra _).smul_mem c₁ hY1)
      ((minimalLieAlgebra _).smul_mem c₂ hY2)

/-- Diagonal vector field `Z_2 = ∑_{i=1}^3 x_i ∂_{x_i}` on `ℝ^3`. -/
def bernoulli3Z2 : (LieAlgebroid.tangent 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).Sections :=
  mkSectionModel (contDiff_id : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ x))

/-- Diagonal vector field `Z_3 = ∑_{i=1}^3 x_i^2 ∂_{x_i}` on `ℝ^3`. -/
def bernoulli3Z3 : (LieAlgebroid.tangent 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).Sections :=
  mkSectionModel (contDiff_pi.mpr fun i : Fin 3 ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).contDiff.pow 2)

@[simp] theorem bernoulli3Z2_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    (id (((LieAlgebroid.tangent 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).sectionsEquiv bernoulli3Z2) x) :
      Fin 3 → ℝ) i = x i :=
  congrFun (mkSectionModel_apply (contDiff_id : ContDiff ℝ ∞ (fun y : Fin 3 → ℝ ↦ y)) x) i

@[simp] theorem bernoulli3Z3_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    (id (((LieAlgebroid.tangent 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).sectionsEquiv bernoulli3Z3) x) :
      Fin 3 → ℝ) i = (x i) ^ 2 :=
  congrFun (mkSectionModel_apply
    (contDiff_pi.mpr fun j : Fin 3 ↦
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) j).contDiff.pow 2) x) i

/-- `[Z_2, Z_3] = Z_3` on `ℝ^3`. -/
theorem lie_bernoulli3Z2_bernoulli3Z3 : ⁅bernoulli3Z2, bernoulli3Z3⁆ = bernoulli3Z3 := by
  apply (LieAlgebroid.tangent 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).sectionsEquiv.injective
  ext x
  funext i
  rw [LieAlgebroid.sectionsEquiv_lie, LieAlgebroid.tangent_bracket_apply,
    VectorField.mlieBracket_eq_lieBracket]
  have hf2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y) (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) x :=
    hasFDerivAt_id x
  have hf3 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ fun j : Fin 3 ↦ (y j) ^ 2)
      (ContinuousLinearMap.pi fun j : Fin 3 ↦
        (2 * x j) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) j) x := by
    refine hasFDerivAt_pi.mpr fun j ↦ ?_
    have hp := (hasDerivAt_pow 2 (x j)).hasFDerivAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) j).hasFDerivAt
    refine hp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]; ring
  have hZ2 : (⇑((LieAlgebroid.tangent 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).sectionsEquiv bernoulli3Z2) :
      (Fin 3 → ℝ) → (Fin 3 → ℝ)) = fun y ↦ y :=
    funext fun y ↦ funext (bernoulli3Z2_apply y)
  have hZ3 : (⇑((LieAlgebroid.tangent 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).sectionsEquiv bernoulli3Z3) :
      (Fin 3 → ℝ) → (Fin 3 → ℝ)) = fun y j ↦ (y j) ^ 2 :=
    funext fun y ↦ funext (bernoulli3Z3_apply y)
  change (VectorField.lieBracket ℝ
    (⇑((LieAlgebroid.tangent 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).sectionsEquiv bernoulli3Z2))
    (⇑((LieAlgebroid.tangent 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).sectionsEquiv bernoulli3Z3)) x :
      Fin 3 → ℝ) i =
    (id (((LieAlgebroid.tangent 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).sectionsEquiv bernoulli3Z3) x) :
      Fin 3 → ℝ) i
  rw [hZ2, hZ3, VectorField.lieBracket, hf3.fderiv, hf2.fderiv]
  simp [smul_eq_mul]; ring

/-- Three-copy diagonal Bernoulli vector field `Z(t, x) = a(t) Z_2 + b(t) Z_3` on `ℝ^3`. -/
def bernoulli3Field (a b : ℝ → ℝ) (t : ℝ) :
    (LieAlgebroid.tangent 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).Sections :=
  a t • bernoulli3Z2 + b t • bernoulli3Z3

/-- The 3-copy diagonal Bernoulli system `Z = a(t) Z_2 + b(t) Z_3` is a Lie system on `ℝ^3`. -/
theorem isLieSystem_bernoulli3Field (a b : ℝ → ℝ) : IsLieSystem (bernoulli3Field a b) := by
  let V : LieSubalgebra ℝ (LieAlgebroid.tangent 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).Sections :=
    { toSubmodule := Submodule.span ℝ {bernoulli3Z2, bernoulli3Z3}
      lie_mem' := fun {u v} hu hv ↦ by
        change u ∈ Submodule.span ℝ {bernoulli3Z2, bernoulli3Z3} at hu
        change v ∈ Submodule.span ℝ {bernoulli3Z2, bernoulli3Z3} at hv
        change _ ∈ Submodule.span ℝ {bernoulli3Z2, bernoulli3Z3}
        rw [Submodule.mem_span_insert] at hu hv
        rcases hu with ⟨a₁, u₂, hu₂, rfl⟩
        rw [Submodule.mem_span_singleton] at hu₂
        rcases hu₂ with ⟨a₂, rfl⟩
        rcases hv with ⟨b₁, v₂, hv₂, rfl⟩
        rw [Submodule.mem_span_singleton] at hv₂
        rcases hv₂ with ⟨b₂, rfl⟩
        have h32 : ⁅bernoulli3Z3, bernoulli3Z2⁆ = -bernoulli3Z3 := by
          rw [← lie_skew, lie_bernoulli3Z2_bernoulli3Z3]
        have hexp : ⁅a₁ • bernoulli3Z2 + a₂ • bernoulli3Z3,
            b₁ • bernoulli3Z2 + b₂ • bernoulli3Z3⁆ =
            (0 : ℝ) • bernoulli3Z2 + (a₁ * b₂ - a₂ * b₁) • bernoulli3Z3 := by
          simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, lie_bernoulli3Z2_bernoulli3Z3,
            h32, smul_zero, zero_add, add_zero, smul_neg, smul_smul]
          module
        rw [hexp]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) }
  have hfin : FiniteDimensional ℝ V := by
    let φ : (Fin 2 → ℝ) →ₗ[ℝ]
        (LieAlgebroid.tangent 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).Sections :=
      { toFun := fun c ↦ c 0 • bernoulli3Z2 + c 1 • bernoulli3Z3
        map_add' := fun c d ↦ by simp only [Pi.add_apply, add_smul]; abel
        map_smul' := fun r c ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
    have hle : V.toSubmodule ≤ LinearMap.range φ := by
      intro w hw
      change w ∈ Submodule.span ℝ {bernoulli3Z2, bernoulli3Z3} at hw
      rw [Submodule.mem_span_insert] at hw
      rcases hw with ⟨c₀, w₁, hw₁, rfl⟩
      rw [Submodule.mem_span_singleton] at hw₁
      rcases hw₁ with ⟨c₁, rfl⟩
      exact ⟨![c₀, c₁], rfl⟩
    have hfinR : FiniteDimensional ℝ (LinearMap.range φ) := LinearMap.finiteDimensional_range φ
    exact FiniteDimensional.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)
  refine ⟨V, fun t ↦ ?_, hfin⟩
  change _ ∈ Submodule.span ℝ {bernoulli3Z2, bernoulli3Z3}
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Two-solution Bernoulli superposition rule
`\Phi_B(x_{(1)}, x_{(2)}, c) = \frac{c x_{(1)} x_{(2)}}{(c - 1) x_{(1)} + x_{(2)}}`. -/
def bernoulliSuperposition (x : Fin 2 → ℝ) (c : ℝ) : ℝ :=
  (c * x 0 * x 1) / ((c - 1) * x 0 + x 1)

/-- **Two-solution superposition for Bernoulli equations:** if `x_{(1)}, x_{(2)}` solve
`dx/dt = a_1(t) x + a_2(t) x^2` on `s` and `(c - 1) x_{(1)}(t) + x_{(2)}(t) ≠ 0` on `s`, then
`x_{(3)}(t) = \Phi_B(x_{(1)}(t), x_{(2)}(t), c)` solves the same Bernoulli equation on `s` and
preserves the cross-ratio `((x_{(1)} - x_{(2)}) x_{(3)}) / ((x_{(3)} - x_{(2)}) x_{(1)}) = c`. -/
theorem bernoulliSuperposition_solves_and_crossRatio (a₁ a₂ : ℝ → ℝ) {s : Set ℝ}
    {x : Fin 2 → ℝ → ℝ} (c : ℝ)
    (hx : ∀ i : Fin 2, IsTimeDependentIntegralCurve
      (fun t ↦ ⇑((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (bernoulliField a₁ a₂ t)))
      (x i) s)
    (hden : ∀ t ∈ s, (c - 1) * x 0 t + x 1 t ≠ 0) :
    IsTimeDependentIntegralCurve
      (fun t ↦ ⇑((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (bernoulliField a₁ a₂ t)))
      (fun t ↦ bernoulliSuperposition (fun i ↦ x i t) c) s ∧
    (∀ t ∈ s, x 0 t ≠ 0 → x 1 t ≠ 0 → x 0 t ≠ x 1 t →
      ((x 0 t - x 1 t) * bernoulliSuperposition (fun i ↦ x i t) c) /
        ((bernoulliSuperposition (fun i ↦ x i t) c - x 1 t) * x 0 t) = c) := by
  refine ⟨fun t ht ↦ ?_, fun t ht hx0 hx1 hx01 ↦ ?_⟩
  · have hd : ∀ i : Fin 2, HasDerivAt (x i) (a₁ t * x i t + a₂ t * (x i t) ^ 2) t := by
      intro i
      have h := (hx i t ht).hasFDerivAt
      dsimp only at h
      have hval : (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (bernoulliField a₁ a₂ t))
          (x i t)) : ℝ) = a₁ t * x i t + a₂ t * (x i t) ^ 2 :=
        bernoulliField_apply a₁ a₂ t (x i t)
      have hf : HasFDerivAt (x i)
          ((1 : ℝ →L[ℝ] ℝ).smulRight (a₁ t * x i t + a₂ t * (x i t) ^ 2)) t := by
        change HasFDerivAt (x i) ((1 : ℝ →L[ℝ] ℝ).smulRight
          (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (bernoulliField a₁ a₂ t))
            (x i t)) : ℝ)) t at h
        rwa [hval] at h
      exact hasDerivAt_iff_hasFDerivAt.mpr hf
    set u₀ := x 0 t; set u₁ := x 1 t
    set d₀ := a₁ t * u₀ + a₂ t * u₀ ^ 2
    set d₁ := a₁ t * u₁ + a₂ t * u₁ ^ 2
    have hN : HasDerivAt (fun r ↦ c * x 0 r * x 1 r) (c * d₀ * u₁ + c * u₀ * d₁) t :=
      ((hd 0).const_mul c).mul (hd 1)
    have hD : HasDerivAt (fun r ↦ (c - 1) * x 0 r + x 1 r) ((c - 1) * d₀ + d₁) t :=
      ((hd 0).const_mul (c - 1)).add (hd 1)
    have hq := hN.div hD (hden t ht)
    have hid : ((c * d₀ * u₁ + c * u₀ * d₁) * ((c - 1) * u₀ + u₁) -
        (c * u₀ * u₁) * ((c - 1) * d₀ + d₁)) / ((c - 1) * u₀ + u₁) ^ 2 =
        a₁ t * ((c * u₀ * u₁) / ((c - 1) * u₀ + u₁)) +
          a₂ t * ((c * u₀ * u₁) / ((c - 1) * u₀ + u₁)) ^ 2 := by
      have hDne : (c - 1) * u₀ + u₁ ≠ 0 := hden t ht
      field_simp [hDne]; dsimp only [d₀, d₁]; ring
    rw [hid] at hq
    have hmf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r ↦ bernoulliSuperposition (fun i ↦ x i r) c) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (a₁ t * bernoulliSuperposition (fun i ↦ x i t) c +
          a₂ t * bernoulliSuperposition (fun i ↦ x i t) c ^ 2)) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr hq.hasFDerivAt
    have hval : (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (bernoulliField a₁ a₂ t))
        (bernoulliSuperposition (fun i ↦ x i t) c)) : ℝ) =
        a₁ t * bernoulliSuperposition (fun i ↦ x i t) c +
          a₂ t * bernoulliSuperposition (fun i ↦ x i t) c ^ 2 :=
      bernoulliField_apply a₁ a₂ t _
    change HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r ↦ bernoulliSuperposition (fun i ↦ x i r) c) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (id (((LieAlgebroid.tangent 𝓘(ℝ, ℝ) ℝ).sectionsEquiv (bernoulliField a₁ a₂ t))
          (bernoulliSuperposition (fun i ↦ x i t) c)) : ℝ))
    rwa [hval]
  · set u₀ := x 0 t; set u₁ := x 1 t
    set D := (c - 1) * u₀ + u₁
    have hDne : D ≠ 0 := hden t ht
    have hsub : u₀ - u₁ ≠ 0 := sub_ne_zero.mpr hx01
    have hdiff : bernoulliSuperposition (fun i ↦ x i t) c - u₁ = (u₁ * (u₀ - u₁)) / D := by
      change (c * u₀ * u₁) / D - u₁ = _
      field_simp [hDne]; dsimp only [D]; ring
    calc ((u₀ - u₁) * bernoulliSuperposition (fun i ↦ x i t) c) /
          ((bernoulliSuperposition (fun i ↦ x i t) c - u₁) * u₀)
        = ((u₀ - u₁) * ((c * u₀ * u₁) / D)) / (((u₁ * (u₀ - u₁)) / D) * u₀) := by
          rw [hdiff]; rfl
      _ = c := by
          field_simp [hDne, hx0, hx1, hsub]

end LieSystemsExamples

/-! ### 3. Automorphic Lie Systems and the 7-Step Reduction (§2.2.1) -/

section AutomorphicAndSevenStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **Definition `\label{rhshat}` and Proposition `\label{Prop:RA}`:**
For the automorphic Lie system
`\widehat{X}_R^G(t, g) = \sum_{\alpha=1}^r b_\alpha(t) X_\alpha^R(g)`:
(1) `automorphicField b v` is a Lie system on `G`,
(2) right translation `t ↦ g(t) * h` preserves solutions for every `h ∈ G`,
(3) any two global solutions `g, h : ℝ → G` satisfy `h(t) = g(t) * (g(0)⁻¹ * h(0))` (in particular
`h(0) = g(0) * h_0 → h(t) = g(t) * h_0`), and
(4) group multiplication `(g, h) ↦ g * h` is a global superposition rule. -/
theorem automorphic_right_invariance_and_uniqueness {r : ℕ}
    (b : Fin r → ℝ → ℝ) (v : Fin r → GroupLieAlgebra I G) :
    let X := fun t ↦ ⇑((LieAlgebroid.tangent I G).sectionsEquiv
      (automorphicField (I := I) (G := G) b v t))
    IsLieSystem (automorphicField (I := I) (G := G) b v) ∧
    (∀ (s : Set ℝ) (g : ℝ → G) (h : G),
      IsTimeDependentIntegralCurve X g s → IsTimeDependentIntegralCurve X (fun t ↦ g t * h) s) ∧
    (∀ {g h : ℝ → G} {h₀ : G}, IsTimeDependentIntegralCurve X g Set.univ →
      IsTimeDependentIntegralCurve X h Set.univ → h 0 = g 0 * h₀ →
      ∀ t : ℝ, h t = g t * h₀) ∧
    IsSuperpositionRule X (Set.univ : Set ((Fin 1 → G) × G)) (fun g h ↦ g 0 * h) := by
  obtain ⟨hright, huniq, hsup⟩ := automorphic_mul_right_solution (I := I) (G := G) b v
  refine ⟨isLieSystem_automorphicField b v, hright, ?_, hsup⟩
  intro g h h₀ hg hh h0 t
  have h1 := huniq (t₀ := 0) hg hh t
  rw [h0, inv_mul_cancel_left] at h1
  exact h1

/-- **Proposition `\label{prop.accion}` and Definition `\label{Metodo7Pasos}` (7-step reduction):**
Given a smooth left action `G ↷ N` with fundamental vector fields `X_α = (v_α)_N` (`α : Fin r`):
1. `fundamentalActionField I G I' N b v` is a Lie system on `N` whose generators satisfy
   `⁅X_α, X_β⁆ = (-⁅v_α, v_β⁆)_N` (opposite structure constants to `v_α`).
2. Each generator `X_α` has global flow `Φ_α(s, y) = \exp(s v_α) • y`.
3. In canonical coordinates of the second kind, the action of `g = ∏_{α=1}^r \exp(λ_α v_α)`
   decomposes into the composition of individual generator flows:
   `g • y = (Φ_1(λ_1, ·) ∘ ... ∘ Φ_r(λ_r, ·))(y)`.
4. If `g : ℝ → G` solves the automorphic Lie system `\widehat{X}_R^G` with `g(0) = 1`, then
   `x(t) = g(t) • x_0` solves the Lie system `X = \sum_{\alpha=1}^r b_\alpha(t) X_\alpha` on `N`
   with `x(0) = x_0`, stays in `MulAction.orbit G x_0`, preserves every `G`-invariant function,
   and whenever `g(t) = \prod_{\alpha=1}^r \exp(λ_\alpha(t) v_\alpha)`, `x(t)` factors into the
   ordered composition of the flows `Φ_\alpha(λ_\alpha(t), ·)` applied to `x_0`. -/
theorem sevenStepReduction
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [MulAction G N] [ContMDiffSMul I I' ∞ G N]
    {r : ℕ} (b : Fin r → ℝ → ℝ) (v : Fin r → GroupLieAlgebra I G) :
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let T := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint
    let Φ : Fin r → ℝ → N → N := fun α s y ↦ mulInvariantExp (I := I) (G := G) (s • v α) • y
    IsLieSystem (fundamentalActionField I G I' N b v) ∧
    (∀ α β : Fin r,
      ⁅fundamentalActionSection I G I' N (v α), fundamentalActionSection I G I' N (v β)⁆ =
        fundamentalActionSection I G I' N (-⁅v α, v β⁆)) ∧
    (∀ (α : Fin r) (y : N),
      Φ α 0 y = y ∧
      IsTimeDependentIntegralCurve
        (fun _ ↦ fundamentalVectorField (I := I) (G := G) I' (v α))
        (fun s ↦ Φ α s y) Set.univ) ∧
    (∀ (lam : Fin r → ℝ) (y : N),
      secondKindExp (I := I) (G := G) (fun α ↦ T.symm (v α)) lam • y =
        (List.ofFn fun α : Fin r ↦ Φ α (lam α)).foldr (fun f acc ↦ f acc) y) ∧
    (∀ {g : ℝ → G} {s : Set ℝ},
      IsTimeDependentIntegralCurve
        (fun t ↦ ⇑((LieAlgebroid.tangent I G).sectionsEquiv
          (automorphicField (I := I) (G := G) b v t))) g s →
      g 0 = 1 →
      ∀ x₀ : N,
        (g 0 • x₀ = x₀) ∧
        IsTimeDependentIntegralCurve
          (fun t ↦ ⇑((LieAlgebroid.tangent I' N).sectionsEquiv
            (fundamentalActionField I G I' N b v t)))
          (fun t ↦ g t • x₀) s ∧
        (∀ t : ℝ, g t • x₀ ∈ MulAction.orbit G x₀) ∧
        (∀ {Y : Type*} (f : N → Y), (∀ (k : G) (y : N), f (k • y) = f y) →
          ∀ t : ℝ, f (g t • x₀) = f x₀) ∧
        (∀ (t : ℝ) (lam : Fin r → ℝ),
          g t = secondKindExp (I := I) (G := G) (fun α ↦ T.symm (v α)) lam →
          g t • x₀ = (List.ofFn fun α : Fin r ↦ Φ α (lam α)).foldr (fun f acc ↦ f acc) x₀)) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have _ : IsManifold I' (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  have _ : ContMDiffSMul I I' (minSmoothness ℝ 2) G N :=
    ContMDiffSMul.of_le (M := N) (m := ∞) (n := minSmoothness ℝ 2) (by simp)
  refine ⟨isLieSystem_fundamentalActionField (I := I) (G := G) (I' := I') (M := N) b v,
    fun α β ↦ ?_,
    fun α y ↦ isMIntegralCurve_mulInvariantExp_smul_action (I := I) (G := G) (I' := I') (v α) y,
    fun lam y ↦ secondKindExp_smul_action_eq_foldr (I := I) (G := G) v lam y,
    fun hg hg0 x₀ ↦ ?_⟩
  · apply (LieAlgebroid.tangent I' N).sectionsEquiv.injective; ext x
    rw [LieAlgebroid.sectionsEquiv_lie, LieAlgebroid.tangent_bracket_apply]
    have hbr := mlieBracket_fundamentalVectorField (I := I) (G := G) (I' := I') (M := N)
      (v α) (v β)
    have hneg : (-fundamentalVectorField (M := N) I' ⁅v α, v β⁆ : ∀ y : N, TangentSpace I' y) =
        fundamentalVectorField I' (-⁅v α, v β⁆) := funext fun y ↦ by
      rw [Pi.neg_apply, fundamentalVectorField_neg, Pi.neg_apply]
    rw [show ⇑((LieAlgebroid.tangent I' N).sectionsEquiv
          (fundamentalActionSection I G I' N (v α))) =
        fundamentalVectorField I' (v α) from
        funext (fundamentalActionSection_apply (I := I) (G := G) (I' := I') (M := N) (v α)),
      show ⇑((LieAlgebroid.tangent I' N).sectionsEquiv
          (fundamentalActionSection I G I' N (v β))) =
        fundamentalVectorField I' (v β) from
        funext (fundamentalActionSection_apply (I := I) (G := G) (I' := I') (M := N) (v β)),
      hbr, hneg, fundamentalActionSection_apply]
  · obtain ⟨hcurve, horb, hinv⟩ :=
      automorphic_action_solution (I := I) (G := G) (I' := I') (M := N) b v hg x₀
    refine ⟨by rw [hg0, one_smul], hcurve, horb, hinv, fun t lam hlam ↦ ?_⟩
    rw [hlam]
    exact secondKindExp_smul_action_eq_foldr (I := I) (G := G) v lam x₀

section MatrixAutomorphic

open Matrix
open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- **Matrix automorphic Lie system (`\eqref{sistemaGM}`):** on `GL(n, ℝ)`, solving the
automorphic system `dY/dt = \sum_{\alpha=1}^r b_\alpha(t) X_\alpha^R(Y)` with `Y(0) = I` is
equivalent to solving the linear matrix ODE `dY/dt = (\sum_{\alpha=1}^r b_\alpha(t) M_\alpha) Y`,
`Y(0) = I`, which admits a unique global solution on `ℝ` for continuous `b_\alpha` and preserves
every closed matrix Lie subgroup `K ≤ GL(n, ℝ)` whose Lie algebra contains `{M_\alpha}`. -/
theorem matrixAutomorphicODE_existsUnique
    {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    {b : Fin r → ℝ → ℝ} (hb : ∀ α, Continuous (b α))
    (M : Fin r → Matrix n n ℝ) :
    let v : Fin r → GroupLieAlgebra 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ) := fun α ↦ M α
    ∃! Y : ℝ → GL n ℝ, Y 0 = 1 ∧
      IsTimeDependentIntegralCurve
        (fun t ↦ ⇑((LieAlgebroid.tangent 𝓘(ℝ, Matrix n n ℝ) (GL n ℝ)).sectionsEquiv
          (automorphicField (I := 𝓘(ℝ, Matrix n n ℝ)) (G := GL n ℝ) b v t))) Y Set.univ ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (Y s : Matrix n n ℝ))
        ((∑ α : Fin r, b α t • M α) * (Y t : Matrix n n ℝ)) t) ∧
      (∀ (K : Subgroup (GL n ℝ)), IsClosed (K : Set (GL n ℝ)) →
        (∀ α (s : ℝ), TauCeti.expUnit (s • M α) ∈ K) →
        ∀ t : ℝ, Y t ∈ K) := by
  intro v
  obtain ⟨Y, ⟨hY0, hYcurve⟩, huniq⟩ := existsUnique_automorphicField_units hb M (1 : GL n ℝ)
  refine ⟨Y, ⟨hY0, hYcurve, ?_, ?_⟩, fun Y' ⟨hY'0, hY'curve, _⟩ ↦ huniq Y' ⟨hY'0, hY'curve⟩⟩
  · exact fun t ↦ (isTimeDependentIntegralCurve_automorphicField_units_iff b M).mp
      hYcurve t (mem_univ t)
  · intro K hK hMK
    exact mem_closed_subgroup_of_forall_expUnit_mem hK hb hMK
      (hY0.symm ▸ K.one_mem) hYcurve

end MatrixAutomorphic

end AutomorphicAndSevenStep

end Papers.arxiv_2308_00820
