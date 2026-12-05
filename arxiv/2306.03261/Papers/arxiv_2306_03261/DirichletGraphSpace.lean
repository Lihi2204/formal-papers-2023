module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyu Tan, "On Lagrange multipliers of
   constrained optimization in Hilbert spaces", arXiv:2306.03261,
   https://arxiv.org/abs/2306.03261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2306_03261.EllipticRegularity
import «Papers».arxiv_2306_03261.StrongConvexity

/-!
# Dirichlet Graph Hilbert Space `W = {y ∈ H₀¹(Ω) : Δ y ∈ L²(Ω)}` and Three-Space Synthesis

Formalization of Remark 5.1: the graph Hilbert space `DirichletGraphSpace Ω` equipped with norm
squared `‖y‖_{H¹(Ω)}² + ‖Δ y‖_{L²(Ω)}²`, surjectivity of the bounded inverse Dirichlet Laplacian
`invDirichletLaplacianGraph : L²(Ω) →L[ℝ] DirichletGraphSpace Ω`, continuous embedding into
`C(closure Ω, ℝ)` on bounded convex planar domains `Ω ⊆ ℝ²`, coincidence of optimal solutions on
`Y_{ad,3} ⊆ DirichletGraphSpace Ω` with `Y_{ad,2} ⊆ L²(Ω)` and `Y_{ad,1} ⊆ C(closure Ω, ℝ)`,
unique essential/proper multipliers in `W` and `StrongDual ℝ W` (`W'`), and the unified
three-space theorem.

## Main declarations

- `Papers.arxiv_2306_03261.dirichletGraphSubmodule`, `DirichletGraphSpace`,
  `dirichletGraphState`, `dirichletGraphLap`, `norm_sq_dirichletGraphSpace`: graph Hilbert space
  `W = {y ∈ H₀¹(Ω) : Δ y ∈ L²(Ω)}` and its Hilbert norm identity.
- `Papers.arxiv_2306_03261.dirichletGraphToL2`, `invDirichletLaplacianGraph`,
  `surjective_invDirichletLaplacianGraph`, `range_invDirichletLaplacianGraph`: surjective
  inverse Dirichlet Laplacian `(-Δ)⁻¹ : L²(Ω) →L[ℝ] W`.
- `Papers.arxiv_2306_03261.dirichletGraphToContinuous`, `injective_dirichletGraphToContinuous`,
  `graphStateBoxSet`: continuous embedding `W ↪ C(closure Ω, ℝ)` and `Y_{ad,3}`.
- `Papers.arxiv_2306_03261.elliptic_ocp_graphSpace_coincides_and_existsUnique_multiplier`,
  `elliptic_ocp_three_spaces_coincide_convex2D`: graph-space and full three-space coincidence
  and unique dual multiplier existence in `StrongDual ℝ W`.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`), commented-out Section 5.1 (`sec:OCP`) and Remark 5.1
  (formalized extension from commented-out manuscript material).
-/

namespace Papers.arxiv_2306_03261

open Filter Topology TopologicalSpace InnerProductSpace Set MeasureTheory
open scoped ENNReal NNReal

public section

noncomputable section

section DirichletGraphSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

variable {n : ℕ}

private abbrev GraphAmbient (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :=
  WithLp 2 (TauCeti.W1p0 volume Omega 2 ×
    Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))

private lemma isWeakSolutionDirichlet_neg_iff_inner_eq_zero
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (y : TauCeti.W1p0 volume Omega 2)
    (w : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (-w) y ↔
      ∀ v : TauCeti.W1p0 volume Omega 2,
        ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2),
          TauCeti.W1p.gradient (y : TauCeti.W1p volume Omega 2)⟫_ℝ +
          ⟪TauCeti.W1p0.valueL v, w⟫_ℝ = 0 := by
  have h1 := @TauCeti.PDE.isWeakSolutionDirichlet_iff (Fin (n + 1)) inferInstance volume
    inferInstance Omega (fun _ ↦ 1) 0 0 (-w) y
  have h2 (v : TauCeti.W1p0 volume Omega 2) :=
    @TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner (Fin (n + 1)) inferInstance volume
      inferInstance Omega inferInstance (y : TauCeti.W1p volume Omega 2)
      (v : TauCeti.W1p volume Omega 2)
  have h4 (v : TauCeti.W1p0 volume Omega 2) :=
    @TauCeti.PDE.dirichletForcing_apply_eq_setIntegral (Fin (n + 1)) inferInstance volume
      inferInstance Omega (-w) v
  have h5 (v : TauCeti.W1p0 volume Omega 2) :=
    @TauCeti.PDE.dirichletForcing_apply (Fin (n + 1)) inferInstance volume inferInstance
      Omega (-w) v
  have h6 (v : TauCeti.W1p0 volume Omega 2) :
      ⟪-w, TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2)⟫_ℝ =
        -⟪TauCeti.W1p0.valueL v, w⟫_ℝ :=
    (congrArg (inner ℝ (-w)) (@TauCeti.W1p0.valueL_apply (EuclideanSpace ℝ (Fin (n + 1)))
      inferInstance inferInstance inferInstance inferInstance inferInstance volume
      inferInstance Omega 2 inferInstance v).symm).trans
      ((inner_neg_left w (TauCeti.W1p0.valueL v)).trans (congrArg Neg.neg (real_inner_comm _ _)))
  constructor
  · intro h v
    have h7 := @TauCeti.PDE.IsWeakSolutionDirichlet.energyFormH1_eq_dirichletForcing
      (Fin (n + 1)) inferInstance volume inferInstance Omega (fun _ ↦ 1) 0 0 (-w) y h v
    exact add_eq_zero_iff_eq_neg.mpr ((real_inner_comm _ _).trans ((h2 v).symm.trans
      (h7.trans ((h5 v).trans (h6 v)))))
  · intro h
    refine h1.mpr fun v ↦ ?_
    have hv : ⟪TauCeti.W1p.gradient (y : TauCeti.W1p volume Omega 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2)⟫_ℝ =
        ⟪-w, TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2)⟫_ℝ :=
      (real_inner_comm _ _).trans ((add_eq_zero_iff_eq_neg.mp (h v)).trans (h6 v).symm)
    exact (h2 v).trans (hv.trans ((h5 v).symm.trans (h4 v)))

private def dirichletGraphClosedSubmodule
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    ClosedSubmodule ℝ (WithLp 2 (TauCeti.W1p0 volume Omega 2 ×
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))) :=
  let L₂ := Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  let E := (WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p0 volume Omega 2)
    L₂).toContinuousLinearMap
  let G := TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL
  let T := (ContinuousLinearMap.fst ℝ (TauCeti.W1p0 volume Omega 2) L₂).comp E
  let S := (ContinuousLinearMap.snd ℝ (TauCeti.W1p0 volume Omega 2) L₂).comp E
  let F (v : TauCeti.W1p0 volume Omega 2) :
      WithLp 2 (TauCeti.W1p0 volume Omega 2 × L₂) →L[ℝ] ℝ :=
    ((innerSL ℝ (TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2))).comp
      (G.comp T)) + ((innerSL ℝ (TauCeti.W1p0.valueL v)).comp S)
  ⨅ v : TauCeti.W1p0 volume Omega 2, ⟨(F v).ker, (F v).isClosed_ker⟩

/-- Graph submodule `{(y, w) ∈ H₀¹(Ω) × L²(Ω) | -Δ y = -w weakly}` representing
`W = {y ∈ H₀¹(Ω) : Δ y ∈ L²(Ω)}` (line 1319). -/
def dirichletGraphSubmodule (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    Submodule ℝ (WithLp 2 (TauCeti.W1p0 volume Omega 2 ×
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))) :=
  (dirichletGraphClosedSubmodule Omega).toSubmodule

@[simp]
theorem mem_dirichletGraphSubmodule_iff {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {p : WithLp 2 (TauCeti.W1p0 volume Omega 2 ×
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))} :
    p ∈ dirichletGraphSubmodule Omega ↔
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0
        (-(WithLp.ofLp p).2) (WithLp.ofLp p).1 := by
  have h1 : p ∈ dirichletGraphSubmodule Omega ↔
      ∀ v : TauCeti.W1p0 volume Omega 2,
        ⟪TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2),
          TauCeti.W1p.gradient ((WithLp.ofLp p).1 : TauCeti.W1p volume Omega 2)⟫_ℝ +
          ⟪TauCeti.W1p0.valueL v, (WithLp.ofLp p).2⟫_ℝ = 0 := by
    change p ∈ dirichletGraphClosedSubmodule Omega ↔ _
    simp [dirichletGraphClosedSubmodule, ClosedSubmodule.mem_iInf]
  exact h1.trans (isWeakSolutionDirichlet_neg_iff_inner_eq_zero Omega _ _).symm

/-- Closedness of `dirichletGraphSubmodule Ω` inside `H₀¹(Ω) ×₂ L²(Ω)`. -/
theorem isClosed_dirichletGraphSubmodule (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsClosed (dirichletGraphSubmodule Omega : Set (WithLp 2 (TauCeti.W1p0 volume Omega 2 ×
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))))) :=
  (dirichletGraphClosedSubmodule Omega).isClosed

/-- Graph Hilbert space `W = {y ∈ H₀¹(Ω) : Δ y ∈ L²(Ω)}` (line 1319). -/
structure DirichletGraphSpace (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Type where
  /-- Underlying element in the closed graph submodule `dirichletGraphSubmodule Ω`. -/
  val : dirichletGraphSubmodule Omega

/-- Additive abelian group structure on `DirichletGraphSpace Ω`. -/
instance instAddCommGroupDirichletGraphSpace
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    AddCommGroup (DirichletGraphSpace Omega) where
  add w₁ w₂ := ⟨w₁.val + w₂.val⟩
  zero := ⟨0⟩
  neg w := ⟨-w.val⟩
  sub w₁ w₂ := ⟨w₁.val - w₂.val⟩
  nsmul k w := ⟨k • w.val⟩
  zsmul k w := ⟨k • w.val⟩
  add_assoc _ _ _ := congrArg DirichletGraphSpace.mk (add_assoc _ _ _)
  zero_add _ := congrArg DirichletGraphSpace.mk (zero_add _)
  add_zero _ := congrArg DirichletGraphSpace.mk (add_zero _)
  neg_add_cancel _ := congrArg DirichletGraphSpace.mk (neg_add_cancel _)
  add_comm _ _ := congrArg DirichletGraphSpace.mk (add_comm _ _)
  nsmul_zero _ := congrArg DirichletGraphSpace.mk (zero_smul _ _)
  nsmul_succ _ _ := congrArg DirichletGraphSpace.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg DirichletGraphSpace.mk (zero_smul _ _)
  zsmul_succ' k a := congrArg DirichletGraphSpace.mk (SubNegMonoid.zsmul_succ' k a.val)
  zsmul_neg' k a := congrArg DirichletGraphSpace.mk (SubNegMonoid.zsmul_neg' k a.val)
  sub_eq_add_neg _ _ := congrArg DirichletGraphSpace.mk (sub_eq_add_neg _ _)

/-- Normed abelian group structure on `DirichletGraphSpace Ω`. -/
instance instNormedAddCommGroupDirichletGraphSpace
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    NormedAddCommGroup (DirichletGraphSpace Omega) :=
  let e : DirichletGraphSpace Omega ≃+ dirichletGraphSubmodule Omega :=
    { toFun := DirichletGraphSpace.val
      invFun := DirichletGraphSpace.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  NormedAddCommGroup.induced (DirichletGraphSpace Omega) (dirichletGraphSubmodule Omega) e
    (AddEquiv.injective _)

/-- Scalar multiplication on `DirichletGraphSpace Ω`. -/
instance instSMulDirichletGraphSpace
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    SMul ℝ (DirichletGraphSpace Omega) :=
  ⟨fun c w ↦ ⟨c • w.val⟩⟩

/-- Inner product pairing on `DirichletGraphSpace Ω`. -/
instance instInnerDirichletGraphSpace
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    Inner ℝ (DirichletGraphSpace Omega) :=
  let _ : InnerProductSpace ℝ (dirichletGraphSubmodule Omega) :=
    let _ : InnerProductSpace ℝ (WithLp 2 (TauCeti.W1p0 volume Omega 2 ×
        Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))) :=
      WithLp.instProdInnerProductSpace
    Submodule.innerProductSpace (dirichletGraphSubmodule Omega)
  ⟨fun w₁ w₂ ↦ ⟪w₁.val, w₂.val⟫_ℝ⟩

/-- Inner product space structure on `DirichletGraphSpace Ω`. -/
instance instInnerProductSpaceDirichletGraphSpace
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    InnerProductSpace ℝ (DirichletGraphSpace Omega) :=
  let _ : InnerProductSpace ℝ (dirichletGraphSubmodule Omega) :=
    let _ : InnerProductSpace ℝ (WithLp 2 (TauCeti.W1p0 volume Omega 2 ×
        Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))) :=
      WithLp.instProdInnerProductSpace
    Submodule.innerProductSpace (dirichletGraphSubmodule Omega)
  { smul := fun c w ↦ ⟨c • w.val⟩
    one_smul := fun _ ↦ congrArg DirichletGraphSpace.mk (one_smul ℝ _)
    mul_smul := fun c₁ c₂ _ ↦ congrArg DirichletGraphSpace.mk (mul_smul c₁ c₂ _)
    smul_zero := fun c ↦ congrArg DirichletGraphSpace.mk (smul_zero c)
    smul_add := fun c _ _ ↦ congrArg DirichletGraphSpace.mk (smul_add c _ _)
    add_smul := fun c₁ c₂ _ ↦ congrArg DirichletGraphSpace.mk (add_smul c₁ c₂ _)
    zero_smul := fun _ ↦ congrArg DirichletGraphSpace.mk (zero_smul ℝ _)
    norm_smul_le := fun c w ↦ by
      change ‖c • w.val‖ ≤ ‖c‖ * ‖w.val‖
      exact norm_smul_le c w.val
    norm_sq_eq_re_inner := fun w ↦ by
      change ‖w.val‖ ^ 2 = RCLike.re ⟪w.val, w.val⟫_ℝ
      exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) w.val
    conj_inner_symm := fun w₁ w₂ ↦ by
      change starRingEnd ℝ ⟪w₂.val, w₁.val⟫_ℝ = ⟪w₁.val, w₂.val⟫_ℝ
      exact InnerProductSpace.conj_inner_symm (𝕜 := ℝ) w₁.val w₂.val
    add_left := fun w₁ w₂ w₃ ↦ by
      change ⟪w₁.val + w₂.val, w₃.val⟫_ℝ = ⟪w₁.val, w₃.val⟫_ℝ + ⟪w₂.val, w₃.val⟫_ℝ
      exact InnerProductSpace.add_left (𝕜 := ℝ) w₁.val w₂.val w₃.val
    smul_left := fun w₁ w₂ c ↦ by
      change ⟪c • w₁.val, w₂.val⟫_ℝ = starRingEnd ℝ c * ⟪w₁.val, w₂.val⟫_ℝ
      exact InnerProductSpace.smul_left (𝕜 := ℝ) w₁.val w₂.val c }

/-- Completeness of `DirichletGraphSpace Ω`. -/
instance instCompleteSpaceDirichletGraphSpace (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    CompleteSpace (DirichletGraphSpace Omega) :=
  have hisom : Isometry (DirichletGraphSpace.val :
      DirichletGraphSpace Omega → dirichletGraphSubmodule Omega) := fun _ _ ↦ rfl
  (hisom.isUniformInducing.completeSpace_congr fun v ↦ ⟨⟨v⟩, rfl⟩).mpr
    (isClosed_dirichletGraphSubmodule Omega).completeSpace_coe

/-- Underlying `H₀¹(Ω)` state component `y` of `w ∈ DirichletGraphSpace Ω`. -/
def dirichletGraphState (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (w : DirichletGraphSpace Omega) : TauCeti.W1p0 volume Omega 2 :=
  (WithLp.ofLp w.val.1).1

/-- Weak Laplacian component `Δ y ∈ L²(Ω)` of `w ∈ DirichletGraphSpace Ω`. -/
def dirichletGraphLap (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (w : DirichletGraphSpace Omega) :
    Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  (WithLp.ofLp w.val.1).2

/-- Extensionality for `DirichletGraphSpace Ω` via state and weak Laplacian components. -/
@[ext]
theorem DirichletGraphSpace.ext {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {w₁ w₂ : DirichletGraphSpace Omega}
    (hs : dirichletGraphState Omega w₁ = dirichletGraphState Omega w₂)
    (hl : dirichletGraphLap Omega w₁ = dirichletGraphLap Omega w₂) : w₁ = w₂ := by
  cases w₁ with | mk v₁ =>
  cases w₂ with | mk v₂ =>
  congr 1
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext hs hl))

private def dirichletGraphSubtypeL (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    DirichletGraphSpace Omega →L[ℝ] GraphAmbient Omega :=
  let e : DirichletGraphSpace Omega ≃ₗᵢ[ℝ] dirichletGraphSubmodule Omega :=
    { toFun := DirichletGraphSpace.val
      invFun := DirichletGraphSpace.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  (dirichletGraphSubmodule Omega).subtypeL.comp e.toLinearIsometry.toContinuousLinearMap

/-- Graph norm identity `‖w‖_W² = ‖y‖_{H¹(Ω)}² + ‖Δ y‖_{L²(Ω)}²` (line 1321). -/
theorem norm_sq_dirichletGraphSpace (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (w : DirichletGraphSpace Omega) :
    ‖w‖ ^ 2 =
      ‖(dirichletGraphState Omega w : TauCeti.W1p volume Omega 2)‖ ^ 2 +
        ‖dirichletGraphLap Omega w‖ ^ 2 := by
  let L₂ := Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  let wLp : GraphAmbient Omega := w.val.1
  have hw1 : ‖w‖ = ‖wLp‖ := rfl
  have hw2 : ‖(WithLp.ofLp wLp).1‖ = ‖((WithLp.ofLp wLp).1 : TauCeti.W1p volume Omega 2)‖ := rfl
  have hp := @WithLp.prod_norm_sq_eq_of_L2 (TauCeti.W1p0 volume Omega 2) L₂ _ _ wLp
  exact (congrArg (· ^ 2) hw1).trans
    (hp.trans (congrArg (· + ‖dirichletGraphLap Omega w‖ ^ 2) (congrArg (· ^ 2) hw2)))

/-- Continuous linear `L²(Ω)` state-value projection `w ↦ y` from `DirichletGraphSpace Ω`. -/
def dirichletGraphToL2 (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    DirichletGraphSpace Omega →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  let L₂ := Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  TauCeti.W1p0.valueL.comp
    ((ContinuousLinearMap.fst ℝ (TauCeti.W1p0 volume Omega 2) L₂).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p0 volume Omega 2)
        L₂).toContinuousLinearMap.comp (dirichletGraphSubtypeL Omega)))

@[simp]
theorem dirichletGraphToL2_apply (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (w : DirichletGraphSpace Omega) :
    dirichletGraphToL2 Omega w =
      TauCeti.W1p.value (dirichletGraphState Omega w : TauCeti.W1p volume Omega 2) :=
  TauCeti.W1p0.valueL_apply _

/-- Bounded inverse Dirichlet Laplacian `(-Δ)⁻¹ : L²(Ω) →L[ℝ] DirichletGraphSpace Ω` (line 1323).
-/
def invDirichletLaplacianGraph (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
      DirichletGraphSpace Omega :=
  let L₂ := Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  let M : L₂ →L[ℝ] GraphAmbient Omega :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p0 volume Omega 2)
      L₂).symm.toContinuousLinearMap.comp
        ((poissonWeakSolutionOp Omega hOmega_bdd).prod (-ContinuousLinearMap.id ℝ L₂))
  let N : L₂ →L[ℝ] dirichletGraphSubmodule Omega :=
    M.codRestrict (dirichletGraphSubmodule Omega) fun u ↦ by
      rw [mem_dirichletGraphSubmodule_iff]
      change TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (-(-u))
        (poissonWeakSolutionOp Omega hOmega_bdd u)
      rw [neg_neg]
      exact isWeakSolutionDirichlet_poissonWeakSolutionOp Omega hOmega_bdd u
  let e : DirichletGraphSpace Omega ≃ₗᵢ[ℝ] dirichletGraphSubmodule Omega :=
    { toFun := DirichletGraphSpace.val
      invFun := DirichletGraphSpace.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  e.symm.toLinearIsometry.toContinuousLinearMap.comp N

@[simp]
theorem dirichletGraphState_invDirichletLaplacianGraph
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    dirichletGraphState Omega (invDirichletLaplacianGraph Omega hOmega_bdd u) =
      poissonWeakSolutionOp Omega hOmega_bdd u := by
  rfl

@[simp]
theorem dirichletGraphLap_invDirichletLaplacianGraph
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    dirichletGraphLap Omega (invDirichletLaplacianGraph Omega hOmega_bdd u) = -u := by
  rfl

@[simp]
theorem dirichletGraphToL2_comp_invDirichletLaplacianGraph
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (dirichletGraphToL2 Omega).comp (invDirichletLaplacianGraph Omega hOmega_bdd) =
      poissonSolutionOp Omega hOmega_bdd := by
  ext1 u; simp

/-- Surjectivity `R((-Δ)⁻¹) = W` onto `DirichletGraphSpace Ω` (line 1324). -/
theorem surjective_invDirichletLaplacianGraph (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    Function.Surjective (invDirichletLaplacianGraph Omega hOmega_bdd) := fun w ↦ by
  refine ⟨-(dirichletGraphLap Omega w), DirichletGraphSpace.ext ?_ (neg_neg _)⟩
  rw [dirichletGraphState_invDirichletLaplacianGraph,
    poissonWeakSolutionOp_eq_weakSolutionDirichlet]
  exact (TauCeti.PDE.eq_weakSolutionDirichlet _ _
    (mem_dirichletGraphSubmodule_iff.mp w.val.2)).symm

/-- Full range `Set.range (invDirichletLaplacianGraph Ω hb) = Set.univ` (line 1324). -/
theorem range_invDirichletLaplacianGraph (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    Set.range (invDirichletLaplacianGraph Omega hOmega_bdd) = Set.univ :=
  (surjective_invDirichletLaplacianGraph Omega hOmega_bdd).range_eq

/-- Continuous linear embedding `DirichletGraphSpace Ω →L[ℝ] C(closure Ω, ℝ)` on bounded convex
planar domains `Ω ⊆ ℝ²` (line 1322). -/
def dirichletGraphToContinuous (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_conv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    DirichletGraphSpace Omega →L[ℝ] C(closure (Omega : Set (EuclideanSpace ℝ (Fin 2))), ℝ) :=
  let L₂ := Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))
  (poissonContinuousOp Omega hOmega_bdd hOmega_conv).comp
    (-(ContinuousLinearMap.snd ℝ (TauCeti.W1p0 volume Omega 2) L₂).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p0 volume Omega 2)
        L₂).toContinuousLinearMap.comp (dirichletGraphSubtypeL Omega)))

@[simp]
theorem dirichletGraphToContinuous_comp_invDirichletLaplacianGraph
    (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_conv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    (dirichletGraphToContinuous Omega hOmega_bdd hOmega_conv).comp
      (invDirichletLaplacianGraph Omega hOmega_bdd) =
      poissonContinuousOp Omega hOmega_bdd hOmega_conv := by
  have _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
  ext1 u
  have h2 : dirichletGraphLap (n := 1) Omega
      (invDirichletLaplacianGraph (n := 1) Omega hOmega_bdd u) = -u :=
    rfl
  change poissonContinuousOp Omega hOmega_bdd hOmega_conv
      (-(dirichletGraphLap (n := 1) Omega
        (invDirichletLaplacianGraph (n := 1) Omega hOmega_bdd u))) = _
  rw [h2, neg_neg]

/-- Injectivity of the embedding `dirichletGraphToContinuous` into `C(closure Ω, ℝ)`. -/
theorem injective_dirichletGraphToContinuous (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_conv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    Function.Injective (dirichletGraphToContinuous Omega hOmega_bdd hOmega_conv) := by
  have _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
  intro w₁ w₂ hw
  have hi := @surjective_invDirichletLaplacianGraph 1 Omega hOmega_bdd
  obtain ⟨u₁, hu₁⟩ := hi w₁
  obtain ⟨u₂, hu₂⟩ := hi w₂
  have hc1 : dirichletGraphToContinuous Omega hOmega_bdd hOmega_conv
      (invDirichletLaplacianGraph (n := 1) Omega hOmega_bdd u₁) =
      poissonContinuousOp Omega hOmega_bdd hOmega_conv u₁ :=
    DFunLike.congr_fun
      (dirichletGraphToContinuous_comp_invDirichletLaplacianGraph Omega hOmega_bdd hOmega_conv) u₁
  have hc2 : dirichletGraphToContinuous Omega hOmega_bdd hOmega_conv
      (invDirichletLaplacianGraph (n := 1) Omega hOmega_bdd u₂) =
      poissonContinuousOp Omega hOmega_bdd hOmega_conv u₂ :=
    DFunLike.congr_fun
      (dirichletGraphToContinuous_comp_invDirichletLaplacianGraph Omega hOmega_bdd hOmega_conv) u₂
  have hcont : poissonContinuousOp Omega hOmega_bdd hOmega_conv u₁ =
      poissonContinuousOp Omega hOmega_bdd hOmega_conv u₂ := by
    rw [← hu₁] at hw; rw [← hu₂] at hw
    exact hc1.symm.trans (hw.trans hc2)
  have hl2 : poissonSolutionOp (n := 1) Omega hOmega_bdd u₁ =
      poissonSolutionOp (n := 1) Omega hOmega_bdd u₂ := by
    have hcomp := continuousToL2Op_comp_poissonContinuousOp Omega hOmega_bdd hOmega_conv
    have h1 := (ContinuousLinearMap.comp_apply (continuousToL2Op (n := 1) Omega hOmega_bdd)
      (poissonContinuousOp Omega hOmega_bdd hOmega_conv) u₁).symm.trans
      (DFunLike.congr_fun hcomp u₁)
    have h2 := (ContinuousLinearMap.comp_apply (continuousToL2Op (n := 1) Omega hOmega_bdd)
      (poissonContinuousOp Omega hOmega_bdd hOmega_conv) u₂).symm.trans
      (DFunLike.congr_fun hcomp u₂)
    exact h1.symm.trans ((congrArg (continuousToL2Op (n := 1) Omega hOmega_bdd) hcont).trans h2)
  have hu := injective_poissonSolutionOp (n := 1) Omega hOmega_bdd hl2
  exact hu₁.symm.trans ((congrArg (invDirichletLaplacianGraph (n := 1) Omega hOmega_bdd) hu).trans
    hu₂)

/-- Graph-space state box `Y_{ad,3} = {y ∈ W : a(x) ≤ y(x) ≤ b(x) a.e. in Ω}` (line 1327). -/
def graphStateBoxSet (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (a b : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Set (DirichletGraphSpace Omega) :=
  dirichletGraphToL2 Omega ⁻¹'
    lpBoxSet (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) a b

/-- Closedness of `graphStateBoxSet Ω a b` in `DirichletGraphSpace Ω`. -/
theorem isClosed_graphStateBoxSet (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (a b : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : IsClosed (graphStateBoxSet Omega a b) :=
  (isClosed_lpBoxSet _ a b).preimage (dirichletGraphToL2 Omega).continuous

/-- Convexity of `graphStateBoxSet Ω a b` in `DirichletGraphSpace Ω`. -/
theorem convex_graphStateBoxSet (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (a b : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Convex ℝ (graphStateBoxSet Omega a b) :=
  (convex_lpBoxSet _ a b).linear_preimage (dirichletGraphToL2 Omega).toLinearMap

private lemma existsUnique_graphSpace_multiplier_abstract
    {U W H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (LW : U →L[ℝ] W) (ιW : W →L[ℝ] H) (yd : H) {α : ℝ} (hα : 0 < α)
    {Yad₃ : Set W} (hY_cl : IsClosed Yad₃) (hY_conv : Convex ℝ Yad₃)
    (hfeas : (LW ⁻¹' Yad₃).Nonempty) (hSurj : Function.Surjective LW) :
    let θW := ocpReducedObj LW ιW yd α
    ∃! uBar : U,
      IsModelGlobalMinimizer θW LW Yad₃ uBar ∧
      (∃! lamStar : W, IsEssentialLagrangeMultiplier θW LW Yad₃ uBar lamStar) ∧
      (∃! lamBar : W, IsProperLagrangeMultiplier θW LW Yad₃ uBar lamBar) ∧
      (∃! ℓStar : StrongDual ℝ W,
        (∀ v : U, ⟪gradient θW uBar, v⟫_ℝ + ℓStar (LW v) = 0) ∧
        (∀ ζ ∈ Yad₃, 0 ≤ -ℓStar (ζ - LW uBar))) := by
  let θW := ocpReducedObj LW ιW yd α
  obtain ⟨uBar, hMinW, huUniq⟩ :=
    existsUnique_isModelGlobalMinimizer hα hY_cl hY_conv hfeas
      (differentiable_ocpReducedObj LW ιW yd α) (isStronglyConvexGrad_ocpReducedObj LW ιW yd α)
  have hRangeTop : LinearMap.range LW.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hSurj
  have hRangeCl : IsClosed (LW.range : Set W) := by
    rw [SetLike.coe_set_eq.mpr hRangeTop]; exact isClosed_univ
  have hKerAdj : LinearMap.ker LW.adjoint.toLinearMap = ⊥ := by
    rw [← ContinuousLinearMap.orthogonal_range, hRangeTop, Submodule.top_orthogonal_eq_bot]
  obtain ⟨hdiff, hgrad⟩ :=
    differentiable_and_continuous_gradient_of_contDiff (contDiff_ocpReducedObj LW ιW yd α)
  obtain ⟨lamStar, hELM⟩ :=
    exists_isEssentialLagrangeMultiplier_of_isClosed_range hα hY_cl hY_conv hdiff hgrad
      (isStronglyConvexGrad_ocpReducedObj LW ιW yd α) hMinW hRangeCl
  have hProper : IsProperLagrangeMultiplier θW LW Yad₃ uBar lamStar := by
    obtain ⟨-, hstat, hdual⟩ := isEssentialLagrangeMultiplier_iff.mp hELM
    exact isProperLagrangeMultiplier_iff.mpr
      ⟨hstat, fun ζ hζ ↦ hdual ζ (subset_closure ⟨hζ, hSurj ζ⟩)⟩
  let Riesz := InnerProductSpace.toDual ℝ W
  have hDual_iff : ∀ ℓ : StrongDual ℝ W,
      ((∀ v : U, ⟪gradient θW uBar, v⟫_ℝ + ℓ (LW v) = 0) ∧
        (∀ ζ ∈ Yad₃, 0 ≤ -ℓ (ζ - LW uBar))) ↔
      IsProperLagrangeMultiplier θW LW Yad₃ uBar (Riesz.symm ℓ) := fun ℓ ↦ by
    rw [isProperLagrangeMultiplier_iff]
    have hinner : ∀ x : W, ⟪Riesz.symm ℓ, x⟫_ℝ = ℓ x := fun x ↦ by
      simp [Riesz]
    simp only [hinner]
  refine ⟨uBar, ⟨hMinW,
    ⟨lamStar, hELM, fun y hy ↦ isEssentialLagrangeMultiplier_unique hy hELM⟩,
    ⟨lamStar, hProper,
      fun y hy ↦ isProperLagrangeMultiplier_unique_of_ker_adjoint_eq_bot hKerAdj hy hProper⟩,
    ⟨Riesz lamStar, (hDual_iff (Riesz lamStar)).mpr (by simpa [Riesz] using hProper),
      fun ℓ hℓ ↦ Riesz.symm.injective (by
        simpa [Riesz] using isProperLagrangeMultiplier_unique_of_ker_adjoint_eq_bot hKerAdj
          ((hDual_iff ℓ).mp hℓ) hProper)⟩⟩,
    fun u hu ↦ huUniq u hu.1⟩

/-- Remark 5.1 graph-space coincidence and multiplier theorem (lines 1317–1329): on bounded open
`Ω ⊆ ℝ^{n+1}` with `α > 0`, `yd ∈ L²(Ω)`, and feasible `(a, b)`, `Y_{ad,3}` shares the same unique
optimal control `uBar` as `Y_{ad,2}` and admits a unique essential/proper multiplier in `W` and a
unique dual multiplier `ℓStar ∈ StrongDual ℝ W` (`W'`). -/
theorem elliptic_ocp_graphSpace_coincides_and_existsUnique_multiplier
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (yd : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {α : ℝ} (hα : 0 < α) (a b : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hfeas : (poissonSolutionOp Omega hOmega_bdd ⁻¹'
      lpBoxSet (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) a b).Nonempty) :
    let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
    let LW := invDirichletLaplacianGraph Omega hOmega_bdd; let ιW := dirichletGraphToL2 Omega
    let L₂ := poissonSolutionOp Omega hOmega_bdd
    let idU : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := .id ℝ (Lp ℝ 2 μ)
    let Yad₃ := graphStateBoxSet Omega a b; let Yad₂ := lpBoxSet μ a b
    let θW := ocpReducedObj LW ιW yd α; let θ₂ := ocpReducedObj L₂ idU yd α
    ∃! uBar : Lp ℝ 2 μ,
      IsModelGlobalMinimizer θW LW Yad₃ uBar ∧ IsModelGlobalMinimizer θ₂ L₂ Yad₂ uBar ∧
      (∃! lamStar : DirichletGraphSpace Omega,
        IsEssentialLagrangeMultiplier θW LW Yad₃ uBar lamStar) ∧
      (∃! lamBar : DirichletGraphSpace Omega,
        IsProperLagrangeMultiplier θW LW Yad₃ uBar lamBar) ∧
      (∃! ℓStar : StrongDual ℝ (DirichletGraphSpace Omega),
        (∀ v : Lp ℝ 2 μ, ⟪gradient θW uBar, v⟫_ℝ + ℓStar (LW v) = 0) ∧
        (∀ ζ ∈ Yad₃, 0 ≤ -ℓStar (ζ - LW uBar))) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  let LW := invDirichletLaplacianGraph Omega hOmega_bdd; let ιW := dirichletGraphToL2 Omega
  let L₂ := poissonSolutionOp Omega hOmega_bdd
  let idU : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := .id ℝ (Lp ℝ 2 μ)
  let Yad₃ := graphStateBoxSet Omega a b; let Yad₂ := lpBoxSet μ a b
  let θW := ocpReducedObj LW ιW yd α; let θ₂ := ocpReducedObj L₂ idU yd α
  have hcomp_apply : ∀ u, ιW (LW u) = L₂ u := fun u ↦
    (ContinuousLinearMap.comp_apply (dirichletGraphToL2 Omega)
      (invDirichletLaplacianGraph Omega hOmega_bdd) u).symm.trans
      (DFunLike.congr_fun
        (dirichletGraphToL2_comp_invDirichletLaplacianGraph Omega hOmega_bdd) u)
  have hθ_eq : θW = θ₂ := funext fun u ↦ by
    have h1 := ocpReducedObj_apply LW ιW yd α u
    have h2 := ocpReducedObj_apply L₂ idU yd α u
    have h3 : (1 / 2 : ℝ) * ‖ιW (LW u) - yd‖ ^ 2 + (α / 2) * ‖u‖ ^ 2 =
        (1 / 2 : ℝ) * ‖idU (L₂ u) - yd‖ ^ 2 + (α / 2) * ‖u‖ ^ 2 := by
      rw [hcomp_apply u, ContinuousLinearMap.id_apply]
    exact h1.trans (h3.trans h2.symm)
  have hmem_iff : ∀ u, LW u ∈ Yad₃ ↔ L₂ u ∈ Yad₂ := fun u ↦ by
    change ιW (LW u) ∈ Yad₂ ↔ L₂ u ∈ Yad₂; rw [hcomp_apply u]
  have hMin_iff : ∀ u, IsModelGlobalMinimizer θW LW Yad₃ u ↔ IsModelGlobalMinimizer θ₂ L₂ Yad₂ u :=
    fun u ↦ by
      rw [isModelGlobalMinimizer_iff, isModelGlobalMinimizer_iff, hθ_eq]
      simp only [hmem_iff]
  obtain ⟨u₀, hu₀⟩ := hfeas
  have hfeasW : (LW ⁻¹' Yad₃).Nonempty := ⟨u₀, (hmem_iff u₀).mpr hu₀⟩
  obtain ⟨uBar, ⟨hMinW, hELM, hProp, hDual⟩, huUniq⟩ :=
    existsUnique_graphSpace_multiplier_abstract LW ιW yd hα
      (isClosed_graphStateBoxSet Omega a b) (convex_graphStateBoxSet Omega a b) hfeasW
      (surjective_invDirichletLaplacianGraph Omega hOmega_bdd)
  exact ⟨uBar, ⟨hMinW, (hMin_iff uBar).mp hMinW, hELM, hProp, hDual⟩,
    fun u hu ↦ huUniq u ⟨hu.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩⟩

private lemma unique_ocp_l2_min {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (L : U →L[ℝ] U) (yd : U) {α : ℝ} (hα : 0 < α) {Yad : Set U}
    (hY_cl : IsClosed Yad) (hY_conv : Convex ℝ Yad) (hfeas : (L ⁻¹' Yad).Nonempty)
    {u₁ u₂ : U}
    (h₁ : IsModelGlobalMinimizer (ocpReducedObj L (.id ℝ U) yd α) L Yad u₁)
    (h₂ : IsModelGlobalMinimizer (ocpReducedObj L (.id ℝ U) yd α) L Yad u₂) : u₁ = u₂ :=
  (existsUnique_isModelGlobalMinimizer hα hY_cl hY_conv hfeas
    (differentiable_ocpReducedObj L (.id ℝ U) yd α)
    (isStronglyConvexGrad_ocpReducedObj L (.id ℝ U) yd α)).unique h₁ h₂

/-- Full three-space synthesis on bounded convex planar domains `Ω ⊆ ℝ²` (lines 1265–1279,
1317–1329): `Y_{ad,1} ⊆ C(closure Ω)`, `Y_{ad,2} ⊆ L²(Ω)`, and `Y_{ad,3} ⊆ W` share the same unique
optimal control `uBar`, with `dirichletGraphToContinuous (LW uBar) ∈ Y_{ad,1}` and unique multiplier
`ℓStar ∈ StrongDual ℝ W`. -/
theorem elliptic_ocp_three_spaces_coincide_convex2D
    (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_conv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (yd : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    {α : ℝ} (hα : 0 < α) (a b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hfeas : (poissonSolutionOp (n := 1) Omega hOmega_bdd ⁻¹'
      lpBoxSet (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) a b).Nonempty) :
    let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
    let LW := invDirichletLaplacianGraph (n := 1) Omega hOmega_bdd
    let ιW := dirichletGraphToL2 (n := 1) Omega
    let ιWC := dirichletGraphToContinuous Omega hOmega_bdd hOmega_conv
    let L₂ := poissonSolutionOp (n := 1) Omega hOmega_bdd
    let L₁ := poissonContinuousOp Omega hOmega_bdd hOmega_conv
    let ι₁ := continuousToL2Op (n := 1) Omega hOmega_bdd
    let idU : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := .id ℝ (Lp ℝ 2 μ)
    ∃! uBar : Lp ℝ 2 μ,
      IsModelGlobalMinimizer (ocpReducedObj LW ιW yd α) LW
        (graphStateBoxSet (n := 1) Omega a b) uBar ∧
      IsModelGlobalMinimizer (ocpReducedObj L₂ idU yd α) L₂ (lpBoxSet μ a b) uBar ∧
      ιWC (LW uBar) ∈ continuousStateBoxSet (n := 1) Omega a b ∧
      (∀ u : Lp ℝ 2 μ, L₁ u ∈ continuousStateBoxSet (n := 1) Omega a b →
        ocpCost ι₁ yd α (L₁ uBar) uBar ≤ ocpCost ι₁ yd α (L₁ u) u) ∧
      (∃! ℓStar : StrongDual ℝ (DirichletGraphSpace (n := 1) Omega),
        (∀ v : Lp ℝ 2 μ, ⟪gradient (ocpReducedObj LW ιW yd α) uBar, v⟫_ℝ + ℓStar (LW v) = 0) ∧
        (∀ ζ ∈ graphStateBoxSet (n := 1) Omega a b, 0 ≤ -ℓStar (ζ - LW uBar))) := by
  have _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
  obtain ⟨uBar, ⟨hMW, hM₂, -, -, hDual⟩, -⟩ :=
    elliptic_ocp_graphSpace_coincides_and_existsUnique_multiplier (n := 1)
      Omega hOmega_bdd yd hα a b hfeas
  obtain ⟨uBar', ⟨hM₂', hY₁, hOpt₁, -, -⟩, -⟩ :=
    elliptic_ocp_minimizer_coincides_continuous_and_l2 Omega hOmega_bdd hOmega_conv yd hα a b hfeas
  have heq : uBar' = uBar :=
    unique_ocp_l2_min (poissonSolutionOp (n := 1) Omega hOmega_bdd) yd hα
      (isClosed_lpBoxSet _ a b) (convex_lpBoxSet _ a b) hfeas hM₂' hM₂
  subst heq
  have hY₁' : dirichletGraphToContinuous Omega hOmega_bdd hOmega_conv
      (invDirichletLaplacianGraph (n := 1) Omega hOmega_bdd uBar') ∈
      continuousStateBoxSet (n := 1) Omega a b := by
    have hcomp := dirichletGraphToContinuous_comp_invDirichletLaplacianGraph
      Omega hOmega_bdd hOmega_conv
    have happ := (ContinuousLinearMap.comp_apply
      (dirichletGraphToContinuous Omega hOmega_bdd hOmega_conv)
      (invDirichletLaplacianGraph (n := 1) Omega hOmega_bdd) uBar').symm.trans
      (DFunLike.congr_fun hcomp uBar')
    exact happ ▸ hY₁
  refine ⟨uBar', ⟨hMW, hM₂, hY₁', hOpt₁, hDual⟩, fun u hu ↦ ?_⟩
  exact unique_ocp_l2_min (poissonSolutionOp (n := 1) Omega hOmega_bdd) yd hα
    (isClosed_lpBoxSet _ a b) (convex_lpBoxSet _ a b) hfeas hu.2.1 hM₂

end DirichletGraphSpace

end

end

end Papers.arxiv_2306_03261
