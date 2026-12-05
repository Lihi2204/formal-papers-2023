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

public import «Papers».arxiv_2306_03261.OptimalControl
public import TauCeti.Analysis.PDE.Spectrum.Basic
import «Papers».arxiv_2306_03261.StrongConvexity
import TauCeti.Analysis.InnerProductSpace.Schmidt

/-!
# Dirichlet Poisson Solution Operator and `L²(Ω)` Control-Only Optimal Control

Dirichlet Poisson weak-solution operator `(-Δ)⁻¹ : L²(Ω) →L[ℝ] H₀¹(Ω)` and `L²(Ω)` solution
operator `poissonSolutionOp : L²(Ω) →L[ℝ] L²(Ω)` on nonempty bounded open domains `Ω ⊆ ℝ^{n+1}`,
establishing compactness, self-adjointness, injectivity, dense non-closed range (`1 ∉ R((-Δ)⁻¹)`),
stacked adjoint identity, empty interior of `L^∞`-bounded `L²(Ω)` state boxes `Y_{ad,2}`, and
existence and uniqueness of proper, essential, and stacked multipliers under pointwise `L²(Ω)` box
control constraints.

## Main declarations

- `Papers.arxiv_2306_03261.poissonWeakSolutionOp`,
  `poissonWeakSolutionOp_eq_weakSolutionDirichlet`,
  `isWeakSolutionDirichlet_poissonWeakSolutionOp`: weak Dirichlet Poisson solution map into
  `TauCeti.W1p0 volume Omega 2`.
- `Papers.arxiv_2306_03261.poissonSolutionOp`, `poissonSolutionOp_apply`,
  `isCompactOperator_poissonSolutionOp`, `adjoint_poissonSolutionOp`,
  `adjoint_ocpConstraintOp_poissonSolutionOp`: compact self-adjoint `L²(Ω)` Poisson operator and
  stacked adjoint formula.
- `Papers.arxiv_2306_03261.injective_poissonSolutionOp`, `ker_poissonSolutionOp_eq_bot`,
  `denseRange_poissonSolutionOp`, `const_one_notMem_range_poissonSolutionOp`,
  `not_isClosed_range_poissonSolutionOp`: dense non-closed range of `(-Δ)⁻¹` on `L²(Ω)`.
- `Papers.arxiv_2306_03261.interior_lpBoxSet_restrict_eq_empty`,
  `interior_lpBoxSet_restrict_eq_empty_lower`: empty interior of `Y_{ad,2}` in `L²(Ω)`.
- `Papers.arxiv_2306_03261.existsUnique_multiplier_poisson_control_only`: control-only unique
  optimal control and proper/essential/stacked Lagrange multipliers.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`), commented-out Section 5.1–5.2 (`sec:OCP`, formalized
  extension from commented-out manuscript material; see `README.md#formalization-notes` regarding
  stacked `Su = (Lu, u)`).
-/

namespace Papers.arxiv_2306_03261

open Filter Topology TopologicalSpace InnerProductSpace Set MeasureTheory
open scoped ENNReal NNReal

public section

noncomputable section

section PoissonSolutionOperator

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

variable {n : ℕ}

private lemma poissonCoeffMemLp (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
      ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  (TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded hb).choose

private lemma poissonEnergyCoercive (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    IsCoercive (TauCeti.PDE.energyFormH1L0 (poissonCoeffMemLp Omega hb)) :=
  (TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded hb).choose_spec

/-- Continuous linear weak-solution operator `u ↦ (-Δ)⁻¹ u` from `L²(Ω)` into `H₀¹(Ω)`. -/
def poissonWeakSolutionOp (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
      TauCeti.W1p0 volume Omega 2 :=
  (poissonEnergyCoercive Omega hOmega_bdd).formSolutionMap TauCeti.W1p0.valueL

/-- Identification of `poissonWeakSolutionOp` with `TauCeti.PDE.weakSolutionDirichlet`. -/
theorem poissonWeakSolutionOp_eq_weakSolutionDirichlet
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    poissonWeakSolutionOp Omega hOmega_bdd f =
      TauCeti.PDE.weakSolutionDirichlet
        (TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded hOmega_bdd).choose
        (TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded hOmega_bdd).choose_spec f :=
  TauCeti.PDE.formSolutionMap_valueL_eq_weakSolutionDirichlet _ _ f

/-- `poissonWeakSolutionOp Ω hb f` is the weak Dirichlet solution of `-Δ y = f`. -/
theorem isWeakSolutionDirichlet_poissonWeakSolutionOp
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f
      (poissonWeakSolutionOp Omega hOmega_bdd f) := by
  rw [poissonWeakSolutionOp_eq_weakSolutionDirichlet]
  exact TauCeti.PDE.isWeakSolutionDirichlet_weakSolutionDirichlet _ _ f

/-- Canonical Dirichlet Poisson solution operator `(-Δ)⁻¹ : L²(Ω) →L[ℝ] L²(Ω)` on bounded `Ω`. -/
def poissonSolutionOp (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  TauCeti.PDE.dirichletSolutionOperator (poissonCoeffMemLp Omega hOmega_bdd)
    (poissonEnergyCoercive Omega hOmega_bdd)

@[simp]
theorem poissonSolutionOp_apply (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    poissonSolutionOp Omega hOmega_bdd f =
      TauCeti.W1p.value
        (poissonWeakSolutionOp Omega hOmega_bdd f : TauCeti.W1p volume Omega 2) := by
  refine (TauCeti.PDE.dirichletSolutionOperator_apply _ _ f).trans ?_
  exact congrArg (fun (w : TauCeti.W1p0 volume Omega 2) ↦
    TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2))
    (poissonWeakSolutionOp_eq_weakSolutionDirichlet Omega hOmega_bdd f).symm

/-- Compactness of `poissonSolutionOp Ω` on any bounded open `Ω ⊆ ℝ^{n+1}`. -/
theorem isCompactOperator_poissonSolutionOp (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    IsCompactOperator (poissonSolutionOp Omega hOmega_bdd) :=
  TauCeti.PDE.isCompactOperator_dirichletSolutionOperator _ _ hOmega_bdd

/-- Self-adjointness `(poissonSolutionOp Ω)* = poissonSolutionOp Ω` on `L²(Ω)`. -/
theorem adjoint_poissonSolutionOp (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (poissonSolutionOp Omega hOmega_bdd).adjoint = poissonSolutionOp Omega hOmega_bdd := by
  have hsymm : LinearMap.IsSymmetric ((poissonSolutionOp Omega hOmega_bdd).toLinearMap) :=
    TauCeti.PDE.isSymmetric_dirichletSolutionOperator (poissonCoeffMemLp Omega hOmega_bdd)
      (poissonEnergyCoercive Omega hOmega_bdd) fun u v ↦ by
        rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner (ι := Fin (n + 1)),
          TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner (ι := Fin (n + 1)), real_inner_comm]
  exact ContinuousLinearMap.ext fun u ↦ ext_inner_left ℝ fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]; exact hsymm v u

/-- Stacked adjoint formula `(ocpConstraintOp ((-Δ)⁻¹))* (z, w) = (-Δ)⁻¹ z + w` (line 1313). -/
theorem adjoint_ocpConstraintOp_poissonSolutionOp (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (z w : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    (ocpConstraintOp (poissonSolutionOp Omega hOmega_bdd)).adjoint (WithLp.toLp 2 (z, w)) =
      poissonSolutionOp Omega hOmega_bdd z + w := by
  rw [adjoint_ocpConstraintOp, adjoint_poissonSolutionOp]

private lemma inner_value_eq_setIntegral_comm {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (v : TauCeti.W1p0 volume Omega 2) :
    ∫ x in (Omega : Set _), f x * TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x =
      ⟪f, TauCeti.W1p0.valueL v⟫_ℝ := by
  rw [TauCeti.W1p0.valueL_apply, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm])

/-- Injectivity of `poissonSolutionOp` on `L²(Ω)`. -/
theorem injective_poissonSolutionOp (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    Function.Injective (poissonSolutionOp Omega hOmega_bdd) := by
  intro f₁ f₂ hfg
  let f := f₁ - f₂
  have hf0 : poissonSolutionOp Omega hOmega_bdd f = 0 := by dsimp [f]; rw [map_sub, hfg, sub_self]
  have hu0 : poissonWeakSolutionOp Omega hOmega_bdd f = 0 := by
    apply Subtype.ext
    apply TauCeti.W1p.ext_value
    change TauCeti.W1p.value
        (poissonWeakSolutionOp Omega hOmega_bdd f : TauCeti.W1p volume Omega 2) =
      TauCeti.W1p.value (0 : TauCeti.W1p volume Omega 2)
    rw [← poissonSolutionOp_apply, hf0, ← TauCeti.W1p.valueL_apply, map_zero]
  have hsol := isWeakSolutionDirichlet_poissonWeakSolutionOp Omega hOmega_bdd f
  have hmem : ∀ v : TauCeti.W1p0 volume Omega 2, ⟪f, TauCeti.W1p0.valueL v⟫_ℝ = 0 := fun v ↦ by
    have hv := (TauCeti.PDE.isWeakSolutionDirichlet_iff f _).mp hsol v
    rw [hu0] at hv
    have h0 : ((0 : TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2) = 0 := rfl
    rw [h0, TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner (ι := Fin (n + 1)),
      ← TauCeti.W1p.gradientL_apply, map_zero, inner_zero_left,
      inner_value_eq_setIntegral_comm] at hv
    exact hv.symm
  have hsub_orth : f ∈ (LinearMap.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega)
      (p := 2)).toLinearMap)ᗮ := by
    rintro _ ⟨v, rfl⟩; exact (real_inner_comm f _).trans (hmem v)
  have horth_top : (LinearMap.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega)
      (p := 2)).toLinearMap)ᗮ = ⊥ := by
    rw [← Submodule.topologicalClosure_eq_top_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
    exact TauCeti.W1p0.denseRange_valueL_two
  rw [horth_top, Submodule.mem_bot] at hsub_orth
  exact sub_eq_zero.mp hsub_orth

/-- Trivial kernel `ker (poissonSolutionOp Ω) = ⊥` in `L²(Ω)`. -/
theorem ker_poissonSolutionOp_eq_bot (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    LinearMap.ker (poissonSolutionOp Omega hOmega_bdd).toLinearMap = ⊥ :=
  LinearMap.ker_eq_bot.mpr (injective_poissonSolutionOp Omega hOmega_bdd)

/-- Dense range of `poissonSolutionOp` in `L²(Ω)`. -/
theorem denseRange_poissonSolutionOp (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    DenseRange (poissonSolutionOp Omega hOmega_bdd) := by
  rw [denseRange_iff_closure_range]
  have htop : (poissonSolutionOp Omega hOmega_bdd).range.topologicalClosure = ⊤ :=
    (range_topologicalClosure_eq_top_iff_ker_adjoint_eq_bot _).mpr <| by
      rw [adjoint_poissonSolutionOp]; exact ker_poissonSolutionOp_eq_bot Omega hOmega_bdd
  have hcoe : Set.range (poissonSolutionOp Omega hOmega_bdd) =
      ((poissonSolutionOp Omega hOmega_bdd).range : Set _) := rfl
  rw [hcoe, ← Submodule.topologicalClosure_coe, htop]; rfl

/-- On any nonempty bounded open `Ω`, `1 ∈ L²(Ω)` is not in `range (poissonSolutionOp Ω)`. -/
theorem const_one_notMem_range_poissonSolutionOp (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    [IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))] :
    Lp.const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) (1 : ℝ) ∉
      (poissonSolutionOp Omega hOmega_bdd).range := by
  rintro ⟨f, hf⟩
  let u := poissonWeakSolutionOp Omega hOmega_bdd f
  have hval_u : TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) =
      Lp.const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) (1 : ℝ) :=
    (poissonSolutionOp_apply Omega hOmega_bdd f).symm.trans hf
  have hu_const : (u : TauCeti.W1p volume Omega 2) = TauCeti.W1p.const 1 :=
    TauCeti.W1p.ext_value (hval_u.trans (TauCeti.W1p.value_const 1).symm)
  have hsol := isWeakSolutionDirichlet_poissonWeakSolutionOp Omega hOmega_bdd f
  have hmem : ∀ v : TauCeti.W1p0 volume Omega 2, ⟪f, TauCeti.W1p0.valueL v⟫_ℝ = 0 := fun v ↦ by
    have hv := (TauCeti.PDE.isWeakSolutionDirichlet_iff f _).mp hsol v
    rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner (ι := Fin (n + 1)),
      hu_const, TauCeti.W1p.gradient_const, inner_zero_left,
      inner_value_eq_setIntegral_comm] at hv
    exact hv.symm
  have hsub_orth : f ∈ (LinearMap.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega)
      (p := 2)).toLinearMap)ᗮ := by
    rintro _ ⟨v, rfl⟩; exact (real_inner_comm f _).trans (hmem v)
  have horth_top : (LinearMap.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega)
      (p := 2)).toLinearMap)ᗮ = ⊥ := by
    rw [← Submodule.topologicalClosure_eq_top_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
    exact TauCeti.W1p0.denseRange_valueL_two
  rw [horth_top, Submodule.mem_bot] at hsub_orth
  have hc0 : Lp.const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (1 : ℝ) = 0 := by rw [← hf, hsub_orth, map_zero]
  have hc_ae := (Lp.coeFn_const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (1 : ℝ)).symm.trans (hc0 ▸ Lp.coeFn_zero ℝ 2 _)
  have hnull : volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
    rw [← Measure.restrict_apply_univ]
    exact measure_mono_null (fun x _ ↦ one_ne_zero) (ae_iff.mp hc_ae)
  exact Omega.isOpen.measure_ne_zero volume hOmega_ne hnull

/-- Non-closedness of `range (poissonSolutionOp Ω)` in `L²(Ω)` on nonempty bounded open `Ω`. -/
theorem not_isClosed_range_poissonSolutionOp (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ¬ IsClosed ((poissonSolutionOp Omega hOmega_bdd).range :
      Set (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))) := by
  let _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.mpr hOmega_bdd.measure_lt_top.ne
  intro hcl
  have htop : (poissonSolutionOp Omega hOmega_bdd).range = ⊤ := by
    rw [← hcl.submodule_topologicalClosure_eq]
    exact (range_topologicalClosure_eq_top_iff_ker_adjoint_eq_bot _).mpr <| by
      rw [adjoint_poissonSolutionOp]; exact ker_poissonSolutionOp_eq_bot Omega hOmega_bdd
  exact const_one_notMem_range_poissonSolutionOp Omega hOmega_ne hOmega_bdd
    (htop ▸ Submodule.mem_top)

/-- Empty interior of `Y_{ad,2} = lpBoxSet (volume.restrict Ω) a b` when `b ∈ L^∞(Ω)`
(line 1284). -/
theorem interior_lpBoxSet_restrict_eq_empty (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    (a : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) {b : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hb : MemLp b ∞ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    interior (lpBoxSet (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) a b) =
      ∅ := by
  have hAtom : IsAtomless (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
    isAtomless_iff_nullSingletonClass.mpr inferInstance
  have _ : IsAtomless (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    hAtom.restrict Omega.isOpen.measurableSet
  have _ : NeZero (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    ⟨fun hzero ↦ ((Omega.isOpen.measure_pos volume hOmega_ne).ne') <| by
      simpa using congrArg (fun m ↦ m Set.univ) hzero⟩
  exact interior_lpBoxSet_eq_empty_of_isAtomless_memLp_upper a hb

/-- Empty interior of `Y_{ad,2} = lpBoxSet (volume.restrict Ω) a b` when `a ∈ L^∞(Ω)`
(line 1284). -/
theorem interior_lpBoxSet_restrict_eq_empty_lower (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (ha : MemLp a ∞ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (b : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    interior (lpBoxSet (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) a b) =
      ∅ := by
  have hAtom : IsAtomless (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
    isAtomless_iff_nullSingletonClass.mpr inferInstance
  have _ : IsAtomless (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    hAtom.restrict Omega.isOpen.measurableSet
  have _ : NeZero (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    ⟨fun hzero ↦ ((Omega.isOpen.measure_pos volume hOmega_ne).ne') <| by
      simpa using congrArg (fun m ↦ m Set.univ) hzero⟩
  exact interior_lpBoxSet_eq_empty_of_isAtomless_memLp_lower ha b

/-- Control-only `L²(Ω)` box multiplier existence and uniqueness for `poissonSolutionOp`
(line 1315). -/
theorem existsUnique_multiplier_poisson_control_only
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (yd : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {α : ℝ} (hα : 0 < α) (ua ub : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hfeas : (lpBoxSet (volume.restrict (Omega : Set _)) ua ub).Nonempty) :
    let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
    let L := poissonSolutionOp Omega hOmega_bdd
    let idU : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := .id ℝ (Lp ℝ 2 μ)
    let θ := ocpReducedObj L idU yd α
    ∃! uStar : Lp ℝ 2 μ,
      IsModelGlobalMinimizer θ idU (lpBoxSet μ ua ub) uStar ∧
      (∃! lamBar : Lp ℝ 2 μ, IsProperLagrangeMultiplier θ idU (lpBoxSet μ ua ub) uStar lamBar) ∧
      (∃! lamStar : Lp ℝ 2 μ,
        IsEssentialLagrangeMultiplier θ idU (lpBoxSet μ ua ub) uStar lamStar) ∧
      (∃! pBar : WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 μ),
        IsProperLagrangeMultiplier θ (ocpConstraintOp L)
          (ocpConstraintSet Set.univ (lpBoxSet μ ua ub)) uStar pBar) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  let L := poissonSolutionOp Omega hOmega_bdd
  let idU : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := .id ℝ (Lp ℝ 2 μ)
  obtain ⟨uStar, ⟨huMin, hProp, hELM⟩, huUniq⟩ :=
    existsUnique_multiplier_lpBox_control_only μ L idU yd hα ua ub hfeas
  obtain ⟨uStar', ⟨-, hStack⟩, huUniq'⟩ :=
    existsUnique_stacked_proper_multiplier_lpBox_control_only μ L idU yd hα ua ub hfeas
  have heq : uStar' = uStar := by
    obtain ⟨lamBar, hP, hPU⟩ := hProp
    refine (huUniq' uStar ⟨by simpa [isModelGlobalMinimizer_iff] using huMin,
      ⟨WithLp.toLp 2 (0, lamBar),
        (isProperLagrangeMultiplier_ocpConstraintOp_controlOnly_iff L idU yd α hfeas
          uStar 0 lamBar).mpr ⟨rfl, hP⟩, fun p hp ↦ ?_⟩⟩).symm
    obtain ⟨hp1, hp2⟩ := (isProperLagrangeMultiplier_ocpConstraintOp_controlOnly_iff L idU yd α
      hfeas uStar (WithLp.ofLp p).1 (WithLp.ofLp p).2).mp hp
    exact WithLp.ofLp_injective 2 (Prod.ext hp1 (hPU _ hp2))
  subst heq
  exact ⟨uStar', ⟨huMin, hProp, hELM, hStack⟩, fun u ⟨h1, h2, h3, _⟩ ↦ huUniq u ⟨h1, h2, h3⟩⟩

end PoissonSolutionOperator

end

end

end Papers.arxiv_2306_03261
