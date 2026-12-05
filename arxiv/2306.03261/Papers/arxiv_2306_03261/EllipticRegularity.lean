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

public import «Papers».arxiv_2306_03261.PoissonOperator
public import PaperLib.Analysis.EllipticBoundaryContinuity.ContinuousRepresentative
public import Mathlib.Topology.ContinuousMap.Compact
import «Papers».arxiv_2306_03261.StrongConvexity
import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundaryContinuity.ExteriorDensity
import PaperLib.Analysis.EllipticBoundaryContinuity.StampacchiaRegularity.HolderContinuity

/-!
# Elliptic Boundary Regularity and State-Constraint Space Coincidence

Continuous boundary regularity `(-Δ)⁻¹ : L²(Ω) →L[ℝ] C(closure Ω, ℝ)` (`poissonContinuousOp`) on
bounded convex planar domains `Ω ⊆ ℝ²`, canonical continuous-to-`L²` embedding `continuousToL2Op`,
properties of the continuous state box `Y_{ad,1} ⊆ C(closure Ω, ℝ)`, and solution and
optimal-value coincidence between the `Y_{ad,1} ⊆ C(closure Ω, ℝ)` and `Y_{ad,2} ⊆ L²(Ω)`
optimal control formulations.

## Main declarations

- `Papers.arxiv_2306_03261.existsUnique_continuousRepresentative_poisson`: uniform
  `C(closure Ω)` regularity and estimate for the 2D Dirichlet Poisson problem on bounded convex
  planar domains.
- `Papers.arxiv_2306_03261.poissonContinuousOp`: continuous linear Poisson solution operator
  `L²(Ω) →L[ℝ] C(closure Ω, ℝ)`.
- `Papers.arxiv_2306_03261.continuousToL2Op`, `continuousToL2Op_coeFn_ae`,
  `continuousToL2Op_comp_poissonContinuousOp`: restriction embedding `C(closure Ω, ℝ) →L[ℝ] L²(Ω)`
  factoring `poissonSolutionOp`.
- `Papers.arxiv_2306_03261.continuousStateBoxSet`,
  `mem_continuousStateBoxSet_iff_continuousToL2Op_mem`, `convex_continuousStateBoxSet`,
  `isClosed_continuousStateBoxSet`, `poissonContinuousOp_mem_continuousStateBoxSet_iff`: the
  continuous state box `Y_{ad,1}`.
- `Papers.arxiv_2306_03261.elliptic_ocp_minimizer_coincides_continuous_and_l2`: coincidence of
  the unique optimal control, state, and optimal value between `Y_{ad,1}` and `Y_{ad,2}`.

## Source correspondence

- `KKT_Tan.tex` (`arXiv:2306.03261v2`), commented-out Section 5.1 (`sec:OCP`, formalized
  extension from commented-out manuscript material).
-/

namespace Papers.arxiv_2306_03261

open Filter Topology TopologicalSpace InnerProductSpace Set MeasureTheory
open scoped ENNReal NNReal

public section

noncomputable section

section ConvexPlanarRegularity

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private def finTwoProdLinearIsometryEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) where
  toFun x := WithLp.toLp 2 (x 0, EuclideanSpace.single (0 : Fin 1) (x 1))
  map_add' x y := WithLp.ofLp_injective 2 (Prod.ext (by simp) (by ext i; fin_cases i; simp))
  map_smul' c x := WithLp.ofLp_injective 2 (Prod.ext (by simp) (by ext i; fin_cases i; simp))
  invFun p := !₂[(WithLp.ofLp p).1, (WithLp.ofLp p).2 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv p := WithLp.ofLp_injective 2 (Prod.ext (by simp) (by ext i; fin_cases i; simp))
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

/-- Uniform `C(closure Ω)` regularity for the 2D Dirichlet Poisson problem on bounded convex open
`Ω ⊆ ℝ²`: every `u ∈ L²(Ω)` admits a unique continuous zero-boundary representative `yc` of
`(-Δ)⁻¹ u` satisfying `‖(-Δ)⁻¹ u‖_{H₀¹} + ‖yc‖_{C(closure Ω)} ≤ C ‖u‖`. -/
theorem existsUnique_continuousRepresentative_poisson (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_conv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))),
        (∃! yc : EuclideanSpace ℝ (Fin 2) → ℝ,
          TauCeti.W1p0.IsContinuousRepresentative
            (poissonWeakSolutionOp (n := 1) Omega hOmega_bdd u) yc) ∧
        ∃ yc : EuclideanSpace ℝ (Fin 2) → ℝ,
          TauCeti.W1p0.IsContinuousRepresentative
            (poissonWeakSolutionOp (n := 1) Omega hOmega_bdd u) yc ∧
          TauCeti.W1p0.dirichletSupNorm
            (poissonWeakSolutionOp (n := 1) Omega hOmega_bdd u) yc ≤ C * ‖u‖ := by
  have hlip : (Omega : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin 1)) :=
    Convex.isLipschitzDomain_of_affineIsometryEquiv hOmega_conv Omega.isOpen
      finTwoProdLinearIsometryEquiv.toAffineIsometryEquiv
  have hreg_all :=
    @TauCeti.PDE.exists_holderWith_and_dirichletSupNorm_le_of_isLipschitzDomain
      (EuclideanSpace ℝ (Fin 1)) inferInstance inferInstance (Fin 2) inferInstance inferInstance
      inferInstance volume inferInstance Omega hOmega_bdd hlip (2 : ℝ≥0) one_lt_two
      (by norm_num) 1 1 0 zero_lt_one le_rfl
  obtain ⟨_, C, _, -, -, hC, -, hreg⟩ := hreg_all
  refine ⟨C, hC, fun u ↦ ?_⟩
  have _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr hOmega_bdd.measure_lt_top.ne
  have h1 := @TauCeti.PDE.uniformlyEllipticOn_const_one_one (EuclideanSpace ℝ (Fin 2)) (Fin 2)
    inferInstance inferInstance (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  have h2 :
      AEStronglyMeasurable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    aestronglyMeasurable_const
  have h3 : AEStronglyMeasurable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := aestronglyMeasurable_const
  have hmem_u : MemLp (u : EuclideanSpace ℝ (Fin 2) → ℝ) (2 : ℝ≥0)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := Lp.memLp u
  have hcall :=
    @hreg (fun _ ↦ 1) (fun _ ↦ 0) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      h1 h2 h3 (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hmem_u
  obtain ⟨-, y, yc, hsol, hrep, -, hdir⟩ := hcall
  have hsol' :
      TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) (0 : EuclideanSpace ℝ (Fin 2) → _) 0 u y :=
    (@TauCeti.PDE.isWeakSolutionDirichlet_iff (Fin 2) inferInstance volume inferInstance Omega
      (fun _ ↦ 1) 0 0 u y).mpr hsol
  have hy_eq : y = poissonWeakSolutionOp (n := 1) Omega hOmega_bdd u := by
    have heq := @TauCeti.PDE.eq_weakSolutionDirichlet (Fin 2) inferInstance volume inferInstance
      Omega (fun _ ↦ 1) 0 0
      (TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded hOmega_bdd).choose
      (TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded hOmega_bdd).choose_spec u y hsol'
    exact heq.trans
      (poissonWeakSolutionOp_eq_weakSolutionDirichlet (n := 1) Omega hOmega_bdd u).symm
  have hnorm : (eLpNorm (u : EuclideanSpace ℝ (Fin 2) → ℝ) (2 : ℝ≥0)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))).toReal = ‖u‖ :=
    (Lp.norm_def u).symm
  rw [hy_eq] at hrep hdir
  rw [hnorm] at hdir
  exact ⟨⟨yc, hrep, fun yc' hyc' ↦ hyc'.unique hrep⟩, yc, hrep, hdir⟩

private def poissonContinuousRep (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hc : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  ((existsUnique_continuousRepresentative_poisson Omega hb hc).choose_spec.2 u).2.choose

private lemma isContRep_poissonContinuousRep (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hc : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :
    TauCeti.W1p0.IsContinuousRepresentative (poissonWeakSolutionOp (n := 1) Omega hb u)
      (poissonContinuousRep Omega hb hc u) :=
  ((existsUnique_continuousRepresentative_poisson Omega hb hc).choose_spec.2 u).2.choose_spec.1

/-- Continuous linear Poisson solution operator `(-Δ)⁻¹ : L²(Ω) →L[ℝ] C(closure Ω, ℝ)` on bounded
convex planar domains `Ω ⊆ ℝ²`. -/
def poissonContinuousOp (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_conv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      C(closure (Omega : Set (EuclideanSpace ℝ (Fin 2))), ℝ) := by
  have _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
  let C : ℝ := (existsUnique_continuousRepresentative_poisson Omega hOmega_bdd hOmega_conv).choose
  have hC : 0 < C :=
    (existsUnique_continuousRepresentative_poisson Omega hOmega_bdd hOmega_conv).choose_spec.1
  let Llin : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) →ₗ[ℝ]
      C(closure (Omega : Set (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    { toFun := fun u ↦ ⟨fun x ↦ poissonContinuousRep Omega hOmega_bdd hOmega_conv u x.1,
        (isContRep_poissonContinuousRep Omega hOmega_bdd hOmega_conv u).continuous.comp
          continuous_subtype_val⟩
      map_add' := fun u v ↦ by
        have hr := (isContRep_poissonContinuousRep Omega hOmega_bdd hOmega_conv u).add
          (isContRep_poissonContinuousRep Omega hOmega_bdd hOmega_conv v)
        rw [← map_add] at hr
        have heq := (isContRep_poissonContinuousRep Omega hOmega_bdd hOmega_conv (u + v)).unique hr
        ext x; exact congr_fun heq x.1
      map_smul' := fun c u ↦ by
        have hr := (isContRep_poissonContinuousRep Omega hOmega_bdd hOmega_conv u).smul c
        rw [← map_smul] at hr
        have heq := (isContRep_poissonContinuousRep Omega hOmega_bdd hOmega_conv (c • u)).unique hr
        ext x; exact congr_fun heq x.1 }
  exact Llin.mkContinuous C fun u ↦ (ContinuousMap.norm_le _ (mul_nonneg hC.le (norm_nonneg u))).mpr
    fun x ↦ by
      have hrep := isContRep_poissonContinuousRep Omega hOmega_bdd hOmega_conv u
      have hbdd := hOmega_bdd.isCompact_closure.bddAbove_image hrep.continuous.abs.continuousOn
      exact (Real.norm_eq_abs _).symm ▸ (TauCeti.abs_le_closureSupNorm hbdd x.2).trans
        ((TauCeti.W1p0.closureSupNorm_le_dirichletSupNorm _ _).trans
          ((existsUnique_continuousRepresentative_poisson Omega hOmega_bdd
            hOmega_conv).choose_spec.2 u).2.choose_spec.2)

private def continuousExtFn {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (y : C(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ℝ))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  let _ := Classical.decPred (· ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  if hx : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) then y ⟨x, subset_closure hx⟩ else 0

private lemma continuousExtFn_memLp {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (y : C(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)) :
    MemLp (continuousExtFn Omega y) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
  have _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.mpr hOmega_bdd.measure_lt_top.ne
  have hcont : ContinuousOn (continuousExtFn Omega y)
      (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((y.continuous.comp (continuous_subtype_val.subtype_mk
        fun x : ↥(Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ↦
          subset_closure x.2)).congr fun x ↦ by simp [Set.domRestrict_apply, continuousExtFn])
  refine MemLp.of_bound (hcont.aestronglyMeasurable Omega.isOpen.measurableSet) ‖y‖ ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  rw [show continuousExtFn Omega y x = y ⟨x, subset_closure hx⟩ from dite_eq_left hx]
  exact ContinuousMap.norm_coe_le_norm y ⟨x, subset_closure hx⟩

/-- Canonical continuous linear restriction `C(closure Ω, ℝ) →L[ℝ] L²(Ω)` on bounded open `Ω`. -/
def continuousToL2Op {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    C(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ℝ) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
  have _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.mpr hOmega_bdd.measure_lt_top.ne
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))
  let Llin : C(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun y ↦ (continuousExtFn_memLp Omega hOmega_bdd y).toLp (continuousExtFn Omega y)
      map_add' := fun y₁ y₂ ↦ by
        rw [← MemLp.toLp_add (continuousExtFn_memLp Omega hOmega_bdd y₁)
          (continuousExtFn_memLp Omega hOmega_bdd y₂)]
        refine MemLp.toLp_congr (continuousExtFn_memLp Omega hOmega_bdd (y₁ + y₂))
          ((continuousExtFn_memLp Omega hOmega_bdd y₁).add
            (continuousExtFn_memLp Omega hOmega_bdd y₂)) ?_
        filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
        simp only [continuousExtFn, dite_eq_left hx, ContinuousMap.coe_add, Pi.add_apply]
      map_smul' := fun c y ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (continuousExtFn_memLp Omega hOmega_bdd y)]
        refine MemLp.toLp_congr (continuousExtFn_memLp Omega hOmega_bdd (c • y))
          ((continuousExtFn_memLp Omega hOmega_bdd y).const_smul c) ?_
        filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
        simp only [continuousExtFn, dite_eq_left hx, ContinuousMap.coe_smul, Pi.smul_apply,
          smul_eq_mul] }
  refine Llin.mkContinuous (Real.sqrt (volume.real (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
      fun y ↦ ?_
  change ‖(continuousExtFn_memLp Omega hOmega_bdd y).toLp (continuousExtFn Omega y)‖ ≤ _
  rw [Lp.norm_toLp]
  have hle_ae : ∀ᵐ x ∂μ, ‖continuousExtFn Omega y x‖ ≤ ‖y‖ := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hxO
    rw [show continuousExtFn Omega y x = y ⟨x, subset_closure hxO⟩ from dite_eq_left hxO]
    exact ContinuousMap.norm_coe_le_norm y ⟨x, subset_closure hxO⟩
  have heLp := eLpNorm_le_of_ae_bound (p := 2)
    (continuousExtFn_memLp Omega hOmega_bdd y).aestronglyMeasurable hle_ae
  have hfin : (μ Set.univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal ‖y‖) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (measure_ne_top μ Set.univ)) ENNReal.ofReal_ne_top
  calc
    (eLpNorm (continuousExtFn Omega y) 2 μ).toReal ≤
        (μ Set.univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal ‖y‖).toReal :=
      ENNReal.toReal_mono hfin heLp
    _ = (μ.real Set.univ) ^ ((2 : ℝ)⁻¹) * ‖y‖ := by
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (norm_nonneg y)]
      simp [Measure.real]
    _ = Real.sqrt (volume.real (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) * ‖y‖ := by
      simp [μ, Measure.real, Real.sqrt_eq_rpow]

/-- Almost-everywhere evaluation of `continuousToL2Op Ω hb y` on `Ω`. -/
theorem continuousToL2Op_coeFn_ae {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (y : C(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)) :
    ∀ᵐ x ∂volume, ∀ hx : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      (continuousToL2Op Omega hOmega_bdd y : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x =
        y ⟨x, subset_closure hx⟩ := by
  have _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
  have hae : (continuousToL2Op Omega hOmega_bdd y : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      continuousExtFn Omega y :=
    (continuousExtFn_memLp Omega hOmega_bdd y).coeFn_toLp
  refine ((ae_restrict_iff' (μ := volume) (s := (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (p := fun x ↦ ∀ hx : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      (continuousToL2Op Omega hOmega_bdd y : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x =
        y ⟨x, subset_closure hx⟩) Omega.isOpen.measurableSet).mp ?_).mono fun x hx hxO ↦ hx hxO hxO
  filter_upwards [hae] with x hx hxO
  exact hx.trans (dite_eq_left hxO)

/-- Factorization `continuousToL2Op ∘ poissonContinuousOp = poissonSolutionOp` on bounded convex
planar `Ω ⊆ ℝ²`. -/
theorem continuousToL2Op_comp_poissonContinuousOp (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_conv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    (continuousToL2Op (n := 1) Omega hOmega_bdd).comp
        (poissonContinuousOp Omega hOmega_bdd hOmega_conv) =
      poissonSolutionOp (n := 1) Omega hOmega_bdd := by
  have _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
  ext1 u; apply Lp.ext_iff.mpr; rw [ContinuousLinearMap.comp_apply]
  have hae := continuousToL2Op_coeFn_ae (n := 1) Omega hOmega_bdd
    (poissonContinuousOp Omega hOmega_bdd hOmega_conv u)
  have h1 : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ hx : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (continuousToL2Op (n := 1) Omega hOmega_bdd
          (poissonContinuousOp Omega hOmega_bdd hOmega_conv u) :
          EuclideanSpace ℝ (Fin 2) → ℝ) x =
          (poissonContinuousOp Omega hOmega_bdd hOmega_conv u) ⟨x, subset_closure hx⟩ :=
    (ae_restrict_iff' (μ := volume) (s := (Omega : Set (EuclideanSpace ℝ (Fin 2))))
      (p := fun x ↦ ∀ hx : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (continuousToL2Op (n := 1) Omega hOmega_bdd
          (poissonContinuousOp Omega hOmega_bdd hOmega_conv u) :
          EuclideanSpace ℝ (Fin 2) → ℝ) x =
          (poissonContinuousOp Omega hOmega_bdd hOmega_conv u) ⟨x, subset_closure hx⟩)
      Omega.isOpen.measurableSet).mpr (hae.mono fun x hx _ ↦ hx)
  have h2 : poissonContinuousRep Omega hOmega_bdd hOmega_conv u =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))]
      TauCeti.W1p.value ((poissonWeakSolutionOp (n := 1) Omega hOmega_bdd u : _) :
        TauCeti.W1p volume Omega 2) :=
    (TauCeti.W1p0.isContinuousRepresentative_iff.mp
      (isContRep_poissonContinuousRep Omega hOmega_bdd hOmega_conv u)).2.2
  filter_upwards [h1, h2, ae_restrict_mem Omega.isOpen.measurableSet] with x hx1 hx2 hxO
  have hx3 : (poissonContinuousOp Omega hOmega_bdd hOmega_conv u) ⟨x, subset_closure hxO⟩ =
      poissonContinuousRep Omega hOmega_bdd hOmega_conv u x := rfl
  rw [hx1 hxO, hx3, poissonSolutionOp_apply (n := 1)]; exact hx2

/-- Continuous state-constraint box `Y_{ad,1} = {y ∈ C(closure Ω, ℝ) | a ≤ y ≤ b a.e. in Ω}`
(line 1262). -/
def continuousStateBoxSet {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (a b : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    Set C(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ℝ) :=
  {y | (∀ᵐ x ∂volume, ∀ hx : x ∈ (Omega : Set _), a x ≤ y ⟨x, subset_closure hx⟩) ∧
    (∀ᵐ x ∂volume, ∀ hx : x ∈ (Omega : Set _), y ⟨x, subset_closure hx⟩ ≤ b x)}

@[simp]
theorem mem_continuousStateBoxSet_iff {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {a b : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {y : C(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)} :
    y ∈ continuousStateBoxSet Omega a b ↔
      (∀ᵐ x ∂volume, ∀ hx : x ∈ (Omega : Set _), a x ≤ y ⟨x, subset_closure hx⟩) ∧
        (∀ᵐ x ∂volume, ∀ hx : x ∈ (Omega : Set _), y ⟨x, subset_closure hx⟩ ≤ b x) := by
  rfl

/-- Preimage characterization `y ∈ continuousStateBoxSet ↔ continuousToL2Op y ∈ lpBoxSet`. -/
theorem mem_continuousStateBoxSet_iff_continuousToL2Op_mem {n : ℕ}
    (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (a b : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (y : C(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), ℝ)) :
    y ∈ continuousStateBoxSet Omega a b ↔
      continuousToL2Op Omega hOmega_bdd y ∈
        lpBoxSet (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) a b := by
  have _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
  rw [continuousStateBoxSet, Set.mem_ofPred_eq, mem_lpBoxSet_iff,
    ae_restrict_iff' Omega.isOpen.measurableSet, ae_restrict_iff' Omega.isOpen.measurableSet]
  have hae := continuousToL2Op_coeFn_ae Omega hOmega_bdd y
  exact ⟨fun ⟨hlo, hhi⟩ ↦
    ⟨by filter_upwards [hae, hlo] with x hx hl hxO using (hx hxO).symm ▸ hl hxO,
     by filter_upwards [hae, hhi] with x hx hh hxO using (hx hxO).symm ▸ hh hxO⟩,
    fun ⟨hlo, hhi⟩ ↦
    ⟨by filter_upwards [hae, hlo] with x hx hl hxO using hx hxO ▸ hl hxO,
     by filter_upwards [hae, hhi] with x hx hh hxO using hx hxO ▸ hh hxO⟩⟩

/-- Convexity of `continuousStateBoxSet Ω a b` in `C(closure Ω, ℝ)`. -/
theorem convex_continuousStateBoxSet {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (a b : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Convex ℝ (continuousStateBoxSet Omega a b) := by
  have _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
  have heq : continuousStateBoxSet Omega a b =
      (continuousToL2Op Omega hOmega_bdd) ⁻¹' lpBoxSet (volume.restrict (Omega : Set _)) a b :=
    Set.ext (mem_continuousStateBoxSet_iff_continuousToL2Op_mem Omega hOmega_bdd a b)
  exact heq ▸ (convex_lpBoxSet _ a b).linear_preimage
    (continuousToL2Op Omega hOmega_bdd).toLinearMap

/-- Closedness of `continuousStateBoxSet Ω a b` in `C(closure Ω, ℝ)`. -/
theorem isClosed_continuousStateBoxSet {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (a b : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : IsClosed (continuousStateBoxSet Omega a b) := by
  have _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
  have heq : continuousStateBoxSet Omega a b =
      (continuousToL2Op Omega hOmega_bdd) ⁻¹' lpBoxSet (volume.restrict (Omega : Set _)) a b :=
    Set.ext (mem_continuousStateBoxSet_iff_continuousToL2Op_mem Omega hOmega_bdd a b)
  exact heq ▸ (isClosed_lpBoxSet _ a b).preimage (continuousToL2Op Omega hOmega_bdd).continuous

/-- Equivalence of feasibility between `Y_{ad,1} ⊆ C(closure Ω, ℝ)` and `Y_{ad,2} ⊆ L²(Ω)` under
`poissonContinuousOp` and `poissonSolutionOp`. -/
theorem poissonContinuousOp_mem_continuousStateBoxSet_iff
    (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_conv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (a b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :
    poissonContinuousOp Omega hOmega_bdd hOmega_conv u ∈ continuousStateBoxSet Omega a b ↔
      poissonSolutionOp (n := 1) Omega hOmega_bdd u ∈
        lpBoxSet (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) a b := by
  rw [mem_continuousStateBoxSet_iff_continuousToL2Op_mem (n := 1) Omega hOmega_bdd,
    ← ContinuousLinearMap.comp_apply, continuousToL2Op_comp_poissonContinuousOp]

/-- Section 5.1 solution and optimal-value coincidence between `Y_{ad,2} ⊆ L²(Ω)` and
`Y_{ad,1} ⊆ C(closure Ω, ℝ)` on bounded convex planar domains `Ω ⊆ ℝ²` (lines 1265–1279). -/
theorem elliptic_ocp_minimizer_coincides_continuous_and_l2
    (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_conv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (yd : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    {α : ℝ} (hα : 0 < α) (a b : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hfeas : (poissonSolutionOp (n := 1) Omega hOmega_bdd ⁻¹'
      lpBoxSet (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) a b).Nonempty) :
    let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
    let L₂ := poissonSolutionOp (n := 1) Omega hOmega_bdd
    let L₁ := poissonContinuousOp Omega hOmega_bdd hOmega_conv
    let ι₁ := continuousToL2Op (n := 1) Omega hOmega_bdd
    let idU : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := .id ℝ (Lp ℝ 2 μ)
    let Yad₂ := lpBoxSet μ a b; let Yad₁ := continuousStateBoxSet (n := 1) Omega a b
    let θ₂ := ocpReducedObj L₂ idU yd α; let θ₁ := ocpReducedObj L₁ ι₁ yd α
    ∃! uBar : Lp ℝ 2 μ,
      IsModelGlobalMinimizer θ₂ L₂ Yad₂ uBar ∧ L₁ uBar ∈ Yad₁ ∧
      (∀ u : Lp ℝ 2 μ, L₁ u ∈ Yad₁ → ocpCost ι₁ yd α (L₁ uBar) uBar ≤ ocpCost ι₁ yd α (L₁ u) u) ∧
      (∀ u : Lp ℝ 2 μ, L₁ u ∈ Yad₁ →
        (∀ v : Lp ℝ 2 μ, L₁ v ∈ Yad₁ → ocpCost ι₁ yd α (L₁ u) u ≤ ocpCost ι₁ yd α (L₁ v) v) →
        u = uBar) ∧
      sInf (θ₂ '' {u : Lp ℝ 2 μ | L₂ u ∈ Yad₂}) = sInf (θ₁ '' {u : Lp ℝ 2 μ | L₁ u ∈ Yad₁}) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  let L₂ := poissonSolutionOp (n := 1) Omega hOmega_bdd
  let L₁ := poissonContinuousOp Omega hOmega_bdd hOmega_conv
  let ι₁ := continuousToL2Op (n := 1) Omega hOmega_bdd
  let idU : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := .id ℝ (Lp ℝ 2 μ)
  let Yad₂ := lpBoxSet μ a b; let Yad₁ := continuousStateBoxSet (n := 1) Omega a b
  let θ₂ := ocpReducedObj L₂ idU yd α; let θ₁ := ocpReducedObj L₁ ι₁ yd α
  have _ : CompactSpace ↥(closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isCompact_iff_compactSpace.mp hOmega_bdd.isCompact_closure
  have hcomp_apply : ∀ u, ι₁ (L₁ u) = L₂ u := fun u ↦ by
    rw [← ContinuousLinearMap.comp_apply ι₁ L₁ u]
    exact DFunLike.congr_fun
      (continuousToL2Op_comp_poissonContinuousOp Omega hOmega_bdd hOmega_conv) u
  have hθ_eq : θ₁ = θ₂ := funext fun u ↦ by
    dsimp [θ₁, θ₂]
    rw [ocpReducedObj_apply, ocpReducedObj_apply, ContinuousLinearMap.id_apply, hcomp_apply u]
  obtain ⟨uBar, hMin₂, huBarUniq⟩ :=
    existsUnique_isModelGlobalMinimizer hα (isClosed_lpBoxSet μ a b) (convex_lpBoxSet μ a b)
      hfeas (differentiable_ocpReducedObj L₂ idU yd α)
      (isStronglyConvexGrad_ocpReducedObj L₂ idU yd α)
  obtain ⟨huBarFeas₂, huBarOpt₂⟩ := isModelGlobalMinimizer_iff.mp hMin₂
  have huBarFeas₁ : L₁ uBar ∈ Yad₁ :=
    (poissonContinuousOp_mem_continuousStateBoxSet_iff Omega hOmega_bdd hOmega_conv a b uBar).mpr
      huBarFeas₂
  have huBarOpt₁_θ : ∀ u : Lp ℝ 2 μ, L₁ u ∈ Yad₁ → θ₁ uBar ≤ θ₁ u := fun u hu ↦ by
    rw [hθ_eq]
    exact huBarOpt₂ u
      ((poissonContinuousOp_mem_continuousStateBoxSet_iff Omega hOmega_bdd hOmega_conv a b u).mp hu)
  have huBarOpt₁ : ∀ u : Lp ℝ 2 μ, L₁ u ∈ Yad₁ →
      ocpCost ι₁ yd α (L₁ uBar) uBar ≤ ocpCost ι₁ yd α (L₁ u) u := fun u hu ↦ by
    simpa only [θ₁, ocpReducedObj_def] using huBarOpt₁_θ u hu
  have hLeast₂ : IsLeast (θ₂ '' {u : Lp ℝ 2 μ | L₂ u ∈ Yad₂}) (θ₂ uBar) :=
    ⟨⟨uBar, huBarFeas₂, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact huBarOpt₂ u hu⟩
  have hLeast₁ : IsLeast (θ₁ '' {u : Lp ℝ 2 μ | L₁ u ∈ Yad₁}) (θ₁ uBar) :=
    ⟨⟨uBar, huBarFeas₁, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact huBarOpt₁_θ u hu⟩
  have hsInf : sInf (θ₂ '' {u : Lp ℝ 2 μ | L₂ u ∈ Yad₂}) =
      sInf (θ₁ '' {u : Lp ℝ 2 μ | L₁ u ∈ Yad₁}) := by
    rw [hLeast₂.csInf_eq, hLeast₁.csInf_eq, hθ_eq]
  have huniq₁ : ∀ u : Lp ℝ 2 μ, L₁ u ∈ Yad₁ →
      (∀ v : Lp ℝ 2 μ, L₁ v ∈ Yad₁ → ocpCost ι₁ yd α (L₁ u) u ≤ ocpCost ι₁ yd α (L₁ v) v) →
      u = uBar := fun u hu huMin ↦ by
    refine huBarUniq u (isModelGlobalMinimizer_iff.mpr
      ⟨(poissonContinuousOp_mem_continuousStateBoxSet_iff Omega hOmega_bdd hOmega_conv a b u).mp hu,
       fun v hv ↦ ?_⟩)
    have h1 : θ₂ u = θ₁ u := (congrFun hθ_eq u).symm
    have h2 : θ₂ v = θ₁ v := (congrFun hθ_eq v).symm
    change θ₂ u ≤ θ₂ v
    rw [h1, h2]
    simpa only [θ₁, ocpReducedObj_def] using huMin v
      ((poissonContinuousOp_mem_continuousStateBoxSet_iff Omega hOmega_bdd hOmega_conv a b v).mpr
        hv)
  exact ⟨uBar, ⟨hMin₂, huBarFeas₁, huBarOpt₁, huniq₁, hsInf⟩, fun u hu ↦ huBarUniq u hu.1⟩

end ConvexPlanarRegularity

end

end

end Papers.arxiv_2306_03261
