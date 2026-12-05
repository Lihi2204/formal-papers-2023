module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joudi Hajar, Taylan Kargin, Babak Hassibi,
   "Wasserstein Distributionally Robust Regret-Optimal Control under Partial Observability",
   arXiv:2307.04966 (v1), https://arxiv.org/abs/2307.04966. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2307_04966.YoulaRegret

import PaperLib.Optimization.Conic.SProcedure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Quadratic Duality Definitions, Moment Positivity, and Weak Duality (`thm::SDQO`)

Formalizes the dual objective, transport gap equation, worst-case pushforward map, moment
positivity under Lebesgue absolute continuity, quadratic-form Bochner integrability, and weak
duality for Theorem IV.1 (`thm::SDQO`, `sec::cvx`, `main.tex:234–262`) of `arXiv:2307.04966v1`.

## Main declarations

- `sdqoDualObj`, `sdqoTransportGap`, `sdqoDualVal`, `sdqoPushforward`
- `secondMomentMatrix_posDef_of_ac_volume`, `hasFiniteMoment_of_mem_wassersteinBall`,
  `integrable_quadForm_of_memLp`, `integral_quadForm_eq_trace_secondMoment`,
  `quadForm_sub_gamma_dist_sq_eq`, `quadForm_integral_le_sdqoDualObj`
- `eLpNorm_edist_le_of_integral_norm_sq_le`

## Source correspondence

- `main.tex:247–258` (`thm::SDQO`, `eq:opgamma`, `(257)`): `sdqoDualObj`, `sdqoTransportGap`,
  `sdqoDualVal`, `sdqoPushforward`, `quadForm_integral_le_sdqoDualObj`.
-/

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal InnerProductSpace MatrixOrder

namespace Papers.arxiv_2307_04966

@[expose] public section

/-! ### Dual Objective, Transport Gap, and Worst-Case Pushforward -/

section DualDefinitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dual objective `γ * (r² - Tr(M₀)) + γ² * Tr(M₀ * (γ I - C)⁻¹)` (`eq:opgamma`). -/
def sdqoDualObj (C M₀ : Matrix ι ι ℝ) (r γ : ℝ) : ℝ :=
  γ * (r ^ 2 - M₀.trace) + γ ^ 2 * (M₀ * (γ • (1 : Matrix ι ι ℝ) - C)⁻¹).trace

theorem sdqoDualObj_def (C M₀ : Matrix ι ι ℝ) (r γ : ℝ) :
    sdqoDualObj C M₀ r γ =
      γ * (r ^ 2 - M₀.trace) + γ ^ 2 * (M₀ * (γ • (1 : Matrix ι ι ℝ) - C)⁻¹).trace := rfl

/-- Transport gap `Tr((γ (γ I - C)⁻¹ - I)² M₀)` appearing in equation `(257)`. -/
def sdqoTransportGap (C M₀ : Matrix ι ι ℝ) (γ : ℝ) : ℝ :=
  ((γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹ - 1) ^ 2 * M₀).trace

theorem sdqoTransportGap_def (C M₀ : Matrix ι ι ℝ) (γ : ℝ) :
    sdqoTransportGap C M₀ γ =
      ((γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹ - 1) ^ 2 * M₀).trace := rfl

/-- Infimal dual value over `γ ≥ 0` with `γ I - C ≻ 0` (`eq:opgamma`). -/
def sdqoDualVal (C M₀ : Matrix ι ι ℝ) (r : ℝ) : ℝ :=
  sInf { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧ (γ • (1 : Matrix ι ι ℝ) - C).PosDef ∧
    v = sdqoDualObj C M₀ r γ }

theorem sdqoDualVal_def (C M₀ : Matrix ι ι ℝ) (r : ℝ) :
    sdqoDualVal C M₀ r = sInf { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧
      (γ • (1 : Matrix ι ι ℝ) - C).PosDef ∧ v = sdqoDualObj C M₀ r γ } := rfl

/-- Worst-case pushforward distribution `P* = (γ (γ I - C)⁻¹)_* P₀`. -/
def sdqoPushforward (C : Matrix ι ι ℝ) (γ : ℝ) (P₀ : Measure (EuclideanSpace ℝ ι)) :
    Measure (EuclideanSpace ℝ ι) :=
  P₀.map (γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹).toEuclideanLin

theorem sdqoPushforward_def (C : Matrix ι ι ℝ) (γ : ℝ) (P₀ : Measure (EuclideanSpace ℝ ι)) :
    sdqoPushforward C γ P₀ = P₀.map (γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹).toEuclideanLin := rfl

end DualDefinitions

/-! ### Moment Positivity, Integrability, and Weak Duality -/

section WeakDualityNoDecEq

variable {ι : Type*} [Fintype ι]

/-- An absolutely continuous probability measure on a finite-dimensional Euclidean space
with finite second moment has a strictly positive-definite second-moment matrix. -/
theorem secondMomentMatrix_posDef_of_ac_volume
    {P₀ : Measure (EuclideanSpace ℝ ι)} (hac : P₀ ≪ volume) [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀) :
    (secondMomentMatrix P₀ id).PosDef := by
  classical
  have hmem : MemLp id 2 P₀ := hfin.memLp_id
  have hpsd : (secondMomentMatrix P₀ id).PosSemidef := posSemidef_secondMomentMatrix hmem
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun u hu ↦ ?_
  have hnonneg : 0 ≤ u ⬝ᵥ secondMomentMatrix P₀ id *ᵥ u := hpsd.dotProduct_mulVec_nonneg u
  refine lt_of_le_of_ne hnonneg ?_
  intro heq
  have heq' : u ⬝ᵥ secondMomentMatrix P₀ id *ᵥ u = 0 := by simpa using heq.symm
  rw [dotProduct_secondMomentMatrix_mulVec hmem u] at heq'
  have hint : Integrable (fun z : EuclideanSpace ℝ ι ↦ (u ⬝ᵥ z.ofLp) ^ 2) P₀ := by
    have h1 : Integrable (fun z : EuclideanSpace ℝ ι ↦ ⟪WithLp.toLp 2 u, z⟫_ℝ ^ 2) P₀ := by
      have hm : MemLp (fun z : EuclideanSpace ℝ ι ↦ ⟪WithLp.toLp 2 u, z⟫_ℝ) 2 P₀ :=
        (innerSL ℝ (WithLp.toLp 2 u)).comp_memLp' hmem
      exact hm.integrable_sq
    refine h1.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hae : ∀ᵐ z ∂P₀, (u ⬝ᵥ z.ofLp) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp heq'
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  let S : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.ker (innerSL ℝ v).toLinearMap
  have hker : ∀ᵐ z ∂P₀, z ∈ (S : Set (EuclideanSpace ℝ ι)) := by
    refine hae.mono fun z hz ↦ ?_
    have hz0 : u ⬝ᵥ z.ofLp = 0 := sq_eq_zero_iff.mp hz
    change (innerSL ℝ v) z = 0
    simpa [v, PiLp.inner_apply, dotProduct, mul_comm] using hz0
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hvmem : v ∈ S := htop ▸ Submodule.mem_top
    have hv0 : ⟪v, v⟫_ℝ = 0 := hvmem
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hv0
    exact hu (congrArg WithLp.ofLp hv0)
  have hvol : (volume : Measure (EuclideanSpace ℝ ι)) S = 0 :=
    Measure.addHaar_submodule volume S hS_ne_top
  have hP0S : P₀ S = 0 := hac hvol
  have hP0univ : P₀ (S : Set (EuclideanSpace ℝ ι))ᶜ = 0 := ae_iff.mp hker
  have hadd : P₀ (S : Set (EuclideanSpace ℝ ι)) + P₀ (S : Set (EuclideanSpace ℝ ι))ᶜ = 1 := by
    rw [← measure_union disjoint_compl_right
      (Submodule.isClosed_of_finiteDimensional S).measurableSet.compl,
      Set.union_compl_self, measure_univ]
  rw [hP0S, hP0univ, zero_add] at hadd
  exact zero_ne_one hadd

/-- Every measure in the 2-Wasserstein ball around a finite-second-moment nominal measure has
finite second moment. -/
theorem hasFiniteMoment_of_mem_wassersteinBall
    {P₀ P : Measure (EuclideanSpace ℝ ι)} {r : ℝ} [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀)
    (hP : P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r) :
    TauCeti.HasFiniteMoment 2 P := by
  rw [ChanceConstrained.mem_wassersteinAmbiguityBall_iff] at hP
  rcases hP with ⟨_, _, hdist⟩
  rw [TauCeti.wassersteinEDist_comm measurable_edist] at hdist
  have hne_top : TauCeti.wassersteinEDist 2 P₀ P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hfin).mpr hne_top

private lemma integrable_bilinear_coord_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (A : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ (X ω).ofLp ⬝ᵥ A *ᵥ (Y ω).ofLp) μ := by
  have hcoord : ∀ i j : ι, Integrable (fun ω ↦ A i j * (X ω i * Y ω j)) μ := fun i j ↦ by
    have hXi : MemLp (fun ω ↦ X ω i) 2 μ := by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX
    have hYj : MemLp (fun ω ↦ Y ω j) 2 μ := by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hY
    exact (hXi.integrable_mul hYj).const_mul (A i j)
  have hpt : (fun ω : Ω ↦ (X ω).ofLp ⬝ᵥ A *ᵥ (Y ω).ofLp) =
      fun ω ↦ ∑ p : ι × ι, A p.1 p.2 * (X ω p.1 * Y ω p.2) := by
    funext ω
    simp only [Fintype.sum_prod_type, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum _ fun p _ ↦ hcoord p.1 p.2

/-- A quadratic form `z ↦ zᵀ C z` is integrable under any distribution with finite second moment.
-/
theorem integrable_quadForm_of_memLp {P : Measure (EuclideanSpace ℝ ι)}
    (hP : MemLp id 2 P) (C : Matrix ι ι ℝ) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ z.ofLp ⬝ᵥ C *ᵥ z.ofLp) P :=
  integrable_bilinear_coord_mul hP hP C

/-- Expected quadratic form equals `Tr(C * secondMomentMatrix P id)`. -/
theorem integral_quadForm_eq_trace_secondMoment {P : Measure (EuclideanSpace ℝ ι)}
    (hP : MemLp id 2 P) (C : Matrix ι ι ℝ) :
    ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P =
      (C * secondMomentMatrix P id).trace := by
  classical
  have h1 : (fun z : EuclideanSpace ℝ ι ↦ z.ofLp ⬝ᵥ C *ᵥ z.ofLp) =
      fun z : EuclideanSpace ℝ ι ↦
        ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (id z), C.toEuclideanLin (id z)⟫_ℝ := by
    funext z
    rw [id_eq, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.inner_toEuclideanLin_eq_dotProduct]
  rw [h1, integral_inner_toEuclideanLin_eq_trace_crossSecondMoment hP hP 1 C,
    Matrix.transpose_one, Matrix.one_mul, secondMomentMatrix_eq_crossSecondMomentMatrix_self]

/-- Helper converting a bound `∫ ‖f z‖² dP ≤ r²` into `eLpNorm (fun z ↦ ‖f z‖ₑ) 2 P ≤ ofReal r`.
-/
theorem eLpNorm_edist_le_of_integral_norm_sq_le {P : Measure (EuclideanSpace ℝ ι)}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : MemLp f 2 P) {r : ℝ} (hr : 0 ≤ r)
    (hle : ∫ z : EuclideanSpace ℝ ι, ‖f z‖ ^ 2 ∂P ≤ r ^ 2) :
    eLpNorm (fun z : EuclideanSpace ℝ ι ↦ ‖f z‖ₑ) 2 P ≤ ENNReal.ofReal r := by
  have heq : eLpNorm (fun z : EuclideanSpace ℝ ι ↦ ‖f z‖ₑ) 2 P = eLpNorm f 2 P :=
    eLpNorm_congr_eNorm_ae hf.eNorm.aestronglyMeasurable hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ eNorm_eNorm _)
  rw [heq, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hint : Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖f z‖ ^ 2) P := hf.norm.integrable_sq
  have hlin : ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ z, ‖f z‖ ^ 2 ∂P) := by
    have hpt : (fun z : EuclideanSpace ℝ ι ↦ ‖f z‖ₑ ^ (2 : ℝ)) =
        fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2) := by
      funext z
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  rw [hlin]
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg r) (by positivity)]
  have hpow : (r ^ 2) ^ (2 : ℝ)⁻¹ = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
    simp
  rw [hpow]

end WeakDualityNoDecEq

section WeakDuality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise completed-square identity for any symmetric matrix `C` and any `γ` with `γ I - C`
invertible:
`z₂ᵀ C z₂ - γ ‖z₂ - z₁‖² = z₁ᵀ (γ² (γ I - C)⁻¹ - γ I) z₁ - (z₂ - z*)ᵀ (γ I - C) (z₂ - z*)`.
-/
theorem quadForm_sub_gamma_dist_sq_eq {C : Matrix ι ι ℝ} (hC : C.IsHermitian)
    {γ : ℝ} (hA : IsUnit (γ • (1 : Matrix ι ι ℝ) - C))
    (z₁ z₂ : EuclideanSpace ℝ ι) :
    z₂.ofLp ⬝ᵥ C *ᵥ z₂.ofLp - γ * ‖z₂ - z₁‖ ^ 2 =
      z₁.ofLp ⬝ᵥ (γ ^ 2 • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹ - γ • (1 : Matrix ι ι ℝ)) *ᵥ z₁.ofLp -
        (z₂ - (γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹).toEuclideanLin z₁).ofLp ⬝ᵥ
          (γ • (1 : Matrix ι ι ℝ) - C) *ᵥ
            (z₂ - (γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹).toEuclideanLin z₁).ofLp := by
  set A : Matrix ι ι ℝ := γ • (1 : Matrix ι ι ℝ) - C
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hCsym : Cᵀ = C := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.eq
  have hAsym : A.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hCsym]
  let zStar : ι → ℝ := (γ • A⁻¹) *ᵥ z₁.ofLp
  have hzStar_lp : (z₂ - (γ • A⁻¹).toEuclideanLin z₁).ofLp = z₂.ofLp - zStar := by
    ext i
    simp [zStar, Matrix.toLpLin_apply, Matrix.smul_mulVec]
  have hAzStar : A *ᵥ zStar = γ • z₁.ofLp := by
    rw [show zStar = γ • (A⁻¹ *ᵥ z₁.ofLp) from Matrix.smul_mulVec γ A⁻¹ z₁.ofLp,
      Matrix.mulVec_smul, mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, one_mulVec]
  have hzStarA : zStar ᵥ* A = γ • z₁.ofLp := by
    rw [← Matrix.mulVec_transpose, hAsym.eq, hAzStar]
  have hnorm_sub : ‖z₂ - z₁‖ ^ 2 =
      (z₂.ofLp ⬝ᵥ z₂.ofLp) - 2 * (z₂.ofLp ⬝ᵥ z₁.ofLp) + (z₁.ofLp ⬝ᵥ z₁.ofLp) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    have hdot (a b : EuclideanSpace ℝ ι) : ⟪a, b⟫_ℝ = a.ofLp ⬝ᵥ b.ofLp := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hdot z₂ z₂, hdot z₂ z₁, hdot z₁ z₂, hdot z₁ z₁, dotProduct_comm z₁.ofLp z₂.ofLp]
    ring
  have hA_quad : (z₂.ofLp - zStar) ⬝ᵥ A *ᵥ (z₂.ofLp - zStar) =
      z₂.ofLp ⬝ᵥ A *ᵥ z₂.ofLp - 2 * γ * (z₂.ofLp ⬝ᵥ z₁.ofLp) +
        γ ^ 2 * (z₁.ofLp ⬝ᵥ A⁻¹ *ᵥ z₁.ofLp) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hAzStar]
    have hz₂_zStar : z₂.ofLp ⬝ᵥ (γ • z₁.ofLp) = γ * (z₂.ofLp ⬝ᵥ z₁.ofLp) := dotProduct_smul _ _ _
    have hzStar_z₂ : zStar ⬝ᵥ A *ᵥ z₂.ofLp = γ * (z₂.ofLp ⬝ᵥ z₁.ofLp) := by
      rw [dotProduct_mulVec, hzStarA, smul_dotProduct, smul_eq_mul, dotProduct_comm]
    have hzStar_z₁ : zStar ⬝ᵥ (γ • z₁.ofLp) = γ ^ 2 * (z₁.ofLp ⬝ᵥ A⁻¹ *ᵥ z₁.ofLp) := by
      rw [dotProduct_smul, smul_eq_mul,
        show zStar = γ • (A⁻¹ *ᵥ z₁.ofLp) from Matrix.smul_mulVec γ A⁻¹ z₁.ofLp,
        smul_dotProduct, smul_eq_mul, dotProduct_comm]
      ring
    rw [hz₂_zStar, hzStar_z₂, hzStar_z₁]
    ring
  have hC_quad : z₂.ofLp ⬝ᵥ A *ᵥ z₂.ofLp =
      γ * (z₂.ofLp ⬝ᵥ z₂.ofLp) - z₂.ofLp ⬝ᵥ C *ᵥ z₂.ofLp := by
    simp only [A, Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have hrhs_quad : z₁.ofLp ⬝ᵥ (γ ^ 2 • A⁻¹ - γ • (1 : Matrix ι ι ℝ)) *ᵥ z₁.ofLp =
      γ ^ 2 * (z₁.ofLp ⬝ᵥ A⁻¹ *ᵥ z₁.ofLp) - γ * (z₁.ofLp ⬝ᵥ z₁.ofLp) := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  rw [hzStar_lp, hnorm_sub, hA_quad, hC_quad, hrhs_quad]
  ring

/-- **Weak duality for `thm::SDQO`**: for any `P` in the 2-Wasserstein ball of radius `r ≥ 0`
around `P₀`, and any `γ ≥ 0` with `γ I - C ≻ 0`, the expected quadratic form under `P` is bounded
above by `sdqoDualObj C (secondMomentMatrix P₀ id) r γ`. -/
theorem quadForm_integral_le_sdqoDualObj
    {P₀ P : Measure (EuclideanSpace ℝ ι)} {r : ℝ} (hr : 0 ≤ r) [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀)
    (hP : P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 Set.univ P₀ r)
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) {γ : ℝ} (hγ : 0 ≤ γ)
    (hpos : (γ • (1 : Matrix ι ι ℝ) - C).PosDef) :
    ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P ≤
      sdqoDualObj C (secondMomentMatrix P₀ id) r γ := by
  have hPprob : IsProbabilityMeasure P :=
    (ChanceConstrained.mem_wassersteinAmbiguityBall_iff.mp hP).1
  have hPdist : TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r :=
    (ChanceConstrained.mem_wassersteinAmbiguityBall_iff.mp hP).2.2
  rw [TauCeti.wassersteinEDist_comm measurable_edist] at hPdist
  have hPfin : TauCeti.HasFiniteMoment 2 P := hasFiniteMoment_of_mem_wassersteinBall hfin hP
  have hcoup_exists : ∃ π, TauCeti.IsCoupling π P₀ P :=
    TauCeti.exists_isCoupling_of_wassersteinEDist_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hPdist)
  obtain ⟨π, hπ, hπnorm⟩ :=
    TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist (p := 2) (by norm_num) (by norm_num) P₀ P
      hcoup_exists
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hmem₁ : MemLp (Prod.fst : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _) 2 π :=
    hfin.memLp_id.comp_measurePreserving ⟨measurable_fst, hπ.fst_eq⟩
  have hmem₂ : MemLp (Prod.snd : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → _) 2 π :=
    hPfin.memLp_id.comp_measurePreserving ⟨measurable_snd, hπ.snd_eq⟩
  have hdist_int : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖z.1 - z.2‖ ^ 2) π := by
    have h1 : TauCeti.HasFiniteMoment 2 π.fst := hπ.fst_eq.symm ▸ hfin
    have h2 : TauCeti.HasFiniteMoment 2 π.snd := hπ.snd_eq.symm ▸ hPfin
    exact TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment h1 h2
  have hdist_le : ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, ‖z.2 - z.1‖ ^ 2 ∂π ≤ r ^ 2 := by
    have hsymm : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.2 - z.1‖ ^ 2) =
        fun z ↦ ‖z.1 - z.2‖ ^ 2 := by funext z; rw [norm_sub_rev]
    rw [hsymm]
    have hl : ∫⁻ z, edist z.1 z.2 ^ 2 ∂π ≤ ENNReal.ofReal (r ^ 2) := by
      have hlp : eLpNorm (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ edist z.1 z.2) 2 π ≤
          ENNReal.ofReal r := hπnorm ▸ hPdist
      have hrpow : (eLpNorm (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          edist z.1 z.2) 2 π) ^ 2 ≤ (ENNReal.ofReal r) ^ 2 := pow_left_mono 2 hlp
      have hsq : eLpNorm (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ edist z.1 z.2) 2 π ^ 2 =
          ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          measurable_edist.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, one_div]
        have h1 : (∫⁻ a, ‖edist a.1 a.2‖ₑ ^ (2 : ℝ) ∂π) ^ (2 : ℝ)⁻¹ =
            (∫⁻ a, edist a.1 a.2 ^ (2 : ℕ) ∂π) ^ (2 : ℝ)⁻¹ := by
          congr 1
          exact lintegral_congr fun a ↦ by rw [ENNReal.rpow_two, eNorm_eq_self]
        rw [h1, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        simp
      rw [hsq, ← ENNReal.ofReal_pow hr] at hrpow
      exact hrpow
    rw [TauCeti.lintegral_edist_sq_eq_ofReal_integral hdist_int] at hl
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg r)).mp hl
  have hpt (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
      z.2.ofLp ⬝ᵥ C *ᵥ z.2.ofLp ≤ γ * ‖z.2 - z.1‖ ^ 2 +
        z.1.ofLp ⬝ᵥ (γ ^ 2 • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹ - γ • (1 : Matrix ι ι ℝ)) *ᵥ
          z.1.ofLp := by
    have heq := quadForm_sub_gamma_dist_sq_eq hC hpos.isUnit z.1 z.2
    have hnonneg : 0 ≤ (z.2 - (γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹).toEuclideanLin z.1).ofLp ⬝ᵥ
        (γ • (1 : Matrix ι ι ℝ) - C) *ᵥ
          (z.2 - (γ • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹).toEuclideanLin z.1).ofLp :=
      hpos.posSemidef.dotProduct_mulVec_nonneg _
    linarith
  have hint₂ : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      z.2.ofLp ⬝ᵥ C *ᵥ z.2.ofLp) π :=
    integrable_bilinear_coord_mul hmem₂ hmem₂ C
  set D : Matrix ι ι ℝ := γ ^ 2 • (γ • (1 : Matrix ι ι ℝ) - C)⁻¹ - γ • (1 : Matrix ι ι ℝ)
  have hint₁ : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      z.1.ofLp ⬝ᵥ D *ᵥ z.1.ofLp) π :=
    integrable_bilinear_coord_mul hmem₁ hmem₁ D
  have hint_dist₂ : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      γ * ‖z.2 - z.1‖ ^ 2) π :=
    (hdist_int.congr (Filter.Eventually.of_forall fun z ↦ by rw [norm_sub_rev])).const_mul γ
  have hmono : ∫ z, z.2.ofLp ⬝ᵥ C *ᵥ z.2.ofLp ∂π ≤
      ∫ z, γ * ‖z.2 - z.1‖ ^ 2 + z.1.ofLp ⬝ᵥ D *ᵥ z.1.ofLp ∂π :=
    integral_mono hint₂ (hint_dist₂.add hint₁) hpt
  rw [integral_add hint_dist₂ hint₁, integral_const_mul] at hmono
  have hae₂ : AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι ↦ z.ofLp ⬝ᵥ C *ᵥ z.ofLp)
      (Measure.map Prod.snd π) := by
    rw [← Measure.snd, hπ.snd_eq]
    exact (integrable_quadForm_of_memLp hPfin.memLp_id C).aestronglyMeasurable
  have hae₁ : AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι ↦ z.ofLp ⬝ᵥ D *ᵥ z.ofLp)
      (Measure.map Prod.fst π) := by
    rw [← Measure.fst, hπ.fst_eq]
    exact (integrable_quadForm_of_memLp hfin.memLp_id D).aestronglyMeasurable
  have hlhs : ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ C *ᵥ z.ofLp ∂P =
      ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, z.2.ofLp ⬝ᵥ C *ᵥ z.2.ofLp ∂π := by
    rw [← hπ.snd_eq, Measure.snd, integral_map measurable_snd.aemeasurable hae₂]
  have hrhs₁ : ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, z.1.ofLp ⬝ᵥ D *ᵥ z.1.ofLp ∂π =
      (D * secondMomentMatrix P₀ id).trace := by
    have hmap : ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, z.1.ofLp ⬝ᵥ D *ᵥ z.1.ofLp ∂π =
        ∫ z : EuclideanSpace ℝ ι, z.ofLp ⬝ᵥ D *ᵥ z.ofLp ∂P₀ := by
      rw [← hπ.fst_eq, Measure.fst, integral_map measurable_fst.aemeasurable hae₁]
    rw [hmap, integral_quadForm_eq_trace_secondMoment hfin.memLp_id D]
  have htr : (D * secondMomentMatrix P₀ id).trace =
      γ ^ 2 * (secondMomentMatrix P₀ id * (γ • (1 : Matrix ι ι ℝ) - C)⁻¹).trace -
        γ * (secondMomentMatrix P₀ id).trace := by
    simp only [D, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.trace_mul_comm]
  rw [← hlhs, hrhs₁, htr] at hmono
  rw [sdqoDualObj_def]
  nlinarith

end WeakDuality

end

end Papers.arxiv_2307_04966
