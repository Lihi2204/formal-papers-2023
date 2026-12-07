module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15767.ConeSolvability
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Diagonal Operators and Hilbert Space Specialization (`sec:diagonal`)

Formalization of Section 4.3 (`sec:diagonal`, `L1265-1347`) from David Krieg and Peter Kritzer,
*Homogeneous algorithms and solvable problems on cones* (`arXiv:2311.15767`) (Section 4.3.1 on
pilot sample cones and `WeightedSeqSpace` lives in
`Papers.arxiv_2311_15767.PilotSampleCones`):

1. **Diagonal Banach operators (`sec:diagonal`, `L1269-1317`)**: `DiagonalOperatorData` for a
   continuous linear operator `S : ℱ →L[𝕂] 𝒢` mapping an unconditional Schauder basis `u` of `ℱ`
   to an unconditional Schauder basis `v` of `𝒢`, coordinate preservation `coord_map_eq`, series
   expansion `hasSum_map`, finite-set projections `basisProj` and `targetProj`, finite-dimensional
   restriction equivalence `restrictEquiv` with explicit inverse `restrictInvExt`, and complexity
   comparison `infoComp_basisProj_le`.
2. **Cone cost bound (`cor:cost-on-cone`, `L1321-1338`)**: `cor_cost_on_cone`, showing weak
   solvability on `inflationCone T t` with explicit two-factor complexity bound at every
   `f ∈ inflationCone T t` (including `f = 0`).
3. **Hilbert space specialization (`L1340-1347`)**: `hilbertScaledBasis`,
   `diagonalOperatorDataOfHilbert`, orthogonal projection norm `hilbertBasis_proj_norm_eq_one`,
   inverse singular-value norm `hilbert_restrictEquiv_symm_norm`, and `cor_cost_on_cone_hilbert`.

## Main declarations

* `Papers.arxiv_2311_15767.DiagonalOperatorData`,
  `Papers.arxiv_2311_15767.DiagonalOperatorData.hasSum_map`,
  `Papers.arxiv_2311_15767.DiagonalOperatorData.coord_map_eq`,
  `Papers.arxiv_2311_15767.DiagonalOperatorData.restrictEquiv`,
  `Papers.arxiv_2311_15767.DiagonalOperatorData.infoComp_basisProj_le`,
  `Papers.arxiv_2311_15767.DiagonalOperatorData.isUniformlySolvable_basisProj`.
* `Papers.arxiv_2311_15767.cor_cost_on_cone`.
* `Papers.arxiv_2311_15767.hilbertScaledBasis`,
  `Papers.arxiv_2311_15767.diagonalOperatorDataOfHilbert`,
  `Papers.arxiv_2311_15767.hilbertBasis_proj_norm_eq_one`,
  `Papers.arxiv_2311_15767.hilbert_restrictEquiv_symm_norm`,
  `Papers.arxiv_2311_15767.cor_cost_on_cone_hilbert`.

## Source correspondence

* `Krieg_Kritzer_Accepted_Manuscript_2024.tex` (`arXiv:2311.15767`):
  - Section 4.3 (`L1269-1317`): `DiagonalOperatorData` and `infoComp_basisProj_le`.
  - Section 4.3 (`L1321-1338`): `cor_cost_on_cone`.
  - Section 4.3 (`L1340-1347`): `hilbertScaledBasis` through `cor_cost_on_cone_hilbert`.

## Formalization notes

* `cor_cost_on_cone` and `cor_cost_on_cone_hilbert` (`cor:cost-on-cone`, `L1321-1347`) explicitly
  require `I₀.Nonempty` so that `‖T‖, ‖Q‖, ‖S₀⁻¹‖ > 0` (avoiding division by zero in `ε₀` and `c`,
  and ensuring `‖T‖ = ‖Q‖ = 1` and existence of `σ_min` in the Hilbert specialization).
-/

public section

namespace Papers.arxiv_2311_15767

noncomputable section

open scoped ENNReal Topology

/-! ### 1. Diagonal Banach Operators and Basis Projections (`sec:diagonal`, `L1269-1317`) -/

section DiagonalBanach

/-- Diagonal operator setting (`L1269-1275`): Banach spaces `ℱ`, `𝒢` over `𝕂` equipped with
unconditional Schauder bases `u`, `v` indexed by `I`, and a continuous linear operator
`S : ℱ →L[𝕂] 𝒢` satisfying `S (u k) = v k` for all `k : I`. -/
structure DiagonalOperatorData (𝕂 : Type*) [RCLike 𝕂] {I ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢] where
  /-- Unconditional Schauder basis of the domain `ℱ`. -/
  u : UnconditionalSchauderBasis I 𝕂 ℱ
  /-- Unconditional Schauder basis of the codomain `𝒢`. -/
  v : UnconditionalSchauderBasis I 𝕂 𝒢
  /-- Continuous linear solution operator `S : ℱ →L[𝕂] 𝒢`. -/
  S : ℱ →L[𝕂] 𝒢
  /-- Diagonal relation `S (u k) = v k`. -/
  diag : ∀ k : I, S (u k) = v k

namespace DiagonalOperatorData

variable {𝕂 : Type*} [RCLike 𝕂] {I ℱ 𝒢 : Type*}
variable [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [CompleteSpace ℱ]
variable [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
variable (d : DiagonalOperatorData 𝕂 (I := I) (ℱ := ℱ) (𝒢 := 𝒢))

/-- Unconditional series expansion of `S f` (`L1283-1286`):
`S f = ∑' k, u.coord k f • v k` along `SummationFilter.unconditional I`. -/
theorem hasSum_map (f : ℱ) :
    HasSum (fun k : I ↦ d.u.coord k f • d.v k) (d.S f) (SummationFilter.unconditional I) := by
  have hsum := d.S.hasSum (d.u.expansion f)
  simpa only [map_smul, d.diag] using hsum

/-- Coordinate functionals satisfy `v.coord k (S f) = u.coord k f` (`L1283-1286`). -/
theorem coord_map_eq (k : I) (f : ℱ) : d.v.coord k (d.S f) = d.u.coord k f := by
  classical
  have htend : Filter.Tendsto
      (fun A : Finset I ↦ ∑ j ∈ A, d.u.coord j f * d.v.coord k (d.v j))
      Filter.atTop (𝓝 (d.v.coord k (d.S f))) := by
    have hsum := (d.v.coord k).hasSum (d.hasSum_map f)
    simpa [HasSum, SummationFilter.unconditional, map_sum, map_smul, smul_eq_mul] using hsum
  have hev : ∀ᶠ A : Finset I in Filter.atTop,
      (∑ j ∈ A, d.u.coord j f * d.v.coord k (d.v j)) = d.u.coord k f := by
    refine Filter.eventually_atTop.mpr ⟨{k}, fun A hA ↦ ?_⟩
    have hkA : k ∈ A := hA (Finset.mem_singleton_self k)
    simp only [d.v.ortho, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, hkA, ↓reduceIte]
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Finite-index basis projection `T : ℱ →L[𝕂] ℱ` onto `span { u k | k ∈ I₀ }` (`L1287-1293`). -/
def basisProj (I₀ : Finset I) : ℱ →L[𝕂] ℱ :=
  d.u.proj I₀

theorem basisProj_def (I₀ : Finset I) : d.basisProj I₀ = d.u.proj I₀ := by
  rw [basisProj]

@[simp]
theorem basisProj_apply (I₀ : Finset I) (f : ℱ) :
    d.basisProj I₀ f = ∑ k ∈ I₀, d.u.coord k f • d.u k :=
  d.u.proj_apply I₀ f

/-- Finite-index target basis projection `Q : 𝒢 →L[𝕂] 𝒢` onto `span { v k | k ∈ I₀ }`. -/
def targetProj (I₀ : Finset I) : 𝒢 →L[𝕂] 𝒢 :=
  d.v.proj I₀

theorem targetProj_def (I₀ : Finset I) : d.targetProj I₀ = d.v.proj I₀ := by
  rw [targetProj]

@[simp]
theorem targetProj_apply (I₀ : Finset I) (g : 𝒢) :
    d.targetProj I₀ g = ∑ k ∈ I₀, d.v.coord k g • d.v k :=
  d.v.proj_apply I₀ g

/-- Intertwining identity `S (T f) = Q (S f)` (`L1310`). -/
theorem S_comp_basisProj (I₀ : Finset I) (f : ℱ) :
    d.S (d.basisProj I₀ f) = d.targetProj I₀ (d.S f) := by
  simp only [basisProj_apply, targetProj_apply, map_sum, map_smul, d.diag, d.coord_map_eq]

/-- Explicit continuous linear extension `S₀⁻¹_ext : 𝒢 →L[𝕂] ℱ` given by
`g ↦ ∑ k ∈ I₀, v.coord k g • u k`. -/
def restrictInvExt (I₀ : Finset I) : 𝒢 →L[𝕂] ℱ :=
  ∑ k ∈ I₀, (d.v.coord k).smulRight (d.u k)

theorem restrictInvExt_def (I₀ : Finset I) :
    d.restrictInvExt I₀ = ∑ k ∈ I₀, (d.v.coord k).smulRight (d.u k) := by
  rw [restrictInvExt]

@[simp]
theorem restrictInvExt_apply (I₀ : Finset I) (g : 𝒢) :
    d.restrictInvExt I₀ g = ∑ k ∈ I₀, d.v.coord k g • d.u k := by
  simp [restrictInvExt_def, sum_apply, ContinuousLinearMap.smulRight_apply]

private lemma basisProj_mem_self {I₀ : Finset I} {x : ℱ}
    (hx : x ∈ (d.basisProj I₀).toLinearMap.range) : d.basisProj I₀ x = x := by
  classical
  rcases hx with ⟨f, rfl⟩
  change d.u.proj I₀ (d.u.proj I₀ f) = d.u.proj I₀ f
  rw [d.u.proj_comp, Finset.inter_self]

private lemma targetProj_mem_self {I₀ : Finset I} {y : 𝒢}
    (hy : y ∈ (d.targetProj I₀).toLinearMap.range) : d.targetProj I₀ y = y := by
  classical
  rcases hy with ⟨g, rfl⟩
  change d.v.proj I₀ (d.v.proj I₀ g) = d.v.proj I₀ g
  rw [d.v.proj_comp, Finset.inter_self]

private lemma S_mem_targetRange {I₀ : Finset I} {x : ℱ}
    (hx : x ∈ (d.basisProj I₀).toLinearMap.range) :
    d.S x ∈ (d.targetProj I₀).toLinearMap.range := by
  rcases hx with ⟨f, rfl⟩
  refine ⟨d.S f, ?_⟩
  exact (d.S_comp_basisProj I₀ f).symm

private lemma restrictInvExt_mem_basisRange (I₀ : Finset I) (g : 𝒢) :
    d.restrictInvExt I₀ g ∈ (d.basisProj I₀).toLinearMap.range := by
  classical
  refine ⟨d.restrictInvExt I₀ g, ?_⟩
  change d.basisProj I₀ (d.restrictInvExt I₀ g) = d.restrictInvExt I₀ g
  simp only [basisProj_apply, restrictInvExt_apply, map_sum, map_smul, d.u.ortho,
    Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq']
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- Continuous linear equivalence `S₀` restricting `S` between `range T` and `range Q`, with
explicit inverse induced by `restrictInvExt I₀` (`L1294-1311`). -/
def restrictEquiv (I₀ : Finset I) :
    (d.basisProj I₀).toLinearMap.range ≃L[𝕂] (d.targetProj I₀).toLinearMap.range where
  toFun x := ⟨d.S x.1, d.S_mem_targetRange x.2⟩
  invFun y := ⟨d.restrictInvExt I₀ y.1, d.restrictInvExt_mem_basisRange I₀ y.1⟩
  map_add' x₁ x₂ := by ext; exact map_add d.S x₁.1 x₂.1
  map_smul' c x := by ext; exact map_smul d.S c x.1
  left_inv x := by
    ext
    simp only [restrictInvExt_apply, d.coord_map_eq, ← d.basisProj_apply]
    exact d.basisProj_mem_self x.2
  right_inv y := by
    ext
    simp only [restrictInvExt_apply, map_sum, map_smul, d.diag, ← d.targetProj_apply]
    exact d.targetProj_mem_self y.2
  continuous_toFun := (d.S.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((d.restrictInvExt I₀).continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem restrictEquiv_apply (I₀ : Finset I) (x : (d.basisProj I₀).toLinearMap.range) :
    ((d.restrictEquiv I₀ x : (d.targetProj I₀).toLinearMap.range) : 𝒢) = d.S x.1 := by
  dsimp only [restrictEquiv]; rfl

@[simp]
theorem restrictEquiv_symm_apply (I₀ : Finset I) (y : (d.targetProj I₀).toLinearMap.range) :
    (((d.restrictEquiv I₀).symm y : (d.basisProj I₀).toLinearMap.range) : ℱ) =
      d.restrictInvExt I₀ y.1 := by
  dsimp only [restrictEquiv]; rfl

/-- `restrictInvExt I₀ (Q g)` equals the value of `S₀⁻¹` on `Q g` (`L1306-1311`). -/
theorem restrictInvExt_targetProj (I₀ : Finset I) (g : 𝒢) :
    d.restrictInvExt I₀ (d.targetProj I₀ g) =
      (((d.restrictEquiv I₀).symm ⟨d.targetProj I₀ g, ⟨g, rfl⟩⟩ :
        (d.basisProj I₀).toLinearMap.range) : ℱ) := by
  rw [restrictEquiv_symm_apply]

/-- `restrictInvExt I₀` is invariant under precomposition with `targetProj I₀`. -/
theorem restrictInvExt_targetProj_eq (I₀ : Finset I) (g : 𝒢) :
    d.restrictInvExt I₀ (d.targetProj I₀ g) = d.restrictInvExt I₀ g := by
  classical
  simp only [restrictInvExt_apply, targetProj_apply, map_sum, map_smul, d.v.ortho,
    Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq']
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]

private lemma basisProj_eq_restrictEquiv_symm_targetProj (I₀ : Finset I) (f : ℱ) :
    d.basisProj I₀ f =
      (((d.restrictEquiv I₀).symm
        ⟨d.targetProj I₀ (d.S f), LinearMap.mem_range_self _ _⟩ :
        (d.basisProj I₀).toLinearMap.range) : ℱ) := by
  have heq : (⟨d.targetProj I₀ (d.S f), LinearMap.mem_range_self _ _⟩ :
      (d.targetProj I₀).toLinearMap.range) =
      d.restrictEquiv I₀ ⟨d.basisProj I₀ f, LinearMap.mem_range_self _ _⟩ := by
    ext; exact (d.S_comp_basisProj I₀ f).symm
  rw [heq, (d.restrictEquiv I₀).symm_apply_apply]

private lemma basisProj_eq_zero_of_norm_mul_eq_zero (I₀ : Finset I)
    (hM : ‖(d.restrictEquiv I₀).symm.toContinuousLinearMap‖ * ‖d.targetProj I₀‖ = 0)
    (f : ℱ) : d.basisProj I₀ f = 0 := by
  let S₀inv := (d.restrictEquiv I₀).symm.toContinuousLinearMap
  let yS : (d.targetProj I₀).toLinearMap.range :=
    ⟨d.targetProj I₀ (d.S f), LinearMap.mem_range_self _ _⟩
  rw [d.basisProj_eq_restrictEquiv_symm_targetProj I₀ f]
  apply norm_le_zero_iff.mp
  calc ‖((S₀inv yS : (d.basisProj I₀).toLinearMap.range) : ℱ)‖
      = ‖S₀inv yS‖ := Submodule.norm_coe _
    _ ≤ ‖S₀inv‖ * ‖yS‖ := S₀inv.le_opNorm yS
    _ = ‖S₀inv‖ * ‖d.targetProj I₀ (d.S f)‖ := by rw [← Submodule.norm_coe yS]
    _ ≤ ‖S₀inv‖ * (‖d.targetProj I₀‖ * ‖d.S f‖) :=
        mul_le_mul_of_nonneg_left ((d.targetProj I₀).le_opNorm _) (norm_nonneg _)
    _ = (‖S₀inv‖ * ‖d.targetProj I₀‖) * ‖d.S f‖ := (mul_assoc _ _ _).symm
    _ = 0 := by rw [hM, zero_mul]

/-- Complexity comparison (`L1312-1316`):
`comp(ε, T, B_ℱ, Λ) ≤ comp(ε / (‖S₀⁻¹‖ * ‖Q‖), S, B_ℱ, Λ)`. -/
theorem infoComp_basisProj_le (I₀ : Finset I) (Λ : Set (ℱ → 𝕂)) {ε : ℝ} (hε : 0 < ε) :
    infoComp ε (d.basisProj I₀) (Metric.closedBall (0 : ℱ) 1) Λ ≤
      infoComp
        (ε / (‖(d.restrictEquiv I₀).symm.toContinuousLinearMap‖ * ‖d.targetProj I₀‖))
        d.S (Metric.closedBall (0 : ℱ) 1) Λ := by
  let S₀inv : (d.targetProj I₀).toLinearMap.range →L[𝕂] (d.basisProj I₀).toLinearMap.range :=
    (d.restrictEquiv I₀).symm.toContinuousLinearMap
  let M : ℝ := ‖S₀inv‖ * ‖d.targetProj I₀‖
  change infoComp ε (d.basisProj I₀) (Metric.closedBall (0 : ℱ) 1) Λ ≤
    infoComp (ε / M) d.S (Metric.closedBall (0 : ℱ) 1) Λ
  have hM0 : 0 ≤ M := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases hM0.eq_or_lt with hM_eq | hM_pos
  · have hT0 : ∀ f : ℱ, d.basisProj I₀ f = 0 :=
      d.basisProj_eq_zero_of_norm_mul_eq_zero I₀ hM_eq.symm
    let A₀ : Alg 0 𝕂 ℱ ℱ Λ := Alg.mk nonempty_infoMapping_zero.some (fun _ ↦ 0)
    have hA₀ : worstCaseErr A₀.eval (d.basisProj I₀) (Metric.closedBall (0 : ℱ) 1) ≤
        ENNReal.ofReal ε := by
      rw [worstCaseErr_def]
      refine iSup₂_le fun f _ ↦ ?_
      simp [A₀, hT0 f]
    exact (infoComp_le_coe_of_exists ⟨A₀, hA₀⟩).trans (by simp)
  · rw [infoComp_def, infoComp_def]
    refine le_iInf₂ fun n ⟨A, hA⟩ ↦ ?_
    let M_n : Alg n 𝕂 ℱ ℱ Λ :=
      Alg.mk A.info (fun y ↦ d.restrictInvExt I₀ (d.targetProj I₀ (A.recovery y)))
    refine iInf₂_le n ⟨M_n, ?_⟩
    rw [worstCaseErr_def]
    refine iSup₂_le fun f hf ↦ ?_
    have hdiff_le : ‖d.basisProj I₀ f - M_n.eval f‖ ≤ M * ‖d.S f - A.eval f‖ := by
      let ydiff : (d.targetProj I₀).toLinearMap.range :=
        ⟨d.targetProj I₀ (d.S f - A.eval f), LinearMap.mem_range_self _ _⟩
      have h1 : d.basisProj I₀ f - M_n.eval f =
          ((S₀inv ydiff : (d.basisProj I₀).toLinearMap.range) : ℱ) := by
        have hMn_eq : M_n.eval f =
            (((d.restrictEquiv I₀).symm
              ⟨d.targetProj I₀ (A.eval f), LinearMap.mem_range_self _ _⟩ :
              (d.basisProj I₀).toLinearMap.range) : ℱ) := by
          rw [d.restrictEquiv_symm_apply I₀]
          dsimp only [M_n]
          rw [Alg.eval_apply, Alg.eval_apply]
        rw [d.basisProj_eq_restrictEquiv_symm_targetProj I₀ f, hMn_eq, ← AddSubgroupClass.coe_sub,
          ← map_sub]
        congr 1
        change (d.restrictEquiv I₀).symm _ = (d.restrictEquiv I₀).symm ydiff
        congr 1
        ext
        exact (map_sub (d.targetProj I₀) (d.S f) (A.eval f)).symm
      rw [h1]
      calc ‖((S₀inv ydiff : (d.basisProj I₀).toLinearMap.range) : ℱ)‖
          = ‖S₀inv ydiff‖ := Submodule.norm_coe _
        _ ≤ ‖S₀inv‖ * ‖ydiff‖ := S₀inv.le_opNorm ydiff
        _ = ‖S₀inv‖ * ‖d.targetProj I₀ (d.S f - A.eval f)‖ := by
            rw [← Submodule.norm_coe ydiff]
        _ ≤ ‖S₀inv‖ * (‖d.targetProj I₀‖ * ‖d.S f - A.eval f‖) :=
            mul_le_mul_of_nonneg_left ((d.targetProj I₀).le_opNorm _) (norm_nonneg _)
        _ = M * ‖d.S f - A.eval f‖ := (mul_assoc _ _ _).symm
    have hA_f : (‖d.S f - A.eval f‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (ε / M) :=
      (by rw [worstCaseErr_def]; exact le_iSup₂_of_le f hf le_rfl :
        _ ≤ worstCaseErr A.eval d.S (Metric.closedBall (0 : ℱ) 1)).trans hA
    have hA_f_real : ‖d.S f - A.eval f‖ ≤ ε / M := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hA_f
      exact (ENNReal.ofReal_le_ofReal_iff (div_pos hε hM_pos).le).mp hA_f
    have hMn_real : ‖d.basisProj I₀ f - M_n.eval f‖ ≤ ε := by
      calc ‖d.basisProj I₀ f - M_n.eval f‖ ≤ M * ‖d.S f - A.eval f‖ := hdiff_le
        _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hA_f_real hM_pos.le
        _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    simpa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] using ENNReal.ofReal_le_ofReal hMn_real

/-- If `(S, B_ℱ, Λ)` is uniformly solvable, then `(T, B_ℱ, Λ)` is uniformly solvable
(`L1306-1317`). -/
theorem isUniformlySolvable_basisProj (I₀ : Finset I) {Λ : Set (ℱ → 𝕂)}
    (hS : IsUniformlySolvable d.S (Metric.closedBall (0 : ℱ) 1) Λ) :
    IsUniformlySolvable (d.basisProj I₀) (Metric.closedBall (0 : ℱ) 1) Λ := by
  intro ε hε
  let M : ℝ := ‖(d.restrictEquiv I₀).symm.toContinuousLinearMap‖ * ‖d.targetProj I₀‖
  have hlt : infoComp ε (d.basisProj I₀) (Metric.closedBall (0 : ℱ) 1) Λ < ⊤ := by
    rcases (mul_nonneg (norm_nonneg _) (norm_nonneg _) : 0 ≤ M).eq_or_lt with hM0 | hMpos
    · have hT0 : ∀ f : ℱ, d.basisProj I₀ f = 0 :=
        d.basisProj_eq_zero_of_norm_mul_eq_zero I₀ hM0.symm
      let A₀ : Alg 0 𝕂 ℱ ℱ Λ := Alg.mk nonempty_infoMapping_zero.some (fun _ ↦ 0)
      have hA₀ : worstCaseErr A₀.eval (d.basisProj I₀) (Metric.closedBall (0 : ℱ) 1) ≤
          ENNReal.ofReal ε := by
        rw [worstCaseErr_def]
        refine iSup₂_le fun f _ ↦ ?_
        simp [A₀, hT0 f]
      exact (infoComp_le_coe_of_exists ⟨A₀, hA₀⟩).trans_lt (ENat.natCast_lt_top 0)
    · exact lt_of_le_of_lt (d.infoComp_basisProj_le I₀ Λ hε)
        (infoComp_lt_top_of_uniformlySolvable hS (div_pos hε hMpos))
  obtain ⟨m, A, _, hA⟩ := exists_alg_of_infoComp_lt_top hlt
  exact ⟨m, A, hA⟩

end DiagonalOperatorData

end DiagonalBanach

/-! ### 2. Corollary 2: Complexity Bound on Diagonal Cones (`cor:cost-on-cone`, `L1321-1338`) -/

section CostOnCone

private lemma exists_varAlg_solvable_complete {𝕂 ℱ 𝒢 ℋ : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    [NormedAddCommGroup ℋ] [NormedSpace 𝕂 ℋ] [CompleteSpace ℋ]
    {S : ℱ → 𝒢} {T : ℱ → ℋ} {Λ : Set (ℱ → 𝕂)} {t : ℝ}
    (hAss : GeneralConeAss 𝕂 S T Λ t)
    (hS : IsUniformlySolvable S (Metric.closedBall (0 : ℱ) 1) Λ)
    (hT : IsUniformlySolvable T (Metric.closedBall (0 : ℱ) 1) Λ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ (inflationCone T t),
      IsEpsApprox A S ε ∧
      (A.cost 0 : ℕ∞) ≤ infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ ∧
      ∀ f ∈ inflationCone T t, f ≠ 0 →
        (A.cost f : ℕ∞) ≤
          infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ +
            infoComp (ε / (7 * t * ‖T f‖)) S (Metric.closedBall (0 : ℱ) 1) Λ := by
  classical
  have ht := hAss.t_pos
  have h5t : 0 < 1 / (5 * t) := by positivity
  obtain ⟨m, Q₀, hm_eq, hQ₀_err⟩ := exists_alg_of_infoComp_lt_top
    (infoComp_lt_top_of_uniformlySolvable hT h5t)
  obtain ⟨Q_m, hQ_hom, hQ_err⟩ := exists_homNonAdap_alg_of_err_le
    (isLinearProblem_closedBall hAss.linear_aux hAss.linear_meas) Q₀ hQ₀_err
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hQ_err' :
      worstCaseErr Q_m.eval T (Metric.closedBall (0 : ℱ) 1) ≤ ENNReal.ofReal (1 / (2 * t)) := by
    refine hQ_err.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1; field_simp [ht.ne']; ring
  have hQ_full : ∀ f : ℱ, ‖T f - Q_m.eval f‖ ≤ (1 / (2 * t)) * ‖f‖ :=
    norm_sub_le_worstCaseErr_mul_norm hAss.linear_aux hQ_hom.2.isPosHomogeneous
      (by positivity) hQ_err'
  have hstep2 : ∀ q : ℋ,
      ∃ (k : ℕ) (Ak : Alg k 𝕂 ℱ 𝒢 Λ),
        (q ≠ 0 →
          (k : ℕ∞) =
            infoComp (ε / ((14 / 3 : ℝ) * t * ‖q‖)) S (Metric.closedBall (0 : ℱ) 1) Λ ∧
          IsPosHomogeneous 𝕂 Ak.eval ∧
          worstCaseErr Ak.eval S (Metric.closedBall (0 : ℱ) 1) ≤
            ENNReal.ofReal (ε / (2 * t * ‖q‖))) := by
    intro q
    by_cases hq : q = 0
    · exact ⟨0, ⟨nonempty_infoMapping_zero.some, fun _ ↦ 0⟩, fun h ↦ absurd hq h⟩
    · have hR : 0 < ε / ((14 / 3 : ℝ) * t * ‖q‖) :=
        div_pos hε (mul_pos (mul_pos (by norm_num) ht) (norm_pos_iff.mpr hq))
      obtain ⟨k, Ak₀, hk_eq, hAk₀_err⟩ := exists_alg_of_infoComp_lt_top
        (infoComp_lt_top_of_uniformlySolvable hS hR)
      obtain ⟨Ak, hAk_hom, hAk_err⟩ := exists_homNonAdap_alg_of_err_le
        (isLinearProblem_closedBall hAss.linear_sol hAss.linear_meas) Ak₀ hAk₀_err
        (by norm_num : (0 : ℝ) < 1 / 3)
      refine ⟨k, Ak, fun _ ↦ ⟨hk_eq.symm, hAk_hom.2.isPosHomogeneous, ?_⟩⟩
      refine hAk_err.trans_eq ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1; field_simp [ht.ne', (norm_pos_iff.mpr hq).ne']; ring
  let kFn : ℋ → ℕ := fun q ↦ (hstep2 q).choose
  let AFn : (q : ℋ) → Alg (kFn q) 𝕂 ℱ 𝒢 Λ := fun q ↦ (hstep2 q).choose_spec.choose
  have hAFn_hom : ∀ q ≠ 0, IsPosHomogeneous 𝕂 (AFn q).eval :=
    fun q hq ↦ ((hstep2 q).choose_spec.choose_spec hq).2.1
  have hAFn_err : ∀ q ≠ 0,
      worstCaseErr (AFn q).eval S (Metric.closedBall (0 : ℱ) 1) ≤
        ENNReal.ofReal (ε / (2 * t * ‖q‖)) :=
    fun q hq ↦ ((hstep2 q).choose_spec.choose_spec hq).2.2
  obtain ⟨A, hA_eps, hA_cost0, hA_cost_ne, _, _⟩ := varAlg_of_explicit_hom_algs
    hAss hε Q_m hQ_hom.2.isPosHomogeneous hQ_err' kFn AFn hAFn_hom hAFn_err
  refine ⟨A, hA_eps, ?_, ?_⟩
  · have hQ0 : Q_m.eval 0 = 0 := hQ_hom.2.map_zero
    have h0_mem : (0 : ℱ) ∈ inflationCone T t := by
      rw [mem_inflationCone_iff, hAss.linear_aux.map_zero, norm_zero, norm_zero, mul_zero]
    rw [hA_cost0 0 h0_mem hQ0, hm_eq]
  · intro f hf hf0
    have hQ_dom : ‖f‖ ≤ 2 * t * ‖Q_m.eval f‖ := by
      have htri : ‖T f‖ ≤ ‖Q_m.eval f‖ + ‖T f - Q_m.eval f‖ := by
        simpa using norm_add_le (Q_m.eval f) (T f - Q_m.eval f)
      have h1 : ‖f‖ ≤ t * ‖Q_m.eval f‖ + (1 / 2) * ‖f‖ := calc
        ‖f‖ ≤ t * ‖T f‖ := mem_inflationCone_iff.mp hf
        _ ≤ t * (‖Q_m.eval f‖ + ‖T f - Q_m.eval f‖) := mul_le_mul_of_nonneg_left htri ht.le
        _ ≤ t * (‖Q_m.eval f‖ + (1 / (2 * t)) * ‖f‖) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (hQ_full f)) ht.le
        _ = t * ‖Q_m.eval f‖ + (1 / 2) * ‖f‖ := by field_simp [ht.ne']
      linarith
    have hq0 : Q_m.eval f ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero, mul_zero] at hQ_dom
      exact hf0 (norm_le_zero_iff.mp hQ_dom)
    have hT_pos : 0 < ‖T f‖ := by
      have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      have hle := mem_inflationCone_iff.mp hf
      nlinarith
    have hQ_upper : ‖Q_m.eval f‖ ≤ (3 / 2) * ‖T f‖ := by
      calc ‖Q_m.eval f‖ = ‖T f - (T f - Q_m.eval f)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖T f‖ + ‖T f - Q_m.eval f‖ := norm_sub_le _ _
        _ ≤ ‖T f‖ + (1 / (2 * t)) * ‖f‖ := add_le_add le_rfl (hQ_full f)
        _ ≤ ‖T f‖ + (1 / (2 * t)) * (t * ‖T f‖) :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (mem_inflationCone_iff.mp hf) (by positivity))
        _ = (3 / 2) * ‖T f‖ := by field_simp [ht.ne']; ring
    have hR_le : (14 / 3 : ℝ) * t * ‖Q_m.eval f‖ ≤ 7 * t * ‖T f‖ := by
      nlinarith [mul_pos (by norm_num : (0 : ℝ) < 14 / 3) ht]
    have harg_le : ε / (7 * t * ‖T f‖) ≤ ε / ((14 / 3 : ℝ) * t * ‖Q_m.eval f‖) :=
      div_le_div_of_nonneg_left hε.le
        (mul_pos (mul_pos (by norm_num) ht) (norm_pos_iff.mpr hq0)) hR_le
    rw [hA_cost_ne f hf hq0, Nat.cast_add, hm_eq,
      ((hstep2 (Q_m.eval f)).choose_spec.choose_spec hq0).1]
    exact add_le_add le_rfl (infoComp_anti S (Metric.closedBall (0 : ℱ) 1) Λ harg_le)

/-- Corollary 2 (`cor:cost-on-cone`, `L1321-1338`): in the diagonal-operator setting on Banach
spaces `ℱ, 𝒢`, for any nonempty finite index set `I₀ ⊆ I`, if `(S, B_ℱ, Λ)` is uniformly
solvable, then `(S, 𝒞_t, Λ)` is weakly solvable, `ε₀ > 0`, `c > 0`, and for every `ε > 0` there is
an `ε`-approximating algorithm `A_ε` satisfying `(A_ε.cost 0 : ℕ∞) ≤ 2 * infoComp ε₀ S B_ℱ Λ`
and `(A_ε.cost f : ℕ∞) ≤ 2 * infoComp (min ε₀ (c * ε / ‖f‖)) S B_ℱ Λ` for all
`f ∈ 𝒞_t \ {0}`, with `ε₀ = (5 * t * ‖S₀⁻¹‖ * ‖Q‖)⁻¹` and `c = (7 * t * ‖T‖)⁻¹`. -/
theorem cor_cost_on_cone {𝕂 : Type*} [RCLike 𝕂] {I ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    (d : DiagonalOperatorData 𝕂 (I := I) (ℱ := ℱ) (𝒢 := 𝒢))
    (I₀ : Finset I) (hI₀ : I₀.Nonempty)
    {Λ : Set (ℱ → 𝕂)} (hΛ : ∀ L ∈ Λ, IsLinearMap 𝕂 L)
    {t : ℝ} (ht : 0 < t)
    (hS : IsUniformlySolvable d.S (Metric.closedBall (0 : ℱ) 1) Λ) :
    let T := d.basisProj I₀
    let Q := d.targetProj I₀
    let S₀ := d.restrictEquiv I₀
    let C_t := inflationCone T t
    let ε₀ : ℝ := (5 * t * ‖S₀.symm.toContinuousLinearMap‖ * ‖Q‖)⁻¹
    let c : ℝ := (7 * t * ‖T‖)⁻¹
    0 < ε₀ ∧ 0 < c ∧ IsWeaklySolvable d.S C_t Λ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ C_t,
          IsEpsApprox A d.S ε ∧
          (A.cost 0 : ℕ∞) ≤ 2 * infoComp ε₀ d.S (Metric.closedBall (0 : ℱ) 1) Λ ∧
          ∀ f ∈ C_t, f ≠ 0 →
            (A.cost f : ℕ∞) ≤
              2 * infoComp (min ε₀ (c * ε / ‖f‖)) d.S (Metric.closedBall (0 : ℱ) 1) Λ := by
  classical
  intro T Q S₀ C_t ε₀ c
  obtain ⟨k₀, hk₀⟩ := hI₀
  have huk₀_ne : d.u k₀ ≠ 0 := by
    intro hz
    have h1 : (1 : 𝕂) = 0 := by
      have ho := d.u.ortho k₀ k₀
      rw [Pi.single_eq_same, hz, map_zero] at ho
      exact ho.symm
    exact one_ne_zero h1
  have hvk₀_ne : d.v k₀ ≠ 0 := by
    intro hz
    have h1 : (1 : 𝕂) = 0 := by
      have ho := d.v.ortho k₀ k₀
      rw [Pi.single_eq_same, hz, map_zero] at ho
      exact ho.symm
    exact one_ne_zero h1
  have hTu : T (d.u k₀) = d.u k₀ := by
    rw [DiagonalOperatorData.basisProj_apply]
    simp only [d.u.ortho]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd hk₀ h
  have hQv : Q (d.v k₀) = d.v k₀ := by
    rw [DiagonalOperatorData.targetProj_apply]
    simp only [d.v.ortho]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd hk₀ h
  have hT_pos : 0 < ‖T‖ := by
    have hle := T.le_opNorm (d.u k₀)
    rw [hTu] at hle
    exact pos_of_mul_pos_left (lt_of_lt_of_le (norm_pos_iff.mpr huk₀_ne) hle) (norm_nonneg _)
  have hQ_pos : 0 < ‖Q‖ := by
    have hle := Q.le_opNorm (d.v k₀)
    rw [hQv] at hle
    exact pos_of_mul_pos_left (lt_of_lt_of_le (norm_pos_iff.mpr hvk₀_ne) hle) (norm_nonneg _)
  have hS0_pos : 0 < ‖S₀.symm.toContinuousLinearMap‖ := by
    let y₀ : Q.toLinearMap.range := ⟨d.v k₀, ⟨d.v k₀, hQv⟩⟩
    have hsymm : (S₀.symm.toContinuousLinearMap y₀ : ℱ) = d.u k₀ := by
      change ((d.restrictEquiv I₀).symm y₀ : ℱ) = d.u k₀
      rw [d.restrictEquiv_symm_apply I₀, d.restrictInvExt_apply]
      simp only [y₀, d.v.ortho]
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd hk₀ h
    have hnorm_symm : ‖S₀.symm.toContinuousLinearMap y₀‖ = ‖d.u k₀‖ := by
      rw [← hsymm]; exact (Submodule.norm_coe _).symm
    have hle := S₀.symm.toContinuousLinearMap.le_opNorm y₀
    rw [hnorm_symm] at hle
    exact pos_of_mul_pos_left (lt_of_lt_of_le (norm_pos_iff.mpr huk₀_ne) hle) (norm_nonneg _)
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hAss : GeneralConeAss 𝕂 d.S T Λ t :=
    ⟨ht, d.S.toLinearMap.isLinear, T.toLinearMap.isLinear, hΛ⟩
  have hT_solv : IsUniformlySolvable T (Metric.closedBall (0 : ℱ) 1) Λ :=
    d.isUniformlySolvable_basisProj I₀ hS
  have hm_le : infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ ≤
      infoComp ε₀ d.S (Metric.closedBall (0 : ℱ) 1) Λ := by
    have hcomp := d.infoComp_basisProj_le I₀ Λ (by positivity : 0 < 1 / (5 * t))
    refine hcomp.trans_eq ?_
    congr 1
    simp only [ε₀, S₀, Q, div_eq_mul_inv, one_mul, mul_inv, mul_assoc]
  refine ⟨hε₀_pos, hc_pos, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨A, hA_eps, _, _⟩ := exists_varAlg_solvable_complete hAss hS hT_solv hε
    exact ⟨A, hA_eps⟩
  · obtain ⟨A, hA_eps, hA0, hAf⟩ := exists_varAlg_solvable_complete hAss hS hT_solv hε
    refine ⟨A, hA_eps, ?_, fun f hf hf0 ↦ ?_⟩
    · calc (A.cost 0 : ℕ∞)
          ≤ infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ := hA0
        _ ≤ infoComp ε₀ d.S (Metric.closedBall (0 : ℱ) 1) Λ := hm_le
        _ ≤ 2 * infoComp ε₀ d.S (Metric.closedBall (0 : ℱ) 1) Λ :=
            le_mul_of_one_le_left' (by norm_num)
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      have hTf_pos : 0 < ‖T f‖ := by
        have hle := mem_inflationCone_iff.mp hf
        nlinarith
      have hTf_le : ‖T f‖ ≤ ‖T‖ * ‖f‖ := T.le_opNorm f
      have hmin1 : min ε₀ (c * ε / ‖f‖) ≤ ε₀ := min_le_left _ _
      have hmin2 : min ε₀ (c * ε / ‖f‖) ≤ ε / (7 * t * ‖T f‖) := by
        refine (min_le_right _ _).trans ?_
        have hden_le : 7 * t * ‖T f‖ ≤ 7 * t * (‖T‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left hTf_le (by positivity)
        have hdiv := div_le_div_of_nonneg_left hε.le (mul_pos (mul_pos (by norm_num) ht) hTf_pos)
          hden_le
        refine le_of_eq_of_le ?_ hdiv
        dsimp only [c]
        field_simp [ht.ne', hT_pos.ne', hf_pos.ne']
      calc (A.cost f : ℕ∞)
          ≤ infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ +
              infoComp (ε / (7 * t * ‖T f‖)) d.S (Metric.closedBall (0 : ℱ) 1) Λ :=
              hAf f hf hf0
        _ ≤ infoComp ε₀ d.S (Metric.closedBall (0 : ℱ) 1) Λ +
              infoComp (ε / (7 * t * ‖T f‖)) d.S (Metric.closedBall (0 : ℱ) 1) Λ :=
              add_le_add hm_le le_rfl
        _ ≤ infoComp (min ε₀ (c * ε / ‖f‖)) d.S (Metric.closedBall (0 : ℱ) 1) Λ +
              infoComp (min ε₀ (c * ε / ‖f‖)) d.S (Metric.closedBall (0 : ℱ) 1) Λ :=
              add_le_add (infoComp_anti d.S _ Λ hmin1) (infoComp_anti d.S _ Λ hmin2)
        _ = 2 * infoComp (min ε₀ (c * ε / ‖f‖)) d.S (Metric.closedBall (0 : ℱ) 1) Λ :=
            (two_mul _).symm

end CostOnCone

/-! ### 3. Hilbert Space Specialization (`L1340-1347`) -/

section HilbertSpecialization

/-- Rescaled unconditional Schauder basis `k ↦ (σ k : 𝕂) • v k` on a Hilbert space `𝒢`, with
coordinate functionals `k ↦ (σ k : 𝕂)⁻¹ • innerSL 𝕂 (v k)`. -/
def hilbertScaledBasis {I 𝕂 𝒢 : Type*} [RCLike 𝕂]
    [NormedAddCommGroup 𝒢] [InnerProductSpace 𝕂 𝒢]
    (v : HilbertBasis I 𝕂 𝒢) (σ : I → ℝ) (hσ : ∀ k, 0 < σ k) :
    UnconditionalSchauderBasis I 𝕂 𝒢 where
  basis k := (σ k : 𝕂) • v k
  coord k := ((σ k : 𝕂)⁻¹) • innerSL 𝕂 (v k)
  ortho i j := by
    classical
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_right]
    have horth := orthonormal_iff_ite.mp v.orthonormal i j
    rw [horth, Pi.single_apply]
    split_ifs with h
    · subst h
      rw [mul_one, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ i).ne')]
    · simp
  expansion g := by
    have hfun : (fun k : I ↦
        (((σ k : 𝕂)⁻¹ • innerSL 𝕂 (v k)) g) • ((σ k : 𝕂) • v k)) =
        fun k : I ↦ inner 𝕂 (v k) g • v k := by
      ext k
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, smul_smul]
      rw [mul_right_comm, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ k).ne'), one_mul]
    simpa only [hfun, HilbertBasis.toUnconditionalSchauderBasis_basis,
      HilbertBasis.toUnconditionalSchauderBasis_coord, innerSL_apply_apply] using
      v.toUnconditionalSchauderBasis.expansion g

@[simp]
theorem hilbertScaledBasis_basis {I 𝕂 𝒢 : Type*} [RCLike 𝕂]
    [NormedAddCommGroup 𝒢] [InnerProductSpace 𝕂 𝒢]
    (v : HilbertBasis I 𝕂 𝒢) (σ : I → ℝ) (hσ : ∀ k, 0 < σ k) (k : I) :
    hilbertScaledBasis v σ hσ k = (σ k : 𝕂) • v k := by
  dsimp only [hilbertScaledBasis]

@[simp]
theorem hilbertScaledBasis_coord {I 𝕂 𝒢 : Type*} [RCLike 𝕂]
    [NormedAddCommGroup 𝒢] [InnerProductSpace 𝕂 𝒢]
    (v : HilbertBasis I 𝕂 𝒢) (σ : I → ℝ) (hσ : ∀ k, 0 < σ k) (k : I) (g : 𝒢) :
    (hilbertScaledBasis v σ hσ).coord k g = (σ k : 𝕂)⁻¹ * inner 𝕂 (v k) g := by
  simp only [hilbertScaledBasis, smul_apply, innerSL_apply_apply, smul_eq_mul]

@[simp]
theorem hilbertScaledBasis_proj {I 𝕂 𝒢 : Type*} [RCLike 𝕂]
    [NormedAddCommGroup 𝒢] [InnerProductSpace 𝕂 𝒢]
    (v : HilbertBasis I 𝕂 𝒢) (σ : I → ℝ) (hσ : ∀ k, 0 < σ k) (I₀ : Finset I) :
    (hilbertScaledBasis v σ hσ).proj I₀ = v.toUnconditionalSchauderBasis.proj I₀ := by
  ext g
  simp only [GeneralSchauderBasis.proj_apply, hilbertScaledBasis_coord,
    hilbertScaledBasis_basis, HilbertBasis.toUnconditionalSchauderBasis_basis,
    HilbertBasis.toUnconditionalSchauderBasis_coord, innerSL_apply_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, mul_right_comm, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ k).ne'), one_mul]

/-- Construct `DiagonalOperatorData` from Hilbert bases `u, v` and positive singular values
`σ : I → ℝ` satisfying `S (u k) = (σ k : 𝕂) • v k` (`L1275-1276`, `L1340-1346`). -/
def diagonalOperatorDataOfHilbert {𝕂 : Type*} [RCLike 𝕂] {I ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [InnerProductSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [InnerProductSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    (u : HilbertBasis I 𝕂 ℱ) (v : HilbertBasis I 𝕂 𝒢)
    (σ : I → ℝ) (hσ : ∀ k, 0 < σ k)
    (S : ℱ →L[𝕂] 𝒢) (hdiag : ∀ k : I, S (u k) = (σ k : 𝕂) • v k) :
    DiagonalOperatorData 𝕂 (I := I) (ℱ := ℱ) (𝒢 := 𝒢) where
  u := u.toUnconditionalSchauderBasis
  v := hilbertScaledBasis v σ hσ
  S := S
  diag := hdiag

@[simp]
theorem diagonalOperatorDataOfHilbert_S {𝕂 : Type*} [RCLike 𝕂] {I ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [InnerProductSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [InnerProductSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    (u : HilbertBasis I 𝕂 ℱ) (v : HilbertBasis I 𝕂 𝒢)
    (σ : I → ℝ) (hσ : ∀ k, 0 < σ k)
    (S : ℱ →L[𝕂] 𝒢) (hdiag : ∀ k : I, S (u k) = (σ k : 𝕂) • v k) :
    (diagonalOperatorDataOfHilbert u v σ hσ S hdiag).S = S := by
  dsimp only [diagonalOperatorDataOfHilbert]

@[simp]
theorem diagonalOperatorDataOfHilbert_u {𝕂 : Type*} [RCLike 𝕂] {I ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [InnerProductSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [InnerProductSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    (u : HilbertBasis I 𝕂 ℱ) (v : HilbertBasis I 𝕂 𝒢)
    (σ : I → ℝ) (hσ : ∀ k, 0 < σ k)
    (S : ℱ →L[𝕂] 𝒢) (hdiag : ∀ k : I, S (u k) = (σ k : 𝕂) • v k) :
    (diagonalOperatorDataOfHilbert u v σ hσ S hdiag).u = u.toUnconditionalSchauderBasis := by
  dsimp only [diagonalOperatorDataOfHilbert]

@[simp]
theorem diagonalOperatorDataOfHilbert_v {𝕂 : Type*} [RCLike 𝕂] {I ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [InnerProductSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [InnerProductSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    (u : HilbertBasis I 𝕂 ℱ) (v : HilbertBasis I 𝕂 𝒢)
    (σ : I → ℝ) (hσ : ∀ k, 0 < σ k)
    (S : ℱ →L[𝕂] 𝒢) (hdiag : ∀ k : I, S (u k) = (σ k : 𝕂) • v k) :
    (diagonalOperatorDataOfHilbert u v σ hσ S hdiag).v = hilbertScaledBasis v σ hσ := by
  dsimp only [diagonalOperatorDataOfHilbert]

@[simp]
theorem diagonalOperatorDataOfHilbert_basisProj {𝕂 : Type*} [RCLike 𝕂] {I ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [InnerProductSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [InnerProductSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    (u : HilbertBasis I 𝕂 ℱ) (v : HilbertBasis I 𝕂 𝒢)
    (σ : I → ℝ) (hσ : ∀ k, 0 < σ k)
    (S : ℱ →L[𝕂] 𝒢) (hdiag : ∀ k : I, S (u k) = (σ k : 𝕂) • v k) (I₀ : Finset I) :
    (diagonalOperatorDataOfHilbert u v σ hσ S hdiag).basisProj I₀ =
      u.toUnconditionalSchauderBasis.proj I₀ := by
  rw [DiagonalOperatorData.basisProj_def, diagonalOperatorDataOfHilbert_u]

@[simp]
theorem diagonalOperatorDataOfHilbert_targetProj {𝕂 : Type*} [RCLike 𝕂] {I ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [InnerProductSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [InnerProductSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    (u : HilbertBasis I 𝕂 ℱ) (v : HilbertBasis I 𝕂 𝒢)
    (σ : I → ℝ) (hσ : ∀ k, 0 < σ k)
    (S : ℱ →L[𝕂] 𝒢) (hdiag : ∀ k : I, S (u k) = (σ k : 𝕂) • v k) (I₀ : Finset I) :
    (diagonalOperatorDataOfHilbert u v σ hσ S hdiag).targetProj I₀ =
      v.toUnconditionalSchauderBasis.proj I₀ := by
  rw [DiagonalOperatorData.targetProj_def, diagonalOperatorDataOfHilbert_v, hilbertScaledBasis_proj]

/-- Any finite-set projection of a `HilbertBasis` has operator norm at most `1`. -/
theorem hilbertBasis_proj_norm_le_one {I 𝕂 E : Type*} [RCLike 𝕂]
    [NormedAddCommGroup E] [InnerProductSpace 𝕂 E]
    (b : HilbertBasis I 𝕂 E) (I₀ : Finset I) :
    ‖b.toUnconditionalSchauderBasis.proj I₀‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hrepr : b.repr (b.toUnconditionalSchauderBasis.proj I₀ x) =
      ∑ k ∈ I₀, lp.single 2 k (b.repr x k) := by
    simp only [GeneralSchauderBasis.proj_apply,
      HilbertBasis.toUnconditionalSchauderBasis_basis,
      HilbertBasis.toUnconditionalSchauderBasis_coord, innerSL_apply_apply,
      ← b.repr_apply_apply, map_sum, map_smul, b.repr_self]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  have hnorm_sq : ‖b.toUnconditionalSchauderBasis.proj I₀ x‖ ^ (2 : ℝ≥0∞).toReal ≤
      ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
    calc ‖b.toUnconditionalSchauderBasis.proj I₀ x‖ ^ (2 : ℝ≥0∞).toReal
        = ‖b.repr (b.toUnconditionalSchauderBasis.proj I₀ x)‖ ^ (2 : ℝ≥0∞).toReal := by
            rw [b.repr.norm_map]
      _ = ‖∑ k ∈ I₀, lp.single 2 k (b.repr x k)‖ ^ (2 : ℝ≥0∞).toReal := by rw [hrepr]
      _ = ∑ k ∈ I₀, ‖b.repr x k‖ ^ (2 : ℝ≥0∞).toReal := lp.norm_sum_single h2 (b.repr x) I₀
      _ ≤ ‖b.repr x‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow h2 (b.repr x) I₀
      _ = ‖x‖ ^ (2 : ℝ≥0∞).toReal := by rw [b.repr.norm_map]
  simpa using (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) h2).mp hnorm_sq

/-- Any nonempty finite-set projection of a `HilbertBasis` has operator norm equal to `1`
(`L1340`). -/
theorem hilbertBasis_proj_norm_eq_one {I 𝕂 E : Type*} [RCLike 𝕂]
    [NormedAddCommGroup E] [InnerProductSpace 𝕂 E]
    (b : HilbertBasis I 𝕂 E) {I₀ : Finset I} (hI₀ : I₀.Nonempty) :
    ‖b.toUnconditionalSchauderBasis.proj I₀‖ = 1 := by
  classical
  refine le_antisymm (hilbertBasis_proj_norm_le_one b I₀) ?_
  obtain ⟨k₀, hk₀⟩ := hI₀
  have hfix : b.toUnconditionalSchauderBasis.proj I₀ (b k₀) = b k₀ := by
    rw [← HilbertBasis.toUnconditionalSchauderBasis_basis (b := b),
      GeneralSchauderBasis.proj_apply_basis_mem, ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h]
  have hunit : ‖b k₀‖ = 1 := b.orthonormal.norm_eq_one k₀
  calc (1 : ℝ) = ‖b k₀‖ := hunit.symm
    _ = ‖b.toUnconditionalSchauderBasis.proj I₀ (b k₀)‖ := by rw [hfix]
    _ ≤ ‖b.toUnconditionalSchauderBasis.proj I₀‖ * ‖b k₀‖ :=
        (b.toUnconditionalSchauderBasis.proj I₀).le_opNorm (b k₀)
    _ = ‖b.toUnconditionalSchauderBasis.proj I₀‖ := by rw [hunit, mul_one]

/-- In the Hilbert space setting, `‖S₀⁻¹‖ = (min_{k ∈ I₀} σ k)⁻¹` (`L1340-1341`). -/
theorem hilbert_restrictEquiv_symm_norm {𝕂 : Type*} [RCLike 𝕂] {I ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [InnerProductSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [InnerProductSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    (u : HilbertBasis I 𝕂 ℱ) (v : HilbertBasis I 𝕂 𝒢)
    (σ : I → ℝ) (hσ : ∀ k, 0 < σ k)
    (S : ℱ →L[𝕂] 𝒢) (hdiag : ∀ k : I, S (u k) = (σ k : 𝕂) • v k)
    {I₀ : Finset I} (hI₀ : I₀.Nonempty) :
    ‖((diagonalOperatorDataOfHilbert u v σ hσ S hdiag).restrictEquiv I₀).symm.toContinuousLinearMap‖
      = (I₀.inf' hI₀ σ)⁻¹ := by
  classical
  let d := diagonalOperatorDataOfHilbert u v σ hσ S hdiag
  let σ_min : ℝ := I₀.inf' hI₀ σ
  have hσ_min_pos : 0 < σ_min := (Finset.lt_inf'_iff hI₀).mpr fun k _ ↦ hσ k
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ_min_pos.le) fun y ↦ ?_
    have hrepr : u.repr (((d.restrictEquiv I₀).symm y :
        (d.basisProj I₀).toLinearMap.range) : ℱ) =
        ∑ k ∈ I₀, lp.single 2 k ((σ k : 𝕂)⁻¹ * v.repr y.1 k) := by
      simp only [DiagonalOperatorData.restrictEquiv_symm_apply,
        DiagonalOperatorData.restrictInvExt_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcoord : d.v.coord k y.1 = (σ k : 𝕂)⁻¹ * v.repr y.1 k := by
        dsimp only [d]
        rw [diagonalOperatorDataOfHilbert_v, hilbertScaledBasis_coord, v.repr_apply_apply]
      have hu : d.u k = u k := by
        dsimp only [d]
        rw [diagonalOperatorDataOfHilbert_u, HilbertBasis.toUnconditionalSchauderBasis_basis]
      rw [hcoord, hu, u.repr_self, ← lp.single_smul, smul_eq_mul, mul_one]
    have hnorm_sq :
        ‖(d.restrictEquiv I₀).symm.toContinuousLinearMap y‖ ^ (2 : ℝ≥0∞).toReal ≤
          (σ_min⁻¹ * ‖y‖) ^ (2 : ℝ≥0∞).toReal := by
      calc ‖(d.restrictEquiv I₀).symm.toContinuousLinearMap y‖ ^ (2 : ℝ≥0∞).toReal
          = ‖u.repr (((d.restrictEquiv I₀).symm y :
              (d.basisProj I₀).toLinearMap.range) : ℱ)‖ ^ (2 : ℝ≥0∞).toReal := by
              rw [ContinuousLinearEquiv.coe_coe, ← Submodule.norm_coe, u.repr.norm_map]
        _ = ‖∑ k ∈ I₀, lp.single 2 k ((σ k : 𝕂)⁻¹ * v.repr y.1 k)‖ ^ (2 : ℝ≥0∞).toReal := by
              rw [hrepr]
        _ = ∑ k ∈ I₀, ‖(σ k : 𝕂)⁻¹ * v.repr y.1 k‖ ^ (2 : ℝ≥0∞).toReal :=
              lp.norm_sum_single h2 _ I₀
        _ ≤ ∑ k ∈ I₀, (σ_min⁻¹ * ‖v.repr y.1 k‖) ^ (2 : ℝ≥0∞).toReal := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hinv_le : (σ k)⁻¹ ≤ σ_min⁻¹ :=
                inv_anti₀ hσ_min_pos (Finset.inf'_le σ hk)
              have hterm : ‖(σ k : 𝕂)⁻¹ * v.repr y.1 k‖ ≤ σ_min⁻¹ * ‖v.repr y.1 k‖ := by
                rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hσ k)]
                exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
              exact Real.rpow_le_rpow (norm_nonneg _) hterm h2.le
        _ = σ_min⁻¹ ^ (2 : ℝ≥0∞).toReal * ∑ k ∈ I₀, ‖v.repr y.1 k‖ ^ (2 : ℝ≥0∞).toReal := by
              simp only [Real.mul_rpow (inv_nonneg.mpr hσ_min_pos.le) (norm_nonneg _),
                Finset.mul_sum]
        _ ≤ σ_min⁻¹ ^ (2 : ℝ≥0∞).toReal * ‖v.repr y.1‖ ^ (2 : ℝ≥0∞).toReal :=
              mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow h2 (v.repr y.1) I₀)
                (by positivity)
        _ = (σ_min⁻¹ * ‖y‖) ^ (2 : ℝ≥0∞).toReal := by
              rw [v.repr.norm_map, Real.mul_rpow (inv_nonneg.mpr hσ_min_pos.le) (norm_nonneg _),
                ← Submodule.norm_coe y]
    exact (Real.rpow_le_rpow_iff (norm_nonneg _)
      (mul_nonneg (inv_nonneg.mpr hσ_min_pos.le) (norm_nonneg _)) h2).mp hnorm_sq
  · obtain ⟨k₀, hk₀, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hI₀ σ
    have hvk₀_mem : v k₀ ∈ (d.targetProj I₀).toLinearMap.range := by
      refine ⟨v k₀, ?_⟩
      change d.targetProj I₀ (v k₀) = v k₀
      rw [diagonalOperatorDataOfHilbert_targetProj,
        ← HilbertBasis.toUnconditionalSchauderBasis_basis (b := v),
        GeneralSchauderBasis.proj_apply_basis_mem, ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h]
    let y₀ : (d.targetProj I₀).toLinearMap.range := ⟨v k₀, hvk₀_mem⟩
    have hy₀_norm : ‖y₀‖ = 1 := by
      rw [← Submodule.norm_coe y₀]
      exact v.orthonormal.norm_eq_one k₀
    have hsymm_y₀ : (((d.restrictEquiv I₀).symm y₀ :
        (d.basisProj I₀).toLinearMap.range) : ℱ) = (σ k₀ : 𝕂)⁻¹ • u k₀ := by
      rw [DiagonalOperatorData.restrictEquiv_symm_apply, DiagonalOperatorData.restrictInvExt_apply]
      have hcoord : ∀ k, d.v.coord k y₀.1 = (σ k : 𝕂)⁻¹ * inner 𝕂 (v k) (v k₀) := fun k ↦ by
        dsimp only [d]; rw [diagonalOperatorDataOfHilbert_v, hilbertScaledBasis_coord]
      have hu : ∀ k, d.u k = u k := fun k ↦ by
        dsimp only [d]
        rw [diagonalOperatorDataOfHilbert_u, HilbertBasis.toUnconditionalSchauderBasis_basis]
      simp_rw [hcoord, hu]
      have horth := orthonormal_iff_ite.mp v.orthonormal
      simp only [horth, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', hk₀,
        ↓reduceIte]
    have hnorm_symm : ‖(d.restrictEquiv I₀).symm.toContinuousLinearMap y₀‖ = σ_min⁻¹ := by
      rw [ContinuousLinearEquiv.coe_coe, ← Submodule.norm_coe, hsymm_y₀,
        norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hσ k₀), u.orthonormal.norm_eq_one k₀,
        mul_one]
      dsimp only [σ_min]; rw [hk₀_eq]
    calc σ_min⁻¹ = ‖(d.restrictEquiv I₀).symm.toContinuousLinearMap y₀‖ := hnorm_symm.symm
      _ ≤ ‖(d.restrictEquiv I₀).symm.toContinuousLinearMap‖ * ‖y₀‖ :=
          (d.restrictEquiv I₀).symm.toContinuousLinearMap.le_opNorm y₀
      _ = ‖(d.restrictEquiv I₀).symm.toContinuousLinearMap‖ := by rw [hy₀_norm, mul_one]

/-- Hilbert space specialization of Corollary 2 (`L1340-1347`): for Hilbert bases `u, v` and
`S (u k) = (σ k : 𝕂) • v k` with `σ_min = min_{k ∈ I₀} σ k > 0`, `‖T‖ = ‖Q‖ = 1` and
`‖S₀⁻¹‖ = σ_min⁻¹`, giving `(A_ε.cost 0 : ℕ∞) ≤ 2 * infoComp (σ_min / (5 * t)) S B_ℱ Λ`,
`(A_ε.cost f : ℕ∞) ≤ 2 * infoComp (min (σ_min / (5 * t)) (ε / (7 * t * ‖f‖))) S B_ℱ Λ` for
`f ∈ 𝒞_t \ {0}`, and `cost(A_ε, f) ≤ 2 * comp(ε / (7 * t * ‖f‖), S, B_ℱ, Λ)` whenever
`0 < ε < σ_min * ‖f‖`. -/
theorem cor_cost_on_cone_hilbert {𝕂 : Type*} [RCLike 𝕂] {I ℱ 𝒢 : Type*}
    [NormedAddCommGroup ℱ] [InnerProductSpace 𝕂 ℱ] [CompleteSpace ℱ]
    [NormedAddCommGroup 𝒢] [InnerProductSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    (u : HilbertBasis I 𝕂 ℱ) (v : HilbertBasis I 𝕂 𝒢)
    (σ : I → ℝ) (hσ : ∀ k, 0 < σ k)
    (S : ℱ →L[𝕂] 𝒢) (hdiag : ∀ k : I, S (u k) = (σ k : 𝕂) • v k)
    {I₀ : Finset I} (hI₀ : I₀.Nonempty)
    {Λ : Set (ℱ → 𝕂)} (hΛ : ∀ L ∈ Λ, IsLinearMap 𝕂 L)
    {t : ℝ} (ht : 0 < t)
    (hS : IsUniformlySolvable S (Metric.closedBall (0 : ℱ) 1) Λ) :
    let T := u.toUnconditionalSchauderBasis.proj I₀
    let C_t := inflationCone T t
    let σ_min := I₀.inf' hI₀ σ
    IsWeaklySolvable S C_t Λ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ C_t,
          IsEpsApprox A S ε ∧
          (A.cost 0 : ℕ∞) ≤
            2 * infoComp (σ_min / (5 * t)) S (Metric.closedBall (0 : ℱ) 1) Λ ∧
          (∀ f ∈ C_t, f ≠ 0 →
            (A.cost f : ℕ∞) ≤
              2 * infoComp (min (σ_min / (5 * t)) (ε / (7 * t * ‖f‖)))
                S (Metric.closedBall (0 : ℱ) 1) Λ) ∧
          (∀ f ∈ C_t, ε < σ_min * ‖f‖ →
            (A.cost f : ℕ∞) ≤
              2 * infoComp (ε / (7 * t * ‖f‖)) S (Metric.closedBall (0 : ℱ) 1) Λ) := by
  intro T C_t σ_min
  let d := diagonalOperatorDataOfHilbert u v σ hσ S hdiag
  have hT_norm : ‖d.basisProj I₀‖ = 1 := hilbertBasis_proj_norm_eq_one u hI₀
  have hQ_norm : ‖d.targetProj I₀‖ = 1 := by
    rw [diagonalOperatorDataOfHilbert_targetProj]
    exact hilbertBasis_proj_norm_eq_one v hI₀
  have hSinv_norm : ‖(d.restrictEquiv I₀).symm.toContinuousLinearMap‖ = σ_min⁻¹ :=
    hilbert_restrictEquiv_symm_norm u v σ hσ S hdiag hI₀
  have hcor := cor_cost_on_cone d I₀ hI₀ hΛ ht hS
  have hε₀ : (5 * t * ‖(d.restrictEquiv I₀).symm.toContinuousLinearMap‖ *
      ‖d.targetProj I₀‖)⁻¹ = σ_min / (5 * t) := by
    rw [hSinv_norm, hQ_norm, mul_one, mul_inv, inv_inv]
    ring
  have hc : (7 * t * ‖d.basisProj I₀‖)⁻¹ = (7 * t)⁻¹ := by rw [hT_norm, mul_one]
  dsimp only at hcor
  rw [hε₀, hc, diagonalOperatorDataOfHilbert_S, diagonalOperatorDataOfHilbert_basisProj] at hcor
  refine ⟨hcor.2.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨A, hA_eps, hA0, hA_cost⟩ := hcor.2.2.2 ε hε
  refine ⟨A, hA_eps, hA0, fun f hf hf0 ↦ ?_, fun f hf hlt ↦ ?_⟩
  · have harg : (7 * t)⁻¹ * ε / ‖f‖ = ε / (7 * t * ‖f‖) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    exact harg ▸ hA_cost f hf hf0
  · have hσ_pos : 0 < σ_min := (Finset.lt_inf'_iff hI₀).mpr fun k _ ↦ hσ k
    have hf_pos : 0 < ‖f‖ := by nlinarith
    have hf0 : f ≠ 0 := norm_pos_iff.mp hf_pos
    have hcost := hA_cost f hf hf0
    have hmin_eq : min (σ_min / (5 * t)) ((7 * t)⁻¹ * ε / ‖f‖) = ε / (7 * t * ‖f‖) := by
      have harg_eq : (7 * t)⁻¹ * ε / ‖f‖ = ε / (7 * t * ‖f‖) := by
        field_simp [ht.ne', hf_pos.ne']
      rw [harg_eq, min_eq_right]
      calc ε / (7 * t * ‖f‖)
          ≤ (σ_min * ‖f‖) / (7 * t * ‖f‖) :=
            div_le_div_of_nonneg_right hlt.le (by positivity)
        _ = σ_min / (7 * t) := by field_simp [hf_pos.ne']
        _ ≤ σ_min / (5 * t) :=
            div_le_div_of_nonneg_left hσ_pos.le (by positivity) (by linarith)
    exact hmin_eq ▸ hcost

end HilbertSpecialization

end

end Papers.arxiv_2311_15767
