module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "A continuous field of Roe
   algebras", arXiv:2312.09363 (2025-03-05 revision), https://arxiv.org/abs/2312.09363. Original
   paper copyright (c) 2023-2025 V. Manuilov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.ContinuousField
public import Papers.arxiv_2312_09363.CellSubspaces
public import Papers.arxiv_2312_09363.DiscretizationMaps
public import Papers.arxiv_2312_09363.RoeAlgebrasErratum

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Non-Compact Counterexamples on Špakula's Roe Algebra

This module formalizes explicit non-compact counterexamples on `(ℝ, volume)` to the discretization
approximation, range-density, asymptotic multiplicativity, and continuous-field section-algebra
claims on Špakula's uniformly locally compact Roe $C^*$-algebra `C^*_k(X)` (`spakulaRoeSubalgebra`
/ `SpakulaRoeAlgebra`) in V. Manuilov, *A continuous field of Roe algebras*, `arXiv:2312.09363`
(2025-03-05 revision), verified under standard Lean axioms.

The Euclidean line `(ℝ, volume)` satisfies all standing and local hypotheses of the paper:
`ProperSpace ℝ`, `Nonempty ℝ`, `PerfectSpace ℝ`, `HasBoundedGeometryMeasure volume`, and
`HasUniformSmallBallDecay volume`, together with the controlled Delone sequence
`scaledIntChabauty 0 : ℕ → ChabautyMetricCloseds ℝ 0` (`scaledIntDelone n = (n + 2)⁻¹ ℤ`) in
`controlledDeloneSpace ℝ 0 halfControlFun` converging to `ℝ` and the null-boundary Manuilov
unit-interval cell partition `intUnitCell`.

## Main declarations

* `betaSpakulaCLM`, `canonicalBetaSpakulaCLM`, `norm_betaSpakulaCLM_apply_le`,
  `betaSpakulaCLM_star`: contractive `*-preserving` compression `β^{D, φ} : C^*_k(X) →L[ℂ] C^*_u(D)`
  obtained by restricting `betaCLM` along `C^*_k(X) ⊆ C^*(X)`.
* `scaledIntDelone_standing_hypotheses_real`, `deloneCovRad_scaledIntDelone`,
  `intCast_mem_scaledIntDelone`, `natCast_mem_scaledIntDelone`,
  `exists_unit_cellVec_discretizationProj_eq_zero`,
  `exists_unit_cellVec_discretizationProj_eq_self`: standing measure, small-ball decay, and
  controlled-Delone convergence witnesses on `(ℝ, volume)`, exact covering radius of
  `scaledIntDelone n`, integer lattice membership, high-frequency cell unit vectors annihilated by
  `U_{D_n}^*` and `P_{D_n}` for all `n ≤ k`, and cell-supported unit vectors fixed by `P_{D_k}`.
* `exists_spakulaRoe_not_approx_alphaBeta_parametric_real`,
  `exists_spakulaRoe_not_approx_alphaBeta_and_not_in_closure_range_real`,
  `exists_spakulaRoe_not_approx_canonicalAlphaBeta_real`: block-diagonal rank-one operator
  `T ∈ C^*_k(ℝ)` of propagation `≤ 1` satisfying `1 ≤ ‖α^{D_n}(β^{D_n}(T)) - T‖` and
  `1 ≤ ‖α^{D_n}(A) - T‖` for every `n : ℕ` and every `A ∈ B(ℓ²(D_n))`, refuting
  `α^{D_n}(β^{D_n}(T)) - T → 0` and density of `⋃_n α^{D_n}(C^*_u(D_n))` in `C^*_k(ℝ)`.
* `exists_spakulaRoe_not_asymp_mult_parametric_real`,
  `exists_spakulaRoe_not_asymp_mult_scaledIntDelone`,
  `exists_spakulaRoe_not_asymp_mult_and_sectionSpace_not_mul_closed_real`: operators
  `R, S ∈ C^*_k(ℝ)` (`S = R^*`) satisfying `1 ≤ ‖β^{D_n}(R S) - β^{D_n}(R) β^{D_n}(S)‖` (for all
  `n ≥ 2` under `(n + 2)⁻¹` Delone parameters and for all `n : ℕ` under `canonicalDelonePou`),
  refuting asymptotic multiplicativity of `β^{D_n}` on `C^*_k(ℝ)` and proving that the section
  subspace `A = J + B` (`CStarAlgebra.asymptoticSectionSumSubspace`) is not closed under
  multiplication in `ℓ^∞(OnePoint ℕ, A_t)`.

## Source correspondence

* `\label{S6}` (`\label{Corollary-asymptotic}` and range-density lemma, lines 525–551, erratum
  counterexamples) — `exists_spakulaRoe_not_approx_alphaBeta_parametric_real`,
  `exists_spakulaRoe_not_approx_alphaBeta_and_not_in_closure_range_real`,
  `exists_spakulaRoe_not_approx_canonicalAlphaBeta_real`.
* `\label{S7}` (`\label{Lem:product}`, section `*-algebra` corollary, and continuous-field theorem,
  lines 584–639, erratum counterexamples) — `exists_spakulaRoe_not_asymp_mult_parametric_real`,
  `exists_spakulaRoe_not_asymp_mult_scaledIntDelone`,
  `exists_spakulaRoe_not_asymp_mult_and_sectionSpace_not_mul_closed_real`.

## Formalization Notes

* Failure of `lim_{n → ∞} (α^{D_n}(β^{D_n}(T)) - T) = 0` and non-density of
  `⋃_n α^{D_n}(C^*_u(D_n))` in `C^*_k(X)` on non-compact spaces (Section 6, lines 525–551): line
  532 chooses cell trivializations `ζ_u : ℓ²(ℤ) → L²(V_u)` depending on `n` so that
  `\tilde\zeta_u(p_{m_u^n}) = Q_u^n`, while line 530 invokes the fixed-trivialization limit
  `lim_{m → ∞} (T - P_m T P_m) = 0` from line 272. On `(ℝ, volume)` with `D_n = scaledIntDelone n`,
  selecting on each nonnegative integer cell `(k - 1/2, k + 1/2)` a unit vector `e_k` orthogonal to
  all `φ_v^{D_n}|_{V_k}` for `n ≤ k` yields a rank-one-per-cell projection `T ∈ C^*_k(ℝ)` of
  propagation `≤ 1` with `1 ≤ ‖α^{D_n}(A) - T‖` for all `n : ℕ` and all `A ∈ B(ℓ²(D_n))`.
* Failure of asymptotic multiplicativity `lim_{n → ∞} (β^{D_n}(R S) - β^{D_n}(R) β^{D_n}(S)) = 0`
  and non-closure of `A = J + B` under multiplication for `A_∞ = C^*_k(X)` on non-compact spaces
  (Section 7, lines 584–639): pairing the high-frequency cell vectors `e_k` above with normalized
  cell-supported partition-of-unity vectors `f_k ∈ \mathrm{ran}(P_{D_k})` produces operators
  `R, S = R^* ∈ C^*_k(ℝ)` with `1 ≤ ‖β^{D_n}(R S) - β^{D_n}(R) β^{D_n}(S)‖` for all sufficiently
  large `n` (`n ≥ 2` for `(n + 2)⁻¹` radii, and all `n : ℕ` for `canonicalDelonePou`), so
  `b_R, b_S ∈ J + B` while `b_R b_S ∉ J + B`.
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_09363

/-! ### Bundled Compression Map on Špakula's Roe $C^*$-Algebra -/

/-- Local `NonUnitalCStarAlgebra` instance on `Metric.UniformRoeAlgebra Y` for `CStarAlgebra`
asymptotic-field elaboration. -/
noncomputable local instance instNonUnitalCStarAlgebraUniformRoeLocal (Y : Type*)
    [PseudoMetricSpace Y] : NonUnitalCStarAlgebra (Metric.UniformRoeAlgebra Y) := inferInstance

/-- Local `NonUnitalCStarAlgebra` instance on `SpakulaRoeAlgebra μ` for `CStarAlgebra`
asymptotic-field elaboration. -/
noncomputable local instance instNonUnitalCStarAlgebraSpakulaLocal {X : Type*}
    [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) : NonUnitalCStarAlgebra (SpakulaRoeAlgebra μ) := inferInstance

private noncomputable def mkContractiveCStarCLM {A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A → B) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℂ) x, f (c • x) = c • f x) (hnorm : ∀ x, ‖f x‖ ≤ ‖x‖) :
    A →L[ℂ] B :=
  LinearMap.mkContinuous ⟨⟨f, hadd⟩, hsmul⟩ 1 fun x ↦ by rw [one_mul]; exact hnorm x

private lemma norm_mkContractiveCStarCLM_apply_le {A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A → B) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℂ) x, f (c • x) = c • f x) (hnorm : ∀ x, ‖f x‖ ≤ ‖x‖) (x : A) :
    ‖mkContractiveCStarCLM f hadd hsmul hnorm x‖ ≤ ‖x‖ :=
  hnorm x

section SpakulaCompression

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Contractive linear compression map `β^{D, φ} : C^*_k(X) →L[ℂ] C^*_u(D)` obtained by restricting
`betaCLM` from `RoeL2Algebra μ` to `SpakulaRoeAlgebra μ`. -/
noncomputable def betaSpakulaCLM {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D) {φ : D → X → ℝ}
    (hφ : IsDelonePartitionOfUnity r R D φ) :=
  mkContractiveCStarCLM (A := SpakulaRoeAlgebra μ) (B := Metric.UniformRoeAlgebra D)
    (fun S ↦ ⟨betaRaw hμ hD hφ S.1,
      betaRaw_mem_uniformRoeSubalgebra hμ hD hφ (spakulaRoeSubalgebra_le_roeL2Subalgebra μ S.2)⟩)
    (fun S₁ S₂ ↦ Subtype.ext (betaRaw_add hμ hD hφ S₁.1 S₂.1))
    (fun c S ↦ Subtype.ext (betaRaw_smul hμ hD hφ c S.1))
    (fun S ↦ norm_betaRaw_le hμ hD hφ S.1)

variable {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
variable {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
variable {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)

@[simp]
theorem coe_betaSpakulaCLM (S : SpakulaRoeAlgebra μ) :
    (betaSpakulaCLM hμ hD hφ S : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) =
      betaRaw hμ hD hφ S.1 := by
  rw [betaSpakulaCLM]; dsimp only [mkContractiveCStarCLM]; rfl

/-- Compatibility of `betaSpakulaCLM` with `betaCLM` along `C^*_k(X) ⊆ C^*(X)`. -/
theorem betaSpakulaCLM_eq_betaCLM (S : SpakulaRoeAlgebra μ) :
    betaSpakulaCLM hμ hD hφ S =
      betaCLM hμ hD hφ ⟨S.1, spakulaRoeSubalgebra_le_roeL2Subalgebra μ S.2⟩ := by
  ext1
  rw [coe_betaSpakulaCLM]
  rfl

/-- Pointwise contraction bound `‖β^{D, φ}(S)‖ ≤ ‖S‖` on `SpakulaRoeAlgebra μ`. -/
theorem norm_betaSpakulaCLM_apply_le (S : SpakulaRoeAlgebra μ) :
    ‖betaSpakulaCLM hμ hD hφ S‖ ≤ ‖S‖ := by
  rw [betaSpakulaCLM]
  exact norm_mkContractiveCStarCLM_apply_le _ _ _ _ S

/-- Operator-norm bound `‖β^{D, φ}‖ ≤ 1` for `betaSpakulaCLM`. -/
theorem norm_betaSpakulaCLM_le : ‖betaSpakulaCLM hμ hD hφ‖ ≤ 1 := by
  rw [betaSpakulaCLM]; dsimp only [mkContractiveCStarCLM]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Involution preservation `β^{D, φ}(S^*) = (β^{D, φ}(S))^*` on `SpakulaRoeAlgebra μ`. -/
theorem betaSpakulaCLM_star (S : SpakulaRoeAlgebra μ) :
    betaSpakulaCLM hμ hD hφ (star S) = star (betaSpakulaCLM hμ hD hφ S) := by
  ext1
  change (betaSpakulaCLM hμ hD hφ (star S) : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) =
    star (betaSpakulaCLM hμ hD hφ S : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2)
  rw [coe_betaSpakulaCLM, coe_betaSpakulaCLM]
  exact betaRaw_star hμ hD hφ S.1

end SpakulaCompression

section CanonicalSpakulaCompression

variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X] [PerfectSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Canonical compression map `β^D : C^*_k(X) →L[ℂ] C^*_u(D)` defined via `canonicalDelonePou`. -/
noncomputable def canonicalBetaSpakulaCLM {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {D : Set X} (hD : IsDeloneSet D) :=
  betaSpakulaCLM hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD)

variable {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
variable {D : Set X} (hD : IsDeloneSet D)

lemma canonicalBetaSpakulaCLM_def :
    canonicalBetaSpakulaCLM hμ hD =
      betaSpakulaCLM hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) := by
  rw [canonicalBetaSpakulaCLM]

@[simp]
theorem coe_canonicalBetaSpakulaCLM (S : SpakulaRoeAlgebra μ) :
    (canonicalBetaSpakulaCLM hμ hD S : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) =
      betaRaw hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) S.1 := by
  rw [canonicalBetaSpakulaCLM_def, coe_betaSpakulaCLM]

/-- Pointwise contraction bound `‖β^D(S)‖ ≤ ‖S‖` for `canonicalBetaSpakulaCLM`. -/
theorem norm_canonicalBetaSpakulaCLM_apply_le (S : SpakulaRoeAlgebra μ) :
    ‖canonicalBetaSpakulaCLM hμ hD S‖ ≤ ‖S‖ := by
  rw [canonicalBetaSpakulaCLM_def]
  exact norm_betaSpakulaCLM_apply_le hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) S

/-- Involution preservation for `canonicalBetaSpakulaCLM`. -/
theorem canonicalBetaSpakulaCLM_star (S : SpakulaRoeAlgebra μ) :
    canonicalBetaSpakulaCLM hμ hD (star S) = star (canonicalBetaSpakulaCLM hμ hD S) := by
  rw [canonicalBetaSpakulaCLM_def]
  exact betaSpakulaCLM_star hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) S

end CanonicalSpakulaCompression

/-! ### Covering Radius of `scaledIntDelone` and Cell Discretization Vectors on `(ℝ, volume)` -/

section CellDiscretizationVectors

/-- Bundled verification that `(ℝ, volume)`, `scaledIntChabauty 0` (`scaledIntDelone`), and
`intUnitCell` satisfy bounded geometry, uniform small-ball decay, `halfControlFun`-controlled
Delone membership, Chabauty convergence to `ℝ`, and the Manuilov cell-partition axioms. -/
theorem scaledIntDelone_standing_hypotheses_real :
    HasBoundedGeometryMeasure (volume : Measure ℝ) ∧
    HasUniformSmallBallDecay (volume : Measure ℝ) ∧
    IsControlFun halfControlFun ∧
    (∀ n : ℕ, ((scaledIntChabauty 0 n : ChabautyMetricCloseds ℝ 0) : Set ℝ) = scaledIntDelone n) ∧
    (∀ n : ℕ, scaledIntChabauty 0 n ∈ controlledDeloneSpace ℝ 0 halfControlFun) ∧
    Tendsto (scaledIntChabauty 0) atTop (𝓝 ChabautyMetricCloseds.univ) ∧
    IsNullBoundaryPartition (volume : Measure ℝ) intDelone intUnitCell ∧
    IsManuilovPartition (volume : Measure ℝ) intDelone intUnitCell :=
  ⟨hasBoundedGeometryMeasure_real_volume, hasUniformSmallBallDecay_real_volume,
    isControlFun_halfControlFun, coe_scaledIntChabauty 0,
    mem_controlledDeloneSpace_scaledIntDelone 0, tendsto_scaledIntDelone_univ 0,
    isNullBoundaryPartition_intUnitCell, isManuilovPartition_intUnitCell⟩

/-- Every integer `(k : ℝ)` belongs to the rescaled lattice `scaledIntDelone n = (n + 2)⁻¹ ℤ`. -/
theorem intCast_mem_scaledIntDelone (n : ℕ) (k : ℤ) : (k : ℝ) ∈ scaledIntDelone n := by
  rw [scaledIntDelone_def]
  have hden : ((n : ℝ) + 2) ≠ 0 := by positivity
  refine ⟨k * ((n : ℤ) + 2), ?_⟩
  push_cast
  exact mul_div_cancel_right₀ (k : ℝ) hden

/-- Every natural number `(k : ℝ)` belongs to `scaledIntDelone n`. -/
theorem natCast_mem_scaledIntDelone (n k : ℕ) : (k : ℝ) ∈ scaledIntDelone n := by
  simpa using intCast_mem_scaledIntDelone n (k : ℤ)

/-- Exact covering radius `deloneCovRad (scaledIntDelone n) = (2 * (n + 2))⁻¹` on `ℝ`. -/
theorem deloneCovRad_scaledIntDelone (n : ℕ) :
    deloneCovRad (scaledIntDelone n) = 1 / (2 * ((n : ℝ) + 2)) := by
  set d : ℝ := (n : ℝ) + 2
  have hd : 0 < d := by positivity
  refine le_antisymm (deloneCovRad_le (by positivity) fun x ↦ ?_) ?_
  · let k : ℤ := ⌊x * d + 1 / 2⌋
    have h1 : (k : ℝ) ≤ x * d + 1 / 2 := Int.floor_le (x * d + 1 / 2)
    have h2 : x * d + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (x * d + 1 / 2)
    refine ⟨(k : ℝ) / d, by rw [scaledIntDelone_def]; exact ⟨k, rfl⟩, ?_⟩
    have hrew : x - (k : ℝ) / d = (x * d - (k : ℝ)) / d := by field_simp [hd.ne']
    have habs : |x * d - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.dist_eq, hrew, abs_div, abs_of_pos hd]
    calc |x * d - (k : ℝ)| / d
      _ ≤ (1 / 2) / d := div_le_div_of_nonneg_right habs hd.le
      _ = 1 / (2 * d) := by rw [div_div]
  · refine (isDeloneSet_scaledIntDelone n).le_deloneCovRad_of_forall_dist (1 / (2 * d)) ?_
    rw [scaledIntDelone_def]
    rintro _ ⟨k, rfl⟩
    have hrew : 1 / (2 * d) - (k : ℝ) / d = (1 / 2 - (k : ℝ)) / d := by field_simp [hd.ne']
    have habs : (1 / 2 : ℝ) ≤ |1 / 2 - (k : ℝ)| := by
      rcases le_or_gt k 0 with hk | hk
      · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        rw [abs_of_nonpos (by linarith)]; linarith
    rw [Real.dist_eq, hrew, abs_div, abs_of_pos hd]
    calc 1 / (2 * d)
      _ = (1 / 2) / d := by rw [div_div]
      _ ≤ |1 / 2 - (k : ℝ)| / d := div_le_div_of_nonneg_right habs hd.le

private lemma intUnitCell_eq_ball_half (u : intDelone) :
    intUnitCell u = Metric.ball u.1 (1 / 2) := by
  rw [intUnitCell_def, Real.ball_eq_Ioo]

private lemma exists_unit_mem_orthogonal_of_finite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hinf : ¬ FiniteDimensional ℂ H) {S : Set H} (hS : S.Finite) :
    ∃ e : H, ‖e‖ = 1 ∧ ∀ w ∈ S, ⟪w, e⟫_ℂ = 0 := by
  let W : Submodule ℂ H := Submodule.span ℂ S
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ hS
  have : W.HasOrthogonalProjection := inferInstance
  have hW_ne_top : W ≠ ⊤ := fun htop ↦
    hinf (LinearEquiv.finiteDimensional (htop ▸ Submodule.topEquiv))
  have hsup : W ⊔ Wᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hWo_ne_bot : Wᗮ ≠ ⊥ := fun hbot ↦ hW_ne_top (by simpa [hbot] using hsup)
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWo_ne_bot
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  let e : H := ((‖y‖⁻¹ : ℝ) : ℂ) • y
  have he_mem : e ∈ Wᗮ := Wᗮ.smul_mem _ hy_mem
  refine ⟨e, ?_, fun w hw ↦ (Submodule.mem_orthogonal W e).mp he_mem w (Submodule.subset_span hw)⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
    inv_mul_cancel₀ hy_pos.ne']

private lemma restrictCLM_delonePouL2_eq_zero_of_disjoint {r R : ℝ} {D : Set ℝ}
    {φ : D → ℝ → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) (u : intDelone) {v : D}
    (hdisj : Disjoint (tsupport (φ v)) (intUnitCell u)) :
    CellL2.restrictCLM ℂ (volume : Measure ℝ) (intUnitCell u)
      (delonePouL2 hasBoundedGeometryMeasure_real_volume hφ v) = 0 := by
  refine Lp.ext (Filter.EventuallyEq.trans ?_
    (Lp.coeFn_zero ℂ 2 ((volume : Measure ℝ).restrict (intUnitCell u))).symm)
  filter_upwards [CellL2.coeFn_restrictCLM ℂ (volume : Measure ℝ)
      (delonePouL2 hasBoundedGeometryMeasure_real_volume hφ v),
    ae_restrict_of_ae (coeFn_delonePouL2 hasBoundedGeometryMeasure_real_volume hφ v),
    self_mem_ae_restrict (isNullBoundaryPartition_intUnitCell.isOpen u).measurableSet]
    with x hres hphi hxU
  have h0 : φ v x = 0 := image_eq_zero_of_notMem_tsupport (Set.disjoint_right.mp hdisj hxU)
  rw [hres, hphi, h0, Complex.ofReal_zero, Pi.zero_apply]

private lemma finite_range_restrictCLM_delonePouL2 {r R : ℝ} {D : Set ℝ}
    (hD : IsDeloneWith r R D) {φ : D → ℝ → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (u : intDelone) :
    (Set.range fun v : D ↦ CellL2.restrictCLM ℂ (volume : Measure ℝ) (intUnitCell u)
      (delonePouL2 hasBoundedGeometryMeasure_real_volume hφ v)).Finite := by
  let f : D → Lp ℂ 2 ((volume : Measure ℝ).restrict (intUnitCell u)) := fun v ↦
    CellL2.restrictCLM ℂ (volume : Measure ℝ) (intUnitCell u)
      (delonePouL2 hasBoundedGeometryMeasure_real_volume hφ v)
  let S_hit : Set D := {v : D | v.1 ∈ D ∩ Metric.closedBall u.1 (2 * R + 1 / 2)}
  have hS_fin : S_hit.Finite :=
    (hD.isDeloneSet.finite_inter_closedBall u.1 (2 * R + 1 / 2)).preimage
      Subtype.val_injective.injOn
  refine ((hS_fin.image f).insert 0).subset ?_
  rintro _ ⟨v, rfl⟩
  by_cases hv : v ∈ S_hit
  · exact Set.mem_insert_of_mem 0 ⟨v, hv, rfl⟩
  · refine Set.mem_insert_iff.mpr (Or.inl ?_)
    refine restrictCLM_delonePouL2_eq_zero_of_disjoint hφ u (Set.disjoint_left.mpr fun x hxv hxu ↦
      hv ⟨v.2, Metric.mem_closedBall.mpr ?_⟩)
    have h1 : dist x v.1 < 2 * R := Metric.mem_ball.mp (hφ.tsupport_subset v hxv)
    have h2 : dist x u.1 < 1 / 2 := Metric.mem_ball.mp (intUnitCell_eq_ball_half u ▸ hxu)
    have htri := dist_triangle v.1 x u.1
    rw [dist_comm v.1 x] at htri
    linarith

private lemma adjoint_discretizationIsometry_eq_zero_of_inner_pou {r R : ℝ} {D : Set ℝ}
    (hD : IsDeloneWith r R D) {φ : D → ℝ → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    {ξ : Lp ℂ 2 (volume : Measure ℝ)}
    (hinner : ∀ v : D, ⟪delonePouL2 hasBoundedGeometryMeasure_real_volume hφ v, ξ⟫_ℂ = 0) :
    (discretizationIsometry hasBoundedGeometryMeasure_real_volume hD hφ
      ).toContinuousLinearMap.adjoint ξ = 0 := by
  have hV : (synthesisCLM hasBoundedGeometryMeasure_real_volume hD hφ).adjoint ξ = 0 := by
    refine lp.ext <| funext fun v ↦ ?_
    rw [synthesisCLM_adjoint_apply, hinner v, lp.coeFn_zero, Pi.zero_apply]
  rw [toContinuousLinearMap_discretizationIsometry, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply, hV, map_zero]

/-- On any unit-interval cell `intUnitCell u` (`u : intDelone`) and for any sequence of Delone
partitions of unity `φ n` on `ℝ` and cutoff `k : ℕ`, there exists a unit vector
`e ∈ L²(intUnitCell u)` whose zero-extension is annihilated by `U_{D_n}^*` and `P_{D_n}` for every
`n ≤ k`. -/
theorem exists_unit_cellVec_discretizationProj_eq_zero {r R : ℕ → ℝ} {D : ℕ → Set ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (R n) (D n)) {φ : ∀ n, D n → ℝ → ℝ}
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n)) (u : intDelone) (k : ℕ) :
    ∃ e : Lp ℂ 2 ((volume : Measure ℝ).restrict (intUnitCell u)),
      ‖e‖ = 1 ∧
      ∀ n ≤ k,
        (discretizationIsometry hasBoundedGeometryMeasure_real_volume (hD n) (hφ n)
          ).toContinuousLinearMap.adjoint
          (CellL2.zeroExtendLI ℂ (volume : Measure ℝ)
            (isNullBoundaryPartition_intUnitCell.isOpen u).measurableSet e) = 0 ∧
        discretizationProj hasBoundedGeometryMeasure_real_volume (hD n) (hφ n)
          (CellL2.zeroExtendLI ℂ (volume : Measure ℝ)
            (isNullBoundaryPartition_intUnitCell.isOpen u).measurableSet e) = 0 := by
  let S : Set (Lp ℂ 2 ((volume : Measure ℝ).restrict (intUnitCell u))) :=
    ⋃ n ∈ Finset.Iic k, Set.range fun v : D n ↦
      CellL2.restrictCLM ℂ (volume : Measure ℝ) (intUnitCell u)
        (delonePouL2 hasBoundedGeometryMeasure_real_volume (hφ n) v)
  have hS_fin : S.Finite :=
    (Finset.Iic k).finite_toSet.biUnion fun n _ ↦
      finite_range_restrictCLM_delonePouL2 (hD n) (hφ n) u
  obtain ⟨e, he_norm, he_orth⟩ := exists_unit_mem_orthogonal_of_finite
    (isManuilovPartition_intUnitCell.not_finiteDimensional_Lp u) hS_fin
  refine ⟨e, he_norm, fun n hn ↦ ?_⟩
  have hadj : (discretizationIsometry hasBoundedGeometryMeasure_real_volume (hD n) (hφ n)
      ).toContinuousLinearMap.adjoint
      (CellL2.zeroExtendLI ℂ (volume : Measure ℝ)
        (isNullBoundaryPartition_intUnitCell.isOpen u).measurableSet e) = 0 := by
    refine adjoint_discretizationIsometry_eq_zero_of_inner_pou (hD n) (hφ n) fun v ↦ ?_
    rw [← inner_conj_symm, CellL2.inner_zeroExtendLI_eq ℂ (volume : Measure ℝ)
      (isNullBoundaryPartition_intUnitCell.isOpen u).measurableSet, inner_conj_symm]
    exact he_orth _ (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_Iic.mpr hn, v, rfl⟩)
  refine ⟨hadj, ?_⟩
  rw [discretizationProj_def, ContinuousLinearMap.comp_apply, hadj, map_zero]

/-- On any unit-interval cell `intUnitCell u` (`u : intDelone`) containing `tsupport (φ v)` for some
`v : D`, normalizing `φ v` produces a unit vector `f ∈ L²(intUnitCell u)` whose zero-extension is
fixed by `discretizationProj`. -/
theorem exists_unit_cellVec_discretizationProj_eq_self {r R : ℝ} {D : Set ℝ}
    (hD : IsDeloneWith r R D) {φ : D → ℝ → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (u : intDelone) (hex : ∃ v : D, tsupport (φ v) ⊆ intUnitCell u) :
    ∃ f : Lp ℂ 2 ((volume : Measure ℝ).restrict (intUnitCell u)),
      ‖f‖ = 1 ∧
      discretizationProj hasBoundedGeometryMeasure_real_volume hD hφ
        (CellL2.zeroExtendLI ℂ (volume : Measure ℝ)
          (isNullBoundaryPartition_intUnitCell.isOpen u).measurableSet f) =
        CellL2.zeroExtendLI ℂ (volume : Measure ℝ)
          (isNullBoundaryPartition_intUnitCell.isOpen u).measurableSet f := by
  obtain ⟨v, hv_sub⟩ := hex
  let hU_meas := (isNullBoundaryPartition_intUnitCell.isOpen u).measurableSet
  let ψ : Lp ℂ 2 (volume : Measure ℝ) := delonePouL2 hasBoundedGeometryMeasure_real_volume hφ v
  let ψ_cell : Lp ℂ 2 ((volume : Measure ℝ).restrict (intUnitCell u)) :=
    CellL2.restrictCLM ℂ (volume : Measure ℝ) (intUnitCell u) ψ
  have hext_eq : CellL2.zeroExtendLI ℂ (volume : Measure ℝ) hU_meas ψ_cell = ψ := by
    refine Lp.ext ?_
    have h_res : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ intUnitCell u →
        (ψ_cell : ℝ → ℂ) x = (ψ : ℝ → ℂ) x :=
      (ae_restrict_iff' hU_meas).mp (CellL2.coeFn_restrictCLM ℂ (volume : Measure ℝ) ψ)
    filter_upwards [CellL2.coeFn_zeroExtendLI ℂ (volume : Measure ℝ) hU_meas ψ_cell, h_res,
      coeFn_delonePouL2 hasBoundedGeometryMeasure_real_volume hφ v] with x hext hres hphi
    by_cases hxU : x ∈ intUnitCell u
    · rw [hext, Set.indicator_of_mem hxU, hres hxU]
    · have h0 : φ v x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxU (hv_sub hmem)
      rw [hext, Set.indicator_of_notMem hxU, hphi, h0, Complex.ofReal_zero]
  have hψ_ne : ψ ≠ 0 := fun hzero ↦ by
    have h0_ae : (ψ : ℝ → ℂ) =ᵐ[volume] 0 := by
      rw [hzero]
      exact Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
    have hae : (fun x : ℝ ↦ (φ v x : ℂ)) =ᵐ[volume] 0 :=
      (coeFn_delonePouL2 hasBoundedGeometryMeasure_real_volume hφ v).symm.trans h0_ae
    have hball_pos : 0 < (volume : Measure ℝ) (Metric.ball v.1 (r / 6)) :=
      hasBoundedGeometryMeasure_real_volume.measure_ball_pos v.1 (by linarith [hD.1])
    have hsub_ne : Metric.ball v.1 (r / 6) ⊆ {x : ℝ | (φ v x : ℂ) ≠ 0} := fun x hx h0 ↦ by
      rw [hφ.eq_one_on_ball v hx, Complex.ofReal_one] at h0
      exact one_ne_zero h0
    exact hball_pos.ne' (measure_mono_null hsub_ne (ae_iff.mp hae))
  have hcell_pos : 0 < ‖ψ_cell‖ := by
    have hiso : ‖ψ_cell‖ = ‖ψ‖ := by
      rw [← hext_eq, LinearIsometry.norm_map]
    rw [hiso]
    exact norm_pos_iff.mpr hψ_ne
  let f : Lp ℂ 2 ((volume : Measure ℝ).restrict (intUnitCell u)) :=
    ((‖ψ_cell‖⁻¹ : ℝ) : ℂ) • ψ_cell
  refine ⟨f, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hcell_pos.le),
      inv_mul_cancel₀ hcell_pos.ne']
  · rw [map_smul, hext_eq, map_smul, discretizationProj_delonePouL2]

end CellDiscretizationVectors

/-! ### Non-Approximation by `α^{D_n} ∘ β^{D_n}` and Non-Density of `⋃_n α^{D_n}(C^*_u(D_n))` -/

section RangeDensityErratum

private lemma not_tendsto_zero_of_eventually_one_le {g : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, 1 ≤ g n) : ¬ Tendsto g atTop (𝓝 0) := fun hlim ↦ by
  obtain ⟨n, hge, hlt_n⟩ := (h.and (hlim.eventually (gt_mem_nhds one_pos))).exists
  exact hge.not_gt hlt_n

private lemma not_tendsto_zero_of_eventually_one_le_norm {E : Type*} [SeminormedAddCommGroup E]
    {f : ℕ → E} (h : ∀ᶠ n in atTop, 1 ≤ ‖f n‖) : ¬ Tendsto f atTop (𝓝 0) :=
  fun hlim ↦ not_tendsto_zero_of_eventually_one_le h (by simpa using hlim.norm)

/-- Parametric non-compact counterexample on `(ℝ, volume)` for **every** sequence of `(r n, R n)`
Delone sets `D n ⊆ ℝ` and Delone partitions of unity `φ n`: there exists an operator
`T ∈ spakulaRoeSubalgebra volume` of propagation `≤ 1` such that `1 ≤ ‖α^{D_n}(A) - T‖` for every
`n : ℕ` and every bounded operator `A` on `ℓ²(D_n)` (in particular `A = β^{D_n}(T)`), so
`α^{D_n}(β^{D_n}(T)) - T` does not tend to `0` and `T` lies outside the operator-norm closure of
`⋃_n α^{D_n}(C^*_u(D_n))`. -/
theorem exists_spakulaRoe_not_approx_alphaBeta_parametric_real {r R : ℕ → ℝ} {D : ℕ → Set ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (R n) (D n)) {φ : ∀ n, D n → ℝ → ℝ}
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n)) :
    ∃ T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      HasPropagationLEL2 volume 1 T ∧
      IsUniformlyLocallyCompactL2 volume T ∧
      T ∈ spakulaRoeSubalgebra volume ∧
      (∀ n : ℕ, 1 ≤ ‖alphaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n)
        (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) T) - T‖) ∧
      (∀ (n : ℕ) (A : lp (fun _ : D n ↦ ℂ) 2 →L[ℂ] lp (fun _ : D n ↦ ℂ) 2),
        1 ≤ ‖alphaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) A - T‖) ∧
      ¬ Tendsto (fun n ↦ alphaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n)
          (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) T) - T) atTop (𝓝 0) ∧
      T ∉ closure (⋃ n : ℕ,
        alphaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) ''
          (Metric.uniformRoeSubalgebra (D n) :
            Set (lp (fun _ : D n ↦ ℂ) 2 →L[ℂ] lp (fun _ : D n ↦ ℂ) 2))) := by
  let hV_meas : ∀ w : intDelone, MeasurableSet (intUnitCell w) :=
    fun w ↦ (isNullBoundaryPartition_intUnitCell.isOpen w).measurableSet
  let idx : intDelone → ℕ := fun u ↦ (⌊u.1⌋).toNat
  let e : ∀ u : intDelone, Lp ℂ 2 ((volume : Measure ℝ).restrict (intUnitCell u)) :=
    fun u ↦ (exists_unit_cellVec_discretizationProj_eq_zero hD hφ u (idx u)).choose
  have he_spec := fun u : intDelone ↦
    (exists_unit_cellVec_discretizationProj_eq_zero hD hφ u (idx u)).choose_spec
  have he_le : ∀ u : intDelone, ‖e u‖ ≤ 1 := fun u ↦ (he_spec u).1.le
  let T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    blockDiagRankOneOp volume hV_meas
      isNullBoundaryPartition_intUnitCell.pairwise_disjoint e e he_le he_le
  have hball : ∀ u : intDelone, intUnitCell u ⊆ Metric.ball u.1 (1 / 2) :=
    fun u ↦ (intUnitCell_eq_ball_half u).subset
  have hall_A : ∀ (n : ℕ) (A : lp (fun _ : D n ↦ ℂ) 2 →L[ℂ] lp (fun _ : D n ↦ ℂ) 2),
      1 ≤ ‖alphaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) A - T‖ := by
    intro n A
    let u : intDelone := ⟨(n : ℝ), by rw [intDelone_def]; exact ⟨(n : ℤ), by simp⟩⟩
    have hidx : idx u = n := by
      change (⌊(n : ℝ)⌋).toNat = n
      rw [Int.floor_natCast, Int.toNat_natCast]
    let η : Lp ℂ 2 (volume : Measure ℝ) :=
      CellL2.zeroExtendLI ℂ (volume : Measure ℝ) (hV_meas u) (e u)
    have hη_norm : ‖η‖ = 1 := by rw [LinearIsometry.norm_map, (he_spec u).1]
    have hadj_zero : (discretizationIsometry hasBoundedGeometryMeasure_real_volume (hD n) (hφ n)
        ).toContinuousLinearMap.adjoint η = 0 :=
      ((he_spec u).2 n hidx.symm.le).1
    have hα_zero : alphaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) A η = 0 := by
      rw [alphaRaw_apply, hadj_zero, map_zero, map_zero]
    have hT_self : T η = η := by
      dsimp only [T, η]
      rw [blockDiagRankOneOp_zeroExtend, inner_self_eq_norm_sq_to_K, (he_spec u).1]
      simp
    have hdiff_η :
        (alphaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) A - T) η = -η := by
      rw [sub_apply, hα_zero, hT_self, zero_sub]
    have hle := (alphaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) A - T).le_opNorm η
    rwa [hdiff_η, norm_neg, hη_norm, mul_one] at hle
  have hall_β : ∀ n : ℕ, 1 ≤ ‖alphaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n)
      (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) T) - T‖ :=
    fun n ↦ hall_A n (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) T)
  refine ⟨T, ?_, ?_, ?_, hall_β, hall_A,
    not_tendsto_zero_of_eventually_one_le_norm (Filter.Eventually.of_forall hall_β), ?_⟩
  · simpa using hasPropagationLEL2_blockDiagRankOneOp hV_meas
      isNullBoundaryPartition_intUnitCell.pairwise_disjoint hball e e he_le he_le
  · exact isUniformlyLocallyCompactL2_blockDiagRankOneOp hasBoundedGeometryMeasure_real_volume
      isDeloneWith_intDelone hV_meas
      isNullBoundaryPartition_intUnitCell.pairwise_disjoint hball e e he_le he_le
  · exact blockDiagRankOneOp_mem_spakulaRoeSubalgebra hasBoundedGeometryMeasure_real_volume
      isDeloneWith_intDelone hV_meas
      isNullBoundaryPartition_intUnitCell.pairwise_disjoint hball e e he_le he_le
  · intro hcl
    obtain ⟨Y, hY, hdist⟩ := Metric.mem_closure_iff.mp hcl 1 one_pos
    obtain ⟨n, ⟨A, _, rfl⟩⟩ := Set.mem_iUnion.mp hY
    rw [dist_eq_norm, norm_sub_rev] at hdist
    exact (hall_A n A).not_gt hdist

/-- Counterexample on `(ℝ, volume)` along the controlled Delone sequence `scaledIntDelone` for
**every** choice of `((n + 2)⁻¹, (n + 2)⁻¹)`-Delone partitions of unity `φ n`: some operator
`T ∈ spakulaRoeSubalgebra volume` of propagation `≤ 1` remains at operator-norm distance `≥ 1` from
`α^{D_n}(β^{D_n}(T))` and from the entire range of `α^{D_n}` for all `n : ℕ`. -/
theorem exists_spakulaRoe_not_approx_alphaBeta_and_not_in_closure_range_real
    {φ : ∀ n : ℕ, scaledIntDelone n → ℝ → ℝ}
    (hφ : ∀ n : ℕ, IsDelonePartitionOfUnity (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2))
      (scaledIntDelone n) (φ n)) :
    ∃ T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      HasPropagationLEL2 volume 1 T ∧
      IsUniformlyLocallyCompactL2 volume T ∧
      T ∈ spakulaRoeSubalgebra volume ∧
      (∀ n : ℕ, 1 ≤ ‖alphaRaw hasBoundedGeometryMeasure_real_volume
        (isDeloneWith_scaledIntDelone n) (hφ n)
        (betaRaw hasBoundedGeometryMeasure_real_volume
          (isDeloneWith_scaledIntDelone n) (hφ n) T) - T‖) ∧
      (∀ (n : ℕ) (A : lp (fun _ : scaledIntDelone n ↦ ℂ) 2 →L[ℂ]
          lp (fun _ : scaledIntDelone n ↦ ℂ) 2),
        1 ≤ ‖alphaRaw hasBoundedGeometryMeasure_real_volume
          (isDeloneWith_scaledIntDelone n) (hφ n) A - T‖) ∧
      ¬ Tendsto (fun n ↦ alphaRaw hasBoundedGeometryMeasure_real_volume
          (isDeloneWith_scaledIntDelone n) (hφ n)
          (betaRaw hasBoundedGeometryMeasure_real_volume
            (isDeloneWith_scaledIntDelone n) (hφ n) T) - T) atTop (𝓝 0) ∧
      T ∉ closure (⋃ n : ℕ,
        alphaRaw hasBoundedGeometryMeasure_real_volume
          (isDeloneWith_scaledIntDelone n) (hφ n) ''
          (Metric.uniformRoeSubalgebra (scaledIntDelone n) :
            Set (lp (fun _ : scaledIntDelone n ↦ ℂ) 2 →L[ℂ]
              lp (fun _ : scaledIntDelone n ↦ ℂ) 2))) :=
  exists_spakulaRoe_not_approx_alphaBeta_parametric_real isDeloneWith_scaledIntDelone hφ

/-- Unconditional specialization of the range-density counterexample on `(ℝ, volume)` to
`scaledIntDelone` with `canonicalDelonePou`, including non-density of
`⋃_n \mathrm{ran}(canonicalAlphaSpakulaHom)` inside `SpakulaRoeAlgebra volume`. -/
theorem exists_spakulaRoe_not_approx_canonicalAlphaBeta_real :
    ∃ T : SpakulaRoeAlgebra (volume : Measure ℝ),
      HasPropagationLEL2 volume 1 T.1 ∧
      (∀ n : ℕ, 1 ≤ ‖canonicalAlphaSpakulaHom hasBoundedGeometryMeasure_real_volume
          (isDeloneSet_scaledIntDelone n)
          (canonicalBetaSpakulaCLM hasBoundedGeometryMeasure_real_volume
            (isDeloneSet_scaledIntDelone n) T) - T‖) ∧
      (∀ (n : ℕ) (A : Metric.UniformRoeAlgebra (scaledIntDelone n)),
        1 ≤ ‖canonicalAlphaSpakulaHom hasBoundedGeometryMeasure_real_volume
          (isDeloneSet_scaledIntDelone n) A - T‖) ∧
      ¬ Tendsto (fun n ↦ canonicalAlphaSpakulaHom hasBoundedGeometryMeasure_real_volume
          (isDeloneSet_scaledIntDelone n)
          (canonicalBetaSpakulaCLM hasBoundedGeometryMeasure_real_volume
            (isDeloneSet_scaledIntDelone n) T) - T) atTop (𝓝 0) ∧
      T ∉ closure (⋃ n : ℕ, Set.range
        (canonicalAlphaSpakulaHom hasBoundedGeometryMeasure_real_volume
          (isDeloneSet_scaledIntDelone n))) ∧
      ¬ Dense (⋃ n : ℕ, Set.range
        (canonicalAlphaSpakulaHom hasBoundedGeometryMeasure_real_volume
          (isDeloneSet_scaledIntDelone n))) := by
  let hD := fun n : ℕ ↦ (isDeloneSet_scaledIntDelone n).isDeloneWith_canonical
  let hφ := fun n : ℕ ↦ canonicalDelonePou_spec hasBoundedGeometryMeasure_real_volume
    (isDeloneSet_scaledIntDelone n)
  obtain ⟨T₀, hprop, _, hmem, hβ, hA, _, _⟩ :=
    exists_spakulaRoe_not_approx_alphaBeta_parametric_real hD hφ
  let T : SpakulaRoeAlgebra (volume : Measure ℝ) := ⟨T₀, hmem⟩
  have hβ_sp : ∀ n : ℕ, 1 ≤ ‖canonicalAlphaSpakulaHom hasBoundedGeometryMeasure_real_volume
      (isDeloneSet_scaledIntDelone n)
      (canonicalBetaSpakulaCLM hasBoundedGeometryMeasure_real_volume
        (isDeloneSet_scaledIntDelone n) T) - T‖ := fun n ↦ by
    rw [canonicalAlphaSpakulaHom_def, canonicalBetaSpakulaCLM_def]
    change 1 ≤ ‖alphaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n)
      (betaSpakulaCLM hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) T : _) - T.1‖
    rw [coe_betaSpakulaCLM]
    exact hβ n
  have hA_sp : ∀ (n : ℕ) (A : Metric.UniformRoeAlgebra (scaledIntDelone n)),
      1 ≤ ‖canonicalAlphaSpakulaHom hasBoundedGeometryMeasure_real_volume
        (isDeloneSet_scaledIntDelone n) A - T‖ := fun n A ↦ by
    rw [canonicalAlphaSpakulaHom_def]
    exact hA n A.1
  have hnot_cl : T ∉ closure (⋃ n : ℕ, Set.range
      (canonicalAlphaSpakulaHom hasBoundedGeometryMeasure_real_volume
        (isDeloneSet_scaledIntDelone n))) := fun hcl ↦ by
    obtain ⟨Y, hY, hdist⟩ := Metric.mem_closure_iff.mp hcl 1 one_pos
    obtain ⟨n, ⟨A, rfl⟩⟩ := Set.mem_iUnion.mp hY
    rw [dist_eq_norm, norm_sub_rev] at hdist
    exact (hA_sp n A).not_gt hdist
  exact ⟨T, hprop, hβ_sp, hA_sp,
    not_tendsto_zero_of_eventually_one_le_norm (Filter.Eventually.of_forall hβ_sp),
    hnot_cl, fun hd ↦ hnot_cl (hd T)⟩

end RangeDensityErratum

/-! ### Failure of Asymptotic Multiplicativity and Non-Closure of `A = J + B` under Multiplication
-/

section AsymptoticProductAndFieldErratum

private lemma exists_subordinate_pou_intUnitCell_of_mem {r R : ℝ} {D : Set ℝ}
    {φ : D → ℝ → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) {u : intDelone}
    (hu : u.1 ∈ D) (hR : 2 * R ≤ 1 / 2) :
    ∃ v : D, tsupport (φ v) ⊆ intUnitCell u :=
  ⟨⟨u.1, hu⟩, (hφ.tsupport_subset ⟨u.1, hu⟩).trans <| by
    rw [intUnitCell_eq_ball_half]; exact Metric.ball_subset_ball hR⟩

private lemma exists_subordinate_pou_intUnitCell_of_three_mul_le {r R : ℝ} {D : Set ℝ}
    (hD : IsDeloneWith r R D) {φ : D → ℝ → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (u : intDelone) (hR : 3 * R ≤ 1 / 2) :
    ∃ v : D, tsupport (φ v) ⊆ intUnitCell u := by
  obtain ⟨y, hyD, huy⟩ := hD.2.2.2 u.1
  refine ⟨⟨y, hyD⟩, fun x hx ↦ ?_⟩
  rw [intUnitCell_eq_ball_half, Metric.mem_ball]
  have hxy : dist x y < 2 * R := Metric.mem_ball.mp (hφ.tsupport_subset ⟨y, hyD⟩ hx)
  have htri := dist_triangle x y u.1
  rw [dist_comm y u.1] at htri
  linarith

private lemma norm_coe_uniformRoe {Y : Type*} [PseudoMetricSpace Y]
    (z : Metric.UniformRoeAlgebra Y) :
    ‖z‖ = ‖(z : lp (fun _ : Y ↦ ℂ) 2 →L[ℂ] lp (fun _ : Y ↦ ℂ) 2)‖ := rfl

private lemma sectionMul_notMem_of_not_tendsto_abstract.{u}
    {A_nat : ℕ → Type u} {A_infty : Type u}
    [∀ n, NonUnitalCStarAlgebra (A_nat n)] [NonUnitalCStarAlgebra A_infty]
    (β : ∀ n : ℕ, A_infty →L[ℂ] A_nat n)
    (hcontr : ∀ (n : ℕ) (T : A_infty), ‖β n T‖ ≤ ‖T‖)
    (R_sp S_sp : A_infty)
    (hnot_lim : ¬ Tendsto (fun n ↦ ‖β n (R_sp * S_sp) - β n R_sp * β n S_sp‖) atTop (𝓝 0)) :
    let bR := CStarAlgebra.asymptoticSection β hcontr R_sp
    let bS := CStarAlgebra.asymptoticSection β hcontr S_sp
    bR ∈ CStarAlgebra.asymptoticSectionSumSubspace β hcontr ∧
      bS ∈ CStarAlgebra.asymptoticSectionSumSubspace β hcontr ∧
      bR * bS ∉ CStarAlgebra.asymptoticSectionSumSubspace β hcontr := by
  intro bR bS
  refine ⟨?_, ?_, fun hmul_mem ↦ hnot_lim ?_⟩
  · rw [CStarAlgebra.asymptoticSectionSumSubspace_def]
    exact Submodule.mem_sup_right ⟨R_sp, rfl⟩
  · rw [CStarAlgebra.asymptoticSectionSumSubspace_def]
    exact Submodule.mem_sup_right ⟨S_sp, rfl⟩
  · dsimp only [bR, bS] at hmul_mem
    rw [CStarAlgebra.mem_asymptoticSectionSumSubspace_iff] at hmul_mem
    refine hmul_mem.congr fun n ↦ ?_
    change ‖β n R_sp * β n S_sp - β n (R_sp * S_sp)‖ = _
    rw [norm_sub_rev]

private lemma exists_spakulaRoe_product_gap_core {r R : ℕ → ℝ} {D : ℕ → Set ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (R n) (D n)) {φ : ∀ n, D n → ℝ → ℝ}
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n)) :
    ∃ R_op S_op : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      HasPropagationLEL2 volume 1 R_op ∧
      IsUniformlyLocallyCompactL2 volume R_op ∧
      R_op ∈ spakulaRoeSubalgebra volume ∧
      S_op ∈ spakulaRoeSubalgebra volume ∧
      S_op = star R_op ∧
      ∀ n : ℕ, (∃ v : D n,
          tsupport (φ n v) ⊆
            intUnitCell ⟨(n : ℝ), by rw [intDelone_def]; exact ⟨(n : ℤ), by simp⟩⟩) →
        1 ≤ ‖betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) (R_op.comp S_op) -
          (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) R_op).comp
            (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) S_op)‖ := by
  classical
  let hV_meas : ∀ w : intDelone, MeasurableSet (intUnitCell w) :=
    fun w ↦ (isNullBoundaryPartition_intUnitCell.isOpen w).measurableSet
  let idx : intDelone → ℕ := fun u ↦ (⌊u.1⌋).toNat
  let e : ∀ u : intDelone, Lp ℂ 2 ((volume : Measure ℝ).restrict (intUnitCell u)) :=
    fun u ↦ (exists_unit_cellVec_discretizationProj_eq_zero hD hφ u (idx u)).choose
  have he_spec := fun u : intDelone ↦
    (exists_unit_cellVec_discretizationProj_eq_zero hD hφ u (idx u)).choose_spec
  have he_le : ∀ u : intDelone, ‖e u‖ ≤ 1 := fun u ↦ (he_spec u).1.le
  let f : ∀ u : intDelone, Lp ℂ 2 ((volume : Measure ℝ).restrict (intUnitCell u)) := fun u ↦
    if h : ∃ v : D (idx u), tsupport (φ (idx u) v) ⊆ intUnitCell u then
      (exists_unit_cellVec_discretizationProj_eq_self (hD (idx u)) (hφ (idx u)) u h).choose
    else 0
  have hf_le : ∀ u : intDelone, ‖f u‖ ≤ 1 := fun u ↦ by
    dsimp only [f]
    split_ifs with h
    · exact (exists_unit_cellVec_discretizationProj_eq_self
        (hD (idx u)) (hφ (idx u)) u h).choose_spec.1.le
    · simp
  let R_op : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    blockDiagRankOneOp volume hV_meas
      isNullBoundaryPartition_intUnitCell.pairwise_disjoint f e hf_le he_le
  let S_op : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    blockDiagRankOneOp volume hV_meas
      isNullBoundaryPartition_intUnitCell.pairwise_disjoint e f he_le hf_le
  have hball : ∀ u : intDelone, intUnitCell u ⊆ Metric.ball u.1 (1 / 2) :=
    fun u ↦ (intUnitCell_eq_ball_half u).subset
  have hR_mem : R_op ∈ spakulaRoeSubalgebra volume :=
    blockDiagRankOneOp_mem_spakulaRoeSubalgebra hasBoundedGeometryMeasure_real_volume
      isDeloneWith_intDelone hV_meas
      isNullBoundaryPartition_intUnitCell.pairwise_disjoint hball f e hf_le he_le
  have hS_eq_star : S_op = star R_op :=
    (blockDiagRankOneOp_star volume hV_meas
      isNullBoundaryPartition_intUnitCell.pairwise_disjoint f e hf_le he_le).symm
  have hcell_bound : ∀ (u : intDelone) (n : ℕ), idx u = n →
      (∃ v : D n, tsupport (φ n v) ⊆ intUnitCell u) →
      1 ≤ ‖betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) (R_op.comp S_op) -
        (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) R_op).comp
          (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) S_op)‖ := by
    intro u n hn hex
    subst hn
    let hμ := hasBoundedGeometryMeasure_real_volume
    have hf_u : ‖f u‖ = 1 ∧ discretizationProj hμ (hD (idx u)) (hφ (idx u))
        (CellL2.zeroExtendLI ℂ (volume : Measure ℝ) (hV_meas u) (f u)) =
        CellL2.zeroExtendLI ℂ (volume : Measure ℝ) (hV_meas u) (f u) := by
      dsimp only [f]
      split_ifs
      exact (exists_unit_cellVec_discretizationProj_eq_self (hD (idx u)) (hφ (idx u)) u hex
        ).choose_spec
    let ξ : Lp ℂ 2 (volume : Measure ℝ) :=
      CellL2.zeroExtendLI ℂ (volume : Measure ℝ) (hV_meas u) (f u)
    let η : Lp ℂ 2 (volume : Measure ℝ) :=
      CellL2.zeroExtendLI ℂ (volume : Measure ℝ) (hV_meas u) (e u)
    have hξ_norm : ‖ξ‖ = 1 := by rw [LinearIsometry.norm_map, hf_u.1]
    have hPξ : discretizationProj hμ (hD (idx u)) (hφ (idx u)) ξ = ξ := hf_u.2
    have hPη : discretizationProj hμ (hD (idx u)) (hφ (idx u)) η = 0 :=
      ((he_spec u).2 (idx u) le_rfl).2
    have hSξ : S_op ξ = η := by
      dsimp only [S_op, ξ, η]
      rw [blockDiagRankOneOp_zeroExtend, inner_self_eq_norm_sq_to_K, hf_u.1]
      simp
    have hRη : R_op η = ξ := by
      dsimp only [R_op, ξ, η]
      rw [blockDiagRankOneOp_zeroExtend, inner_self_eq_norm_sq_to_K, (he_spec u).1]
      simp
    let Δ := betaRaw hμ (hD (idx u)) (hφ (idx u)) (R_op.comp S_op) -
      (betaRaw hμ (hD (idx u)) (hφ (idx u)) R_op).comp
        (betaRaw hμ (hD (idx u)) (hφ (idx u)) S_op)
    have hα_sub : alphaRaw hμ (hD (idx u)) (hφ (idx u)) Δ =
        alphaRaw hμ (hD (idx u)) (hφ (idx u))
          (betaRaw hμ (hD (idx u)) (hφ (idx u)) (R_op.comp S_op)) -
        (alphaRaw hμ (hD (idx u)) (hφ (idx u))
          (betaRaw hμ (hD (idx u)) (hφ (idx u)) R_op)).comp
          (alphaRaw hμ (hD (idx u)) (hφ (idx u))
            (betaRaw hμ (hD (idx u)) (hφ (idx u)) S_op)) := by
      change alphaRawCLM hμ (hD (idx u)) (hφ (idx u)) Δ = _
      rw [map_sub, alphaRawCLM_apply, alphaRawCLM_apply]
      congr 1
      exact alphaRaw_mul hμ (hD (idx u)) (hφ (idx u)) _ _
    have hαΔ_ξ : alphaRaw hμ (hD (idx u)) (hφ (idx u)) Δ ξ = ξ := by
      rw [hα_sub, sub_apply, alphaRaw_betaRaw, alphaRaw_betaRaw, alphaRaw_betaRaw]
      simp only [ContinuousLinearMap.comp_apply, hPξ, hSξ, hRη, hPη, map_zero, sub_zero]
    rw [← norm_alphaRaw hμ (hD (idx u)) (hφ (idx u)) Δ]
    have hle := (alphaRaw hμ (hD (idx u)) (hφ (idx u)) Δ).le_opNorm ξ
    rwa [hαΔ_ξ, hξ_norm, mul_one] at hle
  refine ⟨R_op, S_op, ?_, ?_, hR_mem, hS_eq_star ▸ star_mem hR_mem, hS_eq_star, fun n hex ↦ ?_⟩
  · simpa using hasPropagationLEL2_blockDiagRankOneOp hV_meas
      isNullBoundaryPartition_intUnitCell.pairwise_disjoint hball f e hf_le he_le
  · exact isUniformlyLocallyCompactL2_blockDiagRankOneOp hasBoundedGeometryMeasure_real_volume
      isDeloneWith_intDelone hV_meas
      isNullBoundaryPartition_intUnitCell.pairwise_disjoint hball f e hf_le he_le
  · let u : intDelone := ⟨(n : ℝ), by rw [intDelone_def]; exact ⟨(n : ℤ), by simp⟩⟩
    have hidx : idx u = n := by
      change (⌊(n : ℝ)⌋).toNat = n
      rw [Int.floor_natCast, Int.toNat_natCast]
    exact hcell_bound u n hidx hex

/-- Parametric non-compact counterexample on `(ℝ, volume)` for **every** sequence of `(r n, R n)`
Delone sets `D n ⊆ ℝ` and Delone partitions of unity `φ n` with `R n → 0`: there exist operators
`R_sp, S_sp : SpakulaRoeAlgebra volume` (`S_sp = star R_sp`) such that eventually
`1 ≤ ‖β^{D_n}(R_sp S_sp) - β^{D_n}(R_sp) β^{D_n}(S_sp)‖`, refuting asymptotic multiplicativity of
`β^{D_n}` on `C^*_k(ℝ)` and proving that `b_{R_sp}, b_{S_sp}` belong to
`CStarAlgebra.asymptoticSectionSumSubspace` while `b_{R_sp} * b_{S_sp}` does not. -/
theorem exists_spakulaRoe_not_asymp_mult_parametric_real {r R : ℕ → ℝ} {D : ℕ → Set ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (R n) (D n)) {φ : ∀ n, D n → ℝ → ℝ}
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n))
    (hR_lim : Tendsto R atTop (𝓝 0)) :
    ∃ R_sp S_sp : SpakulaRoeAlgebra (volume : Measure ℝ),
      S_sp = star R_sp ∧
      (∃ K₀ : ℕ, ∀ n ≥ K₀,
        1 ≤ ‖betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) (R_sp.1.comp S_sp.1) -
          (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) R_sp.1).comp
            (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) S_sp.1)‖) ∧
      ¬ Tendsto (fun n ↦
          ‖betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) (R_sp.1.comp S_sp.1) -
            (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) R_sp.1).comp
              (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) S_sp.1)‖)
        atTop (𝓝 0) ∧
      (let β := fun n : ℕ ↦ betaSpakulaCLM hasBoundedGeometryMeasure_real_volume (hD n) (hφ n)
       let hcontr := fun (n : ℕ) (T : SpakulaRoeAlgebra (volume : Measure ℝ)) ↦
         norm_betaSpakulaCLM_apply_le hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) T
       let bR := CStarAlgebra.asymptoticSection β hcontr R_sp
       let bS := CStarAlgebra.asymptoticSection β hcontr S_sp
       bR ∈ CStarAlgebra.asymptoticSectionSumSubspace β hcontr ∧
         bS ∈ CStarAlgebra.asymptoticSectionSumSubspace β hcontr ∧
         bR * bS ∉ CStarAlgebra.asymptoticSectionSumSubspace β hcontr) := by
  obtain ⟨R_op, S_op, _, _, hR_mem, hS_mem, hS_star, hgap⟩ :=
    exists_spakulaRoe_product_gap_core hD hφ
  let R_sp : SpakulaRoeAlgebra (volume : Measure ℝ) := ⟨R_op, hR_mem⟩
  let S_sp : SpakulaRoeAlgebra (volume : Measure ℝ) := ⟨S_op, hS_mem⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <|
    (show Tendsto (fun n ↦ 3 * R n) atTop (𝓝 0) by simpa using hR_lim.const_mul 3).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_gap : ∀ n ≥ K₀,
      1 ≤ ‖betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) (R_sp.1.comp S_sp.1) -
        (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) R_sp.1).comp
          (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) S_sp.1)‖ :=
    fun n hn ↦ hgap n (exists_subordinate_pou_intUnitCell_of_three_mul_le (hD n) (hφ n) _
      (hK₀ n hn))
  have hnot_lim : ¬ Tendsto (fun n ↦
      ‖betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) (R_sp.1.comp S_sp.1) -
        (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) R_sp.1).comp
          (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) S_sp.1)‖) atTop (𝓝 0) :=
    not_tendsto_zero_of_eventually_one_le (eventually_atTop.mpr ⟨K₀, hev_gap⟩)
  refine ⟨R_sp, S_sp, Subtype.ext hS_star, ⟨K₀, hev_gap⟩, hnot_lim, ?_⟩
  intro β hcontr
  exact sectionMul_notMem_of_not_tendsto_abstract β hcontr R_sp S_sp fun hlim ↦
    hnot_lim <| hlim.congr fun n ↦ by
      rw [norm_coe_uniformRoe, AddSubgroupClass.coe_sub, MulMemClass.coe_mul]
      dsimp only [β]
      rw [coe_betaSpakulaCLM, coe_betaSpakulaCLM, coe_betaSpakulaCLM]
      rfl

/-- Quantitative counterexample on `(ℝ, volume)` along `scaledIntDelone` for **every** sequence of
`((n + 2)⁻¹, (n + 2)⁻¹)`-Delone partitions of unity `φ n`: there exist `R_op, S_op ∈ C^*_k(ℝ)`
(`S_op = star R_op`) satisfying `1 ≤ ‖β^{D_n}(R_op S_op) - β^{D_n}(R_op) β^{D_n}(S_op)‖` for all
`n ≥ 2`, so `A = J + B` (`CStarAlgebra.asymptoticSectionSumSubspace`) is not closed under
multiplication. -/
theorem exists_spakulaRoe_not_asymp_mult_scaledIntDelone
    {φ : ∀ n : ℕ, scaledIntDelone n → ℝ → ℝ}
    (hφ : ∀ n : ℕ, IsDelonePartitionOfUnity (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2))
      (scaledIntDelone n) (φ n)) :
    ∃ (R_op S_op : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
      (hR : R_op ∈ spakulaRoeSubalgebra volume) (hS : S_op ∈ spakulaRoeSubalgebra volume),
      S_op = star R_op ∧
      (∀ n ≥ 2, 1 ≤ ‖betaRaw hasBoundedGeometryMeasure_real_volume
          (isDeloneWith_scaledIntDelone n) (hφ n) (R_op.comp S_op) -
        (betaRaw hasBoundedGeometryMeasure_real_volume
          (isDeloneWith_scaledIntDelone n) (hφ n) R_op).comp
          (betaRaw hasBoundedGeometryMeasure_real_volume
            (isDeloneWith_scaledIntDelone n) (hφ n) S_op)‖) ∧
      ¬ Tendsto (fun n ↦ ‖betaRaw hasBoundedGeometryMeasure_real_volume
          (isDeloneWith_scaledIntDelone n) (hφ n) (R_op.comp S_op) -
        (betaRaw hasBoundedGeometryMeasure_real_volume
          (isDeloneWith_scaledIntDelone n) (hφ n) R_op).comp
          (betaRaw hasBoundedGeometryMeasure_real_volume
            (isDeloneWith_scaledIntDelone n) (hφ n) S_op)‖) atTop (𝓝 0) ∧
      (let β := fun n : ℕ ↦
         betaSpakulaCLM hasBoundedGeometryMeasure_real_volume (isDeloneWith_scaledIntDelone n)
           (hφ n)
       let hcontr := fun (n : ℕ) (T : SpakulaRoeAlgebra (volume : Measure ℝ)) ↦
         norm_betaSpakulaCLM_apply_le hasBoundedGeometryMeasure_real_volume
           (isDeloneWith_scaledIntDelone n) (hφ n) T
       let bR := CStarAlgebra.asymptoticSection β hcontr ⟨R_op, hR⟩
       let bS := CStarAlgebra.asymptoticSection β hcontr ⟨S_op, hS⟩
       bR ∈ CStarAlgebra.asymptoticSectionSumSubspace β hcontr ∧
         bS ∈ CStarAlgebra.asymptoticSectionSumSubspace β hcontr ∧
         bR * bS ∉ CStarAlgebra.asymptoticSectionSumSubspace β hcontr) := by
  obtain ⟨R_op, S_op, _, _, hR, hS, hS_star, hgap⟩ :=
    exists_spakulaRoe_product_gap_core isDeloneWith_scaledIntDelone hφ
  have hge2 : ∀ n ≥ 2, 1 ≤ ‖betaRaw hasBoundedGeometryMeasure_real_volume
      (isDeloneWith_scaledIntDelone n) (hφ n) (R_op.comp S_op) -
    (betaRaw hasBoundedGeometryMeasure_real_volume
      (isDeloneWith_scaledIntDelone n) (hφ n) R_op).comp
      (betaRaw hasBoundedGeometryMeasure_real_volume
        (isDeloneWith_scaledIntDelone n) (hφ n) S_op)‖ := fun n hn ↦ by
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2R : 2 * (1 / ((n : ℝ) + 2)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    exact hgap n (exists_subordinate_pou_intUnitCell_of_mem (hφ n)
      (natCast_mem_scaledIntDelone n n) h2R)
  have hnot_lim : ¬ Tendsto (fun n ↦ ‖betaRaw hasBoundedGeometryMeasure_real_volume
      (isDeloneWith_scaledIntDelone n) (hφ n) (R_op.comp S_op) -
    (betaRaw hasBoundedGeometryMeasure_real_volume
      (isDeloneWith_scaledIntDelone n) (hφ n) R_op).comp
      (betaRaw hasBoundedGeometryMeasure_real_volume
        (isDeloneWith_scaledIntDelone n) (hφ n) S_op)‖) atTop (𝓝 0) :=
    not_tendsto_zero_of_eventually_one_le (eventually_atTop.mpr ⟨2, hge2⟩)
  refine ⟨R_op, S_op, hR, hS, hS_star, hge2, hnot_lim, ?_⟩
  intro β hcontr
  exact sectionMul_notMem_of_not_tendsto_abstract β hcontr ⟨R_op, hR⟩ ⟨S_op, hS⟩
    fun hlim ↦ hnot_lim <| hlim.congr fun n ↦ by
      rw [norm_coe_uniformRoe, AddSubgroupClass.coe_sub, MulMemClass.coe_mul]
      dsimp only [β]
      rw [coe_betaSpakulaCLM, coe_betaSpakulaCLM, coe_betaSpakulaCLM]
      rfl

/-- Unconditional non-compact counterexample on `(ℝ, volume)` along `scaledIntDelone` with
`canonicalDelonePou`: there exist `R_op, S_op ∈ spakulaRoeSubalgebra volume` (`S_op = star R_op`)
satisfying `1 ≤ ‖β^{D_n}(R_op S_op) - β^{D_n}(R_op) β^{D_n}(S_op)‖` for **every** `n : ℕ` (and in
particular every `n ≥ 2`), so `β^{D_n}` fails to be asymptotically multiplicative on `C^*_k(ℝ)` and
the section subspace `A = J + B` (`CStarAlgebra.asymptoticSectionSumSubspace` with infinity fiber
`SpakulaRoeAlgebra volume`) is not closed under multiplication in `ℓ^∞(OnePoint ℕ, A_t)`. -/
theorem exists_spakulaRoe_not_asymp_mult_and_sectionSpace_not_mul_closed_real :
    ∃ (R_op S_op : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
      (hR : R_op ∈ spakulaRoeSubalgebra volume) (hS : S_op ∈ spakulaRoeSubalgebra volume),
      S_op = star R_op ∧
      (∀ n : ℕ, 1 ≤ ‖betaRaw hasBoundedGeometryMeasure_real_volume
          (isDeloneSet_scaledIntDelone n).isDeloneWith_canonical
          (canonicalDelonePou_spec hasBoundedGeometryMeasure_real_volume
            (isDeloneSet_scaledIntDelone n)) (R_op.comp S_op) -
        (betaRaw hasBoundedGeometryMeasure_real_volume
          (isDeloneSet_scaledIntDelone n).isDeloneWith_canonical
          (canonicalDelonePou_spec hasBoundedGeometryMeasure_real_volume
            (isDeloneSet_scaledIntDelone n)) R_op).comp
          (betaRaw hasBoundedGeometryMeasure_real_volume
            (isDeloneSet_scaledIntDelone n).isDeloneWith_canonical
            (canonicalDelonePou_spec hasBoundedGeometryMeasure_real_volume
              (isDeloneSet_scaledIntDelone n)) S_op)‖) ∧
      ¬ Tendsto (fun n ↦ ‖betaRaw hasBoundedGeometryMeasure_real_volume
          (isDeloneSet_scaledIntDelone n).isDeloneWith_canonical
          (canonicalDelonePou_spec hasBoundedGeometryMeasure_real_volume
            (isDeloneSet_scaledIntDelone n)) (R_op.comp S_op) -
        (betaRaw hasBoundedGeometryMeasure_real_volume
          (isDeloneSet_scaledIntDelone n).isDeloneWith_canonical
          (canonicalDelonePou_spec hasBoundedGeometryMeasure_real_volume
            (isDeloneSet_scaledIntDelone n)) R_op).comp
          (betaRaw hasBoundedGeometryMeasure_real_volume
            (isDeloneSet_scaledIntDelone n).isDeloneWith_canonical
            (canonicalDelonePou_spec hasBoundedGeometryMeasure_real_volume
              (isDeloneSet_scaledIntDelone n)) S_op)‖) atTop (𝓝 0) ∧
      (let β := fun n : ℕ ↦ canonicalBetaSpakulaCLM hasBoundedGeometryMeasure_real_volume
         (isDeloneSet_scaledIntDelone n)
       let hcontr := fun (n : ℕ) (T : SpakulaRoeAlgebra (volume : Measure ℝ)) ↦
         norm_canonicalBetaSpakulaCLM_apply_le hasBoundedGeometryMeasure_real_volume
           (isDeloneSet_scaledIntDelone n) T
       let bR := CStarAlgebra.asymptoticSection β hcontr ⟨R_op, hR⟩
       let bS := CStarAlgebra.asymptoticSection β hcontr ⟨S_op, hS⟩
       bR ∈ CStarAlgebra.asymptoticSectionSumSubspace β hcontr ∧
         bS ∈ CStarAlgebra.asymptoticSectionSumSubspace β hcontr ∧
         bR * bS ∉ CStarAlgebra.asymptoticSectionSumSubspace β hcontr) := by
  let hD := fun n : ℕ ↦ (isDeloneSet_scaledIntDelone n).isDeloneWith_canonical
  let hφ := fun n : ℕ ↦ canonicalDelonePou_spec hasBoundedGeometryMeasure_real_volume
    (isDeloneSet_scaledIntDelone n)
  obtain ⟨R_op, S_op, _, _, hR, hS, hS_star, hgap⟩ :=
    exists_spakulaRoe_product_gap_core hD hφ
  have hall : ∀ n : ℕ, 1 ≤ ‖betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n)
      (R_op.comp S_op) -
    (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) R_op).comp
      (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) S_op)‖ := fun n ↦ by
    have h2R : 2 * deloneCovRad (scaledIntDelone n) ≤ 1 / 2 := by
      rw [deloneCovRad_scaledIntDelone n, mul_one_div,
        div_le_div_iff₀ (by positivity) two_pos]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact hgap n (exists_subordinate_pou_intUnitCell_of_mem (hφ n)
      (natCast_mem_scaledIntDelone n n) h2R)
  have hnot_lim : ¬ Tendsto (fun n ↦
      ‖betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) (R_op.comp S_op) -
        (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) R_op).comp
          (betaRaw hasBoundedGeometryMeasure_real_volume (hD n) (hφ n) S_op)‖) atTop (𝓝 0) :=
    not_tendsto_zero_of_eventually_one_le (Filter.Eventually.of_forall hall)
  refine ⟨R_op, S_op, hR, hS, hS_star, hall, hnot_lim, ?_⟩
  intro β hcontr
  exact sectionMul_notMem_of_not_tendsto_abstract β hcontr ⟨R_op, hR⟩ ⟨S_op, hS⟩
    fun hlim ↦ hnot_lim <| hlim.congr fun n ↦ by
      rw [norm_coe_uniformRoe, AddSubgroupClass.coe_sub, MulMemClass.coe_mul]
      dsimp only [β]
      rw [coe_canonicalBetaSpakulaCLM, coe_canonicalBetaSpakulaCLM, coe_canonicalBetaSpakulaCLM]
      rfl

end AsymptoticProductAndFieldErratum

end Papers.arxiv_2312_09363
