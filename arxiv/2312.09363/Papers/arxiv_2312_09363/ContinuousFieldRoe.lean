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
public import Papers.arxiv_2312_09363.RangeDensity
public import Papers.arxiv_2312_09363.RoeFieldErratum

import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Continuous Field of Roe Algebras

This module formalizes Section 7 (lines 555–640) of V. Manuilov, *A continuous field of Roe
algebras*, `arXiv:2312.09363` (2025-03-05 revision):

1. **Asymptotic norm recovery (lines 598–606)**: for every bounded operator `S` on `L²(X, μ)` (in
   particular every `S ∈ C^*(X, L²(X, μ))`), `‖β^{D_n}(S)‖ → ‖S‖` as `R(D_n) → 0`.
2. **Chabauty sequence homeomorphism**: for any injective sequence `D : ℕ → ChabautyMetricCloseds
   X x₀` of controlled Delone sets converging to `X`, `OnePoint ℕ` is canonically homeomorphic to
   the subspace `T = {D_n : n ∈ ℕ} ∪ {X} ⊆ \overline{\mathcal D}_F`.
3. **Repaired continuous field of Roe algebras (`A_n = C^*_u(D_n)`, `A_∞ = C^*_𝒟(X)`)**:
   asymptotic multiplicativity `b_{RS} - b_R b_S ∈ J`, norm-closedness of the $*$-algebra
   `A = J + B`, norm continuity `‖b_n‖ → ‖b_∞‖`, and Fell's continuous-field axioms over both
   `OnePoint ℕ` and the Chabauty subspace `T ⊆ \overline{\mathcal D}_F`.
4. **Compact-space verbatim specialization (`A_∞ = C^*_k(X)`)**: on any compact metric space
   without isolated points, `C^*_𝒟(X) = C^*_k(X)`, so the continuous-field theorem holds verbatim
   with Špakula's algebra `C^*_k(X)` as the fiber over `∞`.
5. **Joint intended-domain witnesses**: concrete nontrivial Fell continuous fields of Roe algebras
   over `(ℝ, volume)` (non-compact) and `([0, 1], Measure.comap Subtype.val volume)` (compact,
   verbatim `C^*_k([0, 1])`), confirming joint consistency and non-vacuity of all hypotheses.

## Main declarations

* `tendsto_norm_betaRaw`, `tendsto_norm_betaCLM`, `tendsto_norm_canonicalBetaCLM`: asymptotic norm
  recovery `‖β^{D_n}(S)‖ → ‖S‖` for all `S ∈ B(L²(X, μ))` and `S ∈ C^*(X)`.
* `chabautySeqCarrier`, `ne_univ_of_mem_controlledDeloneSpace`, `onePointNatHomeomorphChabautySeq`:
  canonical homeomorphism `OnePoint ℕ ≃ₜ {D_n : n ∈ ℕ} ∪ {X}`.
* `roeFieldSubalgebra`, `RoeFieldAlgebra`, `roeFieldEval`,
  `sub_asymptoticSection_mul_mem_zeroIdeal`, `isClosed_roeFieldSubalgebra`,
  `tendsto_norm_roeFieldEval`, `isContinuousField_roeAlgebras_onePoint`,
  `canonicalRoeFieldSubalgebra`, `CanonicalRoeFieldAlgebra`, `canonicalRoeFieldEval`,
  `isContinuousField_canonicalRoeAlgebras_onePoint`,
  `isContinuousField_canonicalRoeAlgebras_chabautySubspace`: repaired Section 7 continuous field of
  Roe algebras with fiber `C^*_𝒟(X)`.
* `spakulaRoeFieldSubalgebra_of_compactSpace`, `spakulaRoeFieldEval_of_compactSpace`,
  `isContinuousField_spakulaRoeAlgebras_onePoint_of_compactSpace`,
  `canonicalSpakulaRoeFieldSubalgebra_of_compactSpace`,
  `canonicalSpakulaRoeFieldEval_of_compactSpace`,
  `isContinuousField_canonicalSpakulaRoeAlgebras_onePoint_of_compactSpace`,
  `isContinuousField_canonicalSpakulaRoeAlgebras_chabautySubspace_of_compactSpace`: verbatim
  compact-space continuous field with fiber `C^*_k(X)`.
* `scaledIntChabauty_injective`, `isContinuousField_roeAlgebras_real_witness`, `UnitIcc`,
  `unitIccMeasure`, `unitIccDelone`, `unitIccChabauty`,
  `isContinuousField_spakulaRoeAlgebras_unitIcc_witness`: concrete non-compact and compact
  intended-domain witnesses.

## Source correspondence

* `\label{S7}` (lines 555–583) — `chabautySeqCarrier`, `onePointNatHomeomorphChabautySeq`,
  `roeFieldSubalgebra`, `RoeFieldAlgebra`, `roeFieldEval`.
* `\label{Lem:product}` (lines 584–591) — `sub_asymptoticSection_mul_mem_zeroIdeal`,
  `tendsto_betaSpakulaCLM_mul_of_compactSpace`.
* Section 7 Corollary (lines 593–596) — `roeFieldSubalgebra`,
  `spakulaRoeFieldSubalgebra_of_compactSpace`.
* Section 7 Lemma (lines 598–606) — `tendsto_norm_betaRaw`, `tendsto_norm_betaCLM`,
  `tendsto_norm_canonicalBetaCLM`.
* `\label{120}` (lines 610–616) — `tendsto_norm_roeFieldEval`,
  `tendsto_norm_spakulaRoeFieldEval_of_compactSpace`.
* Section 7 Lemma (lines 618–628) — `isClosed_roeFieldSubalgebra`.
* Section 7 Main Theorem (lines 633–639) — `isContinuousField_roeAlgebras_onePoint`,
  `isContinuousField_canonicalRoeAlgebras_onePoint`,
  `isContinuousField_canonicalRoeAlgebras_chabautySubspace`,
  `isContinuousField_spakulaRoeAlgebras_onePoint_of_compactSpace`,
  `isContinuousField_canonicalSpakulaRoeAlgebras_onePoint_of_compactSpace`,
  `isContinuousField_canonicalSpakulaRoeAlgebras_chabautySubspace_of_compactSpace`.

## Formalization Notes

* Non-compact fiber over `∞` in Section 7 (`\label{Lem:product}`, Corollary on lines 593–596, Main
  Theorem on lines 633–639): as proved in `Papers.arxiv_2312_09363.RoeFieldErratum`, on
  non-compact `(ℝ, volume)` the compressions `β^{D_n}` are not asymptotically multiplicative on
  Špakula's full algebra `C^*_k(ℝ)` and `A = J + B` is not closed under multiplication. Replacing
  the fiber at `∞` by the discretization Roe algebra `C^*_𝒟(X) = \overline{⋃_n α^{D_n}(C^*_u(D_n))}
  ⊆ C^*_k(X)` restores all of Section 7 unconditionally on arbitrary proper bounded-geometry spaces
  without isolated points, while on compact spaces `C^*_𝒟(X) = C^*_k(X)` recovers the verbatim
  statement.
* Proof remark on line 604: the proof claims `‖P_{D_n} S P_{D_n}‖` is non-decreasing, which need
  not hold when the subspaces `H^{D_n}` are not nested. The statement `‖β^{D_n}(S)‖ → ‖S‖` itself
  holds verbatim without monotonicity via strong convergence `P_{D_n} → 1`.
-/

@[expose] public section

open CStarAlgebra Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_09363

/-- Cached `NonUnitalCStarAlgebra` instance on `Metric.UniformRoeAlgebra Y`. -/
noncomputable local instance instNonUnitalCStarAlgebraUniformRoeCF (Y : Type*)
    [PseudoMetricSpace Y] : NonUnitalCStarAlgebra (Metric.UniformRoeAlgebra Y) := inferInstance

/-- Cached `NonUnitalCStarAlgebra` instance on `DiscretizationRoeAlgebra`. -/
noncomputable local instance instNonUnitalCStarAlgebraDiscretizationCF {X : Type*}
    [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {hμ : HasBoundedGeometryMeasure μ}
    {r R : ℕ → ℝ} {D : ℕ → Set X} {φ : ∀ n, D n → X → ℝ}
    {hD : ∀ n, IsDeloneWith (r n) (R n) (D n)}
    {hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n)} :
    NonUnitalCStarAlgebra (DiscretizationRoeAlgebra hμ hD hφ) := inferInstance

/-- Cached `NonUnitalCStarAlgebra` instance on `CanonicalDiscretizationRoeAlgebra`. -/
noncomputable local instance instNonUnitalCStarAlgebraCanonicalDiscretizationCF {X : Type*}
    [MetricSpace X] [ProperSpace X] [PerfectSpace X] [MeasurableSpace X] [BorelSpace X]
    {x₀ : X} {F : ℝ → ℝ} {μ : Measure X} {hμ : HasBoundedGeometryMeasure μ}
    {D : ℕ → ChabautyMetricCloseds X x₀}
    {hD_mem : ∀ n, D n ∈ controlledDeloneSpace X x₀ F} :
    NonUnitalCStarAlgebra (CanonicalDiscretizationRoeAlgebra hμ hD_mem) := inferInstance

/-- Cached `NonUnitalCStarAlgebra` instance on `SpakulaRoeAlgebra μ`. -/
noncomputable local instance instNonUnitalCStarAlgebraSpakulaCF {X : Type*}
    [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) : NonUnitalCStarAlgebra (SpakulaRoeAlgebra μ) := inferInstance

/-! ### Asymptotic Norm Recovery on `B(L²(X, μ))` and `C^*(X)` -/

section NormRecovery

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Asymptotic norm recovery `‖β^{D_n}(S)‖ → ‖S‖` for every bounded operator `S` on `L²(X, μ)`
along any sequence of Delone partitions of unity with `R n → 0`. -/
theorem tendsto_norm_betaRaw {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℕ → ℝ} {D : ℕ → Set X} {φ : ∀ n, D n → X → ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (R n) (D n))
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n))
    (hR : Tendsto R atTop (𝓝 0)) (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    Tendsto (fun n ↦ ‖betaRaw hμ (hD n) (hφ n) S‖) atTop (𝓝 ‖S‖) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  by_cases hS : S = 0
  · refine ⟨0, fun n _ ↦ ?_⟩
    simp [hS, betaRaw_zero, hε]
  have hS_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS
  have hnot : ¬ ∀ x : Lp ℂ 2 μ, ‖S x‖ ≤ max 0 (‖S‖ - ε / 2) * ‖x‖ := by
    intro hall
    have hle : ‖S‖ ≤ max 0 (‖S‖ - ε / 2) :=
      ContinuousLinearMap.opNorm_le_bound S (le_max_left _ _) hall
    rcases le_total 0 (‖S‖ - ε / 2) with h0 | h0
    · rw [max_eq_right h0] at hle; linarith
    · rw [max_eq_left h0] at hle; linarith
  push Not at hnot
  obtain ⟨x, hx⟩ := hnot
  have hx_ne : x ≠ 0 := by intro hx0; subst hx0; simp at hx
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let u : Lp ℂ 2 μ := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_norm_pos),
      inv_mul_cancel₀ hx_norm_pos.ne']
  have hSu_gt : ‖S‖ - ε / 2 < ‖S u‖ := by
    have h1 : ‖S‖ - ε / 2 ≤ max 0 (‖S‖ - ε / 2) := le_max_right _ _
    have h2 : (‖S‖ - ε / 2) * ‖x‖ < ‖S x‖ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hx_norm_pos.le) hx
    have h3 : ‖S u‖ = ‖S x‖ / ‖x‖ := by
      dsimp only [u]
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx_norm_pos), inv_mul_eq_div]
    rw [h3, lt_div_iff₀ hx_norm_pos]; exact h2
  have hPu : Tendsto (fun n ↦ discretizationProj hμ (hD n) (hφ n) u) atTop (𝓝 u) :=
    tendsto_discretizationProj_strong hμ hD hφ hR u
  have hPSu : Tendsto (fun n ↦ discretizationProj hμ (hD n) (hφ n) (S u)) atTop (𝓝 (S u)) :=
    tendsto_discretizationProj_strong hμ hD hφ hR (S u)
  have hcomp : Tendsto (fun n ↦ discretizationProj hμ (hD n) (hφ n)
      (S (discretizationProj hμ (hD n) (hφ n) u))) atTop (𝓝 (S u)) := by
    refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hPSu (δ / 2) (half_pos hδ)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hPu (δ / (2 * (‖S‖ + 1))) (by positivity)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    let P := discretizationProj hμ (hD n) (hφ n)
    have hsplit : P (S (P u)) - S u = P (S (P u - u)) + (P (S u) - S u) := by
      rw [map_sub, map_sub]; abel
    have hterm1 : ‖P (S (P u - u))‖ ≤ ‖S‖ * ‖P u - u‖ :=
      (norm_discretizationProj_apply_le hμ (hD n) (hφ n) _).trans (S.le_opNorm _)
    have hPu_lt : ‖P u - u‖ < δ / (2 * (‖S‖ + 1)) := by
      simpa [dist_eq_norm] using hN₂ n (le_of_max_le_right hn)
    have hterm1' : ‖P (S (P u - u))‖ < δ / 2 := by
      have hpos : (0 : ℝ) < ‖S‖ + 1 := by positivity
      calc ‖P (S (P u - u))‖
        _ ≤ ‖S‖ * ‖P u - u‖ := hterm1
        _ ≤ (‖S‖ + 1) * ‖P u - u‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖S‖ + 1) * (δ / (2 * (‖S‖ + 1))) := mul_lt_mul_of_pos_left hPu_lt hpos
        _ = δ / 2 := by field_simp
    have hterm2 : ‖P (S u) - S u‖ < δ / 2 := by
      simpa [dist_eq_norm] using hN₁ n (le_of_max_le_left hn)
    calc ‖P (S (P u)) - S u‖
      _ ≤ ‖P (S (P u - u))‖ + ‖P (S u) - S u‖ := hsplit ▸ norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hterm1' hterm2
      _ = δ := add_halves δ
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| hcomp.norm.eventually (lt_mem_nhds hSu_gt)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : ‖betaRaw hμ (hD n) (hφ n) S‖ ≤ ‖S‖ := norm_betaRaw_le hμ (hD n) (hφ n) S
  have hge : ‖S‖ - ε / 2 < ‖betaRaw hμ (hD n) (hφ n) S‖ := by
    have h_eq : ‖betaRaw hμ (hD n) (hφ n) S‖ =
        ‖(discretizationProj hμ (hD n) (hφ n)).comp
          (S.comp (discretizationProj hμ (hD n) (hφ n)))‖ := by
      rw [← norm_alphaRaw hμ (hD n) (hφ n), alphaRaw_betaRaw]
    rw [h_eq]
    refine (hN n hn).trans_le ?_
    have hle_op := ((discretizationProj hμ (hD n) (hφ n)).comp
      (S.comp (discretizationProj hμ (hD n) (hφ n)))).le_opNorm u
    simpa [hu_norm] using hle_op
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Asymptotic norm recovery `‖β^{D_n}(S)‖ → ‖S‖` for every `S ∈ C^*(X, L²(X, μ))`. -/
theorem tendsto_norm_betaCLM {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℕ → ℝ} {D : ℕ → Set X} {φ : ∀ n, D n → X → ℝ}
    (hD : ∀ n, IsDeloneWith (r n) (R n) (D n))
    (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n))
    (hR : Tendsto R atTop (𝓝 0)) (S : RoeL2Algebra μ) :
    Tendsto (fun n ↦ ‖betaCLM hμ (hD n) (hφ n) S‖) atTop (𝓝 ‖S‖) :=
  tendsto_norm_betaRaw hμ hD hφ hR S.1

/-- Canonical asymptotic norm recovery `‖β^{D_n}(S)‖ → ‖S‖` for every `S ∈ C^*(X, L²(X, μ))`
along any controlled Delone sequence converging to `X`. -/
theorem tendsto_norm_canonicalBetaCLM [PerfectSpace X] (x₀ : X) {F : ℝ → ℝ}
    (hF : IsControlFun F) {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {D : ℕ → ChabautyMetricCloseds X x₀} (hD_mem : ∀ n, D n ∈ controlledDeloneSpace X x₀ F)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) (S : RoeL2Algebra μ) :
    have : Nonempty X := ⟨x₀⟩
    Tendsto (fun n ↦ ‖canonicalBetaCLM hμ (hD_mem n).1 S‖) atTop (𝓝 ‖S‖) := by
  have : Nonempty X := ⟨x₀⟩
  exact tendsto_norm_betaCLM hμ (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
    (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1)
    (tendsto_deloneCovRad_zero_of_tendsto_univ x₀ hF hD_mem hlim) S

end NormRecovery

/-! ### Homeomorphism Between `OnePoint ℕ` and Convergent Chabauty Sequences -/

section ChabautySubspace

variable {X : Type*} [MetricSpace X]

/-- Subspace `T = {D_n : n ∈ ℕ} ∪ {X}` of `ChabautyMetricCloseds X x₀` determined by a sequence
`D : ℕ → ChabautyMetricCloseds X x₀`. -/
def chabautySeqCarrier {x₀ : X} (D : ℕ → ChabautyMetricCloseds X x₀) :
    Set (ChabautyMetricCloseds X x₀) :=
  Set.range D ∪ {ChabautyMetricCloseds.univ}

lemma chabautySeqCarrier_def {x₀ : X} (D : ℕ → ChabautyMetricCloseds X x₀) :
    chabautySeqCarrier D = Set.range D ∪ {ChabautyMetricCloseds.univ} := rfl

@[simp, grind =]
theorem mem_chabautySeqCarrier_iff {x₀ : X} {D : ℕ → ChabautyMetricCloseds X x₀}
    {E : ChabautyMetricCloseds X x₀} :
    E ∈ chabautySeqCarrier D ↔ (∃ n : ℕ, D n = E) ∨ E = ChabautyMetricCloseds.univ := by
  simp [chabautySeqCarrier_def, or_comm]

/-- Over a metric space without isolated points, no element of `controlledDeloneSpace X x₀ F`
equals the full space `ChabautyMetricCloseds.univ`. -/
theorem ne_univ_of_mem_controlledDeloneSpace [PerfectSpace X] (x₀ : X) {F : ℝ → ℝ}
    {D : ChabautyMetricCloseds X x₀} (hD : D ∈ controlledDeloneSpace X x₀ F) :
    D ≠ ChabautyMetricCloseds.univ := by
  have : Nonempty X := ⟨x₀⟩
  intro heq
  exact hD.1.ne_univ (congrArg (fun E : ChabautyMetricCloseds X x₀ ↦ (E : Set X)) heq)

/-- Canonical homeomorphism `OnePoint ℕ ≃ₜ ↥(chabautySeqCarrier D)` for any injective sequence
`D : ℕ → ChabautyMetricCloseds X x₀` disjoint from `univ` and converging to `univ`. -/
noncomputable def onePointNatHomeomorphChabautySeq {x₀ : X}
    {D : ℕ → ChabautyMetricCloseds X x₀} (hD_inj : Function.Injective D)
    (hD_ne : ∀ n, D n ≠ ChabautyMetricCloseds.univ)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) :
    OnePoint ℕ ≃ₜ ↥(chabautySeqCarrier D) := by
  classical
  let toFun : OnePoint ℕ → ↥(chabautySeqCarrier D) :=
    OnePoint.rec ⟨ChabautyMetricCloseds.univ, Or.inr rfl⟩ fun n ↦ ⟨D n, Or.inl ⟨n, rfl⟩⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      induction a using OnePoint.rec with
      | infty =>
        induction b using OnePoint.rec with
        | infty => rfl
        | coe n => exact absurd (congrArg Subtype.val hab).symm (hD_ne n)
      | coe m =>
        induction b using OnePoint.rec with
        | infty => exact absurd (congrArg Subtype.val hab) (hD_ne m)
        | coe n => exact congrArg OnePoint.some (hD_inj (congrArg Subtype.val hab))
    · rintro ⟨E, ⟨n, rfl⟩ | rfl⟩
      · exact ⟨(n : OnePoint ℕ), rfl⟩
      · exact ⟨OnePoint.infty, rfl⟩
  have hcont : Continuous toFun :=
    (OnePoint.continuous_iff_from_nat toFun).mpr <| tendsto_subtype_rng.mpr hlim
  exact hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun hbij)

@[simp]
theorem onePointNatHomeomorphChabautySeq_coe {x₀ : X} {D : ℕ → ChabautyMetricCloseds X x₀}
    (hD_inj : Function.Injective D) (hD_ne : ∀ n, D n ≠ ChabautyMetricCloseds.univ)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) (n : ℕ) :
    (onePointNatHomeomorphChabautySeq hD_inj hD_ne hlim (n : OnePoint ℕ) :
      ChabautyMetricCloseds X x₀) = D n := rfl

@[simp]
theorem onePointNatHomeomorphChabautySeq_infty {x₀ : X} {D : ℕ → ChabautyMetricCloseds X x₀}
    (hD_inj : Function.Injective D) (hD_ne : ∀ n, D n ≠ ChabautyMetricCloseds.univ)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) :
    (onePointNatHomeomorphChabautySeq hD_inj hD_ne hlim OnePoint.infty :
      ChabautyMetricCloseds X x₀) = ChabautyMetricCloseds.univ := rfl

end ChabautySubspace

/-! ### Repaired Continuous Field of Roe Algebras with Fiber `C^*_𝒟(X)` -/

section RepairedContinuousField

section ParametricField

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
variable {r R : ℕ → ℝ} {D : ℕ → Set X} {φ : ∀ n, D n → X → ℝ}
variable (hD : ∀ n, IsDeloneWith (r n) (R n) (D n))
variable (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n))

theorem norm_betaDiscretizationCLM_apply_le (n : ℕ) (S : DiscretizationRoeAlgebra hμ hD hφ) :
    ‖betaDiscretizationCLM hμ hD hφ n S‖ ≤ ‖S‖ :=
  norm_betaRaw_le hμ (hD n) (hφ n) S.1

/-- The norm-closed $*$-subalgebra `A = J + B` inside `∏_{t ∈ OnePoint ℕ} A_t` with fibers
`A_n = C^*_u(D_n)` and `A_∞ = C^*_𝒟(X)`. -/
noncomputable def roeFieldSubalgebra :
    NonUnitalStarSubalgebra ℂ (lp (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n))
      (DiscretizationRoeAlgebra hμ hD hφ)) ∞) :=
  CStarAlgebra.asymptoticFieldSubalgebra
    (A_nat := fun n ↦ Metric.UniformRoeAlgebra (D n))
    (A_infty := DiscretizationRoeAlgebra hμ hD hφ)
    (betaDiscretizationCLM hμ hD hφ)
    (norm_betaDiscretizationCLM_apply_le hμ hD hφ)
    (betaDiscretizationCLM_star hμ hD hφ)
    (tendsto_betaDiscretizationCLM_mul hμ hD hφ)

lemma roeFieldSubalgebra_def :
    roeFieldSubalgebra hμ hD hφ =
      CStarAlgebra.asymptoticFieldSubalgebra
        (A_nat := fun n ↦ Metric.UniformRoeAlgebra (D n))
        (A_infty := DiscretizationRoeAlgebra hμ hD hφ)
        (betaDiscretizationCLM hμ hD hφ)
        (norm_betaDiscretizationCLM_apply_le hμ hD hφ)
        (betaDiscretizationCLM_star hμ hD hφ)
        (tendsto_betaDiscretizationCLM_mul hμ hD hφ) := rfl

/-- Norm-closedness instance equipping `roeFieldSubalgebra` with `NonUnitalCStarAlgebra`. -/
instance instIsClosedRoeFieldSubalgebra :
    IsClosed (roeFieldSubalgebra hμ hD hφ :
      Set (lp (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n))
        (DiscretizationRoeAlgebra hμ hD hφ)) ∞)) :=
  CStarAlgebra.isClosed_asymptoticFieldSubalgebra _ _ _ _

/-- Bundled total $C^*$-algebra `A = J + B` of the continuous field of Roe algebras. -/
abbrev RoeFieldAlgebra := ↥(roeFieldSubalgebra hμ hD hφ)

/-- Norm-closedness of the $*$-algebra `A = J + B` in `lp (AsymptoticFiber ...) ∞`. -/
theorem isClosed_roeFieldSubalgebra :
    IsClosed (roeFieldSubalgebra hμ hD hφ :
      Set (lp (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n))
        (DiscretizationRoeAlgebra hμ hD hφ)) ∞)) :=
  instIsClosedRoeFieldSubalgebra hμ hD hφ

/-- Coordinate evaluation $*$-homomorphism `π_t : A →⋆ₙₐ[ℂ] A_t` (`t ∈ OnePoint ℕ`). -/
noncomputable def roeFieldEval (t : OnePoint ℕ) :
    RoeFieldAlgebra hμ hD hφ →⋆ₙₐ[ℂ]
      AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n))
        (DiscretizationRoeAlgebra hμ hD hφ) t :=
  CStarAlgebra.asymptoticFieldEval
    (A_nat := fun n ↦ Metric.UniformRoeAlgebra (D n))
    (A_infty := DiscretizationRoeAlgebra hμ hD hφ)
    (betaDiscretizationCLM hμ hD hφ)
    (norm_betaDiscretizationCLM_apply_le hμ hD hφ)
    (betaDiscretizationCLM_star hμ hD hφ)
    (tendsto_betaDiscretizationCLM_mul hμ hD hφ) t

@[simp]
theorem roeFieldEval_apply (t : OnePoint ℕ) (x : RoeFieldAlgebra hμ hD hφ) :
    roeFieldEval hμ hD hφ t x =
      (x : lp (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n))
        (DiscretizationRoeAlgebra hμ hD hφ)) ∞) t := rfl

/-- Asymptotic multiplicativity in section form: `b_{RS} - b_R * b_S ∈ J` for all
`R, S : DiscretizationRoeAlgebra hμ hD hφ`. -/
theorem sub_asymptoticSection_mul_mem_zeroIdeal (A B : DiscretizationRoeAlgebra hμ hD hφ) :
    asymptoticSection (betaDiscretizationCLM hμ hD hφ)
        (norm_betaDiscretizationCLM_apply_le hμ hD hφ) (A * B) -
      asymptoticSection (betaDiscretizationCLM hμ hD hφ)
        (norm_betaDiscretizationCLM_apply_le hμ hD hφ) A *
        asymptoticSection (betaDiscretizationCLM hμ hD hφ)
          (norm_betaDiscretizationCLM_apply_le hμ hD hφ) B ∈
      asymptoticZeroIdeal (fun n ↦ Metric.UniformRoeAlgebra (D n))
        (DiscretizationRoeAlgebra hμ hD hφ) :=
  CStarAlgebra.asymptoticSection_mul_sub_mem_asymptoticZeroIdeal
    (betaDiscretizationCLM hμ hD hφ)
    (norm_betaDiscretizationCLM_apply_le hμ hD hφ)
    (tendsto_betaDiscretizationCLM_mul hμ hD hφ) A B

/-- Main continuous-field theorem over `OnePoint ℕ`: the triple `(OnePoint ℕ, A, π_t)` with fibers
`A_n = C^*_u(D_n)` and `A_∞ = C^*_𝒟(X)` is a Fell continuous field of $C^*$-algebras. -/
theorem isContinuousField_roeAlgebras_onePoint :
    IsContinuousField (OnePoint ℕ) (RoeFieldAlgebra hμ hD hφ)
      (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n))
        (DiscretizationRoeAlgebra hμ hD hφ))
      (roeFieldEval hμ hD hφ) :=
  CStarAlgebra.isContinuousField_asymptotic
    (betaDiscretizationCLM hμ hD hφ) (norm_betaDiscretizationCLM_apply_le hμ hD hφ)
    (betaDiscretizationCLM_star hμ hD hφ) (tendsto_betaDiscretizationCLM_mul hμ hD hφ)
    (tendsto_norm_betaDiscretizationCLM hμ hD hφ)

/-- Norm continuity at `∞` for every section `b ∈ A`: `‖π_n(b)‖ → ‖π_∞(b)‖`. -/
theorem tendsto_norm_roeFieldEval (b : RoeFieldAlgebra hμ hD hφ) :
    Tendsto (fun n : ℕ ↦ ‖roeFieldEval hμ hD hφ (n : OnePoint ℕ) b‖)
      atTop (𝓝 ‖roeFieldEval hμ hD hφ OnePoint.infty b‖) :=
  (OnePoint.continuous_iff_from_nat _).mp
    ((isContinuousField_roeAlgebras_onePoint hμ hD hφ).continuous_norm b)

end ParametricField

section CanonicalField

variable {X : Type*} [MetricSpace X] [ProperSpace X] [PerfectSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable {x₀ : X} {F : ℝ → ℝ} {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
variable {D : ℕ → ChabautyMetricCloseds X x₀}
variable (hD_mem : ∀ n, D n ∈ controlledDeloneSpace X x₀ F)

theorem norm_canonicalBetaDiscretizationCLM_apply_le (n : ℕ)
    (S : CanonicalDiscretizationRoeAlgebra hμ hD_mem) :
    ‖canonicalBetaDiscretizationCLM hμ hD_mem n S‖ ≤ ‖S‖ :=
  ((canonicalBetaDiscretizationCLM hμ hD_mem n).le_opNorm S).trans <|
    mul_le_of_le_one_left (norm_nonneg S) (norm_canonicalBetaDiscretizationCLM_le hμ hD_mem n)

/-- Canonical total $*$-subalgebra `A = J + B` associated with a controlled Delone sequence
`D : ℕ → ChabautyMetricCloseds X x₀`. -/
noncomputable def canonicalRoeFieldSubalgebra :
    NonUnitalStarSubalgebra ℂ (lp (AsymptoticFiber
      (fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
      (CanonicalDiscretizationRoeAlgebra hμ hD_mem)) ∞) :=
  CStarAlgebra.asymptoticFieldSubalgebra
    (A_nat := fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
    (A_infty := CanonicalDiscretizationRoeAlgebra hμ hD_mem)
    (canonicalBetaDiscretizationCLM hμ hD_mem)
    (norm_canonicalBetaDiscretizationCLM_apply_le hμ hD_mem)
    (canonicalBetaDiscretizationCLM_star hμ hD_mem)
    (tendsto_canonicalBetaDiscretizationCLM_mul hμ hD_mem)

lemma canonicalRoeFieldSubalgebra_def :
    canonicalRoeFieldSubalgebra hμ hD_mem =
      CStarAlgebra.asymptoticFieldSubalgebra
        (A_nat := fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
        (A_infty := CanonicalDiscretizationRoeAlgebra hμ hD_mem)
        (canonicalBetaDiscretizationCLM hμ hD_mem)
        (norm_canonicalBetaDiscretizationCLM_apply_le hμ hD_mem)
        (canonicalBetaDiscretizationCLM_star hμ hD_mem)
        (tendsto_canonicalBetaDiscretizationCLM_mul hμ hD_mem) := rfl

/-- Norm-closedness instance equipping `canonicalRoeFieldSubalgebra` with
`NonUnitalCStarAlgebra`. -/
instance instIsClosedCanonicalRoeFieldSubalgebra :
    IsClosed (canonicalRoeFieldSubalgebra hμ hD_mem :
      Set (lp (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
        (CanonicalDiscretizationRoeAlgebra hμ hD_mem)) ∞)) :=
  CStarAlgebra.isClosed_asymptoticFieldSubalgebra _ _ _ _

/-- Bundled canonical total $C^*$-algebra `A = J + B`. -/
abbrev CanonicalRoeFieldAlgebra := ↥(canonicalRoeFieldSubalgebra hμ hD_mem)

/-- Canonical coordinate evaluation $*$-homomorphism `π_t : A →⋆ₙₐ[ℂ] A_t` (`t ∈ OnePoint ℕ`). -/
noncomputable def canonicalRoeFieldEval (t : OnePoint ℕ) :
    CanonicalRoeFieldAlgebra hμ hD_mem →⋆ₙₐ[ℂ]
      AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
        (CanonicalDiscretizationRoeAlgebra hμ hD_mem) t :=
  CStarAlgebra.asymptoticFieldEval
    (A_nat := fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
    (A_infty := CanonicalDiscretizationRoeAlgebra hμ hD_mem)
    (canonicalBetaDiscretizationCLM hμ hD_mem)
    (norm_canonicalBetaDiscretizationCLM_apply_le hμ hD_mem)
    (canonicalBetaDiscretizationCLM_star hμ hD_mem)
    (tendsto_canonicalBetaDiscretizationCLM_mul hμ hD_mem) t

@[simp]
theorem canonicalRoeFieldEval_apply (t : OnePoint ℕ) (x : CanonicalRoeFieldAlgebra hμ hD_mem) :
    canonicalRoeFieldEval hμ hD_mem t x =
      (x : lp (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
        (CanonicalDiscretizationRoeAlgebra hμ hD_mem)) ∞) t := rfl

/-- Controlled-Delone continuous field of Roe algebras over `OnePoint ℕ` with fibers
`A_n = C^*_u(D_n)` and `A_∞ = C^*_𝒟(X)`. -/
theorem isContinuousField_canonicalRoeAlgebras_onePoint :
    IsContinuousField (OnePoint ℕ) (CanonicalRoeFieldAlgebra hμ hD_mem)
      (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
        (CanonicalDiscretizationRoeAlgebra hμ hD_mem))
      (canonicalRoeFieldEval hμ hD_mem) :=
  CStarAlgebra.isContinuousField_asymptotic
    (canonicalBetaDiscretizationCLM hμ hD_mem)
    (norm_canonicalBetaDiscretizationCLM_apply_le hμ hD_mem)
    (canonicalBetaDiscretizationCLM_star hμ hD_mem)
    (tendsto_canonicalBetaDiscretizationCLM_mul hμ hD_mem)
    (tendsto_norm_canonicalBetaDiscretizationCLM hμ hD_mem)

/-- Controlled-Delone continuous field of Roe algebras over the Chabauty subspace
`T = {D_n : n ∈ ℕ} ∪ {X} ⊆ \overline{\mathcal D}_F` for any injective sequence
`D n ∈ controlledDeloneSpace X x₀ F` converging to `X`. -/
theorem isContinuousField_canonicalRoeAlgebras_chabautySubspace
    (hD_inj : Function.Injective D) (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) :
    let e := (onePointNatHomeomorphChabautySeq hD_inj
      (fun n ↦ ne_univ_of_mem_controlledDeloneSpace x₀ (hD_mem n)) hlim).symm
    IsContinuousField ↥(chabautySeqCarrier D) (CanonicalRoeFieldAlgebra hμ hD_mem)
      (fun s ↦ AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
        (CanonicalDiscretizationRoeAlgebra hμ hD_mem) (e s))
      (fun s ↦ canonicalRoeFieldEval hμ hD_mem (e s)) :=
  (isContinuousField_canonicalRoeAlgebras_onePoint hμ hD_mem).comapHomeomorph
    (onePointNatHomeomorphChabautySeq hD_inj
      (fun n ↦ ne_univ_of_mem_controlledDeloneSpace x₀ (hD_mem n)) hlim).symm

end CanonicalField

end RepairedContinuousField

/-! ### Compact-Space Verbatim Continuous Field with Fiber `C^*_k(X)` -/

section CompactSpakulaField

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)

section CompactParametricField

variable {r R : ℕ → ℝ} {D : ℕ → Set X} {φ : ∀ n, D n → X → ℝ}
variable (hD : ∀ n, IsDeloneWith (r n) (R n) (D n))
variable (hφ : ∀ n, IsDelonePartitionOfUnity (r n) (R n) (D n) (φ n))

/-- Over a compact metric space with `R n → 0`, the Špakula compression maps
`β^{D_n} : C^*_k(X) →L[ℂ] C^*_u(D_n)` are asymptotically multiplicative. -/
theorem tendsto_betaSpakulaCLM_mul_of_compactSpace (hR : Tendsto R atTop (𝓝 0))
    (A B : SpakulaRoeAlgebra μ) :
    Tendsto (fun n ↦ ‖betaSpakulaCLM hμ (hD n) (hφ n) (A * B) -
      betaSpakulaCLM hμ (hD n) (hφ n) A * betaSpakulaCLM hμ (hD n) (hφ n) B‖) atTop (𝓝 0) := by
  let e := (discretizationRoeEquivSpakula_of_compactSpace hμ hD hφ hR).symm
  refine (tendsto_betaDiscretizationCLM_mul hμ hD hφ (e A) (e B)).congr fun n ↦ ?_
  have h1 : betaDiscretizationCLM hμ hD hφ n (e A * e B) =
      betaSpakulaCLM hμ (hD n) (hφ n) (A * B) := Subtype.ext <| by
    rw [coe_betaDiscretizationCLM, coe_betaSpakulaCLM]; rfl
  have h2 : betaDiscretizationCLM hμ hD hφ n (e A) =
      betaSpakulaCLM hμ (hD n) (hφ n) A := Subtype.ext <| by
    rw [coe_betaDiscretizationCLM, coe_betaSpakulaCLM]; rfl
  have h3 : betaDiscretizationCLM hμ hD hφ n (e B) =
      betaSpakulaCLM hμ (hD n) (hφ n) B := Subtype.ext <| by
    rw [coe_betaDiscretizationCLM, coe_betaSpakulaCLM]; rfl
  rw [h1, h2, h3]

/-- Over a compact metric space with `R n → 0`, `‖β^{D_n}(S)‖ → ‖S‖` for every
`S : SpakulaRoeAlgebra μ`. -/
theorem tendsto_norm_betaSpakulaCLM_of_compactSpace (hR : Tendsto R atTop (𝓝 0))
    (S : SpakulaRoeAlgebra μ) :
    Tendsto (fun n ↦ ‖betaSpakulaCLM hμ (hD n) (hφ n) S‖) atTop (𝓝 ‖S‖) :=
  (tendsto_norm_betaRaw hμ hD hφ hR S.1).congr fun n ↦ by
    rw [← coe_betaSpakulaCLM hμ (hD n) (hφ n) S]; rfl

/-- Compact-space total $*$-subalgebra `A = J + B` with fibers `A_n = C^*_u(D_n)` and
`A_∞ = C^*_k(X)`. -/
noncomputable def spakulaRoeFieldSubalgebra_of_compactSpace (hR : Tendsto R atTop (𝓝 0)) :
    NonUnitalStarSubalgebra ℂ (lp (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n))
      (SpakulaRoeAlgebra μ)) ∞) :=
  CStarAlgebra.asymptoticFieldSubalgebra
    (A_nat := fun n ↦ Metric.UniformRoeAlgebra (D n))
    (A_infty := SpakulaRoeAlgebra μ)
    (fun n ↦ betaSpakulaCLM hμ (hD n) (hφ n))
    (fun n S ↦ norm_betaSpakulaCLM_apply_le hμ (hD n) (hφ n) S)
    (fun n S ↦ betaSpakulaCLM_star hμ (hD n) (hφ n) S)
    (tendsto_betaSpakulaCLM_mul_of_compactSpace hμ hD hφ hR)

lemma spakulaRoeFieldSubalgebra_of_compactSpace_def (hR : Tendsto R atTop (𝓝 0)) :
    spakulaRoeFieldSubalgebra_of_compactSpace hμ hD hφ hR =
      CStarAlgebra.asymptoticFieldSubalgebra
        (A_nat := fun n ↦ Metric.UniformRoeAlgebra (D n))
        (A_infty := SpakulaRoeAlgebra μ)
        (fun n ↦ betaSpakulaCLM hμ (hD n) (hφ n))
        (fun n S ↦ norm_betaSpakulaCLM_apply_le hμ (hD n) (hφ n) S)
        (fun n S ↦ betaSpakulaCLM_star hμ (hD n) (hφ n) S)
        (tendsto_betaSpakulaCLM_mul_of_compactSpace hμ hD hφ hR) := rfl

/-- Norm-closedness instance equipping `spakulaRoeFieldSubalgebra_of_compactSpace` with
`NonUnitalCStarAlgebra`. -/
instance instIsClosedSpakulaRoeFieldSubalgebra_of_compactSpace (hR : Tendsto R atTop (𝓝 0)) :
    IsClosed (spakulaRoeFieldSubalgebra_of_compactSpace hμ hD hφ hR :
      Set (lp (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n))
        (SpakulaRoeAlgebra μ)) ∞)) :=
  CStarAlgebra.isClosed_asymptoticFieldSubalgebra _ _ _ _

/-- Coordinate evaluation $*$-homomorphism `π_t : A →⋆ₙₐ[ℂ] A_t` on the compact-space Špakula
continuous field (`A_∞ = C^*_k(X)`). -/
noncomputable def spakulaRoeFieldEval_of_compactSpace (hR : Tendsto R atTop (𝓝 0))
    (t : OnePoint ℕ) :
    spakulaRoeFieldSubalgebra_of_compactSpace hμ hD hφ hR →⋆ₙₐ[ℂ]
      AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n)) (SpakulaRoeAlgebra μ) t :=
  CStarAlgebra.asymptoticFieldEval
    (A_nat := fun n ↦ Metric.UniformRoeAlgebra (D n))
    (A_infty := SpakulaRoeAlgebra μ)
    (fun n ↦ betaSpakulaCLM hμ (hD n) (hφ n))
    (fun n S ↦ norm_betaSpakulaCLM_apply_le hμ (hD n) (hφ n) S)
    (fun n S ↦ betaSpakulaCLM_star hμ (hD n) (hφ n) S)
    (tendsto_betaSpakulaCLM_mul_of_compactSpace hμ hD hφ hR) t

@[simp]
theorem spakulaRoeFieldEval_of_compactSpace_apply (hR : Tendsto R atTop (𝓝 0))
    (t : OnePoint ℕ) (x : spakulaRoeFieldSubalgebra_of_compactSpace hμ hD hφ hR) :
    spakulaRoeFieldEval_of_compactSpace hμ hD hφ hR t x =
      (x : lp (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n))
        (SpakulaRoeAlgebra μ)) ∞) t := rfl

/-- Verbatim compact-space continuous field of Roe algebras over `OnePoint ℕ` with fibers
`A_n = C^*_u(D_n)` and `A_∞ = C^*_k(X)`. -/
theorem isContinuousField_spakulaRoeAlgebras_onePoint_of_compactSpace
    (hR : Tendsto R atTop (𝓝 0)) :
    IsContinuousField (OnePoint ℕ) (spakulaRoeFieldSubalgebra_of_compactSpace hμ hD hφ hR)
      (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n)) (SpakulaRoeAlgebra μ))
      (spakulaRoeFieldEval_of_compactSpace hμ hD hφ hR) :=
  CStarAlgebra.isContinuousField_asymptotic
    (fun n ↦ betaSpakulaCLM hμ (hD n) (hφ n))
    (fun n S ↦ norm_betaSpakulaCLM_apply_le hμ (hD n) (hφ n) S)
    (fun n S ↦ betaSpakulaCLM_star hμ (hD n) (hφ n) S)
    (tendsto_betaSpakulaCLM_mul_of_compactSpace hμ hD hφ hR)
    (tendsto_norm_betaSpakulaCLM_of_compactSpace hμ hD hφ hR)

/-- Verbatim compact-space norm continuity at `∞`: `‖π_n(b)‖ → ‖π_∞(b)‖` for every section in the
Špakula Roe field. -/
theorem tendsto_norm_spakulaRoeFieldEval_of_compactSpace (hR : Tendsto R atTop (𝓝 0))
    (b : spakulaRoeFieldSubalgebra_of_compactSpace hμ hD hφ hR) :
    Tendsto (fun n : ℕ ↦ ‖spakulaRoeFieldEval_of_compactSpace hμ hD hφ hR (n : OnePoint ℕ) b‖)
      atTop (𝓝 ‖spakulaRoeFieldEval_of_compactSpace hμ hD hφ hR OnePoint.infty b‖) :=
  (OnePoint.continuous_iff_from_nat _).mp
    ((isContinuousField_spakulaRoeAlgebras_onePoint_of_compactSpace hμ hD hφ hR).continuous_norm b)

end CompactParametricField

section CompactCanonicalField

variable [PerfectSpace X] {x₀ : X} {F : ℝ → ℝ}
variable {D : ℕ → ChabautyMetricCloseds X x₀}
variable (hD_mem : ∀ n, D n ∈ controlledDeloneSpace X x₀ F)

/-- Canonical Špakula compression map `β^{D_n} : C^*_k(X) →L[ℂ] C^*_u(D_n)` for a controlled
Delone sequence. -/
noncomputable def canonicalSeqBetaSpakulaCLM (n : ℕ) :
    SpakulaRoeAlgebra μ →L[ℂ] Metric.UniformRoeAlgebra (D n : Set X) :=
  have : Nonempty X := ⟨x₀⟩
  betaSpakulaCLM hμ (hD_mem n).1.isDeloneWith_canonical (canonicalDelonePou_spec hμ (hD_mem n).1)

theorem norm_canonicalSeqBetaSpakulaCLM_apply_le (n : ℕ) (S : SpakulaRoeAlgebra μ) :
    ‖canonicalSeqBetaSpakulaCLM hμ hD_mem n S‖ ≤ ‖S‖ :=
  have : Nonempty X := ⟨x₀⟩
  norm_betaSpakulaCLM_apply_le hμ (hD_mem n).1.isDeloneWith_canonical
    (canonicalDelonePou_spec hμ (hD_mem n).1) S

theorem canonicalSeqBetaSpakulaCLM_star (n : ℕ) (S : SpakulaRoeAlgebra μ) :
    canonicalSeqBetaSpakulaCLM hμ hD_mem n (star S) =
      star (canonicalSeqBetaSpakulaCLM hμ hD_mem n S) :=
  have : Nonempty X := ⟨x₀⟩
  betaSpakulaCLM_star hμ (hD_mem n).1.isDeloneWith_canonical
    (canonicalDelonePou_spec hμ (hD_mem n).1) S

theorem tendsto_canonicalSeqBetaSpakulaCLM_mul_of_compactSpace (hF : IsControlFun F)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) (A B : SpakulaRoeAlgebra μ) :
    Tendsto (fun n ↦ ‖canonicalSeqBetaSpakulaCLM hμ hD_mem n (A * B) -
      canonicalSeqBetaSpakulaCLM hμ hD_mem n A * canonicalSeqBetaSpakulaCLM hμ hD_mem n B‖)
      atTop (𝓝 0) :=
  have : Nonempty X := ⟨x₀⟩
  tendsto_betaSpakulaCLM_mul_of_compactSpace hμ
    (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
    (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1)
    (tendsto_deloneCovRad_zero_of_tendsto_univ x₀ hF hD_mem hlim) A B

theorem tendsto_norm_canonicalSeqBetaSpakulaCLM_of_compactSpace (hF : IsControlFun F)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) (S : SpakulaRoeAlgebra μ) :
    Tendsto (fun n ↦ ‖canonicalSeqBetaSpakulaCLM hμ hD_mem n S‖) atTop (𝓝 ‖S‖) :=
  have : Nonempty X := ⟨x₀⟩
  tendsto_norm_betaSpakulaCLM_of_compactSpace hμ
    (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
    (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1)
    (tendsto_deloneCovRad_zero_of_tendsto_univ x₀ hF hD_mem hlim) S

/-- Canonical compact-space total $*$-subalgebra `A = J + B` with fibers `A_n = C^*_u(D_n)` and
`A_∞ = C^*_k(X)`. -/
noncomputable def canonicalSpakulaRoeFieldSubalgebra_of_compactSpace (hF : IsControlFun F)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) :
    NonUnitalStarSubalgebra ℂ (lp (AsymptoticFiber
      (fun n ↦ Metric.UniformRoeAlgebra (D n : Set X)) (SpakulaRoeAlgebra μ)) ∞) :=
  CStarAlgebra.asymptoticFieldSubalgebra
    (A_nat := fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
    (A_infty := SpakulaRoeAlgebra μ)
    (canonicalSeqBetaSpakulaCLM hμ hD_mem)
    (norm_canonicalSeqBetaSpakulaCLM_apply_le hμ hD_mem)
    (canonicalSeqBetaSpakulaCLM_star hμ hD_mem)
    (tendsto_canonicalSeqBetaSpakulaCLM_mul_of_compactSpace hμ hD_mem hF hlim)

lemma canonicalSpakulaRoeFieldSubalgebra_of_compactSpace_def (hF : IsControlFun F)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) :
    canonicalSpakulaRoeFieldSubalgebra_of_compactSpace hμ hD_mem hF hlim =
      CStarAlgebra.asymptoticFieldSubalgebra
        (A_nat := fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
        (A_infty := SpakulaRoeAlgebra μ)
        (canonicalSeqBetaSpakulaCLM hμ hD_mem)
        (norm_canonicalSeqBetaSpakulaCLM_apply_le hμ hD_mem)
        (canonicalSeqBetaSpakulaCLM_star hμ hD_mem)
        (tendsto_canonicalSeqBetaSpakulaCLM_mul_of_compactSpace hμ hD_mem hF hlim) := rfl

/-- Norm-closedness instance equipping `canonicalSpakulaRoeFieldSubalgebra_of_compactSpace` with
`NonUnitalCStarAlgebra`. -/
instance instIsClosedCanonicalSpakulaRoeFieldSubalgebra_of_compactSpace (hF : IsControlFun F)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) :
    IsClosed (canonicalSpakulaRoeFieldSubalgebra_of_compactSpace hμ hD_mem hF hlim :
      Set (lp (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
        (SpakulaRoeAlgebra μ)) ∞)) :=
  CStarAlgebra.isClosed_asymptoticFieldSubalgebra _ _ _ _

/-- Canonical compact-space coordinate evaluation $*$-homomorphism `π_t : A →⋆ₙₐ[ℂ] A_t`. -/
noncomputable def canonicalSpakulaRoeFieldEval_of_compactSpace (hF : IsControlFun F)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) (t : OnePoint ℕ) :
    canonicalSpakulaRoeFieldSubalgebra_of_compactSpace hμ hD_mem hF hlim →⋆ₙₐ[ℂ]
      AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
        (SpakulaRoeAlgebra μ) t :=
  CStarAlgebra.asymptoticFieldEval
    (A_nat := fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
    (A_infty := SpakulaRoeAlgebra μ)
    (canonicalSeqBetaSpakulaCLM hμ hD_mem)
    (norm_canonicalSeqBetaSpakulaCLM_apply_le hμ hD_mem)
    (canonicalSeqBetaSpakulaCLM_star hμ hD_mem)
    (tendsto_canonicalSeqBetaSpakulaCLM_mul_of_compactSpace hμ hD_mem hF hlim) t

@[simp]
theorem canonicalSpakulaRoeFieldEval_of_compactSpace_apply (hF : IsControlFun F)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) (t : OnePoint ℕ)
    (x : canonicalSpakulaRoeFieldSubalgebra_of_compactSpace hμ hD_mem hF hlim) :
    canonicalSpakulaRoeFieldEval_of_compactSpace hμ hD_mem hF hlim t x =
      (x : lp (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
        (SpakulaRoeAlgebra μ)) ∞) t := rfl

/-- Verbatim compact-space continuous field of Roe algebras over `OnePoint ℕ` along a controlled
Delone sequence converging to `X`, with fiber `C^*_k(X)` over `∞`. -/
theorem isContinuousField_canonicalSpakulaRoeAlgebras_onePoint_of_compactSpace
    (hF : IsControlFun F) (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) :
    IsContinuousField (OnePoint ℕ)
      (canonicalSpakulaRoeFieldSubalgebra_of_compactSpace hμ hD_mem hF hlim)
      (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n : Set X)) (SpakulaRoeAlgebra μ))
      (canonicalSpakulaRoeFieldEval_of_compactSpace hμ hD_mem hF hlim) :=
  CStarAlgebra.isContinuousField_asymptotic
    (canonicalSeqBetaSpakulaCLM hμ hD_mem)
    (norm_canonicalSeqBetaSpakulaCLM_apply_le hμ hD_mem)
    (canonicalSeqBetaSpakulaCLM_star hμ hD_mem)
    (tendsto_canonicalSeqBetaSpakulaCLM_mul_of_compactSpace hμ hD_mem hF hlim)
    (tendsto_norm_canonicalSeqBetaSpakulaCLM_of_compactSpace hμ hD_mem hF hlim)

/-- Verbatim compact-space continuous field of Roe algebras over the Chabauty subspace
`T = {D_n : n ∈ ℕ} ∪ {X} ⊆ \overline{\mathcal D}_F` along an injective controlled Delone sequence
converging to `X`, with fiber `C^*_k(X)` over `X`. -/
theorem isContinuousField_canonicalSpakulaRoeAlgebras_chabautySubspace_of_compactSpace
    (hF : IsControlFun F) (hD_inj : Function.Injective D)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) :
    let e := (onePointNatHomeomorphChabautySeq hD_inj
      (fun n ↦ ne_univ_of_mem_controlledDeloneSpace x₀ (hD_mem n)) hlim).symm
    IsContinuousField ↥(chabautySeqCarrier D)
      (canonicalSpakulaRoeFieldSubalgebra_of_compactSpace hμ hD_mem hF hlim)
      (fun s ↦ AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (D n : Set X))
        (SpakulaRoeAlgebra μ) (e s))
      (fun s ↦ canonicalSpakulaRoeFieldEval_of_compactSpace hμ hD_mem hF hlim (e s)) :=
  (isContinuousField_canonicalSpakulaRoeAlgebras_onePoint_of_compactSpace
    hμ hD_mem hF hlim).comapHomeomorph
    (onePointNatHomeomorphChabautySeq hD_inj
      (fun n ↦ ne_univ_of_mem_controlledDeloneSpace x₀ (hD_mem n)) hlim).symm

end CompactCanonicalField

end CompactSpakulaField

/-! ### Joint Intended-Domain Non-Vacuity Witnesses on `ℝ` and `[0, 1]` -/

section ConcreteWitnesses

/-- Pairwise distinctness of the scaled-integer Delone sequence `D_n = (n + 2)⁻¹ ℤ` in
`ChabautyMetricCloseds ℝ 0`. -/
theorem scaledIntChabauty_injective : Function.Injective (scaledIntChabauty (0 : ℝ)) := by
  intro m n hmn
  have hset : scaledIntDelone m = scaledIntDelone n :=
    congrArg (fun E : ChabautyMetricCloseds ℝ 0 ↦ (E : Set ℝ)) hmn
  have hrad : deloneCovRad (scaledIntDelone m) = deloneCovRad (scaledIntDelone n) := by
    rw [hset]
  rw [deloneCovRad_scaledIntDelone, deloneCovRad_scaledIntDelone] at hrad
  have hinv : (2 * ((m : ℝ) + 2))⁻¹ = (2 * ((n : ℝ) + 2))⁻¹ := by
    simpa [one_div] using hrad
  have heq : (2 : ℝ) * ((m : ℝ) + 2) = 2 * ((n : ℝ) + 2) := inv_injective hinv
  exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))

private lemma exists_nonzero_compactOperator_on_L2 {X : Type*} [MetricSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, IsCompactOperator T ∧ T ≠ 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hpos : 0 < μ (Metric.ball x₀ 1) := hμ.measure_ball_pos x₀ one_pos
  have hne_top : μ (Metric.ball x₀ 1) ≠ ∞ := hμ.measure_ball_ne_top x₀ 1
  let f : Lp ℂ 2 μ := indicatorConstLp 2 Metric.isOpen_ball.measurableSet hne_top (1 : ℂ)
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hnorm : ‖f‖ = 0 := by rw [hf0, norm_zero]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)] at hnorm
    have hzero : (μ (Metric.ball x₀ 1)).toReal = 0 := by
      simpa [ENNReal.toReal_ofNat, Measure.real] using hnorm
    exact ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', hne_top⟩ hzero
  let T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    (ContinuousLinearMap.toSpanSingleton ℂ f).comp (innerSL ℂ f)
  have hT_comp : IsCompactOperator T :=
    (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ f)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ f)
  have hT_ne : T ≠ 0 := by
    intro h0
    have hTf : T f = 0 := by rw [h0]; rfl
    have hval : T f = ⟪f, f⟫_ℂ • f := rfl
    rw [hval, smul_eq_zero] at hTf
    rcases hTf with hinner | hf0
    · exact hf_ne (inner_self_eq_zero.mp hinner)
    · exact hf_ne hf0
  exact ⟨T, hT_comp, hT_ne⟩

private lemma nontrivial_spakulaRoeAlgebra_of_boundedGeometry {X : Type*} [MetricSpace X]
    [ProperSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ) :
    Nontrivial (SpakulaRoeAlgebra μ) := by
  obtain ⟨T, hT_comp, hT_ne⟩ := exists_nonzero_compactOperator_on_L2 hμ
  exact ⟨⟨⟨T, isCompactOperator_mem_spakulaRoeSubalgebra hT_comp⟩, 0,
    fun h ↦ hT_ne (congrArg Subtype.val h)⟩⟩

private lemma nontrivial_canonicalDiscretizationRoeAlgebra {X : Type*} [MetricSpace X]
    [ProperSpace X] [PerfectSpace X] [MeasurableSpace X] [BorelSpace X]
    (x₀ : X) {F : ℝ → ℝ} (hF : IsControlFun F) {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {D : ℕ → ChabautyMetricCloseds X x₀}
    (hD_mem : ∀ n, D n ∈ controlledDeloneSpace X x₀ F)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) :
    Nontrivial (CanonicalDiscretizationRoeAlgebra hμ hD_mem) := by
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨T, hT_comp, hT_ne⟩ := exists_nonzero_compactOperator_on_L2 hμ
  have hT_mem : T ∈ canonicalDiscretizationRoeSubalgebra hμ hD_mem :=
    isCompactOperator_mem_discretizationRoeSubalgebra hμ
      (fun n ↦ (hD_mem n).1.isDeloneWith_canonical)
      (fun n ↦ canonicalDelonePou_spec hμ (hD_mem n).1)
      (tendsto_deloneCovRad_zero_of_tendsto_univ x₀ hF hD_mem hlim) hT_comp
  exact ⟨⟨⟨T, hT_mem⟩, 0, fun h ↦ hT_ne (congrArg Subtype.val h)⟩⟩

/-- Non-compact intended-domain witness on `(ℝ, volume)`: with `D_n = (n + 2)⁻¹ ℤ` controlled by
`halfControlFun`, the Roe algebras `C^*_u(D_n)` and `C^*_𝒟(ℝ)` form a nontrivial Fell continuous
field of $C^*$-algebras over both `OnePoint ℕ` and the Chabauty subspace `T = {D_n} ∪ {ℝ}`. -/
theorem isContinuousField_roeAlgebras_real_witness :
    let hμ := hasBoundedGeometryMeasure_real_volume
    let hD_mem := fun n ↦ mem_controlledDeloneSpace_scaledIntDelone (0 : ℝ) n
    let hlim := tendsto_scaledIntDelone_univ (0 : ℝ)
    let e := (onePointNatHomeomorphChabautySeq scaledIntChabauty_injective
      (fun n ↦ ne_univ_of_mem_controlledDeloneSpace (0 : ℝ) (hD_mem n)) hlim).symm
    Nontrivial (CanonicalRoeFieldAlgebra hμ hD_mem) ∧
      IsContinuousField (OnePoint ℕ) (CanonicalRoeFieldAlgebra hμ hD_mem)
        (AsymptoticFiber
          (fun n ↦ Metric.UniformRoeAlgebra (scaledIntChabauty (0 : ℝ) n : Set ℝ))
          (CanonicalDiscretizationRoeAlgebra hμ hD_mem))
        (canonicalRoeFieldEval hμ hD_mem) ∧
      IsContinuousField ↥(chabautySeqCarrier (scaledIntChabauty (0 : ℝ)))
        (CanonicalRoeFieldAlgebra hμ hD_mem)
        (fun s ↦ AsymptoticFiber
          (fun n ↦ Metric.UniformRoeAlgebra (scaledIntChabauty (0 : ℝ) n : Set ℝ))
          (CanonicalDiscretizationRoeAlgebra hμ hD_mem) (e s))
        (fun s ↦ canonicalRoeFieldEval hμ hD_mem (e s)) := by
  have hnt_inf : Nontrivial (CanonicalDiscretizationRoeAlgebra hasBoundedGeometryMeasure_real_volume
      (fun n ↦ mem_controlledDeloneSpace_scaledIntDelone (0 : ℝ) n)) :=
    nontrivial_canonicalDiscretizationRoeAlgebra (0 : ℝ) isControlFun_halfControlFun
      hasBoundedGeometryMeasure_real_volume
      (fun n ↦ mem_controlledDeloneSpace_scaledIntDelone (0 : ℝ) n)
      (tendsto_scaledIntDelone_univ (0 : ℝ))
  have hcf := isContinuousField_canonicalRoeAlgebras_onePoint hasBoundedGeometryMeasure_real_volume
    (fun n ↦ mem_controlledDeloneSpace_scaledIntDelone (0 : ℝ) n)
  obtain ⟨a, b, hab⟩ := hnt_inf
  obtain ⟨x, hx⟩ := hcf.surjective OnePoint.infty a
  obtain ⟨y, hy⟩ := hcf.surjective OnePoint.infty b
  have hnt_A : Nontrivial (CanonicalRoeFieldAlgebra hasBoundedGeometryMeasure_real_volume
      (fun n ↦ mem_controlledDeloneSpace_scaledIntDelone (0 : ℝ) n)) :=
    ⟨⟨x, y, fun h ↦ hab (hx ▸ hy ▸ congrArg _ h)⟩⟩
  exact ⟨hnt_A, hcf,
    isContinuousField_canonicalRoeAlgebras_chabautySubspace hasBoundedGeometryMeasure_real_volume
      (fun n ↦ mem_controlledDeloneSpace_scaledIntDelone (0 : ℝ) n)
      scaledIntChabauty_injective (tendsto_scaledIntDelone_univ (0 : ℝ))⟩

/-- The compact unit interval `[0, 1] ⊂ ℝ` as a metric measure space carrier. -/
abbrev UnitIcc : Type := Set.Icc (0 : ℝ) 1

/-- Lebesgue measure restricted to `UnitIcc = [0, 1]` via `Measure.comap Subtype.val volume`. -/
noncomputable def unitIccMeasure : Measure UnitIcc := Measure.comap Subtype.val volume

lemma unitIccMeasure_def : unitIccMeasure = Measure.comap Subtype.val volume := rfl

/-- The compact unit interval `UnitIcc = [0, 1]` has no isolated points. -/
local instance instPerfectSpaceUnitIcc : PerfectSpace UnitIcc := by
  refine ⟨fun x _ ↦ ?_⟩
  rw [accPt_iff_nhds]
  intro s hs
  rw [Metric.mem_nhds_iff] at hs
  obtain ⟨ε, hε, hball⟩ := hs
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  by_cases hx : x.1 ≤ 1 / 2
  · let y : UnitIcc := ⟨x.1 + δ, ⟨by linarith [x.2.1], by linarith [min_le_right (ε / 2) (1 / 2)]⟩⟩
    have hy_ne : y ≠ x := fun h ↦ by
      have := congrArg Subtype.val h; dsimp only [y] at this; linarith
    refine ⟨y, ⟨hball ?_, Set.mem_univ y⟩, hy_ne⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    dsimp only [y]; rw [add_sub_cancel_left, abs_of_pos hδ_pos]; exact hδ_lt
  · push Not at hx
    let y : UnitIcc := ⟨x.1 - δ, ⟨by linarith [min_le_right (ε / 2) (1 / 2)], by linarith [x.2.2]⟩⟩
    have hy_ne : y ≠ x := fun h ↦ by
      have := congrArg Subtype.val h; dsimp only [y] at this; linarith
    refine ⟨y, ⟨hball ?_, Set.mem_univ y⟩, hy_ne⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    dsimp only [y]
    rw [show x.1 - δ - x.1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]; exact hδ_lt

/-- Uniform grid Delone set `{k / (n + 2) | 0 ≤ k ≤ n + 2}` inside `UnitIcc = [0, 1]`. -/
def unitIccDelone (n : ℕ) : Set UnitIcc :=
  {x : UnitIcc | ∃ k : ℕ, k ≤ n + 2 ∧ x.1 = (k : ℝ) / ((n : ℝ) + 2)}

lemma unitIccDelone_def (n : ℕ) :
    unitIccDelone n = {x : UnitIcc | ∃ k : ℕ, k ≤ n + 2 ∧ x.1 = (k : ℝ) / ((n : ℝ) + 2)} := rfl

/-- `unitIccDelone n` is `(1 / (n + 2), 1 / (2 * (n + 2)))`-Delone in `[0, 1]`. -/
theorem isDeloneWith_unitIccDelone (n : ℕ) :
    IsDeloneWith (1 / ((n : ℝ) + 2)) (1 / (2 * ((n : ℝ) + 2))) (unitIccDelone n) := by
  have hm : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rintro x ⟨k₁, _, hx₁⟩ y ⟨k₂, _, hx₂⟩ hne
    have hk : k₁ ≠ k₂ := fun h ↦ hne <| Subtype.ext <| by rw [hx₁, hx₂, h]
    rw [Subtype.dist_eq, Real.dist_eq, hx₁, hx₂, ← sub_div, abs_div, abs_of_pos hm]
    have habs : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      have : (1 : ℤ) ≤ |(k₁ : ℤ) - (k₂ : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hk))
      exact_mod_cast this
    exact div_le_div_of_nonneg_right habs hm.le
  · intro x
    let m : ℝ := (n : ℝ) + 2
    let k : ℕ := Nat.floor (x.1 * m + 1 / 2)
    have hk_le : k ≤ n + 2 := by
      have h1 : x.1 * m + 1 / 2 < ((n + 2).succ : ℝ) := by
        have hx1 : x.1 * m ≤ m := by nlinarith [x.2.2]
        have hm_nat : ((n + 2).succ : ℝ) = m + 1 := by push_cast [m]; ring
        linarith
      exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by nlinarith [x.2.1])).mpr h1)
    let y : UnitIcc := ⟨(k : ℝ) / m,
      ⟨div_nonneg (Nat.cast_nonneg k) hm.le,
        (div_le_one hm).mpr (by exact_mod_cast hk_le)⟩⟩
    refine ⟨y, ⟨k, hk_le, rfl⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    have hfl_le : (k : ℝ) ≤ x.1 * m + 1 / 2 := Nat.floor_le (by nlinarith [x.2.1])
    have hfl_lt : x.1 * m + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have habs : |x.1 * m - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hEq : x.1 - y.1 = (x.1 * m - (k : ℝ)) / m := by
      dsimp only [y]; rw [sub_div, mul_div_cancel_right₀ _ hm.ne']
    rw [hEq, abs_div, abs_of_pos hm]
    calc |x.1 * m - (k : ℝ)| / m
      _ ≤ (1 / 2) / m := div_le_div_of_nonneg_right habs hm.le
      _ = 1 / (2 * m) := by rw [div_div]

/-- Exact covering radius `R(unitIccDelone n) = 1 / (2 * (n + 2))`. -/
theorem deloneCovRad_unitIccDelone (n : ℕ) :
    deloneCovRad (unitIccDelone n) = 1 / (2 * ((n : ℝ) + 2)) := by
  have hm : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 2)) := by positivity
  have hD := isDeloneWith_unitIccDelone n
  refine le_antisymm (deloneCovRad_le hpos.le hD.2.2.2) ?_
  let mid : UnitIcc := ⟨1 / (2 * ((n : ℝ) + 2)), ⟨hpos.le, by
    rw [div_le_one (by positivity)]; linarith⟩⟩
  obtain ⟨y, ⟨k, _, hy⟩, hdist⟩ := hD.isDeloneSet.isRDense_deloneCovRad mid
  rw [Subtype.dist_eq, Real.dist_eq, hy] at hdist
  have hge : 1 / (2 * ((n : ℝ) + 2)) ≤ |mid.1 - (k : ℝ) / ((n : ℝ) + 2)| := by
    dsimp only [mid]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Nat.cast_zero, zero_div, sub_zero, abs_of_pos hpos]; exact le_rfl
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have h1 : 1 / ((n : ℝ) + 2) ≤ (k : ℝ) / ((n : ℝ) + 2) :=
        div_le_div_of_nonneg_right hk1 hm.le
      have h2 : 1 / (2 * ((n : ℝ) + 2)) ≤ (k : ℝ) / ((n : ℝ) + 2) - 1 / (2 * ((n : ℝ) + 2)) := by
        have hsum : 1 / (2 * ((n : ℝ) + 2)) + 1 / (2 * ((n : ℝ) + 2)) = 1 / ((n : ℝ) + 2) := by
          field_simp [hm.ne']; ring
        linarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact h2
  exact hge.trans hdist

/-- The basepoint `0 ∈ [0, 1]`. -/
def unitIccZero : UnitIcc := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

/-- The grid sequence `unitIccDelone n` viewed inside `ChabautyMetricCloseds UnitIcc unitIccZero`.
-/
noncomputable def unitIccChabauty (n : ℕ) : ChabautyMetricCloseds UnitIcc unitIccZero :=
  ⟨unitIccDelone n, (isDeloneWith_unitIccDelone n).isDeloneSet.isClosed⟩

/-- Every `unitIccChabauty n` lies in `controlledDeloneSpace UnitIcc unitIccZero halfControlFun`. -/
theorem mem_controlledDeloneSpace_unitIccChabauty (n : ℕ) :
    unitIccChabauty n ∈ controlledDeloneSpace UnitIcc unitIccZero halfControlFun := by
  have hm : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hD := isDeloneWith_unitIccDelone n
  rw [mem_controlledDeloneSpace_iff]
  refine ⟨hD.isDeloneSet, ?_, ?_⟩
  · change deloneCovRad (unitIccDelone n) ≤ 1
    rw [deloneCovRad_unitIccDelone, div_le_one (by positivity)]; linarith
  · intro R hR_mem hR_le
    change R ≤ deloneCovRad (unitIccDelone n) at hR_le
    rw [deloneCovRad_unitIccDelone] at hR_le
    have hsep : ENNReal.ofReal (1 / ((n : ℝ) + 2)) ≤ deloneSep (unitIccDelone n) :=
      ofReal_le_deloneSep_iff.mpr hD.2.2.1
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hsep
    rw [halfControlFun_apply]
    have hlt : 1 / (2 * ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le hm (by linarith)
    linarith [hR_mem.1]

/-- The grid sequence `unitIccChabauty` converges to `ChabautyMetricCloseds.univ` in the Chabauty
metric on `[0, 1]`. -/
theorem tendsto_unitIccChabauty_univ :
    Tendsto unitIccChabauty atTop (𝓝 ChabautyMetricCloseds.univ) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * δ))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hcov_lt : 1 / (2 * ((n : ℝ) + 2)) < δ := by
    have h1 : 1 / (2 * δ) < (n : ℝ) + 2 :=
      hN.trans (lt_of_le_of_lt (Nat.cast_le.mpr hn) (by linarith))
    have h2 : 1 < ((n : ℝ) + 2) * (2 * δ) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp h1
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 2))]
    linarith
  have hdist_le : dist (unitIccChabauty n) ChabautyMetricCloseds.univ ≤ δ :=
    dist_le_of_inter_ball_subset_thickening hδ_pos
      (fun x _ ↦ Metric.mem_thickening_iff.mpr ⟨x, Set.mem_univ x, by simpa using hδ_pos⟩)
      (fun x _ ↦ by
        obtain ⟨y, hy, hxy⟩ := (isDeloneWith_unitIccDelone n).2.2.2 x
        exact Metric.mem_thickening_iff.mpr ⟨y, hy, hxy.trans_lt hcov_lt⟩)
  exact hdist_le.trans_lt hδ_lt_ε

/-- Pairwise distinctness of the grid Delone sequence `unitIccChabauty` on `[0, 1]`. -/
theorem unitIccChabauty_injective : Function.Injective unitIccChabauty := by
  intro m n hmn
  have hset : unitIccDelone m = unitIccDelone n :=
    congrArg (fun E : ChabautyMetricCloseds UnitIcc unitIccZero ↦ (E : Set UnitIcc)) hmn
  have hrad : deloneCovRad (unitIccDelone m) = deloneCovRad (unitIccDelone n) := by rw [hset]
  rw [deloneCovRad_unitIccDelone, deloneCovRad_unitIccDelone] at hrad
  have hinv : (2 * ((m : ℝ) + 2))⁻¹ = (2 * ((n : ℝ) + 2))⁻¹ := by
    simpa [one_div] using hrad
  have heq : (2 : ℝ) * ((m : ℝ) + 2) = 2 * ((n : ℝ) + 2) := inv_injective hinv
  exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))

/-- Bounded-geometry witness for `unitIccMeasure` on `UnitIcc = [0, 1]`. -/
theorem hasBoundedGeometryMeasure_unitIccMeasure : HasBoundedGeometryMeasure unitIccMeasure :=
  hasBoundedGeometryMeasure_comap_volume_Icc

/-- Compact intended-domain witness on `([0, 1], Measure.comap Subtype.val volume)`: the uniform
grid Delone sequence `unitIccChabauty` produces a concrete nontrivial verbatim Fell continuous field
of Roe algebras with fibers `A_n = C^*_u(D_n)` and `A_∞ = C^*_k([0, 1])` over both `OnePoint ℕ` and
the Chabauty subspace `T = {D_n} ∪ {[0, 1]}`. -/
theorem isContinuousField_spakulaRoeAlgebras_unitIcc_witness :
    let hμ := hasBoundedGeometryMeasure_unitIccMeasure
    let hD_mem := mem_controlledDeloneSpace_unitIccChabauty
    let hF := isControlFun_halfControlFun
    let hlim := tendsto_unitIccChabauty_univ
    let e := (onePointNatHomeomorphChabautySeq unitIccChabauty_injective
      (fun n ↦ ne_univ_of_mem_controlledDeloneSpace unitIccZero (hD_mem n)) hlim).symm
    Nontrivial (canonicalSpakulaRoeFieldSubalgebra_of_compactSpace hμ hD_mem hF hlim) ∧
      IsContinuousField (OnePoint ℕ)
        (canonicalSpakulaRoeFieldSubalgebra_of_compactSpace hμ hD_mem hF hlim)
        (AsymptoticFiber (fun n ↦ Metric.UniformRoeAlgebra (unitIccChabauty n : Set UnitIcc))
          (SpakulaRoeAlgebra unitIccMeasure))
        (canonicalSpakulaRoeFieldEval_of_compactSpace hμ hD_mem hF hlim) ∧
      IsContinuousField ↥(chabautySeqCarrier unitIccChabauty)
        (canonicalSpakulaRoeFieldSubalgebra_of_compactSpace hμ hD_mem hF hlim)
        (fun s ↦ AsymptoticFiber
          (fun n ↦ Metric.UniformRoeAlgebra (unitIccChabauty n : Set UnitIcc))
          (SpakulaRoeAlgebra unitIccMeasure) (e s))
        (fun s ↦ canonicalSpakulaRoeFieldEval_of_compactSpace hμ hD_mem hF hlim (e s)) := by
  have hnt_inf : Nontrivial (SpakulaRoeAlgebra unitIccMeasure) :=
    nontrivial_spakulaRoeAlgebra_of_boundedGeometry hasBoundedGeometryMeasure_unitIccMeasure
  have hcf := isContinuousField_canonicalSpakulaRoeAlgebras_onePoint_of_compactSpace
    hasBoundedGeometryMeasure_unitIccMeasure mem_controlledDeloneSpace_unitIccChabauty
    isControlFun_halfControlFun tendsto_unitIccChabauty_univ
  obtain ⟨a, b, hab⟩ := hnt_inf
  obtain ⟨x, hx⟩ := hcf.surjective OnePoint.infty a
  obtain ⟨y, hy⟩ := hcf.surjective OnePoint.infty b
  have hnt_A : Nontrivial (canonicalSpakulaRoeFieldSubalgebra_of_compactSpace
      hasBoundedGeometryMeasure_unitIccMeasure mem_controlledDeloneSpace_unitIccChabauty
      isControlFun_halfControlFun tendsto_unitIccChabauty_univ) :=
    ⟨⟨x, y, fun h ↦ hab (hx ▸ hy ▸ congrArg _ h)⟩⟩
  exact ⟨hnt_A, hcf,
    isContinuousField_canonicalSpakulaRoeAlgebras_chabautySubspace_of_compactSpace
      hasBoundedGeometryMeasure_unitIccMeasure mem_controlledDeloneSpace_unitIccChabauty
      isControlFun_halfControlFun unitIccChabauty_injective tendsto_unitIccChabauty_univ⟩

end ConcreteWitnesses

end Papers.arxiv_2312_09363
