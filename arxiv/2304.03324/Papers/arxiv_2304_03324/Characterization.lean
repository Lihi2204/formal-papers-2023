module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional
   Donoho-Stark-Elad-Bruckstein-Ricaud-Torrésani Uncertainty Principle", arXiv:2304.03324 (v2),
   https://arxiv.org/abs/2304.03324v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BasisCoherence
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import Papers.arxiv_2304_03324.Defs
public import TauCeti.Analysis.InnerProductSpace.Frame

/-!
# Operator Characterization of `p`-Schauder Frames and Parseval Frame Bridges

Formalizes Theorem `\label{THAFSCHAR}` of `arXiv:2304.03324v2` (the Holub-type characterization
of finite `p`-Schauder frames via left-invertible isometries into `PiLp`, both for continuous and
pure linear operators) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with the canonical bridges embedding finite Parseval frames (`FiniteFrame.IsParseval`)
and orthonormal bases (`OrthonormalBasis`) as `2`-Schauder frames and identifying
`frameSupportCard` with `TauCeti.analysisMap`.

## Main declarations

* `Papers.arxiv_2304_03324.isPSchauderFrame_iff_exists_isometry_leftInverse`: Holub-type
  characterization of `p`-Schauder frames via continuous linear operators (`DONOHO-STARK.tex`,
  Theorem `\label{THAFSCHAR}`).
* `Papers.arxiv_2304_03324.isPSchauderFrame_fin_iff_exists_isometry_leftInverse`: specialization
  to `Fin n` for continuous linear operators.
* `Papers.arxiv_2304_03324.isPSchauderFrame_iff_exists_linear_isometry_leftInverse`: Holub-type
  characterization of `p`-Schauder frames via pure linear operators (`DONOHO-STARK.tex`,
  Theorem `\label{THAFSCHAR}`).
* `Papers.arxiv_2304_03324.isPSchauderFrame_fin_iff_exists_linear_isometry_leftInverse`:
  specialization to `Fin n` matching Theorem `\label{THAFSCHAR}` verbatim.
* `Papers.arxiv_2304_03324.parsevalDualFrame`: Riesz dual functionals `h ↦ ⟪τ j, h⟫_𝕜`.
* `Papers.arxiv_2304_03324.isPSchauderFrame_of_isParseval`: every finite Parseval frame induces a
  `2`-Schauder frame.
* `Papers.arxiv_2304_03324.isPSchauderFrame_of_orthonormalBasis`: every finite orthonormal basis
  induces a `2`-Schauder frame.
* `Papers.arxiv_2304_03324.frameSupportCard`: `ℓ⁰` support cardinality `‖θ_τ h‖₀` for Hilbert
  frames, together with `frameSupportCard_eq_ncard_analysisMap`.
* `Papers.arxiv_2304_03324.frameMutualCoherence`: mutual coherence `max_{j, k} ‖⟪τ j, ω k⟫_𝕜‖`
  for finite Hilbert frames.

## Source correspondence

* `DONOHO-STARK.tex`, Section 2, Theorem `\label{THAFSCHAR}` (lines 175–181) and Corollary
  (lines 224–236).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_03324

section OperatorCharacterization

variable {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [Fintype ι] [DecidableEq ι]

/-- Forward direction of Theorem `\label{THAFSCHAR}`: every `p`-Schauder frame `(f, τ)`
factors as `f j = ζ_j ∘ U` and `τ j = V δ_j` for continuous linear operators
`U : X →L[𝕜] PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)` and
`V : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) →L[𝕜] X` with `V.comp U = id` and `Isometry U`. -/
theorem IsPSchauderFrame.exists_isometry_leftInverse {p : ℝ}
    {f : ι → StrongDual 𝕜 X} {τ : ι → X} (hf : IsPSchauderFrame 𝕜 p f τ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hf.one_lt.le⟩
    ∃ (U : X →L[𝕜] PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜))
      (V : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) →L[𝕜] X),
      V.comp U = ContinuousLinearMap.id 𝕜 X ∧
      Isometry U ∧
      (∀ j : ι, f j = (coordFunctionalLp (ι := ι) 𝕜 p j).comp U) ∧
      (∀ j : ι, τ j = V (stdBasisLp (ι := ι) 𝕜 p j)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hf.one_lt.le⟩
  let U : X →L[𝕜] PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) := analysisOp 𝕜 p f
  let V : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) →L[𝕜] X :=
    ∑ j : ι, (coordFunctionalLp (ι := ι) 𝕜 p j).smulRight (τ j)
  refine ⟨U, V, ?_, hf.isometry_analysisOp, fun j ↦ ?_, fun j ↦ ?_⟩
  · ext x
    simp [V, U, hf.sum_smul_eq x]
  · ext x
    simp [U]
  · simp [V]

/-- Reverse direction of Theorem `\label{THAFSCHAR}`: any pair `(f, τ)` arising as `f j = ζ_j ∘ U`
and `τ j = V δ_j` from an isometry `U : X →L[𝕜] PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)` (`1 < p`)
and a continuous linear left inverse `V` (`V.comp U = id`) is a `p`-Schauder frame. -/
theorem isPSchauderFrame_of_isometry_leftInverse {p : ℝ}
    (hp : 1 < p) {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (U : X →L[𝕜] PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜))
    (V : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) →L[𝕜] X)
    (hVU : V.comp U = ContinuousLinearMap.id 𝕜 X)
    (hU : ∀ x : X, ‖U x‖ = ‖x‖)
    (hfU : ∀ j : ι, f j = (coordFunctionalLp (ι := ι) 𝕜 p j).comp U)
    (hτV : ∀ j : ι, τ j = V (stdBasisLp (ι := ι) 𝕜 p j)) :
    IsPSchauderFrame 𝕜 p f τ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  refine ⟨hp, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hUx : analysisOp 𝕜 p (coordFunctionalLp (ι := ι) 𝕜 p) (U x) = U x := by
      ext j
      simp
    calc
      ‖x‖ ^ p = ‖U x‖ ^ p := by rw [hU x]
      _ = ‖analysisOp 𝕜 p (coordFunctionalLp (ι := ι) 𝕜 p) (U x)‖ ^ p := by rw [hUx]
      _ = ∑ j : ι, ‖coordFunctionalLp (ι := ι) 𝕜 p j (U x)‖ ^ p :=
        norm_analysisOp_rpow_eq_sum hp.le (coordFunctionalLp (ι := ι) 𝕜 p) (U x)
      _ = ∑ j : ι, ‖f j x‖ ^ p := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hfU j]
        rfl
  · calc
      x = (ContinuousLinearMap.id 𝕜 X) x := rfl
      _ = V (U x) := by rw [← hVU]; rfl
      _ = V (∑ j : ι, coordFunctionalLp (ι := ι) 𝕜 p j (U x) • stdBasisLp (ι := ι) 𝕜 p j) := by
        rw [← eq_sum_coordFunctionalLp_smul_stdBasisLp p (U x)]
      _ = ∑ j : ι, coordFunctionalLp (ι := ι) 𝕜 p j (U x) • V (stdBasisLp (ι := ι) 𝕜 p j) := by
        simp [map_sum, map_smul]
      _ = ∑ j : ι, f j x • τ j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hfU j, hτV j]
        rfl

variable (𝕜) in
/-- Holub-type characterization of `p`-Schauder frames (`DONOHO-STARK.tex`, Theorem
`\label{THAFSCHAR}`): `(f, τ)` is a `p`-Schauder frame (`1 < p`) for `X` over `𝕜` if and only if
`f j = ζ_j ∘ U` and `τ j = V δ_j` for continuous linear operators
`U : X →L[𝕜] PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)` and
`V : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) →L[𝕜] X` with `V ∘ U = id` and `Isometry U`. -/
theorem isPSchauderFrame_iff_exists_isometry_leftInverse {p : ℝ} (hp : 1 < p)
    (f : ι → StrongDual 𝕜 X) (τ : ι → X) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    IsPSchauderFrame 𝕜 p f τ ↔
      ∃ (U : X →L[𝕜] PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜))
        (V : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) →L[𝕜] X),
        V.comp U = ContinuousLinearMap.id 𝕜 X ∧
        Isometry U ∧
        (∀ j : ι, f j = (coordFunctionalLp (ι := ι) 𝕜 p j).comp U) ∧
        (∀ j : ι, τ j = V (stdBasisLp (ι := ι) 𝕜 p j)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  exact ⟨fun hf ↦ hf.exists_isometry_leftInverse,
    fun ⟨U, V, hVU, hU, hfU, hτV⟩ ↦
      isPSchauderFrame_of_isometry_leftInverse hp U V hVU
        (fun x ↦ by simpa using hU.norm_map_of_map_zero (map_zero U) x) hfU hτV⟩

variable (𝕜) in
/-- Specialization of `isPSchauderFrame_iff_exists_isometry_leftInverse` to `Fin n` for continuous
linear operators. -/
theorem isPSchauderFrame_fin_iff_exists_isometry_leftInverse {n : ℕ} {p : ℝ} (hp : 1 < p)
    (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    IsPSchauderFrame 𝕜 p f τ ↔
      ∃ (U : X →L[𝕜] PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜))
        (V : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜) →L[𝕜] X),
        V.comp U = ContinuousLinearMap.id 𝕜 X ∧
        Isometry U ∧
        (∀ j : Fin n, f j = (coordFunctionalLp (ι := Fin n) 𝕜 p j).comp U) ∧
        (∀ j : Fin n, τ j = V (stdBasisLp (ι := Fin n) 𝕜 p j)) :=
  isPSchauderFrame_iff_exists_isometry_leftInverse 𝕜 hp f τ

variable (𝕜) in
/-- Linear-operator Holub-type characterization of `p`-Schauder frames (`DONOHO-STARK.tex`,
Theorem `\label{THAFSCHAR}`): `(f, τ)` is a `p`-Schauder frame (`1 < p`) for `X` over `𝕜` if
and only if `f j = ζ_j ∘ U` and `τ j = V δ_j` for linear operators
`U : X →ₗ[𝕜] PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)` and
`V : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) →ₗ[𝕜] X` with `V ∘ U = id` and `Isometry U`. -/
theorem isPSchauderFrame_iff_exists_linear_isometry_leftInverse {p : ℝ} (hp : 1 < p)
    (f : ι → StrongDual 𝕜 X) (τ : ι → X) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    IsPSchauderFrame 𝕜 p f τ ↔
      ∃ (U : X →ₗ[𝕜] PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜))
        (V : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) →ₗ[𝕜] X),
        V.comp U = LinearMap.id ∧
        Isometry U ∧
        (∀ j : ι, (f j : X →ₗ[𝕜] 𝕜) =
          (PiLp.projₗ (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) j).comp U) ∧
        (∀ j : ι, τ j = V (stdBasisLp (ι := ι) 𝕜 p j)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  refine ⟨fun hf ↦ ?_, fun ⟨U, V, hVU, hU, hfU, hτV⟩ ↦ ?_⟩
  · obtain ⟨U, V, hVU, hU, hfU, hτV⟩ := hf.exists_isometry_leftInverse
    refine ⟨U.toLinearMap, V.toLinearMap, ?_, hU, fun j ↦ ?_, hτV⟩
    · ext x
      exact DFunLike.congr_fun hVU x
    · ext x
      exact DFunLike.congr_fun (hfU j) x
  · have hUx (x : X) : ‖U x‖ = ‖x‖ := by
      simpa using hU.norm_map_of_map_zero (map_zero U) x
    have hEval (x : X) : analysisOp 𝕜 p (coordFunctionalLp (ι := ι) 𝕜 p) (U x) = U x := by
      ext j
      simp
    refine ⟨hp, fun x ↦ ?_, fun x ↦ ?_⟩
    · calc
        ‖x‖ ^ p = ‖U x‖ ^ p := by rw [hUx x]
        _ = ‖analysisOp 𝕜 p (coordFunctionalLp (ι := ι) 𝕜 p) (U x)‖ ^ p := by rw [hEval x]
        _ = ∑ j : ι, ‖coordFunctionalLp (ι := ι) 𝕜 p j (U x)‖ ^ p :=
          norm_analysisOp_rpow_eq_sum hp.le (coordFunctionalLp (ι := ι) 𝕜 p) (U x)
        _ = ∑ j : ι, ‖f j x‖ ^ p := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hfj := LinearMap.congr_fun (hfU j) x
          dsimp at hfj
          rw [hfj]
          rfl
    · calc
        x = (LinearMap.id : X →ₗ[𝕜] X) x := rfl
        _ = V (U x) := by rw [← hVU]; rfl
        _ = V (∑ j : ι, coordFunctionalLp (ι := ι) 𝕜 p j (U x) • stdBasisLp (ι := ι) 𝕜 p j) := by
          rw [← eq_sum_coordFunctionalLp_smul_stdBasisLp p (U x)]
        _ = ∑ j : ι, coordFunctionalLp (ι := ι) 𝕜 p j (U x) • V (stdBasisLp (ι := ι) 𝕜 p j) := by
          simp [map_sum, map_smul]
        _ = ∑ j : ι, f j x • τ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hfj := LinearMap.congr_fun (hfU j) x
          dsimp at hfj
          rw [hfj, hτV j]
          rfl

variable (𝕜) in
/-- Specialization of `isPSchauderFrame_iff_exists_linear_isometry_leftInverse` to `Fin n`
matching Theorem `\label{THAFSCHAR}` of `DONOHO-STARK.tex` verbatim. -/
theorem isPSchauderFrame_fin_iff_exists_linear_isometry_leftInverse {n : ℕ} {p : ℝ} (hp : 1 < p)
    (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    IsPSchauderFrame 𝕜 p f τ ↔
      ∃ (U : X →ₗ[𝕜] PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜))
        (V : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] X),
        V.comp U = LinearMap.id ∧
        Isometry U ∧
        (∀ j : Fin n, (f j : X →ₗ[𝕜] 𝕜) =
          (PiLp.projₗ (ENNReal.ofReal p) (fun _ : Fin n ↦ 𝕜) j).comp U) ∧
        (∀ j : Fin n, τ j = V (stdBasisLp (ι := Fin n) 𝕜 p j)) :=
  isPSchauderFrame_iff_exists_linear_isometry_leftInverse 𝕜 hp f τ

end OperatorCharacterization

section ParsevalBridges

open scoped InnerProductSpace

variable {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- The Riesz dual functional family `j ↦ (h ↦ ⟪τ j, h⟫_𝕜)` (`innerSL 𝕜 (τ j)`) associated to a
vector family `τ : ι → H`. -/
public noncomputable abbrev parsevalDualFrame (τ : ι → H) (j : ι) : StrongDual 𝕜 H :=
  innerSL 𝕜 (τ j)

variable (𝕜) in
/-- Definitional equation for `parsevalDualFrame`. -/
theorem parsevalDualFrame_def (τ : ι → H) (j : ι) :
    parsevalDualFrame 𝕜 τ j = innerSL 𝕜 (τ j) := rfl

/-- Evaluation of `parsevalDualFrame` on a Hilbert space vector `h`. -/
theorem parsevalDualFrame_apply (τ : ι → H) (j : ι) (h : H) :
    parsevalDualFrame 𝕜 τ j h = ⟪τ j, h⟫_𝕜 := rfl

/-- Every finite Parseval frame `τ : ι → H` induces a `2`-Schauder frame
`(parsevalDualFrame 𝕜 τ, τ)` on `H`. -/
theorem isPSchauderFrame_of_isParseval [Fintype ι] {τ : ι → H}
    (hτ : FiniteFrame.IsParseval 𝕜 τ) :
    IsPSchauderFrame 𝕜 2 (parsevalDualFrame 𝕜 τ) τ := by
  refine ⟨by norm_num, fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Real.rpow_two] using (FiniteFrame.isParseval_iff.mp hτ h).symm
  · have hnorm_an (x : H) : ‖TauCeti.analysisMap 𝕜 τ x‖ = ‖x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), TauCeti.norm_analysisMap_sq]
      exact FiniteFrame.isParseval_iff.mp hτ x
    let y : H := FiniteFrame.frameOp 𝕜 τ h
    have hy_op : y = TauCeti.frameOperator 𝕜 τ h := by
      simp [y, FiniteFrame.frameOp_apply]
    have h_inn : ⟪y, y⟫_𝕜 = ⟪TauCeti.analysisMap 𝕜 τ h, TauCeti.analysisMap 𝕜 τ y⟫_𝕜 :=
      (congr_arg (fun z ↦ ⟪z, y⟫_𝕜) hy_op).trans (TauCeti.inner_frameOperator_left τ h y)
    have hy_sq : ‖y‖ ^ 2 ≤ ‖h‖ * ‖y‖ := by
      calc
        ‖y‖ ^ 2 = RCLike.re ⟪y, y⟫_𝕜 := (inner_self_eq_norm_sq y).symm
        _ ≤ ‖⟪y, y⟫_𝕜‖ := RCLike.re_le_norm _
        _ = ‖⟪TauCeti.analysisMap 𝕜 τ h, TauCeti.analysisMap 𝕜 τ y⟫_𝕜‖ := by rw [h_inn]
        _ ≤ ‖TauCeti.analysisMap 𝕜 τ h‖ * ‖TauCeti.analysisMap 𝕜 τ y‖ :=
          norm_inner_le_norm _ _
        _ = ‖h‖ * ‖y‖ := by rw [hnorm_an h, hnorm_an y]
    have hy_le : ‖y‖ ≤ ‖h‖ := by
      by_cases hy0 : y = 0
      · simp [hy0]
      · rw [sq] at hy_sq
        exact le_of_mul_le_mul_right hy_sq (norm_pos_iff.mpr hy0)
    have hy_re : RCLike.re ⟪y, h⟫_𝕜 = ‖h‖ ^ 2 := by
      rw [FiniteFrame.re_inner_frameOp_self]
      exact FiniteFrame.isParseval_iff.mp hτ h
    have hy_eq := eq_of_norm_le_re_inner_eq_norm_sq hy_le hy_re
    simpa [y, FiniteFrame.frameOp_apply, parsevalDualFrame] using hy_eq.symm

/-- Every finite orthonormal basis `b : OrthonormalBasis ι 𝕜 H` induces a `2`-Schauder frame
`(parsevalDualFrame 𝕜 b, b)` on `H`. -/
theorem isPSchauderFrame_of_orthonormalBasis [Fintype ι] (b : OrthonormalBasis ι 𝕜 H) :
    IsPSchauderFrame 𝕜 2 (parsevalDualFrame 𝕜 b) b :=
  isPSchauderFrame_of_isParseval (FiniteFrame.isParseval_orthonormalBasis b)

variable (𝕜) in
/-- The `ℓ⁰` support cardinality `‖θ_τ h‖₀`, i.e., the number of indices `j : ι` with
`⟪τ j, h⟫_𝕜 ≠ 0`. -/
public noncomputable abbrev frameSupportCard (τ : ι → H) (h : H) : ℕ :=
  supportCard (parsevalDualFrame 𝕜 τ) h

variable (𝕜) in
/-- Definitional equation for `frameSupportCard`. -/
theorem frameSupportCard_def (τ : ι → H) (h : H) :
    frameSupportCard 𝕜 τ h = supportCard (parsevalDualFrame 𝕜 τ) h := rfl

/-- Identification of `supportCard (parsevalDualFrame 𝕜 τ) h` with `frameSupportCard 𝕜 τ h`. -/
theorem supportCard_parsevalDualFrame (τ : ι → H) (h : H) :
    supportCard (parsevalDualFrame 𝕜 τ) h = frameSupportCard 𝕜 τ h := rfl

/-- For an orthonormal basis `b : OrthonormalBasis ι 𝕜 H`, `frameSupportCard 𝕜 b h` coincides
with `b.supportCard h`. -/
theorem frameSupportCard_orthonormalBasis [Fintype ι] (b : OrthonormalBasis ι 𝕜 H) (h : H) :
    frameSupportCard 𝕜 b h = b.supportCard h := by
  rw [frameSupportCard_def, supportCard_def, OrthonormalBasis.supportCard_eq_ncard_support]
  congr 1
  ext j
  simp [b.repr_apply_apply]

/-- For a Hilbert family `τ : ι → H`, `frameSupportCard 𝕜 τ h` coincides with the `Set.ncard`
of the support of `TauCeti.analysisMap 𝕜 τ h`. -/
theorem frameSupportCard_eq_ncard_analysisMap (τ : ι → H) (h : H) :
    frameSupportCard 𝕜 τ h = (Function.support (TauCeti.analysisMap 𝕜 τ h)).ncard := by
  rw [frameSupportCard_def, supportCard_def]
  congr 1
  ext j
  simp [TauCeti.analysisMap_apply]

variable (𝕜) in
/-- The mutual coherence `max_{j ∈ ι, k ∈ κ} ‖⟪τ j, ω k⟫_𝕜‖` of two finite Hilbert families
(equal to `0` if `ι × κ` is empty). -/
noncomputable def frameMutualCoherence [Fintype ι] [Fintype κ] (τ : ι → H) (ω : κ → H) : ℝ :=
  crossCoherence (parsevalDualFrame 𝕜 τ) ω

variable (𝕜) in
/-- Definitional equation for `frameMutualCoherence`. -/
theorem frameMutualCoherence_def [Fintype ι] [Fintype κ] (τ : ι → H) (ω : κ → H) :
    frameMutualCoherence 𝕜 τ ω = crossCoherence (parsevalDualFrame 𝕜 τ) ω := by rfl

/-- `frameMutualCoherence 𝕜 τ ω` is always nonnegative. -/
theorem frameMutualCoherence_nonneg [Fintype ι] [Fintype κ] (τ : ι → H) (ω : κ → H) :
    0 ≤ frameMutualCoherence 𝕜 τ ω :=
  crossCoherence_nonneg (parsevalDualFrame 𝕜 τ) ω

/-- Symmetry `frameMutualCoherence 𝕜 τ ω = frameMutualCoherence 𝕜 ω τ`. -/
theorem frameMutualCoherence_symm [Fintype ι] [Fintype κ] (τ : ι → H) (ω : κ → H) :
    frameMutualCoherence 𝕜 τ ω = frameMutualCoherence 𝕜 ω τ := by
  refine le_antisymm ?_ ?_ <;>
    rw [frameMutualCoherence_def, crossCoherence_le_iff (frameMutualCoherence_nonneg _ _)] <;>
    intro j k
  · rw [parsevalDualFrame_apply, ← inner_conj_symm, RCLike.norm_conj]
    exact norm_apply_le_crossCoherence (parsevalDualFrame 𝕜 ω) τ k j
  · rw [parsevalDualFrame_apply, ← inner_conj_symm, RCLike.norm_conj]
    exact norm_apply_le_crossCoherence (parsevalDualFrame 𝕜 τ) ω k j

/-- On nonempty finite orthonormal bases, `frameMutualCoherence 𝕜 b₁ b₂` coincides with
`b₁.mutualCoherence b₂`. -/
@[simp]
theorem frameMutualCoherence_orthonormalBasis [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (b₁ : OrthonormalBasis ι 𝕜 H) (b₂ : OrthonormalBasis κ 𝕜 H) :
    frameMutualCoherence 𝕜 b₁ b₂ = b₁.mutualCoherence b₂ := by
  rw [frameMutualCoherence_def, crossCoherence_eq_sup', OrthonormalBasis.mutualCoherence_def]
  simp

end ParsevalBridges

end Papers.arxiv_2304_03324
