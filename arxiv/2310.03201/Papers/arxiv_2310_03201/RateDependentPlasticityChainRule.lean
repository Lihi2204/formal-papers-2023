module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "A Hidden Convexity in
   Continuum Mechanics, with application to classical, continuous-time, rate-(in)dependent
   plasticity", arXiv:2310.03201 (v3), https://arxiv.org/abs/2310.03201v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03201.RateDependentPlasticityDtP
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Pointwise DtP Chain Rule Along Dual Jets for Rate-Dependent Plasticity

This module formalizes the directional derivative of the rate-dependent Lagrangian
$\mathcal{L}_H(U^{(H)}(\mathcal{D} + \varepsilon \delta\mathcal{D}), \mathcal{D} +
\varepsilon \delta\mathcal{D}, x, t)$ at $\varepsilon = 0$ along solutions of
`IsRateDependentDtPStationary`, matching `rateDependentJetPairing` in Section 4 of Amit Acharya,
*A Hidden Convexity in Continuum Mechanics, with application to classical, continuous-time,
rate-(in)dependent plasticity* (`arXiv:2310.03201v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_03201.deriv_rateDependentLagrangian_along_jet`: chain rule along DtP jets.

## Source correspondence

- `dual_cont_mech_plasticity.tex`, Sec. 4 (,
  lines 351–354).

## Source notes

None in this module; see `Papers/arxiv_2310_03201/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2310_03201.RateDependentPlasticityDtP` for the Sec. 4 line-346 hardening-gradient
product-rule discrepancy.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 2. Pointwise DtP chain rule along dual jets -/

section DtPChainRule

private lemma frobInnerCLM_single_one (i j : Fin 3) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInnerCLM (Matrix.single i j (1 : ℝ)) Q = Q i j := by
  rw [frobInnerCLM_apply, Matrix.frobInner_eq_sum]
  rw [Finset.sum_eq_single i (fun r _ hr ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hr.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp

private lemma hasFDerivAt_matEntry (i j : Fin 3) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j)
      (frobInnerCLM (Matrix.single i j (1 : ℝ))) A := by
  have heq : (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) =
      frobInnerCLM (Matrix.single i j (1 : ℝ)) := by
    ext Q; exact (frobInnerCLM_single_one i j Q).symm
  rw [heq]; exact (frobInnerCLM (Matrix.single i j (1 : ℝ))).hasFDerivAt

private lemma continuous_matEntry (i j : Fin 3) :
    Continuous (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) := by
  have heq : (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) =
      frobInnerCLM (Matrix.single i j (1 : ℝ)) := by
    ext Q; exact (frobInnerCLM_single_one i j Q).symm
  rw [heq]; exact (frobInnerCLM (Matrix.single i j (1 : ℝ))).continuous

private lemma fderiv_euclid_expand {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (u Δ : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ f u Δ = ∑ α : Fin m, fderiv ℝ f u (EuclideanSpace.single α 1) * Δ α := by
  have hΔ : Δ = ∑ α : Fin m, Δ α • EuclideanSpace.single α (1 : ℝ) := by
    ext β; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single β]
    · simp
    · intro α _ hα; simp [hα.symm]
    · intro hβ; exact absurd (Finset.mem_univ β) hβ
  conv_lhs => rw [hΔ, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma fderiv_matrix_expand (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A Δ : Matrix (Fin 3) (Fin 3) ℝ) :
    fderiv ℝ f A Δ = ∑ i : Fin 3, ∑ j : Fin 3, fderiv ℝ f A (Matrix.single i j 1) * Δ i j := by
  have hΔ : Δ = ∑ i : Fin 3, ∑ j : Fin 3, Δ i j • Matrix.single i j (1 : ℝ) := by
    ext r s; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single r (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs with h0
      · exact absurd h0.1 ha
      · rfl) (fun hr ↦ absurd (Finset.mem_univ r) hr)]
    rw [Finset.sum_eq_single s (fun b _ hb ↦ by
      split_ifs with h0
      · exact absurd h0.2 hb
      · rfl) (fun hs ↦ absurd (Finset.mem_univ s) hs)]
    simp
  conv_lhs => rw [hΔ]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma hasDerivAt_mul_of_continuousAt_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun ε : ℝ ↦ ε * f ε) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcongr : (fun t : ℝ ↦ t⁻¹ • ((0 + t) * f (0 + t) - 0 * f 0)) =ᶠ[𝓝[≠] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with t ht; simp [smul_eq_mul, inv_mul_cancel_left₀ ht]
  exact (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' hcongr.symm

private lemma sum_swap3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : ι₁ → ι₂ → ι₃ → ℝ) :
    (∑ a : ι₁, ∑ b : ι₂, ∑ c : ι₃, f a b c) = ∑ b : ι₂, ∑ c : ι₃, ∑ a : ι₁, f a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum2_mul_right {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (f : ι₁ → ι₂ → ℝ) (c : ℝ) :
    (∑ i ∈ s₁, ∑ j ∈ s₂, f i j * c) = (∑ i ∈ s₁, ∑ j ∈ s₂, f i j) * c := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul s₂ (f i) c).symm

private lemma hasDerivAt_shiftedPowerPotential_comp {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) {p : ℝ} (hp : 2 < p) (uBar : E) {γ : ℝ → E} {γ' : E}
    (hγ : HasDerivAt γ γ' 0) :
    HasDerivAt (fun ε : ℝ ↦ shiftedPowerPotential a b p uBar (γ ε))
      ⟪shiftedPowerScale a b p uBar (γ 0) • (γ 0 - uBar), γ'⟫_ℝ 0 := by
  have hf := (hasFDerivAt_shiftedPowerPotential a b hp uBar (γ 0)).comp_hasDerivAt 0 hγ
  simpa only [Function.comp_def, innerSL_apply_apply] using hf

private def mat3ToEuclid (M : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 ↦ M ij.1 ij.2)

private def euclidToMat3 (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ v.ofLp (i, j)

private lemma euclidToMat3_mat3ToEuclid (M : Matrix (Fin 3) (Fin 3) ℝ) :
    euclidToMat3 (mat3ToEuclid M) = M := by
  ext i j; rfl

private lemma mat3ToEuclid_norm (M : Matrix (Fin 3) (Fin 3) ℝ) : ‖mat3ToEuclid M‖ = ‖M‖ := by
  have hsq : ‖mat3ToEuclid M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_eq_sum,
      Fintype.sum_prod_type]
    simp [mat3ToEuclid, Real.norm_eq_abs, sq]
  nlinarith [norm_nonneg (mat3ToEuclid M), norm_nonneg M]

private def mat3ToEuclidCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  LinearMap.mkContinuous
    { toFun := mat3ToEuclid
      map_add' := fun _ _ ↦ by ext ij; rfl
      map_smul' := fun _ _ ↦ by ext ij; rfl }
    1 (fun M ↦ by simp [mat3ToEuclid_norm M])

private lemma mat3ToEuclidCLM_apply (M : Matrix (Fin 3) (Fin 3) ℝ) :
    mat3ToEuclidCLM M = mat3ToEuclid M := rfl

private def euclidToMat3CLM : EuclideanSpace ℝ (Fin 3 × Fin 3) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.mkContinuous
    { toFun := euclidToMat3
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl }
    1 (fun v ↦ by
      have hv : mat3ToEuclid (euclidToMat3 v) = v := by ext ij; rfl
      have h1 : ‖mat3ToEuclid (euclidToMat3 v)‖ = ‖v‖ := congrArg norm hv
      simp [← mat3ToEuclid_norm, h1])

private lemma hasDerivAt_shiftedPowerPotential_matrix_comp
    (a b : ℝ) {p : ℝ} (hp : 2 < p) (PBar : Matrix (Fin 3) (Fin 3) ℝ)
    {γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {γ' : Matrix (Fin 3) (Fin 3) ℝ}
    (hγ : HasDerivAt γ γ' 0) :
    HasDerivAt (fun ε : ℝ ↦ shiftedPowerPotential a b p PBar (γ ε))
      (∑ r : Fin 3, ∑ s : Fin 3,
        shiftedPowerScale a b p PBar (γ 0) * (γ 0 r s - PBar r s) * γ' r s) 0 := by
  have hnorm : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      ‖mat3ToEuclid M - mat3ToEuclid PBar‖ = ‖M - PBar‖ := fun M ↦ by
    have heq : mat3ToEuclid M - mat3ToEuclid PBar = mat3ToEuclid (M - PBar) := by ext ij; rfl
    rw [heq, mat3ToEuclid_norm]
  have hγE : HasDerivAt (fun ε ↦ mat3ToEuclid (γ ε)) (mat3ToEuclid γ') 0 :=
    mat3ToEuclidCLM.hasFDerivAt.comp_hasDerivAt 0 hγ
  refine ((hasDerivAt_shiftedPowerPotential_comp a b hp
    (mat3ToEuclid PBar) hγE).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ by
      simp only [shiftedPowerPotential_apply, hnorm])).congr_deriv ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  simp only [shiftedPowerScale_apply, hnorm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
    simp [mat3ToEuclid, star_trivial]; ring

private lemma hasDerivAt_quad_comp {m : ℕ} (a : ℝ) (uBar : EuclideanSpace ℝ (Fin m))
    {γ : ℝ → EuclideanSpace ℝ (Fin m)} {γ' : EuclideanSpace ℝ (Fin m)}
    (hγ : HasDerivAt γ γ' 0) :
    HasDerivAt (fun ε : ℝ ↦ (1 / 2 : ℝ) * a * ‖γ ε - uBar‖ ^ 2)
      (∑ i : Fin m, a * (γ 0 i - uBar i) * γ' i) 0 := by
  have hfn : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * a * ‖z - uBar‖ ^ 2)
      (((1 / 2 : ℝ) * a) • (2 • innerSL ℝ (γ 0 - uBar))) (γ 0) := by
    simpa using ((hasFDerivAt_id (γ 0)).sub_const uBar).norm_sq.const_mul ((1 / 2 : ℝ) * a)
  refine (hfn.comp_hasDerivAt 0 hγ).congr_deriv ?_
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [star_trivial]; ring

private lemma hasDerivAt_stressN_entry {M : ℕ} (law : RateDependentConstitutiveLaw M)
    {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {F' : Matrix (Fin 3) (Fin 3) ℝ} (hF : HasDerivAt F F' 0)
    {P : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {P' : Matrix (Fin 3) (Fin 3) ℝ} (hP : HasDerivAt P P' 0)
    (hN : DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ law.stressN q.1 q.2)
      (F 0, P 0))
    (i j : Fin 3) :
    HasDerivAt (fun ε ↦ law.stressN (F ε) (P ε) i j)
      (fderiv ℝ (fun F1 ↦ law.stressN F1 (P 0) i j) (F 0) F' +
        fderiv ℝ (fun P1 ↦ law.stressN (F 0) P1 i j) (P 0) P') 0 := by
  let E9 := EuclideanSpace ℝ (Fin 3 × Fin 3)
  let φ : E9 × E9 → ℝ := fun q ↦ law.stressN (euclidToMat3 q.1) (euclidToMat3 q.2) i j
  have hφ_diff : DifferentiableAt ℝ φ (mat3ToEuclid (F 0), mat3ToEuclid (P 0)) := by
    have h1 : DifferentiableAt ℝ
        (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ law.stressN q.1 q.2 i j)
        (euclidToMat3 (mat3ToEuclid (F 0)), euclidToMat3 (mat3ToEuclid (P 0))) := by
      rw [euclidToMat3_mat3ToEuclid, euclidToMat3_mat3ToEuclid]
      have hproj : DifferentiableAt ℝ (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j)
          (law.stressN (F 0) (P 0)) := by
        have heq : (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) =
            frobInnerCLM (Matrix.single i j (1 : ℝ)) := by
          ext Q; exact (frobInnerCLM_single_one i j Q).symm
        rw [heq]; exact (frobInnerCLM (Matrix.single i j (1 : ℝ))).differentiableAt
      exact DifferentiableAt.comp (F 0, P 0) hproj hN
    exact DifferentiableAt.comp (𝕜 := ℝ)
      (g := fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ law.stressN q.1 q.2 i j)
      (mat3ToEuclid (F 0), mat3ToEuclid (P 0)) h1
      (euclidToMat3CLM.prodMap euclidToMat3CLM).differentiableAt
  have hφ_u : DifferentiableAt ℝ (fun u : E9 ↦ φ (u, mat3ToEuclid (P 0))) (mat3ToEuclid (F 0)) :=
    DifferentiableAt.comp (𝕜 := ℝ) (g := φ) (mat3ToEuclid (F 0)) hφ_diff
      (differentiableAt_id.prodMk (differentiableAt_const (mat3ToEuclid (P 0))))
  have hφ_w : DifferentiableAt ℝ (fun w : E9 ↦ φ (mat3ToEuclid (F 0), w)) (mat3ToEuclid (P 0)) :=
    DifferentiableAt.comp (𝕜 := ℝ) (g := φ) (mat3ToEuclid (P 0)) hφ_diff
      ((differentiableAt_const (mat3ToEuclid (F 0))).prodMk differentiableAt_id)
  have hF_eq : fderiv ℝ (fun u : E9 ↦ φ (u, mat3ToEuclid (P 0)))
      (mat3ToEuclid (F 0)) (mat3ToEuclid F') =
      fderiv ℝ (fun F1 ↦ law.stressN F1 (P 0) i j) (F 0) F' := by
    have hc : HasFDerivAt (fun F1 ↦ law.stressN F1 (P 0) i j)
        ((fderiv ℝ (fun u : E9 ↦ φ (u, mat3ToEuclid (P 0))) (mat3ToEuclid (F 0))).comp
          mat3ToEuclidCLM) (F 0) := by
      have hfn : ((fun u : E9 ↦ φ (u, mat3ToEuclid (P 0))) ∘ mat3ToEuclidCLM) =
          fun F1 ↦ law.stressN F1 (P 0) i j := by
        ext F1; simp [φ, mat3ToEuclidCLM_apply, euclidToMat3_mat3ToEuclid]
      rw [← hfn]; exact hφ_u.hasFDerivAt.comp (F 0) mat3ToEuclidCLM.hasFDerivAt
    rw [hc.fderiv]; rfl
  have hP_eq : fderiv ℝ (fun w : E9 ↦ φ (mat3ToEuclid (F 0), w))
      (mat3ToEuclid (P 0)) (mat3ToEuclid P') =
      fderiv ℝ (fun P1 ↦ law.stressN (F 0) P1 i j) (P 0) P' := by
    have hc : HasFDerivAt (fun P1 ↦ law.stressN (F 0) P1 i j)
        ((fderiv ℝ (fun w : E9 ↦ φ (mat3ToEuclid (F 0), w)) (mat3ToEuclid (P 0))).comp
          mat3ToEuclidCLM) (P 0) := by
      have hfn : ((fun w : E9 ↦ φ (mat3ToEuclid (F 0), w)) ∘ mat3ToEuclidCLM) =
          fun P1 ↦ law.stressN (F 0) P1 i j := by
        ext P1; simp [φ, mat3ToEuclidCLM_apply, euclidToMat3_mat3ToEuclid]
      rw [← hfn]; exact hφ_w.hasFDerivAt.comp (P 0) mat3ToEuclidCLM.hasFDerivAt
    rw [hc.fderiv]; rfl
  have hFE : HasDerivAt (fun ε ↦ mat3ToEuclid (F ε)) (mat3ToEuclid F') 0 :=
    mat3ToEuclidCLM.hasFDerivAt.comp_hasDerivAt 0 hF
  have hPE : HasDerivAt (fun ε ↦ mat3ToEuclid (P ε)) (mat3ToEuclid P') 0 :=
    mat3ToEuclidCLM.hasFDerivAt.comp_hasDerivAt 0 hP
  have hcurve := (HasFDerivAt.comp (𝕜 := ℝ) (g := φ) (0 : ℝ) hφ_diff.hasFDerivAt
    (HasFDerivAt.prodMk hFE hPE)).hasDerivAt
  dsimp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hcurve
  have hu1 : HasFDerivAt (fun u : E9 ↦ φ (u, mat3ToEuclid (P 0)))
      ((fderiv ℝ φ (mat3ToEuclid (F 0), mat3ToEuclid (P 0))).comp
        (ContinuousLinearMap.inl ℝ E9 E9)) (mat3ToEuclid (F 0)) :=
    HasFDerivAt.comp (𝕜 := ℝ) (g := φ) (mat3ToEuclid (F 0)) hφ_diff.hasFDerivAt
      ((hasFDerivAt_id (𝕜 := ℝ) (mat3ToEuclid (F 0))).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (mat3ToEuclid (P 0)) (mat3ToEuclid (F 0))))
  have hw1 : HasFDerivAt (fun w : E9 ↦ φ (mat3ToEuclid (F 0), w))
      ((fderiv ℝ φ (mat3ToEuclid (F 0), mat3ToEuclid (P 0))).comp
        (ContinuousLinearMap.inr ℝ E9 E9)) (mat3ToEuclid (P 0)) :=
    HasFDerivAt.comp (𝕜 := ℝ) (g := φ) (mat3ToEuclid (P 0)) hφ_diff.hasFDerivAt
      ((hasFDerivAt_const (𝕜 := ℝ) (mat3ToEuclid (F 0)) (mat3ToEuclid (P 0))).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) (mat3ToEuclid (P 0))))
  have hfd : fderiv ℝ φ (mat3ToEuclid (F 0), mat3ToEuclid (P 0))
      (mat3ToEuclid F', mat3ToEuclid P') =
      fderiv ℝ (fun F1 ↦ law.stressN F1 (P 0) i j) (F 0) F' +
      fderiv ℝ (fun P1 ↦ law.stressN (F 0) P1 i j) (P 0) P' := by
    rw [← hF_eq, ← hP_eq, hu1.fderiv, hw1.fderiv]
    simp [← map_add]
  simp only [one_smul] at hcurve
  rw [hfd] at hcurve
  exact hcurve.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ by
    simp [φ, euclidToMat3_mat3ToEuclid])

private lemma hasDerivAt_slipRate_comp {M : ℕ} (law : RateDependentConstitutiveLaw M)
    {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {F' : Matrix (Fin 3) (Fin 3) ℝ} (hF : HasDerivAt F F' 0)
    {P : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {P' : Matrix (Fin 3) (Fin 3) ℝ} (hP : HasDerivAt P P' 0)
    {g : ℝ → EuclideanSpace ℝ (Fin M)} {g' : EuclideanSpace ℝ (Fin M)} (hg : HasDerivAt g g' 0)
    (α : Fin M)
    (hr : DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin M) ↦
        law.slipRate α q.1 q.2.1 q.2.2)
      (F 0, P 0, g 0)) :
    HasDerivAt (fun ε ↦ law.slipRate α (F ε) (P ε) (g ε))
      (fderiv ℝ (fun F1 ↦ law.slipRate α F1 (P 0) (g 0)) (F 0) F' +
        fderiv ℝ (fun P1 ↦ law.slipRate α (F 0) P1 (g 0)) (P 0) P' +
        fderiv ℝ (fun g1 ↦ law.slipRate α (F 0) (P 0) g1) (g 0) g') 0 := by
  let E9 := EuclideanSpace ℝ (Fin 3 × Fin 3)
  let GM := EuclideanSpace ℝ (Fin M)
  let ψ : E9 × E9 × GM → ℝ :=
    fun q ↦ law.slipRate α (euclidToMat3 q.1) (euclidToMat3 q.2.1) q.2.2
  have hψ_diff : DifferentiableAt ℝ ψ (mat3ToEuclid (F 0), mat3ToEuclid (P 0), g 0) := by
    have h1 : DifferentiableAt ℝ
        (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × GM ↦
          law.slipRate α q.1 q.2.1 q.2.2)
        (euclidToMat3 (mat3ToEuclid (F 0)), euclidToMat3 (mat3ToEuclid (P 0)), g 0) := by
      rwa [euclidToMat3_mat3ToEuclid, euclidToMat3_mat3ToEuclid]
    exact DifferentiableAt.comp (𝕜 := ℝ)
      (g := fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × GM ↦
        law.slipRate α q.1 q.2.1 q.2.2)
      (mat3ToEuclid (F 0), mat3ToEuclid (P 0), g 0) h1
      (euclidToMat3CLM.prodMap
        (euclidToMat3CLM.prodMap (ContinuousLinearMap.id ℝ GM))).differentiableAt
  have hψ_u : DifferentiableAt ℝ (fun u : E9 ↦ ψ (u, mat3ToEuclid (P 0), g 0))
      (mat3ToEuclid (F 0)) :=
    DifferentiableAt.comp (𝕜 := ℝ) (g := ψ) (mat3ToEuclid (F 0)) hψ_diff
      (differentiableAt_id.prodMk (differentiableAt_const (mat3ToEuclid (P 0), g 0)))
  have hψ_w : DifferentiableAt ℝ (fun w : E9 ↦ ψ (mat3ToEuclid (F 0), w, g 0))
      (mat3ToEuclid (P 0)) :=
    DifferentiableAt.comp (𝕜 := ℝ) (g := ψ) (mat3ToEuclid (P 0)) hψ_diff
      ((differentiableAt_const (mat3ToEuclid (F 0))).prodMk
        (differentiableAt_id.prodMk (differentiableAt_const (g 0))))
  have hF_eq : fderiv ℝ (fun u : E9 ↦ ψ (u, mat3ToEuclid (P 0), g 0))
      (mat3ToEuclid (F 0)) (mat3ToEuclid F') =
      fderiv ℝ (fun F1 ↦ law.slipRate α F1 (P 0) (g 0)) (F 0) F' := by
    have hc : HasFDerivAt (fun F1 ↦ law.slipRate α F1 (P 0) (g 0))
        ((fderiv ℝ (fun u : E9 ↦ ψ (u, mat3ToEuclid (P 0), g 0)) (mat3ToEuclid (F 0))).comp
          mat3ToEuclidCLM) (F 0) := by
      have hfn : ((fun u : E9 ↦ ψ (u, mat3ToEuclid (P 0), g 0)) ∘ mat3ToEuclidCLM) =
          fun F1 ↦ law.slipRate α F1 (P 0) (g 0) := by
        ext F1; simp [ψ, mat3ToEuclidCLM_apply, euclidToMat3_mat3ToEuclid]
      rw [← hfn]; exact hψ_u.hasFDerivAt.comp (F 0) mat3ToEuclidCLM.hasFDerivAt
    rw [hc.fderiv]; rfl
  have hP_eq : fderiv ℝ (fun w : E9 ↦ ψ (mat3ToEuclid (F 0), w, g 0))
      (mat3ToEuclid (P 0)) (mat3ToEuclid P') =
      fderiv ℝ (fun P1 ↦ law.slipRate α (F 0) P1 (g 0)) (P 0) P' := by
    have hc : HasFDerivAt (fun P1 ↦ law.slipRate α (F 0) P1 (g 0))
        ((fderiv ℝ (fun w : E9 ↦ ψ (mat3ToEuclid (F 0), w, g 0)) (mat3ToEuclid (P 0))).comp
          mat3ToEuclidCLM) (P 0) := by
      have hfn : ((fun w : E9 ↦ ψ (mat3ToEuclid (F 0), w, g 0)) ∘ mat3ToEuclidCLM) =
          fun P1 ↦ law.slipRate α (F 0) P1 (g 0) := by
        ext P1; simp [ψ, mat3ToEuclidCLM_apply, euclidToMat3_mat3ToEuclid]
      rw [← hfn]; exact hψ_w.hasFDerivAt.comp (P 0) mat3ToEuclidCLM.hasFDerivAt
    rw [hc.fderiv]; rfl
  have hg_eq : (fun g1 : GM ↦ ψ (mat3ToEuclid (F 0), mat3ToEuclid (P 0), g1)) =
      fun g1 ↦ law.slipRate α (F 0) (P 0) g1 := by
    ext g1; simp [ψ, euclidToMat3_mat3ToEuclid]
  have hFE : HasDerivAt (fun ε ↦ mat3ToEuclid (F ε)) (mat3ToEuclid F') 0 :=
    mat3ToEuclidCLM.hasFDerivAt.comp_hasDerivAt 0 hF
  have hPE : HasDerivAt (fun ε ↦ mat3ToEuclid (P ε)) (mat3ToEuclid P') 0 :=
    mat3ToEuclidCLM.hasFDerivAt.comp_hasDerivAt 0 hP
  have hcurve := (HasFDerivAt.comp (𝕜 := ℝ) (g := ψ) (0 : ℝ) hψ_diff.hasFDerivAt
    (HasFDerivAt.prodMk hFE (HasFDerivAt.prodMk hPE hg))).hasDerivAt
  dsimp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hcurve
  have hu1 : HasFDerivAt (fun u : E9 ↦ ψ (u, mat3ToEuclid (P 0), g 0))
      ((fderiv ℝ ψ (mat3ToEuclid (F 0), mat3ToEuclid (P 0), g 0)).comp
        (ContinuousLinearMap.inl ℝ E9 (E9 × GM))) (mat3ToEuclid (F 0)) :=
    HasFDerivAt.comp (𝕜 := ℝ) (g := ψ) (mat3ToEuclid (F 0)) hψ_diff.hasFDerivAt
      ((hasFDerivAt_id (𝕜 := ℝ) (mat3ToEuclid (F 0))).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) (mat3ToEuclid (P 0)) (mat3ToEuclid (F 0))).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) (g 0) (mat3ToEuclid (F 0)))))
  have hw1 : HasFDerivAt (fun w : E9 ↦ ψ (mat3ToEuclid (F 0), w, g 0))
      ((fderiv ℝ ψ (mat3ToEuclid (F 0), mat3ToEuclid (P 0), g 0)).comp
        ((ContinuousLinearMap.inr ℝ E9 (E9 × GM)).comp (ContinuousLinearMap.inl ℝ E9 GM)))
      (mat3ToEuclid (P 0)) :=
    HasFDerivAt.comp (𝕜 := ℝ) (g := ψ) (mat3ToEuclid (P 0)) hψ_diff.hasFDerivAt
      ((hasFDerivAt_const (𝕜 := ℝ) (mat3ToEuclid (F 0)) (mat3ToEuclid (P 0))).prodMk
        ((hasFDerivAt_id (𝕜 := ℝ) (mat3ToEuclid (P 0))).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) (g 0) (mat3ToEuclid (P 0)))))
  have hg1 : HasFDerivAt (fun g1 : GM ↦ ψ (mat3ToEuclid (F 0), mat3ToEuclid (P 0), g1))
      ((fderiv ℝ ψ (mat3ToEuclid (F 0), mat3ToEuclid (P 0), g 0)).comp
        ((ContinuousLinearMap.inr ℝ E9 (E9 × GM)).comp (ContinuousLinearMap.inr ℝ E9 GM))) (g 0) :=
    HasFDerivAt.comp (𝕜 := ℝ) (g := ψ) (g 0) hψ_diff.hasFDerivAt
      ((hasFDerivAt_const (𝕜 := ℝ) (mat3ToEuclid (F 0)) (g 0)).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) (mat3ToEuclid (P 0)) (g 0)).prodMk
          (hasFDerivAt_id (𝕜 := ℝ) (g 0))))
  have hfd : fderiv ℝ ψ (mat3ToEuclid (F 0), mat3ToEuclid (P 0), g 0)
      (mat3ToEuclid F', mat3ToEuclid P', g') =
      fderiv ℝ (fun F1 ↦ law.slipRate α F1 (P 0) (g 0)) (F 0) F' +
      fderiv ℝ (fun P1 ↦ law.slipRate α (F 0) P1 (g 0)) (P 0) P' +
      fderiv ℝ (fun g1 ↦ law.slipRate α (F 0) (P 0) g1) (g 0) g' := by
    rw [← hF_eq, ← hP_eq, ← hg_eq, hu1.fderiv, hw1.fderiv, hg1.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ← map_add]
    have harg : (ContinuousLinearMap.inl ℝ E9 (E9 × GM)) (mat3ToEuclid F') +
        (ContinuousLinearMap.inr ℝ E9 (E9 × GM))
          ((ContinuousLinearMap.inl ℝ E9 GM) (mat3ToEuclid P')) +
        (ContinuousLinearMap.inr ℝ E9 (E9 × GM)) ((ContinuousLinearMap.inr ℝ E9 GM) g') =
        (mat3ToEuclid F', mat3ToEuclid P', g') := by
      change (mat3ToEuclid F', (0 : E9 × GM)) + ((0 : E9), (mat3ToEuclid P', (0 : GM))) +
        ((0 : E9), ((0 : E9), g')) = (mat3ToEuclid F', mat3ToEuclid P', g')
      simp
    rw [harg]
  simp only [one_smul] at hcurve
  rw [hfd] at hcurve
  exact hcurve.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ by
    simp [ψ, euclidToMat3_mat3ToEuclid])

private lemma hasDerivAt_rdLagrangian_curve {M : ℕ} (law : RateDependentConstitutiveLaw M)
    (W : RateDependentWeights) (UBar : RateDependentPrimalField M)
    (𝒟 : RateDependentDualJet M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hp : 2 < W.p)
    {y : ℝ → EuclideanSpace ℝ (Fin 3)} {y' : EuclideanSpace ℝ (Fin 3)} (hy : HasDerivAt y y' 0)
    {v : ℝ → EuclideanSpace ℝ (Fin 3)} {v' : EuclideanSpace ℝ (Fin 3)} (hv : HasDerivAt v v' 0)
    {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {F' : Matrix (Fin 3) (Fin 3) ℝ} (hF : HasDerivAt F F' 0)
    {P : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {P' : Matrix (Fin 3) (Fin 3) ℝ} (hP : HasDerivAt P P' 0)
    {g : ℝ → EuclideanSpace ℝ (Fin M)} {g' : EuclideanSpace ℝ (Fin M)} (hg : HasDerivAt g g' 0)
    (hN : DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ law.stressN q.1 q.2)
      (F 0, P 0))
    (hr : ∀ α : Fin M, DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin M) ↦
        law.slipRate α q.1 q.2.1 q.2.2)
      (F 0, P 0, g 0))
    (hh : ∀ α β : Fin M, DifferentiableAt ℝ (law.hardening α β) (g 0)) :
    let U0 : RateDependentPrimalPoint M := ⟨y 0, v 0, F 0, P 0, g 0⟩
    HasDerivAt (fun ε : ℝ ↦ rateDependentLagrangian law W UBar
        ⟨y ε, v ε, F ε, P ε, g ε⟩ 𝒟 x t)
      ((∑ i : Fin 3, (-𝒟.dtXi i - 𝒟.divPhi i + W.ay * (U0.y i - UBar.y x t i)) * y' i) +
        (∑ i : Fin 3, (-law.rho0 x * 𝒟.dtGamma i - 𝒟.xi i +
          W.av * (U0.v i - UBar.v x t i)) * v' i) +
        (∑ r0 : Fin 3, ∑ s0 : Fin 3,
          ((∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
              fderiv ℝ (fun F1 ↦ law.stressN F1 U0.P k l) U0.F (Matrix.single r0 s0 1)) -
            (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
              fderiv ℝ (fun F1 ↦ law.slipRate α F1 U0.P U0.g) U0.F (Matrix.single r0 s0 1) *
                law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U0.P k s) -
            (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U0.g *
              fderiv ℝ (fun F1 ↦ law.slipRate β F1 U0.P U0.g) U0.F (Matrix.single r0 s0 1)) -
            𝒟.Phi r0 s0 +
            shiftedPowerScale W.aF W.bF W.p (UBar.F x t) U0.F * (U0.F r0 s0 - UBar.F x t r0 s0)) *
          F' r0 s0) +
        (∑ r0 : Fin 3, ∑ s0 : Fin 3,
          ((∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
              fderiv ℝ (fun P1 ↦ law.stressN U0.F P1 k l) U0.P (Matrix.single r0 s0 1)) -
            𝒟.dtPi r0 s0 -
            (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
              fderiv ℝ (fun P1 ↦ law.slipRate α U0.F P1 U0.g) U0.P (Matrix.single r0 s0 1) *
                law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j) -
            (∑ i : Fin 3, 𝒟.Pi i s0 * ∑ α : Fin M,
              law.slipRate α U0.F U0.P U0.g * law.slipDir α i * law.slipNormal α r0) -
            (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U0.g *
              fderiv ℝ (fun P1 ↦ law.slipRate β U0.F P1 U0.g) U0.P (Matrix.single r0 s0 1)) +
            shiftedPowerScale W.aP W.bP W.p (UBar.P x t) U0.P * (U0.P r0 s0 - UBar.P x t r0 s0)) *
          P' r0 s0) +
        (∑ α : Fin M,
          (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
              fderiv ℝ (fun g1 ↦ law.slipRate κ U0.F U0.P g1) U0.g (EuclideanSpace.single α 1) *
                law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U0.P k j) -
            𝒟.dtCapGamma α -
            (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
              fderiv ℝ (fun g1 ↦ law.hardening κ β g1) U0.g (EuclideanSpace.single α 1) *
                law.slipRate β U0.F U0.P U0.g) -
            (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U0.g *
              fderiv ℝ (fun g1 ↦ law.slipRate β U0.F U0.P g1) U0.g (EuclideanSpace.single α 1)) +
            shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U0.g * (U0.g α - UBar.g x t α)) *
          g' α)) 0 := by
  intro U0
  have hy_i : ∀ i : Fin 3, HasDerivAt (fun ε ↦ y ε i) (y' i) 0 := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hy
  have hv_i : ∀ i : Fin 3, HasDerivAt (fun ε ↦ v ε i) (v' i) 0 := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
  have hF_ij : ∀ i j : Fin 3, HasDerivAt (fun ε ↦ F ε i j) (F' i j) 0 := fun i j ↦
    ((hasFDerivAt_matEntry i j (F 0)).comp_hasDerivAt 0 hF).congr_deriv
      (frobInnerCLM_single_one i j F')
  have hP_ij : ∀ i j : Fin 3, HasDerivAt (fun ε ↦ P ε i j) (P' i j) 0 := fun i j ↦
    ((hasFDerivAt_matEntry i j (P 0)).comp_hasDerivAt 0 hP).congr_deriv
      (frobInnerCLM_single_one i j P')
  have hg_a : ∀ α : Fin M, HasDerivAt (fun ε ↦ g ε α) (g' α) 0 := fun α ↦
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hg
  have hN_ij := hasDerivAt_stressN_entry law hF hP hN
  have hr_a := fun α ↦ hasDerivAt_slipRate_comp law hF hP hg α (hr α)
  have hh_ab : ∀ α β : Fin M, HasDerivAt (fun ε ↦ law.hardening α β (g ε))
      (fderiv ℝ (law.hardening α β) (g 0) g') 0 := fun α β ↦
    (hh α β).hasFDerivAt.comp_hasDerivAt 0 hg
  have ht1 : HasDerivAt (fun ε ↦ ∑ i : Fin 3, -law.rho0 x * v ε i * 𝒟.dtGamma i)
      (∑ i : Fin 3, -law.rho0 x * v' i * 𝒟.dtGamma i) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ by
      simpa [mul_assoc] using ((hv_i i).const_mul (-law.rho0 x)).mul_const (𝒟.dtGamma i)
  have ht2 : HasDerivAt (fun ε ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        law.stressN (F ε) (P ε) i j * 𝒟.gradGamma i j)
      (∑ i : Fin 3, ∑ j : Fin 3,
        (fderiv ℝ (fun F1 ↦ law.stressN F1 (P 0) i j) (F 0) F' +
          fderiv ℝ (fun P1 ↦ law.stressN (F 0) P1 i j) (P 0) P') * 𝒟.gradGamma i j) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hN_ij i j).mul_const (𝒟.gradGamma i j)
  have ht3 : HasDerivAt (fun ε ↦ ∑ i : Fin 3, ∑ j : Fin 3, P ε i j * 𝒟.dtPi i j)
      (∑ i : Fin 3, ∑ j : Fin 3, P' i j * 𝒟.dtPi i j) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hP_ij i j).mul_const (𝒟.dtPi i j)
  have ht4 : HasDerivAt (fun ε ↦ ∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j *
        ∑ α : Fin M, law.slipRate α (F ε) (P ε) (g ε) * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * P ε k j)
      (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
        ((fderiv ℝ (fun F1 ↦ law.slipRate α F1 (P 0) (g 0)) (F 0) F' +
            fderiv ℝ (fun P1 ↦ law.slipRate α (F 0) P1 (g 0)) (P 0) P' +
            fderiv ℝ (fun g1 ↦ law.slipRate α (F 0) (P 0) g1) (g 0) g') *
          law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * P 0 k j +
          law.slipRate α (F 0) (P 0) (g 0) * law.slipDir α i *
            ∑ k : Fin 3, law.slipNormal α k * P' k j)) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (HasDerivAt.fun_sum fun α _ ↦
        ((hr_a α).mul_const (law.slipDir α i)).mul
          (HasDerivAt.fun_sum fun k _ ↦ (hP_ij k j).const_mul (law.slipNormal α k))).const_mul
        (𝒟.Pi i j)
  have ht5 : HasDerivAt (fun ε ↦ (∑ α : Fin M, g ε α * 𝒟.dtCapGamma α) +
        (∑ α : Fin M, ∑ β : Fin M,
          𝒟.CapGamma α * law.hardening α β (g ε) * law.slipRate β (F ε) (P ε) (g ε)) +
        (∑ i : Fin 3, y ε i * 𝒟.dtXi i) + (∑ i : Fin 3, 𝒟.xi i * v ε i) +
        (∑ i : Fin 3, y ε i * 𝒟.divPhi i) + (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Phi i j * F ε i j))
      ((∑ α : Fin M, g' α * 𝒟.dtCapGamma α) +
        (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
          (fderiv ℝ (law.hardening α β) (g 0) g' * law.slipRate β (F 0) (P 0) (g 0) +
            law.hardening α β (g 0) *
              (fderiv ℝ (fun F1 ↦ law.slipRate β F1 (P 0) (g 0)) (F 0) F' +
                fderiv ℝ (fun P1 ↦ law.slipRate β (F 0) P1 (g 0)) (P 0) P' +
                fderiv ℝ (fun g1 ↦ law.slipRate β (F 0) (P 0) g1) (g 0) g'))) +
        (∑ i : Fin 3, y' i * 𝒟.dtXi i) + (∑ i : Fin 3, 𝒟.xi i * v' i) +
        (∑ i : Fin 3, y' i * 𝒟.divPhi i) + (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Phi i j * F' i j)) 0 := by
    have ha : HasDerivAt (fun ε ↦ ∑ α : Fin M, g ε α * 𝒟.dtCapGamma α)
        (∑ α : Fin M, g' α * 𝒟.dtCapGamma α) 0 :=
      HasDerivAt.fun_sum fun α _ ↦ (hg_a α).mul_const (𝒟.dtCapGamma α)
    have hb : HasDerivAt (fun ε ↦ ∑ α : Fin M, ∑ β : Fin M,
          𝒟.CapGamma α * law.hardening α β (g ε) * law.slipRate β (F ε) (P ε) (g ε))
        (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
          (fderiv ℝ (law.hardening α β) (g 0) g' * law.slipRate β (F 0) (P 0) (g 0) +
            law.hardening α β (g 0) *
              (fderiv ℝ (fun F1 ↦ law.slipRate β F1 (P 0) (g 0)) (F 0) F' +
                fderiv ℝ (fun P1 ↦ law.slipRate β (F 0) P1 (g 0)) (P 0) P' +
                fderiv ℝ (fun g1 ↦ law.slipRate β (F 0) (P 0) g1) (g 0) g'))) 0 :=
      HasDerivAt.fun_sum fun α _ ↦ HasDerivAt.fun_sum fun β _ ↦ by
        simpa [mul_assoc] using ((hh_ab α β).mul (hr_a β)).const_mul (𝒟.CapGamma α)
    have hc : HasDerivAt (fun ε ↦ ∑ i : Fin 3, y ε i * 𝒟.dtXi i)
        (∑ i : Fin 3, y' i * 𝒟.dtXi i) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ (hy_i i).mul_const (𝒟.dtXi i)
    have hd : HasDerivAt (fun ε ↦ ∑ i : Fin 3, 𝒟.xi i * v ε i)
        (∑ i : Fin 3, 𝒟.xi i * v' i) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ (hv_i i).const_mul (𝒟.xi i)
    have he : HasDerivAt (fun ε ↦ ∑ i : Fin 3, y ε i * 𝒟.divPhi i)
        (∑ i : Fin 3, y' i * 𝒟.divPhi i) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ (hy_i i).mul_const (𝒟.divPhi i)
    have hf : HasDerivAt (fun ε ↦ ∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Phi i j * F ε i j)
        (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Phi i j * F' i j) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (hF_ij i j).const_mul (𝒟.Phi i j)
    exact ((((ha.add hb).add hc).add hd).add he).add hf
  have hp1 := hasDerivAt_quad_comp W.ay (UBar.y x t) hy
  have hp2 := hasDerivAt_quad_comp W.av (UBar.v x t) hv
  have hp3 := hasDerivAt_shiftedPowerPotential_matrix_comp W.aF W.bF hp (UBar.F x t) hF
  have hp4 := hasDerivAt_shiftedPowerPotential_matrix_comp W.aP W.bP hp (UBar.P x t) hP
  have hp5 := hasDerivAt_shiftedPowerPotential_comp W.ag W.bg hp (UBar.g x t) hg
  have hlag := ((((ht1.add ht2).sub ht3).sub ht4).sub ht5).add
    ((((hp1.add hp2).add hp3).add hp4).add hp5)
  refine hlag.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_) |>.congr_deriv ?_
  · simp only [rateDependentLagrangian_apply, rateDependentJetPairing_apply,
      rateDependentPotential_apply, Pi.add_apply, Pi.sub_apply]
  · have hNF_sum : (∑ i : Fin 3, ∑ j : Fin 3,
          fderiv ℝ (fun F1 ↦ law.stressN F1 U0.P i j) U0.F F' * 𝒟.gradGamma i j) =
        ∑ r0 : Fin 3, ∑ s0 : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.gradGamma i j *
          fderiv ℝ (fun F1 ↦ law.stressN F1 U0.P i j) U0.F (Matrix.single r0 s0 1)) * F' r0 s0 := by
      simp_rw [fun i j ↦ fderiv_matrix_expand (fun F1 ↦ law.stressN F1 U0.P i j) U0.F F',
        Finset.sum_mul]
      have hb : ∀ i : Fin 3, (∑ j : Fin 3, ∑ r0 : Fin 3, ∑ s0 : Fin 3,
          fderiv ℝ (fun F1 ↦ law.stressN F1 U0.P i j) U0.F (Matrix.single r0 s0 1) * F' r0 s0 *
            𝒟.gradGamma i j) =
          ∑ r0 : Fin 3, ∑ s0 : Fin 3, ∑ j : Fin 3, 𝒟.gradGamma i j *
            fderiv ℝ (fun F1 ↦ law.stressN F1 U0.P i j) U0.F (Matrix.single r0 s0 1) * F' r0 s0 :=
        fun i ↦ (sum_swap3 _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring)
      simp_rw [hb]; rw [sum_swap3]
    have hNP_sum : (∑ k : Fin 3, ∑ l : Fin 3,
          fderiv ℝ (fun P1 ↦ law.stressN U0.F P1 k l) U0.P P' * 𝒟.gradGamma k l) =
        ∑ r0 : Fin 3, ∑ s0 : Fin 3, (∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
          fderiv ℝ (fun P1 ↦ law.stressN U0.F P1 k l) U0.P (Matrix.single r0 s0 1)) * P' r0 s0 := by
      simp_rw [fun k l ↦ fderiv_matrix_expand (fun P1 ↦ law.stressN U0.F P1 k l) U0.P P',
        Finset.sum_mul]
      have hb : ∀ k : Fin 3, (∑ l : Fin 3, ∑ r0 : Fin 3, ∑ s0 : Fin 3,
          fderiv ℝ (fun P1 ↦ law.stressN U0.F P1 k l) U0.P (Matrix.single r0 s0 1) * P' r0 s0 *
            𝒟.gradGamma k l) =
          ∑ r0 : Fin 3, ∑ s0 : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun P1 ↦ law.stressN U0.F P1 k l) U0.P (Matrix.single r0 s0 1) * P' r0 s0 :=
        fun k ↦ (sum_swap3 _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring)
      simp_rw [hb]; rw [sum_swap3]
    have hPiP_sum : (∑ i : Fin 3, ∑ s0 : Fin 3, 𝒟.Pi i s0 * ∑ α : Fin M,
          law.slipRate α U0.F U0.P U0.g * law.slipDir α i *
            ∑ r0 : Fin 3, law.slipNormal α r0 * P' r0 s0) =
        ∑ r0 : Fin 3, ∑ s0 : Fin 3, (∑ i : Fin 3, 𝒟.Pi i s0 * ∑ α : Fin M,
          law.slipRate α U0.F U0.P U0.g * law.slipDir α i * law.slipNormal α r0) * P' r0 s0 := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      have ha : ∀ s0 : Fin 3, (∑ i : Fin 3, ∑ α : Fin M, ∑ r0 : Fin 3, 𝒟.Pi i s0 *
          (law.slipRate α U0.F U0.P U0.g * law.slipDir α i * (law.slipNormal α r0 * P' r0 s0))) =
          ∑ r0 : Fin 3, ∑ i : Fin 3, ∑ α : Fin M, 𝒟.Pi i s0 *
            (law.slipRate α U0.F U0.P U0.g * law.slipDir α i * law.slipNormal α r0) * P' r0 s0 :=
        fun s0 ↦ by
          rw [sum_swap3, sum_swap3]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [Finset.sum_comm]; simp_rw [ha]; rw [Finset.sum_comm]
    have hrF_Pi : (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
          fderiv ℝ (fun F1 ↦ law.slipRate α F1 U0.P U0.g) U0.F F' *
            law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U0.P k s) =
        ∑ r0 : Fin 3, ∑ s0 : Fin 3, (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
          fderiv ℝ (fun F1 ↦ law.slipRate α F1 U0.P U0.g) U0.F (Matrix.single r0 s0 1) *
            law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U0.P k s) * F' r0 s0 := by
      have h1 : ∀ r s : Fin 3, 𝒟.Pi r s * (∑ α : Fin M,
            fderiv ℝ (fun F1 ↦ law.slipRate α F1 U0.P U0.g) U0.F F' *
              law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U0.P k s) =
          ∑ r0 : Fin 3, ∑ s0 : Fin 3, 𝒟.Pi r s * (∑ α : Fin M,
            fderiv ℝ (fun F1 ↦ law.slipRate α F1 U0.P U0.g) U0.F (Matrix.single r0 s0 1) *
              law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U0.P k s) * F' r0 s0 :=
        fun r s ↦ by
          simp_rw [fun α ↦ fderiv_matrix_expand (fun F1 ↦ law.slipRate α F1 U0.P U0.g) U0.F F',
            Finset.sum_mul, Finset.mul_sum]
          rw [sum_swap3]
          refine Finset.sum_congr rfl fun r0 _ ↦ Finset.sum_congr rfl fun s0 _ ↦ ?_
          rw [← sum2_mul_right]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [h1]
      have hb : ∀ r : Fin 3, (∑ s : Fin 3, ∑ r0 : Fin 3, ∑ s0 : Fin 3,
          𝒟.Pi r s * (∑ α : Fin M,
            fderiv ℝ (fun F1 ↦ law.slipRate α F1 U0.P U0.g) U0.F (Matrix.single r0 s0 1) *
              law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U0.P k s) * F' r0 s0) =
          ∑ r0 : Fin 3, ∑ s0 : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * (∑ α : Fin M,
            fderiv ℝ (fun F1 ↦ law.slipRate α F1 U0.P U0.g) U0.F (Matrix.single r0 s0 1) *
              law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U0.P k s) * F' r0 s0 :=
        fun _ ↦ sum_swap3 _
      simp_rw [hb]; rw [sum_swap3]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum2_mul_right _ _ _ _
    have hrP_Pi : (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          fderiv ℝ (fun P1 ↦ law.slipRate α U0.F P1 U0.g) U0.P P' *
            law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j) =
        ∑ r0 : Fin 3, ∑ s0 : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          fderiv ℝ (fun P1 ↦ law.slipRate α U0.F P1 U0.g) U0.P (Matrix.single r0 s0 1) *
            law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j) * P' r0 s0 := by
      have h1 : ∀ i j : Fin 3, 𝒟.Pi i j * (∑ α : Fin M,
            fderiv ℝ (fun P1 ↦ law.slipRate α U0.F P1 U0.g) U0.P P' *
              law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j) =
          ∑ r0 : Fin 3, ∑ s0 : Fin 3, 𝒟.Pi i j * (∑ α : Fin M,
            fderiv ℝ (fun P1 ↦ law.slipRate α U0.F P1 U0.g) U0.P (Matrix.single r0 s0 1) *
              law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j) * P' r0 s0 :=
        fun i j ↦ by
          simp_rw [fun α ↦ fderiv_matrix_expand (fun P1 ↦ law.slipRate α U0.F P1 U0.g) U0.P P',
            Finset.sum_mul, Finset.mul_sum]
          rw [sum_swap3]
          refine Finset.sum_congr rfl fun r0 _ ↦ Finset.sum_congr rfl fun s0 _ ↦ ?_
          rw [← sum2_mul_right]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [h1]
      have hb : ∀ i : Fin 3, (∑ j : Fin 3, ∑ r0 : Fin 3, ∑ s0 : Fin 3,
          𝒟.Pi i j * (∑ α : Fin M,
            fderiv ℝ (fun P1 ↦ law.slipRate α U0.F P1 U0.g) U0.P (Matrix.single r0 s0 1) *
              law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j) * P' r0 s0) =
          ∑ r0 : Fin 3, ∑ s0 : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * (∑ α : Fin M,
            fderiv ℝ (fun P1 ↦ law.slipRate α U0.F P1 U0.g) U0.P (Matrix.single r0 s0 1) *
              law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j) * P' r0 s0 :=
        fun _ ↦ sum_swap3 _
      simp_rw [hb]; rw [sum_swap3]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum2_mul_right _ _ _ _
    have hrg_Pi : (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
          fderiv ℝ (fun g1 ↦ law.slipRate κ U0.F U0.P g1) U0.g g' *
            law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U0.P k j) =
        ∑ α : Fin M, (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
          fderiv ℝ (fun g1 ↦ law.slipRate κ U0.F U0.P g1) U0.g (EuclideanSpace.single α 1) *
            law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U0.P k j) * g' α := by
      have h1 : ∀ i j : Fin 3, 𝒟.Pi i j * (∑ κ : Fin M,
            fderiv ℝ (fun g1 ↦ law.slipRate κ U0.F U0.P g1) U0.g g' *
              law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U0.P k j) =
          ∑ α : Fin M, 𝒟.Pi i j * (∑ κ : Fin M,
            fderiv ℝ (fun g1 ↦ law.slipRate κ U0.F U0.P g1) U0.g (EuclideanSpace.single α 1) *
              law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U0.P k j) * g' α :=
        fun i j ↦ by
          simp_rw [fun κ ↦ fderiv_euclid_expand (fun g1 ↦ law.slipRate κ U0.F U0.P g1) U0.g g',
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [← sum2_mul_right]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [h1]
      have hb : ∀ i : Fin 3, (∑ j : Fin 3, ∑ α : Fin M, 𝒟.Pi i j * (∑ κ : Fin M,
          fderiv ℝ (fun g1 ↦ law.slipRate κ U0.F U0.P g1) U0.g (EuclideanSpace.single α 1) *
            law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U0.P k j) * g' α) =
          ∑ α : Fin M, ∑ j : Fin 3, 𝒟.Pi i j * (∑ κ : Fin M,
            fderiv ℝ (fun g1 ↦ law.slipRate κ U0.F U0.P g1) U0.g (EuclideanSpace.single α 1) *
              law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U0.P k j) * g' α :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hb]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ sum2_mul_right _ _ _ _
    have hrF_Gam : (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U0.g *
          fderiv ℝ (fun F1 ↦ law.slipRate β F1 U0.P U0.g) U0.F F') =
        ∑ r0 : Fin 3, ∑ s0 : Fin 3, (∑ α : Fin M, ∑ β : Fin M,
          𝒟.CapGamma α * law.hardening α β U0.g *
          fderiv ℝ (fun F1 ↦ law.slipRate β F1 U0.P U0.g) U0.F
            (Matrix.single r0 s0 1)) * F' r0 s0 := by
      simp_rw [fun β ↦ fderiv_matrix_expand (fun F1 ↦ law.slipRate β F1 U0.P U0.g) U0.F F',
        Finset.mul_sum]
      have ha : ∀ α : Fin M,
          (∑ β : Fin M, ∑ r0 : Fin 3, ∑ s0 : Fin 3,
            𝒟.CapGamma α * law.hardening α β U0.g *
            (fderiv ℝ (fun F1 ↦ law.slipRate β F1 U0.P U0.g) U0.F (Matrix.single r0 s0 1) *
              F' r0 s0)) =
          ∑ r0 : Fin 3, ∑ s0 : Fin 3, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U0.g *
            fderiv ℝ (fun F1 ↦ law.slipRate β F1 U0.P U0.g) U0.F (Matrix.single r0 s0 1) *
            F' r0 s0 :=
        fun _ ↦ (sum_swap3 _).trans (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      simp_rw [ha]; rw [sum_swap3]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum2_mul_right _ _ _ _
    have hrP_Gam : (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U0.g *
          fderiv ℝ (fun P1 ↦ law.slipRate β U0.F P1 U0.g) U0.P P') =
        ∑ r0 : Fin 3, ∑ s0 : Fin 3, (∑ α : Fin M, ∑ β : Fin M,
          𝒟.CapGamma α * law.hardening α β U0.g *
          fderiv ℝ (fun P1 ↦ law.slipRate β U0.F P1 U0.g) U0.P
            (Matrix.single r0 s0 1)) * P' r0 s0 := by
      simp_rw [fun β ↦ fderiv_matrix_expand (fun P1 ↦ law.slipRate β U0.F P1 U0.g) U0.P P',
        Finset.mul_sum]
      have ha : ∀ α : Fin M,
          (∑ β : Fin M, ∑ r0 : Fin 3, ∑ s0 : Fin 3,
            𝒟.CapGamma α * law.hardening α β U0.g *
            (fderiv ℝ (fun P1 ↦ law.slipRate β U0.F P1 U0.g) U0.P (Matrix.single r0 s0 1) *
              P' r0 s0)) =
          ∑ r0 : Fin 3, ∑ s0 : Fin 3, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U0.g *
            fderiv ℝ (fun P1 ↦ law.slipRate β U0.F P1 U0.g) U0.P (Matrix.single r0 s0 1) *
            P' r0 s0 :=
        fun _ ↦ (sum_swap3 _).trans (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      simp_rw [ha]; rw [sum_swap3]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ sum2_mul_right _ _ _ _
    have hhg_Gam : (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
          fderiv ℝ (law.hardening κ β) U0.g g' * law.slipRate β U0.F U0.P U0.g) =
        ∑ α : Fin M, (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
          fderiv ℝ (law.hardening κ β) U0.g (EuclideanSpace.single α 1) *
            law.slipRate β U0.F U0.P U0.g) * g' α := by
      simp_rw [fun κ β ↦ fderiv_euclid_expand (law.hardening κ β) U0.g g',
        Finset.mul_sum, Finset.sum_mul]
      have ha : ∀ κ : Fin M, (∑ β : Fin M, ∑ α : Fin M, 𝒟.CapGamma κ *
          (fderiv ℝ (law.hardening κ β) U0.g (EuclideanSpace.single α 1) * g' α) *
            law.slipRate β U0.F U0.P U0.g) =
          ∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
            fderiv ℝ (law.hardening κ β) U0.g (EuclideanSpace.single α 1) *
              law.slipRate β U0.F U0.P U0.g * g' α :=
        fun _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          by ring)
      simp_rw [ha]; rw [Finset.sum_comm]
    have hrg_Gam : (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U0.g *
          fderiv ℝ (fun g1 ↦ law.slipRate β U0.F U0.P g1) U0.g g') =
        ∑ α : Fin M, (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U0.g *
          fderiv ℝ (fun g1 ↦ law.slipRate β U0.F U0.P g1) U0.g (EuclideanSpace.single α 1)) *
          g' α := by
      simp_rw [fun β ↦ fderiv_euclid_expand (fun g1 ↦ law.slipRate β U0.F U0.P g1) U0.g g',
        Finset.mul_sum]
      have ha : ∀ κ : Fin M, (∑ β : Fin M, ∑ α : Fin M, 𝒟.CapGamma κ * law.hardening κ β U0.g *
          (fderiv ℝ (fun g1 ↦ law.slipRate β U0.F U0.P g1) U0.g (EuclideanSpace.single α 1) *
            g' α)) =
          ∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U0.g *
            fderiv ℝ (fun g1 ↦ law.slipRate β U0.F U0.P g1) U0.g (EuclideanSpace.single α 1) *
            g' α :=
        fun _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          by ring)
      simp_rw [ha]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ sum2_mul_right _ _ _ _
    have hpotg : ⟪shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U0.g • (U0.g - UBar.g x t), g'⟫_ℝ =
        ∑ α : Fin M, shiftedPowerScale W.ag W.bg W.p (UBar.g x t) U0.g *
          (U0.g α - UBar.g x t α) * g' α := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [star_trivial]; ring
    have hsplit_N : (∑ i : Fin 3, ∑ j : Fin 3,
          (fderiv ℝ (fun F1 ↦ law.stressN F1 U0.P i j) U0.F F' +
            fderiv ℝ (fun P1 ↦ law.stressN U0.F P1 i j) U0.P P') * 𝒟.gradGamma i j) =
        (∑ i : Fin 3, ∑ j : Fin 3,
          fderiv ℝ (fun F1 ↦ law.stressN F1 U0.P i j) U0.F F' * 𝒟.gradGamma i j) +
        (∑ k : Fin 3, ∑ l : Fin 3,
          fderiv ℝ (fun P1 ↦ law.stressN U0.F P1 k l) U0.P P' * 𝒟.gradGamma k l) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have hsplit_Pi : (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          ((fderiv ℝ (fun F1 ↦ law.slipRate α F1 U0.P U0.g) U0.F F' +
              fderiv ℝ (fun P1 ↦ law.slipRate α U0.F P1 U0.g) U0.P P' +
              fderiv ℝ (fun g1 ↦ law.slipRate α U0.F U0.P g1) U0.g g') *
            law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j +
            law.slipRate α U0.F U0.P U0.g * law.slipDir α i *
              ∑ k : Fin 3, law.slipNormal α k * P' k j)) =
        (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
          fderiv ℝ (fun F1 ↦ law.slipRate α F1 U0.P U0.g) U0.F F' *
            law.slipDir α r * ∑ k : Fin 3, law.slipNormal α k * U0.P k s) +
        (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
          fderiv ℝ (fun P1 ↦ law.slipRate α U0.F P1 U0.g) U0.P P' *
            law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U0.P k j) +
        (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
          fderiv ℝ (fun g1 ↦ law.slipRate κ U0.F U0.P g1) U0.g g' *
            law.slipDir κ i * ∑ k : Fin 3, law.slipNormal κ k * U0.P k j) +
        (∑ i : Fin 3, ∑ s0 : Fin 3, 𝒟.Pi i s0 * ∑ α : Fin M,
          law.slipRate α U0.F U0.P U0.g * law.slipDir α i *
            ∑ r0 : Fin 3, law.slipNormal α r0 * P' r0 s0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← mul_add, ← mul_add, ← mul_add]
      congr 1; simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsplit_Gam : (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α *
          (fderiv ℝ (law.hardening α β) U0.g g' * law.slipRate β U0.F U0.P U0.g +
            law.hardening α β U0.g *
              (fderiv ℝ (fun F1 ↦ law.slipRate β F1 U0.P U0.g) U0.F F' +
                fderiv ℝ (fun P1 ↦ law.slipRate β U0.F P1 U0.g) U0.P P' +
                fderiv ℝ (fun g1 ↦ law.slipRate β U0.F U0.P g1) U0.g g'))) =
        (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
          fderiv ℝ (law.hardening κ β) U0.g g' * law.slipRate β U0.F U0.P U0.g) +
        (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U0.g *
          fderiv ℝ (fun F1 ↦ law.slipRate β F1 U0.P U0.g) U0.F F') +
        (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U0.g *
          fderiv ℝ (fun P1 ↦ law.slipRate β U0.F P1 U0.g) U0.P P') +
        (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β U0.g *
          fderiv ℝ (fun g1 ↦ law.slipRate β U0.F U0.P g1) U0.g g') := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    erw [hsplit_N, hsplit_Pi, hsplit_Gam, hpotg]
    erw [hNF_sum, hNP_sum, hPiP_sum, hrF_Pi, hrP_Pi, hrg_Pi, hrF_Gam, hrP_Gam, hhg_Gam, hrg_Gam]
    simp only [sub_mul, add_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    have hc1 : (∑ i : Fin 3, y' i * 𝒟.dtXi i) = ∑ i : Fin 3, 𝒟.dtXi i * y' i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hc2 : (∑ i : Fin 3, y' i * 𝒟.divPhi i) = ∑ i : Fin 3, 𝒟.divPhi i * y' i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hc3 : (∑ i : Fin 3, law.rho0 x * v' i * 𝒟.dtGamma i) =
        ∑ i : Fin 3, law.rho0 x * 𝒟.dtGamma i * v' i :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hc5 : (∑ r0 : Fin 3, ∑ s0 : Fin 3, 𝒟.dtPi r0 s0 * P' r0 s0) =
        ∑ i : Fin 3, ∑ j : Fin 3, P' i j * 𝒟.dtPi i j :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hc6 : (∑ α : Fin M, 𝒟.dtCapGamma α * g' α) = ∑ α : Fin M, g' α * 𝒟.dtCapGamma α :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hc1, hc2, hc3, hc5, hc6]; ring

private lemma continuousAt_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {a : ℝ}
    (hf : ∀ i, ContinuousAt (f i) a) : ContinuousAt (fun x ↦ ∑ i : ι, f i x) a := by
  classical
  have hgen : ∀ s : Finset ι, (∀ i ∈ s, ContinuousAt (f i) a) →
      ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; exact continuousAt_const
    | @insert b s hb ih =>
      intro hs; simp_rw [Finset.sum_insert hb]
      exact (hs b (Finset.mem_insert_self b s)).add
        (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  exact hgen Finset.univ fun i _ ↦ hf i

private lemma continuousAt_rateDependentJetPairing {M : ℕ}
    (law : RateDependentConstitutiveLaw M) (δ𝒟 : RateDependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3))
    {y : ℝ → EuclideanSpace ℝ (Fin 3)} (hy : ContinuousAt y 0)
    {v : ℝ → EuclideanSpace ℝ (Fin 3)} (hv : ContinuousAt v 0)
    {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hF : ContinuousAt F 0)
    {P : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hP : ContinuousAt P 0)
    {g : ℝ → EuclideanSpace ℝ (Fin M)} (hg : ContinuousAt g 0)
    (hN : ContinuousAt
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ law.stressN q.1 q.2)
      (F 0, P 0))
    (hr : ∀ α : Fin M, ContinuousAt
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin M) ↦
        law.slipRate α q.1 q.2.1 q.2.2)
      (F 0, P 0, g 0))
    (hh : ∀ α β : Fin M, ContinuousAt (law.hardening α β) (g 0)) :
    ContinuousAt
      (fun ε : ℝ ↦ rateDependentJetPairing law ⟨y ε, v ε, F ε, P ε, g ε⟩ δ𝒟 x) 0 := by
  simp_rw [rateDependentJetPairing_apply]
  have hy_i : ∀ i : Fin 3, ContinuousAt (fun ε ↦ y ε i) 0 := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt.comp hy
  have hv_i : ∀ i : Fin 3, ContinuousAt (fun ε ↦ v ε i) 0 := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt.comp hv
  have hF_ij : ∀ i j : Fin 3, ContinuousAt (fun ε ↦ F ε i j) 0 := fun i j ↦
    (continuous_matEntry i j).continuousAt.comp hF
  have hP_ij : ∀ i j : Fin 3, ContinuousAt (fun ε ↦ P ε i j) 0 := fun i j ↦
    (continuous_matEntry i j).continuousAt.comp hP
  have hg_a : ∀ α : Fin M, ContinuousAt (fun ε ↦ g ε α) 0 := fun α ↦
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.continuousAt.comp hg
  have hN_ij : ∀ i j : Fin 3, ContinuousAt (fun ε ↦ law.stressN (F ε) (P ε) i j) 0 := fun i j ↦
    (continuous_matEntry i j).continuousAt.comp
      (ContinuousAt.comp (f := fun ε ↦ (F ε, P ε)) hN (hF.prodMk hP))
  have hr_a : ∀ α : Fin M, ContinuousAt (fun ε ↦ law.slipRate α (F ε) (P ε) (g ε)) 0 := fun α ↦
    ContinuousAt.comp (f := fun ε ↦ (F ε, P ε, g ε)) (hr α) (hF.prodMk (hP.prodMk hg))
  have hh_ab : ∀ α β : Fin M, ContinuousAt (fun ε ↦ law.hardening α β (g ε)) 0 := fun α β ↦
    (hh α β).comp hg
  have hc1 : ContinuousAt (fun ε ↦ ∑ i : Fin 3, -law.rho0 x * v ε i * δ𝒟.dtGamma i) 0 :=
    continuousAt_sum_univ fun i ↦
      (continuousAt_const.mul (hv_i i)).mul continuousAt_const
  have hc2 : ContinuousAt (fun ε ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      law.stressN (F ε) (P ε) i j * δ𝒟.gradGamma i j) 0 :=
    continuousAt_sum_univ fun i ↦ continuousAt_sum_univ fun j ↦
      (hN_ij i j).mul continuousAt_const
  have hc3 : ContinuousAt (fun ε ↦ ∑ i : Fin 3, ∑ j : Fin 3, P ε i j * δ𝒟.dtPi i j) 0 :=
    continuousAt_sum_univ fun i ↦ continuousAt_sum_univ fun j ↦
      (hP_ij i j).mul continuousAt_const
  have hc4 : ContinuousAt (fun ε ↦ ∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Pi i j *
      ∑ α : Fin M, law.slipRate α (F ε) (P ε) (g ε) * law.slipDir α i *
        ∑ k : Fin 3, law.slipNormal α k * P ε k j) 0 :=
    continuousAt_sum_univ fun i ↦ continuousAt_sum_univ fun j ↦
      continuousAt_const.mul (continuousAt_sum_univ fun α ↦
        ((hr_a α).mul continuousAt_const).mul
          (continuousAt_sum_univ fun k ↦ continuousAt_const.mul (hP_ij k j)))
  have hc5 : ContinuousAt (fun ε ↦ (∑ α : Fin M, g ε α * δ𝒟.dtCapGamma α) +
      (∑ α : Fin M, ∑ β : Fin M,
        δ𝒟.CapGamma α * law.hardening α β (g ε) * law.slipRate β (F ε) (P ε) (g ε)) +
      (∑ i : Fin 3, y ε i * δ𝒟.dtXi i) + (∑ i : Fin 3, δ𝒟.xi i * v ε i) +
      (∑ i : Fin 3, y ε i * δ𝒟.divPhi i) + (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Phi i j * F ε i j)) 0 :=
    (((((continuousAt_sum_univ fun α ↦ (hg_a α).mul continuousAt_const).add
      (continuousAt_sum_univ fun α ↦ continuousAt_sum_univ fun β ↦
        (continuousAt_const.mul (hh_ab α β)).mul (hr_a β))).add
      (continuousAt_sum_univ fun i ↦ (hy_i i).mul continuousAt_const)).add
      (continuousAt_sum_univ fun i ↦ continuousAt_const.mul (hv_i i))).add
      (continuousAt_sum_univ fun i ↦ (hy_i i).mul continuousAt_const)).add
      (continuousAt_sum_univ fun i ↦ continuousAt_sum_univ fun j ↦
        continuousAt_const.mul (hF_ij i j))
  exact (((hc1.add hc2).sub hc3).sub hc4).sub hc5

/-- Pointwise first-variation chain-rule theorem for rate-dependent single-crystal plasticity:
when `uDtP` satisfies `IsRateDependentDtPStationary law W UBar (uDtP 𝒟 x t) 𝒟 x t` and is
differentiable in the five primal components along `𝒟 + ε • δ𝒟` at `ε = 0`, the directional
derivative of $\mathcal{L}_H(U^{(H)}(\mathcal{D} + \varepsilon \delta\mathcal{D}), \mathcal{D} +
\varepsilon \delta\mathcal{D}, x, t)$ at $\varepsilon = 0$ equals `rateDependentJetPairing`. -/
theorem deriv_rateDependentLagrangian_along_jet {M : ℕ}
    (law : RateDependentConstitutiveLaw M) (W : RateDependentWeights)
    (UBar : RateDependentPrimalField M)
    (uDtP : RateDependentDualJet M → EuclideanSpace ℝ (Fin 3) → ℝ → RateDependentPrimalPoint M)
    (𝒟 δ𝒟 : RateDependentDualJet M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hp : 2 < W.p)
    (hDtP : IsRateDependentDtPStationary law W UBar (uDtP 𝒟 x t) 𝒟 x t)
    (hN : DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ law.stressN q.1 q.2)
      ((uDtP 𝒟 x t).F, (uDtP 𝒟 x t).P))
    (hr : ∀ α : Fin M, DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin M) ↦
        law.slipRate α q.1 q.2.1 q.2.2)
      ((uDtP 𝒟 x t).F, (uDtP 𝒟 x t).P, (uDtP 𝒟 x t).g))
    (hh : ∀ κ β : Fin M, DifferentiableAt ℝ (law.hardening κ β) (uDtP 𝒟 x t).g)
    (hy_diff : DifferentiableAt ℝ (fun ε : ℝ ↦ (uDtP (𝒟 + ε • δ𝒟) x t).y) 0)
    (hv_diff : DifferentiableAt ℝ (fun ε : ℝ ↦ (uDtP (𝒟 + ε • δ𝒟) x t).v) 0)
    (hF_diff : DifferentiableAt ℝ (fun ε : ℝ ↦ (uDtP (𝒟 + ε • δ𝒟) x t).F) 0)
    (hP_diff : DifferentiableAt ℝ (fun ε : ℝ ↦ (uDtP (𝒟 + ε • δ𝒟) x t).P) 0)
    (hg_diff : DifferentiableAt ℝ (fun ε : ℝ ↦ (uDtP (𝒟 + ε • δ𝒟) x t).g) 0) :
    deriv (fun ε : ℝ ↦
      rateDependentLagrangian law W UBar (uDtP (𝒟 + ε • δ𝒟) x t) (𝒟 + ε • δ𝒟) x t) 0 =
      rateDependentJetPairing law (uDtP 𝒟 x t) δ𝒟 x := by
  have h0 : 𝒟 + (0 : ℝ) • δ𝒟 = 𝒟 := by ext i j <;> simp
  set y : ℝ → EuclideanSpace ℝ (Fin 3) := fun ε ↦ (uDtP (𝒟 + ε • δ𝒟) x t).y
  set v : ℝ → EuclideanSpace ℝ (Fin 3) := fun ε ↦ (uDtP (𝒟 + ε • δ𝒟) x t).v
  set F : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ε ↦ (uDtP (𝒟 + ε • δ𝒟) x t).F
  set P : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ε ↦ (uDtP (𝒟 + ε • δ𝒟) x t).P
  set g : ℝ → EuclideanSpace ℝ (Fin M) := fun ε ↦ (uDtP (𝒟 + ε • δ𝒟) x t).g
  have hy0 : y 0 = (uDtP 𝒟 x t).y := congrArg (fun J ↦ (uDtP J x t).y) h0
  have hv0 : v 0 = (uDtP 𝒟 x t).v := congrArg (fun J ↦ (uDtP J x t).v) h0
  have hF0 : F 0 = (uDtP 𝒟 x t).F := congrArg (fun J ↦ (uDtP J x t).F) h0
  have hP0 : P 0 = (uDtP 𝒟 x t).P := congrArg (fun J ↦ (uDtP J x t).P) h0
  have hg0 : g 0 = (uDtP 𝒟 x t).g := congrArg (fun J ↦ (uDtP J x t).g) h0
  have hU0 : (⟨y 0, v 0, F 0, P 0, g 0⟩ : RateDependentPrimalPoint M) = uDtP 𝒟 x t := by
    ext i j <;> simp [hy0, hv0, hF0, hP0, hg0]
  have hN0 : DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ law.stressN q.1 q.2)
      (F 0, P 0) := by rwa [hF0, hP0]
  have hr0 : ∀ α : Fin M, DifferentiableAt ℝ
      (fun q : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ × EuclideanSpace ℝ (Fin M) ↦
        law.slipRate α q.1 q.2.1 q.2.2)
      (F 0, P 0, g 0) := fun α ↦ by rw [hF0, hP0, hg0]; exact hr α
  have hh0 : ∀ α β : Fin M, DifferentiableAt ℝ (law.hardening α β) (g 0) := fun α β ↦ by
    rw [hg0]; exact hh α β
  have hcurve := hasDerivAt_rdLagrangian_curve law W UBar 𝒟 x t hp
    hy_diff.hasDerivAt hv_diff.hasDerivAt hF_diff.hasDerivAt hP_diff.hasDerivAt hg_diff.hasDerivAt
    hN0 hr0 hh0
  change HasDerivAt (fun ε ↦ rateDependentLagrangian law W UBar (uDtP (𝒟 + ε • δ𝒟) x t) 𝒟 x t)
    _ 0 at hcurve
  rw [show (⟨y 0, v 0, F 0, P 0, g 0⟩ : RateDependentPrimalPoint M) = uDtP 𝒟 x t from hU0] at hcurve
  obtain ⟨hsy, hsv, hsF, hsP, hsg⟩ :=
    (isRateDependentDtPStationary_iff law W UBar (uDtP 𝒟 x t) 𝒟 x t).mp hDtP
  have hpart1 : HasDerivAt (fun ε : ℝ ↦
      rateDependentLagrangian law W UBar (uDtP (𝒟 + ε • δ𝒟) x t) 𝒟 x t) 0 0 := by
    refine hcurve.congr_deriv ?_
    have hz1 : (∑ i : Fin 3,
        (-𝒟.dtXi i - 𝒟.divPhi i + W.ay * ((uDtP 𝒟 x t).y i - UBar.y x t i)) * deriv y 0 i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hsy i, zero_mul]
    have hz2 : (∑ i : Fin 3, (-law.rho0 x * 𝒟.dtGamma i - 𝒟.xi i +
        W.av * ((uDtP 𝒟 x t).v i - UBar.v x t i)) * deriv v 0 i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hsv i, zero_mul]
    have hz3 : (∑ r0 : Fin 3, ∑ s0 : Fin 3,
        ((∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun F1 ↦ law.stressN F1 (uDtP 𝒟 x t).P k l) (uDtP 𝒟 x t).F
              (Matrix.single r0 s0 1)) -
          (∑ r : Fin 3, ∑ s : Fin 3, 𝒟.Pi r s * ∑ α : Fin M,
            fderiv ℝ (fun F1 ↦ law.slipRate α F1 (uDtP 𝒟 x t).P (uDtP 𝒟 x t).g)
              (uDtP 𝒟 x t).F (Matrix.single r0 s0 1) * law.slipDir α r *
              ∑ k : Fin 3, law.slipNormal α k * (uDtP 𝒟 x t).P k s) -
          (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β (uDtP 𝒟 x t).g *
            fderiv ℝ (fun F1 ↦ law.slipRate β F1 (uDtP 𝒟 x t).P (uDtP 𝒟 x t).g)
              (uDtP 𝒟 x t).F (Matrix.single r0 s0 1)) -
          𝒟.Phi r0 s0 +
          shiftedPowerScale W.aF W.bF W.p (UBar.F x t) (uDtP 𝒟 x t).F *
            ((uDtP 𝒟 x t).F r0 s0 - UBar.F x t r0 s0)) * deriv F 0 r0 s0) = 0 :=
      Finset.sum_eq_zero fun r0 _ ↦ Finset.sum_eq_zero fun s0 _ ↦ by rw [hsF r0 s0, zero_mul]
    have hz4 : (∑ r0 : Fin 3, ∑ s0 : Fin 3,
        ((∑ k : Fin 3, ∑ l : Fin 3, 𝒟.gradGamma k l *
            fderiv ℝ (fun P1 ↦ law.stressN (uDtP 𝒟 x t).F P1 k l) (uDtP 𝒟 x t).P
              (Matrix.single r0 s0 1)) -
          𝒟.dtPi r0 s0 -
          (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ α : Fin M,
            fderiv ℝ (fun P1 ↦ law.slipRate α (uDtP 𝒟 x t).F P1 (uDtP 𝒟 x t).g)
              (uDtP 𝒟 x t).P (Matrix.single r0 s0 1) * law.slipDir α i *
              ∑ k : Fin 3, law.slipNormal α k * (uDtP 𝒟 x t).P k j) -
          (∑ i : Fin 3, 𝒟.Pi i s0 * ∑ α : Fin M,
            law.slipRate α (uDtP 𝒟 x t).F (uDtP 𝒟 x t).P (uDtP 𝒟 x t).g *
              law.slipDir α i * law.slipNormal α r0) -
          (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β (uDtP 𝒟 x t).g *
            fderiv ℝ (fun P1 ↦ law.slipRate β (uDtP 𝒟 x t).F P1 (uDtP 𝒟 x t).g)
              (uDtP 𝒟 x t).P (Matrix.single r0 s0 1)) +
          shiftedPowerScale W.aP W.bP W.p (UBar.P x t) (uDtP 𝒟 x t).P *
            ((uDtP 𝒟 x t).P r0 s0 - UBar.P x t r0 s0)) * deriv P 0 r0 s0) = 0 :=
      Finset.sum_eq_zero fun r0 _ ↦ Finset.sum_eq_zero fun s0 _ ↦ by rw [hsP r0 s0, zero_mul]
    have hz5 : (∑ α : Fin M,
        (-(∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j * ∑ κ : Fin M,
            fderiv ℝ (fun g1 ↦ law.slipRate κ (uDtP 𝒟 x t).F (uDtP 𝒟 x t).P g1)
              (uDtP 𝒟 x t).g (EuclideanSpace.single α 1) * law.slipDir κ i *
              ∑ k : Fin 3, law.slipNormal κ k * (uDtP 𝒟 x t).P k j) -
          𝒟.dtCapGamma α -
          (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ *
            fderiv ℝ (fun g1 ↦ law.hardening κ β g1) (uDtP 𝒟 x t).g
              (EuclideanSpace.single α 1) *
              law.slipRate β (uDtP 𝒟 x t).F (uDtP 𝒟 x t).P (uDtP 𝒟 x t).g) -
          (∑ κ : Fin M, ∑ β : Fin M, 𝒟.CapGamma κ * law.hardening κ β (uDtP 𝒟 x t).g *
            fderiv ℝ (fun g1 ↦ law.slipRate β (uDtP 𝒟 x t).F (uDtP 𝒟 x t).P g1)
              (uDtP 𝒟 x t).g (EuclideanSpace.single α 1)) +
          shiftedPowerScale W.ag W.bg W.p (UBar.g x t) (uDtP 𝒟 x t).g *
            ((uDtP 𝒟 x t).g α - UBar.g x t α)) * deriv g 0 α) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by rw [hsg α, zero_mul]
    erw [hz1, hz2, hz3, hz4, hz5]; norm_num
  have hcont_pair : ContinuousAt
      (fun ε : ℝ ↦ rateDependentJetPairing law (uDtP (𝒟 + ε • δ𝒟) x t) δ𝒟 x) 0 :=
    continuousAt_rateDependentJetPairing law δ𝒟 x hy_diff.continuousAt hv_diff.continuousAt
      hF_diff.continuousAt hP_diff.continuousAt hg_diff.continuousAt hN0.continuousAt
      (fun α ↦ (hr0 α).continuousAt) (fun α β ↦ (hh0 α β).continuousAt)
  have hsum : HasDerivAt (fun ε : ℝ ↦
      rateDependentLagrangian law W UBar (uDtP (𝒟 + ε • δ𝒟) x t) (𝒟 + ε • δ𝒟) x t)
      (0 + rateDependentJetPairing law (uDtP (𝒟 + (0 : ℝ) • δ𝒟) x t) δ𝒟 x) 0 :=
    (hpart1.add (hasDerivAt_mul_of_continuousAt_zero hcont_pair)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦
        rateDependentLagrangian_add_smul_jet law W UBar (uDtP (𝒟 + ε • δ𝒟) x t) 𝒟 δ𝒟 ε x t)
  rw [hsum.deriv, zero_add, h0]

end DtPChainRule

end Papers.arxiv_2310_03201
