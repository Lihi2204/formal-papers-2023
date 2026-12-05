module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhoana P. Romero-Leiton, Idriss Sekkak,
   Julien Arino, Bouchra Nasri, "Mathematical modelling of the first HIV/ZIKV co-infection cases
   in Colombia and Brazil", arXiv:2309.12385 (v1), https://arxiv.org/abs/2309.12385v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12385.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Controlled Trajectory Well-Posedness and Positive Invariance (`Fin 8`, `Fin 3 → ℝ`)

Compactness and convexity of `ocpControlSet`, control-affine decomposition
`ocpField_eq_controlAffine`, joint `ContDiff` smoothness, running-cost `IntervalIntegrable` guard,
global Carathéodory well-posedness and positive invariance in `coinfOmega`, mosquito-total
conservation along `IsOCPSolution`, and formal refutation of fixed terminal reachability
(`X(T) = X_f` in `\label{model_ocp}`).

## Formalization Notes

* `\label{model_ocp}` (`Template3.tex:877`) prescribes a fixed terminal condition `X(T) = X_f`,
  whereas `\label{Prop_existence_OCP}` (`Template3.tex:907`) and `\label{Prop-OCP-2}` /
  Appendix A.8 (`Template3.tex:919, 1498`, `p_i(T) = 0`) use the free-terminal problem from
  `X(0) = X₀`. Moreover, `isOCPSolution_mosquito_sum_eq_div` shows `S_m(t) + I_m(t) = Λ_m / μ_m`
  is invariant when `S_m(0) + I_m(0) = Λ_m / μ_m`, making strictly interior states
  `X_f ∈ coinfOmega` unreachable (`exists_ocp_terminal_state_unreachable`).
-/

public section

namespace Papers.arxiv_2309_12385

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### 1. Control Box, Control-Affine Smoothness, and Trajectory Well-Posedness -/

private lemma ocpControlSet_eq_pi (η₁_max η₂_max η₃_max : ℝ) :
    ocpControlSet η₁_max η₂_max η₃_max =
      Set.pi Set.univ ![Icc 0 η₁_max, Icc 0 η₂_max, Icc 0 η₃_max] := by
  ext u
  simp only [ocpControlSet_def, mem_ofPred_eq, mem_univ_pi]
  exact ⟨fun h i ↦ by fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2],
    fun h ↦ ⟨h 0, h 1, h 2⟩⟩

/-- The pointwise control constraint box `ocpControlSet η₁_max η₂_max η₃_max` is compact in
`Fin 3 → ℝ` (`Template3.tex:887, 1472`). -/
theorem isCompact_ocpControlSet (η₁_max η₂_max η₃_max : ℝ) :
    IsCompact (ocpControlSet η₁_max η₂_max η₃_max) := by
  rw [ocpControlSet_eq_pi]
  exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc

/-- The pointwise control constraint box `ocpControlSet η₁_max η₂_max η₃_max` is convex in
`Fin 3 → ℝ` (`Template3.tex:887, 1472`). -/
theorem convex_ocpControlSet (η₁_max η₂_max η₃_max : ℝ) :
    Convex ℝ (ocpControlSet η₁_max η₂_max η₃_max) := by
  rw [ocpControlSet_eq_pi]
  exact convex_pi fun i _ ↦ by fin_cases i <;> exact convex_Icc _ _

/-- For nonnegative upper bounds `0 ≤ η_i^max`, the zero control vector belongs to
`ocpControlSet η₁_max η₂_max η₃_max`. -/
theorem zero_mem_ocpControlSet {η₁_max η₂_max η₃_max : ℝ}
    (h₁ : 0 ≤ η₁_max) (h₂ : 0 ≤ η₂_max) (h₃ : 0 ≤ η₃_max) :
    (0 : Fin 3 → ℝ) ∈ ocpControlSet η₁_max η₂_max η₃_max := by
  simp [h₁, h₂, h₃]

/-- Control-direction polynomial vector fields `F_k : EuclideanSpace ℝ (Fin 8) →
EuclideanSpace ℝ (Fin 8)` (`k : Fin 3`) decomposing `ocpField` into drift `coinfField` plus
`∑ k, η k • ocpControlDir ... k x`. -/
noncomputable def ocpControlDir (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m : ℝ)
    (k : Fin 3) (x : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  match k with
  | 0 => WithLp.toLp 2 ![
      β_m * x 7 * x 0, -β_m * x 7 * x 0, ω₁ * β_m * x 7 * x 2, -ω₁ * β_m * x 7 * x 2,
      0, 0, α_m * (x 1 + x 3) * x 6, -α_m * (x 1 + x 3) * x 6]
  | 1 => WithLp.toLp 2 ![
      0, 0, σ₁ * x 2, σ₂ * x 3, -(σ₁ * x 2 + σ₂ * x 3), 0, 0, 0]
  | 2 => WithLp.toLp 2 ![
      (β_z * x 1 + β_h * x 2) * x 0,
      -β_z * x 1 * x 0 + ω₂ * β_h * x 1 * x 2,
      -β_h * x 2 * x 0 + ω₁ * β_z * x 1 * x 2,
      -ω₁ * β_z * x 1 * x 2 - ω₂ * β_h * x 2 * x 1,
      0, 0, 0, 0]

private lemma contDiff_toLp_fin8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → Fin 8 → ℝ}
    (hf : ∀ i : Fin 8, ContDiff ℝ n (fun x ↦ f x i)) :
    ContDiff ℝ n (fun x ↦ WithLp.toLp 2 (f x)) :=
  (EuclideanSpace.equiv (Fin 8) ℝ).symm.contDiff.comp (contDiff_pi.mpr hf)

private lemma contDiff_coinfField
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m) := by
  have hproj : ∀ j : Fin 8, ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 8) ↦ x j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  change ContDiff ℝ n fun x ↦
    coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x
  simp only [coinfField_def]
  exact contDiff_toLp_fin8 fun i ↦ by fin_cases i <;> dsimp <;> fun_prop

/-- Continuity of the uncontrolled co-infection drift vector field `coinfField`. -/
theorem continuous_coinfField
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ) :
    Continuous (coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m) :=
  (contDiff_coinfField (n := ⊤)
    Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m).continuous

private lemma contDiff_ocpControlDir (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m : ℝ)
    {n : WithTop ℕ∞} (k : Fin 3) :
    ContDiff ℝ n (ocpControlDir β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m k) := by
  have hproj : ∀ j : Fin 8, ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 8) ↦ x j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  fin_cases k <;> exact contDiff_toLp_fin8 fun i ↦ by
    fin_cases i <;> dsimp [ocpControlDir] <;> fun_prop

/-- Continuity of each control-direction vector field `ocpControlDir ... k`. -/
theorem continuous_ocpControlDir (β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m : ℝ) (k : Fin 3) :
    Continuous (ocpControlDir β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m k) :=
  (contDiff_ocpControlDir (n := ⊤) β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m k).continuous

/-- Exact control-affine decomposition of `ocpField` into autonomous drift `coinfField` and linear
control directions `ocpControlDir`. -/
theorem ocpField_eq_controlAffine
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (η : Fin 3 → ℝ) :
    ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x η =
      coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x +
        ∑ k : Fin 3, η k • ocpControlDir β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m k x := by
  ext i
  rw [ocpField_def, coinfField_def]
  fin_cases i <;> simp [Fin.sum_univ_three, ocpControlDir] <;> ring

/-- Joint `C^n` smoothness of the uncurried controlled vector field `(x, η) ↦ ocpField ... x η`. -/
theorem contDiff_ocpField_uncurry
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 8) × (Fin 3 → ℝ) ↦
      ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 8) × (Fin 3 → ℝ) ↦
      ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m p.1 p.2) =
      fun p ↦ coinfField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m p.1 +
        ∑ k : Fin 3, p.2 k • ocpControlDir β_m β_z β_h σ₁ σ₂ ω₁ ω₂ α_m k p.1 := by
    ext1 p; exact ocpField_eq_controlAffine ..
  rw [heq]
  refine ((contDiff_coinfField _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).comp contDiff_fst).add ?_
  refine ContDiff.sum fun k _ ↦ ?_
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).contDiff.comp contDiff_snd).smul
    ((contDiff_ocpControlDir _ _ _ _ _ _ _ _ k).comp contDiff_fst))

/-- Joint `C^n` smoothness of the uncurried running cost `(x, η) ↦ ocpLagrangian ... x η`. -/
theorem contDiff_ocpLagrangian_uncurry
    (c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 8) × (Fin 3 → ℝ) ↦
      ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ p.1 p.2) := by
  have hx : ∀ j : Fin 8,
      ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 8) × (Fin 3 → ℝ) ↦ p.1 j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_fst
  have hu : ∀ k : Fin 3,
      ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 8) × (Fin 3 → ℝ) ↦ p.2 k) :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).contDiff.comp contDiff_snd
  have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3; have hx4 := hx 4; have hx7 := hx 7
  have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
  simp only [ocpLagrangian_def]
  fun_prop

private lemma norm_le_of_coord_le_fin8 {x : EuclideanSpace ℝ (Fin 8)} {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i : Fin 8, |x i| ≤ M) : ‖x‖ ≤ 3 * M := by
  rw [← sq_le_sq₀ (norm_nonneg x) (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hsq : ∑ i : Fin 8, (x i) ^ 2 ≤ ∑ _i : Fin 8, M ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
  have hsum : (∑ _i : Fin 8, M ^ 2) = 8 * M ^ 2 := by simp
  nlinarith

/-- Euclidean norm bound `‖x‖ ≤ 3 * max (Λ / μ) (Λ_m / μ_m)` for every state in the biological
region `coinfOmega Λ μ Λ_m μ_m`. -/
theorem norm_le_of_mem_coinfOmega {Λ μ Λ_m μ_m : ℝ} (hΛμ : 0 ≤ Λ / μ)
    {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ coinfOmega Λ μ Λ_m μ_m) :
    ‖x‖ ≤ 3 * max (Λ / μ) (Λ_m / μ_m) := by
  rw [mem_coinfOmega_iff] at hx
  set N := max (Λ / μ) (Λ_m / μ_m)
  refine norm_le_of_coord_le_fin8 (hΛμ.trans (le_max_left _ _)) fun i ↦ ?_
  rw [abs_of_nonneg (hx.1 i)]
  have h1 : Λ / μ ≤ N := le_max_left _ _
  have h2 : Λ_m / μ_m ≤ N := le_max_right _ _
  fin_cases i <;> dsimp <;>
    linarith [hx.1 0, hx.1 1, hx.1 2, hx.1 3, hx.1 4, hx.1 5, hx.1 6, hx.1 7, hx.2.1, hx.2.2]

private lemma isCompact_boxCube_fin8 (l u : ℝ) : IsCompact (ODE.boxCube (Fin 8) l u) := by
  refine isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 8) l u) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨3 * max |l| |u|, fun x hx ↦ norm_le_of_coord_le_fin8 (by positivity) fun i ↦ ?_⟩
  rw [abs_le]
  exact ⟨by linarith [(hx i).1, neg_abs_le l, le_max_left |l| |u|],
    by linarith [(hx i).2, le_abs_self u, le_max_right |l| |u|]⟩

private lemma exists_lipschitz_ocpField_on_boxCube
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      η₁_max η₂_max η₃_max l r : ℝ) :
    ∃ L ≥ 0, ∀ x ∈ ODE.boxCube (Fin 8) l r, ∀ y ∈ ODE.boxCube (Fin 8) l r,
      ∀ u ∈ ocpControlSet η₁_max η₂_max η₃_max,
        ‖ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m x u -
          ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m y u‖ ≤
          L * ‖x - y‖ := by
  let F := ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
  have hcd2 : ContDiff ℝ (2 : WithTop ℕ∞)
      (Function.uncurry fun (p : EuclideanSpace ℝ (Fin 8) × (Fin 3 → ℝ)) y ↦ F y p.2) :=
    (contDiff_ocpField_uncurry (n := 2)
      Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m).comp
      (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have hcont_fd : Continuous
      (fun p : EuclideanSpace ℝ (Fin 8) × (Fin 3 → ℝ) ↦ fderiv ℝ (fun y ↦ F y p.2) p.1) :=
    contDiff_zero.mp (ContDiff.fderiv hcd2 (contDiff_fst (n := 0)) (by decide))
  obtain ⟨L₀, hL₀⟩ := ((isCompact_boxCube_fin8 l r).prod
    (isCompact_ocpControlSet η₁_max η₂_max η₃_max)).exists_bound_of_continuousOn
    hcont_fd.continuousOn
  refine ⟨max L₀ 0, le_max_right _ _, fun x hx y hy u hu ↦ ?_⟩
  have hdiff : ∀ z, DifferentiableAt ℝ (fun w ↦ F w u) z := fun z ↦
    ((contDiff_ocpField_uncurry (n := 1)
      Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m).comp
      (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero z
  exact (ODE.convex_boxCube (Fin 8) l r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdiff z)
    (fun z hz ↦ (hL₀ (z, u) ⟨hz, hu⟩).trans (le_max_left L₀ 0)) hy hx

private lemma isCaratheodoryLipschitzOn_clamped_ocpField
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      T η₁_max η₂_max η₃_max : ℝ) {l r : ℝ} (hlr : l ≤ r) (hT : 0 ≤ T)
    {η : ℝ → Fin 3 → ℝ} (hη : IsAdmissibleControl T η₁_max η₂_max η₃_max η) :
    ∃ L ≥ 0, ODE.IsCaratheodoryLipschitzOn
      (fun t x ↦ ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
        (ODE.clampCube hlr x) (η t))
      0 T (fun _ ↦ L) := by
  obtain ⟨hη_meas, hη_mem⟩ := isAdmissibleControl_iff.mp hη
  let F := ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
  obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_ocpField_on_boxCube
    Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m η₁_max η₂_max η₃_max l r
  have hF_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 8) × (Fin 3 → ℝ) ↦ F p.1 p.2) :=
    (contDiff_ocpField_uncurry (n := ⊤)
      Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m).continuous
  have hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ F (ODE.clampCube hlr x) (η t))
      (volume.restrict (Icc 0 T)) := fun x ↦
    (hF_cont.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable hη_meas
  have hF0_cont : Continuous (fun u : Fin 3 → ℝ ↦ F (ODE.clampCube hlr 0) u) :=
    hF_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M₀, hM₀⟩ := (isCompact_ocpControlSet η₁_max η₂_max η₃_max).exists_bound_of_continuousOn
    hF0_cont.continuousOn
  have h0_int : IntegrableOn (fun t ↦ F (ODE.clampCube hlr 0) (η t)) (Icc 0 T) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max M₀ 0)).mono' (hmeas 0)
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦
        (hM₀ (η t) (hη_mem t ht)).trans (le_max_left M₀ 0))
  refine ⟨L, hL0, hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hL0, hmeas, h0_int,
    (ae_restrict_mem measurableSet_Icc).mono fun t ht x y ↦ ?_⟩
  calc ‖F (ODE.clampCube hlr x) (η t) - F (ODE.clampCube hlr y) (η t)‖
    _ ≤ L * ‖ODE.clampCube hlr x - ODE.clampCube hlr y‖ :=
        hLip _ (ODE.clampCube_mem_boxCube hlr x) _ (ODE.clampCube_mem_boxCube hlr y) _ (hη_mem t ht)
    _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_left
        (by simpa [dist_eq_norm] using (ODE.lipschitzWith_one_clampCube hlr).dist_le_mul x y) hL0

private lemma hasDerivAt_max_zero_sq (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · refine (by rw [max_eq_right hr.le, mul_zero]; exact hasDerivAt_const r 0 :
        HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2 * max r 0) r).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with s hs; rw [max_eq_right hs.le, sq, zero_mul]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    simp only [max_self, sq, mul_zero, smul_zero, sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (le_max_right s 0) (le_max_right s 0))]
    have hmax : max s (0 : ℝ) ≤ |s| := max_le (le_abs_self s) (abs_nonneg s)
    nlinarith [le_max_right s (0 : ℝ), abs_nonneg s]
  · refine ((hasDerivAt_pow 2 r).congr_deriv (by
        rw [max_eq_left hr.le]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs; rw [max_eq_left hs.le]

private lemma nonpos_of_ac_ae_deriv_nonpos {g g' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg_ac : AbsolutelyContinuousOnInterval g 0 T) (hg0 : g 0 ≤ 0)
    (hgd : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt g (g' s) s ∧ (0 < g s → g' s ≤ 0)) :
    ∀ t ∈ Icc 0 T, g t ≤ 0 := by
  have hlip_max : LipschitzWith 1 (fun s : ℝ ↦ max s 0) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
        simp only [max_eq_left, max_eq_right, ha, hb, sub_self, sub_zero, zero_sub,
          abs_zero, abs_neg] <;>
        cases abs_cases (a - b) <;> cases abs_cases a <;> cases abs_cases b <;> linarith
  let m : ℝ → ℝ := fun s ↦ max (g s) 0
  let E : ℝ → ℝ := fun s ↦ (m s) ^ 2
  have hm_ac : AbsolutelyContinuousOnInterval m 0 T :=
    hlip_max.comp_absolutelyContinuousOnInterval hg_ac
  have hE_ac : AbsolutelyContinuousOnInterval E 0 T :=
    (hm_ac.mul hm_ac).congr fun s _ ↦ (sq (m s)).symm
  intro t ht
  have hE_t : AbsolutelyContinuousOnInterval E 0 t :=
    hE_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hd_E : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt E (2 * max (g s) 0 * g' s) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hgd] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    exact (hasDerivAt_max_zero_sq (g s)).comp s (hs ⟨hst.1.le, hst.2.trans ht.2⟩).1
  have hftc := hE_t.integral_eq_sub_of_ae_hasDerivAt hd_E
  have hint_le : (∫ s in (0 : ℝ)..t, 2 * max (g s) 0 * g' s) ≤ 0 := by
    refine (intervalIntegral.integral_mono_ae_restrict ht.1
      (hE_t.intervalIntegrable_of_ae_hasDerivAt hd_E)
      (intervalIntegrable_const (c := (0 : ℝ))) ?_).trans_eq intervalIntegral.integral_zero
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hgd]
      with s hs
    rcases lt_or_ge 0 (g s) with hpos | hle
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [le_max_right (g s) 0]) (hs.2 hpos)
    · rw [max_eq_right hle]; ring_nf; exact le_rfl
  have hE0 : E 0 = 0 := by simp [E, m, max_eq_right hg0]
  have hEt_eq : (max (g t) 0) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact max_eq_right_iff.mp (sq_eq_zero_iff.mp hEt_eq)

private lemma ocpField_inward_nonneg
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ}
    (hΛ : 0 < Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hβ_h : 0 ≤ β_h)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hδ_z : 0 ≤ δ_z)
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hε : 0 ≤ ε) (hΛ_m : 0 < Λ_m) (hα_m : 0 ≤ α_m)
    {z : EuclideanSpace ℝ (Fin 8)} (hz : ∀ j : Fin 8, 0 ≤ z j)
    {u : Fin 3 → ℝ} (hu0 : u 0 ≤ 1) (hu1 : u 1 ≤ 1) (hu2 : u 2 ≤ 1)
    (i : Fin 8) (hzi : z i = 0) :
    0 ≤ ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m z u i := by
  have h10 : 0 ≤ 1 - u 0 := sub_nonneg.mpr hu0
  have h11 : 0 ≤ 1 - u 1 := sub_nonneg.mpr hu1
  have h12 : 0 ≤ 1 - u 2 := sub_nonneg.mpr hu2
  have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2; have hz3 := hz 3
  have hz6 := hz 6; have hz7 := hz 7
  fin_cases i <;> dsimp at hzi ⊢
  · simp [ocpField_apply_zero, hzi, hΛ.le]
  · simp only [ocpField_apply_one, hzi, mul_zero, zero_mul, add_zero, sub_zero]; positivity
  · simp [ocpField_apply_two, hzi]
  · simp only [ocpField_apply_three, hzi, mul_zero, sub_zero]; positivity
  · simp only [ocpField_apply_four, hzi, mul_zero, sub_zero]; positivity
  · simp only [ocpField_apply_five, hzi, mul_zero, sub_zero]; positivity
  · simp [ocpField_apply_six, hzi, hΛ_m.le]
  · simp only [ocpField_apply_seven, hzi, mul_zero, sub_zero]; positivity

private lemma ocpField_human_sum_eq
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (z : EuclideanSpace ℝ (Fin 8)) (u : Fin 3 → ℝ) :
    let v := ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m z u
    v 0 + v 1 + v 2 + v 3 + v 4 + v 5 =
      Λ - μ * (z 0 + z 1 + z 2 + z 3 + z 4 + z 5) - μ_z * z 1 - μ_hz * z 3 - μ_h * z 4 := by
  simp only [ocpField_apply_zero, ocpField_apply_one, ocpField_apply_two, ocpField_apply_three,
    ocpField_apply_four, ocpField_apply_five]
  ring

private lemma ocpField_mosquito_sum_eq
    (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m : ℝ)
    (z : EuclideanSpace ℝ (Fin 8)) (u : Fin 3 → ℝ) :
    let v := ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m z u
    v 6 + v 7 = Λ_m - μ_m * (z 6 + z 7) := by
  simp only [ocpField_apply_six, ocpField_apply_seven]
  ring

/-- Interval integrability of `ocpLagrangian` along any continuous trajectory `X` and admissible
control `η` on `[0, T]` (`0 ≤ T`), guarding `ocpCost` against Bochner integral totalization. -/
theorem intervalIntegrable_ocpLagrangian
    (c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ : ℝ) {T η₁_max η₂_max η₃_max : ℝ} (hT : 0 ≤ T)
    {X : ℝ → EuclideanSpace ℝ (Fin 8)} (hX : ContinuousOn X (Icc 0 T))
    {η : ℝ → Fin 3 → ℝ} (hη : IsAdmissibleControl T η₁_max η₂_max η₃_max η) :
    IntervalIntegrable
      (fun t ↦ ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X t) (η t)) volume 0 T := by
  obtain ⟨hη_meas, hη_mem⟩ := isAdmissibleControl_iff.mp hη
  have hx_i : ∀ i : Fin 8, ContinuousOn (fun t ↦ X t i) (Icc 0 T) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hX
  have hstate_cont : ContinuousOn
      (fun t ↦ c₁ * X t 1 + c₂ * X t 2 + c₃ * X t 3 + c₄ * X t 7 + c₅ * X t 4) (Icc 0 T) := by
    have h1 := hx_i 1; have h2 := hx_i 2; have h3 := hx_i 3; have h4 := hx_i 4; have h7 := hx_i 7
    fun_prop
  have hsq_int : ∀ (k : Fin 3) (d : ℝ),
      IntervalIntegrable (fun t ↦ d * (η t k) ^ 2 / 2) volume 0 T := fun k d ↦ by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    obtain ⟨C, hC⟩ := (isCompact_ocpControlSet η₁_max η₂_max η₃_max).isBounded.subset_closedBall 0
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
      (C := |d| * (max C 0) ^ 2 / 2)).mono'
      ((((continuous_const.mul ((continuous_pow 2).comp (continuous_apply k))).div_const
        2).comp_aestronglyMeasurable hη_meas)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hnorm_le : |η t k| ≤ max C 0 := (norm_le_pi_norm (η t) k).trans
      ((dist_zero_right (η t) ▸ mem_closedBall.mp (hC (hη_mem t ht))).trans (le_max_left C 0))
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, show |(2 : ℝ)| = 2 by norm_num]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2) (abs_nonneg d))
      zero_le_two
  exact ((((hstate_cont.intervalIntegrable_of_Icc hT).add (hsq_int 0 d₁)).add
    (hsq_int 1 d₂)).add (hsq_int 2 d₃)).congr fun t _ ↦ by simp [ocpLagrangian_def]

/-- **Global existence, uniqueness, `coinfOmega` positive invariance, and Lagrangian integrability**
for the controlled HIV/ZIKV system `\label{model_ocp}` under any Lebesgue-measurable admissible
control `η` on `[0, T]`. -/
theorem existsUnique_isOCPSolution
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      T η₁_max η₂_max η₃_max : ℝ}
    (hT : 0 ≤ T) (hη₁_le : η₁_max ≤ 1) (hη₂_le : η₂_max ≤ 1) (hη₃_le : η₃_max ≤ 1)
    (hΛ : 0 < Λ) (hβ_m : 0 ≤ β_m) (hβ_z : 0 ≤ β_z) (hβ_h : 0 ≤ β_h)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hμ : 0 < μ)
    (hμ_z : 0 ≤ μ_z) (hμ_h : 0 ≤ μ_h) (hμ_hz : 0 ≤ μ_hz) (hδ_z : 0 ≤ δ_z)
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hε : 0 ≤ ε)
    (hΛ_m : 0 < Λ_m) (hα_m : 0 ≤ α_m) (hμ_m : 0 < μ_m)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀ : X₀ ∈ coinfOmega Λ μ Λ_m μ_m)
    {η : ℝ → Fin 3 → ℝ} (hη : IsAdmissibleControl T η₁_max η₂_max η₃_max η) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 8),
      IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T X₀ η X ∧
      (∀ t ∈ Icc 0 T, X t ∈ coinfOmega Λ μ Λ_m μ_m) ∧
      (∀ c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ : ℝ,
        IntervalIntegrable
          (fun t ↦ ocpLagrangian c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ (X t) (η t)) volume 0 T) ∧
      ∀ Y : ℝ → EuclideanSpace ℝ (Fin 8),
        IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T X₀ η Y →
        EqOn Y X (Icc 0 T) := by
  obtain ⟨_, hη_mem⟩ := isAdmissibleControl_iff.mp hη
  let N_box : ℝ := max (Λ / μ) (Λ_m / μ_m)
  have hN_box : 0 ≤ N_box := le_trans (div_nonneg hΛ.le hμ.le) (le_max_left _ _)
  obtain ⟨L, _, hCar⟩ := isCaratheodoryLipschitzOn_clamped_ocpField
    Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
    T η₁_max η₂_max η₃_max hN_box hT hη
  let X : ℝ → EuclideanSpace ℝ (Fin 8) := hCar.forwardSol X₀
  have hX_ac : AbsolutelyContinuousOnInterval X 0 T :=
    hCar.absolutelyContinuousOnInterval_forwardSol X₀
  have hX0 : X 0 = X₀ := hCar.forwardSol_initial X₀
  have hX_ae := hCar.ae_hasDerivAt_forwardSol X₀
  let F := ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
  rw [mem_coinfOmega_iff] at hX₀
  have hXi_ac : ∀ i : Fin 8, AbsolutelyContinuousOnInterval (fun s ↦ X s i) 0 T := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval hX_ac
  have hX_nn : ∀ t ∈ Icc 0 T, ∀ i : Fin 8, 0 ≤ X t i := by
    intro t ht i
    have hnonpos := nonpos_of_ac_ae_deriv_nonpos hT (hXi_ac i).neg (by simp [hX0, hX₀.1 i]) (by
      filter_upwards [hX_ae, ae_restrict_mem measurableSet_Icc] with s hs hst
      refine ⟨((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hs).neg,
        fun hneg ↦ neg_nonpos.mpr ?_⟩
      simp only [Pi.neg_apply] at hneg
      have hzi : ODE.clampCube hN_box (X s) i = 0 :=
        ODE.clampCube_apply_eq_left_of_le hN_box (by linarith)
      have hmem_u := mem_ocpControlSet_iff.mp (hη_mem s hst)
      exact ocpField_inward_nonneg hΛ hβ_m hβ_z hβ_h hσ₁ hσ₂ hδ_z hω₁ hω₂ hε hΛ_m hα_m
        (fun j ↦ (ODE.clampCube_mem_boxCube hN_box (X s) j).1)
        (hmem_u.1.2.trans hη₁_le) (hmem_u.2.1.2.trans hη₂_le) (hmem_u.2.2.2.trans hη₃_le) i hzi)
    have hle := hnonpos t ht; simp only [Pi.neg_apply] at hle; linarith
  have hX_hum : ∀ t ∈ Icc 0 T, X t 0 + X t 1 + X t 2 + X t 3 + X t 4 + X t 5 ≤ Λ / μ := by
    have hgh_ac : AbsolutelyContinuousOnInterval
        (fun s ↦ X s 0 + X s 1 + X s 2 + X s 3 + X s 4 + X s 5 - Λ / μ) 0 T :=
      ((((((hXi_ac 0).add (hXi_ac 1)).add (hXi_ac 2)).add (hXi_ac 3)).add (hXi_ac 4)).add
        (hXi_ac 5)).sub (LipschitzWith.const (Λ / μ)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hnonpos := nonpos_of_ac_ae_deriv_nonpos hT hgh_ac (by linarith [hX0 ▸ hX₀.2.1]) (by
      filter_upwards [hX_ae, ae_restrict_mem measurableSet_Icc] with s hs hst
      let v := F (ODE.clampCube hN_box (X s)) (η s)
      have hdi : ∀ i : Fin 8, HasDerivAt (fun r ↦ X r i) (v i) s := fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hs
      refine ⟨((((((hdi 0).add (hdi 1)).add (hdi 2)).add (hdi 3)).add (hdi 4)).add
        (hdi 5)).sub_const (Λ / μ), fun hpos ↦ ?_⟩
      set z := ODE.clampCube hN_box (X s)
      have hz_nn : ∀ j : Fin 8, 0 ≤ z j := fun j ↦ (ODE.clampCube_mem_boxCube hN_box (X s) j).1
      have hz_sum : Λ / μ ≤ z 0 + z 1 + z 2 + z 3 + z 4 + z 5 := by
        by_cases hex : ∃ j : Fin 6, N_box ≤ X s ⟨j.1, by omega⟩
        · obtain ⟨j, hj⟩ := hex
          have hzj : z ⟨j.1, by omega⟩ = N_box := by
            simp [z, ODE.clampCube_apply, Set.projIcc_of_right_le hN_box hj]
          have hN_ge : Λ / μ ≤ N_box := le_max_left _ _
          fin_cases j <;> dsimp at hzj <;>
            linarith [hz_nn 0, hz_nn 1, hz_nn 2, hz_nn 3, hz_nn 4, hz_nn 5]
        · push Not at hex
          have hzeq : ∀ j : Fin 6, z ⟨j.1, by omega⟩ = X s ⟨j.1, by omega⟩ := fun j ↦ by
            simp [z, ODE.clampCube_apply, Set.projIcc_of_mem hN_box ⟨hX_nn s hst _, (hex j).le⟩]
          have h0 := hzeq 0; have h1 := hzeq 1; have h2 := hzeq 2
          have h3 := hzeq 3; have h4 := hzeq 4; have h5 := hzeq 5
          dsimp at h0 h1 h2 h3 h4 h5; linarith
      have hsum_eq := ocpField_human_sum_eq
        Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m z (η s)
      have hmul : Λ ≤ μ * (z 0 + z 1 + z 2 + z 3 + z 4 + z 5) :=
        (mul_div_cancel₀ Λ hμ.ne').symm.trans_le (mul_le_mul_of_nonneg_left hz_sum hμ.le)
      dsimp [v, F] at hsum_eq ⊢
      linarith [mul_nonneg hμ_z (hz_nn 1), mul_nonneg hμ_hz (hz_nn 3), mul_nonneg hμ_h (hz_nn 4)])
    exact fun t ht ↦ by linarith [hnonpos t ht]
  have hX_mosq : ∀ t ∈ Icc 0 T, X t 6 + X t 7 ≤ Λ_m / μ_m := by
    have hgm_ac : AbsolutelyContinuousOnInterval (fun s ↦ X s 6 + X s 7 - Λ_m / μ_m) 0 T :=
      ((hXi_ac 6).add (hXi_ac 7)).sub
        (LipschitzWith.const (Λ_m / μ_m)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hnonpos := nonpos_of_ac_ae_deriv_nonpos hT hgm_ac (by linarith [hX0 ▸ hX₀.2.2]) (by
      filter_upwards [hX_ae, ae_restrict_mem measurableSet_Icc] with s hs hst
      let v := F (ODE.clampCube hN_box (X s)) (η s)
      have hdi : ∀ i : Fin 8, HasDerivAt (fun r ↦ X r i) (v i) s := fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hs
      refine ⟨((hdi 6).add (hdi 7)).sub_const (Λ_m / μ_m), fun hpos ↦ ?_⟩
      set z := ODE.clampCube hN_box (X s)
      have hz_nn : ∀ j : Fin 8, 0 ≤ z j := fun j ↦ (ODE.clampCube_mem_boxCube hN_box (X s) j).1
      have hz_sum : Λ_m / μ_m ≤ z 6 + z 7 := by
        by_cases h6 : N_box ≤ X s 6
        · have hz6 : z 6 = N_box := by
            simp [z, ODE.clampCube_apply, Set.projIcc_of_right_le hN_box h6]
          linarith [le_max_right (Λ / μ) (Λ_m / μ_m), hz_nn 7]
        · by_cases h7 : N_box ≤ X s 7
          · have hz7 : z 7 = N_box := by
              simp [z, ODE.clampCube_apply, Set.projIcc_of_right_le hN_box h7]
            linarith [le_max_right (Λ / μ) (Λ_m / μ_m), hz_nn 6]
          · have hz6 : z 6 = X s 6 := by
              simp [z, ODE.clampCube_apply,
                Set.projIcc_of_mem hN_box ⟨hX_nn s hst 6, le_of_not_ge h6⟩]
            have hz7 : z 7 = X s 7 := by
              simp [z, ODE.clampCube_apply,
                Set.projIcc_of_mem hN_box ⟨hX_nn s hst 7, le_of_not_ge h7⟩]
            linarith
      have hsum_eq := ocpField_mosquito_sum_eq
        Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m z (η s)
      have hmul : Λ_m ≤ μ_m * (z 6 + z 7) :=
        (mul_div_cancel₀ Λ_m hμ_m.ne').symm.trans_le (mul_le_mul_of_nonneg_left hz_sum hμ_m.le)
      dsimp [v, F] at hsum_eq ⊢; linarith)
    exact fun t ht ↦ by linarith [hnonpos t ht]
  have hX_omega : ∀ t ∈ Icc 0 T, X t ∈ coinfOmega Λ μ Λ_m μ_m := fun t ht ↦
    mem_coinfOmega_iff.mpr ⟨hX_nn t ht, hX_hum t ht, hX_mosq t ht⟩
  have hX_box : ∀ t ∈ Icc 0 T, X t ∈ ODE.boxCube (Fin 8) 0 N_box := fun t ht i ↦ by
    refine ⟨hX_nn t ht i, ?_⟩
    have hnn := hX_nn t ht; have hhum := hX_hum t ht; have hmos := hX_mosq t ht
    have hm1 : Λ / μ ≤ N_box := le_max_left _ _
    have hm2 : Λ_m / μ_m ≤ N_box := le_max_right _ _
    fin_cases i <;> dsimp <;>
      linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7]
  have hX_int : ∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t, F (X s) (η s) := fun t ht ↦ by
    change hCar.forwardSol X₀ t = _
    rw [hCar.forwardSol_eq_add_intervalIntegral X₀ t ht]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [ODE.clampCube_eq_self hN_box (hX_box s ⟨hs.1, hs.2.trans ht.2⟩)]
  have hX_cont : ContinuousOn X (Icc 0 T) := uIcc_of_le hT ▸ hX_ac.continuousOn
  refine ⟨X, isOCPSolution_iff.mpr ⟨hX_ac, hX0, hX_int⟩, hX_omega,
    fun c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ ↦ intervalIntegrable_ocpLagrangian _ _ _ _ _ _ _ _ hT hX_cont hη,
    fun Y hY ↦ ?_⟩
  obtain ⟨hY_ac, _, hY_int⟩ := isOCPSolution_iff.mp hY
  have hY_cont : ContinuousOn Y (Icc 0 T) := uIcc_of_le hT ▸ hY_ac.continuousOn
  obtain ⟨R_Y, hR_Y⟩ := isCompact_Icc.exists_bound_of_continuousOn hY_cont
  set B_big : ℝ := max N_box (max R_Y 0)
  have hB_big : -B_big ≤ B_big := by linarith [hN_box, le_max_left N_box (max R_Y 0)]
  obtain ⟨L₂, _, hCar₂⟩ := isCaratheodoryLipschitzOn_clamped_ocpField
    Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
    T η₁_max η₂_max η₃_max hB_big hT hη
  have hY_big : ∀ s ∈ Icc 0 T, Y s ∈ ODE.boxCube (Fin 8) (-B_big) B_big := fun s hs i ↦
    abs_le.mp (((PiLp.norm_apply_le (Y s) i).trans (hR_Y s hs)).trans
      ((le_max_left R_Y 0).trans (le_max_right N_box _)))
  have hX_big : ∀ s ∈ Icc 0 T, X s ∈ ODE.boxCube (Fin 8) (-B_big) B_big := fun s hs i ↦
    ⟨by linarith [(hX_box s hs i).1, hN_box, le_max_left N_box (max R_Y 0)],
      (hX_box s hs i).2.trans (le_max_left N_box _)⟩
  have hY_eq := hCar₂.eqOn_forwardSol_of_eq_add_intervalIntegral hY_cont fun t ht ↦ by
    rw [hY_int t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; rw [ODE.clampCube_eq_self hB_big (hY_big s ⟨hs.1, hs.2.trans ht.2⟩)]
  have hX_eq := hCar₂.eqOn_forwardSol_of_eq_add_intervalIntegral hX_cont fun t ht ↦ by
    rw [hX_int t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; rw [ODE.clampCube_eq_self hB_big (hX_big s ⟨hs.1, hs.2.trans ht.2⟩)]
  exact fun t ht ↦ (hY_eq ht).trans (hX_eq ht).symm

/-- Along any admissible Carathéodory solution `X` of the controlled system `\label{model_ocp}`
with initial total mosquito population `X₀ 6 + X₀ 7 = Λ_m / μ_m` (`0 < μ_m`), the total mosquito
population remains identically invariant: `X t 6 + X t 7 = Λ_m / μ_m` for all `t ∈ Icc 0 T`. -/
theorem isOCPSolution_mosquito_sum_eq_div
    {Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
      T η₁_max η₂_max η₃_max : ℝ}
    (hT : 0 ≤ T) (hμ_m : 0 < μ_m)
    {X₀ : EuclideanSpace ℝ (Fin 8)} (hX₀_sum : X₀ 6 + X₀ 7 = Λ_m / μ_m)
    {η : ℝ → Fin 3 → ℝ} (hη : IsAdmissibleControl T η₁_max η₂_max η₃_max η)
    {X : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hX : IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T X₀ η X) :
    ∀ t ∈ Icc 0 T, X t 6 + X t 7 = Λ_m / μ_m := by
  obtain ⟨hX_ac, -, hX_int⟩ := isOCPSolution_iff.mp hX
  have hX_cont : ContinuousOn X (Icc 0 T) := uIcc_of_le hT ▸ hX_ac.continuousOn
  obtain ⟨R_X, hR_X⟩ := isCompact_Icc.exists_bound_of_continuousOn hX_cont
  set B : ℝ := max R_X 0
  have hB : -B ≤ B := by linarith [le_max_right R_X 0]
  obtain ⟨_, _, hCar⟩ := isCaratheodoryLipschitzOn_clamped_ocpField
    Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
    T η₁_max η₂_max η₃_max hB hT hη
  have hX_box : ∀ s ∈ Icc 0 T, X s ∈ ODE.boxCube (Fin 8) (-B) B := fun s hs i ↦
    abs_le.mp (((PiLp.norm_apply_le (X s) i).trans (hR_X s hs)).trans (le_max_left R_X 0))
  let Z : ℝ → EuclideanSpace ℝ (Fin 8) := hCar.forwardSol X₀
  have hXZ : EqOn X Z (Icc 0 T) :=
    hCar.eqOn_forwardSol_of_eq_add_intervalIntegral hX_cont fun t ht ↦ by
      rw [hX_int t ht]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      rw [ODE.clampCube_eq_self hB (hX_box s ⟨hs.1, hs.2.trans ht.2⟩)]
  have hZ_ac : AbsolutelyContinuousOnInterval Z 0 T :=
    hCar.absolutelyContinuousOnInterval_forwardSol X₀
  have hZ0 : Z 0 = X₀ := hCar.forwardSol_initial X₀
  have hZ_ae := hCar.ae_hasDerivAt_forwardSol X₀
  have hZi_ac : ∀ i : Fin 8, AbsolutelyContinuousOnInterval (fun s ↦ Z s i) 0 T := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval hZ_ac
  let g : ℝ → ℝ := fun s ↦ Z s 6 + Z s 7 - Λ_m / μ_m
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T :=
    ((hZi_ac 6).add (hZi_ac 7)).sub
      (LipschitzWith.const (Λ_m / μ_m)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hg0 : g 0 = 0 := by simp [g, hZ0, hX₀_sum]
  have hclamp_Z : ∀ s ∈ Icc 0 T, ODE.clampCube hB (Z s) = Z s := fun s hs ↦
    ODE.clampCube_eq_self hB (hXZ hs ▸ hX_box s hs)
  let F := ocpField Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
  have hg_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      HasDerivAt g (-μ_m * g s) s := by
    filter_upwards [hZ_ae, ae_restrict_mem measurableSet_Icc] with s hs hst
    let v := F (ODE.clampCube hB (Z s)) (η s)
    have hs' : HasDerivAt Z v s := by dsimp [Z, v, F]; exact hs
    have hdi : ∀ i : Fin 8, HasDerivAt (fun r ↦ Z r i) (v i) s := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hs'
    have hsum : v 6 + v 7 = -μ_m * g s := by
      dsimp [v]; rw [hclamp_Z s hst]
      have hmos := ocpField_mosquito_sum_eq
        Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m (Z s) (η s)
      dsimp [g, F] at hmos ⊢
      have hm : μ_m * (Λ_m / μ_m) = Λ_m := mul_div_cancel₀ Λ_m hμ_m.ne'
      linarith
    exact (((hdi 6).add (hdi 7)).sub_const (Λ_m / μ_m)).congr_deriv hsum
  have hg_le : ∀ t ∈ Icc 0 T, g t ≤ 0 := nonpos_of_ac_ae_deriv_nonpos hT hg_ac hg0.le <| by
    filter_upwards [hg_ae] with s hs
    exact ⟨hs, fun hpos ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ_m.le) hpos.le⟩
  have hg_ge : ∀ t ∈ Icc 0 T, 0 ≤ g t := fun t ht ↦ by
    have hneg_le := nonpos_of_ac_ae_deriv_nonpos hT hg_ac.neg (by simp [hg0]) <| by
      filter_upwards [hg_ae] with s hs
      exact ⟨hs.neg, fun hpos ↦ by
        simp only [Pi.neg_apply] at hpos ⊢
        nlinarith⟩
    have h := hneg_le t ht
    simp only [Pi.neg_apply] at h
    linarith
  intro t ht
  rw [hXZ ht]
  have hgt0 : g t = 0 := le_antisymm (hg_le t ht) (hg_ge t ht)
  dsimp [g] at hgt0
  linarith

/-- Positive-parameter refutation of the fixed terminal-state constraint `X(T) = X_f` in
`\label{model_ocp}` (`Template3.tex:877`): for `X₀ = coinfDFE 8 1 4 1 ∈ coinfOmega` (`N_m(0) = 4`),
the strictly positive interior target `X_f = (1, …, 1) ∈ coinfOmega` (`N_m = 2`) is unreachable at
`T = 1` under any admissible control `η` and solution `X` satisfying `IsOCPSolution`. -/
theorem exists_ocp_terminal_state_unreachable :
    ∃ (Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m T : ℝ)
      (X₀ X_f : EuclideanSpace ℝ (Fin 8)),
      0 < Λ ∧ 0 < β_m ∧ 0 < β_z ∧ 0 < β_h ∧ 0 < σ₁ ∧ 0 < σ₂ ∧ 0 < μ ∧
      0 < μ_z ∧ 0 < μ_h ∧ 0 < μ_hz ∧ 0 < δ_z ∧ 0 < ω₁ ∧ 0 < ω₂ ∧ 0 < ε ∧
      0 < Λ_m ∧ 0 < α_m ∧ 0 < μ_m ∧ 0 < T ∧
      X₀ ∈ coinfOmega Λ μ Λ_m μ_m ∧ X_f ∈ coinfOmega Λ μ Λ_m μ_m ∧
      (∀ i : Fin 8, 0 < X_f i) ∧
      ¬ ∃ (η : ℝ → Fin 3 → ℝ) (X : ℝ → EuclideanSpace ℝ (Fin 8)),
        IsAdmissibleControl T 1 1 1 η ∧
        IsOCPSolution Λ β_m β_z β_h σ₁ σ₂ μ μ_z μ_h μ_hz δ_z ω₁ ω₂ ε Λ_m α_m μ_m
          T X₀ η X ∧
        X T = X_f := by
  let X₀ : EuclideanSpace ℝ (Fin 8) := coinfDFE 8 1 4 1
  let X_f : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 ![1, 1, 1, 1, 1, 1, 1, 1]
  have hX₀ : X₀ ∈ coinfOmega 8 1 4 1 := by
    rw [mem_coinfOmega_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [X₀], ?_, ?_⟩ <;> simp [X₀]
  have hXf : X_f ∈ coinfOmega 8 1 4 1 := by
    rw [mem_coinfOmega_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [X_f], ?_, ?_⟩ <;> norm_num [X_f]
  refine ⟨8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, X₀, X_f,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hX₀, hXf,
    fun i ↦ by fin_cases i <;> norm_num [X_f], ?_⟩
  rintro ⟨η, X, hη, hX, hXT⟩
  have hsum := isOCPSolution_mosquito_sum_eq_div zero_le_one zero_lt_one
    (show X₀ 6 + X₀ 7 = (4 : ℝ) / 1 by simp [X₀]) hη hX 1 ⟨zero_le_one, le_rfl⟩
  rw [hXT] at hsum
  norm_num [X_f] at hsum

end Papers.arxiv_2309_12385
