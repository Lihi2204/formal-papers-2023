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

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import PaperLib.Analysis.ODE.LocalStability
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Definitions and Vector Fields for the HIV/AIDS and ZIKV Submodels

Finite-dimensional Hurwitz linearization bridge, canonical state-space regions, autonomous vector
fields, equilibria, next-generation matrices, reproduction thresholds, and Jacobian matrices for
the three-compartment HIV/AIDS submodel and five-compartment ZIKV submodel on
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

* **Linearization stability bridge**: `isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitzMatrix`.
* **HIV/AIDS submodel (`Fin 3`)**: `hivField`, `hivPop`, `hivOmega`, `hivDFE`, `hivFMatrix`,
  `hivVMatrix`, `hivRh`, `hivEndemic`, `hivJacobian`.
* **ZIKV submodel (`Fin 5`)**: `zikvField`, `zikvHumanPop`, `zikvMosquitoPop`, `zikvOmega`,
  `zikvDFE`, `zikvFMatrix`, `zikvVMatrix`, `zikvRz1`, `zikvRz2Bar`, `zikvRz2`, `zikvRz`,
  `zikvRzStar`, `zikvRmax`, `zikvQuadA`, `zikvQuadB`, `zikvQuadC`, `zikvRStar`, `zikvEndemic`,
  `zikvEndemicPrinted`, `zikvJacobian`.

## Source correspondence

* Paper: `arXiv:2309.12385v1` (`Template3.tex`).
* HIV/AIDS submodel `\label{sec-hiv-only}`: `\label{model-hiv}`, `\label{jacobian-hiv}`
  (`Template3.tex:298-401`).
* ZIKV submodel `\label{sec-zikv-only}`: `\label{model-zikv}`, `\label{R_{z}}`, `\label{R_{z12}}`,
  `\label{jacobian-zikv}` (`Template3.tex:420-691`).

## Formalization Notes

* In `\label{endemic-zikv}` (`Template3.tex:600, 683`), the printed fifth coordinate of the ZIKV
  endemic equilibrium omits a factor of `μ_m` in the denominator; `zikvEndemic` uses the exact
  equilibrium coordinate `α_m * Λ_m * μ * R* / (μ_m * (μ_m * δ_z + α_m * μ * R*))` while
  `zikvEndemicPrinted` records the printed tuple for formal refutation.
-/

public section

namespace Papers.arxiv_2309_12385

open Filter Matrix Metric Set Topology

/-! ### 1. Finite-Dimensional Hurwitz Linearization Bridge -/

private lemma lt_barrier_Icc_of_deriv_nonpos {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T)) (hVd : ∀ s ∈ Icc 0 T, HasDerivWithinAt V (V' s) (Icc 0 T) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ V s}
  have hV_sub : ContinuousOn V (Icc 0 t) := hV.mono (Icc_subset_Icc_right ht.2)
  have hmem : sInf S ∈ S :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hs0 : 0 < sInf S := lt_of_le_of_ne hmem.1.1 fun h0 ↦ by linarith [h0 ▸ hmem.2]
  have hmono : AntitoneOn V (Icc 0 (sInf S)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := V') (convex_Icc 0 (sInf S))
      (hV_sub.mono (Icc_subset_Icc_right hmem.1.2)) ?_ fun s hs ↦ ?_
    · intro s hs
      have hsT : s ∈ Icc 0 T :=
        (interior_subset.trans (Icc_subset_Icc_right (hmem.1.2.trans ht.2))) hs
      exact (hVd s hsT).mono (interior_subset.trans (Icc_subset_Icc_right (hmem.1.2.trans ht.2)))
    · rw [interior_Icc] at hs
      have hlt : V s < B := by
        by_contra hge
        push Not at hge
        exact not_le_of_gt hs.2
          (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1.le, hs.2.le.trans hmem.1.2⟩, hge⟩)
      exact hdec s ⟨hs.1.le, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le
  have hle : V (sInf S) ≤ V 0 := hmono ⟨le_rfl, hs0.le⟩ ⟨hs0.le, le_rfl⟩ hs0.le
  linarith [hmem.2]

/-- **Poincaré–Lyapunov local asymptotic stability on `EuclideanSpace ℝ (Fin n)`**: if an
autonomous vector field `f` vanishes at `x₀` and has Fréchet derivative `toEuclideanCLM J` at `x₀`
with Hurwitz-stable Jacobian matrix `J`, then `x₀` is locally asymptotically stable in the sense of
`ODE.IsLocallyAsymptoticallyStable`. -/
theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitzMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {J : Matrix (Fin n) (Fin n) ℝ}
    (hf0 : f x₀ = 0) (hf' : HasFDerivAt f (toEuclideanCLM (𝕜 := ℝ) J) x₀)
    (hJ : J.IsHurwitzStable) : ODE.IsLocallyAsymptoticallyStable f x₀ := by
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := toEuclideanCLM (𝕜 := ℝ) J
  have hB : B.IsHurwitzStable := (Matrix.isHurwitzStable_toEuclideanCLM_iff J).mpr hJ
  refine ⟨⟨hf0, fun ε hε ↦ ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | _
    · refine ⟨1, one_pos, fun _ _ x _ _ t _ ↦ ?_⟩
      simp [Subsingleton.elim (x t - x₀) 0, hε]
    · obtain ⟨c₁, c₂, hc₁, hc₂, hbounds⟩ := hB.exists_lyapunovQuadratic_bounds
      obtain ⟨M, hM, hbilin⟩ := hB.exists_abs_lyapunovBilinForm_le
      have hη : 0 < 1 / (4 * M) := div_pos one_pos (by positivity)
      obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
        ((Asymptotics.isLittleO_iff.mp hf'.isLittleO) hη)
      let r : ℝ := min ε ρ / 2
      have hr : 0 < r := half_pos (lt_min hε hρ)
      let bnd : ℝ := c₁ * r ^ 2
      have hbnd : 0 < bnd := mul_pos hc₁ (sq_pos_of_pos hr)
      let δ : ℝ := min r (Real.sqrt (bnd / (2 * c₂)))
      have hδ : 0 < δ := lt_min hr (Real.sqrt_pos.mpr (div_pos hbnd (by positivity)))
      refine ⟨δ, hδ, fun T _ x hx hx0 t ht ↦ ?_⟩
      let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (x s - x₀)
      have hV_cont : ContinuousOn V (Icc 0 T) :=
        hB.continuous_lyapunovQuadratic.comp_continuousOn (hx.continuousOn.sub continuousOn_const)
      have hV0 : V 0 < bnd := by
        have h1 : V 0 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 := (hbounds (x 0 - x₀)).2
        have h2 : ‖x 0 - x₀‖ < Real.sqrt (bnd / (2 * c₂)) := hx0.trans_le (min_le_right _ _)
        have h3 : ‖x 0 - x₀‖ ^ 2 < bnd / (2 * c₂) :=
          (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr h2 |>.trans_eq
            (Real.sq_sqrt (div_nonneg hbnd.le (by positivity)))
        have h4 : c₂ * ‖x 0 - x₀‖ ^ 2 < bnd / 2 := by
          calc c₂ * ‖x 0 - x₀‖ ^ 2 < c₂ * (bnd / (2 * c₂)) := mul_lt_mul_of_pos_left h3 hc₂
            _ = bnd / 2 := by field_simp [hc₂.ne']
        linarith
      have hVd : ∀ s ∈ Icc 0 T, HasDerivWithinAt V
          (2 * B.lyapunovBilinForm (x s - x₀) (f (x s))) (Icc 0 T) s := fun s hs ↦
        hB.hasDerivWithinAt_lyapunovQuadratic_comp ((hx.hasDerivWithinAt hs).sub_const x₀)
      have hdec : ∀ s ∈ Ico 0 T, V s ≤ bnd →
          2 * B.lyapunovBilinForm (x s - x₀) (f (x s)) ≤ 0 := fun s _ hVs ↦ by
        let u := x s - x₀
        have hu_sq : ‖u‖ ^ 2 ≤ r ^ 2 :=
          le_of_mul_le_mul_left ((hbounds u).1.trans hVs) hc₁
        have hu_le : ‖u‖ ≤ r := (sq_le_sq₀ (norm_nonneg u) hr.le).mp hu_sq
        have hu_ρ : dist (x s) x₀ < ρ := by
          rw [dist_eq_norm]
          exact hu_le.trans_lt (by dsimp [r]; linarith [min_le_right ε ρ])
        have hrem : ‖f (x s) - B u‖ ≤ (1 / (4 * M)) * ‖u‖ := by
          simpa only [hf0, sub_zero, u] using hρ_ball hu_ρ
        have hsplit : 2 * B.lyapunovBilinForm u (f (x s)) =
            2 * B.lyapunovBilinForm u (B u) + 2 * B.lyapunovBilinForm u (f (x s) - B u) := by
          rw [← mul_add, ← hB.lyapunovBilinForm_add_right, add_sub_cancel]
        rw [hsplit, hB.two_mul_lyapunovBilinForm_apply]
        have hb1 : |B.lyapunovBilinForm u (f (x s) - B u)| ≤ M * ‖u‖ * ‖f (x s) - B u‖ :=
          hbilin u (f (x s) - B u)
        have hb2 : M * ‖u‖ * ‖f (x s) - B u‖ ≤ M * ‖u‖ * ((1 / (4 * M)) * ‖u‖) :=
          mul_le_mul_of_nonneg_left hrem (mul_nonneg hM.le (norm_nonneg u))
        have hb3 : M * ‖u‖ * ((1 / (4 * M)) * ‖u‖) = (1 / 4) * ‖u‖ ^ 2 := by
          field_simp [hM.ne']
        linarith [(abs_le.mp hb1).2, sq_nonneg ‖u‖]
      have hVt : V t < bnd := lt_barrier_Icc_of_deriv_nonpos hV_cont hVd hV0 hdec t ht
      have hnorm_sq : ‖x t - x₀‖ ^ 2 < r ^ 2 :=
        lt_of_mul_lt_mul_left ((hbounds (x t - x₀)).1.trans_lt hVt) hc₁.le
      have hnorm_lt : ‖x t - x₀‖ < r := (sq_lt_sq₀ (norm_nonneg _) hr.le).mp hnorm_sq
      exact hnorm_lt.trans_le (by dsimp [r]; linarith [min_le_left ε ρ])
  · obtain ⟨δ, hδ, K, _, α, hα, hdec⟩ :=
      ODE.exists_localExpDecay_of_hasFDerivAt_isHurwitzStable hf0 hf' hB
    refine ⟨δ, hδ, fun x hx hx0 ↦ ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun t ↦ K * Real.exp (-α * t) * ‖x 0 - x₀‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · exact Eventually.mp (eventually_ge_atTop (0 : ℝ))
        (Eventually.of_forall fun t ht ↦ hdec x hx.continuousOn
          (fun s hs ↦ hx.hasDerivWithinAt hs) hx0 t ht)
    · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
      simpa using (hexp.const_mul K).mul_const ‖x 0 - x₀‖

/-! ### 2. HIV/AIDS Submodel Definitions (`Fin 3`) -/

/-- Autonomous vector field of the three-compartment HIV/AIDS submodel `(S, I_h, A)` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def hivField (Λ β_h σ₁ μ μ_h : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    Λ - β_h * x 1 * x 0 - μ * x 0,
    β_h * x 1 * x 0 - (σ₁ + μ) * x 1,
    σ₁ * x 1 - (μ_h + μ) * x 2]

theorem hivField_def (Λ β_h σ₁ μ μ_h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hivField Λ β_h σ₁ μ μ_h x = WithLp.toLp 2 ![
      Λ - β_h * x 1 * x 0 - μ * x 0,
      β_h * x 1 * x 0 - (σ₁ + μ) * x 1,
      σ₁ * x 1 - (μ_h + μ) * x 2] := by rfl

@[simp] theorem hivField_apply_zero (Λ β_h σ₁ μ μ_h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hivField Λ β_h σ₁ μ μ_h x 0 = Λ - β_h * x 1 * x 0 - μ * x 0 := by rfl

@[simp] theorem hivField_apply_one (Λ β_h σ₁ μ μ_h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hivField Λ β_h σ₁ μ μ_h x 1 = β_h * x 1 * x 0 - (σ₁ + μ) * x 1 := by rfl

@[simp] theorem hivField_apply_two (Λ β_h σ₁ μ μ_h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hivField Λ β_h σ₁ μ μ_h x 2 = σ₁ * x 1 - (μ_h + μ) * x 2 := by rfl

/-- Total human population `N_h = S + I_h + A` in the HIV/AIDS submodel. -/
def hivPop (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0 + x 1 + x 2

@[simp] theorem hivPop_apply (x : EuclideanSpace ℝ (Fin 3)) :
    hivPop x = x 0 + x 1 + x 2 := by rfl

/-- Biological region of interest `Ω_h = {(S, I_h, A) ∈ ℝ_+^3 : S + I_h + A ≤ Λ / μ}` for the
HIV/AIDS submodel. -/
def hivOmega (Λ μ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ ODE.nonnegOrthant (Fin 3) | hivPop x ≤ Λ / μ}

theorem hivOmega_def (Λ μ : ℝ) :
    hivOmega Λ μ = {x ∈ ODE.nonnegOrthant (Fin 3) | hivPop x ≤ Λ / μ} := by rfl

@[simp] theorem mem_hivOmega_iff {Λ μ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ hivOmega Λ μ ↔ (∀ i : Fin 3, 0 ≤ x i) ∧ x 0 + x 1 + x 2 ≤ Λ / μ := by
  simp [hivOmega, ODE.mem_nonnegOrthant_iff]

/-- Disease-free equilibrium `E_{h_0} = (Λ / μ, 0, 0)` of the HIV/AIDS submodel. -/
noncomputable def hivDFE (Λ μ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Λ / μ, 0, 0]

theorem hivDFE_def (Λ μ : ℝ) : hivDFE Λ μ = WithLp.toLp 2 ![Λ / μ, 0, 0] := by rfl

@[simp] theorem hivDFE_apply_zero (Λ μ : ℝ) : hivDFE Λ μ 0 = Λ / μ := by rfl
@[simp] theorem hivDFE_apply_one (Λ μ : ℝ) : hivDFE Λ μ 1 = 0 := by rfl
@[simp] theorem hivDFE_apply_two (Λ μ : ℝ) : hivDFE Λ μ 2 = 0 := by rfl

/-- Next-generation transmission matrix `F` of the HIV/AIDS submodel at `E_{h_0}`. -/
noncomputable def hivFMatrix (Λ β_h μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![β_h * (Λ / μ), 0], ![0, 0]]

theorem hivFMatrix_def (Λ β_h μ : ℝ) :
    hivFMatrix Λ β_h μ = Matrix.of ![![β_h * (Λ / μ), 0], ![0, 0]] := by rfl

/-- Next-generation transition matrix `V` of the HIV/AIDS submodel at `E_{h_0}`. -/
def hivVMatrix (σ₁ μ μ_h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![σ₁ + μ, 0], ![-σ₁, μ_h + μ]]

theorem hivVMatrix_def (σ₁ μ μ_h : ℝ) :
    hivVMatrix σ₁ μ μ_h = Matrix.of ![![σ₁ + μ, 0], ![-σ₁, μ_h + μ]] := by rfl

/-- Basic reproduction number `R_h = (β_h / (σ₁ + μ)) * (Λ / μ)` of the HIV/AIDS submodel. -/
noncomputable def hivRh (Λ β_h σ₁ μ : ℝ) : ℝ :=
  (β_h / (σ₁ + μ)) * (Λ / μ)

theorem hivRh_def (Λ β_h σ₁ μ : ℝ) :
    hivRh Λ β_h σ₁ μ = (β_h / (σ₁ + μ)) * (Λ / μ) := by rfl

/-- Endemic equilibrium `E_h*` of the HIV/AIDS submodel. -/
noncomputable def hivEndemic (Λ β_h σ₁ μ μ_h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    (σ₁ + μ) / β_h,
    (μ / β_h) * (hivRh Λ β_h σ₁ μ - 1),
    (μ * σ₁ / (β_h * (μ_h + μ))) * (hivRh Λ β_h σ₁ μ - 1)]

theorem hivEndemic_def (Λ β_h σ₁ μ μ_h : ℝ) :
    hivEndemic Λ β_h σ₁ μ μ_h = WithLp.toLp 2 ![
      (σ₁ + μ) / β_h,
      (μ / β_h) * (hivRh Λ β_h σ₁ μ - 1),
      (μ * σ₁ / (β_h * (μ_h + μ))) * (hivRh Λ β_h σ₁ μ - 1)] := by rfl

@[simp] theorem hivEndemic_apply_zero (Λ β_h σ₁ μ μ_h : ℝ) :
    hivEndemic Λ β_h σ₁ μ μ_h 0 = (σ₁ + μ) / β_h := by rfl

@[simp] theorem hivEndemic_apply_one (Λ β_h σ₁ μ μ_h : ℝ) :
    hivEndemic Λ β_h σ₁ μ μ_h 1 = (μ / β_h) * (hivRh Λ β_h σ₁ μ - 1) := by rfl

@[simp] theorem hivEndemic_apply_two (Λ β_h σ₁ μ μ_h : ℝ) :
    hivEndemic Λ β_h σ₁ μ μ_h 2 =
      (μ * σ₁ / (β_h * (μ_h + μ))) * (hivRh Λ β_h σ₁ μ - 1) := by rfl

/-- Jacobian matrix `J(E)` of the HIV/AIDS submodel at state `x = (S, I_h, A)`. -/
def hivJacobian (β_h σ₁ μ μ_h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![-(β_h * x 1 + μ), -β_h * x 0, 0],
    ![β_h * x 1, β_h * x 0 - (σ₁ + μ), 0],
    ![0, σ₁, -(μ_h + μ)]]

theorem hivJacobian_def (β_h σ₁ μ μ_h : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    hivJacobian β_h σ₁ μ μ_h x = Matrix.of ![
      ![-(β_h * x 1 + μ), -β_h * x 0, 0],
      ![β_h * x 1, β_h * x 0 - (σ₁ + μ), 0],
      ![0, σ₁, -(μ_h + μ)]] := by rfl

/-! ### 3. ZIKV Submodel Definitions (`Fin 5`) -/

/-- Autonomous vector field of the five-compartment ZIKV submodel `(S, I_z, R, S_m, I_m)` on
`EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def zikvField (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![
    Λ - (β_m * x 4 + β_z * x 1) * x 0 - μ * x 0,
    (β_m * x 4 + β_z * x 1) * x 0 - (μ_z + δ_z + μ) * x 1,
    δ_z * x 1 - μ * x 2,
    Λ_m - α_m * x 1 * x 3 - μ_m * x 3,
    α_m * x 1 * x 3 - μ_m * x 4]

theorem zikvField_def (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m x = WithLp.toLp 2 ![
      Λ - (β_m * x 4 + β_z * x 1) * x 0 - μ * x 0,
      (β_m * x 4 + β_z * x 1) * x 0 - (μ_z + δ_z + μ) * x 1,
      δ_z * x 1 - μ * x 2,
      Λ_m - α_m * x 1 * x 3 - μ_m * x 3,
      α_m * x 1 * x 3 - μ_m * x 4] := by rfl

@[simp] theorem zikvField_apply_zero (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m x 0 =
      Λ - (β_m * x 4 + β_z * x 1) * x 0 - μ * x 0 := by rfl

@[simp] theorem zikvField_apply_one (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m x 1 =
      (β_m * x 4 + β_z * x 1) * x 0 - (μ_z + δ_z + μ) * x 1 := by rfl

@[simp] theorem zikvField_apply_two (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m x 2 = δ_z * x 1 - μ * x 2 := by rfl

@[simp] theorem zikvField_apply_three (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m x 3 = Λ_m - α_m * x 1 * x 3 - μ_m * x 3 := by rfl

@[simp] theorem zikvField_apply_four (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    zikvField Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m x 4 = α_m * x 1 * x 3 - μ_m * x 4 := by rfl

/-- Total human population `N_z = S + I_z + R` in the ZIKV submodel. -/
def zikvHumanPop (x : EuclideanSpace ℝ (Fin 5)) : ℝ := x 0 + x 1 + x 2

@[simp] theorem zikvHumanPop_apply (x : EuclideanSpace ℝ (Fin 5)) :
    zikvHumanPop x = x 0 + x 1 + x 2 := by rfl

/-- Total mosquito population `N_m = S_m + I_m` in the ZIKV submodel. -/
def zikvMosquitoPop (x : EuclideanSpace ℝ (Fin 5)) : ℝ := x 3 + x 4

@[simp] theorem zikvMosquitoPop_apply (x : EuclideanSpace ℝ (Fin 5)) :
    zikvMosquitoPop x = x 3 + x 4 := by rfl

/-- Biological region of interest `Ω_z` for the ZIKV submodel. -/
def zikvOmega (Λ μ Λ_m μ_m : ℝ) : Set (EuclideanSpace ℝ (Fin 5)) :=
  {x ∈ ODE.nonnegOrthant (Fin 5) |
    zikvHumanPop x ≤ Λ / μ ∧ zikvMosquitoPop x ≤ Λ_m / μ_m}

theorem zikvOmega_def (Λ μ Λ_m μ_m : ℝ) :
    zikvOmega Λ μ Λ_m μ_m = {x ∈ ODE.nonnegOrthant (Fin 5) |
      zikvHumanPop x ≤ Λ / μ ∧ zikvMosquitoPop x ≤ Λ_m / μ_m} := by rfl

@[simp] theorem mem_zikvOmega_iff {Λ μ Λ_m μ_m : ℝ} {x : EuclideanSpace ℝ (Fin 5)} :
    x ∈ zikvOmega Λ μ Λ_m μ_m ↔
      (∀ i : Fin 5, 0 ≤ x i) ∧ x 0 + x 1 + x 2 ≤ Λ / μ ∧ x 3 + x 4 ≤ Λ_m / μ_m := by
  simp [zikvOmega, ODE.mem_nonnegOrthant_iff]

/-- Disease-free equilibrium `E_{z_0} = (Λ / μ, 0, 0, Λ_m / μ_m, 0)` of the ZIKV submodel. -/
noncomputable def zikvDFE (Λ μ Λ_m μ_m : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![Λ / μ, 0, 0, Λ_m / μ_m, 0]

theorem zikvDFE_def (Λ μ Λ_m μ_m : ℝ) :
    zikvDFE Λ μ Λ_m μ_m = WithLp.toLp 2 ![Λ / μ, 0, 0, Λ_m / μ_m, 0] := by rfl

@[simp] theorem zikvDFE_apply_zero (Λ μ Λ_m μ_m : ℝ) : zikvDFE Λ μ Λ_m μ_m 0 = Λ / μ := by rfl
@[simp] theorem zikvDFE_apply_one (Λ μ Λ_m μ_m : ℝ) : zikvDFE Λ μ Λ_m μ_m 1 = 0 := by rfl
@[simp] theorem zikvDFE_apply_two (Λ μ Λ_m μ_m : ℝ) : zikvDFE Λ μ Λ_m μ_m 2 = 0 := by rfl
@[simp] theorem zikvDFE_apply_three (Λ μ Λ_m μ_m : ℝ) : zikvDFE Λ μ Λ_m μ_m 3 = Λ_m / μ_m := by rfl
@[simp] theorem zikvDFE_apply_four (Λ μ Λ_m μ_m : ℝ) : zikvDFE Λ μ Λ_m μ_m 4 = 0 := by rfl

/-- Next-generation transmission matrix `F` of the ZIKV submodel at `E_{z_0}`. -/
noncomputable def zikvFMatrix (Λ β_m β_z μ Λ_m α_m μ_m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![β_z * (Λ / μ), β_m * (Λ / μ)], ![α_m * (Λ_m / μ_m), 0]]

theorem zikvFMatrix_def (Λ β_m β_z μ Λ_m α_m μ_m : ℝ) :
    zikvFMatrix Λ β_m β_z μ Λ_m α_m μ_m =
      Matrix.of ![![β_z * (Λ / μ), β_m * (Λ / μ)], ![α_m * (Λ_m / μ_m), 0]] := by rfl

/-- Next-generation transition matrix `V` of the ZIKV submodel at `E_{z_0}`. -/
def zikvVMatrix (μ μ_z δ_z μ_m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![δ_z + μ + μ_z, 0], ![0, μ_m]]

theorem zikvVMatrix_def (μ μ_z δ_z μ_m : ℝ) :
    zikvVMatrix μ μ_z δ_z μ_m = Matrix.of ![![δ_z + μ + μ_z, 0], ![0, μ_m]] := by rfl

/-- Sexual-transmission component `R_{z_1} = β_z * Λ / (2 * μ * (μ_z + δ_z + μ))` of the ZIKV
reproduction number (`\label{R_{z12}}`). -/
noncomputable def zikvRz1 (Λ β_z μ μ_z δ_z : ℝ) : ℝ :=
  β_z * Λ / (2 * μ * (μ_z + δ_z + μ))

theorem zikvRz1_def (Λ β_z μ μ_z δ_z : ℝ) :
    zikvRz1 Λ β_z μ μ_z δ_z = β_z * Λ / (2 * μ * (μ_z + δ_z + μ)) := by rfl

/-- Vector-borne squared component `R̄_{z_2} = β_m * α_m * Λ_m * Λ / (μ * μ_m^2 * (μ_z + δ_z + μ))`
of the ZIKV reproduction number (`\label{R_{z12}}`). -/
noncomputable def zikvRz2Bar (Λ β_m μ μ_z δ_z Λ_m α_m μ_m : ℝ) : ℝ :=
  β_m * α_m * Λ_m * Λ / (μ * μ_m ^ 2 * (μ_z + δ_z + μ))

theorem zikvRz2Bar_def (Λ β_m μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m =
      β_m * α_m * Λ_m * Λ / (μ * μ_m ^ 2 * (μ_z + δ_z + μ)) := by rfl

/-- Radical component `R_{z_2} = √(R_{z_1}^2 + R̄_{z_2})` of the ZIKV reproduction number
(`\label{R_{z12}}`). -/
noncomputable def zikvRz2 (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) : ℝ :=
  Real.sqrt ((zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m)

theorem zikvRz2_def (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m =
      Real.sqrt ((zikvRz1 Λ β_z μ μ_z δ_z) ^ 2 + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m) := by
  rfl

/-- Basic reproduction number `R_z = R_{z_1} + R_{z_2}` of the ZIKV submodel (`\label{R_{z}}`). -/
noncomputable def zikvRz (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) : ℝ :=
  zikvRz1 Λ β_z μ μ_z δ_z + zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m

theorem zikvRz_def (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvRz Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m =
      zikvRz1 Λ β_z μ μ_z δ_z + zikvRz2 Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by rfl

/-- Rational threshold `R_z* = 2 * R_{z_1} + R̄_{z_2}` of the ZIKV submodel. -/
noncomputable def zikvRzStar (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) : ℝ :=
  2 * zikvRz1 Λ β_z μ μ_z δ_z + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m

theorem zikvRzStar_def (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m =
      2 * zikvRz1 Λ β_z μ μ_z δ_z + zikvRz2Bar Λ β_m μ μ_z δ_z Λ_m α_m μ_m := by rfl

/-- Recovered-population upper bound `R_max = (Λ / μ) * (δ_z / (μ_z + δ_z + μ))` for ZIKV endemic
equilibria. -/
noncomputable def zikvRmax (Λ μ μ_z δ_z : ℝ) : ℝ :=
  (Λ / μ) * (δ_z / (μ_z + δ_z + μ))

theorem zikvRmax_def (Λ μ μ_z δ_z : ℝ) :
    zikvRmax Λ μ μ_z δ_z = (Λ / μ) * (δ_z / (μ_z + δ_z + μ)) := by rfl

/-- Leading coefficient `a` of the ZIKV endemic quadratic `a * R^2 + b * R + c = 0`. -/
noncomputable def zikvQuadA (Λ β_z μ μ_z δ_z α_m : ℝ) : ℝ :=
  β_z * Λ * α_m * μ / (δ_z * zikvRmax Λ μ μ_z δ_z)

theorem zikvQuadA_def (Λ β_z μ μ_z δ_z α_m : ℝ) :
    zikvQuadA Λ β_z μ μ_z δ_z α_m = β_z * Λ * α_m * μ / (δ_z * zikvRmax Λ μ μ_z δ_z) := by rfl

/-- Linear coefficient `b` of the ZIKV endemic quadratic `a * R^2 + b * R + c = 0`. -/
noncomputable def zikvQuadB (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) : ℝ :=
  (μ * (μ_z + δ_z + μ) / δ_z) *
    (β_m * α_m * Λ_m / μ_m + β_z * μ_m + α_m * μ * (1 - 2 * zikvRz1 Λ β_z μ μ_z δ_z))

theorem zikvQuadB_def (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m =
      (μ * (μ_z + δ_z + μ) / δ_z) *
        (β_m * α_m * Λ_m / μ_m + β_z * μ_m +
          α_m * μ * (1 - 2 * zikvRz1 Λ β_z μ μ_z δ_z)) := by rfl

/-- Constant coefficient `c` of the ZIKV endemic quadratic `a * R^2 + b * R + c = 0`. -/
noncomputable def zikvQuadC (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) : ℝ :=
  (μ_z + δ_z + μ) * μ * μ_m * (1 - zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)

theorem zikvQuadC_def (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m =
      (μ_z + δ_z + μ) * μ * μ_m * (1 - zikvRzStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) := by rfl

/-- Positive root `R* = (-b + √(b^2 - 4 * a * c)) / (2 * a)` of the ZIKV endemic quadratic when
`β_z > 0` and `R_z* > 1`. -/
noncomputable def zikvRStar (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) : ℝ :=
  let a := zikvQuadA Λ β_z μ μ_z δ_z α_m
  let b := zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  let c := zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)

theorem zikvRStar_def (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m =
      (-zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m +
        Real.sqrt ((zikvQuadB Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m) ^ 2 -
          4 * zikvQuadA Λ β_z μ μ_z δ_z α_m * zikvQuadC Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) /
        (2 * zikvQuadA Λ β_z μ μ_z δ_z α_m) := by rfl

/-- Repaired ZIKV endemic equilibrium `E_z*` (`\label{endemic-zikv}` with the exact fifth
coordinate `I_m* = α_m * Λ_m * μ * R* / (μ_m * (μ_m * δ_z + α_m * μ * R*))` satisfying
`α_m * I_z* * S_m* = μ_m * I_m*`). -/
noncomputable def zikvEndemic (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    EuclideanSpace ℝ (Fin 5) :=
  let rStar := zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  let rMax := zikvRmax Λ μ μ_z δ_z
  WithLp.toLp 2 ![
    (Λ / μ) * (1 - rStar / rMax),
    (μ / δ_z) * rStar,
    rStar,
    (Λ_m / μ_m) * (1 - α_m * μ * rStar / (μ_m * δ_z + α_m * μ * rStar)),
    (α_m * Λ_m * μ / (μ_m * (μ_m * δ_z + α_m * μ * rStar))) * rStar]

theorem zikvEndemic_def (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m =
      let rStar := zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
      let rMax := zikvRmax Λ μ μ_z δ_z
      WithLp.toLp 2 ![
        (Λ / μ) * (1 - rStar / rMax),
        (μ / δ_z) * rStar,
        rStar,
        (Λ_m / μ_m) * (1 - α_m * μ * rStar / (μ_m * δ_z + α_m * μ * rStar)),
        (α_m * Λ_m * μ / (μ_m * (μ_m * δ_z + α_m * μ * rStar))) * rStar] := by rfl

@[simp] theorem zikvEndemic_apply_zero (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 0 =
      (Λ / μ) * (1 - zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m / zikvRmax Λ μ μ_z δ_z) := by
  rfl

@[simp] theorem zikvEndemic_apply_one (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 1 =
      (μ / δ_z) * zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by rfl

@[simp] theorem zikvEndemic_apply_two (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 2 =
      zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by rfl

@[simp] theorem zikvEndemic_apply_three (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 3 =
      (Λ_m / μ_m) * (1 - α_m * μ * zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m /
        (μ_m * δ_z + α_m * μ * zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m)) := by rfl

@[simp] theorem zikvEndemic_apply_four (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvEndemic Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m 4 =
      (α_m * Λ_m * μ /
        (μ_m * (μ_m * δ_z + α_m * μ * zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m))) *
        zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m := by rfl

/-- Printed tuple in `\label{endemic-zikv}` (`Template3.tex:600, 683`), which omits the factor
`μ_m` in the denominator of the fifth coordinate. -/
noncomputable def zikvEndemicPrinted (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    EuclideanSpace ℝ (Fin 5) :=
  let rStar := zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
  let rMax := zikvRmax Λ μ μ_z δ_z
  WithLp.toLp 2 ![
    (Λ / μ) * (1 - rStar / rMax),
    (μ / δ_z) * rStar,
    rStar,
    (Λ_m / μ_m) * (1 - α_m * μ * rStar / (μ_m * δ_z + α_m * μ * rStar)),
    (α_m * Λ_m * μ / (μ_m * δ_z + α_m * μ * rStar)) * rStar]

theorem zikvEndemicPrinted_def (Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m : ℝ) :
    zikvEndemicPrinted Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m =
      let rStar := zikvRStar Λ β_m β_z μ μ_z δ_z Λ_m α_m μ_m
      let rMax := zikvRmax Λ μ μ_z δ_z
      WithLp.toLp 2 ![
        (Λ / μ) * (1 - rStar / rMax),
        (μ / δ_z) * rStar,
        rStar,
        (Λ_m / μ_m) * (1 - α_m * μ * rStar / (μ_m * δ_z + α_m * μ * rStar)),
        (α_m * Λ_m * μ / (μ_m * δ_z + α_m * μ * rStar)) * rStar] := by rfl

/-- Jacobian matrix `J(E)` of the ZIKV submodel in the natural `(S, I_z, R, S_m, I_m)` coordinate
ordering (`Template3.tex:649-660`). -/
def zikvJacobian (β_m β_z μ μ_z δ_z α_m μ_m : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : Matrix (Fin 5) (Fin 5) ℝ :=
  let κ := μ_z + δ_z + μ
  let t₁ := β_m * x 4 + β_z * x 1
  let t₂ := β_z * x 0
  let t₃ := β_m * x 0
  let t₄ := α_m * x 3
  let t₅ := α_m * x 1
  Matrix.of ![
    ![-(t₁ + μ), -t₂, 0, 0, -t₃],
    ![t₁, t₂ - κ, 0, 0, t₃],
    ![0, δ_z, -μ, 0, 0],
    ![0, -t₄, 0, -(t₅ + μ_m), 0],
    ![0, t₄, 0, t₅, -μ_m]]

theorem zikvJacobian_def (β_m β_z μ μ_z δ_z α_m μ_m : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    zikvJacobian β_m β_z μ μ_z δ_z α_m μ_m x =
      let κ := μ_z + δ_z + μ
      let t₁ := β_m * x 4 + β_z * x 1
      let t₂ := β_z * x 0
      let t₃ := β_m * x 0
      let t₄ := α_m * x 3
      let t₅ := α_m * x 1
      Matrix.of ![
        ![-(t₁ + μ), -t₂, 0, 0, -t₃],
        ![t₁, t₂ - κ, 0, 0, t₃],
        ![0, δ_z, -μ, 0, 0],
        ![0, -t₄, 0, -(t₅ + μ_m), 0],
        ![0, t₄, 0, t₅, -μ_m]] := by rfl

end Papers.arxiv_2309_12385
