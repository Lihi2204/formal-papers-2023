module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.ScalarKKT

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar MFC Table 1 Examples, Planning and urOMT Remarks, and Unit-Ball Witness (§2.2)

Formalization of Table 1 convexity/concavity examples, Remark 2.4 comparisons (mean field
planning quadratic-penalty convergence and unbalanced regularized optimal mass transport `urOMT`),
and a concrete unit-ball Gauss–Green witness for `arXiv:2306.06287v1`, under standard Lean axioms.

## Source correspondence

* `arXiv:2306.06287v1`, Section 2.2 (Table `table:1`, Remark `Comparison with existing models`).
* Main declarations: `concaveOn_table1EntropyPotential`, `concaveOn_table1PowerPotential`,
  `convexOn_table1SqTerminal`, `convexOn_table1KLTerminal`,
  `convexOn_scalarMFCMomentumIntegrand_pos`, `scalarMFC_planning_obj_indep`,
  `scalarMFC_planning_lower_bound`, `scalarMFC_planning_penalty_tendsto_zero`,
  `scalarSimplifiedObj`, `urOMTObj`, `urOMT_objective_diff`, `urOMT_diffusion_flux_identity`,
  and `exists_ball_scalarMFC_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_06287

open Filter MeasureTheory Metric PaperLib.MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

/-! ### 1. Table 1 Convexity and Concavity Properties -/

section Table1

/-- Concavity of the Table 1 entropy-drift potential $-\tau(r\log r + r V)$ on $[0, \infty)$
for $\tau \ge 0$. -/
theorem concaveOn_table1EntropyPotential {τ : ℝ} (hτ : 0 ≤ τ) (V : ℝ) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun r ↦ -τ * (r * Real.log r + r * V)) := by
  have hlin : ConvexOn ℝ (Ici (0 : ℝ)) (fun r : ℝ ↦ r * V) :=
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by simp [smul_eq_mul]; ring)⟩
  exact (((Real.convexOn_mul_log.add hlin).smul hτ).neg).congr
    fun _ _ ↦ by simp [smul_eq_mul]

/-- Concavity of the Table 1 porous-medium potential $-\tau(r^m + r V)$ on $[0, \infty)$
for $\tau \ge 0$ and $m \ge 1$. -/
theorem concaveOn_table1PowerPotential {τ m : ℝ} (hτ : 0 ≤ τ) (hm : 1 ≤ m) (V : ℝ) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun r ↦ -τ * (r ^ m + r * V)) := by
  have hlin : ConvexOn ℝ (Ici (0 : ℝ)) (fun r : ℝ ↦ r * V) :=
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by simp [smul_eq_mul]; ring)⟩
  exact ((((convexOn_rpow hm).add hlin).smul hτ).neg).congr
    fun _ _ ↦ by simp [smul_eq_mul]

/-- Convexity of the Table 1 quadratic terminal penalty $\gamma(r - \rho_1)^2$ on $[0, \infty)$
for $\gamma \ge 0$. -/
theorem convexOn_table1SqTerminal {γ : ℝ} (hγ : 0 ≤ γ) (ρ₁ : ℝ) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun r ↦ γ * (r - ρ₁) ^ 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : a * (x - ρ₁) ^ 2 + b * (y - ρ₁) ^ 2 - (a * x + b * y - ρ₁) ^ 2 =
      a * b * (x - y) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hcomb : (a * x + b * y - ρ₁) ^ 2 ≤ a * (x - ρ₁) ^ 2 + b * (y - ρ₁) ^ 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hcomb hγ]

/-- Convexity of the Table 1 Kullback–Leibler terminal penalty $\gamma r \log(r / \rho_1)$ on
$[0, \infty)$ for $\gamma \ge 0$ and $\rho_1 > 0$. -/
theorem convexOn_table1KLTerminal {γ ρ₁ : ℝ} (hγ : 0 ≤ γ) (hρ₁ : 0 < ρ₁) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun r ↦ γ * (r * Real.log (r / ρ₁))) := by
  have hlin : ConvexOn ℝ (Ici (0 : ℝ)) (fun r : ℝ ↦ -(Real.log ρ₁ * r)) :=
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq (by simp [smul_eq_mul]; ring)⟩
  refine ((Real.convexOn_mul_log.add hlin).smul hγ).congr fun r hr ↦ ?_
  rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hrp
  · simp
  · simp only [Pi.add_apply, smul_eq_mul, Real.log_div hrp.ne' hρ₁.ne']; ring

/-- Joint convexity of the scalar MFC momentum integrand
$(m, n, s, \rho) \mapsto \frac{\|m\|^2}{2 V_1(\rho)} + \frac{|s|^2}{2 V_2(\rho)} +
\frac{\beta^2 \|n\|^2}{2 V_3(\rho)} - F(\rho)$ on $\mathbb{R}^d \times \mathbb{R}^d \times
\mathbb{R} \times [0, \infty)$ when $V_1, V_2, V_3$ are positive concave and $F$ is concave. -/
theorem convexOn_scalarMFCMomentumIntegrand_pos {d : ℕ} {V₁ V₂ V₃ F : ℝ → ℝ}
    (hV₁ : ConcaveOn ℝ (Ici 0) V₁) (hV₁_pos : ∀ r ∈ Ici 0, 0 < V₁ r)
    (hV₂ : ConcaveOn ℝ (Ici 0) V₂) (hV₂_pos : ∀ r ∈ Ici 0, 0 < V₂ r)
    (hV₃ : ConcaveOn ℝ (Ici 0) V₃) (hV₃_pos : ∀ r ∈ Ici 0, 0 < V₃ r)
    (hF : ConcaveOn ℝ (Ici 0) F) (β : ℝ) :
    ConvexOn ℝ (univ ×ˢ (univ ×ˢ (univ ×ˢ Ici (0 : ℝ))))
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ × ℝ ↦
        ‖q.1‖ ^ 2 / (2 * V₁ q.2.2.2) + |q.2.2.1| ^ 2 / (2 * V₂ q.2.2.2) +
          β ^ 2 * ‖q.2.1‖ ^ 2 / (2 * V₃ q.2.2.2) - F q.2.2.2) := by
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ × ℝ) :=
    univ ×ˢ (univ ×ˢ (univ ×ˢ Ici (0 : ℝ)))
  have hS : Convex ℝ S :=
    (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).prod
      ((convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).prod
        ((convex_univ (𝕜 := ℝ) (E := ℝ)).prod (convex_Ici 0)))
  let L₁ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ × ℝ →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d) × ℝ :=
    ⟨⟨fun q ↦ (q.1, q.2.2.2), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let L₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    ⟨⟨fun q ↦ (q.2.2.1, q.2.2.2), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let L₃ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ × ℝ →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d) × ℝ :=
    ⟨⟨fun q ↦ (q.2.1, q.2.2.2), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let Lρ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ × ℝ →ₗ[ℝ] ℝ :=
    ⟨⟨fun q ↦ q.2.2.2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hc1 := (((Convex.convexOn_norm_sq_div hV₁ hV₁_pos).comp_linearMap L₁).subset
    (s := S) (t := L₁ ⁻¹' (univ ×ˢ Ici 0)) (fun q hq ↦ ⟨mem_univ _, hq.2.2.2⟩) hS).smul
    (by positivity : (0 : ℝ) ≤ 1 / 2)
  have hc2 := (((Convex.convexOn_norm_sq_div hV₂ hV₂_pos).comp_linearMap L₂).subset
    (s := S) (t := L₂ ⁻¹' (univ ×ˢ Ici 0)) (fun q hq ↦ ⟨mem_univ _, hq.2.2.2⟩) hS).smul
    (by positivity : (0 : ℝ) ≤ 1 / 2)
  have hc3 := (((Convex.convexOn_norm_sq_div hV₃ hV₃_pos).comp_linearMap L₃).subset
    (s := S) (t := L₃ ⁻¹' (univ ×ˢ Ici 0)) (fun q hq ↦ ⟨mem_univ _, hq.2.2.2⟩) hS).smul
    (by positivity : (0 : ℝ) ≤ β ^ 2 / 2)
  have hcF : ConvexOn ℝ S (fun q ↦ -F q.2.2.2) :=
    (hF.neg.comp_linearMap Lρ).subset (fun _ hq ↦ hq.2.2.2) hS
  refine (((hc1.add hc2).add hc3).add hcF).congr fun q _ ↦ ?_
  change (1 / 2 : ℝ) * (‖q.1‖ ^ 2 / V₁ q.2.2.2) + (1 / 2 : ℝ) * (‖q.2.2.1‖ ^ 2 / V₂ q.2.2.2) +
      (β ^ 2 / 2) * (‖q.2.1‖ ^ 2 / V₃ q.2.2.2) + (-F q.2.2.2) = _
  rw [Real.norm_eq_abs]; ring

end Table1

/-! ### 2. Mean Field Planning Penalty and `urOMT` Comparison -/

section Comparisons

/-- On trajectories reaching the target terminal density $\rho(T, \cdot) = \rho_1$ on $\Omega$,
the penalized scalar MFC objective with $G_\gamma(u) = \gamma \int_\Omega (u - \rho_1)^2$ is
independent of $\gamma$ and equals the $G = 0$ planning objective. -/
theorem scalarMFC_planning_obj_indep {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (V₁ V₂ V₃ : ℝ → ℝ) (E_ener F_pot : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T β γ : ℝ) (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (hterm : EqOn (ρ T) ρ₁ Ω) :
    scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot
        (fun u ↦ γ * ∫ x in Ω, (u x - ρ₁ x) ^ 2) varE T β ρ₀ ρ m s =
      scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot (fun _ ↦ 0) varE T β ρ₀ ρ m s := by
  have hzero : ∫ x in Ω, (ρ T x - ρ₁ x) ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hterm hx]
  simp only [scalarMFCMomentumObj_apply, hzero, mul_zero]

/-- Explicit lower bound on the unpenalized ($G = 0$) scalar MFC momentum objective when the
kinetic cost is nonnegative, $F_{\mathrm{pot}} \le M_F$, and
$\beta (\mathcal{E}(\rho_T) - \mathcal{E}(\rho_0)) \ge E_{\min}$. -/
theorem scalarMFC_planning_lower_bound {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) {D : GaussGreenBundle d} {V₁ V₂ V₃ : ℝ → ℝ}
    {E_ener F_pot : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {T β : ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ T β ρ₀ ρ m s)
    (hF_int : IntervalIntegrable (fun t ↦ F_pot (ρ t)) volume 0 T)
    {M_F E_min : ℝ} (hF_le : ∀ t ∈ Icc 0 T, F_pot (ρ t) ≤ M_F)
    (hE_ge : E_min ≤ β * (E_ener (ρ T) - E_ener ρ₀)) :
    -T * M_F + E_min ≤
      scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot (fun _ ↦ 0) varE T β ρ₀ ρ m s := by
  rw [isScalarMFCMomentumAdmissible_iff] at hadm
  rcases hadm with ⟨hT, hβ, _, _, _, _, hpos, _, _, _⟩
  have hkin_nn : 0 ≤ ∫ t in (0 : ℝ)..T, ∫ x in Ω,
      (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
        β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) +
        (β ^ 2 / 2) * (varE (ρ t) x) ^ 2 * V₂ (ρ t x)) := by
    refine intervalIntegral.integral_nonneg hT.le fun t ht ↦
      setIntegral_nonneg hΩm fun x hx ↦ ?_
    obtain ⟨_, h1, h2, h3⟩ := hpos t ht x (subset_closure hx)
    have ht1 : 0 ≤ ‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) := by positivity
    have ht2 : 0 ≤ |s t x| ^ 2 / (2 * V₂ (ρ t x)) := by positivity
    have ht3 : 0 ≤ β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) := by
      rcases h3 with rfl | h3p
      · simp
      · positivity
    have ht4 : 0 ≤ (β ^ 2 / 2) * (varE (ρ t) x) ^ 2 * V₂ (ρ t x) := by positivity
    linarith
  have hF_bd : ∫ t in (0 : ℝ)..T, F_pot (ρ t) ≤ T * M_F := by
    have h1 := intervalIntegral.integral_mono_on hT.le hF_int intervalIntegrable_const hF_le
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  rw [scalarMFCMomentumObj_apply]; linarith

/-- As the quadratic terminal penalty parameter $\gamma \to +\infty$, any family of trajectories
whose unpenalized momentum objective is uniformly bounded below and whose penalized objective is
uniformly bounded above satisfies $\int_\Omega (\rho_\gamma(T, x) - \rho_1(x))^2\,dx \to 0$. -/
theorem scalarMFC_planning_penalty_tendsto_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (V₁ V₂ V₃ : ℝ → ℝ)
    (E_ener F_pot : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (T β : ℝ) (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (c₀ C : ℝ)
    (hlb : ∀ᶠ γ in atTop,
      c₀ ≤ scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot (fun _ ↦ 0) varE T β ρ₀
        (ρ γ) (m γ) (s γ))
    (hub : ∀ᶠ γ in atTop,
      scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot
        (fun u ↦ γ * ∫ x in Ω, (u x - ρ₁ x) ^ 2) varE T β ρ₀ (ρ γ) (m γ) (s γ) ≤ C) :
    Tendsto (fun γ : ℝ ↦ ∫ x in Ω, (ρ γ T x - ρ₁ x) ^ 2) atTop (𝓝 0) := by
  have hle : ∀ᶠ γ : ℝ in atTop, ∫ x in Ω, (ρ γ T x - ρ₁ x) ^ 2 ≤ (C - c₀) / γ := by
    filter_upwards [hlb, hub, eventually_gt_atTop (0 : ℝ)] with γ hlow hhigh hγ
    have hdiff : γ * ∫ x in Ω, (ρ γ T x - ρ₁ x) ^ 2 =
        scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot
            (fun u ↦ γ * ∫ x in Ω, (u x - ρ₁ x) ^ 2) varE T β ρ₀ (ρ γ) (m γ) (s γ) -
          scalarMFCMomentumObj Ω V₁ V₂ V₃ E_ener F_pot (fun _ ↦ 0) varE T β ρ₀
            (ρ γ) (m γ) (s γ) := by
      simp only [scalarMFCMomentumObj_apply]; ring
    rw [le_div_iff₀ hγ, mul_comm]; linarith
  exact squeeze_zero' (Eventually.of_forall fun γ ↦ setIntegral_nonneg hΩm fun x _ ↦ sq_nonneg _)
    hle (tendsto_const_nhds.div_atTop tendsto_id)

/-- Simplified local-potential momentum objective appearing in the numerical formulation of the
scalar reaction-diffusion MFC problem. -/
def scalarSimplifiedObj {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V₁ V₃ : ℝ → ℝ) (V₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T β : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in Ω,
    (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ t x (ρ t x)) +
      β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) - F t x (ρ t x))) +
    ∫ x in Ω, G x (ρ T x)

/-- Definitional unfolding of `scalarSimplifiedObj`. -/
theorem scalarSimplifiedObj_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V₁ V₃ : ℝ → ℝ) (V₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T β : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarSimplifiedObj Ω V₁ V₃ V₂ F G T β ρ m s =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ t x (ρ t x)) +
          β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) - F t x (ρ t x))) +
        ∫ x in Ω, G x (ρ T x) := by rfl

/-- Evaluation formula for `scalarSimplifiedObj`. -/
@[simp, grind =] theorem scalarSimplifiedObj_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (V₁ V₃ : ℝ → ℝ) (V₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T β : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarSimplifiedObj Ω V₁ V₃ V₂ F G T β ρ m s =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ t x (ρ t x)) +
          β ^ 2 * ‖gradient (ρ t) x‖ ^ 2 / (2 * V₃ (ρ t x)) - F t x (ρ t x))) +
        ∫ x in Ω, G x (ρ T x) := by rfl

/-- Unbalanced regularized optimal mass transport (`urOMT`) objective with $V_1(\rho) =
V_3(\rho) = \rho$, $V_2(t, x, \rho) = \alpha(t, x)\rho$, $F = 0$, and the extra
$\int_0^T\int_\Omega \beta s \log(\rho)\,dx\,dt$ term. -/
def urOMTObj {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T β : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  scalarSimplifiedObj Ω id id (fun t x r ↦ α t x * r) (fun _ _ _ ↦ 0) G T β ρ m s +
    ∫ t in (0 : ℝ)..T, ∫ x in Ω, β * s t x * Real.log (ρ t x)

/-- Definitional unfolding of `urOMTObj`. -/
theorem urOMTObj_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T β : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    urOMTObj Ω α G T β ρ m s =
      scalarSimplifiedObj Ω id id (fun t x r ↦ α t x * r) (fun _ _ _ ↦ 0) G T β ρ m s +
        ∫ t in (0 : ℝ)..T, ∫ x in Ω, β * s t x * Real.log (ρ t x) := by rfl

/-- Evaluation formula for `urOMTObj`. -/
@[simp, grind =] theorem urOMTObj_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T β : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    urOMTObj Ω α G T β ρ m s =
      scalarSimplifiedObj Ω id id (fun t x r ↦ α t x * r) (fun _ _ _ ↦ 0) G T β ρ m s +
        ∫ t in (0 : ℝ)..T, ∫ x in Ω, β * s t x * Real.log (ρ t x) := by rfl

/-- Exact discrepancy between the `urOMT` objective and the simplified scalar MFC objective with
$V_1(\rho) = V_3(\rho) = \rho$, $V_2(t,x,\rho) = \alpha(t,x)\rho$, and $F = 0$. -/
theorem urOMT_objective_diff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (T β : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    urOMTObj Ω α G T β ρ m s -
        scalarSimplifiedObj Ω id id (fun t x r ↦ α t x * r) (fun _ _ _ ↦ 0) G T β ρ m s =
      ∫ t in (0 : ℝ)..T, ∫ x in Ω, β * s t x * Real.log (ρ t x) := by
  rw [urOMTObj_apply]; ring

private lemma contDiff_one_log_ext {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ 1 (fun r : ℝ ↦ if r ≤ a then Real.log a + (r - a) / a else Real.log r) := by
  let g : ℝ → ℝ := fun r ↦ if r ≤ a then Real.log a + (r - a) / a else Real.log r
  let g' : ℝ → ℝ := fun r ↦ if r ≤ a then a⁻¹ else r⁻¹
  have hderiv : ∀ r : ℝ, HasDerivAt g (g' r) r := fun r ↦ by
    rcases lt_trichotomy r a with hr | heq | hr
    · simp only [g', hr.le, ↓reduceIte]
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.log a + (u - a) / a) a⁻¹ r := by
        simpa using (((hasDerivAt_id r).sub_const a).div_const a).const_add (Real.log a)
      refine h1.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hr) fun u hu ↦ ?_)
      simp [g, le_of_lt hu]
    · rw [heq]
      simp only [g', le_rfl, ↓reduceIte]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have hrlog : HasDerivAt Real.log a⁻¹ a := Real.hasDerivAt_log ha.ne'
      rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds] at hrlog
      filter_upwards [hrlog ε hε, self_mem_nhdsWithin] with δ hδ (h0 : δ ≠ 0)
      by_cases hle : δ ≤ 0
      · have h1 : a + δ ≤ a := by linarith
        have hval : δ⁻¹ * (g (a + δ) - g a) - a⁻¹ = 0 := by
          simp only [g, h1, le_rfl, ↓reduceIte]
          field_simp [h0, ha.ne']; ring
        simpa [Real.dist_eq, smul_eq_mul, hval] using hε
      · have h1 : ¬ (a + δ ≤ a) := by linarith
        have h2 : g (a + δ) - g a = Real.log (a + δ) - Real.log a := by
          simp only [g, h1, le_rfl, ↓reduceIte]; ring
        simpa [Real.dist_eq, h2] using hδ
    · have h1 : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log (ha.trans hr).ne'
      simp only [g', not_le.mpr hr, ↓reduceIte]
      exact h1.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hr) fun u hu ↦ by
        simp [g, not_le.mpr hu])
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hderiv r).differentiableAt, ?_⟩
  rw [show deriv g = g' from funext fun r ↦ (hderiv r).deriv]
  have heq : g' = fun r ↦ (max r a)⁻¹ := funext fun r ↦ by
    dsimp only [g']
    by_cases hr : r ≤ a
    · simp [hr]
    · simp [hr, max_eq_left (le_of_not_ge hr)]
  rw [heq]
  exact continuousOn_inv₀.comp_continuous (continuous_id.max continuous_const)
    fun r ↦ (lt_of_lt_of_le ha (le_max_right r a)).ne'

/-- Integration-by-parts decomposition of the additional `urOMT` term
$\int_0^T\int_\Omega s\log\rho\,dx\,dt$ along any positive smooth solution of the
continuity-reaction law $\partial_t\rho + \nabla\cdot m - s = 0$ with $m \cdot \nu = 0$. -/
theorem urOMT_diffusion_flux_identity {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) {T : ℝ} (hT : 0 < T)
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (hm : ContDiff ℝ 1 (Function.uncurry m))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 < ρ t x)
    (hpde : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
      deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x = 0)
    (hbc : ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m t x, D.outwardNormal x⟫_ℝ = 0)
    (hinit : ∀ x ∈ Ω, ρ 0 x = ρ₀ x) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, s t x * Real.log (ρ t x)) =
      (∫ x in Ω, (ρ T x * (Real.log (ρ T x) - 1) - ρ₀ x * (Real.log (ρ₀ x) - 1))) -
        ∫ t in (0 : ℝ)..T, ∫ x in Ω, ⟪m t x, gradient (ρ t) x⟫_ℝ / ρ t x := by
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_bdd hΩb
  rcases (closure Ω).eq_empty_or_nonempty with hcl_empty | ⟨x₀, hx₀⟩
  · have hΩ_empty : Ω = ∅ := subset_empty_iff.mp (subset_closure.trans_eq hcl_empty)
    rw [hΩ_empty]; simp
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  have hKne : K.Nonempty := ⟨(0, x₀), left_mem_Icc.mpr hT.le, hx₀⟩
  obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_Icc.prod hΩb.isCompact_closure).exists_isMinOn
    hKne hρ.continuous.continuousOn
  have hp₀_pos : 0 < ρ p₀.1 p₀.2 := hpos p₀.1 hp₀.1 p₀.2 hp₀.2
  let a : ℝ := ρ p₀.1 p₀.2 / 2
  have ha_pos : 0 < a := half_pos hp₀_pos
  have ha_lt : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, a < ρ t x := fun t ht x hx ↦ by
    have hle : ρ p₀.1 p₀.2 ≤ ρ t x := hmin (show (t, x) ∈ K from ⟨ht, hx⟩)
    dsimp only [a]; linarith
  let g : ℝ → ℝ := fun r ↦ if r ≤ a then Real.log a + (r - a) / a else Real.log r
  have hg_cd : ContDiff ℝ 1 g := contDiff_one_log_ext ha_pos
  have hg_eq : ∀ {r : ℝ}, a < r → g r = Real.log r := fun hr ↦ by simp [g, not_le.mpr hr]
  have hρt_cont := continuous_deriv_time_kkt hρ
  have hgrad_cont := continuous_space_gradient_kkt hρ
  have hdiv_cont := continuous_space_fderivDivergence_kkt hm
  have hdt_int : (∫ t in (0 : ℝ)..T, ∫ x in Ω, deriv (fun u ↦ ρ u x) t * Real.log (ρ t x)) =
      ∫ x in Ω, (ρ T x * (Real.log (ρ T x) - 1) - ρ₀ x * (Real.log (ρ₀ x) - 1)) := by
    let Ent : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      ρ t x * (Real.log (ρ t x) - 1)
    let dtEnt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      deriv (fun u ↦ ρ u x) t * Real.log (ρ t x)
    have hρ_maps : MapsTo (Function.uncurry ρ) K (Ioi 0) :=
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ hpos t ht x hx
    have hEnt_c : ContinuousOn (Function.uncurry Ent) K :=
      hρ.continuous.continuousOn.mul
        ((Real.continuousOn_log.comp hρ.continuous.continuousOn
          fun p hp ↦ (hρ_maps hp).ne').sub continuousOn_const)
    have hdtEnt_c : ContinuousOn (Function.uncurry dtEnt) K :=
      hρt_cont.continuousOn.mul
        (Real.continuousOn_log.comp hρ.continuous.continuousOn fun p hp ↦ (hρ_maps hp).ne')
    have hEnt_cont : ContinuousOn (fun t ↦ ∫ x in Ω, Ent t x) (Icc 0 T) :=
      continuousOn_setIntegral_kkt hΩm hΩb hEnt_c
    have hdt_int_able : IntervalIntegrable (fun t ↦ ∫ x in Ω, dtEnt t x) volume 0 T :=
      intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hdtEnt_c
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) T,
        HasDerivAt (fun u ↦ ∫ x in Ω, Ent u x) (∫ x in Ω, dtEnt t x) t := fun t ht ↦ by
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
      let δ := δ₂ / 2
      have hδ_pos : 0 < δ := half_pos hδ₂_pos
      have hδ_lt : δ < δ₂ := half_lt_self hδ₂_pos
      have hball_Icc : ∀ u ∈ ball t δ, u ∈ Icc 0 T := fun u hu ↦
        Ioo_subset_Icc_self (hδ₂ (lt_trans (mem_ball.mp hu) hδ_lt))
      have hball_sub : ∀ u ∈ ball t δ, ∀ x ∈ closure Ω, a < ρ u x := fun u hu x hx ↦
        ha_lt u (hball_Icc u hu) x hx
      let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc (t - δ) (t + δ) ×ˢ closure Ω
      have hS_Icc : ∀ u ∈ Icc (t - δ) (t + δ), u ∈ Icc 0 T := fun u hu ↦ by
        have hlt : u ∈ ball t δ₂ := by
          rw [mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact Ioo_subset_Icc_self (hδ₂ hlt)
      have hS_pos : MapsTo (Function.uncurry ρ) S (Ioi 0) := fun ⟨u, x⟩ ⟨hu, hx⟩ ↦
        ha_pos.trans (ha_lt u (hS_Icc u hu) x hx)
      have hdtEnt_S : ContinuousOn (Function.uncurry dtEnt) S :=
        hρt_cont.continuousOn.mul
          (Real.continuousOn_log.comp hρ.continuous.continuousOn fun p hp ↦ (hS_pos hp).ne')
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t - δ) (b := t + δ)).prod
        hΩb.isCompact_closure).exists_bound_of_continuousOn hdtEnt_S
      have hae_meas : ∀ᶠ u in 𝓝 t,
          AEStronglyMeasurable (fun x ↦ Ent u x) (volume.restrict Ω) :=
        Eventually.mono (ball_mem_nhds t hδ_pos) fun u hu ↦
          (((hρ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
            ((Real.continuousOn_log.comp
              (hρ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
              fun x hx ↦ (ha_pos.trans (hball_sub u hu x hx)).ne').sub
              continuousOn_const)).aestronglyMeasurable
            isClosed_closure.measurableSet).mono_measure
            (Measure.restrict_mono subset_closure le_rfl)
      have hEnt_int : IntegrableOn (fun x ↦ Ent t x) Ω volume :=
        integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hEnt_c (Ioo_subset_Icc_self ht))
      have hdtEnt_meas : AEStronglyMeasurable (fun x ↦ dtEnt t x) (volume.restrict Ω) :=
        ((continuousOn_slice_kkt hdtEnt_c (Ioo_subset_Icc_self ht)).aestronglyMeasurable
          isClosed_closure.measurableSet).mono_measure (Measure.restrict_mono subset_closure le_rfl)
      have hbd : ∀ᵐ x ∂volume.restrict Ω, ∀ u ∈ ball t δ, ‖dtEnt u x‖ ≤ M := by
        filter_upwards [ae_restrict_mem hΩm] with x hx u hu
        rw [mem_ball, Real.dist_eq, abs_sub_lt_iff] at hu
        exact hM (u, x) ⟨⟨by linarith, by linarith⟩, subset_closure hx⟩
      have hdf : ∀ᵐ x ∂volume.restrict Ω, ∀ u ∈ ball t δ,
          HasDerivAt (fun v ↦ Ent v x) (dtEnt u x) u := by
        filter_upwards [ae_restrict_mem hΩm] with x hx u hu
        have hpos_ux : 0 < ρ u x := ha_pos.trans (hball_sub u hu x (subset_closure hx))
        have hdρ := hasDerivAt_uncurry_time_kkt hρ u x
        have hlog : HasDerivAt (fun r : ℝ ↦ r * (Real.log r - 1)) (Real.log (ρ u x)) (ρ u x) := by
          have hl := (hasDerivAt_id (ρ u x)).mul ((Real.hasDerivAt_log hpos_ux.ne').sub_const 1)
          refine hl.congr_deriv ?_
          simp only [id_eq, one_mul]; rw [mul_inv_cancel₀ hpos_ux.ne']; ring
        refine (hlog.comp u hdρ).congr_deriv ?_
        dsimp only [dtEnt]; rw [hdρ.deriv, mul_comm]
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Ent) (F' := dtEnt)
        (ball_mem_nhds t hδ_pos) hae_meas hEnt_int hdtEnt_meas hbd
        (integrable_const M) hdf).2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      hEnt_cont (fun t ht ↦ hderiv t ht) hdt_int_able
    have h1 : IntegrableOn (fun x ↦ Ent T x) Ω volume :=
      integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hEnt_c (right_mem_Icc.mpr hT.le))
    have h2 : IntegrableOn (fun x ↦ Ent 0 x) Ω volume :=
      integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hEnt_c (left_mem_Icc.mpr hT.le))
    rw [hftc, ← integral_sub h1 h2]
    exact setIntegral_congr_fun hΩm fun x hx ↦ by simp only [Ent, hinit x hx]
  have hdiv_int : (∫ t in (0 : ℝ)..T, ∫ x in Ω, fderivDivergence (m t) x * Real.log (ρ t x)) =
      - ∫ t in (0 : ℝ)..T, ∫ x in Ω, ⟪m t x, gradient (ρ t) x⟫_ℝ / ρ t x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    have hφ_cd : ContDiff ℝ 1 (fun x ↦ g (ρ t x)) :=
      hg_cd.comp (contDiff_slice_snd_kkt hρ t)
    have hm_cd : ContDiff ℝ 1 (m t) := contDiff_slice_snd_kkt hm t
    have hibp := integral_mul_fderivDivergence_eq_neg_integral_inner_gradient hD hφ_cd hm_cd
      (hbc t ht)
    have hleft : ∫ x in Ω, fderivDivergence (m t) x * Real.log (ρ t x) =
        ∫ x in Ω, g (ρ t x) * fderivDivergence (m t) x :=
      setIntegral_congr_fun hΩm fun x hx ↦ by
        rw [hg_eq (ha_lt t ht x (subset_closure hx)), mul_comm]
    have hright : ∫ x in Ω, ⟪gradient (fun y ↦ g (ρ t y)) x, m t x⟫_ℝ =
        ∫ x in Ω, ⟪m t x, gradient (ρ t) x⟫_ℝ / ρ t x :=
      setIntegral_congr_fun hΩm fun x hx ↦ by
        have hpos_tx : a < ρ t x := ha_lt t ht x (subset_closure hx)
        have hρ_tx_pos : 0 < ρ t x := ha_pos.trans hpos_tx
        have hnhds : {y : EuclideanSpace ℝ (Fin d) | a < ρ t y} ∈ 𝓝 x :=
          (isOpen_Ioi.preimage (contDiff_slice_snd_kkt hρ t).continuous).mem_nhds hpos_tx
        have hgrad_at : HasGradientAt (fun y ↦ g (ρ t y)) ((ρ t x)⁻¹ • gradient (ρ t) x) x := by
          have hg0 : HasGradientAt (fun y ↦ Real.log (ρ t y)) ((ρ t x)⁻¹ • gradient (ρ t) x) x :=
            (Real.hasDerivAt_log hρ_tx_pos.ne').comp_hasGradientAt
              (((contDiff_slice_snd_kkt hρ t).differentiable one_ne_zero x).hasGradientAt)
          exact hg0.congr_of_eventuallyEq (Eventually.mono hnhds fun y (hy : a < ρ t y) ↦ hg_eq hy)
        rw [hgrad_at.gradient, real_inner_smul_left, real_inner_comm, div_eq_inv_mul]
    rw [hleft, hibp, hright]
  have hρ_maps : MapsTo (Function.uncurry ρ) K (Ioi 0) := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ hpos t ht x hx
  have hlog_c : ContinuousOn (Function.uncurry fun t x ↦ Real.log (ρ t x)) K :=
    Real.continuousOn_log.comp hρ.continuous.continuousOn fun p hp ↦ (hρ_maps hp).ne'
  have hdt_log_c : ContinuousOn (Function.uncurry fun t x ↦
      deriv (fun u ↦ ρ u x) t * Real.log (ρ t x)) K :=
    hρt_cont.continuousOn.mul hlog_c
  have hdiv_log_c : ContinuousOn (Function.uncurry fun t x ↦
      fderivDivergence (m t) x * Real.log (ρ t x)) K :=
    hdiv_cont.continuousOn.mul hlog_c
  have hi_dt := intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hdt_log_c
  have hi_div := intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hdiv_log_c
  have hs_eq : (∫ t in (0 : ℝ)..T, ∫ x in Ω, s t x * Real.log (ρ t x)) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, deriv (fun u ↦ ρ u x) t * Real.log (ρ t x)) +
        ∫ t in (0 : ℝ)..T, ∫ x in Ω, fderivDivergence (m t) x * Real.log (ρ t x) := by
    rw [← intervalIntegral.integral_add hi_dt hi_div]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    have h1 := integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hdt_log_c ht)
    have h2 := integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hdiv_log_c ht)
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun hΩm fun x hx ↦ ?_
    linear_combination -Real.log (ρ t x) * hpde t ht x hx
  linarith

end Comparisons

/-! ### 3. Concrete Gauss–Green Unit-Ball Witness for Scalar MFC KKT and Infima -/

section BallWitness

/-- Concrete unit-ball Gauss–Green witness ($d \ge 1$) inhabiting the scalar velocity formulation,
momentum reformulation, `(SBPI)` KKT system, directional Gâteaux critical-point stationarity,
and finite infimum equality `scalarMFCVelocityInf = scalarMFCMomentumInf < ⊤`. -/
theorem exists_ball_scalarMFC_witness {d : ℕ} (hd : 1 ≤ d) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1
    let D : GaussGreenBundle d := ballGaussGreenBundle d 0 1
    let V₁ : ℝ → ℝ := fun r ↦ r + 1
    let V₂ : ℝ → ℝ := fun r ↦ r + 1
    let e : ℝ → ℝ := fun r ↦ (r - 1) ^ 2 / 2
    let V₃ : ℝ → ℝ := v3OfHessian V₁ (deriv (deriv e))
    let E_ener : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := integralFunctional Ω e
    let varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun u x ↦ deriv e (u x)
    let F_pot : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun _ ↦ 0
    let G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun _ ↦ 0
    let varG : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0
    let varFI : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0
    ∃ (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
      (ρ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
      (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      IsScalarMFCVelocityAdmissible Ω D V₁ V₂ varE 1 1 ρ₀ ρ m s ∧
      IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ 1 1 ρ₀ ρ
        (smfcMomentumFlux 1 V₁ varE ρ m) (smfcMomentumSource 1 V₂ varE ρ s) ∧
      IsScalarMFCSBPI Ω D V₁ V₂ 1 1 ρ₀ varE varG varFI ρ φ m s ∧
      IsScalarKKTCriticalPoint Ω D V₁ V₂ E_ener F_pot G_term varE 1 1 ρ₀ ρ m s (ρ 1) φ ∧
      scalarMFCVelocityInf Ω D V₁ V₂ F_pot G_term varE 1 1 ρ₀ =
        scalarMFCMomentumInf Ω D V₁ V₂ V₃ E_ener F_pot G_term varE 1 1 ρ₀ ∧
      scalarMFCVelocityInf Ω D V₁ V₂ F_pot G_term varE 1 1 ρ₀ < ⊤ := by
  classical
  intro Ω D V₁ V₂ e V₃ E_ener varE F_pot G_term varG varFI
  have hΩ_open : IsOpen Ω := isOpen_ball
  have hΩ_m : MeasurableSet Ω := hΩ_open.measurableSet
  have hΩ_b : Bornology.IsBounded Ω := isBounded_ball
  have hD : IsGaussGreenBoundaryDomain Ω D := isGaussGreenBoundaryDomain_ball hd 0 zero_lt_one
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_bdd hΩ_b
  have hde : deriv e = fun r ↦ r - 1 := funext fun r ↦ by
    have hd1 : HasDerivAt e (r - 1) r := by
      have hsub : HasDerivAt (fun u : ℝ ↦ u - 1) 1 r := (hasDerivAt_id r).sub_const 1
      have hsq : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2 / 2) (2 * (r - 1) ^ (2 - 1) * 1 / 2) r :=
        (hsub.pow 2).div_const 2
      exact hsq.congr_deriv (by ring)
    exact hd1.deriv
  have hd2e : deriv (deriv e) = fun _ ↦ 1 := by rw [hde]; ext r; simp
  have he_cd : ContDiff ℝ 3 e := ((contDiff_id.sub contDiff_const).pow 2).div_const 2
  have hV₁_cd : ContDiff ℝ 1 V₁ := contDiff_id.add contDiff_const
  have hV₂_cd : ContDiff ℝ 1 V₂ := contDiff_id.add contDiff_const
  have he2 : (1 : ℝ) = 0 ∨ ∀ r ∈ Ici (0 : ℝ), deriv (deriv e) r ≠ 0 :=
    Or.inr fun _ _ ↦ by rw [hd2e]; exact one_ne_zero
  let ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
  let ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
  let φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0
  let m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
  let s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0
  have hgrad_varE : ∀ t, gradient (varE (ρ t)) = 0 := fun _ ↦ by
    ext x; simp [varE, hde, ρ]
  have hvadm : IsScalarMFCVelocityAdmissible Ω D V₁ V₂ varE 1 1 ρ₀ ρ m s := by
    rw [isScalarMFCVelocityAdmissible_iff]
    refine ⟨zero_lt_one, zero_le_one, hD, contDiff_const, contDiff_const, contDiff_const,
      fun _ _ _ _ ↦ ⟨zero_le_one, by dsimp [V₁, ρ]; norm_num, by dsimp [V₂, ρ]; norm_num⟩,
      fun t _ x _ ↦ by simp [ρ, m, s, varE, hde, fderivDivergence_apply],
      fun t _ x _ ↦ by simp [m, hgrad_varE t], fun _ _ ↦ rfl⟩
  have hmadm : IsScalarMFCMomentumAdmissible Ω D V₁ V₂ V₃ 1 1 ρ₀ ρ
      (smfcMomentumFlux 1 V₁ varE ρ m) (smfcMomentumSource 1 V₂ varE ρ s) :=
    (isScalarMFCVelocityAdmissible_iff_momentum hV₁_cd hV₂_cd he_cd he2).mp hvadm
  have hsbpi : IsScalarMFCSBPI Ω D V₁ V₂ 1 1 ρ₀ varE varG varFI ρ φ m s := by
    rw [isScalarMFCSBPI_iff]
    refine ⟨fun _ _ _ _ ↦ by simp [m, φ], fun _ _ _ _ ↦ by simp [s, φ],
      fun _ _ _ _ ↦ by simp [φ],
      fun _ _ _ _ ↦ by simp [ρ, φ, fderivDivergence_apply],
      fun _ _ _ _ ↦ by simp [φ, varFI], fun _ _ ↦ rfl,
      fun _ _ ↦ by simp [φ, varG, varE, hde, ρ]⟩
  have hvarFI : ∀ η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ (Function.uncurry η) →
      HasDerivAt (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..1,
        (((1 : ℝ) ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (fun x ↦ ρ t x + ε * η t x)
          (gradient (varE (fun x ↦ ρ t x + ε * η t x)))
          (varE (fun x ↦ ρ t x + ε * η t x)) - F_pot (fun x ↦ ρ t x + ε * η t x)))
        (- ∫ t in (0 : ℝ)..1, ∫ x in Ω, varFI (ρ t) x * η t x) 0 := fun η hη ↦ by
    have hη1 : ContDiff ℝ 1 (Function.uncurry η) := hη.of_le (by simp)
    have hgradη_c := continuous_space_gradient_kkt hη1
    let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 1 ×ˢ closure Ω
    have hKc : IsCompact K := isCompact_Icc.prod hΩ_b.isCompact_closure
    obtain ⟨M₁, hM₁⟩ := hKc.exists_bound_of_continuousOn hη1.continuous.continuousOn
    obtain ⟨M₂, hM₂⟩ := hKc.exists_bound_of_continuousOn hgradη_c.continuousOn
    have hM₁_nn : 0 ≤ M₁ := by
      have h0 : (0, (0 : EuclideanSpace ℝ (Fin d))) ∈ K :=
        ⟨left_mem_Icc.mpr zero_le_one, subset_closure (mem_ball_self zero_lt_one)⟩
      exact (norm_nonneg _).trans (hM₁ _ h0)
    have hM₂_nn : 0 ≤ M₂ := by
      have h0 : (0, (0 : EuclideanSpace ℝ (Fin d))) ∈ K :=
        ⟨left_mem_Icc.mpr zero_le_one, subset_closure (mem_ball_self zero_lt_one)⟩
      exact (norm_nonneg _).trans (hM₂ _ h0)
    let C : ℝ := (1 / 2) * (M₂ ^ 2 * (2 + M₁) + M₁ ^ 2 * (2 + M₁)) * (volume Ω).toReal
    have hC_nn : 0 ≤ C := by positivity
    have hvarE_pert : ∀ (ε t : ℝ),
        varE (fun z ↦ ρ t z + ε * η t z) = fun z ↦ ε * η t z := fun ε t ↦ by
      ext z; dsimp [varE, ρ]; rw [hde]; ring
    have hgrad_pert : ∀ (ε t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        gradient (varE (fun z ↦ ρ t z + ε * η t z)) x = ε • gradient (η t) x := fun ε t x ↦ by
      rw [hvarE_pert]
      have hdm : HasDerivAt (fun r : ℝ ↦ ε * r) ε (η t x) := by
        simpa using (hasDerivAt_id (η t x)).const_mul ε
      exact (hdm.comp_hasGradientAt
        (((contDiff_slice_snd_kkt hη1 t).differentiable one_ne_zero x).hasGradientAt)).gradient
    have hbd : ∀ ε ∈ ball (0 : ℝ) 1,
        ‖(∫ t in (0 : ℝ)..1, (((1 : ℝ) ^ 2 / 2) *
          scalarFisherInfo Ω V₁ V₂ (fun x ↦ ρ t x + ε * η t x)
            (gradient (varE (fun x ↦ ρ t x + ε * η t x)))
            (varE (fun x ↦ ρ t x + ε * η t x)) - F_pot (fun x ↦ ρ t x + ε * η t x)))‖ ≤
          C * ε ^ 2 := by
      intro ε hε
      rw [mem_ball, Real.dist_eq, sub_zero] at hε
      have hε1 : |ε| ≤ 1 := hε.le
      have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ω,
          ‖(1 / 2 : ℝ) * (‖ε • gradient (η t) x‖ ^ 2 * V₁ (1 + ε * η t x) +
            (ε * η t x) ^ 2 * V₂ (1 + ε * η t x))‖ ≤
          (1 / 2) * (M₂ ^ 2 * (2 + M₁) + M₁ ^ 2 * (2 + M₁)) * ε ^ 2 := fun t ht x hx ↦ by
        have hKmem : (t, x) ∈ K := ⟨ht, subset_closure hx⟩
        have hη_b : |η t x| ≤ M₁ := hM₁ (t, x) hKmem
        have hg_b : ‖gradient (η t) x‖ ≤ M₂ := hM₂ (t, x) hKmem
        have hVbd : |V₁ (1 + ε * η t x)| ≤ 2 + M₁ := by
          have h1 : |ε * η t x| ≤ M₁ := by
            rw [abs_mul]; simpa using mul_le_mul hε1 hη_b (abs_nonneg _) zero_le_one
          dsimp [V₁]; rw [abs_le]
          constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
        have hsq1 : ‖gradient (η t) x‖ ^ 2 ≤ M₂ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (gradient (η t) x)]) hg_b
        have hsq2 : |η t x| ^ 2 ≤ M₁ ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (η t x)]) hη_b
        have hterm1 : |‖gradient (η t) x‖ ^ 2 * V₁ (1 + ε * η t x)| ≤ M₂ ^ 2 * (2 + M₁) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul hsq1 hVbd (abs_nonneg _) (sq_nonneg M₂)
        have hterm2 : |η t x ^ 2 * V₂ (1 + ε * η t x)| ≤ M₁ ^ 2 * (2 + M₁) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact mul_le_mul hsq2 hVbd (abs_nonneg _) (sq_nonneg M₁)
        have hadd : |‖gradient (η t) x‖ ^ 2 * V₁ (1 + ε * η t x) +
            η t x ^ 2 * V₂ (1 + ε * η t x)| ≤ M₂ ^ 2 * (2 + M₁) + M₁ ^ 2 * (2 + M₁) :=
          (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
        have hrew : (1 / 2 : ℝ) * (‖ε • gradient (η t) x‖ ^ 2 * V₁ (1 + ε * η t x) +
              (ε * η t x) ^ 2 * V₂ (1 + ε * η t x)) =
            (1 / 2 * ε ^ 2) * (‖gradient (η t) x‖ ^ 2 * V₁ (1 + ε * η t x) +
              η t x ^ 2 * V₂ (1 + ε * η t x)) := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
        rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_nonneg (by positivity)]
        calc (1 / 2 * ε ^ 2) * |‖gradient (η t) x‖ ^ 2 * V₁ (1 + ε * η t x) +
              η t x ^ 2 * V₂ (1 + ε * η t x)|
            ≤ (1 / 2 * ε ^ 2) * (M₂ ^ 2 * (2 + M₁) + M₁ ^ 2 * (2 + M₁)) :=
              mul_le_mul_of_nonneg_left hadd (by positivity)
          _ = _ := by ring
      have hηc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ η p.1 p.2) := hη1.continuous
      have hVc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ 1 + ε * η p.1 p.2 + 1) :=
        (continuous_const.add (continuous_const.mul hηc)).add continuous_const
      have hgn : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ‖ε • gradient (η p.1) p.2‖ ^ 2) :=
        ((continuous_const (y := ε)).smul hgradη_c).norm.pow 2
      have hhn : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (ε * η p.1 p.2) ^ 2) :=
        (continuous_const.mul hηc).pow 2
      have hF_c : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (1 / 2 : ℝ) * (‖ε • gradient (η p.1) p.2‖ ^ 2 * V₁ (1 + ε * η p.1 p.2) +
            (ε * η p.1 p.2) ^ 2 * V₂ (1 + ε * η p.1 p.2))) := by
        dsimp only [V₁, V₂]
        exact continuous_const.mul ((hgn.mul hVc).add (hhn.mul hVc))
      have hF_eq : ∀ t : ℝ, (1 / 2 : ℝ) * scalarFisherInfo Ω V₁ V₂ (fun x ↦ ρ t x + ε * η t x)
            (gradient (varE (fun x ↦ ρ t x + ε * η t x)))
            (varE (fun x ↦ ρ t x + ε * η t x)) =
          ∫ x in Ω, (1 / 2 : ℝ) * (‖ε • gradient (η t) x‖ ^ 2 * V₁ (1 + ε * η t x) +
            (ε * η t x) ^ 2 * V₂ (1 + ε * η t x)) := fun t ↦ by
        rw [scalarFisherInfo_apply, ← integral_const_mul]
        exact setIntegral_congr_fun hΩ_m fun x _ ↦ by
          rw [hgrad_pert, hvarE_pert]
      have hint_t : ∀ t ∈ Icc (0 : ℝ) 1,
          ‖(1 / 2 : ℝ) * scalarFisherInfo Ω V₁ V₂ (fun x ↦ ρ t x + ε * η t x)
            (gradient (varE (fun x ↦ ρ t x + ε * η t x)))
            (varE (fun x ↦ ρ t x + ε * η t x))‖ ≤ C * ε ^ 2 := fun t ht ↦ by
        rw [hF_eq t]
        calc ‖∫ x in Ω, (1 / 2 : ℝ) * (‖ε • gradient (η t) x‖ ^ 2 * V₁ (1 + ε * η t x) +
              (ε * η t x) ^ 2 * V₂ (1 + ε * η t x))‖
            ≤ ∫ x in Ω, ‖(1 / 2 : ℝ) * (‖ε • gradient (η t) x‖ ^ 2 * V₁ (1 + ε * η t x) +
              (ε * η t x) ^ 2 * V₂ (1 + ε * η t x))‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Ω, (1 / 2) * (M₂ ^ 2 * (2 + M₁) + M₁ ^ 2 * (2 + M₁)) * ε ^ 2 := by
              have hcont_t : ContinuousOn (fun x ↦ (1 / 2 : ℝ) *
                  (‖ε • gradient (η t) x‖ ^ 2 * V₁ (1 + ε * η t x) +
                    (ε * η t x) ^ 2 * V₂ (1 + ε * η t x))) (closure Ω) :=
                (hF_c.comp ((continuous_const (y := t)).prodMk continuous_id)).continuousOn
              exact setIntegral_mono_on
                (integrableOn_closure_kkt hΩ_m hΩ_b hcont_t).norm
                (integrable_const ((1 / 2) * (M₂ ^ 2 * (2 + M₁) + M₁ ^ 2 * (2 + M₁)) * ε ^ 2))
                hΩ_m (hpt t ht)
          _ = C * ε ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real]; dsimp only [C]; ring
      have hint_I : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) *
          scalarFisherInfo Ω V₁ V₂ (fun x ↦ ρ t x + ε * η t x)
            (gradient (varE (fun x ↦ ρ t x + ε * η t x)))
            (varE (fun x ↦ ρ t x + ε * η t x))) volume 0 1 := by
        have hF_c_K : ContinuousOn (Function.uncurry fun t x ↦
            (1 / 2 : ℝ) * (‖ε • gradient (η t) x‖ ^ 2 * V₁ (1 + ε * η t x) +
              (ε * η t x) ^ 2 * V₂ (1 + ε * η t x))) K :=
          hF_c.continuousOn
        refine (intervalIntegrable_setIntegral_kkt hΩ_m hΩ_b zero_le_one hF_c_K).congr
          fun t _ ↦ (hF_eq t).symm
      calc ‖∫ t in (0 : ℝ)..1, (((1 : ℝ) ^ 2 / 2) *
            scalarFisherInfo Ω V₁ V₂ (fun x ↦ ρ t x + ε * η t x)
              (gradient (varE (fun x ↦ ρ t x + ε * η t x)))
              (varE (fun x ↦ ρ t x + ε * η t x)) - F_pot (fun x ↦ ρ t x + ε * η t x))‖
          = ‖∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) *
              scalarFisherInfo Ω V₁ V₂ (fun x ↦ ρ t x + ε * η t x)
                (gradient (varE (fun x ↦ ρ t x + ε * η t x)))
                (varE (fun x ↦ ρ t x + ε * η t x))‖ := by simp [F_pot]
        _ ≤ ∫ t in (0 : ℝ)..1, ‖(1 / 2 : ℝ) *
              scalarFisherInfo Ω V₁ V₂ (fun x ↦ ρ t x + ε * η t x)
                (gradient (varE (fun x ↦ ρ t x + ε * η t x)))
                (varE (fun x ↦ ρ t x + ε * η t x))‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, C * ε ^ 2 :=
            intervalIntegral.integral_mono_on zero_le_one hint_I.norm intervalIntegrable_const
              hint_t
        _ = C * ε ^ 2 := by simp
    have hd0 : HasDerivAt (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..1, (((1 : ℝ) ^ 2 / 2) *
        scalarFisherInfo Ω V₁ V₂ (fun x ↦ ρ t x + ε * η t x)
          (gradient (varE (fun x ↦ ρ t x + ε * η t x)))
          (varE (fun x ↦ ρ t x + ε * η t x)) - F_pot (fun x ↦ ρ t x + ε * η t x))) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hf0 : (∫ t in (0 : ℝ)..1, (((1 : ℝ) ^ 2 / 2) *
          scalarFisherInfo Ω V₁ V₂ (fun x ↦ ρ t x + 0 * η t x)
            (gradient (varE (fun x ↦ ρ t x + 0 * η t x)))
            (varE (fun x ↦ ρ t x + 0 * η t x)) - F_pot (fun x ↦ ρ t x + 0 * η t x))) = 0 := by
        simp [F_pot, scalarFisherInfo_apply, varE, hde, ρ]
      have hlim : Tendsto (fun ε : ℝ ↦ C * |ε|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa using ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.const_mul C).mono_left
          (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [inter_mem (nhdsWithin_le_nhds (ball_mem_nhds 0 zero_lt_one))
        self_mem_nhdsWithin] with ε ⟨hε_ball, hε_ne⟩
      have hne : ε ≠ 0 := hε_ne
      rw [hf0, sub_zero, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, zero_add]
      calc |ε|⁻¹ * ‖∫ t in (0 : ℝ)..1, _‖ ≤ |ε|⁻¹ * (C * ε ^ 2) :=
            mul_le_mul_of_nonneg_left (hbd ε hε_ball) (by positivity)
        _ = C * |ε| := by rw [← sq_abs ε, sq]; field_simp [abs_ne_zero.mpr hne]
    simpa [varFI] using hd0
  have hvarGE : ∀ δρT : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ δρT → HasCompactSupport δρT → tsupport δρT ⊆ Ω →
      HasDerivAt (fun ε : ℝ ↦ G_term (fun x ↦ ρ 1 x + ε * δρT x) +
          1 * E_ener (fun x ↦ ρ 1 x + ε * δρT x))
        (∫ x in Ω, (varG (ρ 1) x + 1 * varE (ρ 1) x) * δρT x) 0 := fun δρT hδ _ _ ↦ by
    let c : ℝ := ∫ x in Ω, (δρT x) ^ 2 / 2
    have hderiv : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * c) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
    refine (hderiv.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
    · simp only [G_term, E_ener, integralFunctional_apply, e, ρ, one_mul, zero_add,
        add_sub_cancel_left]
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hΩ_m fun x _ ↦ by ring
    · simp [varG, varE, hde, ρ]
  have hcrit : IsScalarKKTCriticalPoint Ω D V₁ V₂ E_ener F_pot G_term varE 1 1 ρ₀ ρ m s (ρ 1) φ :=
    (smfcKKT_iff hΩ_open hΩ_b hD hV₁_cd.contDiffOn hV₂_cd.contDiffOn E_ener F_pot G_term varE
      varG varFI zero_lt_one ρ₀ contDiff_const contDiff_const contDiff_const contDiff_const
      (fun _ _ _ _ ↦ ⟨one_pos, by dsimp [V₁, ρ]; norm_num, by dsimp [V₂, ρ]; norm_num⟩)
      continuousOn_const ((continuousOn_const (c := (0 : ℝ))).congr fun x _ ↦ by
        simp [varG, varE, hde])
      hvarFI hvarGE).mpr hsbpi
  refine ⟨ρ₀, ρ, φ, m, s, hvadm, hmadm, hsbpi, hcrit,
    smfc2_equiv hΩ_m hΩ_b hV₁_cd hV₂_cd he_cd F_pot G_term he2 ρ₀, ?_⟩
  rw [scalarMFCVelocityInf_apply]
  refine lt_of_le_of_lt (iInf_le_of_le ρ (iInf_le_of_le m (iInf_le _ s))) ?_
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hvadm)]; exact EReal.coe_lt_top _

end BallWitness

end Papers.arxiv_2306_06287

end

end
