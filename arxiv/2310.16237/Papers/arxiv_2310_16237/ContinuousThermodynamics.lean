module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, Kenneth Duru, David Lee,
   "An Entropy Stable Discontinuous Galerkin Method for the Spherical Thermal Shallow Water
   Equations", arXiv:2310.16237, https://arxiv.org/abs/2310.16237, DOI:
   https://doi.org/10.1137/24m1638938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16237.ContinuousVorticity
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Energy Balance, Buoyancy-Variance Entropy Convexity, and Split-Form TRSW Equations

This module formalizes prognostic energy functional derivatives, local and global energy
conservation, exact `rawPotential` energy drift, local and global buoyancy-variance entropy
conservation, general advected tracer variance conservation and convexity, the `2 × 2` entropy
Hessian characteristic polynomial and convexity on positive depth, and the operator-split
continuous rotating thermal shallow water (TRSW) formulation from `arXiv:2310.16237v3` on closed
oriented `C²` surfaces `Ω ⊆ ℝ³`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_16237.prognosticEnergy`, `fderiv_prognosticEnergy_velocity`,
  `deriv_prognosticEnergy_depth`, `deriv_prognosticEnergy_buoyancy`,
  `continuous_energy_evolution`, `rawPotential_energy_drift`, `continuous_energy_conservation`,
  `totalEnergy_eq_initial`.
* `Papers.arxiv_2310_16237.continuous_entropy_evolution`, `continuous_entropy_conservation`,
  `totalEntropy_eq_initial`, `tracer_variance_conservation`, `prognosticEntropy`,
  `deriv_prognosticEntropy_components`, `entropyHessian`,
  `hessian_prognosticEntropy_eq_entropyHessian`, `charpoly_entropyHessian`,
  `posSemidef_entropyHessian`, `convexOn_prognosticEntropy`, `prognosticTracerVariance`,
  `convexOn_tracerVariance`.
* `Papers.arxiv_2310_16237.IsSplitContinuousTRSWSolution`, `split_entropy_ibp_evolution`,
  `split_operators_eq`, `isSplitContinuousTRSWSolution_iff`, `split_continuous_conservation`.

## Source correspondence

* Section 2.4 (Eq. (15), Theorem 2.3): prognostic energy derivatives and local and global energy
  conservation.
* Section 2.5 (Eqs. (18), (21), Theorems 2.4–2.5, Remarks 2.6–2.7): local and global
  buoyancy-variance entropy conservation, `2 × 2` entropy Hessian spectrum and convexity, and
  general advected tracer variance conservation and convexity.
* Section 2.6 (Eq. (26), Eqs. (33)–(35)): operator-split continuous TRSW system, chain-rule-free
  split entropy evolution in integration-by-parts form, exact equivalence, and global conservation.
* Note on Section 2.1 (Eq. (4)): `rawPotential_energy_drift` quantifies the exact spurious energy
  drift `-((g - 1) / 2) ∫_Ω F ⬝ᵥ ∇_Ω (h b) dΩ` produced when the uncorrected factor of `g` is
  retained in `rawPotential`; see `README.md` (`## Formalization Notes`).
-/

public section

open Function Matrix MeasureTheory Measure Polynomial Set TangentialCalculus
open scoped ENNReal Matrix Matrix.Norms.Frobenius NNReal Polynomial Topology

noncomputable section

namespace Papers.arxiv_2310_16237

private lemma continuousOn_sum_fin3 {X M : Type*}
    [TopologicalSpace X] [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {g : Fin 3 → X → M} {U : Set X} (hg : ∀ i : Fin 3, ContinuousOn (g i) U) :
    ContinuousOn (fun x ↦ ∑ i : Fin 3, g i x) U := by
  simp_rw [Fin.sum_univ_three]; exact ((hg 0).add (hg 1)).add (hg 2)

private lemma contDiffOn_sum_fin3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {g : Fin 3 → X → ℝ} {U : Set X}
    (hg : ∀ i : Fin 3, ContDiffOn ℝ n (g i) U) :
    ContDiffOn ℝ n (fun x ↦ ∑ i : Fin 3, g i x) U := by
  simp_rw [Fin.sum_univ_three]; exact ((hg 0).add (hg 1)).add (hg 2)

private lemma continuousOn_vecSurfaceDiv {Ω U : Set (Fin 3 → ℝ)}
    {kField q : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hU : IsOpen U) (hΩU : Ω ⊆ U)
    (hk : ContinuousOn kField Ω) (hq : ContDiffOn ℝ 1 q U) :
    ContinuousOn (fun x ↦ vecSurfaceDiv (kField x) q x) Ω := by
  have hJ := (continuousOn_ambientJacobian_of_contDiffOn hU hq).mono hΩU
  have hfn : (fun x ↦ vecSurfaceDiv (kField x) q x) = fun x ↦ ∑ i : Fin 3, ∑ k : Fin 3,
      ambientJacobian q x i k * ((1 : Matrix (Fin 3) (Fin 3) ℝ) k i - kField x k * kField x i) :=
    funext fun x ↦ by simp [vecSurfaceDiv_def, dirVecSurfaceGrad_def, Matrix.trace,
      Matrix.mul_apply]
  rw [hfn]; refine continuousOn_sum_fin3 fun i ↦ continuousOn_sum_fin3 fun k ↦ ?_
  let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun M ↦ M i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i k)
  exact (L.continuous.comp_continuousOn hJ).mul
    (continuousOn_const.sub ((continuousOn_pi.mp hk k).mul (continuousOn_pi.mp hk i)))

private lemma eq_initial_of_hasDerivAt_zero {F : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivAt F 0 s) {t : ℝ} (ht : 0 ≤ t) : F t = F 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope F ht_pos
      (fun s hs ↦ (hderiv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s hs.1.le).differentiableAt.differentiableWithinAt)
    rw [(hderiv c hc.1.le).deriv, sub_zero] at hslope
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right ht_pos.ne']

private lemma contDiffOn_slice_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {Φ : ℝ → (Fin 3 → ℝ) → E} {V : Set ℝ} {U : Set (Fin 3 → ℝ)} {t : ℝ}
    (hΦ : ContDiffOn ℝ n (Function.uncurry Φ) (V ×ˢ U)) (ht : t ∈ V) :
    ContDiffOn ℝ n (Φ t) U :=
  hΦ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx ↦ Set.mk_mem_prod ht hx

private lemma differentiableAt_slice_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → (Fin 3 → ℝ) → E} {V : Set ℝ} {U : Set (Fin 3 → ℝ)} {t : ℝ} {x : Fin 3 → ℝ}
    (hV : IsOpen V) (ht : t ∈ V) (hU : IsOpen U) (hx : x ∈ U)
    (hΦ : ContDiffOn ℝ 1 (Function.uncurry Φ) (V ×ˢ U)) :
    DifferentiableAt ℝ (fun s ↦ Φ s x) t := by
  change DifferentiableAt ℝ (Function.uncurry Φ ∘ fun s ↦ (s, x)) t
  exact ((hΦ.contDiffAt ((hV.prod hU).mem_nhds (Set.mk_mem_prod ht hx))).differentiableAt
    one_ne_zero).comp t (differentiableAt_id.prodMk (differentiableAt_const x))

private lemma differentiableAt_slice_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → (Fin 3 → ℝ) → E} {V : Set ℝ} {U : Set (Fin 3 → ℝ)} {t : ℝ} {x : Fin 3 → ℝ}
    (ht : t ∈ V) (hU : IsOpen U) (hx : x ∈ U)
    (hΦ : ContDiffOn ℝ 1 (Function.uncurry Φ) (V ×ˢ U)) :
    DifferentiableAt ℝ (Φ t) x :=
  ((contDiffOn_slice_right hΦ ht).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero

/-! ### 1. Energy Functional Derivatives, Local Balance, Conservation, and `rawPotential` Drift -/

/-- Prognostic elemental energy `e(u, h, S_b) = (1/2) h (u · u) + (1/2) h S_b`. -/
def prognosticEnergy (v : Fin 3 → ℝ) (h₀ s₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * h₀ * dotProduct v v + (1 / 2 : ℝ) * h₀ * s₀
/-- Definitional unfolding of `prognosticEnergy`. -/
theorem prognosticEnergy_def (v : Fin 3 → ℝ) (h₀ s₀ : ℝ) :
    prognosticEnergy v h₀ s₀ = (1 / 2 : ℝ) * h₀ * dotProduct v v + (1 / 2 : ℝ) * h₀ * s₀  := by rfl
/-- Representation of `elementalEnergy` in terms of `prognosticEnergy` on `(u, h, h * b)`. -/
theorem elementalEnergy_eq_prognosticEnergy (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (h b : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    elementalEnergy u h b t x = prognosticEnergy (u t x) (h t x) (h t x * b t x)  := by rfl

/-- Functional derivative of `prognosticEnergy` with respect to velocity `u`:
`∂e/∂u · w = (h₀ • u₀) ⬝ᵥ w`. -/
theorem fderiv_prognosticEnergy_velocity (u₀ w : Fin 3 → ℝ) (h₀ s₀ : ℝ) :
    fderiv ℝ (fun v : Fin 3 → ℝ ↦ prognosticEnergy v h₀ s₀) u₀ w = dotProduct (h₀ • u₀) w := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun v : Fin 3 → ℝ ↦ v i)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i) u₀ :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).hasFDerivAt
  have hd0 := (((hp 0).mul (hp 0)).add ((hp 1).mul (hp 1))).add ((hp 2).mul (hp 2))
  have hfn : (fun v : Fin 3 → ℝ ↦ prognosticEnergy v h₀ s₀) =
      fun v ↦ ((1 / 2 : ℝ) * h₀) * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) +
        (1 / 2 : ℝ) * h₀ * s₀ :=
    funext fun v ↦ by simp [prognosticEnergy_def, dotProduct, Fin.sum_univ_three]
  have hd_all : HasFDerivAt (fun v : Fin 3 → ℝ ↦
      ((1 / 2 : ℝ) * h₀) * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) + (1 / 2 : ℝ) * h₀ * s₀) _ u₀ :=
    (hd0.const_mul ((1 / 2 : ℝ) * h₀)).add_const ((1 / 2 : ℝ) * h₀ * s₀)
  rw [hfn, hd_all.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct,
    Fin.sum_univ_three, Pi.smul_apply]; ring

/-- Partial derivative of `prognosticEnergy` with respect to fluid depth `h`. -/
theorem deriv_prognosticEnergy_depth (u₀ : Fin 3 → ℝ) (h₀ s₀ : ℝ) :
    deriv (fun η : ℝ ↦ prognosticEnergy u₀ η s₀) h₀ =
      (1 / 2 : ℝ) * dotProduct u₀ u₀ + (1 / 2 : ℝ) * s₀ := by
  have hfn : (fun η : ℝ ↦ prognosticEnergy u₀ η s₀) =
      fun η ↦ ((1 / 2 : ℝ) * dotProduct u₀ u₀ + (1 / 2 : ℝ) * s₀) * η :=
    funext fun η ↦ by simp [prognosticEnergy_def]; ring
  rw [hfn, ((hasDerivAt_id' h₀).const_mul
    ((1 / 2 : ℝ) * dotProduct u₀ u₀ + (1 / 2 : ℝ) * s₀)).deriv, mul_one]

/-- Partial derivative of `prognosticEnergy` with respect to `S_b = h * b`. -/
theorem deriv_prognosticEnergy_buoyancy (u₀ : Fin 3 → ℝ) (h₀ s₀ : ℝ) :
    deriv (fun σ : ℝ ↦ prognosticEnergy u₀ h₀ σ) s₀ = (1 / 2 : ℝ) * h₀ := by
  have hfn : (fun σ : ℝ ↦ prognosticEnergy u₀ h₀ σ) =
      fun σ ↦ (1 / 2 : ℝ) * h₀ * dotProduct u₀ u₀ + ((1 / 2 : ℝ) * h₀) * σ :=
    funext fun σ ↦ by simp [prognosticEnergy_def]
  rw [hfn, (((hasDerivAt_id' s₀).const_mul ((1 / 2 : ℝ) * h₀)).const_add
    ((1 / 2 : ℝ) * h₀ * dotProduct u₀ u₀)).deriv, mul_one]

private lemma local_energy_balance_of_potential
    {k : Fin 3 → ℝ} {f : ℝ → (Fin 3 → ℝ) → ℝ} {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {h b : ℝ → (Fin 3 → ℝ) → ℝ} {P : (Fin 3 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    {kField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) t) (hh_t : DifferentiableAt ℝ (fun s ↦ h s x) t)
    (hb_t : DifferentiableAt ℝ (fun s ↦ b s x) t)
    (hu_x : DifferentiableAt ℝ (u t) x) (hh_x : DifferentiableAt ℝ (h t) x)
    (hb_x : DifferentiableAt ℝ (b t) x)
    (hmom_P : deriv (fun s ↦ u s x) t + absVorticity kField f u t x • crossProduct k (u t x) +
      scalarTangentialGrad k P x + ((1 / 2 : ℝ) * b t x) • scalarTangentialGrad k (h t) x = 0)
    (hmass : deriv (fun s ↦ h s x) t + vecSurfaceDiv k (massFlux u h t) x = 0)
    (hbuoy : deriv (fun s ↦ h s x * b s x) t + vecSurfaceDiv k (buoyancyFlux u h b t) x = 0) :
    deriv (fun s ↦ elementalEnergy u h b s x) t =
      -vecSurfaceDiv k
          (fun y ↦ (potential u h b t y + (1 / 2 : ℝ) * (h t y * b t y)) • massFlux u h t y) x -
        dotProduct (massFlux u h t x)
          (scalarTangentialGrad k P x - scalarTangentialGrad k (potential u h b t) x) := by
  have hut_i : ∀ i : Fin 3, HasDerivAt (fun s ↦ u s x i) (deriv (fun s ↦ u s x) t i) t := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hu_t.hasDerivAt
  have husq_t : HasDerivAt (fun s ↦ dotProduct (u s x) (u s x))
      (2 * dotProduct (u t x) (deriv (fun s ↦ u s x) t)) t := by
    have hfn : (fun s ↦ dotProduct (u s x) (u s x)) =
        fun s ↦ u s x 0 * u s x 0 + u s x 1 * u s x 1 + u s x 2 * u s x 2 :=
      funext fun s ↦ by simp [dotProduct, Fin.sum_univ_three]
    rw [hfn]
    have hd : HasDerivAt (fun s ↦ u s x 0 * u s x 0 + u s x 1 * u s x 1 + u s x 2 * u s x 2) _ t :=
      (((hut_i 0).mul (hut_i 0)).add ((hut_i 1).mul (hut_i 1))).add ((hut_i 2).mul (hut_i 2))
    convert hd using 1; simp [dotProduct, Fin.sum_univ_three]; ring
  have hhb_t : HasDerivAt (fun s ↦ h s x * b s x) (deriv (fun s ↦ h s x * b s x) t) t :=
    (hh_t.fun_mul hb_t).hasDerivAt
  have he_t : deriv (fun s ↦ elementalEnergy u h b s x) t =
      dotProduct (massFlux u h t x) (deriv (fun s ↦ u s x) t) +
        potential u h b t x * deriv (fun s ↦ h s x) t +
        (1 / 2 : ℝ) * h t x * deriv (fun s ↦ h s x * b s x) t := by
    have hd1 : HasDerivAt (fun s ↦ elementalEnergy u h b s x) _ t :=
      ((hh_t.hasDerivAt.const_mul (1 / 2 : ℝ)).mul husq_t).add
        ((hh_t.hasDerivAt.const_mul (1 / 2 : ℝ)).mul hhb_t)
    rw [hd1.deriv]; simp only [massFlux_def, potential_def, smul_dotProduct, smul_eq_mul]; ring
  have hui := differentiableAt_pi.mp hu_x
  have husq_x : DifferentiableAt ℝ (fun y ↦ dotProduct (u t y) (u t y)) x := by
    have hfn : (fun y ↦ dotProduct (u t y) (u t y)) =
        fun y ↦ u t y 0 * u t y 0 + u t y 1 * u t y 1 + u t y 2 * u t y 2 :=
      funext fun y ↦ by simp [dotProduct, Fin.sum_univ_three]
    rw [hfn]; exact (((hui 0).fun_mul (hui 0)).fun_add ((hui 1).fun_mul (hui 1))).fun_add
      ((hui 2).fun_mul (hui 2))
  have hpot_x : DifferentiableAt ℝ (potential u h b t) x :=
    (husq_x.const_mul _).fun_add ((hh_x.fun_mul hb_x).const_mul _)
  have hhb_x : DifferentiableAt ℝ (fun y ↦ h t y * b t y) x := hh_x.fun_mul hb_x
  have hF_x : DifferentiableAt ℝ (massFlux u h t) x := hh_x.fun_smul hu_x
  have hdiv_B : vecSurfaceDiv k (buoyancyFlux u h b t) x =
      dotProduct (scalarTangentialGrad k (b t) x) (massFlux u h t x) +
        b t x * vecSurfaceDiv k (massFlux u h t) x := by
    rw [show buoyancyFlux u h b t = fun y ↦ b t y • massFlux u h t y from
      funext fun y ↦ buoyancyFlux_eq_smul_massFlux u h b t y,
      vecSurfaceDiv_scalar_mul k (v := massFlux u h t) hb_x hF_x]
  have hdiv_E : vecSurfaceDiv k
      (fun y ↦ (potential u h b t y + (1 / 2 : ℝ) * (h t y * b t y)) • massFlux u h t y) x =
      dotProduct (massFlux u h t x) (scalarTangentialGrad k (potential u h b t) x) +
        (1 / 2 : ℝ) * h t x * dotProduct (massFlux u h t x) (scalarTangentialGrad k (b t) x) +
        (1 / 2 : ℝ) * b t x * dotProduct (massFlux u h t x) (scalarTangentialGrad k (h t) x) +
        (potential u h b t x + (1 / 2 : ℝ) * (h t x * b t x)) *
          vecSurfaceDiv k (massFlux u h t) x := by
    rw [vecSurfaceDiv_scalar_mul k (v := massFlux u h t) (hpot_x.fun_add (hhb_x.const_mul _)) hF_x,
      scalarTangentialGrad_add k hpot_x (hhb_x.const_mul _),
      scalarTangentialGrad_smul k (1 / 2 : ℝ) hhb_x,
      scalarTangentialGrad_mul k hh_x hb_x, dotProduct_comm _ (massFlux u h t x)]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  have hcor : dotProduct (massFlux u h t x) (absVorticity kField f u t x • crossProduct k (u t x))
      = 0 := by
    rw [massFlux_def, smul_dotProduct, dotProduct_smul, dot_cross_self, smul_zero, smul_zero]
  have hu_dot : dotProduct (massFlux u h t x) (deriv (fun s ↦ u s x) t) =
      -dotProduct (massFlux u h t x) (scalarTangentialGrad k P x) -
        ((1 / 2 : ℝ) * b t x) * dotProduct (massFlux u h t x) (scalarTangentialGrad k (h t) x) := by
    have h0 := congrArg (dotProduct (massFlux u h t x)) hmom_P
    simp only [dotProduct_add, dotProduct_zero, hcor, add_zero, dotProduct_smul,
      smul_eq_mul] at h0; linarith
  rw [he_t, hu_dot, eq_neg_of_add_eq_zero_left hmass, eq_neg_of_add_eq_zero_left hbuoy,
    hdiv_B, dotProduct_comm (scalarTangentialGrad k (b t) x), hdiv_E, dotProduct_sub]; ring

/-- **Local energy conservation law**: `e_t = -div_Ω ((G + (1/2) h b) • F)`. -/
theorem continuous_energy_evolution
    {Ω : Set (Fin 3 → ℝ)} {kField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {f : ℝ → (Fin 3 → ℝ) → ℝ} {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {h b : ℝ → (Fin 3 → ℝ) → ℝ}
    (hsol : IsContinuousTRSWSolution Ω kField f u h b) {t : ℝ} (ht : 0 ≤ t) {x : Fin 3 → ℝ}
    (hx : x ∈ Ω) :
    deriv (fun s ↦ elementalEnergy u h b s x) t =
      -vecSurfaceDiv (kField x)
        (fun y ↦ (potential u h b t y + (1 / 2 : ℝ) * (h t y * b t y)) • massFlux u h t y) x := by
  rcases hsol with ⟨V, U, hV, hIci, hU, hΩU, hu_c1, hh_c1, hb_c1, _, _, _, hmom, hmass, hbuoy⟩
  have htV := hIci ht; have hxU := hΩU hx
  have hbal := local_energy_balance_of_potential
    (differentiableAt_slice_left hV htV hU hxU hu_c1)
    (differentiableAt_slice_left hV htV hU hxU hh_c1)
    (differentiableAt_slice_left hV htV hU hxU hb_c1)
    (differentiableAt_slice_right htV hU hxU hu_c1)
    (differentiableAt_slice_right htV hU hxU hh_c1)
    (differentiableAt_slice_right htV hU hxU hb_c1)
    (hmom t ht x hx) (hmass t ht x hx) (hbuoy t ht x hx)
  rw [sub_self, dotProduct_zero, sub_zero] at hbal; exact hbal

section EnergyAndEntropyConservation

variable {Ω : Set (Fin 3 → ℝ)} {kField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
  [hS : IsCompactOrientedC2Surface Ω ∅ kField (fun _ ↦ 0)]
  {f : ℝ → (Fin 3 → ℝ) → ℝ} {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {h b : ℝ → (Fin 3 → ℝ) → ℝ}

private lemma hasDerivAt_totalEnergy_rawPotential
    {g : ℝ} {V : Set ℝ} {U : Set (Fin 3 → ℝ)} {t : ℝ}
    (hV : IsOpen V) (htV : t ∈ V) (hU : IsOpen U) (hΩU : Ω ⊆ U)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (V ×ˢ U))
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (V ×ˢ U))
    (hb_c1 : ContDiffOn ℝ 1 (Function.uncurry b) (V ×ˢ U))
    (hu_tan : ∀ x ∈ Ω, dotProduct (u t x) (kField x) = 0)
    (hmom_raw : ∀ x ∈ Ω,
      deriv (fun s ↦ u s x) t + absVorticity kField f u t x • crossProduct (kField x) (u t x) +
        scalarTangentialGrad (kField x) (rawPotential u h b g t) x +
        ((1 / 2 : ℝ) * b t x) • scalarTangentialGrad (kField x) (h t) x = 0)
    (hmass : ∀ x ∈ Ω, deriv (fun s ↦ h s x) t + vecSurfaceDiv (kField x) (massFlux u h t) x = 0)
    (hbuoy : ∀ x ∈ Ω,
      deriv (fun s ↦ h s x * b s x) t + vecSurfaceDiv (kField x) (buoyancyFlux u h b t) x = 0) :
    HasDerivAt (totalEnergy Ω u h b)
      (-((g - 1) / 2) * ∫ x in Ω, dotProduct (massFlux u h t x)
        (scalarTangentialGrad (kField x) (fun y ↦ h t y * b t y) x) ∂euclideanSurfaceMeasure) t :=
  by
  have husq_VU : ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ dotProduct (u s y) (u s y)) (V ×ˢ U) :=
    contDiffOn_sum_fin3 fun k ↦ (contDiffOn_pi.mp hu_c1 k).mul (contDiffOn_pi.mp hu_c1 k)
  have he_c1 : ContDiffOn ℝ 1 (Function.uncurry (elementalEnergy u h b)) (V ×ˢ U) :=
    ((contDiffOn_const.mul hh_c1).mul husq_VU).add
      ((contDiffOn_const.mul hh_c1).mul (hh_c1.mul hb_c1))
  have hd := hasDerivAt_surfaceIntegral (kField := kField) hV htV hU hΩU he_c1
  have hu_t := contDiffOn_slice_right hu_c1 htV
  have hh_t := contDiffOn_slice_right hh_c1 htV; have hb_t := contDiffOn_slice_right hb_c1 htV
  let fluxE : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun y ↦ (potential u h b t y + (1 / 2 : ℝ) * (h t y * b t y)) • massFlux u h t y
  have husq_U : ContDiffOn ℝ 1 (fun y ↦ dotProduct (u t y) (u t y)) U :=
    contDiffOn_sum_fin3 fun k ↦ (contDiffOn_pi.mp hu_t k).mul (contDiffOn_pi.mp hu_t k)
  have hflux_c1 : ContDiffOn ℝ 1 fluxE U :=
    (((contDiffOn_const.mul husq_U).add (contDiffOn_const.mul (hh_t.mul hb_t))).add
      (contDiffOn_const.mul (hh_t.mul hb_t))).smul (hh_t.smul hu_t)
  have hflux_tan : ∀ x ∈ Ω, dotProduct (fluxE x) (kField x) = 0 := fun x hx ↦ by
    rw [smul_dotProduct, massFlux_def, smul_dotProduct, hu_tan x hx, smul_zero, smul_zero]
  have hpt : ∀ x ∈ Ω, deriv (fun s ↦ elementalEnergy u h b s x) t =
      -vecSurfaceDiv (kField x) fluxE x -
        ((g - 1) / 2) * dotProduct (massFlux u h t x)
          (scalarTangentialGrad (kField x) (fun y ↦ h t y * b t y) x) := fun x hx ↦ by
    have hxU := hΩU hx
    have hh_dx := (hh_t.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    have hb_dx := (hb_t.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
    have hbal := local_energy_balance_of_potential
      (differentiableAt_slice_left hV htV hU hxU hu_c1)
      (differentiableAt_slice_left hV htV hU hxU hh_c1)
      (differentiableAt_slice_left hV htV hU hxU hb_c1)
      ((hu_t.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero) hh_dx hb_dx
      (hmom_raw x hx) (hmass x hx) (hbuoy x hx)
    have hraw_eq : rawPotential u h b g t =
        fun y ↦ potential u h b t y + ((g - 1) / 2) * (h t y * b t y) :=
      funext fun y ↦ by simp only [rawPotential_def, potential_def]; ring
    have hpot_dx : DifferentiableAt ℝ (potential u h b t) x :=
      (((husq_U.contDiffAt (hU.mem_nhds hxU)).differentiableAt
        one_ne_zero).const_mul (1 / 2 : ℝ)).fun_add ((hh_dx.fun_mul hb_dx).const_mul (1 / 2 : ℝ))
    rw [hbal, hraw_eq, scalarTangentialGrad_add (kField x) hpot_dx
      ((hh_dx.fun_mul hb_dx).const_mul ((g - 1) / 2)), add_sub_cancel_left,
      scalarTangentialGrad_smul (kField x) ((g - 1) / 2) (hh_dx.fun_mul hb_dx),
      dotProduct_smul, smul_eq_mul]
  have hint_div : IntegrableOn (fun x ↦ -vecSurfaceDiv (kField x) fluxE x) Ω
      euclideanSurfaceMeasure :=
    (hS.integrableOn_surface_of_continuousOn
      (continuousOn_vecSurfaceDiv hU hΩU hS.continuousOn_nField hflux_c1)).neg
  have hint_drift : IntegrableOn (fun x ↦ ((g - 1) / 2) * dotProduct (massFlux u h t x)
      (scalarTangentialGrad (kField x) (fun y ↦ h t y * b t y) x)) Ω euclideanSurfaceMeasure := by
    have hhb_c1 := hh_t.mul hb_t
    have hg_cont : ContinuousOn (ambientGrad (fun y ↦ h t y * b t y)) Ω :=
      (continuousOn_pi.mpr fun _ ↦
        (hhb_c1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hΩU
    have hk_c := hS.continuousOn_nField; have hF_c := (hh_t.smul hu_t).continuousOn.mono hΩU
    have hstg_c : ContinuousOn (fun x ↦
        scalarTangentialGrad (kField x) (fun y ↦ h t y * b t y) x) Ω := by
      rw [continuousOn_pi]; intro i
      have hfn : (fun x ↦ scalarTangentialGrad (kField x) (fun y ↦ h t y * b t y) x i) =
          fun x ↦ ambientGrad (fun y ↦ h t y * b t y) x i -
            (∑ l : Fin 3, kField x l * ambientGrad (fun y ↦ h t y * b t y) x l) * kField x i :=
        funext fun x ↦ by simp [scalarTangentialGrad_def, tangentProj_mulVec, dotProduct]
      rw [hfn]; exact (continuousOn_pi.mp hg_cont i).sub
        ((continuousOn_sum_fin3 fun l ↦
          (continuousOn_pi.mp hk_c l).mul (continuousOn_pi.mp hg_cont l)).mul
          (continuousOn_pi.mp hk_c i))
    exact hS.integrableOn_surface_of_continuousOn <| continuousOn_const.mul <|
      continuousOn_sum_fin3 fun k ↦ (continuousOn_pi.mp hF_c k).mul (continuousOn_pi.mp hstg_c k)
  have hint_eq : (∫ x in Ω, deriv (fun s ↦ elementalEnergy u h b s x) t ∂euclideanSurfaceMeasure) =
      -((g - 1) / 2) * ∫ x in Ω, dotProduct (massFlux u h t x)
        (scalarTangentialGrad (kField x) (fun y ↦ h t y * b t y) x) ∂euclideanSurfaceMeasure := by
    rw [setIntegral_congr_fun hS.measurableSet_surface hpt, integral_sub hint_div hint_drift,
      integral_neg, integral_vecSurfaceDiv_eq_zero_of_tangential hU hΩU hflux_c1 hflux_tan,
      neg_zero, zero_sub, integral_const_mul, ← neg_mul]
  rwa [hint_eq] at hd

/-- **Exact energy-drift formula for `rawPotential`**. -/
theorem rawPotential_energy_drift
    {g : ℝ} {V : Set ℝ} {U : Set (Fin 3 → ℝ)} {t : ℝ}
    (hV : IsOpen V) (htV : t ∈ V) (hU : IsOpen U) (hΩU : Ω ⊆ U)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (V ×ˢ U))
    (hh_c1 : ContDiffOn ℝ 1 (Function.uncurry h) (V ×ˢ U))
    (hb_c1 : ContDiffOn ℝ 1 (Function.uncurry b) (V ×ˢ U))
    (hu_tan : ∀ x ∈ Ω, dotProduct (u t x) (kField x) = 0)
    (hmom_raw : ∀ x ∈ Ω,
      deriv (fun s ↦ u s x) t + absVorticity kField f u t x • crossProduct (kField x) (u t x) +
        scalarTangentialGrad (kField x) (rawPotential u h b g t) x +
        ((1 / 2 : ℝ) * b t x) • scalarTangentialGrad (kField x) (h t) x = 0)
    (hmass : ∀ x ∈ Ω, deriv (fun s ↦ h s x) t + vecSurfaceDiv (kField x) (massFlux u h t) x = 0)
    (hbuoy : ∀ x ∈ Ω,
      deriv (fun s ↦ h s x * b s x) t + vecSurfaceDiv (kField x) (buoyancyFlux u h b t) x = 0) :
    deriv (totalEnergy Ω u h b) t =
      -((g - 1) / 2) * ∫ x in Ω, dotProduct (massFlux u h t x)
        (scalarTangentialGrad (kField x) (fun y ↦ h t y * b t y) x) ∂euclideanSurfaceMeasure :=
  (hasDerivAt_totalEnergy_rawPotential hV htV hU hΩU hu_c1 hh_c1 hb_c1 hu_tan hmom_raw hmass
    hbuoy).deriv

private lemma hasDerivAt_totalEnergy_zero
    (hsol : IsContinuousTRSWSolution Ω kField f u h b) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (totalEnergy Ω u h b) 0 t := by
  rcases hsol with ⟨V, U, hV, hIci, hU, hΩU, hu_c1, hh_c1, hb_c1, _, _, hu_tan, hmom, hmass, hbuoy⟩
  have h1 := hasDerivAt_totalEnergy_rawPotential (f := f) (g := 1) hV (hIci ht) hU hΩU hu_c1 hh_c1
    hb_c1 (hu_tan t ht) (fun x hx ↦ by
      rw [show rawPotential u h b 1 t = potential u h b t from funext (rawPotential_one u h b t)]
      exact hmom t ht x hx) (hmass t ht) (hbuoy t ht)
  simpa only [sub_self, zero_div, neg_zero, zero_mul] using h1

/-- **Global conservation of total energy** on closed `Ω`. -/
theorem continuous_energy_conservation
    (hsol : IsContinuousTRSWSolution Ω kField f u h b) {t : ℝ} (ht : 0 ≤ t) :
    deriv (totalEnergy Ω u h b) t = 0 := (hasDerivAt_totalEnergy_zero hsol ht).deriv

/-- Total mechanical and thermal energy equals its initial value for all `t ≥ 0`. -/
theorem totalEnergy_eq_initial
    (hsol : IsContinuousTRSWSolution Ω kField f u h b) {t : ℝ} (ht : 0 ≤ t) :
    totalEnergy Ω u h b t = totalEnergy Ω u h b 0 :=
  eq_initial_of_hasDerivAt_zero (fun _ hs ↦ hasDerivAt_totalEnergy_zero hsol hs) ht

/-! ### 2. Buoyancy-Variance Entropy, Hessian Convexity, and General Tracer Variance -/

private lemma local_tracer_variance_evolution
    {ρ q : ℝ → (Fin 3 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (hρ_dt : DifferentiableAt ℝ (fun s ↦ ρ s x) t) (hq_dt : DifferentiableAt ℝ (fun s ↦ q s x) t)
    (hu_dx : DifferentiableAt ℝ (u t) x) (hρ_dx : DifferentiableAt ℝ (ρ t) x)
    (hq_dx : DifferentiableAt ℝ (q t) x)
    (hρ_eq : deriv (fun s ↦ ρ s x) t + vecSurfaceDiv (kField x) (fun y ↦ ρ t y • u t y) x = 0)
    (hρq_eq : deriv (fun s ↦ ρ s x * q s x) t +
      vecSurfaceDiv (kField x) (fun y ↦ (ρ t y * q t y) • u t y) x = 0) :
    deriv (fun s ↦ ρ s x * q s x ^ 2) t =
      -vecSurfaceDiv (kField x) (fun y ↦ (ρ t y * q t y ^ 2) • u t y) x := by
  have hd_lhs : HasDerivAt (fun s ↦ ρ s x * q s x ^ 2) _ t :=
    hρ_dt.hasDerivAt.mul (hq_dt.hasDerivAt.pow 2)
  have hd_ρq : HasDerivAt (fun s ↦ ρ s x * q s x) _ t := hρ_dt.hasDerivAt.mul hq_dt.hasDerivAt
  have hlhs : deriv (fun s ↦ ρ s x * q s x ^ 2) t =
      -(q t x ^ 2) * deriv (fun s ↦ ρ s x) t + 2 * q t x * deriv (fun s ↦ ρ s x * q s x) t := by
    rw [hd_lhs.deriv, hd_ρq.deriv]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hdiv_ρq : vecSurfaceDiv (kField x) (fun y ↦ (ρ t y * q t y) • u t y) x =
      dotProduct (scalarTangentialGrad (kField x) (q t) x) (ρ t x • u t x) +
        q t x * vecSurfaceDiv (kField x) (fun y ↦ ρ t y • u t y) x := by
    rw [show (fun y ↦ (ρ t y * q t y) • u t y) = fun y ↦ q t y • (ρ t y • u t y) from
      funext fun y ↦ by rw [smul_smul, mul_comm],
      vecSurfaceDiv_scalar_mul (kField x) hq_dx (hρ_dx.fun_smul hu_dx)]
  have hdiv_Q : vecSurfaceDiv (kField x) (fun y ↦ (ρ t y * q t y ^ 2) • u t y) x =
      q t x * dotProduct (scalarTangentialGrad (kField x) (q t) x) (ρ t x • u t x) +
        q t x * vecSurfaceDiv (kField x) (fun y ↦ (ρ t y * q t y) • u t y) x := by
    rw [show (fun y ↦ (ρ t y * q t y ^ 2) • u t y) =
        fun y ↦ q t y • ((ρ t y * q t y) • u t y) from
      funext fun y ↦ by rw [smul_smul]; congr 1; ring,
      vecSurfaceDiv_scalar_mul (kField x) hq_dx ((hρ_dx.fun_mul hq_dx).fun_smul hu_dx),
      show (ρ t x * q t x) • u t x = q t x • (ρ t x • u t x) by rw [smul_smul, mul_comm],
      dotProduct_smul, smul_eq_mul]
  rw [hlhs, eq_neg_of_add_eq_zero_left hρ_eq, eq_neg_of_add_eq_zero_left hρq_eq,
    hdiv_Q, hdiv_ρq]; ring

omit hS in
/-- **Local buoyancy-variance entropy conservation law**: `ζ_t = -(1/2) div_Ω (b • B)`. -/
theorem continuous_entropy_evolution
    (hsol : IsContinuousTRSWSolution Ω kField f u h b) {t : ℝ} (ht : 0 ≤ t) {x : Fin 3 → ℝ}
    (hx : x ∈ Ω) :
    deriv (fun s ↦ elementalEntropy h b s x) t =
      -(1 / 2 : ℝ) * vecSurfaceDiv (kField x) (fun y ↦ b t y • buoyancyFlux u h b t y) x := by
  rcases hsol with ⟨V, U, hV, hIci, hU, hΩU, hu_c1, hh_c1, hb_c1, _, hh_pos, _, _, hmass, hbuoy⟩
  have htV := hIci ht; have hxU := hΩU hx
  have hh_dt := differentiableAt_slice_left hV htV hU hxU hh_c1
  have hb_dt := differentiableAt_slice_left hV htV hU hxU hb_c1
  have hev : (fun s ↦ elementalEntropy h b s x) =ᶠ[𝓝 t]
      fun s ↦ (1 / 2 : ℝ) * (h s x * b s x ^ 2) := by
    filter_upwards [hh_dt.continuousAt.eventually_ne (hh_pos t ht x hx).ne'] with s hs
    rw [elementalEntropy_eq_half_mul_sq hs, mul_assoc]
  have hloc := local_tracer_variance_evolution (kField := kField) hh_dt hb_dt
    (differentiableAt_slice_right htV hU hxU hu_c1)
    (differentiableAt_slice_right htV hU hxU hh_c1)
    (differentiableAt_slice_right htV hU hxU hb_c1) (hmass t ht x hx) (hbuoy t ht x hx)
  have hmul_diff : DifferentiableAt ℝ (fun s ↦ h s x * b s x ^ 2) t := hh_dt.fun_mul (hb_dt.pow 2)
  rw [hev.deriv_eq, deriv_const_mul (1 / 2 : ℝ) hmul_diff, hloc,
    show (fun y ↦ b t y • buoyancyFlux u h b t y) = fun y ↦ (h t y * b t y ^ 2) • u t y from
      funext fun y ↦ by rw [buoyancyFlux_def, smul_smul]; congr 1; ring]; ring

private lemma hasDerivAt_tracer_variance_zero
    {ρ q : ℝ → (Fin 3 → ℝ) → ℝ} {V : Set ℝ} {U : Set (Fin 3 → ℝ)} {t : ℝ}
    (hV : IsOpen V) (htV : t ∈ V) (hU : IsOpen U) (hΩU : Ω ⊆ U)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (V ×ˢ U))
    (hρ_c1 : ContDiffOn ℝ 1 (Function.uncurry ρ) (V ×ˢ U))
    (hq_c1 : ContDiffOn ℝ 1 (Function.uncurry q) (V ×ˢ U))
    (hu_tan : ∀ x ∈ Ω, dotProduct (u t x) (kField x) = 0)
    (hρ_eq : ∀ x ∈ Ω, deriv (fun s ↦ ρ s x) t + vecSurfaceDiv (kField x) (fun y ↦ ρ t y • u t y) x
      = 0)
    (hρq_eq : ∀ x ∈ Ω, deriv (fun s ↦ ρ s x * q s x) t +
      vecSurfaceDiv (kField x) (fun y ↦ (ρ t y * q t y) • u t y) x = 0) :
    HasDerivAt (fun s ↦ ∫ x in Ω, (ρ s x * q s x ^ 2) ∂euclideanSurfaceMeasure) 0 t := by
  have hvar_c1 : ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ ρ s y * q s y ^ 2) (V ×ˢ U) :=
    hρ_c1.mul (hq_c1.pow 2)
  have hd := hasDerivAt_surfaceIntegral (kField := kField) hV htV hU hΩU hvar_c1
  have hu_t := contDiffOn_slice_right hu_c1 htV
  have hρ_t := contDiffOn_slice_right hρ_c1 htV; have hq_t := contDiffOn_slice_right hq_c1 htV
  let fluxQ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ (ρ t y * q t y ^ 2) • u t y
  have hflux_c1 : ContDiffOn ℝ 1 fluxQ U := (hρ_t.mul (hq_t.pow 2)).smul hu_t
  have hflux_tan : ∀ x ∈ Ω, dotProduct (fluxQ x) (kField x) = 0 := fun x hx ↦ by
    rw [smul_dotProduct, hu_tan x hx, smul_zero]
  have hpt : ∀ x ∈ Ω, deriv (fun s ↦ ρ s x * q s x ^ 2) t = -vecSurfaceDiv (kField x) fluxQ x :=
    fun x hx ↦ local_tracer_variance_evolution
      (differentiableAt_slice_left hV htV hU (hΩU hx) hρ_c1)
      (differentiableAt_slice_left hV htV hU (hΩU hx) hq_c1)
      ((hu_t.contDiffAt (hU.mem_nhds (hΩU hx))).differentiableAt one_ne_zero)
      ((hρ_t.contDiffAt (hU.mem_nhds (hΩU hx))).differentiableAt one_ne_zero)
      ((hq_t.contDiffAt (hU.mem_nhds (hΩU hx))).differentiableAt one_ne_zero)
      (hρ_eq x hx) (hρq_eq x hx)
  have hint_eq : (∫ x in Ω, deriv (fun s ↦ ρ s x * q s x ^ 2) t ∂euclideanSurfaceMeasure) =
      -(∫ x in Ω, vecSurfaceDiv (kField x) fluxQ x ∂euclideanSurfaceMeasure) := by
    rw [← integral_neg]; exact setIntegral_congr_fun hS.measurableSet_surface hpt
  rw [hint_eq, integral_vecSurfaceDiv_eq_zero_of_tangential hU hΩU hflux_c1 hflux_tan,
    neg_zero] at hd; exact hd

private lemma hasDerivAt_totalEntropy_zero
    (hsol : IsContinuousTRSWSolution Ω kField f u h b) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (totalEntropy Ω h b) 0 t := by
  rcases hsol with ⟨V, U, hV, hIci, hU, hΩU, hu_c1, hh_c1, hb_c1, _, hh_pos, hu_tan, _,
    hmass, hbuoy⟩
  have htV := hIci ht
  let W : Set (ℝ × (Fin 3 → ℝ)) := (V ×ˢ U) ∩ Function.uncurry h ⁻¹' Ioi 0
  have hW_open : IsOpen W := hh_c1.continuousOn.isOpen_inter_preimage (hV.prod hU) isOpen_Ioi
  have hboxes : ∀ x : Ω, ∃ A : Set ℝ, ∃ B : Set (Fin 3 → ℝ),
      IsOpen A ∧ IsOpen B ∧ t ∈ A ∧ (x : Fin 3 → ℝ) ∈ B ∧ A ×ˢ B ⊆ W := fun x ↦
    isOpen_prod_iff.mp hW_open t x ⟨Set.mk_mem_prod htV (hΩU x.2), hh_pos t ht x x.2⟩
  choose A_set B_set hA_open hB_open ht_A hx_B hAB_sub using hboxes
  obtain ⟨s_fin, hs_cov⟩ := hS.isCompact_surface.elim_finite_subcover
    (fun x : Ω ↦ B_set x) (fun x ↦ hB_open x)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hx_B ⟨y, hy⟩⟩)
  let V' : Set ℝ := V ∩ ⋂ x ∈ s_fin, A_set x
  have hV'_nhds : V' ∈ 𝓝 t := Filter.inter_mem (hV.mem_nhds htV)
    ((Filter.biInter_finset_mem s_fin).mpr fun x _ ↦ (hA_open x).mem_nhds (ht_A x))
  have hev : totalEntropy Ω h b =ᶠ[𝓝 t]
      fun s ↦ (1 / 2 : ℝ) * ∫ x in Ω, (h s x * b s x ^ 2) ∂euclideanSurfaceMeasure := by
    filter_upwards [hV'_nhds] with s hs
    rw [totalEntropy_def, ← integral_const_mul]
    refine setIntegral_congr_fun hS.measurableSet_surface fun y hy ↦ ?_
    rcases mem_iUnion₂.mp (hs_cov hy) with ⟨x₀, hx₀, hyB⟩
    have hsA : s ∈ A_set x₀ := Set.mem_iInter₂.mp hs.2 x₀ hx₀
    have hpos_sy : 0 < h s y := (hAB_sub x₀ (Set.mk_mem_prod hsA hyB)).2
    rw [elementalEntropy_eq_half_mul_sq hpos_sy.ne']; ring
  have hd0 : HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * ∫ x in Ω, (h s x * b s x ^ 2) ∂euclideanSurfaceMeasure) 0 t := by
    have hd_c := (hasDerivAt_tracer_variance_zero hV htV hU hΩU hu_c1 hh_c1 hb_c1
      (hu_tan t ht) (hmass t ht) (hbuoy t ht)).const_mul (1 / 2 : ℝ)
    rwa [mul_zero] at hd_c
  exact hd0.congr_of_eventuallyEq hev

/-- **Global conservation of buoyancy-variance entropy** on closed `Ω`. -/
theorem continuous_entropy_conservation
    (hsol : IsContinuousTRSWSolution Ω kField f u h b) {t : ℝ} (ht : 0 ≤ t) :
    deriv (totalEntropy Ω h b) t = 0 := (hasDerivAt_totalEntropy_zero hsol ht).deriv

/-- Total buoyancy-variance entropy equals its initial value for all `t ≥ 0`. -/
theorem totalEntropy_eq_initial
    (hsol : IsContinuousTRSWSolution Ω kField f u h b) {t : ℝ} (ht : 0 ≤ t) :
    totalEntropy Ω h b t = totalEntropy Ω h b 0 :=
  eq_initial_of_hasDerivAt_zero (fun _ hs ↦ hasDerivAt_totalEntropy_zero hsol hs) ht

/-- **General advected tracer variance conservation** on closed `Ω`. -/
theorem tracer_variance_conservation
    {ρ q : ℝ → (Fin 3 → ℝ) → ℝ} {V : Set ℝ} {U : Set (Fin 3 → ℝ)} {t : ℝ}
    (hV : IsOpen V) (htV : t ∈ V) (hU : IsOpen U) (hΩU : Ω ⊆ U)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (V ×ˢ U))
    (hρ_c1 : ContDiffOn ℝ 1 (Function.uncurry ρ) (V ×ˢ U))
    (hq_c1 : ContDiffOn ℝ 1 (Function.uncurry q) (V ×ˢ U))
    (hu_tan : ∀ x ∈ Ω, dotProduct (u t x) (kField x) = 0)
    (hρ_eq : ∀ x ∈ Ω, deriv (fun s ↦ ρ s x) t + vecSurfaceDiv (kField x) (fun y ↦ ρ t y • u t y) x
      = 0)
    (hρq_eq : ∀ x ∈ Ω, deriv (fun s ↦ ρ s x * q s x) t +
      vecSurfaceDiv (kField x) (fun y ↦ (ρ t y * q t y) • u t y) x = 0) :
    deriv (fun s ↦ ∫ x in Ω, (ρ s x * q s x ^ 2) ∂euclideanSurfaceMeasure) t = 0 :=
  (hasDerivAt_tracer_variance_zero hV htV hU hΩU hu_c1 hρ_c1 hq_c1 hu_tan hρ_eq hρq_eq).deriv

end EnergyAndEntropyConservation

/-- Prognostic buoyancy-variance entropy `ζ(q) = q₁² / (2 q₀)` for `q = (h, h b)`. -/
def prognosticEntropy (q : Fin 2 → ℝ) : ℝ := (q 1) ^ 2 / (2 * q 0)
/-- Definitional unfolding of `prognosticEntropy`. -/
theorem prognosticEntropy_def (q : Fin 2 → ℝ) : prognosticEntropy q = (q 1) ^ 2 / (2 * q 0)  := by
  rfl
/-- Representation of `elementalEntropy` in terms of `prognosticEntropy` on `![h, h * b]`. -/
theorem elementalEntropy_eq_prognosticEntropy (h b : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ)
    (x : Fin 3 → ℝ) : elementalEntropy h b t x = prognosticEntropy ![h t x, h t x * b t x] := by
  simp [elementalEntropy_def, prognosticEntropy_def]; ring

/-- Partial derivatives of `prognosticEntropy` at `q = (h₀, h₀ b₀)` for `h₀ ≠ 0`. -/
theorem deriv_prognosticEntropy_components {h₀ b₀ : ℝ} (hh₀ : h₀ ≠ 0) :
    deriv (fun η : ℝ ↦ prognosticEntropy ![η, h₀ * b₀]) h₀ = -(1 / 2 : ℝ) * b₀ ^ 2 ∧
      deriv (fun σ : ℝ ↦ prognosticEntropy ![h₀, σ]) (h₀ * b₀) = b₀ := by
  refine ⟨?_, ?_⟩
  · have hd := (hasDerivAt_inv hh₀).const_mul ((1 / 2 : ℝ) * (h₀ * b₀) ^ 2)
    have hfn : (fun η : ℝ ↦ prognosticEntropy ![η, h₀ * b₀]) =
        fun η ↦ ((1 / 2 : ℝ) * (h₀ * b₀) ^ 2) * η⁻¹ :=
      funext fun η ↦ by simp [prognosticEntropy_def]; ring
    rw [hfn, hd.deriv]; field_simp [hh₀]
  · have hd := (hasDerivAt_pow 2 (h₀ * b₀)).const_mul (2 * h₀)⁻¹
    have hfn : (fun σ : ℝ ↦ prognosticEntropy ![h₀, σ]) = fun σ ↦ (2 * h₀)⁻¹ * σ ^ 2 :=
      funext fun σ ↦ by simp [prognosticEntropy_def, div_eq_inv_mul]
    rw [hfn, hd.deriv]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hh₀]

/-- Explicit `2 × 2` Hessian matrix `h₀⁻¹ • [[b₀², -b₀], [-b₀, 1]]` of `prognosticEntropy`. -/
def entropyHessian (h₀ b₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  h₀⁻¹ • Matrix.of ![![b₀ ^ 2, -b₀], ![-b₀, 1]]
/-- Definitional unfolding of `entropyHessian`. -/
theorem entropyHessian_def (h₀ b₀ : ℝ) :
    entropyHessian h₀ b₀ = h₀⁻¹ • Matrix.of ![![b₀ ^ 2, -b₀], ![-b₀, 1]]  := by rfl
/-- `(0, 0)` entry of `entropyHessian`. -/
@[simp] theorem entropyHessian_zero_zero (h₀ b₀ : ℝ) :
    entropyHessian h₀ b₀ 0 0 = h₀⁻¹ * b₀ ^ 2 := by
  rfl
/-- `(0, 1)` entry of `entropyHessian`. -/
@[simp] theorem entropyHessian_zero_one (h₀ b₀ : ℝ) : entropyHessian h₀ b₀ 0 1 = h₀⁻¹ * (-b₀) := by
  rfl
/-- `(1, 0)` entry of `entropyHessian`. -/
@[simp] theorem entropyHessian_one_zero (h₀ b₀ : ℝ) : entropyHessian h₀ b₀ 1 0 = h₀⁻¹ * (-b₀) := by
  rfl
/-- `(1, 1)` entry of `entropyHessian`. -/
@[simp] theorem entropyHessian_one_one (h₀ b₀ : ℝ) : entropyHessian h₀ b₀ 1 1 = h₀⁻¹ * 1  := by rfl

/-- Second Fréchet partial derivatives of `prognosticEntropy` at `q = (h₀, h₀ b₀)` (`h₀ ≠ 0`) equal
`entropyHessian h₀ b₀`. -/
theorem hessian_prognosticEntropy_eq_entropyHessian {h₀ b₀ : ℝ} (hh₀ : h₀ ≠ 0) (i j : Fin 2) :
    fderiv ℝ (fun p : Fin 2 → ℝ ↦ fderiv ℝ prognosticEntropy p (Pi.single j 1))
      ![h₀, h₀ * b₀] (Pi.single i 1) = entropyHessian h₀ b₀ i j := by
  let p₀ : Fin 2 → ℝ := ![h₀, h₀ * b₀]
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1
  have hp0_ne : ∀ᶠ p : Fin 2 → ℝ in 𝓝 p₀, p 0 ≠ 0 :=
    (continuous_apply (0 : Fin 2)).continuousAt.eventually_ne hh₀
  have hfderiv_ev : ∀ᶠ p : Fin 2 → ℝ in 𝓝 p₀,
      fderiv ℝ prognosticEntropy p (Pi.single 0 1) = -((1 / 2 : ℝ) * ((p 1) ^ 2 * ((p 0) ^ 2)⁻¹)) ∧
        fderiv ℝ prognosticEntropy p (Pi.single 1 1) = p 1 * (p 0)⁻¹ := by
    filter_upwards [hp0_ne] with p hp
    have hd0 := pr0.hasFDerivAt (x := p); have hd1 := pr1.hasFDerivAt (x := p)
    have hinv : HasFDerivAt (fun r : Fin 2 → ℝ ↦ (r 0)⁻¹) ((-((p 0) ^ 2)⁻¹) • pr0) p :=
      (hasDerivAt_inv hp).comp_hasFDerivAt p hd0
    have hd_base : HasFDerivAt (fun r : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ((r 1) ^ 2 * (r 0)⁻¹)) _ p :=
      ((hd1.pow 2).mul hinv).const_mul (1 / 2 : ℝ)
    have hfn : prognosticEntropy = fun r : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * ((r 1) ^ 2 * (r 0)⁻¹) :=
      funext fun r ↦ by simp [prognosticEntropy_def]; ring
    rw [hfn, hd_base.fderiv]
    exact ⟨by simp [pr0, pr1], by simp [pr0, pr1]; field_simp [hp]⟩
  have hev0 : (fun p : Fin 2 → ℝ ↦ fderiv ℝ prognosticEntropy p (Pi.single 0 1)) =ᶠ[𝓝 p₀]
      fun p ↦ -((1 / 2 : ℝ) * ((p 1) ^ 2 * ((p 0) ^ 2)⁻¹)) := hfderiv_ev.mono fun _ hp ↦ hp.1
  have hev1 : (fun p : Fin 2 → ℝ ↦ fderiv ℝ prognosticEntropy p (Pi.single 1 1)) =ᶠ[𝓝 p₀]
      fun p ↦ p 1 * (p 0)⁻¹ := hfderiv_ev.mono fun _ hp ↦ hp.2
  have hd0 := pr0.hasFDerivAt (x := p₀); have hd1 := pr1.hasFDerivAt (x := p₀)
  have hinv1 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ (p 0)⁻¹) ((-((p₀ 0) ^ 2)⁻¹) • pr0) p₀ :=
    (hasDerivAt_inv hh₀).comp_hasFDerivAt p₀ hd0
  have hinv2 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ ((p 0) ^ 2)⁻¹) _ p₀ :=
    (hasDerivAt_inv (pow_ne_zero 2 hh₀)).comp_hasFDerivAt p₀ (hd0.pow 2)
  fin_cases j
  · change fderiv ℝ (fun p : Fin 2 → ℝ ↦ fderiv ℝ prognosticEntropy p (Pi.single 0 1))
        p₀ (Pi.single i 1) = entropyHessian h₀ b₀ i 0
    have hg0 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ -((1 / 2 : ℝ) * ((p 1) ^ 2 * ((p 0) ^ 2)⁻¹)))
        _ p₀ := (((hd1.pow 2).mul hinv2).const_mul (1 / 2 : ℝ)).neg
    rw [hev0.fderiv_eq, hg0.fderiv]
    fin_cases i <;> { simp [p₀, pr0, pr1]; field_simp [hh₀] }
  · change fderiv ℝ (fun p : Fin 2 → ℝ ↦ fderiv ℝ prognosticEntropy p (Pi.single 1 1))
        p₀ (Pi.single i 1) = entropyHessian h₀ b₀ i 1
    have hg1 : HasFDerivAt (fun p : Fin 2 → ℝ ↦ p 1 * (p 0)⁻¹) _ p₀ := hd1.mul hinv1
    rw [hev1.fderiv_eq, hg1.fderiv]
    fin_cases i
    · simp [p₀, pr0, pr1]; field_simp [hh₀]
    · simp [p₀, pr0, pr1]

/-- **Characteristic polynomial of `entropyHessian`**:
`charpoly (entropyHessian h₀ b₀) = X * (X - C ((1 + b₀²) / h₀))`, with roots `0` and
`(1 + b₀²) / h₀`. -/
theorem charpoly_entropyHessian (h₀ b₀ : ℝ) :
    (entropyHessian h₀ b₀).charpoly = X * (X - C ((1 + b₀ ^ 2) / h₀)) ∧
      ∀ μ : ℝ, Polynomial.eval μ (entropyHessian h₀ b₀).charpoly = 0 ↔
        μ = 0 ∨ μ = (1 + b₀ ^ 2) / h₀ := by
  have hcp : (entropyHessian h₀ b₀).charpoly = X * (X - C ((1 + b₀ ^ 2) / h₀)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ 0 1 Fin.zero_ne_one,
      Matrix.charmatrix_apply_ne _ 1 0 Fin.zero_ne_one.symm, entropyHessian_zero_zero,
      entropyHessian_zero_one, entropyHessian_one_zero, entropyHessian_one_one, mul_one, mul_neg,
      div_eq_mul_inv, map_mul, map_add, map_neg, map_pow, map_one]; ring
  refine ⟨hcp, fun μ ↦ ?_⟩
  rw [hcp]; simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero]

/-- For positive depth `0 < h₀`, `entropyHessian h₀ b₀` is symmetric positive semidefinite. -/
theorem posSemidef_entropyHessian {h₀ : ℝ} (hh₀ : 0 < h₀) (b₀ : ℝ) :
    (entropyHessian h₀ b₀).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [entropyHessian_def]
  · have hquad : star v ⬝ᵥ (entropyHessian h₀ b₀ *ᵥ v) = h₀⁻¹ * (b₀ * v 0 - v 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hquad]; exact mul_nonneg (inv_nonneg.mpr hh₀.le) (sq_nonneg _)

/-- **Convexity of `prognosticEntropy`** on `{q : Fin 2 → ℝ | 0 < q 0}`. -/
theorem convexOn_prognosticEntropy :
    ConvexOn ℝ {q : Fin 2 → ℝ | 0 < q 0} prognosticEntropy := by
  refine ⟨?_, fun x (hx : 0 < x 0) y (hy : 0 < y 0) a b ha hb hab ↦ ?_⟩
  · intro x (hx : 0 < x 0) y (hy : 0 < y 0) a b ha hb hab
    change 0 < a * x 0 + b * y 0
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [hy]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
  · have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have hcomb_pos : 0 < a * x 0 + (1 - a) * y 0 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp [hy]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
    change (a * x 1 + (1 - a) * y 1) ^ 2 / (2 * (a * x 0 + (1 - a) * y 0)) ≤
      a * ((x 1) ^ 2 / (2 * x 0)) + (1 - a) * ((y 1) ^ 2 / (2 * y 0))
    rw [← sub_nonneg]
    have hdiff : a * ((x 1) ^ 2 / (2 * x 0)) + (1 - a) * ((y 1) ^ 2 / (2 * y 0)) -
        (a * x 1 + (1 - a) * y 1) ^ 2 / (2 * (a * x 0 + (1 - a) * y 0)) =
        a * (1 - a) * (x 1 * y 0 - y 1 * x 0) ^ 2 /
          (2 * x 0 * y 0 * (a * x 0 + (1 - a) * y 0)) := by
      field_simp [hx.ne', hy.ne', hcomb_pos.ne']; ring
    rw [hdiff]; exact div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (by positivity)

/-- Prognostic tracer variance `(ρ q)² / ρ` in variables `p = (ρ, ρ q)`. -/
def prognosticTracerVariance (p : Fin 2 → ℝ) : ℝ := (p 1) ^ 2 / p 0
/-- Definitional unfolding of `prognosticTracerVariance`. -/
theorem prognosticTracerVariance_def (p : Fin 2 → ℝ) :
    prognosticTracerVariance p = (p 1) ^ 2 / p 0  := by rfl

/-- **Convexity of general tracer variance** `(ρ q)² / ρ` on `{p : Fin 2 → ℝ | 0 < p 0}`. -/
theorem convexOn_tracerVariance :
    ConvexOn ℝ {p : Fin 2 → ℝ | 0 < p 0} prognosticTracerVariance := by
  have heq : prognosticTracerVariance = fun p ↦ (2 : ℝ) • prognosticEntropy p :=
    funext fun p ↦ by simp [prognosticTracerVariance_def, prognosticEntropy_def]; ring
  rw [heq]; exact convexOn_prognosticEntropy.smul zero_le_two

/-! ### 3. Operator-Split Continuous TRSW Equations and Exact Equivalence -/

/-- Classical `C¹` solution predicate for the operator-split continuous TRSW system on `Ω ⊆ ℝ³`. -/
def IsSplitContinuousTRSWSolution (Ω : Set (Fin 3 → ℝ)) (kField : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (f : ℝ → (Fin 3 → ℝ) → ℝ) (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (h b : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ V : Set ℝ, ∃ U : Set (Fin 3 → ℝ),
    IsOpen V ∧ Set.Ici (0 : ℝ) ⊆ V ∧ IsOpen U ∧ Ω ⊆ U ∧
    ContDiffOn ℝ 1 (Function.uncurry u) (V ×ˢ U) ∧ ContDiffOn ℝ 1 (Function.uncurry h) (V ×ˢ U) ∧
    ContDiffOn ℝ 1 (Function.uncurry b) (V ×ˢ U) ∧ ContinuousOn (Function.uncurry f) (V ×ˢ Ω) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, 0 < h t x) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, dotProduct (u t x) (kField x) = 0) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω,
      deriv (fun s ↦ u s x) t + absVorticity kField f u t x • crossProduct (kField x) (u t x) +
        scalarTangentialGrad (kField x) (potential u h b t) x +
        (1 / 4 : ℝ) • (b t x • scalarTangentialGrad (kField x) (h t) x +
          scalarTangentialGrad (kField x) (fun y ↦ h t y * b t y) x -
          h t x • scalarTangentialGrad (kField x) (b t) x) = 0) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω,
      deriv (fun s ↦ h s x) t + vecSurfaceDiv (kField x) (massFlux u h t) x = 0) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω,
      deriv (fun s ↦ h s x * b s x) t +
        (1 / 2 : ℝ) * (vecSurfaceDiv (kField x) (buoyancyFlux u h b t) x +
          b t x * vecSurfaceDiv (kField x) (massFlux u h t) x +
          dotProduct (massFlux u h t x) (scalarTangentialGrad (kField x) (b t) x)) = 0)

/-- Definitional equivalence characterizing `IsSplitContinuousTRSWSolution`. -/
theorem isSplitContinuousTRSWSolution_def (Ω : Set (Fin 3 → ℝ))
    (kField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (f : ℝ → (Fin 3 → ℝ) → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (h b : ℝ → (Fin 3 → ℝ) → ℝ) :
    IsSplitContinuousTRSWSolution Ω kField f u h b ↔
      ∃ V : Set ℝ, ∃ U : Set (Fin 3 → ℝ),
        IsOpen V ∧ Set.Ici (0 : ℝ) ⊆ V ∧ IsOpen U ∧ Ω ⊆ U ∧
        ContDiffOn ℝ 1 (Function.uncurry u) (V ×ˢ U) ∧
        ContDiffOn ℝ 1 (Function.uncurry h) (V ×ˢ U) ∧
        ContDiffOn ℝ 1 (Function.uncurry b) (V ×ˢ U) ∧ ContinuousOn (Function.uncurry f) (V ×ˢ Ω) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, 0 < h t x) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, dotProduct (u t x) (kField x) = 0) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω,
          deriv (fun s ↦ u s x) t + absVorticity kField f u t x • crossProduct (kField x) (u t x) +
            scalarTangentialGrad (kField x) (potential u h b t) x +
            (1 / 4 : ℝ) • (b t x • scalarTangentialGrad (kField x) (h t) x +
              scalarTangentialGrad (kField x) (fun y ↦ h t y * b t y) x -
              h t x • scalarTangentialGrad (kField x) (b t) x) = 0) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω,
          deriv (fun s ↦ h s x) t + vecSurfaceDiv (kField x) (massFlux u h t) x = 0) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω,
          deriv (fun s ↦ h s x * b s x) t +
            (1 / 2 : ℝ) * (vecSurfaceDiv (kField x) (buoyancyFlux u h b t) x +
              b t x * vecSurfaceDiv (kField x) (massFlux u h t) x +
              dotProduct (massFlux u h t x) (scalarTangentialGrad (kField x) (b t) x)) = 0) :=
  Iff.rfl

/-- Direct split-form local buoyancy-variance entropy evolution in integration-by-parts form
`ζ_t = -(1/2) (B ⬝ᵥ ∇_Ω b + b div_Ω B)`, derived purely from the split mass and split buoyancy
equations without spatial product-rule expansion of `div_Ω B`. -/
theorem split_entropy_ibp_evolution
    {kField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {h b : ℝ → (Fin 3 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (hh_ne : h t x ≠ 0) (hh_dt : DifferentiableAt ℝ (fun s ↦ h s x) t)
    (hhb_dt : DifferentiableAt ℝ (fun s ↦ h s x * b s x) t)
    (hmass : deriv (fun s ↦ h s x) t + vecSurfaceDiv (kField x) (massFlux u h t) x = 0)
    (hbuoy_split : deriv (fun s ↦ h s x * b s x) t +
      (1 / 2 : ℝ) * (vecSurfaceDiv (kField x) (buoyancyFlux u h b t) x +
        b t x * vecSurfaceDiv (kField x) (massFlux u h t) x +
        dotProduct (massFlux u h t x) (scalarTangentialGrad (kField x) (b t) x)) = 0) :
    deriv (fun s ↦ elementalEntropy h b s x) t =
      -(1 / 2 : ℝ) * (dotProduct (buoyancyFlux u h b t x)
          (scalarTangentialGrad (kField x) (b t) x) +
        b t x * vecSurfaceDiv (kField x) (buoyancyFlux u h b t) x) := by
  have hd_ent : HasDerivAt (fun s ↦ ((1 / 2 : ℝ) * (h s x * b s x) ^ 2) * (h s x)⁻¹) _ t :=
    ((hhb_dt.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)).mul (hh_dt.hasDerivAt.inv hh_ne)
  have hfn : (fun s ↦ elementalEntropy h b s x) =
      fun s ↦ ((1 / 2 : ℝ) * (h s x * b s x) ^ 2) * (h s x)⁻¹ :=
    funext fun s ↦ by rw [elementalEntropy_def, div_eq_mul_inv]
  have hchain : deriv (fun s ↦ elementalEntropy h b s x) t =
      -(1 / 2 : ℝ) * b t x ^ 2 * deriv (fun s ↦ h s x) t +
        b t x * deriv (fun s ↦ h s x * b s x) t := by
    rw [hfn, hd_ent.deriv]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    field_simp [hh_ne]; ring
  rw [hchain, eq_neg_of_add_eq_zero_left hmass, eq_neg_of_add_eq_zero_left hbuoy_split,
    buoyancyFlux_eq_smul_massFlux, smul_dotProduct, smul_eq_mul]; ring

/-- Pointwise operator-splitting identities for thermal pressure gradient and buoyancy flux
divergence. -/
theorem split_operators_eq {k : Fin 3 → ℝ} {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {h b : ℝ → (Fin 3 → ℝ) → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (hu_x : DifferentiableAt ℝ (u t) x) (hh_x : DifferentiableAt ℝ (h t) x)
    (hb_x : DifferentiableAt ℝ (b t) x) :
    (1 / 4 : ℝ) • (b t x • scalarTangentialGrad k (h t) x +
        scalarTangentialGrad k (fun y ↦ h t y * b t y) x -
        h t x • scalarTangentialGrad k (b t) x) =
      ((1 / 2 : ℝ) * b t x) • scalarTangentialGrad k (h t) x ∧
    (1 / 2 : ℝ) * (vecSurfaceDiv k (buoyancyFlux u h b t) x +
        b t x * vecSurfaceDiv k (massFlux u h t) x +
        dotProduct (massFlux u h t x) (scalarTangentialGrad k (b t) x)) =
      vecSurfaceDiv k (buoyancyFlux u h b t) x := by
  refine ⟨?_, ?_⟩
  · rw [scalarTangentialGrad_mul k hh_x hb_x]
    ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
  · have hdiv_B : vecSurfaceDiv k (buoyancyFlux u h b t) x =
        dotProduct (scalarTangentialGrad k (b t) x) (massFlux u h t x) +
          b t x * vecSurfaceDiv k (massFlux u h t) x := by
      rw [show buoyancyFlux u h b t = fun y ↦ b t y • massFlux u h t y from
        funext fun y ↦ buoyancyFlux_eq_smul_massFlux u h b t y,
        vecSurfaceDiv_scalar_mul k (v := massFlux u h t) hb_x (hh_x.fun_smul hu_x)]
    rw [hdiv_B, dotProduct_comm (massFlux u h t x)]; ring

/-- **Exact equivalence of the operator-split and vector-invariant continuous TRSW systems**. -/
@[simp, grind =]
theorem isSplitContinuousTRSWSolution_iff (Ω : Set (Fin 3 → ℝ))
    (kField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (f : ℝ → (Fin 3 → ℝ) → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (h b : ℝ → (Fin 3 → ℝ) → ℝ) :
    IsSplitContinuousTRSWSolution Ω kField f u h b ↔
      IsContinuousTRSWSolution Ω kField f u h b := by
  constructor <;>
    rintro ⟨V, U, hV, hIci, hU, hΩU, hu_c1, hh_c1, hb_c1, hf_c, hh_pos, hu_tan, hmom, hmass,
      hbuoy⟩ <;>
    refine ⟨V, U, hV, hIci, hU, hΩU, hu_c1, hh_c1, hb_c1, hf_c, hh_pos, hu_tan, ?_, hmass, ?_⟩ <;>
    intro t ht x hx <;>
    obtain ⟨hp, hb_split⟩ := split_operators_eq (k := kField x)
      (differentiableAt_slice_right (hIci ht) hU (hΩU hx) hu_c1)
      (differentiableAt_slice_right (hIci ht) hU (hΩU hx) hh_c1)
      (differentiableAt_slice_right (hIci ht) hU (hΩU hx) hb_c1)
  · have hm := hmom t ht x hx; rwa [hp] at hm
  · have hb0 := hbuoy t ht x hx; rwa [hb_split] at hb0
  · have hm := hmom t ht x hx; rwa [← hp] at hm
  · have hb0 := hbuoy t ht x hx; rwa [← hb_split] at hb0

/-- Global conservation of mass, mass-weighted buoyancy, energy, and entropy for operator-split
continuous TRSW solutions. -/
theorem split_continuous_conservation
    {Ω : Set (Fin 3 → ℝ)} {kField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    [hS : IsCompactOrientedC2Surface Ω ∅ kField (fun _ ↦ 0)]
    {f : ℝ → (Fin 3 → ℝ) → ℝ} {u : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {h b : ℝ → (Fin 3 → ℝ) → ℝ}
    (hsplit : IsSplitContinuousTRSWSolution Ω kField f u h b) {t : ℝ} (ht : 0 ≤ t) :
    deriv (totalMass Ω h) t = 0 ∧ deriv (totalMassWeightedBuoyancy Ω h b) t = 0 ∧
      deriv (totalEnergy Ω u h b) t = 0 ∧ deriv (totalEntropy Ω h b) t = 0 := by
  have hsol := (isSplitContinuousTRSWSolution_iff Ω kField f u h b).mp hsplit
  obtain ⟨hm, hb0⟩ := continuous_mass_and_buoyancy_conservation hsol ht
  exact ⟨hm, hb0, continuous_energy_conservation hsol ht, continuous_entropy_conservation hsol ht⟩

end Papers.arxiv_2310_16237
