module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stepien, Krzysztof Pomorski,
   "Bogomolny approach in description of superconducting structures", arXiv:2308.09172 (v1),
   https://arxiv.org/abs/2308.09172v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09172.CurvedGLPartials
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# CSNC Non-Invariance, Sine-Gordon Topological Sectors, and $U(1)$ Gauge Symmetry

Formalization of Section 5 of Stępień & Pomorski (`arXiv:2308.09172v1`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `isStrongNecessary2D_not_invariant_of_divergentInvariant2D`: explicit counterexample showing
   non-invariance of Strong Necessary Conditions under null-Lagrangian gauging.
2. `sineGordonLagrangian`, `eulerLagrange2D_sineGordon`, `InSineGordonSector`, and
   `topCharge1D_time_independent_sector`: sine-Gordon Euler–Lagrange equation and time-independent
   topological sector charge.
3. `u1GaugeTransform`, `glCovDeriv*_gauge_covariant`, `curvedGLLagrangian_gauge_invariant`,
   `gaugeTopInvariant1_gauge_invariant`, `gaugeTopInvariant1Swapped_gauge_invariant`, and
   `divergentInvariantGL_not_gauge_invariant`: exact $U(1)$ gauge symmetry vs. non-gauge-invariance
   of divergent invariants.
-/

public section

open Filter
open scoped ContDiff Topology

namespace Papers.arxiv_2308_09172

private lemma hasDerivAt_sq {𝕜 : Type*} [NontriviallyNormedField 𝕜] (x : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x

private lemma diff_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1 :=
  hf.comp p.1 ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const p.2))

private lemma diff_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun y ↦ f (p.1, y)) p.2 :=
  hf.comp p.2 ((differentiableAt_const p.1).prodMk (differentiableAt_id (𝕜 := ℝ)))

private lemma hasDerivAt_ofReal_comp {g : ℝ → ℝ} {dg : ℝ} {t : ℝ} (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s ↦ (g s : ℂ)) (dg : ℂ) t := by
  simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hg

private lemma hasDerivAt_cexp_real {f : ℝ → ℂ} {df : ℂ} {t : ℝ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s ↦ Complex.exp (f s)) (Complex.exp (f t) * df) t := by
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using
    ((hasDerivAt_id (f t)).cexp.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hf

private lemma contDiffAt_partialFst_partialSnd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1 (partialFst f) p ∧ ContDiffAt ℝ 1 (partialSnd f) p := by
  have hp : partialFst f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q (1, 0) := by
    filter_upwards [hf.eventually (by simp)] with q hq
    exact (hq.differentiableAt (by norm_num)).hasFDerivAt.partialFst_eq
  have hz : partialSnd f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q (0, 1) := by
    filter_upwards [hf.eventually (by simp)] with q hq
    exact (hq.differentiableAt (by norm_num)).hasFDerivAt.partialSnd_eq
  exact ⟨((hf.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq hp,
    ((hf.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq hz⟩

private lemma partialFst_partialSnd_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialFst (partialSnd f) p = partialSnd (partialFst f) p := by
  obtain ⟨U, hUcd, hU, hUp⟩ := eventually_nhds_iff.mp (hf.eventually (by simp))
  exact partialFst_partialSnd_eq_partialSnd_partialFst hU
    (fun q hq ↦ (hUcd q hq).contDiffWithinAt) hUp

/-! ### 1. Non-Invariance of CSNC and Sine-Gordon Time Conservation -/

section NonInvarianceAndSineGordon

/-- Non-invariance of 2D CSNC under adding `divergentInvariant2D (fun w ↦ -w) (fun w ↦ -w)` to
`F(u, u_x, u_t) = (1/2)(u_x² + u_t²)`: `u(x, t) = x + t` solves `F'`-CSNC with `EL = 0`, while
`F`-CSNC fails everywhere. -/
theorem isStrongNecessary2D_not_invariant_of_divergentInvariant2D (p : ℝ × ℝ) :
    let F : ℝ × ℝ × ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * (z.2.1 ^ 2 + z.2.2 ^ 2)
    let R2 : ℝ → ℝ := fun w ↦ -w; let R3 : ℝ → ℝ := fun w ↦ -w
    let F' : ℝ × ℝ × ℝ → ℝ := fun z ↦ F z + divergentInvariant2D R2 R3 z.1 z.2.1 z.2.2
    let u : ℝ × ℝ → ℝ := fun q ↦ q.1 + q.2
    IsStrongNecessary2D F' u p ∧ ¬ IsStrongNecessary2D F u p ∧
      eulerLagrange2D F' u p = eulerLagrange2D F u p ∧
      eulerLagrange2D F u p = 0 ∧ u (0, 0) ≠ u (1, 0) := by
  intro F R2 R3 F' u
  have hux : ∀ q, partialRealPhi u q = 1 := fun q ↦ by rw [partialRealPhi_def]; simp [u]
  have hut : ∀ q, partialRealZ u q = 1 := fun q ↦ by rw [partialRealZ_def]; simp [u]
  have hR2 : deriv R2 = fun _ ↦ (-1 : ℝ) := funext fun w ↦ by simp [R2]
  have hR3 : deriv R3 = fun _ ↦ (-1 : ℝ) := funext fun w ↦ by simp [R3]
  have hF' : F' = fun z : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * (z.2.1 ^ 2 + z.2.2 ^ 2) - z.2.1 - z.2.2 := by
    ext z; simp only [F', F, divergentInvariant2D_apply, hR2, hR3]; ring
  have hcsnc' : ∀ q, IsStrongNecessary2D F' u q := fun q ↦ by
    rw [isStrongNecessary2D_def, hF', hux q, hut q]
    refine ⟨by rw [jetPartialU_def]; simp, ?_, ?_⟩
    · rw [jetPartialUx_def, show (fun vx : ℝ ↦ (1 / 2 : ℝ) * ((u q, vx, 1).2.1 ^ 2 +
        (u q, vx, 1).2.2 ^ 2) - (u q, vx, 1).2.1 - (u q, vx, 1).2.2) = fun vx ↦
        (1 / 2 : ℝ) * (vx ^ 2 + 1) - vx - 1 from by ext vx; simp]
      have hd : HasDerivAt (fun vx : ℝ ↦ (1 / 2 : ℝ) * (vx ^ 2 + 1) - vx - 1) 0 1 :=
        (((((hasDerivAt_sq (1 : ℝ)).add_const 1).const_mul (1 / 2)).fun_sub
          (hasDerivAt_id 1)).sub_const 1).congr_deriv (by norm_num)
      exact hd.deriv
    · rw [jetPartialUt_def, show (fun vt : ℝ ↦ (1 / 2 : ℝ) * ((u q, 1, vt).2.1 ^ 2 +
        (u q, 1, vt).2.2 ^ 2) - (u q, 1, vt).2.1 - (u q, 1, vt).2.2) = fun vt ↦
        (1 / 2 : ℝ) * (1 + vt ^ 2) - 1 - vt from by ext vt; simp]
      have hd : HasDerivAt (fun vt : ℝ ↦ (1 / 2 : ℝ) * (1 + vt ^ 2) - 1 - vt) 0 1 :=
        (((((hasDerivAt_sq (1 : ℝ)).const_add 1).const_mul (1 / 2)).sub_const 1).fun_sub
          (hasDerivAt_id 1)).congr_deriv (by norm_num)
      exact hd.deriv
  have hnot : ¬ IsStrongNecessary2D F u p := by
    intro hp; have h2 := ((isStrongNecessary2D_def F u p).mp hp).2.1
    rw [hux p, hut p, jetPartialUx_def, show (fun vx : ℝ ↦ F (u p, vx, 1)) =
      fun vx ↦ (1 / 2 : ℝ) * (vx ^ 2 + 1) from by ext vx; simp [F],
      (((hasDerivAt_sq (1 : ℝ)).add_const 1).const_mul (1 / 2)).deriv] at h2
    norm_num at h2
  have hF_cd : ContDiffAt ℝ 2 F (u p, partialRealPhi u p, partialRealZ u p) :=
    (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).pow 2 |>.add
      ((contDiff_snd.comp contDiff_snd).pow 2))).contDiffAt
  have hEL_eq : eulerLagrange2D F' u p = eulerLagrange2D F u p :=
    eulerLagrange2D_add_divergentInvariant2D contDiff_id.neg contDiff_id.neg hF_cd
      (contDiff_fst.add contDiff_snd).contDiffAt
  refine ⟨hcsnc' p, hnot, hEL_eq, ?_, by simp [u]⟩
  rw [← hEL_eq]
  exact eulerLagrange2D_eq_zero_of_isStrongNecessary2D isOpen_univ (Set.mem_univ p)
    (fun q _ ↦ hcsnc' q)

/-- 2D sine-Gordon Lagrangian `L(u, u_x, u_t) = (1/2)(u_t² - u_x²) - V(u)`. -/
noncomputable def sineGordonLagrangian (mu lam u ux ut : ℝ) : ℝ :=
  (1 / 2) * (ut ^ 2 - ux ^ 2) - sineGordonPotential mu lam u
theorem sineGordonLagrangian_def (mu lam u ux ut : ℝ) : sineGordonLagrangian mu lam u ux ut =
    (1 / 2) * (ut ^ 2 - ux ^ 2) - sineGordonPotential mu lam u := by
  unfold sineGordonLagrangian; rfl
@[simp] theorem sineGordonLagrangian_apply (mu lam u ux ut : ℝ) :
    sineGordonLagrangian mu lam u ux ut =
      (1 / 2) * (ut ^ 2 - ux ^ 2) - sineGordonPotential mu lam u :=
  sineGordonLagrangian_def mu lam u ux ut

/-- Explicit 2D Euler–Lagrange operator for `sineGordonLagrangian` (`λ ≠ 0`):
`u_{xx} - u_{tt} - (μ² / λ) sin(λ u)`. -/
theorem eulerLagrange2D_sineGordon {mu lam : ℝ} (hlam : lam ≠ 0) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerLagrange2D (fun z ↦ sineGordonLagrangian mu lam z.1 z.2.1 z.2.2) u p =
      partialRealPhi (partialRealPhi u) p - partialRealZ (partialRealZ u) p -
        (mu ^ 2 / lam) * Real.sin (lam * u p) := by
  have hU : jetPartialU (fun z ↦ sineGordonLagrangian mu lam z.1 z.2.1 z.2.2)
        (u p) (partialRealPhi u p) (partialRealZ u p) =
      -(mu ^ 2 / lam) * Real.sin (lam * u p) := by
    rw [jetPartialU_def]
    have hcos : HasDerivAt (fun w : ℝ ↦ Real.cos (lam * w)) (-Real.sin (lam * u p) * lam) (u p) :=
      by simpa [Function.comp_def] using ((hasDerivAt_id (u p)).const_mul lam).cos
    have hfn : (fun w ↦ sineGordonLagrangian mu lam w (partialRealPhi u p) (partialRealZ u p)) =
        fun w ↦ 1 / 2 * (partialRealZ u p ^ 2 - partialRealPhi u p ^ 2) -
          mu ^ 2 / lam ^ 2 * (1 - Real.cos (lam * w)) := by
      ext w; simp [sineGordonLagrangian_apply, sineGordonPotential_apply]
    rw [hfn, ((hcos.const_sub 1).const_mul (mu ^ 2 / lam ^ 2) |>.const_sub _).deriv]
    field_simp [hlam]
  have hUx : (fun q ↦ jetPartialUx (fun z ↦ sineGordonLagrangian mu lam z.1 z.2.1 z.2.2)
      (u q) (partialRealPhi u q) (partialRealZ u q)) = fun q ↦ -partialRealPhi u q := by
    ext q; rw [jetPartialUx_def, show (fun vx ↦ sineGordonLagrangian mu lam (u q) vx
      (partialRealZ u q)) = fun vx ↦ 1 / 2 * (partialRealZ u q ^ 2 - vx ^ 2) -
      sineGordonPotential mu lam (u q) from by ext vx; simp]
    rw [(((((hasDerivAt_sq (partialRealPhi u q)).const_sub _).const_mul
      (1 / 2 : ℝ)).sub_const _)).deriv]; ring
  have hUt : (fun q ↦ jetPartialUt (fun z ↦ sineGordonLagrangian mu lam z.1 z.2.1 z.2.2)
      (u q) (partialRealPhi u q) (partialRealZ u q)) = fun q ↦ partialRealZ u q := by
    ext q; rw [jetPartialUt_def, show (fun vt ↦ sineGordonLagrangian mu lam (u q)
      (partialRealPhi u q) vt) = fun vt ↦ 1 / 2 * (vt ^ 2 - partialRealPhi u q ^ 2) -
      sineGordonPotential mu lam (u q) from by ext vt; simp]
    rw [(((((hasDerivAt_sq (partialRealZ u q)).sub_const _).const_mul
      (1 / 2 : ℝ)).sub_const _)).deriv]; ring
  have hneg :
      partialRealPhi (fun q ↦ -partialRealPhi u q) p = -partialRealPhi (partialRealPhi u) p := by
    rw [partialRealPhi_def, partialRealPhi_def]; exact deriv.neg
  rw [eulerLagrange2D_def, hU, hUx, hUt, hneg]; ring

/-- Vanishing of `eulerLagrange2D` for `sineGordonLagrangian` equals
`u_{tt} - u_{xx} + (μ² / λ) sin(λ u) = 0`. -/
theorem eulerLagrange2D_sineGordon_eq_zero_iff {mu lam : ℝ} (hlam : lam ≠ 0)
    (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerLagrange2D (fun z ↦ sineGordonLagrangian mu lam z.1 z.2.1 z.2.2) u p = 0 ↔
      partialRealZ (partialRealZ u) p - partialRealPhi (partialRealPhi u) p +
        (mu ^ 2 / lam) * Real.sin (lam * u p) = 0 := by
  rw [eulerLagrange2D_sineGordon hlam u p]; constructor <;> intro h <;> linarith

/-- Membership of `u(x, t)` in the sine-Gordon topological sector `E_{n, m}`. -/
def InSineGordonSector (lam : ℝ) (n m : ℤ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ContDiff ℝ 1 (fun x ↦ u (x, t)) ∧
    Tendsto (fun x ↦ u (x, t)) atBot (𝓝 ((2 * Real.pi / lam) * (n : ℝ))) ∧
    Tendsto (fun x ↦ u (x, t)) atTop (𝓝 ((2 * Real.pi / lam) * (m : ℝ)))
theorem inSineGordonSector_def (lam : ℝ) (n m : ℤ) (u : ℝ × ℝ → ℝ) :
    InSineGordonSector lam n m u ↔
      ∀ t : ℝ, ContDiff ℝ 1 (fun x ↦ u (x, t)) ∧
        Tendsto (fun x ↦ u (x, t)) atBot (𝓝 ((2 * Real.pi / lam) * (n : ℝ))) ∧
        Tendsto (fun x ↦ u (x, t)) atTop (𝓝 ((2 * Real.pi / lam) * (m : ℝ))) := by
  unfold InSineGordonSector; rfl
@[simp] theorem inSineGordonSector_iff (lam : ℝ) (n m : ℤ) (u : ℝ × ℝ → ℝ) :
    InSineGordonSector lam n m u ↔
      ∀ t : ℝ, ContDiff ℝ 1 (fun x ↦ u (x, t)) ∧
        Tendsto (fun x ↦ u (x, t)) atBot (𝓝 ((2 * Real.pi / lam) * (n : ℝ))) ∧
        Tendsto (fun x ↦ u (x, t)) atTop (𝓝 ((2 * Real.pi / lam) * (m : ℝ))) :=
  inSineGordonSector_def lam n m u

/-- Time-independence of `Q_topol = lim_{R → ∞} ∫_{-R}^R u_x(x, t) dx` on sector `E_{n, m}`. -/
theorem topCharge1D_time_independent_sector {u : ℝ × ℝ → ℝ} {lam : ℝ} {n m : ℤ}
    (hcd : ∀ t : ℝ, ContDiff ℝ 1 (fun x ↦ u (x, t)))
    (hbot : ∀ t : ℝ, Tendsto (fun x ↦ u (x, t)) atBot (𝓝 ((2 * Real.pi / lam) * (n : ℝ))))
    (htop : ∀ t : ℝ, Tendsto (fun x ↦ u (x, t)) atTop (𝓝 ((2 * Real.pi / lam) * (m : ℝ)))) :
    (∀ t : ℝ, Tendsto (fun R : ℝ ↦ topCharge1D (fun x ↦ u (x, t)) (-R) R) atTop
      (𝓝 ((2 * Real.pi / lam) * ((m : ℝ) - (n : ℝ))))) ∧
    (∀ t₁ t₂ : ℝ, limUnder atTop (fun R : ℝ ↦ topCharge1D (fun x ↦ u (x, t₁)) (-R) R) =
      limUnder atTop (fun R : ℝ ↦ topCharge1D (fun x ↦ u (x, t₂)) (-R) R)) := by
  have ht := fun t ↦ tendsto_topCharge1D_sector (hcd t) (hbot t) (htop t)
  exact ⟨ht, fun t₁ t₂ ↦ by rw [(ht t₁).limUnder_eq, (ht t₂).limUnder_eq]⟩

/-- Corollary of `topCharge1D_time_independent_sector` packaged via `InSineGordonSector`. -/
theorem topCharge1D_time_independent_of_inSineGordonSector {u : ℝ × ℝ → ℝ} {lam : ℝ} {n m : ℤ}
    (hsec : InSineGordonSector lam n m u) :
    (∀ t : ℝ, Tendsto (fun R : ℝ ↦ topCharge1D (fun x ↦ u (x, t)) (-R) R) atTop
      (𝓝 ((2 * Real.pi / lam) * ((m : ℝ) - (n : ℝ))))) ∧
    (∀ t₁ t₂ : ℝ, limUnder atTop (fun R : ℝ ↦ topCharge1D (fun x ↦ u (x, t₁)) (-R) R) =
      limUnder atTop (fun R : ℝ ↦ topCharge1D (fun x ↦ u (x, t₂)) (-R) R)) :=
  topCharge1D_time_independent_sector
    (fun t ↦ (hsec t).1) (fun t ↦ (hsec t).2.1) (fun t ↦ (hsec t).2.2)

end NonInvarianceAndSineGordon

/-! ### 2. $U(1)$ Gauge Transformations and Gauge Invariance -/

section U1GaugeSymmetry

/-- $U(1)$ gauge transform of `ω` with coupling `κ`: `exp(i κ α) ω`. -/
noncomputable def u1GaugeOmega (kappa : ℂ) (alpha : ℝ × ℝ → ℝ) (o : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * kappa * (alpha q : ℂ)) * o q
theorem u1GaugeOmega_def (kappa : ℂ) (alpha : ℝ × ℝ → ℝ) (o : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    u1GaugeOmega kappa alpha o q =
      Complex.exp (Complex.I * kappa * (alpha q : ℂ)) * o q := by unfold u1GaugeOmega; rfl
@[simp] theorem u1GaugeOmega_apply (kappa : ℂ) (alpha : ℝ × ℝ → ℝ) (o : ℝ × ℝ → ℂ)
    (q : ℝ × ℝ) : u1GaugeOmega kappa alpha o q =
      Complex.exp (Complex.I * kappa * (alpha q : ℂ)) * o q := u1GaugeOmega_def kappa alpha o q

/-- $U(1)$ gauge transform of `ω*` with coupling `κ`: `exp(-i κ α) ω*`. -/
noncomputable def u1GaugeOmegaBar (kappa : ℂ) (alpha : ℝ × ℝ → ℝ) (ob : ℝ × ℝ → ℂ)
    (q : ℝ × ℝ) : ℂ := Complex.exp (-Complex.I * kappa * (alpha q : ℂ)) * ob q
theorem u1GaugeOmegaBar_def (kappa : ℂ) (alpha : ℝ × ℝ → ℝ) (ob : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    u1GaugeOmegaBar kappa alpha ob q =
      Complex.exp (-Complex.I * kappa * (alpha q : ℂ)) * ob q := by unfold u1GaugeOmegaBar; rfl
@[simp] theorem u1GaugeOmegaBar_apply (kappa : ℂ) (alpha : ℝ × ℝ → ℝ) (ob : ℝ × ℝ → ℂ)
    (q : ℝ × ℝ) : u1GaugeOmegaBar kappa alpha ob q =
      Complex.exp (-Complex.I * kappa * (alpha q : ℂ)) * ob q :=
  u1GaugeOmegaBar_def kappa alpha ob q

/-- $U(1)$ gauge transform of `A_φ`: `A_φ + ∂_φ α`. -/
noncomputable def u1GaugeAPhi (alpha : ℝ × ℝ → ℝ) (APhi : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  APhi q + ((partialRealPhi alpha q : ℝ) : ℂ)
theorem u1GaugeAPhi_def (alpha : ℝ × ℝ → ℝ) (APhi : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    u1GaugeAPhi alpha APhi q = APhi q + ((partialRealPhi alpha q : ℝ) : ℂ) := by
  unfold u1GaugeAPhi; rfl
@[simp] theorem u1GaugeAPhi_apply (alpha : ℝ × ℝ → ℝ) (APhi : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    u1GaugeAPhi alpha APhi q = APhi q + ((partialRealPhi alpha q : ℝ) : ℂ) :=
  u1GaugeAPhi_def alpha APhi q

/-- $U(1)$ gauge transform of `A_z`: `A_z + ∂_z α`. -/
noncomputable def u1GaugeAZ (alpha : ℝ × ℝ → ℝ) (AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  AZ q + ((partialRealZ alpha q : ℝ) : ℂ)
theorem u1GaugeAZ_def (alpha : ℝ × ℝ → ℝ) (AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    u1GaugeAZ alpha AZ q = AZ q + ((partialRealZ alpha q : ℝ) : ℂ) := by unfold u1GaugeAZ; rfl
@[simp] theorem u1GaugeAZ_apply (alpha : ℝ × ℝ → ℝ) (AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    u1GaugeAZ alpha AZ q = AZ q + ((partialRealZ alpha q : ℝ) : ℂ) := u1GaugeAZ_def alpha AZ q

/-- Combined $U(1)$ gauge transformation of `(ω, ω*, A_φ, A_z)`. -/
noncomputable def u1GaugeTransform (kappa : ℂ) (alpha : ℝ × ℝ → ℝ) (o ob ap az : ℝ × ℝ → ℂ) :
    (ℝ × ℝ → ℂ) × (ℝ × ℝ → ℂ) × (ℝ × ℝ → ℂ) × (ℝ × ℝ → ℂ) :=
  (u1GaugeOmega kappa alpha o, u1GaugeOmegaBar kappa alpha ob,
    u1GaugeAPhi alpha ap, u1GaugeAZ alpha az)
theorem u1GaugeTransform_def (kappa : ℂ) (alpha : ℝ × ℝ → ℝ) (o ob ap az : ℝ × ℝ → ℂ) :
    u1GaugeTransform kappa alpha o ob ap az =
      (u1GaugeOmega kappa alpha o, u1GaugeOmegaBar kappa alpha ob,
        u1GaugeAPhi alpha ap, u1GaugeAZ alpha az) := by unfold u1GaugeTransform; rfl
@[simp] theorem u1GaugeTransform_apply (kappa : ℂ) (alpha : ℝ × ℝ → ℝ) (o ob ap az : ℝ × ℝ → ℂ) :
    u1GaugeTransform kappa alpha o ob ap az =
      (u1GaugeOmega kappa alpha o, u1GaugeOmegaBar kappa alpha ob,
        u1GaugeAPhi alpha ap, u1GaugeAZ alpha az) := u1GaugeTransform_def kappa alpha o ob ap az

private lemma partialPhi_cexp_mul (c : ℂ) (alpha : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (ha : DifferentiableAt ℝ alpha p) (hf : DifferentiableAt ℝ f p) :
    partialPhi (fun q ↦ Complex.exp (c * (alpha q : ℂ)) * f q) p =
      Complex.exp (c * (alpha p : ℂ)) *
        (partialPhi f p + c * ((partialRealPhi alpha p : ℝ) : ℂ) * f p) := by
  have hexp := hasDerivAt_cexp_real ((hasDerivAt_ofReal_comp (diff_fst ha).hasDerivAt).const_mul c)
  rw [partialPhi_def, (hexp.fun_mul (diff_fst hf).hasDerivAt).deriv, ← partialRealPhi_def,
    ← partialPhi_def]; ring

private lemma partialZ_cexp_mul (c : ℂ) (alpha : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (ha : DifferentiableAt ℝ alpha p) (hf : DifferentiableAt ℝ f p) :
    partialZ (fun q ↦ Complex.exp (c * (alpha q : ℂ)) * f q) p =
      Complex.exp (c * (alpha p : ℂ)) *
        (partialZ f p + c * ((partialRealZ alpha p : ℝ) : ℂ) * f p) := by
  have hexp := hasDerivAt_cexp_real ((hasDerivAt_ofReal_comp (diff_snd ha).hasDerivAt).const_mul c)
  rw [partialZ_def, (hexp.fun_mul (diff_snd hf).hasDerivAt).deriv, ← partialRealZ_def,
    ← partialZ_def]; ring

private lemma partialZ_u1GaugeAPhi_sub_partialPhi_u1GaugeAZ (alpha : ℝ × ℝ → ℝ)
    (APhi AZ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (halpha : ContDiffAt ℝ 2 alpha p)
    (hAPhi : DifferentiableAt ℝ APhi p) (hAZ : DifferentiableAt ℝ AZ p) :
    partialZ (u1GaugeAPhi alpha APhi) p - partialPhi (u1GaugeAZ alpha AZ) p =
      partialZ APhi p - partialPhi AZ p := by
  have ha_cd := contDiffAt_partialFst_partialSnd halpha
  rw [show partialFst alpha = partialRealPhi alpha from funext fun q ↦ by
      rw [partialRealPhi_def, partialFst_def],
    show partialSnd alpha = partialRealZ alpha from funext fun q ↦ by
      rw [partialRealZ_def, partialSnd_def]] at ha_cd
  have ha1y := diff_snd (ha_cd.1.differentiableAt one_ne_zero)
  have ha2x := diff_fst (ha_cd.2.differentiableAt one_ne_zero)
  have hd1 := hasDerivAt_ofReal_comp ha1y.hasDerivAt
  have hd2 := hasDerivAt_ofReal_comp ha2x.hasDerivAt
  have h1 : partialZ (u1GaugeAPhi alpha APhi) p =
      partialZ APhi p + ((partialRealZ (partialRealPhi alpha) p : ℝ) : ℂ) := by
    rw [partialZ_def, show (fun y ↦ u1GaugeAPhi alpha APhi (p.1, y)) = fun y ↦
      APhi (p.1, y) + ((partialRealPhi alpha (p.1, y) : ℝ) : ℂ) from by ext y; simp]
    rw [deriv_fun_add (diff_snd hAPhi) hd1.differentiableAt, hd1.deriv,
      ← partialZ_def, ← partialRealZ_def]
  have h2 : partialPhi (u1GaugeAZ alpha AZ) p =
      partialPhi AZ p + ((partialRealPhi (partialRealZ alpha) p : ℝ) : ℂ) := by
    rw [partialPhi_def, show (fun x ↦ u1GaugeAZ alpha AZ (x, p.2)) = fun x ↦
      AZ (x, p.2) + ((partialRealZ alpha (x, p.2) : ℝ) : ℂ) from by ext x; simp]
    rw [deriv_fun_add (diff_fst hAZ) hd2.differentiableAt, hd2.deriv,
      ← partialPhi_def, ← partialRealPhi_def]
  have hcl : partialRealPhi (partialRealZ alpha) p = partialRealZ (partialRealPhi alpha) p := by
    rw [partialRealPhi_def, partialRealZ_def, ← partialFst_def, ← partialSnd_def,
      show partialRealZ alpha = partialSnd alpha from funext fun q ↦ by
        rw [partialRealZ_def, partialSnd_def],
      show partialRealPhi alpha = partialFst alpha from funext fun q ↦ by
        rw [partialRealPhi_def, partialFst_def]]
    exact partialFst_partialSnd_of_contDiffAt halpha
  rw [h1, h2, hcl]; ring

private lemma cov_cancel (h e c a w : ℂ) (hc : c ≠ 0) (hh : h ≠ 0) :
    -Complex.I * h * (Complex.I * (e / (c * h)) * a * w) - e * a * w / c = 0 := by
  have hch : h * (e / (c * h)) = e / c := by field_simp [hc, hh]
  calc -Complex.I * h * (Complex.I * (e / (c * h)) * a * w) - e * a * w / c
      = -(Complex.I * Complex.I) * (h * (e / (c * h))) * a * w - e * a * w / c := by ring
    _ = 0 := by rw [Complex.I_mul_I, hch]; ring

private lemma covBar_cancel (h e c a w : ℂ) (hc : c ≠ 0) (hh : h ≠ 0) :
    Complex.I * h * (-Complex.I * (e / (c * h)) * a * w) - e * a * w / c = 0 := by
  have hch : h * (e / (c * h)) = e / c := by field_simp [hc, hh]
  calc Complex.I * h * (-Complex.I * (e / (c * h)) * a * w) - e * a * w / c
      = -(Complex.I * Complex.I) * (h * (e / (c * h))) * a * w - e * a * w / c := by ring
    _ = 0 := by rw [Complex.I_mul_I, hch]; ring

/-- $U(1)$ gauge covariance of `glCovDerivPhi` at `κ = e / (c h)`. -/
theorem glCovDerivPhi_gauge_covariant {h e c : ℂ} (hc : c ≠ 0) (hh : h ≠ 0)
    (alpha : ℝ × ℝ → ℝ) (omega APhi : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (halpha : DifferentiableAt ℝ alpha p) (homega : DifferentiableAt ℝ omega p) :
    let kappa : ℂ := e / (c * h)
    glCovDerivPhi h e c (u1GaugeOmega kappa alpha omega p)
        (partialPhi (u1GaugeOmega kappa alpha omega) p) (u1GaugeAPhi alpha APhi p) =
      Complex.exp (Complex.I * kappa * (alpha p : ℂ)) *
        glCovDerivPhi h e c (omega p) (partialPhi omega p) (APhi p) := by
  intro kappa
  have huo : u1GaugeOmega kappa alpha omega =
      fun q ↦ Complex.exp (Complex.I * kappa * (alpha q : ℂ)) * omega q :=
    funext (u1GaugeOmega_def kappa alpha omega)
  have hp := huo ▸ partialPhi_cexp_mul (Complex.I * kappa) alpha omega p halpha homega
  simp only [glCovDerivPhi_apply, u1GaugeOmega_apply, u1GaugeAPhi_apply, hp]
  linear_combination Complex.exp (Complex.I * kappa * (alpha p : ℂ)) *
    cov_cancel h e c ((partialRealPhi alpha p : ℝ) : ℂ) (omega p) hc hh

/-- $U(1)$ gauge covariance of `glCovDerivZ` at `κ = e / (c h)`. -/
theorem glCovDerivZ_gauge_covariant {h e c : ℂ} (hc : c ≠ 0) (hh : h ≠ 0)
    (alpha : ℝ × ℝ → ℝ) (omega AZ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (halpha : DifferentiableAt ℝ alpha p) (homega : DifferentiableAt ℝ omega p) :
    let kappa : ℂ := e / (c * h)
    glCovDerivZ h e c (u1GaugeOmega kappa alpha omega p)
        (partialZ (u1GaugeOmega kappa alpha omega) p) (u1GaugeAZ alpha AZ p) =
      Complex.exp (Complex.I * kappa * (alpha p : ℂ)) *
        glCovDerivZ h e c (omega p) (partialZ omega p) (AZ p) := by
  intro kappa
  have huo : u1GaugeOmega kappa alpha omega =
      fun q ↦ Complex.exp (Complex.I * kappa * (alpha q : ℂ)) * omega q :=
    funext (u1GaugeOmega_def kappa alpha omega)
  have hz := huo ▸ partialZ_cexp_mul (Complex.I * kappa) alpha omega p halpha homega
  simp only [glCovDerivZ_apply, u1GaugeOmega_apply, u1GaugeAZ_apply, hz]
  linear_combination Complex.exp (Complex.I * kappa * (alpha p : ℂ)) *
    cov_cancel h e c ((partialRealZ alpha p : ℝ) : ℂ) (omega p) hc hh

/-- $U(1)$ gauge covariance of `glCovDerivBarPhi` at `κ = e / (c h)`. -/
theorem glCovDerivBarPhi_gauge_covariant {h e c : ℂ} (hc : c ≠ 0) (hh : h ≠ 0)
    (alpha : ℝ × ℝ → ℝ) (omegaBar APhi : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (halpha : DifferentiableAt ℝ alpha p) (homegaBar : DifferentiableAt ℝ omegaBar p) :
    let kappa : ℂ := e / (c * h)
    glCovDerivBarPhi h e c (u1GaugeOmegaBar kappa alpha omegaBar p)
        (partialPhi (u1GaugeOmegaBar kappa alpha omegaBar) p) (u1GaugeAPhi alpha APhi p) =
      Complex.exp (-Complex.I * kappa * (alpha p : ℂ)) *
        glCovDerivBarPhi h e c (omegaBar p) (partialPhi omegaBar p) (APhi p) := by
  intro kappa
  have huob : u1GaugeOmegaBar kappa alpha omegaBar =
      fun q ↦ Complex.exp (-Complex.I * kappa * (alpha q : ℂ)) * omegaBar q :=
    funext (u1GaugeOmegaBar_def kappa alpha omegaBar)
  have hp := huob ▸ partialPhi_cexp_mul (-Complex.I * kappa) alpha omegaBar p halpha homegaBar
  simp only [glCovDerivBarPhi_apply, u1GaugeOmegaBar_apply, u1GaugeAPhi_apply, hp]
  linear_combination Complex.exp (-Complex.I * kappa * (alpha p : ℂ)) *
    covBar_cancel h e c ((partialRealPhi alpha p : ℝ) : ℂ) (omegaBar p) hc hh

/-- $U(1)$ gauge covariance of `glCovDerivBarZ` at `κ = e / (c h)`. -/
theorem glCovDerivBarZ_gauge_covariant {h e c : ℂ} (hc : c ≠ 0) (hh : h ≠ 0)
    (alpha : ℝ × ℝ → ℝ) (omegaBar AZ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (halpha : DifferentiableAt ℝ alpha p) (homegaBar : DifferentiableAt ℝ omegaBar p) :
    let kappa : ℂ := e / (c * h)
    glCovDerivBarZ h e c (u1GaugeOmegaBar kappa alpha omegaBar p)
        (partialZ (u1GaugeOmegaBar kappa alpha omegaBar) p) (u1GaugeAZ alpha AZ p) =
      Complex.exp (-Complex.I * kappa * (alpha p : ℂ)) *
        glCovDerivBarZ h e c (omegaBar p) (partialZ omegaBar p) (AZ p) := by
  intro kappa
  have huob : u1GaugeOmegaBar kappa alpha omegaBar =
      fun q ↦ Complex.exp (-Complex.I * kappa * (alpha q : ℂ)) * omegaBar q :=
    funext (u1GaugeOmegaBar_def kappa alpha omegaBar)
  have hz := huob ▸ partialZ_cexp_mul (-Complex.I * kappa) alpha omegaBar p halpha homegaBar
  simp only [glCovDerivBarZ_apply, u1GaugeOmegaBar_apply, u1GaugeAZ_apply, hz]
  linear_combination Complex.exp (-Complex.I * kappa * (alpha p : ℂ)) *
    covBar_cancel h e c ((partialRealZ alpha p : ℝ) : ℂ) (omegaBar p) hc hh

/-- Exact $U(1)$ gauge invariance of `curvedGLLagrangian` (`a₅ = a₆ = a₇ = a₈ = 0`,
`V(ω, ω*) = W(ω ω*)`) at `κ = e / (c h)`. -/
theorem curvedGLLagrangian_gauge_invariant {h e c m c1 : ℂ} (hc : c ≠ 0) (hh : h ≠ 0)
    (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (W : ℂ → ℂ) (alpha : ℝ × ℝ → ℝ)
    (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (halpha : ContDiffAt ℝ 2 alpha p) (homega : DifferentiableAt ℝ omega p)
    (homegaBar : DifferentiableAt ℝ omegaBar p)
    (hAPhi : DifferentiableAt ℝ APhi p) (hAZ : DifferentiableAt ℝ AZ p) :
    let kappa := e / (c * h)
    let t := u1GaugeTransform kappa alpha omega omegaBar APhi AZ
    curvedGLLagrangian h e c m c1 a1 a2 a3 a4 (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ _ ↦ 0) (fun w wBar ↦ W (w * wBar)) p
        (fieldTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p)
        (fieldPhiTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p)
        (fieldZTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p) =
      curvedGLLagrangian h e c m c1 a1 a2 a3 a4 (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ _ ↦ 0) (fun w wBar ↦ W (w * wBar)) p (fieldTuple4 omega omegaBar APhi AZ p)
        (fieldPhiTuple4 omega omegaBar APhi AZ p) (fieldZTuple4 omega omegaBar APhi AZ p) := by
  intro kappa t
  have ha1 := halpha.differentiableAt (by norm_num)
  have h1 := glCovDerivPhi_gauge_covariant (e := e) hc hh alpha omega APhi p ha1 homega
  have h2 := glCovDerivZ_gauge_covariant (e := e) hc hh alpha omega AZ p ha1 homega
  have h3 := glCovDerivBarPhi_gauge_covariant (e := e) hc hh alpha omegaBar APhi p ha1 homegaBar
  have h4 := glCovDerivBarZ_gauge_covariant (e := e) hc hh alpha omegaBar AZ p ha1 homegaBar
  have hF := partialZ_u1GaugeAPhi_sub_partialPhi_u1GaugeAZ alpha APhi AZ p halpha hAPhi hAZ
  have hexp : Complex.exp (Complex.I * kappa * (alpha p : ℂ)) *
      Complex.exp (-Complex.I * kappa * (alpha p : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
  have hprod : u1GaugeOmega kappa alpha omega p * u1GaugeOmegaBar kappa alpha omegaBar p =
      omega p * omegaBar p := by
    simp only [u1GaugeOmega_apply, u1GaugeOmegaBar_apply]
    linear_combination (omega p * omegaBar p) * hexp
  simp only [t, u1GaugeTransform_apply, curvedGLLagrangian_def, fieldTuple4_zero, fieldTuple4_one,
    fieldTuple4_two, fieldTuple4_three, fieldPhiTuple4_zero, fieldPhiTuple4_one,
    fieldPhiTuple4_three, fieldZTuple4_zero, fieldZTuple4_one, fieldZTuple4_two, zero_mul,
    zero_div, add_zero]
  rw [h1, h2, h3, h4, hF, hprod]
  linear_combination (a1 p * glCovDerivPhi h e c (omega p) (partialPhi omega p) (APhi p) *
      glCovDerivBarPhi h e c (omegaBar p) (partialPhi omegaBar p) (APhi p) / (2 * m) +
    a2 p * glCovDerivZ h e c (omega p) (partialZ omega p) (AZ p) *
      glCovDerivBarZ h e c (omegaBar p) (partialZ omegaBar p) (AZ p) / (2 * m) +
    a3 p * glCovDerivPhi h e c (omega p) (partialPhi omega p) (APhi p) *
      glCovDerivBarZ h e c (omegaBar p) (partialZ omegaBar p) (AZ p) / (2 * m) +
    a4 p * glCovDerivZ h e c (omega p) (partialZ omega p) (AZ p) *
      glCovDerivBarPhi h e c (omegaBar p) (partialPhi omegaBar p) (APhi p) / (2 * m)) * hexp

private def topInvParam' (cI cA : ℂ) (R1 R1' : ℂ → ℂ) (u uPhi uZ : Fin 4 → ℂ) : ℂ :=
  cI * R1' (u 0 * u 1) * Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) +
    cA * R1' (u 0 * u 1) * (u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1) -
      u 2 * (uZ 0 * u 1 + u 0 * uZ 1)) + R1 (u 0 * u 1) * (uZ 2 - uPhi 3)

private lemma topInvParam'_gauge_invariant {cI cA kappa : ℂ} (hck : cI * kappa + cA = 0)
    (R1 R1' : ℂ → ℂ) (alpha : ℝ × ℝ → ℝ) (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (halpha : ContDiffAt ℝ 2 alpha p) (homega : DifferentiableAt ℝ omega p)
    (homegaBar : DifferentiableAt ℝ omegaBar p)
    (hAPhi : DifferentiableAt ℝ APhi p) (hAZ : DifferentiableAt ℝ AZ p) :
    let t := u1GaugeTransform kappa alpha omega omegaBar APhi AZ
    topInvParam' cI cA R1 R1' (fieldTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p)
        (fieldPhiTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p)
        (fieldZTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p) =
      topInvParam' cI cA R1 R1' (fieldTuple4 omega omegaBar APhi AZ p)
        (fieldPhiTuple4 omega omegaBar APhi AZ p) (fieldZTuple4 omega omegaBar APhi AZ p) := by
  intro t
  have ha1 := halpha.differentiableAt (by norm_num)
  have huo : u1GaugeOmega kappa alpha omega =
      fun q ↦ Complex.exp (Complex.I * kappa * (alpha q : ℂ)) * omega q :=
    funext (u1GaugeOmega_def kappa alpha omega)
  have huob : u1GaugeOmegaBar kappa alpha omegaBar =
      fun q ↦ Complex.exp (-Complex.I * kappa * (alpha q : ℂ)) * omegaBar q :=
    funext (u1GaugeOmegaBar_def kappa alpha omegaBar)
  have hop := huo ▸ partialPhi_cexp_mul (Complex.I * kappa) alpha omega p ha1 homega
  have hoz := huo ▸ partialZ_cexp_mul (Complex.I * kappa) alpha omega p ha1 homega
  have hobp := huob ▸ partialPhi_cexp_mul (-Complex.I * kappa) alpha omegaBar p ha1 homegaBar
  have hobz := huob ▸ partialZ_cexp_mul (-Complex.I * kappa) alpha omegaBar p ha1 homegaBar
  have hF := partialZ_u1GaugeAPhi_sub_partialPhi_u1GaugeAZ alpha APhi AZ p halpha hAPhi hAZ
  have hexp : Complex.exp (Complex.I * kappa * (alpha p : ℂ)) *
      Complex.exp (-Complex.I * kappa * (alpha p : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hEE : ∀ a b : ℂ,
      (Complex.exp (Complex.I * kappa * (alpha p : ℂ)) * a) *
        (Complex.exp (-Complex.I * kappa * (alpha p : ℂ)) * b) = a * b := fun a b ↦ by
    linear_combination (a * b) * hexp
  simp only [t, u1GaugeTransform_apply, topInvParam', fieldTuple4_zero, fieldTuple4_one,
    fieldTuple4_two, fieldTuple4_three, fieldPhiTuple4_zero, fieldPhiTuple4_one,
    fieldPhiTuple4_three, fieldZTuple4_zero, fieldZTuple4_one, fieldZTuple4_two]
  rw [hF, hop, hoz, hobp, hobz]
  simp only [u1GaugeOmega_apply, u1GaugeOmegaBar_apply, u1GaugeAPhi_apply, u1GaugeAZ_apply]
  simp only [hEE]
  rw [show cA = -(cI * kappa) from by linear_combination hck]
  linear_combination (cI * R1' (omega p * omegaBar p) * kappa *
    ((partialRealPhi alpha p : ℂ) * (omega p * partialZ omegaBar p +
        partialZ omega p * omegaBar p) -
      (partialRealZ alpha p : ℂ) * (omega p * partialPhi omegaBar p +
        partialPhi omega p * omegaBar p))) * Complex.I_sq

/-- Exact $U(1)$ gauge invariance of `gaugeTopInvariant1Swapped` at `κ = 1`. -/
theorem gaugeTopInvariant1Swapped_gauge_invariant (lam : ℂ) (R1 R1' : ℂ → ℂ)
    (alpha : ℝ × ℝ → ℝ) (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (halpha : ContDiffAt ℝ 2 alpha p) (homega : DifferentiableAt ℝ omega p)
    (homegaBar : DifferentiableAt ℝ omegaBar p)
    (hAPhi : DifferentiableAt ℝ APhi p) (hAZ : DifferentiableAt ℝ AZ p) :
    let t := u1GaugeTransform 1 alpha omega omegaBar APhi AZ
    gaugeTopInvariant1Swapped lam R1 R1' (fieldTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p)
        (fieldPhiTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p)
        (fieldZTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p) =
      gaugeTopInvariant1Swapped lam R1 R1' (fieldTuple4 omega omegaBar APhi AZ p)
        (fieldPhiTuple4 omega omegaBar APhi AZ p) (fieldZTuple4 omega omegaBar APhi AZ p) := by
  have h := topInvParam'_gauge_invariant (cI := lam) (cA := -lam) (kappa := 1)
    (by ring) R1 R1' alpha omega omegaBar APhi AZ p halpha homega homegaBar hAPhi hAZ
  have heq : ∀ u uPhi uZ, gaugeTopInvariant1Swapped lam R1 R1' u uPhi uZ =
      topInvParam' lam (-lam) R1 R1' u uPhi uZ := fun u uPhi uZ ↦ by
    simp [gaugeTopInvariant1Swapped_def, topInvParam']; ring
  simpa only [heq] using h

/-- Exact $U(1)$ gauge invariance of `gaugeTopInvariant1` at `κ = -1`. -/
theorem gaugeTopInvariant1_gauge_invariant (lam : ℂ) (R1 R1' : ℂ → ℂ)
    (alpha : ℝ × ℝ → ℝ) (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (halpha : ContDiffAt ℝ 2 alpha p) (homega : DifferentiableAt ℝ omega p)
    (homegaBar : DifferentiableAt ℝ omegaBar p)
    (hAPhi : DifferentiableAt ℝ APhi p) (hAZ : DifferentiableAt ℝ AZ p) :
    let t := u1GaugeTransform (-1) alpha omega omegaBar APhi AZ
    gaugeTopInvariant1 lam R1 R1' (fieldTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p)
        (fieldPhiTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p)
        (fieldZTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p) =
      gaugeTopInvariant1 lam R1 R1' (fieldTuple4 omega omegaBar APhi AZ p)
        (fieldPhiTuple4 omega omegaBar APhi AZ p) (fieldZTuple4 omega omegaBar APhi AZ p) := by
  have h := topInvParam'_gauge_invariant (cI := lam) (cA := lam) (kappa := -1)
    (by ring) R1 R1' alpha omega omegaBar APhi AZ p halpha homega homegaBar hAPhi hAZ
  have heq : ∀ u uPhi uZ, gaugeTopInvariant1 lam R1 R1' u uPhi uZ =
      topInvParam' lam lam R1 R1' u uPhi uZ := fun u uPhi uZ ↦ by
    simp [gaugeTopInvariant1_apply, topInvParam']; ring
  simpa only [heq] using h

/-- Failure of $U(1)$ gauge invariance for `divergentInvariantGL` (`R₂ = w + w*`, `R₃ = 0`)
while all four Euler–Lagrange variations still vanish identically. -/
theorem divergentInvariantGL_not_gauge_invariant {kappa : ℂ} (hkappa : kappa ≠ 0) (p : ℝ × ℝ) :
    let alpha : ℝ × ℝ → ℝ := fun q ↦ q.1 - p.1
    let omega : ℝ × ℝ → ℂ := fun _ ↦ Complex.I
    let omegaBar : ℝ × ℝ → ℂ := fun _ ↦ -Complex.I
    let APhi : ℝ × ℝ → ℂ := fun _ ↦ 0; let AZ : ℝ × ℝ → ℂ := fun _ ↦ 0
    let t := u1GaugeTransform kappa alpha omega omegaBar APhi AZ
    let Inv : (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ :=
      divergentInvariantGL (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    Inv (fieldTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p) (fieldPhiTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p)
        (fieldZTuple4 t.1 t.2.1 t.2.2.1 t.2.2.2 p) ≠
      Inv (fieldTuple4 omega omegaBar APhi AZ p) (fieldPhiTuple4 omega omegaBar APhi AZ p)
        (fieldZTuple4 omega omegaBar APhi AZ p) ∧
    (∀ i : Fin 4, multiEulerLagrange2D (fun _ ↦ Inv) t.1 t.2.1 t.2.2.1 t.2.2.2 i p = 0 ∧
      multiEulerLagrange2D (fun _ ↦ Inv) omega omegaBar APhi AZ i p = 0) := by
  intro alpha omega omegaBar APhi AZ t Inv
  have ha : DifferentiableAt ℝ alpha p := (differentiableAt_id.sub_const p.1).comp p
    differentiableAt_fst
  have hap : partialRealPhi alpha p = 1 := by rw [partialRealPhi_def]; simp [alpha]
  have hp0 : partialPhi omega p = 0 := by rw [partialPhi_def]; simp [omega]
  have hbp0 : partialPhi omegaBar p = 0 := by rw [partialPhi_def]; simp [omegaBar]
  have ha0 : alpha p = 0 := by simp [alpha]
  have hop' : partialPhi t.1 p = -kappa := by
    have huo : t.1 = fun q ↦ Complex.exp (Complex.I * kappa * (alpha q : ℂ)) * omega q :=
      funext (u1GaugeOmega_def kappa alpha omega)
    have h := huo ▸ partialPhi_cexp_mul (Complex.I * kappa) alpha omega p ha
      (differentiableAt_const Complex.I)
    rw [hp0, ha0, hap] at h; simp only [omega, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul, Complex.ofReal_one, zero_add] at h
    calc partialPhi t.1 p = Complex.I * kappa * 1 * Complex.I := h
      _ = Complex.I * Complex.I * kappa := by ring
      _ = -kappa := by rw [Complex.I_mul_I]; ring
  have hobp' : partialPhi t.2.1 p = -kappa := by
    have huob : t.2.1 = fun q ↦ Complex.exp (-Complex.I * kappa * (alpha q : ℂ)) * omegaBar q :=
      funext (u1GaugeOmegaBar_def kappa alpha omegaBar)
    have h := huob ▸ partialPhi_cexp_mul (-Complex.I * kappa) alpha omegaBar p ha
      (differentiableAt_const (-Complex.I))
    rw [hbp0, ha0, hap] at h; simp only [omegaBar, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul, Complex.ofReal_one, zero_add] at h
    calc partialPhi t.2.1 p = (-Complex.I * kappa * 1) * (-Complex.I) := h
      _ = Complex.I * Complex.I * kappa := by ring
      _ = -kappa := by rw [Complex.I_mul_I]; ring
  refine ⟨?_, fun i ↦ ⟨multiEulerLagrange2D_divergentInvariantGL_const_eq_zero _ _ _ _ _ _ _ _ i p,
    multiEulerLagrange2D_divergentInvariantGL_const_eq_zero _ _ _ _ _ _ _ _ i p⟩⟩
  simp only [Inv, divergentInvariantGL_apply, fieldPhiTuple4_zero, fieldPhiTuple4_one, hop', hobp',
    hp0, hbp0, one_mul, zero_mul, add_zero]
  intro h; apply hkappa; linear_combination -(h / 2)

end U1GaugeSymmetry

end Papers.arxiv_2308_09172

end
