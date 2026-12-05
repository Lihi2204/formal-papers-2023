module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingyang Chen, Yuncong Li, Miaowen Wen,
   Duoying Zhang, Bingli Jiao, Zhiguo Ding, Theodoros A. Tsiftsis, H. Vincent Poor,
   "Next-Generation Full Duplex Networking System Empowered by Reconfigurable Intelligent
   Surfaces", arXiv:2305.01341 (v1), https://arxiv.org/abs/2305.01341v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01341.TpcSpectralBisection
public import Papers.arxiv_2305_01341.PhaseCcm
public import Papers.arxiv_2305_01341.DeploymentAnalysis
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# SCA Phase-Shift Optimization and Overall BCD Convergence

Angle-parameterized SCA (`TWC.tex`, Section IV-B, eqs. (47)--(51), Algorithm 2 `\label{SCA}`),
eq. (51) counterexample, box-projected SCA with Armijo existence and stationary
cluster convergence (`[Theorem 1]{Aunifiedconvergenceanalysis}`), overall BCD-CCM and BCD-SCA
convergence (Section IV-C, Algorithm 3 `\label{BCD-CCM}`, both single-step and full-subroutine),
and Section III/IV witness non-vacuity.

## Formalization notes

* `TWC.tex` line 647 (`arXiv:2305.01341v1`, eq. (51)) omits box projection in `scaUpdateUnc`.
  At `M = 1`, `Ξ = 0`, `c = ![Complex.I]`, `θt = 0`, `β = 4`, `scaUpdateUnc_not_mem_box` gives
  `-1/2 < 0`, escaping `[0, 2π)` and `[0, 2π]`.
* `TWC.tex` line 615 (eq. (47b)) states `0 ≤ θ_m ≤ 2π` (`phaseAngleClosedBox`), whereas line 618
  writes the feasible set as `Q = [0, 2π)^M` (`phaseAngleBox`).
* `TWC.tex` line 649 cites `\ref{Eq:Update over the tangent space}` (eq. (44)) instead of eq. (45)
  (`TWC.tex` lines 598--600) when referring to the Armijo criterion.
* See `Papers/arxiv_2305_01341/README.md` (`## Formalization Notes`).
-/

public section
open scoped Matrix ComplexOrder BigOperators
namespace Papers.arxiv_2305_01341

/-! ### 1. Angle-Parameterized Phase Objective and Box Feasibility (eq. 47) -/
section AngleObjectiveAndBox
variable {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)

private lemma continuous_sum' {α X Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] (s : Finset α) {f : α → X → Y}
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  convert Finset.sum_induction (fun a x ↦ f a x) (fun g ↦ Continuous g)
    (fun _ _ ha hb ↦ ha.add hb) continuous_const hf; simp

/-- Angle-parameterized RIS phase objective $f(\bm{\theta}) = f(e^{j\bm{\theta}})$ (eq. 47a). -/
noncomputable def phaseAngleObj (θ : Fin M → ℝ) : ℝ := phaseQuadObj Ξ c (phaseVecOfAngles θ)
theorem phaseAngleObj_def (θ : Fin M → ℝ) :
    phaseAngleObj Ξ c θ = phaseQuadObj Ξ c (phaseVecOfAngles θ) := by rfl
theorem phaseAngleObj_add_two_pi_int (θ : Fin M → ℝ) (k : Fin M → ℤ) :
    phaseAngleObj Ξ c (fun m ↦ θ m + (k m : ℝ) * (2 * Real.pi)) = phaseAngleObj Ξ c θ := by
  rw [phaseAngleObj_def, phaseAngleObj_def]; congr 1; ext m
  rw [phaseVecOfAngles_apply, phaseVecOfAngles_apply, show (((θ m + (k m : ℝ) * (2 * Real.pi) : ℝ) :
    ℂ) * Complex.I) = (θ m : ℂ) * Complex.I + ((k m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma continuous_phaseVecOfAngles (M : ℕ) :
    Continuous (phaseVecOfAngles : (Fin M → ℝ) → Fin M → ℂ) := continuous_pi fun m ↦ by
  simp_rw [phaseVecOfAngles_apply]
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_apply m)).mul continuous_const)

theorem continuous_phaseAngleObj : Continuous (phaseAngleObj Ξ c) := by
  rw [show phaseAngleObj Ξ c = fun θ ↦ phaseQuadObj Ξ c (phaseVecOfAngles θ) from
    funext (phaseAngleObj_def Ξ c)]
  exact (continuous_phaseQuadObj Ξ c).comp (continuous_phaseVecOfAngles M)

/-- Half-open feasible angle box $\mathbb{Q} = [0, 2\pi)^M$ from eq. (47b). -/
def phaseAngleBox (M : ℕ) : Set (Fin M → ℝ) := {θ | ∀ m, 0 ≤ θ m ∧ θ m < 2 * Real.pi}
theorem phaseAngleBox_def (M : ℕ) :
    phaseAngleBox M = {θ | ∀ m, 0 ≤ θ m ∧ θ m < 2 * Real.pi} := by rfl
@[simp, grind =] theorem mem_phaseAngleBox_iff (θ : Fin M → ℝ) :
    θ ∈ phaseAngleBox M ↔ ∀ m, 0 ≤ θ m ∧ θ m < 2 * Real.pi := by rfl

/-- Closed feasible angle box $\overline{\mathbb{Q}} = [0, 2\pi]^M$. -/
def phaseAngleClosedBox (M : ℕ) : Set (Fin M → ℝ) := {θ | ∀ m, 0 ≤ θ m ∧ θ m ≤ 2 * Real.pi}
theorem phaseAngleClosedBox_def (M : ℕ) :
    phaseAngleClosedBox M = {θ | ∀ m, 0 ≤ θ m ∧ θ m ≤ 2 * Real.pi} := by rfl
@[simp, grind =] theorem mem_phaseAngleClosedBox_iff (θ : Fin M → ℝ) :
    θ ∈ phaseAngleClosedBox M ↔ ∀ m, 0 ≤ θ m ∧ θ m ≤ 2 * Real.pi := by rfl
theorem phaseAngleBox_subset_closedBox (M : ℕ) : phaseAngleBox M ⊆ phaseAngleClosedBox M :=
  fun _ hθ m ↦ ⟨(hθ m).1, (hθ m).2.le⟩
theorem convex_phaseAngleBox (M : ℕ) : Convex ℝ (phaseAngleBox M) :=
  (show phaseAngleBox M = Set.univ.pi fun _ : Fin M ↦ Set.Ico 0 (2 * Real.pi) from Set.ext fun _ ↦
    by simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, mem_phaseAngleBox_iff]) ▸
    convex_pi fun _ _ ↦ convex_Ico _ _
private lemma phaseAngleClosedBox_eq_pi (M : ℕ) :
    phaseAngleClosedBox M = Set.univ.pi fun _ : Fin M ↦ Set.Icc 0 (2 * Real.pi) := Set.ext fun _ ↦
  by simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, mem_phaseAngleClosedBox_iff]
theorem convex_phaseAngleClosedBox (M : ℕ) : Convex ℝ (phaseAngleClosedBox M) :=
  phaseAngleClosedBox_eq_pi M ▸ convex_pi fun _ _ ↦ convex_Icc _ _
theorem isCompact_phaseAngleClosedBox (M : ℕ) : IsCompact (phaseAngleClosedBox M) :=
  phaseAngleClosedBox_eq_pi M ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
theorem phaseAngleClosedBox_nonempty (M : ℕ) : (phaseAngleClosedBox M).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, by positivity⟩⟩

/-- Global optimality predicate for the angle-parameterized RIS phase problem (47). -/
def IsOptimalPhaseAngle (θ : Fin M → ℝ) : Prop :=
  θ ∈ phaseAngleBox M ∧ ∀ θ' ∈ phaseAngleBox M, phaseAngleObj Ξ c θ ≤ phaseAngleObj Ξ c θ'
theorem isOptimalPhaseAngle_def (θ : Fin M → ℝ) : IsOptimalPhaseAngle Ξ c θ =
    (θ ∈ phaseAngleBox M ∧ ∀ θ' ∈ phaseAngleBox M, phaseAngleObj Ξ c θ ≤ phaseAngleObj Ξ c θ') := by
  rfl
@[simp, grind =] theorem isOptimalPhaseAngle_iff (θ : Fin M → ℝ) : IsOptimalPhaseAngle Ξ c θ ↔
    θ ∈ phaseAngleBox M ∧ ∀ θ' ∈ phaseAngleBox M, phaseAngleObj Ξ c θ ≤ phaseAngleObj Ξ c θ' := by
  rfl
theorem isOptimalPhaseAngle_iff_isOptimalPhaseQuad (θ : Fin M → ℝ) : IsOptimalPhaseAngle Ξ c θ ↔
    θ ∈ phaseAngleBox M ∧ IsOptimalPhaseQuad Ξ c (phaseVecOfAngles θ) := by
  rw [isOptimalPhaseAngle_iff, isOptimalPhaseQuad_iff]
  refine ⟨fun ⟨hθ, hmin⟩ ↦ ⟨hθ, isUnitModulusPhase_phaseVecOfAngles θ, fun φ' hφ' ↦ ?_⟩,
    fun ⟨hθ, _, hmin⟩ ↦ ⟨hθ, fun θ' _ ↦ hmin _ (isUnitModulusPhase_phaseVecOfAngles θ')⟩⟩
  obtain ⟨θ', hθ', rfl⟩ := (isUnitModulusPhase_iff_exists_angles φ').mp hφ'
  exact hmin θ' ((mem_phaseAngleBox_iff θ').mpr hθ')
theorem exists_isOptimalPhaseAngle : ∃ θ, IsOptimalPhaseAngle Ξ c θ := by
  obtain ⟨φ, hopt⟩ := exists_isOptimalPhaseQuad Ξ c
  obtain ⟨θ, hθ_box, rfl⟩ := (isUnitModulusPhase_iff_exists_angles φ).mp
    ((isOptimalPhaseQuad_iff Ξ c φ).mp hopt).1
  exact ⟨θ, (isOptimalPhaseAngle_iff_isOptimalPhaseQuad Ξ c θ).mpr ⟨hθ_box, hopt⟩⟩

end AngleObjectiveAndBox

/-! ### 2. Angle Gradient, Smoothness Bound, and SCA Conditions (49a)--(49d) -/
section SurrogateAndConditions
variable {M : ℕ}

private lemma hasDerivAt_phaseQuadObj_comp' {Ξ : Matrix (Fin M) (Fin M) ℂ} (hΞ : Ξ.IsHermitian)
    (c : Fin M → ℂ) {γ : ℝ → Fin M → ℂ} {γ' : Fin M → ℂ} {t₀ : ℝ}
    (hγ : ∀ m, HasDerivAt (fun t ↦ γ t m) (γ' m) t₀) : HasDerivAt
      (fun t ↦ phaseQuadObj Ξ c (γ t)) (Complex.re (star γ' ⬝ᵥ phaseEucGrad Ξ c (γ t₀))) t₀ := by
  have hm : ∀ i, HasDerivAt (fun t ↦ (Ξ *ᵥ γ t) i) ((Ξ *ᵥ γ') i) t₀ := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum fun j _ ↦ (hγ j).const_mul (Ξ i j)
  have h123 : HasDerivAt (fun t ↦ star c ⬝ᵥ γ t + star (γ t) ⬝ᵥ c + star (γ t) ⬝ᵥ (Ξ *ᵥ γ t))
      (star c ⬝ᵥ γ' + star γ' ⬝ᵥ c + (star γ' ⬝ᵥ (Ξ *ᵥ γ t₀) + star (γ t₀) ⬝ᵥ (Ξ *ᵥ γ')))
      t₀ := ((HasDerivAt.fun_sum fun m _ ↦ (hγ m).const_mul (star (c m))).fun_add
    (HasDerivAt.fun_sum fun m _ ↦ (hγ m).star.mul_const (c m))).fun_add (by
      simpa only [dotProduct, Pi.star_apply, Finset.sum_add_distrib] using
        HasDerivAt.fun_sum fun i _ ↦ (hγ i).star.fun_mul (hm i))
  have hre : Complex.re (star c ⬝ᵥ γ' + star γ' ⬝ᵥ c + (star γ' ⬝ᵥ (Ξ *ᵥ γ t₀) +
      star (γ t₀) ⬝ᵥ (Ξ *ᵥ γ'))) = Complex.re (star γ' ⬝ᵥ phaseEucGrad Ξ c (γ t₀)) := by
    have hs : star γ' ⬝ᵥ phaseEucGrad Ξ c (γ t₀) = ((2 : ℝ) : ℂ) *
        (star γ' ⬝ᵥ (Ξ *ᵥ γ t₀) + star γ' ⬝ᵥ c) := by
      simp only [dotProduct, phaseEucGrad_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by norm_num; ring
    have hc : star (star c ⬝ᵥ γ') = star γ' ⬝ᵥ c := by simp [dotProduct, star_sum, mul_comm]
    have hq : star (star (γ t₀) ⬝ᵥ (Ξ *ᵥ γ')) = star γ' ⬝ᵥ (Ξ *ᵥ γ t₀) := by
      rw [show star (star (γ t₀) ⬝ᵥ (Ξ *ᵥ γ')) = star (Ξ *ᵥ γ') ⬝ᵥ γ t₀ by
          simp [dotProduct, star_sum, mul_comm],
        Matrix.star_mulVec, hΞ.eq, ← Matrix.dotProduct_mulVec]
    rw [hs, Complex.re_ofReal_mul]; simp only [Complex.add_re]; rw [← hc, ← hq]
    simp only [RCLike.star_def, Complex.conj_re]; ring
  rw [show (fun t ↦ phaseQuadObj Ξ c (γ t)) = fun t ↦ Complex.reCLM (star c ⬝ᵥ γ t +
      star (γ t) ⬝ᵥ c + star (γ t) ⬝ᵥ (Ξ *ᵥ γ t)) from funext fun t ↦ phaseQuadObj_def Ξ c (γ t),
    ← hre]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ h123

/-- Euclidean gradient $\nabla f(\bm{\theta}) = 2\,\mathrm{Re}\{-j\bm{\phi}^* \odot
(\mathbf{\Xi}\bm{\phi} + \mathbf{c})\}$ of `phaseAngleObj Ξ c`. -/
noncomputable def phaseAngleGrad (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (θ : Fin M → ℝ) :
    Fin M → ℝ := fun m ↦ 2 * Complex.re
  (-Complex.I * star (phaseVecOfAngles θ m) * ((Ξ *ᵥ phaseVecOfAngles θ) m + c m))
theorem phaseAngleGrad_def (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (θ : Fin M → ℝ) :
    phaseAngleGrad Ξ c θ = fun m ↦ 2 * Complex.re (-Complex.I * star (phaseVecOfAngles θ m) *
      ((Ξ *ᵥ phaseVecOfAngles θ) m + c m)) := by rfl
@[simp, grind =] theorem phaseAngleGrad_apply (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (θ : Fin M → ℝ) (m : Fin M) : phaseAngleGrad Ξ c θ m = 2 * Complex.re
      (-Complex.I * star (phaseVecOfAngles θ m) * ((Ξ *ᵥ phaseVecOfAngles θ) m + c m)) := by rfl

theorem continuous_phaseAngleGrad (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) :
    Continuous (phaseAngleGrad Ξ c) := continuous_pi fun m ↦ by
  simp_rw [phaseAngleGrad_apply, Matrix.mulVec, dotProduct]
  exact continuous_const.mul (Complex.continuous_re.comp ((continuous_const.mul
    (continuous_star.comp ((continuous_apply m).comp (continuous_phaseVecOfAngles M)))).mul
    ((continuous_sum' _ fun j _ ↦ continuous_const.mul
      ((continuous_apply j).comp (continuous_phaseVecOfAngles M))).add continuous_const)))

/-- Directional derivative of `phaseAngleObj Ξ c` along $\bm{\theta} + s\mathbf{d}$. -/
theorem hasDerivAt_phaseAngleObj_line {Ξ : Matrix (Fin M) (Fin M) ℂ} (hΞ : Ξ.IsHermitian)
    (c : Fin M → ℂ) (θ d : Fin M → ℝ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ phaseAngleObj Ξ c (θ + s • d))
      (phaseAngleGrad Ξ c (θ + s₀ • d) ⬝ᵥ d) s₀ := by
  let γ : ℝ → Fin M → ℂ := fun s ↦ phaseVecOfAngles (θ + s • d)
  let γ' : Fin M → ℂ := fun m ↦ γ s₀ m * ((d m : ℂ) * Complex.I)
  have hd := hasDerivAt_phaseQuadObj_comp' hΞ c (γ := γ) (γ' := γ') fun m ↦ by
    have hr : HasDerivAt (fun s : ℝ ↦ θ m + s * d m) (d m) s₀ := by
      simpa using ((hasDerivAt_id s₀).mul_const (d m)).const_add (θ m)
    simpa [γ, γ', phaseVecOfAngles_apply] using
      ((HasDerivAt.ofReal_comp hr).mul_const Complex.I).cexp
  rwa [show Complex.re (star γ' ⬝ᵥ phaseEucGrad Ξ c (γ s₀)) =
      phaseAngleGrad Ξ c (θ + s₀ • d) ⬝ᵥ d by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, phaseAngleGrad_apply, phaseEucGrad_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show star (γ' m) * (2 * ((Ξ *ᵥ γ s₀) m + c m)) = (d m : ℂ) * ((2 : ℝ) *
        (-Complex.I * star (γ s₀ m) * ((Ξ *ᵥ γ s₀) m + c m))) by
      simp only [γ', star_mul, RCLike.star_def, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; ring] at hd

/-- Explicit global smoothness bound on $\nabla f(\bm{\theta})$ for `phaseAngleObj Ξ c`. -/
noncomputable def phaseAngleSmoothBound (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) : ℝ :=
  4 * (∑ i : Fin M, ∑ j : Fin M, ‖Ξ i j‖) + 2 * (∑ i : Fin M, ‖c i‖)
theorem phaseAngleSmoothBound_def (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) :
    phaseAngleSmoothBound Ξ c =
      4 * (∑ i : Fin M, ∑ j : Fin M, ‖Ξ i j‖) + 2 * (∑ i : Fin M, ‖c i‖) := by rfl
theorem phaseAngleSmoothBound_nonneg (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) :
    0 ≤ phaseAngleSmoothBound Ξ c := by rw [phaseAngleSmoothBound_def]; positivity

/-- Quadratic SCA surrogate $\bar f(\bm{\theta}, \bm{\theta}^t)$ from eq. (50). -/
noncomputable def scaSurrogate (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (β : ℝ)
    (θ θt : Fin M → ℝ) : ℝ := phaseAngleObj Ξ c θt + phaseAngleGrad Ξ c θt ⬝ᵥ (θ - θt) +
  (β / 2) * ∑ m : Fin M, (θ m - θt m) ^ 2
theorem scaSurrogate_def (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (β : ℝ)
    (θ θt : Fin M → ℝ) : scaSurrogate Ξ c β θ θt = phaseAngleObj Ξ c θt +
      phaseAngleGrad Ξ c θt ⬝ᵥ (θ - θt) + (β / 2) * ∑ m : Fin M, (θ m - θt m) ^ 2 := by rfl

/-- SCA condition (49a): joint continuity of $\bar f(\bm{\theta}, \bm{\theta}^t)$. -/
theorem continuous_scaSurrogate (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (β : ℝ) :
    Continuous fun q : (Fin M → ℝ) × (Fin M → ℝ) ↦ scaSurrogate Ξ c β q.1 q.2 := by
  simp_rw [scaSurrogate_def, dotProduct, Pi.sub_apply]
  exact (((continuous_phaseAngleObj Ξ c).comp continuous_snd).add (continuous_sum' _ fun m _ ↦
    ((continuous_apply m).comp ((continuous_phaseAngleGrad Ξ c).comp continuous_snd)).mul
    (((continuous_apply m).comp continuous_fst).sub
      ((continuous_apply m).comp continuous_snd)))).add (continuous_const.mul (continuous_sum' _
    fun m _ ↦ (((continuous_apply m).comp continuous_fst).sub
      ((continuous_apply m).comp continuous_snd)).pow 2))

/-- SCA condition (49b): exact directional-derivative matching at $\bm{\theta} = \bm{\theta}^t$. -/
theorem hasDerivAt_scaSurrogate_eq {Ξ : Matrix (Fin M) (Fin M) ℂ} (hΞ : Ξ.IsHermitian)
    (c : Fin M → ℂ) (β : ℝ) (θt d : Fin M → ℝ) :
    HasDerivAt (fun s : ℝ ↦ scaSurrogate Ξ c β (θt + s • d) θt) (phaseAngleGrad Ξ c θt ⬝ᵥ d) 0 ∧
    HasDerivAt (fun s : ℝ ↦ phaseAngleObj Ξ c (θt + s • d)) (phaseAngleGrad Ξ c θt ⬝ᵥ d) 0 := by
  refine ⟨?_, by simpa using hasDerivAt_phaseAngleObj_line hΞ c θt d 0⟩
  rw [show (fun s : ℝ ↦ scaSurrogate Ξ c β (θt + s • d) θt) = fun s ↦ phaseAngleObj Ξ c θt +
      s * (phaseAngleGrad Ξ c θt ⬝ᵥ d) + s ^ 2 * ((β / 2) * ∑ m : Fin M, d m ^ 2) from
    funext fun s ↦ by
      rw [scaSurrogate_def, show phaseAngleGrad Ξ c θt ⬝ᵥ (θt + s • d - θt) =
          s * (phaseAngleGrad Ξ c θt ⬝ᵥ d) by
        simp only [dotProduct, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          add_sub_cancel_left, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        show (∑ m : Fin M, ((θt + s • d) m - θt m) ^ 2) = s ^ 2 * ∑ m : Fin M, d m ^ 2 by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, mul_pow,
            ← Finset.mul_sum]]; ring]
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (phaseAngleGrad Ξ c θt ⬝ᵥ d)).const_add _).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ((β / 2) * ∑ m : Fin M, d m ^ 2))

/-- SCA condition (49c): exact tangency $\bar f(\bm{\theta}^t, \bm{\theta}^t) = f(\bm{\theta}^t)$.
-/
theorem scaSurrogate_self (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (β : ℝ) (θt : Fin M → ℝ) :
    scaSurrogate Ξ c β θt θt = phaseAngleObj Ξ c θt := by simp [scaSurrogate_def]

private lemma abs_phaseAngleGrad_dotProduct_sub_le (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (θt d : Fin M → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |phaseAngleGrad Ξ c (θt + s • d) ⬝ᵥ d - phaseAngleGrad Ξ c θt ⬝ᵥ d| ≤
      phaseAngleSmoothBound Ξ c * s * ∑ m : Fin M, d m ^ 2 := by
  let φ₁ := phaseVecOfAngles (θt + s • d); let φ₂ := phaseVecOfAngles θt
  have hφ_diff : ∀ m : Fin M, ‖φ₁ m - φ₂ m‖ ≤ s * |d m| := fun m ↦ by
    have hf : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := fun t ↦ by
      simpa using ((HasDerivAt.ofReal_comp (hasDerivAt_id' t)).mul_const Complex.I).cexp
    have hbound := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hf t).differentiableAt) (fun t _ ↦ by
        rw [(hf t).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
      (Set.mem_univ (θt m)) (Set.mem_univ ((θt + s • d) m))
    simpa [φ₁, φ₂, phaseVecOfAngles_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hs] using hbound
  have hφ_pt : ∀ m : Fin M, |phaseAngleGrad Ξ c (θt + s • d) m - phaseAngleGrad Ξ c θt m| ≤
      2 * (∑ j : Fin M, ‖Ξ m j‖ * (s * |d m| + s * |d j|) + ‖c m‖ * (s * |d m|)) := fun m ↦ by
    rw [phaseAngleGrad_apply, phaseAngleGrad_apply, ← mul_sub, ← Complex.sub_re, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) zero_le_two
    rw [show (-Complex.I * star (φ₁ m) * ((Ξ *ᵥ φ₁) m + c m)) -
        (-Complex.I * star (φ₂ m) * ((Ξ *ᵥ φ₂) m + c m)) = (-Complex.I) * ((∑ j, Ξ m j *
          (star (φ₁ m) * φ₁ j - star (φ₂ m) * φ₂ j)) + c m * (star (φ₁ m) - star (φ₂ m))) by
      simp only [Matrix.mulVec, dotProduct, mul_add]; rw [add_sub_add_comm, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib, show (∑ j, (-Complex.I * star (φ₁ m) *
          (Ξ m j * φ₁ j) - -Complex.I * star (φ₂ m) * (Ξ m j * φ₂ j))) = (-Complex.I) *
          ∑ j, Ξ m j * (star (φ₁ m) * φ₁ j - star (φ₂ m) * φ₂ j) from by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring,
      norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum
      fun j _ ↦ ?_)) (by rw [norm_mul, ← star_sub, norm_star]
                         exact mul_le_mul_of_nonneg_left (hφ_diff m) (norm_nonneg _)))
    rw [norm_mul, show star (φ₁ m) * φ₁ j - star (φ₂ m) * φ₂ j =
      (star (φ₁ m) - star (φ₂ m)) * φ₁ j + star (φ₂ m) * (φ₁ j - φ₂ j) by ring]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_mul, norm_mul, ← star_sub, norm_star, norm_star,
      (isUnitModulusPhase_iff _).mp (isUnitModulusPhase_phaseVecOfAngles _) j,
      (isUnitModulusPhase_iff _).mp (isUnitModulusPhase_phaseVecOfAngles _) m, mul_one, one_mul]
    exact add_le_add (hφ_diff m) (hφ_diff j)
  let S : ℝ := ∑ m : Fin M, d m ^ 2
  have hS : ∀ m : Fin M, |d m| ^ 2 ≤ S := fun m ↦
    sq_abs (d m) ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
  calc |phaseAngleGrad Ξ c (θt + s • d) ⬝ᵥ d - phaseAngleGrad Ξ c θt ⬝ᵥ d|
      ≤ ∑ m, |phaseAngleGrad Ξ c (θt + s • d) m - phaseAngleGrad Ξ c θt m| * |d m| := by
        rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun m _ ↦ by rw [← sub_mul, abs_mul])
    _ ≤ ∑ m, 2 * (∑ j, ‖Ξ m j‖ * (s * |d m| + s * |d j|) + ‖c m‖ * (s * |d m|)) * |d m| :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hφ_pt m) (abs_nonneg _)
    _ ≤ ∑ m, ((∑ j, 4 * ‖Ξ m j‖ * s * S) + 2 * ‖c m‖ * s * S) := Finset.sum_le_sum fun m _ ↦ by
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) ?_
        · have hle : |d m| ^ 2 + |d j| * |d m| ≤ 2 * S := by
            linarith [two_mul_le_add_sq |d j| |d m|, hS m, hS j]
          linarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * s * ‖Ξ m j‖), show
            2 * (‖Ξ m j‖ * (s * |d m| + s * |d j|)) * |d m| = 2 * s * ‖Ξ m j‖ * (|d m| ^ 2 +
              |d j| * |d m|) by ring, show 4 * ‖Ξ m j‖ * s * S = 2 * s * ‖Ξ m j‖ * (2 * S) by ring]
        · linarith [mul_le_mul_of_nonneg_left (hS m) (by positivity : 0 ≤ 2 * s * ‖c m‖), show
            2 * (‖c m‖ * (s * |d m|)) * |d m| = 2 * s * ‖c m‖ * |d m| ^ 2 by ring,
            show 2 * ‖c m‖ * s * S = 2 * s * ‖c m‖ * S by ring]
    _ = phaseAngleSmoothBound Ξ c * s * ∑ m, d m ^ 2 := by
        rw [Finset.sum_add_distrib]; simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [phaseAngleSmoothBound_def]; ring

/-- SCA condition (49d): $\bar f(\bm{\theta}, \bm{\theta}^t) \ge f(\bm{\theta})$ when
$\mathbf{\Xi}$ is Hermitian and $\beta \ge L$. -/
theorem phaseAngleObj_le_scaSurrogate {Ξ : Matrix (Fin M) (Fin M) ℂ} (hΞ : Ξ.IsHermitian)
    (c : Fin M → ℂ) {β : ℝ} (hβ : phaseAngleSmoothBound Ξ c ≤ β) (θ θt : Fin M → ℝ) :
    phaseAngleObj Ξ c θ ≤ scaSurrogate Ξ c β θ θt := by
  let d : Fin M → ℝ := θ - θt; let S : ℝ := ∑ m : Fin M, d m ^ 2
  let u : ℝ → ℝ := fun s ↦ phaseAngleObj Ξ c (θt + s • d) - phaseAngleObj Ξ c θt -
    s * (phaseAngleGrad Ξ c θt ⬝ᵥ d) - (β / 2) * s ^ 2 * S
  have hu : ∀ s : ℝ, HasDerivAt u (phaseAngleGrad Ξ c (θt + s • d) ⬝ᵥ d -
      phaseAngleGrad Ξ c θt ⬝ᵥ d - β * s * S) s := fun s ↦ by
    simpa [u] using (((hasDerivAt_phaseAngleObj_line hΞ c θt d s).sub_const _).fun_sub
      ((hasDerivAt_id s).mul_const _)).fun_sub (show HasDerivAt (fun t : ℝ ↦ (β / 2) * t ^ 2 * S)
        (β * s * S) s by convert ((hasDerivAt_pow 2 s).const_mul (β / 2)).mul_const S using 1; ring)
  have h10 := antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun s _ ↦ (hu s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hu s).differentiableAt.differentiableWithinAt) (fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hu s).deriv]
      have hb := (le_abs_self _).trans (abs_phaseAngleGrad_dotProduct_sub_le Ξ c θt d hs.1.le)
      linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ hs.1.le)
        (Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦ sq_nonneg (d m))])
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u 1 = phaseAngleObj Ξ c θ - scaSurrogate Ξ c β θ θt := by
    simp [u, d, S, scaSurrogate_def]; ring
  linarith

end SurrogateAndConditions

/-! ### 3. Unconstrained Update (Eq. 51), Box Update, Armijo, and Theorem 1 Convergence -/
section ScaUpdatesAndConvergence
variable {M : ℕ}

/-- Unconstrained SCA update $\bm{\theta}^{t+1} = \bm{\theta}^t - \nabla f(\bm{\theta}^t)/\beta$
from eq. (51). -/
noncomputable def scaUpdateUnc (θt g : Fin M → ℝ) (β : ℝ) : Fin M → ℝ := fun m ↦ θt m - g m / β
theorem scaUpdateUnc_def (θt g : Fin M → ℝ) (β : ℝ) :
    scaUpdateUnc θt g β = fun m ↦ θt m - g m / β := by rfl
@[simp, grind =] theorem scaUpdateUnc_apply (θt g : Fin M → ℝ) (β : ℝ) (m : Fin M) :
    scaUpdateUnc θt g β m = θt m - g m / β := by rfl
theorem scaSurrogate_eq_add_sq_diff (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) {β : ℝ}
    (hβ : β ≠ 0) (θ θt : Fin M → ℝ) : let u := scaUpdateUnc θt (phaseAngleGrad Ξ c θt) β
    scaSurrogate Ξ c β θ θt = scaSurrogate Ξ c β u θt + (β / 2) * ∑ m, (θ m - u m) ^ 2 := by
  intro u; rw [scaSurrogate_def, scaSurrogate_def]
  simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]; rw [add_assoc, ← Finset.sum_add_distrib]
  simp_rw [show ∀ m : Fin M, phaseAngleGrad Ξ c θt m * (θ m - θt m) + (β / 2) * (θ m - θt m) ^ 2 =
      (phaseAngleGrad Ξ c θt m * (u m - θt m) + (β / 2) * (u m - θt m) ^ 2) +
        (β / 2) * (θ m - u m) ^ 2 from fun m ↦ by
    dsimp [u]; rw [scaUpdateUnc_apply]; field_simp [hβ]; ring, Finset.sum_add_distrib]; ring
theorem scaUpdateUnc_isGlobalMin (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) {β : ℝ}
    (hβ : 0 < β) (θt θ : Fin M → ℝ) :
    scaSurrogate Ξ c β (scaUpdateUnc θt (phaseAngleGrad Ξ c θt) β) θt ≤
      scaSurrogate Ξ c β θ θt := by
  rw [scaSurrogate_eq_add_sq_diff Ξ c hβ.ne' θ θt]
  exact le_add_of_nonneg_right
    (mul_nonneg (half_pos hβ).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Eq. (51) counterexample**: for $M = 1$, $\mathbf{\Xi} = 0$, $\mathbf{c} = [j]$,
$\bm{\theta}^t = 0$, $\beta = 4$, `scaUpdateUnc` produces $-1/2 < 0$, escaping both boxes. -/
theorem scaUpdateUnc_not_mem_box :
    let Ξ : Matrix (Fin 1) (Fin 1) ℂ := 0; let c : Fin 1 → ℂ := ![Complex.I]
    let θt : Fin 1 → ℝ := 0
    phaseAngleSmoothBound Ξ c ≤ 4 ∧ scaUpdateUnc θt (phaseAngleGrad Ξ c θt) 4 0 = -1 / 2 ∧
      scaUpdateUnc θt (phaseAngleGrad Ξ c θt) 4 ∉ phaseAngleBox 1 ∧
      scaUpdateUnc θt (phaseAngleGrad Ξ c θt) 4 ∉ phaseAngleClosedBox 1 := by
  intro Ξ c θt
  have hval : scaUpdateUnc θt (phaseAngleGrad Ξ c θt) 4 0 = -1 / 2 := by
    rw [scaUpdateUnc_apply, phaseAngleGrad_apply]; simp [Ξ, c, θt, phaseVecOfAngles_apply]; norm_num
  refine ⟨by rw [phaseAngleSmoothBound_def]; simp [Ξ, c]; norm_num, hval,
    fun h ↦ by linarith [hval, ((mem_phaseAngleBox_iff _).mp h 0).1],
    fun h ↦ by linarith [hval, ((mem_phaseAngleClosedBox_iff _).mp h 0).1]⟩

/-- Box-projected SCA update $\mathrm{clip}_{[0, 2\pi]}(\bm{\theta}^t - \mathbf{g}/\beta)$
solving (48) over $\overline{\mathbb{Q}} = [0, 2\pi]^M$. -/
noncomputable def scaUpdateBox (θt g : Fin M → ℝ) (β : ℝ) : Fin M → ℝ :=
  fun m ↦ max 0 (min (2 * Real.pi) (θt m - g m / β))
theorem scaUpdateBox_def (θt g : Fin M → ℝ) (β : ℝ) :
    scaUpdateBox θt g β = fun m ↦ max 0 (min (2 * Real.pi) (θt m - g m / β)) := by rfl
@[simp, grind =] theorem scaUpdateBox_apply (θt g : Fin M → ℝ) (β : ℝ) (m : Fin M) :
    scaUpdateBox θt g β m = max 0 (min (2 * Real.pi) (θt m - g m / β)) := by rfl
theorem scaUpdateBox_mem_closedBox (θt g : Fin M → ℝ) (β : ℝ) :
    scaUpdateBox θt g β ∈ phaseAngleClosedBox M := fun m ↦ by
  rw [scaUpdateBox_apply]; exact ⟨le_max_left _ _, max_le (by positivity) (min_le_left _ _)⟩
private lemma continuous_scaUpdateBox (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (β : ℝ) :
    Continuous (fun θt : Fin M → ℝ ↦ scaUpdateBox θt (phaseAngleGrad Ξ c θt) β) :=
  continuous_pi fun m ↦ by
    simp_rw [scaUpdateBox_apply]
    exact continuous_const.max (continuous_const.min ((continuous_apply m).sub
      (((continuous_apply m).comp (continuous_phaseAngleGrad Ξ c)).div_const β)))
private lemma box_proj_variational_sq (u y : ℝ) (hy0 : 0 ≤ y) (hy2 : y ≤ 2 * Real.pi) :
    let v := max 0 (min (2 * Real.pi) u)
    0 ≤ (v - u) * (y - v) ∧ (v - u) ^ 2 + (y - v) ^ 2 ≤ (y - u) ^ 2 := by
  intro v; have h1 : 0 ≤ (v - u) * (y - v) := by
    by_cases hu0 : u < 0
    · rw [show v = 0 by dsimp [v]; rw [min_eq_right (by linarith [Real.pi_pos]),
        max_eq_left hu0.le]]; exact mul_nonneg (by linarith) (sub_nonneg.mpr hy0)
    · push Not at hu0; by_cases hu2 : u ≤ 2 * Real.pi
      · rw [show v = u by dsimp [v]; rw [min_eq_right hu2, max_eq_right hu0], sub_self, zero_mul]
      · push Not at hu2; rw [show v = 2 * Real.pi by dsimp [v]; rw [min_eq_left hu2.le,
          max_eq_right (by positivity)]]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (by linarith)
  exact ⟨h1, by nlinarith⟩

/-- Strong-convexity surrogate optimality of `scaUpdateBox` on `phaseAngleClosedBox M`. -/
theorem scaUpdateBox_isMinOn_closedBox (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) {β : ℝ}
    (hβ : 0 < β) (θt : Fin M → ℝ) : let v := scaUpdateBox θt (phaseAngleGrad Ξ c θt) β
    IsMinOn (fun θ ↦ scaSurrogate Ξ c β θ θt) (phaseAngleClosedBox M) v ∧
      (∀ θ ∈ phaseAngleClosedBox M, scaSurrogate Ξ c β θ θt ≤ scaSurrogate Ξ c β v θt → θ = v) ∧
      (θt ∈ phaseAngleClosedBox M → scaSurrogate Ξ c β v θt +
        (β / 2) * ∑ m, (v m - θt m) ^ 2 ≤ phaseAngleObj Ξ c θt) := by
  intro v
  have hstrong : ∀ θ ∈ phaseAngleClosedBox M, scaSurrogate Ξ c β v θt +
      (β / 2) * ∑ m, (θ m - v m) ^ 2 ≤ scaSurrogate Ξ c β θ θt := fun θ hθ ↦ by
    rw [scaSurrogate_eq_add_sq_diff Ξ c hβ.ne' v θt, scaSurrogate_eq_add_sq_diff Ξ c hβ.ne' θ θt]
    have hs : (∑ m, (v m - scaUpdateUnc θt (phaseAngleGrad Ξ c θt) β m) ^ 2) +
        (∑ m, (θ m - v m) ^ 2) ≤ ∑ m, (θ m - scaUpdateUnc θt (phaseAngleGrad Ξ c θt) β m) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun m _ ↦ (box_proj_variational_sq _ (θ m) (hθ m).1 (hθ m).2).2
    linarith [mul_le_mul_of_nonneg_left hs (half_pos hβ).le]
  refine ⟨fun θ hθ ↦ le_trans (le_add_of_nonneg_right (mul_nonneg (half_pos hβ).le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (hstrong θ hθ), fun θ hθ hle ↦ ?_,
    fun hθt ↦ by simpa [scaSurrogate_self, sub_sq_comm] using hstrong θt hθt⟩
  have h0 : ∑ m : Fin M, (θ m - v m) ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right
    (by linarith [hstrong θ hθ]) (half_pos hβ)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact funext fun m ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 m (Finset.mem_univ m)))

/-- Existence of a positive Armijo parameter $\beta > 0$ for $\bm{\theta}^t - t\,\nabla f$. -/
theorem exists_armijo_beta_sca {Ξ : Matrix (Fin M) (Fin M) ℂ} (hΞ : Ξ.IsHermitian) (c : Fin M → ℂ)
    {θt : Fin M → ℝ} (hg : phaseAngleGrad Ξ c θt ≠ 0) {τ : ℝ} (_hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    ∃ β > 0, Optimization.SatisfiesArmijo
      (fun t ↦ phaseAngleObj Ξ c (θt - t • phaseAngleGrad Ξ c θt)) τ (1 / β) := by
  let g := phaseAngleGrad Ξ c θt; let S : ℝ := ∑ m, g m ^ 2
  have hS_pos : 0 < S := let ⟨m₀, hm₀⟩ := Function.ne_iff.mp hg
    lt_of_lt_of_le (sq_pos_iff.mpr hm₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m₀))
  let L : ℝ := max 1 (phaseAngleSmoothBound Ξ c); let q : ℝ := min 1 (2 * (1 - τ))
  let β : ℝ := L / q
  have hL_pos : 0 < L := by positivity
  have hq_pos : 0 < q := lt_min zero_lt_one (by linarith)
  have hβ_pos : 0 < β := div_pos hL_pos hq_pos
  have hd0 : HasDerivAt (fun t : ℝ ↦ phaseAngleObj Ξ c (θt - t • g)) (-S) 0 := by
    rw [show (fun t : ℝ ↦ phaseAngleObj Ξ c (θt - t • g)) =
      fun t ↦ phaseAngleObj Ξ c (θt + t • (-g)) from
        funext fun t ↦ by rw [smul_neg, sub_eq_add_neg]]
    have hd := hasDerivAt_phaseAngleObj_line hΞ c θt (-g) 0
    rwa [show phaseAngleGrad Ξ c (θt + (0 : ℝ) • (-g)) ⬝ᵥ (-g) = -S by
      simp only [zero_smul, add_zero, dotProduct, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
        S, sq]; congr 1] at hd
  refine ⟨β, hβ_pos, (Optimization.satisfiesArmijo_iff_of_hasDerivAt hd0).mpr
    ⟨one_div_pos.mpr hβ_pos, ?_⟩⟩
  have hsur := phaseAngleObj_le_scaSurrogate hΞ c (le_max_right 1 _) (θt - (1 / β) • g) θt
  rw [scaSurrogate_def, show phaseAngleGrad Ξ c θt ⬝ᵥ ((θt - (1 / β) • g) - θt) = -(1 / β) * S by
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by change g m * _ = _; ring,
    show ∑ m, ((θt - (1 / β) • g) m - θt m) ^ 2 = (1 / β) ^ 2 * S by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left, neg_sq, mul_pow]
      rw [← Finset.mul_sum]] at hsur
  have hL_le : L / (2 * β) ≤ 1 - τ := by
    rw [show L / (2 * β) = q / 2 by dsimp [β]; field_simp [hq_pos.ne', hL_pos.ne']]
    linarith [min_le_right (1 : ℝ) (2 * (1 - τ))]
  have hle0 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (one_div_pos.mpr hβ_pos).le hS_pos.le) (sub_nonpos.mpr hL_le)
  have hfac : -(1 / β) * S + L / 2 * ((1 / β) ^ 2 * S) - τ * (1 / β) * -S =
      1 / β * S * (L / (2 * β) - (1 - τ)) := by field_simp [hβ_pos.ne']; ring
  rw [show phaseAngleObj Ξ c (θt - (0 : ℝ) • g) = phaseAngleObj Ξ c θt by simp]; linarith

/-- Box-projected SCA iteration sequence generating $\{\bm{\theta}^t\} \subset [0, 2\pi]^M$. -/
noncomputable def scaBoxIterates (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (β : ℝ)
    (θ0 : Fin M → ℝ) : ℕ → Fin M → ℝ
  | 0 => θ0
  | t + 1 => let θt := scaBoxIterates Ξ c β θ0 t; scaUpdateBox θt (phaseAngleGrad Ξ c θt) β
@[simp, grind =] theorem scaBoxIterates_zero (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (β : ℝ)
    (θ0 : Fin M → ℝ) : scaBoxIterates Ξ c β θ0 0 = θ0 := by rfl
@[simp, grind =] theorem scaBoxIterates_succ (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (β : ℝ)
    (θ0 : Fin M → ℝ) (t : ℕ) : scaBoxIterates Ξ c β θ0 (t + 1) =
      scaUpdateBox (scaBoxIterates Ξ c β θ0 t)
        (phaseAngleGrad Ξ c (scaBoxIterates Ξ c β θ0 t)) β := by rfl
theorem scaBoxIterates_mem_closedBox (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (β : ℝ)
    {θ0 : Fin M → ℝ} (hθ0 : θ0 ∈ phaseAngleClosedBox M) (t : ℕ) :
    scaBoxIterates Ξ c β θ0 t ∈ phaseAngleClosedBox M := by
  induction t with | zero => exact hθ0 | succ t _ => exact scaUpdateBox_mem_closedBox _ _ β
private lemma phaseAngleObj_scaBoxIterates_step_le {Ξ : Matrix (Fin M) (Fin M) ℂ}
    (hΞ : Ξ.IsHermitian) (c : Fin M → ℂ) {β : ℝ} (hβ_pos : 0 < β)
    (hβ : phaseAngleSmoothBound Ξ c ≤ β) {θ0 : Fin M → ℝ} (hθ0 : θ0 ∈ phaseAngleClosedBox M)
    (t : ℕ) : phaseAngleObj Ξ c (scaBoxIterates Ξ c β θ0 (t + 1)) + (β / 2) * ∑ m,
      (scaBoxIterates Ξ c β θ0 (t + 1) m - scaBoxIterates Ξ c β θ0 t m) ^ 2 ≤
      phaseAngleObj Ξ c (scaBoxIterates Ξ c β θ0 t) := by
  have h1 := phaseAngleObj_le_scaSurrogate hΞ c hβ
    (scaBoxIterates Ξ c β θ0 (t + 1)) (scaBoxIterates Ξ c β θ0 t)
  have h2 := (scaUpdateBox_isMinOn_closedBox Ξ c hβ_pos (scaBoxIterates Ξ c β θ0 t)).2.2
    (scaBoxIterates_mem_closedBox Ξ c β hθ0 t)
  rw [← scaBoxIterates_succ] at h2; linarith
theorem phaseAngleObj_scaBoxIterates_antitone {Ξ : Matrix (Fin M) (Fin M) ℂ} (hΞ : Ξ.IsHermitian)
    (c : Fin M → ℂ) {β : ℝ} (hβ_pos : 0 < β) (hβ : phaseAngleSmoothBound Ξ c ≤ β)
    {θ0 : Fin M → ℝ} (hθ0 : θ0 ∈ phaseAngleClosedBox M) :
    Antitone (fun t ↦ phaseAngleObj Ξ c (scaBoxIterates Ξ c β θ0 t)) :=
  antitone_nat_of_succ_le fun t ↦ by
    have hS : 0 ≤ (β / 2) * ∑ m, (scaBoxIterates Ξ c β θ0 (t + 1) m -
        scaBoxIterates Ξ c β θ0 t m) ^ 2 :=
      mul_nonneg (half_pos hβ_pos).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [phaseAngleObj_scaBoxIterates_step_le hΞ c hβ_pos hβ hθ0 t]
theorem tendsto_sum_sq_diff_scaBoxIterates_zero {Ξ : Matrix (Fin M) (Fin M) ℂ} (hΞ : Ξ.IsHermitian)
    (c : Fin M → ℂ) {β : ℝ} (hβ_pos : 0 < β) (hβ : phaseAngleSmoothBound Ξ c ≤ β)
    {θ0 : Fin M → ℝ} (hθ0 : θ0 ∈ phaseAngleClosedBox M) :
    Filter.Tendsto (fun t ↦ ∑ m, (scaBoxIterates Ξ c β θ0 (t + 1) m -
      scaBoxIterates Ξ c β θ0 t m) ^ 2) Filter.atTop (nhds 0) := by
  let f : ℕ → ℝ := fun t ↦ phaseAngleObj Ξ c (scaBoxIterates Ξ c β θ0 t)
  obtain ⟨φmin, _, hmin⟩ := exists_isMinOn_phaseQuadObj Ξ c
  have htend := tendsto_atTop_ciInf (phaseAngleObj_scaBoxIterates_antitone hΞ c hβ_pos hβ hθ0)
    ⟨phaseQuadObj Ξ c φmin, by
      rintro _ ⟨t, rfl⟩; exact hmin (isUnitModulusPhase_phaseVecOfAngles _)⟩
  have hdiff : Filter.Tendsto (fun t ↦ (f t - f (t + 1)) / (β / 2)) Filter.atTop (nhds 0) := by
    rw [← show ((⨅ t, f t) - (⨅ t, f t)) / (β / 2) = 0 by simp]
    exact (htend.sub (htend.comp (Filter.tendsto_add_atTop_nat 1))).div_const (β / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun t ↦ (le_div_iff₀ (half_pos hβ_pos)).mpr
    (by linarith [phaseAngleObj_scaBoxIterates_step_le hΞ c hβ_pos hβ hθ0 t])

/-- **Stationary-point convergence (`[Theorem 1]{Aunifiedconvergenceanalysis}`)**: for Hermitian
$\mathbf{\Xi}$, $\beta > 0$ with `phaseAngleSmoothBound Ξ c ≤ β`, and $\bm{\theta}^0 \in
\overline{\mathbb{Q}}$, `scaBoxIterates` admits a convergent subsequence to a cluster point
$\bm{\theta}^* \in \overline{\mathbb{Q}}$ satisfying $\nabla f(\bm{\theta}^*)^T (\bm{\theta} -
\bm{\theta}^*) \ge 0$ for all $\bm{\theta} \in \overline{\mathbb{Q}}$. -/
theorem exists_stationary_cluster_point_scaBoxIterates {Ξ : Matrix (Fin M) (Fin M) ℂ}
    (hΞ : Ξ.IsHermitian) (c : Fin M → ℂ) {β : ℝ} (hβ_pos : 0 < β)
    (hβ : phaseAngleSmoothBound Ξ c ≤ β) {θ0 : Fin M → ℝ} (hθ0 : θ0 ∈ phaseAngleClosedBox M) :
    ∃ (subseq : ℕ → ℕ) (θStar : Fin M → ℝ), StrictMono subseq ∧
      θStar ∈ phaseAngleClosedBox M ∧
      Filter.Tendsto (scaBoxIterates Ξ c β θ0 ∘ subseq) Filter.atTop (nhds θStar) ∧
      ∀ θ ∈ phaseAngleClosedBox M, 0 ≤ phaseAngleGrad Ξ c θStar ⬝ᵥ (θ - θStar) := by
  let x := scaBoxIterates Ξ c β θ0
  obtain ⟨θStar, hθStar, subseq, hsub_mono, hsub_tend⟩ :=
    (isCompact_phaseAngleClosedBox M).tendsto_subseq (scaBoxIterates_mem_closedBox Ξ c β hθ0)
  let T : (Fin M → ℝ) → (Fin M → ℝ) := fun θt ↦ scaUpdateBox θt (phaseAngleGrad Ξ c θt) β
  have hdiff_zero : Filter.Tendsto (fun t ↦ T (x t) - x t) Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]; intro m
    have hsqrt : Filter.Tendsto (fun t ↦ Real.sqrt ((T (x t) m - x t m) ^ 2)) Filter.atTop
        (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, x, T, scaBoxIterates_succ] using
        (Real.continuous_sqrt.tendsto 0).comp
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (tendsto_sum_sq_diff_scaBoxIterates_zero hΞ c hβ_pos hβ hθ0) (fun _ ↦ sq_nonneg _)
            fun t ↦ Finset.single_le_sum (fun j _ ↦ sq_nonneg (x (t + 1) j - x t j))
              (Finset.mem_univ m))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs, Pi.sub_apply] using hsqrt)
  have hT_fix : T θStar = θStar := tendsto_nhds_unique
    (((continuous_scaUpdateBox Ξ c β).tendsto θStar).comp hsub_tend) (by
      change Filter.Tendsto (fun k ↦ T (x (subseq k))) Filter.atTop (nhds θStar)
      rw [show (fun k ↦ T (x (subseq k))) =
          fun k ↦ (T (x (subseq k)) - x (subseq k)) + x (subseq k) from
        funext fun k ↦ (sub_add_cancel _ _).symm]
      simpa [x] using (hdiff_zero.comp hsub_mono.tendsto_atTop).add hsub_tend)
  refine ⟨subseq, θStar, hsub_mono, hθStar, hsub_tend, fun θ hθ ↦ Finset.sum_nonneg fun m _ ↦ ?_⟩
  have hvi := (box_proj_variational_sq
    (scaUpdateUnc θStar (phaseAngleGrad Ξ c θStar) β m) (θ m) (hθ m).1 (hθ m).2).1
  rw [show max 0 (min (2 * Real.pi) (scaUpdateUnc θStar (phaseAngleGrad Ξ c θStar) β m)) = θStar m
      by change T θStar m = θStar m; rw [hT_fix], scaUpdateUnc_apply,
    show θStar m - (θStar m - phaseAngleGrad Ξ c θStar m / β) = phaseAngleGrad Ξ c θStar m / β
      by ring] at hvi
  have hmul := mul_le_mul_of_nonneg_left hvi hβ_pos.le
  rw [mul_zero, ← mul_assoc, mul_div_cancel₀ _ hβ_pos.ne'] at hmul; simpa [Pi.sub_apply] using hmul

/-- Bounded execution of Algorithm 2 (`TWC.tex`, Algorithm `\label{SCA}`) using `scaUpdateBox`. -/
noncomputable def scaBoxRun (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (β : ℝ) (tMax : ℕ)
    (ε : ℝ) (θ0 : Fin M → ℝ) : Fin M → ℝ := match tMax with
  | 0 => θ0
  | t + 1 => let θ1 := scaUpdateBox θ0 (phaseAngleGrad Ξ c θ0) β
      if |(phaseAngleObj Ξ c θ0 - phaseAngleObj Ξ c θ1) / phaseAngleObj Ξ c θ1| ≤ ε then θ1
      else scaBoxRun Ξ c β t ε θ1
@[simp, grind =] theorem scaBoxRun_zero (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (β ε : ℝ)
    (θ0 : Fin M → ℝ) : scaBoxRun Ξ c β 0 ε θ0 = θ0 := by rfl
theorem scaBoxRun_succ (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (β : ℝ) (t : ℕ) (ε : ℝ)
    (θ0 : Fin M → ℝ) : scaBoxRun Ξ c β (t + 1) ε θ0 =
      let θ1 := scaUpdateBox θ0 (phaseAngleGrad Ξ c θ0) β
      if |(phaseAngleObj Ξ c θ0 - phaseAngleObj Ξ c θ1) / phaseAngleObj Ξ c θ1| ≤ ε then θ1
      else scaBoxRun Ξ c β t ε θ1 := by rfl
theorem exists_le_scaBoxRun_eq_scaBoxIterates (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (β ε : ℝ) (tMax : ℕ) (θ0 : Fin M → ℝ) :
    ∃ t ≤ tMax, scaBoxRun Ξ c β tMax ε θ0 = scaBoxIterates Ξ c β θ0 t := by
  induction tMax generalizing θ0 with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
      rw [scaBoxRun_succ]; dsimp only; split_ifs with hstop
      · exact ⟨1, Nat.succ_le_succ (Nat.zero_le n), rfl⟩
      · obtain ⟨t, ht_le, ht_eq⟩ := ih (scaUpdateBox θ0 (phaseAngleGrad Ξ c θ0) β)
        refine ⟨t + 1, Nat.succ_le_succ ht_le, ?_⟩; rw [ht_eq]; clear ht_eq hstop ht_le ih
        induction t with | zero => rfl | succ k ihk => rw [scaBoxIterates_succ, ihk]; rfl
theorem scaBoxRun_mem_closedBox (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (β : ℝ) (tMax : ℕ)
    (ε : ℝ) {θ0 : Fin M → ℝ} (hθ0 : θ0 ∈ phaseAngleClosedBox M) :
    scaBoxRun Ξ c β tMax ε θ0 ∈ phaseAngleClosedBox M :=
  let ⟨t, _, ht⟩ := exists_le_scaBoxRun_eq_scaBoxIterates Ξ c β ε tMax θ0
  ht ▸ scaBoxIterates_mem_closedBox Ξ c β hθ0 t
theorem phaseAngleObj_scaBoxRun_le {Ξ : Matrix (Fin M) (Fin M) ℂ} (hΞ : Ξ.IsHermitian)
    (c : Fin M → ℂ) {β : ℝ} (hβ_pos : 0 < β) (hβ : phaseAngleSmoothBound Ξ c ≤ β) (tMax : ℕ)
    (ε : ℝ) {θ0 : Fin M → ℝ} (hθ0 : θ0 ∈ phaseAngleClosedBox M) :
    phaseAngleObj Ξ c (scaBoxRun Ξ c β tMax ε θ0) ≤ phaseAngleObj Ξ c θ0 :=
  let ⟨t, _, ht⟩ := exists_le_scaBoxRun_eq_scaBoxIterates Ξ c β ε tMax θ0
  ht ▸ phaseAngleObj_scaBoxIterates_antitone hΞ c hβ_pos hβ hθ0 (Nat.zero_le t)

end ScaUpdatesAndConvergence

/-! ### 4. Overall BCD-CCM and BCD-SCA Algorithms (Section IV-C, Algorithm 3) -/
section OverallBcd
variable {d : NetworkDimensions} (ch : NetworkChannels d)

/-- Optimal TPC block update selecting a global minimizer of `tpcSubproblemObj` when physical
parameters hold, defaulting to `PrecoderMatrices.zero d` otherwise. -/
noncomputable def bcdTpcStep (p : NetworkNoiseAndSic d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d) : PrecoderMatrices d :=
  @dite (PrecoderMatrices d) (IsPhysicalNoiseAndSic p) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_isOptimalTpc ch h φ U W)) (fun _ ↦ PrecoderMatrices.zero d)
theorem bcdTpcStep_def (p : NetworkNoiseAndSic d) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) (W : WeightMatrices d) : bcdTpcStep ch p φ U W =
      @dite (PrecoderMatrices d) (IsPhysicalNoiseAndSic p) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (exists_isOptimalTpc ch h φ U W))
        (fun _ ↦ PrecoderMatrices.zero d) := by rfl
theorem isOptimalTpc_bcdTpcStep {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) (W : WeightMatrices d) :
    IsOptimalTpc ch p (bcdTpcStep ch p φ U W) φ U W := by
  rw [bcdTpcStep_def]; split_ifs; exact Classical.choose_spec (exists_isOptimalTpc ch hp φ U W)
theorem isFeasiblePrecoder_bcdTpcStep {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) (W : WeightMatrices d) :
    IsFeasiblePrecoder p (bcdTpcStep ch p φ U W) :=
  ((isOptimalTpc_iff _ _ _ _ _ _).mp (isOptimalTpc_bcdTpcStep ch hp φ U W)).1
theorem wmmseObjective_le_bcdTpcStep {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    {F : PrecoderMatrices d} (hF : IsFeasiblePrecoder p F) (φ : Fin d.risElements → ℂ)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W) :
    wmmseObjective ch p F φ U W ≤ wmmseObjective ch p (bcdTpcStep ch p φ U W) φ U W :=
  ((isOptimalTpc_iff_wmmse_max ch p _ φ U hW).mp (isOptimalTpc_bcdTpcStep ch hp φ U W)).2 F hF

private lemma re_trace_conjTranspose_mul_posDef_pos {m b : Type} [Fintype m] [Fintype b]
    {A : Matrix m m ℂ} (hA : A.PosDef) {Z : Matrix m b ℂ} (hZ : Z ≠ 0) :
    0 < Complex.re (Zᴴ * A * Z).trace := by
  obtain ⟨r₀, j₀, hrj⟩ : ∃ r₀ j₀, Z r₀ j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hZ (Matrix.ext h)
  have hd : ∀ j : b, (Zᴴ * A * Z) j j = star (fun r ↦ Z r j) ⬝ᵥ (A *ᵥ fun r ↦ Z r j) := fun j ↦ by
    rw [Matrix.mul_assoc]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply]
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_pos' (fun j _ ↦ by simpa [Matrix.diag, hd] using (Complex.nonneg_iff.mp
    (hA.posSemidef.dotProduct_mulVec_nonneg _)).1) ⟨j₀, Finset.mem_univ j₀, by
      simpa [Matrix.diag, hd] using (Complex.pos_iff.mp
        (hA.dotProduct_mulVec_pos (fun h0 ↦ hrj (congrFun h0 r₀)))).1⟩

private lemma isFeasiblePrecoder_midpoint {p : NetworkNoiseAndSic d} {F₁ F₂ : PrecoderMatrices d}
    (hF₁ : IsFeasiblePrecoder p F₁) (hF₂ : IsFeasiblePrecoder p F₂) :
    IsFeasiblePrecoder p ⟨fun l k ↦ (1 / 2 : ℂ) • (F₁.dlTpc l k + F₂.dlTpc l k),
      fun l k ↦ (1 / 2 : ℂ) • (F₁.ulTpc l k + F₂.ulTpc l k)⟩ := by
  have hmid : ∀ {m n : Type} [Fintype m] [Fintype n] (X Y : Matrix m n ℂ),
      Complex.re (((1 / 2 : ℂ) • (X + Y)) * ((1 / 2 : ℂ) • (X + Y))ᴴ).trace ≤
        (Complex.re (X * Xᴴ).trace + Complex.re (Y * Yᴴ).trace) / 2 := fun X Y ↦ by
    simp only [re_trace_mul_conjTranspose_eq_sum_norm_sq, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    rw [← Finset.sum_add_distrib, Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]; refine Finset.sum_le_sum fun j _ ↦ ?_
    nlinarith [norm_add_le (X i j) (Y i j), norm_nonneg (X i j + Y i j), norm_nonneg (X i j),
      norm_nonneg (Y i j), sq_nonneg (‖X i j‖ - ‖Y i j‖)]
  obtain ⟨hul1, hdl1⟩ := (isFeasiblePrecoder_iff p F₁).mp hF₁
  obtain ⟨hul2, hdl2⟩ := (isFeasiblePrecoder_iff p F₂).mp hF₂
  refine (isFeasiblePrecoder_iff p _).mpr ⟨fun l k ↦
    (hmid _ _).trans (by linarith [hul1 l k, hul2 l k]), fun l ↦ ?_⟩
  have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hmid (F₁.dlTpc l k) (F₂.dlTpc l k)
  rw [← Finset.sum_div, Finset.sum_add_distrib] at hs; linarith [hdl1 l, hdl2 l]

private lemma quad_trace_midpoint_eq {m b : Type} [Fintype m] [Fintype b]
    (A : Matrix m m ℂ) (X Y : Matrix m b ℂ) :
    Complex.re (((1 / 2 : ℂ) • (X + Y))ᴴ * A * ((1 / 2 : ℂ) • (X + Y))).trace =
      (Complex.re (Xᴴ * A * X).trace + Complex.re (Yᴴ * A * Y).trace) / 2 -
        Complex.re ((X - Y)ᴴ * A * (X - Y)).trace / 4 := by
  have h1 : ((1 / 2 : ℂ) • (X + Y))ᴴ * A * ((1 / 2 : ℂ) • (X + Y)) =
      ((1 / 4 : ℝ) : ℂ) • ((X + Y)ᴴ * A * (X + Y)) := by
    rw [Matrix.conjTranspose_smul, show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]; congr 1; norm_num
  have htr := congrArg (fun M : Matrix b b ℂ ↦ Complex.re M.trace) (show
    (X + Y)ᴴ * A * (X + Y) + (X - Y)ᴴ * A * (X - Y) = (2 : ℂ) • (Xᴴ * A * X + Yᴴ * A * Y) by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.add_mul,
        Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, two_smul]; abel)
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re] at htr
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num, Complex.re_ofReal_mul, Complex.add_re] at htr
  rw [h1, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; linarith

private lemma re_trace_mul_half_add {m n : Type} [Fintype m] [Fintype n]
    (B : Matrix n m ℂ) (X Y : Matrix m n ℂ) :
    Complex.re (B * ((1 / 2 : ℂ) • (X + Y))).trace =
      (Complex.re (B * X).trace + Complex.re (B * Y).trace) / 2 := by
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re]; ring

/-- Whenever all quadratic TPC matrices are positive definite, `bcdTpcStep` coincides with
`optPrecoderOfDual` for the bisection-bounded KKT dual multipliers from
`exists_kkt_optimal_precoder`. -/
theorem bcdTpcStep_eq_optPrecoderOfDual {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (φ : Fin d.risElements → ℂ) (U : DecoderMatrices d) {W : WeightMatrices d}
    (hW : IsPosDefWeights W) (hDlPd : ∀ l, (dlQuadMatrix ch p φ U W l).PosDef)
    (hUlPd : ∀ l k, (ulQuadMatrix ch φ U W l k).PosDef) :
    ∃ (lamDl : Fin d.numCells → ℝ) (lamUl : ∀ l, Fin (d.ulUsers l) → ℝ),
      (∀ l, 0 ≤ lamDl l ∧
        lamDl l ≤ Real.sqrt (Complex.re (dlSpectralZ ch hp φ U hW l).trace / p.bsPowerBudget)) ∧
      (∀ l k, 0 ≤ lamUl l k ∧ lamUl l k ≤
        Real.sqrt (Complex.re (ulSpectralZ ch φ U hW l k).trace / p.userPowerBudget)) ∧
      bcdTpcStep ch p φ U W = optPrecoderOfDual ch p φ U W lamDl lamUl := by
  obtain ⟨lamDl, lamUl, hDl_bnd, hUl_bnd, hOpt_kkt, _⟩ :=
    exists_kkt_optimal_precoder ch hp φ U hW hDlPd hUlPd
  refine ⟨lamDl, lamUl, hDl_bnd, hUl_bnd, ?_⟩
  let F₁ := bcdTpcStep ch p φ U W; let F₂ := optPrecoderOfDual ch p φ U W lamDl lamUl
  have hOpt₁ := isOptimalTpc_bcdTpcStep ch hp φ U W
  have hFeas_mid := isFeasiblePrecoder_midpoint ((isOptimalTpc_iff _ _ _ _ _ _).mp hOpt₁).1
    ((isOptimalTpc_iff _ _ _ _ _ _).mp hOpt_kkt).1
  let Fmid : PrecoderMatrices d := ⟨fun l k ↦ (1 / 2 : ℂ) • (F₁.dlTpc l k + F₂.dlTpc l k),
    fun l k ↦ (1 / 2 : ℂ) • (F₁.ulTpc l k + F₂.ulTpc l k)⟩
  by_contra hne
  have hdl_nn : ∀ l k, 0 ≤ Complex.re ((F₁.dlTpc l k - F₂.dlTpc l k)ᴴ *
      dlQuadMatrix ch p φ U W l * (F₁.dlTpc l k - F₂.dlTpc l k)).trace := fun l _ ↦
    (Complex.nonneg_iff.mp ((hDlPd l).posSemidef.conjTranspose_mul_mul_same _).trace_nonneg).1
  have hul_nn : ∀ l k, 0 ≤ Complex.re ((F₁.ulTpc l k - F₂.ulTpc l k)ᴴ *
      ulQuadMatrix ch φ U W l k * (F₁.ulTpc l k - F₂.ulTpc l k)).trace := fun l k ↦
    (Complex.nonneg_iff.mp ((hUlPd l k).posSemidef.conjTranspose_mul_mul_same _).trace_nonneg).1
  have hex_ne : (∃ l k, F₁.dlTpc l k - F₂.dlTpc l k ≠ 0) ∨
      (∃ l k, F₁.ulTpc l k - F₂.ulTpc l k ≠ 0) := by
    by_contra h; push Not at h; apply hne
    ext l k r c <;> [exact congrFun (congrFun (sub_eq_zero.mp (h.1 l k)) r) c;
      exact congrFun (congrFun (sub_eq_zero.mp (h.2 l k)) r) c]
  have hdiff_pos : 0 < (∑ l, ∑ k, Complex.re ((F₁.dlTpc l k - F₂.dlTpc l k)ᴴ *
      dlQuadMatrix ch p φ U W l * (F₁.dlTpc l k - F₂.dlTpc l k)).trace) +
      (∑ l, ∑ k, Complex.re ((F₁.ulTpc l k - F₂.ulTpc l k)ᴴ *
        ulQuadMatrix ch φ U W l k * (F₁.ulTpc l k - F₂.ulTpc l k)).trace) := by
    rcases hex_ne with ⟨l₀, k₀, hl₀⟩ | ⟨l₀, k₀, hl₀⟩
    · exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun l _ ↦ Finset.sum_nonneg fun k _ ↦
        hdl_nn l k) ⟨l₀, Finset.mem_univ _, Finset.sum_pos' (fun k _ ↦ hdl_nn l₀ k)
        ⟨k₀, Finset.mem_univ _, re_trace_conjTranspose_mul_posDef_pos (hDlPd l₀) hl₀⟩⟩)
        (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hul_nn l k)
    · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦
        hdl_nn l k) (Finset.sum_pos' (fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hul_nn l k)
        ⟨l₀, Finset.mem_univ _, Finset.sum_pos' (fun k _ ↦ hul_nn l₀ k)
        ⟨k₀, Finset.mem_univ _, re_trace_conjTranspose_mul_posDef_pos (hUlPd l₀ k₀) hl₀⟩⟩)
  have hstrict : tpcSubproblemObj ch p Fmid φ U W <
      (tpcSubproblemObj ch p F₁ φ U W + tpcSubproblemObj ch p F₂ φ U W) / 2 := by
    rw [tpcSubproblemObj_def, tpcSubproblemObj_def, tpcSubproblemObj_def]; dsimp only [Fmid]
    simp_rw [quad_trace_midpoint_eq, re_trace_mul_half_add]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    linarith
  linarith [((isOptimalTpc_iff _ _ _ _ _ _).mp hOpt₁).2 Fmid hFeas_mid,
    ((isOptimalTpc_iff _ _ _ _ _ _).mp hOpt_kkt).2 Fmid hFeas_mid]

/-- Single CCM phase-shift step inside the outer BCD loop. -/
noncomputable def bcdPhaseCcmStep (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) (W : WeightMatrices d) (φ : Fin d.risElements → ℂ) (τ : ℝ) :
    Fin d.risElements → ℂ := ccmStep (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) τ φ
theorem bcdPhaseCcmStep_def (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) (W : WeightMatrices d) (φ : Fin d.risElements → ℂ) (τ : ℝ) :
    bcdPhaseCcmStep ch p F U W φ τ =
      ccmStep (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) τ φ := by rfl
theorem isUnitModulusPhase_bcdPhaseCcmStep (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) (W : WeightMatrices d) {φ : Fin d.risElements → ℂ}
    (hφ : IsUnitModulusPhase φ) (τ : ℝ) : IsUnitModulusPhase (bcdPhaseCcmStep ch p F U W φ τ) :=
  isUnitModulusPhase_ccmStep _ _ τ hφ
theorem wmmseObjective_le_bcdPhaseCcmStep (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W) {τ : ℝ} (hτ₀ : 0 < τ)
    (hτ₁ : τ < 1) {φ : Fin d.risElements → ℂ} (hφ : IsUnitModulusPhase φ) :
    wmmseObjective ch p F φ U W ≤ wmmseObjective ch p F (bcdPhaseCcmStep ch p F U W φ τ) U W :=
  wmmseObjective_le_ccmStep ch p F U hW hτ₀ hτ₁ hφ

/-- Single box-projected SCA phase-shift step inside the outer BCD loop. -/
noncomputable def bcdPhaseScaStep (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) (W : WeightMatrices d) (φ : Fin d.risElements → ℂ) :
    Fin d.risElements → ℂ :=
  @dite (Fin d.risElements → ℂ) (IsUnitModulusPhase φ) (Classical.propDecidable _)
    (fun hφ ↦ let Ξ := phaseQuadMatrix ch p F U W; let c := phaseLinearVec ch p F U W
      let θ := Classical.choose ((isUnitModulusPhase_iff_exists_angles φ).mp hφ)
      phaseVecOfAngles (scaUpdateBox θ (phaseAngleGrad Ξ c θ) (max 1 (phaseAngleSmoothBound Ξ c))))
    (fun _ ↦ φ)
theorem bcdPhaseScaStep_def (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) (W : WeightMatrices d) (φ : Fin d.risElements → ℂ) :
    bcdPhaseScaStep ch p F U W φ =
      @dite (Fin d.risElements → ℂ) (IsUnitModulusPhase φ) (Classical.propDecidable _)
        (fun hφ ↦ let Ξ := phaseQuadMatrix ch p F U W; let c := phaseLinearVec ch p F U W
          let θ := Classical.choose ((isUnitModulusPhase_iff_exists_angles φ).mp hφ)
          phaseVecOfAngles (scaUpdateBox θ (phaseAngleGrad Ξ c θ)
            (max 1 (phaseAngleSmoothBound Ξ c)))) (fun _ ↦ φ) := by rfl
theorem isUnitModulusPhase_bcdPhaseScaStep (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) (W : WeightMatrices d) {φ : Fin d.risElements → ℂ}
    (hφ : IsUnitModulusPhase φ) : IsUnitModulusPhase (bcdPhaseScaStep ch p F U W φ) := by
  rw [bcdPhaseScaStep_def]; split_ifs; exact isUnitModulusPhase_phaseVecOfAngles _
theorem wmmseObjective_le_bcdPhaseScaStep (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    {φ : Fin d.risElements → ℂ} (hφ : IsUnitModulusPhase φ) :
    wmmseObjective ch p F φ U W ≤ wmmseObjective ch p F (bcdPhaseScaStep ch p F U W φ) U W := by
  rw [bcdPhaseScaStep_def]; split_ifs
  let Ξ := phaseQuadMatrix ch p F U W; let c := phaseLinearVec ch p F U W
  let θ := Classical.choose ((isUnitModulusPhase_iff_exists_angles φ).mp hφ)
  have hθ := Classical.choose_spec ((isUnitModulusPhase_iff_exists_angles φ).mp hφ)
  let β := max 1 (phaseAngleSmoothBound Ξ c); let θ_next := scaUpdateBox θ (phaseAngleGrad Ξ c θ) β
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : phaseAngleObj Ξ c θ_next ≤ phaseAngleObj Ξ c θ := by
    have hsq : 0 ≤ (β / 2) * ∑ m, (θ_next m - θ m) ^ 2 :=
      mul_nonneg (half_pos hβ_pos).le (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)
    linarith [phaseAngleObj_le_scaSurrogate (phaseQuadMatrix_isHermitian ch p F U hW) c
        (le_max_right 1 _) θ_next θ,
      (scaUpdateBox_isMinOn_closedBox Ξ c hβ_pos θ).2.2 (phaseAngleBox_subset_closedBox _ hθ.1)]
  rw [phaseAngleObj_def, phaseAngleObj_def, ← hθ.2] at h1
  exact (phaseQuadObj_le_iff_wmmseObjective_ge ch p F _ φ U hW).mp h1

/-- Single outer iteration of Algorithm 3 (`TWC.tex`) using CCM. -/
noncomputable def bcdCcmStep (p : NetworkNoiseAndSic d) (τ : ℝ)
    (s : PrecoderMatrices d × (Fin d.risElements → ℂ)) :
    PrecoderMatrices d × (Fin d.risElements → ℂ) :=
  let U := optDecoders ch p s.1 s.2; let W := optWeights ch p s.1 s.2 U
  let F' := bcdTpcStep ch p s.2 U W; (F', bcdPhaseCcmStep ch p F' U W s.2 τ)
theorem bcdCcmStep_def (p : NetworkNoiseAndSic d) (τ : ℝ)
    (s : PrecoderMatrices d × (Fin d.risElements → ℂ)) : bcdCcmStep ch p τ s =
      let U := optDecoders ch p s.1 s.2; let W := optWeights ch p s.1 s.2 U
      let F' := bcdTpcStep ch p s.2 U W; (F', bcdPhaseCcmStep ch p F' U W s.2 τ) := by rfl

/-- Infinite sequence of outer BCD-CCM iterates starting from `(F0, φ0)`. -/
noncomputable def bcdCcmIterates (p : NetworkNoiseAndSic d) (τ : ℝ) (F0 : PrecoderMatrices d)
    (φ0 : Fin d.risElements → ℂ) : ℕ → PrecoderMatrices d × (Fin d.risElements → ℂ)
  | 0 => (F0, φ0) | t + 1 => bcdCcmStep ch p τ (bcdCcmIterates p τ F0 φ0 t)
@[simp, grind =] theorem bcdCcmIterates_zero (p : NetworkNoiseAndSic d) (τ : ℝ)
    (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    bcdCcmIterates ch p τ F0 φ0 0 = (F0, φ0) := by rfl
@[simp, grind =] theorem bcdCcmIterates_succ (p : NetworkNoiseAndSic d) (τ : ℝ)
    (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) (t : ℕ) :
    bcdCcmIterates ch p τ F0 φ0 (t + 1) = bcdCcmStep ch p τ (bcdCcmIterates ch p τ F0 φ0 t) := by
  rfl

/-- Single outer iteration of Algorithm 3 (`TWC.tex`) using SCA. -/
noncomputable def bcdScaStep (p : NetworkNoiseAndSic d)
    (s : PrecoderMatrices d × (Fin d.risElements → ℂ)) :
    PrecoderMatrices d × (Fin d.risElements → ℂ) :=
  let U := optDecoders ch p s.1 s.2; let W := optWeights ch p s.1 s.2 U
  let F' := bcdTpcStep ch p s.2 U W; (F', bcdPhaseScaStep ch p F' U W s.2)
theorem bcdScaStep_def (p : NetworkNoiseAndSic d)
    (s : PrecoderMatrices d × (Fin d.risElements → ℂ)) : bcdScaStep ch p s =
      let U := optDecoders ch p s.1 s.2; let W := optWeights ch p s.1 s.2 U
      let F' := bcdTpcStep ch p s.2 U W; (F', bcdPhaseScaStep ch p F' U W s.2) := by rfl

/-- Infinite sequence of outer BCD-SCA iterates starting from `(F0, φ0)`. -/
noncomputable def bcdScaIterates (p : NetworkNoiseAndSic d) (F0 : PrecoderMatrices d)
    (φ0 : Fin d.risElements → ℂ) : ℕ → PrecoderMatrices d × (Fin d.risElements → ℂ)
  | 0 => (F0, φ0) | t + 1 => bcdScaStep ch p (bcdScaIterates p F0 φ0 t)
@[simp, grind =] theorem bcdScaIterates_zero (p : NetworkNoiseAndSic d) (F0 : PrecoderMatrices d)
    (φ0 : Fin d.risElements → ℂ) : bcdScaIterates ch p F0 φ0 0 = (F0, φ0) := by rfl
@[simp, grind =] theorem bcdScaIterates_succ (p : NetworkNoiseAndSic d) (F0 : PrecoderMatrices d)
    (φ0 : Fin d.risElements → ℂ) (t : ℕ) :
    bcdScaIterates ch p F0 φ0 (t + 1) = bcdScaStep ch p (bcdScaIterates ch p F0 φ0 t) := by rfl

theorem isFeasible_bcdCcmIterates {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (τ : ℝ) {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0) {φ0 : Fin d.risElements → ℂ}
    (hφ0 : IsUnitModulusPhase φ0) (t : ℕ) : IsFeasiblePrecoder p (bcdCcmIterates ch p τ F0 φ0 t).1 ∧
      IsUnitModulusPhase (bcdCcmIterates ch p τ F0 φ0 t).2 := by
  induction t with | zero => exact ⟨hF0, hφ0⟩ | succ t ih =>
    rw [bcdCcmIterates_succ, bcdCcmStep_def]
    exact ⟨isFeasiblePrecoder_bcdTpcStep ch hp _ _ _,
      isUnitModulusPhase_bcdPhaseCcmStep ch p _ _ _ ih.2 τ⟩
theorem isFeasible_bcdScaIterates {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0) {φ0 : Fin d.risElements → ℂ}
    (hφ0 : IsUnitModulusPhase φ0) (t : ℕ) : IsFeasiblePrecoder p (bcdScaIterates ch p F0 φ0 t).1 ∧
      IsUnitModulusPhase (bcdScaIterates ch p F0 φ0 t).2 := by
  induction t with | zero => exact ⟨hF0, hφ0⟩ | succ t ih =>
    rw [bcdScaIterates_succ, bcdScaStep_def]
    exact ⟨isFeasiblePrecoder_bcdTpcStep ch hp _ _ _,
      isUnitModulusPhase_bcdPhaseScaStep ch p _ _ _ ih.2⟩

private lemma sumRate_bcdStep_le {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    {F : PrecoderMatrices d} (hF : IsFeasiblePrecoder p F) {φ : Fin d.risElements → ℂ}
    (phaseUp : PrecoderMatrices d → DecoderMatrices d → WeightMatrices d →
      (Fin d.risElements → ℂ) → Fin d.risElements → ℂ)
    (hphase : ∀ F' U W, IsPosDefWeights W →
      wmmseObjective ch p F' φ U W ≤ wmmseObjective ch p F' (phaseUp F' U W φ) U W) :
    let U := optDecoders ch p F φ; let W := optWeights ch p F φ U
    let F' := bcdTpcStep ch p φ U W
    sumRate ch p F φ ≤ sumRate ch p F' (phaseUp F' U W φ) := by
  intro U W F'; have hW := isPosDefWeights_optWeights ch hp F φ U
  exact ((wmmseObjective_opt_eq_sumRate ch hp F φ).symm.le.trans
    (wmmseObjective_le_bcdTpcStep ch hp hF φ U hW)).trans
    ((hphase F' U W hW).trans (wmmseObjective_le_sumRate ch hp F' _ U hW))

theorem sumRate_bcdCcmStep_le {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p) {τ : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {state : PrecoderMatrices d × (Fin d.risElements → ℂ)}
    (hF : IsFeasiblePrecoder p state.1) (hφ : IsUnitModulusPhase state.2) :
    sumRate ch p state.1 state.2 ≤
      sumRate ch p (bcdCcmStep ch p τ state).1 (bcdCcmStep ch p τ state).2 := by
  rw [bcdCcmStep_def]; exact sumRate_bcdStep_le ch hp hF (fun F' U W φ ↦
    bcdPhaseCcmStep ch p F' U W φ τ) fun F' U _ hW ↦
      wmmseObjective_le_bcdPhaseCcmStep ch p F' U hW hτ₀ hτ₁ hφ
theorem sumRate_bcdScaStep_le {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    {state : PrecoderMatrices d × (Fin d.risElements → ℂ)} (hF : IsFeasiblePrecoder p state.1)
    (hφ : IsUnitModulusPhase state.2) : sumRate ch p state.1 state.2 ≤
      sumRate ch p (bcdScaStep ch p state).1 (bcdScaStep ch p state).2 := by
  rw [bcdScaStep_def]; exact sumRate_bcdStep_le ch hp hF (fun F' U W φ ↦
    bcdPhaseScaStep ch p F' U W φ) fun F' U _ hW ↦
      wmmseObjective_le_bcdPhaseScaStep ch p F' U hW hφ
theorem sumRate_bcdCcmIterates_monotone {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0)
    {φ0 : Fin d.risElements → ℂ} (hφ0 : IsUnitModulusPhase φ0) : Monotone (fun t ↦
      sumRate ch p (bcdCcmIterates ch p τ F0 φ0 t).1 (bcdCcmIterates ch p τ F0 φ0 t).2) :=
  monotone_nat_of_le_succ fun t ↦ let hf := isFeasible_bcdCcmIterates ch hp τ hF0 hφ0 t
    sumRate_bcdCcmStep_le ch hp hτ₀ hτ₁ hf.1 hf.2
theorem sumRate_bcdScaIterates_monotone {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0) {φ0 : Fin d.risElements → ℂ}
    (hφ0 : IsUnitModulusPhase φ0) : Monotone (fun t ↦
      sumRate ch p (bcdScaIterates ch p F0 φ0 t).1 (bcdScaIterates ch p F0 φ0 t).2) :=
  monotone_nat_of_le_succ fun t ↦ let hf := isFeasible_bcdScaIterates ch hp hF0 hφ0 t
    sumRate_bcdScaStep_le ch hp hf.1 hf.2

private lemma tendsto_sumRate_of_monotone_feasible {p : NetworkNoiseAndSic d}
    (hp : IsPhysicalNoiseAndSic p) (seq : ℕ → PrecoderMatrices d × (Fin d.risElements → ℂ))
    (hfeas : ∀ t, IsFeasiblePrecoder p (seq t).1 ∧ IsUnitModulusPhase (seq t).2)
    (hmono : Monotone fun t ↦ sumRate ch p (seq t).1 (seq t).2) :
    ∃ Rlim : ℝ, Filter.Tendsto (fun t ↦ sumRate ch p (seq t).1 (seq t).2) Filter.atTop (nhds Rlim)
      ∧ ∀ Fstar φstar, IsOptimalSumRate ch p Fstar φstar → Rlim ≤ sumRate ch p Fstar φstar := by
  obtain ⟨F0s, φ0s, hOpt0⟩ := exists_isOptimalSumRate ch hp
  refine ⟨⨆ t, sumRate ch p (seq t).1 (seq t).2, tendsto_atTop_ciSup hmono
    ⟨sumRate ch p F0s φ0s, by rintro _ ⟨t, rfl⟩; exact
      ((isOptimalSumRate_iff ch p F0s φ0s).mp hOpt0).2.2 _ _ (hfeas t).1 (hfeas t).2⟩,
    fun Fstar φstar hOpt ↦ ciSup_le fun t ↦
      ((isOptimalSumRate_iff ch p Fstar φstar).mp hOpt).2.2 _ _ (hfeas t).1 (hfeas t).2⟩

/-- Convergence of `sumRate` along `bcdCcmIterates` to a limit bounded by `IsOptimalSumRate`. -/
theorem tendsto_sumRate_bcdCcmIterates {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0)
    {φ0 : Fin d.risElements → ℂ} (hφ0 : IsUnitModulusPhase φ0) :
    ∃ Rlim : ℝ, Filter.Tendsto (fun t ↦ sumRate ch p (bcdCcmIterates ch p τ F0 φ0 t).1
        (bcdCcmIterates ch p τ F0 φ0 t).2) Filter.atTop (nhds Rlim) ∧
      ∀ Fstar φstar, IsOptimalSumRate ch p Fstar φstar → Rlim ≤ sumRate ch p Fstar φstar :=
  tendsto_sumRate_of_monotone_feasible ch hp _ (isFeasible_bcdCcmIterates ch hp τ hF0 hφ0)
    (sumRate_bcdCcmIterates_monotone ch hp hτ₀ hτ₁ hF0 hφ0)

/-- Convergence of `sumRate` along `bcdScaIterates` to a limit bounded by `IsOptimalSumRate`. -/
theorem tendsto_sumRate_bcdScaIterates {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0) {φ0 : Fin d.risElements → ℂ}
    (hφ0 : IsUnitModulusPhase φ0) :
    ∃ Rlim : ℝ, Filter.Tendsto (fun t ↦ sumRate ch p (bcdScaIterates ch p F0 φ0 t).1
        (bcdScaIterates ch p F0 φ0 t).2) Filter.atTop (nhds Rlim) ∧
      ∀ Fstar φstar, IsOptimalSumRate ch p Fstar φstar → Rlim ≤ sumRate ch p Fstar φstar :=
  tendsto_sumRate_of_monotone_feasible ch hp _ (isFeasible_bcdScaIterates ch hp hF0 hφ0)
    (sumRate_bcdScaIterates_monotone ch hp hF0 hφ0)

/-- Finite-horizon execution of Algorithm 3 (`TWC.tex`) using CCM for phase
updates, stopping when the relative sum-rate change is at most `ε` or after `tMax` steps. -/
noncomputable def bcdCcmRun (p : NetworkNoiseAndSic d) (τ : ℝ) (tMax : ℕ) (ε : ℝ)
    (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    PrecoderMatrices d × (Fin d.risElements → ℂ) :=
  match tMax with
  | 0 => (F0, φ0)
  | t + 1 =>
      let next := bcdCcmStep ch p τ (F0, φ0)
      let r0 := sumRate ch p F0 φ0
      let r1 := sumRate ch p next.1 next.2
      if |(r1 - r0) / r0| ≤ ε then next else bcdCcmRun p τ t ε next.1 next.2

@[simp, grind =]
theorem bcdCcmRun_zero (p : NetworkNoiseAndSic d) (τ ε : ℝ)
    (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    bcdCcmRun ch p τ 0 ε F0 φ0 = (F0, φ0) := by rfl

theorem bcdCcmRun_succ (p : NetworkNoiseAndSic d) (τ : ℝ) (t : ℕ) (ε : ℝ)
    (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    bcdCcmRun ch p τ (t + 1) ε F0 φ0 =
      let next := bcdCcmStep ch p τ (F0, φ0)
      let r0 := sumRate ch p F0 φ0
      let r1 := sumRate ch p next.1 next.2
      if |(r1 - r0) / r0| ≤ ε then next else bcdCcmRun ch p τ t ε next.1 next.2 := by rfl

theorem exists_le_bcdCcmRun_eq_bcdCcmIterates (p : NetworkNoiseAndSic d) (τ ε : ℝ)
    (tMax : ℕ) (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    ∃ t ≤ tMax, bcdCcmRun ch p τ tMax ε F0 φ0 = bcdCcmIterates ch p τ F0 φ0 t := by
  induction tMax generalizing F0 φ0 with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
      rw [bcdCcmRun_succ]; dsimp only
      split_ifs with hstop
      · exact ⟨1, Nat.succ_le_succ (Nat.zero_le n), rfl⟩
      · obtain ⟨t, ht_le, ht_eq⟩ := ih (bcdCcmStep ch p τ (F0, φ0)).1
          (bcdCcmStep ch p τ (F0, φ0)).2
        refine ⟨t + 1, Nat.succ_le_succ ht_le, ?_⟩
        rw [ht_eq]; clear ht_eq hstop ht_le ih
        induction t with
        | zero => rfl
        | succ k ihk => rw [bcdCcmIterates_succ, ihk]; rfl

theorem isFeasible_bcdCcmRun {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (τ : ℝ) (tMax : ℕ) (ε : ℝ) {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0)
    {φ0 : Fin d.risElements → ℂ} (hφ0 : IsUnitModulusPhase φ0) :
    IsFeasiblePrecoder p (bcdCcmRun ch p τ tMax ε F0 φ0).1 ∧
      IsUnitModulusPhase (bcdCcmRun ch p τ tMax ε F0 φ0).2 := by
  obtain ⟨t, _, ht⟩ := exists_le_bcdCcmRun_eq_bcdCcmIterates ch p τ ε tMax F0 φ0
  exact ht ▸ isFeasible_bcdCcmIterates ch hp τ hF0 hφ0 t

theorem sumRate_le_bcdCcmRun {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (tMax : ℕ) (ε : ℝ)
    {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0)
    {φ0 : Fin d.risElements → ℂ} (hφ0 : IsUnitModulusPhase φ0) :
    sumRate ch p F0 φ0 ≤
      sumRate ch p (bcdCcmRun ch p τ tMax ε F0 φ0).1 (bcdCcmRun ch p τ tMax ε F0 φ0).2 := by
  obtain ⟨t, _, ht⟩ := exists_le_bcdCcmRun_eq_bcdCcmIterates ch p τ ε tMax F0 φ0
  exact ht ▸ sumRate_bcdCcmIterates_monotone ch hp hτ₀ hτ₁ hF0 hφ0 (Nat.zero_le t)

/-- Finite-horizon execution of Algorithm 3 (`TWC.tex`) using SCA for phase
updates, stopping when the relative sum-rate change is at most `ε` or after `tMax` steps. -/
noncomputable def bcdScaRun (p : NetworkNoiseAndSic d) (tMax : ℕ) (ε : ℝ)
    (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    PrecoderMatrices d × (Fin d.risElements → ℂ) :=
  match tMax with
  | 0 => (F0, φ0)
  | t + 1 =>
      let next := bcdScaStep ch p (F0, φ0)
      let r0 := sumRate ch p F0 φ0
      let r1 := sumRate ch p next.1 next.2
      if |(r1 - r0) / r0| ≤ ε then next else bcdScaRun p t ε next.1 next.2

@[simp, grind =]
theorem bcdScaRun_zero (p : NetworkNoiseAndSic d) (ε : ℝ)
    (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    bcdScaRun ch p 0 ε F0 φ0 = (F0, φ0) := by rfl

theorem bcdScaRun_succ (p : NetworkNoiseAndSic d) (t : ℕ) (ε : ℝ)
    (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    bcdScaRun ch p (t + 1) ε F0 φ0 =
      let next := bcdScaStep ch p (F0, φ0)
      let r0 := sumRate ch p F0 φ0
      let r1 := sumRate ch p next.1 next.2
      if |(r1 - r0) / r0| ≤ ε then next else bcdScaRun ch p t ε next.1 next.2 := by rfl

theorem exists_le_bcdScaRun_eq_bcdScaIterates (p : NetworkNoiseAndSic d) (ε : ℝ)
    (tMax : ℕ) (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    ∃ t ≤ tMax, bcdScaRun ch p tMax ε F0 φ0 = bcdScaIterates ch p F0 φ0 t := by
  induction tMax generalizing F0 φ0 with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
      rw [bcdScaRun_succ]; dsimp only
      split_ifs with hstop
      · exact ⟨1, Nat.succ_le_succ (Nat.zero_le n), rfl⟩
      · obtain ⟨t, ht_le, ht_eq⟩ := ih (bcdScaStep ch p (F0, φ0)).1
          (bcdScaStep ch p (F0, φ0)).2
        refine ⟨t + 1, Nat.succ_le_succ ht_le, ?_⟩
        rw [ht_eq]; clear ht_eq hstop ht_le ih
        induction t with
        | zero => rfl
        | succ k ihk => rw [bcdScaIterates_succ, ihk]; rfl

theorem isFeasible_bcdScaRun {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (tMax : ℕ) (ε : ℝ) {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0)
    {φ0 : Fin d.risElements → ℂ} (hφ0 : IsUnitModulusPhase φ0) :
    IsFeasiblePrecoder p (bcdScaRun ch p tMax ε F0 φ0).1 ∧
      IsUnitModulusPhase (bcdScaRun ch p tMax ε F0 φ0).2 := by
  obtain ⟨t, _, ht⟩ := exists_le_bcdScaRun_eq_bcdScaIterates ch p ε tMax F0 φ0
  exact ht ▸ isFeasible_bcdScaIterates ch hp hF0 hφ0 t

theorem sumRate_le_bcdScaRun {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
    (tMax : ℕ) (ε : ℝ) {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0)
    {φ0 : Fin d.risElements → ℂ} (hφ0 : IsUnitModulusPhase φ0) :
    sumRate ch p F0 φ0 ≤
      sumRate ch p (bcdScaRun ch p tMax ε F0 φ0).1 (bcdScaRun ch p tMax ε F0 φ0).2 := by
  obtain ⟨t, _, ht⟩ := exists_le_bcdScaRun_eq_bcdScaIterates ch p ε tMax F0 φ0
  exact ht ▸ sumRate_bcdScaIterates_monotone ch hp hF0 hφ0 (Nat.zero_le t)

/-- Full CCM phase-shift subroutine update inside the outer BCD loop via bounded `ccmRun`. -/
noncomputable def bcdPhaseCcmRunStep (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) (W : WeightMatrices d) (φ : Fin d.risElements → ℂ) (τ : ℝ)
    (tCcm : ℕ) (εCcm : ℝ) : Fin d.risElements → ℂ :=
  ccmRun (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) τ tCcm εCcm φ
theorem bcdPhaseCcmRunStep_def (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) (W : WeightMatrices d) (φ : Fin d.risElements → ℂ) (τ : ℝ)
    (tCcm : ℕ) (εCcm : ℝ) : bcdPhaseCcmRunStep ch p F U W φ τ tCcm εCcm =
      ccmRun (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) τ tCcm εCcm φ := by rfl
theorem isUnitModulusPhase_bcdPhaseCcmRunStep (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) (W : WeightMatrices d) {φ : Fin d.risElements → ℂ}
    (hφ : IsUnitModulusPhase φ) (τ : ℝ) (tCcm : ℕ) (εCcm : ℝ) :
    IsUnitModulusPhase (bcdPhaseCcmRunStep ch p F U W φ τ tCcm εCcm) :=
  isUnitModulusPhase_ccmRun _ _ τ tCcm εCcm hφ
theorem wmmseObjective_le_bcdPhaseCcmRunStep (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W) {τ : ℝ} (hτ₀ : 0 < τ)
    (hτ₁ : τ < 1) (tCcm : ℕ) (εCcm : ℝ) {φ : Fin d.risElements → ℂ} (hφ : IsUnitModulusPhase φ) :
    wmmseObjective ch p F φ U W ≤
      wmmseObjective ch p F (bcdPhaseCcmRunStep ch p F U W φ τ tCcm εCcm) U W :=
  wmmseObjective_le_ccmRun ch p F U hW hτ₀ hτ₁ tCcm εCcm hφ

/-- Full box-projected SCA phase-shift subroutine update via bounded `scaBoxRun`. -/
noncomputable def bcdPhaseScaRunStep (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) (W : WeightMatrices d) (φ : Fin d.risElements → ℂ)
    (tSca : ℕ) (εSca : ℝ) : Fin d.risElements → ℂ :=
  @dite _ (IsUnitModulusPhase φ) (Classical.propDecidable _) (fun hφ ↦
    let Ξ := phaseQuadMatrix ch p F U W; let c := phaseLinearVec ch p F U W
    phaseVecOfAngles (scaBoxRun Ξ c (max 1 (phaseAngleSmoothBound Ξ c)) tSca εSca
      (Classical.choose ((isUnitModulusPhase_iff_exists_angles φ).mp hφ)))) fun _ ↦ φ
theorem bcdPhaseScaRunStep_def (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) (W : WeightMatrices d) (φ : Fin d.risElements → ℂ) (tSca : ℕ)
    (εSca : ℝ) : bcdPhaseScaRunStep ch p F U W φ tSca εSca =
      @dite _ (IsUnitModulusPhase φ) (Classical.propDecidable _) (fun hφ ↦
        let Ξ := phaseQuadMatrix ch p F U W; let c := phaseLinearVec ch p F U W
        phaseVecOfAngles (scaBoxRun Ξ c (max 1 (phaseAngleSmoothBound Ξ c)) tSca εSca
          (Classical.choose ((isUnitModulusPhase_iff_exists_angles φ).mp hφ)))) fun _ ↦ φ := by
  rfl
theorem isUnitModulusPhase_bcdPhaseScaRunStep (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) (W : WeightMatrices d) {φ : Fin d.risElements → ℂ}
    (hφ : IsUnitModulusPhase φ) (tSca : ℕ) (εSca : ℝ) :
    IsUnitModulusPhase (bcdPhaseScaRunStep ch p F U W φ tSca εSca) := by
  rw [bcdPhaseScaRunStep_def]; split_ifs; exact isUnitModulusPhase_phaseVecOfAngles _
theorem wmmseObjective_le_bcdPhaseScaRunStep (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d)
    (U : DecoderMatrices d) {W : WeightMatrices d} (hW : IsPosDefWeights W)
    {φ : Fin d.risElements → ℂ} (hφ : IsUnitModulusPhase φ) (tSca : ℕ) (εSca : ℝ) :
    wmmseObjective ch p F φ U W ≤
      wmmseObjective ch p F (bcdPhaseScaRunStep ch p F U W φ tSca εSca) U W := by
  rw [bcdPhaseScaRunStep_def]; split_ifs
  let Ξ := phaseQuadMatrix ch p F U W; let c := phaseLinearVec ch p F U W
  have hθ := Classical.choose_spec ((isUnitModulusPhase_iff_exists_angles φ).mp hφ)
  have h1 := phaseAngleObj_scaBoxRun_le (phaseQuadMatrix_isHermitian ch p F U hW) c
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_max_right 1 _) tSca εSca
    (phaseAngleBox_subset_closedBox _ hθ.1)
  rw [phaseAngleObj_def, phaseAngleObj_def, ← hθ.2] at h1
  exact (phaseQuadObj_le_iff_wmmseObjective_ge ch p F _ φ U hW).mp h1

/-- Single outer BCD iteration using the bounded CCM inner subroutine `bcdPhaseCcmRunStep`. -/
noncomputable def bcdCcmFullStep (p : NetworkNoiseAndSic d) (τ : ℝ) (tCcm : ℕ) (εCcm : ℝ)
    (s : PrecoderMatrices d × (Fin d.risElements → ℂ)) :
    PrecoderMatrices d × (Fin d.risElements → ℂ) :=
  let U := optDecoders ch p s.1 s.2; let W := optWeights ch p s.1 s.2 U
  let F' := bcdTpcStep ch p s.2 U W; (F', bcdPhaseCcmRunStep ch p F' U W s.2 τ tCcm εCcm)
theorem bcdCcmFullStep_def (p : NetworkNoiseAndSic d) (τ : ℝ) (tCcm : ℕ) (εCcm : ℝ)
    (s : PrecoderMatrices d × (Fin d.risElements → ℂ)) : bcdCcmFullStep ch p τ tCcm εCcm s =
      let U := optDecoders ch p s.1 s.2; let W := optWeights ch p s.1 s.2 U
      let F' := bcdTpcStep ch p s.2 U W; (F', bcdPhaseCcmRunStep ch p F' U W s.2 τ tCcm εCcm) :=
  by rfl
/-- Infinite sequence of full-subroutine outer BCD-CCM iterates starting from `(F0, φ0)`. -/
noncomputable def bcdCcmFullIterates (p : NetworkNoiseAndSic d) (τ : ℝ) (tCcm : ℕ) (εCcm : ℝ)
    (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    ℕ → PrecoderMatrices d × (Fin d.risElements → ℂ)
  | 0 => (F0, φ0)
  | t + 1 => bcdCcmFullStep ch p τ tCcm εCcm (bcdCcmFullIterates p τ tCcm εCcm F0 φ0 t)
@[simp, grind =] theorem bcdCcmFullIterates_zero (p : NetworkNoiseAndSic d) (τ : ℝ) (tCcm : ℕ)
    (εCcm : ℝ) (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    bcdCcmFullIterates ch p τ tCcm εCcm F0 φ0 0 = (F0, φ0) := by rfl
@[simp, grind =] theorem bcdCcmFullIterates_succ (p : NetworkNoiseAndSic d) (τ : ℝ) (tCcm : ℕ)
    (εCcm : ℝ) (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) (t : ℕ) :
    bcdCcmFullIterates ch p τ tCcm εCcm F0 φ0 (t + 1) =
      bcdCcmFullStep ch p τ tCcm εCcm (bcdCcmFullIterates ch p τ tCcm εCcm F0 φ0 t) := by rfl
/-- Single outer BCD iteration using the bounded SCA inner subroutine `bcdPhaseScaRunStep`. -/
noncomputable def bcdScaFullStep (p : NetworkNoiseAndSic d) (tSca : ℕ) (εSca : ℝ)
    (s : PrecoderMatrices d × (Fin d.risElements → ℂ)) :
    PrecoderMatrices d × (Fin d.risElements → ℂ) :=
  let U := optDecoders ch p s.1 s.2; let W := optWeights ch p s.1 s.2 U
  let F' := bcdTpcStep ch p s.2 U W; (F', bcdPhaseScaRunStep ch p F' U W s.2 tSca εSca)
theorem bcdScaFullStep_def (p : NetworkNoiseAndSic d) (tSca : ℕ) (εSca : ℝ)
    (s : PrecoderMatrices d × (Fin d.risElements → ℂ)) : bcdScaFullStep ch p tSca εSca s =
      let U := optDecoders ch p s.1 s.2; let W := optWeights ch p s.1 s.2 U
      let F' := bcdTpcStep ch p s.2 U W; (F', bcdPhaseScaRunStep ch p F' U W s.2 tSca εSca) :=
  by rfl
/-- Infinite sequence of full-subroutine outer BCD-SCA iterates starting from `(F0, φ0)`. -/
noncomputable def bcdScaFullIterates (p : NetworkNoiseAndSic d) (tSca : ℕ) (εSca : ℝ)
    (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    ℕ → PrecoderMatrices d × (Fin d.risElements → ℂ)
  | 0 => (F0, φ0) | t + 1 => bcdScaFullStep ch p tSca εSca (bcdScaFullIterates p tSca εSca F0 φ0 t)
@[simp, grind =] theorem bcdScaFullIterates_zero (p : NetworkNoiseAndSic d) (tSca : ℕ) (εSca : ℝ)
    (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    bcdScaFullIterates ch p tSca εSca F0 φ0 0 = (F0, φ0) := by rfl
@[simp, grind =] theorem bcdScaFullIterates_succ (p : NetworkNoiseAndSic d) (tSca : ℕ) (εSca : ℝ)
    (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) (t : ℕ) :
    bcdScaFullIterates ch p tSca εSca F0 φ0 (t + 1) =
      bcdScaFullStep ch p tSca εSca (bcdScaFullIterates ch p tSca εSca F0 φ0 t) := by rfl

/-- Finite-horizon execution of full-subroutine outer BCD using bounded `ccmRun`. -/
noncomputable def bcdCcmFullRun (p : NetworkNoiseAndSic d) (τ : ℝ) (tCcm : ℕ) (εCcm : ℝ)
    (tMax : ℕ) (ε : ℝ) (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    PrecoderMatrices d × (Fin d.risElements → ℂ) :=
  match tMax with
  | 0 => (F0, φ0) | t + 1 => let n := bcdCcmFullStep ch p τ tCcm εCcm (F0, φ0)
      let r0 := sumRate ch p F0 φ0; let r1 := sumRate ch p n.1 n.2
      if |(r1 - r0) / r0| ≤ ε then n else bcdCcmFullRun p τ tCcm εCcm t ε n.1 n.2
@[simp, grind =] theorem bcdCcmFullRun_zero (p : NetworkNoiseAndSic d) (τ : ℝ) (tCcm : ℕ)
    (εCcm ε : ℝ) (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    bcdCcmFullRun ch p τ tCcm εCcm 0 ε F0 φ0 = (F0, φ0) := by rfl
theorem bcdCcmFullRun_succ (p : NetworkNoiseAndSic d) (τ : ℝ) (tCcm : ℕ) (εCcm : ℝ) (t : ℕ)
    (ε : ℝ) (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    bcdCcmFullRun ch p τ tCcm εCcm (t + 1) ε F0 φ0 =
      let n := bcdCcmFullStep ch p τ tCcm εCcm (F0, φ0)
      let r0 := sumRate ch p F0 φ0; let r1 := sumRate ch p n.1 n.2
      if |(r1 - r0) / r0| ≤ ε then n else bcdCcmFullRun ch p τ tCcm εCcm t ε n.1 n.2 := by rfl
theorem exists_le_bcdCcmFullRun_eq_bcdCcmFullIterates (p : NetworkNoiseAndSic d) (τ : ℝ)
    (tCcm : ℕ) (εCcm ε : ℝ) (tMax : ℕ) (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    ∃ t ≤ tMax, bcdCcmFullRun ch p τ tCcm εCcm tMax ε F0 φ0 =
      bcdCcmFullIterates ch p τ tCcm εCcm F0 φ0 t := by
  induction tMax generalizing F0 φ0 with | zero => exact ⟨0, le_rfl, rfl⟩ | succ n ih =>
    rw [bcdCcmFullRun_succ]; dsimp only; split_ifs
    · exact ⟨1, Nat.succ_le_succ (Nat.zero_le n), rfl⟩
    · obtain ⟨t, ht, he⟩ := ih _ _; refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
      rw [he]; clear he ht ih; induction t with | zero => rfl | succ k h => exact congrArg _ h

/-- Finite-horizon execution of full-subroutine outer BCD using bounded `scaBoxRun`. -/
noncomputable def bcdScaFullRun (p : NetworkNoiseAndSic d) (tSca : ℕ) (εSca : ℝ) (tMax : ℕ)
    (ε : ℝ) (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    PrecoderMatrices d × (Fin d.risElements → ℂ) :=
  match tMax with
  | 0 => (F0, φ0) | t + 1 => let n := bcdScaFullStep ch p tSca εSca (F0, φ0)
      let r0 := sumRate ch p F0 φ0; let r1 := sumRate ch p n.1 n.2
      if |(r1 - r0) / r0| ≤ ε then n else bcdScaFullRun p tSca εSca t ε n.1 n.2
@[simp, grind =] theorem bcdScaFullRun_zero (p : NetworkNoiseAndSic d) (tSca : ℕ) (εSca : ℝ)
    (ε : ℝ) (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    bcdScaFullRun ch p tSca εSca 0 ε F0 φ0 = (F0, φ0) := by rfl
theorem bcdScaFullRun_succ (p : NetworkNoiseAndSic d) (tSca : ℕ) (εSca : ℝ) (t : ℕ) (ε : ℝ)
    (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    bcdScaFullRun ch p tSca εSca (t + 1) ε F0 φ0 =
      let n := bcdScaFullStep ch p tSca εSca (F0, φ0)
      let r0 := sumRate ch p F0 φ0; let r1 := sumRate ch p n.1 n.2
      if |(r1 - r0) / r0| ≤ ε then n else bcdScaFullRun ch p tSca εSca t ε n.1 n.2 := by rfl
theorem exists_le_bcdScaFullRun_eq_bcdScaFullIterates (p : NetworkNoiseAndSic d) (tSca : ℕ)
    (εSca ε : ℝ) (tMax : ℕ) (F0 : PrecoderMatrices d) (φ0 : Fin d.risElements → ℂ) :
    ∃ t ≤ tMax, bcdScaFullRun ch p tSca εSca tMax ε F0 φ0 =
      bcdScaFullIterates ch p tSca εSca F0 φ0 t := by
  induction tMax generalizing F0 φ0 with | zero => exact ⟨0, le_rfl, rfl⟩ | succ n ih =>
    rw [bcdScaFullRun_succ]; dsimp only; split_ifs
    · exact ⟨1, Nat.succ_le_succ (Nat.zero_le n), rfl⟩
    · obtain ⟨t, ht, he⟩ := ih _ _; refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
      rw [he]; clear he ht ih; induction t with | zero => rfl | succ k h => exact congrArg _ h

section FullBcdConvergence
variable {p : NetworkNoiseAndSic d} (hp : IsPhysicalNoiseAndSic p)
include hp
theorem isFeasible_bcdCcmFullIterates (τ : ℝ) (tCcm : ℕ) (εCcm : ℝ) {F0 : PrecoderMatrices d}
    (hF0 : IsFeasiblePrecoder p F0) {φ0 : Fin d.risElements → ℂ} (hφ0 : IsUnitModulusPhase φ0)
    (t : ℕ) : IsFeasiblePrecoder p (bcdCcmFullIterates ch p τ tCcm εCcm F0 φ0 t).1 ∧
      IsUnitModulusPhase (bcdCcmFullIterates ch p τ tCcm εCcm F0 φ0 t).2 := by
  induction t with | zero => exact ⟨hF0, hφ0⟩ | succ t ih =>
    rw [bcdCcmFullIterates_succ, bcdCcmFullStep_def]
    exact ⟨isFeasiblePrecoder_bcdTpcStep ch hp _ _ _,
      isUnitModulusPhase_bcdPhaseCcmRunStep ch p _ _ _ ih.2 τ tCcm εCcm⟩
theorem isFeasible_bcdScaFullIterates (tSca : ℕ) (εSca : ℝ) {F0 : PrecoderMatrices d}
    (hF0 : IsFeasiblePrecoder p F0) {φ0 : Fin d.risElements → ℂ} (hφ0 : IsUnitModulusPhase φ0)
    (t : ℕ) : IsFeasiblePrecoder p (bcdScaFullIterates ch p tSca εSca F0 φ0 t).1 ∧
      IsUnitModulusPhase (bcdScaFullIterates ch p tSca εSca F0 φ0 t).2 := by
  induction t with | zero => exact ⟨hF0, hφ0⟩ | succ t ih =>
    rw [bcdScaFullIterates_succ, bcdScaFullStep_def]
    exact ⟨isFeasiblePrecoder_bcdTpcStep ch hp _ _ _,
      isUnitModulusPhase_bcdPhaseScaRunStep ch p _ _ _ ih.2 tSca εSca⟩
theorem sumRate_bcdCcmFullStep_le {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (tCcm : ℕ) (εCcm : ℝ)
    {state : PrecoderMatrices d × (Fin d.risElements → ℂ)} (hF : IsFeasiblePrecoder p state.1)
    (hφ : IsUnitModulusPhase state.2) : sumRate ch p state.1 state.2 ≤ sumRate ch p
      (bcdCcmFullStep ch p τ tCcm εCcm state).1 (bcdCcmFullStep ch p τ tCcm εCcm state).2 := by
  rw [bcdCcmFullStep_def]; exact sumRate_bcdStep_le ch hp hF (fun F' U W φ ↦
    bcdPhaseCcmRunStep ch p F' U W φ τ tCcm εCcm) fun F' U _ hW ↦
      wmmseObjective_le_bcdPhaseCcmRunStep ch p F' U hW hτ₀ hτ₁ tCcm εCcm hφ
theorem sumRate_bcdScaFullStep_le (tSca : ℕ) (εSca : ℝ)
    {state : PrecoderMatrices d × (Fin d.risElements → ℂ)} (hF : IsFeasiblePrecoder p state.1)
    (hφ : IsUnitModulusPhase state.2) : sumRate ch p state.1 state.2 ≤ sumRate ch p
      (bcdScaFullStep ch p tSca εSca state).1 (bcdScaFullStep ch p tSca εSca state).2 := by
  rw [bcdScaFullStep_def]; exact sumRate_bcdStep_le ch hp hF (fun F' U W φ ↦
    bcdPhaseScaRunStep ch p F' U W φ tSca εSca) fun F' U _ hW ↦
      wmmseObjective_le_bcdPhaseScaRunStep ch p F' U hW hφ tSca εSca
theorem sumRate_bcdCcmFullIterates_monotone {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (tCcm : ℕ)
    (εCcm : ℝ) {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0)
    {φ0 : Fin d.risElements → ℂ} (hφ0 : IsUnitModulusPhase φ0) : Monotone (fun t ↦ sumRate ch p
      (bcdCcmFullIterates ch p τ tCcm εCcm F0 φ0 t).1
      (bcdCcmFullIterates ch p τ tCcm εCcm F0 φ0 t).2) :=
  monotone_nat_of_le_succ fun t ↦
    let hf := isFeasible_bcdCcmFullIterates ch hp τ tCcm εCcm hF0 hφ0 t
    sumRate_bcdCcmFullStep_le ch hp hτ₀ hτ₁ tCcm εCcm hf.1 hf.2
theorem sumRate_bcdScaFullIterates_monotone (tSca : ℕ) (εSca : ℝ) {F0 : PrecoderMatrices d}
    (hF0 : IsFeasiblePrecoder p F0) {φ0 : Fin d.risElements → ℂ} (hφ0 : IsUnitModulusPhase φ0) :
    Monotone (fun t ↦ sumRate ch p (bcdScaFullIterates ch p tSca εSca F0 φ0 t).1
      (bcdScaFullIterates ch p tSca εSca F0 φ0 t).2) :=
  monotone_nat_of_le_succ fun t ↦
    let hf := isFeasible_bcdScaFullIterates ch hp tSca εSca hF0 hφ0 t
    sumRate_bcdScaFullStep_le ch hp tSca εSca hf.1 hf.2
theorem tendsto_sumRate_bcdCcmFullIterates {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (tCcm : ℕ)
    (εCcm : ℝ) {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0)
    {φ0 : Fin d.risElements → ℂ} (hφ0 : IsUnitModulusPhase φ0) :
    ∃ Rlim : ℝ, Filter.Tendsto (fun t ↦ sumRate ch p
        (bcdCcmFullIterates ch p τ tCcm εCcm F0 φ0 t).1
        (bcdCcmFullIterates ch p τ tCcm εCcm F0 φ0 t).2) Filter.atTop (nhds Rlim) ∧
      ∀ Fstar φstar, IsOptimalSumRate ch p Fstar φstar → Rlim ≤ sumRate ch p Fstar φstar :=
  tendsto_sumRate_of_monotone_feasible ch hp _ (isFeasible_bcdCcmFullIterates ch hp τ tCcm εCcm
    hF0 hφ0) (sumRate_bcdCcmFullIterates_monotone ch hp hτ₀ hτ₁ tCcm εCcm hF0 hφ0)
theorem tendsto_sumRate_bcdScaFullIterates (tSca : ℕ) (εSca : ℝ) {F0 : PrecoderMatrices d}
    (hF0 : IsFeasiblePrecoder p F0) {φ0 : Fin d.risElements → ℂ} (hφ0 : IsUnitModulusPhase φ0) :
    ∃ Rlim : ℝ, Filter.Tendsto (fun t ↦ sumRate ch p
        (bcdScaFullIterates ch p tSca εSca F0 φ0 t).1
        (bcdScaFullIterates ch p tSca εSca F0 φ0 t).2) Filter.atTop (nhds Rlim) ∧
      ∀ Fstar φstar, IsOptimalSumRate ch p Fstar φstar → Rlim ≤ sumRate ch p Fstar φstar :=
  tendsto_sumRate_of_monotone_feasible ch hp _ (isFeasible_bcdScaFullIterates ch hp tSca εSca hF0
    hφ0) (sumRate_bcdScaFullIterates_monotone ch hp tSca εSca hF0 hφ0)
theorem isFeasible_bcdCcmFullRun (τ : ℝ) (tCcm : ℕ) (εCcm : ℝ) (tMax : ℕ) (ε : ℝ)
    {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0) {φ0 : Fin d.risElements → ℂ}
    (hφ0 : IsUnitModulusPhase φ0) :
    IsFeasiblePrecoder p (bcdCcmFullRun ch p τ tCcm εCcm tMax ε F0 φ0).1 ∧
      IsUnitModulusPhase (bcdCcmFullRun ch p τ tCcm εCcm tMax ε F0 φ0).2 :=
  let ⟨t, _, ht⟩ := exists_le_bcdCcmFullRun_eq_bcdCcmFullIterates ch p τ tCcm εCcm ε tMax F0 φ0
  ht ▸ isFeasible_bcdCcmFullIterates ch hp τ tCcm εCcm hF0 hφ0 t
theorem sumRate_le_bcdCcmFullRun {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (tCcm : ℕ) (εCcm : ℝ)
    (tMax : ℕ) (ε : ℝ) {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0)
    {φ0 : Fin d.risElements → ℂ} (hφ0 : IsUnitModulusPhase φ0) : sumRate ch p F0 φ0 ≤ sumRate ch
      p (bcdCcmFullRun ch p τ tCcm εCcm tMax ε F0 φ0).1
      (bcdCcmFullRun ch p τ tCcm εCcm tMax ε F0 φ0).2 :=
  let ⟨t, _, ht⟩ := exists_le_bcdCcmFullRun_eq_bcdCcmFullIterates ch p τ tCcm εCcm ε tMax F0 φ0
  ht ▸ sumRate_bcdCcmFullIterates_monotone ch hp hτ₀ hτ₁ tCcm εCcm hF0 hφ0 (Nat.zero_le t)
theorem isFeasible_bcdScaFullRun (tSca : ℕ) (εSca : ℝ) (tMax : ℕ) (ε : ℝ)
    {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0) {φ0 : Fin d.risElements → ℂ}
    (hφ0 : IsUnitModulusPhase φ0) :
    IsFeasiblePrecoder p (bcdScaFullRun ch p tSca εSca tMax ε F0 φ0).1 ∧
      IsUnitModulusPhase (bcdScaFullRun ch p tSca εSca tMax ε F0 φ0).2 :=
  let ⟨t, _, ht⟩ := exists_le_bcdScaFullRun_eq_bcdScaFullIterates ch p tSca εSca ε tMax F0 φ0
  ht ▸ isFeasible_bcdScaFullIterates ch hp tSca εSca hF0 hφ0 t
theorem sumRate_le_bcdScaFullRun (tSca : ℕ) (εSca : ℝ) (tMax : ℕ) (ε : ℝ)
    {F0 : PrecoderMatrices d} (hF0 : IsFeasiblePrecoder p F0) {φ0 : Fin d.risElements → ℂ}
    (hφ0 : IsUnitModulusPhase φ0) : sumRate ch p F0 φ0 ≤ sumRate ch p
      (bcdScaFullRun ch p tSca εSca tMax ε F0 φ0).1
      (bcdScaFullRun ch p tSca εSca tMax ε F0 φ0).2 :=
  let ⟨t, _, ht⟩ := exists_le_bcdScaFullRun_eq_bcdScaFullIterates ch p tSca εSca ε tMax F0 φ0
  ht ▸ sumRate_bcdScaFullIterates_monotone ch hp tSca εSca hF0 hφ0 (Nat.zero_le t)
end FullBcdConvergence
end OverallBcd

/-! ### 5. Section III/IV Joint Non-Vacuity Witness -/
section WitnessPosDefAndBcd

private lemma posSemidef_sum {α m : Type} (s : Finset α) (f : α → Matrix m m ℂ)
    (hf : ∀ a ∈ s, (f a).PosSemidef) : (∑ a ∈ s, f a).PosSemidef := by
  classical
  exact Finset.sum_induction f (·.PosSemidef) (fun _ _ ↦ Matrix.PosSemidef.add)
    Matrix.PosSemidef.zero hf
private lemma posSemidef_gram' {b r m : Type} [Fintype b] [Fintype r] [Finite m]
    (W : Matrix b b ℂ) (hW : W.PosDef) (U : Matrix b r ℂ) (H : Matrix r m ℂ) :
    (Hᴴ * Uᴴ * W * U * H).PosSemidef := by
  cases nonempty_fintype m
  rw [show Hᴴ * Uᴴ * W * U * H = (U * H)ᴴ * W * (U * H) by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
  exact hW.posSemidef.conjTranspose_mul_mul_same (U * H)
private lemma posDef_optDec_gram {n : ℕ} {H F V W : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.det ≠ 0) (hF : F.det ≠ 0) (hV : V.PosDef) (hW : W.PosDef) :
    let U := (H * F)ᴴ * ((H * F) * (H * F)ᴴ + V)⁻¹; (Hᴴ * Uᴴ * W * U * H).PosDef := by
  intro U
  have hJ : ((H * F) * (H * F)ᴴ + V).PosDef :=
    add_comm _ V ▸ hV.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose _)
  have hUH_det : (U * H).det ≠ 0 := by
    rw [show U * H = Fᴴ * Hᴴ * ((H * F) * (H * F)ᴴ + V)⁻¹ * H by
        dsimp [U]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc],
      Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
      Matrix.det_conjTranspose]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hF) (star_ne_zero.mpr hH))
      hJ.inv.det_pos.ne') hH
  rw [show Hᴴ * Uᴴ * W * U * H = (U * H)ᴴ * W * (U * H) by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]]
  exact hW.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hUH_det)))
private lemma witness_effChan_det_ne_zero (l k : Fin 2) :
    (effChanDlBs witnessChannels witnessPhase l 0 l).det ≠ 0 ∧
    (effChanBsUl witnessChannels witnessPhase l l k).det ≠ 0 := by
  have h4 := witnessPhase_eq
  have hg1 := witnessChannels_gDlRis l 0
  have hg2 := witnessChannels_gRisBs l
  have hg3 := witnessChannels_gBsRis l
  have hg4 := witnessChannels_gRisUl l k
  have hd1 := witnessChannels_hDlBs_self l 0
  have hd2 := witnessChannels_hBsUl_self l k
  refine ⟨by rw [effChanDlBs_def, risPhaseMatrix_def, hd1, hg1, hg2, h4, Matrix.det_fin_two]
             simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
             norm_num [Complex.ext_iff],
    by rw [effChanBsUl_def, risPhaseMatrix_def, hd2, hg3, hg4, h4, Matrix.det_fin_two]
       fin_cases k <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
         norm_num [Complex.ext_iff]⟩

/-- Strict positive-definiteness of `dlQuadMatrix` and `ulQuadMatrix` on the deployment witness,
yielding exact KKT-optimal closed-form dual precoders `bcdTpcStep = optPrecoderOfDual`. -/
theorem witness_quadMatrices_posDef :
    let U := optDecoders witnessChannels witnessNoiseAndSic witnessPrecoder witnessPhase
    let W := optWeights witnessChannels witnessNoiseAndSic witnessPrecoder witnessPhase U
    (∀ l, (dlQuadMatrix witnessChannels witnessNoiseAndSic witnessPhase U W l).PosDef) ∧
    (∀ l k, (ulQuadMatrix witnessChannels witnessPhase U W l k).PosDef) ∧
    ∃ (lamDl : Fin witnessDims.numCells → ℝ) (lamUl : ∀ l, Fin (witnessDims.ulUsers l) → ℝ),
      bcdTpcStep witnessChannels witnessNoiseAndSic witnessPhase U W =
        optPrecoderOfDual witnessChannels witnessNoiseAndSic witnessPhase U W lamDl lamUl ∧
      IsOptimalTpc witnessChannels witnessNoiseAndSic
        (optPrecoderOfDual witnessChannels witnessNoiseAndSic witnessPhase U W lamDl lamUl)
        witnessPhase U W := by
  intro U W; have hp := isPhysicalNoiseAndSic_witness
  have hW := isPosDefWeights_optWeights witnessChannels hp witnessPrecoder witnessPhase U
  obtain ⟨hWdl, hWul⟩ := (isPosDefWeights_iff W).mp hW
  have hFdet : (!![(1 / 2 : ℂ), 0; 0, (1 / 2 : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; norm_num
  have hDlPd : ∀ l, (dlQuadMatrix witnessChannels witnessNoiseAndSic witnessPhase U W l).PosDef :=
    fun l ↦ by
      rw [dlQuadMatrix_def]
      have hterm : ((effChanDlBs witnessChannels witnessPhase l 0 l)ᴴ * (U.dlDec l 0)ᴴ *
          W.dlWeight l 0 * U.dlDec l 0 *
          effChanDlBs witnessChannels witnessPhase l 0 l).PosDef := by
        have hF := witnessPrecoder_dlTpc l 0
        dsimp only [U]; rw [optDecoders_dlDec, optDlDec_def, hF]
        exact posDef_optDec_gram (witness_effChan_det_ne_zero l 0).1 hFdet
          (dlInterferenceCov_posDef witnessChannels hp witnessPrecoder witnessPhase l 0) (hWdl l 0)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (witnessDims.dlUsers l))),
        add_assoc, add_assoc]
      exact hterm.add_posSemidef ((posSemidef_sum _ _ fun _ _ ↦ posSemidef_gram' _ (hWdl _ _) _ _)
        |>.add ((posSemidef_sum _ _ fun _ _ ↦ posSemidef_sum _ _ fun _ _ ↦
          posSemidef_gram' _ (hWdl _ _) _ _).add (posSemidef_sum _ _ fun j _ ↦
          posSemidef_sum _ _ fun i _ ↦ (posSemidef_gram' _ (hWul j i) _ _).smul
            (Complex.zero_le_real.mpr (sicAttenuation_pos hp l j).le))))
  have hUlPd : ∀ l k, (ulQuadMatrix witnessChannels witnessPhase U W l k).PosDef := fun l k ↦ by
    rw [ulQuadMatrix_def]
    have hterm : ((effChanBsUl witnessChannels witnessPhase l l k)ᴴ * (U.ulDec l k)ᴴ *
        W.ulWeight l k * U.ulDec l k * effChanBsUl witnessChannels witnessPhase l l k).PosDef := by
      have hF := witnessPrecoder_ulTpc l k
      dsimp only [U]; rw [optDecoders_ulDec, optUlDec_def, hF]
      exact posDef_optDec_gram (witness_effChan_det_ne_zero l k).2 hFdet
        (ulInterferenceCov_posDef witnessChannels hp witnessPrecoder witnessPhase l k) (hWul l k)
    rw [add_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_assoc, add_assoc]
    exact hterm.add_posSemidef ((posSemidef_sum _ _ fun _ _ ↦ posSemidef_gram' _ (hWul _ _) _ _)
      |>.add ((posSemidef_sum _ _ fun _ _ ↦ posSemidef_sum _ _ fun _ _ ↦
        posSemidef_gram' _ (hWul _ _) _ _).add (posSemidef_sum _ _ fun _ _ ↦
        posSemidef_sum _ _ fun _ _ ↦ posSemidef_gram' _ (hWdl _ _) _ _)))
  obtain ⟨lamDl, lamUl, _, _, hEq⟩ :=
    bcdTpcStep_eq_optPrecoderOfDual witnessChannels hp witnessPhase U hW hDlPd hUlPd
  exact ⟨hDlPd, hUlPd, lamDl, lamUl, hEq,
    hEq ▸ isOptimalTpc_bcdTpcStep witnessChannels hp witnessPhase U W⟩

/-- Joint non-vacuity of BCD-CCM and BCD-SCA starting from `(witnessPrecoder, witnessPhase)`. -/
theorem witness_bcd_nonvacuity {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    (∀ t : ℕ, IsFeasiblePrecoder witnessNoiseAndSic (bcdCcmIterates witnessChannels
        witnessNoiseAndSic τ witnessPrecoder witnessPhase t).1 ∧
      IsUnitModulusPhase (bcdCcmIterates witnessChannels witnessNoiseAndSic τ
        witnessPrecoder witnessPhase t).2 ∧
      0 < sumRate witnessChannels witnessNoiseAndSic (bcdCcmIterates witnessChannels
        witnessNoiseAndSic τ witnessPrecoder witnessPhase t).1 (bcdCcmIterates witnessChannels
        witnessNoiseAndSic τ witnessPrecoder witnessPhase t).2) ∧
    Monotone (fun t ↦ sumRate witnessChannels witnessNoiseAndSic (bcdCcmIterates witnessChannels
      witnessNoiseAndSic τ witnessPrecoder witnessPhase t).1 (bcdCcmIterates witnessChannels
      witnessNoiseAndSic τ witnessPrecoder witnessPhase t).2) ∧
    (∀ t : ℕ, IsFeasiblePrecoder witnessNoiseAndSic (bcdScaIterates witnessChannels
        witnessNoiseAndSic witnessPrecoder witnessPhase t).1 ∧
      IsUnitModulusPhase (bcdScaIterates witnessChannels witnessNoiseAndSic
        witnessPrecoder witnessPhase t).2 ∧
      0 < sumRate witnessChannels witnessNoiseAndSic (bcdScaIterates witnessChannels
        witnessNoiseAndSic witnessPrecoder witnessPhase t).1 (bcdScaIterates witnessChannels
        witnessNoiseAndSic witnessPrecoder witnessPhase t).2) ∧
    Monotone (fun t ↦ sumRate witnessChannels witnessNoiseAndSic (bcdScaIterates witnessChannels
      witnessNoiseAndSic witnessPrecoder witnessPhase t).1 (bcdScaIterates witnessChannels
      witnessNoiseAndSic witnessPrecoder witnessPhase t).2) := by
  have hp := isPhysicalNoiseAndSic_witness
  have hF0 := isFeasiblePrecoder_witness; have hφ0 := isUnitModulusPhase_witness
  have hmonoC := sumRate_bcdCcmIterates_monotone witnessChannels hp hτ₀ hτ₁ hF0 hφ0
  have hmonoS := sumRate_bcdScaIterates_monotone witnessChannels hp hF0 hφ0
  refine ⟨fun t ↦ let hf := isFeasible_bcdCcmIterates witnessChannels hp τ hF0 hφ0 t
    ⟨hf.1, hf.2, lt_of_lt_of_le sumRate_witness_pos (hmonoC (Nat.zero_le t))⟩, hmonoC,
    fun t ↦ let hf := isFeasible_bcdScaIterates witnessChannels hp hF0 hφ0 t
    ⟨hf.1, hf.2, lt_of_lt_of_le sumRate_witness_pos (hmonoS (Nat.zero_le t))⟩, hmonoS⟩

end WitnessPosDefAndBcd
end Papers.arxiv_2305_01341
