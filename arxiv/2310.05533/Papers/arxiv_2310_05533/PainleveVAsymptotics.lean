module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger R Dullin, "The Lagrange top and the
   fifth Painlev\'e equation", arXiv:2310.05533 (v1), https://arxiv.org/abs/2310.05533v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05533.ConfluentHeun
public import Papers.arxiv_2310_05533.Equivalence
public import Papers.arxiv_2310_05533.LagrangeTop
public import Papers.arxiv_2310_05533.PainleveV

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Qualitative Asymptotic Regimes of Real $P_V$ Solutions ($\tau \to \pm\infty$)

Formalization of the qualitative asymptotic and special-solution analysis at the end of Section 6
(`PainleveLagrange.tex`, `arXiv:2310.05533v1`, lines 454–504) of
Holger R. Dullin, *"The Lagrange top and the fifth Painlevé equation"*, under standard Lean
axioms.

## Main declarations

- **Real Lagrange-top parameter cone ($\alpha \le 0, \beta \ge 0$, line 454)**:
  `realLagrange_pv_parameter_signs`, `exists_realLagrange_momenta_iff`.
- **Zero-momenta time-dependent pendulum limit ($p_+ = p_- = 0, \delta = 0$, lines 458–473)**:
  `IsTimeDepPendulumOn`, `isTrigPainleveVOn_zero_momenta_pendulum_iff`,
  `isTimeDepPendulumOn_zero_affine`, `isTimeDepPendulumOn_const_even_pi`,
  `isTimeDepPendulumOn_const_odd_pi`, `isTimeDepPendulumOn_const_iff`,
  `timeDepPendulumEnergy`, `hasDerivAt_timeDepPendulumEnergy`,
  `tendsto_timeDepPendulumEnergy_atBot_of_odd_pi`,
  `tendsto_timeDepPendulumEnergy_atBot_of_even_pi`.
- **Free-motion ($\tau \to -\infty$) great-circle limit on $S^3$ (lines 477–482)**:
  `hopfS3Point_z_coord`, `greatCircle_mem_sphere_and_deriv2`,
  `hasDerivAt_zPainleveVHam_along_sol`, `freeRoundTop_deriv_z_sq_eq`,
  `freeRoundTop_zPainleveV_deriv_sq_and_harmonic`, `isZPainleveVOn_free_const_zero_iff`,
  `isTrigPainleveVOn_free_const_pi_div_two_iff`, `sq_eq_sq_iff_euler_momenta_mul_eq_zero`,
  `free_const_zero_erratum_witness`.
- **Autonomous polar accessibility obstructions & monotone heteroclinic connection
  (lines 488–504)**:
  `autonomous_liminf_cos_eq_neg_one_imp_pPlus_eq_zero`,
  `autonomous_limsup_cos_eq_pos_one_imp_pMinus_eq_zero`,
  `autonomous_upright_approach_witness`, `connecting_zero_to_one_witness`.

## Source correspondence & errata

Matches lines 454–504 of Section 6 in `PainleveLagrange.tex`
(`arXiv:2310.05533v1`). In the free-motion limit $\tau \to -\infty$ (line 482), the
non-oscillating equatorial great circle $z \equiv 0$ ($\theta \equiv \pi / 2$) occurs iff
$p_+^2 = p_-^2$ (i.e. $p_\varphi p_\psi = 0$), rather than $p_+ p_- = 0$
(`free_const_zero_erratum_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2310_05533

open Set Filter Topology

private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} {s u : Set ℝ} (hu_sub : u ⊆ s)
    (hu_conn : IsPreconnected u) (hf : ∀ t ∈ s, HasDerivAt f 0 t) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ u) (ht₂ : t₂ ∈ u) : f t₁ = f t₂ := by
  have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ ↦ 0)
    (C := 0) (fun t ht ↦ (hf t (hu_sub ht)).hasDerivWithinAt) (fun _ _ ↦ by simp)
    (isPreconnected_iff_ordConnected.1 hu_conn).convex ht₂ ht₁
  simpa [sub_eq_zero] using hd

/-! ### Qualitative Regimes of Real $P_V$ Solutions for $\tau \to \pm\infty$ -/

section QualitativePainleveVRegimes

/-- **Real Lagrange-top $P_V$ parameter signs (line 454):** for real action momenta
$p_+, p_- \in \mathbb{R}$, $\alpha = -p_-^2 / 2 \le 0$ and $\beta = p_+^2 / 2 \ge 0$. -/
theorem realLagrange_pv_parameter_signs (pPlus pMinus : ℝ) :
    -pMinus ^ 2 / 2 ≤ 0 ∧ 0 ≤ pPlus ^ 2 / 2 :=
  ⟨by nlinarith [sq_nonneg pMinus], by positivity⟩

/-- Exact characterization of the real Lagrange-top $(\alpha, \beta)$ parameter cone:
$(\alpha, \beta) = (-p_-^2 / 2, p_+^2 / 2)$ for some $p_+, p_- \in \mathbb{R}$ iff
$\alpha \le 0$ and $\beta \ge 0$. -/
theorem exists_realLagrange_momenta_iff (α β : ℝ) :
    (∃ pPlus pMinus : ℝ, α = -pMinus ^ 2 / 2 ∧ β = pPlus ^ 2 / 2) ↔ α ≤ 0 ∧ 0 ≤ β := by
  constructor
  · rintro ⟨pPlus, pMinus, rfl, rfl⟩; exact realLagrange_pv_parameter_signs pPlus pMinus
  · rintro ⟨hα, hβ⟩
    refine ⟨Real.sqrt (2 * β), Real.sqrt (-2 * α), ?_, ?_⟩
    · rw [Real.sq_sqrt (by linarith)]; ring
    · rw [Real.sq_sqrt (by linarith)]; ring

/-- Classical $C^2$ solution predicate for the smooth time-dependent pendulum ODE
$\theta''(\tau) = -(\gamma / 2) e^\tau \sin\theta(\tau)$ ($p_+ = p_- = 0, \delta = 0$,
lines 458–473). -/
def IsTimeDepPendulumOn (γ : ℝ) (θ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 θ s ∧
    ∀ τ ∈ s, deriv (deriv θ) τ = -(γ / 2) * Real.exp τ * Real.sin (θ τ)

/-- Definitional expansion of `IsTimeDepPendulumOn`. -/
theorem isTimeDepPendulumOn_def (γ : ℝ) (θ : ℝ → ℝ) (s : Set ℝ) :
    IsTimeDepPendulumOn γ θ s = (IsOpen s ∧ ContDiffOn ℝ 2 θ s ∧
      ∀ τ ∈ s, deriv (deriv θ) τ = -(γ / 2) * Real.exp τ * Real.sin (θ τ)) := rfl

/-- Characterization of `IsTimeDepPendulumOn`. -/
@[simp, grind =]
theorem isTimeDepPendulumOn_iff {γ : ℝ} {θ : ℝ → ℝ} {s : Set ℝ} :
    IsTimeDepPendulumOn γ θ s ↔ IsOpen s ∧ ContDiffOn ℝ 2 θ s ∧
      ∀ τ ∈ s, deriv (deriv θ) τ = -(γ / 2) * Real.exp τ * Real.sin (θ τ) := Iff.rfl

/-- **Zero-momenta degenerate trigonometric $P_V$ $\leftrightarrow$ time-dependent pendulum:**
`IsTrigPainleveVOn 0 0 γ 0 θ s` is equivalent to `IsTimeDepPendulumOn γ θ s` away from
$\sin\theta(\tau) = 0$. -/
theorem isTrigPainleveVOn_zero_momenta_pendulum_iff {γ : ℝ} {θ : ℝ → ℝ} {s : Set ℝ} :
    IsTrigPainleveVOn 0 0 γ 0 θ s ↔
      IsTimeDepPendulumOn γ θ s ∧ ∀ τ ∈ s, Real.sin (θ τ) ≠ 0 := by
  have hsin_iff : ∀ y : ℝ, Real.sin (y / 2) ≠ 0 ∧ Real.cos (y / 2) ≠ 0 ↔ Real.sin y ≠ 0 := by
    intro y; rw [show Real.sin y = 2 * Real.sin (y / 2) * Real.cos (y / 2) by
      simpa [two_mul] using Real.sin_two_mul (y / 2)]
    simp [mul_eq_zero, not_or]
  have hrhs : ∀ τ y : ℝ, -V_trig_deriv 0 0 γ 0 τ y = -(γ / 2) * Real.exp τ * Real.sin y := by
    intro τ y; rw [V_trig_deriv_def]; ring
  simp only [isTrigPainleveVOn_iff, isTimeDepPendulumOn_iff, hsin_iff, hrhs]
  tauto

/-- Free pendulum limit ($\gamma = 0$, lines 461–462): $\theta(\tau) = \theta_0 + p_\theta \tau$
solves `IsTimeDepPendulumOn 0` on `ℝ` with constant slope $\theta'(\tau) = p_\theta$. -/
theorem isTimeDepPendulumOn_zero_affine (θ₀ pθ : ℝ) :
    IsTimeDepPendulumOn 0 (fun τ ↦ θ₀ + pθ * τ) Set.univ ∧
      ∀ τ : ℝ, deriv (fun u ↦ θ₀ + pθ * u) τ = pθ := by
  have hd1 : ∀ τ : ℝ, HasDerivAt (fun u : ℝ ↦ θ₀ + pθ * u) pθ τ := fun τ ↦ by
    simpa using ((hasDerivAt_id τ).const_mul pθ).const_add θ₀
  have hdeq : deriv (fun u ↦ θ₀ + pθ * u) = fun _ ↦ pθ := funext fun τ ↦ (hd1 τ).deriv
  refine ⟨⟨isOpen_univ, contDiff_const.add (contDiff_const.mul contDiff_id) |>.contDiffOn,
    fun τ _ ↦ by rw [hdeq, deriv_const]; ring⟩, fun τ ↦ (hd1 τ).deriv⟩

private lemma cos_two_int_mul_pi (n : ℤ) : Real.cos (2 * (n : ℝ) * Real.pi) = 1 := by
  have hp := Real.cos_periodic.int_mul n 0
  simpa [mul_comm, mul_left_comm, mul_assoc] using hp

private lemma sin_two_int_mul_pi (n : ℤ) : Real.sin (2 * (n : ℝ) * Real.pi) = 0 := by
  have hp := Real.sin_periodic.int_mul n 0
  simpa [mul_comm, mul_left_comm, mul_assoc] using hp

/-- Global equilibrium family $\theta \equiv 2 n \pi$ ($z = \cos(2 n \pi) = 1$, line 469). -/
theorem isTimeDepPendulumOn_const_even_pi (γ : ℝ) (n : ℤ) :
    IsTimeDepPendulumOn γ (fun _ ↦ 2 * (n : ℝ) * Real.pi) Set.univ ∧
      Real.cos (2 * (n : ℝ) * Real.pi) = 1 := by
  refine ⟨⟨isOpen_univ, contDiffOn_const, fun τ _ ↦ ?_⟩, cos_two_int_mul_pi n⟩
  simp [sin_two_int_mul_pi n]

/-- Global equilibrium family $\theta \equiv (2 n - 1) \pi$ ($z = \cos((2 n - 1)\pi) = -1$,
line 463). -/
theorem isTimeDepPendulumOn_const_odd_pi (γ : ℝ) (n : ℤ) :
    IsTimeDepPendulumOn γ (fun _ ↦ (2 * (n : ℝ) - 1) * Real.pi) Set.univ ∧
      Real.cos ((2 * (n : ℝ) - 1) * Real.pi) = -1 := by
  have hsub : (2 * (n : ℝ) - 1) * Real.pi = 2 * (n : ℝ) * Real.pi - Real.pi := by ring
  refine ⟨⟨isOpen_univ, contDiffOn_const, fun τ _ ↦ ?_⟩, ?_⟩
  · simp [hsub, Real.sin_sub_pi, sin_two_int_mul_pi n]
  · rw [hsub, Real.cos_sub_pi, cos_two_int_mul_pi n]

/-- Complete classification of constant equilibria of `IsTimeDepPendulumOn γ` when $\gamma \neq 0$:
$\theta \equiv c$ solves the pendulum ODE on a nonempty open set `s` iff $c = 2 n \pi$ or
$c = (2 n - 1) \pi$ for some $n \in \mathbb{Z}$. -/
theorem isTimeDepPendulumOn_const_iff {γ c : ℝ} {s : Set ℝ} (hs : IsOpen s) (hne : s.Nonempty)
    (hγ : γ ≠ 0) :
    IsTimeDepPendulumOn γ (fun _ ↦ c) s ↔
      (∃ n : ℤ, c = 2 * (n : ℝ) * Real.pi) ∨ (∃ n : ℤ, c = (2 * (n : ℝ) - 1) * Real.pi) := by
  constructor
  · intro h
    obtain ⟨τ₀, hτ₀⟩ := hne
    have hode := h.2.2 τ₀ hτ₀
    rw [deriv_const', deriv_const] at hode
    have hnz : -(γ / 2) * Real.exp τ₀ ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hγ two_ne_zero)) (Real.exp_ne_zero τ₀)
    have hsin0 : Real.sin c = 0 := (mul_eq_zero.mp hode.symm).resolve_left hnz
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
    rcases Int.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · left; refine ⟨n, ?_⟩; rw [← hk]; push_cast; ring
    · right; refine ⟨n + 1, ?_⟩; rw [← hk]; push_cast; ring
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨hs, contDiffOn_const, fun τ _ ↦
        (isTimeDepPendulumOn_const_even_pi γ n).1.2.2 τ (mem_univ τ)⟩
    · exact ⟨hs, contDiffOn_const, fun τ _ ↦
        (isTimeDepPendulumOn_const_odd_pi γ n).1.2.2 τ (mem_univ τ)⟩

/-- Time-dependent pendulum mechanical energy
$E(\tau, \theta, \theta') = \frac{1}{2} (\theta')^2 - \frac{\gamma}{2} e^\tau \cos\theta$. -/
noncomputable def timeDepPendulumEnergy (γ τ θ θ' : ℝ) : ℝ :=
  (1 / 2 : ℝ) * θ' ^ 2 - (γ / 2) * Real.exp τ * Real.cos θ

/-- Definitional expansion of `timeDepPendulumEnergy`. -/
theorem timeDepPendulumEnergy_def (γ τ θ θ' : ℝ) :
    timeDepPendulumEnergy γ τ θ θ' =
      (1 / 2 : ℝ) * θ' ^ 2 - (γ / 2) * Real.exp τ * Real.cos θ := rfl

/-- Evaluation formula for `timeDepPendulumEnergy`. -/
@[simp, grind =]
theorem timeDepPendulumEnergy_apply (γ τ θ θ' : ℝ) :
    timeDepPendulumEnergy γ τ θ θ' =
      (1 / 2 : ℝ) * θ' ^ 2 - (γ / 2) * Real.exp τ * Real.cos θ := rfl

/-- **Exact energy evolution rate of the time-dependent pendulum (lines 464–465):** along any
solution of `IsTimeDepPendulumOn γ θ s`,
$\frac{d}{d\tau}\bigl(\frac{1}{2}(\theta')^2 - \frac{\gamma}{2} e^\tau \cos\theta\bigr) =
-\frac{\gamma}{2} e^\tau \cos\theta$. -/
theorem hasDerivAt_timeDepPendulumEnergy {γ : ℝ} {θ : ℝ → ℝ} {s : Set ℝ}
    (h : IsTimeDepPendulumOn γ θ s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun u ↦ timeDepPendulumEnergy γ u (θ u) (deriv θ u))
      (-(γ / 2) * Real.exp τ * Real.cos (θ τ)) τ := by
  have hθ_d : HasDerivAt θ (deriv θ τ) τ :=
    ((h.1 |> fun hs ↦ h.2.1.contDiffAt (hs.mem_nhds hτ)).differentiableAt (by decide)).hasDerivAt
  have hθ_dd : HasDerivAt (deriv θ) (deriv (deriv θ) τ) τ :=
    (((h.2.1.deriv_of_isOpen h.1 (by decide)).contDiffAt
      (h.1.mem_nhds hτ)).differentiableAt one_ne_zero).hasDerivAt
  have hkin : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * deriv θ u ^ 2)
      (deriv θ τ * deriv (deriv θ) τ) τ :=
    ((hθ_dd.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hpot : HasDerivAt (fun u ↦ (γ / 2) * Real.exp u * Real.cos (θ u))
      ((γ / 2) * Real.exp τ * Real.cos (θ τ) -
        (γ / 2) * Real.exp τ * Real.sin (θ τ) * deriv θ τ) τ :=
    (((Real.hasDerivAt_exp τ).const_mul (γ / 2)).mul
      ((Real.hasDerivAt_cos (θ τ)).comp τ hθ_d)).congr_deriv (by simp; ring)
  refine (hkin.sub hpot).congr_deriv ?_
  rw [h.2.2 τ hτ]; ring

/-- Spiralling energy divergence to $-\infty$ at $\theta \to (2 n - 1) \pi$ ($\cos\theta \to -1$)
for the physical linear-inertia sign $\gamma < 0$ (e.g. $\gamma = -2 a g / b^2 < 0$ for
$a, g > 0$, lines 463–465). -/
theorem tendsto_timeDepPendulumEnergy_atBot_of_odd_pi {γ : ℝ} (hγ : γ < 0) (n : ℤ)
    {θ : ℝ → ℝ} (hθ : Filter.Tendsto θ Filter.atTop (𝓝 ((2 * (n : ℝ) - 1) * Real.pi)))
    (hdθ : Filter.Tendsto (deriv θ) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun τ ↦ timeDepPendulumEnergy γ τ (θ τ) (deriv θ τ))
        Filter.atTop Filter.atBot ∧
      Filter.Tendsto (fun τ ↦ -(γ / 2) * Real.exp τ * Real.cos (θ τ))
        Filter.atTop Filter.atBot := by
  have hcos : Filter.Tendsto (fun τ ↦ -(γ / 2) * Real.cos (θ τ)) Filter.atTop (𝓝 (γ / 2)) := by
    have hc := (Real.continuous_cos.continuousAt.tendsto.comp hθ).const_mul (-(γ / 2))
    rwa [(isTimeDepPendulumOn_const_odd_pi γ n).2, mul_neg_one, neg_neg] at hc
  have hrate : Filter.Tendsto (fun τ ↦ -(γ / 2) * Real.exp τ * Real.cos (θ τ))
      Filter.atTop Filter.atBot := by
    refine (hcos.neg_mul_atTop (by linarith : γ / 2 < 0) Real.tendsto_exp_atTop).congr
      fun τ ↦ by ring
  have hkin : Filter.Tendsto (fun τ ↦ (1 / 2 : ℝ) * deriv θ τ ^ 2) Filter.atTop (𝓝 0) := by
    simpa using (hdθ.pow 2).const_mul (1 / 2 : ℝ)
  exact ⟨(hkin.add_atBot hrate).congr fun τ ↦ by rw [timeDepPendulumEnergy_apply]; ring, hrate⟩

/-- Symmetric spiralling energy divergence to $-\infty$ at $\theta \to 2 n \pi$
($\cos\theta \to +1$) when $\gamma > 0$. -/
theorem tendsto_timeDepPendulumEnergy_atBot_of_even_pi {γ : ℝ} (hγ : 0 < γ) (n : ℤ)
    {θ : ℝ → ℝ} (hθ : Filter.Tendsto θ Filter.atTop (𝓝 (2 * (n : ℝ) * Real.pi)))
    (hdθ : Filter.Tendsto (deriv θ) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun τ ↦ timeDepPendulumEnergy γ τ (θ τ) (deriv θ τ))
        Filter.atTop Filter.atBot ∧
      Filter.Tendsto (fun τ ↦ -(γ / 2) * Real.exp τ * Real.cos (θ τ))
        Filter.atTop Filter.atBot := by
  have hcos : Filter.Tendsto (fun τ ↦ -(γ / 2) * Real.cos (θ τ)) Filter.atTop
      (𝓝 (-(γ / 2))) := by
    have hc := (Real.continuous_cos.continuousAt.tendsto.comp hθ).const_mul (-(γ / 2))
    rwa [cos_two_int_mul_pi n, mul_one] at hc
  have hrate : Filter.Tendsto (fun τ ↦ -(γ / 2) * Real.exp τ * Real.cos (θ τ))
      Filter.atTop Filter.atBot :=
    (hcos.neg_mul_atTop (by linarith : -(γ / 2) < 0) Real.tendsto_exp_atTop).congr fun τ ↦ by ring
  have hkin : Filter.Tendsto (fun τ ↦ (1 / 2 : ℝ) * deriv θ τ ^ 2) Filter.atTop (𝓝 0) := by
    simpa using (hdθ.pow 2).const_mul (1 / 2 : ℝ)
  exact ⟨(hkin.add_atBot hrate).congr fun τ ↦ by rw [timeDepPendulumEnergy_apply]; ring, hrate⟩

/-- **Hopf map height identity on $S^3$ (`hopfS3Point` & `unitQuatToSO3`, lines 477–480):**
for $q = \mathrm{hopfS3Point}(\theta, \varphi_+, \varphi_-) \in S^3$, the quadratic Hopf invariant
$q_0^2 + q_3^2 - q_1^2 - q_2^2$ and the $(2, 2)$ entry of `unitQuatToSO3 q` both equal
$z = \cos\theta$. -/
theorem hopfS3Point_z_coord (θ φPlus φMinus : ℝ) :
    let q := (hopfS3Point θ φPlus φMinus : EuclideanSpace ℝ (Fin 4))
    q 0 ^ 2 + q 3 ^ 2 - q 1 ^ 2 - q 2 ^ 2 = Real.cos θ ∧
      (unitQuatToSO3 (hopfS3Point θ φPlus φMinus) : Matrix (Fin 3) (Fin 3) ℝ) 2 2 =
        Real.cos θ := by
  intro q
  have hcos : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    simpa [two_mul] using (Real.cos_two_mul' (θ / 2)).symm
  have hq : q 0 ^ 2 + q 3 ^ 2 - q 1 ^ 2 - q 2 ^ 2 = Real.cos θ := by
    dsimp only [q]
    simp only [hopfS3Point_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination Real.cos (θ / 2) ^ 2 * Real.cos_sq_add_sin_sq (φPlus / 2) -
      Real.sin (θ / 2) ^ 2 * Real.cos_sq_add_sin_sq (φMinus / 2) + hcos
  refine ⟨hq, ?_⟩
  rw [unitQuatToSO3_apply]
  simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linarith [hq]

/-- **Great circles on $S^3 \subset \mathbb{R}^4$ (lines 477–479):** for orthonormal vectors
$u, v \in \mathbb{R}^4$ and angular frequency $\omega \in \mathbb{R}$,
$\gamma(\tau) = \cos(\omega \tau) u + \sin(\omega \tau) v$ lies on `Metric.sphere 0 1` and
satisfies the great-circle ODE $\gamma''(\tau) = -\omega^2 \gamma(\tau)$. -/
theorem greatCircle_mem_sphere_and_deriv2 {u v : EuclideanSpace ℝ (Fin 4)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) (ω : ℝ) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 4) :=
      fun τ ↦ Real.cos (ω * τ) • u + Real.sin (ω * τ) • v
    (∀ τ : ℝ, γ τ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      ∀ τ : ℝ, deriv (deriv γ) τ = -(ω ^ 2) • γ τ := by
  intro γ
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩
  · rw [mem_sphere_iff_norm, sub_zero]
    have hsq : ‖γ τ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [γ, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm u v, huv, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hu, hv,
        mul_one, sq_abs]
      linear_combination Real.cos_sq_add_sin_sq (ω * τ)
    nlinarith [norm_nonneg (γ τ)]
  · have hd1 : ∀ t : ℝ, HasDerivAt γ (-(ω * Real.sin (ω * t)) • u +
        (ω * Real.cos (ω * t)) • v) t := fun t ↦ by
      have hw : HasDerivAt (fun x : ℝ ↦ ω * x) ω t := by simpa using (hasDerivAt_id t).const_mul ω
      exact ((((Real.hasDerivAt_cos (ω * t)).comp t hw).smul_const u).add
        (((Real.hasDerivAt_sin (ω * t)).comp t hw).smul_const v)).congr_deriv (by module)
    have hdeq : deriv γ = fun t ↦ -(ω * Real.sin (ω * t)) • u + (ω * Real.cos (ω * t)) • v :=
      funext fun t ↦ (hd1 t).deriv
    have hd2 : HasDerivAt (deriv γ) (-(ω ^ 2) • γ τ) τ := by
      rw [hdeq]
      have hw : HasDerivAt (fun x : ℝ ↦ ω * x) ω τ := by simpa using (hasDerivAt_id τ).const_mul ω
      exact (((((Real.hasDerivAt_sin (ω * τ)).comp τ hw).const_mul ω).neg.smul_const u).add
        ((((Real.hasDerivAt_cos (ω * τ)).comp τ hw).const_mul ω).smul_const v)).congr_deriv
        (by dsimp only [γ]; module)
    exact hd2.deriv

/-- **Exact non-autonomous energy evolution rate along algebraic $P_V$ (lines 490–491):**
along any solution of `IsZPainleveVOn kInfSq kZeroSq γ δ z s` with canonical momentum
$p_z(\tau) = z'(\tau) / (1 - z(\tau)^2)$,
$\frac{d}{d\tau} H(\tau, z(\tau), p_z(\tau)) =
-\frac{1}{2} \gamma e^\tau z(\tau) - \frac{1}{2} \delta e^{2\tau} z(\tau)^2$. -/
theorem hasDerivAt_zPainleveVHam_along_sol {kInfSq kZeroSq γ δ : ℝ} {z : ℝ → ℝ} {s : Set ℝ}
    (hz : IsZPainleveVOn kInfSq kZeroSq γ δ z s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun u ↦ zPainleveVHam kInfSq kZeroSq γ δ u (z u) (deriv z u / (1 - z u ^ 2)))
      (-(1 / 2 : ℝ) * γ * Real.exp τ * z τ -
        (1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z τ ^ 2) τ := by
  have hz_ode := (isZPainleveVOn_iff_deriv_deriv_eq.mp hz).2.2.2 τ hτ
  have hz_d : ∀ u ∈ s, HasDerivAt z (deriv z u) u := fun u hu ↦
    ((hz.contDiffOn.contDiffAt (hz.isOpen.mem_nhds hu)).differentiableAt (by decide)).hasDerivAt
  have hz_dd : HasDerivAt (deriv z) (deriv (deriv z) τ) τ :=
    (((hz.contDiffOn.deriv_of_isOpen hz.isOpen (by decide)).contDiffAt
      (hz.isOpen.mem_nhds hτ)).differentiableAt one_ne_zero).hasDerivAt
  have hIoo := hz.mem_Ioo hτ
  have h1p : 1 + z τ ≠ 0 := by linarith [hIoo.1]
  have h1m : 1 - z τ ≠ 0 := by linarith [hIoo.2]
  have h1sq : 1 - z τ ^ 2 ≠ 0 := hz.one_sub_sq_ne_zero hτ
  have hev : (fun u ↦ zPainleveVHam kInfSq kZeroSq γ δ u (z u) (deriv z u / (1 - z u ^ 2))) =ᶠ[𝓝 τ]
      fun u ↦ (1 / 2 : ℝ) * (deriv z u ^ 2 / (1 - z u ^ 2) - 2 * kZeroSq / (1 + z u) -
        2 * kInfSq / (1 - z u)) - (1 / 2 : ℝ) * γ * Real.exp u * z u -
        (1 / 4 : ℝ) * δ * Real.exp (2 * u) * z u ^ 2 := by
    filter_upwards [hz.isOpen.mem_nhds hτ] with u hu
    have hne := hz.one_sub_sq_ne_zero hu
    rw [zPainleveVHam_def]; field_simp [hne]
  have hd_1sq : HasDerivAt (fun u ↦ 1 - z u ^ 2) (-2 * z τ * deriv z τ) τ :=
    ((hasDerivAt_const τ (1 : ℝ)).sub ((hz_d τ hτ).pow 2)).congr_deriv (by ring)
  have hd_kin : HasDerivAt (fun u ↦ deriv z u ^ 2 / (1 - z u ^ 2))
      ((2 * deriv z τ * deriv (deriv z) τ * (1 - z τ ^ 2) -
        deriv z τ ^ 2 * (-2 * z τ * deriv z τ)) / (1 - z τ ^ 2) ^ 2) τ :=
    ((hz_dd.pow 2).div hd_1sq h1sq).congr_deriv (by simp)
  have hd_p : HasDerivAt (fun u ↦ 2 * kZeroSq / (1 + z u))
      (-2 * kZeroSq * deriv z τ / (1 + z τ) ^ 2) τ :=
    ((hasDerivAt_const τ (2 * kZeroSq)).div
      ((hasDerivAt_const τ (1 : ℝ)).add (hz_d τ hτ)) h1p).congr_deriv (by simp)
  have hd_m : HasDerivAt (fun u ↦ 2 * kInfSq / (1 - z u))
      (2 * kInfSq * deriv z τ / (1 - z τ) ^ 2) τ :=
    ((hasDerivAt_const τ (2 * kInfSq)).div
      ((hasDerivAt_const τ (1 : ℝ)).sub (hz_d τ hτ)) h1m).congr_deriv (by simp)
  have hd_g : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * γ * Real.exp u * z u)
      ((1 / 2 : ℝ) * γ * Real.exp τ * z τ + (1 / 2 : ℝ) * γ * Real.exp τ * deriv z τ) τ :=
    (((Real.hasDerivAt_exp τ).const_mul ((1 / 2 : ℝ) * γ)).mul (hz_d τ hτ)).congr_deriv
      (by simp)
  have hd_d : HasDerivAt (fun u ↦ (1 / 4 : ℝ) * δ * Real.exp (2 * u) * z u ^ 2)
      ((1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z τ ^ 2 +
        (1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z τ * deriv z τ) τ :=
    ((((Real.hasDerivAt_exp (2 * τ)).comp τ
      ((hasDerivAt_id τ).const_mul 2)).const_mul ((1 / 4 : ℝ) * δ)).mul
      ((hz_d τ hτ).pow 2)).congr_deriv (by simp; ring)
  have hfull := ((((hd_kin.sub hd_p).sub hd_m).const_mul (1 / 2 : ℝ)).sub hd_g).sub hd_d
  refine (hfull.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hz_ode, zPainleveVRHS_def]
  field_simp [h1p, h1m, h1sq]; ring

/-- **Free round-top $(z')^2$ polynomial law along `IsLagrangeTopHamSolOn` (lines 477–480):**
for a trajectory of the free round top ($I_3 = I_1 \neq 0, U = 0$) on preconnected `s`,
$z(\tau) = \cos(q(I_1 \tau)_1)$ satisfies
$(z'(\tau))^2 = (2 I_1 E - (p_+ - p_-)^2)(1 - z^2) - (p_+ + p_- - z(p_+ - p_-))^2$. -/
theorem freeRoundTop_deriv_z_sq_eq {I₁ : ℝ} (hI₁ : I₁ ≠ 0) {q p : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hs_conn : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hsol : IsLagrangeTopHamSolOn (fun _ ↦ I₁) (fun _ ↦ I₁) (fun _ ↦ (0 : ℝ → ℝ)) q p s)
    {τ : ℝ} (hτ : I₁ * τ ∈ s) :
    let E := lagrangeTopRoundHam I₁ (0 : ℝ → ℝ) (q t₀ 1) (p t₀)
    let pPlus := (p t₀ 0 + p t₀ 2) / 2
    let pMinus := (p t₀ 0 - p t₀ 2) / 2
    let z : ℝ → ℝ := fun u ↦ Real.cos (q (I₁ * u) 1)
    deriv z τ ^ 2 =
      (2 * I₁ * E - (pPlus - pMinus) ^ 2) * (1 - z τ ^ 2) -
        (pPlus + pMinus - z τ * (pPlus - pMinus)) ^ 2 := by
  intro E pPlus pMinus z
  have hE_eq : lagrangeTopRoundHam I₁ (0 : ℝ → ℝ) (q (I₁ * τ) 1) (p (I₁ * τ)) = E := by
    dsimp only [E]
    rw [lagrangeTopRoundHam_eq_lagrangeTopHam, lagrangeTopRoundHam_eq_lagrangeTopHam]
    exact hsol.energy_const Subset.rfl hs_conn hτ ht₀
  have hp0 : p (I₁ * τ) 0 = pPlus + pMinus := by
    have hc := hsol.pPhi_const Subset.rfl hs_conn hτ ht₀
    dsimp only [pPlus, pMinus]; linarith
  have hp2 : p (I₁ * τ) 2 = pPlus - pMinus := by
    have hc := hsol.pPsi_const Subset.rfl hs_conn hτ ht₀
    dsimp only [pPlus, pMinus]; linarith
  have hdz : HasDerivAt z (-Real.sin (q (I₁ * τ) 1) * p (I₁ * τ) 1) τ := by
    refine (((Real.hasDerivAt_cos (q (I₁ * τ) 1)).comp τ ((hsol.hasDerivAt_theta hτ).comp τ
      ((hasDerivAt_id τ).const_mul I₁))).congr_deriv ?_)
    change -Real.sin (q (I₁ * τ) 1) * (p (I₁ * τ) 1 / I₁ * (I₁ * 1)) = _
    field_simp [hI₁]
  have hsin : Real.sin (q (I₁ * τ) 1) ≠ 0 := (hsol.2.1 (I₁ * τ) hτ).2.2
  have hs2 : Real.sin (q (I₁ * τ) 1) ^ 2 = 1 - z τ ^ 2 := by
    dsimp only [z]; linarith [Real.sin_sq_add_cos_sq (q (I₁ * τ) 1)]
  rw [hdz.deriv, ← hE_eq, lagrangeTopRoundHam_apply, hp0, hp2]
  simp only [Pi.zero_apply, add_zero]
  field_simp [hI₁, hsin]
  rw [show Real.sin (q (I₁ * τ) 1) ^ 4 = (Real.sin (q (I₁ * τ) 1) ^ 2) ^ 2 by ring, hs2]
  dsimp only [z]; ring

/-- **Free algebraic $P_V$ $(z')^2$ identity and harmonic-oscillator reduction:** along any
solution of `IsZPainleveVOn (-pMinus ^ 2) (-pPlus ^ 2) 0 0 z s` on preconnected `s`, energy $E$
is conserved, $(z')^2 = (2 E - (p_+ - p_-)^2)(1 - z^2) - (p_+ + p_- - z(p_+ - p_-))^2$, and
$z''(\tau) + 2 E z(\tau) = p_+^2 - p_-^2$. -/
theorem freeRoundTop_zPainleveV_deriv_sq_and_harmonic {pPlus pMinus : ℝ} {z : ℝ → ℝ} {s : Set ℝ}
    (hs_conn : IsPreconnected s) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ s)
    (hz : IsZPainleveVOn (-pMinus ^ 2) (-pPlus ^ 2) 0 0 z s) {τ : ℝ} (hτ : τ ∈ s) :
    let E := zPainleveVHam (-pMinus ^ 2) (-pPlus ^ 2) 0 0 τ₀ (z τ₀)
      (deriv z τ₀ / (1 - z τ₀ ^ 2))
    zPainleveVHam (-pMinus ^ 2) (-pPlus ^ 2) 0 0 τ (z τ) (deriv z τ / (1 - z τ ^ 2)) = E ∧
      deriv z τ ^ 2 = (2 * E - (pPlus - pMinus) ^ 2) * (1 - z τ ^ 2) -
        (pPlus + pMinus - z τ * (pPlus - pMinus)) ^ 2 ∧
      deriv (deriv z) τ + 2 * E * z τ = pPlus ^ 2 - pMinus ^ 2 := by
  intro E
  let Efn : ℝ → ℝ := fun u ↦ zPainleveVHam (-pMinus ^ 2) (-pPlus ^ 2) 0 0 u (z u)
    (deriv z u / (1 - z u ^ 2))
  have hEd : ∀ u ∈ s, HasDerivAt Efn 0 u := fun u hu ↦ by
    simpa using hasDerivAt_zPainleveVHam_along_sol hz hu
  have hE_eq : Efn τ = E :=
    const_of_hasDerivAt_zero Subset.rfl hs_conn hEd hτ hτ₀
  have hIoo := hz.mem_Ioo hτ
  have h1p : 1 + z τ ≠ 0 := by linarith [hIoo.1]
  have h1m : 1 - z τ ≠ 0 := by linarith [hIoo.2]
  have h1sq : 1 - z τ ^ 2 ≠ 0 := hz.one_sub_sq_ne_zero hτ
  have hsq : deriv z τ ^ 2 = (2 * E - (pPlus - pMinus) ^ 2) * (1 - z τ ^ 2) -
      (pPlus + pMinus - z τ * (pPlus - pMinus)) ^ 2 := by
    rw [← hE_eq]; dsimp only [Efn]; rw [zPainleveVHam_def]
    field_simp [h1p, h1m, h1sq]; ring
  have hode := (isZPainleveVOn_iff_deriv_deriv_eq.mp hz).2.2.2 τ hτ
  refine ⟨hE_eq, hsq, ?_⟩
  rw [hode, zPainleveVRHS_def, hsq]
  field_simp [h1p, h1m, h1sq]; ring

/-- **Non-oscillating equatorial free-motion characterization ($z \equiv 0$, lines 481–482):**
on a nonempty open set `s`, $z \equiv 0$ solves `IsZPainleveVOn (-pMinus ^ 2) (-pPlus ^ 2) 0 0`
iff $p_+^2 = p_-^2$. -/
theorem isZPainleveVOn_free_const_zero_iff {pPlus pMinus : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hne : s.Nonempty) :
    IsZPainleveVOn (-pMinus ^ 2) (-pPlus ^ 2) 0 0 (fun _ ↦ 0) s ↔ pPlus ^ 2 = pMinus ^ 2 := by
  rw [isZPainleveVOn_iff_deriv_deriv_eq]
  obtain ⟨τ₀, hτ₀⟩ := hne
  constructor
  · intro h
    have h0 := h.2.2.2 τ₀ hτ₀
    simp only [deriv_const', deriv_const, zPainleveVRHS_def] at h0
    linarith
  · intro heq
    refine ⟨hs, contDiffOn_const, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun τ _ ↦ ?_⟩
    simp only [deriv_const', deriv_const, zPainleveVRHS_def]; linarith

/-- Equatorial $\theta \equiv \pi / 2$ characterization for free trigonometric $P_V$:
$\theta \equiv \pi / 2$ solves `IsTrigPainleveVOn (-pMinus ^ 2) (-pPlus ^ 2) 0 0` on nonempty
open `s` iff $p_+^2 = p_-^2$. -/
theorem isTrigPainleveVOn_free_const_pi_div_two_iff {pPlus pMinus : ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hne : s.Nonempty) :
    IsTrigPainleveVOn (-pMinus ^ 2) (-pPlus ^ 2) 0 0 (fun _ ↦ Real.pi / 2) s ↔
      pPlus ^ 2 = pMinus ^ 2 := by
  rw [← isZPainleveVOn_cos_iff_isTrigPainleveVOn
    (fun _ _ ↦ ⟨by positivity, by linarith [Real.pi_pos]⟩)]
  simpa [Real.cos_pi_div_two] using isZPainleveVOn_free_const_zero_iff hs hne

/-- Equivalence between $p_+^2 = p_-^2$ and vanishing product $p_\varphi p_\psi = 0$ of the Euler
momenta $p_\varphi = p_+ + p_-$, $p_\psi = p_+ - p_-$. -/
theorem sq_eq_sq_iff_euler_momenta_mul_eq_zero (pPlus pMinus : ℝ) :
    pPlus ^ 2 = pMinus ^ 2 ↔ (pPlus + pMinus) * (pPlus - pMinus) = 0 :=
  ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- **Counterexample witness to the printed condition $p_+ p_- = 0$ (line 482):**
(1) for $p_+ = p_- = 1$, $p_+ p_- = 1 \neq 0$, yet $z \equiv 0$ solves free `IsZPainleveVOn` on
`ℝ` and lifts to the great circle $\tau \mapsto \mathrm{hopfS3Point}(\pi / 2, 2 \tau, 0)$ on $S^3$;
(2) for $p_+ = 1, p_- = 0$, $p_+ p_- = 0$, yet $z \equiv 0$ fails `IsZPainleveVOn` on `ℝ`. -/
theorem free_const_zero_erratum_witness :
    (1 : ℝ) * 1 ≠ 0 ∧
      IsZPainleveVOn (-(1 : ℝ) ^ 2) (-(1 : ℝ) ^ 2) 0 0 (fun _ ↦ 0) Set.univ ∧
      (∀ τ : ℝ, (unitQuatToSO3 (hopfS3Point (Real.pi / 2) (2 * τ) 0) :
        Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 0) ∧
      (1 : ℝ) * 0 = 0 ∧
      ¬ IsZPainleveVOn (-(0 : ℝ) ^ 2) (-(1 : ℝ) ^ 2) 0 0 (fun _ ↦ 0) Set.univ := by
  refine ⟨by norm_num,
    (isZPainleveVOn_free_const_zero_iff isOpen_univ univ_nonempty).mpr rfl,
    fun τ ↦ by rw [(hopfS3Point_z_coord (Real.pi / 2) (2 * τ) 0).2, Real.cos_pi_div_two],
    by norm_num, ?_⟩
  rw [isZPainleveVOn_free_const_zero_iff isOpen_univ univ_nonempty]; norm_num

/-- **Autonomous accessibility obstruction at $z = -1$ (lines 488–489):** for an autonomous
Lagrange top with $I_1 > 0$ and continuous potential $U$ on $[-1, 1]$, energy conservation forces
$p_+(t) = (p_\varphi(t) + p_\psi(t)) / 2 = 0$ whenever
$\liminf_{t \to +\infty} \cos\theta(t) = -1$. -/
theorem autonomous_liminf_cos_eq_neg_one_imp_pPlus_eq_zero {I₁ I₃ : ℝ} (hI₁ : 0 < I₁)
    {U : ℝ → ℝ} (hU : ContinuousOn U (Set.Icc (-1) 1)) {q p : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hs_conn : IsPreconnected s) (hs_top : ∀ᶠ t in Filter.atTop, t ∈ s)
    (hsol : IsLagrangeTopHamSolOn (fun _ ↦ I₁) (fun _ ↦ I₃) (fun _ ↦ U) q p s)
    (hliminf : Filter.liminf (fun t ↦ Real.cos (q t 1)) Filter.atTop = -1) :
    ∀ t ∈ s, (p t 0 + p t 2) / 2 = 0 := by
  intro t₀ ht₀
  set pPlus := (p t₀ 0 + p t₀ 2) / 2
  set pMinus := (p t₀ 0 - p t₀ 2) / 2
  set E := lagrangeTopHam I₁ I₃ U (q t₀ 1) (p t₀)
  obtain ⟨z₀, _, hUmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hU
  let K : ℝ := max (I₁ * (E - (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * (pPlus - pMinus) ^ 2 - U z₀)) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound : ∀ t ∈ s, pPlus ^ 2 ≤ K * (1 + Real.cos (q t 1)) := fun t ht ↦ by
    have hE_eq : lagrangeTopHam I₁ I₃ U (q t 1) (p t) = E :=
      hsol.energy_const Subset.rfl hs_conn ht ht₀
    have hp0 : (p t 0 + p t 2) / 2 = pPlus := by
      have h0 := hsol.pPhi_const Subset.rfl hs_conn ht ht₀
      have h2 := hsol.pPsi_const Subset.rfl hs_conn ht ht₀
      dsimp only [pPlus]; linarith
    have hp2 : (p t 0 - p t 2) / 2 = pMinus := by
      have h0 := hsol.pPhi_const Subset.rfl hs_conn ht ht₀
      have h2 := hsol.pPsi_const Subset.rfl hs_conn ht ht₀
      dsimp only [pMinus]; linarith
    have hsin : Real.sin (q t 1) ≠ 0 := (hsol.2.1 t ht).2.2
    have hhopf := lagrangeTopHopfHam_eq_lagrangeTopHam I₁ I₃ U hsin (p t)
    rw [hp0, hp2, hE_eq, lagrangeTopHopfHam_apply] at hhopf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hhopf
    have h1p : 2 * Real.cos (q t 1 / 2) ^ 2 = 1 + Real.cos (q t 1) := by
      have hc2 : Real.cos (q t 1) = Real.cos (q t 1 / 2) ^ 2 - Real.sin (q t 1 / 2) ^ 2 := by
        simpa [two_mul] using Real.cos_two_mul' (q t 1 / 2)
      linarith [Real.sin_sq_add_cos_sq (q t 1 / 2)]
    have hc_pos : 0 < 1 + Real.cos (q t 1) := by
      have hs2 : Real.sin (q t 1) ^ 2 = (1 + Real.cos (q t 1)) * (1 - Real.cos (q t 1)) := by
        linarith [Real.sin_sq_add_cos_sq (q t 1)]
      have h1m : 0 ≤ 1 - Real.cos (q t 1) := by linarith [Real.cos_le_one (q t 1)]
      nlinarith [sq_pos_of_ne_zero hsin]
    have hUz : U z₀ ≤ U (Real.cos (q t 1)) :=
      hUmin ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hnonneg : 0 ≤ p t 1 ^ 2 + pMinus ^ 2 / Real.sin (q t 1 / 2) ^ 2 := by positivity
    have hdiv : pPlus ^ 2 / (I₁ * (1 + Real.cos (q t 1))) ≤
        E - (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * (pPlus - pMinus) ^ 2 - U z₀ := by
      have hrew : (1 / (2 * I₁)) * (p t 1 ^ 2 + pPlus ^ 2 / Real.cos (q t 1 / 2) ^ 2 +
          pMinus ^ 2 / Real.sin (q t 1 / 2) ^ 2) =
          (1 / (2 * I₁)) * (p t 1 ^ 2 + pMinus ^ 2 / Real.sin (q t 1 / 2) ^ 2) +
            pPlus ^ 2 / (I₁ * (1 + Real.cos (q t 1))) := by
        rw [← h1p]; field_simp [hI₁.ne']; ring
      rw [hrew] at hhopf
      have hkin_nn : 0 ≤ (1 / (2 * I₁)) * (p t 1 ^ 2 + pMinus ^ 2 / Real.sin (q t 1 / 2) ^ 2) :=
        mul_nonneg (by positivity) hnonneg
      linarith
    have hmul := (div_le_iff₀ (mul_pos hI₁ hc_pos)).mp hdiv
    have hleK : I₁ * (E - (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * (pPlus - pMinus) ^ 2 - U z₀) ≤ K :=
      le_max_left _ _
    calc pPlus ^ 2
        ≤ (E - (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * (pPlus - pMinus) ^ 2 - U z₀) *
            (I₁ * (1 + Real.cos (q t 1))) := hmul
      _ = I₁ * (E - (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * (pPlus - pMinus) ^ 2 - U z₀) *
            (1 + Real.cos (q t 1)) := by ring
      _ ≤ K * (1 + Real.cos (q t 1)) := mul_le_mul_of_nonneg_right hleK hc_pos.le
  by_contra hp_ne
  have hδ : 0 < pPlus ^ 2 / (2 * K) := div_pos (sq_pos_of_ne_zero hp_ne) (by positivity)
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun t ↦ Real.cos (q t 1)) :=
    Filter.isCoboundedUnder_ge_of_le Filter.atTop (fun t ↦ Real.cos_le_one (q t 1))
  have hfreq := Filter.frequently_lt_of_liminf_lt hcobdd
    (show Filter.liminf (fun t ↦ Real.cos (q t 1)) Filter.atTop < -1 + pPlus ^ 2 / (2 * K) by
      linarith)
  obtain ⟨t, ht_lt, ht_mem⟩ := (hfreq.and_eventually hs_top).exists
  have hb := hbound t ht_mem
  have hlt_mul : K * (1 + Real.cos (q t 1)) < K * (pPlus ^ 2 / (2 * K)) :=
    mul_lt_mul_of_pos_left (by linarith) hK_pos
  have hhalf : K * (pPlus ^ 2 / (2 * K)) = pPlus ^ 2 / 2 := by field_simp [hK_pos.ne']
  linarith [sq_pos_of_ne_zero hp_ne]

/-- **Autonomous accessibility obstruction at $z = +1$ (lines 497–498):** for an autonomous
Lagrange top with $I_1 > 0$ and continuous potential $U$ on $[-1, 1]$, energy conservation forces
$p_-(t) = (p_\varphi(t) - p_\psi(t)) / 2 = 0$ whenever
$\limsup_{t \to +\infty} \cos\theta(t) = 1$. -/
theorem autonomous_limsup_cos_eq_pos_one_imp_pMinus_eq_zero {I₁ I₃ : ℝ} (hI₁ : 0 < I₁)
    {U : ℝ → ℝ} (hU : ContinuousOn U (Set.Icc (-1) 1)) {q p : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hs_conn : IsPreconnected s) (hs_top : ∀ᶠ t in Filter.atTop, t ∈ s)
    (hsol : IsLagrangeTopHamSolOn (fun _ ↦ I₁) (fun _ ↦ I₃) (fun _ ↦ U) q p s)
    (hlimsup : Filter.limsup (fun t ↦ Real.cos (q t 1)) Filter.atTop = 1) :
    ∀ t ∈ s, (p t 0 - p t 2) / 2 = 0 := by
  intro t₀ ht₀
  set pPlus := (p t₀ 0 + p t₀ 2) / 2
  set pMinus := (p t₀ 0 - p t₀ 2) / 2
  set E := lagrangeTopHam I₁ I₃ U (q t₀ 1) (p t₀)
  obtain ⟨z₀, _, hUmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hU
  let K : ℝ := max (I₁ * (E - (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * (pPlus - pMinus) ^ 2 - U z₀)) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound : ∀ t ∈ s, pMinus ^ 2 ≤ K * (1 - Real.cos (q t 1)) := fun t ht ↦ by
    have hE_eq : lagrangeTopHam I₁ I₃ U (q t 1) (p t) = E :=
      hsol.energy_const Subset.rfl hs_conn ht ht₀
    have hp0 : (p t 0 + p t 2) / 2 = pPlus := by
      have h0 := hsol.pPhi_const Subset.rfl hs_conn ht ht₀
      have h2 := hsol.pPsi_const Subset.rfl hs_conn ht ht₀
      dsimp only [pPlus]; linarith
    have hp2 : (p t 0 - p t 2) / 2 = pMinus := by
      have h0 := hsol.pPhi_const Subset.rfl hs_conn ht ht₀
      have h2 := hsol.pPsi_const Subset.rfl hs_conn ht ht₀
      dsimp only [pMinus]; linarith
    have hsin : Real.sin (q t 1) ≠ 0 := (hsol.2.1 t ht).2.2
    have hhopf := lagrangeTopHopfHam_eq_lagrangeTopHam I₁ I₃ U hsin (p t)
    rw [hp0, hp2, hE_eq, lagrangeTopHopfHam_apply] at hhopf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hhopf
    have h1m : 2 * Real.sin (q t 1 / 2) ^ 2 = 1 - Real.cos (q t 1) := by
      have hc2 : Real.cos (q t 1) = Real.cos (q t 1 / 2) ^ 2 - Real.sin (q t 1 / 2) ^ 2 := by
        simpa [two_mul] using Real.cos_two_mul' (q t 1 / 2)
      linarith [Real.sin_sq_add_cos_sq (q t 1 / 2)]
    have hs_pos : 0 < 1 - Real.cos (q t 1) := by
      have hs2 : Real.sin (q t 1) ^ 2 = (1 + Real.cos (q t 1)) * (1 - Real.cos (q t 1)) := by
        linarith [Real.sin_sq_add_cos_sq (q t 1)]
      have h1p : 0 ≤ 1 + Real.cos (q t 1) := by linarith [Real.neg_one_le_cos (q t 1)]
      nlinarith [sq_pos_of_ne_zero hsin]
    have hUz : U z₀ ≤ U (Real.cos (q t 1)) :=
      hUmin ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hnonneg : 0 ≤ p t 1 ^ 2 + pPlus ^ 2 / Real.cos (q t 1 / 2) ^ 2 := by positivity
    have hdiv : pMinus ^ 2 / (I₁ * (1 - Real.cos (q t 1))) ≤
        E - (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * (pPlus - pMinus) ^ 2 - U z₀ := by
      have hrew : (1 / (2 * I₁)) * (p t 1 ^ 2 + pPlus ^ 2 / Real.cos (q t 1 / 2) ^ 2 +
          pMinus ^ 2 / Real.sin (q t 1 / 2) ^ 2) =
          (1 / (2 * I₁)) * (p t 1 ^ 2 + pPlus ^ 2 / Real.cos (q t 1 / 2) ^ 2) +
            pMinus ^ 2 / (I₁ * (1 - Real.cos (q t 1))) := by
        rw [← h1m]; field_simp [hI₁.ne']
      rw [hrew] at hhopf
      have hkin_nn : 0 ≤ (1 / (2 * I₁)) * (p t 1 ^ 2 + pPlus ^ 2 / Real.cos (q t 1 / 2) ^ 2) :=
        mul_nonneg (by positivity) hnonneg
      linarith
    have hmul := (div_le_iff₀ (mul_pos hI₁ hs_pos)).mp hdiv
    have hleK : I₁ * (E - (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * (pPlus - pMinus) ^ 2 - U z₀) ≤ K :=
      le_max_left _ _
    calc pMinus ^ 2
        ≤ (E - (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * (pPlus - pMinus) ^ 2 - U z₀) *
            (I₁ * (1 - Real.cos (q t 1))) := hmul
      _ = I₁ * (E - (1 / 2 : ℝ) * (1 / I₃ - 1 / I₁) * (pPlus - pMinus) ^ 2 - U z₀) *
            (1 - Real.cos (q t 1)) := by ring
      _ ≤ K * (1 - Real.cos (q t 1)) := mul_le_mul_of_nonneg_right hleK hs_pos.le
  by_contra hm_ne
  have hδ : 0 < pMinus ^ 2 / (2 * K) := div_pos (sq_pos_of_ne_zero hm_ne) (by positivity)
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun t ↦ Real.cos (q t 1)) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun t ↦ Real.neg_one_le_cos (q t 1))
  have hfreq := Filter.frequently_lt_of_lt_limsup hcobdd
    (show 1 - pMinus ^ 2 / (2 * K) < Filter.limsup (fun t ↦ Real.cos (q t 1)) Filter.atTop by
      linarith)
  obtain ⟨t, ht_lt, ht_mem⟩ := (hfreq.and_eventually hs_top).exists
  have hb := hbound t ht_mem
  have hlt_mul : K * (1 - Real.cos (q t 1)) < K * (pMinus ^ 2 / (2 * K)) :=
    mul_lt_mul_of_pos_left (by linarith) hK_pos
  have hhalf : K * (pMinus ^ 2 / (2 * K)) = pMinus ^ 2 / 2 := by field_simp [hK_pos.ne']
  linarith [sq_pos_of_ne_zero hm_ne]

/-- **Autonomous stable-manifold approach to the upright top $z = 1$ from $z < 1$ (lines 497–499):**
for $p_- = p_+ = 0$ and downward gravity $U(z) = z$, $\theta(t) = 2 \arccos(\tanh t)$ on
$(0, \infty)$ solves `IsLagrangeTopHamSolOn` with $\cos\theta(t) < 1$ and
$\lim_{t \to +\infty} \cos\theta(t) = 1$. -/
theorem autonomous_upright_approach_witness {I₃ : ℝ} (hI₃ : I₃ ≠ 0) :
    let θ : ℝ → ℝ := fun t ↦ 2 * Real.arccos (Real.tanh t)
    let pθ : ℝ → ℝ := fun t ↦ -2 / Real.cosh t
    IsLagrangeTopHamSolOn (fun _ ↦ 1) (fun _ ↦ I₃) (fun _ ↦ harmonicPotential 1 0)
        (fun t ↦ ![0, θ t, 0]) (fun t ↦ ![0, pθ t, 0]) (Set.Ioi 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), Real.cos (θ t) < 1) ∧
      Filter.Tendsto (fun t ↦ Real.cos (θ t)) Filter.atTop (𝓝 1) := by
  intro θ pθ
  have htanh_Ioo : ∀ t > (0 : ℝ), Real.tanh t ∈ Set.Ioo (0 : ℝ) 1 := fun t ht ↦ by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc := Real.cosh_pos t
    have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hsq : Real.sinh t ^ 2 < Real.cosh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
    have hlt : Real.sinh t < Real.cosh t := by
      nlinarith [sq_nonneg (Real.cosh t - Real.sinh t)]
    exact ⟨div_pos hs hc, (div_lt_one hc).mpr hlt⟩
  have hcos_eq : ∀ t > (0 : ℝ), Real.cos (θ t) = 2 * Real.tanh t ^ 2 - 1 := fun t ht ↦ by
    have hI := htanh_Ioo t ht
    dsimp only [θ]
    rw [Real.cos_two_mul, Real.cos_arccos (by linarith [hI.1]) hI.2.le]
  have hsin_eq : ∀ t > (0 : ℝ), Real.sin (θ t) = 2 * Real.tanh t / Real.cosh t := fun t ht ↦ by
    have hI := htanh_Ioo t ht
    have hsech : Real.sqrt (1 - Real.tanh t ^ 2) = 1 / Real.cosh t := by
      have h1 : 1 - Real.tanh t ^ 2 = (1 / Real.cosh t) ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos t).ne']
        exact Real.cosh_sq_sub_sinh_sq t
      rw [h1, Real.sqrt_sq (by positivity)]
    dsimp only [θ]
    rw [Real.sin_two_mul, Real.sin_arccos, Real.cos_arccos (by linarith [hI.1]) hI.2.le, hsech]
    ring
  have htanh_d : ∀ t : ℝ, HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := fun t ↦ by
    refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t)
      (Real.cosh_pos t).ne').congr_of_eventuallyEq
      (Eventually.of_forall Real.tanh_eq_sinh_div_cosh) |>.congr_deriv ?_
    simp only [← sq, Real.cosh_sq_sub_sinh_sq t]
  have hsol : IsLagrangeTopHamSolOn (fun _ ↦ 1) (fun _ ↦ I₃) (fun _ ↦ harmonicPotential 1 0)
      (fun t ↦ ![0, θ t, 0]) (fun t ↦ ![0, pθ t, 0]) (Set.Ioi 0) := by
    rw [isLagrangeTopHamSolOn_iff_coords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine ⟨isOpen_Ioi, fun t ht ↦ ⟨one_ne_zero, hI₃, ?_⟩,
      fun t _ ↦ (hasDerivAt_harmonicPotential 1 0 _).differentiableAt, fun t ht ↦ ?_⟩
    · rw [hsin_eq t ht]; exact div_ne_zero (mul_ne_zero two_ne_zero (htanh_Ioo t ht).1.ne')
        (Real.cosh_pos t).ne'
    · have hI := htanh_Ioo t ht
      have hsech : Real.sqrt (1 - Real.tanh t ^ 2) = 1 / Real.cosh t := by
        have h1 : 1 - Real.tanh t ^ 2 = (1 / Real.cosh t) ^ 2 := by
          rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos t).ne']
          exact Real.cosh_sq_sub_sinh_sq t
        rw [h1, Real.sqrt_sq (by positivity)]
      have hdθ : HasDerivAt θ (pθ t / 1) t := by
        refine (((Real.hasDerivAt_arccos (by linarith [hI.1]) (by linarith [hI.2])).comp t
          (htanh_d t)).const_mul 2).congr_deriv ?_
        rw [hsech]; dsimp only [pθ]; field_simp [(Real.cosh_pos t).ne']
      have hdpθ : HasDerivAt pθ
          (-deriv (lagrangeTopEffPot 1 I₃ (harmonicPotential 1 0) 0 0) (θ t)) t := by
        rw [funext (lagrangeTopEffPot_zero_zero 1 I₃ (harmonicPotential 1 0)),
          show (fun x ↦ harmonicPotential 1 0 (Real.cos x)) = Real.cos by
            ext x; simp [harmonicPotential_apply],
          (Real.hasDerivAt_cos (θ t)).deriv, hsin_eq t ht]
        refine ((hasDerivAt_const t (-2 : ℝ)).div (Real.hasDerivAt_cosh t)
          (Real.cosh_pos t).ne').congr_deriv ?_
        rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos t).ne']; ring
      refine ⟨?_, hdθ, ?_, hasDerivAt_const t 0, hdpθ, hasDerivAt_const t 0⟩
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simpa using hasDerivAt_const t (0 : ℝ)
  refine ⟨hsol, fun t ht ↦ ?_, ?_⟩
  · rw [hcos_eq t ht]; have hI := htanh_Ioo t ht; nlinarith [hI.1, hI.2]
  · have htanh_top : Filter.Tendsto Real.tanh Filter.atTop (𝓝 1) := by
      have heq : Real.tanh = fun t : ℝ ↦ (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)) := by
        ext t
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
          show -2 * t = -t + -t by ring, Real.exp_add,
          show Real.exp (-t) = (Real.exp t)⁻¹ from Real.exp_neg t]
        field_simp [Real.exp_ne_zero t]
      rw [heq]
      have hexp0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
      have htop : Filter.Tendsto (fun t : ℝ ↦ (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)))
          Filter.atTop (𝓝 ((1 - 0) / (1 + 0))) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add hexp0) (by norm_num)
      rwa [show ((1 : ℝ) - 0) / (1 + 0) = 1 by norm_num] at htop
    have hlim : Filter.Tendsto (fun t ↦ 2 * Real.tanh t ^ 2 - 1) Filter.atTop (𝓝 (2 * 1 ^ 2 - 1)) :=
      ((htanh_top.pow 2).const_mul 2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rw [show (2 : ℝ) * 1 ^ 2 - 1 = 1 by norm_num] at hlim
    exact hlim.congr' (by filter_upwards [Ioi_mem_atTop 0] with t ht; exact (hcos_eq t ht).symm)

/-- **Monotone oscillation-free connection from $z = 0$ ($\tau = -\infty$) to $z = 1$
($\tau = +\infty$) (lines 502–504):** $z(\tau) = \tanh(e^\tau)$ solves `IsZPainleveVOn 0 0 2 (-2)`
on `ℝ`, is strictly increasing (zero oscillations), and satisfies
$\lim_{\tau \to -\infty} z(\tau) = 0$ and $\lim_{\tau \to +\infty} z(\tau) = 1$. -/
theorem connecting_zero_to_one_witness :
    let z : ℝ → ℝ := fun τ ↦ Real.tanh (Real.exp τ)
    IsZPainleveVOn 0 0 2 (-2) z Set.univ ∧
      StrictMono z ∧
      Filter.Tendsto z Filter.atBot (𝓝 0) ∧
      Filter.Tendsto z Filter.atTop (𝓝 1) := by
  intro z
  have hstrict_tanh : StrictMono Real.tanh := by
    refine strictMono_of_deriv_pos fun x ↦ ?_
    have hid := Real.cosh_sq_sub_sinh_sq x
    have hd : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
      refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
        (Real.cosh_pos x).ne').congr_of_eventuallyEq
        (Eventually.of_forall Real.tanh_eq_sinh_div_cosh) |>.congr_deriv ?_
      simp only [sq] at hid; rw [hid]
    rw [hd.deriv]; positivity
  have htanh_cont0 : ContinuousAt Real.tanh 0 := by
    rw [funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.continuousAt.div Real.continuous_cosh.continuousAt
      (Real.cosh_pos 0).ne'
  have htanh_top : Filter.Tendsto Real.tanh Filter.atTop (𝓝 1) := by
    have heq : Real.tanh = fun t : ℝ ↦ (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)) := by
      ext t
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
        show -2 * t = -t + -t by ring, Real.exp_add,
        show Real.exp (-t) = (Real.exp t)⁻¹ from Real.exp_neg t]
      field_simp [Real.exp_ne_zero t]
    rw [heq]
    have hexp0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have htop : Filter.Tendsto (fun t : ℝ ↦ (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)))
        Filter.atTop (𝓝 ((1 - 0) / (1 + 0))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hexp0) (by norm_num)
    rwa [show ((1 : ℝ) - 0) / (1 + 0) = 1 by norm_num] at htop
  have hbot : Filter.Tendsto z Filter.atBot (𝓝 (Real.tanh 0)) :=
    htanh_cont0.tendsto.comp Real.tendsto_exp_atBot
  rw [Real.tanh_zero] at hbot
  exact ⟨zPainleveV_tanh_exp_witness, hstrict_tanh.comp Real.exp_strictMono, hbot,
    htanh_top.comp Real.tendsto_exp_atTop⟩

end QualitativePainleveVRegimes

end Papers.arxiv_2310_05533
