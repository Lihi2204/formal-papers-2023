module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, Fredrik Ohlsson,
Xingjian Zhou, Ruth E. Baker, "Construction of integrable generalised travelling wave models and
analytical solutions using Lie symmetries", arXiv:2310.08296 (v2),
https://arxiv.org/abs/2310.08296. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_08296.DifferentialInvariants
public import Papers.arxiv_2310_08296.TravellingWaveReduction

/-!
# The Integrable Autonomous Second-Order ODE Class and Oscillatory Specialization

This module formalizes the autonomous integrable second-order ODE class invariant under the
two-dimensional Lie algebra $\mathcal{L} = \mathrm{Span}\{X_z, X_G\}$
(`eq:general_class_autonomous`), its bridge to Gungor's fibre-preserving operator
`fibrePreservingClassLHS`, its specialization to the Liénard-type oscillatory model
$F_{zG}(r_1) = k_1 + k_2 r_1$, and its linearised symmetry invariance under $X_z^{(2)}$ and
$X_G^{(2)}$ from Section 3.1 (lines 220–235) of Borgqvist, Ohlsson, Zhou, and Baker
(`arXiv:2310.08296v2`).

## Main declarations

* `Papers.«arxiv-2310.08296».autonomousClassLHS`,
  `Papers.«arxiv-2310.08296».autonomousClassRHS`,
  `Papers.«arxiv-2310.08296».SatisfiesAutonomousClassAt`,
  `Papers.«arxiv-2310.08296».SatisfiesAutonomousClass`: the autonomous second-order ODE class
  $u'' + \frac{2 + Kp}{K}u' + \frac{1 + Kp}{K^2}u = u^{2Kp + 1}F_{zG}(r_1(u, u'))$ and its
  equivalence with $w(u, u', u'') = F_{zG}(r_1(u, u'))$ for $u > 0$.
* `Papers.«arxiv-2310.08296».fibrePreservingClassLHS_generalised`: equality of
  `fibrePreservingClassLHS` for $\xi(z) = -K\exp(pz)$, $f(z) = \exp(pz)$ with
  `autonomousClassLHS K p`.
* `Papers.«arxiv-2310.08296».oscillatoryModelF`,
  `Papers.«arxiv-2310.08296».autonomousClassRHS_oscillatoryModelF`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClassAt_oscillatoryModelF_iff_travellingWaveODE`:
  recovery of the Liénard-type oscillatory ODE class of Chandrasekar, Pandey, Senthilvelan, and
  Lakshmanan as a travelling-wave ODE.
* `Papers.«arxiv-2310.08296».prolongation2_autonomousClass_eq_zero_translation`,
  `Papers.«arxiv-2310.08296».prolongation2_autonomousClass_eq_zero_generalised`: linearised symmetry
  invariance of $w - F_{zG}(r_1)$ under both $X_z^{(2)}$ and $X_G^{(2)}$.

## Source correspondence

* Section 3.1, Eq. `eq:general_class_autonomous`:
  `Papers.«arxiv-2310.08296».autonomousClassLHS`,
  `Papers.«arxiv-2310.08296».autonomousClassRHS`,
  `Papers.«arxiv-2310.08296».SatisfiesAutonomousClassAt`,
  `Papers.«arxiv-2310.08296».SatisfiesAutonomousClass`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClassAt_iff_invariantW_eq`,
  `Papers.«arxiv-2310.08296».prolongation2_autonomousClass_eq_zero_translation`,
  `Papers.«arxiv-2310.08296».prolongation2_autonomousClass_eq_zero_generalised`.
* Section 3.1 (line 235, oscillatory models $F_{zG}(r_1) = k_1 + k_2 r_1$):
  `Papers.«arxiv-2310.08296».oscillatoryModelF`,
  `Papers.«arxiv-2310.08296».autonomousClassRHS_oscillatoryModelF`,
  `Papers.«arxiv-2310.08296».satisfiesAutonomousClassAt_oscillatoryModelF_iff_travellingWaveODE`.
-/

public section

namespace Papers.arxiv_2310_08296

private lemma hasDerivAt_exp_const_mul'' (p z : ℝ) :
    HasDerivAt (fun z' ↦ Real.exp (p * z')) (p * Real.exp (p * z)) z := by
  have hlin : HasDerivAt (fun z' ↦ p * z') p z := by
    simpa using (hasDerivAt_id z).const_mul p
  have hexp := hlin.exp
  rw [mul_comm] at hexp
  exact hexp

private lemma deriv_exp_const_mul'' (p z : ℝ) :
    deriv (fun z' ↦ Real.exp (p * z')) z = p * Real.exp (p * z) :=
  (hasDerivAt_exp_const_mul'' p z).deriv

/-- Left-hand side $u_{zz} + \frac{2 + Kp}{K}u_z + \frac{1 + Kp}{K^2}u$ of the integrable
autonomous second-order ODE class invariant under $\mathcal{L} = \mathrm{Span}\{X_z, X_G\}$. -/
noncomputable def autonomousClassLHS (K p u uz uzz : ℝ) : ℝ :=
  uzz + ((2 + K * p) / K) * uz + ((1 + K * p) / K ^ 2) * u

theorem autonomousClassLHS_def (K p u uz uzz : ℝ) :
    autonomousClassLHS K p u uz uzz =
      uzz + ((2 + K * p) / K) * uz + ((1 + K * p) / K ^ 2) * u := by rfl

/-- Specializing Gungor's fibre-preserving second-order ODE operator `fibrePreservingClassLHS` to
$\xi(z) = -K\exp(pz)$ and $f(z) = \exp(pz)$ recovers `autonomousClassLHS K p` for every
$K \neq 0$. -/
theorem fibrePreservingClassLHS_generalised {K : ℝ} (p z u uz uzz : ℝ) (hK : K ≠ 0) :
    fibrePreservingClassLHS (generalisedXi K p) (fun z' ↦ Real.exp (p * z')) z u uz uzz =
      autonomousClassLHS K p u uz uzz := by
  rw [fibrePreservingClassLHS_def, autonomousClassLHS_def, deriv_generalisedXi,
    deriv_exp_const_mul'', generalisedXi_def]
  have hexp : Real.exp (p * z) ≠ 0 := Real.exp_ne_zero _
  field_simp
  ring

/-- Right-hand side $u^{2Kp + 1} F_{zG}\left(\frac{1}{u^{Kp}}\left(\frac{u_z}{u} +
\frac{1}{K}\right)\right)$ of the integrable autonomous second-order ODE class invariant under
$\mathcal{L} = \mathrm{Span}\{X_z, X_G\}$. -/
noncomputable def autonomousClassRHS (K p : ℝ) (F_zG : ℝ → ℝ) (u uz : ℝ) : ℝ :=
  u ^ (2 * K * p + 1) * F_zG (invariantR1 K p u uz)

theorem autonomousClassRHS_def (K p : ℝ) (F_zG : ℝ → ℝ) (u uz : ℝ) :
    autonomousClassRHS K p F_zG u uz =
      u ^ (2 * K * p + 1) * F_zG (invariantR1 K p u uz) := by rfl

/-- The second-order differential invariant $w$ is the ratio of `autonomousClassLHS` to
$u^{2Kp + 1}$. -/
theorem invariantW_eq_div_autonomousClassLHS (K p u uz uzz : ℝ) :
    invariantW K p u uz uzz =
      (1 / u ^ (2 * K * p + 1)) * autonomousClassLHS K p u uz uzz := by
  rw [invariantW_def, autonomousClassLHS_def]

/-- Pointwise satisfaction at $z \in \mathbb{R}$ of the general autonomous second-order ODE
$u''(z) + \frac{2 + Kp}{K}u'(z) + \frac{1 + Kp}{K^2}u(z) = u(z)^{2Kp + 1} F_{zG}(r_1(u(z), u'(z)))$
invariant under $\mathcal{L} = \mathrm{Span}\{X_z, X_G\}$. -/
def SatisfiesAutonomousClassAt (K p : ℝ) (F_zG : ℝ → ℝ) (u : ℝ → ℝ) (z : ℝ) : Prop :=
  autonomousClassLHS K p (u z) (deriv u z) (deriv (deriv u) z) =
    autonomousClassRHS K p F_zG (u z) (deriv u z)

theorem satisfiesAutonomousClassAt_def (K p : ℝ) (F_zG : ℝ → ℝ) (u : ℝ → ℝ) (z : ℝ) :
    SatisfiesAutonomousClassAt K p F_zG u z =
      (autonomousClassLHS K p (u z) (deriv u z) (deriv (deriv u) z) =
        autonomousClassRHS K p F_zG (u z) (deriv u z)) := by rfl

@[simp, grind =]
theorem satisfiesAutonomousClassAt_iff (K p : ℝ) (F_zG : ℝ → ℝ) (u : ℝ → ℝ) (z : ℝ) :
    SatisfiesAutonomousClassAt K p F_zG u z ↔
      autonomousClassLHS K p (u z) (deriv u z) (deriv (deriv u) z) =
        autonomousClassRHS K p F_zG (u z) (deriv u z) := by rfl

/-- Satisfaction on a domain $S \subseteq \mathbb{R}$ of the general autonomous second-order ODE
class invariant under $\mathcal{L} = \mathrm{Span}\{X_z, X_G\}$. -/
def SatisfiesAutonomousClass (K p : ℝ) (F_zG : ℝ → ℝ) (u : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ z ∈ S, SatisfiesAutonomousClassAt K p F_zG u z

theorem satisfiesAutonomousClass_def (K p : ℝ) (F_zG : ℝ → ℝ) (u : ℝ → ℝ) (S : Set ℝ) :
    SatisfiesAutonomousClass K p F_zG u S =
      (∀ z ∈ S, SatisfiesAutonomousClassAt K p F_zG u z) := by rfl

@[simp, grind =]
theorem satisfiesAutonomousClass_iff (K p : ℝ) (F_zG : ℝ → ℝ) (u : ℝ → ℝ) (S : Set ℝ) :
    SatisfiesAutonomousClass K p F_zG u S ↔
      ∀ z ∈ S, SatisfiesAutonomousClassAt K p F_zG u z := by rfl

/-- For a positive solution value $u(z) > 0$, the autonomous second-order ODE
`SatisfiesAutonomousClassAt K p F_zG u z` is equivalent to the differential-invariant equation
$w(u(z), u'(z), u''(z)) = F_{zG}(r_1(u(z), u'(z)))$. -/
theorem satisfiesAutonomousClassAt_iff_invariantW_eq {K p : ℝ} (F_zG : ℝ → ℝ) (u : ℝ → ℝ)
    (z : ℝ) (hu : 0 < u z) :
    SatisfiesAutonomousClassAt K p F_zG u z ↔
      invariantW K p (u z) (deriv u z) (deriv (deriv u) z) =
        F_zG (invariantR1 K p (u z) (deriv u z)) := by
  have hrpow : u z ^ (2 * K * p + 1) ≠ 0 := (Real.rpow_pos_of_pos hu (2 * K * p + 1)).ne'
  rw [satisfiesAutonomousClassAt_iff, invariantW_eq_div_autonomousClassLHS,
    autonomousClassRHS_def]
  constructor
  · intro h
    rw [h]
    field_simp
  · intro h
    rw [← h]
    field_simp

/-- The affine profile function $F_{zG}(r_1) = k_1 + k_2 r_1$ recovering the Liénard-type
oscillatory second-order ODE class of Chandrasekar, Pandey, Senthilvelan, and Lakshmanan. -/
def oscillatoryModelF (k₁ k₂ r₁ : ℝ) : ℝ :=
  k₁ + k₂ * r₁

theorem oscillatoryModelF_def (k₁ k₂ r₁ : ℝ) :
    oscillatoryModelF k₁ k₂ r₁ = k₁ + k₂ * r₁ := by rfl

@[simp, grind =]
theorem oscillatoryModelF_apply (k₁ k₂ r₁ : ℝ) :
    oscillatoryModelF k₁ k₂ r₁ = k₁ + k₂ * r₁ := by rfl

/-- For $u > 0$, choosing the affine oscillatory profile $F_{zG}(r_1) = k_1 + k_2 r_1$ expands the
right-hand side of the autonomous ODE class into the Liénard-type power-law form
$k_1 u^{2Kp + 1} + k_2 u^{Kp} u_z + \frac{k_2}{K} u^{Kp + 1}$. -/
theorem autonomousClassRHS_oscillatoryModelF {K p k₁ k₂ u uz : ℝ} (hu : 0 < u) :
    autonomousClassRHS K p (oscillatoryModelF k₁ k₂) u uz =
      k₁ * u ^ (2 * K * p + 1) + k₂ * u ^ (K * p) * uz + (k₂ / K) * u ^ (K * p + 1) := by
  have hu_ne : u ≠ 0 := hu.ne'
  have hrpow_ne : u ^ (K * p) ≠ 0 := (Real.rpow_pos_of_pos hu (K * p)).ne'
  have h_split1 : u ^ (2 * K * p + 1) = u ^ (K * p) * (u ^ (K * p) * u) := by
    have h2 : 2 * K * p + 1 = K * p + (K * p + 1) := by ring
    rw [h2, Real.rpow_add hu, Real.rpow_add hu, Real.rpow_one]
  have h_split2 : u ^ (K * p + 1) = u ^ (K * p) * u := by
    rw [Real.rpow_add hu, Real.rpow_one]
  rw [autonomousClassRHS_def, oscillatoryModelF_apply, invariantR1_def]
  rw [mul_add, ← mul_assoc, h_split2]
  nth_rw 2 [h_split1]
  field_simp
  ring

/-- For $u(z) > 0$, the Liénard-type oscillatory ODE class
`SatisfiesAutonomousClassAt K p (oscillatoryModelF k₁ k₂) u z` is equivalent to the reduced
travelling-wave ODE `travellingWaveODE` with unit diffusion $D(v) = 1$, nonlinear advection
$\mu(v) = -k_2 v^{Kp}$, wave speed $c = (2 + Kp)/K$, and source term
$g(v) = \frac{1 + Kp}{K^2}v - \frac{k_2}{K}v^{Kp + 1} - k_1 v^{2Kp + 1}$. -/
theorem satisfiesAutonomousClassAt_oscillatoryModelF_iff_travellingWaveODE
    {K p k₁ k₂ z : ℝ} {u : ℝ → ℝ} (hu : 0 < u z) :
    SatisfiesAutonomousClassAt K p (oscillatoryModelF k₁ k₂) u z ↔
      travellingWaveODE (fun _ ↦ 1) (fun v ↦ -k₂ * v ^ (K * p))
        (fun v ↦ ((1 + K * p) / K ^ 2) * v - (k₂ / K) * v ^ (K * p + 1) -
          k₁ * v ^ (2 * K * p + 1)) ((2 + K * p) / K) u z := by
  rw [satisfiesAutonomousClassAt_iff, autonomousClassLHS_def,
    autonomousClassRHS_oscillatoryModelF hu, travellingWaveODE_iff]
  simp only [one_mul]
  constructor <;> intro h <;> linarith

/-- For any differentiable function $F_{zG} : \mathbb{R} \to \mathbb{R}$ and $u > 0$, the
invariant-form ODE operator $\Delta(z, u, u_z, u_{zz}) = w(u, u_z, u_{zz}) - F_{zG}(r_1(u, u_z))$
is annihilated by the second prolongation $X_z^{(2)}$ of the translation generator. -/
theorem prolongation2_autonomousClass_eq_zero_translation {K p z u uz uzz : ℝ}
    {F_zG : ℝ → ℝ} (hF : DifferentiableAt ℝ F_zG (invariantR1 K p u uz)) (hu : 0 < u) :
    prolongation2 translationGenerator
      (fun _ u' uz' uzz' ↦ invariantW K p u' uz' uzz' - F_zG (invariantR1 K p u' uz'))
      z u uz uzz = 0 := by
  have hF2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ F_zG q.2) (0, invariantR1 K p u uz) :=
    hF.comp (0, invariantR1 K p u uz) differentiableAt_snd
  exact prolongation2_sub_comp_eq_zero translationGenerator
    (fun _ _ ↦ 0) (fun _ u' uz' ↦ invariantR1 K p u' uz')
    (fun _ u' uz' uzz' ↦ invariantW K p u' uz' uzz') (fun _ v' ↦ F_zG v') z u uz uzz
    hF2 (differentiableAt_const (0 : ℝ))
    (differentiableAt_invariantR1 hu) (differentiableAt_invariantW hu)
    (by simp)
    (prolongation1_translationGenerator_invariantR1 K p z u uz)
    (prolongation2_translationGenerator_invariantW K p z u uz uzz)

/-- For any differentiable function $F_{zG} : \mathbb{R} \to \mathbb{R}$, $K \neq 0$, and $u > 0$,
the invariant-form ODE operator
$\Delta(z, u, u_z, u_{zz}) = w(u, u_z, u_{zz}) - F_{zG}(r_1(u, u_z))$ is annihilated by the
second prolongation $X_G^{(2)}$ of the generalised symmetry generator $X_G$. -/
theorem prolongation2_autonomousClass_eq_zero_generalised {K p z u uz uzz : ℝ}
    {F_zG : ℝ → ℝ} (hF : DifferentiableAt ℝ F_zG (invariantR1 K p u uz))
    (hK : K ≠ 0) (hu : 0 < u) :
    prolongation2 (generalisedGenerator K p)
      (fun _ u' uz' uzz' ↦ invariantW K p u' uz' uzz' - F_zG (invariantR1 K p u' uz'))
      z u uz uzz = 0 := by
  have hF2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ F_zG q.2) (0, invariantR1 K p u uz) :=
    hF.comp (0, invariantR1 K p u uz) differentiableAt_snd
  exact prolongation2_sub_comp_eq_zero (generalisedGenerator K p)
    (fun _ _ ↦ 0) (fun _ u' uz' ↦ invariantR1 K p u' uz')
    (fun _ u' uz' uzz' ↦ invariantW K p u' uz' uzz') (fun _ v' ↦ F_zG v') z u uz uzz
    hF2 (differentiableAt_const (0 : ℝ))
    (differentiableAt_invariantR1 hu) (differentiableAt_invariantW hu)
    (by simp)
    (prolongation1_generalisedGenerator_invariantR1 p z uz hK hu)
    (prolongation2_generalisedGenerator_invariantW p z uz uzz hK hu)

end Papers.arxiv_2310_08296
