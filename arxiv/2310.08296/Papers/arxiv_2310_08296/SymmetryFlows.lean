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

public import Papers.arxiv_2310_08296.SubalgebraCanonicalCoords

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lie Group Symmetry Flows, Group Laws, and ODE Uniqueness

This module formalizes the generation of one-parameter Lie symmetry flows from infinitesimal
generators represented directly on `Manifold.PointVectorField 1` from Section 2 (`eq:Gamma`),
Section 3.3 (`eq:generalised_symmetry`), and Supplementary Material Section 5.1
(`eq:general_ODE_sys`–`eq:u_trans_2`, `eq:translation_symmetry`, lines 615–662) of Borgqvist,
Ohlsson, Zhou, and Baker (`arXiv:2310.08296v2`):

1. **Lie flow ODE system (`SatisfiesFlowODEAt`, `SatisfiesFlowIVP`)**:
   Formulates the initial-value problem $\frac{\mathrm{d}\hat{z}}{\mathrm{d}\epsilon} =
   \xi(\hat{z}, \hat{u})$, $\frac{\mathrm{d}\hat{u}}{\mathrm{d}\epsilon} =
   \eta(\hat{z}, \hat{u})$ with $(\hat{z}(0), \hat{u}(0)) = (z_0, u_0)$ directly against
   `planarXi X` and `planarEta X` for `X : Manifold.PointVectorField 1`.
2. **Translation symmetry $\Gamma_\epsilon^z$ (`translationSymmetry`)**:
   Defines $\Gamma_\epsilon^z(z, u) = (z + \epsilon, u)$, proves its global one-parameter group
   law, proves that it solves the flow IVP for `translationGenerator`, and establishes uniqueness of
   solutions to that flow IVP on open preconnected domains (`unique_flowIVP_translationSymmetry`).
3. **Generalised symmetry $\Gamma_\epsilon^G$ (`generalisedSymmetry`)**:
   Defines
   $$\Gamma_\epsilon^G(z, u) = \left(\frac{1}{p}\ln\left(\frac{\exp(pz)}
     {1 + pK\epsilon\exp(pz)}\right), u(1 + pK\epsilon\exp(pz))^{1/(pK)}\right),$$
   proves the exponential, derivative, canonical-coordinate (`canonicalS2_generalisedSymmetryZ`,
   `invariantR2_generalisedSymmetry`), and local group-law identities, proves that it solves the
   flow IVP for `generalisedGenerator K p`, and proves ODE uniqueness on open preconnected domains
   (`unique_flowIVP_generalisedSymmetry`).

## Main declarations

* `Papers.«arxiv-2310.08296».SatisfiesFlowODEAt`,
  `Papers.«arxiv-2310.08296».SatisfiesFlowIVP`: flow ODE system and initial-value problem on
  `Manifold.PointVectorField 1`.
* `Papers.«arxiv-2310.08296».translationSymmetryZ`,
  `Papers.«arxiv-2310.08296».translationSymmetryU`,
  `Papers.«arxiv-2310.08296».translationSymmetry`,
  `Papers.«arxiv-2310.08296».satisfiesFlowIVP_translationSymmetry`,
  `Papers.«arxiv-2310.08296».unique_flowIVP_translationSymmetry`: translation flow, group law,
  and IVP uniqueness.
* `Papers.«arxiv-2310.08296».generalisedSymmetryZ`,
  `Papers.«arxiv-2310.08296».generalisedSymmetryU`,
  `Papers.«arxiv-2310.08296».generalisedSymmetry`,
  `Papers.«arxiv-2310.08296».exp_mul_generalisedSymmetryZ`,
  `Papers.«arxiv-2310.08296».exp_neg_mul_generalisedSymmetryZ`,
  `Papers.«arxiv-2310.08296».satisfiesFlowODEAt_generalisedSymmetry`,
  `Papers.«arxiv-2310.08296».satisfiesFlowIVP_generalisedSymmetry`,
  `Papers.«arxiv-2310.08296».generalisedSymmetry_add`,
  `Papers.«arxiv-2310.08296».canonicalS2_generalisedSymmetryZ`,
  `Papers.«arxiv-2310.08296».invariantR2_generalisedSymmetry`,
  `Papers.«arxiv-2310.08296».unique_flowIVP_generalisedSymmetry`: generalised symmetry flow,
  canonical-coordinate properties, local group law, and IVP uniqueness.

## Source correspondence

* Section 2, Eq. `eq:Gamma` and Supplementary Material Section 5.1, Eq. `eq:general_ODE_sys`:
  `Papers.«arxiv-2310.08296».SatisfiesFlowODEAt`, `Papers.«arxiv-2310.08296».SatisfiesFlowIVP`.
* Section 3.3 and Supplementary Material Section 5.1–5.2, Eq. `eq:translation_symmetry`:
  `Papers.«arxiv-2310.08296».translationSymmetryZ`,
  `Papers.«arxiv-2310.08296».translationSymmetryU`,
  `Papers.«arxiv-2310.08296».translationSymmetry`,
  `Papers.«arxiv-2310.08296».satisfiesFlowIVP_translationSymmetry`,
  `Papers.«arxiv-2310.08296».unique_flowIVP_translationSymmetry`.
* Section 3.3, Eq. `eq:generalised_symmetry` and Supplementary Material Section 5.1,
  Eqs. `eq:z_hat`, `eq:u_hat`, `eq:z_trans_2`, `eq:help_equation`, `eq:u_trans_2`:
  `Papers.«arxiv-2310.08296».generalisedSymmetryZ`,
  `Papers.«arxiv-2310.08296».generalisedSymmetryU`,
  `Papers.«arxiv-2310.08296».generalisedSymmetry`,
  `Papers.«arxiv-2310.08296».exp_mul_generalisedSymmetryZ`,
  `Papers.«arxiv-2310.08296».exp_neg_mul_generalisedSymmetryZ`,
  `Papers.«arxiv-2310.08296».deriv_generalisedSymmetryZ`,
  `Papers.«arxiv-2310.08296».deriv_generalisedSymmetryU`,
  `Papers.«arxiv-2310.08296».satisfiesFlowODEAt_generalisedSymmetry`,
  `Papers.«arxiv-2310.08296».satisfiesFlowIVP_generalisedSymmetry`,
  `Papers.«arxiv-2310.08296».generalisedSymmetry_add`,
  `Papers.«arxiv-2310.08296».canonicalS2_generalisedSymmetryZ`,
  `Papers.«arxiv-2310.08296».invariantR2_generalisedSymmetry`,
  `Papers.«arxiv-2310.08296».unique_flowIVP_generalisedSymmetry`.
-/

public section

namespace Papers.arxiv_2310_08296

/-! ### 1. Lie Flow ODE System from a `Manifold.PointVectorField 1` -/

/-- Pointwise satisfaction at group parameter $\epsilon \in \mathbb{R}$ of the Lie flow ODE system
$$\frac{\mathrm{d}\hat{z}}{\mathrm{d}\epsilon}(\epsilon) =
    \xi(\hat{z}(\epsilon), \hat{u}(\epsilon)),
  \qquad
  \frac{\mathrm{d}\hat{u}}{\mathrm{d}\epsilon}(\epsilon) =
    \eta(\hat{z}(\epsilon), \hat{u}(\epsilon))$$
associated with an infinitesimal generator $X \in \mathrm{Manifold.PointVectorField}\ 1$. -/
def SatisfiesFlowODEAt (X : Manifold.PointVectorField 1) (zHat uHat : ℝ → ℝ) (ε : ℝ) : Prop :=
  deriv zHat ε = planarXi X (zHat ε) (uHat ε) ∧
    deriv uHat ε = planarEta X (zHat ε) (uHat ε)

theorem satisfiesFlowODEAt_def (X : Manifold.PointVectorField 1) (zHat uHat : ℝ → ℝ) (ε : ℝ) :
    SatisfiesFlowODEAt X zHat uHat ε =
      (deriv zHat ε = planarXi X (zHat ε) (uHat ε) ∧
        deriv uHat ε = planarEta X (zHat ε) (uHat ε)) := by rfl

@[simp, grind =]
theorem satisfiesFlowODEAt_iff (X : Manifold.PointVectorField 1) (zHat uHat : ℝ → ℝ) (ε : ℝ) :
    SatisfiesFlowODEAt X zHat uHat ε ↔
      deriv zHat ε = planarXi X (zHat ε) (uHat ε) ∧
        deriv uHat ε = planarEta X (zHat ε) (uHat ε) := by rfl

/-- Satisfaction on a parameter domain $S \subseteq \mathbb{R}$ of the initial-value problem
$$\frac{\mathrm{d}\hat{z}}{\mathrm{d}\epsilon} = \xi(\hat{z}, \hat{u}), \quad \hat{z}(0) = z_0,
  \qquad
  \frac{\mathrm{d}\hat{u}}{\mathrm{d}\epsilon} = \eta(\hat{z}, \hat{u}), \quad \hat{u}(0) = u_0$$
generating the one-parameter Lie group transformation $\Gamma_{\epsilon}$ from $X$. -/
def SatisfiesFlowIVP (X : Manifold.PointVectorField 1) (z₀ u₀ : ℝ) (zHat uHat : ℝ → ℝ)
    (S : Set ℝ) : Prop :=
  zHat 0 = z₀ ∧ uHat 0 = u₀ ∧ ∀ ε ∈ S, SatisfiesFlowODEAt X zHat uHat ε

theorem satisfiesFlowIVP_def (X : Manifold.PointVectorField 1) (z₀ u₀ : ℝ) (zHat uHat : ℝ → ℝ)
    (S : Set ℝ) :
    SatisfiesFlowIVP X z₀ u₀ zHat uHat S =
      (zHat 0 = z₀ ∧ uHat 0 = u₀ ∧ ∀ ε ∈ S, SatisfiesFlowODEAt X zHat uHat ε) := by rfl

@[simp, grind =]
theorem satisfiesFlowIVP_iff (X : Manifold.PointVectorField 1) (z₀ u₀ : ℝ) (zHat uHat : ℝ → ℝ)
    (S : Set ℝ) :
    SatisfiesFlowIVP X z₀ u₀ zHat uHat S ↔
      zHat 0 = z₀ ∧ uHat 0 = u₀ ∧ ∀ ε ∈ S, SatisfiesFlowODEAt X zHat uHat ε := by rfl

/-! ### 2. Translation Symmetry $\Gamma_{\epsilon}^{z}$ and IVP Uniqueness -/

/-- The independent-coordinate target function $\hat{z}(\epsilon) = z + \epsilon$ of the
translation symmetry $\Gamma_{\epsilon}^{z}$. -/
def translationSymmetryZ (ε z : ℝ) : ℝ :=
  z + ε

theorem translationSymmetryZ_def (ε z : ℝ) :
    translationSymmetryZ ε z = z + ε := by rfl

@[simp, grind =]
theorem translationSymmetryZ_apply (ε z : ℝ) :
    translationSymmetryZ ε z = z + ε := by rfl

theorem translationSymmetryZ_zero (z : ℝ) :
    translationSymmetryZ 0 z = z := by
  simp

theorem translationSymmetryZ_add (ε₁ ε₂ z : ℝ) :
    translationSymmetryZ (ε₁ + ε₂) z =
      translationSymmetryZ ε₁ (translationSymmetryZ ε₂ z) := by
  simp [add_assoc, add_comm ε₁ ε₂]

/-- The dependent-coordinate target function $\hat{u}(\epsilon) = u$ of the translation symmetry
$\Gamma_{\epsilon}^{z}$. -/
def translationSymmetryU (_ε u : ℝ) : ℝ :=
  u

theorem translationSymmetryU_def (ε u : ℝ) :
    translationSymmetryU ε u = u := by rfl

@[simp, grind =]
theorem translationSymmetryU_apply (ε u : ℝ) :
    translationSymmetryU ε u = u := by rfl

theorem translationSymmetryU_zero (u : ℝ) :
    translationSymmetryU 0 u = u := by rfl

theorem translationSymmetryU_add (ε₁ ε₂ u : ℝ) :
    translationSymmetryU (ε₁ + ε₂) u =
      translationSymmetryU ε₁ (translationSymmetryU ε₂ u) := by rfl

/-- The planar translation symmetry $\Gamma_{\epsilon}^{z} : (z, u) \mapsto (z + \epsilon, u)$
generated by $X_z = \partial_z$. -/
def translationSymmetry (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + ε, p.2)

theorem translationSymmetry_def (ε : ℝ) (p : ℝ × ℝ) :
    translationSymmetry ε p = (p.1 + ε, p.2) := by rfl

@[simp, grind =]
theorem translationSymmetry_fst (ε : ℝ) (p : ℝ × ℝ) :
    (translationSymmetry ε p).1 = p.1 + ε := by rfl

@[simp, grind =]
theorem translationSymmetry_snd (ε : ℝ) (p : ℝ × ℝ) :
    (translationSymmetry ε p).2 = p.2 := by rfl

@[simp, grind =]
theorem translationSymmetry_zero (p : ℝ × ℝ) :
    translationSymmetry 0 p = p := by
  ext <;> simp

/-- One-parameter group composition law
$\Gamma_{\epsilon_1 + \epsilon_2}^{z} = \Gamma_{\epsilon_1}^{z} \circ \Gamma_{\epsilon_2}^{z}$
for the translation symmetry. -/
theorem translationSymmetry_add (ε₁ ε₂ : ℝ) (p : ℝ × ℝ) :
    translationSymmetry (ε₁ + ε₂) p =
      translationSymmetry ε₁ (translationSymmetry ε₂ p) := by
  ext
  · simp [add_assoc, add_comm ε₁ ε₂]
  · rfl

/-- The translation trajectory $\epsilon \mapsto (z_0 + \epsilon, u_0)$ satisfies the Lie flow ODE
system of $X_z = \partial_z$ at every $\epsilon \in \mathbb{R}$. -/
theorem satisfiesFlowODEAt_translationSymmetry (z₀ u₀ ε : ℝ) :
    SatisfiesFlowODEAt translationGenerator
      (fun ε' ↦ translationSymmetryZ ε' z₀)
      (fun ε' ↦ translationSymmetryU ε' u₀) ε := by
  rw [satisfiesFlowODEAt_iff]
  have hz : HasDerivAt (fun ε' : ℝ ↦ z₀ + ε') 1 ε := (hasDerivAt_id ε).const_add z₀
  refine ⟨?_, ?_⟩
  · simp [hz.deriv]
  · simp

/-- The translation symmetry $\Gamma_{\epsilon}^{z} : (z_0, u_0) \mapsto (z_0 + \epsilon, u_0)$
solves the initial-value flow problem of $X_z = \partial_z$ on all of $\mathbb{R}$. -/
theorem satisfiesFlowIVP_translationSymmetry (z₀ u₀ : ℝ) :
    SatisfiesFlowIVP translationGenerator z₀ u₀
      (fun ε ↦ translationSymmetryZ ε z₀)
      (fun ε ↦ translationSymmetryU ε u₀) Set.univ := by
  rw [satisfiesFlowIVP_iff]
  exact ⟨by simp, by simp, fun ε _ ↦ satisfiesFlowODEAt_translationSymmetry z₀ u₀ ε⟩

/-- **Uniqueness for the $X_z$-flow IVP**: on any open preconnected set $S \subseteq \mathbb{R}$
containing $0$, any differentiable solution $(\hat{z}, \hat{u})$ of the flow IVP for
`translationGenerator` agrees identically with
`(translationSymmetryZ · z₀, translationSymmetryU · u₀)` on $S$. -/
theorem unique_flowIVP_translationSymmetry {z₀ u₀ : ℝ} {zHat uHat : ℝ → ℝ} {S : Set ℝ}
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S) (h0 : (0 : ℝ) ∈ S)
    (hz_diff : DifferentiableOn ℝ zHat S) (hu_diff : DifferentiableOn ℝ uHat S)
    (hIVP : SatisfiesFlowIVP translationGenerator z₀ u₀ zHat uHat S) :
    ∀ ε ∈ S, zHat ε = translationSymmetryZ ε z₀ ∧ uHat ε = translationSymmetryU ε u₀ := by
  rw [satisfiesFlowIVP_iff] at hIVP
  rcases hIVP with ⟨hz0, hu0, hode⟩
  let φ : ℝ → ℝ := fun ε ↦ zHat ε - (z₀ + ε)
  have hφ_diff : DifferentiableOn ℝ φ S :=
    hz_diff.sub ((differentiableOn_const z₀).add differentiableOn_id)
  have hφ_deriv0 : Set.EqOn (deriv φ) 0 S := by
    intro ε hε
    have hz_at : DifferentiableAt ℝ zHat ε := (hz_diff ε hε).differentiableAt (hS_open.mem_nhds hε)
    have hlin : HasDerivAt (fun ε' : ℝ ↦ z₀ + ε') 1 ε := (hasDerivAt_id ε).const_add z₀
    have hsub : HasDerivAt φ (deriv zHat ε - 1) ε := hz_at.hasDerivAt.sub hlin
    have hode_z : deriv zHat ε = 1 := by
      have h := (hode ε hε).1
      rwa [planarXi_translationGenerator] at h
    rw [hsub.deriv, hode_z, sub_self, Pi.zero_apply]
  have hu_deriv0 : Set.EqOn (deriv uHat) 0 S := by
    intro ε hε
    have h := (hode ε hε).2
    rwa [planarEta_translationGenerator] at h
  intro ε hε
  have hφ_const : φ ε = φ 0 :=
    hS_open.is_const_of_deriv_eq_zero hS_conn hφ_diff hφ_deriv0 hε h0
  have hu_const : uHat ε = uHat 0 :=
    hS_open.is_const_of_deriv_eq_zero hS_conn hu_diff hu_deriv0 hε h0
  constructor
  · dsimp only [φ] at hφ_const
    rw [hz0, add_zero, sub_self] at hφ_const
    rw [translationSymmetryZ_def]
    linarith
  · rw [hu_const, hu0, translationSymmetryU_def]

/-! ### 3. Generalised Symmetry $\Gamma_{\epsilon}^{G}$ and IVP Uniqueness -/

/-- The independent-coordinate target function
$$\hat{z}(\epsilon) = \frac{1}{p}\ln\left(\frac{\exp(pz)}{1 + pK\epsilon\exp(pz)}\right)$$
of the generalised symmetry $\Gamma_{\epsilon}^{G}$ generated by
$X_G = -K\exp(pz)\partial_z + u\exp(pz)\partial_u$. -/
noncomputable def generalisedSymmetryZ (K p ε z : ℝ) : ℝ :=
  (1 / p) * Real.log (Real.exp (p * z) / (1 + p * K * ε * Real.exp (p * z)))

theorem generalisedSymmetryZ_def (K p ε z : ℝ) :
    generalisedSymmetryZ K p ε z =
      (1 / p) * Real.log (Real.exp (p * z) / (1 + p * K * ε * Real.exp (p * z))) := by rfl

/-- The dependent-coordinate target function
$$\hat{u}(\epsilon) = u(1 + pK\epsilon\exp(pz))^{1/(pK)}$$
of the generalised symmetry $\Gamma_{\epsilon}^{G}$ generated by
$X_G = -K\exp(pz)\partial_z + u\exp(pz)\partial_u$. -/
noncomputable def generalisedSymmetryU (K p ε z u : ℝ) : ℝ :=
  u * (1 + p * K * ε * Real.exp (p * z)) ^ (1 / (p * K))

theorem generalisedSymmetryU_def (K p ε z u : ℝ) :
    generalisedSymmetryU K p ε z u =
      u * (1 + p * K * ε * Real.exp (p * z)) ^ (1 / (p * K)) := by rfl

/-- The planar generalised symmetry transformation
$$\Gamma_{\epsilon}^{G} : (z, u) \mapsto
  \left(\frac{1}{p}\ln\left(\frac{\exp(pz)}{1 + pK\epsilon\exp(pz)}\right),
  u(1 + pK\epsilon\exp(pz))^{1/(pK)}\right)$$
generated by $X_G = -K\exp(pz)\partial_z + u\exp(pz)\partial_u$. -/
noncomputable def generalisedSymmetry (K p ε : ℝ) (pt : ℝ × ℝ) : ℝ × ℝ :=
  (generalisedSymmetryZ K p ε pt.1, generalisedSymmetryU K p ε pt.1 pt.2)

theorem generalisedSymmetry_def (K p ε : ℝ) (pt : ℝ × ℝ) :
    generalisedSymmetry K p ε pt =
      (generalisedSymmetryZ K p ε pt.1, generalisedSymmetryU K p ε pt.1 pt.2) := by rfl

@[simp, grind =]
theorem generalisedSymmetry_fst (K p ε : ℝ) (pt : ℝ × ℝ) :
    (generalisedSymmetry K p ε pt).1 = generalisedSymmetryZ K p ε pt.1 := by rfl

@[simp, grind =]
theorem generalisedSymmetry_snd (K p ε : ℝ) (pt : ℝ × ℝ) :
    (generalisedSymmetry K p ε pt).2 = generalisedSymmetryU K p ε pt.1 pt.2 := by rfl

/-- Exponential helper identity
$$\exp(p\hat{z}(\epsilon)) = \frac{\exp(pz)}{1 + pK\epsilon\exp(pz)}$$
for $\hat{z}(\epsilon) = \mathrm{generalisedSymmetryZ}(K, p, \epsilon, z)$ when $p \neq 0$ and
$1 + pK\epsilon\exp(pz) > 0$. -/
theorem exp_mul_generalisedSymmetryZ {K p ε z : ℝ} (hp : p ≠ 0)
    (hden : 0 < 1 + p * K * ε * Real.exp (p * z)) :
    Real.exp (p * generalisedSymmetryZ K p ε z) =
      Real.exp (p * z) / (1 + p * K * ε * Real.exp (p * z)) := by
  rw [generalisedSymmetryZ_def]
  have hcancel :
      p * (1 / p * Real.log (Real.exp (p * z) / (1 + p * K * ε * Real.exp (p * z)))) =
        Real.log (Real.exp (p * z) / (1 + p * K * ε * Real.exp (p * z))) := by
    field_simp
  rw [hcancel]
  exact Real.exp_log (div_pos (Real.exp_pos (p * z)) hden)

/-- Negative exponential identity
$$\exp(-p\hat{z}(\epsilon)) = \exp(-pz) + pK\epsilon$$
for $\hat{z}(\epsilon) = \mathrm{generalisedSymmetryZ}(K, p, \epsilon, z)$ when $p \neq 0$ and
$1 + pK\epsilon\exp(pz) > 0$. -/
theorem exp_neg_mul_generalisedSymmetryZ {K p ε z : ℝ} (hp : p ≠ 0)
    (hden : 0 < 1 + p * K * ε * Real.exp (p * z)) :
    Real.exp (-p * generalisedSymmetryZ K p ε z) =
      Real.exp (-p * z) + p * K * ε := by
  have hneg : -p * generalisedSymmetryZ K p ε z = -(p * generalisedSymmetryZ K p ε z) := by
    ring
  have hneg_z : -p * z = -(p * z) := by ring
  rw [hneg, Real.exp_neg, exp_mul_generalisedSymmetryZ hp hden, inv_div, hneg_z, Real.exp_neg]
  have hexp : Real.exp (p * z) ≠ 0 := Real.exp_ne_zero (p * z)
  field_simp

/-- Initial condition $\hat{z}(0) = z$ for `generalisedSymmetryZ` when $p \neq 0$. -/
theorem generalisedSymmetryZ_zero {K p z : ℝ} (hp : p ≠ 0) :
    generalisedSymmetryZ K p 0 z = z := by
  rw [generalisedSymmetryZ_def]
  simp only [mul_zero, zero_mul, add_zero, div_one, Real.log_exp]
  field_simp

/-- Initial condition $\hat{u}(0) = u$ for `generalisedSymmetryU`. -/
@[simp, grind =]
theorem generalisedSymmetryU_zero (K p z u : ℝ) :
    generalisedSymmetryU K p 0 z u = u := by
  simp [generalisedSymmetryU_def]

/-- Identity law $\Gamma_{0}^{G}(z, u) = (z, u)$ for `generalisedSymmetry` when $p \neq 0$. -/
theorem generalisedSymmetry_zero {K p : ℝ} (pt : ℝ × ℝ) (hp : p ≠ 0) :
    generalisedSymmetry K p 0 pt = pt := by
  ext
  · exact generalisedSymmetryZ_zero hp
  · exact generalisedSymmetryU_zero K p pt.1 pt.2

/-- Derivative relation with respect to $\epsilon$ for `generalisedSymmetryZ`:
$$\frac{\mathrm{d}\hat{z}}{\mathrm{d}\epsilon}(\epsilon) = -K\exp(p\hat{z}(\epsilon)).$$ -/
theorem hasDerivAt_generalisedSymmetryZ {K p ε z : ℝ} (hp : p ≠ 0)
    (hden : 0 < 1 + p * K * ε * Real.exp (p * z)) :
    HasDerivAt (fun ε' ↦ generalisedSymmetryZ K p ε' z)
      (-K * Real.exp (p * generalisedSymmetryZ K p ε z)) ε := by
  have hden_ne : 1 + p * K * ε * Real.exp (p * z) ≠ 0 := hden.ne'
  have hexp_ne : Real.exp (p * z) ≠ 0 := Real.exp_ne_zero (p * z)
  have hquot_ne : Real.exp (p * z) / (1 + p * K * ε * Real.exp (p * z)) ≠ 0 :=
    div_ne_zero hexp_ne hden_ne
  have hd_aff : HasDerivAt (fun ε' : ℝ ↦ 1 + p * K * ε' * Real.exp (p * z))
      (p * K * Real.exp (p * z)) ε := by
    have h1 : HasDerivAt (fun ε' : ℝ ↦ 1 + p * K * ε' * Real.exp (p * z))
        (p * K * 1 * Real.exp (p * z)) ε :=
      (((hasDerivAt_id ε).const_mul (p * K)).mul_const (Real.exp (p * z))).const_add 1
    rwa [mul_one] at h1
  have hd_quot :
      HasDerivAt (fun ε' : ℝ ↦ Real.exp (p * z) / (1 + p * K * ε' * Real.exp (p * z)))
        ((0 * (1 + p * K * ε * Real.exp (p * z)) -
          Real.exp (p * z) * (p * K * Real.exp (p * z))) /
          (1 + p * K * ε * Real.exp (p * z)) ^ 2) ε :=
    (hasDerivAt_const ε (Real.exp (p * z))).div hd_aff hden_ne
  have hd_log := (HasDerivAt.log hd_quot hquot_ne).const_mul (1 / p)
  have hval :
      (1 / p) *
        (((0 * (1 + p * K * ε * Real.exp (p * z)) -
            Real.exp (p * z) * (p * K * Real.exp (p * z))) /
            (1 + p * K * ε * Real.exp (p * z)) ^ 2) /
          (Real.exp (p * z) / (1 + p * K * ε * Real.exp (p * z)))) =
        -K * Real.exp (p * generalisedSymmetryZ K p ε z) := by
    rw [exp_mul_generalisedSymmetryZ hp hden]
    field_simp
    ring
  rw [hval] at hd_log
  exact hd_log

/-- Derivative of `generalisedSymmetryZ` with respect to $\epsilon$:
$$\frac{\mathrm{d}\hat{z}}{\mathrm{d}\epsilon}(\epsilon) = -K\exp(p\hat{z}(\epsilon)).$$ -/
theorem deriv_generalisedSymmetryZ {K p ε z : ℝ} (hp : p ≠ 0)
    (hden : 0 < 1 + p * K * ε * Real.exp (p * z)) :
    deriv (fun ε' ↦ generalisedSymmetryZ K p ε' z) ε =
      -K * Real.exp (p * generalisedSymmetryZ K p ε z) :=
  (hasDerivAt_generalisedSymmetryZ hp hden).deriv

/-- Derivative relation with respect to $\epsilon$ for `generalisedSymmetryU`:
$$\frac{\mathrm{d}\hat{u}}{\mathrm{d}\epsilon}(\epsilon)
  = \exp(p\hat{z}(\epsilon))\hat{u}(\epsilon).$$ -/
theorem hasDerivAt_generalisedSymmetryU {K p ε z u : ℝ} (hK : K ≠ 0) (hp : p ≠ 0)
    (hden : 0 < 1 + p * K * ε * Real.exp (p * z)) :
    HasDerivAt (fun ε' ↦ generalisedSymmetryU K p ε' z u)
      (Real.exp (p * generalisedSymmetryZ K p ε z) * generalisedSymmetryU K p ε z u) ε := by
  have hden_ne : 1 + p * K * ε * Real.exp (p * z) ≠ 0 := hden.ne'
  have hd_aff : HasDerivAt (fun ε' : ℝ ↦ 1 + p * K * ε' * Real.exp (p * z))
      (p * K * Real.exp (p * z)) ε := by
    have h1 : HasDerivAt (fun ε' : ℝ ↦ 1 + p * K * ε' * Real.exp (p * z))
        (p * K * 1 * Real.exp (p * z)) ε :=
      (((hasDerivAt_id ε).const_mul (p * K)).mul_const (Real.exp (p * z))).const_add 1
    rwa [mul_one] at h1
  have hd_rpow :
      HasDerivAt
        (fun ε' : ℝ ↦ u * (1 + p * K * ε' * Real.exp (p * z)) ^ (1 / (p * K)))
        (u * (p * K * Real.exp (p * z) * (1 / (p * K)) *
          (1 + p * K * ε * Real.exp (p * z)) ^ (1 / (p * K) - 1))) ε :=
    (HasDerivAt.rpow_const hd_aff (Or.inl hden_ne)).const_mul u
  have hval :
      u * (p * K * Real.exp (p * z) * (1 / (p * K)) *
          (1 + p * K * ε * Real.exp (p * z)) ^ (1 / (p * K) - 1)) =
        Real.exp (p * generalisedSymmetryZ K p ε z) * generalisedSymmetryU K p ε z u := by
    rw [exp_mul_generalisedSymmetryZ hp hden, generalisedSymmetryU_def,
      Real.rpow_sub hden, Real.rpow_one]
    field_simp
  rw [hval] at hd_rpow
  exact hd_rpow

/-- Derivative of `generalisedSymmetryU` with respect to $\epsilon$:
$$\frac{\mathrm{d}\hat{u}}{\mathrm{d}\epsilon}(\epsilon)
  = \exp(p\hat{z}(\epsilon))\hat{u}(\epsilon).$$ -/
theorem deriv_generalisedSymmetryU {K p ε z u : ℝ} (hK : K ≠ 0) (hp : p ≠ 0)
    (hden : 0 < 1 + p * K * ε * Real.exp (p * z)) :
    deriv (fun ε' ↦ generalisedSymmetryU K p ε' z u) ε =
      Real.exp (p * generalisedSymmetryZ K p ε z) * generalisedSymmetryU K p ε z u :=
  (hasDerivAt_generalisedSymmetryU hK hp hden).deriv

/-- The generalised symmetry flow $\epsilon \mapsto (\hat{z}(\epsilon), \hat{u}(\epsilon))$
satisfies the Lie flow ODE system of $X_G = -K\exp(pz)\partial_z + u\exp(pz)\partial_u$ at every
$\epsilon$ with $1 + pK\epsilon\exp(pz) > 0$. -/
theorem satisfiesFlowODEAt_generalisedSymmetry {K p ε z₀ u₀ : ℝ} (hK : K ≠ 0) (hp : p ≠ 0)
    (hden : 0 < 1 + p * K * ε * Real.exp (p * z₀)) :
    SatisfiesFlowODEAt (generalisedGenerator K p)
      (fun ε' ↦ generalisedSymmetryZ K p ε' z₀)
      (fun ε' ↦ generalisedSymmetryU K p ε' z₀ u₀) ε := by
  rw [satisfiesFlowODEAt_iff]
  refine ⟨?_, ?_⟩
  · rw [deriv_generalisedSymmetryZ hp hden, planarXi_generalisedGenerator, generalisedXi_def]
  · rw [deriv_generalisedSymmetryU hK hp hden, planarEta_generalisedGenerator,
      generalisedEta_def, mul_comm]

/-- On any domain $S \subseteq \mathbb{R}$ where $1 + pK\epsilon\exp(pz_0) > 0$, the generalised
symmetry $\Gamma_{\epsilon}^{G}$ solves the initial-value flow problem of $X_G$. -/
theorem satisfiesFlowIVP_generalisedSymmetry {K p z₀ u₀ : ℝ} {S : Set ℝ}
    (hK : K ≠ 0) (hp : p ≠ 0)
    (hS : ∀ ε ∈ S, 0 < 1 + p * K * ε * Real.exp (p * z₀)) :
    SatisfiesFlowIVP (generalisedGenerator K p) z₀ u₀
      (fun ε ↦ generalisedSymmetryZ K p ε z₀)
      (fun ε ↦ generalisedSymmetryU K p ε z₀ u₀) S := by
  rw [satisfiesFlowIVP_iff]
  exact ⟨generalisedSymmetryZ_zero hp, generalisedSymmetryU_zero K p z₀ u₀,
    fun ε hε ↦ satisfiesFlowODEAt_generalisedSymmetry hK hp (hS ε hε)⟩

/-- Local one-parameter group law for `generalisedSymmetryZ`:
$$\hat{z}(\epsilon_1, \hat{z}(\epsilon_2, z)) = \hat{z}(\epsilon_1 + \epsilon_2, z).$$ -/
theorem generalisedSymmetryZ_add {K p ε₁ ε₂ z : ℝ} (hp : p ≠ 0)
    (hden₂ : 0 < 1 + p * K * ε₂ * Real.exp (p * z)) :
    generalisedSymmetryZ K p ε₁ (generalisedSymmetryZ K p ε₂ z) =
      generalisedSymmetryZ K p (ε₁ + ε₂) z := by
  have hden₂_ne : 1 + p * K * ε₂ * Real.exp (p * z) ≠ 0 := hden₂.ne'
  have hexp₂ := exp_mul_generalisedSymmetryZ hp hden₂
  rw [generalisedSymmetryZ_def, hexp₂, generalisedSymmetryZ_def]
  have hratio :
      1 + p * K * ε₁ * (Real.exp (p * z) / (1 + p * K * ε₂ * Real.exp (p * z))) =
        (1 + p * K * (ε₁ + ε₂) * Real.exp (p * z)) /
          (1 + p * K * ε₂ * Real.exp (p * z)) := by
    rw [mul_div_assoc', one_add_div hden₂_ne]
    ring
  rw [hratio, div_div_div_cancel_right₀ hden₂_ne]

/-- Local one-parameter group law for `generalisedSymmetryU`:
$$\hat{u}(\epsilon_1, \hat{z}(\epsilon_2, z), \hat{u}(\epsilon_2, z, u))
  = \hat{u}(\epsilon_1 + \epsilon_2, z, u).$$ -/
theorem generalisedSymmetryU_add {K p ε₁ ε₂ z u : ℝ} (hp : p ≠ 0)
    (hden₂ : 0 < 1 + p * K * ε₂ * Real.exp (p * z))
    (hden₁₂ : 0 < 1 + p * K * (ε₁ + ε₂) * Real.exp (p * z)) :
    generalisedSymmetryU K p ε₁ (generalisedSymmetryZ K p ε₂ z)
        (generalisedSymmetryU K p ε₂ z u) =
      generalisedSymmetryU K p (ε₁ + ε₂) z u := by
  have hden₂_ne : 1 + p * K * ε₂ * Real.exp (p * z) ≠ 0 := hden₂.ne'
  have hexp₂ := exp_mul_generalisedSymmetryZ hp hden₂
  rw [generalisedSymmetryU_def, hexp₂, generalisedSymmetryU_def, generalisedSymmetryU_def]
  have hratio :
      1 + p * K * ε₁ * (Real.exp (p * z) / (1 + p * K * ε₂ * Real.exp (p * z))) =
        (1 + p * K * (ε₁ + ε₂) * Real.exp (p * z)) /
          (1 + p * K * ε₂ * Real.exp (p * z)) := by
    rw [mul_div_assoc', one_add_div hden₂_ne]
    ring
  have hratio_nonneg :
      0 ≤ 1 + p * K * ε₁ * (Real.exp (p * z) / (1 + p * K * ε₂ * Real.exp (p * z))) := by
    rw [hratio]
    exact div_nonneg hden₁₂.le hden₂.le
  rw [mul_assoc, ← Real.mul_rpow hden₂.le hratio_nonneg, hratio, mul_div_cancel₀ _ hden₂_ne]

/-- Local one-parameter group composition law
$\Gamma_{\epsilon_1}^{G}(\Gamma_{\epsilon_2}^{G}(z, u)) =
  \Gamma_{\epsilon_1 + \epsilon_2}^{G}(z, u)$
for the generalised symmetry transformation. -/
theorem generalisedSymmetry_add {K p ε₁ ε₂ : ℝ} {pt : ℝ × ℝ} (hp : p ≠ 0)
    (hden₂ : 0 < 1 + p * K * ε₂ * Real.exp (p * pt.1))
    (hden₁₂ : 0 < 1 + p * K * (ε₁ + ε₂) * Real.exp (p * pt.1)) :
    generalisedSymmetry K p ε₁ (generalisedSymmetry K p ε₂ pt) =
      generalisedSymmetry K p (ε₁ + ε₂) pt := by
  ext
  · exact generalisedSymmetryZ_add hp hden₂
  · exact generalisedSymmetryU_add hp hden₂ hden₁₂

/-- In the canonical coordinate $s_2(z) = \frac{1}{Kp}\exp(-pz)$, the generalised symmetry
$\Gamma_{\epsilon}^{G}$ acts as a pure translation $s_2(\hat{z}(\epsilon)) = s_2(z) + \epsilon$. -/
theorem canonicalS2_generalisedSymmetryZ {K p ε z : ℝ} (hK : K ≠ 0) (hp : p ≠ 0)
    (hden : 0 < 1 + p * K * ε * Real.exp (p * z)) :
    canonicalS2 K p (generalisedSymmetryZ K p ε z) = canonicalS2 K p z + ε := by
  rw [canonicalS2_def, exp_neg_mul_generalisedSymmetryZ hp hden, canonicalS2_def]
  field_simp

/-- The zeroth-order invariant $r_2(z, u) = u\exp(z / K)$ is preserved along the finite flow
$\Gamma_{\epsilon}^{G}$:
$r_2(\hat{z}(\epsilon), \hat{u}(\epsilon)) = r_2(z, u)$. -/
theorem invariantR2_generalisedSymmetry {K p ε z u : ℝ} (hK : K ≠ 0) (hp : p ≠ 0)
    (hden : 0 < 1 + p * K * ε * Real.exp (p * z)) :
    invariantR2 K (generalisedSymmetryZ K p ε z) (generalisedSymmetryU K p ε z u) =
      invariantR2 K z u := by
  have hden_rpow_ne :
      (1 + p * K * ε * Real.exp (p * z)) ^ (1 / (p * K)) ≠ 0 :=
    (Real.rpow_pos_of_pos hden (1 / (p * K))).ne'
  have hquot_pos : 0 < Real.exp (p * z) / (1 + p * K * ε * Real.exp (p * z)) :=
    div_pos (Real.exp_pos (p * z)) hden
  have hexp_zHat :
      Real.exp (generalisedSymmetryZ K p ε z / K) =
        Real.exp (z / K) / (1 + p * K * ε * Real.exp (p * z)) ^ (1 / (p * K)) := by
    have harg :
        generalisedSymmetryZ K p ε z / K =
          Real.log (Real.exp (p * z) / (1 + p * K * ε * Real.exp (p * z))) *
            (1 / (p * K)) := by
      rw [generalisedSymmetryZ_def]
      ring
    rw [harg, ← Real.rpow_def_of_pos hquot_pos,
      Real.div_rpow (Real.exp_pos (p * z)).le hden.le, ← Real.exp_mul]
    congr 1
    have hmul : p * z * (1 / (p * K)) = z / K := by field_simp
    rw [hmul]
  rw [invariantR2_def, generalisedSymmetryU_def, hexp_zHat, invariantR2_def]
  field_simp

/-- **Uniqueness for the $X_G$-flow IVP**: on any open preconnected set $S \subseteq \mathbb{R}$
containing $0$ on which $1 + pK\epsilon\exp(pz_0) > 0$, any differentiable solution
$(\hat{z}, \hat{u})$ of the flow IVP for `generalisedGenerator K p` agrees identically with
`(generalisedSymmetryZ K p · z₀, generalisedSymmetryU K p · z₀ u₀)` on $S$. -/
theorem unique_flowIVP_generalisedSymmetry {K p z₀ u₀ : ℝ} {zHat uHat : ℝ → ℝ} {S : Set ℝ}
    (hK : K ≠ 0) (hp : p ≠ 0)
    (hS_open : IsOpen S) (hS_conn : IsPreconnected S) (h0 : (0 : ℝ) ∈ S)
    (hden : ∀ ε ∈ S, 0 < 1 + p * K * ε * Real.exp (p * z₀))
    (hz_diff : DifferentiableOn ℝ zHat S) (hu_diff : DifferentiableOn ℝ uHat S)
    (hIVP : SatisfiesFlowIVP (generalisedGenerator K p) z₀ u₀ zHat uHat S) :
    ∀ ε ∈ S,
      zHat ε = generalisedSymmetryZ K p ε z₀ ∧ uHat ε = generalisedSymmetryU K p ε z₀ u₀ := by
  rw [satisfiesFlowIVP_iff] at hIVP
  rcases hIVP with ⟨hz0, hu0, hode⟩
  let Φ : ℝ → ℝ := fun ε ↦ Real.exp (-p * zHat ε) - p * K * ε
  have hΦ_diff : DifferentiableOn ℝ Φ S := by
    have h_exp : DifferentiableOn ℝ (fun ε ↦ Real.exp (-p * zHat ε)) S :=
      (hz_diff.const_mul (-p)).exp
    exact h_exp.sub ((differentiableOn_const (p * K)).mul differentiableOn_id)
  have hΦ_deriv0 : Set.EqOn (deriv Φ) 0 S := by
    intro ε hε
    have hz_at : DifferentiableAt ℝ zHat ε := (hz_diff ε hε).differentiableAt (hS_open.mem_nhds hε)
    have h_lin : HasDerivAt (fun ε' ↦ -p * zHat ε') (-p * deriv zHat ε) ε :=
      hz_at.hasDerivAt.const_mul (-p)
    have h_exp := h_lin.exp
    have h_aff : HasDerivAt (fun ε' : ℝ ↦ p * K * ε') (p * K) ε := by
      simpa using (hasDerivAt_id ε).const_mul (p * K)
    have h_sub : HasDerivAt Φ (Real.exp (-p * zHat ε) * (-p * deriv zHat ε) - p * K) ε :=
      h_exp.sub h_aff
    have hz_ode : deriv zHat ε = -K * Real.exp (p * zHat ε) := by
      have h := (hode ε hε).1
      rwa [planarXi_generalisedGenerator, generalisedXi_def] at h
    have hexp_cancel : Real.exp (-p * zHat ε) * Real.exp (p * zHat ε) = 1 := by
      rw [← Real.exp_add]
      have h0_arg : -p * zHat ε + p * zHat ε = 0 := by ring
      rw [h0_arg, Real.exp_zero]
    have hzero : Real.exp (-p * zHat ε) * (-p * deriv zHat ε) - p * K = 0 := by
      rw [hz_ode]
      calc
        Real.exp (-p * zHat ε) * (-p * (-K * Real.exp (p * zHat ε))) - p * K
            = p * K * (Real.exp (-p * zHat ε) * Real.exp (p * zHat ε)) - p * K := by ring
        _ = p * K * 1 - p * K := by rw [hexp_cancel]
        _ = 0 := by ring
    rw [h_sub.deriv, hzero, Pi.zero_apply]
  have hz_eq : ∀ ε ∈ S, zHat ε = generalisedSymmetryZ K p ε z₀ := by
    intro ε hε
    have hconst : Φ ε = Φ 0 :=
      hS_open.is_const_of_deriv_eq_zero hS_conn hΦ_diff hΦ_deriv0 hε h0
    have hexp_neg :
        Real.exp (-p * zHat ε) = Real.exp (-p * z₀) + p * K * ε := by
      dsimp only [Φ] at hconst
      rw [hz0, mul_zero, sub_zero] at hconst
      linarith
    have hexp_pos :
        Real.exp (p * zHat ε) =
          Real.exp (p * z₀) / (1 + p * K * ε * Real.exp (p * z₀)) := by
      have h1 : Real.exp (p * zHat ε) = (Real.exp (-p * zHat ε))⁻¹ := by
        have harg : -p * zHat ε = -(p * zHat ε) := by ring
        rw [harg, Real.exp_neg, inv_inv]
      have h2 : Real.exp (-p * z₀) = (Real.exp (p * z₀))⁻¹ := by
        have harg : -p * z₀ = -(p * z₀) := by ring
        rw [harg, Real.exp_neg]
      rw [h1, hexp_neg, h2]
      have hexp0_ne : Real.exp (p * z₀) ≠ 0 := Real.exp_ne_zero _
      have hden_ne : 1 + p * K * ε * Real.exp (p * z₀) ≠ 0 := (hden ε hε).ne'
      field_simp
    have hlog := congrArg Real.log hexp_pos
    rw [Real.log_exp] at hlog
    rw [generalisedSymmetryZ_def, ← hlog]
    field_simp
  let Ψ : ℝ → ℝ := fun ε ↦ uHat ε * (1 + p * K * ε * Real.exp (p * z₀)) ^ (-(1 / (p * K)))
  have hΨ_diff : DifferentiableOn ℝ Ψ S := by
    intro ε hε
    have hu_at : DifferentiableAt ℝ uHat ε := (hu_diff ε hε).differentiableAt (hS_open.mem_nhds hε)
    have haff : DifferentiableAt ℝ (fun ε' : ℝ ↦ 1 + p * K * ε' * Real.exp (p * z₀)) ε :=
      (((differentiableAt_id).const_mul (p * K)).mul_const (Real.exp (p * z₀))).const_add 1
    have hrpow : DifferentiableAt ℝ
        (fun ε' : ℝ ↦ (1 + p * K * ε' * Real.exp (p * z₀)) ^ (-(1 / (p * K)))) ε :=
      (haff.rpow_const (Or.inl (hden ε hε).ne'))
    exact (hu_at.mul hrpow).differentiableWithinAt
  have hΨ_deriv0 : Set.EqOn (deriv Ψ) 0 S := by
    intro ε hε
    have hu_at : DifferentiableAt ℝ uHat ε := (hu_diff ε hε).differentiableAt (hS_open.mem_nhds hε)
    have hden_pos := hden ε hε
    have hden_ne : 1 + p * K * ε * Real.exp (p * z₀) ≠ 0 := hden_pos.ne'
    have haff : HasDerivAt (fun ε' : ℝ ↦ 1 + p * K * ε' * Real.exp (p * z₀))
        (p * K * Real.exp (p * z₀)) ε := by
      have h1 : HasDerivAt (fun ε' : ℝ ↦ 1 + p * K * ε' * Real.exp (p * z₀))
          (p * K * 1 * Real.exp (p * z₀)) ε :=
        (((hasDerivAt_id ε).const_mul (p * K)).mul_const (Real.exp (p * z₀))).const_add 1
      rwa [mul_one] at h1
    have hrpow : HasDerivAt
        (fun ε' : ℝ ↦ (1 + p * K * ε' * Real.exp (p * z₀)) ^ (-(1 / (p * K))))
        (p * K * Real.exp (p * z₀) * (-(1 / (p * K))) *
          (1 + p * K * ε * Real.exp (p * z₀)) ^ (-(1 / (p * K)) - 1)) ε :=
      haff.rpow_const (p := -(1 / (p * K))) (Or.inl hden_ne)
    have hprod : HasDerivAt Ψ
        (deriv uHat ε * (1 + p * K * ε * Real.exp (p * z₀)) ^ (-(1 / (p * K))) +
          uHat ε * (p * K * Real.exp (p * z₀) * (-(1 / (p * K))) *
            (1 + p * K * ε * Real.exp (p * z₀)) ^ (-(1 / (p * K)) - 1))) ε :=
      hu_at.hasDerivAt.mul hrpow
    have hu_ode : deriv uHat ε =
        (Real.exp (p * z₀) / (1 + p * K * ε * Real.exp (p * z₀))) * uHat ε := by
      have h := (hode ε hε).2
      rw [planarEta_generalisedGenerator, generalisedEta_def, hz_eq ε hε,
        exp_mul_generalisedSymmetryZ hp hden_pos] at h
      rwa [mul_comm]
    have hsub : (1 + p * K * ε * Real.exp (p * z₀)) ^ (-(1 / (p * K)) - 1) =
        (1 + p * K * ε * Real.exp (p * z₀)) ^ (-(1 / (p * K))) /
          (1 + p * K * ε * Real.exp (p * z₀)) := by
      rw [Real.rpow_sub hden_pos, Real.rpow_one]
    have hzero :
        deriv uHat ε * (1 + p * K * ε * Real.exp (p * z₀)) ^ (-(1 / (p * K))) +
          uHat ε * (p * K * Real.exp (p * z₀) * (-(1 / (p * K))) *
            (1 + p * K * ε * Real.exp (p * z₀)) ^ (-(1 / (p * K)) - 1)) = 0 := by
      rw [hu_ode, hsub]
      field_simp
      ring
    rw [hprod.deriv, hzero, Pi.zero_apply]
  intro ε hε
  refine ⟨hz_eq ε hε, ?_⟩
  have hconst : Ψ ε = Ψ 0 :=
    hS_open.is_const_of_deriv_eq_zero hS_conn hΨ_diff hΨ_deriv0 hε h0
  have h0_val : Ψ 0 = u₀ := by
    dsimp only [Ψ]
    rw [hu0]
    simp [Real.one_rpow]
  rw [h0_val] at hconst
  dsimp only [Ψ] at hconst
  have hden_pos := hden ε hε
  have hpow_mul :
      (1 + p * K * ε * Real.exp (p * z₀)) ^ (-(1 / (p * K))) *
        (1 + p * K * ε * Real.exp (p * z₀)) ^ (1 / (p * K)) = 1 := by
    rw [← Real.rpow_add hden_pos, neg_add_cancel, Real.rpow_zero]
  calc
    uHat ε = uHat ε *
        ((1 + p * K * ε * Real.exp (p * z₀)) ^ (-(1 / (p * K))) *
          (1 + p * K * ε * Real.exp (p * z₀)) ^ (1 / (p * K))) := by
        rw [hpow_mul, mul_one]
    _ = (uHat ε * (1 + p * K * ε * Real.exp (p * z₀)) ^ (-(1 / (p * K)))) *
          (1 + p * K * ε * Real.exp (p * z₀)) ^ (1 / (p * K)) := by ring
    _ = u₀ * (1 + p * K * ε * Real.exp (p * z₀)) ^ (1 / (p * K)) := by rw [hconst]
    _ = generalisedSymmetryU K p ε z₀ u₀ := by rw [generalisedSymmetryU_def]

end Papers.arxiv_2310_08296
