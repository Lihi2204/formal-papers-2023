module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Giorgi, Federico Zullo, "Nonlinear
   and nonlocal models of heat conduction in continuum thermodynamics", arXiv:2312.09892 (v1),
   https://arxiv.org/abs/2312.09892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09892.BasicLocalModels

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Maxwell--Cattaneo--Vernotte-Like Heat Conduction Models

Formalization of Section 4.2 of Claudio Giorgi and Federico Zullo's *Nonlinear and nonlocal models
of heat conduction in continuum thermodynamics* (`arXiv:2312.09892v1`), verified under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.09892».mcv_representation_iff`: orthogonal Representation-Lemma formula
  (`\eqref{Hypo_mat_CM}`) for dissipative rate-type heat conductors.
* `Papers.«arxiv-2312.09892».mcv_isotropic_power_law`: nonlinear isotropic power-law MCV
  derivation for $\psi(\theta, \|\mathbf{q}_{\mathrm{R}}\|^n)$ ($n \ge 2$).
* `Papers.«arxiv-2312.09892».mcv_anisotropic_model`: anisotropic MCV model
  (`\eqref{eq:MCV}`) for $\boldsymbol{\kappa} \in \mathrm{Sym}^+$ with $\sigma^q \ge 0$ and
  strict free-energy minimum at $\mathbf{q}_{\mathrm{R}} = \mathbf{0}$ when $\tau > 0$.

## Source correspondence

* `main.tex` (`arXiv:2312.09892v1`):
  * Section 4.2 (`main.tex:728-773`): `\eqref{Hypo_mat_CM}`, `\eqref{eq:MCV}`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2312_09892

open scoped ContDiff InnerProductSpace Matrix

/-- General Representation-Lemma formula for dissipative rate-type heat conductors: when
$\partial_{\mathbf{q}_{\mathrm{R}}} \psi \neq \mathbf{0}$, the thermal dissipation equation holds
if and only if $\dot{\mathbf{q}}_{\mathrm{R}}$ has the orthogonal-projection form parameterized by
$\mathbf{G} \in \mathrm{Vec3}$. -/
theorem mcv_representation_iff
    {ρR θ σq : ℝ} {qR p gradθ : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hp : p ≠ 0) :
    let N := ‖p‖⁻¹ • p
    let g := -((θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * θ * σq) / (ρR * ‖p‖))
    (∀ qR_dot : Vec3,
      (ρR * ⟪p, qR_dot⟫_ℝ + θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * σq ↔ ⟪qR_dot, N⟫_ℝ = g) ∧
      (ρR * ⟪p, qR_dot⟫_ℝ + θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * σq ↔
        ∃ G : Vec3, qR_dot = g • N + matAct (1 - vecOuter N N) G)) ∧
    (∀ G : Vec3,
      ρR * ⟪p, g • N + matAct (1 - vecOuter N N) G⟫_ℝ + θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * σq) := by
  intro N g
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  have hnorm_ne : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hproj : ∀ qR_dot : Vec3,
      ρR * ⟪p, qR_dot⟫_ℝ + θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * σq ↔ ⟪qR_dot, N⟫_ℝ = g := by
    intro qR_dot
    dsimp only [N, g]
    rw [real_inner_smul_right, real_inner_comm p qR_dot]
    constructor
    · intro h
      have hsub : ρR * ⟪p, qR_dot⟫_ℝ = -(θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * θ * σq) := by linarith
      have hm := congrArg (fun z ↦ (ρR * ‖p‖)⁻¹ * z) hsub
      field_simp [hρne, hnorm_ne] at hm ⊢
      linarith
    · intro h
      have hθne : θ ≠ 0 := ne_of_gt hθ
      field_simp [hρne, hnorm_ne, hθne] at h ⊢
      linarith
  have hrep := representation_lemma_vec3 (A := p) (Z := qR) (g := g) hp
  refine ⟨fun qR_dot ↦ ⟨hproj qR_dot, ?_⟩, fun G ↦ ?_⟩
  · rw [hproj qR_dot]
    exact (representation_lemma_vec3 (A := p) (Z := qR_dot) (g := g) hp).1
  · rw [hproj]
    exact hrep.2.1 G

/-- Nonlinear isotropic power-law Maxwell--Cattaneo--Vernotte derivation: for
$\psi(\theta, \mathbf{q}_{\mathrm{R}}) = \tilde{\psi}(\theta, \|\mathbf{q}_{\mathrm{R}}\|^n)$
($n \ge 2$) and $\sigma^q = \|\mathbf{q}_{\mathrm{R}}\|^2 / (\rho_{\mathrm{R}} \theta^2 \kappa)$
with $\kappa > 0$, choosing $\mathbf{G}$ collinear with
$-\theta^{-1} \nabla_{\mathrm{R}} \theta - (\kappa \theta)^{-1} \mathbf{q}_{\mathrm{R}}$ in the
Representation-Lemma formula yields $\tau \dot{\mathbf{q}}_{\mathrm{R}} + \mathbf{q}_{\mathrm{R}} =
-\kappa \nabla_{\mathrm{R}} \theta$ with $\tau = \kappa n \rho_{\mathrm{R}} \theta \partial_\xi
\tilde{\psi} \|\mathbf{q}_{\mathrm{R}}\|^{n-2}$ (reducing to $2 \kappa \rho_{\mathrm{R}} \theta
\partial_\xi \tilde{\psi}$ when $n = 2$). -/
theorem mcv_isotropic_power_law
    {ψ_tilde : ℝ → ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    {ρR θ κ : ℝ} {qR gradθ : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hκ : 0 < κ) (hqR : qR ≠ 0)
    (hψ_diff : DifferentiableAt ℝ (ψ_tilde θ) (‖qR‖ ^ n))
    (hdψ_ne : deriv (ψ_tilde θ) (‖qR‖ ^ n) ≠ 0) :
    let dψ_ξ := deriv (ψ_tilde θ) (‖qR‖ ^ n)
    let p := gradScalar3 (fun q ↦ ψ_tilde θ (‖q‖ ^ n)) qR
    let N := ‖p‖⁻¹ • p
    let σq := ‖qR‖ ^ 2 / (ρR * θ ^ 2 * κ)
    let c := (n : ℝ) * ρR * dψ_ξ * ‖qR‖ ^ (n - 2)
    let τ := κ * (n : ℝ) * ρR * θ * dψ_ξ * ‖qR‖ ^ (n - 2)
    let G := -(c⁻¹ • (θ⁻¹ • gradθ + (κ * θ)⁻¹ • qR))
    let qR_dot := -((θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * θ * σq) / (ρR * ‖p‖)) • N +
      matAct (1 - vecOuter N N) G
    0 < σq ∧
      (∀ v : Vec3,
        ρR * ⟪p, v⟫_ℝ + θ⁻¹ * ⟪qR, gradθ⟫_ℝ = ⟪c • v + θ⁻¹ • gradθ, qR⟫_ℝ) ∧
      c • qR_dot = -(θ⁻¹ • gradθ) - (κ * θ)⁻¹ • qR ∧
      τ • qR_dot + qR = -(κ • gradθ) ∧
      ρR * ⟪p, qR_dot⟫_ℝ + θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * σq ∧
      (n = 2 → τ = 2 * κ * ρR * θ * dψ_ξ) := by
  intro dψ_ξ p N σq c τ G qR_dot
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  have hθne : θ ≠ 0 := ne_of_gt hθ
  have hκne : κ ≠ 0 := ne_of_gt hκ
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm_pos : 0 < ‖qR‖ := norm_pos_iff.mpr hqR
  have hnorm_ne : ‖qR‖ ≠ 0 := ne_of_gt hnorm_pos
  have hσq_pos : 0 < σq :=
    div_pos (sq_pos_of_pos hnorm_pos) (mul_pos (mul_pos hρR (sq_pos_of_pos hθ)) hκ)
  have hp_eq : p = ((n : ℝ) * dψ_ξ * ‖qR‖ ^ (n - 2)) • qR := by
    have hg := gradScalar3_comp_norm_pow hn hqR 0 1 hψ_diff
    have hfn : (fun q : Vec3 ↦ ψ_tilde θ (‖q‖ ^ n)) =
        fun q : Vec3 ↦ 0 + 1 * ψ_tilde θ (‖q‖ ^ n) := by ext q; ring
    dsimp only [p, dψ_ξ]; rw [hfn, hg, one_mul]
  let a : ℝ := (n : ℝ) * dψ_ξ * ‖qR‖ ^ (n - 2)
  have ha_def : (n : ℝ) * dψ_ξ * ‖qR‖ ^ (n - 2) = a := rfl
  have ha_ne : a ≠ 0 := mul_ne_zero (mul_ne_zero hn_ne hdψ_ne) (pow_ne_zero (n - 2) hnorm_ne)
  have hc_eq : c = ρR * a := by dsimp only [c, a]; ring
  have hc_ne : c ≠ 0 := hc_eq ▸ mul_ne_zero hρne ha_ne
  have hp_ne : p ≠ 0 := by rw [hp_eq]; exact smul_ne_zero ha_ne hqR
  have hine_form : ∀ v : Vec3,
      ρR * ⟪p, v⟫_ℝ + θ⁻¹ * ⟪qR, gradθ⟫_ℝ = ⟪c • v + θ⁻¹ • gradθ, qR⟫_ℝ := by
    intro v
    rw [hp_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm v qR, real_inner_comm gradθ qR, hc_eq]
    ring
  have hNN : vecOuter N N = (‖qR‖ ^ 2)⁻¹ • vecOuter qR qR := by
    dsimp only [N]
    rw [hp_eq, ha_def, norm_smul, Real.norm_eq_abs]
    ext i j
    simp only [vecOuter_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show (|a| * ‖qR‖)⁻¹ * (a * qR i) * ((|a| * ‖qR‖)⁻¹ * (a * qR j)) =
        (a ^ 2 * (|a| ^ 2)⁻¹) * ((‖qR‖ ^ 2)⁻¹ * (qR i * qR j)) by ring, sq_abs a]
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha_ne
    field_simp [ha2, hnorm_ne]
  have hN_div : (ρR * ‖p‖)⁻¹ • N = (c * ‖qR‖ ^ 2)⁻¹ • qR := by
    dsimp only [N]
    rw [hp_eq, ha_def, norm_smul, Real.norm_eq_abs, smul_smul, hc_eq]
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hcoeff : (ρR * (|a| * ‖qR‖))⁻¹ * (|a| * ‖qR‖)⁻¹ * a =
        (ρR * a * ‖qR‖ ^ 2)⁻¹ := by
      rw [show (ρR * (|a| * ‖qR‖))⁻¹ * (|a| * ‖qR‖)⁻¹ * a =
          a / (ρR * |a| ^ 2 * ‖qR‖ ^ 2) by ring, sq_abs a]
      field_simp [hρne, ha_ne, hnorm_ne]
    rw [← mul_assoc, hcoeff]
  have hqR_dot_eq : qR_dot = G := by
    have h1 : -((θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * θ * σq) / (ρR * ‖p‖)) • N =
        -((θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * θ * σq) * (c * ‖qR‖ ^ 2)⁻¹) • qR := by
      have hdiv : -((θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * θ * σq) / (ρR * ‖p‖)) • N =
          (-(θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * θ * σq)) • ((ρR * ‖p‖)⁻¹ • N) := by
        rw [div_eq_mul_inv, ← neg_mul, ← smul_smul]
      rw [hdiv, hN_div, smul_smul, neg_mul]
    have h2 : matAct (1 - vecOuter N N) G =
        G - ((‖qR‖ ^ 2)⁻¹ * ⟪qR, G⟫_ℝ) • qR := by
      rw [matAct_sub_left, matAct_one, hNN, matAct_smul_left, matAct_vecOuter, smul_smul]
    have hqG : ⟪qR, G⟫_ℝ = -c⁻¹ * (θ⁻¹ * ⟪qR, gradθ⟫_ℝ + (κ * θ)⁻¹ * ‖qR‖ ^ 2) := by
      dsimp only [G]
      rw [inner_neg_right, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have hσ_term : ρR * θ * σq = (κ * θ)⁻¹ * ‖qR‖ ^ 2 := by
      dsimp only [σq]; field_simp [hρne, hθne, hκne]
    dsimp only [qR_dot]
    rw [h1, h2, hqG, hσ_term]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hc_ne, hnorm_ne]
    ring
  have hc_dot : c • qR_dot = -(θ⁻¹ • gradθ) - (κ * θ)⁻¹ • qR := by
    rw [hqR_dot_eq]
    dsimp only [G]
    rw [smul_neg, smul_smul, mul_inv_cancel₀ hc_ne, one_smul, neg_add, sub_eq_add_neg]
  have hτ_eq : τ = κ * θ * c := by dsimp only [τ, c]; ring
  have hmcv : τ • qR_dot + qR = -(κ • gradθ) := by
    rw [hτ_eq, mul_smul, hc_dot]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hθne, hκne]
    ring
  have hdiss := (mcv_representation_iff (σq := σq) (qR := qR) (gradθ := gradθ)
    hρR hθ hp_ne).2 G
  refine ⟨hσq_pos, hine_form, hc_dot, hmcv, hdiss, fun hn2 ↦ ?_⟩
  subst hn2
  dsimp only [τ]
  simp only [Nat.cast_ofNat, Nat.sub_self, pow_zero, mul_one]
  ring

/-- Anisotropic Maxwell--Cattaneo--Vernotte model: for symmetric positive-definite conductivity
$\boldsymbol{\kappa} \in \mathrm{Sym}^+$, quadratic free energy
$\rho_{\mathrm{R}} \psi = \rho_{\mathrm{R}} \psi_0(\theta) + \frac{\tau}{2\theta}
\mathbf{q}_{\mathrm{R}} \cdot \boldsymbol{\kappa}^{-1} \mathbf{q}_{\mathrm{R}}$, and
$\sigma^q = (\rho_{\mathrm{R}} \theta^2)^{-1} \mathbf{q}_{\mathrm{R}} \cdot
\boldsymbol{\kappa}^{-1} \mathbf{q}_{\mathrm{R}}$, $\sigma^q \ge 0$ (strictly positive when
$\mathbf{q}_{\mathrm{R}} \neq \mathbf{0}$), the Representation-Lemma formula reduces to the
anisotropic projector identity, choosing $\tau \mathbf{G} = -\boldsymbol{\kappa}
\nabla_{\mathrm{R}} \theta - \mathbf{q}_{\mathrm{R}}$ yields
$\tau \dot{\mathbf{q}}_{\mathrm{R}} + \mathbf{q}_{\mathrm{R}} = -\boldsymbol{\kappa}
\nabla_{\mathrm{R}} \theta$, and for $\tau > 0$ the free energy has a strict minimum at
$\mathbf{q}_{\mathrm{R}} = \mathbf{0}$. -/
theorem mcv_anisotropic_model
    {κ : Mat3} (hκ : κ.PosDef)
    {ψ₀ : ℝ → ℝ} {ρR θ τ : ℝ}
    (hρR : 0 < ρR) (hθ : 0 < θ) (hτ : τ ≠ 0) :
    let ψ := fun q : Vec3 ↦ ψ₀ θ + (τ / (2 * ρR * θ)) * ⟪q, matAct κ⁻¹ q⟫_ℝ
    let σq := fun q : Vec3 ↦ (ρR * θ ^ 2)⁻¹ * ⟪q, matAct κ⁻¹ q⟫_ℝ
    (∀ q : Vec3, 0 ≤ σq q) ∧
      (∀ q : Vec3, q ≠ 0 → 0 < σq q) ∧
      (0 < τ → ∀ q : Vec3, q ≠ 0 → ψ 0 < ψ q) ∧
      (∀ (qR gradθ : Vec3), qR ≠ 0 →
        let p := gradScalar3 ψ qR
        let Nψ := ‖p‖⁻¹ • p
        let N := ‖matAct κ⁻¹ qR‖⁻¹ • matAct κ⁻¹ qR
        p ≠ 0 ∧
          (∀ G : Vec3,
            -((θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * θ * σq qR) / (ρR * ‖p‖)) • Nψ +
                matAct (1 - vecOuter Nψ Nψ) G =
              -(τ⁻¹ * (⟪matAct κ N, gradθ⟫_ℝ + ⟪qR, N⟫_ℝ)) • N +
                matAct (1 - vecOuter N N) G ∧
            -(τ⁻¹ * (⟪matAct κ N, gradθ⟫_ℝ + ⟪qR, N⟫_ℝ)) • N +
                matAct (1 - vecOuter N N) G =
              G - τ⁻¹ • matAct (vecOuter N N) (matAct κ gradθ + qR + τ • G)) ∧
          (let G₀ := -(τ⁻¹ • (matAct κ gradθ + qR))
           let qR_dot := -((θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * θ * σq qR) / (ρR * ‖p‖)) • Nψ +
             matAct (1 - vecOuter Nψ Nψ) G₀
           τ • qR_dot + qR = -matAct κ gradθ ∧
             ρR * ⟪p, qR_dot⟫_ℝ + θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * σq qR)) := by
  intro ψ σq
  have hρne : ρR ≠ 0 := ne_of_gt hρR
  have hθne : θ ≠ 0 := ne_of_gt hθ
  have hκ_ns : IsSymmNonSingular κ := posDef_isSymmNonSingular hκ
  have hκ_inv_pd : κ⁻¹.PosDef := posDef_inv hκ
  have hκ_inv_pos : ∀ q : Vec3, q ≠ 0 → 0 < ⟪q, matAct κ⁻¹ q⟫_ℝ :=
    (posDef_iff_inner_matAct.mp hκ_inv_pd).2
  have hσ_nonneg : ∀ q : Vec3, 0 ≤ σq q := by
    intro q
    by_cases hq : q = 0
    · subst hq; simp [σq]
    · exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (le_of_lt hρR) (sq_nonneg θ)))
        (le_of_lt (hκ_inv_pos q hq))
  have hσ_pos : ∀ q : Vec3, q ≠ 0 → 0 < σq q := fun q hq ↦
    mul_pos (inv_pos.mpr (mul_pos hρR (sq_pos_of_pos hθ))) (hκ_inv_pos q hq)
  have hmin : 0 < τ → ∀ q : Vec3, q ≠ 0 → ψ 0 < ψ q := by
    intro hτ_pos q hq
    have h0 : ψ 0 = ψ₀ θ := by simp [ψ]
    rw [h0]
    dsimp only [ψ]
    have hpos : 0 < (τ / (2 * ρR * θ)) * ⟪q, matAct κ⁻¹ q⟫_ℝ :=
      mul_pos (div_pos hτ_pos (mul_pos (mul_pos (by norm_num) hρR) hθ)) (hκ_inv_pos q hq)
    linarith
  refine ⟨hσ_nonneg, hσ_pos, hmin, fun qR gradθ hqR ↦ ?_⟩
  intro p Nψ N
  let w : Vec3 := matAct κ⁻¹ qR
  have hw_ne : w ≠ 0 := by
    intro h0
    have := congrArg (matAct κ) h0
    rw [← matAct_mul, hκ_ns.mul_inv_cancel, matAct_one, matAct_zero_right] at this
    exact hqR this
  have hnw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  have hp_eq : p = (τ / (ρR * θ)) • w := by
    have hq := gradScalar3_quadratic_symm hκ_ns.inv.isSymm (ψ₀ θ) (τ / (2 * ρR * θ)) qR
    dsimp only [p, ψ, w]
    rw [hq]; congr 1; field_simp [hρne, hθne]
  let c : ℝ := τ / (ρR * θ)
  have hc_def : τ / (ρR * θ) = c := rfl
  have hc_ne : c ≠ 0 := div_ne_zero hτ (mul_ne_zero hρne hθne)
  have hp_ne : p ≠ 0 := by rw [hp_eq]; exact smul_ne_zero hc_ne hw_ne
  have hNN : vecOuter Nψ Nψ = vecOuter N N := by
    dsimp only [Nψ, N]
    change vecOuter (‖p‖⁻¹ • p) (‖p‖⁻¹ • p) = vecOuter (‖w‖⁻¹ • w) (‖w‖⁻¹ • w)
    rw [hp_eq, hc_def, norm_smul, Real.norm_eq_abs]
    ext i j
    simp only [vecOuter_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show (|c| * ‖w‖)⁻¹ * (c * w i) * ((|c| * ‖w‖)⁻¹ * (c * w j)) =
        (c ^ 2 * (|c| ^ 2)⁻¹) * (‖w‖⁻¹ * w i * (‖w‖⁻¹ * w j)) by ring, sq_abs c]
    have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
    field_simp [hc2_ne, hnw_ne]
  have hN_div : (ρR * ‖p‖)⁻¹ • Nψ = (θ / (τ * ‖w‖)) • N := by
    dsimp only [Nψ, N]
    change (ρR * ‖p‖)⁻¹ • (‖p‖⁻¹ • p) = (θ / (τ * ‖w‖)) • (‖w‖⁻¹ • w)
    rw [hp_eq, hc_def, norm_smul, Real.norm_eq_abs]
    simp_rw [smul_smul]
    congr 1
    have hcoeff : (ρR * (|c| * ‖w‖))⁻¹ * ((|c| * ‖w‖)⁻¹ * c) =
        θ / (τ * ‖w‖) * ‖w‖⁻¹ := by
      rw [show (ρR * (|c| * ‖w‖))⁻¹ * ((|c| * ‖w‖)⁻¹ * c) =
          c / (ρR * |c| ^ 2 * ‖w‖ ^ 2) by ring, sq_abs c]
      dsimp only [c]
      field_simp [hρne, hθne, hτ, hnw_ne]
    exact hcoeff
  have hκN : matAct κ N = ‖w‖⁻¹ • qR := by
    dsimp only [N]
    change matAct κ (‖w‖⁻¹ • w) = ‖w‖⁻¹ • qR
    rw [matAct_smul_right]
    dsimp only [w]
    rw [← matAct_mul, hκ_ns.mul_inv_cancel, matAct_one]
  have hid1 : ∀ G : Vec3,
      -((θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * θ * σq qR) / (ρR * ‖p‖)) • Nψ +
          matAct (1 - vecOuter Nψ Nψ) G =
        -(τ⁻¹ * (⟪matAct κ N, gradθ⟫_ℝ + ⟪qR, N⟫_ℝ)) • N +
          matAct (1 - vecOuter N N) G := by
    intro G
    rw [hNN]
    congr 1
    have h1 : -((θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * θ * σq qR) / (ρR * ‖p‖)) • Nψ =
        (-(θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * θ * σq qR)) • ((ρR * ‖p‖)⁻¹ • Nψ) := by
      rw [div_eq_mul_inv, ← neg_mul, ← smul_smul]
    rw [h1, hN_div, smul_smul, hκN, real_inner_smul_left]
    have hqN : ⟪qR, N⟫_ℝ = ‖w‖⁻¹ * ⟪qR, w⟫_ℝ := by
      dsimp only [N]; exact real_inner_smul_right qR w ‖w‖⁻¹
    rw [hqN]
    congr 1
    dsimp only [σq, w]
    field_simp [hρne, hθne, hτ, hnw_ne]
  have hid2 : ∀ G : Vec3,
      -(τ⁻¹ * (⟪matAct κ N, gradθ⟫_ℝ + ⟪qR, N⟫_ℝ)) • N +
          matAct (1 - vecOuter N N) G =
        G - τ⁻¹ • matAct (vecOuter N N) (matAct κ gradθ + qR + τ • G) := by
    intro G
    rw [matAct_sub_left, matAct_one, matAct_vecOuter, matAct_vecOuter, inner_add_right,
      inner_add_right, inner_matAct_symm hκ_ns.isSymm N gradθ, real_inner_comm qR N]
    dsimp only [N]
    simp_rw [real_inner_smul_right]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hτ]
    ring
  refine ⟨hp_ne, fun G ↦ ⟨hid1 G, hid2 G⟩, ?_⟩
  intro G₀ qR_dot
  have hsum0 : matAct κ gradθ + qR + τ • G₀ = 0 := by
    dsimp only [G₀]
    rw [smul_neg, smul_smul, mul_inv_cancel₀ hτ, one_smul, add_neg_cancel]
  have hqR_dot_eq : qR_dot = G₀ := by
    dsimp only [qR_dot]
    rw [hid1 G₀, hid2 G₀, hsum0, matAct_zero_right, smul_zero, sub_zero]
  have hmcv : τ • qR_dot + qR = -matAct κ gradθ := by
    rw [hqR_dot_eq]
    dsimp only [G₀]
    rw [smul_neg, smul_smul, mul_inv_cancel₀ hτ, one_smul]
    abel
  have hdiss := (mcv_representation_iff (σq := σq qR) (qR := qR) (gradθ := gradθ)
    hρR hθ hp_ne).2 G₀
  exact ⟨hmcv, hdiss⟩

end Papers.arxiv_2312_09892
