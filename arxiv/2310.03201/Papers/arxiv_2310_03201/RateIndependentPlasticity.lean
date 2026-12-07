module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "A Hidden Convexity in
   Continuum Mechanics, with application to classical, continuous-time, rate-(in)dependent
   plasticity", arXiv:2310.03201 (v3), https://arxiv.org/abs/2310.03201v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03201.SpaceTimeCalculus
public import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Rate-Independent Quasi-Static Single-Crystal Plasticity: KKT, Schmid, and Pre-Dual Lagrangian

This module formalizes the foundational structures, slack-variable KKT complementarity
equivalence, canonical Schmid yield law, primal initial-boundary value problem, shifted power-law
potential, pointwise Lagrangian, and pre-dual action functional from Section 5 of Amit Acharya,
*A Hidden Convexity in Continuum Mechanics, with application to classical, continuous-time,
rate-(in)dependent plasticity* (`arXiv:2310.03201v3`), under standard Lean axioms. Pointwise
dual-to-primal stationarity and variational recovery continue in
`Papers.arxiv_2310_03201.RateIndependentPlasticityDtP` and
`Papers.arxiv_2310_03201.RateIndependentPlasticityRecovery`.

## Main declarations

- `Papers.arxiv_2310_03201.kktSlack_iff`, `Papers.arxiv_2310_03201.kktSlack_vec_iff`:
  equivalence between the slack-variable complementarity equations and KKT conditions.
- `Papers.arxiv_2310_03201.elasticDistortion`, `Papers.arxiv_2310_03201.cauchyStress`,
  `Papers.arxiv_2310_03201.resolvedShearStress`, `Papers.arxiv_2310_03201.schmidYieldResponse`:
  elastic distortion, Cauchy stress, resolved shear stress, and canonical Schmid yield law.
- `Papers.arxiv_2310_03201.RateIndependentConstitutiveLaw`,
  `Papers.arxiv_2310_03201.RateIndependentPrimalPoint`,
  `Papers.arxiv_2310_03201.RateIndependentPrimalField`,
  `Papers.arxiv_2310_03201.RateIndependentSideConditions`,
  `Papers.arxiv_2310_03201.RateIndependentWeights`,
  `Papers.arxiv_2310_03201.RateIndependentDualField`,
  `Papers.arxiv_2310_03201.RateIndependentDualJet`,
  `Papers.arxiv_2310_03201.IsRateIndependentPrimalSolution`: Sec. 5 structures and primal IBVP.
- `Papers.arxiv_2310_03201.rateIndependentPotential`,
  `Papers.arxiv_2310_03201.rateIndependentJetPairing`,
  `Papers.arxiv_2310_03201.rateIndependentLagrangian`,
  `Papers.arxiv_2310_03201.rateIndependentPreDual`: shifted power-law potential $H$, linear jet
  pairing, pointwise Lagrangian $\mathcal{L}_H$, and pre-dual action functional $\widehat{S}[U, D]$.

## Source correspondence

- `dual_cont_mech_plasticity.tex`, Sec. 5 (,
  lines 365–429).

## Source note

In `arXiv:2310.03201v3`, line 434 prints $-\Phi_{ij}$ instead of $-\Phi_{rs}$ in the
$\partial \mathcal{L}_H / \partial F_{rs}$ stationarity equation; the DtP module uses the exact
derivative $-\Phi_{rs}$ (matching $-\Phi_{ij} F_{ij}$ in line 420).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Slack-variable KKT complementarity and canonical Schmid yield law -/

section KKTAndSchmid

/-- Equivalence between the quadratic slack-variable complementarity equations and KKT conditions
$Y \le 0$, $r \ge 0$, $r Y = 0$ for a single slip system. -/
theorem kktSlack_iff (Y r : ℝ) :
    (∃ s p : ℝ, Y + s ^ 2 = 0 ∧ r * Y = 0 ∧ r - p ^ 2 = 0) ↔
      (Y ≤ 0 ∧ 0 ≤ r ∧ r * Y = 0) := by
  refine ⟨fun ⟨s, p, hY, hrY, hr⟩ ↦
    ⟨by linarith [sq_nonneg s], by linarith [sq_nonneg p], hrY⟩, fun ⟨hY, hr, hrY⟩ ↦ ?_⟩
  refine ⟨Real.sqrt (-Y), Real.sqrt r, ?_, hrY, ?_⟩
  · rw [Real.sq_sqrt (neg_nonneg.mpr hY)]; ring
  · rw [Real.sq_sqrt hr]; ring

/-- Vectorial equivalence between the slack-variable complementarity equations and KKT
conditions across all $M$ slip systems. -/
theorem kktSlack_vec_iff {M : ℕ} (Y r : EuclideanSpace ℝ (Fin M)) :
    (∃ s p : EuclideanSpace ℝ (Fin M),
        ∀ α : Fin M, Y α + s α ^ 2 = 0 ∧ r α * Y α = 0 ∧ r α - p α ^ 2 = 0) ↔
      ∀ α : Fin M, Y α ≤ 0 ∧ 0 ≤ r α ∧ r α * Y α = 0 := by
  refine ⟨fun ⟨s, p, h⟩ α ↦ (kktSlack_iff (Y α) (r α)).mp ⟨s α, p α, h α⟩, fun h ↦ ?_⟩
  refine ⟨WithLp.toLp 2 fun α ↦ Real.sqrt (-Y α),
    WithLp.toLp 2 fun α ↦ Real.sqrt (r α), fun α ↦ ?_⟩
  obtain ⟨hY, hr, hrY⟩ := h α
  refine ⟨?_, hrY, ?_⟩
  · change Y α + (Real.sqrt (-Y α)) ^ 2 = 0; rw [Real.sq_sqrt (neg_nonneg.mpr hY)]; ring
  · change r α - (Real.sqrt (r α)) ^ 2 = 0; rw [Real.sq_sqrt hr]; ring

/-- Elastic distortion tensor $F^e := F P^{-1}$. -/
def elasticDistortion (F P : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := F * P⁻¹

theorem elasticDistortion_def : elasticDistortion = fun F P ↦ F * P⁻¹ := by rfl

@[simp, grind =] theorem elasticDistortion_apply (F P : Matrix (Fin 3) (Fin 3) ℝ) :
    elasticDistortion F P = F * P⁻¹ := by rfl

/-- Cauchy stress tensor $T := (\det F)^{-1} \mathcal{N} F^{\mathsf{T}}$. -/
def cauchyStress (stressN F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (F.det)⁻¹ • (stressN * Fᵀ)

theorem cauchyStress_def : cauchyStress = fun stressN F ↦ (F.det)⁻¹ • (stressN * Fᵀ) := by rfl

@[simp, grind =] theorem cauchyStress_apply (stressN F : Matrix (Fin 3) (Fin 3) ℝ) :
    cauchyStress stressN F = (F.det)⁻¹ • (stressN * Fᵀ) := by rfl

/-- Schmid resolved shear stress
$\tau = (F^e m)_i T_{ij} (F^{e -\mathsf{T}} n)_j$. -/
def resolvedShearStress (stressN F P : Matrix (Fin 3) (Fin 3) ℝ)
    (m n : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (elasticDistortion F P *ᵥ m.ofLp) i * cauchyStress stressN F i j *
      ((elasticDistortion F P)⁻¹ᵀ *ᵥ n.ofLp) j

theorem resolvedShearStress_def :
    resolvedShearStress = fun stressN F P m n ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      (elasticDistortion F P *ᵥ m.ofLp) i * cauchyStress stressN F i j *
        ((elasticDistortion F P)⁻¹ᵀ *ᵥ n.ofLp) j := by rfl

@[simp, grind =] theorem resolvedShearStress_apply (stressN F P : Matrix (Fin 3) (Fin 3) ℝ)
    (m n : EuclideanSpace ℝ (Fin 3)) :
    resolvedShearStress stressN F P m n = ∑ i : Fin 3, ∑ j : Fin 3,
      (elasticDistortion F P *ᵥ m.ofLp) i * cauchyStress stressN F i j *
        ((elasticDistortion F P)⁻¹ᵀ *ᵥ n.ofLp) j := by rfl

/-- Canonical Schmid yield response $Y^\alpha(F, P, g) = \tau^\alpha - g^\alpha$. -/
def schmidYieldResponse {M : ℕ}
    (stressN : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (m n : Fin M → EuclideanSpace ℝ (Fin 3)) (α : Fin M) (F P : Matrix (Fin 3) (Fin 3) ℝ)
    (g : EuclideanSpace ℝ (Fin M)) : ℝ :=
  resolvedShearStress (stressN F P) F P (m α) (n α) - g α

theorem schmidYieldResponse_def {M : ℕ}
    (stressN : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (m n : Fin M → EuclideanSpace ℝ (Fin 3)) : schmidYieldResponse stressN m n =
      fun α F P g ↦ resolvedShearStress (stressN F P) F P (m α) (n α) - g α := by rfl

@[simp, grind =] theorem schmidYieldResponse_apply {M : ℕ}
    (stressN : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (m n : Fin M → EuclideanSpace ℝ (Fin 3)) (α : Fin M) (F P : Matrix (Fin 3) (Fin 3) ℝ)
    (g : EuclideanSpace ℝ (Fin M)) : schmidYieldResponse stressN m n α F P g =
      resolvedShearStress (stressN F P) F P (m α) (n α) - g α := by rfl

/-- Algebraic simplification of `resolvedShearStress` for invertible $F$ and $P$. -/
theorem resolvedShearStress_eq_of_isUnit {stressN F P : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsUnit F) (hP : IsUnit P) (m n : EuclideanSpace ℝ (Fin 3)) :
    resolvedShearStress stressN F P m n =
      (F.det)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3,
        (elasticDistortion F P *ᵥ m.ofLp) i * (stressN * Pᵀ) i j * n j := by
  have hFd : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hFe_inv : (elasticDistortion F P)⁻¹ = P * F⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [elasticDistortion_apply, Matrix.mul_assoc, ← Matrix.mul_assoc P⁻¹ P F⁻¹,
      Matrix.nonsing_inv_mul P hPd, Matrix.one_mul, Matrix.mul_nonsing_inv F hFd]
  have hFT : Fᵀ * (elasticDistortion F P)⁻¹ᵀ = Pᵀ := by
    rw [hFe_inv, Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul F hFd, Matrix.transpose_one, Matrix.one_mul]
  have hsum : ∀ (u v : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
      (∑ i : Fin 3, ∑ j : Fin 3, u i * A i j * v j) = u ⬝ᵥ (A *ᵥ v) := fun u v A ↦ by
    rw [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [resolvedShearStress_apply, hsum, cauchyStress_apply, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  congr 1
  rw [Matrix.mulVec_mulVec n.ofLp (stressN * Fᵀ) ((elasticDistortion F P)⁻¹ᵀ),
    Matrix.mul_assoc stressN Fᵀ (elasticDistortion F P)⁻¹ᵀ, hFT, ← hsum]

/-- Simplified canonical Schmid yield response for invertible $F$ and $P$. -/
theorem schmidYieldResponse_eq_of_isUnit {M : ℕ}
    (stressN : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (m n : Fin M → EuclideanSpace ℝ (Fin 3)) {α : Fin M} {F P : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsUnit F) (hP : IsUnit P) (g : EuclideanSpace ℝ (Fin M)) :
    schmidYieldResponse stressN m n α F P g =
      (F.det)⁻¹ * (∑ i : Fin 3, ∑ j : Fin 3,
        (elasticDistortion F P *ᵥ (m α).ofLp) i * (stressN F P * Pᵀ) i j * n α j) - g α := by
  rw [schmidYieldResponse_apply, resolvedShearStress_eq_of_isUnit hF hP]

end KKTAndSchmid

/-! ### 2. Constitutive, primal, side-condition, weight, and dual structures -/

section Structures

/-- Constitutive response functions and slip geometry for rate-independent single-crystal
plasticity with `M` slip systems. -/
@[ext] structure RateIndependentConstitutiveLaw (M : ℕ) where
  /-- First Piola–Kirchhoff stress $\mathcal{N}(F, P)$. -/
  stressN : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- Unstretched slip direction $m^\alpha$. -/ slipDir : Fin M → EuclideanSpace ℝ (Fin 3)
  /-- Unstretched slip normal $n^\alpha$. -/ slipNormal : Fin M → EuclideanSpace ℝ (Fin 3)
  /-- Hardening matrix $h_{\alpha\beta}(g)$. -/
  hardening : Fin M → Fin M → EuclideanSpace ℝ (Fin M) → ℝ
  /-- Yield response $Y^\alpha(F, P, g)$. -/
  yieldFunc :
    Fin M → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ → EuclideanSpace ℝ (Fin M) → ℝ

/-- Zero element of `RateIndependentConstitutiveLaw`. -/
scoped instance (M : ℕ) : Zero (RateIndependentConstitutiveLaw M) := ⟨⟨0, 0, 0, 0, 0⟩⟩
scoped instance (M : ℕ) : Nontrivial (RateIndependentConstitutiveLaw M) :=
  ⟨0, ⟨fun _ _ ↦ 1, 0, 0, 0, 0⟩,
    fun h ↦ zero_ne_one (congrArg (fun L : RateIndependentConstitutiveLaw M ↦ L.stressN 0 0 0 0) h)⟩

/-- Pointwise value $U = (y, F, P, g, r, s, p)$ of the primal array. -/
@[ext] structure RateIndependentPrimalPoint (M : ℕ) where
  /-- Position $y \in \mathbb{R}^3$. -/ y : EuclideanSpace ℝ (Fin 3)
  /-- Deformation gradient $F$. -/ F : Matrix (Fin 3) (Fin 3) ℝ
  /-- Plastic distortion $P$. -/ P : Matrix (Fin 3) (Fin 3) ℝ
  /-- Slip-system strengths $g$. -/ g : EuclideanSpace ℝ (Fin M)
  /-- Slip rates $r$. -/ r : EuclideanSpace ℝ (Fin M)
  /-- Yield slacks $s$. -/ s : EuclideanSpace ℝ (Fin M)
  /-- Slip-rate slacks $p$. -/ p : EuclideanSpace ℝ (Fin M)

/-- Zero element of `RateIndependentPrimalPoint`. -/
scoped instance (M : ℕ) : Zero (RateIndependentPrimalPoint M) := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩
/-- Componentwise addition on `RateIndependentPrimalPoint`. -/
scoped instance (M : ℕ) : Add (RateIndependentPrimalPoint M) :=
  ⟨fun a b ↦ ⟨a.y + b.y, a.F + b.F, a.P + b.P, a.g + b.g, a.r + b.r, a.s + b.s, a.p + b.p⟩⟩
/-- Componentwise real scalar multiplication on `RateIndependentPrimalPoint`. -/
scoped instance (M : ℕ) : SMul ℝ (RateIndependentPrimalPoint M) :=
  ⟨fun c a ↦ ⟨c • a.y, c • a.F, c • a.P, c • a.g, c • a.r, c • a.s, c • a.p⟩⟩
scoped instance (M : ℕ) : Nontrivial (RateIndependentPrimalPoint M) := by
  refine ⟨0, ⟨EuclideanSpace.single 0 1, 0, 0, 0, 0, 0, 0⟩, fun h ↦ ?_⟩
  have h0 := congrArg (fun u : RateIndependentPrimalPoint M ↦ u.y 0) h
  change (0 : EuclideanSpace ℝ (Fin 3)) 0 = (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 at h0
  simp at h0

/-- Space-time primal field $U(x, t) = (y, F, P, g, r, s, p)(x, t)$. -/
@[ext] structure RateIndependentPrimalField (M : ℕ) where
  /-- Position field $y(x, t)$. -/ y : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Deformation gradient field $F(x, t)$. -/
  F : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- Plastic distortion field $P(x, t)$. -/
  P : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- Strength field $g(x, t)$. -/ g : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin M)
  /-- Slip-rate field $r(x, t)$. -/ r : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin M)
  /-- Yield-slack field $s(x, t)$. -/ s : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin M)
  /-- Slip-slack field $p(x, t)$. -/ p : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin M)

/-- Zero element of `RateIndependentPrimalField`. -/
scoped instance (M : ℕ) : Zero (RateIndependentPrimalField M) := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩
scoped instance (M : ℕ) : Nontrivial (RateIndependentPrimalField M) := by
  refine ⟨0, ⟨fun _ _ ↦ EuclideanSpace.single 0 1, 0, 0, 0, 0, 0, 0⟩, fun h ↦ ?_⟩
  have h0 := congrArg (fun U : RateIndependentPrimalField M ↦ U.y 0 0 0) h
  change (0 : EuclideanSpace ℝ (Fin 3)) 0 = (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 at h0
  simp at h0

/-- Pointwise evaluation of a `RateIndependentPrimalField` at `(x, t)`. -/
def RateIndependentPrimalField.atPoint {M : ℕ} (U : RateIndependentPrimalField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : RateIndependentPrimalPoint M :=
  ⟨U.y x t, U.F x t, U.P x t, U.g x t, U.r x t, U.s x t, U.p x t⟩

theorem RateIndependentPrimalField.atPoint_def {M : ℕ} (U : RateIndependentPrimalField M) :
    U.atPoint = fun x t ↦ ⟨U.y x t, U.F x t, U.P x t, U.g x t, U.r x t, U.s x t, U.p x t⟩ := by
  rfl

@[simp, grind =] theorem RateIndependentPrimalField.atPoint_apply {M : ℕ}
    (U : RateIndependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    U.atPoint x t = ⟨U.y x t, U.F x t, U.P x t, U.g x t, U.r x t, U.s x t, U.p x t⟩ := by rfl

/-- Prescribed traction, boundary position, and initial plastic distortion and strengths. -/
@[ext] structure RateIndependentSideConditions (M : ℕ) where
  /-- Traction $\bar{t}(x, t)$. -/
  tractionBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Boundary position $y^{(b)}(x, t)$. -/
  yBdry : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Initial plastic distortion $P^{(0)}(x)$. -/
  P0 : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ
  /-- Initial strengths $g^{(0)}(x)$. -/ g0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin M)

/-- Zero element of `RateIndependentSideConditions`. -/
scoped instance (M : ℕ) : Zero (RateIndependentSideConditions M) := ⟨⟨0, 0, 0, 0⟩⟩
scoped instance (M : ℕ) : Nontrivial (RateIndependentSideConditions M) := by
  refine ⟨0, ⟨fun _ _ ↦ EuclideanSpace.single 0 1, 0, 0, 0⟩, fun h ↦ ?_⟩
  have h0 := congrArg (fun b : RateIndependentSideConditions M ↦ b.tractionBar 0 0 0) h
  change (0 : EuclideanSpace ℝ (Fin 3)) 0 = (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 at h0
  simp at h0

/-- Quadratic and power-law weights and exponent in the auxiliary potential $H$. -/
@[ext] structure RateIndependentWeights where
  /-- Weight $a_y$. -/ ay : ℝ
  /-- Weight $a_F$. -/ aF : ℝ
  /-- Weight $a_P$. -/ aP : ℝ
  /-- Weight $a_g$. -/ ag : ℝ
  /-- Weight $a_r$. -/ ar : ℝ
  /-- Weight $a_s$. -/ as_ : ℝ
  /-- Weight $a_p$. -/ ap : ℝ
  /-- Weight $b_F$. -/ bF : ℝ
  /-- Weight $b_P$. -/ bP : ℝ
  /-- Weight $b_g$. -/ bg : ℝ
  /-- Exponent $p$. -/ p : ℝ

/-- Zero element of `RateIndependentWeights`. -/
scoped instance : Zero RateIndependentWeights := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
scoped instance : Nontrivial RateIndependentWeights :=
  ⟨0, ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, fun h ↦ zero_ne_one (congrArg RateIndependentWeights.ay h)⟩

/-- Space-time dual Lagrange multiplier fields $D = (\gamma, \Phi, \Pi, \Gamma, \mu, \rho, \nu)$. -/
@[ext] structure RateIndependentDualField (M : ℕ) where
  /-- Multiplier $\gamma(x, t)$. -/ gamma : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- Multiplier $\Phi(x, t)$. -/ Phi : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- Multiplier $\Pi(x, t)$. -/ Pi : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  /-- Multiplier $\Gamma(x, t)$. -/
  CapGamma : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin M)
  /-- Multiplier $\mu(x, t)$. -/ mu : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin M)
  /-- Multiplier $\rho(x, t)$. -/ rho : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin M)
  /-- Multiplier $\nu(x, t)$. -/ nu : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin M)

/-- Zero element of `RateIndependentDualField`. -/
scoped instance (M : ℕ) : Zero (RateIndependentDualField M) := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩
/-- Componentwise addition on `RateIndependentDualField`. -/
scoped instance (M : ℕ) : Add (RateIndependentDualField M) :=
  ⟨fun a b ↦ ⟨a.gamma + b.gamma, a.Phi + b.Phi, a.Pi + b.Pi, a.CapGamma + b.CapGamma,
    a.mu + b.mu, a.rho + b.rho, a.nu + b.nu⟩⟩
/-- Componentwise real scalar multiplication on `RateIndependentDualField`. -/
scoped instance (M : ℕ) : SMul ℝ (RateIndependentDualField M) :=
  ⟨fun c a ↦ ⟨c • a.gamma, c • a.Phi, c • a.Pi, c • a.CapGamma,
    c • a.mu, c • a.rho, c • a.nu⟩⟩
scoped instance (M : ℕ) : Nontrivial (RateIndependentDualField M) := by
  refine ⟨0, ⟨fun _ _ ↦ EuclideanSpace.single 0 1, 0, 0, 0, 0, 0, 0⟩, fun h ↦ ?_⟩
  have h0 := congrArg (fun D : RateIndependentDualField M ↦ D.gamma 0 0 0) h
  change (0 : EuclideanSpace ℝ (Fin 3)) 0 = (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 at h0
  simp at h0

/-- Pointwise dual jet
$\mathcal{D} = (\nabla \gamma, \partial_t \Pi, \Pi, \mathrm{div}\,\Phi, \Phi, \rho, \mu, \nu,
\partial_t \Gamma, \Gamma)$. -/
@[ext] structure RateIndependentDualJet (M : ℕ) where
  /-- Gradient $\nabla \gamma$. -/ gradGamma : Matrix (Fin 3) (Fin 3) ℝ
  /-- Derivative $\partial_t \Pi$. -/ dtPi : Matrix (Fin 3) (Fin 3) ℝ
  /-- Multiplier $\Pi$. -/ Pi : Matrix (Fin 3) (Fin 3) ℝ
  /-- Divergence $\mathrm{div}\,\Phi$. -/ divPhi : EuclideanSpace ℝ (Fin 3)
  /-- Multiplier $\Phi$. -/ Phi : Matrix (Fin 3) (Fin 3) ℝ
  /-- Multiplier $\rho$. -/ rho : EuclideanSpace ℝ (Fin M)
  /-- Multiplier $\mu$. -/ mu : EuclideanSpace ℝ (Fin M)
  /-- Multiplier $\nu$. -/ nu : EuclideanSpace ℝ (Fin M)
  /-- Derivative $\partial_t \Gamma$. -/ dtCapGamma : EuclideanSpace ℝ (Fin M)
  /-- Multiplier $\Gamma$. -/ CapGamma : EuclideanSpace ℝ (Fin M)

/-- Zero element of `RateIndependentDualJet`. -/
scoped instance (M : ℕ) : Zero (RateIndependentDualJet M) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
/-- Componentwise addition on `RateIndependentDualJet`. -/
scoped instance (M : ℕ) : Add (RateIndependentDualJet M) :=
  ⟨fun a b ↦ ⟨a.gradGamma + b.gradGamma, a.dtPi + b.dtPi, a.Pi + b.Pi, a.divPhi + b.divPhi,
    a.Phi + b.Phi, a.rho + b.rho, a.mu + b.mu, a.nu + b.nu, a.dtCapGamma + b.dtCapGamma,
    a.CapGamma + b.CapGamma⟩⟩
/-- Componentwise real scalar multiplication on `RateIndependentDualJet`. -/
scoped instance (M : ℕ) : SMul ℝ (RateIndependentDualJet M) :=
  ⟨fun c a ↦ ⟨c • a.gradGamma, c • a.dtPi, c • a.Pi, c • a.divPhi, c • a.Phi, c • a.rho,
    c • a.mu, c • a.nu, c • a.dtCapGamma, c • a.CapGamma⟩⟩
scoped instance (M : ℕ) : Nontrivial (RateIndependentDualJet M) := by
  refine ⟨0, ⟨0, 0, 0, EuclideanSpace.single 0 1, 0, 0, 0, 0, 0, 0⟩, fun h ↦ ?_⟩
  have h0 := congrArg (fun d : RateIndependentDualJet M ↦ d.divPhi 0) h
  change (0 : EuclideanSpace ℝ (Fin 3)) 0 = (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 at h0
  simp at h0

/-- Regularity predicate on a rate-independent dual field `D`: $C^1$ for differentiated
multipliers $(\gamma, \Phi, \Pi, \Gamma)$ and continuity for $(\mu, \rho, \nu)$. -/
def RateIndependentDualC1 {M : ℕ} (D : RateIndependentDualField M) : Prop :=
  ContDiff ℝ 1 (uncurry D.gamma) ∧ ContDiff ℝ 1 (uncurry D.Phi) ∧
    ContDiff ℝ 1 (uncurry D.Pi) ∧ ContDiff ℝ 1 (uncurry D.CapGamma) ∧
    Continuous (uncurry D.mu) ∧ Continuous (uncurry D.rho) ∧ Continuous (uncurry D.nu)

/-- Evaluation of the space-time dual jet $\mathcal{D}(x, t)$ generated by `D`. -/
def rateIndependentDualJetAt {M : ℕ} (D : RateIndependentDualField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : RateIndependentDualJet M where
  gradGamma := Matrix.of fun i j ↦ spatialPartial j (fun z ↦ D.gamma z t i) x
  dtPi := Matrix.of fun i j ↦ timePartial (fun z s ↦ D.Pi z s i j) x t
  Pi := D.Pi x t
  divPhi := WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, spatialPartial j (fun z ↦ D.Phi z t i j) x
  Phi := D.Phi x t
  rho := D.rho x t
  mu := D.mu x t
  nu := D.nu x t
  dtCapGamma := WithLp.toLp 2 fun α ↦ timePartial (fun z s ↦ D.CapGamma z s α) x t
  CapGamma := D.CapGamma x t

theorem rateIndependentDualJetAt_def {M : ℕ} (D : RateIndependentDualField M) :
    rateIndependentDualJetAt D = fun x t ↦
      { gradGamma := Matrix.of fun i j ↦ spatialPartial j (fun z ↦ D.gamma z t i) x
        dtPi := Matrix.of fun i j ↦ timePartial (fun z s ↦ D.Pi z s i j) x t
        Pi := D.Pi x t
        divPhi := WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, spatialPartial j (fun z ↦ D.Phi z t i j) x
        Phi := D.Phi x t
        rho := D.rho x t
        mu := D.mu x t
        nu := D.nu x t
        dtCapGamma := WithLp.toLp 2 fun α ↦ timePartial (fun z s ↦ D.CapGamma z s α) x t
        CapGamma := D.CapGamma x t } := by rfl

@[simp, grind =] theorem rateIndependentDualJetAt_apply {M : ℕ} (D : RateIndependentDualField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rateIndependentDualJetAt D x t =
      { gradGamma := Matrix.of fun i j ↦ spatialPartial j (fun z ↦ D.gamma z t i) x
        dtPi := Matrix.of fun i j ↦ timePartial (fun z s ↦ D.Pi z s i j) x t
        Pi := D.Pi x t
        divPhi := WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, spatialPartial j (fun z ↦ D.Phi z t i j) x
        Phi := D.Phi x t
        rho := D.rho x t
        mu := D.mu x t
        nu := D.nu x t
        dtCapGamma := WithLp.toLp 2 fun α ↦ timePartial (fun z s ↦ D.CapGamma z s α) x t
        CapGamma := D.CapGamma x t } := by rfl

/-- Evaluation of `rateIndependentDualJetAt` at the zero dual field vanishes. -/
theorem rateIndependentDualJetAt_zero {M : ℕ} (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rateIndependentDualJetAt (0 : RateIndependentDualField M) x t = 0 := by
  ext i j
  · change spatialPartial j (fun _ ↦ (0 : ℝ)) x = 0; rw [spatialPartial_zero]
  · change timePartial (fun _ _ ↦ (0 : ℝ)) x t = 0; rw [timePartial_zero]
  · rfl
  · change (∑ k : Fin 3, spatialPartial k (fun _ ↦ (0 : ℝ)) x) = 0; simp
  · rfl
  · rfl
  · rfl
  · rfl
  · change timePartial (fun _ _ ↦ (0 : ℝ)) x t = 0; rw [timePartial_zero]
  · rfl

private lemma contDiff_matEntry (i j : Fin 3) :
    ContDiff ℝ (1 : ℕ∞ω) (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) := by
  have heq : (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) =
      frobInnerCLM (Matrix.single i j (1 : ℝ)) := by
    ext Q; rw [frobInnerCLM_apply, Matrix.frobInner_eq_sum, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro r _ hr; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [heq]; exact (frobInnerCLM (Matrix.single i j (1 : ℝ))).contDiff

/-- Linearity of `rateIndependentDualJetAt` along affine perturbations $D + \varepsilon \delta D$
when `D` and `δD` satisfy `RateIndependentDualC1`. -/
theorem rateIndependentDualJetAt_add_smul {M : ℕ} {D δD : RateIndependentDualField M}
    (hD : RateIndependentDualC1 D) (hδD : RateIndependentDualC1 δD)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rateIndependentDualJetAt (D + ε • δD) x t =
      rateIndependentDualJetAt D x t + ε • rateIndependentDualJetAt δD x t := by
  obtain ⟨hDg, hDPhi, hDPi, hDGam, -⟩ := hD
  obtain ⟨hδg, hδPhi, hδPi, hδGam, -⟩ := hδD
  have hsp : ∀ (f g : EuclideanSpace ℝ (Fin 3) → ℝ) (j : Fin 3),
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      spatialPartial j (fun z ↦ f z + ε * g z) x =
        spatialPartial j f x + ε * spatialPartial j g x := fun f g j hf hg ↦ by
    simp only [spatialPartial_apply]
    have hfd : HasFDerivAt (fun z ↦ f z + ε * g z) (fderiv ℝ f x + ε • fderiv ℝ g x) x :=
      hf.hasFDerivAt.add (hg.hasFDerivAt.const_smul ε)
    rw [hfd.fderiv]; simp [smul_eq_mul]
  have htp : ∀ (f g : ℝ → ℝ), DifferentiableAt ℝ f t → DifferentiableAt ℝ g t →
      deriv (fun s ↦ f s + ε * g s) t = deriv f t + ε * deriv g t := fun f g hf hg ↦
    HasDerivAt.deriv (HasDerivAt.add hf.hasDerivAt (HasDerivAt.const_mul ε hg.hasDerivAt))
  ext i j
  · change spatialPartial j (fun z ↦ D.gamma z t i + ε * δD.gamma z t i) x =
      spatialPartial j (fun z ↦ D.gamma z t i) x + ε * spatialPartial j (fun z ↦ δD.gamma z t i) x
    exact hsp _ _ j
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (contDiff_spaceSlice hDg t)).contDiffAt.differentiableAt one_ne_zero)
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (contDiff_spaceSlice hδg t)).contDiffAt.differentiableAt one_ne_zero)
  · change timePartial (fun z s ↦ D.Pi z s i j + ε * δD.Pi z s i j) x t =
      timePartial (fun z s ↦ D.Pi z s i j) x t + ε * timePartial (fun z s ↦ δD.Pi z s i j) x t
    simp only [timePartial_apply]
    exact htp _ _ (((contDiff_matEntry i j).comp
        (contDiff_timeSlice hDPi x)).contDiffAt.differentiableAt one_ne_zero)
      (((contDiff_matEntry i j).comp
        (contDiff_timeSlice hδPi x)).contDiffAt.differentiableAt one_ne_zero)
  · rfl
  · change ∑ k : Fin 3, spatialPartial k (fun z ↦ D.Phi z t i k + ε * δD.Phi z t i k) x =
      (∑ k : Fin 3, spatialPartial k (fun z ↦ D.Phi z t i k) x) +
        ε * ∑ k : Fin 3, spatialPartial k (fun z ↦ δD.Phi z t i k) x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hsp _ _ k
      (((contDiff_matEntry i k).comp
        (contDiff_spaceSlice hDPhi t)).contDiffAt.differentiableAt one_ne_zero)
      (((contDiff_matEntry i k).comp
        (contDiff_spaceSlice hδPhi t)).contDiffAt.differentiableAt one_ne_zero)
  · rfl
  · rfl
  · rfl
  · rfl
  · change timePartial (fun z s ↦ (D.CapGamma z s).ofLp i + ε * (δD.CapGamma z s).ofLp i) x t =
      timePartial (fun z s ↦ (D.CapGamma z s).ofLp i) x t +
        ε * timePartial (fun z s ↦ (δD.CapGamma z s).ofLp i) x t
    simp only [timePartial_apply]
    exact htp _ _
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).contDiff.comp
        (contDiff_timeSlice hDGam x)).contDiffAt.differentiableAt one_ne_zero)
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).contDiff.comp
        (contDiff_timeSlice hδGam x)).contDiffAt.differentiableAt one_ne_zero)
  · rfl

end Structures

/-! ### 3. Primal rate-independent quasi-static single-crystal plasticity system -/

section PrimalSystem

/-- Quasi-static equilibrium residual $\sum_j \partial_j \mathcal{N}_{ij}(F, P)$. -/
def riEquilibriumResidual {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (U : RateIndependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, spatialPartial j (fun z ↦ law.stressN (U.F z t) (U.P z t) i j) x

theorem riEquilibriumResidual_def {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (U : RateIndependentPrimalField M) : riEquilibriumResidual law U = fun x t i ↦
      ∑ j : Fin 3, spatialPartial j (fun z ↦ law.stressN (U.F z t) (U.P z t) i j) x := by rfl

@[simp, grind =] theorem riEquilibriumResidual_apply {M : ℕ}
    (law : RateIndependentConstitutiveLaw M) (U : RateIndependentPrimalField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) : riEquilibriumResidual law U x t i =
      ∑ j : Fin 3, spatialPartial j (fun z ↦ law.stressN (U.F z t) (U.P z t) i j) x := by rfl

/-- Plastic distortion evolution residual
$\dot{P}_{ij} - \sum_\alpha r^\alpha m^\alpha_i \sum_k n^\alpha_k P_{kj}$. -/
def riPlasticFlowResidual {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (U : RateIndependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 3) : ℝ :=
  timePartial (fun z s ↦ U.P z s i j) x t -
    ∑ α : Fin M, U.r x t α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P x t k j

theorem riPlasticFlowResidual_def {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (U : RateIndependentPrimalField M) : riPlasticFlowResidual law U = fun x t i j ↦
      timePartial (fun z s ↦ U.P z s i j) x t - ∑ α : Fin M, U.r x t α * law.slipDir α i *
        ∑ k : Fin 3, law.slipNormal α k * U.P x t k j := by rfl

@[simp, grind =] theorem riPlasticFlowResidual_apply {M : ℕ}
    (law : RateIndependentConstitutiveLaw M) (U : RateIndependentPrimalField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 3) :
    riPlasticFlowResidual law U x t i j = timePartial (fun z s ↦ U.P z s i j) x t -
      ∑ α : Fin M, U.r x t α * law.slipDir α i *
        ∑ k : Fin 3, law.slipNormal α k * U.P x t k j := by rfl

/-- Slip-system strength hardening residual
$\dot{g}_\alpha - \sum_\beta h_{\alpha\beta}(g) r^\beta$. -/
def riHardeningResidual {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (U : RateIndependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (α : Fin M) : ℝ :=
  timePartial (fun z s ↦ U.g z s α) x t -
    ∑ β : Fin M, law.hardening α β (U.g x t) * U.r x t β

theorem riHardeningResidual_def {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (U : RateIndependentPrimalField M) : riHardeningResidual law U = fun x t α ↦
      timePartial (fun z s ↦ U.g z s α) x t -
        ∑ β : Fin M, law.hardening α β (U.g x t) * U.r x t β := by rfl

@[simp, grind =] theorem riHardeningResidual_apply {M : ℕ}
    (law : RateIndependentConstitutiveLaw M) (U : RateIndependentPrimalField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (α : Fin M) : riHardeningResidual law U x t α =
      timePartial (fun z s ↦ U.g z s α) x t -
        ∑ β : Fin M, law.hardening α β (U.g x t) * U.r x t β := by rfl

/-- Deformation-gradient compatibility residual $\partial_j y_i - F_{ij}$. -/
def riDeformationGradResidual {M : ℕ} (U : RateIndependentPrimalField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 3) : ℝ :=
  spatialPartial j (fun z ↦ U.y z t i) x - U.F x t i j

theorem riDeformationGradResidual_def {M : ℕ} (U : RateIndependentPrimalField M) :
    riDeformationGradResidual U =
      fun x t i j ↦ spatialPartial j (fun z ↦ U.y z t i) x - U.F x t i j := by rfl

@[simp, grind =] theorem riDeformationGradResidual_apply {M : ℕ}
    (U : RateIndependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 3) :
    riDeformationGradResidual U x t i j =
      spatialPartial j (fun z ↦ U.y z t i) x - U.F x t i j := by rfl

/-- Traction boundary residual $\sum_j \mathcal{N}_{ij}(F, P) n_j - \bar{t}_i$. -/
def riTractionBdryResidual {M : ℕ} (DΩ : GaussGreenBundle 3)
    (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M)
    (U : RateIndependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) : ℝ :=
  (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) - bc.tractionBar x t i

theorem riTractionBdryResidual_def {M : ℕ} (DΩ : GaussGreenBundle 3)
    (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M)
    (U : RateIndependentPrimalField M) : riTractionBdryResidual DΩ law bc U = fun x t i ↦
      (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) -
        bc.tractionBar x t i := by rfl

@[simp, grind =] theorem riTractionBdryResidual_apply {M : ℕ} (DΩ : GaussGreenBundle 3)
    (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M)
    (U : RateIndependentPrimalField M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) :
    riTractionBdryResidual DΩ law bc U x t i =
      (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) -
        bc.tractionBar x t i := by rfl

/-- Strong primal solution predicate for rate-independent quasi-static single-crystal plasticity
on $\Omega \times (0, T)$, bundling the 7 interior equations (`eq:primal_ri`), traction and
displacement boundary conditions (`eq:primal_ri_bc`), initial conditions (`eq:eq:primal_ri_ic`),
and pointwise interior differentiability of the primal fields and Piola–Kirchhoff stress
components on $\Omega \times (0, T)$. -/
def IsRateIndependentPrimalSolution {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M)
    (U : RateIndependentPrimalField M) : Prop :=
  (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, riEquilibriumResidual law U x t i = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, riPlasticFlowResidual law U x t i j = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M, riHardeningResidual law U x t α = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, riDeformationGradResidual U x t i j = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M,
      law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2 = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M,
      U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M, U.r x t α - U.p x t α ^ 2 = 0) ∧
    (∀ x ∈ bdryTraction, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3,
      riTractionBdryResidual DΩ law bc U x t i = 0) ∧
    (∀ x ∈ bdryDisp, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, U.y x t i = bc.yBdry x t i) ∧
    (∀ x ∈ Ω, ∀ i j : Fin 3, U.P x 0 i j = bc.P0 x i j) ∧
    (∀ x ∈ Ω, ∀ α : Fin M, U.g x 0 α = bc.g0 x α) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun z ↦ law.stressN (U.F z t) (U.P z t) i j) x) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun z ↦ U.y z t) x) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ U.P x s i j) t) ∧
    (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U.g x s) t)

theorem isRateIndependentPrimalSolution_def {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M) :
    IsRateIndependentPrimalSolution Ω bdryTraction bdryDisp DΩ T law bc = fun U ↦
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, riEquilibriumResidual law U x t i = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, riPlasticFlowResidual law U x t i j = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M, riHardeningResidual law U x t α = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, riDeformationGradResidual U x t i j = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M,
          law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2 = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M,
          U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M, U.r x t α - U.p x t α ^ 2 = 0) ∧
        (∀ x ∈ bdryTraction, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3,
          riTractionBdryResidual DΩ law bc U x t i = 0) ∧
        (∀ x ∈ bdryDisp, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, U.y x t i = bc.yBdry x t i) ∧
        (∀ x ∈ Ω, ∀ i j : Fin 3, U.P x 0 i j = bc.P0 x i j) ∧
        (∀ x ∈ Ω, ∀ α : Fin M, U.g x 0 α = bc.g0 x α) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3,
          DifferentiableAt ℝ (fun z ↦ law.stressN (U.F z t) (U.P z t) i j) x) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun z ↦ U.y z t) x) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ U.P x s i j) t) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U.g x s) t) := by rfl

@[grind =] theorem isRateIndependentPrimalSolution_iff {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M)
    (U : RateIndependentPrimalField M) :
    IsRateIndependentPrimalSolution Ω bdryTraction bdryDisp DΩ T law bc U ↔
      (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, riEquilibriumResidual law U x t i = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, riPlasticFlowResidual law U x t i j = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M, riHardeningResidual law U x t α = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, riDeformationGradResidual U x t i j = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M,
          law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2 = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M,
          U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ α : Fin M, U.r x t α - U.p x t α ^ 2 = 0) ∧
        (∀ x ∈ bdryTraction, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3,
          riTractionBdryResidual DΩ law bc U x t i = 0) ∧
        (∀ x ∈ bdryDisp, ∀ t ∈ Ioo 0 T, ∀ i : Fin 3, U.y x t i = bc.yBdry x t i) ∧
        (∀ x ∈ Ω, ∀ i j : Fin 3, U.P x 0 i j = bc.P0 x i j) ∧
        (∀ x ∈ Ω, ∀ α : Fin M, U.g x 0 α = bc.g0 x α) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3,
          DifferentiableAt ℝ (fun z ↦ law.stressN (U.F z t) (U.P z t) i j) x) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun z ↦ U.y z t) x) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ U.P x s i j) t) ∧
        (∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ U.g x s) t) := by rfl

end PrimalSystem

/-! ### 4. Shifted power-law potential, Lagrangian, and pre-dual functional -/

section LagrangianAndPreDual

/-- Shifted quadratic plus power-law auxiliary potential $H(y, F, P, g, r, s, p, x, t)$. -/
def rateIndependentPotential {M : ℕ} (W : RateIndependentWeights)
    (UBar : RateIndependentPrimalField M) (U : RateIndependentPrimalPoint M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * W.ay * ‖U.y - UBar.y x t‖ ^ 2 +
    (1 / 2 : ℝ) * W.ar * ‖U.r - UBar.r x t‖ ^ 2 +
    (1 / 2 : ℝ) * W.as_ * ‖U.s - UBar.s x t‖ ^ 2 +
    (1 / 2 : ℝ) * W.ap * ‖U.p - UBar.p x t‖ ^ 2 +
    shiftedPowerPotential W.aF W.bF W.p (UBar.F x t) U.F +
    shiftedPowerPotential W.aP W.bP W.p (UBar.P x t) U.P +
    shiftedPowerPotential W.ag W.bg W.p (UBar.g x t) U.g

theorem rateIndependentPotential_def {M : ℕ} (W : RateIndependentWeights)
    (UBar : RateIndependentPrimalField M) : rateIndependentPotential W UBar = fun U x t ↦
      (1 / 2 : ℝ) * W.ay * ‖U.y - UBar.y x t‖ ^ 2 +
        (1 / 2 : ℝ) * W.ar * ‖U.r - UBar.r x t‖ ^ 2 +
        (1 / 2 : ℝ) * W.as_ * ‖U.s - UBar.s x t‖ ^ 2 +
        (1 / 2 : ℝ) * W.ap * ‖U.p - UBar.p x t‖ ^ 2 +
        shiftedPowerPotential W.aF W.bF W.p (UBar.F x t) U.F +
        shiftedPowerPotential W.aP W.bP W.p (UBar.P x t) U.P +
        shiftedPowerPotential W.ag W.bg W.p (UBar.g x t) U.g := by rfl

@[simp, grind =] theorem rateIndependentPotential_apply {M : ℕ} (W : RateIndependentWeights)
    (UBar : RateIndependentPrimalField M) (U : RateIndependentPrimalPoint M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : rateIndependentPotential W UBar U x t =
      (1 / 2 : ℝ) * W.ay * ‖U.y - UBar.y x t‖ ^ 2 +
        (1 / 2 : ℝ) * W.ar * ‖U.r - UBar.r x t‖ ^ 2 +
        (1 / 2 : ℝ) * W.as_ * ‖U.s - UBar.s x t‖ ^ 2 +
        (1 / 2 : ℝ) * W.ap * ‖U.p - UBar.p x t‖ ^ 2 +
        shiftedPowerPotential W.aF W.bF W.p (UBar.F x t) U.F +
        shiftedPowerPotential W.aP W.bP W.p (UBar.P x t) U.P +
        shiftedPowerPotential W.ag W.bg W.p (UBar.g x t) U.g := by rfl

/-- Linear jet-pairing part $\mathcal{L}_H(U, \mathcal{D}, x, t) - H(U, x, t)$. -/
def rateIndependentJetPairing {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (U : RateIndependentPrimalPoint M) (δ𝒟 : RateIndependentDualJet M) : ℝ :=
  -(∑ i : Fin 3, ∑ j : Fin 3, law.stressN U.F U.P i j * δ𝒟.gradGamma i j) -
    (∑ i : Fin 3, ∑ j : Fin 3, U.P i j * δ𝒟.dtPi i j) -
    (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Pi i j *
      ∑ α : Fin M, U.r α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) -
    ((∑ i : Fin 3, U.y i * δ𝒟.divPhi i) + (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Phi i j * U.F i j) +
      (∑ α : Fin M, U.g α * δ𝒟.dtCapGamma α) +
      (∑ α : Fin M, ∑ β : Fin M, δ𝒟.CapGamma α * law.hardening α β U.g * U.r β)) +
    ∑ α : Fin M,
      (δ𝒟.rho α * law.yieldFunc α U.F U.P U.g + δ𝒟.rho α * U.s α ^ 2 +
        U.r α * law.yieldFunc α U.F U.P U.g * δ𝒟.mu α + U.r α * δ𝒟.nu α -
        δ𝒟.nu α * U.p α ^ 2)

theorem rateIndependentJetPairing_def {M : ℕ} (law : RateIndependentConstitutiveLaw M) :
    rateIndependentJetPairing law = fun U δ𝒟 ↦
      -(∑ i : Fin 3, ∑ j : Fin 3, law.stressN U.F U.P i j * δ𝒟.gradGamma i j) -
        (∑ i : Fin 3, ∑ j : Fin 3, U.P i j * δ𝒟.dtPi i j) -
        (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Pi i j *
          ∑ α : Fin M, U.r α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) -
        ((∑ i : Fin 3, U.y i * δ𝒟.divPhi i) + (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Phi i j * U.F i j) +
          (∑ α : Fin M, U.g α * δ𝒟.dtCapGamma α) +
          (∑ α : Fin M, ∑ β : Fin M, δ𝒟.CapGamma α * law.hardening α β U.g * U.r β)) +
        ∑ α : Fin M,
          (δ𝒟.rho α * law.yieldFunc α U.F U.P U.g + δ𝒟.rho α * U.s α ^ 2 +
            U.r α * law.yieldFunc α U.F U.P U.g * δ𝒟.mu α + U.r α * δ𝒟.nu α -
            δ𝒟.nu α * U.p α ^ 2) := by rfl

@[simp, grind =] theorem rateIndependentJetPairing_apply {M : ℕ}
    (law : RateIndependentConstitutiveLaw M) (U : RateIndependentPrimalPoint M)
    (δ𝒟 : RateIndependentDualJet M) : rateIndependentJetPairing law U δ𝒟 =
      -(∑ i : Fin 3, ∑ j : Fin 3, law.stressN U.F U.P i j * δ𝒟.gradGamma i j) -
        (∑ i : Fin 3, ∑ j : Fin 3, U.P i j * δ𝒟.dtPi i j) -
        (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Pi i j *
          ∑ α : Fin M, U.r α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) -
        ((∑ i : Fin 3, U.y i * δ𝒟.divPhi i) + (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Phi i j * U.F i j) +
          (∑ α : Fin M, U.g α * δ𝒟.dtCapGamma α) +
          (∑ α : Fin M, ∑ β : Fin M, δ𝒟.CapGamma α * law.hardening α β U.g * U.r β)) +
        ∑ α : Fin M,
          (δ𝒟.rho α * law.yieldFunc α U.F U.P U.g + δ𝒟.rho α * U.s α ^ 2 +
            U.r α * law.yieldFunc α U.F U.P U.g * δ𝒟.mu α + U.r α * δ𝒟.nu α -
            δ𝒟.nu α * U.p α ^ 2) := by rfl

/-- Pointwise pre-dual Lagrangian density $\mathcal{L}_H(U, \mathcal{D}, x, t)$ matching
`\eqref{eq:S_hat_ri}` (lines 418–423). -/
def rateIndependentLagrangian {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M)
    (U : RateIndependentPrimalPoint M) (𝒟 : RateIndependentDualJet M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  rateIndependentJetPairing law U 𝒟 + rateIndependentPotential W UBar U x t

theorem rateIndependentLagrangian_def {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M) :
    rateIndependentLagrangian law W UBar = fun U 𝒟 x t ↦
      rateIndependentJetPairing law U 𝒟 + rateIndependentPotential W UBar U x t := by rfl

@[simp, grind =] theorem rateIndependentLagrangian_apply {M : ℕ}
    (law : RateIndependentConstitutiveLaw M) (W : RateIndependentWeights)
    (UBar : RateIndependentPrimalField M) (U : RateIndependentPrimalPoint M)
    (𝒟 : RateIndependentDualJet M) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rateIndependentLagrangian law W UBar U 𝒟 x t =
      rateIndependentJetPairing law U 𝒟 + rateIndependentPotential W UBar U x t := by rfl

/-- Exact affinity of `rateIndependentLagrangian` along perturbations $\mathcal{D} + \varepsilon
\delta\mathcal{D}$. -/
theorem rateIndependentLagrangian_add_smul_jet {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M)
    (U : RateIndependentPrimalPoint M) (𝒟 δ𝒟 : RateIndependentDualJet M) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    rateIndependentLagrangian law W UBar U (𝒟 + ε • δ𝒟) x t =
      rateIndependentLagrangian law W UBar U 𝒟 x t +
        ε * rateIndependentJetPairing law U δ𝒟 := by
  have ha : ∀ i j, (𝒟 + ε • δ𝒟).gradGamma i j = 𝒟.gradGamma i j + ε * δ𝒟.gradGamma i j :=
    fun _ _ ↦ rfl
  have hb : ∀ i j, (𝒟 + ε • δ𝒟).dtPi i j = 𝒟.dtPi i j + ε * δ𝒟.dtPi i j := fun _ _ ↦ rfl
  have hc : ∀ i j, (𝒟 + ε • δ𝒟).Pi i j = 𝒟.Pi i j + ε * δ𝒟.Pi i j := fun _ _ ↦ rfl
  have hd : ∀ i, (𝒟 + ε • δ𝒟).divPhi i = 𝒟.divPhi i + ε * δ𝒟.divPhi i := fun _ ↦ rfl
  have he : ∀ i j, (𝒟 + ε • δ𝒟).Phi i j = 𝒟.Phi i j + ε * δ𝒟.Phi i j := fun _ _ ↦ rfl
  have hf : ∀ α, (𝒟 + ε • δ𝒟).dtCapGamma α = 𝒟.dtCapGamma α + ε * δ𝒟.dtCapGamma α :=
    fun _ ↦ rfl
  have hg : ∀ α, (𝒟 + ε • δ𝒟).CapGamma α = 𝒟.CapGamma α + ε * δ𝒟.CapGamma α := fun _ ↦ rfl
  have hh : ∀ α, (𝒟 + ε • δ𝒟).rho α = 𝒟.rho α + ε * δ𝒟.rho α := fun _ ↦ rfl
  have hi : ∀ α, (𝒟 + ε • δ𝒟).mu α = 𝒟.mu α + ε * δ𝒟.mu α := fun _ ↦ rfl
  have hj : ∀ α, (𝒟 + ε • δ𝒟).nu α = 𝒟.nu α + ε * δ𝒟.nu α := fun _ ↦ rfl
  simp only [rateIndependentLagrangian_apply, rateIndependentJetPairing_apply]
  have h1 : (∑ i : Fin 3, ∑ j : Fin 3, law.stressN U.F U.P i j * (𝒟 + ε • δ𝒟).gradGamma i j) =
      (∑ i : Fin 3, ∑ j : Fin 3, law.stressN U.F U.P i j * 𝒟.gradGamma i j) +
      ε * (∑ i : Fin 3, ∑ j : Fin 3, law.stressN U.F U.P i j * δ𝒟.gradGamma i j) := by
    simp_rw [ha, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h2 : (∑ i : Fin 3, ∑ j : Fin 3, U.P i j * (𝒟 + ε • δ𝒟).dtPi i j) =
      (∑ i : Fin 3, ∑ j : Fin 3, U.P i j * 𝒟.dtPi i j) +
      ε * (∑ i : Fin 3, ∑ j : Fin 3, U.P i j * δ𝒟.dtPi i j) := by
    simp_rw [hb, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h3 : (∑ i : Fin 3, ∑ j : Fin 3, (𝒟 + ε • δ𝒟).Pi i j *
        ∑ α : Fin M, U.r α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) =
      (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Pi i j *
        ∑ α : Fin M, U.r α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) +
      ε * (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Pi i j *
        ∑ α : Fin M, U.r α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P k j) := by
    simp_rw [hc, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h4 : (∑ i : Fin 3, U.y i * (𝒟 + ε • δ𝒟).divPhi i) =
      (∑ i : Fin 3, U.y i * 𝒟.divPhi i) + ε * (∑ i : Fin 3, U.y i * δ𝒟.divPhi i) := by
    simp_rw [hd, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h5 : (∑ i : Fin 3, ∑ j : Fin 3, (𝒟 + ε • δ𝒟).Phi i j * U.F i j) =
      (∑ i : Fin 3, ∑ j : Fin 3, 𝒟.Phi i j * U.F i j) +
      ε * (∑ i : Fin 3, ∑ j : Fin 3, δ𝒟.Phi i j * U.F i j) := by
    simp_rw [he, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h6 : (∑ α : Fin M, U.g α * (𝒟 + ε • δ𝒟).dtCapGamma α) =
      (∑ α : Fin M, U.g α * 𝒟.dtCapGamma α) +
      ε * (∑ α : Fin M, U.g α * δ𝒟.dtCapGamma α) := by
    simp_rw [hf, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h7 : (∑ α : Fin M, ∑ β : Fin M,
        (𝒟 + ε • δ𝒟).CapGamma α * law.hardening α β U.g * U.r β) =
      (∑ α : Fin M, ∑ β : Fin M, 𝒟.CapGamma α * law.hardening α β U.g * U.r β) +
      ε * (∑ α : Fin M, ∑ β : Fin M, δ𝒟.CapGamma α * law.hardening α β U.g * U.r β) := by
    simp_rw [hg, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h8 : (∑ α : Fin M,
        ((𝒟 + ε • δ𝒟).rho α * law.yieldFunc α U.F U.P U.g +
          (𝒟 + ε • δ𝒟).rho α * U.s α ^ 2 +
          U.r α * law.yieldFunc α U.F U.P U.g * (𝒟 + ε • δ𝒟).mu α +
          U.r α * (𝒟 + ε • δ𝒟).nu α - (𝒟 + ε • δ𝒟).nu α * U.p α ^ 2)) =
      (∑ α : Fin M,
        (𝒟.rho α * law.yieldFunc α U.F U.P U.g + 𝒟.rho α * U.s α ^ 2 +
          U.r α * law.yieldFunc α U.F U.P U.g * 𝒟.mu α + U.r α * 𝒟.nu α -
          𝒟.nu α * U.p α ^ 2)) +
      ε * (∑ α : Fin M,
        (δ𝒟.rho α * law.yieldFunc α U.F U.P U.g + δ𝒟.rho α * U.s α ^ 2 +
          U.r α * law.yieldFunc α U.F U.P U.g * δ𝒟.mu α + U.r α * δ𝒟.nu α -
          δ𝒟.nu α * U.p α ^ 2)) := by
    simp_rw [hh, hi, hj, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, h3, h4, h5, h6, h7, h8]; ring

/-- Pre-dual action functional $\widehat{S}[U, D]$ (`\eqref{eq:S_hat_ri}`, lines 418–423). -/
def rateIndependentPreDual {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M)
    (W : RateIndependentWeights) (UBar U : RateIndependentPrimalField M)
    (D : RateIndependentDualField M) : ℝ :=
  (∫ x in Ω, ∫ t in (0 : ℝ)..T,
      rateIndependentLagrangian law W UBar (U.atPoint x t) (rateIndependentDualJetAt D x t) x t) -
    (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * D.Pi x 0 i j) +
    (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
      ∑ i : Fin 3, bc.tractionBar x t i * D.gamma x t i) ∂DΩ.boundaryMeasure) +
    (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
      ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * D.Phi x t i j * DΩ.outwardNormal x j)
        ∂DΩ.boundaryMeasure) -
    (∫ x in Ω, ∑ α : Fin M, bc.g0 x α * D.CapGamma x 0 α)

theorem rateIndependentPreDual_def {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M)
    (W : RateIndependentWeights) (UBar : RateIndependentPrimalField M) :
    rateIndependentPreDual Ω bdryTraction bdryDisp DΩ T law bc W UBar = fun U D ↦
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, rateIndependentLagrangian law W UBar
          (U.atPoint x t) (rateIndependentDualJetAt D x t) x t) -
        (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * D.Pi x 0 i j) +
        (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, bc.tractionBar x t i * D.gamma x t i) ∂DΩ.boundaryMeasure) +
        (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * D.Phi x t i j * DΩ.outwardNormal x j)
            ∂DΩ.boundaryMeasure) -
        (∫ x in Ω, ∑ α : Fin M, bc.g0 x α * D.CapGamma x 0 α) := by rfl

@[simp, grind =] theorem rateIndependentPreDual_apply {M : ℕ}
    (Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))) (DΩ : GaussGreenBundle 3)
    (T : ℝ) (law : RateIndependentConstitutiveLaw M) (bc : RateIndependentSideConditions M)
    (W : RateIndependentWeights) (UBar U : RateIndependentPrimalField M)
    (D : RateIndependentDualField M) :
    rateIndependentPreDual Ω bdryTraction bdryDisp DΩ T law bc W UBar U D =
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, rateIndependentLagrangian law W UBar
          (U.atPoint x t) (rateIndependentDualJetAt D x t) x t) -
        (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * D.Pi x 0 i j) +
        (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, bc.tractionBar x t i * D.gamma x t i) ∂DΩ.boundaryMeasure) +
        (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * D.Phi x t i j * DΩ.outwardNormal x j)
            ∂DΩ.boundaryMeasure) -
        (∫ x in Ω, ∑ α : Fin M, bc.g0 x α * D.CapGamma x 0 α) := by rfl

end LagrangianAndPreDual

end Papers.arxiv_2310_03201
