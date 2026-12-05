module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu
   Van Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, Markku Juntti, "Fairness
   Enhancement of UAV Systems with Hybrid Active-Passive RIS", arXiv:2306.14008 (v1),
   https://arxiv.org/abs/2306.14008. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14008.ProblemFormulation
public import Papers.arxiv_2306_14008.StaticBeamformingSubproblem
public import Papers.arxiv_2306_14008.SystemModel

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Static-UAV Location Slack Reformulation

Formalization of the distance-explicit channel expansion and exact slack variable reformulation
for the static-UAV location optimization subproblem (`\label{subprob_loc}`,
`\label{cons_v1bar}`--`\label{cons_min_ratep}`, lines 321–384 of
`arXiv:2306.14008v1`):

1. **Distance-Explicit Channel Coefficients**: `locCoeff0`, `locCoeff1`, `locCoeff2`, active RIS
   power coefficient `locPowerCoeff`, and exact channel gain expansion
   `abs_inner_effectiveChannel_sq_eq`.
2. **Slack Variable Bundle and Sign-Branched Bounds**: `StaticLocSlacks` equipping a real vector
   space structure, sign-branched bilinear slack bounds `locNumSlackBound` (`\eqref{eq_ahat}`)
   and `locDenSlackBound` (`\eqref{eq_acheck}`), and exact slack feasibility predicate
   `IsStaticLocSlackFeasible`.
3. **Soundness and Anchor Tightness**: `staticLocSlacks_sound` proving feasibility and rate
   transfer back to `(P_loc)`, canonical slack assignment `canonicalStaticLocSlacks`, and
   `staticLocSlacks_tight` proving anchor self-feasibility.

## Main declarations

- `Papers.arxiv_2306_14008.locCoeff0`, `Papers.arxiv_2306_14008.locCoeff1`,
  `Papers.arxiv_2306_14008.locCoeff2`, `Papers.arxiv_2306_14008.locPowerCoeff`,
  `Papers.arxiv_2306_14008.abs_inner_effectiveChannel_sq_eq`,
  `Papers.arxiv_2306_14008.staticRisPower_eq_locPowerCoeff`.
- `Papers.arxiv_2306_14008.StaticLocSlacks`,
  `Papers.arxiv_2306_14008.locNumSlackBound`, `Papers.arxiv_2306_14008.locDenSlackBound`,
  `Papers.arxiv_2306_14008.IsStaticLocSlackFeasible`,
  `Papers.arxiv_2306_14008.canonicalStaticLocSlacks`,
  `Papers.arxiv_2306_14008.staticLocSlacks_sound`,
  `Papers.arxiv_2306_14008.staticLocSlacks_tight`.

## Source correspondence

Corresponds to Section III-B, equations `\label{def_f_mk_v}`, `\label{cons_v1bar}`--
`\label{cons_min_ratep}`, and `\label{cons_pris_loc}` (lines 321–384) of
`main.tex` (`arXiv:2306.14008v1`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2306_14008

/-- Direct-link channel-gain coefficient `c_{0,kj} = ζ₀ ‖⟪g_{0,k}, w_j⟫‖^2`. -/
noncomputable def locCoeff0 (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k j : Fin net.K) : ℝ :=
  net.zeta0 * ‖⟪net.g0 k, w j⟫_ℂ‖ ^ 2

/-- Definitional equality for `locCoeff0`. -/
theorem locCoeff0_def (net : StaticNetwork) (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (k j : Fin net.K) : locCoeff0 net w k j = net.zeta0 * ‖⟪net.g0 k, w j⟫_ℂ‖ ^ 2 := rfl

/-- Evaluation of `locCoeff0`. -/
@[simp, grind =]
theorem locCoeff0_apply (net : StaticNetwork) (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (k j : Fin net.K) : locCoeff0 net w k j = net.zeta0 * ‖⟪net.g0 k, w j⟫_ℂ‖ ^ 2 := rfl

/-- RIS-reflected channel-gain coefficient `c_{1,kj} = ζ₀ ‖⟪h_{2,k}, Υ G₁ w_j⟫‖^2`. -/
noncomputable def locCoeff1 (net : StaticNetwork) (α : Fin net.N → ℂ)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k j : Fin net.K) : ℝ :=
  net.zeta0 * ‖⟪risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k),
    Matrix.toEuclideanLin (risMatrix α * net.G1) (w j)⟫_ℂ‖ ^ 2

/-- Definitional equality for `locCoeff1`. -/
theorem locCoeff1_def (net : StaticNetwork) (α : Fin net.N → ℂ)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k j : Fin net.K) :
    locCoeff1 net α w k j = net.zeta0 *
      ‖⟪risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k),
        Matrix.toEuclideanLin (risMatrix α * net.G1) (w j)⟫_ℂ‖ ^ 2 := rfl

/-- Evaluation of `locCoeff1`. -/
@[simp, grind =]
theorem locCoeff1_apply (net : StaticNetwork) (α : Fin net.N → ℂ)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k j : Fin net.K) :
    locCoeff1 net α w k j = net.zeta0 *
      ‖⟪risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k),
        Matrix.toEuclideanLin (risMatrix α * net.G1) (w j)⟫_ℂ‖ ^ 2 := rfl

/-- Direct--RIS cross-term coefficient `c_{2,kj} = 2 ζ₀ Re(w_jᴴ g_{0,k} h_{2,k}ᴴ Υ G₁ w_j)`. -/
noncomputable def locCoeff2 (net : StaticNetwork) (α : Fin net.N → ℂ)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k j : Fin net.K) : ℝ :=
  2 * net.zeta0 * (star ⟪net.g0 k, w j⟫_ℂ *
    ⟪risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k),
      Matrix.toEuclideanLin (risMatrix α * net.G1) (w j)⟫_ℂ).re

/-- Definitional equality for `locCoeff2`. -/
theorem locCoeff2_def (net : StaticNetwork) (α : Fin net.N → ℂ)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k j : Fin net.K) :
    locCoeff2 net α w k j = 2 * net.zeta0 * (star ⟪net.g0 k, w j⟫_ℂ *
      ⟪risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k),
        Matrix.toEuclideanLin (risMatrix α * net.G1) (w j)⟫_ℂ).re := rfl

/-- Evaluation of `locCoeff2`. -/
@[simp, grind =]
theorem locCoeff2_apply (net : StaticNetwork) (α : Fin net.N → ℂ)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k j : Fin net.K) :
    locCoeff2 net α w k j = 2 * net.zeta0 * (star ⟪net.g0 k, w j⟫_ℂ *
      ⟪risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k),
        Matrix.toEuclideanLin (risMatrix α * net.G1) (w j)⟫_ℂ).re := rfl

/-- Active RIS power coefficient `c_{3,n} = ζ₀ ‖g_{1,n}‖^2 ∑_k ‖w_k‖^2`. -/
noncomputable def locPowerCoeff (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (n : Fin net.N) : ℝ :=
  net.zeta0 * (∑ j, ‖net.G1 n j‖ ^ 2) * ∑ k, ‖w k‖ ^ 2

/-- Definitional equality for `locPowerCoeff`. -/
theorem locPowerCoeff_def (net : StaticNetwork) (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (n : Fin net.N) :
    locPowerCoeff net w n = net.zeta0 * (∑ j, ‖net.G1 n j‖ ^ 2) * ∑ k, ‖w k‖ ^ 2 := rfl

/-- Evaluation of `locPowerCoeff`. -/
@[simp, grind =]
theorem locPowerCoeff_apply (net : StaticNetwork) (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt))
    (n : Fin net.N) :
    locPowerCoeff net w n = net.zeta0 * (∑ j, ‖net.G1 n j‖ ^ 2) * ∑ k, ‖w k‖ ^ 2 := rfl

/-- Nonnegativity of `locCoeff0 net w k j` when `0 ≤ net.zeta0`. -/
theorem locCoeff0_nonneg {net : StaticNetwork} (hZeta : 0 ≤ net.zeta0)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k j : Fin net.K) :
    0 ≤ locCoeff0 net w k j := mul_nonneg hZeta (sq_nonneg _)

/-- Nonnegativity of `locCoeff1 net α w k j` when `0 ≤ net.zeta0`. -/
theorem locCoeff1_nonneg {net : StaticNetwork} (hZeta : 0 ≤ net.zeta0)
    (α : Fin net.N → ℂ) (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (k j : Fin net.K) :
    0 ≤ locCoeff1 net α w k j := mul_nonneg hZeta (sq_nonneg _)

/-- Nonnegativity of `locPowerCoeff net w n` when `0 ≤ net.zeta0`. -/
theorem locPowerCoeff_nonneg {net : StaticNetwork} (hZeta : 0 ≤ net.zeta0)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (n : Fin net.N) :
    0 ≤ locPowerCoeff net w n :=
  mul_nonneg (mul_nonneg hZeta (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma norm_sq_real_mul_add_real_mul (s₀ s₁ : ℝ) (z₀ z₁ : ℂ) :
    ‖(s₀ : ℂ) * z₀ + (s₁ : ℂ) * z₁‖ ^ 2 =
      s₀ ^ 2 * ‖z₀‖ ^ 2 + s₁ ^ 2 * ‖z₁‖ ^ 2 + 2 * (s₀ * s₁) * (star z₀ * z₁).re := by
  have hcross : (((s₀ : ℂ) * z₀) * (starRingEnd ℂ) ((s₁ : ℂ) * z₁)).re =
      (s₀ * s₁) * (star z₀ * z₁).re := by
    have hconj : ((s₀ : ℂ) * z₀) * (starRingEnd ℂ) ((s₁ : ℂ) * z₁) =
        ((s₀ * s₁ : ℝ) : ℂ) * (z₀ * star z₁) := by
      simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, RCLike.star_def]; ring
    have hre : (z₀ * star z₁).re = (star z₀ * z₁).re := by
      have hc := Complex.conj_re (z₀ * star z₁)
      have heq : (starRingEnd ℂ) (z₀ * star z₁) = star z₀ * z₁ := by
        simp only [map_mul, RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [heq] at hc; exact hc.symm
    rw [hconj, Complex.re_ofReal_mul, hre]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.mul_re]; norm_num; linarith [hcross]

private lemma rpow_neg_half_sq {x : ℝ} (hx : 0 ≤ x) (e : ℝ) :
    (x ^ (-e / 2 : ℝ)) ^ 2 = x ^ (-e) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; simp

/-- Distance-explicit decomposition `\label{def_f_mk_v}` of `‖⟪h_k, w_j⟫‖^2` in `v`. -/
theorem abs_inner_effectiveChannel_sq_eq (net : StaticNetwork)
    (v : EuclideanSpace ℝ (Fin 3)) (α : Fin net.N → ℂ)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (hZeta : 0 ≤ net.zeta0) (k j : Fin net.K) :
    ‖⟪staticEffChannel net v α k, w j⟫_ℂ‖ ^ 2 =
      locCoeff0 net w k j * ‖v - net.ueLoc k‖ ^ (-net.eps0) +
      locCoeff1 net α w k j * ‖v - net.risLoc‖ ^ (-net.eps1) +
      locCoeff2 net α w k j *
        ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) * ‖v - net.risLoc‖ ^ (-net.eps1 / 2) := by
  let h2k := risUeChannel net.zeta0 net.eps2 net.risLoc (net.ueLoc k) (net.g2 k)
  let s₀ : ℝ := net.zeta0 ^ (1 / 2 : ℝ) * ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2 : ℝ)
  let s₁ : ℝ := net.zeta0 ^ (1 / 2 : ℝ) * ‖v - net.risLoc‖ ^ (-net.eps1 / 2 : ℝ)
  have hinner : ⟪staticEffChannel net v α k, w j⟫_ℂ =
      (s₀ : ℂ) * ⟪net.g0 k, w j⟫_ℂ +
      (s₁ : ℂ) * ⟪h2k, Matrix.toEuclideanLin (risMatrix α * net.G1) (w j)⟫_ℂ := by
    rw [staticEffChannel_def, inner_effectiveChannel]
    have h0 : ⟪directChannel net.zeta0 net.eps0 v (net.ueLoc k) (net.g0 k), w j⟫_ℂ =
        (s₀ : ℂ) * ⟪net.g0 k, w j⟫_ℂ := by simp [directChannel_def, inner_smul_left, s₀, mul_comm]
    have h1 : ⟪h2k, Matrix.toEuclideanLin
        (risMatrix α * uavRisChannel net.zeta0 net.eps1 v net.risLoc net.G1) (w j)⟫_ℂ =
        (s₁ : ℂ) * ⟪h2k, Matrix.toEuclideanLin (risMatrix α * net.G1) (w j)⟫_ℂ := by
      rw [uavRisChannel_def, Matrix.mul_smul]
      have hlin : Matrix.toEuclideanLin (((s₁ : ℝ) : ℂ) • (risMatrix α * net.G1)) (w j) =
          ((s₁ : ℝ) : ℂ) • Matrix.toEuclideanLin (risMatrix α * net.G1) (w j) := by
        ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hlin, inner_smul_right]
    rw [h0, h1]
  have hz : (net.zeta0 ^ (1 / 2 : ℝ)) ^ 2 = net.zeta0 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZeta]; norm_num
  have hs₀_sq : s₀ ^ 2 = net.zeta0 * ‖v - net.ueLoc k‖ ^ (-net.eps0) := by
    dsimp [s₀]; rw [mul_pow, hz, rpow_neg_half_sq (norm_nonneg _)]
  have hs₁_sq : s₁ ^ 2 = net.zeta0 * ‖v - net.risLoc‖ ^ (-net.eps1) := by
    dsimp [s₁]; rw [mul_pow, hz, rpow_neg_half_sq (norm_nonneg _)]
  have hs₀₁ : s₀ * s₁ = net.zeta0 *
      ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) * ‖v - net.risLoc‖ ^ (-net.eps1 / 2) := by
    have hz' : net.zeta0 ^ (1 / 2 : ℝ) * net.zeta0 ^ (1 / 2 : ℝ) = net.zeta0 := by
      rw [← Real.rpow_add' hZeta (by norm_num)]; norm_num
    dsimp [s₀, s₁]; linear_combination
      (‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) * ‖v - net.risLoc‖ ^ (-net.eps1 / 2)) * hz'
  rw [hinner, norm_sq_real_mul_add_real_mul, hs₀_sq, hs₁_sq, hs₀₁,
    locCoeff0_apply, locCoeff1_apply, locCoeff2_apply]; ring

/-- Distance-explicit formula for `staticRisPower net ⟨v, w, α⟩` in terms of `locPowerCoeff`. -/
theorem staticRisPower_eq_locPowerCoeff (net : StaticNetwork)
    (v : EuclideanSpace ℝ (Fin 3)) (α : Fin net.N → ℂ)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (hZeta : 0 ≤ net.zeta0) :
    staticRisPower net ⟨v, w, α⟩ = ∑ n ∈ net.activeSet, ‖α n‖ ^ 2 *
      (net.sigmaR2 + locPowerCoeff net w n * (‖v - net.risLoc‖ ^ (-net.eps1 / 2)) ^ 2) := by
  rw [staticRisPower_def]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hz : (net.zeta0 ^ (1 / 2 : ℝ)) ^ 2 = net.zeta0 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZeta]; norm_num
  have hsum : ∑ j, ‖uavRisChannel net.zeta0 net.eps1 v net.risLoc net.G1 n j‖ ^ 2 =
      net.zeta0 * (‖v - net.risLoc‖ ^ (-net.eps1 / 2)) ^ 2 * ∑ j, ‖net.G1 n j‖ ^ 2 := by
    simp only [uavRisChannel_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum, hz]
  rw [hsum, locPowerCoeff_apply]; ring

/-- Pure-data slack bundle `{v̂_{0,k}, v̄_{0,k}, v̂₁, v̄₁, â_k, ā_{kj}}` for
`\label{subprob_loc_1}`. -/
@[ext]
structure StaticLocSlacks (K : ℕ) where
  /-- Lower-bound slacks `v̂_{0,k} ≤ ‖v - u_k‖^{-ε₀/2}`. -/
  v0Hat : Fin K → ℝ
  /-- Upper-bound slacks `v̄_{0,k} ≥ ‖v - u_k‖^{-ε₀/2}`. -/
  v0Bar : Fin K → ℝ
  /-- Lower-bound slack `v̂₁ ≤ ‖v - r‖^{-ε₁/2}`. -/
  v1Hat : ℝ
  /-- Upper-bound slack `v̄₁ ≥ ‖v - r‖^{-ε₁/2}`. -/
  v1Bar : ℝ
  /-- Lower-bound slacks `â_k` on desired signal powers. -/
  aHat : Fin K → ℝ
  /-- Upper-bound slacks `ā_{kj}` on interference signal powers. -/
  aBar : Fin K → Fin K → ℝ

instance instZeroStaticLocSlacks (K : ℕ) : Zero (StaticLocSlacks K) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance instAddStaticLocSlacks (K : ℕ) : Add (StaticLocSlacks K) :=
  ⟨fun a b ↦ ⟨a.v0Hat + b.v0Hat, a.v0Bar + b.v0Bar,
    a.v1Hat + b.v1Hat, a.v1Bar + b.v1Bar, a.aHat + b.aHat, a.aBar + b.aBar⟩⟩
instance instNegStaticLocSlacks (K : ℕ) : Neg (StaticLocSlacks K) :=
  ⟨fun s ↦ ⟨-s.v0Hat, -s.v0Bar, -s.v1Hat, -s.v1Bar, -s.aHat, -s.aBar⟩⟩
instance instSubStaticLocSlacks (K : ℕ) : Sub (StaticLocSlacks K) :=
  ⟨fun a b ↦ ⟨a.v0Hat - b.v0Hat, a.v0Bar - b.v0Bar,
    a.v1Hat - b.v1Hat, a.v1Bar - b.v1Bar, a.aHat - b.aHat, a.aBar - b.aBar⟩⟩
instance instSMulStaticLocSlacks (K : ℕ) : SMul ℝ (StaticLocSlacks K) :=
  ⟨fun r s ↦ ⟨r • s.v0Hat, r • s.v0Bar, r • s.v1Hat, r • s.v1Bar, r • s.aHat, r • s.aBar⟩⟩
instance instAddCommGroupStaticLocSlacks (K : ℕ) : AddCommGroup (StaticLocSlacks K) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
instance instModuleStaticLocSlacks (K : ℕ) : Module ℝ (StaticLocSlacks K) where
  one_smul _ := by ext <;> exact one_smul ℝ _
  mul_smul r s _ := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r _ _ := by ext <;> exact smul_add r _ _
  add_smul r s _ := by ext <;> exact add_smul r s _
  zero_smul _ := by ext <;> exact zero_smul ℝ _

/-- Lower-bound slack expression for `\eqref{eq_ahat}`. -/
noncomputable def locNumSlackBound (c0 c1 c2 v0h v1h v0b v1b : ℝ) : ℝ :=
  if 0 < c2 then c0 * v0h ^ 2 + c1 * v1h ^ 2 + |c2| * (v0h * v1h)
  else c0 * v0h ^ 2 + c1 * v1h ^ 2 - |c2| * (v0b * v1b)

/-- Definitional equality for `locNumSlackBound`. -/
theorem locNumSlackBound_def (c0 c1 c2 v0h v1h v0b v1b : ℝ) :
    locNumSlackBound c0 c1 c2 v0h v1h v0b v1b =
      (if 0 < c2 then c0 * v0h ^ 2 + c1 * v1h ^ 2 + |c2| * (v0h * v1h)
       else c0 * v0h ^ 2 + c1 * v1h ^ 2 - |c2| * (v0b * v1b)) := rfl

/-- Upper-bound slack expression for `\eqref{eq_acheck}`. -/
noncomputable def locDenSlackBound (c0 c1 c2 v0h v1h v0b v1b : ℝ) : ℝ :=
  if 0 < c2 then c0 * v0b ^ 2 + c1 * v1b ^ 2 + |c2| * (v0b * v1b)
  else c0 * v0b ^ 2 + c1 * v1b ^ 2 - |c2| * (v0h * v1h)

/-- Definitional equality for `locDenSlackBound`. -/
theorem locDenSlackBound_def (c0 c1 c2 v0h v1h v0b v1b : ℝ) :
    locDenSlackBound c0 c1 c2 v0h v1h v0b v1b =
      (if 0 < c2 then c0 * v0b ^ 2 + c1 * v1b ^ 2 + |c2| * (v0b * v1b)
       else c0 * v0b ^ 2 + c1 * v1b ^ 2 - |c2| * (v0h * v1h)) := rfl

private lemma locNumSlackBound_le {c0 c1 c2 v0h v1h v0b v1b x0 x1 : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hv0h : 0 ≤ v0h) (hx0h : v0h ≤ x0) (hx0b : x0 ≤ v0b)
    (hv1h : 0 ≤ v1h) (hx1h : v1h ≤ x1) (hx1b : x1 ≤ v1b) :
    locNumSlackBound c0 c1 c2 v0h v1h v0b v1b ≤ c0 * x0 ^ 2 + c1 * x1 ^ 2 + c2 * (x0 * x1) := by
  have hx0 := hv0h.trans hx0h; have hx1 := hv1h.trans hx1h
  have hsq0 := pow_le_pow_left₀ hv0h hx0h 2; have hsq1 := pow_le_pow_left₀ hv1h hx1h 2
  dsimp [locNumSlackBound]; split_ifs with hc2
  · rw [abs_of_pos hc2]; have := mul_le_mul hx0h hx1h hv1h hx0; nlinarith
  · push Not at hc2; rw [abs_of_nonpos hc2]
    have := mul_le_mul hx0b hx1b hx1 (hx0.trans hx0b); nlinarith

private lemma le_locDenSlackBound {c0 c1 c2 v0h v1h v0b v1b x0 x1 : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hv0h : 0 ≤ v0h) (hx0h : v0h ≤ x0) (hx0b : x0 ≤ v0b)
    (hv1h : 0 ≤ v1h) (hx1h : v1h ≤ x1) (hx1b : x1 ≤ v1b) :
    c0 * x0 ^ 2 + c1 * x1 ^ 2 + c2 * (x0 * x1) ≤ locDenSlackBound c0 c1 c2 v0h v1h v0b v1b := by
  have hx0 := hv0h.trans hx0h; have hx1 := hv1h.trans hx1h
  have hsq0 := pow_le_pow_left₀ hx0 hx0b 2; have hsq1 := pow_le_pow_left₀ hx1 hx1b 2
  dsimp [locDenSlackBound]; split_ifs with hc2
  · rw [abs_of_pos hc2]; have := mul_le_mul hx0b hx1b hx1 (hx0.trans hx0b); nlinarith
  · push Not at hc2; rw [abs_of_nonpos hc2]; have := mul_le_mul hx0h hx1h hv1h hx0; nlinarith

/-- Self-evaluation identity
`locNumSlackBound c0 c1 c2 x0 x1 x0 x1 = c0 * x0 ^ 2 + c1 * x1 ^ 2 + c2 * (x0 * x1)`. -/
theorem locNumSlackBound_self (c0 c1 c2 x0 x1 : ℝ) :
    locNumSlackBound c0 c1 c2 x0 x1 x0 x1 = c0 * x0 ^ 2 + c1 * x1 ^ 2 + c2 * (x0 * x1) := by
  dsimp [locNumSlackBound]; split_ifs with hc2
  · rw [abs_of_pos hc2]
  · push Not at hc2; rw [abs_of_nonpos hc2]; ring

/-- Self-evaluation identity
`locDenSlackBound c0 c1 c2 x0 x1 x0 x1 = c0 * x0 ^ 2 + c1 * x1 ^ 2 + c2 * (x0 * x1)`. -/
theorem locDenSlackBound_self (c0 c1 c2 x0 x1 : ℝ) :
    locDenSlackBound c0 c1 c2 x0 x1 x0 x1 = c0 * x0 ^ 2 + c1 * x1 ^ 2 + c2 * (x0 * x1) := by
  dsimp [locDenSlackBound]; split_ifs with hc2
  · rw [abs_of_pos hc2]
  · push Not at hc2; rw [abs_of_nonpos hc2]; ring

/-- Exact slack reformulation (`\label{cons_v1bar}`--`\label{cons_min_ratep}`) of the static UAV
location subproblem. -/
def IsStaticLocSlackFeasible (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ)
    (τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (s : StaticLocSlacks net.K) : Prop :=
  IsStaticSeparated net v ∧
    (∀ k, 0 < s.v0Hat k ∧ s.v0Hat k ≤ ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) ∧
      ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) ≤ s.v0Bar k) ∧
    (0 < s.v1Hat ∧ s.v1Hat ≤ ‖v - net.risLoc‖ ^ (-net.eps1 / 2) ∧
      ‖v - net.risLoc‖ ^ (-net.eps1 / 2) ≤ s.v1Bar) ∧
    (∀ k, s.aHat k ≤ locNumSlackBound (locCoeff0 net w k k) (locCoeff1 net α w k k)
      (locCoeff2 net α w k k) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar) ∧
    (∀ k j, j ≠ k → locDenSlackBound (locCoeff0 net w k j) (locCoeff1 net α w k j)
      (locCoeff2 net α w k j) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar ≤ s.aBar k j) ∧
    (∀ k, 0 < 1 + s.aHat k / (staticNoiseVar net ⟨v, w, α⟩ k +
      ∑ j ∈ Finset.univ.erase k, s.aBar k j) ∧
      τ ≤ Real.log (1 + s.aHat k / (staticNoiseVar net ⟨v, w, α⟩ k +
        ∑ j ∈ Finset.univ.erase k, s.aBar k j))) ∧
    ∑ n ∈ net.activeSet, ‖α n‖ ^ 2 * (net.sigmaR2 + locPowerCoeff net w n * s.v1Bar ^ 2) ≤
      net.pMaxRis

/-- Definitional equality for `IsStaticLocSlackFeasible`. -/
theorem isStaticLocSlackFeasible_def (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ)
    (τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (s : StaticLocSlacks net.K) :
    IsStaticLocSlackFeasible net w α τ v s = (IsStaticSeparated net v ∧
      (∀ k, 0 < s.v0Hat k ∧ s.v0Hat k ≤ ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) ∧
        ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) ≤ s.v0Bar k) ∧
      (0 < s.v1Hat ∧ s.v1Hat ≤ ‖v - net.risLoc‖ ^ (-net.eps1 / 2) ∧
        ‖v - net.risLoc‖ ^ (-net.eps1 / 2) ≤ s.v1Bar) ∧
      (∀ k, s.aHat k ≤ locNumSlackBound (locCoeff0 net w k k) (locCoeff1 net α w k k)
        (locCoeff2 net α w k k) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar) ∧
      (∀ k j, j ≠ k → locDenSlackBound (locCoeff0 net w k j) (locCoeff1 net α w k j)
        (locCoeff2 net α w k j) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar ≤ s.aBar k j) ∧
      (∀ k, 0 < 1 + s.aHat k / (staticNoiseVar net ⟨v, w, α⟩ k +
        ∑ j ∈ Finset.univ.erase k, s.aBar k j) ∧
        τ ≤ Real.log (1 + s.aHat k / (staticNoiseVar net ⟨v, w, α⟩ k +
          ∑ j ∈ Finset.univ.erase k, s.aBar k j))) ∧
      ∑ n ∈ net.activeSet, ‖α n‖ ^ 2 * (net.sigmaR2 + locPowerCoeff net w n * s.v1Bar ^ 2) ≤
        net.pMaxRis) := rfl

/-- Unfolding characterization of `IsStaticLocSlackFeasible`. -/
@[simp, grind =]
theorem isStaticLocSlackFeasible_iff (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ)
    (τ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (s : StaticLocSlacks net.K) :
    IsStaticLocSlackFeasible net w α τ v s ↔ IsStaticSeparated net v ∧
      (∀ k, 0 < s.v0Hat k ∧ s.v0Hat k ≤ ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) ∧
        ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) ≤ s.v0Bar k) ∧
      (0 < s.v1Hat ∧ s.v1Hat ≤ ‖v - net.risLoc‖ ^ (-net.eps1 / 2) ∧
        ‖v - net.risLoc‖ ^ (-net.eps1 / 2) ≤ s.v1Bar) ∧
      (∀ k, s.aHat k ≤ locNumSlackBound (locCoeff0 net w k k) (locCoeff1 net α w k k)
        (locCoeff2 net α w k k) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar) ∧
      (∀ k j, j ≠ k → locDenSlackBound (locCoeff0 net w k j) (locCoeff1 net α w k j)
        (locCoeff2 net α w k j) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar ≤ s.aBar k j) ∧
      (∀ k, 0 < 1 + s.aHat k / (staticNoiseVar net ⟨v, w, α⟩ k +
        ∑ j ∈ Finset.univ.erase k, s.aBar k j) ∧
        τ ≤ Real.log (1 + s.aHat k / (staticNoiseVar net ⟨v, w, α⟩ k +
          ∑ j ∈ Finset.univ.erase k, s.aBar k j))) ∧
      ∑ n ∈ net.activeSet, ‖α n‖ ^ 2 * (net.sigmaR2 + locPowerCoeff net w n * s.v1Bar ^ 2) ≤
        net.pMaxRis := Iff.rfl

private lemma loc_channel_bounds {net : StaticNetwork}
    {w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)} {α : Fin net.N → ℂ}
    {v : EuclideanSpace ℝ (Fin 3)} {s : StaticLocSlacks net.K} (hZeta : 0 ≤ net.zeta0)
    (hv0 : ∀ k, 0 < s.v0Hat k ∧ s.v0Hat k ≤ ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) ∧
      ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) ≤ s.v0Bar k)
    (hv1 : 0 < s.v1Hat ∧ s.v1Hat ≤ ‖v - net.risLoc‖ ^ (-net.eps1 / 2) ∧
      ‖v - net.risLoc‖ ^ (-net.eps1 / 2) ≤ s.v1Bar) (k j : Fin net.K) :
    locNumSlackBound (locCoeff0 net w k j) (locCoeff1 net α w k j) (locCoeff2 net α w k j)
        (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar ≤ ‖⟪staticEffChannel net v α k, w j⟫_ℂ‖ ^ 2 ∧
      ‖⟪staticEffChannel net v α k, w j⟫_ℂ‖ ^ 2 ≤
        locDenSlackBound (locCoeff0 net w k j) (locCoeff1 net α w k j) (locCoeff2 net α w k j)
          (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar := by
  have h1 := locNumSlackBound_le (c2 := locCoeff2 net α w k j)
    (locCoeff0_nonneg hZeta w k j) (locCoeff1_nonneg hZeta α w k j)
    (hv0 k).1.le (hv0 k).2.1 (hv0 k).2.2 hv1.1.le hv1.2.1 hv1.2.2
  have h2 := le_locDenSlackBound (c2 := locCoeff2 net α w k j)
    (locCoeff0_nonneg hZeta w k j) (locCoeff1_nonneg hZeta α w k j)
    (hv0 k).1.le (hv0 k).2.1 (hv0 k).2.2 hv1.1.le hv1.2.1 hv1.2.2
  rw [rpow_neg_half_sq (norm_nonneg _), rpow_neg_half_sq (norm_nonneg _)] at h1 h2
  rw [abs_inner_effectiveChannel_sq_eq net v α w hZeta k j]; constructor <;> linarith

/-- Nonnegativity of off-diagonal interference slacks `s.aBar k j` (`j ≠ k`) under
`IsStaticLocSlackFeasible`. -/
theorem locSlack_aBar_nonneg {net : StaticNetwork}
    {w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)} {α : Fin net.N → ℂ}
    {v : EuclideanSpace ℝ (Fin 3)} {s : StaticLocSlacks net.K} (hZeta : 0 ≤ net.zeta0)
    (hv0 : ∀ k, 0 < s.v0Hat k ∧ s.v0Hat k ≤ ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) ∧
      ‖v - net.ueLoc k‖ ^ (-net.eps0 / 2) ≤ s.v0Bar k)
    (hv1 : 0 < s.v1Hat ∧ s.v1Hat ≤ ‖v - net.risLoc‖ ^ (-net.eps1 / 2) ∧
      ‖v - net.risLoc‖ ^ (-net.eps1 / 2) ≤ s.v1Bar)
    (haBar : ∀ k j, j ≠ k → locDenSlackBound (locCoeff0 net w k j) (locCoeff1 net α w k j)
      (locCoeff2 net α w k j) (s.v0Hat k) s.v1Hat (s.v0Bar k) s.v1Bar ≤ s.aBar k j)
    (k j : Fin net.K) (hjk : j ≠ k) : 0 ≤ s.aBar k j := by
  have hb := (loc_channel_bounds (w := w) (α := α) hZeta hv0 hv1 k j).2
  linarith [haBar k j hjk, sq_nonneg ‖⟪staticEffChannel net v α k, w j⟫_ℂ‖]

/-- Soundness of `IsStaticLocSlackFeasible` for `(P_loc)`. -/
theorem staticLocSlacks_sound {net : StaticNetwork}
    {w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)} {α : Fin net.N → ℂ}
    {τ : ℝ} {v : EuclideanSpace ℝ (Fin 3)} {s : StaticLocSlacks net.K}
    (hWell : IsStaticWellPosed net) (hUav : ∑ k, ‖w k‖ ^ 2 ≤ net.pMaxUav)
    (hPass : ∀ n, n ∉ net.activeSet → ‖α n‖ ≤ 1)
    (hAct : ∀ n, n ∈ net.activeSet → ‖α n‖ ≤ net.aMax)
    (hFeas : IsStaticLocSlackFeasible net w α τ v s) :
    IsStaticFeasible net ⟨v, w, α⟩ ∧ ∀ k, τ ≤ staticRate net ⟨v, w, α⟩ k := by
  rw [isStaticWellPosed_iff] at hWell
  rcases hWell with ⟨_, _, _, hZeta, _, _, _, _, _, _, hU, hR, _⟩
  rw [isStaticLocSlackFeasible_iff] at hFeas
  rcases hFeas with ⟨hSep, hv0, hv1, haHat, haBar, hRate, hRis⟩
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [isStaticFeasible_iff]; refine ⟨hSep, hUav, hPass, hAct, ?_⟩
    rw [staticRisPower_eq_locPowerCoeff net v α w hZeta.le]
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hv1.2.2 2
    refine le_trans (Finset.sum_le_sum fun n _ ↦ ?_) hRis
    have hc3 := locPowerCoeff_nonneg hZeta.le w n; gcongr
  · have hNum := (haHat k).trans (loc_channel_bounds hZeta.le hv0 hv1 k k).1
    have hDenTerm : ∀ j ∈ Finset.univ.erase k,
        ‖⟪staticEffChannel net v α k, w j⟫_ℂ‖ ^ 2 ≤ s.aBar k j := fun j hj ↦
      (loc_channel_bounds hZeta.le hv0 hv1 k j).2.trans (haBar k j (Finset.ne_of_mem_erase hj))
    let denExact := (∑ j ∈ Finset.univ.erase k, ‖⟪staticEffChannel net v α k, w j⟫_ℂ‖ ^ 2) +
      staticNoiseVar net ⟨v, w, α⟩ k
    let denSlack := staticNoiseVar net ⟨v, w, α⟩ k + ∑ j ∈ Finset.univ.erase k, s.aBar k j
    have hdenExactPos : 0 < denExact := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (staticNoiseVar_pos net ⟨v, w, α⟩ hU hR k)
    have hdenLe : denExact ≤ denSlack := by
      have hsum := Finset.sum_le_sum hDenTerm; dsimp [denExact, denSlack]; linarith
    have hdivLe : s.aHat k / denSlack ≤ ‖⟪staticEffChannel net v α k, w k⟫_ℂ‖ ^ 2 / denExact := by
      rcases le_total 0 (s.aHat k) with ha0 | ha0
      · exact div_le_div₀ (sq_nonneg _) hNum hdenExactPos hdenLe
      · exact (div_nonpos_of_nonpos_of_nonneg ha0 (hdenExactPos.le.trans hdenLe)).trans
          (div_nonneg (sq_nonneg _) hdenExactPos.le)
    obtain ⟨hPos, hτ⟩ := hRate k
    have hSinr : 1 + s.aHat k / denSlack ≤ 1 + staticSinr net ⟨v, w, α⟩ k := by
      rw [staticSinr_def]
      change 1 + s.aHat k / denSlack ≤ 1 + ‖⟪staticEffChannel net v α k, w k⟫_ℂ‖ ^ 2 / denExact
      linarith
    rw [staticRate_def]; exact hτ.trans (Real.log_le_log hPos hSinr)

/-- Canonical exact slack assignment achieving equality in all location slack constraints
at `v₀`. -/
noncomputable def canonicalStaticLocSlacks (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ)
    (v₀ : EuclideanSpace ℝ (Fin 3)) : StaticLocSlacks net.K where
  v0Hat k := ‖v₀ - net.ueLoc k‖ ^ (-net.eps0 / 2)
  v0Bar k := ‖v₀ - net.ueLoc k‖ ^ (-net.eps0 / 2)
  v1Hat := ‖v₀ - net.risLoc‖ ^ (-net.eps1 / 2)
  v1Bar := ‖v₀ - net.risLoc‖ ^ (-net.eps1 / 2)
  aHat k := ‖⟪staticEffChannel net v₀ α k, w k⟫_ℂ‖ ^ 2
  aBar k j := ‖⟪staticEffChannel net v₀ α k, w j⟫_ℂ‖ ^ 2

/-- Definitional equality for `canonicalStaticLocSlacks`. -/
theorem canonicalStaticLocSlacks_def (net : StaticNetwork)
    (w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)) (α : Fin net.N → ℂ)
    (v₀ : EuclideanSpace ℝ (Fin 3)) :
    canonicalStaticLocSlacks net w α v₀ =
      { v0Hat := fun k ↦ ‖v₀ - net.ueLoc k‖ ^ (-net.eps0 / 2)
        v0Bar := fun k ↦ ‖v₀ - net.ueLoc k‖ ^ (-net.eps0 / 2)
        v1Hat := ‖v₀ - net.risLoc‖ ^ (-net.eps1 / 2)
        v1Bar := ‖v₀ - net.risLoc‖ ^ (-net.eps1 / 2)
        aHat := fun k ↦ ‖⟪staticEffChannel net v₀ α k, w k⟫_ℂ‖ ^ 2
        aBar := fun k j ↦ ‖⟪staticEffChannel net v₀ α k, w j⟫_ℂ‖ ^ 2 } := rfl

/-- Anchor tightness of `IsStaticLocSlackFeasible` at `canonicalStaticLocSlacks net w α v₀`. -/
theorem staticLocSlacks_tight {net : StaticNetwork}
    {w : Fin net.K → EuclideanSpace ℂ (Fin net.Nt)} {α : Fin net.N → ℂ}
    {τ : ℝ} {v₀ : EuclideanSpace ℝ (Fin 3)}
    (hWell : IsStaticWellPosed net) (hFeas : IsStaticFeasible net ⟨v₀, w, α⟩)
    (hτ : ∀ k, τ ≤ staticRate net ⟨v₀, w, α⟩ k) :
    IsStaticLocSlackFeasible net w α τ v₀ (canonicalStaticLocSlacks net w α v₀) := by
  set s₀ := canonicalStaticLocSlacks net w α v₀
  rw [isStaticWellPosed_iff] at hWell
  rcases hWell with ⟨_, _, _, hZeta, _, _, _, _, _, _, hU, hR, _⟩
  rw [isStaticFeasible_iff] at hFeas; rcases hFeas with ⟨hSep, _, _, _, hRis⟩
  have hSepNorm := (isStaticSeparated_iff_norm_pos net v₀).mp hSep
  rw [isStaticLocSlackFeasible_iff]
  refine ⟨hSep, fun k ↦ ⟨Real.rpow_pos_of_pos (hSepNorm.1 k) _, le_rfl, le_rfl⟩,
    ⟨Real.rpow_pos_of_pos hSepNorm.2.1 _, le_rfl, le_rfl⟩, fun k ↦ ?_, fun k j _ ↦ ?_,
    fun k ↦ ?_, ?_⟩
  · dsimp only [s₀, canonicalStaticLocSlacks]
    rw [locNumSlackBound_self, rpow_neg_half_sq (norm_nonneg _) net.eps0,
      rpow_neg_half_sq (norm_nonneg _) net.eps1,
      abs_inner_effectiveChannel_sq_eq net v₀ α w hZeta.le k k]
    simp only [locCoeff0_apply, locCoeff1_apply, locCoeff2_apply, mul_assoc]; rfl
  · dsimp only [s₀, canonicalStaticLocSlacks]
    rw [locDenSlackBound_self, rpow_neg_half_sq (norm_nonneg _) net.eps0,
      rpow_neg_half_sq (norm_nonneg _) net.eps1,
      abs_inner_effectiveChannel_sq_eq net v₀ α w hZeta.le k j]
    simp only [locCoeff0_apply, locCoeff1_apply, locCoeff2_apply, mul_assoc]; rfl
  · have hEq : s₀.aHat k / (staticNoiseVar net ⟨v₀, w, α⟩ k +
        ∑ j ∈ Finset.univ.erase k, s₀.aBar k j) = staticSinr net ⟨v₀, w, α⟩ k := by
      rw [staticSinr_def, ← staticEffChannel_def]; dsimp [s₀, canonicalStaticLocSlacks]; ring
    rw [hEq]; have hSinrNonneg : 0 ≤ staticSinr net ⟨v₀, w, α⟩ k := by
      rw [staticSinr_def]; exact div_nonneg (sq_nonneg _)
        (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (staticNoiseVar_pos net ⟨v₀, w, α⟩ hU hR k).le)
    have hτk := hτ k; rw [staticRate_def] at hτk; exact ⟨by linarith, hτk⟩
  · dsimp only [s₀, canonicalStaticLocSlacks]
    rw [← staticRisPower_eq_locPowerCoeff net v₀ α w hZeta.le]; exact hRis

end Papers.arxiv_2306_14008

end
