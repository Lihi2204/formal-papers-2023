module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prin Phunyaphibarn, Junghyun Lee, Bohan
   Wang, Huishuai Zhang, Chulhee Yun, "Gradient Descent with Polyak's Momentum Finds Flatter
   Minima via Large Catapults", arXiv:2311.15051 (v1), https://arxiv.org/abs/2311.15051v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Papers.arxiv_2311_15051.Defs

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Rescaled Heavy-Ball Dynamics, Stopping Times, and `u`-Monotonicity for `arXiv:2311.15051v1`

Rescaled Polyak heavy-ball and gradient descent discrete dynamical systems for the ReLU scalar
network, stopping times `τ₀` and `τ_u`, catapult summary quantities `C_u`, `C_v`, `ū_∞`, `ΔS_∞`,
elliptical energy `P_t`, and monotonicity, convergence, and negative-overshoot limit formulas for
`u_t` from Prin Phunyaphibarn, Junghyun Lee, Bohan Wang, Huishuai Zhang, and Chulhee Yun,
*Gradient Descent with Polyak's Momentum Finds Flatter Minima via Large Catapults*
(`arXiv:2311.15051v1`).

## Main declarations

- `Papers.arxiv_2311_15051.toyIter`, `Papers.arxiv_2311_15051.uSeq`,
  `Papers.arxiv_2311_15051.vSeq`, `Papers.arxiv_2311_15051.uSeq_succ`,
  `Papers.arxiv_2311_15051.vSeq_succ`: rescaled PHB/GD trajectory via
  `Optimization.heavyBallIter` and derived coordinate recurrence equations.
- `Papers.arxiv_2311_15051.uInf`, `Papers.arxiv_2311_15051.tauZero`,
  `Papers.arxiv_2311_15051.unstableInitU`, `Papers.arxiv_2311_15051.tauU`,
  `Papers.arxiv_2311_15051.coeffCu`, `Papers.arxiv_2311_15051.coeffCvENN`,
  `Papers.arxiv_2311_15051.coeffCvPartial`, `Papers.arxiv_2311_15051.uBarInf`,
  `Papers.arxiv_2311_15051.sharpnessDropInf`, `Papers.arxiv_2311_15051.ellipticalEnergy`,
  `Papers.arxiv_2311_15051.gdEnergy`: stopping times, catapult quantities, and elliptical energy.
- `Papers.arxiv_2311_15051.uSeq_antitone`, `Papers.arxiv_2311_15051.tendsto_uSeq_uInf`,
  `Papers.arxiv_2311_15051.uInf_le_uSeq_succ_and_le`,
  `Papers.arxiv_2311_15051.uSeq_eq_geom_of_neg`,
  `Papers.arxiv_2311_15051.uInf_eq_of_tauZero_eq_coe`: `u`-coordinate monotonicity, convergence,
  and closed-form limit when `τ₀ < ∞`.

## Source correspondence

- `005ToyExample.tex:24-27, 100-105`: `toyIter`, `uSeq`, `vSeq`, `uSeq_succ`, `vSeq_succ`,
  `unstableInitU`.
- `005ToyExample.tex:115-119` and `901ToyTheory.tex:11-32`: `uInf`, `tauZero`, `uSeq_antitone`,
  `tendsto_uSeq_uInf`,
  `uInf_le_uSeq_succ_and_le`, `uSeq_eq_geom_of_neg`, `uInf_eq_of_tauZero_eq_coe`.
- `005ToyExample.tex:123-128, 139-146` and
  `901ToyTheory.tex:47, 113-115`: `tauU`, `coeffCu`, `coeffCvENN`, `coeffCvPartial`, `uBarInf`,
  `sharpnessDropInf`, `ellipticalEnergy`, `gdEnergy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_15051

open Filter Topology
open scoped ENNReal

/-! ### Rescaled PHB/GD Dynamics and Stopping Quantities for the ReLU Scalar Network -/

/-- Rescaled Polyak heavy-ball trajectory on `EuclideanSpace ℝ (Fin 2)` for `reluScalarLoss` with
effective step size `(1 + β) η`, momentum `β`, and zero initial velocity `x_{-1} = x_0 = (u₀, v₀)`
(`005ToyExample.tex:24, 100-105`). -/
noncomputable def toyIter (η β u₀ v₀ : ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  Optimization.heavyBallIter (gradient reluScalarLoss) ((1 + β) * η) β
    (ofUV u₀ v₀) (ofUV u₀ v₀) t

/-- Definitional unfolding of `toyIter`. -/
theorem toyIter_def (η β u₀ v₀ : ℝ) (t : ℕ) :
    toyIter η β u₀ v₀ t =
      Optimization.heavyBallIter (gradient reluScalarLoss) ((1 + β) * η) β
        (ofUV u₀ v₀) (ofUV u₀ v₀) t := by rfl

/-- First coordinate `u_t` of `toyIter`. -/
noncomputable def uSeq (η β u₀ v₀ : ℝ) (t : ℕ) : ℝ := toyIter η β u₀ v₀ t 0

/-- Definitional unfolding of `uSeq`. -/
theorem uSeq_def (η β u₀ v₀ : ℝ) (t : ℕ) : uSeq η β u₀ v₀ t = toyIter η β u₀ v₀ t 0 := by rfl

/-- Second coordinate `v_t` of `toyIter`. -/
noncomputable def vSeq (η β u₀ v₀ : ℝ) (t : ℕ) : ℝ := toyIter η β u₀ v₀ t 1

/-- Definitional unfolding of `vSeq`. -/
theorem vSeq_def (η β u₀ v₀ : ℝ) (t : ℕ) : vSeq η β u₀ v₀ t = toyIter η β u₀ v₀ t 1 := by rfl

/-- Lagged coordinate `u_{t-1}` with standard zero-initial-velocity convention `u_{-1} = u₀`. -/
noncomputable def uPrev (η β u₀ v₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | t + 1 => uSeq η β u₀ v₀ t

/-- Definitional unfolding of `uPrev`. -/
theorem uPrev_def (η β u₀ v₀ : ℝ) (t : ℕ) :
    uPrev η β u₀ v₀ t = match t with
      | 0 => u₀
      | k + 1 => uSeq η β u₀ v₀ k := by cases t <;> rfl

/-- Lagged coordinate `v_{t-1}` with standard zero-initial-velocity convention `v_{-1} = v₀`. -/
noncomputable def vPrev (η β u₀ v₀ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | t + 1 => vSeq η β u₀ v₀ t

/-- Definitional unfolding of `vPrev`. -/
theorem vPrev_def (η β u₀ v₀ : ℝ) (t : ℕ) :
    vPrev η β u₀ v₀ t = match t with
      | 0 => v₀
      | k + 1 => vSeq η β u₀ v₀ k := by cases t <;> rfl

@[simp] theorem uPrev_zero (η β u₀ v₀ : ℝ) : uPrev η β u₀ v₀ 0 = u₀ := by rfl
@[simp] theorem uPrev_succ (η β u₀ v₀ : ℝ) (t : ℕ) :
    uPrev η β u₀ v₀ (t + 1) = uSeq η β u₀ v₀ t := by rfl
@[simp] theorem vPrev_zero (η β u₀ v₀ : ℝ) : vPrev η β u₀ v₀ 0 = v₀ := by rfl
@[simp] theorem vPrev_succ (η β u₀ v₀ : ℝ) (t : ℕ) :
    vPrev η β u₀ v₀ (t + 1) = vSeq η β u₀ v₀ t := by rfl

@[simp] theorem toyIter_zero (η β u₀ v₀ : ℝ) : toyIter η β u₀ v₀ 0 = ofUV u₀ v₀ := by rfl
@[simp] theorem uSeq_zero (η β u₀ v₀ : ℝ) : uSeq η β u₀ v₀ 0 = u₀ := by
  rw [uSeq_def, toyIter_zero, ofUV_zero_coord]
@[simp] theorem vSeq_zero (η β u₀ v₀ : ℝ) : vSeq η β u₀ v₀ 0 = v₀ := by
  rw [vSeq_def, toyIter_zero, ofUV_one_coord]

/-- Coordinate decomposition `toyIter η β u₀ v₀ t = ofUV (uSeq η β u₀ v₀ t) (vSeq η β u₀ v₀ t)`. -/
theorem toyIter_eq_ofUV (η β u₀ v₀ : ℝ) (t : ℕ) :
    toyIter η β u₀ v₀ t = ofUV (uSeq η β u₀ v₀ t) (vSeq η β u₀ v₀ t) := by
  rw [uSeq_def, vSeq_def, ofUV_eta]

private lemma heavyBallPair_snd_eq (η β u₀ v₀ : ℝ) (t : ℕ) :
    (Optimization.heavyBallPair (gradient reluScalarLoss) ((1 + β) * η) β
        (ofUV u₀ v₀) (ofUV u₀ v₀) t).2 =
      ofUV (uPrev η β u₀ v₀ t) (vPrev η β u₀ v₀ t) := by
  cases t with
  | zero => simp
  | succ t =>
    rw [Optimization.heavyBallPair_snd, uPrev_succ, vPrev_succ, ← toyIter_def]
    exact toyIter_eq_ofUV η β u₀ v₀ t

/-- Exact `u`-coordinate update rule
`u_{t+1} = (1 - η (1 + β) v_t^2 1[u_t ≥ 0]) u_t + β (u_t - u_{t-1})` (`005ToyExample.tex:102`). -/
theorem uSeq_succ (η β u₀ v₀ : ℝ) (t : ℕ) :
    uSeq η β u₀ v₀ (t + 1) =
      (1 - η * (1 + β) * (vSeq η β u₀ v₀ t) ^ 2 *
        (if 0 ≤ uSeq η β u₀ v₀ t then 1 else 0)) * uSeq η β u₀ v₀ t +
        β * (uSeq η β u₀ v₀ t - uPrev η β u₀ v₀ t) := by
  rw [uSeq_def, toyIter_def, Optimization.heavyBallIter_succ, heavyBallPair_snd_eq]
  have hcur : Optimization.heavyBallIter (gradient reluScalarLoss) ((1 + β) * η) β
      (ofUV u₀ v₀) (ofUV u₀ v₀) t = ofUV (uSeq η β u₀ v₀ t) (vSeq η β u₀ v₀ t) := by
    rw [← toyIter_def]
    exact toyIter_eq_ofUV η β u₀ v₀ t
  rw [hcur, gradient_reluScalarLoss_ofUV]
  by_cases hu : 0 ≤ uSeq η β u₀ v₀ t
  · simp only [hu, ↓reduceIte, ← ofUV_smul, ← ofUV_sub, ← ofUV_add, ofUV_zero_coord]
    ring
  · simp only [hu, ↓reduceIte, smul_zero, sub_zero, ← ofUV_sub, ← ofUV_smul, ← ofUV_add,
      ofUV_zero_coord]
    ring

/-- Exact `v`-coordinate update rule
`v_{t+1} = (1 - η (1 + β) u_t^2 1[u_t ≥ 0]) v_t + β (v_t - v_{t-1})` (`005ToyExample.tex:103`). -/
theorem vSeq_succ (η β u₀ v₀ : ℝ) (t : ℕ) :
    vSeq η β u₀ v₀ (t + 1) =
      (1 - η * (1 + β) * (uSeq η β u₀ v₀ t) ^ 2 *
        (if 0 ≤ uSeq η β u₀ v₀ t then 1 else 0)) * vSeq η β u₀ v₀ t +
        β * (vSeq η β u₀ v₀ t - vPrev η β u₀ v₀ t) := by
  rw [vSeq_def, toyIter_def, Optimization.heavyBallIter_succ, heavyBallPair_snd_eq]
  have hcur : Optimization.heavyBallIter (gradient reluScalarLoss) ((1 + β) * η) β
      (ofUV u₀ v₀) (ofUV u₀ v₀) t = ofUV (uSeq η β u₀ v₀ t) (vSeq η β u₀ v₀ t) := by
    rw [← toyIter_def]
    exact toyIter_eq_ofUV η β u₀ v₀ t
  rw [hcur, gradient_reluScalarLoss_ofUV]
  by_cases hu : 0 ≤ uSeq η β u₀ v₀ t
  · simp only [hu, ↓reduceIte, ← ofUV_smul, ← ofUV_sub, ← ofUV_add, ofUV_one_coord]
    ring
  · simp only [hu, ↓reduceIte, smul_zero, sub_zero, ← ofUV_sub, ← ofUV_smul, ← ofUV_add,
      ofUV_one_coord]
    ring

/-- Difference form `u_{t+1} - u_t = β (u_t - u_{t-1}) - η (1 + β) u_t v_t^2 1[u_t ≥ 0]`
(`901ToyTheory.tex:15`). -/
theorem uSeq_succ_sub (η β u₀ v₀ : ℝ) (t : ℕ) :
    uSeq η β u₀ v₀ (t + 1) - uSeq η β u₀ v₀ t =
      β * (uSeq η β u₀ v₀ t - uPrev η β u₀ v₀ t) -
        η * (1 + β) * uSeq η β u₀ v₀ t * (vSeq η β u₀ v₀ t) ^ 2 *
          (if 0 ≤ uSeq η β u₀ v₀ t then 1 else 0) := by
  rw [uSeq_succ]
  ring

/-- Gradient descent (`β = 0`) specialization of `uSeq_succ`. -/
theorem uSeq_succ_gd (η u₀ v₀ : ℝ) (t : ℕ) :
    uSeq η 0 u₀ v₀ (t + 1) =
      (1 - η * (vSeq η 0 u₀ v₀ t) ^ 2 *
        (if 0 ≤ uSeq η 0 u₀ v₀ t then 1 else 0)) * uSeq η 0 u₀ v₀ t := by
  rw [uSeq_succ]
  ring

/-- Gradient descent (`β = 0`) specialization of `vSeq_succ`. -/
theorem vSeq_succ_gd (η u₀ v₀ : ℝ) (t : ℕ) :
    vSeq η 0 u₀ v₀ (t + 1) =
      (1 - η * (uSeq η 0 u₀ v₀ t) ^ 2 *
        (if 0 ≤ uSeq η 0 u₀ v₀ t then 1 else 0)) * vSeq η 0 u₀ v₀ t := by
  rw [vSeq_succ]
  ring

private lemma sInf_enat_eq_find {P : ℕ → Prop} (hex : ∃ n : ℕ, P n) :
    ∃ n : ℕ, sInf { t : ℕ∞ | ∃ m : ℕ, t = m ∧ P m } = (n : ℕ∞) ∧ P n ∧
      ∀ m : ℕ, m < n → ¬ P m := by
  classical
  let n := Nat.find hex
  refine ⟨n, le_antisymm ?_ ?_, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
  · exact sInf_le ⟨n, rfl, Nat.find_spec hex⟩
  · refine le_sInf ?_
    rintro _ ⟨m, rfl, hm⟩
    exact Nat.cast_le.mpr (Nat.find_min' hex hm)

/-- Asymptotic infimum / limit `u_∞ := lim_{t → ∞} u_t` (`005ToyExample.tex:117`). -/
noncomputable def uInf (η β u₀ v₀ : ℝ) : ℝ := sInf (Set.range (uSeq η β u₀ v₀))

/-- Definitional unfolding of `uInf`. -/
theorem uInf_def (η β u₀ v₀ : ℝ) : uInf η β u₀ v₀ = sInf (Set.range (uSeq η β u₀ v₀)) := by rfl

/-- First hitting time `τ₀ := inf {t ≥ 0 : u_t < 0} ∈ ℕ∞` (`005ToyExample.tex:118`). -/
noncomputable def tauZero (η β u₀ v₀ : ℝ) : ℕ∞ :=
  sInf { t : ℕ∞ | ∃ n : ℕ, t = n ∧ uSeq η β u₀ v₀ n < 0 }

/-- Definitional unfolding of `tauZero`. -/
theorem tauZero_def (η β u₀ v₀ : ℝ) :
    tauZero η β u₀ v₀ = sInf { t : ℕ∞ | ∃ n : ℕ, t = n ∧ uSeq η β u₀ v₀ n < 0 } := by rfl

@[simp] theorem tauZero_eq_top_iff (η β u₀ v₀ : ℝ) :
    tauZero η β u₀ v₀ = ⊤ ↔ ∀ n : ℕ, 0 ≤ uSeq η β u₀ v₀ n := by
  rw [tauZero_def, sInf_eq_top]
  constructor
  · intro h n
    by_contra! hn
    exact ENat.natCast_ne_top n (h n ⟨n, rfl, hn⟩)
  · rintro h _ ⟨n, rfl, hn⟩
    exact absurd hn (not_lt.mpr (h n))

/-- Unstable initialization `u₀ = √((2 + ε) / η)` slightly above the maximum stable sharpness
(`005ToyExample.tex:26`). -/
noncomputable def unstableInitU (η ε : ℝ) : ℝ := Real.sqrt ((2 + ε) / η)

/-- Definitional unfolding of `unstableInitU`. -/
theorem unstableInitU_def (η ε : ℝ) : unstableInitU η ε = Real.sqrt ((2 + ε) / η) := by rfl

@[simp] theorem unstableInitU_nonneg (η ε : ℝ) : 0 ≤ unstableInitU η ε := by
  rw [unstableInitU_def]
  exact Real.sqrt_nonneg _

/-- Squared unstable initialization `(unstableInitU η ε)^2 = (2 + ε) / η` for `η > 0` and
`ε ≥ -2`. -/
theorem unstableInitU_sq {η ε : ℝ} (hη : 0 < η) (hε : -2 ≤ ε) :
    (unstableInitU η ε) ^ 2 = (2 + ε) / η := by
  rw [unstableInitU_def, Real.sq_sqrt]
  exact div_nonneg (by linarith) hη.le

/-- Threshold crossing time `τ_u := inf {t ≥ 0 : u_t^2 < (2 - ε) / η} ∈ ℕ∞` starting from
`u₀ = √((2 + ε) / η)` (`005ToyExample.tex:125`). -/
noncomputable def tauU (η β ε v₀ : ℝ) : ℕ∞ :=
  sInf { t : ℕ∞ | ∃ n : ℕ, t = n ∧
    (uSeq η β (unstableInitU η ε) v₀ n) ^ 2 < (2 - ε) / η }

/-- Definitional unfolding of `tauU`. -/
theorem tauU_def (η β ε v₀ : ℝ) :
    tauU η β ε v₀ = sInf { t : ℕ∞ | ∃ n : ℕ, t = n ∧
      (uSeq η β (unstableInitU η ε) v₀ n) ^ 2 < (2 - ε) / η } := by rfl

/-- Natural-number extraction of `tauU` when `tauU η β ε v₀ < ⊤`. -/
noncomputable def tauUNat (η β ε v₀ : ℝ) : ℕ := (tauU η β ε v₀).toNat

/-- Definitional unfolding of `tauUNat`. -/
theorem tauUNat_def (η β ε v₀ : ℝ) : tauUNat η β ε v₀ = (tauU η β ε v₀).toNat := by rfl

@[simp] theorem coe_tauUNat_of_lt_top {η β ε v₀ : ℝ} (h : tauU η β ε v₀ < ⊤) :
    (tauUNat η β ε v₀ : ℕ∞) = tauU η β ε v₀ := by
  rw [tauUNat_def]
  exact ENat.natCast_toNat h.ne

/-- When `τ_u < ∞`, the iterate at `τ_u` satisfies `u_{τ_u}^2 < (2 - ε) / η`. -/
theorem uSeq_tauUNat_sq_lt {η β ε v₀ : ℝ} (h : tauU η β ε v₀ < ⊤) :
    (uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀)) ^ 2 < (2 - ε) / η := by
  have hex : ∃ n : ℕ, (uSeq η β (unstableInitU η ε) v₀ n) ^ 2 < (2 - ε) / η := by
    by_contra! hall
    have htop : tauU η β ε v₀ = ⊤ := by
      rw [tauU_def, sInf_eq_top]
      rintro _ ⟨n, rfl, hlt⟩
      exact absurd hlt (not_lt.mpr (hall n))
    exact h.ne htop
  obtain ⟨n, hn_eq, hn_lt, _⟩ := sInf_enat_eq_find hex
  rw [← tauU_def] at hn_eq
  have hnat : tauUNat η β ε v₀ = n := by rw [tauUNat_def, hn_eq]; rfl
  rwa [hnat]

/-- Before `τ_u` (`t < τ_u`), every iterate satisfies `u_t^2 ≥ (2 - ε) / η`. -/
theorem le_uSeq_sq_of_lt_tauU {η β ε v₀ : ℝ} {t : ℕ} (ht : (t : ℕ∞) < tauU η β ε v₀) :
    (2 - ε) / η ≤ (uSeq η β (unstableInitU η ε) v₀ t) ^ 2 := by
  by_contra! hlt
  have hle : tauU η β ε v₀ ≤ (t : ℕ∞) := by
    rw [tauU_def]
    exact sInf_le ⟨t, rfl, hlt⟩
  exact not_lt_of_ge hle ht

/-- Pre-crossing momentum term `C_u := (u_{τ_u} - β u_{τ_u - 1}) / (1 - β)`
(`005ToyExample.tex:126`). -/
noncomputable def coeffCu (η β ε v₀ : ℝ) : ℝ :=
  (uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀) -
    β * uPrev η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀)) / (1 - β)

/-- Definitional unfolding of `coeffCu`. -/
theorem coeffCu_def (η β ε v₀ : ℝ) :
    coeffCu η β ε v₀ =
      (uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀) -
        β * uPrev η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀)) / (1 - β) := by rfl

/-- Extended-nonnegative Stage-4 oscillation accumulator
`C_v := ((1 + β) / (1 - β)) ∑_{t = τ_u}^∞ v_t^2 ∈ ℝ≥0∞` (`005ToyExample.tex:127`), avoiding real
`tsum = 0` distortion if the series diverges. -/
noncomputable def coeffCvENN (η β ε v₀ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + β) / (1 - β)) *
    ∑' k : ℕ, ENNReal.ofReal ((vSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + k)) ^ 2)

/-- Definitional unfolding of `coeffCvENN`. -/
theorem coeffCvENN_def (η β ε v₀ : ℝ) :
    coeffCvENN η β ε v₀ =
      ENNReal.ofReal ((1 + β) / (1 - β)) *
        ∑' k : ℕ,
          ENNReal.ofReal ((vSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + k)) ^ 2) := by
  rfl

/-- Finite-horizon partial sum `C_v(N) := ((1 + β) / (1 - β)) ∑_{t = τ_u}^N v_t^2`
(`901ToyTheory.tex:47`). -/
noncomputable def coeffCvPartial (η β ε v₀ : ℝ) (N : ℕ) : ℝ :=
  (1 + β) / (1 - β) *
    ∑ t ∈ Finset.Icc (tauUNat η β ε v₀) N, (vSeq η β (unstableInitU η ε) v₀ t) ^ 2

/-- Definitional unfolding of `coeffCvPartial`. -/
theorem coeffCvPartial_def (η β ε v₀ : ℝ) (N : ℕ) :
    coeffCvPartial η β ε v₀ N =
      (1 + β) / (1 - β) *
        ∑ t ∈ Finset.Icc (tauUNat η β ε v₀) N, (vSeq η β (unstableInitU η ε) v₀ t) ^ 2 := by
  rfl

/-- Theoretical upper bound `ū_∞ := C_u / (1 + η C_v)` (`005ToyExample.tex:141-143`), evaluating
to `0` when `C_v = ∞`. -/
noncomputable def uBarInf (η β ε v₀ : ℝ) : ℝ :=
  if coeffCvENN η β ε v₀ = ⊤ then 0
  else coeffCu η β ε v₀ / (1 + η * (coeffCvENN η β ε v₀).toReal)

/-- Definitional unfolding of `uBarInf`. -/
theorem uBarInf_def (η β ε v₀ : ℝ) :
    uBarInf η β ε v₀ =
      if coeffCvENN η β ε v₀ = ⊤ then 0
      else coeffCu η β ε v₀ / (1 + η * (coeffCvENN η β ε v₀).toReal) := by rfl

/-- Asymptotic sharpness reduction `ΔS_∞ := S(u₀, 0) - S(u_∞, 0)` (`005ToyExample.tex:146`). -/
noncomputable def sharpnessDropInf (η β ε v₀ : ℝ) : ℝ :=
  reluMinSharpness (unstableInitU η ε) - reluMinSharpness (uInf η β (unstableInitU η ε) v₀)

/-- Definitional unfolding of `sharpnessDropInf`. -/
theorem sharpnessDropInf_def (η β ε v₀ : ℝ) :
    sharpnessDropInf η β ε v₀ =
      reluMinSharpness (unstableInitU η ε) -
        reluMinSharpness (uInf η β (unstableInitU η ε) v₀) := by
  rfl

/-- Elliptical energy `P(u, v) := (u - √(2 / η))^2 + (1/2) v^2` centered at `(√(2 / η), 0)`
(`005ToyExample.tex:199`, `901ToyTheory.tex:114`). -/
noncomputable def ellipticalEnergy (η u v : ℝ) : ℝ :=
  (u - Real.sqrt (2 / η)) ^ 2 + (1 / 2 : ℝ) * v ^ 2

/-- Definitional unfolding of `ellipticalEnergy`. -/
theorem ellipticalEnergy_def (η u v : ℝ) :
    ellipticalEnergy η u v = (u - Real.sqrt (2 / η)) ^ 2 + (1 / 2 : ℝ) * v ^ 2 := by rfl

@[simp] theorem ellipticalEnergy_nonneg (η u v : ℝ) : 0 ≤ ellipticalEnergy η u v := by
  rw [ellipticalEnergy_def]
  positivity

/-- Elliptical energy `P_t` along the GD (`β = 0`) trajectory initialized at `(u₀, v₀)` with
`u₀ = √((2 + ε) / η)` (`901ToyTheory.tex:114`). -/
noncomputable def gdEnergy (η ε v₀ : ℝ) (t : ℕ) : ℝ :=
  ellipticalEnergy η (uSeq η 0 (unstableInitU η ε) v₀ t) (vSeq η 0 (unstableInitU η ε) v₀ t)

/-- Definitional unfolding of `gdEnergy`. -/
theorem gdEnergy_def (η ε v₀ : ℝ) (t : ℕ) :
    gdEnergy η ε v₀ t =
      ellipticalEnergy η (uSeq η 0 (unstableInitU η ε) v₀ t)
        (vSeq η 0 (unstableInitU η ε) v₀ t) := by
  rfl

@[simp] theorem gdEnergy_nonneg (η ε v₀ : ℝ) (t : ℕ) : 0 ≤ gdEnergy η ε v₀ t := by
  rw [gdEnergy_def]
  exact ellipticalEnergy_nonneg _ _ _

/-! ### Monotonicity, Convergence, and Negative-Overshoot Limit of `u_t` -/

private lemma uSeq_step_nonpos {η β : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (u₀ v₀ : ℝ) :
    ∀ t : ℕ, uSeq η β u₀ v₀ (t + 1) ≤ uSeq η β u₀ v₀ t := by
  intro t
  induction t with
  | zero =>
    have h := uSeq_succ_sub η β u₀ v₀ 0
    simp only [uSeq_zero, uPrev_zero, sub_self, mul_zero, zero_sub] at h
    have hterm : 0 ≤ η * (1 + β) * u₀ * (vSeq η β u₀ v₀ 0) ^ 2 *
        (if 0 ≤ u₀ then 1 else 0) := by
      by_cases hu : 0 ≤ u₀
      · simp only [hu, ↓reduceIte, mul_one]
        positivity
      · simp [hu]
    rw [uSeq_zero]
    linarith
  | succ t ih =>
    have h := uSeq_succ_sub η β u₀ v₀ (t + 1)
    rw [uPrev_succ] at h
    have h1 : β * (uSeq η β u₀ v₀ (t + 1) - uSeq η β u₀ v₀ t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ0 (sub_nonpos.mpr ih)
    have h2 : 0 ≤ η * (1 + β) * uSeq η β u₀ v₀ (t + 1) * (vSeq η β u₀ v₀ (t + 1)) ^ 2 *
        (if 0 ≤ uSeq η β u₀ v₀ (t + 1) then 1 else 0) := by
      by_cases hu : 0 ≤ uSeq η β u₀ v₀ (t + 1)
      · simp only [hu, ↓reduceIte, mul_one]
        positivity
      · simp [hu]
    linarith

/-- The sequence `u_t` is antitone (`u_{t+1} ≤ u_t` for all `t ≥ 0`) whenever `η ≥ 0` and
`β ≥ 0` (`005ToyExample.tex:117`, `901ToyTheory.tex:18-25`). -/
theorem uSeq_antitone {η β : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (u₀ v₀ : ℝ) :
    Antitone (uSeq η β u₀ v₀) :=
  antitone_nat_of_succ_le (uSeq_step_nonpos hη hβ0 u₀ v₀)

/-- Exact geometric-series formula
`u_t = u_{τ₀} + (β (u_{τ₀ - 1} - u_{τ₀}) / (1 - β)) (β^{t - τ₀} - 1)` for all `t ≥ τ₀` once
`u_{τ₀} < 0` (`901ToyTheory.tex:28-30`). -/
theorem uSeq_eq_geom_of_neg {η β : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {u₀ v₀ : ℝ} {n : ℕ} (hn : uSeq η β u₀ v₀ n < 0) {t : ℕ} (ht : n ≤ t) :
    uSeq η β u₀ v₀ t =
      uSeq η β u₀ v₀ n +
        β * (uPrev η β u₀ v₀ n - uSeq η β u₀ v₀ n) / (1 - β) * (β ^ (t - n) - 1) := by
  have hant := uSeq_antitone hη hβ0 u₀ v₀
  have hdiff : ∀ k : ℕ,
      uSeq η β u₀ v₀ (n + k + 1) - uSeq η β u₀ v₀ (n + k) =
        β ^ (k + 1) * (uSeq η β u₀ v₀ n - uPrev η β u₀ v₀ n) := by
    intro k
    induction k with
    | zero =>
      have hneg : ¬ 0 ≤ uSeq η β u₀ v₀ n := not_le.mpr hn
      simpa [pow_one, hneg] using uSeq_succ_sub η β u₀ v₀ n
    | succ k ih =>
      have hneg : ¬ 0 ≤ uSeq η β u₀ v₀ (n + k + 1) :=
        not_le.mpr (lt_of_le_of_lt (hant (Nat.le_add_right n (k + 1))) hn)
      have hstep := uSeq_succ_sub η β u₀ v₀ (n + k + 1)
      simp only [hneg, ↓reduceIte, mul_zero, sub_zero, uPrev_succ] at hstep
      have hidx : n + (k + 1) = n + k + 1 := by omega
      rw [hidx, hstep, ih]
      ring
  have hβne : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hadd : ∀ m : ℕ,
      uSeq η β u₀ v₀ (n + m) =
        uSeq η β u₀ v₀ n +
          β * (uPrev η β u₀ v₀ n - uSeq η β u₀ v₀ n) / (1 - β) * (β ^ m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have hstep := hdiff m
      have heq : uSeq η β u₀ v₀ (n + (m + 1)) =
          uSeq η β u₀ v₀ (n + m) + β ^ (m + 1) * (uSeq η β u₀ v₀ n - uPrev η β u₀ v₀ n) := by
        have hidx : n + (m + 1) = n + m + 1 := by omega
        rw [hidx]
        linarith
      rw [heq, ihm]
      field_simp [hβne]
      ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  simpa [Nat.add_sub_cancel_left] using hadd m

/-- The range of `uSeq η β u₀ v₀` is bounded below for all `η ≥ 0` and `β ∈ [0, 1)`. -/
theorem bddBelow_range_uSeq {η β : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u₀ v₀ : ℝ) :
    BddBelow (Set.range (uSeq η β u₀ v₀)) := by
  by_cases htop : tauZero η β u₀ v₀ = ⊤
  · refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (tauZero_eq_top_iff η β u₀ v₀).mp htop t
  · have hex : ∃ n : ℕ, uSeq η β u₀ v₀ n < 0 := by
      by_contra! hall
      exact htop ((tauZero_eq_top_iff η β u₀ v₀).mpr hall)
    obtain ⟨n, _, hn, _⟩ := sInf_enat_eq_find hex
    have hant := uSeq_antitone hη hβ0 u₀ v₀
    have hup : uSeq η β u₀ v₀ n ≤ uPrev η β u₀ v₀ n := by
      cases n with
      | zero => simp
      | succ k => rw [uPrev_succ]; exact hant (Nat.le_succ k)
    refine ⟨(uSeq η β u₀ v₀ n - β * uPrev η β u₀ v₀ n) / (1 - β), ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases hnt : n ≤ t
    · rw [uSeq_eq_geom_of_neg hη hβ0 hβ1 hn hnt]
      have h1b : 0 < 1 - β := sub_pos.mpr hβ1
      have hpow : 0 ≤ β ^ (t - n) := pow_nonneg hβ0 _
      have hnonneg : 0 ≤ β * (uPrev η β u₀ v₀ n - uSeq η β u₀ v₀ n) / (1 - β) * β ^ (t - n) := by
        have hdiff_nn : 0 ≤ uPrev η β u₀ v₀ n - uSeq η β u₀ v₀ n := sub_nonneg.mpr hup
        positivity
      have hid : uSeq η β u₀ v₀ n +
            β * (uPrev η β u₀ v₀ n - uSeq η β u₀ v₀ n) / (1 - β) * (β ^ (t - n) - 1) =
          (uSeq η β u₀ v₀ n - β * uPrev η β u₀ v₀ n) / (1 - β) +
            β * (uPrev η β u₀ v₀ n - uSeq η β u₀ v₀ n) / (1 - β) * β ^ (t - n) := by
        field_simp [h1b.ne']
        ring
      linarith
    · have htn : t ≤ n := Nat.le_of_not_ge hnt
      have hlim_le : (uSeq η β u₀ v₀ n - β * uPrev η β u₀ v₀ n) / (1 - β) ≤ uSeq η β u₀ v₀ n := by
        rw [div_le_iff₀ (sub_pos.mpr hβ1)]
        nlinarith
      exact hlim_le.trans (hant htn)

/-- Monotone convergence `lim_{t → ∞} u_t = u_∞` for all `η ≥ 0` and `β ∈ [0, 1)`
(`005ToyExample.tex:117`). -/
theorem tendsto_uSeq_uInf {η β : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u₀ v₀ : ℝ) :
    Tendsto (uSeq η β u₀ v₀) atTop (𝓝 (uInf η β u₀ v₀)) := by
  rw [uInf_def]
  exact tendsto_atTop_ciInf (uSeq_antitone hη hβ0 u₀ v₀) (bddBelow_range_uSeq hη hβ0 hβ1 u₀ v₀)

/-- Monotone chain `u_∞ ≤ u_{t+1} ≤ u_t` for all `t ≥ 0` (`005ToyExample.tex:117`). -/
theorem uInf_le_uSeq_succ_and_le {η β : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (u₀ v₀ : ℝ) (t : ℕ) :
    uInf η β u₀ v₀ ≤ uSeq η β u₀ v₀ (t + 1) ∧ uSeq η β u₀ v₀ (t + 1) ≤ uSeq η β u₀ v₀ t := by
  rw [uInf_def]
  exact ⟨csInf_le (bddBelow_range_uSeq hη hβ0 hβ1 u₀ v₀) ⟨t + 1, rfl⟩,
    uSeq_antitone hη hβ0 u₀ v₀ (Nat.le_succ t)⟩

/-- Every iterate `u_t` is bounded below by the limit `u_∞` whenever `η ≥ 0` and `β ∈ [0, 1)`. -/
theorem uInf_le_uSeq {η β : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u₀ v₀ : ℝ) (t : ℕ) :
    uInf η β u₀ v₀ ≤ uSeq η β u₀ v₀ t := by
  rw [uInf_def]
  exact csInf_le (bddBelow_range_uSeq hη hβ0 hβ1 u₀ v₀) ⟨t, rfl⟩

/-- When `τ₀ = ∞`, the limit `u_∞` is nonnegative (`901ToyTheory.tex:26`). -/
theorem uInf_nonneg_of_tauZero_eq_top {η β u₀ v₀ : ℝ}
    (htop : tauZero η β u₀ v₀ = ⊤) : 0 ≤ uInf η β u₀ v₀ := by
  rw [uInf_def]
  refine le_csInf ⟨uSeq η β u₀ v₀ 0, 0, rfl⟩ ?_
  rintro _ ⟨t, rfl⟩
  exact (tauZero_eq_top_iff η β u₀ v₀).mp htop t

/-- When `τ₀ = ∞`, the asymptotic sharpness reduction equals `u₀^2 - u_∞^2`
(`005ToyExample.tex:146`). -/
theorem sharpnessDropInf_eq_sq_sub_sq {η β ε v₀ : ℝ}
    (htop : tauZero η β (unstableInitU η ε) v₀ = ⊤) :
    sharpnessDropInf η β ε v₀ =
      (unstableInitU η ε) ^ 2 - (uInf η β (unstableInitU η ε) v₀) ^ 2 := by
  rw [sharpnessDropInf_def, reluMinSharpness_of_nonneg (unstableInitU_nonneg η ε),
    reluMinSharpness_of_nonneg (uInf_nonneg_of_tauZero_eq_top htop)]

/-- Exact closed-form limit `u_∞ = (u_{τ₀} - β u_{τ₀ - 1}) / (1 - β)` whenever `τ₀ = n < ∞`
(`005ToyExample.tex:118`). -/
theorem uInf_eq_of_tauZero_eq_coe {η β : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {u₀ v₀ : ℝ} {n : ℕ} (htau : tauZero η β u₀ v₀ = (n : ℕ∞)) :
    uInf η β u₀ v₀ = (uSeq η β u₀ v₀ n - β * uPrev η β u₀ v₀ n) / (1 - β) := by
  have hex : ∃ m : ℕ, uSeq η β u₀ v₀ m < 0 := by
    by_contra! hall
    have htop := (tauZero_eq_top_iff η β u₀ v₀).mpr hall
    rw [htop] at htau
    exact ENat.natCast_ne_top n htau.symm
  obtain ⟨m, hm_eq, hneg, _⟩ := sInf_enat_eq_find hex
  rw [← tauZero_def, htau] at hm_eq
  have hmn : m = n := Nat.cast_injective hm_eq.symm
  subst hmn
  have htend1 := tendsto_uSeq_uInf hη hβ0 hβ1 u₀ v₀
  have htend_shift : Tendsto (fun k : ℕ ↦ uSeq η β u₀ v₀ (k + m)) atTop (𝓝 (uInf η β u₀ v₀)) :=
    htend1.comp (tendsto_add_atTop_nat m)
  have hpow : Tendsto (fun k : ℕ ↦ β ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1
  have htend2 : Tendsto
      (fun k : ℕ ↦ uSeq η β u₀ v₀ m +
        β * (uPrev η β u₀ v₀ m - uSeq η β u₀ v₀ m) / (1 - β) * (β ^ k - 1))
      atTop
      (𝓝 (uSeq η β u₀ v₀ m +
        β * (uPrev η β u₀ v₀ m - uSeq η β u₀ v₀ m) / (1 - β) * (0 - 1))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (hpow.sub tendsto_const_nhds))
  have hcongr : (fun k : ℕ ↦ uSeq η β u₀ v₀ (k + m)) =
      (fun k : ℕ ↦ uSeq η β u₀ v₀ m +
        β * (uPrev η β u₀ v₀ m - uSeq η β u₀ v₀ m) / (1 - β) * (β ^ k - 1)) := by
    ext k
    have hk : m + k = k + m := Nat.add_comm m k
    rw [← hk]
    simpa using uSeq_eq_geom_of_neg hη hβ0 hβ1 hneg (Nat.le_add_right m k)
  rw [← hcongr] at htend2
  have heq := tendsto_nhds_unique htend_shift htend2
  have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  rw [heq]
  field_simp [h1b]
  ring

end Papers.arxiv_2311_15051
