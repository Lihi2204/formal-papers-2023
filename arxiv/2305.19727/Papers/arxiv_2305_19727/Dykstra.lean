module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19727.DykstraPotential

/-!
# Unbalanced Low-Rank Optimal Transport: Scaling-Space Algorithm 6

Algorithm 6 scaling-space Dykstra updates and iterates,
exponential correspondence with potential-space updates, `Π_r⁺` feasibility, and stopping
criterion (`sections/contrib.tex` 64–96; `sections/appendix.tex` Alg. 6 & App. C.2). Errata: none.
-/

public section
noncomputable section

open Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2305_19727

/-! ### Scaling-Space Algorithm 6, Exponential Correspondence, Feasibility, and Termination -/

section ScalingDykstra

variable {ι κ ρ : Type*}

/-- Scaling-space Dykstra update for `u₁ = (a / (Ξ₁ v₁))^{τ₁ / (τ₁ + 1 / γ)}`. -/
def dykstraScaleNextU1 [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (Ξ₁ : Matrix ι ρ ℝ) (v₁ : ρ → ℝ)
    (i : ι) : ℝ :=
  (a i / (Ξ₁ *ᵥ v₁) i) ^ (τ₁ / (τ₁ + 1 / γ))
theorem dykstraScaleNextU1_def [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (v₁ : ρ → ℝ) (i : ι) : dykstraScaleNextU1 γ τ₁ a Ξ₁ v₁ i =
      (a i / (Ξ₁ *ᵥ v₁) i) ^ (τ₁ / (τ₁ + 1 / γ)) := (rfl)
@[simp, grind =] theorem dykstraScaleNextU1_apply [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (v₁ : ρ → ℝ) (i : ι) : dykstraScaleNextU1 γ τ₁ a Ξ₁ v₁ i =
      (a i / (Ξ₁ *ᵥ v₁) i) ^ (τ₁ / (τ₁ + 1 / γ)) := (rfl)

/-- Scaling-space Dykstra update for `u₂ = (b / (Ξ₂ v₂))^{τ₂ / (τ₂ + 1 / γ)}`. -/
def dykstraScaleNextU2 [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ) (Ξ₂ : Matrix κ ρ ℝ) (v₂ : ρ → ℝ)
    (j : κ) : ℝ :=
  (b j / (Ξ₂ *ᵥ v₂) j) ^ (τ₂ / (τ₂ + 1 / γ))
theorem dykstraScaleNextU2_def [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ) (Ξ₂ : Matrix κ ρ ℝ)
    (v₂ : ρ → ℝ) (j : κ) : dykstraScaleNextU2 γ τ₂ b Ξ₂ v₂ j =
      (b j / (Ξ₂ *ᵥ v₂) j) ^ (τ₂ / (τ₂ + 1 / γ)) := (rfl)
@[simp, grind =] theorem dykstraScaleNextU2_apply [Fintype ρ] (γ τ₂ : ℝ) (b : κ → ℝ)
    (Ξ₂ : Matrix κ ρ ℝ) (v₂ : ρ → ℝ) (j : κ) : dykstraScaleNextU2 γ τ₂ b Ξ₂ v₂ j =
      (b j / (Ξ₂ *ᵥ v₂) j) ^ (τ₂ / (τ₂ + 1 / γ)) := (rfl)

section
variable [Fintype ι] [Fintype κ] (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
  (u₁ : ι → ℝ) (u₂ : κ → ℝ) (l : ρ)

/-- Scaling-space Dykstra latent marginal `g = (ξ₃ ⊙ (Ξ₁ᵀ u₁) ⊙ (Ξ₂ᵀ u₂))^{1/3}`. -/
def dykstraScaleNextG : ℝ := (ξ₃ l * (Ξ₁ᵀ *ᵥ u₁) l * (Ξ₂ᵀ *ᵥ u₂) l) ^ ((1 : ℝ) / 3)
theorem dykstraScaleNextG_def : dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ u₁ u₂ l =
    (ξ₃ l * (Ξ₁ᵀ *ᵥ u₁) l * (Ξ₂ᵀ *ᵥ u₂) l) ^ ((1 : ℝ) / 3) := (rfl)
@[simp, grind =] theorem dykstraScaleNextG_apply : dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ u₁ u₂ l =
    (ξ₃ l * (Ξ₁ᵀ *ᵥ u₁) l * (Ξ₂ᵀ *ᵥ u₂) l) ^ ((1 : ℝ) / 3) := (rfl)

/-- Scaling-space Dykstra update for `v₁ = g / (Ξ₁ᵀ u₁)`. -/
def dykstraScaleNextV1 : ℝ := dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ u₁ u₂ l / (Ξ₁ᵀ *ᵥ u₁) l
theorem dykstraScaleNextV1_def : dykstraScaleNextV1 Ξ₁ Ξ₂ ξ₃ u₁ u₂ l =
    dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ u₁ u₂ l / (Ξ₁ᵀ *ᵥ u₁) l := (rfl)
@[simp, grind =] theorem dykstraScaleNextV1_apply : dykstraScaleNextV1 Ξ₁ Ξ₂ ξ₃ u₁ u₂ l =
    dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ u₁ u₂ l / (Ξ₁ᵀ *ᵥ u₁) l := (rfl)

/-- Scaling-space Dykstra update for `v₂ = g / (Ξ₂ᵀ u₂)`. -/
def dykstraScaleNextV2 : ℝ := dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ u₁ u₂ l / (Ξ₂ᵀ *ᵥ u₂) l
theorem dykstraScaleNextV2_def : dykstraScaleNextV2 Ξ₁ Ξ₂ ξ₃ u₁ u₂ l =
    dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ u₁ u₂ l / (Ξ₂ᵀ *ᵥ u₂) l := (rfl)
@[simp, grind =] theorem dykstraScaleNextV2_apply : dykstraScaleNextV2 Ξ₁ Ξ₂ ξ₃ u₁ u₂ l =
    dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ u₁ u₂ l / (Ξ₂ᵀ *ᵥ u₂) l := (rfl)
end

/-- Strict positivity of `dykstraScaleNextU1` when `a, Ξ₁, v₁ > 0`. -/
theorem isPosVec_dykstraScaleNextU1 [Fintype ρ] [Nonempty ρ] (γ τ₁ : ℝ) {a : ι → ℝ}
    (ha : IsPosVec a) {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {v₁ : ρ → ℝ} (hv₁ : IsPosVec v₁) :
    IsPosVec (dykstraScaleNextU1 γ τ₁ a Ξ₁ v₁) := isPosVec_iff.mpr fun i ↦
  Real.rpow_pos_of_pos (div_pos (isPosVec_iff.mp ha i) (mulVec_pos_of_isPosMat hΞ₁ hv₁ i)) _

/-- Strict positivity of `dykstraScaleNextU2` when `b, Ξ₂, v₂ > 0`. -/
theorem isPosVec_dykstraScaleNextU2 [Fintype ρ] [Nonempty ρ] (γ τ₂ : ℝ) {b : κ → ℝ}
    (hb : IsPosVec b) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂) {v₂ : ρ → ℝ} (hv₂ : IsPosVec v₂) :
    IsPosVec (dykstraScaleNextU2 γ τ₂ b Ξ₂ v₂) := isPosVec_dykstraScaleNextU1 γ τ₂ hb hΞ₂ hv₂

section
variable [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] {Ξ₁ : Matrix ι ρ ℝ}
  (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂) {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
  {u₁ : ι → ℝ} (hu₁ : IsPosVec u₁) {u₂ : κ → ℝ} (hu₂ : IsPosVec u₂)
include hΞ₁ hΞ₂ hξ₃ hu₁ hu₂

/-- Strict positivity of `dykstraScaleNextG` when `Ξ₁, Ξ₂, ξ₃, u₁, u₂ > 0`. -/
theorem isPosVec_dykstraScaleNextG : IsPosVec (dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ u₁ u₂) :=
  isPosVec_iff.mpr fun l ↦ Real.rpow_pos_of_pos (mul_pos (mul_pos (isPosVec_iff.mp hξ₃ l)
    (transpose_mulVec_pos_of_isPosMat hΞ₁ hu₁ l)) (transpose_mulVec_pos_of_isPosMat hΞ₂ hu₂ l)) _

/-- Strict positivity of `dykstraScaleNextV1` when `Ξ₁, Ξ₂, ξ₃, u₁, u₂ > 0`. -/
theorem isPosVec_dykstraScaleNextV1 : IsPosVec (dykstraScaleNextV1 Ξ₁ Ξ₂ ξ₃ u₁ u₂) :=
  isPosVec_iff.mpr fun l ↦ div_pos
    (isPosVec_iff.mp (isPosVec_dykstraScaleNextG hΞ₁ hΞ₂ hξ₃ hu₁ hu₂) l)
    (transpose_mulVec_pos_of_isPosMat hΞ₁ hu₁ l)

/-- Strict positivity of `dykstraScaleNextV2` when `Ξ₁, Ξ₂, ξ₃, u₁, u₂ > 0`. -/
theorem isPosVec_dykstraScaleNextV2 : IsPosVec (dykstraScaleNextV2 Ξ₁ Ξ₂ ξ₃ u₁ u₂) :=
  isPosVec_iff.mpr fun l ↦ div_pos
    (isPosVec_iff.mp (isPosVec_dykstraScaleNextG hΞ₁ hΞ₂ hξ₃ hu₁ hu₂) l)
    (transpose_mulVec_pos_of_isPosMat hΞ₂ hu₂ l)
end

/-- Exponential correspondence for `u₁`: `dykstraScaleNextU1` on `exp(γ h₁)`. -/
theorem dykstraScaleNextU1_exp [Fintype ρ] [Nonempty ρ] {γ : ℝ} (hγ : γ ≠ 0) (τ₁ : ℝ)
    {a : ι → ℝ} (ha : IsPosVec a) {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) (h₁ : ρ → ℝ) (i : ι) :
    dykstraScaleNextU1 γ τ₁ a Ξ₁ (fun l ↦ Real.exp (γ * h₁ l)) i =
      Real.exp (γ * dykstraNextF1 γ τ₁ a Ξ₁ h₁ i) := by
  rw [exp_mul_dykstraNextF1 hγ τ₁ ha hΞ₁ h₁ i, dykstraScaleNextU1_apply]; rfl

/-- Exponential correspondence for `u₂`: `dykstraScaleNextU2` on `exp(γ h₂)`. -/
theorem dykstraScaleNextU2_exp [Fintype ρ] [Nonempty ρ] {γ : ℝ} (hγ : γ ≠ 0) (τ₂ : ℝ)
    {b : κ → ℝ} (hb : IsPosVec b) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂) (h₂ : ρ → ℝ) (j : κ) :
    dykstraScaleNextU2 γ τ₂ b Ξ₂ (fun l ↦ Real.exp (γ * h₂ l)) j =
      Real.exp (γ * dykstraNextF2 γ τ₂ b Ξ₂ h₂ j) := by
  rw [exp_mul_dykstraNextF2 hγ τ₂ hb hΞ₂ h₂ j, dykstraScaleNextU2_apply]; rfl

/-- Exponential correspondence for `g`: `dykstraScaleNextG` on `(exp(γ f₁), exp(γ f₂))`. -/
theorem dykstraScaleNextG_exp [Fintype ι] [Fintype κ] (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) (f₁ : ι → ℝ) (f₂ : κ → ℝ) (l : ρ) :
    dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ (fun i ↦ Real.exp (γ * f₁ i)) (fun j ↦ Real.exp (γ * f₂ j)) l =
      dykstraNextG γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l := by
  simp [dykstraScaleNextG_apply, dykstraNextG_apply, Matrix.mulVec, dotProduct]

section
variable [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] {γ : ℝ} (hγ : γ ≠ 0)
  {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
  {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) (f₁ : ι → ℝ) (f₂ : κ → ℝ) (l : ρ)
include hγ hΞ₁ hΞ₂ hξ₃

/-- Exponential correspondence for `v₁`: `dykstraScaleNextV1` on `(exp(γ f₁), exp(γ f₂))`. -/
theorem dykstraScaleNextV1_exp :
    dykstraScaleNextV1 Ξ₁ Ξ₂ ξ₃ (fun i ↦ Real.exp (γ * f₁ i)) (fun j ↦ Real.exp (γ * f₂ j)) l =
      Real.exp (γ * dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l) := by
  rw [exp_mul_dykstraNextH1 hγ hΞ₁ hΞ₂ hξ₃ f₁ f₂ l, dykstraScaleNextV1_apply,
    dykstraScaleNextG_exp]; rfl

/-- Exponential correspondence for `v₂`: `dykstraScaleNextV2` on `(exp(γ f₁), exp(γ f₂))`. -/
theorem dykstraScaleNextV2_exp :
    dykstraScaleNextV2 Ξ₁ Ξ₂ ξ₃ (fun i ↦ Real.exp (γ * f₁ i)) (fun j ↦ Real.exp (γ * f₂ j)) l =
      Real.exp (γ * dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ f₁ f₂ l) := by
  rw [exp_mul_dykstraNextH2 hγ hΞ₁ hΞ₂ hξ₃ f₁ f₂ l, dykstraScaleNextV2_apply,
    dykstraScaleNextG_exp]; rfl
end

section
variable [Fintype ι] [Fintype κ] [Fintype ρ] (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
  (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)

/-- Single scaling-space Dykstra sweep updating `(u₁, u₂)` then `(v₁, v₂)`. -/
def dykstraScalingSweep (v₁ v₂ : ρ → ℝ) : (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) :=
  let u₁' := dykstraScaleNextU1 γ τ₁ a Ξ₁ v₁; let u₂' := dykstraScaleNextU2 γ τ₂ b Ξ₂ v₂
  (u₁', dykstraScaleNextV1 Ξ₁ Ξ₂ ξ₃ u₁' u₂', u₂', dykstraScaleNextV2 Ξ₁ Ξ₂ ξ₃ u₁' u₂')
theorem dykstraScalingSweep_def (v₁ v₂ : ρ → ℝ) :
    dykstraScalingSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ v₁ v₂ =
      (let u₁' := dykstraScaleNextU1 γ τ₁ a Ξ₁ v₁; let u₂' := dykstraScaleNextU2 γ τ₂ b Ξ₂ v₂
       (u₁', dykstraScaleNextV1 Ξ₁ Ξ₂ ξ₃ u₁' u₂', u₂', dykstraScaleNextV2 Ξ₁ Ξ₂ ξ₃ u₁' u₂')) :=
  (rfl)
@[simp, grind =] theorem dykstraScalingSweep_fst (v₁ v₂ : ρ → ℝ) :
    (dykstraScalingSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ v₁ v₂).1 =
      dykstraScaleNextU1 γ τ₁ a Ξ₁ v₁ := (rfl)
@[simp, grind =] theorem dykstraScalingSweep_snd_fst (v₁ v₂ : ρ → ℝ) :
    (dykstraScalingSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ v₁ v₂).2.1 = dykstraScaleNextV1 Ξ₁ Ξ₂ ξ₃
      (dykstraScaleNextU1 γ τ₁ a Ξ₁ v₁) (dykstraScaleNextU2 γ τ₂ b Ξ₂ v₂) := (rfl)
@[simp, grind =] theorem dykstraScalingSweep_snd_snd_fst (v₁ v₂ : ρ → ℝ) :
    (dykstraScalingSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ v₁ v₂).2.2.1 =
      dykstraScaleNextU2 γ τ₂ b Ξ₂ v₂ := (rfl)
@[simp, grind =] theorem dykstraScalingSweep_snd_snd_snd (v₁ v₂ : ρ → ℝ) :
    (dykstraScalingSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ v₁ v₂).2.2.2 = dykstraScaleNextV2 Ξ₁ Ξ₂ ξ₃
      (dykstraScaleNextU1 γ τ₁ a Ξ₁ v₁) (dykstraScaleNextU2 γ τ₂ b Ξ₂ v₂) := (rfl)

/-- Potential-space Dykstra iteration sequence starting from `(0, 0, 0, 0)`. -/
def dykstraPotentialIter : ℕ → (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ)
  | 0 => (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0)
  | k + 1 =>
    let p := dykstraPotentialIter k; dykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.2.1 p.2.2.2
theorem dykstraPotentialIter_zero : dykstraPotentialIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ 0 =
    (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0) := (rfl)
theorem dykstraPotentialIter_succ (k : ℕ) : dykstraPotentialIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ (k + 1) =
    let p := dykstraPotentialIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k
    dykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.2.1 p.2.2.2 := (rfl)

/-- Scaling-space Dykstra iteration sequence initialized at `(1_n, 1_r, 1_m, 1_r)`. -/
def dykstraScalingIter : ℕ → (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ)
  | 0 => (fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1)
  | k + 1 =>
    let p := dykstraScalingIter k; dykstraScalingSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.2.1 p.2.2.2
theorem dykstraScalingIter_zero : dykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ 0 =
    (fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1) := (rfl)
theorem dykstraScalingIter_succ (k : ℕ) : dykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ (k + 1) =
    let p := dykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k
    dykstraScalingSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.2.1 p.2.2.2 := (rfl)
end

section
variable [Fintype ι] [Fintype κ] (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
  (u₁ : ι → ℝ) (u₂ : κ → ℝ) (v₁ v₂ : ρ → ℝ)

/-- Primal factor tuple `(diag(u₁) Ξ₁ diag(v₁), diag(u₂) Ξ₂ diag(v₂), g)`. -/
def dykstraScalingOutput : Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ) :=
  (diagScaleMat u₁ Ξ₁ v₁, diagScaleMat u₂ Ξ₂ v₂, dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ u₁ u₂)
theorem dykstraScalingOutput_def : dykstraScalingOutput Ξ₁ Ξ₂ ξ₃ u₁ u₂ v₁ v₂ =
    (diagScaleMat u₁ Ξ₁ v₁, diagScaleMat u₂ Ξ₂ v₂, dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ u₁ u₂) := (rfl)
@[simp, grind =] theorem dykstraScalingOutput_fst :
    (dykstraScalingOutput Ξ₁ Ξ₂ ξ₃ u₁ u₂ v₁ v₂).1 = diagScaleMat u₁ Ξ₁ v₁ := (rfl)
@[simp, grind =] theorem dykstraScalingOutput_snd_fst :
    (dykstraScalingOutput Ξ₁ Ξ₂ ξ₃ u₁ u₂ v₁ v₂).2.1 = diagScaleMat u₂ Ξ₂ v₂ := (rfl)
@[simp, grind =] theorem dykstraScalingOutput_snd_snd :
    (dykstraScalingOutput Ξ₁ Ξ₂ ξ₃ u₁ u₂ v₁ v₂).2.2 = dykstraScaleNextG Ξ₁ Ξ₂ ξ₃ u₁ u₂ := (rfl)
end

/-- Exponential correspondence for the scaling-space output tuple. -/
theorem dykstraScalingOutput_exp [Fintype ι] [Fintype κ] (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) (f₁ : ι → ℝ) (f₂ : κ → ℝ) (h₁ h₂ : ρ → ℝ) :
    dykstraScalingOutput Ξ₁ Ξ₂ ξ₃ (fun i ↦ Real.exp (γ * f₁ i)) (fun j ↦ Real.exp (γ * f₂ j))
        (fun l ↦ Real.exp (γ * h₁ l)) (fun l ↦ Real.exp (γ * h₂ l)) =
      (dualPrimalQ γ Ξ₁ f₁ h₁, dualPrimalR γ Ξ₂ f₂ h₂, dykstraNextG γ Ξ₁ Ξ₂ ξ₃ f₁ f₂) :=
  Prod.ext (Matrix.ext fun _ _ ↦ by simp) (Prod.ext (Matrix.ext fun _ _ ↦ by simp)
    (funext (dykstraScaleNextG_exp γ Ξ₁ Ξ₂ ξ₃ f₁ f₂)))

/-- `Π_r⁺` feasibility of `dykstraScalingOutput` from positive `(u₁, u₂)` and `(v₁, v₂)`. -/
theorem dykstraScalingOutput_mem_posLowRankFactorSet [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ}
    (hΞ₂ : IsPosMat Ξ₂) {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) {u₁ : ι → ℝ} (hu₁ : IsPosVec u₁)
    {u₂ : κ → ℝ} (hu₂ : IsPosVec u₂) :
    let v₁ := dykstraScaleNextV1 Ξ₁ Ξ₂ ξ₃ u₁ u₂
    let v₂ := dykstraScaleNextV2 Ξ₁ Ξ₂ ξ₃ u₁ u₂
    dykstraScalingOutput Ξ₁ Ξ₂ ξ₃ u₁ u₂ v₁ v₂ ∈ posLowRankFactorSet ι κ ρ := by
  intro v₁ v₂
  have hg := isPosVec_dykstraScaleNextG hΞ₁ hΞ₂ hξ₃ hu₁ hu₂
  have hQ := isPosMat_diagScaleMat hu₁ hΞ₁ (isPosVec_dykstraScaleNextV1 hΞ₁ hΞ₂ hξ₃ hu₁ hu₂)
  have hR := isPosMat_diagScaleMat hu₂ hΞ₂ (isPosVec_dykstraScaleNextV2 hΞ₁ hΞ₂ hξ₃ hu₁ hu₂)
  rw [dykstraScalingOutput_def, mem_posLowRankFactorSet_iff, mem_lowRankFactorSet_iff]
  exact ⟨⟨hQ.isNonnegMat, hR.isNonnegMat, hg.isNonnegVec,
    funext fun l ↦ (colSum_diagScaleMat u₁ Ξ₁ v₁ l).trans
      (mul_div_cancel₀ _ (transpose_mulVec_pos_of_isPosMat hΞ₁ hu₁ l).ne'),
    funext fun l ↦ (colSum_diagScaleMat u₂ Ξ₂ v₂ l).trans
      (mul_div_cancel₀ _ (transpose_mulVec_pos_of_isPosMat hΞ₂ hu₂ l).ne')⟩, hQ, hR, hg⟩

section
variable [Fintype ι] [Fintype κ] [Fintype ρ] [Nonempty ι] [Nonempty κ] [Nonempty ρ]
  (τ₁ τ₂ : ℝ) {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
  {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
  {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
include ha hb hΞ₁ hΞ₂ hξ₃

/-- Exponential correspondence for a full scaling-space Dykstra sweep. -/
theorem dykstraScalingSweep_exp {γ : ℝ} (hγ : γ ≠ 0) (h₁ h₂ : ρ → ℝ) :
    let pot := dykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ h₁ h₂
    dykstraScalingSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (fun l ↦ Real.exp (γ * h₁ l)) (fun l ↦ Real.exp (γ * h₂ l)) =
      (fun i ↦ Real.exp (γ * pot.1 i), fun l ↦ Real.exp (γ * pot.2.1 l),
        fun j ↦ Real.exp (γ * pot.2.2.1 j), fun l ↦ Real.exp (γ * pot.2.2.2 l)) := by
  have hu₁ := funext (dykstraScaleNextU1_exp hγ τ₁ ha hΞ₁ h₁)
  have hu₂ := funext (dykstraScaleNextU2_exp hγ τ₂ hb hΞ₂ h₂)
  refine Prod.ext (by simpa only [dykstraScalingSweep_fst, dykstraPotentialSweep_fst] using hu₁)
    (Prod.ext (funext fun l ↦ ?_) (Prod.ext
      (by simpa only [dykstraScalingSweep_snd_snd_fst, dykstraPotentialSweep_snd_snd_fst] using
        hu₂)
      (funext fun l ↦ ?_)))
  · simp only [dykstraScalingSweep_snd_fst, dykstraPotentialSweep_snd_fst, hu₁, hu₂,
      dykstraScaleNextV1_exp hγ hΞ₁ hΞ₂ hξ₃]
  · simp only [dykstraScalingSweep_snd_snd_snd, dykstraPotentialSweep_snd_snd_snd, hu₁, hu₂,
      dykstraScaleNextV2_exp hγ hΞ₁ hΞ₂ hξ₃]

/-- Exponential correspondence between `dykstraScalingIter` and `dykstraPotentialIter`. -/
theorem dykstraScalingIter_exp {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) :
    let pot := dykstraPotentialIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k
    dykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k =
      (fun i ↦ Real.exp (γ * pot.1 i), fun l ↦ Real.exp (γ * pot.2.1 l),
        fun j ↦ Real.exp (γ * pot.2.2.1 j), fun l ↦ Real.exp (γ * pot.2.2.2 l)) := by
  induction k with
  | zero => simp [dykstraScalingIter_zero, dykstraPotentialIter_zero]
  | succ k ih =>
    rw [dykstraScalingIter_succ, dykstraPotentialIter_succ, ih]
    exact dykstraScalingSweep_exp τ₁ τ₂ ha hb hΞ₁ hΞ₂ hξ₃ hγ _ _

/-- Every iterate produced by `dykstraScalingIter` has strictly positive scaling vectors. -/
theorem isPosVec_dykstraScalingIter (γ : ℝ) (k : ℕ) :
    let s := dykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k
    IsPosVec s.1 ∧ IsPosVec s.2.1 ∧ IsPosVec s.2.2.1 ∧ IsPosVec s.2.2.2 := by
  induction k with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> exact isPosVec_iff.mpr fun _ ↦ zero_lt_one
  | succ k ih =>
    rcases ih with ⟨_, hv₁, _, hv₂⟩
    have hu₁ := isPosVec_dykstraScaleNextU1 γ τ₁ ha hΞ₁ hv₁
    have hu₂ := isPosVec_dykstraScaleNextU2 γ τ₂ hb hΞ₂ hv₂
    exact ⟨hu₁, isPosVec_dykstraScaleNextV1 hΞ₁ hΞ₂ hξ₃ hu₁ hu₂, hu₂,
      isPosVec_dykstraScaleNextV2 hΞ₁ hΞ₂ hξ₃ hu₁ hu₂⟩

/-- Every positive-step iterate `k + 1` of `dykstraScalingIter` produces an output in `Π_r⁺`. -/
theorem dykstraScalingOutput_iter_succ_mem_posLowRankFactorSet (γ : ℝ) (k : ℕ) :
    let s := dykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ (k + 1)
    dykstraScalingOutput Ξ₁ Ξ₂ ξ₃ s.1 s.2.2.1 s.2.1 s.2.2.2 ∈ posLowRankFactorSet ι κ ρ :=
  have ⟨hu₁, _, hu₂, _⟩ := isPosVec_dykstraScalingIter τ₁ τ₂ ha hb hΞ₁ hΞ₂ hξ₃ γ (k + 1)
  dykstraScalingOutput_mem_posLowRankFactorSet hΞ₁ hΞ₂ hξ₃ hu₁ hu₂
end

/-- Scaling-space Dykstra stopping criterion `(1 / γ) * max ‖log(· / ·Prev)‖_∞`. -/
def dykstraScaleStopCriterion [Fintype ι] [Fintype κ] [Fintype ρ] (γ : ℝ)
    (u₁ u₁Prev : ι → ℝ) (u₂ u₂Prev : κ → ℝ) (v₁ v₁Prev v₂ v₂Prev : ρ → ℝ) : ℝ :=
  (1 / γ) * max (max (vecInfNorm fun i ↦ Real.log (u₁ i / u₁Prev i))
      (vecInfNorm fun j ↦ Real.log (u₂ j / u₂Prev j)))
    (max (vecInfNorm fun l ↦ Real.log (v₁ l / v₁Prev l))
      (vecInfNorm fun l ↦ Real.log (v₂ l / v₂Prev l)))
theorem dykstraScaleStopCriterion_def [Fintype ι] [Fintype κ] [Fintype ρ] (γ : ℝ)
    (u₁ u₁Prev : ι → ℝ) (u₂ u₂Prev : κ → ℝ) (v₁ v₁Prev v₂ v₂Prev : ρ → ℝ) :
    dykstraScaleStopCriterion γ u₁ u₁Prev u₂ u₂Prev v₁ v₁Prev v₂ v₂Prev =
      (1 / γ) * max (max (vecInfNorm fun i ↦ Real.log (u₁ i / u₁Prev i))
          (vecInfNorm fun j ↦ Real.log (u₂ j / u₂Prev j)))
        (max (vecInfNorm fun l ↦ Real.log (v₁ l / v₁Prev l))
          (vecInfNorm fun l ↦ Real.log (v₂ l / v₂Prev l))) := (rfl)

private lemma vecInfNorm_log_exp_div {α : Type*} [Fintype α] {γ : ℝ} (hγ : 0 < γ) (x y : α → ℝ) :
    vecInfNorm (fun i ↦ Real.log (Real.exp (γ * x i) / Real.exp (γ * y i))) =
      γ * vecInfNorm (x - y) := by
  simp_rw [← Real.exp_sub, Real.log_exp, ← mul_sub, vecInfNorm_def, abs_mul, abs_of_pos hγ,
    Real.toNNReal_mul hγ.le]
  have hsup := Finset.apply_sup_eq_sup_comp (s := Finset.univ) (f := fun l ↦ |(x - y) l|.toNNReal)
    (γ.toNNReal * ·) (fun a b ↦ mul_max_of_nonneg a b zero_le) (mul_zero _)
  rw [← Real.coe_toNNReal γ hγ.le, ← NNReal.coe_mul, hsup, Real.toNNReal_coe]; rfl

/-- Equivalence of `dykstraScaleStopCriterion` on `exp(γ ·)` and potential `ℓ_∞` step norm. -/
theorem dykstraScaleStopCriterion_exp [Fintype ι] [Fintype κ] [Fintype ρ] {γ : ℝ} (hγ : 0 < γ)
    (f₁ f₁Prev : ι → ℝ) (f₂ f₂Prev : κ → ℝ) (h₁ h₁Prev h₂ h₂Prev : ρ → ℝ) :
    dykstraScaleStopCriterion γ
        (fun i ↦ Real.exp (γ * f₁ i)) (fun i ↦ Real.exp (γ * f₁Prev i))
        (fun j ↦ Real.exp (γ * f₂ j)) (fun j ↦ Real.exp (γ * f₂Prev j))
        (fun l ↦ Real.exp (γ * h₁ l)) (fun l ↦ Real.exp (γ * h₁Prev l))
        (fun l ↦ Real.exp (γ * h₂ l)) (fun l ↦ Real.exp (γ * h₂Prev l)) =
      max (max (vecInfNorm (f₁ - f₁Prev)) (vecInfNorm (f₂ - f₂Prev)))
        (max (vecInfNorm (h₁ - h₁Prev)) (vecInfNorm (h₂ - h₂Prev))) := by
  rw [dykstraScaleStopCriterion_def]
  simp_rw [vecInfNorm_log_exp_div hγ, ← mul_max_of_nonneg _ _ hγ.le]
  rw [← mul_assoc, one_div_mul_cancel hγ.ne', one_mul]

end ScalingDykstra

end Papers.arxiv_2305_19727
