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

public import Papers.arxiv_2305_19727.TIScalingUpdates

/-!
# Translation-Invariant Dykstra Sweeps, Monotonicity, and KKT Optimality

This module formalizes the full potential-space and scaling-space sweeps of Algorithm 3 from
Section 3.2 of *Unbalanced Low-rank Optimal Transport Solvers* (`arXiv:2305.19727v1`): sweep and
iterate definitions, exponential correspondence, `Π_r⁺` feasibility along iterates, monotone ascent
of `tiBarycenterDualObj` (strict off fixed points), and fixed-point KKT strong duality and
uniqueness.

## Source correspondence

- `sections/contrib.tex`:
  - Algorithm 3 `\label{alg-dykstra-ti-ulot}` (lines 159–173): `tiDykstraNextF1`,
    `tiDykstraNextF2`, `tiDykstraNextH1`, `tiDykstraNextH2`, `tiDykstraPotentialSweep`,
    `tiDykstraScalingSweep`, `tiDykstraPotentialIter`, `tiDykstraScalingIter`,
    `tiDykstraScalingSweep_exp`, `tiDykstraScalingIter_exp`, `isPosVec_tiDykstraScalingIter`,
    `tiDykstraScalingIter_output_mem_posLowRankFactorSet`,
    `tiBarycenterDualObj_le_tiDykstraPotentialSweep`, `tiDykstraStep_fixedPoint_kkt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Real
open scoped BigOperators Matrix

namespace Papers.arxiv_2305_19727

/-! ### Full TI-Dykstra Sweeps, Exponential Correspondence, Monotonicity, and KKT -/

section SweepsAndAscent

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- Translation-invariant potential-space `f₁`-update: shift `h₁` by `-λ₁⋆`, apply
`dykstraNextF1`, and shift back by `-λ₁⋆`. -/
def tiDykstraNextF1 (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (Ξ₁ : Matrix ι ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) : ι → ℝ :=
  let s₁ := tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
  shiftVec (dykstraNextF1 γ τ₁ a Ξ₁ (shiftVec h₁ (-s₁))) (-s₁)

/-- Translation-invariant potential-space `f₂`-update: shift `h₂` by `-λ₂⋆`, apply
`dykstraNextF2`, and shift back by `-λ₂⋆`. -/
def tiDykstraNextF2 (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) : κ → ℝ :=
  let s₂ := tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
  shiftVec (dykstraNextF2 γ τ₂ b Ξ₂ (shiftVec h₂ (-s₂))) (-s₂)

/-- Translation-invariant potential-space `h₁`-update given `(f₁', f₂')`: shift `(f₁', f₂')` by
the recomputed `(λ₁⋆', λ₂⋆')`, apply `dykstraNextH1`, and shift back by `+λ₁⋆'`. -/
def tiDykstraNextH1 (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁' : ι → ℝ) (h₁ : ρ → ℝ) (f₂' : κ → ℝ) (h₂ : ρ → ℝ) : ρ → ℝ :=
  let s₁' := tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁' h₁ f₂' h₂
  let s₂' := tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁' h₁ f₂' h₂
  shiftVec (dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ (shiftVec f₁' s₁') (shiftVec f₂' s₂')) s₁'

/-- Translation-invariant potential-space `h₂`-update given `(f₁', f₂')`: shift `(f₁', f₂')` by
the recomputed `(λ₁⋆', λ₂⋆')`, apply `dykstraNextH2`, and shift back by `+λ₂⋆'`. -/
def tiDykstraNextH2 (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁' : ι → ℝ) (h₁ : ρ → ℝ) (f₂' : κ → ℝ) (h₂ : ρ → ℝ) : ρ → ℝ :=
  let s₁' := tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁' h₁ f₂' h₂
  let s₂' := tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁' h₁ f₂' h₂
  shiftVec (dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ (shiftVec f₁' s₁') (shiftVec f₂' s₂')) s₂'

/-- Full potential-space TI-Dykstra sweep updating `(f₁, h₁, f₂, h₂) ↦ (f₁', h₁', f₂', h₂')`. -/
def tiDykstraPotentialSweep (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) :=
  let f₁' := tiDykstraNextF1 γ τ₁ τ₂ a b Ξ₁ ξ₃ f₁ h₁ f₂ h₂
  let f₂' := tiDykstraNextF2 γ τ₁ τ₂ a b Ξ₂ ξ₃ f₁ h₁ f₂ h₂
  (f₁', tiDykstraNextH1 γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁ f₂' h₂,
    f₂', tiDykstraNextH2 γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁ f₂' h₂)

/-- Full scaling-space translation-invariant Dykstra sweep updating `(u₁, v₁, u₂, v₂)`. -/
def tiDykstraScalingSweep (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (u₁ : ι → ℝ) (v₁ : ρ → ℝ) (u₂ : κ → ℝ) (v₂ : ρ → ℝ) :
    (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) :=
  let s₁ := computeLambda1 γ τ₁ τ₂ a b ξ₃ u₁ v₁ u₂ v₂
  let s₂ := computeLambda2 γ τ₁ τ₂ a b ξ₃ u₁ v₁ u₂ v₂
  let u₁' := tiDykstraUpdateU1 γ τ₁ a Ξ₁ v₁ s₁
  let u₂' := tiDykstraUpdateU2 γ τ₂ b Ξ₂ v₂ s₂
  let s₁' := computeLambda1 γ τ₁ τ₂ a b ξ₃ u₁' v₁ u₂' v₂
  let s₂' := computeLambda2 γ τ₁ τ₂ a b ξ₃ u₁' v₁ u₂' v₂
  (u₁', tiDykstraUpdateV1 γ Ξ₁ Ξ₂ ξ₃ u₁' u₂' s₁' s₂',
    u₂', tiDykstraUpdateV2 γ Ξ₁ Ξ₂ ξ₃ u₁' u₂' s₁' s₂')

/-- Potential-space TI-Dykstra iteration starting at `(0, 0, 0, 0)`. -/
def tiDykstraPotentialIter (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) :
    ℕ → (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ)
  | 0 => (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0)
  | k + 1 =>
    let p := tiDykstraPotentialIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k
    tiDykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Scaling-space TI-Dykstra iteration initialized at `(1_n, 1_r, 1_m, 1_r)`. -/
def tiDykstraScalingIter (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) :
    ℕ → (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ)
  | 0 => (fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1)
  | k + 1 =>
    let p := tiDykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k
    tiDykstraScalingSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2

theorem tiDykstraPotentialSweep_def (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    tiDykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ =
      (let f₁' := tiDykstraNextF1 γ τ₁ τ₂ a b Ξ₁ ξ₃ f₁ h₁ f₂ h₂
       let f₂' := tiDykstraNextF2 γ τ₁ τ₂ a b Ξ₂ ξ₃ f₁ h₁ f₂ h₂
       (f₁', tiDykstraNextH1 γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁ f₂' h₂,
         f₂', tiDykstraNextH2 γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁ f₂' h₂)) := (rfl)

theorem tiDykstraScalingSweep_def (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (u₁ : ι → ℝ) (v₁ : ρ → ℝ) (u₂ : κ → ℝ) (v₂ : ρ → ℝ) :
    tiDykstraScalingSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ u₁ v₁ u₂ v₂ =
      (let s₁ := computeLambda1 γ τ₁ τ₂ a b ξ₃ u₁ v₁ u₂ v₂
       let s₂ := computeLambda2 γ τ₁ τ₂ a b ξ₃ u₁ v₁ u₂ v₂
       let u₁' := tiDykstraUpdateU1 γ τ₁ a Ξ₁ v₁ s₁
       let u₂' := tiDykstraUpdateU2 γ τ₂ b Ξ₂ v₂ s₂
       let s₁' := computeLambda1 γ τ₁ τ₂ a b ξ₃ u₁' v₁ u₂' v₂
       let s₂' := computeLambda2 γ τ₁ τ₂ a b ξ₃ u₁' v₁ u₂' v₂
       (u₁', tiDykstraUpdateV1 γ Ξ₁ Ξ₂ ξ₃ u₁' u₂' s₁' s₂',
         u₂', tiDykstraUpdateV2 γ Ξ₁ Ξ₂ ξ₃ u₁' u₂' s₁' s₂')) := (rfl)

theorem tiDykstraPotentialIter_zero (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) :
    tiDykstraPotentialIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ 0 =
      (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0) := (rfl)

theorem tiDykstraPotentialIter_succ (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) (k : ℕ) :
    tiDykstraPotentialIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ (k + 1) =
      let p := tiDykstraPotentialIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k
      tiDykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2 := (rfl)

theorem tiDykstraScalingIter_zero (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) :
    tiDykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ 0 =
      (fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1) := (rfl)

theorem tiDykstraScalingIter_succ (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ) (k : ℕ) :
    tiDykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ (k + 1) =
      let p := tiDykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k
      tiDykstraScalingSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2 := (rfl)

section SweepCorrespondence

variable [Nonempty ι] [Nonempty κ] [Nonempty ρ]
  {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
  {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
  {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
  {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
include hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃

/-- Exponential correspondence for the full TI-Dykstra sweep. -/
theorem tiDykstraScalingSweep_exp (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    let pot := tiDykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂
    tiDykstraScalingSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (fun i ↦ Real.exp (γ * f₁ i)) (fun l ↦ Real.exp (γ * h₁ l))
        (fun j ↦ Real.exp (γ * f₂ j)) (fun l ↦ Real.exp (γ * h₂ l)) =
      (fun i ↦ Real.exp (γ * pot.1 i), fun l ↦ Real.exp (γ * pot.2.1 l),
        fun j ↦ Real.exp (γ * pot.2.2.1 j), fun l ↦ Real.exp (γ * pot.2.2.2 l)) := by
  dsimp only [tiDykstraScalingSweep, tiDykstraPotentialSweep]
  have hs₁ : computeLambda1 γ τ₁ τ₂ a b ξ₃ (fun i ↦ Real.exp (γ * f₁ i))
      (fun l ↦ Real.exp (γ * h₁ l)) (fun j ↦ Real.exp (γ * f₂ j))
      (fun l ↦ Real.exp (γ * h₂ l)) = tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ :=
    computeLambda1_exp hγ.ne' τ₁ τ₂ ha hb hξ₃ f₁ h₁ f₂ h₂
  have hs₂ : computeLambda2 γ τ₁ τ₂ a b ξ₃ (fun i ↦ Real.exp (γ * f₁ i))
      (fun l ↦ Real.exp (γ * h₁ l)) (fun j ↦ Real.exp (γ * f₂ j))
      (fun l ↦ Real.exp (γ * h₂ l)) = tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂ :=
    computeLambda2_exp hγ.ne' τ₁ τ₂ ha hb hξ₃ f₁ h₁ f₂ h₂
  set s₁ := tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
  set s₂ := tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
  set f₁' := tiDykstraNextF1 γ τ₁ τ₂ a b Ξ₁ ξ₃ f₁ h₁ f₂ h₂
  set f₂' := tiDykstraNextF2 γ τ₁ τ₂ a b Ξ₂ ξ₃ f₁ h₁ f₂ h₂
  have hu₁ : tiDykstraUpdateU1 γ τ₁ a Ξ₁ (fun l ↦ Real.exp (γ * h₁ l)) s₁ =
      fun i ↦ Real.exp (γ * f₁' i) := funext fun i ↦ by
    rw [tiDykstraUpdateU1_eq_translate_dykstra hγ hτ₁ ha hΞ₁
      (isPosVec_iff.mpr fun _ ↦ Real.exp_pos _) s₁ i]
    have hsh : (fun l ↦ Real.exp (-γ * s₁) * Real.exp (γ * h₁ l)) =
        fun l ↦ Real.exp (γ * shiftVec h₁ (-s₁) l) := by
      funext l; rw [← Real.exp_add, shiftVec_apply]; congr 1; ring
    rw [hsh, dykstraScaleNextU1_exp hγ.ne' τ₁ ha hΞ₁ _ i, ← Real.exp_add]
    congr 1; simp only [f₁', tiDykstraNextF1, s₁, shiftVec_apply]; ring
  have hu₂ : tiDykstraUpdateU2 γ τ₂ b Ξ₂ (fun l ↦ Real.exp (γ * h₂ l)) s₂ =
      fun j ↦ Real.exp (γ * f₂' j) := funext fun j ↦ by
    rw [tiDykstraUpdateU2_eq_translate_dykstra hγ hτ₂ hb hΞ₂
      (isPosVec_iff.mpr fun _ ↦ Real.exp_pos _) s₂ j]
    have hsh : (fun l ↦ Real.exp (-γ * s₂) * Real.exp (γ * h₂ l)) =
        fun l ↦ Real.exp (γ * shiftVec h₂ (-s₂) l) := by
      funext l; rw [← Real.exp_add, shiftVec_apply]; congr 1; ring
    rw [hsh, dykstraScaleNextU2_exp hγ.ne' τ₂ hb hΞ₂ _ j, ← Real.exp_add]
    congr 1; simp only [f₂', tiDykstraNextF2, s₂, shiftVec_apply]; ring
  rw [hs₁, hs₂, hu₁, hu₂]
  have hs₁' := computeLambda1_exp hγ.ne' τ₁ τ₂ ha hb hξ₃ f₁' h₁ f₂' h₂
  have hs₂' := computeLambda2_exp hγ.ne' τ₁ τ₂ ha hb hξ₃ f₁' h₁ f₂' h₂
  rw [hs₁', hs₂']
  set s₁' := tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁' h₁ f₂' h₂
  set s₂' := tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁' h₁ f₂' h₂
  have hv₁ : tiDykstraUpdateV1 γ Ξ₁ Ξ₂ ξ₃ (fun i ↦ Real.exp (γ * f₁' i))
        (fun j ↦ Real.exp (γ * f₂' j)) s₁' s₂' =
      fun l ↦ Real.exp (γ * tiDykstraNextH1 γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁ f₂' h₂ l) := by
    funext l
    rw [tiDykstraUpdateV1_eq_translate_dykstra γ hΞ₁ hΞ₂ hξ₃
      (isPosVec_iff.mpr fun _ ↦ Real.exp_pos _) (isPosVec_iff.mpr fun _ ↦ Real.exp_pos _)
      s₁' s₂' l]
    have hsh1 : (fun i ↦ Real.exp (γ * s₁') * Real.exp (γ * f₁' i)) =
        fun i ↦ Real.exp (γ * shiftVec f₁' s₁' i) := by
      funext i; rw [← Real.exp_add, shiftVec_apply]; congr 1; ring
    have hsh2 : (fun j ↦ Real.exp (γ * s₂') * Real.exp (γ * f₂' j)) =
        fun j ↦ Real.exp (γ * shiftVec f₂' s₂' j) := by
      funext j; rw [← Real.exp_add, shiftVec_apply]; congr 1; ring
    rw [hsh1, hsh2, dykstraScaleNextV1_exp hγ.ne' hΞ₁ hΞ₂ hξ₃ _ _ l, ← Real.exp_add]
    congr 1; simp only [tiDykstraNextH1, s₁', s₂', shiftVec_apply]; ring
  have hv₂ : tiDykstraUpdateV2 γ Ξ₁ Ξ₂ ξ₃ (fun i ↦ Real.exp (γ * f₁' i))
        (fun j ↦ Real.exp (γ * f₂' j)) s₁' s₂' =
      fun l ↦ Real.exp (γ * tiDykstraNextH2 γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁ f₂' h₂ l) := by
    funext l
    rw [tiDykstraUpdateV2_eq_translate_dykstra γ hΞ₁ hΞ₂ hξ₃
      (isPosVec_iff.mpr fun _ ↦ Real.exp_pos _) (isPosVec_iff.mpr fun _ ↦ Real.exp_pos _)
      s₁' s₂' l]
    have hsh1 : (fun i ↦ Real.exp (γ * s₁') * Real.exp (γ * f₁' i)) =
        fun i ↦ Real.exp (γ * shiftVec f₁' s₁' i) := by
      funext i; rw [← Real.exp_add, shiftVec_apply]; congr 1; ring
    have hsh2 : (fun j ↦ Real.exp (γ * s₂') * Real.exp (γ * f₂' j)) =
        fun j ↦ Real.exp (γ * shiftVec f₂' s₂' j) := by
      funext j; rw [← Real.exp_add, shiftVec_apply]; congr 1; ring
    rw [hsh1, hsh2, dykstraScaleNextV2_exp hγ.ne' hΞ₁ hΞ₂ hξ₃ _ _ l, ← Real.exp_add]
    congr 1; simp only [tiDykstraNextH2, s₁', s₂', shiftVec_apply]; ring
  exact Prod.ext rfl (Prod.ext hv₁ (Prod.ext rfl hv₂))

/-- Exponential correspondence between `tiDykstraScalingIter` and `tiDykstraPotentialIter`. -/
theorem tiDykstraScalingIter_exp (k : ℕ) :
    let pot := tiDykstraPotentialIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k
    tiDykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k =
      (fun i ↦ Real.exp (γ * pot.1 i), fun l ↦ Real.exp (γ * pot.2.1 l),
        fun j ↦ Real.exp (γ * pot.2.2.1 j), fun l ↦ Real.exp (γ * pot.2.2.2 l)) := by
  induction k with
  | zero => simp [tiDykstraScalingIter_zero, tiDykstraPotentialIter_zero]
  | succ k ih =>
    rw [tiDykstraScalingIter_succ, tiDykstraPotentialIter_succ, ih]
    exact tiDykstraScalingSweep_exp hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃ _ _ _ _

omit hγ hτ₁ hτ₂ in
/-- Every iterate produced by `tiDykstraScalingIter` has strictly positive scaling vectors. -/
theorem isPosVec_tiDykstraScalingIter (k : ℕ) :
    let s := tiDykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k
    IsPosVec s.1 ∧ IsPosVec s.2.1 ∧ IsPosVec s.2.2.1 ∧ IsPosVec s.2.2.2 := by
  induction k with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> exact isPosVec_iff.mpr fun _ ↦ zero_lt_one
  | succ k ih =>
    rcases ih with ⟨hu₁, hv₁, hu₂, hv₂⟩
    rw [tiDykstraScalingIter_succ, tiDykstraScalingSweep_def]
    dsimp only
    set p := tiDykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k
    set s₁ := computeLambda1 γ τ₁ τ₂ a b ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2
    set s₂ := computeLambda2 γ τ₁ τ₂ a b ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2
    set u₁' := tiDykstraUpdateU1 γ τ₁ a Ξ₁ p.2.1 s₁
    set u₂' := tiDykstraUpdateU2 γ τ₂ b Ξ₂ p.2.2.2 s₂
    set s₁' := computeLambda1 γ τ₁ τ₂ a b ξ₃ u₁' p.2.1 u₂' p.2.2.2
    set s₂' := computeLambda2 γ τ₁ τ₂ a b ξ₃ u₁' p.2.1 u₂' p.2.2.2
    have hu₁' : IsPosVec u₁' := isPosVec_tiDykstraUpdateU1 γ τ₁ ha hΞ₁ hv₁ s₁
    have hu₂' : IsPosVec u₂' := isPosVec_tiDykstraUpdateU2 γ τ₂ hb hΞ₂ hv₂ s₂
    exact ⟨hu₁', isPosVec_tiDykstraUpdateV1 γ hΞ₁ hΞ₂ hξ₃ hu₁' hu₂' s₁' s₂',
      hu₂', isPosVec_tiDykstraUpdateV2 γ hΞ₁ hΞ₂ hξ₃ hu₁' hu₂' s₁' s₂'⟩

omit hγ hτ₁ hτ₂ in
/-- Every positive-step iterate `k + 1` of `tiDykstraScalingIter` yields an output in `Π_r⁺`. -/
theorem tiDykstraScalingIter_output_mem_posLowRankFactorSet (k : ℕ) :
    let p := tiDykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k
    let s₁ := computeLambda1 γ τ₁ τ₂ a b ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2
    let s₂ := computeLambda2 γ τ₁ τ₂ a b ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2
    let u₁' := tiDykstraUpdateU1 γ τ₁ a Ξ₁ p.2.1 s₁
    let u₂' := tiDykstraUpdateU2 γ τ₂ b Ξ₂ p.2.2.2 s₂
    let s₁' := computeLambda1 γ τ₁ τ₂ a b ξ₃ u₁' p.2.1 u₂' p.2.2.2
    let s₂' := computeLambda2 γ τ₁ τ₂ a b ξ₃ u₁' p.2.1 u₂' p.2.2.2
    tiDykstraOutput γ Ξ₁ Ξ₂ ξ₃ u₁' u₂' s₁' s₂' ∈ posLowRankFactorSet ι κ ρ := by
  dsimp only
  set p := tiDykstraScalingIter γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ k
  obtain ⟨_, hv₁, _, hv₂⟩ := isPosVec_tiDykstraScalingIter ha hb hΞ₁ hΞ₂ hξ₃ k (γ := γ) (τ₁ := τ₁)
    (τ₂ := τ₂)
  have hu₁' := isPosVec_tiDykstraUpdateU1 γ τ₁ ha hΞ₁ hv₁
    (computeLambda1 γ τ₁ τ₂ a b ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hu₂' := isPosVec_tiDykstraUpdateU2 γ τ₂ hb hΞ₂ hv₂
    (computeLambda2 γ τ₁ τ₂ a b ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2)
  exact tiDykstraOutput_mem_posLowRankFactorSet γ hΞ₁ hΞ₂ hξ₃ hu₁' hu₂' _ _

/-- **Monotone Ascent of `tiBarycenterDualObj`**:
every TI-Dykstra sweep nonstrictly increases `tiBarycenterDualObj`, and increases it strictly if
and only if `(f₁, h₁, f₂, h₂)` is not a fixed point. -/
theorem tiBarycenterDualObj_le_tiDykstraPotentialSweep
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    let p := tiDykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂
    tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ≤
        tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      (tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ <
          tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2 ↔
        p ≠ (f₁, h₁, f₂, h₂)) := by
  intro p
  set s₁ := tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
  set s₂ := tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
  set f₁' := tiDykstraNextF1 γ τ₁ τ₂ a b Ξ₁ ξ₃ f₁ h₁ f₂ h₂
  set f₂' := tiDykstraNextF2 γ τ₁ τ₂ a b Ξ₂ ξ₃ f₁ h₁ f₂ h₂
  set s₁' := tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁' h₁ f₂' h₂
  set s₂' := tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁' h₁ f₂' h₂
  set h₁' := tiDykstraNextH1 γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁ f₂' h₂
  set h₂' := tiDykstraNextH2 γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁ f₂' h₂
  have hf₁'_shift : shiftVec f₁' s₁ = dykstraNextF1 γ τ₁ a Ξ₁ (shiftVec h₁ (-s₁)) := by
    simp only [f₁', tiDykstraNextF1, s₁, shiftVec_shiftVec, neg_add_cancel, shiftVec_zero]
  have hf₂'_shift : shiftVec f₂' s₂ = dykstraNextF2 γ τ₂ b Ξ₂ (shiftVec h₂ (-s₂)) := by
    simp only [f₂', tiDykstraNextF2, s₂, shiftVec_shiftVec, neg_add_cancel, shiftVec_zero]
  have hh₁'_shift : shiftVec h₁' (-s₁') =
      dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ (shiftVec f₁' s₁') (shiftVec f₂' s₂') := by
    simp [h₁', tiDykstraNextH1, s₁', s₂']
  have hh₂'_shift : shiftVec h₂' (-s₂') =
      dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ (shiftVec f₁' s₁') (shiftVec f₂' s₂') := by
    simp [h₂', tiDykstraNextH2, s₁', s₂']
  have h1 : tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ =
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁ s₁) (shiftVec h₁ (-s₁)) (shiftVec f₂ s₂) (shiftVec h₂ (-s₂)) :=
    tiBarycenterDualObj_eq_barycenterDualObj_shiftVec_tiLambdaOpt
      hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂
  have h2 : barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁ s₁) (shiftVec h₁ (-s₁)) (shiftVec f₂ s₂) (shiftVec h₂ (-s₂)) ≤
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁' s₁) (shiftVec h₁ (-s₁)) (shiftVec f₂ s₂) (shiftVec h₂ (-s₂)) := by
    rw [hf₁'_shift]
    exact barycenterDualObj_le_dykstraNextF1 (τ₂ := τ₂) hγ hτ₁ ha b hΞ₁ Ξ₂ ξ₃ _ _ _ _
  have h3 : barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁' s₁) (shiftVec h₁ (-s₁)) (shiftVec f₂ s₂) (shiftVec h₂ (-s₂)) ≤
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁' s₁) (shiftVec h₁ (-s₁)) (shiftVec f₂' s₂) (shiftVec h₂ (-s₂)) := by
    rw [hf₂'_shift]
    exact barycenterDualObj_le_dykstraNextF2 (τ₁ := τ₁) hγ hτ₂ a hb Ξ₁ hΞ₂ ξ₃ _ _ _ _
  have h4 : barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁' s₁) (shiftVec h₁ (-s₁)) (shiftVec f₂' s₂) (shiftVec h₂ (-s₂)) ≤
      tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁ f₂' h₂ := by
    rw [tiBarycenterDualObj_eq_translatedDualObj_tiLambdaOpt
      hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁' h₁ f₂' h₂, ← translatedDualObj_def]
    exact translatedDualObj_le_tiLambdaOpt hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁' h₁ f₂' h₂ s₁ s₂
  have h5 : tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁ f₂' h₂ =
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁' s₁') (shiftVec h₁ (-s₁')) (shiftVec f₂' s₂') (shiftVec h₂ (-s₂')) :=
    tiBarycenterDualObj_eq_barycenterDualObj_shiftVec_tiLambdaOpt
      hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁' h₁ f₂' h₂
  have h6 : barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁' s₁') (shiftVec h₁ (-s₁')) (shiftVec f₂' s₂') (shiftVec h₂ (-s₂')) ≤
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁' s₁') (shiftVec h₁' (-s₁')) (shiftVec f₂' s₂') (shiftVec h₂' (-s₂')) := by
    rw [hh₁'_shift, hh₂'_shift]
    exact barycenterDualObj_le_dykstraNextH (τ₁ := τ₁) (τ₂ := τ₂) hγ a b hΞ₁ hΞ₂ hξ₃ _ _ _ _
  have h7 : barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁' s₁') (shiftVec h₁' (-s₁')) (shiftVec f₂' s₂') (shiftVec h₂' (-s₂')) ≤
      tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁' f₂' h₂' := by
    rw [tiBarycenterDualObj_eq_translatedDualObj_tiLambdaOpt
      hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁' h₁' f₂' h₂', ← translatedDualObj_def]
    exact translatedDualObj_le_tiLambdaOpt hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁' h₁' f₂' h₂' s₁' s₂'
  have hle : tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ≤
      tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    change _ ≤ tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁' f₂' h₂'
    linarith
  refine ⟨hle, ?_⟩
  rw [lt_iff_le_and_ne, and_iff_right hle, not_iff_not]
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  change tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ =
    tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁' f₂' h₂' at heq
  have h2eq : barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁ s₁) (shiftVec h₁ (-s₁)) (shiftVec f₂ s₂) (shiftVec h₂ (-s₂)) =
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (dykstraNextF1 γ τ₁ a Ξ₁ (shiftVec h₁ (-s₁))) (shiftVec h₁ (-s₁))
        (shiftVec f₂ s₂) (shiftVec h₂ (-s₂)) := by
    rw [← hf₁'_shift]; linarith
  have hf₁_sh : shiftVec f₁ s₁ = dykstraNextF1 γ τ₁ a Ξ₁ (shiftVec h₁ (-s₁)) :=
    (barycenterDualObj_eq_dykstraNextF1_iff (τ₂ := τ₂) hγ hτ₁ ha b hΞ₁ Ξ₂ ξ₃ _ _ _ _).mp h2eq
  have hf₁_eq : f₁' = f₁ := by
    rw [← shiftVec_neg_cancel f₁' s₁, hf₁'_shift, ← hf₁_sh, shiftVec_neg_cancel]
  have h3eq : barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁' s₁) (shiftVec h₁ (-s₁)) (shiftVec f₂ s₂) (shiftVec h₂ (-s₂)) =
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁' s₁) (shiftVec h₁ (-s₁))
        (dykstraNextF2 γ τ₂ b Ξ₂ (shiftVec h₂ (-s₂))) (shiftVec h₂ (-s₂)) := by
    rw [← hf₂'_shift]; linarith
  have hf₂_sh : shiftVec f₂ s₂ = dykstraNextF2 γ τ₂ b Ξ₂ (shiftVec h₂ (-s₂)) :=
    (barycenterDualObj_eq_dykstraNextF2_iff (τ₁ := τ₁) hγ hτ₂ a hb Ξ₁ hΞ₂ ξ₃ _ _ _ _).mp h3eq
  have hf₂_eq : f₂' = f₂ := by
    rw [← shiftVec_neg_cancel f₂' s₂, hf₂'_shift, ← hf₂_sh, shiftVec_neg_cancel]
  have hs₁_eq : s₁' = s₁ := by simp only [s₁', s₁, hf₁_eq, hf₂_eq]
  have hs₂_eq : s₂' = s₂ := by simp only [s₂', s₂, hf₁_eq, hf₂_eq]
  have h6eq : barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁' s₁') (shiftVec h₁ (-s₁')) (shiftVec f₂' s₂') (shiftVec h₂ (-s₂')) =
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (shiftVec f₁' s₁') (dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ (shiftVec f₁' s₁') (shiftVec f₂' s₂'))
        (shiftVec f₂' s₂') (dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ (shiftVec f₁' s₁') (shiftVec f₂' s₂')) := by
    rw [← hh₁'_shift, ← hh₂'_shift]; linarith
  obtain ⟨hh₁_sh, hh₂_sh⟩ :=
    (barycenterDualObj_eq_dykstraNextH_iff (τ₁ := τ₁) (τ₂ := τ₂) hγ a b hΞ₁ hΞ₂ hξ₃ _ _ _ _).mp
      h6eq
  have hh₁_eq : h₁' = h₁ := by
    rw [← shiftVec_neg_cancel h₁' (-s₁'), neg_neg, hh₁'_shift, ← hh₁_sh,
      shiftVec_shiftVec, neg_add_cancel, shiftVec_zero]
  have hh₂_eq : h₂' = h₂ := by
    rw [← shiftVec_neg_cancel h₂' (-s₂'), neg_neg, hh₂'_shift, ← hh₂_sh,
      shiftVec_shiftVec, neg_add_cancel, shiftVec_zero]
  change (f₁', h₁', f₂', h₂') = (f₁, h₁, f₂, h₂)
  rw [hf₁_eq, hf₂_eq, hh₁_eq, hh₂_eq]

/-- **Fixed-Point KKT Optimality for TI-Dykstra**:
any fixed point `(f₁, h₁, f₂, h₂)` of `tiDykstraPotentialSweep` induces the unique primal
minimizer `(Q⋆, R⋆, g⋆) ∈ Π_r⁺`, closes the `𝒟_TI`–primal duality gap, and maximizes
`tiBarycenterDualObj` globally. -/
theorem tiDykstraStep_fixedPoint_kkt {f₁ : ι → ℝ} {h₁ : ρ → ℝ} {f₂ : κ → ℝ} {h₂ : ρ → ℝ}
    (hfp : tiDykstraPotentialSweep γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ = (f₁, h₁, f₂, h₂)) :
    let s₁ := tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
    let s₂ := tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
    let QStar := dualPrimalQ γ Ξ₁ f₁ h₁
    let RStar := dualPrimalR γ Ξ₂ f₂ h₂
    let gStar := dualPrimalG γ ξ₃ (shiftVec h₁ (-s₁)) (shiftVec h₂ (-s₂))
    (QStar, RStar, gStar) ∈ posLowRankFactorSet ι κ ρ ∧
      barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar =
        tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ∧
      (∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
        barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar ≤
          barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g ∧
        (barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g =
            barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar ↔
          Q = QStar ∧ R = RStar ∧ g = gStar)) ∧
      (∀ f₁' h₁' f₂' h₂',
        tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁' f₂' h₂' ≤
          tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂) := by
  intro s₁ s₂ QStar RStar gStar
  have hf₁ : tiDykstraNextF1 γ τ₁ τ₂ a b Ξ₁ ξ₃ f₁ h₁ f₂ h₂ = f₁ := congrArg Prod.fst hfp
  have hh₁ : tiDykstraNextH1 γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
      (tiDykstraNextF1 γ τ₁ τ₂ a b Ξ₁ ξ₃ f₁ h₁ f₂ h₂) h₁
      (tiDykstraNextF2 γ τ₁ τ₂ a b Ξ₂ ξ₃ f₁ h₁ f₂ h₂) h₂ = h₁ :=
    congrArg (fun p ↦ p.2.1) hfp
  have hf₂ : tiDykstraNextF2 γ τ₁ τ₂ a b Ξ₂ ξ₃ f₁ h₁ f₂ h₂ = f₂ :=
    congrArg (fun p ↦ p.2.2.1) hfp
  have hh₂ : tiDykstraNextH2 γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
      (tiDykstraNextF1 γ τ₁ τ₂ a b Ξ₁ ξ₃ f₁ h₁ f₂ h₂) h₁
      (tiDykstraNextF2 γ τ₁ τ₂ a b Ξ₂ ξ₃ f₁ h₁ f₂ h₂) h₂ = h₂ :=
    congrArg (fun p ↦ p.2.2.2) hfp
  rw [hf₁, hf₂] at hh₁ hh₂
  have hf₁_sh : dykstraNextF1 γ τ₁ a Ξ₁ (shiftVec h₁ (-s₁)) = shiftVec f₁ s₁ := by
    calc dykstraNextF1 γ τ₁ a Ξ₁ (shiftVec h₁ (-s₁))
        = shiftVec (tiDykstraNextF1 γ τ₁ τ₂ a b Ξ₁ ξ₃ f₁ h₁ f₂ h₂) s₁ := by
          simp only [tiDykstraNextF1, s₁, shiftVec_shiftVec, neg_add_cancel, shiftVec_zero]
      _ = shiftVec f₁ s₁ := by rw [hf₁]
  have hf₂_sh : dykstraNextF2 γ τ₂ b Ξ₂ (shiftVec h₂ (-s₂)) = shiftVec f₂ s₂ := by
    calc dykstraNextF2 γ τ₂ b Ξ₂ (shiftVec h₂ (-s₂))
        = shiftVec (tiDykstraNextF2 γ τ₁ τ₂ a b Ξ₂ ξ₃ f₁ h₁ f₂ h₂) s₂ := by
          simp only [tiDykstraNextF2, s₂, shiftVec_shiftVec, neg_add_cancel, shiftVec_zero]
      _ = shiftVec f₂ s₂ := by rw [hf₂]
  have hh₁_sh : dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ (shiftVec f₁ s₁) (shiftVec f₂ s₂) = shiftVec h₁ (-s₁) := by
    calc dykstraNextH1 γ Ξ₁ Ξ₂ ξ₃ (shiftVec f₁ s₁) (shiftVec f₂ s₂)
        = shiftVec (tiDykstraNextH1 γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂) (-s₁) := by
          simp [tiDykstraNextH1, s₁, s₂]
      _ = shiftVec h₁ (-s₁) := by rw [hh₁]
  have hh₂_sh : dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ (shiftVec f₁ s₁) (shiftVec f₂ s₂) = shiftVec h₂ (-s₂) := by
    calc dykstraNextH2 γ Ξ₁ Ξ₂ ξ₃ (shiftVec f₁ s₁) (shiftVec f₂ s₂)
        = shiftVec (tiDykstraNextH2 γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂) (-s₂) := by
          simp [tiDykstraNextH2, s₁, s₂]
      _ = shiftVec h₂ (-s₂) := by rw [hh₂]
  have hkkt := dykstraStep_fixedPoint_kkt hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃
    hf₁_sh hf₂_sh hh₁_sh hh₂_sh
  have hQ_eq : dualPrimalQ γ Ξ₁ (shiftVec f₁ s₁) (shiftVec h₁ (-s₁)) = QStar := by
    ext i l
    dsimp only [QStar]
    rw [dualPrimalQ_apply, dualPrimalQ_apply, shiftVec_apply, shiftVec_apply,
      mul_add, Real.exp_add, mul_add, Real.exp_add, mul_neg]
    have hexp : Real.exp (γ * s₁) * Real.exp (-(γ * s₁)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (Real.exp (γ * f₁ i) * Ξ₁ i l * Real.exp (γ * h₁ l)) * hexp
  have hR_eq : dualPrimalR γ Ξ₂ (shiftVec f₂ s₂) (shiftVec h₂ (-s₂)) = RStar := by
    ext j l
    dsimp only [RStar]
    rw [dualPrimalR_apply, dualPrimalR_apply, shiftVec_apply, shiftVec_apply,
      mul_add, Real.exp_add, mul_add, Real.exp_add, mul_neg]
    have hexp : Real.exp (γ * s₂) * Real.exp (-(γ * s₂)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (Real.exp (γ * f₂ j) * Ξ₂ j l * Real.exp (γ * h₂ l)) * hexp
  rw [hQ_eq, hR_eq] at hkkt
  refine ⟨hkkt.1, ?_, hkkt.2.2.1, ?_⟩
  · rw [tiBarycenterDualObj_eq_barycenterDualObj_shiftVec_tiLambdaOpt
      hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂]
    exact hkkt.2.1
  · exact (isMaximizer_tiBarycenterDualObj_iff_shiftVec_tiLambdaOpt
      hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂ f₁ h₁ f₂ h₂).mpr hkkt.2.2.2

end SweepCorrespondence

end SweepsAndAscent

end Papers.arxiv_2305_19727
