module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Etl, Mauro Ballicchia, Mihail
   Nedjalkov, Josef Weinbub, "Wigner transport in linear electromagnetic fields",
   arXiv:2310.08376 (v2), https://arxiv.org/abs/2310.08376, DOI:
   https://doi.org/10.1088/1751-8121/ad29a8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08376.Defs
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Piecewise-Newtonian Scattered Trajectories and Multi-Scattering Phase-Space Bijection

This module formalizes Sections 2.3.2 and 2.4.2 (together with the inductive trajectory geometry
needed for Appendix C) of Clemens Etl, Mauro Ballicchia, Mihail Nedjalkov, and Josef Weinbub,
*Wigner transport in linear electromagnetic fields* (`arXiv:2310.08376v2`):

* Recursive backward scattered trajectories `bwScatteredTrajectory` (`\label{eq:XnPnBw}`, Figure 1
  `\label{fig:trajectoryBW}`), terminal/initial evaluations, first- and second-iteration formulas,
  and the first-step peeling identity `bwScatteredTrajectory_cons_eq`.
* Recursive forward scattered trajectories `fwScatteredTrajectoryFrom` (anchored at `t₀`) and
  `fwScatteredTrajectory` (anchored at `0`, Figure 2 `\label{fig:trajectoryFW}`), initial/terminal
  evaluations, first- and second-iteration formulas, and `fwScatteredTrajectoryFrom_cons_eq`.
* Measure-preserving phase-space translations `phaseShiftEquiv`, single-scattering conjugations
  `singleScatterEquiv`, chains `bwScatterChainEquiv` and `fwScatterChainEquiv`, the bijection
  `scatteredFlowEquiv`, its forward-trajectory inverse, and integral change-of-variables formulas.

## Main declarations

* `Papers.arxiv_2310_08376.bwScatteredTrajectory`, `bwScatteredTrajectory_succ_zero`,
  `bwScatteredTrajectory_two_zero`, `bwScatteredTrajectory_cons_eq`
* `Papers.arxiv_2310_08376.fwScatteredTrajectoryFrom`, `fwScatteredTrajectory`,
  `fwScatteredTrajectory_succ_horizon`, `fwScatteredTrajectory_two_horizon`,
  `fwScatteredTrajectoryFrom_cons_eq`
* `Papers.arxiv_2310_08376.phaseShiftEquiv`, `singleScatterEquiv`, `bwScatterChainEquiv`,
  `fwScatterChainEquiv`, `scatteredFlowEquiv`, `measurePreserving_scatteredFlowEquiv`,
  `integral_comp_scatteredFlowEquiv`, `bwScatteredTrajectory_zero_eq_scatteredFlowEquiv`,
  `fwScatteredTrajectory_horizon_eq_scatteredFlowEquiv_symm`,
  `bwScatteredTrajectory_zero_eq_iff_eq_fwScatteredTrajectory_horizon`

## Source correspondence

* Section 2.3.2 & Appendix C (`\label{eq:XnPnBw}`,
  lines 476–519, 1058–1080 of `arXiv:2310.08376v2`): `bwScatteredTrajectory`,
  `bwScatteredTrajectory_succ_zero`, `bwScatteredTrajectory_two_zero`,
  `bwScatteredTrajectory_cons_eq`.
* Section 2.4.2 (`\label{fig:trajectoryFW}`, lines 587–600 of `arXiv:2310.08376v2`):
  `fwScatteredTrajectoryFrom`, `fwScatteredTrajectory`, `fwScatteredTrajectory_succ_horizon`,
  `fwScatteredTrajectory_two_horizon`, `fwScatteredTrajectoryFrom_cons_eq`, `phaseShiftEquiv`,
  `scatteredFlowEquiv`, `bwScatteredTrajectory_zero_eq_scatteredFlowEquiv`,
  `fwScatteredTrajectory_horizon_eq_scatteredFlowEquiv_symm`,
  `bwScatteredTrajectory_zero_eq_iff_eq_fwScatteredTrajectory_horizon`.

## Formalization notes

None — see `Papers/arxiv_2310_08376/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory

namespace Papers.arxiv_2310_08376

section Helpers

private lemma cons_comp_castSucc {α : Type*} {m : ℕ} (x₀ : α) (xs : Fin (m + 1) → α) :
    (fun k : Fin (m + 1) ↦ (Fin.cons x₀ xs : Fin (m + 2) → α) (Fin.castSucc k)) =
      Fin.cons x₀ (fun j : Fin m ↦ xs (Fin.castSucc j)) := by
  funext k
  refine Fin.cases rfl (fun j ↦ ?_) k
  rw [Fin.castSucc_succ]
  exact (Fin.cons_succ (α := fun _ ↦ α) x₀ xs (Fin.castSucc j)).trans
    (Fin.cons_succ (α := fun _ ↦ α) x₀ (fun i : Fin m ↦ xs (Fin.castSucc i)) j).symm

private lemma cons_last_succ {α : Type*} {m : ℕ} (x₀ : α) (xs : Fin (m + 1) → α) :
    (Fin.cons x₀ xs : Fin (m + 2) → α) (Fin.last (m + 1)) = xs (Fin.last m) := by
  have h : Fin.last (m + 1) = (Fin.last m).succ := Fin.ext rfl
  rw [h]; exact Fin.cons_succ (α := fun _ ↦ α) x₀ xs (Fin.last m)

private lemma bwFlow_self_local {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t : ℝ) (p x : Fin 2 → ℝ) :
    bwFlow Φ t p x t = (p, x) := by rw [bwFlow_def, Φ.flow_self]

private lemma fwFlow_self_local {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (t : ℝ) (p x : Fin 2 → ℝ) :
    fwFlow Φ t p x t = (p, x) := by rw [fwFlow_def, Φ.flow_self]

end Helpers

/-! ### Backward scattered phase-space trajectories (Section 2.3.2 & Appendix C) -/

section BackwardScatteredTrajectories

variable {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}

/-- Piecewise-Newtonian backward scattered phase-space trajectory `(p_n(t'), x_n(t'))` starting at
terminal state `z = (p, x)` at horizon `T`, with `n` scattering events `(t, ij)`
(`\label{eq:XnPnBw}`, lines 486–496 of `arXiv:2310.08376v2`; note that line 491 prints a minor
typographical slip `\xv_{n-1}(t_n) + \iv_n \Delta P` for the momentum argument of `\xv(...)`,
whereas line 489 and Appendix C line 1077 write the intended `\pv_n(t_{n+1}) + \iv \Delta P`). -/
noncomputable def bwScatteredTrajectory (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    {n : ℕ} → (Fin n → ℝ) → (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) →
      ℝ → ((Fin 2 → ℝ) × (Fin 2 → ℝ))
  | 0, _, _, t' => bwFlow Φ t' z.1 z.2 T
  | n + 1, t, ij, t' =>
    let prev := bwScatteredTrajectory Φ ΔP ΔX T z
      (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))
    let t_last := t (Fin.last n)
    let ij_last := ij (Fin.last n)
    if t_last < t' then prev t'
    else bwFlow Φ t' (phaseShift1D ΔP (prev t_last).1 ij_last.1)
      (phaseShift1D ΔX (prev t_last).2 ij_last.2) t_last

@[simp, grind =] theorem bwScatteredTrajectory_zero (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin 0 → ℝ)
    (ij : Fin 0 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (t' : ℝ) :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij t' = bwFlow Φ t' z.1 z.2 T := by rfl

/-- First branch of `\label{eq:XnPnBw}` (`t_n < t'`). -/
@[simp] theorem bwScatteredTrajectory_succ_of_gt {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin (n + 1) → ℝ)
    (ij : Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) {t' : ℝ} (ht' : t (Fin.last n) < t') :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij t' =
      bwScatteredTrajectory Φ ΔP ΔX T z
        (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k)) t' := by
  simp [bwScatteredTrajectory, ht']

/-- Second branch of `\label{eq:XnPnBw}` (`t' ≤ t_n`). -/
theorem bwScatteredTrajectory_succ_of_le {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin (n + 1) → ℝ)
    (ij : Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) {t' : ℝ} (ht' : t' ≤ t (Fin.last n)) :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij t' =
      bwFlow Φ t'
        (phaseShift1D ΔP (bwScatteredTrajectory Φ ΔP ΔX T z
          (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))
          (t (Fin.last n))).1 (ij (Fin.last n)).1)
        (phaseShift1D ΔX (bwScatteredTrajectory Φ ΔP ΔX T z
          (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))
          (t (Fin.last n))).2 (ij (Fin.last n)).2) (t (Fin.last n)) := by
  simp [bwScatteredTrajectory, not_lt.mpr ht']

/-- Appendix C inductive evaluation step at `t' = 0` (`\label{prooff_w}`, lines 1074–1079). -/
theorem bwScatteredTrajectory_succ_zero {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin (n + 1) → ℝ)
    (ij : Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (ht : 0 ≤ t (Fin.last n)) :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij 0 =
      bwFlow Φ 0
        (phaseShift1D ΔP (bwScatteredTrajectory Φ ΔP ΔX T z
          (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))
          (t (Fin.last n))).1 (ij (Fin.last n)).1)
        (phaseShift1D ΔX (bwScatteredTrajectory Φ ΔP ΔX T z
          (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))
          (t (Fin.last n))).2 (ij (Fin.last n)).2) (t (Fin.last n)) :=
  bwScatteredTrajectory_succ_of_le Φ ΔP ΔX T z t ij ht

/-- At `t' = t_n`, `bwScatteredTrajectory` takes the post-scattered value at `t_n`. -/
@[simp, grind =] theorem bwScatteredTrajectory_succ_last {n : ℕ}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (t : Fin (n + 1) → ℝ) (ij : Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij (t (Fin.last n)) =
      (phaseShift1D ΔP (bwScatteredTrajectory Φ ΔP ΔX T z
        (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))
        (t (Fin.last n))).1 (ij (Fin.last n)).1,
       phaseShift1D ΔX (bwScatteredTrajectory Φ ΔP ΔX T z
        (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))
        (t (Fin.last n))).2 (ij (Fin.last n)).2) := by
  rw [bwScatteredTrajectory_succ_of_le Φ ΔP ΔX T z t ij le_rfl, bwFlow_self_local]

/-- Evaluating `bwScatteredTrajectory` at `T` recovers `z` whenever `∀ k, t k < T`. -/
theorem bwScatteredTrajectory_at_horizon {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (hT : ∀ k : Fin n, t k < T) :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij T = z := by
  induction n with
  | zero => exact bwFlow_self_local Φ T z.1 z.2
  | succ k ih =>
    rw [bwScatteredTrajectory_succ_of_gt Φ ΔP ΔX T z t ij (hT (Fin.last k))]
    exact ih (fun i ↦ t (Fin.castSucc i)) (fun i ↦ ij (Fin.castSucc i)) fun i ↦ hT (Fin.castSucc i)

/-- First-iteration (`n = 1`) backward scattered trajectory evaluated at `t 0`. -/
@[simp, grind =] theorem bwScatteredTrajectory_one_at_t0 (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin 1 → ℝ) (ij : Fin 1 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij (t 0) =
      (phaseShift1D ΔP (bwFlow Φ (t 0) z.1 z.2 T).1 (ij 0).1,
       phaseShift1D ΔX (bwFlow Φ (t 0) z.1 z.2 T).2 (ij 0).2) :=
  bwScatteredTrajectory_succ_last Φ ΔP ΔX T z t ij

/-- First-iteration (`n = 1`) backward scattered trajectory evaluated at `0` when `0 ≤ t 0`. -/
theorem bwScatteredTrajectory_one_zero (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin 1 → ℝ)
    (ij : Fin 1 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (ht0 : 0 ≤ t 0) :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij 0 =
      bwFlow Φ 0 (phaseShift1D ΔP (bwFlow Φ (t 0) z.1 z.2 T).1 (ij 0).1)
        (phaseShift1D ΔX (bwFlow Φ (t 0) z.1 z.2 T).2 (ij 0).2) (t 0) :=
  bwScatteredTrajectory_succ_zero Φ ΔP ΔX T z t ij ht0

/-- Second-iteration (`n = 2`, Figure 1 `\label{fig:trajectoryBW}`) backward trajectory at `t 0`. -/
theorem bwScatteredTrajectory_two_at_t0 (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin 2 → ℝ)
    (ij : Fin 2 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (ht10 : t 1 < t 0) :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij (t 0) =
      (phaseShift1D ΔP (bwFlow Φ (t 0) z.1 z.2 T).1 (ij 0).1,
       phaseShift1D ΔX (bwFlow Φ (t 0) z.1 z.2 T).2 (ij 0).2) := by
  rw [bwScatteredTrajectory_succ_of_gt Φ ΔP ΔX T z t ij ht10]
  exact bwScatteredTrajectory_one_at_t0 ..

/-- Second-iteration (`n = 2`, Figure 1 `\label{fig:trajectoryBW}`) backward trajectory at `t 1`. -/
theorem bwScatteredTrajectory_two_at_t1 (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin 2 → ℝ)
    (ij : Fin 2 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (ht10 : t 1 ≤ t 0) :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij (t 1) =
      (phaseShift1D ΔP (bwFlow Φ (t 1) (phaseShift1D ΔP (bwFlow Φ (t 0) z.1 z.2 T).1 (ij 0).1)
        (phaseShift1D ΔX (bwFlow Φ (t 0) z.1 z.2 T).2 (ij 0).2) (t 0)).1 (ij 1).1,
       phaseShift1D ΔX (bwFlow Φ (t 1) (phaseShift1D ΔP (bwFlow Φ (t 0) z.1 z.2 T).1 (ij 0).1)
        (phaseShift1D ΔX (bwFlow Φ (t 0) z.1 z.2 T).2 (ij 0).2) (t 0)).2 (ij 1).2) := by
  have h1 : t (Fin.last 1) = t 1 := rfl
  rw [← h1, bwScatteredTrajectory_succ_last, h1,
    bwScatteredTrajectory_succ_of_le Φ ΔP ΔX T z _ _ (t' := t 1) ht10]; rfl

/-- Second-iteration (`n = 2`, Figure 1 `\label{fig:trajectoryBW}`) backward trajectory at `0`. -/
theorem bwScatteredTrajectory_two_zero (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin 2 → ℝ)
    (ij : Fin 2 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (ht1 : 0 ≤ t 1) (ht10 : t 1 ≤ t 0) :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij 0 =
      bwFlow Φ 0
        (phaseShift1D ΔP (bwFlow Φ (t 1) (phaseShift1D ΔP (bwFlow Φ (t 0) z.1 z.2 T).1 (ij 0).1)
          (phaseShift1D ΔX (bwFlow Φ (t 0) z.1 z.2 T).2 (ij 0).2) (t 0)).1 (ij 1).1)
        (phaseShift1D ΔX (bwFlow Φ (t 1) (phaseShift1D ΔP (bwFlow Φ (t 0) z.1 z.2 T).1 (ij 0).1)
          (phaseShift1D ΔX (bwFlow Φ (t 0) z.1 z.2 T).2 (ij 0).2) (t 0)).2 (ij 1).2) (t 1) := by
  have h1 : Fin.last 1 = (1 : Fin 2) := rfl
  rw [bwScatteredTrajectory_succ_zero Φ ΔP ΔX T z t ij ht1, h1,
    bwScatteredTrajectory_succ_of_le Φ ΔP ΔX T z _ _ (t' := t 1) ht10]; rfl

/-- First-step peeling identity for `bwScatteredTrajectory`: once `t' ≤ t₁`
and `∀ k, τ k ≤ t₁`, prepending `(t₁, ij₁)` at the head of `(τ, ij')` reduces to a length-`n`
trajectory initialized from horizon `t₁` at `(p(t₁; z, T) + i₁ ΔP, x(t₁; z, T) + j₁ ΔX)`. -/
theorem bwScatteredTrajectory_cons_eq {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t₁ : ℝ) (τ : Fin n → ℝ)
    (ij₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ)) (ij' : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ))
    {t' : ℝ} (ht' : t' ≤ t₁) (hτ : ∀ k : Fin n, τ k ≤ t₁) :
    bwScatteredTrajectory Φ ΔP ΔX T z (Fin.cons t₁ τ) (Fin.cons ij₁ ij') t' =
      bwScatteredTrajectory Φ ΔP ΔX t₁
        (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 T).1 ij₁.1,
         phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 T).2 ij₁.2) τ ij' t' := by
  induction n generalizing t' with
  | zero =>
    rw [bwScatteredTrajectory_succ_of_le Φ ΔP ΔX T z (Fin.cons t₁ τ) (Fin.cons ij₁ ij')
      (by simpa using ht')]; rfl
  | succ k ih =>
    by_cases hlt : τ (Fin.last k) < t'
    · have hlt_cons : (Fin.cons t₁ τ : Fin (k + 2) → ℝ) (Fin.last (k + 1)) < t' := by
        rwa [cons_last_succ t₁ τ]
      rw [bwScatteredTrajectory_succ_of_gt Φ ΔP ΔX T z _ _ hlt_cons,
        bwScatteredTrajectory_succ_of_gt Φ ΔP ΔX t₁ _ _ _ hlt,
        cons_comp_castSucc t₁ τ, cons_comp_castSucc ij₁ ij']
      exact ih (fun j ↦ τ (Fin.castSucc j)) (fun j ↦ ij' (Fin.castSucc j)) ht'
        fun j ↦ hτ (Fin.castSucc j)
    · have hle : t' ≤ τ (Fin.last k) := not_lt.mp hlt
      have hle_cons : t' ≤ (Fin.cons t₁ τ : Fin (k + 2) → ℝ) (Fin.last (k + 1)) := by
        rwa [cons_last_succ t₁ τ]
      rw [bwScatteredTrajectory_succ_of_le Φ ΔP ΔX T z _ _ hle_cons,
        bwScatteredTrajectory_succ_of_le Φ ΔP ΔX t₁ _ _ _ hle,
        cons_comp_castSucc t₁ τ, cons_comp_castSucc ij₁ ij',
        cons_last_succ t₁ τ, cons_last_succ ij₁ ij']
      rw [ih (fun j ↦ τ (Fin.castSucc j)) (fun j ↦ ij' (Fin.castSucc j))
        (hτ (Fin.last k)) fun j ↦ hτ (Fin.castSucc j)]

end BackwardScatteredTrajectories

/-! ### Forward scattered trajectories and volume-preserving flow equivalence (Section 2.4.2) -/

section ForwardScatteredTrajectories

variable {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}

/-- Piecewise-Newtonian forward scattered phase-space trajectory `(p_n'(t'), x_n'(t'))` starting at
an arbitrary initial time `t₀` and state `z₀`, with `n` scattering events `(t, ij)`. -/
noncomputable def fwScatteredTrajectoryFrom (Φ : NewtonianPhaseFlow m F) (ΔP ΔX t₀ : ℝ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    {n : ℕ} → (Fin n → ℝ) → (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) →
      ℝ → ((Fin 2 → ℝ) × (Fin 2 → ℝ))
  | 0, _, _, t' => fwFlow Φ t' z₀.1 z₀.2 t₀
  | n + 1, t, ij, t' =>
    let prev := fwScatteredTrajectoryFrom Φ ΔP ΔX t₀ z₀
      (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))
    let t_last := t (Fin.last n)
    let ij_last := ij (Fin.last n)
    if t' ≤ t_last then prev t'
    else fwFlow Φ t' (phaseShift1D (-ΔP) (prev t_last).1 ij_last.1)
      (phaseShift1D (-ΔX) (prev t_last).2 ij_last.2) t_last

@[simp, grind =] theorem fwScatteredTrajectoryFrom_zero (Φ : NewtonianPhaseFlow m F) (ΔP ΔX t₀ : ℝ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin 0 → ℝ)
    (ij : Fin 0 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (t' : ℝ) :
    fwScatteredTrajectoryFrom Φ ΔP ΔX t₀ z₀ t ij t' = fwFlow Φ t' z₀.1 z₀.2 t₀ := by rfl

/-- For `t' ≤ t_n`, `fwScatteredTrajectoryFrom` coincides with the `n`-th trajectory. -/
@[simp] theorem fwScatteredTrajectoryFrom_succ_of_le {n : ℕ}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX t₀ : ℝ) (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (t : Fin (n + 1) → ℝ) (ij : Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ))
    {t' : ℝ} (ht' : t' ≤ t (Fin.last n)) :
    fwScatteredTrajectoryFrom Φ ΔP ΔX t₀ z₀ t ij t' =
      fwScatteredTrajectoryFrom Φ ΔP ΔX t₀ z₀
        (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k)) t' := by
  simp [fwScatteredTrajectoryFrom, ht']

/-- For `t_n < t'`, `fwScatteredTrajectoryFrom` evolves forward from the shifted state at `t_n`. -/
theorem fwScatteredTrajectoryFrom_succ_of_gt {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX t₀ : ℝ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin (n + 1) → ℝ)
    (ij : Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) {t' : ℝ} (ht' : t (Fin.last n) < t') :
    fwScatteredTrajectoryFrom Φ ΔP ΔX t₀ z₀ t ij t' =
      fwFlow Φ t'
        (phaseShift1D (-ΔP) (fwScatteredTrajectoryFrom Φ ΔP ΔX t₀ z₀
          (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))
          (t (Fin.last n))).1 (ij (Fin.last n)).1)
        (phaseShift1D (-ΔX) (fwScatteredTrajectoryFrom Φ ΔP ΔX t₀ z₀
          (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))
          (t (Fin.last n))).2 (ij (Fin.last n)).2) (t (Fin.last n)) := by
  simp [fwScatteredTrajectoryFrom, not_le.mpr ht']

/-- Evaluating `fwScatteredTrajectoryFrom` at `t₀` recovers `z₀` whenever `∀ k, t₀ ≤ t k`. -/
theorem fwScatteredTrajectoryFrom_at_init {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX t₀ : ℝ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (ht : ∀ k : Fin n, t₀ ≤ t k) :
    fwScatteredTrajectoryFrom Φ ΔP ΔX t₀ z₀ t ij t₀ = z₀ := by
  induction n with
  | zero => exact fwFlow_self_local Φ t₀ z₀.1 z₀.2
  | succ k ih =>
    rw [fwScatteredTrajectoryFrom_succ_of_le Φ ΔP ΔX t₀ z₀ t ij (ht (Fin.last k))]
    exact ih (fun i ↦ t (Fin.castSucc i)) (fun i ↦ ij (Fin.castSucc i)) fun i ↦ ht (Fin.castSucc i)

/-- First-step peeling identity for `fwScatteredTrajectoryFrom`: once `s₁ < t'` and `∀ k, s₁ < σ k`,
prepending `(s₁, pq₁)` reduces to starting from `s₁` at the post-scattered state. -/
theorem fwScatteredTrajectoryFrom_cons_eq {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX t₀ : ℝ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (s₁ : ℝ) (σ : Fin n → ℝ)
    (pq₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ)) (pq' : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ))
    {t' : ℝ} (hs₁ : s₁ < t') (hσ : ∀ k : Fin n, s₁ < σ k) :
    fwScatteredTrajectoryFrom Φ ΔP ΔX t₀ z₀ (Fin.cons s₁ σ) (Fin.cons pq₁ pq') t' =
      fwScatteredTrajectoryFrom Φ ΔP ΔX s₁
        (phaseShift1D (-ΔP) (fwFlow Φ s₁ z₀.1 z₀.2 t₀).1 pq₁.1,
         phaseShift1D (-ΔX) (fwFlow Φ s₁ z₀.1 z₀.2 t₀).2 pq₁.2) σ pq' t' := by
  induction n generalizing t' with
  | zero =>
    rw [fwScatteredTrajectoryFrom_succ_of_gt Φ ΔP ΔX t₀ z₀ (Fin.cons s₁ σ) (Fin.cons pq₁ pq')
      (by simpa using hs₁)]; rfl
  | succ k ih =>
    by_cases hle : t' ≤ σ (Fin.last k)
    · have hle_cons : t' ≤ (Fin.cons s₁ σ : Fin (k + 2) → ℝ) (Fin.last (k + 1)) := by
        rwa [cons_last_succ s₁ σ]
      rw [fwScatteredTrajectoryFrom_succ_of_le Φ ΔP ΔX t₀ z₀ _ _ hle_cons,
        fwScatteredTrajectoryFrom_succ_of_le Φ ΔP ΔX s₁ _ _ _ hle,
        cons_comp_castSucc s₁ σ, cons_comp_castSucc pq₁ pq']
      exact ih (fun j ↦ σ (Fin.castSucc j)) (fun j ↦ pq' (Fin.castSucc j)) hs₁
        fun j ↦ hσ (Fin.castSucc j)
    · have hgt : σ (Fin.last k) < t' := not_le.mp hle
      have hgt_cons : (Fin.cons s₁ σ : Fin (k + 2) → ℝ) (Fin.last (k + 1)) < t' := by
        rwa [cons_last_succ s₁ σ]
      rw [fwScatteredTrajectoryFrom_succ_of_gt Φ ΔP ΔX t₀ z₀ _ _ hgt_cons,
        fwScatteredTrajectoryFrom_succ_of_gt Φ ΔP ΔX s₁ _ _ _ hgt,
        cons_comp_castSucc s₁ σ, cons_comp_castSucc pq₁ pq',
        cons_last_succ s₁ σ, cons_last_succ pq₁ pq']
      rw [ih (fun j ↦ σ (Fin.castSucc j)) (fun j ↦ pq' (Fin.castSucc j))
        (hσ (Fin.last k)) fun j ↦ hσ (Fin.castSucc j)]

/-- Piecewise-Newtonian forward scattered phase-space trajectory `(p_n'(t'), x_n'(t'))` anchored at
`t₀ = 0` and `z = (p, x)` (Section 2.4.2, lines 589–600, Figure 2 `\label{fig:trajectoryFW}`). -/
noncomputable def fwScatteredTrajectory (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    {n : ℕ} → (Fin n → ℝ) → (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) →
      ℝ → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  fwScatteredTrajectoryFrom Φ ΔP ΔX 0 z

/-- Unfolding equation expressing `fwScatteredTrajectory` via `fwScatteredTrajectoryFrom` at `0`. -/
theorem fwScatteredTrajectory_def {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (t' : ℝ) :
    fwScatteredTrajectory Φ ΔP ΔX z t ij t' = fwScatteredTrajectoryFrom Φ ΔP ΔX 0 z t ij t' := by
  rfl

@[simp, grind =] theorem fwScatteredTrajectory_zero (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin 0 → ℝ)
    (ij : Fin 0 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (t' : ℝ) :
    fwScatteredTrajectory Φ ΔP ΔX z t ij t' = fwFlow Φ t' z.1 z.2 0 := by rfl

/-- First branch of `fwScatteredTrajectory` (`t' ≤ t_n`, Section 2.4.2, lines 594–597). -/
@[simp] theorem fwScatteredTrajectory_succ_of_le {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin (n + 1) → ℝ)
    (ij : Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) {t' : ℝ} (ht' : t' ≤ t (Fin.last n)) :
    fwScatteredTrajectory Φ ΔP ΔX z t ij t' =
      fwScatteredTrajectory Φ ΔP ΔX z
        (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k)) t' :=
  fwScatteredTrajectoryFrom_succ_of_le Φ ΔP ΔX 0 z t ij ht'

/-- Second branch of `fwScatteredTrajectory` (`t_n < t'`, Section 2.4.2, lines 595–597). -/
theorem fwScatteredTrajectory_succ_of_gt {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin (n + 1) → ℝ)
    (ij : Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) {t' : ℝ} (ht' : t (Fin.last n) < t') :
    fwScatteredTrajectory Φ ΔP ΔX z t ij t' =
      fwFlow Φ t'
        (phaseShift1D (-ΔP) (fwScatteredTrajectory Φ ΔP ΔX z
          (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))
          (t (Fin.last n))).1 (ij (Fin.last n)).1)
        (phaseShift1D (-ΔX) (fwScatteredTrajectory Φ ΔP ΔX z
          (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))
          (t (Fin.last n))).2 (ij (Fin.last n)).2) (t (Fin.last n)) :=
  fwScatteredTrajectoryFrom_succ_of_gt Φ ΔP ΔX 0 z t ij ht'

/-- Inductive evaluation step for `fwScatteredTrajectory` at horizon `T` when `t_{n+1} < T`. -/
theorem fwScatteredTrajectory_succ_horizon {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin (n + 1) → ℝ)
    (ij : Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (hT : t (Fin.last n) < T) :
    fwScatteredTrajectory Φ ΔP ΔX z t ij T =
      fwFlow Φ T
        (phaseShift1D (-ΔP) (fwScatteredTrajectory Φ ΔP ΔX z
          (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))
          (t (Fin.last n))).1 (ij (Fin.last n)).1)
        (phaseShift1D (-ΔX) (fwScatteredTrajectory Φ ΔP ΔX z
          (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))
          (t (Fin.last n))).2 (ij (Fin.last n)).2) (t (Fin.last n)) :=
  fwScatteredTrajectory_succ_of_gt Φ ΔP ΔX z t ij hT

/-- Evaluating `fwScatteredTrajectory` at `0` recovers `z` whenever `∀ k, 0 ≤ t k`. -/
theorem fwScatteredTrajectory_at_zero {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (ht : ∀ k : Fin n, 0 ≤ t k) :
    fwScatteredTrajectory Φ ΔP ΔX z t ij 0 = z :=
  fwScatteredTrajectoryFrom_at_init Φ ΔP ΔX 0 z t ij ht

/-- First-iteration (`n = 1`) forward scattered trajectory evaluated at `t 0`. -/
theorem fwScatteredTrajectory_one_at_t0 (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin 1 → ℝ) (ij : Fin 1 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    fwScatteredTrajectory Φ ΔP ΔX z t ij (t 0) = fwFlow Φ (t 0) z.1 z.2 0 :=
  fwScatteredTrajectory_succ_of_le Φ ΔP ΔX z t ij le_rfl

/-- First-iteration (`n = 1`) forward scattered trajectory evaluated at `T` when `t 0 < T`. -/
theorem fwScatteredTrajectory_one_horizon (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin 1 → ℝ)
    (ij : Fin 1 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (hT : t 0 < T) :
    fwScatteredTrajectory Φ ΔP ΔX z t ij T =
      fwFlow Φ T (phaseShift1D (-ΔP) (fwFlow Φ (t 0) z.1 z.2 0).1 (ij 0).1)
        (phaseShift1D (-ΔX) (fwFlow Φ (t 0) z.1 z.2 0).2 (ij 0).2) (t 0) :=
  fwScatteredTrajectory_succ_horizon Φ ΔP ΔX T z t ij hT

/-- Second-iteration (`n = 2`, Figure 2 `\label{fig:trajectoryFW}`) forward trajectory at `t 0`. -/
theorem fwScatteredTrajectory_two_at_t0 (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin 2 → ℝ)
    (ij : Fin 2 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (ht01 : t 0 ≤ t 1) :
    fwScatteredTrajectory Φ ΔP ΔX z t ij (t 0) = fwFlow Φ (t 0) z.1 z.2 0 := by
  rw [fwScatteredTrajectory_succ_of_le Φ ΔP ΔX z t ij ht01]
  exact fwScatteredTrajectory_one_at_t0 ..

/-- Second-iteration (`n = 2`, Figure 2 `\label{fig:trajectoryFW}`) forward trajectory at `t 1`. -/
theorem fwScatteredTrajectory_two_at_t1 (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin 2 → ℝ)
    (ij : Fin 2 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (ht01 : t 0 < t 1) :
    fwScatteredTrajectory Φ ΔP ΔX z t ij (t 1) =
      fwFlow Φ (t 1) (phaseShift1D (-ΔP) (fwFlow Φ (t 0) z.1 z.2 0).1 (ij 0).1)
        (phaseShift1D (-ΔX) (fwFlow Φ (t 0) z.1 z.2 0).2 (ij 0).2) (t 0) := by
  rw [fwScatteredTrajectory_succ_of_le Φ ΔP ΔX z t ij (le_rfl : t 1 ≤ t (Fin.last 1))]
  exact fwScatteredTrajectory_succ_of_gt Φ ΔP ΔX z _ _ ht01

/-- Second-iteration (`n = 2`, Figure 2 `\label{fig:trajectoryFW}`) forward trajectory at `T`. -/
theorem fwScatteredTrajectory_two_horizon (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin 2 → ℝ)
    (ij : Fin 2 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) (ht01 : t 0 < t 1) (ht1T : t 1 < T) :
    fwScatteredTrajectory Φ ΔP ΔX z t ij T =
      fwFlow Φ T
        (phaseShift1D (-ΔP) (fwFlow Φ (t 1) (phaseShift1D (-ΔP) (fwFlow Φ (t 0) z.1 z.2 0).1
          (ij 0).1) (phaseShift1D (-ΔX) (fwFlow Φ (t 0) z.1 z.2 0).2 (ij 0).2) (t 0)).1 (ij 1).1)
        (phaseShift1D (-ΔX) (fwFlow Φ (t 1) (phaseShift1D (-ΔP) (fwFlow Φ (t 0) z.1 z.2 0).1
          (ij 0).1) (phaseShift1D (-ΔX) (fwFlow Φ (t 0) z.1 z.2 0).2 (ij 0).2) (t 0)).2 (ij 1).2)
        (t 1) := by
  have h1 : Fin.last 1 = (1 : Fin 2) := rfl
  rw [fwScatteredTrajectory_succ_horizon Φ ΔP ΔX T z t ij ht1T, h1,
    fwScatteredTrajectory_succ_of_gt Φ ΔP ΔX z _ _ (t' := t 1) ht01]; rfl

/-! ### Phase-shift and multi-scattering measure-preserving equivalences -/

/-- Phase-space translation equivalence `(p, x) ↦ (p + i ΔP, x + j ΔX)`. -/
def phaseShiftEquiv (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ) :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) where
  toFun z := (phaseShift1D ΔP z.1 i, phaseShift1D ΔX z.2 j)
  invFun z := (phaseShift1D (-ΔP) z.1 i, phaseShift1D (-ΔX) z.2 j)
  left_inv z := by ext a <;> simp [phaseShift1D_apply]
  right_inv z := by ext a <;> simp [phaseShift1D_apply]

@[simp, grind =] theorem phaseShiftEquiv_apply (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    phaseShiftEquiv ΔP ΔX i j z = (phaseShift1D ΔP z.1 i, phaseShift1D ΔX z.2 j) := by rfl

@[simp, grind =] theorem phaseShiftEquiv_symm_apply (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (phaseShiftEquiv ΔP ΔX i j).symm z = (phaseShift1D (-ΔP) z.1 i, phaseShift1D (-ΔX) z.2 j) := by
  rfl

/-- The inverse of `phaseShiftEquiv ΔP ΔX i j` is `phaseShiftEquiv (-ΔP) (-ΔX) i j`. -/
theorem phaseShiftEquiv_symm (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ) :
    (phaseShiftEquiv ΔP ΔX i j).symm = phaseShiftEquiv (-ΔP) (-ΔX) i j := Equiv.ext fun _ ↦ rfl

/-- `phaseShiftEquiv ΔP ΔX i j` preserves four-dimensional phase-space Lebesgue measure `volume`. -/
theorem measurePreserving_phaseShiftEquiv (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ) :
    MeasurePreserving (phaseShiftEquiv ΔP ΔX i j) volume volume := by
  rw [Measure.volume_eq_prod]
  have heq : (phaseShiftEquiv ΔP ΔX i j : _ → _) =
      Prod.map (fun p : Fin 2 → ℝ ↦ p + fun a ↦ (i a : ℝ) * ΔP)
        (fun x : Fin 2 → ℝ ↦ x + fun a ↦ (j a : ℝ) * ΔX) := by ext z a <;> simp [phaseShift1D_apply]
  rw [heq]
  exact (measurePreserving_add_right volume (fun a ↦ (i a : ℝ) * ΔP)).prod
    (measurePreserving_add_right volume (fun a ↦ (j a : ℝ) * ΔX))

/-- `(phaseShiftEquiv ΔP ΔX i j).symm` preserves phase-space Lebesgue measure `volume`. -/
theorem measurePreserving_phaseShiftEquiv_symm (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ) :
    MeasurePreserving (phaseShiftEquiv ΔP ΔX i j).symm volume volume := by
  rw [phaseShiftEquiv_symm]; exact measurePreserving_phaseShiftEquiv (-ΔP) (-ΔX) i j

/-- Single-scattering phase-space bijection conjugated to initial time `0`. -/
def singleScatterEquiv (Φ : NewtonianPhaseFlow m F) (ΔP ΔX τ : ℝ) (i j : Fin 2 → ℤ) :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  (Φ.flowEquiv τ 0).trans ((phaseShiftEquiv ΔP ΔX i j).trans (Φ.flowEquiv 0 τ))

@[simp, grind =] theorem singleScatterEquiv_apply (Φ : NewtonianPhaseFlow m F) (ΔP ΔX τ : ℝ)
    (i j : Fin 2 → ℤ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    singleScatterEquiv Φ ΔP ΔX τ i j z = Φ.flow 0 τ (phaseShiftEquiv ΔP ΔX i j (Φ.flow τ 0 z)) := by
  simp [singleScatterEquiv]

@[simp, grind =] theorem singleScatterEquiv_symm_apply (Φ : NewtonianPhaseFlow m F) (ΔP ΔX τ : ℝ)
    (i j : Fin 2 → ℤ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (singleScatterEquiv Φ ΔP ΔX τ i j).symm z =
      Φ.flow 0 τ ((phaseShiftEquiv ΔP ΔX i j).symm (Φ.flow τ 0 z)) := by simp [singleScatterEquiv]

private theorem measurePreserving_flowEquiv {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (t₁ t₀ : ℝ) :
    MeasurePreserving (Φ.flowEquiv t₁ t₀) volume volume := by
  have hc : (Φ.flowEquiv t₁ t₀ : _ → _) = Φ.flow t₁ t₀ := funext fun z ↦ Φ.flowEquiv_apply t₁ t₀ z
  rw [hc]; exact isVolumePreservingFlow_iff.mp hΦ t₁ t₀

private theorem measurePreserving_flowEquiv_symm {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (t₁ t₀ : ℝ) :
    MeasurePreserving (Φ.flowEquiv t₁ t₀).symm volume volume := by
  have hc : ((Φ.flowEquiv t₁ t₀).symm : _ → _) = Φ.flow t₀ t₁ :=
    funext fun z ↦ Φ.flowEquiv_symm_apply t₁ t₀ z
  rw [hc]; exact isVolumePreservingFlow_iff.mp hΦ t₀ t₁

private theorem measurePreserving_singleScatterEquiv {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX τ : ℝ) (i j : Fin 2 → ℤ) :
    MeasurePreserving (singleScatterEquiv Φ ΔP ΔX τ i j) volume volume :=
  ((measurePreserving_flowEquiv hΦ 0 τ).comp
    (measurePreserving_phaseShiftEquiv ΔP ΔX i j)).comp (measurePreserving_flowEquiv hΦ τ 0)

private theorem measurePreserving_singleScatterEquiv_symm {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX τ : ℝ) (i j : Fin 2 → ℤ) :
    MeasurePreserving (singleScatterEquiv Φ ΔP ΔX τ i j).symm volume volume :=
  ((measurePreserving_flowEquiv_symm hΦ τ 0).comp
    (measurePreserving_phaseShiftEquiv_symm ΔP ΔX i j)).comp
    (measurePreserving_flowEquiv_symm hΦ 0 τ)

/-- Composition of `n` backward scattering transformations conjugated to initial time `0`. -/
def bwScatterChainEquiv (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ) :
    {n : ℕ} → (Fin n → ℝ) → (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) →
      (((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
  | 0, _, _ => Equiv.refl _
  | n + 1, t, ij =>
    (bwScatterChainEquiv Φ ΔP ΔX
      (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))).trans
      (singleScatterEquiv Φ ΔP ΔX (t (Fin.last n)) (ij (Fin.last n)).1 (ij (Fin.last n)).2)

@[simp, grind =]
theorem bwScatterChainEquiv_zero (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ)
    (t : Fin 0 → ℝ) (ij : Fin 0 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    bwScatterChainEquiv Φ ΔP ΔX t ij = Equiv.refl _ := by rfl

@[simp, grind =]
theorem bwScatterChainEquiv_succ {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ)
    (t : Fin (n + 1) → ℝ) (ij : Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    bwScatterChainEquiv Φ ΔP ΔX t ij =
      (bwScatterChainEquiv Φ ΔP ΔX
        (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))).trans
        (singleScatterEquiv Φ ΔP ΔX (t (Fin.last n)) (ij (Fin.last n)).1 (ij (Fin.last n)).2) := by
  rfl

/-- Composition of `n` forward scattering transformations conjugated to initial time `0`. -/
def fwScatterChainEquiv (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ) :
    {n : ℕ} → (Fin n → ℝ) → (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) →
      (((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
  | 0, _, _ => Equiv.refl _
  | n + 1, s, pq =>
    (fwScatterChainEquiv Φ ΔP ΔX
      (fun k : Fin n ↦ s (Fin.castSucc k)) (fun k : Fin n ↦ pq (Fin.castSucc k))).trans
      (singleScatterEquiv Φ ΔP ΔX (s (Fin.last n)) (pq (Fin.last n)).1 (pq (Fin.last n)).2).symm

private theorem bwScatterChainEquiv_succ_left {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ)
    (t : Fin (n + 1) → ℝ) (ij : Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    bwScatterChainEquiv Φ ΔP ΔX t ij =
      (singleScatterEquiv Φ ΔP ΔX (t 0) (ij 0).1 (ij 0).2).trans
        (bwScatterChainEquiv Φ ΔP ΔX (fun k : Fin n ↦ t k.succ) (fun k : Fin n ↦ ij k.succ)) := by
  induction n with
  | zero => exact Equiv.ext fun _ ↦ rfl
  | succ k ih =>
    change ((bwScatterChainEquiv Φ ΔP ΔX
        (fun i ↦ t (Fin.castSucc i)) (fun i ↦ ij (Fin.castSucc i))).trans _) = _
    rw [ih (fun i ↦ t (Fin.castSucc i)) (fun i ↦ ij (Fin.castSucc i))]
    simp only [Fin.castSucc_succ]; exact Equiv.ext fun _ ↦ rfl

/-- Inverting `bwScatterChainEquiv` gives `fwScatterChainEquiv` on `(t ∘ Fin.rev, ij ∘ Fin.rev)`. -/
theorem bwScatterChainEquiv_symm {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ)
    (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    (bwScatterChainEquiv Φ ΔP ΔX t ij).symm =
      fwScatterChainEquiv Φ ΔP ΔX (fun k ↦ t (Fin.rev k)) (fun k ↦ ij (Fin.rev k)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [bwScatterChainEquiv_succ_left]
    change _ = (fwScatterChainEquiv Φ ΔP ΔX
      (fun i : Fin k ↦ t (Fin.rev (Fin.castSucc i)))
      (fun i : Fin k ↦ ij (Fin.rev (Fin.castSucc i)))).trans
      (singleScatterEquiv Φ ΔP ΔX (t (Fin.rev (Fin.last k)))
        (ij (Fin.rev (Fin.last k))).1 (ij (Fin.rev (Fin.last k))).2).symm
    simp only [Fin.rev_castSucc, ← ih (fun i : Fin k ↦ t i.succ) (fun i : Fin k ↦ ij i.succ),
      Fin.rev_last]; rfl

/-- Multi-scattering phase-space bijection from terminal states at `T` to initial states at `0`. -/
def scatteredFlowEquiv (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    {n : ℕ} (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  (Φ.flowEquiv 0 T).trans (bwScatterChainEquiv Φ ΔP ΔX t ij)

/-- Unfolding equation for `scatteredFlowEquiv`. -/
theorem scatteredFlowEquiv_def (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    {n : ℕ} (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    scatteredFlowEquiv Φ ΔP ΔX T t ij =
      (Φ.flowEquiv 0 T).trans (bwScatterChainEquiv Φ ΔP ΔX t ij) := by rfl

@[simp, grind =] theorem scatteredFlowEquiv_zero (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (t : Fin 0 → ℝ) (ij : Fin 0 → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    scatteredFlowEquiv Φ ΔP ΔX T t ij = Φ.flowEquiv 0 T := Equiv.ext fun _ ↦ rfl

@[simp, grind =] theorem scatteredFlowEquiv_succ {n : ℕ} (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (t : Fin (n + 1) → ℝ) (ij : Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    scatteredFlowEquiv Φ ΔP ΔX T t ij =
      (scatteredFlowEquiv Φ ΔP ΔX T
        (fun k : Fin n ↦ t (Fin.castSucc k)) (fun k : Fin n ↦ ij (Fin.castSucc k))).trans
        (singleScatterEquiv Φ ΔP ΔX (t (Fin.last n)) (ij (Fin.last n)).1 (ij (Fin.last n)).2) :=
  Equiv.ext fun _ ↦ rfl

/-- Under `IsVolumePreservingFlow Φ`, `scatteredFlowEquiv Φ ΔP ΔX T t ij` preserves `volume`. -/
theorem measurePreserving_scatteredFlowEquiv {n : ℕ} {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX T : ℝ)
    (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    MeasurePreserving (scatteredFlowEquiv Φ ΔP ΔX T t ij) volume volume := by
  induction n with
  | zero => rw [scatteredFlowEquiv_zero]; exact measurePreserving_flowEquiv hΦ 0 T
  | succ k ih =>
    rw [scatteredFlowEquiv_succ]
    exact (measurePreserving_singleScatterEquiv hΦ ΔP ΔX
      (t (Fin.last k)) (ij (Fin.last k)).1 (ij (Fin.last k)).2).comp
      (ih (fun i ↦ t (Fin.castSucc i)) (fun i ↦ ij (Fin.castSucc i)))

/-- Under `IsVolumePreservingFlow Φ`, `(scatteredFlowEquiv ...).symm` preserves `volume`. -/
theorem measurePreserving_scatteredFlowEquiv_symm {n : ℕ} {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX T : ℝ)
    (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    MeasurePreserving (scatteredFlowEquiv Φ ΔP ΔX T t ij).symm volume volume := by
  induction n with
  | zero => rw [scatteredFlowEquiv_zero]; exact measurePreserving_flowEquiv_symm hΦ 0 T
  | succ k ih =>
    rw [scatteredFlowEquiv_succ]
    exact (ih (fun i ↦ t (Fin.castSucc i)) (fun i ↦ ij (Fin.castSucc i))).comp
      (measurePreserving_singleScatterEquiv_symm hΦ ΔP ΔX
        (t (Fin.last k)) (ij (Fin.last k)).1 (ij (Fin.last k)).2)

private def scatteredFlowMeasurableEquiv {n : ℕ} {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX T : ℝ)
    (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ᵐ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) where
  toEquiv := scatteredFlowEquiv Φ ΔP ΔX T t ij
  measurable_toFun := (measurePreserving_scatteredFlowEquiv hΦ ΔP ΔX T t ij).measurable
  measurable_invFun := (measurePreserving_scatteredFlowEquiv_symm hΦ ΔP ΔX T t ij).measurable

/-- Change-of-variables formula for phase-space integrals under `scatteredFlowEquiv`. -/
theorem integral_comp_scatteredFlowEquiv {n : ℕ} {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX T : ℝ)
    (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ))
    (g : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) :
    (∫ z, g (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) = ∫ z, g z :=
  (measurePreserving_scatteredFlowEquiv hΦ ΔP ΔX T t ij).integral_comp
    (scatteredFlowMeasurableEquiv hΦ ΔP ΔX T t ij).measurableEmbedding g

/-- Change-of-variables formula for phase-space integrals under `(scatteredFlowEquiv ...).symm`. -/
theorem integral_comp_scatteredFlowEquiv_symm {n : ℕ} {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX T : ℝ)
    (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ))
    (g : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) :
    (∫ z, g ((scatteredFlowEquiv Φ ΔP ΔX T t ij).symm z)) = ∫ z, g z :=
  (measurePreserving_scatteredFlowEquiv_symm hΦ ΔP ΔX T t ij).integral_comp
    (scatteredFlowMeasurableEquiv hΦ ΔP ΔX T t ij).symm.measurableEmbedding g

/-- For antitone `t : Fin n → ℝ` and `∀ k, t' ≤ t k`, `bwScatteredTrajectory` equals `Φ.flow t' 0`
applied to `scatteredFlowEquiv Φ ΔP ΔX T t ij z`. -/
theorem bwScatteredTrajectory_eq_flow_scatteredFlowEquiv {n : ℕ}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    {t : Fin n → ℝ} (ht : Antitone t) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ))
    {t' : ℝ} (ht' : ∀ k : Fin n, t' ≤ t k) :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij t' =
      Φ.flow t' 0 (scatteredFlowEquiv Φ ΔP ΔX T t ij z) := by
  induction n generalizing t' with
  | zero => simp [bwScatteredTrajectory_zero, bwFlow_def, Φ.flow_trans]
  | succ k ih =>
    rw [bwScatteredTrajectory_succ_of_le Φ ΔP ΔX T z t ij (ht' (Fin.last k))]
    have ht_prev : Antitone (fun i : Fin k ↦ t (Fin.castSucc i)) :=
      fun _ _ hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij)
    rw [ih ht_prev (fun i ↦ ij (Fin.castSucc i)) fun i ↦ ht (Fin.le_last (Fin.castSucc i))]
    simp only [bwFlow_def, scatteredFlowEquiv_succ, Equiv.trans_apply,
      singleScatterEquiv_apply, phaseShiftEquiv_apply, Φ.flow_trans]

/-- When `Antitone t` and `∀ k, 0 ≤ t k`, `bwScatteredTrajectory` at `0` equals
`scatteredFlowEquiv Φ ΔP ΔX T t ij z`. -/
theorem bwScatteredTrajectory_zero_eq_scatteredFlowEquiv_of_antitone {n : ℕ}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t : Fin n → ℝ}
    (ht : Antitone t) (ht0 : ∀ k, 0 ≤ t k) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij 0 = scatteredFlowEquiv Φ ΔP ΔX T t ij z := by
  rw [bwScatteredTrajectory_eq_flow_scatteredFlowEquiv Φ ΔP ΔX T z ht ij ht0, Φ.flow_self]

/-- When `StrictAnti t` and `∀ k, 0 ≤ t k`, `scatteredFlowEquiv` sends `(p, x)` at `T` to
`bwScatteredTrajectory Φ ΔP ΔX T z t ij 0`. -/
theorem bwScatteredTrajectory_zero_eq_scatteredFlowEquiv {n : ℕ}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t : Fin n → ℝ}
    (ht : StrictAnti t) (ht0 : ∀ k, 0 ≤ t k) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij 0 = scatteredFlowEquiv Φ ΔP ΔX T t ij z :=
  bwScatteredTrajectory_zero_eq_scatteredFlowEquiv_of_antitone Φ ΔP ΔX T z ht.antitone ht0 ij

/-- For `StrictMono s` and `∀ k, s k < t'`, `fwScatteredTrajectory` equals `Φ.flow t' 0` applied to
`fwScatterChainEquiv Φ ΔP ΔX s pq z₀`. -/
theorem fwScatteredTrajectory_eq_flow_fwScatterChainEquiv {n : ℕ}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ) (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {s : Fin n → ℝ}
    (hs : StrictMono s) (pq : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) {t' : ℝ} (ht' : ∀ k, s k < t') :
    fwScatteredTrajectory Φ ΔP ΔX z₀ s pq t' =
      Φ.flow t' 0 (fwScatterChainEquiv Φ ΔP ΔX s pq z₀) := by
  induction n generalizing t' with
  | zero => simp [fwScatteredTrajectory_zero, fwFlow_def, fwScatterChainEquiv]
  | succ k ih =>
    rw [fwScatteredTrajectory_succ_of_gt Φ ΔP ΔX z₀ s pq (ht' (Fin.last k))]
    have hs_prev : StrictMono (fun i : Fin k ↦ s (Fin.castSucc i)) :=
      fun _ _ hij ↦ hs (Fin.castSucc_lt_castSucc_iff.mpr hij)
    rw [ih hs_prev (fun i ↦ pq (Fin.castSucc i)) fun i ↦ hs (Fin.castSucc_lt_last i)]
    change fwFlow Φ t'
      (phaseShift1D (-ΔP) (Φ.flow (s (Fin.last k)) 0 _).1 (pq (Fin.last k)).1)
      (phaseShift1D (-ΔX) (Φ.flow (s (Fin.last k)) 0 _).2 (pq (Fin.last k)).2) (s (Fin.last k)) =
      Φ.flow t' 0 ((singleScatterEquiv Φ ΔP ΔX (s (Fin.last k))
        (pq (Fin.last k)).1 (pq (Fin.last k)).2).symm _)
    simp only [fwFlow_def, singleScatterEquiv_symm_apply, phaseShiftEquiv_symm_apply, Φ.flow_trans]

/-- Exact backward–forward scattered trajectory inversion at horizon `T` when `StrictAnti t` and
`∀ k, t k < T`. -/
theorem fwScatteredTrajectory_horizon_eq_scatteredFlowEquiv_symm {n : ℕ}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ) (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t : Fin n → ℝ}
    (ht : StrictAnti t) (hT : ∀ k, t k < T) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    fwScatteredTrajectory Φ ΔP ΔX z₀ (fun k ↦ t (Fin.rev k)) (fun k ↦ ij (Fin.rev k)) T =
      (scatteredFlowEquiv Φ ΔP ΔX T t ij).symm z₀ := by
  have hs : StrictMono (fun k : Fin n ↦ t (Fin.rev k)) :=
    fun _ _ hij ↦ ht (Fin.rev_lt_rev.mpr hij)
  rw [fwScatteredTrajectory_eq_flow_fwScatterChainEquiv Φ ΔP ΔX z₀ hs
    (fun k ↦ ij (Fin.rev k)) fun k ↦ hT (Fin.rev k),
    scatteredFlowEquiv_def, Equiv.symm_trans_apply, bwScatterChainEquiv_symm,
    Φ.flowEquiv_symm_apply]

/-- Direct equivalence between `bwScatteredTrajectory Φ ΔP ΔX T z t ij 0 = z₀` and
`z = fwScatteredTrajectory Φ ΔP ΔX z₀ (t ∘ Fin.rev) (ij ∘ Fin.rev) T`
when `0 ≤ t_n < … < t_1 < T`. -/
theorem bwScatteredTrajectory_zero_eq_iff_eq_fwScatteredTrajectory_horizon {n : ℕ}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ) (z z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t : Fin n → ℝ}
    (ht : StrictAnti t) (ht0 : ∀ k, 0 ≤ t k) (hT : ∀ k, t k < T)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    bwScatteredTrajectory Φ ΔP ΔX T z t ij 0 = z₀ ↔
      z = fwScatteredTrajectory Φ ΔP ΔX z₀ (fun k ↦ t (Fin.rev k)) (fun k ↦ ij (Fin.rev k)) T := by
  rw [bwScatteredTrajectory_zero_eq_scatteredFlowEquiv Φ ΔP ΔX T z ht ht0 ij,
    fwScatteredTrajectory_horizon_eq_scatteredFlowEquiv_symm Φ ΔP ΔX T z₀ ht hT ij]
  exact (Equiv.eq_symm_apply (scatteredFlowEquiv Φ ΔP ΔX T t ij)).symm

end ForwardScatteredTrajectories

end Papers.arxiv_2310_08376
