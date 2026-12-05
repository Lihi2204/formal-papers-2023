module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chami Kariyapperuma, Kushani De Silva,
   "Bilingualism beyond a transitional state and its societal stability", arXiv:2306.09041
   (v1), https://arxiv.org/abs/2306.09041v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09041.PhasePortrait

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete Coexistence Trajectory Witnesses for Figs. 2 and 4–7 ($\alpha - \beta < 1$)

This module exhibits concrete trajectory-inhabited global coexistence witnesses for the
parameter regimes and initial conditions of Sections 4.1–4.3 of C. Kariyapperuma and
K. De Silva, *Bilingualism beyond a transitional state and its societal stability*
(`arXiv:2306.09041v1`):

- `Papers.arxiv_2306_09041.coexistence_global_witness_fig2`: Fig. 2 (,
  $\alpha - \beta = -2.5$), converging to `eqE7 coexistenceWitnessParams ∈ openSimplex`.
- `Papers.arxiv_2306_09041.coexistence_global_witness_fig4`: Fig. 4 (,
  $\alpha - \beta = 0.9$), converging to `eqE7 p ≠ eqE6 p`.
- `Papers.arxiv_2306_09041.coexistence_global_witness_fig5`: Fig. 5 (,
  $\alpha - \beta = 0.9$), converging to `eqE7 p` (not `eqE4 m₁`) while `eqE7 p 2 < 10⁻³`.
- `Papers.arxiv_2306_09041.coexistence_global_witness_fig6`: Fig. 6 (,
  $\alpha - \beta = 0.9999$), converging to `eqE7 p ∈ openSimplex` (not `eqE4 m₁`).
- `Papers.arxiv_2306_09041.coexistence_global_witness_fig7`: Fig. 7 (,
  $\alpha - \beta = 0.9999$), converging to `eqE7 p ∈ openSimplex` (not `eqE3`).

## Source correspondence

- `LD_preprint.tex` (`arXiv:2306.09041v1`), Sections 4.1–4.3.
-/

public section

namespace Papers.arxiv_2306_09041

open Filter Set
open scoped Topology

section CoexistenceWitnesses

/-- Trajectory-inhabited coexistence witness for `coexistenceWitnessParams` ($s_{M_1} = 0.3,
s_{M_2} = 0.7, s_B = 0.1, \alpha = 1.1, \beta = 3.6$, $\alpha - \beta = -2.5 < 1$) with initial
condition `(0.5, 0.3, 0.2)`: exhibits the unique global forward trajectory converging to
`eqE7 coexistenceWitnessParams ∈ openSimplex`. -/
theorem coexistence_global_witness_fig2 :
    let p := coexistenceWitnessParams
    let x₀ : Fin 3 → ℝ := ![1 / 2, 3 / 10, 1 / 5]
    p.alpha - p.beta = -5 / 2 ∧
      eqE7 p ∈ openSimplex ∧
      ∃ x : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol (vecField p) univ x₀ x ∧
        (∀ t ≥ 0, x t ∈ openSimplex) ∧
        Tendsto x atTop (𝓝 (eqE7 p)) ∧
        ∀ y : ℝ → Fin 3 → ℝ,
          ODE.IsGlobalForwardODESol (vecField p) univ x₀ y → EqOn y x (Ici 0) := by
  intro p x₀
  have hαβ : p.alpha - p.beta = -5 / 2 := by
    dsimp only [p, coexistenceWitnessParams_alpha, coexistenceWitnessParams_beta]
    norm_num
  have hx₀ : x₀ ∈ openSimplex := by
    simp only [x₀, mem_openSimplex_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  exact ⟨hαβ, eqE7_mem_openSimplex p, exists_globalSol_tendsto_eqE7_of_lt (by linarith) hx₀⟩

/-- Trajectory-inhabited coexistence witness for `sM1 = 0.3, sM2 = 0.7, sB = 0.6, α = 2,
β = 1.1` (`α - β = 0.9 < 1`) with initial condition `(0.6, 0.25, 0.15)`: exhibits the global
forward trajectory converging to `eqE7 p ≠ eqE6 p`. -/
theorem coexistence_global_witness_fig4 :
    let p := simulationParams (3 / 5) 2 (11 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let x₀ : Fin 3 → ℝ := ![3 / 5, 1 / 4, 3 / 20]
    p.alpha - p.beta = 9 / 10 ∧
      eqE7 p ≠ eqE6 p ∧
      ∃ x : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol (vecField p) univ x₀ x ∧
        Tendsto x atTop (𝓝 (eqE7 p)) ∧
        ∀ y : ℝ → Fin 3 → ℝ, ODE.IsGlobalForwardODESol (vecField p) univ x₀ y →
          Tendsto y atTop (𝓝 (eqE7 p)) := by
  intro p x₀
  have hαβ : p.alpha - p.beta = 9 / 10 := by
    dsimp only [p, simulationParams_alpha, simulationParams_beta]; norm_num
  have hx₀ : x₀ ∈ openSimplex := by
    simp only [x₀, mem_openSimplex_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hne : eqE7 p ≠ eqE6 p := by
    intro h
    have h0 : eqE7 p 0 = eqE6 p 0 := congrFun h 0
    have hpos := (mem_openSimplex_iff.mp (eqE7_mem_openSimplex p)).1
    have hz : eqE6 p 0 = 0 := by simp [eqE6_def]
    linarith
  obtain ⟨x, hx, _, hlim, _⟩ := exists_globalSol_tendsto_eqE7_of_lt (by linarith) hx₀
  exact ⟨hαβ, hne, x, hx, hlim, fun y hy ↦ tendsto_eqE7_of_lt (by linarith) hx₀ hy⟩

/-- Trajectory-inhabited coexistence witness for `sM1 = 0.3, sM2 = 0.7, sB = 0.1, α = 2,
β = 1.1` (`α - β = 0.9 < 1`) with initial condition `(0.5, 0.1, 0.4)`: exhibits the global
forward trajectory converging to `eqE7 p` (not to `eqE4 m₁`) while showing `eqE7 p 2 < 10⁻³`. -/
theorem coexistence_global_witness_fig5 :
    let p := simulationParams (1 / 10) 2 (11 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let x₀ : Fin 3 → ℝ := ![1 / 2, 1 / 10, 2 / 5]
    p.alpha - p.beta = 9 / 10 ∧
      eqE7 p 2 < 1 / 1000 ∧
      (∀ m₁ : ℝ, eqE7 p ≠ eqE4 m₁) ∧
      ∃ x : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol (vecField p) univ x₀ x ∧
        Tendsto x atTop (𝓝 (eqE7 p)) ∧
        ∀ x₁ ∈ openSimplex, ∀ y : ℝ → Fin 3 → ℝ,
          ODE.IsGlobalForwardODESol (vecField p) univ x₁ y →
          Tendsto y atTop (𝓝 (eqE7 p)) := by
  intro p x₀
  have hαβ : p.alpha - p.beta = 9 / 10 := by
    dsimp only [p, simulationParams_alpha, simulationParams_beta]; norm_num
  have hδ : deltaExp p = 10 := by
    dsimp only [p, deltaExp_def, simulationParams_alpha, simulationParams_beta]; norm_num
  have hr2 : (p.sM2 / p.sB) ^ deltaExp p = (7 : ℝ) ^ (10 : ℕ) := by
    rw [hδ]; dsimp only [p, simulationParams_sM2, simulationParams_sB]
    have h7 : (7 / 10 : ℝ) / (1 / 10) = 7 := by norm_num
    rw [h7]; exact Real.rpow_natCast 7 10
  have hb_lt : eqE7 p 2 < 1 / 1000 := by
    have hr1_pos : 0 < (p.sM1 / p.sB) ^ deltaExp p :=
      Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
    simp only [eqE7_def, Matrix.cons_val]
    rw [hr2]
    have hd : (1000 : ℝ) < 1 + (p.sM1 / p.sB) ^ deltaExp p + (7 : ℝ) ^ (10 : ℕ) := by
      have : (1000 : ℝ) < (7 : ℝ) ^ (10 : ℕ) := by norm_num
      linarith
    exact div_lt_div_of_pos_left one_pos (by norm_num) hd
  have hne4 : ∀ m₁ : ℝ, eqE7 p ≠ eqE4 m₁ := fun m₁ h ↦ by
    have h2 : eqE7 p 2 = eqE4 m₁ 2 := congrFun h 2
    have hpos := (mem_openSimplex_iff.mp (eqE7_mem_openSimplex p)).2.2.1
    simp only [eqE4_two] at h2
    linarith
  have hx₀ : x₀ ∈ openSimplex := by
    simp only [x₀, mem_openSimplex_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  obtain ⟨x, hx, _, hlim, _⟩ := exists_globalSol_tendsto_eqE7_of_lt (by linarith) hx₀
  exact ⟨hαβ, hb_lt, hne4, x, hx, hlim, fun x₁ hx₁ y hy ↦ tendsto_eqE7_of_lt (by linarith) hx₁ hy⟩

/-- Trajectory-inhabited coexistence witness for `sM1 = 0.3, sM2 = 0.7, sB = 0.5, α = 2.0999,
β = 1.1` (`α - β = 0.9999 < 1`) with initial condition `(0.8, 0.15, 0.05)`: exhibits the global
forward trajectory converging to `eqE7 p ∈ openSimplex` (not to `eqE4 m₁`). -/
theorem coexistence_global_witness_fig6 :
    let p := simulationParams (1 / 2) (20999 / 10000) (11 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let x₀ : Fin 3 → ℝ := ![4 / 5, 3 / 20, 1 / 20]
    p.alpha - p.beta = 9999 / 10000 ∧
      eqE7 p ∈ openSimplex ∧
      (∀ m₁ : ℝ, eqE7 p ≠ eqE4 m₁) ∧
      ∃ x : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol (vecField p) univ x₀ x ∧
        Tendsto x atTop (𝓝 (eqE7 p)) ∧
        ∀ x₁ ∈ openSimplex, ∀ y : ℝ → Fin 3 → ℝ,
          ODE.IsGlobalForwardODESol (vecField p) univ x₁ y →
          Tendsto y atTop (𝓝 (eqE7 p)) := by
  intro p x₀
  have hαβ : p.alpha - p.beta = 9999 / 10000 := by
    dsimp only [p, simulationParams_alpha, simulationParams_beta]; norm_num
  have hne4 : ∀ m₁ : ℝ, eqE7 p ≠ eqE4 m₁ := fun m₁ h ↦ by
    have h2 : eqE7 p 2 = eqE4 m₁ 2 := congrFun h 2
    have hpos := (mem_openSimplex_iff.mp (eqE7_mem_openSimplex p)).2.2.1
    simp only [eqE4_two] at h2
    linarith
  have hx₀ : x₀ ∈ openSimplex := by
    simp only [x₀, mem_openSimplex_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  obtain ⟨x, hx, _, hlim, _⟩ := exists_globalSol_tendsto_eqE7_of_lt (by linarith) hx₀
  exact ⟨hαβ, eqE7_mem_openSimplex p, hne4, x, hx, hlim,
    fun x₁ hx₁ y hy ↦ tendsto_eqE7_of_lt (by linarith) hx₁ hy⟩

/-- Trajectory-inhabited coexistence witness for `sM1 = 0.3, sM2 = 0.7, sB = 0.9, α = 2.0999,
β = 1.1` (`α - β = 0.9999 < 1`) with initial condition `(0.45, 0.45, 0.1)`: exhibits the global
forward trajectory converging to `eqE7 p ∈ openSimplex` (not to `eqE3`). -/
theorem coexistence_global_witness_fig7 :
    let p := simulationParams (9 / 10) (20999 / 10000) (11 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let x₀ : Fin 3 → ℝ := ![9 / 20, 9 / 20, 1 / 10]
    p.alpha - p.beta = 9999 / 10000 ∧
      eqE7 p ∈ openSimplex ∧
      eqE7 p ≠ eqE3 ∧
      ∃ x : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol (vecField p) univ x₀ x ∧
        Tendsto x atTop (𝓝 (eqE7 p)) := by
  intro p x₀
  have hαβ : p.alpha - p.beta = 9999 / 10000 := by
    dsimp only [p, simulationParams_alpha, simulationParams_beta]; norm_num
  have hne3 : eqE7 p ≠ eqE3 := fun h ↦ by
    have h0 : eqE7 p 0 = eqE3 0 := congrFun h 0
    have hpos := (mem_openSimplex_iff.mp (eqE7_mem_openSimplex p)).1
    simp only [eqE3_zero] at h0
    linarith
  have hx₀ : x₀ ∈ openSimplex := by
    simp only [x₀, mem_openSimplex_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  obtain ⟨x, hx, _, hlim, _⟩ := exists_globalSol_tendsto_eqE7_of_lt (by linarith) hx₀
  exact ⟨hαβ, eqE7_mem_openSimplex p, hne3, x, hx, hlim⟩

end CoexistenceWitnesses

end Papers.arxiv_2306_09041
