module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Humberto C. F. Lemos, Emmanuel Pereira,
   "Heat Current Properties of a Rotor Chain Type Model with Next-Nearest-Neighbor
   Interactions", arXiv:2309.03328 (v1), https://arxiv.org/abs/2309.03328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03328.Model
public import Papers.arxiv_2309_03328.FluxComputation
public import Papers.arxiv_2309_03328.FluxCancellation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Results, NESS Kirchhoff Balance, and Counterexamples (Section 3 & Eq. (29))

This module formalizes the analytical results of Section 3 of `arXiv:2309.03328v1` strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with formal
disproofs of printed errors in the paper:

1. **Coupling definitions and Kirchhoff cut-flux / NESS balance**:
   `nnCoupling`, `nnnCoupling` (`\label{eq:lambdaNNN}`, Eq. (40)), `homogThermalConductivity`
   (Eq. (37) corrected with `κ⁴`), `cutFlux`, and `nessInwardOutwardBalance`.
2. **Eq. (29) `κ`-scaling disproof (`not_bdryFluxStationary_eq29`)**:
   refutes the paper's printed Eq. (29) formula (`eq:Ftdone`, which has `1 / (8 * ζ * m * κ)` and
   unscaled `C` inside `exp`) against `bdryFluxStationary` on a concrete `N = 2` chain.
3. **Section 3.1 (NN homogeneous and almost-homogeneous chains)**:
   `fluxTotalLim_homog_nn` (Eq. (36) corrected), `homog_nn_telescoping_fourier` (Eq. (37) &
   Fourier law), `exists_homog_nn_linear_profile`, `fluxTotalLim_almostHomog_nn` (Eq. (38)
   corrected), `almostHomog_nn_telescoping` (Eq. (39) corrected), and
   `not_homog_nn_missing_kappa4_eq36`.
4. **Section 3.2 (NNN rotor chain analytical results)**:
   `fluxBoundaryLim_almostHomog_nnn_bulk` (Eq. (41) corrected with `κ⁴`),
   `fluxTotalLim_almostHomog_nnn` and `fluxTotalLim_almostHomog_nnn_penultimate` (Eq. (42)
   corrected with `κ⁴`), `fluxTotalLim_almostHomog_nnn_even_nu` (`c_{λν} = 0`),
   `fluxTotalLim_almostHomog_nnn_ge_nn` and `fluxTotalLim_almostHomog_nnn_gt_nn`,
   `not_fluxNNN_missing_kappa4_eq42`, `cutFlux_eq_const_of_ness`,
   `almostHomog_nnn_sum_fluxTotalLim`, and `not_fluxTotalLim_const_under_ness_nnn`.
-/

namespace Papers.arxiv_2309_03328

open Finset

public section

noncomputable section

/-! ### 1. Coupling Definitions and Kirchhoff Cut-Flux / NESS Balance -/

section Definitions

/-- Homogeneous nearest-neighbor (NN) interparticle coupling matrix `λ_{j,l}`. -/
def nnCoupling {N : ℕ} (lam : ℝ) (j l : Fin N) : ℝ :=
  if Int.natAbs ((j : ℤ) - l) = 1 then lam else 0

theorem nnCoupling_def {N : ℕ} : (@nnCoupling N) =
    fun (lam : ℝ) (j l : Fin N) ↦ if Int.natAbs ((j : ℤ) - l) = 1 then lam else 0 := by rfl

@[simp] theorem nnCoupling_apply {N : ℕ} (lam : ℝ) (j l : Fin N) :
    nnCoupling lam j l = if Int.natAbs ((j : ℤ) - l) = 1 then lam else 0 := by rfl

/-- Symmetry of the NN coupling matrix `nnCoupling`. -/
theorem nnCoupling_symm {N : ℕ} (lam : ℝ) (j l : Fin N) :
    nnCoupling lam j l = nnCoupling lam l j := by
  simp only [nnCoupling_apply]
  rw [show (j : ℤ) - l = -((l : ℤ) - j) by ring, Int.natAbs_neg]

/-- Next-nearest-neighbor (NNN) interparticle coupling matrix `λ_{j,l}`
(Eq. `\label{eq:lambdaNNN}`). -/
def nnnCoupling {N : ℕ} (lam ν : ℝ) (j l : Fin N) : ℝ :=
  if Int.natAbs ((j : ℤ) - l) = 1 then lam
  else if Int.natAbs ((j : ℤ) - l) = 2 then ν else 0

theorem nnnCoupling_def {N : ℕ} : (@nnnCoupling N) = fun (lam ν : ℝ) (j l : Fin N) ↦
    if Int.natAbs ((j : ℤ) - l) = 1 then lam
    else if Int.natAbs ((j : ℤ) - l) = 2 then ν else 0 := by rfl

@[simp] theorem nnnCoupling_apply {N : ℕ} (lam ν : ℝ) (j l : Fin N) :
    nnnCoupling lam ν j l =
      if Int.natAbs ((j : ℤ) - l) = 1 then lam
      else if Int.natAbs ((j : ℤ) - l) = 2 then ν else 0 := by rfl

/-- Symmetry of the NNN coupling matrix `nnnCoupling`. -/
theorem nnnCoupling_symm {N : ℕ} (lam ν : ℝ) (j l : Fin N) :
    nnnCoupling lam ν j l = nnnCoupling lam ν l j := by
  simp only [nnnCoupling_apply]
  rw [show (j : ℤ) - l = -((l : ℤ) - j) by ring, Int.natAbs_neg]

/-- Setting `ν = 0` in `nnnCoupling` recovers `nnCoupling`. -/
theorem nnnCoupling_zero_eq_nnCoupling {N : ℕ} (lam : ℝ) :
    nnnCoupling (N := N) lam 0 = nnCoupling lam := by
  ext j l
  simp only [nnnCoupling_apply, nnCoupling_apply, ite_self]

/-- Homogeneous NN thermal conductivity `κ_th = λ² κ⁴ / (2 ζ₀ m₀ M₀)` (Eq. (37) corrected with
`κ⁴`). -/
def homogThermalConductivity (lam κ ζ₀ m₀ M₀ : ℝ) : ℝ :=
  lam ^ 2 * κ ^ 4 / (2 * ζ₀ * m₀ * M₀)

theorem homogThermalConductivity_def :
    homogThermalConductivity = fun lam κ ζ₀ m₀ M₀ ↦ lam ^ 2 * κ ^ 4 / (2 * ζ₀ * m₀ * M₀) := by
  rfl

@[simp] theorem homogThermalConductivity_apply (lam κ ζ₀ m₀ M₀ : ℝ) :
    homogThermalConductivity lam κ ζ₀ m₀ M₀ = lam ^ 2 * κ ^ 4 / (2 * ζ₀ * m₀ * M₀) := by rfl

/-- Total Kirchhoff cut-flux across the cut `(≤ α | > α)` in the low-temperature limit. -/
def cutFlux {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (α : Fin N) : ℝ :=
  ∑ l ∈ Finset.univ.filter (· ≤ α), ∑ β ∈ Finset.univ.filter (α < ·),
    pairConductance m M ζ lam κ l β * (T l - T β)

theorem cutFlux_def {N : ℕ} : (@cutFlux N) = fun m M ζ T lam κ α ↦
    ∑ l ∈ Finset.univ.filter (· ≤ α), ∑ β ∈ Finset.univ.filter (α < ·),
      pairConductance m M ζ lam κ l β * (T l - T β) := by rfl

@[simp] theorem cutFlux_apply {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (κ : ℝ)
    (α : Fin N) : cutFlux m M ζ T lam κ α =
    ∑ l ∈ Finset.univ.filter (· ≤ α), ∑ β ∈ Finset.univ.filter (α < ·),
      pairConductance m M ζ lam κ l β * (T l - T β) := by rfl

/-- Self-consistent NESS inward-outward energy balance at every bulk site `0 < j < N - 1`. -/
def nessInwardOutwardBalance {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) : Prop :=
  ∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
    ∑ l ∈ Finset.univ.erase j, pairConductance m M ζ lam κ j l * (T l - T j) = 0

theorem nessInwardOutwardBalance_def {N : ℕ} : (@nessInwardOutwardBalance N) =
    fun m M ζ T lam κ ↦ ∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
      ∑ l ∈ Finset.univ.erase j, pairConductance m M ζ lam κ j l * (T l - T j) = 0 := by rfl

@[simp] theorem nessInwardOutwardBalance_iff {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) :
    nessInwardOutwardBalance m M ζ T lam κ ↔
      ∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
        ∑ l ∈ Finset.univ.erase j, pairConductance m M ζ lam κ j l * (T l - T j) = 0 := by rfl

end Definitions

/-! ### 2. Eq. (29) `κ`-Scaling Disproof -/

section Eq29Disproof

/-- Literal printed RHS of Eq. (29) (`\label{eq:Ftdone}`), which omits `κ²` inside the
exponentials and places `κ` in the denominator `8 ζ m κ` instead of `κ² / (8 ζ m)`. -/
def bdryFluxEq29Printed {N : ℕ} (m M ζ T : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (κ : ℝ) (α : Fin N) : ℝ :=
  let C := stationaryCov m M T
  ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase α,
    (lam α β * lam α l / (8 * ζ α * m α * κ)) *
      Real.exp (-(C (Sum.inl β) (Sum.inl β) + C (Sum.inl l) (Sum.inl l)) / 2) *
      (Real.exp (-(C (Sum.inl β) (Sum.inl l) + 2 * C (Sum.inl α) (Sum.inl α))) -
        Real.exp (C (Sum.inl β) (Sum.inl l))) +
  ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase β,
    (lam α β * lam β l / (8 * ζ β * m β * κ)) *
      Real.exp (-(C (Sum.inl α) (Sum.inl α) + C (Sum.inl l) (Sum.inl l)) / 2) *
      (Real.exp (C (Sum.inl α) (Sum.inl l)) -
        Real.exp (-(C (Sum.inl α) (Sum.inl l) + 2 * C (Sum.inl β) (Sum.inl β))))

theorem bdryFluxEq29Printed_def {N : ℕ} : (@bdryFluxEq29Printed N) = fun m M ζ T lam κ α ↦
    let C := stationaryCov m M T
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase α,
      (lam α β * lam α l / (8 * ζ α * m α * κ)) *
        Real.exp (-(C (Sum.inl β) (Sum.inl β) + C (Sum.inl l) (Sum.inl l)) / 2) *
        (Real.exp (-(C (Sum.inl β) (Sum.inl l) + 2 * C (Sum.inl α) (Sum.inl α))) -
          Real.exp (C (Sum.inl β) (Sum.inl l))) +
    ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase β,
      (lam α β * lam β l / (8 * ζ β * m β * κ)) *
        Real.exp (-(C (Sum.inl α) (Sum.inl α) + C (Sum.inl l) (Sum.inl l)) / 2) *
        (Real.exp (C (Sum.inl α) (Sum.inl l)) -
          Real.exp (-(C (Sum.inl α) (Sum.inl l) + 2 * C (Sum.inl β) (Sum.inl β)))) := by rfl

@[simp] theorem bdryFluxEq29Printed_apply {N : ℕ} (m M ζ T : Fin N → ℝ)
    (lam : Fin N → Fin N → ℝ) (κ : ℝ) (α : Fin N) :
    bdryFluxEq29Printed m M ζ T lam κ α =
      let C := stationaryCov m M T
      ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase α,
        (lam α β * lam α l / (8 * ζ α * m α * κ)) *
          Real.exp (-(C (Sum.inl β) (Sum.inl β) + C (Sum.inl l) (Sum.inl l)) / 2) *
          (Real.exp (-(C (Sum.inl β) (Sum.inl l) + 2 * C (Sum.inl α) (Sum.inl α))) -
            Real.exp (C (Sum.inl β) (Sum.inl l))) +
      ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ Finset.univ.erase β,
        (lam α β * lam β l / (8 * ζ β * m β * κ)) *
          Real.exp (-(C (Sum.inl α) (Sum.inl α) + C (Sum.inl l) (Sum.inl l)) / 2) *
          (Real.exp (C (Sum.inl α) (Sum.inl l)) -
            Real.exp (-(C (Sum.inl α) (Sum.inl l) + 2 * C (Sum.inl β) (Sum.inl β)))) := by rfl

/-- Disproof of the printed Eq. (29) formula (`eq:Ftdone`) against `bdryFluxStationary` under
both sign conventions on a concrete non-degenerate `N = 2` chain with `κ = 2`. -/
theorem not_bdryFluxStationary_eq29 :
    ∃ (m M ζ T : Fin 2 → ℝ) (lam : Fin 2 → Fin 2 → ℝ) (κ : ℝ) (α : Fin 2),
      (∀ j, 0 < m j) ∧ (∀ j, 0 < M j) ∧ (∀ j, 0 < ζ j) ∧ (∀ j, 0 < T j) ∧
      (∀ j l, lam j l = lam l j) ∧ 0 < κ ∧
      bdryFluxEq29Printed m M ζ T lam κ α ≠ bdryFluxStationary m M ζ T lam κ α ∧
      -bdryFluxEq29Printed m M ζ T lam κ α ≠ bdryFluxStationary m M ζ T lam κ α := by
  let m : Fin 2 → ℝ := ![1, 2]
  let M : Fin 2 → ℝ := ![2, 1]
  let ζ : Fin 2 → ℝ := ![1, 3]
  let T : Fin 2 → ℝ := ![3, 1]
  let lam : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]
  refine ⟨m, M, ζ, T, lam, 2, 0, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · intro j; fin_cases j <;> norm_num [m]
  · intro j; fin_cases j <;> norm_num [M]
  · intro j; fin_cases j <;> norm_num [ζ]
  · intro j; fin_cases j <;> norm_num [T]
  · intro j l; fin_cases j <;> fin_cases l <;> norm_num [lam]
  have hfilt : (Finset.univ.filter ((0 : Fin 2) < ·)) = {1} := by decide
  have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have hst : bdryFluxStationary m M ζ T lam 2 0 = -(5 / 12 : ℝ) * (1 - Real.exp (-20)) := by
    simp only [bdryFluxStationary_apply, hfilt, her0, her1, Finset.sum_singleton, ↓reduceIte]
    norm_num [m, M, ζ, T, lam]
    ring
  have hpr : bdryFluxEq29Printed m M ζ T lam 2 0 = -(5 / 96 : ℝ) * (1 - Real.exp (-5)) := by
    simp only [bdryFluxEq29Printed_apply, hfilt, her0, her1, Finset.sum_singleton,
      stationaryCov_apply, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq]
    norm_num [m, M, ζ, T, lam]
    have hexp1 : Real.exp (-1) * Real.exp (-4) = Real.exp (-5) := by
      rw [← Real.exp_add]; norm_num
    have hexp2 : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]; norm_num
    have hexp3 : Real.exp (-(3 / 2 : ℝ)) * Real.exp (3 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hexp4 : Real.exp (-(3 / 2 : ℝ)) * Real.exp (-(7 / 2 : ℝ)) = Real.exp (-5) := by
      rw [← Real.exp_add]; norm_num
    rw [mul_sub, mul_sub, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
      hexp1, hexp2, hexp3, hexp4]
    ring
  have hexp20_le : Real.exp (-20) ≤ 1 / 21 := by
    have h21 : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
    rw [Real.exp_neg, show (1 / 21 : ℝ) = (21 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr h21
  have hexp5_pos : 0 < Real.exp (-5) := Real.exp_pos _
  have hexp5_lt : Real.exp (-5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp20_pos : 0 < Real.exp (-20) := Real.exp_pos _
  have hexp20_lt : Real.exp (-20) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [hst, hpr]
  constructor <;> linarith

end Eq29Disproof

/-! ### 3. Private Combinatorial & Telescoping Helpers -/

section Helpers

private lemma nnCoupling_eq_zero_of_lt {N : ℕ} (lam : ℝ) {α β : Fin N} (hαβ : α < β)
    (hβ : β.1 ≠ α.1 + 1) : nnCoupling lam α β = 0 := by
  have h1 : Int.natAbs ((α : ℤ) - β) ≠ 1 := by
    have hlt : α.1 < β.1 := hαβ
    omega
  simp [nnCoupling_apply, h1]

private lemma nnnCoupling_eq_zero_of_lt {N : ℕ} (lam ν : ℝ) {α β : Fin N} (hαβ : α < β)
    (hβ1 : β.1 ≠ α.1 + 1) (hβ2 : β.1 ≠ α.1 + 2) : nnnCoupling lam ν α β = 0 := by
  have h1 : Int.natAbs ((α : ℤ) - β) ≠ 1 := by
    have hlt : α.1 < β.1 := hαβ
    omega
  have h2 : Int.natAbs ((α : ℤ) - β) ≠ 2 := by
    have hlt : α.1 < β.1 := hαβ
    omega
  simp [nnnCoupling_apply, h1, h2]

private lemma nnCoupling_succ {N : ℕ} (lam : ℝ) (α : Fin N) (hα : α.1 + 1 < N) :
    nnCoupling lam α ⟨α.1 + 1, hα⟩ = lam := by
  simp [nnCoupling_apply]

private lemma nnnCoupling_succ {N : ℕ} (lam ν : ℝ) (α : Fin N) (hα : α.1 + 1 < N) :
    nnnCoupling lam ν α ⟨α.1 + 1, hα⟩ = lam := by
  simp [nnnCoupling_apply]

private lemma nnnCoupling_succ2 {N : ℕ} (lam ν : ℝ) (α : Fin N) (hα : α.1 + 2 < N) :
    nnnCoupling lam ν α ⟨α.1 + 2, hα⟩ = ν := by
  simp [nnnCoupling_apply]

private lemma sum_fin_sub_succ {N : ℕ} :
    ∀ k : ℕ, (hk : k < N) → (T : Fin N → ℝ) →
      ∑ j : Fin k, (T ⟨j.1, by omega⟩ - T ⟨j.1 + 1, by omega⟩) =
        T ⟨0, by omega⟩ - T ⟨k, hk⟩
  | 0, _, _ => by simp
  | k + 1, hk, T => by
    have ih := sum_fin_sub_succ k (by omega) T
    rw [Fin.sum_univ_castSucc]
    have hcongr :
        (∑ i : Fin k, (T ⟨(i.castSucc : Fin (k + 1)).1, by omega⟩ -
            T ⟨(i.castSucc : Fin (k + 1)).1 + 1, by omega⟩)) =
          ∑ i : Fin k, (T ⟨i.1, by omega⟩ - T ⟨i.1 + 1, by omega⟩) :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    have hlast1 : (⟨(Fin.last k : Fin (k + 1)).1, by omega⟩ : Fin N) = ⟨k, by omega⟩ := rfl
    have hlast2 : (⟨(Fin.last k : Fin (k + 1)).1 + 1, by omega⟩ : Fin N) = ⟨k + 1, hk⟩ := rfl
    rw [hcongr, ih, hlast1, hlast2]
    ring

private lemma sum_filter_lt_eq_fin {N : ℕ} (g : Fin N → ℝ) :
    ∑ α ∈ Finset.univ.filter (fun α : Fin N ↦ α.1 + 1 < N), g α =
      ∑ j : Fin (N - 1), g ⟨j.1, by omega⟩ := by
  refine Finset.sum_bij (fun α hα ↦ ⟨α.1, by
    have := (Finset.mem_filter.mp hα).2; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (N - 1) → ℕ) h)
  · intro j _
    refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, ?_⟩
    ext; rfl
  · intro _ _; rfl

private lemma sum_fin_sub_one_split {N : ℕ} (hN : 2 ≤ N) (g : Fin N → ℝ) :
    ∑ j : Fin (N - 1), g ⟨j.1, by omega⟩ =
      (∑ j : Fin (N - 2), g ⟨j.1, by omega⟩) + g ⟨N - 2, by omega⟩ := by
  have hfin : N - 1 = (N - 2) + 1 := by omega
  let e : Fin ((N - 2) + 1) ≃ Fin (N - 1) := (Fin.castOrderIso hfin).toEquiv.symm
  rw [← Equiv.sum_comp e (fun j ↦ g ⟨j.1, by omega⟩), Fin.sum_univ_castSucc]
  simp [e]

private lemma sum_erase_nnnCoupling {N : ℕ} (lam ν : ℝ) {x : Fin N}
    (hx_lo : 2 ≤ x.1) (hx_hi : x.1 + 2 < N) :
    ∑ l ∈ Finset.univ.erase x, nnnCoupling lam ν x l = 2 * lam + 2 * ν := by
  let l₁ : Fin N := ⟨x.1 - 1, by omega⟩
  let l₂ : Fin N := ⟨x.1 + 1, by omega⟩
  let l₃ : Fin N := ⟨x.1 - 2, by omega⟩
  let l₄ : Fin N := ⟨x.1 + 2, hx_hi⟩
  have hl₁_ne : l₁ ≠ x := by simp [Fin.ext_iff, l₁]; omega
  have hl₂_ne : l₂ ≠ x := by simp [Fin.ext_iff, l₂]
  have hl₂_ne₁ : l₂ ≠ l₁ := by simp [Fin.ext_iff, l₁, l₂]; omega
  have hl₃_ne : l₃ ≠ x := by simp [Fin.ext_iff, l₃]; omega
  have hl₃_ne₁ : l₃ ≠ l₁ := by simp [Fin.ext_iff, l₁, l₃]; omega
  have hl₃_ne₂ : l₃ ≠ l₂ := by simp [Fin.ext_iff, l₂, l₃]; omega
  have hl₄_ne : l₄ ≠ x := by simp [Fin.ext_iff, l₄]
  have hl₄_ne₁ : l₄ ≠ l₁ := by simp [Fin.ext_iff, l₁, l₄]; omega
  have hl₄_ne₂ : l₄ ≠ l₂ := by simp [Fin.ext_iff, l₂, l₄]
  have hl₄_ne₃ : l₄ ≠ l₃ := by simp [Fin.ext_iff, l₃, l₄]; omega
  have hm₁ : l₁ ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hl₁_ne, mem_univ _⟩
  have hm₂ : l₂ ∈ (Finset.univ.erase x).erase l₁ :=
    Finset.mem_erase.mpr ⟨hl₂_ne₁, Finset.mem_erase.mpr ⟨hl₂_ne, mem_univ _⟩⟩
  have hm₃ : l₃ ∈ ((Finset.univ.erase x).erase l₁).erase l₂ :=
    Finset.mem_erase.mpr ⟨hl₃_ne₂,
      Finset.mem_erase.mpr ⟨hl₃_ne₁, Finset.mem_erase.mpr ⟨hl₃_ne, mem_univ _⟩⟩⟩
  have hm₄ : l₄ ∈ (((Finset.univ.erase x).erase l₁).erase l₂).erase l₃ :=
    Finset.mem_erase.mpr ⟨hl₄_ne₃, Finset.mem_erase.mpr ⟨hl₄_ne₂,
      Finset.mem_erase.mpr ⟨hl₄_ne₁, Finset.mem_erase.mpr ⟨hl₄_ne, mem_univ _⟩⟩⟩⟩
  rw [← Finset.add_sum_erase _ _ hm₁, ← Finset.add_sum_erase _ _ hm₂,
    ← Finset.add_sum_erase _ _ hm₃, ← Finset.add_sum_erase _ _ hm₄]
  have hrest :
      ∑ l ∈ ((((Finset.univ.erase x).erase l₁).erase l₂).erase l₃).erase l₄,
        nnnCoupling lam ν x l = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have h4 : l ≠ l₄ := (Finset.mem_erase.mp hl).1
    have h3 : l ≠ l₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    have h2 : l ≠ l₂ :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1
    have h1 : l ≠ l₁ :=
      (Finset.mem_erase.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).2).1
    have hne1 : Int.natAbs ((x : ℤ) - l) ≠ 1 := by
      intro habs
      have hval : l.1 = x.1 - 1 ∨ l.1 = x.1 + 1 := by omega
      rcases hval with hval | hval
      · exact h1 (Fin.ext (by simp [l₁, hval]))
      · exact h2 (Fin.ext (by simp [l₂, hval]))
    have hne2 : Int.natAbs ((x : ℤ) - l) ≠ 2 := by
      intro habs
      have hval : l.1 = x.1 - 2 ∨ l.1 = x.1 + 2 := by omega
      rcases hval with hval | hval
      · exact h3 (Fin.ext (by simp [l₃, hval]))
      · exact h4 (Fin.ext (by simp [l₄, hval]))
    rw [nnnCoupling_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
  have hv₁ : nnnCoupling lam ν x l₁ = lam := by
    have h : Int.natAbs ((x : ℤ) - l₁) = 1 := by simp [l₁]; omega
    rw [nnnCoupling_apply, ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
  have hv₂ : nnnCoupling lam ν x l₂ = lam := nnnCoupling_succ lam ν x (by omega)
  have hv₃ : nnnCoupling lam ν x l₃ = ν := by
    have h1 : Int.natAbs ((x : ℤ) - l₃) ≠ 1 := by simp [l₃]; omega
    have h2 : Int.natAbs ((x : ℤ) - l₃) = 2 := by simp [l₃]; omega
    rw [nnnCoupling_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
  have hv₄ : nnnCoupling lam ν x l₄ = ν := nnnCoupling_succ2 lam ν x hx_hi
  rw [hrest, hv₁, hv₂, hv₃, hv₄]
  ring

private lemma sum_erase_erase_nnnCoupling {N : ℕ} (lam ν : ℝ) {x y : Fin N}
    (hx_lo : 2 ≤ x.1) (hx_hi : x.1 + 2 < N) (hy : y ∈ Finset.univ.erase x) :
    ∑ l ∈ (Finset.univ.erase x).erase y, nnnCoupling lam ν x l =
      (2 * lam + 2 * ν) - nnnCoupling lam ν x y := by
  have h := Finset.add_sum_erase (Finset.univ.erase x) (fun l ↦ nnnCoupling lam ν x l) hy
  rw [sum_erase_nnnCoupling lam ν hx_lo hx_hi] at h
  linarith

end Helpers

/-! ### 4. Section 3.1: Homogeneous & Almost-Homogeneous NN Results -/

section HomogeneousNN

/-- **Eq. (36) corrected with `κ⁴`**: nearest-neighbor total flux in the homogeneous chain. -/
theorem fluxTotalLim_homog_nn {N : ℕ} {m₀ M₀ ζ₀ : ℝ} (T : Fin N → ℝ)
    (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hζ₀ : 0 < ζ₀)
    (lam κ : ℝ) (α : Fin N) (hα : α.1 + 1 < N) :
    fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) T (nnCoupling lam) κ α =
      homogThermalConductivity lam κ ζ₀ m₀ M₀ * (T α - T ⟨α.1 + 1, hα⟩) := by
  rw [fluxTotalLim_eq_of_symm T (fun _ ↦ hm₀) (fun _ ↦ hM₀) (fun _ ↦ hζ₀)
    (nnCoupling_symm lam) κ α]
  let β₁ : Fin N := ⟨α.1 + 1, hα⟩
  have hmem : β₁ ∈ Finset.univ.filter (α < ·) :=
    Finset.mem_filter.mpr ⟨mem_univ _, by simp [Fin.lt_def, β₁]⟩
  rw [Finset.sum_eq_single_of_mem β₁ hmem]
  · rw [pairConductance_eq_of_uniform_mass_pinning (m := fun _ ↦ m₀) (M := fun _ ↦ M₀)
        (ζ := fun _ ↦ ζ₀) (nnCoupling lam) κ (m₀ := m₀) (M₀ := M₀) rfl rfl rfl rfl
        hm₀.ne' hM₀.ne' (by positivity), nnCoupling_succ lam α hα, homogThermalConductivity_apply]
    ring
  · intro β hβ hne
    have hlt : α < β := (Finset.mem_filter.mp hβ).2
    have hβ1 : β.1 ≠ α.1 + 1 := fun h ↦ hne (Fin.ext h)
    rw [pairConductance_apply, nnCoupling_eq_zero_of_lt lam hlt hβ1]
    simp

/-- **Eq. (37) & Fourier law**: telescoping of constant NN homogeneous flux across a chain of
length `N ≥ 2`. -/
theorem homog_nn_telescoping_fourier {N : ℕ} (hN : 2 ≤ N) {m₀ M₀ ζ₀ : ℝ} (T : Fin N → ℝ)
    (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hζ₀ : 0 < ζ₀)
    (lam κ F : ℝ)
    (hF : ∀ α : Fin N, (hα : α.1 + 1 < N) →
      fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) T (nnCoupling lam) κ α = F) :
    ((N : ℝ) - 1) * F =
      homogThermalConductivity lam κ ζ₀ m₀ M₀ * (T ⟨0, by omega⟩ - T ⟨N - 1, by omega⟩) := by
  have hsum : ∑ j : Fin (N - 1),
      fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) T (nnCoupling lam) κ
        ⟨j.1, by omega⟩ = ((N : ℝ) - 1) * F := by
    calc
      ∑ j : Fin (N - 1),
          fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) T (nnCoupling lam) κ
            ⟨j.1, by omega⟩
        = ∑ _j : Fin (N - 1), F :=
            Finset.sum_congr rfl fun j _ ↦ hF ⟨j.1, by omega⟩ (by simp; omega)
      _ = ((N - 1 : ℕ) : ℝ) * F := by simp
      _ = ((N : ℝ) - 1) * F := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hsum]
  have hflux : ∑ j : Fin (N - 1),
      fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) T (nnCoupling lam) κ
        ⟨j.1, by omega⟩ =
      homogThermalConductivity lam κ ζ₀ m₀ M₀ *
        ∑ j : Fin (N - 1), (T ⟨j.1, by omega⟩ - T ⟨j.1 + 1, by omega⟩) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact fluxTotalLim_homog_nn T hm₀ hM₀ hζ₀ lam κ ⟨j.1, by omega⟩ (by simp; omega)
  rw [hflux, sum_fin_sub_succ (N - 1) (by omega) T]

/-- Explicit linear temperature profile solving NESS inward-outward balance and achieving uniform
Fourier flux in the homogeneous NN chain. -/
theorem exists_homog_nn_linear_profile {N : ℕ} (hN : 2 ≤ N) {m₀ M₀ ζ₀ : ℝ}
    (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hζ₀ : 0 < ζ₀) (lam κ T_L T_R : ℝ) :
    let T : Fin N → ℝ := fun j ↦ T_L - (j.1 : ℝ) * (T_L - T_R) / ((N : ℝ) - 1)
    T ⟨0, by omega⟩ = T_L ∧
    T ⟨N - 1, by omega⟩ = T_R ∧
    (∀ (α : Fin N), α.1 + 1 < N →
      fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) T (nnCoupling lam) κ α =
        homogThermalConductivity lam κ ζ₀ m₀ M₀ * (T_L - T_R) / ((N : ℝ) - 1)) ∧
    nessInwardOutwardBalance (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) T (nnCoupling lam) κ := by
  intro T
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hstep (k : ℕ) (hk : k + 1 < N) :
      T ⟨k, by omega⟩ - T ⟨k + 1, hk⟩ = (T_L - T_R) / ((N : ℝ) - 1) := by
    simp only [T, Nat.cast_add, Nat.cast_one]
    field_simp [hN1]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [T]
  · simp only [T, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    field_simp [hN1]
    ring
  · intro α hα
    rw [fluxTotalLim_homog_nn T hm₀ hM₀ hζ₀ lam κ α hα, hstep α.1 hα]
    ring
  · intro j hj_lo hj_hi
    let l₁ : Fin N := ⟨j.1 - 1, by omega⟩
    let l₂ : Fin N := ⟨j.1 + 1, hj_hi⟩
    have hl₁_ne : l₁ ≠ j := by simp [Fin.ext_iff, l₁]; omega
    have hl₂_ne : l₂ ≠ j := by simp [Fin.ext_iff, l₂]
    have hl₂_ne₁ : l₂ ≠ l₁ := by simp [Fin.ext_iff, l₁, l₂]; omega
    have hm₁ : l₁ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hl₁_ne, mem_univ _⟩
    have hm₂ : l₂ ∈ (Finset.univ.erase j).erase l₁ :=
      Finset.mem_erase.mpr ⟨hl₂_ne₁, Finset.mem_erase.mpr ⟨hl₂_ne, mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hm₁, ← Finset.add_sum_erase _ _ hm₂]
    have hrest : ∑ l ∈ (Finset.univ.erase j).erase l₁ |>.erase l₂,
        pairConductance (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) (nnCoupling lam) κ j l *
          (T l - T j) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have h2 : l ≠ l₂ := (Finset.mem_erase.mp hl).1
      have h1 : l ≠ l₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hne1 : Int.natAbs ((j : ℤ) - l) ≠ 1 := by
        intro habs
        have hval : l.1 = j.1 - 1 ∨ l.1 = j.1 + 1 := by omega
        rcases hval with hval | hval
        · exact h1 (Fin.ext (by simp [l₁, hval]))
        · exact h2 (Fin.ext (by simp [l₂, hval]))
      simp [pairConductance_apply, nnCoupling_apply, hne1]
    have hc1 : pairConductance (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) (nnCoupling lam) κ j l₁ =
        homogThermalConductivity lam κ ζ₀ m₀ M₀ := by
      have h1 : Int.natAbs ((j : ℤ) - l₁) = 1 := by simp [l₁]; omega
      rw [pairConductance_eq_of_uniform_mass_pinning (m := fun _ ↦ m₀) (M := fun _ ↦ M₀)
          (ζ := fun _ ↦ ζ₀) (nnCoupling lam) κ (m₀ := m₀) (M₀ := M₀) rfl rfl rfl rfl
          hm₀.ne' hM₀.ne' (by positivity), nnCoupling_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), homogThermalConductivity_apply]
      ring
    have hc2 : pairConductance (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) (nnCoupling lam) κ j l₂ =
        homogThermalConductivity lam κ ζ₀ m₀ M₀ := by
      have h2 : Int.natAbs ((j : ℤ) - l₂) = 1 := by simp [l₂]
      rw [pairConductance_eq_of_uniform_mass_pinning (m := fun _ ↦ m₀) (M := fun _ ↦ M₀)
          (ζ := fun _ ↦ ζ₀) (nnCoupling lam) κ (m₀ := m₀) (M₀ := M₀) rfl rfl rfl rfl
          hm₀.ne' hM₀.ne' (by positivity), nnCoupling_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), homogThermalConductivity_apply]
      ring
    have hdiff : (T l₁ - T j) + (T l₂ - T j) = 0 := by
      have hs1 := hstep (j.1 - 1) (by omega)
      have hs2 := hstep j.1 hj_hi
      have hjeq : (⟨j.1 - 1 + 1, by omega⟩ : Fin N) = j := Fin.ext (by simp; omega)
      rw [hjeq] at hs1
      change (T l₁ - T j) + (T l₂ - T j) = 0
      linarith
    rw [hrest, hc1, hc2, add_zero, ← mul_add, hdiff, mul_zero]

/-- **Eq. (38) corrected with `κ⁴`**: nearest-neighbor total flux in the almost-homogeneous chain
with site-dependent dampings `ζ_j`. -/
theorem fluxTotalLim_almostHomog_nn {N : ℕ} {m₀ M₀ : ℝ} {ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hζ : ∀ j, 0 < ζ j)
    (lam κ : ℝ) (α : Fin N) (hα : α.1 + 1 < N) :
    fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) ζ T (nnCoupling lam) κ α =
      (lam ^ 2 * κ ^ 4 / (m₀ * M₀)) * ((T α - T ⟨α.1 + 1, hα⟩) / (ζ α + ζ ⟨α.1 + 1, hα⟩)) := by
  rw [fluxTotalLim_eq_of_symm T (fun _ ↦ hm₀) (fun _ ↦ hM₀) hζ (nnCoupling_symm lam) κ α]
  let β₁ : Fin N := ⟨α.1 + 1, hα⟩
  have hmem : β₁ ∈ Finset.univ.filter (α < ·) :=
    Finset.mem_filter.mpr ⟨mem_univ _, by simp [Fin.lt_def, β₁]⟩
  rw [Finset.sum_eq_single_of_mem β₁ hmem]
  · have hζsum : ζ α + ζ β₁ ≠ 0 := (add_pos (hζ α) (hζ β₁)).ne'
    rw [pairConductance_eq_of_uniform_mass_pinning (m := fun _ ↦ m₀) (M := fun _ ↦ M₀)
        (ζ := ζ) (nnCoupling lam) κ (m₀ := m₀) (M₀ := M₀) rfl rfl rfl rfl
        hm₀.ne' hM₀.ne' hζsum, nnCoupling_succ lam α hα]
    dsimp only [β₁]
    field_simp [hm₀.ne', hM₀.ne', hζsum]
  · intro β hβ hne
    have hlt : α < β := (Finset.mem_filter.mp hβ).2
    have hβ1 : β.1 ≠ α.1 + 1 := fun h ↦ hne (Fin.ext h)
    rw [pairConductance_apply, nnCoupling_eq_zero_of_lt lam hlt hβ1]
    simp

/-- **Eq. (39) corrected with `κ⁴`**: weighted telescoping of constant NN flux in the
almost-homogeneous chain. -/
theorem almostHomog_nn_telescoping {N : ℕ} (hN : 2 ≤ N) {m₀ M₀ : ℝ} {ζ : Fin N → ℝ}
    (T : Fin N → ℝ) (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hζ : ∀ j, 0 < ζ j)
    (lam κ F : ℝ)
    (hF : ∀ α : Fin N, (hα : α.1 + 1 < N) →
      fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) ζ T (nnCoupling lam) κ α = F) :
    (∑ j : Fin (N - 1), (ζ ⟨j.1, by omega⟩ + ζ ⟨j.1 + 1, by omega⟩)) * F =
      (lam ^ 2 * κ ^ 4 / (m₀ * M₀)) * (T ⟨0, by omega⟩ - T ⟨N - 1, by omega⟩) := by
  have hsum : (∑ j : Fin (N - 1), (ζ ⟨j.1, by omega⟩ + ζ ⟨j.1 + 1, by omega⟩)) * F =
      ∑ j : Fin (N - 1), (ζ ⟨j.1, by omega⟩ + ζ ⟨j.1 + 1, by omega⟩) *
        fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) ζ T (nnCoupling lam) κ ⟨j.1, by omega⟩ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hF ⟨j.1, by omega⟩ (by simp; omega)]
  rw [hsum]
  have htele : ∑ j : Fin (N - 1), (ζ ⟨j.1, by omega⟩ + ζ ⟨j.1 + 1, by omega⟩) *
        fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) ζ T (nnCoupling lam) κ ⟨j.1, by omega⟩ =
      (lam ^ 2 * κ ^ 4 / (m₀ * M₀)) *
        ∑ j : Fin (N - 1), (T ⟨j.1, by omega⟩ - T ⟨j.1 + 1, by omega⟩) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fluxTotalLim_almostHomog_nn T hm₀ hM₀ hζ lam κ ⟨j.1, by omega⟩ (by simp; omega)]
    have hζsum : ζ ⟨j.1, by omega⟩ + ζ ⟨j.1 + 1, by omega⟩ ≠ 0 :=
      (add_pos (hζ _) (hζ _)).ne'
    field_simp [hζsum]
  rw [htele, sum_fin_sub_succ (N - 1) (by omega) T]

/-- Disproof of the omitted `κ⁴` factor in Eq. (36) (`eq:FluxjTpeqHomog`) at `κ = 2`. -/
theorem not_homog_nn_missing_kappa4_eq36 :
    ∃ (N : ℕ) (m₀ M₀ ζ₀ : ℝ) (T : Fin N → ℝ) (lam : ℝ) (α : Fin N) (hα : α.1 + 1 < N),
      0 < m₀ ∧ 0 < M₀ ∧ 0 < ζ₀ ∧ 0 < lam ∧ (∀ j, 0 < T j) ∧
      fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) T (nnCoupling lam) 2 α ≠
        lam ^ 2 / (2 * ζ₀ * m₀ * M₀) * (T α - T ⟨α.1 + 1, hα⟩) := by
  refine ⟨2, 1, 1, 1, ![2, 1], 1, 0, by decide, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · rw [fluxTotalLim_homog_nn ![2, 1] zero_lt_one zero_lt_one zero_lt_one 1 2 0 (by decide),
      homogThermalConductivity_apply]
    norm_num

end HomogeneousNN

/-! ### 5. Section 3.2: NNN Rotor Chain Analytical Results -/

section NextNearestNeighbor

/-- **Eq. (41) (`eq:FtTpeqQHomogNNN`) corrected with `κ⁴`**: boundary contribution
`fluxBoundaryLim` in the interior bulk (`2 ≤ α` and `α + 4 < N`) of the almost-homogeneous NNN
chain, exhibiting the `λ²`, `λν`, and `ν²` terms. -/
theorem fluxBoundaryLim_almostHomog_nnn_bulk {N : ℕ} {m₀ M₀ : ℝ} {ζ : Fin N → ℝ}
    (T : Fin N → ℝ) (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hζ : ∀ j, 0 < ζ j)
    (lam ν κ : ℝ) (α : Fin N) (hα_lo : 2 ≤ α.1) (hα_hi : α.1 + 4 < N) :
    fluxBoundaryLim (fun _ ↦ m₀) (fun _ ↦ M₀) ζ T (nnnCoupling lam ν) κ α =
      (lam ^ 2 * κ ^ 4 / (4 * m₀ * M₀)) *
        ((1 / ζ ⟨α.1 + 1, by omega⟩ - 2 / ζ α) * T α +
          (2 / ζ ⟨α.1 + 1, by omega⟩ - 1 / ζ α) * T ⟨α.1 + 1, by omega⟩) +
      (lam * ν * κ ^ 4 / (2 * m₀ * M₀)) *
        (-(2 / ζ α) * T α + (1 / ζ ⟨α.1 + 1, by omega⟩) * T ⟨α.1 + 1, by omega⟩ +
          (1 / ζ ⟨α.1 + 2, by omega⟩) * T ⟨α.1 + 2, by omega⟩) +
      (ν ^ 2 * κ ^ 4 / (4 * m₀ * M₀)) *
        ((1 / ζ ⟨α.1 + 2, by omega⟩ - 2 / ζ α) * T α +
          (2 / ζ ⟨α.1 + 2, by omega⟩ - 1 / ζ α) * T ⟨α.1 + 2, by omega⟩) := by
  let β₁ : Fin N := ⟨α.1 + 1, by omega⟩
  let β₂ : Fin N := ⟨α.1 + 2, by omega⟩
  have hmem₁ : β₁ ∈ Finset.univ.filter (α < ·) :=
    Finset.mem_filter.mpr ⟨mem_univ _, by simp [Fin.lt_def, β₁]⟩
  have hmem₂ : β₂ ∈ (Finset.univ.filter (α < ·)).erase β₁ :=
    Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff, β₁, β₂],
      Finset.mem_filter.mpr ⟨mem_univ _, by simp [Fin.lt_def, β₂]⟩⟩
  have hsplit (f : Fin N → ℝ) (hf : ∀ β ∈ Finset.univ.filter (α < ·),
      nnnCoupling lam ν α β = 0 → f β = 0) :
      ∑ β ∈ Finset.univ.filter (α < ·), f β = f β₁ + f β₂ := by
    rw [← Finset.add_sum_erase _ _ hmem₁, ← Finset.add_sum_erase _ _ hmem₂]
    have hz : ∑ β ∈ ((Finset.univ.filter (α < ·)).erase β₁).erase β₂, f β = 0 := by
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      have hne2 : β ≠ β₂ := (Finset.mem_erase.mp hβ).1
      have hne1 : β ≠ β₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hβ).2).1
      have hfilt : β ∈ Finset.univ.filter (α < ·) :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hβ).2).2
      exact hf β hfilt (nnnCoupling_eq_zero_of_lt lam ν (Finset.mem_filter.mp hfilt).2
        (fun h ↦ hne1 (Fin.ext h)) (fun h ↦ hne2 (Fin.ext h)))
    rw [hz, add_zero]
  rw [fluxBoundaryLim_eq_of_symm _ _ _ T (nnnCoupling_symm lam ν) κ α]
  have hf1 : ∑ β ∈ Finset.univ.filter (α < ·),
      (nnnCoupling lam ν α β ^ 2 * κ ^ 4 / 4) * (T α / M₀ + T β / M₀) *
        (1 / (ζ β * m₀) - 1 / (ζ α * m₀)) =
      (lam ^ 2 * κ ^ 4 / 4) * (T α / M₀ + T β₁ / M₀) * (1 / (ζ β₁ * m₀) - 1 / (ζ α * m₀)) +
        (ν ^ 2 * κ ^ 4 / 4) * (T α / M₀ + T β₂ / M₀) * (1 / (ζ β₂ * m₀) - 1 / (ζ α * m₀)) := by
    rw [hsplit _ (fun β _ h0 ↦ by rw [h0]; simp), nnnCoupling_succ lam ν α (by omega),
      nnnCoupling_succ2 lam ν α (by omega)]
  have hf2 : ∑ β ∈ Finset.univ.filter (α < ·), ∑ l ∈ (Finset.univ.erase α).erase β,
      (nnnCoupling lam ν α β * κ ^ 4 / 4) *
        (nnnCoupling lam ν β l / (ζ β * m₀) * (T β / M₀) -
          nnnCoupling lam ν α l / (ζ α * m₀) * (T α / M₀)) =
      (lam * κ ^ 4 / 4) * ((lam + 2 * ν) / (ζ β₁ * m₀) * (T β₁ / M₀) -
          (lam + 2 * ν) / (ζ α * m₀) * (T α / M₀)) +
        (ν * κ ^ 4 / 4) * ((2 * lam + ν) / (ζ β₂ * m₀) * (T β₂ / M₀) -
          (2 * lam + ν) / (ζ α * m₀) * (T α / M₀)) := by
    have hinner (β : Fin N) (hlo : 2 ≤ β.1) (hhi : β.1 + 2 < N) (hαβ : α < β) :
        ∑ l ∈ (Finset.univ.erase α).erase β,
          (nnnCoupling lam ν α β * κ ^ 4 / 4) *
            (nnnCoupling lam ν β l / (ζ β * m₀) * (T β / M₀) -
              nnnCoupling lam ν α l / (ζ α * m₀) * (T α / M₀)) =
          (nnnCoupling lam ν α β * κ ^ 4 / 4) *
            (((2 * lam + 2 * ν - nnnCoupling lam ν α β) / (ζ β * m₀)) * (T β / M₀) -
              ((2 * lam + 2 * ν - nnnCoupling lam ν α β) / (ζ α * m₀)) * (T α / M₀)) := by
      have her : (Finset.univ.erase α).erase β = (Finset.univ.erase β).erase α := by
        ext l; simp only [Finset.mem_erase]; tauto
      rw [← Finset.mul_sum]
      congr 1
      have hB : ∑ l ∈ (Finset.univ.erase α).erase β, nnnCoupling lam ν β l =
          2 * lam + 2 * ν - nnnCoupling lam ν α β := by
        rw [her, sum_erase_erase_nnnCoupling lam ν hlo hhi
          (Finset.mem_erase.mpr ⟨ne_of_lt hαβ, mem_univ _⟩), nnnCoupling_symm]
      have hA : ∑ l ∈ (Finset.univ.erase α).erase β, nnnCoupling lam ν α l =
          2 * lam + 2 * ν - nnnCoupling lam ν α β :=
        sum_erase_erase_nnnCoupling lam ν hα_lo (by omega)
          (Finset.mem_erase.mpr ⟨ne_of_gt hαβ, mem_univ _⟩)
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div,
        ← Finset.sum_div, hB, hA]
    rw [hsplit _ (fun β _ h0 ↦ Finset.sum_eq_zero fun l _ ↦ by rw [h0]; simp),
      hinner β₁ (by dsimp [β₁]; omega) (by dsimp [β₁]; omega) (by simp [Fin.lt_def, β₁]),
      hinner β₂ (by dsimp [β₂]; omega) (by dsimp [β₂]; omega) (by simp [Fin.lt_def, β₂]),
      nnnCoupling_succ lam ν α (by omega), nnnCoupling_succ2 lam ν α (by omega)]
    ring
  rw [hf1, hf2]
  have hζα := (hζ α).ne'
  have hζ₁ := (hζ β₁).ne'
  have hζ₂ := (hζ β₂).ne'
  dsimp only [β₁, β₂] at hζ₁ hζ₂ ⊢
  field_simp [hm₀.ne', hM₀.ne', hζα, hζ₁, hζ₂]
  ring

/-- **Eq. (42) (`eq:fluxNNN_final`) corrected with `κ⁴`**: exact total NNN flux in the
almost-homogeneous chain for `α + 2 < N`, showing exact cancellation of the `λν` cross-term. -/
theorem fluxTotalLim_almostHomog_nnn {N : ℕ} {m₀ M₀ : ℝ} {ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hζ : ∀ j, 0 < ζ j)
    (lam ν κ : ℝ) (α : Fin N) (hα : α.1 + 2 < N) :
    fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) ζ T (nnnCoupling lam ν) κ α =
      (lam ^ 2 * κ ^ 4 / (m₀ * M₀)) * (T α - T ⟨α.1 + 1, by omega⟩) /
          (ζ α + ζ ⟨α.1 + 1, by omega⟩) +
        (ν ^ 2 * κ ^ 4 / (m₀ * M₀)) * (T α - T ⟨α.1 + 2, hα⟩) / (ζ α + ζ ⟨α.1 + 2, hα⟩) := by
  rw [fluxTotalLim_eq_of_symm T (fun _ ↦ hm₀) (fun _ ↦ hM₀) hζ (nnnCoupling_symm lam ν) κ α]
  let β₁ : Fin N := ⟨α.1 + 1, by omega⟩
  let β₂ : Fin N := ⟨α.1 + 2, hα⟩
  have hmem₁ : β₁ ∈ Finset.univ.filter (α < ·) :=
    Finset.mem_filter.mpr ⟨mem_univ _, by simp [Fin.lt_def, β₁]⟩
  have hmem₂ : β₂ ∈ (Finset.univ.filter (α < ·)).erase β₁ :=
    Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff, β₁, β₂],
      Finset.mem_filter.mpr ⟨mem_univ _, by simp [Fin.lt_def, β₂]⟩⟩
  rw [← Finset.add_sum_erase _ _ hmem₁, ← Finset.add_sum_erase _ _ hmem₂]
  have hz : ∑ β ∈ ((Finset.univ.filter (α < ·)).erase β₁).erase β₂,
      pairConductance (fun _ ↦ m₀) (fun _ ↦ M₀) ζ (nnnCoupling lam ν) κ α β *
        (T α - T β) = 0 := by
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hne2 : β ≠ β₂ := (Finset.mem_erase.mp hβ).1
    have hne1 : β ≠ β₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hβ).2).1
    have hlt : α < β := (Finset.mem_filter.mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp hβ).2).2).2
    rw [pairConductance_apply,
      nnnCoupling_eq_zero_of_lt lam ν hlt (fun h ↦ hne1 (Fin.ext h)) (fun h ↦ hne2 (Fin.ext h))]
    simp
  rw [hz, add_zero]
  have hζ₁ : ζ α + ζ β₁ ≠ 0 := (add_pos (hζ α) (hζ β₁)).ne'
  have hζ₂ : ζ α + ζ β₂ ≠ 0 := (add_pos (hζ α) (hζ β₂)).ne'
  rw [pairConductance_eq_of_uniform_mass_pinning (m := fun _ ↦ m₀) (M := fun _ ↦ M₀)
      (ζ := ζ) (nnnCoupling lam ν) κ (m₀ := m₀) (M₀ := M₀) rfl rfl rfl rfl
      hm₀.ne' hM₀.ne' hζ₁,
    pairConductance_eq_of_uniform_mass_pinning (m := fun _ ↦ m₀) (M := fun _ ↦ M₀)
      (ζ := ζ) (nnnCoupling lam ν) κ (m₀ := m₀) (M₀ := M₀) rfl rfl rfl rfl
      hm₀.ne' hM₀.ne' hζ₂,
    nnnCoupling_succ lam ν α (by omega), nnnCoupling_succ2 lam ν α hα]
  dsimp only [β₁, β₂] at hζ₁ hζ₂ ⊢
  field_simp [hm₀.ne', hM₀.ne', hζ₁, hζ₂]

/-- Penultimate-site version of Eq. (42): when `α + 2 = N`, only the NN bond `(α, α + 1)`
contributes to `fluxTotalLim`. -/
theorem fluxTotalLim_almostHomog_nnn_penultimate {N : ℕ} {m₀ M₀ : ℝ} {ζ : Fin N → ℝ}
    (T : Fin N → ℝ) (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hζ : ∀ j, 0 < ζ j)
    (lam ν κ : ℝ) (α : Fin N) (hα : α.1 + 2 = N) :
    fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) ζ T (nnnCoupling lam ν) κ α =
      (lam ^ 2 * κ ^ 4 / (m₀ * M₀)) * (T α - T ⟨α.1 + 1, by omega⟩) /
        (ζ α + ζ ⟨α.1 + 1, by omega⟩) := by
  rw [fluxTotalLim_eq_of_symm T (fun _ ↦ hm₀) (fun _ ↦ hM₀) hζ (nnnCoupling_symm lam ν) κ α]
  let β₁ : Fin N := ⟨α.1 + 1, by omega⟩
  have hmem₁ : β₁ ∈ Finset.univ.filter (α < ·) :=
    Finset.mem_filter.mpr ⟨mem_univ _, by simp [Fin.lt_def, β₁]⟩
  rw [Finset.sum_eq_single_of_mem β₁ hmem₁]
  · have hζ₁ : ζ α + ζ β₁ ≠ 0 := (add_pos (hζ α) (hζ β₁)).ne'
    rw [pairConductance_eq_of_uniform_mass_pinning (m := fun _ ↦ m₀) (M := fun _ ↦ M₀)
        (ζ := ζ) (nnnCoupling lam ν) κ (m₀ := m₀) (M₀ := M₀) rfl rfl rfl rfl
        hm₀.ne' hM₀.ne' hζ₁, nnnCoupling_succ lam ν α (by omega)]
    dsimp only [β₁] at hζ₁ ⊢
    field_simp [hm₀.ne', hM₀.ne', hζ₁]
  · intro β hβ hne
    exfalso
    have hlt : α.1 < β.1 := (Finset.mem_filter.mp hβ).2
    have hltN : β.1 < N := β.2
    exact hne (Fin.ext (by simp [β₁]; omega))

/-- Exact invariance of the NNN total flux under `ν ↦ -ν` (`c_{λν} = 0`). -/
theorem fluxTotalLim_almostHomog_nnn_even_nu {N : ℕ} {m₀ M₀ : ℝ} {ζ : Fin N → ℝ}
    (T : Fin N → ℝ) (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hζ : ∀ j, 0 < ζ j)
    (lam ν κ : ℝ) (α : Fin N) :
    fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) ζ T (nnnCoupling lam (-ν)) κ α =
      fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) ζ T (nnnCoupling lam ν) κ α := by
  rw [fluxTotalLim_eq_of_symm T (fun _ ↦ hm₀) (fun _ ↦ hM₀) hζ (nnnCoupling_symm lam (-ν)) κ α,
    fluxTotalLim_eq_of_symm T (fun _ ↦ hm₀) (fun _ ↦ hM₀) hζ (nnnCoupling_symm lam ν) κ α]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hsq : nnnCoupling lam (-ν) α β ^ 2 = nnnCoupling lam ν α β ^ 2 := by
    simp only [nnnCoupling_apply]
    split_ifs <;> ring
  simp only [pairConductance_apply, hsq]

/-- Adding NNN interactions (of either sign `ν ∈ ℝ`) never reduces the total outward flux whenever
`T_{α+2} ≤ T_α`. -/
theorem fluxTotalLim_almostHomog_nnn_ge_nn {N : ℕ} {m₀ M₀ : ℝ} {ζ : Fin N → ℝ}
    (T : Fin N → ℝ) (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hζ : ∀ j, 0 < ζ j)
    (lam ν κ : ℝ) (α : Fin N) (hα : α.1 + 2 < N) (hT : T ⟨α.1 + 2, hα⟩ ≤ T α) :
    fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) ζ T (nnCoupling lam) κ α ≤
      fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) ζ T (nnnCoupling lam ν) κ α := by
  rw [fluxTotalLim_almostHomog_nn T hm₀ hM₀ hζ lam κ α (by omega),
    fluxTotalLim_almostHomog_nnn T hm₀ hM₀ hζ lam ν κ α hα, ← mul_div_assoc]
  have hnonneg : 0 ≤ (ν ^ 2 * κ ^ 4 / (m₀ * M₀)) * (T α - T ⟨α.1 + 2, hα⟩) /
      (ζ α + ζ ⟨α.1 + 2, hα⟩) := by
    have hζsum : 0 < ζ α + ζ ⟨α.1 + 2, hα⟩ := add_pos (hζ α) (hζ ⟨α.1 + 2, hα⟩)
    have hdiff : 0 ≤ T α - T ⟨α.1 + 2, hα⟩ := sub_nonneg.mpr hT
    positivity
  linarith

/-- Strict flux enhancement by NNN interactions (even for `ν < 0`) whenever `ν ≠ 0`, `κ ≠ 0`,
and `T_{α+2} < T_α`. -/
theorem fluxTotalLim_almostHomog_nnn_gt_nn {N : ℕ} {m₀ M₀ : ℝ} {ζ : Fin N → ℝ}
    (T : Fin N → ℝ) (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hζ : ∀ j, 0 < ζ j)
    (lam ν κ : ℝ) (α : Fin N) (hα : α.1 + 2 < N)
    (hν : ν ≠ 0) (hκ : κ ≠ 0) (hT : T ⟨α.1 + 2, hα⟩ < T α) :
    fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) ζ T (nnCoupling lam) κ α <
      fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) ζ T (nnnCoupling lam ν) κ α := by
  rw [fluxTotalLim_almostHomog_nn T hm₀ hM₀ hζ lam κ α (by omega),
    fluxTotalLim_almostHomog_nnn T hm₀ hM₀ hζ lam ν κ α hα, ← mul_div_assoc]
  have hκ4 : 0 < κ ^ 4 := by
    have h2 : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
    exact (pow_pos h2 2).trans_eq (by ring)
  have hpos : 0 < (ν ^ 2 * κ ^ 4 / (m₀ * M₀)) * (T α - T ⟨α.1 + 2, hα⟩) /
      (ζ α + ζ ⟨α.1 + 2, hα⟩) :=
    div_pos (mul_pos (div_pos (mul_pos (sq_pos_of_ne_zero hν) hκ4) (mul_pos hm₀ hM₀))
      (sub_pos.mpr hT)) (add_pos (hζ α) (hζ ⟨α.1 + 2, hα⟩))
  linarith

/-- Disproof of the omitted `κ⁴` factor in Eq. (42) (`eq:fluxNNN_final`) at `κ = 2`. -/
theorem not_fluxNNN_missing_kappa4_eq42 :
    ∃ (N : ℕ) (m₀ M₀ : ℝ) (ζ T : Fin N → ℝ) (lam ν : ℝ) (α : Fin N) (hα : α.1 + 2 < N),
      0 < m₀ ∧ 0 < M₀ ∧ (∀ j, 0 < ζ j) ∧ (∀ j, 0 < T j) ∧ 0 < lam ∧ ν ≠ 0 ∧
      fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) ζ T (nnnCoupling lam ν) 2 α ≠
        (lam ^ 2 / (m₀ * M₀)) * (T α - T ⟨α.1 + 1, by omega⟩) /
            (ζ α + ζ ⟨α.1 + 1, by omega⟩) +
          (ν ^ 2 / (m₀ * M₀)) * (T α - T ⟨α.1 + 2, hα⟩) / (ζ α + ζ ⟨α.1 + 2, hα⟩) := by
  refine ⟨3, 1, 1, fun _ ↦ 1, ![3, 2, 1], 1, 1, 0, by decide, by norm_num, by norm_num,
    fun _ ↦ zero_lt_one, ?_, by norm_num, by norm_num, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · rw [fluxTotalLim_almostHomog_nnn ![3, 2, 1] zero_lt_one zero_lt_one (fun _ ↦ zero_lt_one)
      1 1 2 0 (by decide)]
    norm_num

/-- **Kirchhoff conservation in NESS**: for any symmetric coupling `lam` and any temperature profile
`T` satisfying `nessInwardOutwardBalance`, `cutFlux` is constant across all cuts `α + 1 < N`. -/
theorem cutFlux_eq_const_of_ness {N : ℕ} (m M ζ T : Fin N → ℝ) {lam : Fin N → Fin N → ℝ}
    (hlam : ∀ j l, lam j l = lam l j) (κ : ℝ)
    (hness : nessInwardOutwardBalance m M ζ T lam κ)
    (α : Fin N) (hα : α.1 + 1 < N) :
    cutFlux m M ζ T lam κ α = cutFlux m M ζ T lam κ ⟨0, by omega⟩ := by
  have hstep : ∀ k : ℕ, (hk : k + 1 < N) →
      cutFlux m M ζ T lam κ ⟨k, by omega⟩ = cutFlux m M ζ T lam κ ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      let a : Fin N := ⟨k, by omega⟩
      let j : Fin N := ⟨k + 1, by omega⟩
      have hbal : ∑ l ∈ Finset.univ.erase j,
          pairConductance m M ζ lam κ j l * (T l - T j) = 0 :=
        hness j (by simp [j]) hk
      have her_split : Finset.univ.erase j =
          Finset.univ.filter (· ≤ a) ∪ Finset.univ.filter (j < ·) := by
        ext l
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and, ne_eq, Fin.ext_iff, Fin.lt_def, Fin.le_def]
        have ha : a.1 = k := rfl
        have hj : j.1 = k + 1 := rfl
        rw [ha, hj]
        omega
      have hdisj : Disjoint (Finset.univ.filter (· ≤ a)) (Finset.univ.filter (j < ·)) := by
        rw [Finset.disjoint_left]
        intro l hl1 hl2
        have h1 : l.1 ≤ k := (Finset.mem_filter.mp hl1).2
        have h2 : k + 1 < l.1 := (Finset.mem_filter.mp hl2).2
        omega
      have hbal' : (∑ l ∈ Finset.univ.filter (· ≤ a),
            pairConductance m M ζ lam κ l j * (T l - T j)) -
          (∑ β ∈ Finset.univ.filter (j < ·),
            pairConductance m M ζ lam κ j β * (T j - T β)) = 0 := by
        rw [her_split, Finset.sum_union hdisj] at hbal
        have hleft : ∑ l ∈ Finset.univ.filter (· ≤ a),
            pairConductance m M ζ lam κ j l * (T l - T j) =
          ∑ l ∈ Finset.univ.filter (· ≤ a),
            pairConductance m M ζ lam κ l j * (T l - T j) :=
          Finset.sum_congr rfl fun l _ ↦ by rw [pairConductance_symm m M ζ hlam κ l j]
        have hright : ∑ β ∈ Finset.univ.filter (j < ·),
            pairConductance m M ζ lam κ j β * (T β - T j) =
          -∑ β ∈ Finset.univ.filter (j < ·),
            pairConductance m M ζ lam κ j β * (T j - T β) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun β _ ↦ by ring
        linarith
      have hle_split : Finset.univ.filter (· ≤ j) =
          insert j (Finset.univ.filter (· ≤ a)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.le_def]
        have ha : a.1 = k := rfl
        have hj : j.1 = k + 1 := rfl
        rw [ha, hj]
        omega
      have hj_not_mem : j ∉ Finset.univ.filter (· ≤ a) := by
        intro hmem
        have h1 : j.1 ≤ a.1 := (Finset.mem_filter.mp hmem).2
        have ha : a.1 = k := rfl
        have hj : j.1 = k + 1 := rfl
        omega
      have hgt_split : Finset.univ.filter (a < ·) =
          insert j (Finset.univ.filter (j < ·)) := by
        ext β
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.lt_def]
        have ha : a.1 = k := rfl
        have hj : j.1 = k + 1 := rfl
        rw [ha, hj]
        omega
      have hj_not_mem' : j ∉ Finset.univ.filter (j < ·) := by
        intro hmem
        have h1 : j.1 < j.1 := (Finset.mem_filter.mp hmem).2
        omega
      have hcut_j : cutFlux m M ζ T lam κ j =
          (∑ l ∈ Finset.univ.filter (· ≤ a), ∑ β ∈ Finset.univ.filter (j < ·),
            pairConductance m M ζ lam κ l β * (T l - T β)) +
          ∑ β ∈ Finset.univ.filter (j < ·), pairConductance m M ζ lam κ j β * (T j - T β) := by
        rw [cutFlux_apply, hle_split, Finset.sum_insert hj_not_mem, add_comm]
      have hcut_a : cutFlux m M ζ T lam κ a =
          (∑ l ∈ Finset.univ.filter (· ≤ a), ∑ β ∈ Finset.univ.filter (j < ·),
            pairConductance m M ζ lam κ l β * (T l - T β)) +
          ∑ l ∈ Finset.univ.filter (· ≤ a), pairConductance m M ζ lam κ l j * (T l - T j) := by
        rw [cutFlux_apply]
        have hrow : ∀ l ∈ Finset.univ.filter (· ≤ a),
            (∑ β ∈ Finset.univ.filter (a < ·), pairConductance m M ζ lam κ l β * (T l - T β)) =
              pairConductance m M ζ lam κ l j * (T l - T j) +
                ∑ β ∈ Finset.univ.filter (j < ·),
                  pairConductance m M ζ lam κ l β * (T l - T β) := fun l _ ↦ by
          rw [hgt_split, Finset.sum_insert hj_not_mem']
        rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, add_comm]
      change cutFlux m M ζ T lam κ j = cutFlux m M ζ T lam κ a
      linarith
  exact hstep α.1 hα

/-- Exact algebraic telescoping of `∑_{α < N-1} fluxTotalLim` for the NNN homogeneous chain
(`3 ≤ N`), matching `2023-09-06.tex:488` (corrected with `κ⁴`) if `fluxTotalLim` is assumed
constant. -/
theorem almostHomog_nnn_sum_fluxTotalLim {N : ℕ} (hN : 3 ≤ N) {m₀ M₀ ζ₀ : ℝ}
    (T : Fin N → ℝ) (hm₀ : 0 < m₀) (hM₀ : 0 < M₀) (hζ₀ : 0 < ζ₀)
    (lam ν κ : ℝ) :
    ∑ α ∈ Finset.univ.filter (fun α : Fin N ↦ α.1 + 1 < N),
        fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) T (nnnCoupling lam ν) κ α =
      (lam ^ 2 * κ ^ 4 / (2 * m₀ * M₀ * ζ₀)) * (T ⟨0, by omega⟩ - T ⟨N - 1, by omega⟩) +
        (ν ^ 2 * κ ^ 4 / (2 * m₀ * M₀ * ζ₀)) *
          ((T ⟨0, by omega⟩ - T ⟨N - 2, by omega⟩) +
            (T ⟨1, by omega⟩ - T ⟨N - 1, by omega⟩)) := by
  rw [sum_filter_lt_eq_fin, sum_fin_sub_one_split (by omega : 2 ≤ N)
    (fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) T (nnnCoupling lam ν) κ)]
  have hhead : ∑ j : Fin (N - 2),
      fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) T (nnnCoupling lam ν) κ
        ⟨j.1, by omega⟩ =
      (lam ^ 2 * κ ^ 4 / (2 * m₀ * M₀ * ζ₀)) *
        ∑ j : Fin (N - 2), (T ⟨j.1, by omega⟩ - T ⟨j.1 + 1, by omega⟩) +
      (ν ^ 2 * κ ^ 4 / (2 * m₀ * M₀ * ζ₀)) *
        ∑ j : Fin (N - 2), (T ⟨j.1, by omega⟩ - T ⟨j.1 + 2, by omega⟩) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fluxTotalLim_almostHomog_nnn T hm₀ hM₀ (fun _ ↦ hζ₀) lam ν κ ⟨j.1, by omega⟩
      (by simp; omega)]
    ring
  have hpen : fluxTotalLim (fun _ ↦ m₀) (fun _ ↦ M₀) (fun _ ↦ ζ₀) T (nnnCoupling lam ν) κ
      ⟨N - 2, by omega⟩ =
      (lam ^ 2 * κ ^ 4 / (2 * m₀ * M₀ * ζ₀)) *
        (T ⟨N - 2, by omega⟩ - T ⟨N - 1, by omega⟩) := by
    rw [fluxTotalLim_almostHomog_nnn_penultimate T hm₀ hM₀ (fun _ ↦ hζ₀) lam ν κ
      ⟨N - 2, by omega⟩ (by simp; omega)]
    have hidx : (⟨N - 2 + 1, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hidx]
    ring
  have htele1 := sum_fin_sub_succ (N - 2) (by omega) T
  have htele2 : ∑ j : Fin (N - 2), (T ⟨j.1, by omega⟩ - T ⟨j.1 + 2, by omega⟩) =
      (T ⟨0, by omega⟩ - T ⟨N - 2, by omega⟩) + (T ⟨1, by omega⟩ - T ⟨N - 1, by omega⟩) := by
    have hsep : ∑ j : Fin (N - 2), (T ⟨j.1, by omega⟩ - T ⟨j.1 + 2, by omega⟩) =
        (∑ j : Fin (N - 2), (T ⟨j.1, by omega⟩ - T ⟨j.1 + 1, by omega⟩)) +
          ∑ j : Fin (N - 2), (T ⟨j.1 + 1, by omega⟩ - T ⟨j.1 + 2, by omega⟩) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hshift : ∑ j : Fin (N - 2), (T ⟨j.1 + 1, by omega⟩ - T ⟨j.1 + 2, by omega⟩) =
        T ⟨1, by omega⟩ - T ⟨N - 1, by omega⟩ := by
      let T' : Fin (N - 1) → ℝ := fun k ↦ T ⟨k.1 + 1, by omega⟩
      have h := sum_fin_sub_succ (N - 2) (by omega) T'
      have hcongr : (∑ j : Fin (N - 2), (T ⟨j.1 + 1, by omega⟩ - T ⟨j.1 + 2, by omega⟩)) =
          ∑ j : Fin (N - 2), (T' ⟨j.1, by omega⟩ - T' ⟨j.1 + 1, by omega⟩) :=
        Finset.sum_congr rfl fun j _ ↦ rfl
      have hfirst : T' ⟨0, by omega⟩ = T ⟨1, by omega⟩ := rfl
      have hlast : T' ⟨N - 2, by omega⟩ = T ⟨N - 1, by omega⟩ := by
        dsimp only [T']
        congr 1
        ext
        simp
        omega
      rw [hcongr, h, hfirst, hlast]
    rw [hsep, htele1, hshift]
  rw [hhead, hpen, htele1, htele2]
  ring

/-- Counterexample on an `N = 4` NNN chain showing that NESS inward-outward balance enforces
constant `cutFlux = 1 / 2` across all cuts while `fluxTotalLim` is NOT constant
(`fluxTotalLim ... 0 = 1 / 2 ≠ 1 / 4 = fluxTotalLim ... 1`), refuting the `F_{α →} = F`
assumption at `2023-09-06.tex:478-488` when `ν ≠ 0`. -/
theorem not_fluxTotalLim_const_under_ness_nnn :
    ∃ (T : Fin 4 → ℝ),
      nessInwardOutwardBalance (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) T (nnnCoupling 1 1) 1 ∧
      (∀ α : Fin 4, α.1 + 1 < 4 →
        cutFlux (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) T (nnnCoupling 1 1) 1 α = 1 / 2) ∧
      fluxTotalLim (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) T (nnnCoupling 1 1) 1 0 = 1 / 2 ∧
      fluxTotalLim (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) T (nnnCoupling 1 1) 1 1 = 1 / 4 ∧
      fluxTotalLim (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) T (nnnCoupling 1 1) 1 0 ≠
        fluxTotalLim (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) T (nnnCoupling 1 1) 1 1 := by
  let T : Fin 4 → ℝ := ![1, 1 / 2, 1 / 2, 0]
  have hpc (a b : Fin 4) :
      pairConductance (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (nnnCoupling 1 1) 1 a b =
        nnnCoupling 1 1 a b ^ 2 / 2 := by
    rw [pairConductance_eq_of_uniform_mass_pinning (m := fun _ ↦ 1) (M := fun _ ↦ 1)
      (ζ := fun _ ↦ 1) (nnnCoupling 1 1) 1 (m₀ := 1) (M₀ := 1) rfl rfl rfl rfl
      one_ne_zero one_ne_zero (by norm_num)]
    ring
  have hness : nessInwardOutwardBalance (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) T
      (nnnCoupling 1 1) 1 := by
    intro j hj_lo hj_hi
    rcases j with ⟨_ | _ | _ | _ | n, hj⟩
    · simp at hj_lo
    · have hj1 : (⟨1, hj⟩ : Fin 4) = 1 := rfl
      have her1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
      rw [hj1, her1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      simp only [hpc, nnnCoupling_apply, T]
      norm_num
    · have hj2 : (⟨2, hj⟩ : Fin 4) = 2 := rfl
      have her2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
      rw [hj2, her2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      simp only [hpc, nnnCoupling_apply, T]
      norm_num
    · simp at hj_hi
    · omega
  have hcut0 : cutFlux (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) T (nnnCoupling 1 1) 1 0 = 1 / 2 := by
    have hf1 : Finset.univ.filter (· ≤ (0 : Fin 4)) = {0} := by decide
    have hf2 : Finset.univ.filter ((0 : Fin 4) < ·) = {1, 2, 3} := by decide
    rw [cutFlux_apply, hf1, hf2, Finset.sum_singleton, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hpc, nnnCoupling_apply, T]
    norm_num
  have hf0 : fluxTotalLim (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) T (nnnCoupling 1 1) 1 0 =
      1 / 2 := by
    rw [fluxTotalLim_almostHomog_nnn T zero_lt_one zero_lt_one (fun _ ↦ zero_lt_one) 1 1 1 0
      (by decide)]
    norm_num [T]
  have hf1 : fluxTotalLim (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) T (nnnCoupling 1 1) 1 1 =
      1 / 4 := by
    rw [fluxTotalLim_almostHomog_nnn T zero_lt_one zero_lt_one (fun _ ↦ zero_lt_one) 1 1 1 1
      (by decide)]
    norm_num [T]
  refine ⟨T, hness, fun α hα ↦ ?_, hf0, hf1, by rw [hf0, hf1]; norm_num⟩
  rw [cutFlux_eq_const_of_ness _ _ _ T (nnnCoupling_symm 1 1) 1 hness α hα]
  exact hcut0

end NextNearestNeighbor

end

end

end Papers.arxiv_2309_03328
