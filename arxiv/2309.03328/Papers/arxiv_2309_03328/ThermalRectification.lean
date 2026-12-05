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

public import Papers.arxiv_2309_03328.FluxCancellation
public import Papers.arxiv_2309_03328.MainResults
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearly Graded Mass Profile, Self-Consistent Dirichlet Balance, and Zero Thermal Rectification

This module formalizes Section 3.2 of `arXiv:2309.03328v1` strictly under standard Lean axioms,
refuting the paper's numerical thermal-rectification claims under the corrected low-temperature
`O(λ² κ⁴ T)` stationary heat flux `fluxTotalLim`:

1. **Graded mass profile and discrete Dirichlet problem**: `gradedMass`, `nnnCoupling`,
   `IsSelfConsistentProfile`, and `boundaryInjectionFlux` (matching `fluxTotalLim` at site `0`).
2. **Maximum principle, well-posedness, and zero rectification**: discrete maximum principle
   (`eq_zero_of_isSelfConsistentProfile_zero`), existence and uniqueness
   (`existsUnique_isSelfConsistentProfile`), strict interior bounds and flux positivity
   (`strictBounds_of_isSelfConsistentProfile`), and exact boundary-reversal antisymmetry
   (`zero_thermal_rectification_of_dirichlet`, `zero_thermal_rectification_rotor_chain`).
3. **Section 3.2 refutations (`N = 16`, `N = 32`) and non-vacuity**: `N = 16` zero rectification
   and `±ν` invariance (`not_gradedMass_nnn_rectification_N16`), `N = 32` table decimal-shift
   inconsistencies (`not_table_N32_decimal_shift`), and `N = 4` non-vacuity witness
   (`exists_thermalRectification_nonvacuity_witness`).
-/

namespace Papers.arxiv_2309_03328

open Finset

public section

noncomputable section

/-! ### 1. Graded Mass Profile, NNN Couplings, and Self-Consistent Heat Balance -/

section Definitions

/-- Linearly graded mass profile `m_j = ((N - 1 - j) * m₁ + j * m_N) / (N - 1)` for `j : Fin N`
(matching `m_{j+1} = [(N - (j + 1)) m_1 + j m_N] / (N - 1)` in 1-based indexing). -/
def gradedMass (N : ℕ) (m₁ mN : ℝ) (j : Fin N) : ℝ :=
  (((N : ℝ) - 1 - (j.1 : ℝ)) * m₁ + (j.1 : ℝ) * mN) / ((N : ℝ) - 1)

theorem gradedMass_def :
    gradedMass = fun (N : ℕ) (m₁ mN : ℝ) (j : Fin N) ↦
      (((N : ℝ) - 1 - (j.1 : ℝ)) * m₁ + (j.1 : ℝ) * mN) / ((N : ℝ) - 1) := by rfl

@[simp] theorem gradedMass_apply (N : ℕ) (m₁ mN : ℝ) (j : Fin N) :
    gradedMass N m₁ mN j =
      (((N : ℝ) - 1 - (j.1 : ℝ)) * m₁ + (j.1 : ℝ) * mN) / ((N : ℝ) - 1) := by rfl

/-- Left-endpoint value of `gradedMass` when `2 ≤ N`. -/
theorem gradedMass_zero {N : ℕ} (hN : 2 ≤ N) (m₁ mN : ℝ) :
    gradedMass N m₁ mN ⟨0, by omega⟩ = m₁ := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ N := mod_cast hN; linarith
  simp [gradedMass_apply, hN1]

/-- Right-endpoint value of `gradedMass` when `2 ≤ N`. -/
theorem gradedMass_last {N : ℕ} (hN : 2 ≤ N) (m₁ mN : ℝ) :
    gradedMass N m₁ mN ⟨N - 1, by omega⟩ = mN := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ N := mod_cast hN; linarith
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [gradedMass_apply, hcast, sub_self, zero_mul, zero_add]
  field_simp [hN1]

/-- Positivity of `gradedMass` across the entire chain whenever `2 ≤ N` and `0 < m₁, mN`. -/
theorem gradedMass_pos {N : ℕ} (hN : 2 ≤ N) {m₁ mN : ℝ} (hm₁ : 0 < m₁) (hmN : 0 < mN)
    (j : Fin N) : 0 < gradedMass N m₁ mN j := by
  rw [gradedMass_apply]
  have hNr : (2 : ℝ) ≤ N := mod_cast hN
  have hj_le : (j.1 : ℝ) ≤ (N : ℝ) - 1 := by
    have h1 : (j.1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j.1 ≤ N - 1)
    rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h1
  have hnum : 0 < ((N : ℝ) - 1 - (j.1 : ℝ)) * m₁ + (j.1 : ℝ) * mN := by
    by_cases hj0 : j.1 = 0
    · simp only [hj0, Nat.cast_zero, sub_zero, zero_mul, add_zero]
      exact mul_pos (by linarith) hm₁
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hj_le) hm₁.le)
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) hmN)
  exact div_pos hnum (by linarith)

/-- Strict monotonicity (decreasing) of `gradedMass` when `2 ≤ N` and `mN < m₁`. -/
theorem gradedMass_strictAnti {N : ℕ} (hN : 2 ≤ N) {m₁ mN : ℝ} (hm : mN < m₁) :
    StrictAnti (gradedMass N m₁ mN) := fun j l hjl ↦ by
  rw [gradedMass_apply, gradedMass_apply]
  have hNr : (2 : ℝ) ≤ N := mod_cast hN
  have hjl_r : (j.1 : ℝ) < (l.1 : ℝ) := Nat.cast_lt.mpr hjl
  exact div_lt_div_of_pos_right (by nlinarith) (by linarith)

/-- Nearest-neighbor link value of `nnnCoupling`. -/
theorem nnnCoupling_succ {N : ℕ} (lam₁ ν : ℝ) (j : Fin N) (hj : j.1 + 1 < N) :
    nnnCoupling lam₁ ν j ⟨j.1 + 1, hj⟩ = lam₁ := by
  have hd : Int.natAbs ((j : ℤ) - (⟨j.1 + 1, hj⟩ : Fin N)) = 1 := by
    change Int.natAbs ((j.1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ)) = 1
    omega
  rw [nnnCoupling_apply, hd]; simp

/-- Invariance of `pairConductance` under reversing the sign of the NNN coupling `ν ↦ -ν`. -/
theorem pairConductance_nnnCoupling_neg {N : ℕ} (m M ζ : Fin N → ℝ) (lam₁ ν κ : ℝ) :
    pairConductance m M ζ (nnnCoupling lam₁ (-ν)) κ =
      pairConductance m M ζ (nnnCoupling lam₁ ν) κ := by
  ext a b
  rw [pairConductance_apply, pairConductance_apply,
    show nnnCoupling lam₁ (-ν) a b ^ 2 = nnnCoupling lam₁ ν a b ^ 2 by
      simp only [nnnCoupling_apply]; split_ifs <;> ring]

/-- Discrete Dirichlet self-consistency condition for a temperature profile `T : Fin N → ℝ` on a
pairwise conductance network `K` with boundary temperatures `(T_L, T_R)`. -/
def IsSelfConsistentProfile {N : ℕ} (K : Fin N → Fin N → ℝ) (T_L T_R : ℝ)
    (T : Fin N → ℝ) : Prop :=
  (∀ h0 : 0 < N, T ⟨0, h0⟩ = T_L) ∧
  (∀ hN : N - 1 < N, T ⟨N - 1, hN⟩ = T_R) ∧
  (∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
    ∑ l ∈ Finset.univ.erase j, K j l * (T l - T j) = 0)

theorem isSelfConsistentProfile_def {N : ℕ} :
    (@IsSelfConsistentProfile N) = fun K T_L T_R T ↦
      (∀ h0 : 0 < N, T ⟨0, h0⟩ = T_L) ∧
      (∀ hN : N - 1 < N, T ⟨N - 1, hN⟩ = T_R) ∧
      (∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
        ∑ l ∈ Finset.univ.erase j, K j l * (T l - T j) = 0) := by rfl

@[simp] theorem isSelfConsistentProfile_iff {N : ℕ} (K : Fin N → Fin N → ℝ) (T_L T_R : ℝ)
    (T : Fin N → ℝ) :
    IsSelfConsistentProfile K T_L T_R T ↔
      (∀ h0 : 0 < N, T ⟨0, h0⟩ = T_L) ∧
      (∀ hN : N - 1 < N, T ⟨N - 1, hN⟩ = T_R) ∧
      (∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
        ∑ l ∈ Finset.univ.erase j, K j l * (T l - T j) = 0) := by rfl

/-- Constant temperature profiles satisfy self-consistency with equal boundary temperatures. -/
theorem isSelfConsistentProfile_const {N : ℕ} (K : Fin N → Fin N → ℝ) (c : ℝ) :
    IsSelfConsistentProfile K c c (fun _ ↦ c) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun j _ _ ↦ by simp⟩

/-- Difference of two self-consistent profiles solves the problem with subtracted boundary data. -/
theorem isSelfConsistentProfile_sub {N : ℕ} {K : Fin N → Fin N → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    {T₁ T₂ : Fin N → ℝ} (h₁ : IsSelfConsistentProfile K a₁ b₁ T₁)
    (h₂ : IsSelfConsistentProfile K a₂ b₂ T₂) :
    IsSelfConsistentProfile K (a₁ - a₂) (b₁ - b₂) (T₁ - T₂) := by
  refine ⟨fun h0 ↦ by simp [h₁.1 h0, h₂.1 h0], fun hN ↦ by simp [h₁.2.1 hN, h₂.2.1 hN], ?_⟩
  intro j hj0 hjN
  have heq : (∑ l ∈ Finset.univ.erase j, K j l * ((T₁ - T₂) l - (T₁ - T₂) j)) =
      (∑ l ∈ Finset.univ.erase j, K j l * (T₁ l - T₁ j)) -
        ∑ l ∈ Finset.univ.erase j, K j l * (T₂ l - T₂ j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by simp only [Pi.sub_apply]; ring
  rw [heq, h₁.2.2 j hj0 hjN, h₂.2.2 j hj0 hjN, sub_zero]

/-- Heat flux injected by the left reservoir at site `0` into sites `β > 0`. -/
def boundaryInjectionFlux {N : ℕ} (K : Fin N → Fin N → ℝ) (T : Fin N → ℝ) : ℝ :=
  if h0 : 0 < N then
    ∑ β ∈ Finset.univ.filter (fun β : Fin N ↦ 0 < β.1), K ⟨0, h0⟩ β * (T ⟨0, h0⟩ - T β)
  else 0

theorem boundaryInjectionFlux_def {N : ℕ} :
    (@boundaryInjectionFlux N) = fun K T ↦
      if h0 : 0 < N then
        ∑ β ∈ Finset.univ.filter (fun β : Fin N ↦ 0 < β.1), K ⟨0, h0⟩ β * (T ⟨0, h0⟩ - T β)
      else 0 := by rfl

@[simp] theorem boundaryInjectionFlux_apply {N : ℕ} (K : Fin N → Fin N → ℝ) (T : Fin N → ℝ) :
    boundaryInjectionFlux K T =
      if h0 : 0 < N then
        ∑ β ∈ Finset.univ.filter (fun β : Fin N ↦ 0 < β.1), K ⟨0, h0⟩ β * (T ⟨0, h0⟩ - T β)
      else 0 := by rfl

/-- Formula for `boundaryInjectionFlux` when `0 < N`. -/
theorem boundaryInjectionFlux_eq_of_pos {N : ℕ} (h0 : 0 < N) (K : Fin N → Fin N → ℝ)
    (T : Fin N → ℝ) :
    boundaryInjectionFlux K T =
      ∑ β ∈ Finset.univ.filter (fun β : Fin N ↦ 0 < β.1), K ⟨0, h0⟩ β * (T ⟨0, h0⟩ - T β) := by
  simp [boundaryInjectionFlux_apply, h0]

/-- Equivalence between `boundaryInjectionFlux` on `pairConductance` and `fluxTotalLim` at `0`. -/
theorem boundaryInjectionFlux_pairConductance_eq_fluxTotalLim {N : ℕ} (h0 : 0 < N)
    {m M ζ : Fin N → ℝ} (T : Fin N → ℝ)
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    {lam : Fin N → Fin N → ℝ} (hlam : ∀ j l, lam j l = lam l j) (κ : ℝ) :
    boundaryInjectionFlux (pairConductance m M ζ lam κ) T =
      fluxTotalLim m M ζ T lam κ ⟨0, h0⟩ := by
  rw [boundaryInjectionFlux_eq_of_pos h0, fluxTotalLim_eq_of_symm T hm hM hζ hlam κ ⟨0, h0⟩]
  congr 1

/-- Interior self-consistency on `pairConductance` equals incoming-equals-outgoing
`fluxTotalLim` balance at site `j`. -/
theorem isSelfConsistentProfile_pairConductance_iff_flux_balance {N : ℕ} {m M ζ : Fin N → ℝ}
    (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    {lam : Fin N → Fin N → ℝ} (hlam : ∀ j l, lam j l = lam l j) (κ : ℝ)
    (T : Fin N → ℝ) (j : Fin N) :
    (∑ l ∈ Finset.univ.erase j, pairConductance m M ζ lam κ j l * (T l - T j) = 0) ↔
      (∑ l ∈ Finset.univ.filter (· < j),
        pairConductance m M ζ lam κ l j * (T l - T j)) = fluxTotalLim m M ζ T lam κ j := by
  rw [fluxTotalLim_eq_of_symm T hm hM hζ hlam κ j]
  have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) :=
    Finset.disjoint_filter.mpr fun l _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : Finset.univ.erase j = Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ne_iff_lt_or_gt
  have hL : (∑ l ∈ Finset.univ.filter (· < j), pairConductance m M ζ lam κ j l * (T l - T j)) =
      ∑ l ∈ Finset.univ.filter (· < j), pairConductance m M ζ lam κ l j * (T l - T j) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [pairConductance_symm m M ζ hlam κ l j]
  have hR : (∑ l ∈ Finset.univ.filter (j < ·), pairConductance m M ζ lam κ j l * (T l - T j)) =
      -(∑ β ∈ Finset.univ.filter (j < ·), pairConductance m M ζ lam κ j β * (T j - T β)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hunion, Finset.sum_union hdisj, hL, hR, ← sub_eq_add_neg, sub_eq_zero]

end Definitions

/-! ### 2. Discrete Maximum Principle, Well-Posedness, and Zero Thermal Rectification -/

section MaximumPrinciple

private lemma harmonic_neg {N : ℕ} {K : Fin N → Fin N → ℝ} {T : Fin N → ℝ}
    (h_int : ∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
      ∑ l ∈ Finset.univ.erase j, K j l * (T l - T j) = 0) :
    ∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
      ∑ l ∈ Finset.univ.erase j, K j l * ((-T) l - (-T) j) = 0 := fun j hj0 hjN ↦ by
  have heq : (∑ l ∈ Finset.univ.erase j, K j l * ((-T) l - (-T) j)) =
      -(∑ l ∈ Finset.univ.erase j, K j l * (T l - T j)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by simp only [Pi.neg_apply]; ring
  rw [heq, h_int j hj0 hjN, neg_zero]

private lemma erase_sum_all_eq_zero {N : ℕ} {K : Fin N → Fin N → ℝ} {T : Fin N → ℝ} {j l : Fin N}
    (hK_nn : ∀ a b, 0 ≤ K a b) (hmax : ∀ a, T a ≤ T j)
    (hbal : ∑ x ∈ Finset.univ.erase j, K j x * (T x - T j) = 0)
    (hl : l ∈ Finset.univ.erase j) : K j l * (T l - T j) = 0 := by
  have hle : ∀ x ∈ Finset.univ.erase j, K j x * (T x - T j) ≤ 0 := fun x _ ↦
    mul_nonpos_of_nonneg_of_nonpos (hK_nn j x) (sub_nonpos.mpr (hmax x))
  have hsplit := Finset.add_sum_erase (Finset.univ.erase j) (fun x ↦ K j x * (T x - T j)) hl
  have hrest : ∑ x ∈ (Finset.univ.erase j).erase l, K j x * (T x - T j) ≤ 0 :=
    Finset.sum_nonpos fun x hx ↦ hle x (Finset.mem_of_mem_erase hx)
  have h0 := hle l hl
  linarith

private lemma max_propagate_right {N : ℕ} (hN : 2 ≤ N) {K : Fin N → Fin N → ℝ}
    (hK_nn : ∀ j l, 0 ≤ K j l)
    (hK_link : ∀ j : Fin N, ∀ hj : j.1 + 1 < N, 0 < K j ⟨j.1 + 1, hj⟩)
    {T : Fin N → ℝ} {M : ℝ} (hM : ∀ a, T a ≤ M)
    (h_int : ∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
      ∑ l ∈ Finset.univ.erase j, K j l * (T l - T j) = 0) :
    ∀ d : ℕ, ∀ j : Fin N, j.1 + d = N - 1 → 0 < j.1 → T j = M →
      T ⟨N - 1, by omega⟩ = M := by
  intro d; induction d with
  | zero => intro j hj _ hTj; simpa [show j = ⟨N - 1, by omega⟩ from Fin.ext (by omega)] using hTj
  | succ d ih =>
    intro j hj hj0 hTj
    let j1 : Fin N := ⟨j.1 + 1, by omega⟩
    have hj1_mem : j1 ∈ Finset.univ.erase j := Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [j1] at this; omega, Finset.mem_univ j1⟩
    have hterm := erase_sum_all_eq_zero hK_nn (fun a ↦ (hM a).trans_eq hTj.symm)
      (h_int j hj0 (by omega)) hj1_mem
    rcases mul_eq_zero.mp hterm with hK0 | hsub0
    · exact absurd hK0 (hK_link j (by omega)).ne'
    · exact ih j1 (by dsimp [j1]; omega) (by dsimp [j1]; omega) (by linarith)

private lemma max_propagate_left {N : ℕ} (hN : 2 ≤ N) {K : Fin N → Fin N → ℝ}
    (hK_symm : ∀ j l, K j l = K l j) (hK_nn : ∀ j l, 0 ≤ K j l)
    (hK_link : ∀ j : Fin N, ∀ hj : j.1 + 1 < N, 0 < K j ⟨j.1 + 1, hj⟩)
    {T : Fin N → ℝ} {M : ℝ} (hM : ∀ a, T a ≤ M)
    (h_int : ∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
      ∑ l ∈ Finset.univ.erase j, K j l * (T l - T j) = 0) :
    ∀ d : ℕ, ∀ j : Fin N, j.1 = d → j.1 + 1 < N → T j = M →
      T ⟨0, by omega⟩ = M := by
  intro d; induction d with
  | zero => intro j hj _ hTj; simpa [show j = ⟨0, by omega⟩ from Fin.ext hj] using hTj
  | succ d ih =>
    intro j hj hjN hTj
    let j0 : Fin N := ⟨d, by omega⟩
    have hj0_mem : j0 ∈ Finset.univ.erase j := Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [j0] at this; omega, Finset.mem_univ j0⟩
    have hterm := erase_sum_all_eq_zero hK_nn (fun a ↦ (hM a).trans_eq hTj.symm)
      (h_int j (by omega) hjN) hj0_mem
    have hlink : 0 < K j j0 := by
      rw [hK_symm j j0, ← show (⟨j0.1 + 1, by dsimp [j0]; omega⟩ : Fin N) = j from
        Fin.ext (by dsimp [j0]; omega)]
      exact hK_link j0 (by dsimp [j0]; omega)
    rcases mul_eq_zero.mp hterm with hK0 | hsub0
    · exact absurd hK0 hlink.ne'
    · exact ih j0 rfl (by dsimp [j0]; omega) (by linarith)

private lemma le_max_boundary_of_harmonic {N : ℕ} (hN : 2 ≤ N) {K : Fin N → Fin N → ℝ}
    (hK_nn : ∀ j l, 0 ≤ K j l)
    (hK_link : ∀ j : Fin N, ∀ hj : j.1 + 1 < N, 0 < K j ⟨j.1 + 1, hj⟩)
    {T : Fin N → ℝ} (h_int : ∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
      ∑ l ∈ Finset.univ.erase j, K j l * (T l - T j) = 0) :
    ∀ l : Fin N, T l ≤ max (T ⟨0, by omega⟩) (T ⟨N - 1, by omega⟩) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ T Finset.univ_nonempty
  have hbound : T j_max ≤ max (T ⟨0, by omega⟩) (T ⟨N - 1, by omega⟩) := by
    by_cases hj0 : j_max.1 = 0
    · rw [show j_max = ⟨0, by omega⟩ from Fin.ext hj0]; exact le_max_left _ _
    · have hR := max_propagate_right hN hK_nn hK_link (fun a ↦ hj_max a (Finset.mem_univ a))
        h_int (N - 1 - j_max.1) j_max (by omega) (Nat.pos_of_ne_zero hj0) rfl
      rw [← hR]; exact le_max_right _ _
  exact fun l ↦ (hj_max l (Finset.mem_univ l)).trans hbound

private lemma ge_min_boundary_of_harmonic {N : ℕ} (hN : 2 ≤ N) {K : Fin N → Fin N → ℝ}
    (hK_symm : ∀ j l, K j l = K l j) (hK_nn : ∀ j l, 0 ≤ K j l)
    (hK_link : ∀ j : Fin N, ∀ hj : j.1 + 1 < N, 0 < K j ⟨j.1 + 1, hj⟩)
    {T : Fin N → ℝ} (h_int : ∀ j : Fin N, 0 < j.1 → j.1 + 1 < N →
      ∑ l ∈ Finset.univ.erase j, K j l * (T l - T j) = 0) :
    ∀ l : Fin N, min (T ⟨0, by omega⟩) (T ⟨N - 1, by omega⟩) ≤ T l := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ (-T) Finset.univ_nonempty
  have hbound : (-T) j_max ≤ max ((-T) ⟨0, by omega⟩) ((-T) ⟨N - 1, by omega⟩) := by
    by_cases hjN : j_max.1 + 1 = N
    · rw [show j_max = ⟨N - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact le_max_right _ _
    · have hL := max_propagate_left hN hK_symm hK_nn hK_link
        (fun a ↦ hj_max a (Finset.mem_univ a)) (harmonic_neg h_int) j_max.1 j_max rfl
        (by omega) rfl
      rw [← hL]; exact le_max_left _ _
  intro l
  have hl := (hj_max l (Finset.mem_univ l)).trans hbound
  dsimp only [Pi.neg_apply] at hl
  rcases le_max_iff.mp hl with h | h
  · exact min_le_of_left_le (by linarith)
  · exact min_le_of_right_le (by linarith)

/-- **Discrete Maximum Principle**: under symmetric nonnegative couplings with positive NN links
(`2 ≤ N`), the only self-consistent profile with zero boundary temperatures is `T = 0`. -/
theorem eq_zero_of_isSelfConsistentProfile_zero {N : ℕ} (hN : 2 ≤ N) (K : Fin N → Fin N → ℝ)
    (hK_symm : ∀ j l, K j l = K l j) (hK_nn : ∀ j l, 0 ≤ K j l)
    (hK_link : ∀ j : Fin N, ∀ hj : j.1 + 1 < N, 0 < K j ⟨j.1 + 1, hj⟩)
    {T : Fin N → ℝ} (hT : IsSelfConsistentProfile K 0 0 T) :
    T = 0 := by
  ext l
  have hle : T l ≤ 0 := by
    simpa [hT.1 (by omega), hT.2.1 (by omega)] using
      le_max_boundary_of_harmonic hN hK_nn hK_link hT.2.2 l
  have hge : 0 ≤ T l := by
    simpa [hT.1 (by omega), hT.2.1 (by omega)] using
      ge_min_boundary_of_harmonic hN hK_symm hK_nn hK_link hT.2.2 l
  exact le_antisymm hle hge

/-- **Existence and uniqueness** of the discrete Dirichlet self-consistent temperature profile for
any boundary temperatures `(T_L, T_R)` (`2 ≤ N`). -/
theorem existsUnique_isSelfConsistentProfile {N : ℕ} (hN : 2 ≤ N) (K : Fin N → Fin N → ℝ)
    (hK_symm : ∀ j l, K j l = K l j) (hK_nn : ∀ j l, 0 ≤ K j l)
    (hK_link : ∀ j : Fin N, ∀ hj : j.1 + 1 < N, 0 < K j ⟨j.1 + 1, hj⟩)
    (T_L T_R : ℝ) :
    ∃! T : Fin N → ℝ, IsSelfConsistentProfile K T_L T_R T := by
  have huniq : ∀ T₁ T₂ : Fin N → ℝ, IsSelfConsistentProfile K T_L T_R T₁ →
      IsSelfConsistentProfile K T_L T_R T₂ → T₁ = T₂ := fun T₁ T₂ h₁ h₂ ↦
    sub_eq_zero.mp (eq_zero_of_isSelfConsistentProfile_zero hN K hK_symm hK_nn hK_link
      (by simpa using isSelfConsistentProfile_sub h₁ h₂))
  let lift (a b : ℝ) (u : Fin (N - 2) → ℝ) (j : Fin N) : ℝ :=
    if h0 : j.1 = 0 then a else if hN1 : j.1 + 1 = N then b else u ⟨j.1 - 1, by omega⟩
  have hlift_zero (a b u) (h0 : 0 < N) : lift a b u ⟨0, h0⟩ = a := by simp [lift]
  have hlift_last (a b u) (hN1 : N - 1 < N) : lift a b u ⟨N - 1, hN1⟩ = b := by
    simp [lift, show N - 1 ≠ 0 by omega, show N - 1 + 1 = N by omega]
  have hlift_inner (a b u) (i : Fin (N - 2)) : lift a b u ⟨i.1 + 1, by omega⟩ = u i := by
    simp [lift, show i.1 + 1 + 1 ≠ N by omega]
  have hlift_add (u v : Fin (N - 2) → ℝ) (j : Fin N) :
      lift 0 0 (u + v) j = lift 0 0 u j + lift 0 0 v j := by dsimp [lift]; split_ifs <;> simp
  have hlift_smul (c : ℝ) (u : Fin (N - 2) → ℝ) (j : Fin N) :
      lift 0 0 (c • u) j = c * lift 0 0 u j := by dsimp [lift]; split_ifs <;> simp
  have hlift_split (u : Fin (N - 2) → ℝ) (j : Fin N) :
      lift T_L T_R u j = lift T_L T_R 0 j + lift 0 0 u j := by dsimp [lift]; split_ifs <;> simp
  let L : (Fin (N - 2) → ℝ) →ₗ[ℝ] (Fin (N - 2) → ℝ) :=
    { toFun := fun u i ↦ ∑ l ∈ Finset.univ.erase ⟨i.1 + 1, by omega⟩,
        K ⟨i.1 + 1, by omega⟩ l * (lift 0 0 u l - u i)
      map_add' := fun u v ↦ by
        ext i; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [hlift_add]; ring
      map_smul' := fun c u ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [hlift_smul]; ring }
  have hL_inj : Function.Injective L := fun u v huv ↦ by
    have hsub : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hSC : IsSelfConsistentProfile K 0 0 (lift 0 0 (u - v)) := by
      refine ⟨fun h0 ↦ hlift_zero 0 0 (u - v) h0, fun hN1 ↦ hlift_last 0 0 (u - v) hN1, ?_⟩
      intro j hj0 hjN
      let i : Fin (N - 2) := ⟨j.1 - 1, by omega⟩
      have hji : (⟨i.1 + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [i]; omega)
      have hi := congrFun hsub i
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi
      rw [← hlift_inner 0 0 (u - v) i] at hi
      simpa [hji] using hi
    have hw0 := eq_zero_of_isSelfConsistentProfile_zero hN K hK_symm hK_nn hK_link hSC
    ext i
    have hi0 := congrFun hw0 ⟨i.1 + 1, by omega⟩
    rw [hlift_inner, Pi.zero_apply, Pi.sub_apply, sub_eq_zero] at hi0
    exact hi0
  let rhs : Fin (N - 2) → ℝ := fun i ↦ -∑ l ∈ Finset.erase Finset.univ ⟨i.1 + 1, by omega⟩,
    K ⟨i.1 + 1, by omega⟩ l * (lift T_L T_R 0 l - lift T_L T_R 0 ⟨i.1 + 1, by omega⟩)
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hL_inj) rhs
  have hSC_u : IsSelfConsistentProfile K T_L T_R (lift T_L T_R u) := by
    refine ⟨fun h0 ↦ hlift_zero T_L T_R u h0, fun hN1 ↦ hlift_last T_L T_R u hN1, ?_⟩
    intro j hj0 hjN
    let i : Fin (N - 2) := ⟨j.1 - 1, by omega⟩
    have hji : (⟨i.1 + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp [i]; omega)
    have hsplit_sum :
        (∑ l ∈ Finset.univ.erase j, K j l * (lift T_L T_R u l - lift T_L T_R u j)) =
          (∑ l ∈ Finset.univ.erase j, K j l * (lift T_L T_R 0 l - lift T_L T_R 0 j)) +
            L u i := by
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hji, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hu_j : lift 0 0 u j = u i := by rw [← hji, hlift_inner]
      rw [hlift_split u l, hlift_split u j, hu_j]; ring
    rw [hsplit_sum, hu, ← hji]; dsimp [rhs]; ring
  exact ⟨lift T_L T_R u, hSC_u, fun T' hT' ↦ huniq T' _ hT' hSC_u⟩

/-- **Strong Discrete Maximum Principle and Positivity of Forward Heat Flux**: if `T_C < T_H` and
`T` is self-consistent with `(T_H, T_C)`, then `T j < T_H` for `j > 0`, `T_C < T j` for
`j < N - 1`, and `0 < boundaryInjectionFlux K T`. -/
theorem strictBounds_of_isSelfConsistentProfile {N : ℕ} (hN : 2 ≤ N) (K : Fin N → Fin N → ℝ)
    (hK_symm : ∀ j l, K j l = K l j) (hK_nn : ∀ j l, 0 ≤ K j l)
    (hK_link : ∀ j : Fin N, ∀ hj : j.1 + 1 < N, 0 < K j ⟨j.1 + 1, hj⟩)
    {T_H T_C : ℝ} (hT_ord : T_C < T_H) {T : Fin N → ℝ}
    (hT : IsSelfConsistentProfile K T_H T_C T) :
    (∀ j : Fin N, 0 < j.1 → T j < T_H) ∧
      (∀ j : Fin N, j.1 + 1 < N → T_C < T j) ∧
      0 < boundaryInjectionFlux K T := by
  have hT_le : ∀ l : Fin N, T l ≤ T_H := fun l ↦ by
    have h := le_max_boundary_of_harmonic hN hK_nn hK_link hT.2.2 l
    rwa [hT.1 (by omega), hT.2.1 (by omega), max_eq_left hT_ord.le] at h
  have hT_ge : ∀ l : Fin N, T_C ≤ T l := fun l ↦ by
    have h := ge_min_boundary_of_harmonic hN hK_symm hK_nn hK_link hT.2.2 l
    rwa [hT.1 (by omega), hT.2.1 (by omega), min_eq_right hT_ord.le] at h
  have hlt_H : ∀ j : Fin N, 0 < j.1 → T j < T_H := fun j hj0 ↦
    lt_of_le_of_ne (hT_le j) fun hjeq ↦ by
      have hR := max_propagate_right hN hK_nn hK_link hT_le hT.2.2 (N - 1 - j.1) j
        (by omega) hj0 hjeq
      rw [hT.2.1 (by omega)] at hR; linarith
  have hgt_C : ∀ j : Fin N, j.1 + 1 < N → T_C < T j := fun j hjN ↦
    lt_of_le_of_ne (hT_ge j) fun hjeq ↦ by
      have hL := max_propagate_left hN hK_symm hK_nn hK_link
        (fun a ↦ neg_le_neg (hT_ge a)) (harmonic_neg hT.2.2) j.1 j rfl hjN (by simp [hjeq])
      have h0 : (-T) ⟨0, by omega⟩ = -T_H := by simp [hT.1 (by omega)]
      dsimp only [Pi.neg_apply] at h0; rw [h0] at hL; linarith
  refine ⟨hlt_H, hgt_C, ?_⟩
  rw [boundaryInjectionFlux_eq_of_pos (by omega)]
  let β₁ : Fin N := ⟨1, by omega⟩
  have hβ₁_mem : β₁ ∈ Finset.univ.filter (fun β : Fin N ↦ 0 < β.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [β₁]; omega⟩
  have hsplit := Finset.add_sum_erase (Finset.univ.filter (fun β : Fin N ↦ 0 < β.1))
    (fun β ↦ K ⟨0, by omega⟩ β * (T ⟨0, by omega⟩ - T β)) hβ₁_mem
  have hterm_pos : 0 < K ⟨0, by omega⟩ β₁ * (T ⟨0, by omega⟩ - T β₁) := by
    have hK01 : 0 < K ⟨0, by omega⟩ β₁ := hK_link ⟨0, by omega⟩ (by dsimp; omega)
    have hT01 : 0 < T ⟨0, by omega⟩ - T β₁ := by
      rw [hT.1 (by omega)]; exact sub_pos.mpr (hlt_H β₁ (by dsimp [β₁]; omega))
    exact mul_pos hK01 hT01
  have hrest_nn : 0 ≤ ∑ β ∈ (Finset.univ.filter (fun β : Fin N ↦ 0 < β.1)).erase β₁,
      K ⟨0, by omega⟩ β * (T ⟨0, by omega⟩ - T β) :=
    Finset.sum_nonneg fun β hβ ↦ by
      rw [hT.1 (by omega)]
      exact mul_nonneg (hK_nn _ _)
        (sub_nonneg.mpr (hlt_H β (Finset.mem_filter.mp (Finset.mem_of_mem_erase hβ)).2).le)
  rw [← hsplit]
  exact add_pos_of_pos_of_nonneg hterm_pos hrest_nn

/-- **Zero Thermal Rectification for Discrete Dirichlet Conductance Networks**: swapping the
boundary temperatures `(T_H, T_C) ↦ (T_C, T_H)` reflects `T_fwd` and reverses
`boundaryInjectionFlux` exactly (`F_R = -F_L`, `|F_R| = |F_L|`, `F_L + F_R = 0`). -/
theorem zero_thermal_rectification_of_dirichlet {N : ℕ} (hN : 2 ≤ N) (K : Fin N → Fin N → ℝ)
    (hK_symm : ∀ j l, K j l = K l j) (hK_nn : ∀ j l, 0 ≤ K j l)
    (hK_link : ∀ j : Fin N, ∀ hj : j.1 + 1 < N, 0 < K j ⟨j.1 + 1, hj⟩)
    {T_H T_C : ℝ} {T_fwd T_rev : Fin N → ℝ}
    (hfwd : IsSelfConsistentProfile K T_H T_C T_fwd)
    (hrev : IsSelfConsistentProfile K T_C T_H T_rev) :
    (∀ j : Fin N, T_rev j = T_H + T_C - T_fwd j) ∧
      boundaryInjectionFlux K T_rev = -boundaryInjectionFlux K T_fwd ∧
      |boundaryInjectionFlux K T_rev| = |boundaryInjectionFlux K T_fwd| ∧
      boundaryInjectionFlux K T_fwd + boundaryInjectionFlux K T_rev = 0 ∧
      (T_C < T_H →
        0 < boundaryInjectionFlux K T_fwd ∧
        boundaryInjectionFlux K T_rev < 0 ∧
        |boundaryInjectionFlux K T_rev| = boundaryInjectionFlux K T_fwd) := by
  let T_refl : Fin N → ℝ := fun j ↦ T_H + T_C - T_fwd j
  have hT_refl : IsSelfConsistentProfile K T_C T_H T_refl := by
    have hsub := isSelfConsistentProfile_sub (isSelfConsistentProfile_const K (T_H + T_C)) hfwd
    simpa [T_refl, show T_H + T_C - T_H = T_C by ring, show T_H + T_C - T_C = T_H by ring] using
      hsub
  have hrev_eq : T_rev = T_refl := sub_eq_zero.mp (eq_zero_of_isSelfConsistentProfile_zero hN K
    hK_symm hK_nn hK_link (by simpa using isSelfConsistentProfile_sub hrev hT_refl))
  have hpoint : ∀ j : Fin N, T_rev j = T_H + T_C - T_fwd j := fun j ↦ congrFun hrev_eq j
  have hflux_neg : boundaryInjectionFlux K T_rev = -boundaryInjectionFlux K T_fwd := by
    rw [boundaryInjectionFlux_eq_of_pos (by omega), boundaryInjectionFlux_eq_of_pos (by omega),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hpoint ⟨0, by omega⟩, hpoint β, hfwd.1 (by omega)]; ring
  refine ⟨hpoint, hflux_neg, by rw [hflux_neg, abs_neg], by rw [hflux_neg, add_neg_cancel], ?_⟩
  intro hord
  have hpos := (strictBounds_of_isSelfConsistentProfile hN K hK_symm hK_nn hK_link hord hfwd).2.2
  exact ⟨hpos, by linarith, by rw [hflux_neg, abs_neg, abs_of_pos hpos]⟩

/-- **Zero Thermal Rectification for the Rotor Chain (`2023-09-06.tex:69, 82, 495-521`)**: for any
`2 ≤ N`, positive `m, M, ζ`, symmetric `lam` with nonzero NN links, `κ ≠ 0`, and `T_C < T_H`, the
corrected stationary flux `fluxTotalLim` admits unique forward/reverse profiles with zero thermal
rectification (`F_R = -F_L`, `|F_R| = F_L`, `F_L + F_R = 0`). -/
theorem zero_thermal_rectification_rotor_chain {N : ℕ} (hN : 2 ≤ N)
    {m M ζ : Fin N → ℝ} (hm : ∀ j, 0 < m j) (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    {lam : Fin N → Fin N → ℝ} (hlam : ∀ j l, lam j l = lam l j)
    (hlam_nn : ∀ j : Fin N, ∀ hj : j.1 + 1 < N, lam j ⟨j.1 + 1, hj⟩ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) {T_H T_C : ℝ} (hT : T_C < T_H) :
    let K := pairConductance m M ζ lam κ
    (∃! T_fwd : Fin N → ℝ, IsSelfConsistentProfile K T_H T_C T_fwd) ∧
    (∃! T_rev : Fin N → ℝ, IsSelfConsistentProfile K T_C T_H T_rev) ∧
    (∀ T_fwd T_rev : Fin N → ℝ,
      IsSelfConsistentProfile K T_H T_C T_fwd →
      IsSelfConsistentProfile K T_C T_H T_rev →
      let F_L := fluxTotalLim m M ζ T_fwd lam κ ⟨0, by omega⟩
      let F_R := fluxTotalLim m M ζ T_rev lam κ ⟨0, by omega⟩
      (∀ j : Fin N, T_rev j = T_H + T_C - T_fwd j) ∧
        0 < F_L ∧ F_R < 0 ∧ F_R = -F_L ∧ |F_R| = F_L ∧ F_L + F_R = 0) := by
  intro K
  have hK_symm : ∀ j l, K j l = K l j := fun j l ↦ pairConductance_symm m M ζ hlam κ l j
  have hK_nn : ∀ j l, 0 ≤ K j l := fun j l ↦ pairConductance_nonneg hm hM hζ lam κ j l
  have hK_link : ∀ j : Fin N, ∀ hj : j.1 + 1 < N, 0 < K j ⟨j.1 + 1, hj⟩ := fun j hj ↦
    pairConductance_pos hm hM hζ (hlam_nn j hj) hκ
  refine ⟨existsUnique_isSelfConsistentProfile hN K hK_symm hK_nn hK_link T_H T_C,
    existsUnique_isSelfConsistentProfile hN K hK_symm hK_nn hK_link T_C T_H,
    fun T_fwd T_rev hfwd hrev ↦ ?_⟩
  obtain ⟨hpt, hneg, _, _, hpos_fn⟩ :=
    zero_thermal_rectification_of_dirichlet hN K hK_symm hK_nn hK_link hfwd hrev
  have hL : fluxTotalLim m M ζ T_fwd lam κ ⟨0, by omega⟩ = boundaryInjectionFlux K T_fwd :=
    (boundaryInjectionFlux_pairConductance_eq_fluxTotalLim (by omega) T_fwd hm hM hζ hlam κ).symm
  have hR : fluxTotalLim m M ζ T_rev lam κ ⟨0, by omega⟩ = boundaryInjectionFlux K T_rev :=
    (boundaryInjectionFlux_pairConductance_eq_fluxTotalLim (by omega) T_rev hm hM hζ hlam κ).symm
  obtain ⟨hpos, hR_neg, habs⟩ := hpos_fn hT
  refine ⟨hpt, ?_⟩; rw [hL, hR]; exact ⟨hpos, hR_neg, hneg, habs, by linarith⟩

/-- Specialization of `zero_thermal_rectification_rotor_chain` to `m = gradedMass N m₁ mN`. -/
theorem zero_thermal_rectification_graded_mass {N : ℕ} (hN : 2 ≤ N)
    {m₁ mN : ℝ} (hm₁ : 0 < m₁) (hmN : 0 < mN)
    {M ζ : Fin N → ℝ} (hM : ∀ j, 0 < M j) (hζ : ∀ j, 0 < ζ j)
    {lam : Fin N → Fin N → ℝ} (hlam : ∀ j l, lam j l = lam l j)
    (hlam_nn : ∀ j : Fin N, ∀ hj : j.1 + 1 < N, lam j ⟨j.1 + 1, hj⟩ ≠ 0)
    {κ : ℝ} (hκ : κ ≠ 0) {T_H T_C : ℝ} (hT : T_C < T_H) :
    let m := gradedMass N m₁ mN
    let K := pairConductance m M ζ lam κ
    (∃! T_fwd : Fin N → ℝ, IsSelfConsistentProfile K T_H T_C T_fwd) ∧
    (∃! T_rev : Fin N → ℝ, IsSelfConsistentProfile K T_C T_H T_rev) ∧
    (∀ T_fwd T_rev : Fin N → ℝ,
      IsSelfConsistentProfile K T_H T_C T_fwd →
      IsSelfConsistentProfile K T_C T_H T_rev →
      let F_L := fluxTotalLim m M ζ T_fwd lam κ ⟨0, by omega⟩
      let F_R := fluxTotalLim m M ζ T_rev lam κ ⟨0, by omega⟩
      (∀ j : Fin N, T_rev j = T_H + T_C - T_fwd j) ∧
        0 < F_L ∧ F_R < 0 ∧ F_R = -F_L ∧ |F_R| = F_L ∧ F_L + F_R = 0) :=
  zero_thermal_rectification_rotor_chain hN (gradedMass_pos hN hm₁ hmN) hM hζ hlam hlam_nn hκ hT

end MaximumPrinciple

/-! ### 3. Refutation of `N = 16` Rectification, `N = 32` Table Checks, and `N = 4` Witness -/

section RefutationsAndWitness

/-- **Refutation of the `N = 16` Graded-Mass Rectification Claim (`2023-09-06.tex:502-520`)**:
on the exact `N = 16` paper parameters (`m₁ = 1`, `m₁₆ = 1/2`, `M = ζ = κ = 1`, `T_H = 1/5`,
`T_C = 1/10`, and both `ν = -11/100` and `ν = 11/100`), the unique self-consistent profiles yield
`0 < F_L`, `F_R = -F_L`, `|F_R| = F_L`, `F_L + F_R = 0 ≠ 0.00444625`, and
`F_L(-0.11) = F_L(0.11)`. -/
theorem not_gradedMass_nnn_rectification_N16 :
    let m : Fin 16 → ℝ := gradedMass 16 1 (1 / 2)
    let M : Fin 16 → ℝ := fun _ ↦ 1
    let ζ : Fin 16 → ℝ := fun _ ↦ 1
    let κ : ℝ := 1
    let T_H : ℝ := 1 / 5
    let T_C : ℝ := 1 / 10
    let lam_neg : Fin 16 → Fin 16 → ℝ := nnnCoupling 1 (-11 / 100)
    let lam_pos : Fin 16 → Fin 16 → ℝ := nnnCoupling 1 (11 / 100)
    ∃ T_fwd_neg T_rev_neg T_fwd_pos T_rev_pos : Fin 16 → ℝ,
      IsSelfConsistentProfile (pairConductance m M ζ lam_neg κ) T_H T_C T_fwd_neg ∧
      IsSelfConsistentProfile (pairConductance m M ζ lam_neg κ) T_C T_H T_rev_neg ∧
      IsSelfConsistentProfile (pairConductance m M ζ lam_pos κ) T_H T_C T_fwd_pos ∧
      IsSelfConsistentProfile (pairConductance m M ζ lam_pos κ) T_C T_H T_rev_pos ∧
      (∀ T, IsSelfConsistentProfile (pairConductance m M ζ lam_neg κ) T_H T_C T → T = T_fwd_neg) ∧
      (∀ T, IsSelfConsistentProfile (pairConductance m M ζ lam_neg κ) T_C T_H T → T = T_rev_neg) ∧
      (∀ T, IsSelfConsistentProfile (pairConductance m M ζ lam_pos κ) T_H T_C T → T = T_fwd_pos) ∧
      (∀ T, IsSelfConsistentProfile (pairConductance m M ζ lam_pos κ) T_C T_H T → T = T_rev_pos) ∧
      let F_L_neg := fluxTotalLim m M ζ T_fwd_neg lam_neg κ ⟨0, by omega⟩
      let F_R_neg := fluxTotalLim m M ζ T_rev_neg lam_neg κ ⟨0, by omega⟩
      let F_L_pos := fluxTotalLim m M ζ T_fwd_pos lam_pos κ ⟨0, by omega⟩
      let F_R_pos := fluxTotalLim m M ζ T_rev_pos lam_pos κ ⟨0, by omega⟩
      0 < F_L_neg ∧ F_R_neg = -F_L_neg ∧ |F_R_neg| = F_L_neg ∧
        F_L_neg + F_R_neg = 0 ∧ F_L_neg + F_R_neg ≠ (444625 : ℝ) / 100000000 ∧
      0 < F_L_pos ∧ F_R_pos = -F_L_pos ∧ |F_R_pos| = F_L_pos ∧
        F_L_pos + F_R_pos = 0 ∧ F_L_pos + F_R_pos ≠ (444625 : ℝ) / 100000000 ∧
      F_L_neg = F_L_pos := by
  intro m M ζ κ T_H T_C lam_neg lam_pos
  have hm : ∀ j : Fin 16, 0 < m j := gradedMass_pos (by omega) (by norm_num) (by norm_num)
  have hM : ∀ j : Fin 16, 0 < M j := fun _ ↦ by norm_num
  have hζ : ∀ j : Fin 16, 0 < ζ j := fun _ ↦ by norm_num
  have hκ : κ ≠ 0 := by norm_num [κ]
  have hT : T_C < T_H := by norm_num [T_C, T_H]
  have hns : ∀ j l, lam_neg j l = lam_neg l j := nnnCoupling_symm 1 (-11 / 100)
  have hps : ∀ j l, lam_pos j l = lam_pos l j := nnnCoupling_symm 1 (11 / 100)
  have hnn : ∀ j : Fin 16, ∀ hj : j.1 + 1 < 16, lam_neg j ⟨j.1 + 1, hj⟩ ≠ 0 := fun j hj ↦ by
    dsimp only [lam_neg]; rw [nnnCoupling_succ]; norm_num
  have hpn : ∀ j : Fin 16, ∀ hj : j.1 + 1 < 16, lam_pos j ⟨j.1 + 1, hj⟩ ≠ 0 := fun j hj ↦ by
    dsimp only [lam_pos]; rw [nnnCoupling_succ]; norm_num
  obtain ⟨⟨T_fwd_neg, hfn, hfn_u⟩, ⟨T_rev_neg, hrn, hrn_u⟩, hrect_neg⟩ :=
    zero_thermal_rectification_rotor_chain (by omega : 2 ≤ 16) hm hM hζ hns hnn hκ hT
  obtain ⟨⟨T_fwd_pos, hfp, hfp_u⟩, ⟨T_rev_pos, hrp, hrp_u⟩, hrect_pos⟩ :=
    zero_thermal_rectification_rotor_chain (by omega : 2 ≤ 16) hm hM hζ hps hpn hκ hT
  obtain ⟨_, hFLn, _, hFRn_eq, hFRn_abs, hsn⟩ := hrect_neg T_fwd_neg T_rev_neg hfn hrn
  obtain ⟨_, hFLp, _, hFRp_eq, hFRp_abs, hsp⟩ := hrect_pos T_fwd_pos T_rev_pos hfp hrp
  have hK_eq : pairConductance m M ζ lam_neg κ = pairConductance m M ζ lam_pos κ := by
    have hlam_eq : lam_neg = nnnCoupling 1 (-(11 / 100)) := by
      ext j l; simp only [lam_neg, show (-11 : ℝ) / 100 = -(11 / 100) by ring]
    rw [hlam_eq]; exact pairConductance_nnnCoupling_neg m M ζ 1 (11 / 100) κ
  have hT_eq : T_fwd_neg = T_fwd_pos := hfp_u T_fwd_neg (by rwa [← hK_eq])
  have hFL_eq : fluxTotalLim m M ζ T_fwd_neg lam_neg κ ⟨0, by omega⟩ =
      fluxTotalLim m M ζ T_fwd_pos lam_pos κ ⟨0, by omega⟩ := by
    rw [fluxTotalLim_eq_of_symm T_fwd_neg hm hM hζ hns κ ⟨0, by omega⟩,
      fluxTotalLim_eq_of_symm T_fwd_pos hm hM hζ hps κ ⟨0, by omega⟩]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [hK_eq, hT_eq]
  exact ⟨T_fwd_neg, T_rev_neg, T_fwd_pos, T_rev_pos, hfn, hrn, hfp, hrp,
    hfn_u, hrn_u, hfp_u, hrp_u, hFLn, hFRn_eq, hFRn_abs, hsn, by rw [hsn]; norm_num,
    hFLp, hFRp_eq, hFRp_abs, hsp, by rw [hsp]; norm_num, hFL_eq⟩

/-- Exact arithmetic inconsistencies in rows 2, 3, and 4 of the `N = 32` table
(`2023-09-06.tex:510-512`), where `F_L + F_R` disagrees with the printed entries by 10x decimal
shifts. -/
theorem not_table_N32_decimal_shift :
    ((0.0571009 : ℝ) + (-0.00280516) ≠ 0.00290493) ∧
      ((0.0106939 : ℝ) + (-0.0633656) ≠ 0.00435739) ∧
      ((0.0643632 : ℝ) + (-0.00207893) ≠ 0.00435739) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Non-degenerate `N = 4` witness establishing joint satisfiability of all standing hypotheses for
`gradedMass`, `pairConductance`, `IsSelfConsistentProfile`, the strict discrete maximum principle,
and exact zero thermal rectification. -/
theorem exists_thermalRectification_nonvacuity_witness :
    let m : Fin 4 → ℝ := gradedMass 4 2 1
    let M : Fin 4 → ℝ := fun _ ↦ 1
    let ζ : Fin 4 → ℝ := fun _ ↦ 1
    let κ : ℝ := 1
    let lam : Fin 4 → Fin 4 → ℝ := nnnCoupling 1 (-1 / 4)
    let K := pairConductance m M ζ lam κ
    let T_H : ℝ := 1 / 2
    let T_C : ℝ := 1 / 10
    (∀ j : Fin 4, 0 < m j) ∧ StrictAnti m ∧
      (∀ j : Fin 4, 0 < M j) ∧ (∀ j : Fin 4, 0 < ζ j) ∧ κ ≠ 0 ∧
      (∀ j l : Fin 4, lam j l = lam l j) ∧
      (∀ j : Fin 4, ∀ hj : j.1 + 1 < 4, lam j ⟨j.1 + 1, hj⟩ ≠ 0) ∧
      (∀ j l : Fin 4, K j l = K l j) ∧ (∀ j l : Fin 4, 0 ≤ K j l) ∧
      (∀ j : Fin 4, ∀ hj : j.1 + 1 < 4, 0 < K j ⟨j.1 + 1, hj⟩) ∧ T_C < T_H ∧
      ∃ T_fwd T_rev : Fin 4 → ℝ,
        IsSelfConsistentProfile K T_H T_C T_fwd ∧ IsSelfConsistentProfile K T_C T_H T_rev ∧
        (∀ j : Fin 4, 0 < j.1 → T_fwd j < T_H) ∧
        (∀ j : Fin 4, j.1 + 1 < 4 → T_C < T_fwd j) ∧
        0 < fluxTotalLim m M ζ T_fwd lam κ ⟨0, by omega⟩ ∧
        fluxTotalLim m M ζ T_rev lam κ ⟨0, by omega⟩ =
          -fluxTotalLim m M ζ T_fwd lam κ ⟨0, by omega⟩ ∧
        |fluxTotalLim m M ζ T_rev lam κ ⟨0, by omega⟩| =
          fluxTotalLim m M ζ T_fwd lam κ ⟨0, by omega⟩ ∧
        fluxTotalLim m M ζ T_fwd lam κ ⟨0, by omega⟩ +
          fluxTotalLim m M ζ T_rev lam κ ⟨0, by omega⟩ = 0 := by
  intro m M ζ κ lam K T_H T_C
  have hm : ∀ j : Fin 4, 0 < m j := gradedMass_pos (by omega) (by norm_num) (by norm_num)
  have hm_anti : StrictAnti m := gradedMass_strictAnti (by omega) (by norm_num)
  have hM : ∀ j : Fin 4, 0 < M j := fun _ ↦ by norm_num
  have hζ : ∀ j : Fin 4, 0 < ζ j := fun _ ↦ by norm_num
  have hκ : κ ≠ 0 := by norm_num [κ]
  have hlam_symm : ∀ j l, lam j l = lam l j := nnnCoupling_symm 1 (-1 / 4)
  have hlam_nn : ∀ j : Fin 4, ∀ hj : j.1 + 1 < 4, lam j ⟨j.1 + 1, hj⟩ ≠ 0 := fun j hj ↦ by
    dsimp only [lam]; rw [nnnCoupling_succ]; norm_num
  have hK_symm : ∀ j l, K j l = K l j := fun j l ↦ pairConductance_symm m M ζ hlam_symm κ l j
  have hK_nn : ∀ j l, 0 ≤ K j l := fun j l ↦ pairConductance_nonneg hm hM hζ lam κ j l
  have hK_link : ∀ j : Fin 4, ∀ hj : j.1 + 1 < 4, 0 < K j ⟨j.1 + 1, hj⟩ := fun j hj ↦
    pairConductance_pos hm hM hζ (hlam_nn j hj) hκ
  have hT : T_C < T_H := by norm_num [T_C, T_H]
  obtain ⟨⟨T_fwd, hfwd, _⟩, ⟨T_rev, hrev, _⟩, hrect⟩ :=
    zero_thermal_rectification_rotor_chain (by omega : 2 ≤ 4) hm hM hζ hlam_symm hlam_nn hκ hT
  obtain ⟨hlt, hgt, _⟩ :=
    strictBounds_of_isSelfConsistentProfile (by omega : 2 ≤ 4) K hK_symm hK_nn hK_link hT hfwd
  obtain ⟨_, hpos, _, hneg, habs, hsum⟩ := hrect T_fwd T_rev hfwd hrev
  exact ⟨hm, hm_anti, hM, hζ, hκ, hlam_symm, hlam_nn, hK_symm, hK_nn, hK_link, hT,
    T_fwd, T_rev, hfwd, hrev, hlt, hgt, hpos, hneg, habs, hsum⟩

end RefutationsAndWitness

end

end

end Papers.arxiv_2309_03328
