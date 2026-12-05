module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Computing
   the Volume of a Restricted Independent Set Polytope Deterministically", arXiv:2312.03906
   (v1), https://arxiv.org/abs/2312.03906v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2312_03906.Counting
public import Papers.arxiv_2312_03906.PolytopeVolume

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Volume Approximation Algorithm and Quasi-Polynomial Time Guarantee

Formalizes Theorem `\label{main result}` (`sections/definitions.tex:31–44`) and its proof
(`sections/volumes.tex:55–77`) from Gamarnik--Smedira (`arXiv:2312.03906v1`) under standard Lean
axioms, combining `approxZ` (`Counting.lean`) with the lattice-point volume approximation theorem
(`PolytopeVolume.lean`).

## Main declarations

- `approxVolumeWithWork`, `approxVolume`, `approxVolumeWork`: deterministic volume approximation
  algorithm returning `(1 - α) ^ |V|` directly when `1 / 2 ≤ α` and `approxZ / N ^ |V|` when
  `α < 1 / 2`, along with an explicit work counter.
- `approxVolume_rel_error_of_bound`: multiplicative `(1 ± ε)` volume error from the `ε / 4`
  counting and discretization error bounds (`sections/volumes.tex:58`).
- `approxVolume_fqptdas`, `approxVolume_fqptdas_of_two_le`: Theorem `\label{main result}` giving a
  `(1 ± ε)` relative approximation for all `α ∈ (alphaThreshold Δ, 1)` and `ε > 0` in
  `(max(|V|, 2) / min(ε, 1)) ^ (K * (Δ + 1) * log(max(|V|, 2) / min(ε, 1)))` work.
- `approxVolume_one_div_m`: `1 ± 1 / |V|` relative approximation in `|V| ^ (K * (Δ + 1) * log |V|)`
  work (`sections/volumes.tex:55–77`).

## Source correspondence

- `sections/definitions.tex`: Theorem `\label{main result}`
  (lines 31–44).
- `sections/volumes.tex`: proof of Theorem `\label{main result}`
  (lines 55–77).

## Formalization Notes

- For `1 / 2 < α ≤ 1`, `main.tex:127, 246` states the trivial volume formula `(1 / 2) ^ |V|`
  instead of `(1 - α) ^ |V|` (disproved in `Errata.lean`); `approxVolumeWithWork` uses the
  exact value `(1 - α) ^ |V|` when `1 / 2 ≤ α`.
-/

public section

namespace Papers.arxiv_2312_03906

/-! ### 1. Volume Approximation Algorithm with Explicit Work Counter -/

section ApproxVolumeDef

/-- Deterministic volume approximation algorithm, returning
`(estimate, work)`. For `1 / 2 ≤ α` the edge constraints of $\mathcal{P}_{\mathrm{IS}}(G, \alpha)$
are redundant and `(1 - α) ^ |V|` is returned directly; for `α < 1 / 2`, Algorithm 2 (`ApproxZ`)
is evaluated at relaxation parameter `N` and scaled by `N ^ (-|V|)`. -/
noncomputable def approxVolumeWithWork {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) : ℝ × ℕ :=
  if 1 / 2 ≤ α then
    ((1 - α) ^ Fintype.card V, Fintype.card V + 1)
  else
    let res := approxZWithWork G k α N
    (res.1 / (N : ℝ) ^ Fintype.card V, res.2 + 1)

/-- The volume estimate returned by `approxVolumeWithWork`. -/
noncomputable def approxVolume {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  (approxVolumeWithWork G k α N).1

/-- The explicit operation count incurred by `approxVolumeWithWork`. -/
noncomputable def approxVolumeWork {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) : ℕ :=
  (approxVolumeWithWork G k α N).2

lemma approxVolume_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) :
    approxVolume G k α N = (approxVolumeWithWork G k α N).1 := by rfl

lemma approxVolumeWork_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (α : ℝ) (N : ℕ) :
    approxVolumeWork G k α N = (approxVolumeWithWork G k α N).2 := by rfl

lemma approxVolume_of_half_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {α : ℝ} (hα : 1 / 2 ≤ α) (N : ℕ) :
    approxVolume G k α N = (1 - α) ^ Fintype.card V := by
  rw [approxVolume_def, approxVolumeWithWork, ite_eq_left hα]

lemma approxVolumeWork_of_half_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {α : ℝ} (hα : 1 / 2 ≤ α) (N : ℕ) :
    approxVolumeWork G k α N = Fintype.card V + 1 := by
  rw [approxVolumeWork_def, approxVolumeWithWork, ite_eq_left hα]

lemma approxVolume_of_lt_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {α : ℝ} (hα : α < 1 / 2) (N : ℕ) :
    approxVolume G k α N = approxZ G k α N / (N : ℝ) ^ Fintype.card V := by
  rw [approxVolume_def, approxVolumeWithWork, ite_eq_right (not_le.mpr hα), approxZ_def]

lemma approxVolumeWork_of_lt_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {α : ℝ} (hα : α < 1 / 2) (N : ℕ) :
    approxVolumeWork G k α N = approxZWork G k α N + 1 := by
  rw [approxVolumeWork_def, approxVolumeWithWork, ite_eq_right (not_le.mpr hα), approxZWork_def]

end ApproxVolumeDef

/-! ### 2. Relative Error Bridge from Counting to Volume -/

section VolumeErrorBridge

/-- Combining the discretization bound `|V| / (α N) ≤ ε / 4` (`PolytopeVolume.lean`) with a
`(1 ± ε / 4)` approximation to `Z(G, α, N)` (`Counting.lean`) yields a `(1 ± ε)` relative
approximation to `polytopeVolume (restrictedIndepSetPolytope G α)`. -/
theorem approxVolume_rel_error_of_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hmN : (Fintype.card V : ℝ) / (α * (N : ℝ)) ≤ ε / 4)
    (hZ_pos : 0 < (partitionFn G Finset.univ (allowedUpper α N) N (fun _ ↦ none) : ℝ))
    (hZ_low : 1 - ε / 4 ≤ approxZ G k α N /
      (partitionFn G Finset.univ (allowedUpper α N) N (fun _ ↦ none) : ℝ))
    (hZ_high : approxZ G k α N /
      (partitionFn G Finset.univ (allowedUpper α N) N (fun _ ↦ none) : ℝ) ≤ 1 + ε / 4) :
    let vol : ℝ := polytopeVolume (restrictedIndepSetPolytope G α)
    0 < vol ∧
      1 - ε ≤ approxVolume G k α N / vol ∧
      approxVolume G k α N / vol ≤ 1 + ε := by
  intro vol
  let Z : ℝ := (partitionFn G Finset.univ (allowedUpper α N) N (fun _ ↦ none) : ℝ)
  have hvol_pos : 0 < vol :=
    polytopeVolume_restrictedIndepSetPolytope_pos G (by linarith)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ Fintype.card V := pow_pos hNR_pos _
  have hscaled_pos : 0 < (N : ℝ) ^ Fintype.card V * vol := mul_pos hpow_pos hvol_pos
  obtain ⟨hpoly_low, hpoly_high⟩ :=
    polytopeVolume_restrictedIndepSetPolytope_approx G hN hα0 hα1.le
  have hpoly_low' :
      (1 - (Fintype.card V : ℝ) / (α * (N : ℝ))) * Z ≤ (N : ℝ) ^ Fintype.card V * vol :=
    hpoly_low
  have hpoly_high' : (N : ℝ) ^ Fintype.card V * vol ≤ Z := hpoly_high
  have h1e_pos : 0 < 1 - ε / 4 := by linarith
  have hscaled_low : (1 - ε / 4) * Z ≤ (N : ℝ) ^ Fintype.card V * vol := by
    have hcoeff : 1 - ε / 4 ≤ 1 - (Fintype.card V : ℝ) / (α * (N : ℝ)) := by linarith
    exact le_trans (mul_le_mul_of_nonneg_right hcoeff hZ_pos.le) hpoly_low'
  have hZ_low_mul : (1 - ε / 4) * Z ≤ approxZ G k α N := by
    rwa [le_div_iff₀ hZ_pos] at hZ_low
  have hZ_high_mul : approxZ G k α N ≤ (1 + ε / 4) * Z := by
    rwa [div_le_iff₀ hZ_pos] at hZ_high
  have hratio_eq :
      approxVolume G k α N / vol = approxZ G k α N / ((N : ℝ) ^ Fintype.card V * vol) := by
    rw [approxVolume_of_lt_half G k hα1, div_div, mul_comm ((N : ℝ) ^ Fintype.card V) vol]
  refine ⟨hvol_pos, ?_, ?_⟩
  · rw [hratio_eq, le_div_iff₀ hscaled_pos]
    have h1 :
        (1 - ε) * ((N : ℝ) ^ Fintype.card V * vol) ≤
          (1 - ε / 4) * ((N : ℝ) ^ Fintype.card V * vol) :=
      mul_le_mul_of_nonneg_right (by linarith) hscaled_pos.le
    have h2 : (1 - ε / 4) * ((N : ℝ) ^ Fintype.card V * vol) ≤ (1 - ε / 4) * Z :=
      mul_le_mul_of_nonneg_left hpoly_high' h1e_pos.le
    exact le_trans h1 (le_trans h2 hZ_low_mul)
  · rw [hratio_eq, div_le_iff₀ hscaled_pos]
    have hquad : 1 + ε / 4 ≤ (1 + ε) * (1 - ε / 4) := by
      have hsq : ε ^ 2 ≤ ε := by nlinarith
      nlinarith
    have h1 : approxZ G k α N ≤ (1 + ε / 4) * Z := hZ_high_mul
    have h2 : (1 + ε / 4) * Z ≤ ((1 + ε) * (1 - ε / 4)) * Z :=
      mul_le_mul_of_nonneg_right hquad hZ_pos.le
    have h3 : ((1 + ε) * (1 - ε / 4)) * Z = (1 + ε) * ((1 - ε / 4) * Z) := by ring
    have h4 : (1 + ε) * ((1 - ε / 4) * Z) ≤ (1 + ε) * ((N : ℝ) ^ Fintype.card V * vol) :=
      mul_le_mul_of_nonneg_left hscaled_low (by linarith)
    exact le_trans h1 (le_trans h2 (le_trans (le_of_eq h3) h4))

end VolumeErrorBridge

/-! ### 3. Main Quasi-Polynomial Deterministic Volume Approximation Theorems -/

section MainTheorems

/-- Helper converting a positive real upper bound `C * X` (with `2 ≤ C` and `2 ≤ X`) into a power
of `X`. -/
private lemma mul_le_rpow_of_two_le {C X : ℝ} (hC : 2 ≤ C) (hX : 2 ≤ X) :
    C * X ≤ X ^ (Real.log C / Real.log 2 + 1) := by
  have hCpos : 0 < C := by linarith
  have hXpos : 0 < X := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogC_nn : 0 ≤ Real.log C := (Real.log_pos (by linarith)).le
  have hlog2_le_X : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hlogC_le : Real.log C ≤ (Real.log C / Real.log 2) * Real.log X := by
    calc
      Real.log C = (Real.log C / Real.log 2) * Real.log 2 :=
          (div_mul_cancel₀ _ hlog2_pos.ne').symm
      _ ≤ (Real.log C / Real.log 2) * Real.log X :=
          mul_le_mul_of_nonneg_left hlog2_le_X (div_nonneg hlogC_nn hlog2_pos.le)
  have hexp_eq : C * X = Real.exp (Real.log C + Real.log X) := by
    rw [Real.exp_add, Real.exp_log hCpos, Real.exp_log hXpos]
  rw [hexp_eq, Real.rpow_def_of_pos hXpos, Real.exp_le_exp]
  calc
    Real.log C + Real.log X ≤ (Real.log C / Real.log 2) * Real.log X + Real.log X :=
        add_le_add hlogC_le le_rfl
    _ = Real.log X * (Real.log C / Real.log 2 + 1) := by ring

/-- **Theorem (Approximating the Volume of $\mathcal{P}_{\mathrm{IS}}(G, \alpha)$)**
(`\label{main result}`, `sections/definitions.tex:31–44`, `sections/volumes.tex:55–77`):
for any maximum degree `Δ` and `α ∈ (alphaThreshold Δ, 1)`, there exists a constant `K > 0` such
that for every finite graph `G` with maximum degree `≤ Δ` and every `ε > 0`, `approxVolume`
outputs a `(1 ± ε)` relative approximation to `polytopeVolume (restrictedIndepSetPolytope G α)`
in quasi-polynomial work
`(max(|V|, 2) / min(ε, 1)) ^ (K * (Δ + 1) * log(max(|V|, 2) / min(ε, 1)))`. -/
theorem approxVolume_fqptdas (Δ : ℕ) {α : ℝ} (hα : alphaThreshold Δ < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ w, G.degree w ≤ Δ) →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ k N : ℕ, 1 ≤ N ∧
            let vol := polytopeVolume (restrictedIndepSetPolytope G α)
            0 < vol ∧
            1 - ε ≤ approxVolume G k α N / vol ∧
            approxVolume G k α N / vol ≤ 1 + ε ∧
            (approxVolumeWork G k α N : ℝ) ≤
              (max (Fintype.card V : ℝ) 2 / min ε 1) ^
                (K * ((Δ : ℝ) + 1) * Real.log (max (Fintype.card V : ℝ) 2 / min ε 1)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hα_half : 1 / 2 ≤ α
  · refine ⟨2 / Real.log 2, by positivity, ?_⟩
    intro V _ _ G _ _ ε hε
    refine ⟨0, 1, le_rfl, ?_⟩
    intro vol
    have hvol_eq : vol = (1 - α) ^ Fintype.card V :=
      polytopeVolume_restrictedIndepSetPolytope_of_half_le G hα_half hα1.le
    have hvol_pos : 0 < vol :=
      polytopeVolume_restrictedIndepSetPolytope_pos G hα1
    have hrat : approxVolume G 0 α 1 / vol = 1 := by
      rw [approxVolume_of_half_le G 0 hα_half 1, ← hvol_eq, div_self hvol_pos.ne']
    let m₂ : ℝ := max (Fintype.card V : ℝ) 2
    let ε₀ : ℝ := min ε 1
    let X : ℝ := m₂ / ε₀
    have hm2 : 2 ≤ m₂ := le_max_right _ _
    have hε₀pos : 0 < ε₀ := lt_min hε one_pos
    have hε₀1 : ε₀ ≤ 1 := min_le_right ε 1
    have hm2_le_X : m₂ ≤ X := by
      dsimp only [X]
      exact le_div_self (by linarith) hε₀pos hε₀1
    have hX2 : 2 ≤ X := le_trans hm2 hm2_le_X
    have hwork_le_X2 : (approxVolumeWork G 0 α 1 : ℝ) ≤ X ^ (2 : ℝ) := by
      rw [approxVolumeWork_of_half_le G 0 hα_half 1]
      push_cast
      have hm_le_m2 : (Fintype.card V : ℝ) ≤ m₂ := le_max_left _ _
      calc
        (Fintype.card V : ℝ) + 1 ≤ m₂ + 1 := by linarith
        _ ≤ m₂ + m₂ := by linarith
        _ = 2 * m₂ := by ring
        _ ≤ m₂ * m₂ := mul_le_mul_of_nonneg_right hm2 (by linarith)
        _ ≤ X * X := mul_le_mul hm2_le_X hm2_le_X (by linarith) (by linarith)
        _ = X ^ (2 : ℝ) := by norm_cast; rw [sq]
    have hexp_le : (2 : ℝ) ≤ (2 / Real.log 2) * ((Δ : ℝ) + 1) * Real.log X := by
      have hlog2_le_X : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
      have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log X := by
        calc
          (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := (one_div_mul_cancel hlog2_pos.ne').symm
          _ ≤ (1 / Real.log 2) * Real.log X := mul_le_mul_of_nonneg_left hlog2_le_X (by positivity)
      have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Δ]
      have h1_le_mul : (1 : ℝ) ≤ ((1 / Real.log 2) * Real.log X) * ((Δ : ℝ) + 1) := by
        calc
          (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ ((1 / Real.log 2) * Real.log X) * ((Δ : ℝ) + 1) :=
              mul_le_mul h1_le hΔ1 zero_le_one (by positivity)
      have hmul := mul_le_mul_of_nonneg_left h1_le_mul (by norm_num : (0 : ℝ) ≤ 2)
      calc
        (2 : ℝ) = 2 * 1 := by ring
        _ ≤ 2 * (((1 / Real.log 2) * Real.log X) * ((Δ : ℝ) + 1)) := hmul
        _ = (2 / Real.log 2) * ((Δ : ℝ) + 1) * Real.log X := by ring
    have hwork_rpow : (approxVolumeWork G 0 α 1 : ℝ) ≤
        X ^ ((2 / Real.log 2) * ((Δ : ℝ) + 1) * Real.log X) :=
      le_trans hwork_le_X2 (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le)
    refine ⟨hvol_pos, by rw [hrat]; linarith, by rw [hrat]; linarith, hwork_rpow⟩
  · have hα_lt : α < 1 / 2 := lt_of_not_ge hα_half
    have hα0 : 0 < α := by
      by_cases hΔ : Δ = 0
      · subst hΔ; rwa [alphaThreshold_zero] at hα
      · exact lt_trans (alphaThreshold_pos (Nat.pos_of_ne_zero hΔ)) hα
    obtain ⟨N₀, hN₀2, K₁, hK₁pos, hcount⟩ := approxZ_eps Δ hα hα_lt.le
    let C : ℝ := max (N₀ : ℝ) (4 / α + 1)
    have hN₀R : (2 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀2
    have hC2 : 2 ≤ C := le_trans hN₀R (le_max_left _ _)
    have h4C8 : 8 ≤ 4 * C := by linarith
    let A : ℝ := Real.log C / Real.log 2 + 1
    let B : ℝ := Real.log (4 * C) / Real.log 2 + 2
    let K : ℝ := 1 / Real.log 2 + A * K₁ * B
    have hlogC_nn : 0 ≤ Real.log C := (Real.log_pos (by linarith)).le
    have hlog4C_nn : 0 ≤ Real.log (4 * C) := (Real.log_pos (by linarith)).le
    have hApos : 0 < A := by dsimp only [A]; positivity
    have hBpos : 0 < B := by dsimp only [B]; positivity
    have hKpos : 0 < K := by dsimp only [K]; positivity
    refine ⟨K, hKpos, ?_⟩
    intro V _ _ G _ hΔ ε hε
    let m₂ : ℝ := max (Fintype.card V : ℝ) 2
    let ε₀ : ℝ := min ε 1
    let X : ℝ := m₂ / ε₀
    have hm2 : 2 ≤ m₂ := le_max_right _ _
    have hε₀pos : 0 < ε₀ := lt_min hε one_pos
    have hε₀1 : ε₀ ≤ 1 := min_le_right ε 1
    have hX2 : 2 ≤ X := by
      have hm2_le_X : m₂ ≤ X := le_div_self (by linarith) hε₀pos hε₀1
      exact le_trans hm2 hm2_le_X
    have hXpos : 0 < X := by linarith
    let N : ℕ := max N₀ (Nat.ceil (4 * X / α))
    have hN₀N : N₀ ≤ N := le_max_left _ _
    have hN2 : 2 ≤ N := le_trans hN₀2 hN₀N
    have hN1 : 1 ≤ N := by omega
    have hNpos : 0 < N := by omega
    have hNR_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hmN : (Fintype.card V : ℝ) / (α * (N : ℝ)) ≤ ε₀ / 4 := by
      have hceil_le : 4 * X / α ≤ (N : ℝ) := by
        have h1 : 4 * X / α ≤ (Nat.ceil (4 * X / α) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (4 * X / α) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast le_max_right N₀ (Nat.ceil (4 * X / α))
        exact le_trans h1 h2
      have hm_le_m2 : (Fintype.card V : ℝ) ≤ m₂ := le_max_left _ _
      have hprod : 4 * m₂ ≤ α * (N : ℝ) * ε₀ := by
        have hmul : 4 * X ≤ α * (N : ℝ) := by
          have := mul_le_mul_of_nonneg_left hceil_le hα0.le
          have heq : α * (4 * X / α) = 4 * X := mul_div_cancel₀ _ hα0.ne'
          linarith
        have hmul2 := mul_le_mul_of_nonneg_right hmul hε₀pos.le
        have hXeq : 4 * X * ε₀ = 4 * m₂ := by
          dsimp only [X]
          field_simp [hε₀pos.ne']
        linarith
      rw [div_le_div_iff₀ (mul_pos hα0 (Nat.cast_pos.mpr hNpos)) (by norm_num)]
      linarith
    have hδpos : 0 < ε₀ / 4 := by positivity
    have hδ1 : ε₀ / 4 ≤ 1 := by linarith
    obtain ⟨k, _, hZpos, hZlow, hZhigh, hZwork⟩ := hcount G hΔ N hN₀N hδpos
    have hmin_eq : min (ε₀ / 4) 1 = ε₀ / 4 := min_eq_left hδ1
    obtain ⟨hvol_pos, hVlow, hVhigh⟩ :=
      approxVolume_rel_error_of_bound G k hα0 hα_lt hNpos hε₀pos hε₀1 hmN hZpos hZlow hZhigh
    have hVlow' :
        1 - ε ≤ approxVolume G k α N / polytopeVolume (restrictedIndepSetPolytope G α) :=
      le_trans (by linarith [min_le_left ε 1]) hVlow
    have hVhigh' :
        approxVolume G k α N / polytopeVolume (restrictedIndepSetPolytope G α) ≤ 1 + ε :=
      le_trans hVhigh (by linarith [min_le_left ε 1])
    have hNR_le_CX : (N : ℝ) ≤ C * X := by
      have h1 : (N₀ : ℝ) ≤ C * X := by
        have hN₀_le_C : (N₀ : ℝ) ≤ C := le_max_left _ _
        have hX1 : 1 ≤ X := by linarith
        nlinarith [hN₀R]
      have h2 : (Nat.ceil (4 * X / α) : ℝ) ≤ C * X := by
        have hceil_lt : (Nat.ceil (4 * X / α) : ℝ) < 4 * X / α + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have h1_le_X : 1 ≤ X := by linarith
        have hsum : 4 * X / α + 1 ≤ (4 / α + 1) * X := by
          have : 4 * X / α + 1 ≤ (4 / α) * X + 1 * X := by
            have heq : 4 * X / α = (4 / α) * X := by ring
            linarith
          linarith
        have hC_ge : 4 / α + 1 ≤ C := le_max_right _ _
        have hmul : (4 / α + 1) * X ≤ C * X := mul_le_mul_of_nonneg_right hC_ge hXpos.le
        linarith
      have hmax : (N : ℝ) = max (N₀ : ℝ) (Nat.ceil (4 * X / α) : ℝ) := by
        dsimp only [N]
        push_cast
        rfl
      rw [hmax]
      exact max_le h1 h2
    have hNR_rpow : (N : ℝ) ≤ X ^ A := le_trans hNR_le_CX (mul_le_rpow_of_two_le hC2 hX2)
    have hlog2_le_X : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
    have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le hlog2_pos hlog2_le_X
    have harg_le : m₂ * (N : ℝ) / min (ε₀ / 4) 1 ≤ (4 * C) * X ^ 2 := by
      rw [hmin_eq]
      calc
        m₂ * (N : ℝ) / (ε₀ / 4) = 4 * X * (N : ℝ) := by
            dsimp only [X]; field_simp [hε₀pos.ne']
        _ ≤ 4 * X * (C * X) := mul_le_mul_of_nonneg_left hNR_le_CX (by positivity)
        _ = (4 * C) * X ^ 2 := by ring
    have harg_pos : 0 < m₂ * (N : ℝ) / min (ε₀ / 4) 1 := by
      rw [hmin_eq]; positivity
    have hlog_arg_le : Real.log (m₂ * (N : ℝ) / min (ε₀ / 4) 1) ≤ B * Real.log X := by
      have hle := Real.log_le_log harg_pos harg_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at hle
      have hlog4C_le : Real.log (4 * C) ≤ (Real.log (4 * C) / Real.log 2) * Real.log X := by
        calc
          Real.log (4 * C) = (Real.log (4 * C) / Real.log 2) * Real.log 2 :=
              (div_mul_cancel₀ _ hlog2_pos.ne').symm
          _ ≤ (Real.log (4 * C) / Real.log 2) * Real.log X :=
              mul_le_mul_of_nonneg_left hlog2_le_X (div_nonneg hlog4C_nn hlog2_pos.le)
      calc
        Real.log (m₂ * (N : ℝ) / min (ε₀ / 4) 1) ≤ Real.log (4 * C) + 2 * Real.log X := hle
        _ ≤ (Real.log (4 * C) / Real.log 2) * Real.log X + 2 * Real.log X :=
            add_le_add hlog4C_le le_rfl
        _ = B * Real.log X := by dsimp only [B]; ring
    have hZwork_X : (approxZWork G k α N : ℝ) ≤
        X ^ ((A * K₁ * B) * ((Δ : ℝ) + 1) * Real.log X) := by
      have hexp_le : K₁ * ((Δ : ℝ) + 1) * Real.log (m₂ * (N : ℝ) / min (ε₀ / 4) 1) ≤
          K₁ * ((Δ : ℝ) + 1) * (B * Real.log X) :=
        mul_le_mul_of_nonneg_left hlog_arg_le (by positivity)
      have h1 :
          (approxZWork G k α N : ℝ) ≤ (N : ℝ) ^ (K₁ * ((Δ : ℝ) + 1) * (B * Real.log X)) :=
        le_trans hZwork (Real.rpow_le_rpow_of_exponent_le hNR_ge1 hexp_le)
      have h2 : (N : ℝ) ^ (K₁ * ((Δ : ℝ) + 1) * (B * Real.log X)) ≤
          (X ^ A) ^ (K₁ * ((Δ : ℝ) + 1) * (B * Real.log X)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hNR_rpow (by positivity)
      have h3 : (X ^ A) ^ (K₁ * ((Δ : ℝ) + 1) * (B * Real.log X)) =
          X ^ ((A * K₁ * B) * ((Δ : ℝ) + 1) * Real.log X) := by
        rw [← Real.rpow_mul hXpos.le]
        congr 1
        ring
      exact le_trans h1 (h3 ▸ h2)
    have h2_le_X_exp : (2 : ℝ) ≤ X ^ ((1 / Real.log 2) * ((Δ : ℝ) + 1) * Real.log X) := by
      have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * ((Δ : ℝ) + 1) * Real.log X := by
        have h1_log : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log X := by
          calc
            (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := (one_div_mul_cancel hlog2_pos.ne').symm
            _ ≤ (1 / Real.log 2) * Real.log X :=
                mul_le_mul_of_nonneg_left hlog2_le_X (by positivity)
        have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Δ]
        calc
          (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ ((1 / Real.log 2) * Real.log X) * ((Δ : ℝ) + 1) :=
              mul_le_mul h1_log hΔ1 zero_le_one (by positivity)
          _ = (1 / Real.log 2) * ((Δ : ℝ) + 1) * Real.log X := by ring
      calc
        (2 : ℝ) ≤ X := hX2
        _ = X ^ (1 : ℝ) := (Real.rpow_one X).symm
        _ ≤ X ^ ((1 / Real.log 2) * ((Δ : ℝ) + 1) * Real.log X) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) h1_le
    have h1_le_Z_X : (1 : ℝ) ≤ X ^ ((A * K₁ * B) * ((Δ : ℝ) + 1) * Real.log X) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hwork_bound : (approxVolumeWork G k α N : ℝ) ≤ X ^ (K * ((Δ : ℝ) + 1) * Real.log X) := by
      rw [approxVolumeWork_of_lt_half G k hα_lt N]
      calc
        ((approxZWork G k α N + 1 : ℕ) : ℝ) = (approxZWork G k α N : ℝ) + 1 := by push_cast; rfl
        _ ≤ X ^ ((A * K₁ * B) * ((Δ : ℝ) + 1) * Real.log X) +
              X ^ ((A * K₁ * B) * ((Δ : ℝ) + 1) * Real.log X) := add_le_add hZwork_X h1_le_Z_X
        _ = 2 * X ^ ((A * K₁ * B) * ((Δ : ℝ) + 1) * Real.log X) := by ring
        _ ≤ X ^ ((1 / Real.log 2) * ((Δ : ℝ) + 1) * Real.log X) *
              X ^ ((A * K₁ * B) * ((Δ : ℝ) + 1) * Real.log X) :=
            mul_le_mul_of_nonneg_right h2_le_X_exp (by positivity)
        _ = X ^ ((1 / Real.log 2) * ((Δ : ℝ) + 1) * Real.log X +
              (A * K₁ * B) * ((Δ : ℝ) + 1) * Real.log X) :=
            (Real.rpow_add hXpos _ _).symm
        _ = X ^ (K * ((Δ : ℝ) + 1) * Real.log X) := by
            congr 1; dsimp only [K]; ring
    exact ⟨k, N, hN1, hvol_pos, hVlow', hVhigh', hwork_bound⟩

/-- Exact `(|V| / ε) ^ (K * (Δ + 1) * log(|V| / ε))` specialization of Theorem `\label{main result}`
when `2 ≤ |V|` and `0 < ε ≤ 1`. -/
theorem approxVolume_fqptdas_of_two_le (Δ : ℕ) {α : ℝ} (hα : alphaThreshold Δ < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ w, G.degree w ≤ Δ) → 2 ≤ Fintype.card V →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
          ∃ k N : ℕ, 1 ≤ N ∧
            let vol := polytopeVolume (restrictedIndepSetPolytope G α)
            0 < vol ∧
            1 - ε ≤ approxVolume G k α N / vol ∧
            approxVolume G k α N / vol ≤ 1 + ε ∧
            (approxVolumeWork G k α N : ℝ) ≤
              ((Fintype.card V : ℝ) / ε) ^
                (K * ((Δ : ℝ) + 1) * Real.log ((Fintype.card V : ℝ) / ε)) := by
  obtain ⟨K, hK, hmain⟩ := approxVolume_fqptdas Δ hα hα1
  refine ⟨K, hK, ?_⟩
  intro V _ _ G _ hΔ hm2 ε hε hε1
  obtain ⟨k, N, hN, hvol, hlow, hhigh, hwork⟩ := hmain G hΔ hε
  have hm2R : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm2
  rw [max_eq_left hm2R, min_eq_left hε1] at hwork
  exact ⟨k, N, hN, hvol, hlow, hhigh, hwork⟩

/-- **Proof specialization from Section 6** (`sections/volumes.tex:55–77`): setting `ε = 1 / |V|`
for `|V| ≥ 2` produces a `(1 ± 1 / |V|)`-approximation to `polytopeVolume` in
`|V| ^ (K * (Δ + 1) * log |V|)` work. -/
theorem approxVolume_one_div_m (Δ : ℕ) {α : ℝ} (hα : alphaThreshold Δ < α) (hα1 : α < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ w, G.degree w ≤ Δ) → 2 ≤ Fintype.card V →
        ∃ k N : ℕ, 1 ≤ N ∧
          let m : ℝ := (Fintype.card V : ℝ)
          let vol := polytopeVolume (restrictedIndepSetPolytope G α)
          0 < vol ∧
          1 - 1 / m ≤ approxVolume G k α N / vol ∧
          approxVolume G k α N / vol ≤ 1 + 1 / m ∧
          (approxVolumeWork G k α N : ℝ) ≤ m ^ (K * ((Δ : ℝ) + 1) * Real.log m) := by
  obtain ⟨K, hK, htwo⟩ := approxVolume_fqptdas_of_two_le Δ hα hα1
  refine ⟨4 * K, by linarith, ?_⟩
  intro V _ _ G _ hΔ hm2
  let m : ℝ := (Fintype.card V : ℝ)
  have hm2R : (2 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hm2
  have hmpos : 0 < m := by linarith
  have hε0 : 0 < (1 : ℝ) / m := by positivity
  have hε1 : (1 : ℝ) / m ≤ 1 := div_le_one_of_le₀ (by linarith) hmpos.le
  obtain ⟨k, N, hN, hvol, hlow, hhigh, hwork⟩ := htwo G hΔ hm2 hε0 hε1
  have harg : m / (1 / m) = m ^ 2 := by
    rw [div_div_eq_mul_div, div_one, sq]
  have hwork' : (approxVolumeWork G k α N : ℝ) ≤ m ^ (4 * K * ((Δ : ℝ) + 1) * Real.log m) := by
    rw [harg, Real.log_pow, Nat.cast_ofNat] at hwork
    have hrpow :
        (m ^ 2) ^ (K * ((Δ : ℝ) + 1) * (2 * Real.log m)) =
          m ^ (4 * K * ((Δ : ℝ) + 1) * Real.log m) := by
      have heq : (m ^ 2) = m ^ (2 : ℝ) := by norm_cast
      rw [heq, ← Real.rpow_mul hmpos.le]
      congr 1
      ring
    rwa [hrpow] at hwork
  exact ⟨k, N, hN, hvol, hlow, hhigh, hwork'⟩

/-- Non-vacuity witness for `approxVolume_fqptdas_of_two_le` in the non-trivial regime
`alphaThreshold 3 < α < 1 / 2`: the `3`-regular complete graph `K_4 = (⊤ : SimpleGraph (Fin 4))`
with `α = 488 / 1000` and `ε = 1 / 4` satisfies every standing and local hypothesis simultaneously
and attains the `(1 ± 1 / 4)` relative volume approximation and quasi-polynomial work bound. -/
theorem approxVolume_nonvacuity_k4 :
    (∀ w : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree w = 3) ∧
    2 ≤ Fintype.card (Fin 4) ∧
    alphaThreshold 3 < (488 / 1000 : ℝ) ∧
    (488 / 1000 : ℝ) < 1 / 2 ∧
    ∃ K : ℝ, 0 < K ∧ ∃ k N : ℕ, 1 ≤ N ∧
      let vol :=
        polytopeVolume (restrictedIndepSetPolytope (⊤ : SimpleGraph (Fin 4)) (488 / 1000))
      0 < vol ∧
      1 - (1 / 4 : ℝ) ≤
        approxVolume (⊤ : SimpleGraph (Fin 4)) k (488 / 1000) N / vol ∧
      approxVolume (⊤ : SimpleGraph (Fin 4)) k (488 / 1000) N / vol ≤
        1 + (1 / 4 : ℝ) ∧
      (approxVolumeWork (⊤ : SimpleGraph (Fin 4)) k (488 / 1000) N : ℝ) ≤
        ((Fintype.card (Fin 4) : ℝ) / (1 / 4 : ℝ)) ^
          (K * ((3 : ℝ) + 1) * Real.log ((Fintype.card (Fin 4) : ℝ) / (1 / 4 : ℝ))) := by
  have hdeg : ∀ w : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree w = 3 := fun w ↦ by
    fin_cases w <;> decide
  have hcard : 2 ≤ Fintype.card (Fin 4) := by decide
  have hα := alphaThreshold_three_bounds.2
  have hα_half : (488 / 1000 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (488 / 1000 : ℝ) < 1 := by norm_num
  obtain ⟨K, hK, hmain⟩ := approxVolume_fqptdas_of_two_le 3 hα hα1
  obtain ⟨k, N, hN, hvol, hlow, hhigh, hwork⟩ :=
    hmain (⊤ : SimpleGraph (Fin 4)) (fun w ↦ (hdeg w).le) hcard (ε := 1 / 4) (by norm_num)
      (by norm_num)
  exact ⟨hdeg, hcard, hα, hα_half, K, hK, k, N, hN, hvol, hlow, hhigh, hwork⟩

end MainTheorems

end Papers.arxiv_2312_03906
