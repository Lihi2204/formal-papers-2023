/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Johnston, Michael Tait, "Extremal
   values for the spectral radius of the normalized distance Laplacian", arXiv:2302.11459v1,
   https://arxiv.org/abs/2302.11459v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11459.Preliminaries
public import Papers.arxiv_2302_11459.Optimization

/-!
# Section 4.2 Extremal Spectral Bounds, Quadratic Pair Lower Bounds, and Diameter Rigidity

This module formalizes Section 4 (`ll. 226–232`) and the core extremal bounds of Section 4.2
(`ll. 296–394`) of `paper.tex`, together with the partial
vertex transmission `subTransmission` used in `NaturalConditions.lean`:
- **Barbell lower bound (`\ref{barbell example}`)**: the canonical rounded barbell graph
  `barbellExampleGraph n` achieves `2 - 16 / √n ≤ ρ(G)` (`=O[atTop] (1 / √n)`), giving
  `2 - maxNormDistLapSpectralRadius n =O[atTop] (1 / √n)`.
- **Unit-vector quadratic pair lower bound (`\ref{vector lower bound}`)**: exact algebraic
  identity `2⁻¹ * ∑_{u ≠ v} (z_u + z_v)^2 = (|V| - 2) * ∑ z_v^2 + (∑ z_v)^2`, yielding
  explicit lower bounds `(2 / 3) * |V|` for ordered pairs (`|V| ≥ 3`), exact infimum `2 * (n - 2)`
  (`n ≥ 2`), and `=Ω[atTop]` / `=Θ[atTop]` asymptotics.
- **Diameter and spectral upper bounds (`\ref{upper bound using diameter}` and Corollaries 1–2)**:
  `ρ(G) ≤ 2 - 1 / (3 * diam(G))`, `ρ(G) ≤ 2 - 1 / (3 * |V|)` for connected graphs on `|V| ≥ 3`,
  `√|V| / 48 ≤ diam(G)` for extremal graphs on `|V| ≥ 2`, and the consolidated Section 4
  existential-constant theorems (`exists_constants_extremal_normDistLap` and corollaries).
- **Partial transmissions**: `subTransmission` and its partition
  additivity identity `IsSignPartition.subTransmission_add_subTransmission`.

## Main declarations

- **Barbell example**: `barbellExampleGraph`, `barbellExampleGraph_def`,
  `connected_barbellExampleGraph`, `normDistLapSpectralRadius_barbellExampleGraph_ge`,
  `exists_const_normDistLapSpectralRadius_barbellExampleGraph_ge`,
  `two_sub_barbellExampleGraph_normDistLapSpectralRadius_isBigO`,
  `two_sub_maxNormDistLapSpectralRadius_isBigO`.
- **Quadratic pair bound**: `unorderedPairAddSq_eq`, `orderedPairAddSq_eq`,
  `unorderedPairAddSq_ge_card_div_three`, `orderedPairAddSq_ge_two_mul_card_div_three`,
  `unit_orderedPairAddSq_ge`, `minUnitOrderedPairAddSq`, `minUnitOrderedPairAddSq_def`,
  `minUnitOrderedPairAddSq_eq`, `minUnitOrderedPairAddSq_isBigOmega`,
  `minUnitOrderedPairAddSq_isTheta`.
- **Diameter & order bounds**: `Connected.obj1_ge_one_div_three_mul_diam`,
  `Connected.normDistLapSpectralRadius_le_two_sub_div_diam`,
  `IsExtremalNormDistLap.normDistLapSpectralRadius_le_two_sub_div_diam`,
  `Connected.normDistLapSpectralRadius_le_two_sub_div_card`,
  `Connected.normDistLapSpectralRadius_le_two_sub_div_card_sub_one`,
  `IsExtremalNormDistLap.sqrt_card_div_le_diam`,
  `isBigOmega_sqrt_diam_of_isExtremalNormDistLap`, `exists_constants_extremal_normDistLap`,
  `exists_const_normDistLapSpectralRadius_le_two_sub_div_diam`,
  `exists_const_normDistLapSpectralRadius_le_two_sub_div_card`,
  `exists_const_sqrt_card_le_diam`.
- **Partial transmissions**: `subTransmission`, `subTransmission_def`, `subTransmission_univ`,
  `IsSignPartition.subTransmission_add_subTransmission`.

## Source correspondence

Formalizes Section 4 (`ll. 226–232`) and Section 4.2 (`ll. 296–394`) of
`paper.tex`:
- Section 4 intro (`ll. 228–232`): `exists_constants_extremal_normDistLap`
- `\label{barbell example}` (`ll. 300–317`)
- `\label{vector lower bound}` (`ll. 321–357`)
- `\label{upper bound using diameter}` & `Corollary` 1–2 (`ll. 361–391`)
- Partial transmissions (`ll. 393–394`): `subTransmission`

## Domain hypotheses

- Small-order threshold (`\label{vector lower bound}` at `n = 2` &
  `\label{upper bound using diameter}`, `ll. 321–364`): both lower and upper bounds require
  `3 ≤ n` (`K_2` has `diam = 1`, `ρ = 2`).
- Connectivity & order (`Corollary`, `ll. 375–377`): `∂_n^L ≤ 2 - c / n` requires `G.Connected`
  and `3 ≤ n`, failing at `K_2 ⊔ K_1` (`n = 3`) and `K_2` (`n = 2`).
-/

@[expose] public section

namespace Papers.arxiv_2302_11459

open Filter SimpleGraph

open scoped Matrix InnerProductSpace Topology

/-! ### 1. Rounded Barbell Construction -/

section BarbellExample

/-- Canonical Johnston–Tait barbell graph on `Fin n` with `p = Nat.sqrt (2 * n)` path vertices
and balanced cliques `(n - p) / 2`, `n - p - (n - p) / 2` for `n ≥ 4` (using `barbellGraph
(n - 1) 0 1` when `n < 4`). -/
noncomputable def barbellExampleGraph (n : ℕ) : SimpleGraph (Fin n) :=
  if h4 : 4 ≤ n then
    let p : ℕ := Nat.sqrt (2 * n)
    let k₁ : ℕ := (n - p) / 2
    let k₂ : ℕ := n - p - k₁
    have hp : p ≤ n := by
      have hsq : p ^ 2 ≤ 2 * n := Nat.sqrt_le' (2 * n)
      nlinarith
    have hcard : Fintype.card (Fin k₁ ⊕ Fin p ⊕ Fin k₂) = n := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    (barbellGraph k₁ p k₂).comap (Fintype.equivFinOfCardEq hcard).symm
  else if h2 : 2 ≤ n then
    have hcard : Fintype.card (Fin (n - 1) ⊕ Fin 0 ⊕ Fin 1) = n := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    (barbellGraph (n - 1) 0 1).comap (Fintype.equivFinOfCardEq hcard).symm
  else ⊤

theorem barbellExampleGraph_def (n : ℕ) :
    barbellExampleGraph n =
      if h4 : 4 ≤ n then
        let p : ℕ := Nat.sqrt (2 * n)
        let k₁ : ℕ := (n - p) / 2
        let k₂ : ℕ := n - p - k₁
        have hp : p ≤ n := by nlinarith [Nat.sqrt_le' (2 * n)]
        have hcard : Fintype.card (Fin k₁ ⊕ Fin p ⊕ Fin k₂) = n := by
          simp only [Fintype.card_sum, Fintype.card_fin]; omega
        (barbellGraph k₁ p k₂).comap (Fintype.equivFinOfCardEq hcard).symm
      else if h2 : 2 ≤ n then
        have hcard : Fintype.card (Fin (n - 1) ⊕ Fin 0 ⊕ Fin 1) = n := by
          simp only [Fintype.card_sum, Fintype.card_fin]; omega
        (barbellGraph (n - 1) 0 1).comap (Fintype.equivFinOfCardEq hcard).symm
      else ⊤ := rfl

private lemma barbellExampleGraph_iso_barbell {n : ℕ} (hn : 4 ≤ n) :
    let p := Nat.sqrt (2 * n)
    let k₁ := (n - p) / 2
    let k₂ := n - p - k₁
    Nonempty (barbellExampleGraph n ≃g barbellGraph k₁ p k₂) := by
  dsimp only
  let p := Nat.sqrt (2 * n)
  let k₁ := (n - p) / 2
  let k₂ := n - p - k₁
  have hp : p ≤ n := by nlinarith [Nat.sqrt_le' (2 * n)]
  have hcard : Fintype.card (Fin k₁ ⊕ Fin p ⊕ Fin k₂) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let e : Fin n ≃ Fin k₁ ⊕ Fin p ⊕ Fin k₂ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  rw [barbellExampleGraph_def]
  simp only [hn, ↓reduceDIte]
  rfl

/-- `barbellExampleGraph n` is connected whenever `2 ≤ n`. -/
theorem connected_barbellExampleGraph {n : ℕ} (hn : 2 ≤ n) :
    (barbellExampleGraph n).Connected := by
  rcases lt_or_ge n 4 with hlt | hge
  · have hcard : Fintype.card (Fin (n - 1) ⊕ Fin 0 ⊕ Fin 1) = n := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    let e : Fin n ≃ Fin (n - 1) ⊕ Fin 0 ⊕ Fin 1 := (Fintype.equivFinOfCardEq hcard).symm
    let iso : barbellExampleGraph n ≃g barbellGraph (n - 1) 0 1 :=
      { toEquiv := e
        map_rel_iff' := fun {a b} ↦ by
          have hn4 : ¬(4 ≤ n) := by omega
          rw [barbellExampleGraph_def]
          simp only [hn4, hn, ↓reduceDIte]
          rfl }
    exact iso.connected_iff.mpr (connected_barbellGraph (by omega) le_rfl)
  · obtain ⟨iso⟩ := barbellExampleGraph_iso_barbell hge
    have hp_sq : (Nat.sqrt (2 * n)) ^ 2 ≤ 2 * n := Nat.sqrt_le' (2 * n)
    have hp : Nat.sqrt (2 * n) ≤ n - 2 := by
      by_contra hlt
      have hge1 : n ≤ Nat.sqrt (2 * n) + 1 := by omega
      nlinarith
    exact iso.connected_iff.mpr (connected_barbellGraph (by omega) (by omega))

/-- Explicit spectral radius lower bound for the canonical rounded barbell graph on `n ≥ 2`
vertices: `2 - 16 / √n ≤ ρ(barbellExampleGraph n)`. -/
theorem normDistLapSpectralRadius_barbellExampleGraph_ge {n : ℕ} (hn : 2 ≤ n) :
    2 - 16 / Real.sqrt n ≤ (barbellExampleGraph n).normDistLapSpectralRadius := by
  rcases lt_or_ge n 64 with hlt | hge
  · have hsq : Real.sqrt n ≤ 8 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast (by omega : n ≤ 64)⟩
    have hn_pos : (0 : ℝ) < Real.sqrt n :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    have h2_le : (2 : ℝ) ≤ 16 / Real.sqrt n := (le_div_iff₀ hn_pos).mpr (by linarith)
    exact (by linarith : 2 - 16 / Real.sqrt n ≤ 0).trans
      (barbellExampleGraph n).normDistLapSpectralRadius_nonneg
  · obtain ⟨iso⟩ := barbellExampleGraph_iso_barbell (le_trans (by decide) hge)
    let p : ℕ := Nat.sqrt (2 * n)
    let k₁ : ℕ := (n - p) / 2
    let k₂ : ℕ := n - p - k₁
    have hp_lo_sq : 2 * n < (p + 1) ^ 2 := Nat.lt_succ_sqrt' (2 * n)
    have hp_hi_sq : p ^ 2 ≤ 2 * n := Nat.sqrt_le' (2 * n)
    have hp_le_quarter : 4 * p ≤ n := by nlinarith
    have hk₁ : 1 ≤ k₁ := by omega
    have hk₂ : 1 ≤ k₂ := by omega
    have hgap := two_sub_normDistLapSpectralRadius_barbellGraph_le (p := p) hk₁ hk₂
    rw [← iso.normDistLapSpectralRadius_eq] at hgap
    have hn_r : (64 : ℝ) ≤ n := by exact_mod_cast hge
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
    have hp_r : Real.sqrt n ≤ (p : ℝ) + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast (by omega : n ≤ (p + 1) ^ 2)⟩
    have hp_up : (p : ℝ) ≤ Real.sqrt 2 * Real.sqrt n := by
      have hp2 : (p : ℝ) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by linarith)]
        exact_mod_cast hp_hi_sq
      have hprod : 0 ≤ Real.sqrt 2 * Real.sqrt n := by positivity
      nlinarith
    have hk₁_ge : (n : ℝ) / 4 ≤ k₁ := by
      have hnat : n ≤ 4 * k₁ := by omega
      have hreal : (n : ℝ) ≤ 4 * (k₁ : ℝ) := by exact_mod_cast hnat
      linarith
    have hk₂_ge : (n : ℝ) / 4 ≤ k₂ := by
      have hnat : n ≤ 4 * k₂ := by omega
      have hreal : (n : ℝ) ≤ 4 * (k₂ : ℝ) := by exact_mod_cast hnat
      linarith
    have hk₁_le : (k₁ : ℝ) ≤ k₂ := by exact_mod_cast (by omega : k₁ ≤ k₂)
    have hk₂_le : (k₂ : ℝ) ≤ k₁ + 1 := by exact_mod_cast (by omega : k₂ ≤ k₁ + 1)
    have hk₁_pos : (0 : ℝ) < k₁ := by linarith
    have hk₂_pos : (0 : ℝ) < k₂ := by linarith
    have ht1 : ((k₁ : ℝ) - 1) / ((k₂ : ℝ) * ((p : ℝ) + 1)) ≤ 1 / Real.sqrt n := by
      rw [div_le_div_iff₀ (mul_pos hk₂_pos (by positivity)) hsqrt_pos]; nlinarith
    have ht2 : ((k₂ : ℝ) - 1) / ((k₁ : ℝ) * ((p : ℝ) + 1)) ≤ 1 / Real.sqrt n := by
      rw [div_le_div_iff₀ (mul_pos hk₁_pos (by positivity)) hsqrt_pos]; nlinarith
    have ht3 : (p : ℝ) * ((k₁ : ℝ) + k₂) / (2 * (k₁ : ℝ) * k₂) ≤ (14 : ℝ) / Real.sqrt n := by
      have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr (by norm_num)
      have hsum_k : (k₁ : ℝ) + k₂ ≤ n := by exact_mod_cast (by omega : k₁ + k₂ ≤ n)
      have hprod_k : (n : ℝ) ^ 2 / 16 ≤ (k₁ : ℝ) * k₂ := by nlinarith
      have hnum_le : (p : ℝ) * ((k₁ : ℝ) + k₂) * Real.sqrt n ≤ (3 / 2) * (n : ℝ) * n := by
        have h1 : (p : ℝ) * Real.sqrt n ≤ (3 / 2) * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right hp_up hsqrt_pos.le
          have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
          nlinarith
        have hnonneg : (0 : ℝ) ≤ (p : ℝ) * Real.sqrt n := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsum_k hnonneg]
      have hden_ge : 2 * ((n : ℝ) ^ 2 / 16) ≤ 2 * (k₁ : ℝ) * k₂ := by linarith
      rw [div_le_div_iff₀ (by positivity) hsqrt_pos]; nlinarith
    have hsplit : (1 : ℝ) / Real.sqrt n + 1 / Real.sqrt n + 14 / Real.sqrt n =
        16 / Real.sqrt n := by
      ring
    linarith

/-- Existential-constant barbell lower bound (`\ref{barbell example}`): there exists `c > 0`
such that `2 - c / √n ≤ ρ(barbellExampleGraph n)` for all `n ≥ 2`. -/
theorem exists_const_normDistLapSpectralRadius_barbellExampleGraph_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      2 - c / Real.sqrt n ≤ (barbellExampleGraph n).normDistLapSpectralRadius :=
  ⟨16, by norm_num, fun _ hn ↦ normDistLapSpectralRadius_barbellExampleGraph_ge hn⟩

/-- Asymptotic spectral gap upper bound for the canonical rounded barbell graph:
`2 - ρ(barbellExampleGraph n) = O(1/√n)`. -/
theorem two_sub_barbellExampleGraph_normDistLapSpectralRadius_isBigO :
    (fun n : ℕ ↦ 2 - (barbellExampleGraph n).normDistLapSpectralRadius) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) := by
  refine Asymptotics.IsBigO.of_bound 16 ?_
  refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
  have h1 : 0 ≤ 2 - (barbellExampleGraph n).normDistLapSpectralRadius :=
    sub_nonneg.mpr (barbellExampleGraph n).normDistLapSpectralRadius_le_two
  have h2 : 2 - (barbellExampleGraph n).normDistLapSpectralRadius ≤ 16 * (1 / Real.sqrt n) := by
    have := normDistLapSpectralRadius_barbellExampleGraph_ge hn
    linarith [show (16 : ℝ) * (1 / Real.sqrt n) = 16 / Real.sqrt n by ring]
  have h3 : (0 : ℝ) ≤ 1 / Real.sqrt n := by positivity
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h3]
  exact h2

/-- The maximum normalized distance Laplacian spectral radius satisfies `2 - ρ_max(n) = O(1/√n)`. -/
theorem two_sub_maxNormDistLapSpectralRadius_isBigO :
    (fun n : ℕ ↦ 2 - maxNormDistLapSpectralRadius n) =O[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) := by
  refine Asymptotics.IsBigO.of_bound 16 ?_
  refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
  have h1 : 0 ≤ 2 - maxNormDistLapSpectralRadius n :=
    sub_nonneg.mpr (maxNormDistLapSpectralRadius_le_two n)
  have h2 : 2 - maxNormDistLapSpectralRadius n ≤ 16 * (1 / Real.sqrt n) := by
    have := two_sub_maxNormDistLapSpectralRadius_le hn
    linarith [show (16 : ℝ) * (1 / Real.sqrt n) = 16 / Real.sqrt n by ring]
  have h3 : (0 : ℝ) ≤ 1 / Real.sqrt n := by positivity
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h3]
  exact h2

end BarbellExample

/-! ### 2. Quadratic Pair Lower Bound -/

section VectorLowerBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact algebraic identity for unordered off-diagonal pair squares:
`2⁻¹ * ∑_{u ≠ v} (z u + z v)^2 = (|V| - 2) * ∑ v, z v ^ 2 + (∑ v, z v) ^ 2`. -/
theorem unorderedPairAddSq_eq (z : V → ℝ) :
    2⁻¹ * ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else (z u + z v) ^ 2) =
      ((Fintype.card V : ℝ) - 2) * ∑ v : V, z v ^ 2 + (∑ v : V, z v) ^ 2 := by
  rw [sum_ite_sq_add_eq_sum_sub]
  have hfull : ∑ u : V, ∑ v : V, (z u + z v) ^ 2 =
      2 * (Fintype.card V : ℝ) * ∑ v : V, z v ^ 2 + 2 * (∑ v : V, z v) ^ 2 := by
    have hexp : ∑ u : V, ∑ v : V, (z u + z v) ^ 2 =
        ∑ u : V, ∑ v : V, (z u ^ 2 + 2 * (z u * z v) + z v ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hfull]; ring

/-- Exact algebraic identity for ordered off-diagonal pair squares:
`∑_{u ≠ v} (z u + z v)^2 = 2 * ((|V| - 2) * ∑ v, z v ^ 2 + (∑ v, z v) ^ 2)`. -/
theorem orderedPairAddSq_eq (z : V → ℝ) :
    ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else (z u + z v) ^ 2) =
      2 * (((Fintype.card V : ℝ) - 2) * ∑ v : V, z v ^ 2 + (∑ v : V, z v) ^ 2) := by
  linarith [unorderedPairAddSq_eq z]

/-- On `|V| ≥ 3`, the unordered off-diagonal sum is at least `(|V| / 3) * ∑ v, z v ^ 2`. -/
theorem unorderedPairAddSq_ge_card_div_three (hcard : 3 ≤ Fintype.card V) (z : V → ℝ) :
    (Fintype.card V : ℝ) / 3 * ∑ v : V, z v ^ 2 ≤
      2⁻¹ * ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else (z u + z v) ^ 2) := by
  have hn : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
  have hsq_nn : 0 ≤ ∑ v : V, z v ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [unorderedPairAddSq_eq]
  nlinarith [sq_nonneg (∑ v : V, z v)]

/-- On `|V| ≥ 3`, the ordered off-diagonal sum is at least `(2 / 3) * |V| * ∑ v, z v ^ 2`. -/
theorem orderedPairAddSq_ge_two_mul_card_div_three (hcard : 3 ≤ Fintype.card V) (z : V → ℝ) :
    (2 / 3 : ℝ) * (Fintype.card V : ℝ) * ∑ v : V, z v ^ 2 ≤
      ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else (z u + z v) ^ 2) := by
  have hn : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
  have hsq_nn : 0 ≤ ∑ v : V, z v ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [orderedPairAddSq_eq]
  nlinarith [sq_nonneg (∑ v : V, z v)]

/-- Unit-vector quadratic pair lower bound on `|V| ≥ 3`:
`(2 / 3) * |V| ≤ ∑_{u ≠ v} (z u + z v)^2`. -/
theorem unit_orderedPairAddSq_ge (hcard : 3 ≤ Fintype.card V) (z : EuclideanSpace ℝ V)
    (hz : ‖z‖ = 1) :
    (2 / 3 : ℝ) * (Fintype.card V : ℝ) ≤
      ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else (z u + z v) ^ 2) := by
  have hsum_sq : ∑ v : V, z v ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq z
    rw [hz, one_pow] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  have hge := orderedPairAddSq_ge_two_mul_card_div_three hcard (fun v ↦ z v)
  simpa only [hsum_sq, mul_one] using hge

/-- Minimum of `∑_{u ≠ v} (z u + z v)^2` over unit vectors `z ∈ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def minUnitOrderedPairAddSq (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 ∧
    (∑ u : Fin n, ∑ v : Fin n, if u = v then (0 : ℝ) else (z u + z v) ^ 2) = r}

theorem minUnitOrderedPairAddSq_def (n : ℕ) :
    minUnitOrderedPairAddSq n =
      sInf {r : ℝ | ∃ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 ∧
        (∑ u : Fin n, ∑ v : Fin n, if u = v then (0 : ℝ) else (z u + z v) ^ 2) = r} := rfl

private lemma sum_two_point_fin {n : ℕ} (hn : 2 ≤ n) (g : Fin n → ℝ)
    (hg : ∀ v : Fin n, v.1 ≠ 0 → v.1 ≠ 1 → g v = 0) :
    ∑ v : Fin n, g v = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
  have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by cases h
  let s : Finset (Fin n) := (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩
  have hsplit : ∑ v : Fin n, g v = g ⟨0, by omega⟩ + (g ⟨1, by omega⟩ + ∑ v ∈ s, g v) := by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ ⟨0, by omega⟩)]
    congr 1
    exact (Finset.add_sum_erase (Finset.univ.erase ⟨0, by omega⟩) g
      (Finset.mem_erase.mpr ⟨h0.symm, Finset.mem_univ _⟩)).symm
  have hzero : ∑ v ∈ s, g v = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hv1 : v.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hv).1 (Fin.ext h)
    have hv0 : v.1 ≠ 0 :=
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (Fin.ext h)
    exact hg v hv0 hv1
  linarith

/-- Exact evaluation `minUnitOrderedPairAddSq n = 2 * (n - 2)` for all `n ≥ 2`. -/
theorem minUnitOrderedPairAddSq_eq {n : ℕ} (hn : 2 ≤ n) :
    minUnitOrderedPairAddSq n = 2 * ((n : ℝ) - 2) := by
  have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let f : Fin n → ℝ := fun i ↦
    if i.1 = 0 then (Real.sqrt 2)⁻¹ else if i.1 = 1 then -(Real.sqrt 2)⁻¹ else 0
  let z₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 f
  have hsum_z₀ : ∑ v : Fin n, f v = 0 := by
    rw [sum_two_point_fin hn f fun v hv0 hv1 ↦ by simp [f, hv0, hv1]]
    simp [f]
  have hsq_z₀ : ∑ v : Fin n, f v ^ 2 = 1 := by
    rw [sum_two_point_fin hn (fun v ↦ f v ^ 2) fun v hv0 hv1 ↦ by simp [f, hv0, hv1]]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [f, ↓reduceIte, Nat.one_ne_zero]
    calc ((Real.sqrt 2)⁻¹) ^ 2 + (-(Real.sqrt 2)⁻¹) ^ 2
        = 2 * (Real.sqrt 2 ^ 2)⁻¹ := by ring
      _ = 1 := by rw [hs]; norm_num
  have hz₀_norm : ‖z₀‖ = 1 := by
    have h := EuclideanSpace.norm_sq_eq z₀
    have hsq : ∑ v : Fin n, ‖z₀ v‖ ^ 2 = 1 := by
      simpa only [z₀, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using hsq_z₀
    rw [hsq] at h
    nlinarith [norm_nonneg z₀]
  have hz₀_val : (∑ u : Fin n, ∑ v : Fin n, if u = v then (0 : ℝ) else (z₀ u + z₀ v) ^ 2) =
      2 * ((n : ℝ) - 2) := by
    rw [orderedPairAddSq_eq (fun v ↦ z₀ v)]
    simp only [z₀, Fintype.card_fin, hsq_z₀, hsum_z₀, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [minUnitOrderedPairAddSq_def]
  refine IsLeast.csInf_eq ⟨⟨z₀, hz₀_norm, hz₀_val⟩, fun r ⟨z, hz, hr⟩ ↦ ?_⟩
  rw [← hr, orderedPairAddSq_eq (fun v ↦ z v), Fintype.card_fin]
  have hsum_sq : ∑ v : Fin n, z v ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq z
    rw [hz, one_pow] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  rw [hsum_sq, mul_one]
  nlinarith [sq_nonneg (∑ v : Fin n, z v)]

/-- Linear asymptotic lower bound `minUnitOrderedPairAddSq n = Ω(n)` as `n → ∞`. -/
theorem minUnitOrderedPairAddSq_isBigOmega :
    minUnitOrderedPairAddSq =Ω[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isBigOmega_iff_pos]
  refine ⟨2 / 3, by norm_num, (eventually_ge_atTop 3).mono fun n hn ↦ ?_⟩
  have hn_r : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [minUnitOrderedPairAddSq_eq (le_trans (by decide) hn),
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)]
  nlinarith

/-- `minUnitOrderedPairAddSq n = Θ(n)`. -/
theorem minUnitOrderedPairAddSq_isTheta :
    minUnitOrderedPairAddSq =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨Asymptotics.IsBigO.of_bound 2 ((eventually_ge_atTop 2).mono fun n hn ↦ ?_),
    minUnitOrderedPairAddSq_isBigOmega⟩
  have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [minUnitOrderedPairAddSq_eq hn, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (by positivity)]
  linarith

end VectorLowerBound

/-! ### 3. Diameter & Vertex-Count Spectral Upper Bounds and Diameter Lower Bound -/

section DiameterBounds

variable {V : Type*} [Fintype V]

/-- For every connected graph on `|V| ≥ 3` vertices and nonzero `y`,
`1 / (3 * diam(G)) ≤ obj1 G y`. -/
theorem Connected.obj1_ge_one_div_three_mul_diam {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {y : V → ℝ} (hy : y ≠ 0) :
    1 / (3 * (G.diam : ℝ)) ≤ obj1 G y := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdiam_pos : (0 : ℝ) < G.diam := Nat.cast_pos.mpr hG.diam_pos
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy
  have hysq_pos : 0 < ∑ v : V, y v ^ 2 :=
    lt_of_lt_of_le (sq_pos_iff.mpr hv₀) <|
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ v₀)
  have hnum := unorderedPairAddSq_ge_card_div_three hcard y
  rw [obj1_def, le_div_iff₀ (by positivity)]
  calc 1 / (3 * (G.diam : ℝ)) * ((Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, y v ^ 2)
      = (Fintype.card V : ℝ) / 3 * ∑ v : V, y v ^ 2 := by field_simp [hdiam_pos.ne']
    _ ≤ 2⁻¹ * ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else (y u + y v) ^ 2) := hnum

private lemma Connected.optVal1_le_optVal0 [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : optVal1 G ≤ optVal0 G := by
  classical
  obtain ⟨y₀, hy₀_ne, hopt₀, _⟩ := Connected.exists_isLeast_obj0 hG
  obtain ⟨_, _, _, hleast₁⟩ := Connected.exists_isLeast_obj1 hG
  have hle1 : optVal1 G ≤ obj1 G y₀ := hleast₁.2 ⟨y₀, hy₀_ne, rfl⟩
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy₀_ne
  have hden0_pos : 0 < ∑ v : V, y₀ v ^ 2 * (G.transmission v : ℝ) :=
    lt_of_lt_of_le (mul_pos (sq_pos_iff.mpr hv₀) (Nat.cast_pos.mpr (hG.transmission_pos v₀))) <|
      Finset.single_le_sum (f := fun v ↦ y₀ v ^ 2 * (G.transmission v : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ v₀)
  have hnum_le : 2⁻¹ * ∑ u : V, ∑ v : V, (if u = v then (0 : ℝ) else (y₀ u + y₀ v) ^ 2) ≤
      2⁻¹ * ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y₀ u + y₀ v) ^ 2 := by
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_) (by norm_num)
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      have hd_ne : G.dist u v ≠ 0 := fun hd0 ↦ huv ((hG.dist_eq_zero_iff).mp hd0)
      have hd1 : (1 : ℝ) ≤ G.dist u v := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd_ne)
      nlinarith [sq_nonneg (y₀ u + y₀ v)]
  have hden_le : ∑ v : V, y₀ v ^ 2 * (G.transmission v : ℝ) ≤
      (Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, y₀ v ^ 2 := by
    calc ∑ v : V, y₀ v ^ 2 * (G.transmission v : ℝ)
        ≤ ∑ v : V, y₀ v ^ 2 * ((Fintype.card V : ℝ) * (G.diam : ℝ)) :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left
            (by exact_mod_cast hG.transmission_le_card_mul_diam v) (sq_nonneg _)
      _ = (Fintype.card V : ℝ) * (G.diam : ℝ) * ∑ v : V, y₀ v ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
  have hobj1_le : obj1 G y₀ ≤ obj0 G y₀ := by
    rw [obj1_def, obj0_eq]
    exact div_le_div₀ (by positivity) hnum_le hden0_pos hden_le
  linarith

/-- Diameter-based spectral radius upper bound: for every connected graph on `|V| ≥ 3` vertices,
`∂_n^L(G) ≤ 2 - 1 / (3 * diam(G))`. -/
theorem Connected.normDistLapSpectralRadius_le_two_sub_div_diam {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    G.normDistLapSpectralRadius ≤ 2 - 1 / (3 * (G.diam : ℝ)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y₁, hy₁_ne, hopt₁, _⟩ := Connected.exists_isLeast_obj1 hG
  have hle₁ := Connected.obj1_ge_one_div_three_mul_diam hG hcard hy₁_ne
  rw [hopt₁] at hle₁
  linarith [Connected.two_sub_spectralRadius_eq_optVal0 hG, Connected.optVal1_le_optVal0 hG]

/-- Diameter-based spectral radius upper bound for extremal graphs on `|V| ≥ 3` vertices. -/
theorem IsExtremalNormDistLap.normDistLapSpectralRadius_le_two_sub_div_diam {G : SimpleGraph V}
    (hG : G.IsExtremalNormDistLap) (hcard : 3 ≤ Fintype.card V) :
    G.normDistLapSpectralRadius ≤ 2 - 1 / (3 * (G.diam : ℝ)) :=
  Connected.normDistLapSpectralRadius_le_two_sub_div_diam hG.1 hcard

/-- Linear-order spectral radius upper bound for connected graphs on `|V| ≥ 3` vertices:
`∂_n^L(G) ≤ 2 - 1 / (3 * |V|)`. -/
theorem Connected.normDistLapSpectralRadius_le_two_sub_div_card {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    G.normDistLapSpectralRadius ≤ 2 - 1 / (3 * (Fintype.card V : ℝ)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdiam_pos : (0 : ℝ) < G.diam := Nat.cast_pos.mpr hG.diam_pos
  have hdiam_le : (G.diam : ℝ) ≤ Fintype.card V :=
    by exact_mod_cast hG.diam_le_card_sub_one.trans (Nat.sub_le _ _)
  have hinv : 1 / (3 * (Fintype.card V : ℝ)) ≤ 1 / (3 * (G.diam : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith [Connected.normDistLapSpectralRadius_le_two_sub_div_diam hG hcard]

/-- Tight linear-denominator bound `∂_n^L(G) ≤ 2 - 1 / (3 * (|V| - 1))` for connected graphs on
`|V| ≥ 3` vertices. -/
theorem Connected.normDistLapSpectralRadius_le_two_sub_div_card_sub_one {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    G.normDistLapSpectralRadius ≤ 2 - 1 / (3 * ((Fintype.card V : ℝ) - 1)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdiam_pos : (0 : ℝ) < G.diam := Nat.cast_pos.mpr hG.diam_pos
  have hdiam_le : (G.diam : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have := hG.diam_le_card_sub_one
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
    exact_mod_cast this
  have hinv : 1 / (3 * ((Fintype.card V : ℝ) - 1)) ≤ 1 / (3 * (G.diam : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith [Connected.normDistLapSpectralRadius_le_two_sub_div_diam hG hcard]

/-- Square-root diameter lower bound: every extremal graph on `|V| ≥ 2` vertices satisfies
`√|V| / 48 ≤ diam(G)`. -/
theorem IsExtremalNormDistLap.sqrt_card_div_le_diam {G : SimpleGraph V}
    (hG : G.IsExtremalNormDistLap) (hcard : 2 ≤ Fintype.card V) :
    Real.sqrt (Fintype.card V) / 48 ≤ (G.diam : ℝ) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  rcases eq_or_lt_of_le hcard with h2 | h3
  · have hdiam1 : (1 : ℝ) ≤ G.diam := Nat.one_le_cast.mpr hG.1.diam_pos
    have hsq2 : Real.sqrt (Fintype.card V) ≤ 2 := by
      rw [← h2]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  · have hdiam_pos : (0 : ℝ) < G.diam := Nat.cast_pos.mpr hG.1.diam_pos
    have hn_pos : (0 : ℝ) < Real.sqrt (Fintype.card V) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Fintype.card V))
    have hlo : 2 - 16 / Real.sqrt (Fintype.card V) ≤ G.normDistLapSpectralRadius := by
      rw [hG.2]; exact two_sub_maxNormDistLapSpectralRadius_le hcard
    have hup := IsExtremalNormDistLap.normDistLapSpectralRadius_le_two_sub_div_diam hG h3
    have hfrac : 1 / (3 * (G.diam : ℝ)) ≤ 16 / Real.sqrt (Fintype.card V) := by linarith
    rw [div_le_div_iff₀ (by positivity) hn_pos] at hfrac
    linarith

/-- Asymptotic diameter lower bound: for any sequence of eventually extremal graphs on `Fin n`,
`diam(G n) = Ω(√n)`. -/
theorem isBigOmega_sqrt_diam_of_isExtremalNormDistLap (G : ∀ n : ℕ, SimpleGraph (Fin n))
    (hG : ∀ᶠ n in atTop, (G n).IsExtremalNormDistLap) :
    (fun n : ℕ ↦ ((G n).diam : ℝ)) =Ω[atTop] (fun n : ℕ ↦ Real.sqrt n) := by
  rw [isBigOmega_iff_pos]
  refine ⟨1 / 48, by norm_num, (hG.and (eventually_ge_atTop 2)).mono fun n ⟨hGn, hn⟩ ↦ ?_⟩
  have hge := IsExtremalNormDistLap.sqrt_card_div_le_diam hGn (by simp [hn])
  simp only [Fintype.card_fin] at hge
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

end DiameterBounds

section SummaryConstants

/-- Consolidated absolute-constant partial bounds: there exist `c₁, c₂, c₃ > 0` such that every
extremal graph on `|V| ≥ 3` vertices satisfies `2 - c₁ / √|V| ≤ ∂_n^L(G) ≤ 2 - c₂ / |V|` and
`c₃ √|V| ≤ diam(G)`. -/
theorem exists_constants_extremal_normDistLap :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {V : Type*} [Fintype V] {G : SimpleGraph V},
        G.IsExtremalNormDistLap → 3 ≤ Fintype.card V →
        2 - c₁ / Real.sqrt (Fintype.card V) ≤ G.normDistLapSpectralRadius ∧
          G.normDistLapSpectralRadius ≤ 2 - c₂ / (Fintype.card V : ℝ) ∧
          c₃ * Real.sqrt (Fintype.card V) ≤ (G.diam : ℝ) := by
  refine ⟨16, 1 / 3, 1 / 48, by norm_num, by norm_num, by norm_num, ?_⟩
  intro V _ G hG hcard
  have hlo : 2 - 16 / Real.sqrt (Fintype.card V) ≤ G.normDistLapSpectralRadius := by
    rw [hG.2]; exact two_sub_maxNormDistLapSpectralRadius_le (by omega)
  have hup : G.normDistLapSpectralRadius ≤ 2 - (1 / 3 : ℝ) / (Fintype.card V : ℝ) := by
    have := Connected.normDistLapSpectralRadius_le_two_sub_div_card hG.1 hcard
    linarith [show (1 / 3 : ℝ) / (Fintype.card V : ℝ) = 1 / (3 * (Fintype.card V : ℝ)) by ring]
  have hdiam := IsExtremalNormDistLap.sqrt_card_div_le_diam hG (by omega)
  exact ⟨hlo, hup, by linarith⟩

/-- Existential-constant diameter spectral upper bound (`\ref{upper bound using diameter}`):
there exists `c > 0` such that every extremal graph on `|V| ≥ 3` vertices satisfies
`∂_n^L(G) ≤ 2 - c / diam(G)`. -/
theorem exists_const_normDistLapSpectralRadius_le_two_sub_div_diam :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V] {G : SimpleGraph V},
      G.IsExtremalNormDistLap → 3 ≤ Fintype.card V →
      G.normDistLapSpectralRadius ≤ 2 - c / (G.diam : ℝ) :=
  ⟨1 / 3, by norm_num, fun {V} _ {G} hG hcard ↦ by
    have := IsExtremalNormDistLap.normDistLapSpectralRadius_le_two_sub_div_diam hG hcard
    linarith [show (1 / 3 : ℝ) / (G.diam : ℝ) = 1 / (3 * (G.diam : ℝ)) by ring]⟩

/-- Existential-constant linear-order spectral upper bound (Section 4.2 Corollary 1):
there exists `c > 0` such that every connected graph on `|V| ≥ 3` vertices satisfies
`∂_n^L(G) ≤ 2 - c / |V|`. -/
theorem exists_const_normDistLapSpectralRadius_le_two_sub_div_card :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V] {G : SimpleGraph V},
      G.Connected → 3 ≤ Fintype.card V →
      G.normDistLapSpectralRadius ≤ 2 - c / (Fintype.card V : ℝ) :=
  ⟨1 / 3, by norm_num, fun {V} _ {G} hG hcard ↦ by
    have := Connected.normDistLapSpectralRadius_le_two_sub_div_card hG hcard
    linarith [show (1 / 3 : ℝ) / (Fintype.card V : ℝ) = 1 / (3 * (Fintype.card V : ℝ)) by ring]⟩

/-- Existential-constant square-root diameter lower bound (Section 4.2 Corollary 2):
there exists `c > 0` such that every extremal graph on `|V| ≥ 2` vertices satisfies
`c √|V| ≤ diam(G)`. -/
theorem exists_const_sqrt_card_le_diam :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V] {G : SimpleGraph V},
      G.IsExtremalNormDistLap → 2 ≤ Fintype.card V →
      c * Real.sqrt (Fintype.card V) ≤ (G.diam : ℝ) :=
  ⟨1 / 48, by norm_num, fun {V} _ {G} hG hcard ↦ by
    have := IsExtremalNormDistLap.sqrt_card_div_le_diam hG hcard
    linarith⟩

end SummaryConstants

/-! ### 4. Partial Vertex Transmissions -/

section PartialTransmissions

variable {V : Type*}

/-- Partial vertex transmission `∑ v ∈ S, G.dist u v` relative to a vertex subset `S`. -/
noncomputable def subTransmission (G : SimpleGraph V) (S : Finset V) (u : V) : ℕ :=
  ∑ v ∈ S, G.dist u v

theorem subTransmission_def (G : SimpleGraph V) (S : Finset V) (u : V) :
    subTransmission G S u = ∑ v ∈ S, G.dist u v := rfl

@[simp, grind =] theorem subTransmission_univ [Fintype V] (G : SimpleGraph V) (u : V) :
    subTransmission G Finset.univ u = G.transmission u := rfl

theorem IsSignPartition.subTransmission_add_subTransmission [Fintype V] {G : SimpleGraph V}
    {P N : Finset V} (hPN : IsSignPartition P N) (u : V) :
    subTransmission G P u + subTransmission G N u = G.transmission u := by
  classical
  rw [subTransmission_def, subTransmission_def, ← Finset.sum_union hPN.1, hPN.union_eq_univ,
    G.transmission_def]

end PartialTransmissions

end Papers.arxiv_2302_11459
