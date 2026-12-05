module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Guilherme Zeus Dantas e Moura,
   Runtian Zhou, "Outerplanar Tur\'an number of a cycle", arXiv:2310.00557,
   https://arxiv.org/abs/2310.00557v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2310_00557.Defs
public import Papers.arxiv_2310_00557.EdgeMaximal
public import Papers.arxiv_2310_00557.ExtremalGraphs
public import Papers.arxiv_2310_00557.FangZhaiFormula
public import Papers.arxiv_2310_00557.InnerFacesEuler

import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Noncrossing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2310_00557.CaseTwoContraction
import Papers.arxiv_2310_00557.FanChains
import Papers.arxiv_2310_00557.InnerFaceCycle
import Papers.arxiv_2310_00557.OuterplanarEquiv
import Papers.arxiv_2310_00557.PeripheralLobes

/-!
# Outerplanar Turán Number of a Cycle: Main Bounds, Sharpness, and Exact Formula

This module completes the formalization of Ervin Győri, Guilherme Zeus Dantas e Moura, and
Runtian Zhou, *"Outerplanar Tur\'an number of a cycle"* (`arXiv:2310.00557v1`), under standard
Lean axioms:

1. **Four-case strong induction and standalone case bounds**: `outerplanar_four_case_bound`
   and the unconditional four-case bounds (`case_one_large_innerface`,
   `case_three_not_biconnected`, `case_two_four_plus_innerface`,
   `case_four_triangulated_biconnected`).
2. **Linear-fractional upper bound**: `outerplanarTuranNumber_cycleGraph_le_nat`,
   `outerplanarTuranNumber_cycleGraph_le_rat`, `outerplanarTuranNumber_cycleGraph_le_real`,
   `outerplanarTuranNumber_cycleGraph_le_int`, and `outerplanarTuranNumber_cycleGraph_le_int_mul`.
3. **Infinite sharpness family**:
   `outerplanarTuranNumber_cycleGraph_eq_of_modEq_nat`,
   `outerplanarTuranNumber_cycleGraph_eq_of_modEq_rat`,
   `outerplanarTuranNumber_cycleGraph_eq_of_modEq_real`, and
   `outerplanarTuranNumber_cycleGraph_eq_of_modEq_int` for `2 ≤ n` with
   `n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]`.
4. **Repaired exact piecewise characterization and line-90 agreement**:
   `outerplanarTuranNumber_cycleGraph_eq_fangZhaiFormula`,
   `outerplanarTuranNumber_cycleGraph_eq_fangZhaiFormulaInt`,
   `outerplanarTuranNumber_cycleGraph_eq_floor_formula_int`, and
   `sharp_modEq_agrees_with_fangZhaiFormulaInt`.
5. **Intended-domain joint non-vacuity and concrete Turán evaluations**: concrete values at
   `(4, 3)`, `(10, 4)`, `(18, 5)` and explicit witnesses on `cycleGraph 4`,
   `extremalSeqGraph 4 1`, `extremalSeqGraph 5 1`, `pathGraph 3`, and `baseExtremalGraph 5`.

## Source correspondence

- `outerplanarck.tex`, lines 74–90 (`\label{t0}`, and line-90 agreement) and lines 180–353
  (Section 3 proof of `\label{t1}`).

## Formalization Notes

See `README.md#formalization-notes` (lines 75 and 434–435 of `outerplanarck.tex`).
-/

public section

namespace Papers.arxiv_2310_00557

open Function Set SimpleGraph

universe u

/-! ### 1. Parameterized four-case strong induction engine and arithmetic bounds -/

section FourCaseEngine

private lemma outerplanar_four_case_bound {k C : ℕ} (hk : 3 ≤ k) (B : ℕ → ℕ)
    (h_base : C ≤ B 2)
    (h_cut : ∀ {n n₁ n₂ : ℕ}, 2 ≤ n₁ → 2 ≤ n₂ → n₁ + n₂ ≤ n + 1 → n₁ < n → n₂ < n →
      B n₁ + B n₂ ≤ B n)
    (h_large : ∀ {n ℓ : ℕ} {m : Fin ℓ → ℕ}, k + 1 ≤ ℓ → (∀ i, 2 ≤ m i) →
      (∑ i, m i) = n + ℓ → (∑ i, B (m i)) ≤ B n)
    (h_tri : ∀ {n : ℕ}, 2 ≤ n → n ≤ k - 1 → (2 * n - 3) * C ≤ B n) :
    ∀ (n : ℕ), 2 ≤ n → ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.IsOuterplanar → (cycleGraph k).Free G →
      G.edgeSet.ncard * C ≤ B n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn V _ G hcard hGO hFree
    by_cases hn2 : n = 2
    · subst hn2
      have he := IsOuterplanar.ncard_edgeSet_add_three_le hGO (by omega)
      rw [hcard] at he
      calc G.edgeSet.ncard * C ≤ 1 * C := Nat.mul_le_mul_right C (by omega)
        _ = C := one_mul C
        _ ≤ B 2 := h_base
    · have hn3 : 3 ≤ n := by omega
      obtain ⟨ν, γ, hO⟩ := isOuterplanar_iff_exists_isOuterplanarDrawing.mp hGO
      by_cases h2 : G.IsVertexConnected 2
      · by_cases h_large_ex : ∃ f : InnerFace G ν γ, k + 1 ≤ faceSize f
        · obtain ⟨f, hf_large⟩ := h_large_ex
          obtain ⟨_, _, _, _, _, _, _, _, _, _, h_bounds, h_sum_V, _, h_sum_E, _⟩ :=
            innerFaceLobe_spec hO f
          have h_each : ∀ i : Fin (faceSize f),
              (G.induce (innerFaceLobe hO f i)).edgeSet.ncard * C ≤
                B ((innerFaceLobe hO f i).ncard) := fun i ↦
            ih ((innerFaceLobe hO f i).ncard) (hcard ▸ (h_bounds i).2) (h_bounds i).1
              (Nat.card_coe_set_eq _) (hGO.induce _)
              fun hc ↦ hFree (hc.trans ⟨Copy.induce G _⟩)
          calc G.edgeSet.ncard * C
              = (∑ i : Fin (faceSize f),
                  (G.induce (innerFaceLobe hO f i)).edgeSet.ncard) * C := by rw [h_sum_E]
            _ = ∑ i : Fin (faceSize f),
                (G.induce (innerFaceLobe hO f i)).edgeSet.ncard * C := Finset.sum_mul ..
            _ ≤ ∑ i : Fin (faceSize f), B ((innerFaceLobe hO f i).ncard) :=
                Finset.sum_le_sum fun i _ ↦ h_each i
            _ ≤ B n := h_large hf_large (fun i ↦ (h_bounds i).1) (hcard ▸ h_sum_V)
        · push Not at h_large_ex
          have hf_le : ∀ f : InnerFace G ν γ, faceSize f ≤ k - 1 := by
            intro f
            have hlt : faceSize f < k + 1 := h_large_ex f
            have hne : faceSize f ≠ k := by
              intro heq
              obtain ⟨_, c, _, hc, _, _, hlen, _⟩ := exists_bounding_cycle_of_innerFace hO f
              exact (cycleGraph_free_iff_forall_isCycle hk).mp hFree _ c hc (hlen.symm.trans heq)
            omega
          by_cases h_four : ∃ f : InnerFace G ν γ, 4 ≤ faceSize f
          · obtain ⟨V', V_star, _, _, G', H_star, hGO', hGOs, hFree', hFrees,
                hV'2, hV'lt, hVs2, hVslt, _, hVsum, hEsum⟩ :=
              exists_contraction_decomposition_of_four_plus_face hO h2 hk hFree hf_le h_four
            have h1 := ih (Nat.card V') (hcard ▸ hV'lt) hV'2 rfl hGO' hFree'
            have h2b := ih (Nat.card V_star) (hcard ▸ hVslt) hVs2 rfl hGOs hFrees
            calc G.edgeSet.ncard * C
                = (G'.edgeSet.ncard + H_star.edgeSet.ncard) * C := by rw [hEsum]
              _ = G'.edgeSet.ncard * C + H_star.edgeSet.ncard * C := add_mul ..
              _ ≤ B (Nat.card V') + B (Nat.card V_star) := add_le_add h1 h2b
              _ ≤ B n := h_cut hV'2 hVs2 (hcard ▸ hVsum.le) (hcard ▸ hV'lt) (hcard ▸ hVslt)
          · push Not at h_four
            have htri : ∀ f : InnerFace G ν γ, faceSize f = 3 := fun f ↦ by
              have h3 := three_le_faceSize hO f
              have h4 := h_four f
              omega
            have hbi : IsBiconnected G :=
              (isBiconnected_iff_isVertexConnected_two (by omega)).mpr h2
            have he_eq : G.edgeSet.ncard + 3 = 2 * Nat.card V :=
              (biconnected_and_triangular_iff_ncard_edgeSet hO (by omega)).mp ⟨hbi, htri⟩
            have hmax : IsEdgeMaximalOuterplanar G :=
              (isEdgeMaximalOuterplanar_iff_ncard_edgeSet hGO (by omega)).mpr he_eq
            have hn_lt : Nat.card V ≤ k - 1 := by
              by_contra! hk_le
              exact hFree (cycleGraph_isContained_of_isEdgeMaximalOuterplanar
                hO (by omega) hmax hk (by omega))
            have he_val : G.edgeSet.ncard = 2 * n - 3 := by omega
            rw [he_val]
            exact h_tri hn (hcard ▸ hn_lt)
      · obtain ⟨S₁, S₂, hS₁, hS₂, hint, huni, hedges⟩ :=
          exists_decomposition_of_not_isBiconnected (hcard ▸ hn3) h2
        obtain ⟨hVsum, hV1lt, hV2lt, hEsum⟩ :=
          ncard_decomposition_bounds hS₁ hS₂ hint huni hedges
        have h1 := ih S₁.ncard (hcard ▸ hV1lt) hS₁ (Nat.card_coe_set_eq _) (hGO.induce _)
          fun hc ↦ hFree (hc.trans ⟨Copy.induce G _⟩)
        have h2b := ih S₂.ncard (hcard ▸ hV2lt) hS₂ (Nat.card_coe_set_eq _) (hGO.induce _)
          fun hc ↦ hFree (hc.trans ⟨Copy.induce G _⟩)
        calc G.edgeSet.ncard * C
            = ((G.induce S₁).edgeSet.ncard + (G.induce S₂).edgeSet.ncard) * C := by rw [hEsum]
          _ = (G.induce S₁).edgeSet.ncard * C + (G.induce S₂).edgeSet.ncard * C := add_mul ..
          _ ≤ B S₁.ncard + B S₂.ncard := add_le_add h1 h2b
          _ ≤ B n := h_cut hS₁ hS₂ (hcard ▸ hVsum) (hcard ▸ hV1lt) (hcard ▸ hV2lt)

private lemma t1_period_pos {k : ℕ} (hk : 3 ≤ k) : 0 < k ^ 2 - 2 * k - 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  have : (d + 3) ^ 2 = (d ^ 2 + 4 * d + 2) + 2 * (d + 3) + 1 := by ring
  omega

private lemma t1_base {k : ℕ} (hk : 3 ≤ k) :
    k ^ 2 - 2 * k - 1 ≤ (2 * k - 5) * (k * 2 - k - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  have h1 : (d + 3) ^ 2 - 2 * (d + 3) - 1 = d ^ 2 + 4 * d + 2 := by
    have : (d + 3) ^ 2 = (d ^ 2 + 4 * d + 2) + 2 * (d + 3) + 1 := by ring
    omega
  rw [h1, show 2 * (d + 3) - 5 = 2 * d + 1 by omega,
    show (d + 3) * 2 - (d + 3) - 1 = d + 2 by omega]
  nlinarith

private lemma t1_cut {k n n₁ n₂ : ℕ} (hk : 3 ≤ k) (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (hn : n₁ + n₂ ≤ n + 1) :
    (2 * k - 5) * (k * n₁ - k - 1) + (2 * k - 5) * (k * n₂ - k - 1) ≤
      (2 * k - 5) * (k * n - k - 1) := by
  rw [← mul_add]
  refine Nat.mul_le_mul_left _ ?_
  have hk1 : k + 1 ≤ k * n₁ := by nlinarith
  have hk2 : k + 1 ≤ k * n₂ := by nlinarith
  have hkn : k + 1 ≤ k * n := by nlinarith
  have hmul : k * (n₁ + n₂) ≤ k * (n + 1) := Nat.mul_le_mul_left k hn
  have h1 : k * (n₁ + n₂) = k * n₁ + k * n₂ := by ring
  have h2 : k * (n + 1) = k * n + k := by ring
  omega

private lemma t1_large_face {k n ℓ : ℕ} {m : Fin ℓ → ℕ} (hk : 3 ≤ k) (hℓ : k + 1 ≤ ℓ)
    (hm : ∀ i, 2 ≤ m i) (hsum : (∑ i, m i) = n + ℓ) :
    (∑ i, (2 * k - 5) * (k * m i - k - 1)) ≤ (2 * k - 5) * (k * n - k - 1) := by
  rw [← Finset.mul_sum]
  refine Nat.mul_le_mul_left _ ?_
  have hsum_add : (∑ i : Fin ℓ, (k * m i - k - 1)) + ℓ * (k + 1) = k * (n + ℓ) := by
    calc (∑ i : Fin ℓ, (k * m i - k - 1)) + ℓ * (k + 1)
        = (∑ i : Fin ℓ, (k * m i - k - 1)) + ∑ _i : Fin ℓ, (k + 1) := by
          simp [Finset.sum_const]
      _ = ∑ i : Fin ℓ, ((k * m i - k - 1) + (k + 1)) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin ℓ, k * m i := Finset.sum_congr rfl fun i _ ↦ by
          have : k + 1 ≤ k * m i := by have := hm i; nlinarith
          omega
      _ = k * ∑ i : Fin ℓ, m i := (Finset.mul_sum ..).symm
      _ = k * (n + ℓ) := by rw [hsum]
  have h2ℓ : 2 * ℓ ≤ n + ℓ := by
    have := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin ℓ) _ ↦ hm i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have hk1 : k + 1 ≤ k * n := by nlinarith
  have hkℓ_mul : ℓ * (k + 1) = ℓ * k + ℓ := by ring
  have hk_nl : k * (n + ℓ) = k * n + ℓ * k := by ring
  omega

private lemma t1_triangulated {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n) (hnk : n ≤ k - 1) :
    (2 * n - 3) * (k ^ 2 - 2 * k - 1) ≤ (2 * k - 5) * (k * n - k - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 2 := ⟨n - 2, by omega⟩
  have hM : (d + 3) ^ 2 - 2 * (d + 3) - 1 = d ^ 2 + 4 * d + 2 := by
    have : (d + 3) ^ 2 = (d ^ 2 + 4 * d + 2) + 2 * (d + 3) + 1 := by ring
    omega
  have hnum : (d + 3) * (n₀ + 2) - (d + 3) - 1 = (d + 3) * n₀ + d + 2 := by
    have : (d + 3) * (n₀ + 2) = (d + 3) * n₀ + d + 2 + (d + 3) + 1 := by ring
    omega
  rw [hM, hnum, show 2 * (n₀ + 2) - 3 = 2 * n₀ + 1 by omega,
    show 2 * (d + 3) - 5 = 2 * d + 1 by omega]
  have hd : n₀ ≤ d := by omega
  nlinarith

private lemma ncard_edgeSet_mul_period_le {k : ℕ} (hk : 3 ≤ k) {V : Type u} [Finite V]
    {G : SimpleGraph V} (hn : 2 ≤ Nat.card V) (hGO : G.IsOuterplanar)
    (hFree : (cycleGraph k).Free G) :
    G.edgeSet.ncard * (k ^ 2 - 2 * k - 1) ≤ (2 * k - 5) * (k * Nat.card V - k - 1) :=
  outerplanar_four_case_bound hk (fun n ↦ (2 * k - 5) * (k * n - k - 1))
    (t1_base hk) (fun hn1 hn2 hn _ _ ↦ t1_cut hk hn1 hn2 hn)
    (fun hℓ hm hsum ↦ t1_large_face hk hℓ hm hsum)
    (fun hn' hnk ↦ t1_triangulated hk hn' hnk) (Nat.card V) hn rfl hGO hFree

private lemma ncard_edgeSet_le_fangZhaiFormula {k : ℕ} (hk : 3 ≤ k) {V : Type u} [Finite V]
    {G : SimpleGraph V} (hn : 2 ≤ Nat.card V) (hGO : G.IsOuterplanar)
    (hFree : (cycleGraph k).Free G) :
    G.edgeSet.ncard ≤ fangZhaiFormula (Nat.card V) k := by
  have h := outerplanar_four_case_bound hk (fun n ↦ fangZhaiFormula n k)
    (by rw [fangZhaiFormula_of_le (by omega)])
    (fun hn1 hn2 hn _ _ ↦ fangZhaiFormula_subadd_cut hk hn1 hn2 hn)
    (fun hℓ hm hsum ↦ fangZhaiFormula_subadd_large_face hk hℓ hm hsum)
    (fun _ hnk ↦ by rw [fangZhaiFormula_of_le hnk]; omega)
    (Nat.card V) hn rfl hGO hFree
  simpa using h

end FourCaseEngine

/-! ### 2. Standalone four-case upper bounds for outerplanar plane graphs -/

section StandaloneCases

variable {V : Type*}

/-- Peripheral-lobe bound when a `C_k`-free outerplanar plane drawing `(G, ν, γ)` has an innerface
of size at least `k + 1`. -/
theorem case_one_large_innerface [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) {k : ℕ} (hk : 3 ≤ k) (hFree : (cycleGraph k).Free G)
    (hex : ∃ f : InnerFace G ν γ, k + 1 ≤ faceSize f) :
    G.edgeSet.ncard * (k ^ 2 - 2 * k - 1) ≤ (2 * k - 5) * (k * Nat.card V - k - 1) := by
  obtain ⟨f, hf_large⟩ := hex
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h_bounds, h_sum_V, _, h_sum_E, _⟩ :=
    innerFaceLobe_spec hO f
  have h_each : ∀ i : Fin (faceSize f),
      (G.induce (innerFaceLobe hO f i)).edgeSet.ncard * (k ^ 2 - 2 * k - 1) ≤
        (2 * k - 5) * (k * (innerFaceLobe hO f i).ncard - k - 1) := fun i ↦ by
    have hcard : Nat.card ↥(innerFaceLobe hO f i) = (innerFaceLobe hO f i).ncard :=
      Nat.card_coe_set_eq _
    rw [← hcard]
    exact ncard_edgeSet_mul_period_le hk (hcard ▸ (h_bounds i).1)
      (hO.isOuterplanar.induce _) (fun hc ↦ hFree (hc.trans ⟨Copy.induce G _⟩))
  calc G.edgeSet.ncard * (k ^ 2 - 2 * k - 1)
      = (∑ i : Fin (faceSize f), (G.induce (innerFaceLobe hO f i)).edgeSet.ncard) *
          (k ^ 2 - 2 * k - 1) := by rw [h_sum_E]
    _ = ∑ i : Fin (faceSize f),
          (G.induce (innerFaceLobe hO f i)).edgeSet.ncard * (k ^ 2 - 2 * k - 1) :=
        Finset.sum_mul ..
    _ ≤ ∑ i : Fin (faceSize f), (2 * k - 5) * (k * (innerFaceLobe hO f i).ncard - k - 1) :=
        Finset.sum_le_sum fun i _ ↦ h_each i
    _ ≤ (2 * k - 5) * (k * Nat.card V - k - 1) :=
        t1_large_face hk hf_large (fun i ↦ (h_bounds i).1) h_sum_V

/-- Vertex-cut decomposition bound when a finite `C_k`-free outerplanar plane drawing `(G, ν, γ)`
with at least `2` vertices is not biconnected. -/
theorem case_three_not_biconnected [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) {k : ℕ} (hk : 3 ≤ k) (hFree : (cycleGraph k).Free G)
    (hn : 2 ≤ Nat.card V) (hnot : ¬ IsBiconnected G) :
    G.edgeSet.ncard * (k ^ 2 - 2 * k - 1) ≤ (2 * k - 5) * (k * Nat.card V - k - 1) := by
  by_cases hn2 : Nat.card V = 2
  · have he := IsOuterplanar.ncard_edgeSet_add_three_le hO.isOuterplanar hn
    rw [hn2] at he ⊢
    calc G.edgeSet.ncard * (k ^ 2 - 2 * k - 1)
        ≤ 1 * (k ^ 2 - 2 * k - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = k ^ 2 - 2 * k - 1 := one_mul _
      _ ≤ (2 * k - 5) * (k * 2 - k - 1) := t1_base hk
  · have hn3 : 3 ≤ Nat.card V := by omega
    have hnot2 : ¬ G.IsVertexConnected 2 :=
      (isBiconnected_iff_isVertexConnected_two hn3).not.mp hnot
    obtain ⟨S₁, S₂, hS₁, hS₂, hint, huni, hedges⟩ :=
      exists_decomposition_of_not_isBiconnected hn3 hnot2
    obtain ⟨hVsum, _, _, hEsum⟩ := ncard_decomposition_bounds hS₁ hS₂ hint huni hedges
    have h1 := ncard_edgeSet_mul_period_le hk (by rw [Nat.card_coe_set_eq]; exact hS₁)
      (hO.isOuterplanar.induce S₁) (fun hc ↦ hFree (hc.trans ⟨Copy.induce G S₁⟩))
    have h2 := ncard_edgeSet_mul_period_le hk (by rw [Nat.card_coe_set_eq]; exact hS₂)
      (hO.isOuterplanar.induce S₂) (fun hc ↦ hFree (hc.trans ⟨Copy.induce G S₂⟩))
    rw [Nat.card_coe_set_eq] at h1 h2
    calc G.edgeSet.ncard * (k ^ 2 - 2 * k - 1)
        = ((G.induce S₁).edgeSet.ncard + (G.induce S₂).edgeSet.ncard) *
            (k ^ 2 - 2 * k - 1) := by rw [hEsum]
      _ = (G.induce S₁).edgeSet.ncard * (k ^ 2 - 2 * k - 1) +
            (G.induce S₂).edgeSet.ncard * (k ^ 2 - 2 * k - 1) := add_mul ..
      _ ≤ (2 * k - 5) * (k * S₁.ncard - k - 1) + (2 * k - 5) * (k * S₂.ncard - k - 1) :=
          add_le_add h1 h2
      _ ≤ (2 * k - 5) * (k * Nat.card V - k - 1) := t1_cut hk hS₁ hS₂ hVsum

/-- Contraction decomposition bound when every innerface of a finite `C_k`-free outerplanar plane
drawing `(G, ν, γ)` has size at most `k - 1` and at least one innerface has size at least `4`. -/
theorem case_two_four_plus_innerface [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) {k : ℕ} (hk : 3 ≤ k) (hFree : (cycleGraph k).Free G)
    (hf_le : ∀ f : InnerFace G ν γ, faceSize f ≤ k - 1)
    (hex : ∃ f : InnerFace G ν γ, 4 ≤ faceSize f) :
    G.edgeSet.ncard * (k ^ 2 - 2 * k - 1) ≤ (2 * k - 5) * (k * Nat.card V - k - 1) := by
  have hn3 : 3 ≤ Nat.card V := by
    obtain ⟨f, _⟩ := hex
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h_bounds, _⟩ := innerFaceLobe_spec hO f
    have h3 : 3 ≤ faceSize f := three_le_faceSize hO f
    have := (h_bounds ⟨0, by omega⟩).1
    have := (h_bounds ⟨0, by omega⟩).2
    omega
  by_cases h2 : G.IsVertexConnected 2
  · obtain ⟨V', V_star, _, _, G', H_star, hGO', hGOs, hFree', hFrees,
        hV'2, _, hVs2, _, _, hVsum, hEsum⟩ :=
      exists_contraction_decomposition_of_four_plus_face hO h2 hk hFree hf_le hex
    have h1 := ncard_edgeSet_mul_period_le hk hV'2 hGO' hFree'
    have h2b := ncard_edgeSet_mul_period_le hk hVs2 hGOs hFrees
    calc G.edgeSet.ncard * (k ^ 2 - 2 * k - 1)
        = (G'.edgeSet.ncard + H_star.edgeSet.ncard) * (k ^ 2 - 2 * k - 1) := by rw [hEsum]
      _ = G'.edgeSet.ncard * (k ^ 2 - 2 * k - 1) +
            H_star.edgeSet.ncard * (k ^ 2 - 2 * k - 1) := add_mul ..
      _ ≤ (2 * k - 5) * (k * Nat.card V' - k - 1) +
            (2 * k - 5) * (k * Nat.card V_star - k - 1) := add_le_add h1 h2b
      _ ≤ (2 * k - 5) * (k * Nat.card V - k - 1) := t1_cut hk hV'2 hVs2 hVsum.le
  · have hnot : ¬ IsBiconnected G := (isBiconnected_iff_isVertexConnected_two hn3).not.mpr h2
    exact case_three_not_biconnected hO hk hFree (by omega) hnot

/-- Small-order triangulated bound when a finite `C_k`-free outerplanar plane drawing `(G, ν, γ)`
is biconnected and every innerface has size `3`. -/
theorem case_four_triangulated_biconnected [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) {k : ℕ} (hk : 3 ≤ k) (hFree : (cycleGraph k).Free G)
    (hbi : IsBiconnected G) (htri : ∀ f : InnerFace G ν γ, faceSize f = 3) :
    G.edgeSet.ncard * (k ^ 2 - 2 * k - 1) ≤ (2 * k - 5) * (k * Nat.card V - k - 1) := by
  have hn : 2 ≤ Nat.card V := hbi.1
  have he_eq : G.edgeSet.ncard + 3 = 2 * Nat.card V :=
    (biconnected_and_triangular_iff_ncard_edgeSet hO hn).mp ⟨hbi, htri⟩
  have hmax : IsEdgeMaximalOuterplanar G :=
    (isEdgeMaximalOuterplanar_iff_ncard_edgeSet hO.isOuterplanar hn).mpr he_eq
  have hn_lt : Nat.card V ≤ k - 1 := by
    by_contra! hk_le
    exact hFree (cycleGraph_isContained_of_isEdgeMaximalOuterplanar hO hn hmax hk (by omega))
  have he_val : G.edgeSet.ncard = 2 * Nat.card V - 3 := by omega
  rw [he_val]
  exact t1_triangulated hk hn hn_lt

end StandaloneCases

/-! ### 3. Linear-fractional upper bound (`ℕ`, `ℚ`, `ℝ`, `ℤ`) -/

section LinearFractionalUpperBound

private lemma cast_period_rat {k : ℕ} (hk : 3 ≤ k) :
    ((k ^ 2 - 2 * k - 1 : ℕ) : ℚ) = (k : ℚ) ^ 2 - 2 * (k : ℚ) - 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  have h1 : (d + 3) ^ 2 - 2 * (d + 3) - 1 = d ^ 2 + 4 * d + 2 := by
    have : (d + 3) ^ 2 = (d ^ 2 + 4 * d + 2) + 2 * (d + 3) + 1 := by ring
    omega
  rw [h1]; push_cast; ring

private lemma cast_num_rat {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (((2 * k - 5) * (k * n - k - 1) : ℕ) : ℚ) =
      (2 * (k : ℚ) - 5) * ((k : ℚ) * (n : ℚ) - (k : ℚ) - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 2 := ⟨n - 2, by omega⟩
  have h2 : (d + 3) * (n₀ + 2) - (d + 3) - 1 = (d + 3) * n₀ + d + 2 := by
    have : (d + 3) * (n₀ + 2) = (d + 3) * n₀ + d + 2 + (d + 3) + 1 := by ring
    omega
  rw [show 2 * (d + 3) - 5 = 2 * d + 1 by omega, h2]; push_cast; ring

private lemma period_rat_pos {k : ℕ} (hk : 3 ≤ k) :
    (0 : ℚ) < (k : ℚ) ^ 2 - 2 * (k : ℚ) - 1 := by
  rw [← cast_period_rat hk]
  exact Nat.cast_pos.mpr (t1_period_pos hk)

/-- Cleared `ℕ` linear-fractional upper bound on `outerplanarTuranNumber n (cycleGraph k)` for
`2 ≤ n` and `3 ≤ k`. -/
theorem outerplanarTuranNumber_cycleGraph_le_nat {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    outerplanarTuranNumber n (cycleGraph k) * (k ^ 2 - 2 * k - 1) ≤
      (2 * k - 5) * (k * n - k - 1) := by
  obtain ⟨G, hGO, hFree, hcard⟩ := exists_extremal_outerplanar (n := n) (cycleGraph_ne_bot hk)
  rw [← hcard]
  simpa [Nat.card_fin] using
    ncard_edgeSet_mul_period_le hk (by rw [Nat.card_fin]; exact hn) hGO hFree

/-- Rational linear-fractional upper bound on `outerplanarTuranNumber n (cycleGraph k)` for
`2 ≤ n` and `3 ≤ k`. -/
theorem outerplanarTuranNumber_cycleGraph_le_rat {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (outerplanarTuranNumber n (cycleGraph k) : ℚ) ≤
      ((2 * (k : ℚ) - 5) * ((k : ℚ) * (n : ℚ) - (k : ℚ) - 1)) /
        ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) := by
  rw [le_div_iff₀ (period_rat_pos hk), ← cast_period_rat hk, ← cast_num_rat hn hk]
  exact_mod_cast outerplanarTuranNumber_cycleGraph_le_nat hn hk

/-- Real linear-fractional upper bound on `outerplanarTuranNumber n (cycleGraph k)` for `2 ≤ n`
and `3 ≤ k`. -/
theorem outerplanarTuranNumber_cycleGraph_le_real {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (outerplanarTuranNumber n (cycleGraph k) : ℝ) ≤
      ((2 * (k : ℝ) - 5) * ((k : ℝ) * (n : ℝ) - (k : ℝ) - 1)) /
        ((k : ℝ) ^ 2 - 2 * (k : ℝ) - 1) := by
  have hq := outerplanarTuranNumber_cycleGraph_le_rat hn hk
  exact_mod_cast hq

/-- Real linear-fractional upper bound over integer parameters `2 ≤ n` and `3 ≤ k`. -/
theorem outerplanarTuranNumber_cycleGraph_le_int {n k : ℤ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (outerplanarTuranNumber n.toNat (cycleGraph k.toNat) : ℝ) ≤
      ((2 * (k : ℝ) - 5) * ((k : ℝ) * (n : ℝ) - (k : ℝ) - 1)) /
        ((k : ℝ) ^ 2 - 2 * (k : ℝ) - 1) := by
  have hr := outerplanarTuranNumber_cycleGraph_le_real (n := n.toNat) (k := k.toNat)
    (by omega) (by omega)
  have hn_cast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hk_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rwa [hn_cast, hk_cast] at hr

/-- Cleared integer linear-fractional upper bound over `2 ≤ n` and `3 ≤ k`. -/
theorem outerplanarTuranNumber_cycleGraph_le_int_mul {n k : ℤ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (outerplanarTuranNumber n.toNat (cycleGraph k.toNat) : ℤ) * (k ^ 2 - 2 * k - 1) ≤
      (2 * k - 5) * (k * n - k - 1) := by
  have hnat := outerplanarTuranNumber_cycleGraph_le_nat (n := n.toNat) (k := k.toNat)
    (by omega) (by omega)
  have hcast :
      ((outerplanarTuranNumber n.toNat (cycleGraph k.toNat) *
          (k.toNat ^ 2 - 2 * k.toNat - 1) : ℕ) : ℤ) ≤
        (((2 * k.toNat - 5) * (k.toNat * n.toNat - k.toNat - 1) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hnat
  have hn_cast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hk_cast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hper : ((k.toNat ^ 2 - 2 * k.toNat - 1 : ℕ) : ℤ) = k ^ 2 - 2 * k - 1 := by
    have h_eq : ((k.toNat ^ 2 - 2 * k.toNat - 1 : ℕ) : ℚ) =
        (k.toNat : ℚ) ^ 2 - 2 * (k.toNat : ℚ) - 1 := cast_period_rat (by omega)
    have hZ : ((k.toNat ^ 2 - 2 * k.toNat - 1 : ℕ) : ℤ) =
        (k.toNat : ℤ) ^ 2 - 2 * (k.toNat : ℤ) - 1 := by exact_mod_cast h_eq
    simpa [hk_cast] using hZ
  have hnum : (((2 * k.toNat - 5) * (k.toNat * n.toNat - k.toNat - 1) : ℕ) : ℤ) =
      (2 * k - 5) * (k * n - k - 1) := by
    have hZ : (((2 * k.toNat - 5) * (k.toNat * n.toNat - k.toNat - 1) : ℕ) : ℤ) =
        (2 * (k.toNat : ℤ) - 5) * ((k.toNat : ℤ) * (n.toNat : ℤ) - (k.toNat : ℤ) - 1) := by
      exact_mod_cast cast_num_rat (n := n.toNat) (k := k.toNat) (by omega) (by omega)
    simpa [hn_cast, hk_cast] using hZ
  simpa [Nat.cast_mul, hper, hnum] using hcast

end LinearFractionalUpperBound

/-! ### 4. Infinite sharpness family (`ℕ`, `ℚ`, `ℝ`, `ℤ`) -/

section SharpnessFamily

/-- Exact `ℕ` evaluation on the infinite sharpness family `n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]`
(`2 ≤ n`, `3 ≤ k`). -/
theorem outerplanarTuranNumber_cycleGraph_eq_of_modEq_nat {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hmod : n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]) :
    outerplanarTuranNumber n (cycleGraph k) =
      (2 * k - 5) * (k * n - k - 1) / (k ^ 2 - 2 * k - 1) := by
  refine le_antisymm ?_ (sharp_bound_le_outerplanarTuranNumber_of_modEq hn hk hmod)
  exact (Nat.le_div_iff_mul_le (t1_period_pos hk)).mpr
    (outerplanarTuranNumber_cycleGraph_le_nat hn hk)

/-- Exact `ℚ` evaluation on the infinite sharpness family `n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]`
(`2 ≤ n`, `3 ≤ k`). -/
theorem outerplanarTuranNumber_cycleGraph_eq_of_modEq_rat {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hmod : n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]) :
    (outerplanarTuranNumber n (cycleGraph k) : ℚ) =
      ((2 * (k : ℚ) - 5) * ((k : ℚ) * (n : ℚ) - (k : ℚ) - 1)) /
        ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) := by
  obtain ⟨_, hfz⟩ := fangZhaiFormula_eq_sharp_bound_of_modEq hn hk hmod
  rw [outerplanarTuranNumber_cycleGraph_eq_of_modEq_nat hn hk hmod, ← hfz,
    ← Int.cast_natCast (R := ℚ), natCast_fangZhaiFormula_eq_fangZhaiFormulaInt hn hk]
  exact fangZhaiFormulaInt_ratCast_eq_sharp_bound_of_modEq hn hk hmod

/-- Exact `ℝ` evaluation on the infinite sharpness family `n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]`
(`2 ≤ n`, `3 ≤ k`). -/
theorem outerplanarTuranNumber_cycleGraph_eq_of_modEq_real {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hmod : n ≡ k - 1 [MOD k ^ 2 - 2 * k - 1]) :
    (outerplanarTuranNumber n (cycleGraph k) : ℝ) =
      ((2 * (k : ℝ) - 5) * ((k : ℝ) * (n : ℝ) - (k : ℝ) - 1)) /
        ((k : ℝ) ^ 2 - 2 * (k : ℝ) - 1) := by
  have hq := outerplanarTuranNumber_cycleGraph_eq_of_modEq_rat hn hk hmod
  exact_mod_cast hq

private lemma int_modEq_to_nat {n k : ℤ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hmod : n ≡ k - 1 [ZMOD k ^ 2 - 2 * k - 1]) :
    n.toNat ≡ k.toNat - 1 [MOD k.toNat ^ 2 - 2 * k.toNat - 1] := by
  have hn_cast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hk_cast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hk1 : ((k.toNat - 1 : ℕ) : ℤ) = k - 1 := by omega
  have hper : ((k.toNat ^ 2 - 2 * k.toNat - 1 : ℕ) : ℤ) = k ^ 2 - 2 * k - 1 := by
    have hZ : ((k.toNat ^ 2 - 2 * k.toNat - 1 : ℕ) : ℤ) =
        (k.toNat : ℤ) ^ 2 - 2 * (k.toNat : ℤ) - 1 := by
      exact_mod_cast cast_period_rat (k := k.toNat) (by omega)
    simpa [hk_cast] using hZ
  rw [← Int.natCast_modEq_iff, hn_cast, hk1, hper]
  exact hmod

/-- Exact `ℝ` evaluation on the integer congruence class `n ≡ k - 1 [ZMOD k ^ 2 - 2 * k - 1]`
for `2 ≤ n` and `3 ≤ k`. -/
theorem outerplanarTuranNumber_cycleGraph_eq_of_modEq_int {n k : ℤ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hmod : n ≡ k - 1 [ZMOD k ^ 2 - 2 * k - 1]) :
    (outerplanarTuranNumber n.toNat (cycleGraph k.toNat) : ℝ) =
      ((2 * (k : ℝ) - 5) * ((k : ℝ) * (n : ℝ) - (k : ℝ) - 1)) /
        ((k : ℝ) ^ 2 - 2 * (k : ℝ) - 1) := by
  have hr := outerplanarTuranNumber_cycleGraph_eq_of_modEq_real (n := n.toNat) (k := k.toNat)
    (by omega) (by omega) (int_modEq_to_nat hn hk hmod)
  have hn_cast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hk_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rwa [hn_cast, hk_cast] at hr

end SharpnessFamily

/-! ### 5. Exact piecewise Fang–Zhai formula and sharpness-family agreement -/

section ExactPiecewiseFormula

/-- Exact outerplanar Turán number of `cycleGraph k` on `ℕ` for all `2 ≤ n` and `3 ≤ k`. -/
theorem outerplanarTuranNumber_cycleGraph_eq_fangZhaiFormula {n k : ℕ} (hn : 2 ≤ n)
    (hk : 3 ≤ k) :
    outerplanarTuranNumber n (cycleGraph k) = fangZhaiFormula n k := by
  refine le_antisymm ?_ (fangZhaiFormula_le_outerplanarTuranNumber hn hk)
  obtain ⟨G, hGO, hFree, hcard⟩ := exists_extremal_outerplanar (n := n) (cycleGraph_ne_bot hk)
  rw [← hcard]
  simpa [Nat.card_fin] using
    ncard_edgeSet_le_fangZhaiFormula hk (by rw [Nat.card_fin]; exact hn) hGO hFree

/-- Exact outerplanar Turán number of `cycleGraph k` on `ℤ` via `fangZhaiFormulaInt` (`2 ≤ n`,
`3 ≤ k`). -/
theorem outerplanarTuranNumber_cycleGraph_eq_fangZhaiFormulaInt {n k : ℤ} (hn : 2 ≤ n)
    (hk : 3 ≤ k) :
    (outerplanarTuranNumber n.toNat (cycleGraph k.toNat) : ℤ) = fangZhaiFormulaInt n k := by
  have hn_cast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hk_cast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
  rw [outerplanarTuranNumber_cycleGraph_eq_fangZhaiFormula (n := n.toNat) (k := k.toNat)
      (by omega) (by omega),
    natCast_fangZhaiFormula_eq_fangZhaiFormulaInt (by omega) (by omega), hn_cast, hk_cast]

/-- Literal real-floor piecewise formula for `outerplanarTuranNumber` of `cycleGraph k` with the
repaired `+ 2 * Int.floor ((lam : ℝ) / (k : ℝ))` sign (`2 ≤ n`, `3 ≤ k`). -/
theorem outerplanarTuranNumber_cycleGraph_eq_floor_formula_int {n k : ℤ} (hn : 2 ≤ n)
    (hk : 3 ≤ k) :
    (outerplanarTuranNumber n.toNat (cycleGraph k.toNat) : ℤ) =
      if n ≤ k - 1 then
        2 * n - 3
      else
        let lam : ℤ :=
          Int.floor (((k : ℝ) * (n : ℝ) - 2 * (k : ℝ) - 1) /
            ((k : ℝ) ^ 2 - 2 * (k : ℝ) - 1)) + 1
        if k ∣ lam then
          2 * n - lam + 2 * Int.floor ((lam : ℝ) / (k : ℝ)) - 3
        else
          2 * n - lam + 2 * Int.floor ((lam : ℝ) / (k : ℝ)) - 2 := by
  rw [outerplanarTuranNumber_cycleGraph_eq_fangZhaiFormulaInt hn hk, fangZhaiFormulaInt_def]
  have hden_nonneg : (0 : ℤ) ≤ k ^ 2 - 2 * k - 1 := by
    have : 2 ≤ k ^ 2 - 2 * k - 1 := by nlinarith
    omega
  have hk_nonneg : (0 : ℤ) ≤ k := by omega
  have h_floor_num :
      Int.floor (((k : ℝ) * (n : ℝ) - 2 * (k : ℝ) - 1) / ((k : ℝ) ^ 2 - 2 * (k : ℝ) - 1)) =
        (k * n - 2 * k - 1) / (k ^ 2 - 2 * k - 1) := by
    have hnum_cast : ((k : ℝ) * (n : ℝ) - 2 * (k : ℝ) - 1) = ((k * n - 2 * k - 1 : ℤ) : ℝ) := by
      push_cast; ring
    have hden_cast : ((k : ℝ) ^ 2 - 2 * (k : ℝ) - 1) = ((k ^ 2 - 2 * k - 1 : ℤ) : ℝ) := by
      push_cast; ring
    rw [hnum_cast, hden_cast, Int.floor_div_cast_of_nonneg hden_nonneg, Int.floor_intCast]
  have h_floor_lam : ∀ lam : ℤ, Int.floor ((lam : ℝ) / (k : ℝ)) = lam / k := fun lam ↦ by
    rw [Int.floor_div_cast_of_nonneg hk_nonneg, Int.floor_intCast]
  dsimp only
  simp only [h_floor_num, h_floor_lam]

/-- Exact agreement between the linear-fractional sharpness expression, `fangZhaiFormulaInt`, and
`outerplanarTuranNumber` whenever `n ≡ k - 1 [ZMOD k ^ 2 - 2 * k - 1]` (`2 ≤ n`, `3 ≤ k`). -/
theorem sharp_modEq_agrees_with_fangZhaiFormulaInt {n k : ℤ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    (hmod : n ≡ k - 1 [ZMOD k ^ 2 - 2 * k - 1]) :
    (fangZhaiFormulaInt n k : ℚ) =
        ((2 * (k : ℚ) - 5) * ((k : ℚ) * (n : ℚ) - (k : ℚ) - 1)) /
          ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) ∧
      (fangZhaiFormulaInt n k : ℝ) =
        ((2 * (k : ℝ) - 5) * ((k : ℝ) * (n : ℝ) - (k : ℝ) - 1)) /
          ((k : ℝ) ^ 2 - 2 * (k : ℝ) - 1) ∧
      (outerplanarTuranNumber n.toNat (cycleGraph k.toNat) : ℤ) = fangZhaiFormulaInt n k := by
  have hn_cast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hk_cast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hmod_nat := int_modEq_to_nat hn hk hmod
  have hrat : (fangZhaiFormulaInt n k : ℚ) =
      ((2 * (k : ℚ) - 5) * ((k : ℚ) * (n : ℚ) - (k : ℚ) - 1)) /
        ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) := by
    have hq := fangZhaiFormulaInt_ratCast_eq_sharp_bound_of_modEq (n := n.toNat) (k := k.toNat)
      (by omega) (by omega) hmod_nat
    have hnQ : ((n.toNat : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast hn_cast
    have hkQ : ((k.toNat : ℕ) : ℚ) = (k : ℚ) := by exact_mod_cast hk_cast
    have hnZ : ((n.toNat : ℕ) : ℤ) = n := hn_cast
    have hkZ : ((k.toNat : ℕ) : ℤ) = k := hk_cast
    simpa [hnZ, hkZ, hnQ, hkQ] using hq
  refine ⟨hrat, ?_, outerplanarTuranNumber_cycleGraph_eq_fangZhaiFormulaInt hn hk⟩
  exact_mod_cast hrat

end ExactPiecewiseFormula

/-! ### 6. Concrete evaluations and intended-domain joint non-vacuity witnesses -/

section ConcreteEvaluationsAndNonVacuity

/-- Exact outerplanar Turán number evaluation `ex_{\mathcal{OP}}(4, C_3) = 4`. -/
theorem outerplanarTuranNumber_four_cycleGraph_three :
    outerplanarTuranNumber 4 (cycleGraph 3) = 4 := by
  rw [outerplanarTuranNumber_cycleGraph_eq_fangZhaiFormula (by decide) (by decide),
    fangZhaiFormula_def]
  decide

/-- Exact outerplanar Turán number evaluation `ex_{\mathcal{OP}}(10, C_4) = 15`. -/
theorem outerplanarTuranNumber_ten_cycleGraph_four :
    outerplanarTuranNumber 10 (cycleGraph 4) = 15 := by
  rw [outerplanarTuranNumber_cycleGraph_eq_fangZhaiFormula (by decide) (by decide),
    fangZhaiFormula_def]
  decide

/-- Exact outerplanar Turán number evaluation `ex_{\mathcal{OP}}(18, C_5) = 30`. -/
theorem outerplanarTuranNumber_eighteen_cycleGraph_five :
    outerplanarTuranNumber 18 (cycleGraph 5) = 30 := by
  rw [outerplanarTuranNumber_cycleGraph_eq_fangZhaiFormula (by decide) (by decide),
    fangZhaiFormula_def]
  decide

private lemma cycleGraph_four_innerFace_props {ν : Fin 4 → ℂ}
    {γ : ∀ ⦃u v : Fin 4⦄, (cycleGraph 4).Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing (cycleGraph 4) ν γ) (hFree3 : (cycleGraph 3).Free (cycleGraph 4)) :
    (∃ f : InnerFace (cycleGraph 4) ν γ, 3 + 1 ≤ faceSize f) ∧
      (∀ f : InnerFace (cycleGraph 4) ν γ, faceSize f ≤ 5 - 1) := by
  have hcardE : (cycleGraph 4).edgeSet.ncard = 4 := by
    rw [Set.ncard_eq_toFinset_card' (cycleGraph 4).edgeSet]; decide
  have hconn : (cycleGraph 4).Connected := SimpleGraph.connected_cycleGraph_add_one (n := 3)
  have : Nonempty (cycleGraph 4).ConnectedComponent := ⟨(cycleGraph 4).connectedComponentMk 0⟩
  have : Subsingleton (cycleGraph 4).ConnectedComponent :=
    ⟨fun a b ↦ a.ind fun x ↦ b.ind fun y ↦ ConnectedComponent.eq.mpr (hconn x y)⟩
  have hcc1 : Nat.card (cycleGraph 4).ConnectedComponent = 1 := Nat.card_unique
  have hEuler := euler_innerFace_formula hO.isPlanarDrawing
  have hcardF : Nat.card (InnerFace (cycleGraph 4) ν γ) = 1 := by
    rw [Nat.card_fin] at hEuler; omega
  have hfinF : Finite (InnerFace (cycleGraph 4) ν γ) := finite_innerFace hO.isPlanarDrawing
  obtain ⟨⟨f₀⟩, _⟩ :=
    Nat.card_pos_iff.mp (by omega : 0 < Nat.card (InnerFace (cycleGraph 4) ν γ))
  have h_le4 : ∀ f : InnerFace (cycleGraph 4) ν γ, faceSize f ≤ 4 := fun f ↦ by
    obtain ⟨_, c, _, hc, _, _, hlen, _⟩ := exists_bounding_cycle_of_innerFace hO f
    have hcard_supp : c.support.tail.toFinset.card ≤ Fintype.card (Fin 4) :=
      Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support,
      Fintype.card_fin] at hcard_supp
    omega
  refine ⟨⟨f₀, ?_⟩, fun f ↦ by have := h_le4 f; omega⟩
  obtain ⟨_, c, _, hc, _, _, hlen, h3, _⟩ := exists_bounding_cycle_of_innerFace hO f₀
  have hne3 : faceSize f₀ ≠ 3 := fun hEq ↦
    (cycleGraph_free_iff_forall_isCycle (by decide : 3 ≤ 3)).mp hFree3 _ c hc
      (hlen.symm.trans hEq)
  omega

/-- Joint non-vacuity witness on `cycleGraph 4`: admits an outerplanar drawing `(ν, γ)` on `4`
vertices with `4` edges, is biconnected, `C_3`-free, and `C_5`-free, simultaneously satisfying all
hypotheses of the large-innerface bound (`k = 3`), the `(4+)`-innerface contraction bound (`k = 5`),
and the sharp congruence bounds at `(n, k) = (4, 3)`. -/
theorem nonvacuity_cycleGraph_four :
    ∃ (ν : Fin 4 → ℂ)
      (γ : ∀ ⦃u v : Fin 4⦄, (cycleGraph 4).Adj u v → _root_.Path (ν u) (ν v)),
      IsOuterplanarDrawing (cycleGraph 4) ν γ ∧
      (cycleGraph 3).Free (cycleGraph 4) ∧
      (cycleGraph 5).Free (cycleGraph 4) ∧
      IsBiconnected (cycleGraph 4) ∧
      (∃ f : InnerFace (cycleGraph 4) ν γ, 3 + 1 ≤ faceSize f) ∧
      ((∀ f : InnerFace (cycleGraph 4) ν γ, faceSize f ≤ 5 - 1) ∧
        ∃ f : InnerFace (cycleGraph 4) ν γ, 4 ≤ faceSize f) ∧
      (4 : ℕ) ≡ 3 - 1 [MOD 3 ^ 2 - 2 * 3 - 1] := by
  obtain ⟨ν, γ, hO⟩ :=
    HasNoncrossingEdges.exists_isOuterplanarDrawing (hasNoncrossingEdges_cycleGraph 4)
  have hFree3 : (cycleGraph 3).Free (cycleGraph 4) :=
    counterexample_printed_theorem_one_div_branch.2.2.2.1
  have hFree5 : (cycleGraph 5).Free (cycleGraph 4) := fun ⟨φ⟩ ↦ by
    have hle := Nat.card_le_card_of_injective φ φ.injective
    simp at hle
  have hbi : IsBiconnected (cycleGraph 4) := by
    rw [isBiconnected_iff, Nat.card_fin]
    refine ⟨by omega, SimpleGraph.connected_cycleGraph_add_one (n := 3), fun v hv ↦ ?_⟩
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
    obtain ⟨u, w, huv, hwv, _, hall⟩ := hv
    have hno : ∃ p : (cycleGraph 4).Walk u w, v ∉ p.support := by
      by_cases huw : u = w
      · subst huw; exact ⟨.nil, by simp [Ne.symm huv]⟩
      · by_cases hadj : (cycleGraph 4).Adj u w
        · exact ⟨.cons hadj .nil, by simp [Ne.symm huv, Ne.symm hwv]⟩
        · let m : Fin 4 := if u + 1 = v then u + 3 else u + 1
          have h1 : (cycleGraph 4).Adj u m := by
            fin_cases v <;> fin_cases u <;> decide
          have h2 : (cycleGraph 4).Adj m w := by
            revert huv hwv huw hadj
            fin_cases v <;> fin_cases u <;> fin_cases w <;> decide
          have hm : v ∉ (Walk.cons h1 (.cons h2 .nil)).support := by
            simp only [Walk.support_cons, Walk.support_nil]
            dsimp only [m]
            revert huv hwv huw hadj
            fin_cases v <;> fin_cases u <;> fin_cases w <;> decide
          exact ⟨.cons h1 (.cons h2 .nil), hm⟩
    obtain ⟨p, hp⟩ := hno
    exact hp (hall p)
  obtain ⟨h_large, h_le⟩ := cycleGraph_four_innerFace_props hO hFree3
  obtain ⟨f, hf⟩ := h_large
  exact ⟨ν, γ, hO, hFree3, hFree5, hbi, ⟨f, hf⟩, ⟨h_le, f, hf⟩, by decide⟩

/-- Joint non-vacuity witness on `extremalSeqGraph 4 1`: realizes a `10`-vertex, `15`-edge
`C_4`-free outerplanar plane drawing attaining `outerplanarTuranNumber 10 (cycleGraph 4) = 15`
with `10 ≡ 4 - 1 [MOD 4 ^ 2 - 2 * 4 - 1]`. -/
theorem nonvacuity_extremalSeqGraph_four_one :
    ∃ (ν : Fin (extremalSeqSize 4 1) → ℂ)
      (γ : ∀ ⦃u v : Fin (extremalSeqSize 4 1)⦄,
        (extremalSeqGraph 4 1).Adj u v → _root_.Path (ν u) (ν v)),
      IsOuterplanarDrawing (extremalSeqGraph 4 1) ν γ ∧
      (cycleGraph 4).Free (extremalSeqGraph 4 1) ∧
      Nat.card (Fin (extremalSeqSize 4 1)) = 10 ∧
      (extremalSeqGraph 4 1).edgeSet.ncard = 15 ∧
      (10 : ℕ) ≡ 4 - 1 [MOD 4 ^ 2 - 2 * 4 - 1] ∧
      (extremalSeqGraph 4 1).edgeSet.ncard = outerplanarTuranNumber 10 (cycleGraph 4) := by
  obtain ⟨hv, he, _, _, ⟨ν, γ, hO⟩, hFree⟩ := extremalSeqGraph_props (by decide : 3 ≤ 4) 1
  have hv10 : Nat.card (Fin (extremalSeqSize 4 1)) = 10 := by omega
  have he15 : (extremalSeqGraph 4 1).edgeSet.ncard = 15 := by omega
  exact ⟨ν, γ, hO, hFree, hv10, he15, by decide,
    he15.trans outerplanarTuranNumber_ten_cycleGraph_four.symm⟩

/-- Joint non-vacuity witness on `extremalSeqGraph 5 1`: realizes an `18`-vertex, `30`-edge
`C_5`-free outerplanar plane drawing attaining `outerplanarTuranNumber 18 (cycleGraph 5) = 30`
with `18 ≡ 5 - 1 [MOD 5 ^ 2 - 2 * 5 - 1]`. -/
theorem nonvacuity_extremalSeqGraph_five_one :
    ∃ (ν : Fin (extremalSeqSize 5 1) → ℂ)
      (γ : ∀ ⦃u v : Fin (extremalSeqSize 5 1)⦄,
        (extremalSeqGraph 5 1).Adj u v → _root_.Path (ν u) (ν v)),
      IsOuterplanarDrawing (extremalSeqGraph 5 1) ν γ ∧
      (cycleGraph 5).Free (extremalSeqGraph 5 1) ∧
      Nat.card (Fin (extremalSeqSize 5 1)) = 18 ∧
      (extremalSeqGraph 5 1).edgeSet.ncard = 30 ∧
      (18 : ℕ) ≡ 5 - 1 [MOD 5 ^ 2 - 2 * 5 - 1] ∧
      (extremalSeqGraph 5 1).edgeSet.ncard = outerplanarTuranNumber 18 (cycleGraph 5) := by
  obtain ⟨hv, he, _, _, ⟨ν, γ, hO⟩, hFree⟩ := extremalSeqGraph_props (by decide : 3 ≤ 5) 1
  have hv18 : Nat.card (Fin (extremalSeqSize 5 1)) = 18 := by omega
  have he30 : (extremalSeqGraph 5 1).edgeSet.ncard = 30 := by omega
  exact ⟨ν, γ, hO, hFree, hv18, he30, by decide,
    he30.trans outerplanarTuranNumber_eighteen_cycleGraph_five.symm⟩

/-- Joint non-vacuity witness for the non-biconnected cut case on `pathGraph 3`: realizes a
connected `3`-vertex `C_3`-free outerplanar plane drawing with `2 ≤ Nat.card (Fin 3)` and
`¬ IsBiconnected (pathGraph 3)`. -/
theorem nonvacuity_not_biconnected_pathThree :
    ∃ (ν : Fin 3 → ℂ) (γ : ∀ ⦃u v : Fin 3⦄, (pathGraph 3).Adj u v → _root_.Path (ν u) (ν v)),
      IsOuterplanarDrawing (pathGraph 3) ν γ ∧
      (cycleGraph 3).Free (pathGraph 3) ∧
      2 ≤ Nat.card (Fin 3) ∧
      ¬ IsBiconnected (pathGraph 3) ∧
      (pathGraph 3).edgeSet.ncard = 2 := by
  have hnc : (pathGraph 3).HasNoncrossingEdges :=
    (hasNoncrossingEdges_cycleGraph 3).mono pathGraph_le_cycleGraph
  obtain ⟨ν, γ, hO⟩ := HasNoncrossingEdges.exists_isOuterplanarDrawing hnc
  have hFree : (cycleGraph 3).Free (pathGraph 3) := by
    rw [cycleGraph_free_iff_forall_isCycle (by decide : 3 ≤ 3)]
    intro v c hc _
    exact (isAcyclic_pathGraph 3) c hc
  have he : (pathGraph 3).edgeSet.ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card' (pathGraph 3).edgeSet]; decide
  have hnot_bi : ¬ IsBiconnected (pathGraph 3) := by
    intro hbi
    have htri : ∀ f : InnerFace (pathGraph 3) ν γ, faceSize f = 3 := fun f ↦ by
      obtain ⟨_, c, _, hc, _, _, hlen, h3, _⟩ := exists_bounding_cycle_of_innerFace hO f
      have hcard_supp : c.support.tail.toFinset.card ≤ Fintype.card (Fin 3) :=
        Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support,
        Fintype.card_fin] at hcard_supp
      omega
    have heq := (biconnected_and_triangular_iff_ncard_edgeSet hO (by simp)).mp ⟨hbi, htri⟩
    rw [Nat.card_fin, he] at heq
    omega
  exact ⟨ν, γ, hO, hFree, by simp, hnot_bi, he⟩

/-- Joint non-vacuity witness for the triangulated biconnected case on `baseExtremalGraph 5`
(`4` vertices, `5` edges): realizes a `C_5`-free biconnected outerplanar plane drawing whose
innerfaces all have size `3`. -/
theorem nonvacuity_triangulated_baseExtremalGraph_five :
    ∃ (ν : Fin (5 - 1) → ℂ)
      (γ : ∀ ⦃u v : Fin (5 - 1)⦄, (baseExtremalGraph 5).Adj u v → _root_.Path (ν u) (ν v)),
      IsOuterplanarDrawing (baseExtremalGraph 5) ν γ ∧
      (cycleGraph 5).Free (baseExtremalGraph 5) ∧
      IsBiconnected (baseExtremalGraph 5) ∧
      (∀ f : InnerFace (baseExtremalGraph 5) ν γ, faceSize f = 3) ∧
      (baseExtremalGraph 5).edgeSet.ncard = 5 := by
  obtain ⟨_, ν, γ, hO⟩ := isOuterplanar_baseExtremalGraph 5
  obtain ⟨he5, hFree⟩ := ncard_edgeSet_and_free_baseExtremalGraph (by decide : 3 ≤ 5)
  have hbi_tri : IsBiconnected (baseExtremalGraph 5) ∧
      ∀ f : InnerFace (baseExtremalGraph 5) ν γ, faceSize f = 3 :=
    (biconnected_and_triangular_iff_ncard_edgeSet hO (by simp)).mpr (by rw [Nat.card_fin, he5])
  exact ⟨ν, γ, hO, hFree, hbi_tri.1, hbi_tri.2, he5⟩

end ConcreteEvaluationsAndNonVacuity

end Papers.arxiv_2310_00557
