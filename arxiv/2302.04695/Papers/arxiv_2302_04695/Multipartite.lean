/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Wang, Xinmin Hou, Yue Ma, "Spectral
   extrema of graphs with bounded clique number and matching number", arXiv:2302.04695v1,
   https://arxiv.org/abs/2302.04695v1, DOI: https://doi.org/10.1016/j.laa.2023.03.026. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04695.Defs
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spectral Theory of Complete Multipartite Graphs and `G_k(n, s)`

This module formalizes the multipartite spectral lemmas of Wang, Hou, and Ma (arXiv:2302.04695):
- Esser–Harary characteristic polynomial and largest-root characterization for complete
  multipartite graphs (`charpoly_completeMultipartiteGraphFin_eq`,
  `adjSpectralRadius_completeMultipartiteGraphFin_isGreatest`),
- Strict spectral-radius increase under balancing parts (`p j + 2 ≤ p i`), handled uniformly
  including empty parts (`p j = 0` or `∃ m, p m = 0`),
- Spectral extremality of `extremalGraph k n s` among complete `k`-partite graphs with at most `s`
  vertices in the first `k - 1` parts (`2 * s ≤ n`), and
- The star-Rayleigh lower bound `√(n - s) ≤ (extremalGraph k n s).adjSpectralRadius`.
-/

public section

namespace Papers.arxiv_2302_04695

open SimpleGraph
open scoped Matrix Polynomial

section EsserHarary

/-- A complete multipartite graph with at least two distinct nonempty parts is connected. -/
theorem completeMultipartiteGraphFin_connected_of_exists {k : ℕ} {p : Fin k → ℕ}
    {i j : Fin k} (hij : i ≠ j) (hi : 1 ≤ p i) (hj : 1 ≤ p j) :
    (completeMultipartiteGraphFin p).Connected := by
  let vi : Σ m : Fin k, Fin (p m) := ⟨i, ⟨0, hi⟩⟩
  let vj : Σ m : Fin k, Fin (p m) := ⟨j, ⟨0, hj⟩⟩
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨vi⟩ }
  by_cases huv : u.1 ≠ v.1
  · exact (completeMultipartiteGraphFin_adj.mpr huv).reachable
  · have hu : u.1 = v.1 := not_not.mp huv
    by_cases hui : u.1 ≠ i
    · exact (completeMultipartiteGraphFin_adj.mpr
        (show u.1 ≠ vi.1 from hui)).reachable.trans
        (completeMultipartiteGraphFin_adj.mpr
          (show vi.1 ≠ v.1 from (hu ▸ hui).symm)).reachable
    · have hui' : u.1 = i := not_not.mp hui
      have huj : u.1 ≠ j := hui' ▸ hij
      exact (completeMultipartiteGraphFin_adj.mpr
        (show u.1 ≠ vj.1 from huj)).reachable.trans
        (completeMultipartiteGraphFin_adj.mpr
          (show vj.1 ≠ v.1 from (hu ▸ huj).symm)).reachable

/-- A complete multipartite graph with `2 ≤ k` nonempty parts (`∀ i, 1 ≤ p i`) is connected. -/
theorem completeMultipartiteGraphFin_connected {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i) :
    (completeMultipartiteGraphFin p).Connected :=
  completeMultipartiteGraphFin_connected_of_exists (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff]) (hp ⟨0, by omega⟩) (hp ⟨1, by omega⟩)

private lemma perron_completeMultipartiteGraphFin {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i) :
    let K := completeMultipartiteGraphFin p
    let ρ := K.adjSpectralRadius
    0 < ρ ∧ ∃ (x : (Σ i : Fin k, Fin (p i)) → ℝ) (y : Fin k → ℝ) (S : ℝ),
      (∀ v, 0 < x v) ∧ (∀ i a, x ⟨i, a⟩ = y i) ∧ 0 < S ∧
      K.adjMatrix ℝ *ᵥ x = ρ • x ∧
      (∀ i, y i = S / (ρ + (p i : ℝ))) ∧
      1 - ∑ i : Fin k, (p i : ℝ) / (ρ + (p i : ℝ)) = 0 := by
  intro K ρ
  have hconn : K.Connected := completeMultipartiteGraphFin_connected hk hp
  obtain ⟨x, hx_pos, _, hx_eig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  let S : ℝ := ∑ v : Σ i : Fin k, Fin (p i), x v
  let v₀ : Σ i : Fin k, Fin (p i) := ⟨⟨0, by omega⟩, ⟨0, hp _⟩⟩
  let w₀ : Σ i : Fin k, Fin (p i) := ⟨⟨1, by omega⟩, ⟨0, hp _⟩⟩
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (hx_pos v₀)
      (Finset.single_le_sum (fun v _ ↦ (hx_pos v).le) (Finset.mem_univ v₀))
  have hρ_pos : 0 < ρ := by
    have heig0 := congrFun hx_eig v₀
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at heig0
    have hw_mem : w₀ ∈ K.neighborFinset v₀ := by
      rw [mem_neighborFinset, completeMultipartiteGraphFin_adj]
      simp [v₀, w₀, Fin.ext_iff]
    have hsum_pos : 0 < ∑ v ∈ K.neighborFinset v₀, x v :=
      lt_of_lt_of_le (hx_pos w₀)
        (Finset.single_le_sum (fun v _ ↦ (hx_pos v).le) hw_mem)
    rw [heig0] at hsum_pos
    exact pos_of_mul_pos_left hsum_pos (hx_pos v₀).le
  have hrow : ∀ (i : Fin k) (a : Fin (p i)), ρ * x ⟨i, a⟩ = S - ∑ b : Fin (p i), x ⟨i, b⟩ := by
    intro i a
    have heig_at := congrFun hx_eig ⟨i, a⟩
    rw [adjMatrix_mulVec_apply, neighborFinset_completeMultipartiteGraphFin,
      Finset.sum_sigma, Pi.smul_apply, smul_eq_mul] at heig_at
    have hsplit : (∑ b : Fin (p i), x ⟨i, b⟩) +
        ∑ j ∈ Finset.univ.erase i, ∑ b : Fin (p j), x ⟨j, b⟩ = S := by
      have hS_eq : S = ∑ j : Fin k, ∑ b : Fin (p j), x ⟨j, b⟩ := by
        dsimp only [S]
        exact Fintype.sum_sigma x
      rw [hS_eq]
      exact Finset.add_sum_erase Finset.univ (fun j ↦ ∑ b : Fin (p j), x ⟨j, b⟩)
        (Finset.mem_univ i)
    linarith
  let y : Fin k → ℝ := fun i ↦ x ⟨i, ⟨0, hp i⟩⟩
  have hxy : ∀ (i : Fin k) (a : Fin (p i)), x ⟨i, a⟩ = y i := by
    intro i a
    have h1 := hrow i a
    have h2 := hrow i ⟨0, hp i⟩
    exact mul_left_cancel₀ hρ_pos.ne' (by linarith)
  have hy_eq : ∀ i : Fin k, y i = S / (ρ + (p i : ℝ)) := by
    intro i
    have h1 := hrow i ⟨0, hp i⟩
    have hsum_i : ∑ b : Fin (p i), x ⟨i, b⟩ = (p i : ℝ) * y i := by
      calc ∑ b : Fin (p i), x ⟨i, b⟩ = ∑ _b : Fin (p i), y i :=
            Finset.sum_congr rfl fun b _ ↦ hxy i b
        _ = (p i : ℝ) * y i := by simp
    rw [hsum_i] at h1
    have hden : ρ + (p i : ℝ) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hden (by linarith)
  have hsum_one : 1 - ∑ i : Fin k, (p i : ℝ) / (ρ + (p i : ℝ)) = 0 := by
    have hS_calc : S = S * ∑ i : Fin k, (p i : ℝ) / (ρ + (p i : ℝ)) := by
      calc S = ∑ v : Σ i : Fin k, Fin (p i), x v := rfl
        _ = ∑ i : Fin k, ∑ a : Fin (p i), x ⟨i, a⟩ := Fintype.sum_sigma x
        _ = ∑ i : Fin k, (p i : ℝ) * (S / (ρ + (p i : ℝ))) :=
              Finset.sum_congr rfl fun i _ ↦ by
                calc ∑ a : Fin (p i), x ⟨i, a⟩ = ∑ _a : Fin (p i), y i :=
                      Finset.sum_congr rfl fun a _ ↦ hxy i a
                  _ = (p i : ℝ) * y i := by simp
                  _ = (p i : ℝ) * (S / (ρ + (p i : ℝ))) := by rw [hy_eq i]
        _ = ∑ i : Fin k, S * ((p i : ℝ) / (ρ + (p i : ℝ))) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
        _ = S * ∑ i : Fin k, (p i : ℝ) / (ρ + (p i : ℝ)) := (Finset.mul_sum _ _ _).symm
    have hsum_eq : ∑ i : Fin k, (p i : ℝ) / (ρ + (p i : ℝ)) = 1 :=
      mul_left_cancel₀ hS_pos.ne' (by linarith)
    linarith
  exact ⟨hρ_pos, x, y, S, hx_pos, hxy, hS_pos, hx_eig, hy_eq, hsum_one⟩

/-- The spectral radius of a complete multipartite graph with `2 ≤ k` nonempty parts is
strictly positive. -/
theorem adjSpectralRadius_completeMultipartiteGraphFin_pos {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i) :
    0 < (completeMultipartiteGraphFin p).adjSpectralRadius :=
  (perron_completeMultipartiteGraphFin hk hp).1

/-- **Esser–Harary characteristic polynomial formula** for complete multipartite graphs with
nonempty parts (`∀ i, 1 ≤ p i`). -/
theorem charpoly_completeMultipartiteGraphFin_eq {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, 1 ≤ p i) :
    ((completeMultipartiteGraphFin p).adjMatrix ℝ).charpoly =
      Polynomial.X ^ ((∑ i : Fin k, p i) - k) *
        ((∏ i : Fin k, (Polynomial.X + Polynomial.C (p i : ℝ))) -
          ∑ i : Fin k, Polynomial.C (p i : ℝ) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (p j : ℝ))) :=
  charpoly_adjMatrix_completeMultipartiteGraphFin hp

/-- **Esser–Harary spectral-radius characterization**: for `1 ≤ k` and nonempty parts
`∀ i, 1 ≤ p i`, the adjacency spectral radius of `completeMultipartiteGraphFin p` is the greatest
real root of `1 - ∑ i, p i / (r + p i) = 0` away from the poles `r = -p i`. -/
theorem adjSpectralRadius_completeMultipartiteGraphFin_isGreatest {k : ℕ} (hk : 1 ≤ k)
    {p : Fin k → ℕ} (hp : ∀ i, 1 ≤ p i) :
    IsGreatest
      {r : ℝ | (∀ i : Fin k, r + (p i : ℝ) ≠ 0) ∧
        1 - ∑ i : Fin k, (p i : ℝ) / (r + (p i : ℝ)) = 0}
      (completeMultipartiteGraphFin p).adjSpectralRadius := by
  let K := completeMultipartiteGraphFin p
  let ρ := K.adjSpectralRadius
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    have hnn : 0 ≤ ρ := adjSpectralRadius_nonneg K
    have hpi : (0 : ℝ) < (p i : ℝ) := Nat.cast_pos.mpr (hp i)
    linarith
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · have hIso : K ≃g (⊥ : SimpleGraph (Σ i : Fin 1, Fin (p i))) :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := by
            intro u v
            have huv : u.1 = v.1 := Subsingleton.elim _ _
            simp [K, huv] }
      have hρ0 : ρ = 0 := by
        change K.adjSpectralRadius = 0
        rw [hIso.adjSpectralRadius_eq, adjSpectralRadius_bot]
      change 1 - ∑ i : Fin 1, (p i : ℝ) / (ρ + (p i : ℝ)) = 0
      rw [hρ0]
      have hsum : ∑ i : Fin 1, (p i : ℝ) / (0 + (p i : ℝ)) = 1 := by
        calc ∑ i : Fin 1, (p i : ℝ) / (0 + (p i : ℝ))
            = ∑ _i : Fin 1, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
                rw [zero_add, div_self (Nat.cast_ne_zero.mpr (by have := hp i; omega))]
          _ = 1 := by simp
      linarith
    · obtain ⟨_, _, _, _, _, _, _, _, _, hsum⟩ := perron_completeMultipartiteGraphFin hk2 hp
      exact hsum
  · rintro r ⟨hr_ne, hr_eq⟩
    let P : ℝ := ∏ i : Fin k, (r + (p i : ℝ))
    have hterm : ∀ i : Fin k,
        (p i : ℝ) * ∏ j ∈ Finset.univ.erase i, (r + (p j : ℝ)) =
          P * ((p i : ℝ) / (r + (p i : ℝ))) := by
      intro i
      have hprod := Finset.mul_prod_erase Finset.univ (fun j : Fin k ↦ r + (p j : ℝ))
        (Finset.mem_univ i)
      have hne := hr_ne i
      have hdiv : ∏ j ∈ Finset.univ.erase i, (r + (p j : ℝ)) = P / (r + (p i : ℝ)) :=
        (eq_div_iff hne).mpr (by rw [mul_comm]; exact hprod)
      rw [hdiv]
      ring
    have heval_factor :
        P - ∑ i : Fin k, (p i : ℝ) * ∏ j ∈ Finset.univ.erase i, (r + (p j : ℝ)) = 0 := by
      have hsum : ∑ i : Fin k, (p i : ℝ) * ∏ j ∈ Finset.univ.erase i, (r + (p j : ℝ)) =
          P * ∑ i : Fin k, (p i : ℝ) / (r + (p i : ℝ)) := by
        calc ∑ i : Fin k, (p i : ℝ) * ∏ j ∈ Finset.univ.erase i, (r + (p j : ℝ))
            = ∑ i : Fin k, P * ((p i : ℝ) / (r + (p i : ℝ))) :=
                Finset.sum_congr rfl fun i _ ↦ hterm i
          _ = P * ∑ i : Fin k, (p i : ℝ) / (r + (p i : ℝ)) := (Finset.mul_sum _ _ _).symm
      rw [hsum, show ∑ i : Fin k, (p i : ℝ) / (r + (p i : ℝ)) = 1 by linarith, mul_one, sub_self]
    have heval : ((K.adjMatrix ℝ).charpoly).eval r = 0 := by
      change (((completeMultipartiteGraphFin p).adjMatrix ℝ).charpoly).eval r = 0
      rw [charpoly_completeMultipartiteGraphFin_eq hp, ← Polynomial.coe_evalRingHom,
        map_mul, map_sub, map_prod, map_sum]
      simp only [Polynomial.coe_evalRingHom]
      have h1 : ∏ i : Fin k, (Polynomial.X + Polynomial.C (p i : ℝ)).eval r = P :=
        Finset.prod_congr rfl fun i _ ↦ by simp
      have h2 : ∑ i : Fin k,
          (Polynomial.C (p i : ℝ) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (p j : ℝ))).eval r =
          ∑ i : Fin k, (p i : ℝ) * ∏ j ∈ Finset.univ.erase i, (r + (p j : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Polynomial.eval_prod]
      rw [h1, h2, heval_factor, mul_zero]
    have hmem : r ∈ ((K.adjMatrix ℝ).charpoly).roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr heval
    rw [K.roots_charpoly_adjMatrix_real] at hmem
    obtain ⟨m, -, hm⟩ := Multiset.mem_map.mp hmem
    have : Nonempty (Σ i : Fin k, Fin (p i)) := ⟨⟨⟨0, hk⟩, ⟨0, hp _⟩⟩⟩
    rw [← hm, K.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact K.adjEigenvalues_antitone (Fin.zero_le m)

/-- Unguarded companion to `adjSpectralRadius_completeMultipartiteGraphFin_isGreatest`: any pole
`r = -p i ≤ -1` lies strictly below the nonnegative spectral radius. -/
theorem adjSpectralRadius_completeMultipartiteGraphFin_isGreatest' {k : ℕ} (hk : 1 ≤ k)
    {p : Fin k → ℕ} (hp : ∀ i, 1 ≤ p i) :
    IsGreatest
      {r : ℝ | 1 - ∑ i : Fin k, (p i : ℝ) / (r + (p i : ℝ)) = 0}
      (completeMultipartiteGraphFin p).adjSpectralRadius := by
  have hmain := adjSpectralRadius_completeMultipartiteGraphFin_isGreatest hk hp
  refine ⟨hmain.1.2, fun r hr ↦ ?_⟩
  by_cases hne : ∀ i : Fin k, r + (p i : ℝ) ≠ 0
  · exact hmain.2 ⟨hne, hr⟩
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    have hpi : (1 : ℝ) ≤ (p i : ℝ) := Nat.one_le_cast.mpr (hp i)
    have hnn : 0 ≤ (completeMultipartiteGraphFin p).adjSpectralRadius :=
      adjSpectralRadius_nonneg _
    linarith

end EsserHarary

section Balancing

private def vertexShiftEquiv {k : ℕ} (p : Fin k → ℕ) {i j : Fin k} (hij : p j + 2 ≤ p i) :
    (Σ m : Fin k, Fin (p m)) ≃
      (Σ m : Fin k, Fin (if m = i then p i - 1 else if m = j then p j + 1 else p m)) where
  toFun u :=
    ⟨if u.1 = i ∧ u.2.val = p i - 1 then j else u.1,
     ⟨if u.1 = i ∧ u.2.val = p i - 1 then p j else u.2.val, by
      have hij_ne : i ≠ j := by rintro rfl; omega
      by_cases h : u.1 = i ∧ u.2.val = p i - 1
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
        rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn hij_ne.symm),
          ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
        exact Nat.lt_succ_self _
      · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
          ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)]
        by_cases h1 : u.1 = i
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
          have hlt : u.2.val < p i := Nat.lt_of_lt_of_eq u.2.isLt (congrArg p h1)
          have hne : u.2.val ≠ p i - 1 := fun heq ↦ h ⟨h1, heq⟩
          omega
        · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h1)]
          by_cases h2 : u.1 = j
          · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
            have hlt : u.2.val < p j := Nat.lt_of_lt_of_eq u.2.isLt (congrArg p h2)
            omega
          · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h2)]
            exact u.2.isLt⟩⟩
  invFun v :=
    ⟨if v.1 = j ∧ v.2.val = p j then i else v.1,
     ⟨if v.1 = j ∧ v.2.val = p j then p i - 1 else v.2.val, by
      have hij_ne : i ≠ j := by rintro rfl; omega
      by_cases h : v.1 = j ∧ v.2.val = p j
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
        omega
      · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
          ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)]
        have hv := v.2.isLt
        by_cases h1 : v.1 = j
        · simp only [h1, hij_ne.symm, ↓reduceIte] at hv
          have hne : v.2.val ≠ p j := fun heq ↦ h ⟨h1, heq⟩
          exact Nat.lt_of_lt_of_eq (by omega : v.2.val < p j) (congrArg p h1).symm
        · by_cases h2 : v.1 = i
          · simp only [h2, ↓reduceIte] at hv
            exact Nat.lt_of_lt_of_eq (by omega : v.2.val < p i) (congrArg p h2).symm
          · simp only [h2, h1, ↓reduceIte] at hv
            exact hv⟩⟩
  left_inv u := by
    rcases u with ⟨m, a⟩
    by_cases h : m = i ∧ a.val = p i - 1
    · have hjj : j = j ∧ p j = p j := ⟨rfl, rfl⟩
      have hfst :
          (if (if m = i ∧ a.val = p i - 1 then j else m) = j ∧
              (if m = i ∧ a.val = p i - 1 then p j else a.val) = p j
            then i else if m = i ∧ a.val = p i - 1 then j else m) = m := by
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hjj hn)]
        exact h.1.symm
      refine Sigma.ext hfst ((Fin.heq_ext_iff (congrArg p hfst)).mpr ?_)
      change (if (if m = i ∧ a.val = p i - 1 then j else m) = j ∧
          (if m = i ∧ a.val = p i - 1 then p j else a.val) = p j
        then p i - 1 else if m = i ∧ a.val = p i - 1 then p j else a.val) = a.val
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hjj hn)]
      exact h.2.symm
    · have h' : ¬ (m = j ∧ a.val = p j) := by
        rintro ⟨hmj, ha⟩
        have hlt : a.val < p j := Nat.lt_of_lt_of_eq a.isLt (congrArg p hmj)
        omega
      have hfst :
          (if (if m = i ∧ a.val = p i - 1 then j else m) = j ∧
              (if m = i ∧ a.val = p i - 1 then p j else a.val) = p j
            then i else if m = i ∧ a.val = p i - 1 then j else m) = m := by
        rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
          ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
          ite_eq_right_iff.mpr (fun hn ↦ absurd hn h')]
      refine Sigma.ext hfst ((Fin.heq_ext_iff (congrArg p hfst)).mpr ?_)
      change (if (if m = i ∧ a.val = p i - 1 then j else m) = j ∧
          (if m = i ∧ a.val = p i - 1 then p j else a.val) = p j
        then p i - 1 else if m = i ∧ a.val = p i - 1 then p j else a.val) = a.val
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
        ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
        ite_eq_right_iff.mpr (fun hn ↦ absurd hn h')]
  right_inv v := by
    rcases v with ⟨m, b⟩
    have hij_ne : i ≠ j := by rintro rfl; omega
    let q : Fin k → ℕ := fun x ↦ if x = i then p i - 1 else if x = j then p j + 1 else p x
    by_cases h : m = j ∧ b.val = p j
    · have hii : i = i ∧ p i - 1 = p i - 1 := ⟨rfl, rfl⟩
      have hfst :
          (if (if m = j ∧ b.val = p j then i else m) = i ∧
              (if m = j ∧ b.val = p j then p i - 1 else b.val) = p i - 1
            then j else if m = j ∧ b.val = p j then i else m) = m := by
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hii hn)]
        exact h.1.symm
      refine Sigma.ext hfst ((Fin.heq_ext_iff (congrArg q hfst)).mpr ?_)
      change (if (if m = j ∧ b.val = p j then i else m) = i ∧
          (if m = j ∧ b.val = p j then p i - 1 else b.val) = p i - 1
        then p j else if m = j ∧ b.val = p j then p i - 1 else b.val) = b.val
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hii hn)]
      exact h.2.symm
    · have h' : ¬ (m = i ∧ b.val = p i - 1) := by
        rintro ⟨hmi, hb⟩
        have hv := b.isLt
        simp only [hmi, ↓reduceIte] at hv
        omega
      have hfst :
          (if (if m = j ∧ b.val = p j then i else m) = i ∧
              (if m = j ∧ b.val = p j then p i - 1 else b.val) = p i - 1
            then j else if m = j ∧ b.val = p j then i else m) = m := by
        rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
          ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
          ite_eq_right_iff.mpr (fun hn ↦ absurd hn h')]
      refine Sigma.ext hfst ((Fin.heq_ext_iff (congrArg q hfst)).mpr ?_)
      change (if (if m = j ∧ b.val = p j then i else m) = i ∧
          (if m = j ∧ b.val = p j then p i - 1 else b.val) = p i - 1
        then p j else if m = j ∧ b.val = p j then p i - 1 else b.val) = b.val
      rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
        ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
        ite_eq_right_iff.mpr (fun hn ↦ absurd hn h')]

private lemma vertexShiftEquiv_fst {k : ℕ} (p : Fin k → ℕ) {i j : Fin k} (hij : p j + 2 ≤ p i)
    (u : Σ m : Fin k, Fin (p m)) :
    (vertexShiftEquiv p hij u).1 =
      if u = ⟨i, ⟨p i - 1, by omega⟩⟩ then j else u.1 := by
  rcases u with ⟨m, a⟩
  dsimp only [vertexShiftEquiv]
  by_cases h : m = i ∧ a.val = p i - 1
  · have hu : (⟨m, a⟩ : Σ r : Fin k, Fin (p r)) = ⟨i, ⟨p i - 1, by omega⟩⟩ :=
      Sigma.ext h.1 ((Fin.heq_ext_iff (congrArg p h.1)).mpr h.2)
    simp [hu]
  · have hu : (⟨m, a⟩ : Σ r : Fin k, Fin (p r)) ≠ ⟨i, ⟨p i - 1, by omega⟩⟩ := by
      intro heq
      exact h ⟨congrArg Sigma.fst heq,
        congrArg (fun x : Σ r : Fin k, Fin (p r) ↦ x.2.val) heq⟩
    simp [h, hu]

private lemma completeMultipartiteGraphFin_lt_balance_of_zero {k : ℕ} (p : Fin k → ℕ)
    {i j : Fin k} (hij : p j + 2 ≤ p i) (hpj : p j = 0) :
    (completeMultipartiteGraphFin p).adjSpectralRadius <
      (completeMultipartiteGraphFin fun m ↦
        if m = i then p i - 1 else if m = j then p j + 1 else p m).adjSpectralRadius := by
  let p' : Fin k → ℕ := fun m ↦ if m = i then p i - 1 else if m = j then p j + 1 else p m
  let K := completeMultipartiteGraphFin p
  let K' := completeMultipartiteGraphFin p'
  let e := vertexShiftEquiv p hij
  let H : SimpleGraph (Σ m : Fin k, Fin (p m)) := K'.comap e
  let _ : DecidableRel H.Adj := fun u v ↦ inferInstanceAs (Decidable ((e u).1 ≠ (e v).1))
  have hij_ne : i ≠ j := by rintro rfl; omega
  have hp'i : 1 ≤ p' i := by simp only [p', ↓reduceIte]; omega
  have hp'j : 1 ≤ p' j := by simp only [p', hij_ne.symm, ↓reduceIte]; omega
  have hK'_conn : K'.Connected :=
    completeMultipartiteGraphFin_connected_of_exists hij_ne hp'i hp'j
  let eIso : K' ≃g H :=
    { toEquiv := e.symm
      map_rel_iff' := fun {a b} ↦ by
        change H.Adj (e.symm a) (e.symm b) ↔ K'.Adj a b
        simp [H, comap_adj, e.apply_symm_apply] }
  have hH_conn : H.Connected := by
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨e.symm ⟨i, ⟨0, hp'i⟩⟩⟩ }
    obtain ⟨w⟩ := hK'_conn (e u) (e v)
    have hwalk := w.map eIso.toHom
    change H.Walk (e.symm (e u)) (e.symm (e v)) at hwalk
    rw [e.symm_apply_apply, e.symm_apply_apply] at hwalk
    exact ⟨hwalk⟩
  let v₀ : Σ m : Fin k, Fin (p m) := ⟨i, ⟨p i - 1, by omega⟩⟩
  have hno_j : ∀ v : Σ m : Fin k, Fin (p m), v.1 ≠ j := by
    rintro ⟨m, a⟩ hmj
    dsimp only at hmj
    have hlt : a.val < p j := (congrArg p hmj) ▸ a.isLt
    omega
  have hKH : K < H := by
    refine lt_of_le_of_ne (fun u v huv ↦ ?_) (fun heq ↦ ?_)
    · change (e u).1 ≠ (e v).1
      rw [vertexShiftEquiv_fst, vertexShiftEquiv_fst]
      change (if u = v₀ then j else u.1) ≠ (if v = v₀ then j else v.1)
      by_cases hu : u = v₀ <;> by_cases hv : v = v₀
      · subst hu hv; exact False.elim (K.loopless.irrefl v₀ huv)
      · simp only [hu, hv, ↓reduceIte]; exact (hno_j v).symm
      · simp only [hu, hv, ↓reduceIte]; exact hno_j u
      · simp only [hu, hv, ↓reduceIte]; exact huv
    · let v₁ : Σ m : Fin k, Fin (p m) := ⟨i, ⟨0, by omega⟩⟩
      have hv₁_ne : v₁ ≠ v₀ := by
        intro h
        have hv : (0 : ℕ) = p i - 1 := congrArg (fun x : Σ m : Fin k, Fin (p m) ↦ x.2.val) h
        omega
      have hH_adj : H.Adj v₀ v₁ := by
        change (e v₀).1 ≠ (e v₁).1
        rw [vertexShiftEquiv_fst, vertexShiftEquiv_fst]
        change (if v₀ = v₀ then j else v₀.1) ≠ (if v₁ = v₀ then j else v₁.1)
        simp only [↓reduceIte, hv₁_ne]
        exact hij_ne.symm
      rw [← heq] at hH_adj
      exact hH_adj rfl
  change K.adjSpectralRadius < K'.adjSpectralRadius
  rw [eIso.adjSpectralRadius_eq]
  exact hH_conn.adjSpectralRadius_lt_of_lt_right hKH

private lemma completeMultipartiteGraphFin_lt_balance_of_pos {k : ℕ} (hk : 2 ≤ k)
    {p : Fin k → ℕ} (hp : ∀ m, 1 ≤ p m) {i j : Fin k} (hij : p j + 2 ≤ p i) :
    (completeMultipartiteGraphFin p).adjSpectralRadius <
      (completeMultipartiteGraphFin fun m ↦
        if m = i then p i - 1 else if m = j then p j + 1 else p m).adjSpectralRadius := by
  let p' : Fin k → ℕ := fun m ↦ if m = i then p i - 1 else if m = j then p j + 1 else p m
  let K := completeMultipartiteGraphFin p
  let K' := completeMultipartiteGraphFin p'
  let ρ := K.adjSpectralRadius
  obtain ⟨hρ_pos, x, y, S, hx_pos, hxy, hS_pos, hx_eig, hy_eq, hsum_one⟩ :=
    perron_completeMultipartiteGraphFin hk hp
  have hij_ne : i ≠ j := by rintro rfl; omega
  have hpj_lt_ρ : (p j : ℝ) < ρ := by
    by_contra hle
    push Not at hle
    have hterm_ge : ∀ m : Fin k,
        (p m : ℝ) / ((p j : ℝ) + (p m : ℝ)) ≤ (p m : ℝ) / (ρ + (p m : ℝ)) := by
      intro m
      have hpm : (0 : ℝ) ≤ (p m : ℝ) := Nat.cast_nonneg _
      have hden : 0 < ρ + (p m : ℝ) := by positivity
      exact div_le_div_of_nonneg_left hpm hden (by linarith)
    have hterm_nn : ∀ m : Fin k, 0 ≤ (p m : ℝ) / (ρ + (p m : ℝ)) := fun m ↦ by positivity
    have hpair_le :
        (p i : ℝ) / (ρ + (p i : ℝ)) + (p j : ℝ) / (ρ + (p j : ℝ)) ≤
          ∑ m : Fin k, (p m : ℝ) / (ρ + (p m : ℝ)) := by
      have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hterm_nn m
      rwa [Finset.sum_pair hij_ne] at hsum_le
    have hj_ge : (1 : ℝ) / 2 ≤ (p j : ℝ) / (ρ + (p j : ℝ)) := by
      have hpj_pos : (0 : ℝ) < (p j : ℝ) := Nat.cast_pos.mpr (hp j)
      have hhalf : (1 : ℝ) / 2 = (p j : ℝ) / ((p j : ℝ) + (p j : ℝ)) := by
        field_simp
        ring
      rw [hhalf]
      exact hterm_ge j
    have hi_gt : (1 : ℝ) / 2 < (p i : ℝ) / (ρ + (p i : ℝ)) := by
      have hpi_gt : (p j : ℝ) + 2 ≤ (p i : ℝ) := by exact_mod_cast hij
      have hpj_pos : (0 : ℝ) < (p j : ℝ) := Nat.cast_pos.mpr (hp j)
      have hden_pos : 0 < (p j : ℝ) + (p i : ℝ) := by positivity
      have hstrict : (1 : ℝ) / 2 < (p i : ℝ) / ((p j : ℝ) + (p i : ℝ)) := by
        rw [div_lt_div_iff₀ two_pos hden_pos]
        linarith
      exact lt_of_lt_of_le hstrict (hterm_ge i)
    linarith
  let e := vertexShiftEquiv p hij
  let H : SimpleGraph (Σ m : Fin k, Fin (p m)) := K'.comap e
  let _ : DecidableRel H.Adj := fun u v ↦ inferInstanceAs (Decidable ((e u).1 ≠ (e v).1))
  let eIso : H ≃g K' :=
    { toEquiv := e
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  let v₀ : Σ m : Fin k, Fin (p m) := ⟨i, ⟨p i - 1, by omega⟩⟩
  let d : (Σ m : Fin k, Fin (p m)) → (Σ m : Fin k, Fin (p m)) → ℝ :=
    fun u v ↦ (if H.Adj u v then (1 : ℝ) else 0) - (if K.Adj u v then 1 else 0)
  have hd_symm : ∀ u v, d u v = d v u := fun u v ↦ by
    simp only [d, H.adj_comm, K.adj_comm]
  have hd_self : d v₀ v₀ = 0 := by simp [d]
  have hd_ne : ∀ u v, u ≠ v₀ → v ≠ v₀ → d u v = 0 := by
    intro u v hu hv
    have hH : H.Adj u v ↔ K.Adj u v := by
      change (e u).1 ≠ (e v).1 ↔ u.1 ≠ v.1
      rw [vertexShiftEquiv_fst, vertexShiftEquiv_fst]
      change (if u = v₀ then j else u.1) ≠ (if v = v₀ then j else v.1) ↔ u.1 ≠ v.1
      simp [hu, hv]
    simp [d, hH]
  have hrow_sum :
      ∑ v : Σ m : Fin k, Fin (p m), d v₀ v * x v =
        ((p i - 1 : ℕ) : ℝ) * y i - (p j : ℝ) * y j := by
    rw [Fintype.sum_sigma]
    have hpart : ∀ m : Fin k,
        ∑ a : Fin (p m), d v₀ ⟨m, a⟩ * x ⟨m, a⟩ =
          if m = i then ((p i - 1 : ℕ) : ℝ) * y i
          else if m = j then -((p j : ℝ) * y j)
          else 0 := by
      intro m
      by_cases hmi : m = i
      · subst hmi
        simp only [↓reduceIte]
        let a₀ : Fin (p m) := ⟨p m - 1, by omega⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
        have hself0 : d v₀ ⟨m, a₀⟩ * x ⟨m, a₀⟩ = 0 := by
          have ha₀ : (⟨m, a₀⟩ : Σ r : Fin k, Fin (p r)) = v₀ := rfl
          rw [ha₀, hd_self, zero_mul]
        have herase :
            ∑ a ∈ Finset.univ.erase a₀, d v₀ ⟨m, a⟩ * x ⟨m, a⟩ =
              ∑ _a ∈ Finset.univ.erase a₀, y m := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hne_a : a ≠ a₀ := Finset.ne_of_mem_erase ha
          have hne_v : (⟨m, a⟩ : Σ r : Fin k, Fin (p r)) ≠ v₀ := fun h ↦
            hne_a (Fin.ext (congrArg (fun x : Σ r : Fin k, Fin (p r) ↦ x.2.val) h))
          have hH_adj : H.Adj v₀ ⟨m, a⟩ := by
            change (e v₀).1 ≠ (e ⟨m, a⟩).1
            rw [vertexShiftEquiv_fst, vertexShiftEquiv_fst]
            simp only [v₀, ↓reduceIte, hne_v]
            exact hij_ne.symm
          have hK_nadj : ¬ K.Adj v₀ ⟨m, a⟩ := by
            change ¬ v₀.1 ≠ m
            simp [v₀]
          simp only [d, hH_adj, ↓reduceIte, hK_nadj, sub_zero, one_mul, hxy m a]
        rw [hself0, zero_add, herase, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      · by_cases hmj : m = j
        · subst hmj
          simp only [hmi, ↓reduceIte]
          have hsum_j :
              ∑ a : Fin (p m), d v₀ ⟨m, a⟩ * x ⟨m, a⟩ = ∑ _a : Fin (p m), -y m := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hne_v : (⟨m, a⟩ : Σ r : Fin k, Fin (p r)) ≠ v₀ :=
              fun h ↦ hmi (congrArg Sigma.fst h)
            have hH_nadj : ¬ H.Adj v₀ ⟨m, a⟩ := by
              change ¬ (e v₀).1 ≠ (e ⟨m, a⟩).1
              rw [vertexShiftEquiv_fst, vertexShiftEquiv_fst]
              simp [v₀, hne_v]
            have hK_adj : K.Adj v₀ ⟨m, a⟩ := by
              change v₀.1 ≠ m
              exact hij_ne
            simp only [d, hH_nadj, ↓reduceIte, hK_adj, zero_sub, neg_one_mul, hxy m a]
          rw [hsum_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        · simp only [hmi, hmj, ↓reduceIte]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          have hne_v : (⟨m, a⟩ : Σ r : Fin k, Fin (p r)) ≠ v₀ :=
            fun h ↦ hmi (congrArg Sigma.fst h)
          have hH_adj : H.Adj v₀ ⟨m, a⟩ := by
            change (e v₀).1 ≠ (e ⟨m, a⟩).1
            rw [vertexShiftEquiv_fst, vertexShiftEquiv_fst]
            simp [v₀, hne_v, Ne.symm hmj]
          have hK_adj : K.Adj v₀ ⟨m, a⟩ := by
            change v₀.1 ≠ m
            exact Ne.symm hmi
          simp [d, hH_adj, hK_adj]
    calc ∑ m : Fin k, ∑ a : Fin (p m), d v₀ ⟨m, a⟩ * x ⟨m, a⟩
        = ∑ m : Fin k,
            (if m = i then ((p i - 1 : ℕ) : ℝ) * y i
            else if m = j then -((p j : ℝ) * y j)
            else 0) := Finset.sum_congr rfl fun m _ ↦ hpart m
      _ = ((p i - 1 : ℕ) : ℝ) * y i - (p j : ℝ) * y j := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hj_mem : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
          simp only [hij_ne.symm, ↓reduceIte]
          have hrest :
              ∑ m ∈ (Finset.univ.erase i).erase j,
                (if m = i then ((p i - 1 : ℕ) : ℝ) * y i
                else if m = j then -((p j : ℝ) * y j)
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have hm1 : m ≠ j := Finset.ne_of_mem_erase hm
            have hm2 : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
            simp [hm1, hm2]
          rw [hrest, add_zero]
          ring
  have hquad_eq :
      x ⬝ᵥ ((H.adjMatrix ℝ - K.adjMatrix ℝ) *ᵥ x) =
        2 * y i * (((p i - 1 : ℕ) : ℝ) * y i - (p j : ℝ) * y j) := by
    rw [dotProduct_adjMatrix_sub_mulVec K H x x]
    change ∑ u, ∑ v, d u v * (x u * x v) = _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
    have hfirst :
        ∑ v : Σ m : Fin k, Fin (p m), d v₀ v * (x v₀ * x v) =
          x v₀ * (((p i - 1 : ℕ) : ℝ) * y i - (p j : ℝ) * y j) := by
      calc ∑ v, d v₀ v * (x v₀ * x v) = ∑ v, x v₀ * (d v₀ v * x v) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = x v₀ * ∑ v, d v₀ v * x v := (Finset.mul_sum _ _ _).symm
        _ = x v₀ * (((p i - 1 : ℕ) : ℝ) * y i - (p j : ℝ) * y j) := by rw [hrow_sum]
    have hsecond :
        ∑ u ∈ Finset.univ.erase v₀, ∑ v : Σ m : Fin k, Fin (p m), d u v * (x u * x v) =
          x v₀ * (((p i - 1 : ℕ) : ℝ) * y i - (p j : ℝ) * y j) := by
      have hinner : ∀ u ∈ Finset.univ.erase v₀,
          ∑ v : Σ m : Fin k, Fin (p m), d u v * (x u * x v) = d v₀ u * (x v₀ * x u) := by
        intro u hu
        have hu_ne : u ≠ v₀ := Finset.ne_of_mem_erase hu
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
        have hzero :
            ∑ v ∈ Finset.univ.erase v₀, d u v * (x u * x v) = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by
            rw [hd_ne u v hu_ne (Finset.ne_of_mem_erase hv), zero_mul]
        rw [hzero, add_zero, hd_symm u v₀]
        ring
      rw [Finset.sum_congr rfl hinner]
      have hadd0 :
          d v₀ v₀ * (x v₀ * x v₀) +
            ∑ u ∈ Finset.univ.erase v₀, d v₀ u * (x v₀ * x u) =
          ∑ u : Σ m : Fin k, Fin (p m), d v₀ u * (x v₀ * x u) :=
        Finset.add_sum_erase Finset.univ (fun u ↦ d v₀ u * (x v₀ * x u)) (Finset.mem_univ v₀)
      rw [hd_self, zero_mul, zero_add] at hadd0
      rw [hadd0, hfirst]
    have hxv₀ : x v₀ = y i := hxy i ⟨p i - 1, by omega⟩
    rw [hfirst, hsecond, hxv₀]
    ring
  have hquad_pos : 0 < x ⬝ᵥ ((H.adjMatrix ℝ - K.adjMatrix ℝ) *ᵥ x) := by
    rw [hquad_eq, hy_eq i, hy_eq j]
    have hpi1 : ((p i - 1 : ℕ) : ℝ) = (p i : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p i), Nat.cast_one]
    have hden_i : 0 < ρ + (p i : ℝ) := by positivity
    have hden_j : 0 < ρ + (p j : ℝ) := by positivity
    have hnum_pos : 0 < ρ * ((p i : ℝ) - 1 - (p j : ℝ)) - (p j : ℝ) := by
      have hgap : (1 : ℝ) ≤ (p i : ℝ) - 1 - (p j : ℝ) := by
        have hle : (p j : ℝ) + 2 ≤ (p i : ℝ) := by exact_mod_cast hij
        linarith
      nlinarith
    have hid :
        2 * (S / (ρ + (p i : ℝ))) *
            (((p i - 1 : ℕ) : ℝ) * (S / (ρ + (p i : ℝ))) - (p j : ℝ) * (S / (ρ + (p j : ℝ)))) =
          2 * (S / (ρ + (p i : ℝ))) * S *
            ((ρ * ((p i : ℝ) - 1 - (p j : ℝ)) - (p j : ℝ)) /
              ((ρ + (p i : ℝ)) * (ρ + (p j : ℝ)))) := by
      rw [hpi1]
      field_simp
      ring
    rw [hid]
    have hyi_pos : 0 < S / (ρ + (p i : ℝ)) := div_pos hS_pos hden_i
    exact mul_pos (mul_pos (mul_pos two_pos hyi_pos) hS_pos)
      (div_pos hnum_pos (mul_pos hden_i hden_j))
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨v₀, (hx_pos v₀).ne'⟩
  rw [← eIso.adjSpectralRadius_eq]
  exact adjSpectralRadius_lt_of_quad_sub_pos hx_ne hx_eig hquad_pos

private def completeMultipartiteRestrictIso {k r : ℕ} (p : Fin k → ℕ)
    (S : Finset (Fin k)) (hS : ∀ m, 0 < p m → m ∈ S) (eS : S ≃ Fin r) :
    completeMultipartiteGraphFin p ≃g
      completeMultipartiteGraphFin (fun a ↦ p (eS.symm a).1) where
  toFun u :=
    ⟨eS ⟨u.1, hS u.1 (Nat.zero_lt_of_lt u.2.isLt)⟩,
      Fin.cast (by simp) u.2⟩
  invFun v := ⟨(eS.symm v.1).1, v.2⟩
  left_inv u := by
    rcases u with ⟨m, b⟩
    have hm : m ∈ S := hS m (Nat.zero_lt_of_lt b.isLt)
    have hfst : (eS.symm (eS ⟨m, hm⟩)).1 = m := congrArg Subtype.val (eS.symm_apply_apply ⟨m, hm⟩)
    refine Sigma.ext hfst ?_
    exact (Fin.heq_ext_iff (congrArg p hfst)).mpr rfl
  right_inv v := by
    rcases v with ⟨a, c⟩
    have hfst : eS ⟨(eS.symm a).1, hS _ (Nat.zero_lt_of_lt c.isLt)⟩ = a := by
      simp
    refine Sigma.ext hfst ?_
    exact (Fin.heq_ext_iff (congrArg (fun x ↦ p (eS.symm x).1) hfst)).mpr rfl
  map_rel_iff' := by
    intro u v
    change eS ⟨u.1, _⟩ ≠ eS ⟨v.1, _⟩ ↔ u.1 ≠ v.1
    exact eS.injective.ne_iff.trans (not_congr Subtype.ext_iff)

private def completeMultipartitePermIso {k : ℕ} {p q : Fin k → ℕ}
    (σ : Equiv.Perm (Fin k)) (hσ : ∀ m, p (σ m) = q m) :
    completeMultipartiteGraphFin p ≃g completeMultipartiteGraphFin q where
  toFun u := ⟨σ.symm u.1, Fin.cast (by rw [← hσ, σ.apply_symm_apply]) u.2⟩
  invFun v := ⟨σ v.1, Fin.cast (hσ v.1).symm v.2⟩
  left_inv u := by
    rcases u with ⟨m, a⟩
    refine Sigma.ext (σ.apply_symm_apply m) ?_
    exact (Fin.heq_ext_iff (congrArg p (σ.apply_symm_apply m))).mpr rfl
  right_inv v := by
    rcases v with ⟨m, b⟩
    refine Sigma.ext (σ.symm_apply_apply m) ?_
    exact (Fin.heq_ext_iff (congrArg q (σ.symm_apply_apply m))).mpr rfl
  map_rel_iff' := by
    intro u v
    exact σ.symm.injective.ne_iff

/-- **Balancing strict monotonicity for complete multipartite graphs**: for `2 ≤ k` and arbitrary
part sizes `p : Fin k → ℕ` (including `p j = 0` or other empty parts), shifting one vertex from
part `i` to part `j` when `p j + 2 ≤ p i` strictly increases the adjacency spectral radius. -/
theorem adjSpectralRadius_completeMultipartiteGraphFin_lt_balance {k : ℕ} (hk : 2 ≤ k)
    (p : Fin k → ℕ) {i j : Fin k} (hij : p j + 2 ≤ p i) :
    (completeMultipartiteGraphFin p).adjSpectralRadius <
      (completeMultipartiteGraphFin fun m ↦
        if m = i then p i - 1
        else if m = j then p j + 1
        else p m).adjSpectralRadius := by
  by_cases hfull : ∀ m : Fin k, 1 ≤ p m
  · exact completeMultipartiteGraphFin_lt_balance_of_pos hk hfull hij
  by_cases hpj0 : p j = 0
  · exact completeMultipartiteGraphFin_lt_balance_of_zero p hij hpj0
  · have hpj_pos : 1 ≤ p j := Nat.pos_of_ne_zero hpj0
    let p' : Fin k → ℕ := fun m ↦ if m = i then p i - 1 else if m = j then p j + 1 else p m
    let S : Finset (Fin k) := Finset.univ.filter (fun m : Fin k ↦ 0 < p m)
    have hS : ∀ m, 0 < p m → m ∈ S := fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
    have hS' : ∀ m, 0 < p' m → m ∈ S := by
      intro m hm
      by_cases hmi : m = i
      · subst hmi; exact hS m (by omega)
      · by_cases hmj : m = j
        · subst hmj; exact hS m hpj_pos
        · simp only [p', hmi, hmj, ↓reduceIte] at hm
          exact hS m hm
    have hij_ne : i ≠ j := by rintro rfl; omega
    have hiS : i ∈ S := hS i (by omega)
    have hjS : j ∈ S := hS j hpj_pos
    have hr : 2 ≤ S.card := by
      have hsub : ({i, j} : Finset (Fin k)) ⊆ S := by
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
      calc 2 = ({i, j} : Finset (Fin k)).card := (Finset.card_pair hij_ne).symm
        _ ≤ S.card := Finset.card_le_card hsub
    let eS : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
    let q : Fin S.card → ℕ := fun a ↦ p (eS.symm a).1
    let q' : Fin S.card → ℕ := fun a ↦ p' (eS.symm a).1
    have hq_pos : ∀ a : Fin S.card, 1 ≤ q a := fun a ↦
      (Finset.mem_filter.mp (eS.symm a).2).2
    let i' : Fin S.card := eS ⟨i, hiS⟩
    let j' : Fin S.card := eS ⟨j, hjS⟩
    have hqi : q i' = p i := by simp [q, i']
    have hqj : q j' = p j := by simp [q, j']
    have hq'_eq : ∀ a, q' a = if a = i' then q i' - 1 else if a = j' then q j' + 1 else q a := by
      intro a
      have ha_i : (eS.symm a).1 = i ↔ a = i' := by
        constructor
        · intro h
          have hs : eS.symm a = ⟨i, hiS⟩ := Subtype.ext h
          exact (eS.symm_apply_eq.mp hs)
        · rintro rfl
          simp [i']
      have ha_j : (eS.symm a).1 = j ↔ a = j' := by
        constructor
        · intro h
          have hs : eS.symm a = ⟨j, hjS⟩ := Subtype.ext h
          exact (eS.symm_apply_eq.mp hs)
        · rintro rfl
          simp [j']
      simp only [q', q, p', ha_i, ha_j, hqi, hqj]
    have hlt := completeMultipartiteGraphFin_lt_balance_of_pos hr hq_pos
      (i := i') (j := j') (by omega)
    have e1 := completeMultipartiteRestrictIso p S hS eS
    have e2 := completeMultipartiteRestrictIso p' S hS' eS
    have e3 := completeMultipartitePermIso (Equiv.refl (Fin S.card)) hq'_eq
    change (completeMultipartiteGraphFin p).adjSpectralRadius <
      (completeMultipartiteGraphFin p').adjSpectralRadius
    rw [e1.adjSpectralRadius_eq, e2.adjSpectralRadius_eq, e3.adjSpectralRadius_eq]
    exact hlt

end Balancing

section ExtremalComparison

private lemma iso_extremalGraph_of_balanced {k n s : ℕ} (hk : 2 ≤ k) (hsn : s ≤ n)
    (p : Fin k → ℕ) (hn : ∑ m : Fin k, p m = n)
    (hs : ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1), p m = s)
    (hbal : ∀ i ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1),
      ∀ j ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1), p i ≤ p j + 1) :
    Nonempty (completeMultipartiteGraphFin p ≃g extremalGraph k n s) := by
  let S₀ : Finset (Fin k) := Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1)
  let last : Fin k := ⟨k - 1, by omega⟩
  have hS₀_erase : S₀ = Finset.univ.erase last := by
    ext m
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h hEq ↦ by rw [hEq] at h; exact Nat.lt_irrefl _ h,
      fun h ↦ lt_of_le_of_ne (Nat.le_pred_of_lt m.isLt) (fun hval ↦ h (Fin.ext hval))⟩
  have hS₀_card : S₀.card = k - 1 := by
    rw [hS₀_erase, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hlast_eq : p last = n - s := by
    have hsplit : p last + ∑ m ∈ Finset.univ.erase last, p m = n := by
      rw [← hn]
      exact Finset.add_sum_erase Finset.univ p (Finset.mem_univ last)
    rw [← hS₀_erase, hs] at hsplit
    omega
  have hS₀_ne : S₀.Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S₀ p hS₀_ne
  let q := p i₀
  let T : Finset (Fin k) := S₀.filter (fun m ↦ p m = q + 1)
  have hT_sub : T ⊆ S₀ := Finset.filter_subset _ _
  have hi₀_nT : i₀ ∉ T := by
    simp only [T, Finset.mem_filter, q]
    omega
  have hT_lt : T.card < k - 1 := by
    rw [← hS₀_card]
    exact Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hT_sub, fun heq ↦ hi₀_nT (heq ▸ hi₀)⟩)
  have hdiv : s = (k - 1) * q + T.card := by
    have hpart :
        ∑ m ∈ S₀, p m = ∑ m ∈ T, (q + 1) + ∑ m ∈ S₀ \ T, q := by
      rw [← Finset.sum_sdiff hT_sub, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        exact (Finset.mem_filter.mp hm).2
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        obtain ⟨hmS, hmT⟩ := Finset.mem_sdiff.mp hm
        have h1 : q ≤ p m := hmin m hmS
        have h2 : p m ≤ q + 1 := hbal m hmS i₀ hi₀
        have hne : p m ≠ q + 1 := fun heq ↦ hmT (Finset.mem_filter.mpr ⟨hmS, heq⟩)
        omega
    rw [hs, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hT_sub, hS₀_card] at hpart
    have hle : T.card ≤ k - 1 := hT_lt.le
    zify [hle] at hpart ⊢
    linarith
  have hk1 : 0 < k - 1 := by omega
  have hq_eq : q = s / (k - 1) := by
    rw [hdiv, Nat.mul_add_div hk1, Nat.div_eq_of_lt hT_lt, add_zero]
  have hT_mod : T.card = s % (k - 1) := by
    rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hT_lt]
  let U : Finset (Fin k) := Finset.univ.filter (fun m : Fin k ↦ m.val < s % (k - 1))
  have hU_sub : U ⊆ S₀ := by
    intro m hm
    have hlt := (Finset.mem_filter.mp hm).2
    have hmod : s % (k - 1) < k - 1 := Nat.mod_lt _ hk1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hlt hmod⟩
  have hU_card : U.card = s % (k - 1) := by
    have hmod : s % (k - 1) < k - 1 := Nat.mod_lt _ hk1
    rw [← Finset.card_range (s % (k - 1))]
    refine Finset.card_bij (fun (m : Fin k) _ ↦ m.val) ?_ ?_ ?_
    · intro m hm; exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
    · intro a _ b _ h; exact Fin.ext h
    · intro x hx
      have hxlt : x < s % (k - 1) := Finset.mem_range.mp hx
      exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxlt⟩, rfl⟩
  have hUT : U.card = T.card := by rw [hU_card, hT_mod]
  have hSU_ST : (S₀ \ U).card = (S₀ \ T).card := by
    rw [Finset.card_sdiff_of_subset hU_sub, Finset.card_sdiff_of_subset hT_sub, hUT]
  let e₁ : U ≃ T := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hUT)
  let e₂ : ↑(S₀ \ U) ≃ ↑(S₀ \ T) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hSU_ST)
  let σ : Equiv.Perm (Fin k) :=
    { toFun := fun m ↦
        if hU : m ∈ U then (e₁ ⟨m, hU⟩).1
        else if hS : m ∈ S₀ then (e₂ ⟨m, Finset.mem_sdiff.mpr ⟨hS, hU⟩⟩).1
        else last
      invFun := fun m ↦
        if hT : m ∈ T then (e₁.symm ⟨m, hT⟩).1
        else if hS : m ∈ S₀ then (e₂.symm ⟨m, Finset.mem_sdiff.mpr ⟨hS, hT⟩⟩).1
        else last
      left_inv := fun m ↦ by
        by_cases hU : m ∈ U
        · have hmT : (e₁ ⟨m, hU⟩).1 ∈ T := (e₁ ⟨m, hU⟩).2
          simp only [hU, hmT, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · by_cases hS : m ∈ S₀
          · have hmST := Finset.mem_sdiff.mp (e₂ ⟨m, Finset.mem_sdiff.mpr ⟨hS, hU⟩⟩).2
            simp only [hU, hS, hmST.2, hmST.1, ↓reduceDIte, Subtype.coe_eta,
              Equiv.symm_apply_apply]
          · have hlast_nS : last ∉ S₀ := by simp [S₀, last]
            have hlast_nT : last ∉ T := fun h ↦ hlast_nS (hT_sub h)
            simp only [hU, hS, hlast_nT, hlast_nS, ↓reduceDIte]
            rw [hS₀_erase] at hS
            by_contra hne
            exact hS (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩)
      right_inv := fun m ↦ by
        by_cases hT : m ∈ T
        · have hmU : (e₁.symm ⟨m, hT⟩).1 ∈ U := (e₁.symm ⟨m, hT⟩).2
          simp only [hT, hmU, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
        · by_cases hS : m ∈ S₀
          · have hmSU := Finset.mem_sdiff.mp (e₂.symm ⟨m, Finset.mem_sdiff.mpr ⟨hS, hT⟩⟩).2
            simp only [hT, hS, hmSU.2, hmSU.1, ↓reduceDIte, Subtype.coe_eta,
              Equiv.apply_symm_apply]
          · have hlast_nS : last ∉ S₀ := by simp [S₀, last]
            have hlast_nU : last ∉ U := fun h ↦ hlast_nS (hU_sub h)
            simp only [hT, hS, hlast_nU, hlast_nS, ↓reduceDIte]
            rw [hS₀_erase] at hS
            by_contra hne
            exact hS (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩) }
  have hσ : ∀ m : Fin k, p (σ m) = extremalPartSizes k n s m := by
    intro m
    rw [extremalPartSizes_apply]
    by_cases hU : m ∈ U
    · have hmS : m.val < k - 1 := (Finset.mem_filter.mp (hU_sub hU)).2
      have hmU : m.val < s % (k - 1) := (Finset.mem_filter.mp hU).2
      have hσ_mem : σ m ∈ T := by
        change (if hU' : m ∈ U then (e₁ ⟨m, hU'⟩).1 else _) ∈ T
        simp only [hU, ↓reduceDIte]
        exact (e₁ ⟨m, hU⟩).2
      rw [(Finset.mem_filter.mp hσ_mem).2, hq_eq]
      simp [hmS, hmU]
    · by_cases hS : m ∈ S₀
      · have hmS : m.val < k - 1 := (Finset.mem_filter.mp hS).2
        have hmU : ¬ m.val < s % (k - 1) :=
          fun h ↦ hU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hσ_mem : σ m ∈ S₀ \ T := by
          change (if hU' : m ∈ U then _ else if hS' : m ∈ S₀ then _ else _) ∈ S₀ \ T
          simp only [hU, hS, ↓reduceDIte]
          exact (e₂ ⟨m, Finset.mem_sdiff.mpr ⟨hS, hU⟩⟩).2
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hσ_mem
        have hlo : q ≤ p (σ m) := hmin _ h1
        have hhi : p (σ m) ≤ q + 1 := hbal _ h1 i₀ hi₀
        have hne : p (σ m) ≠ q + 1 := fun h ↦ h2 (Finset.mem_filter.mpr ⟨h1, h⟩)
        simp only [hmS, hmU, ↓reduceIte, add_zero, ← hq_eq]
        omega
      · have hmS : ¬ m.val < k - 1 := fun h ↦ hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hσ_eq : σ m = last := by
          change (if hU' : m ∈ U then _ else if hS' : m ∈ S₀ then _ else last) = last
          simp only [hU, hS, ↓reduceDIte]
        rw [hσ_eq, hlast_eq]
        simp [hmS]
  exact ⟨(completeMultipartitePermIso σ hσ).trans
    (extremalGraphIsoCompleteMultipartite hk hsn).symm⟩

private lemma adjSpectralRadius_completeMultipartiteGraphFin_le_extremalGraph_of_sum_eq
    {k n s : ℕ} (hk : 2 ≤ k) (hsn : s ≤ n) (p : Fin k → ℕ)
    (hn : ∑ m : Fin k, p m = n)
    (hs : ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1), p m = s) :
    (completeMultipartiteGraphFin p).adjSpectralRadius ≤
      (extremalGraph k n s).adjSpectralRadius := by
  let S₀ : Finset (Fin k) := Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1)
  have hmain : ∀ (M : ℕ) (p : Fin k → ℕ),
      ∑ m ∈ S₀, p m ^ 2 = M → ∑ m : Fin k, p m = n → ∑ m ∈ S₀, p m = s →
      (completeMultipartiteGraphFin p).adjSpectralRadius ≤
        (extremalGraph k n s).adjSpectralRadius := by
    intro M
    induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro q hM hqn hqs
      by_cases hbal : ∀ i ∈ S₀, ∀ j ∈ S₀, q i ≤ q j + 1
      · obtain ⟨e⟩ := iso_extremalGraph_of_balanced hk hsn q hqn hqs hbal
        exact le_of_eq e.adjSpectralRadius_eq
      · push Not at hbal
        obtain ⟨i, hiS, j, hjS, hij_lt⟩ := hbal
        have hij : q j + 2 ≤ q i := by omega
        have hij_ne : i ≠ j := by rintro rfl; omega
        let q' : Fin k → ℕ := fun m ↦ if m = i then q i - 1 else if m = j then q j + 1 else q m
        have hlt : (completeMultipartiteGraphFin q).adjSpectralRadius <
            (completeMultipartiteGraphFin q').adjSpectralRadius :=
          adjSpectralRadius_completeMultipartiteGraphFin_lt_balance hk q hij
        have hq'n : ∑ m : Fin k, q' m = n := by
          rw [← hqn, ← Finset.add_sum_erase Finset.univ q' (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)]
          have hj_er : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase i) q' hj_er,
            ← Finset.add_sum_erase (Finset.univ.erase i) q hj_er]
          have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, q' m =
              ∑ m ∈ (Finset.univ.erase i).erase j, q m := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm1 : m ≠ j := Finset.ne_of_mem_erase hm
            have hm2 : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
            simp [q', hm1, hm2]
          rw [hrest]
          simp only [q', ↓reduceIte, hij_ne.symm]
          omega
        have hq's : ∑ m ∈ S₀, q' m = s := by
          rw [← hqs, ← Finset.add_sum_erase S₀ q' hiS, ← Finset.add_sum_erase S₀ q hiS]
          have hj_er : j ∈ S₀.erase i := Finset.mem_erase.mpr ⟨hij_ne.symm, hjS⟩
          rw [← Finset.add_sum_erase (S₀.erase i) q' hj_er,
            ← Finset.add_sum_erase (S₀.erase i) q hj_er]
          have hrest : ∑ m ∈ (S₀.erase i).erase j, q' m = ∑ m ∈ (S₀.erase i).erase j, q m := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm1 : m ≠ j := Finset.ne_of_mem_erase hm
            have hm2 : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
            simp [q', hm1, hm2]
          rw [hrest]
          simp only [q', ↓reduceIte, hij_ne.symm]
          omega
        have hM_lt : ∑ m ∈ S₀, q' m ^ 2 < M := by
          rw [← hM, ← Finset.add_sum_erase S₀ (fun m ↦ q' m ^ 2) hiS,
            ← Finset.add_sum_erase S₀ (fun m ↦ q m ^ 2) hiS]
          have hj_er : j ∈ S₀.erase i := Finset.mem_erase.mpr ⟨hij_ne.symm, hjS⟩
          rw [← Finset.add_sum_erase (S₀.erase i) (fun m ↦ q' m ^ 2) hj_er,
            ← Finset.add_sum_erase (S₀.erase i) (fun m ↦ q m ^ 2) hj_er]
          have hrest : ∑ m ∈ (S₀.erase i).erase j, q' m ^ 2 =
              ∑ m ∈ (S₀.erase i).erase j, q m ^ 2 := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm1 : m ≠ j := Finset.ne_of_mem_erase hm
            have hm2 : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
            simp [q', hm1, hm2]
          rw [hrest]
          simp only [q', ↓reduceIte, hij_ne.symm]
          have hqi_pos : 1 ≤ q i := by omega
          zify [hqi_pos]
          nlinarith
        exact le_trans hlt.le (ih _ hM_lt q' rfl hq'n hq's)
  exact hmain (∑ m ∈ S₀, p m ^ 2) p rfl hn hs

/-- Strict spectral-radius extremality of `extremalGraph k n s`: any complete `k`-partite graph
on `n` vertices whose first `k - 1` parts have total size strictly less than `s` (with `2 ≤ k`
and `2 * s ≤ n`) has strictly smaller spectral radius than `extremalGraph k n s`. -/
theorem adjSpectralRadius_completeMultipartiteGraphFin_lt_extremalGraph {k n s : ℕ} (hk : 2 ≤ k)
    (p : Fin k → ℕ) (hn : ∑ m : Fin k, p m = n)
    (hs : ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1), p m < s)
    (h2s : 2 * s ≤ n) :
    (completeMultipartiteGraphFin p).adjSpectralRadius <
      (extremalGraph k n s).adjSpectralRadius := by
  let S₀ : Finset (Fin k) := Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1)
  let i : Fin k := ⟨k - 1, by omega⟩
  have hi_nS₀ : i ∉ S₀ := by simp [S₀, i]
  have hS₀_erase : S₀ = Finset.univ.erase i := by
    ext m
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h hEq ↦ by rw [hEq] at h; exact Nat.lt_irrefl _ h,
      fun h ↦ lt_of_le_of_ne (Nat.le_pred_of_lt m.isLt) (fun hval ↦ h (Fin.ext hval))⟩
  have hS₀_ne : S₀.Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩⟩
  have hmain : ∀ (d : ℕ) (q : Fin k → ℕ),
      ∑ m : Fin k, q m = n → ∑ m ∈ S₀, q m < s → s - ∑ m ∈ S₀, q m = d →
      (completeMultipartiteGraphFin q).adjSpectralRadius <
        (extremalGraph k n s).adjSpectralRadius := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro q hqn hqs hd
      set t := ∑ m ∈ S₀, q m
      obtain ⟨j, hjS, _⟩ := Finset.exists_min_image S₀ q hS₀_ne
      have hqj_le : q j ≤ t := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hjS
      have hqi_eq : q i + t = n := by
        dsimp only [t]
        rw [← hqn, hS₀_erase]
        exact Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)
      have hij : q j + 2 ≤ q i := by omega
      have hij_ne : i ≠ j := fun h ↦ hi_nS₀ (h ▸ hjS)
      let q' : Fin k → ℕ := fun m ↦ if m = i then q i - 1 else if m = j then q j + 1 else q m
      have hlt : (completeMultipartiteGraphFin q).adjSpectralRadius <
          (completeMultipartiteGraphFin q').adjSpectralRadius :=
        adjSpectralRadius_completeMultipartiteGraphFin_lt_balance hk q hij
      have hq'n : ∑ m : Fin k, q' m = n := by
        rw [← hqn, ← Finset.add_sum_erase Finset.univ q' (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)]
        have hj_er : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i) q' hj_er,
          ← Finset.add_sum_erase (Finset.univ.erase i) q hj_er]
        have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, q' m =
            ∑ m ∈ (Finset.univ.erase i).erase j, q m := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm1 : m ≠ j := Finset.ne_of_mem_erase hm
          have hm2 : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
          simp [q', hm1, hm2]
        rw [hrest]
        simp only [q', ↓reduceIte, hij_ne.symm]
        omega
      have hq's : ∑ m ∈ S₀, q' m = t + 1 := by
        rw [← Finset.add_sum_erase S₀ q' hjS]
        have hrest : ∑ m ∈ S₀.erase j, q' m = ∑ m ∈ S₀.erase j, q m := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm1 : m ≠ j := Finset.ne_of_mem_erase hm
          have hm2 : m ≠ i := fun h ↦ hi_nS₀ (h ▸ Finset.mem_of_mem_erase hm)
          simp [q', hm1, hm2]
        rw [hrest]
        have hq'j : q' j = q j + 1 := by simp [q', hij_ne.symm]
        rw [hq'j]
        have hsum_q : q j + ∑ m ∈ S₀.erase j, q m = t := by
          dsimp only [t]
          exact Finset.add_sum_erase S₀ q hjS
        omega
      rcases Nat.lt_or_eq_of_le (by omega : t + 1 ≤ s) with hlt_s | heq_s
      · have hd' : s - ∑ m ∈ S₀, q' m < d := by omega
        exact lt_trans hlt (ih _ hd' q' hq'n (by omega) rfl)
      · have hle := adjSpectralRadius_completeMultipartiteGraphFin_le_extremalGraph_of_sum_eq hk
          (by omega : s ≤ n) q' hq'n (by rw [hq's, heq_s])
        exact lt_of_lt_of_le hlt hle
  exact hmain (s - ∑ m ∈ S₀, p m) p hn hs rfl

/-- Spectral-radius extremality of `extremalGraph k n s`: any complete `k`-partite graph on `n`
vertices whose first `k - 1` parts have total size at most `s` (with `2 ≤ k` and `2 * s ≤ n`)
has spectral radius at most that of `extremalGraph k n s`. -/
theorem adjSpectralRadius_completeMultipartiteGraphFin_le_extremalGraph {k n s : ℕ} (hk : 2 ≤ k)
    (p : Fin k → ℕ) (hn : ∑ m : Fin k, p m = n)
    (hs : ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ m.val < k - 1), p m ≤ s)
    (h2s : 2 * s ≤ n) :
    (completeMultipartiteGraphFin p).adjSpectralRadius ≤
      (extremalGraph k n s).adjSpectralRadius := by
  rcases hs.eq_or_lt with h_eq | h_lt
  · exact adjSpectralRadius_completeMultipartiteGraphFin_le_extremalGraph_of_sum_eq hk
      (by omega : s ≤ n) p hn h_eq
  · exact (adjSpectralRadius_completeMultipartiteGraphFin_lt_extremalGraph hk p hn h_lt h2s).le

/-- Rayleigh lower bound for `extremalGraph k n s`: when `2 ≤ k` and `1 ≤ s ≤ n`,
`√(n - s) ≤ (extremalGraph k n s).adjSpectralRadius`. -/
theorem sqrt_sub_le_adjSpectralRadius_extremalGraph {k n s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hsn : s ≤ n) :
    Real.sqrt ((n - s : ℝ)) ≤ (extremalGraph k n s).adjSpectralRadius := by
  rw [(extremalGraphIsoCompleteMultipartite hk hsn).adjSpectralRadius_eq]
  rcases hsn.eq_or_lt with rfl | hlt
  · simp [adjSpectralRadius_nonneg]
  · let q : Fin k → ℕ := extremalPartSizes k n s
    let K := completeMultipartiteGraphFin q
    let i₀ : Fin k := ⟨0, by omega⟩
    let last : Fin k := ⟨k - 1, by omega⟩
    have hi₀_ne_last : i₀ ≠ last := by
      simp [i₀, last, Fin.ext_iff]
      omega
    have hqi₀ : 1 ≤ q i₀ := by
      have hi₀_val : i₀.val = 0 := rfl
      have hi₀_lt : i₀.val < k - 1 := by simp only [hi₀_val]; omega
      have hq_eq : q i₀ = s / (k - 1) + if 0 < s % (k - 1) then 1 else 0 := by
        dsimp only [q]
        rw [extremalPartSizes_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi₀_lt h), hi₀_val]
      rw [hq_eq]
      by_cases hm : 0 < s % (k - 1)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
        exact Nat.le_add_left 1 _
      · have hmz : s % (k - 1) = 0 := Nat.eq_zero_of_not_pos hm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), add_zero]
        have hmod := Nat.div_add_mod s (k - 1)
        rw [hmz, add_zero] at hmod
        exact Nat.pos_of_ne_zero fun hd0 ↦ by
          rw [hd0, mul_zero] at hmod
          rw [← hmod] at hs
          exact Nat.not_succ_le_zero 0 hs
    have hqlast : q last = n - s := by
      have hnot : ¬ last.val < k - 1 := by simp [last]
      simp [q, extremalPartSizes_apply, hnot]
    have hqlast_pos : 1 ≤ q last := by omega
    have hns_nn : (0 : ℝ) ≤ (n : ℝ) - (s : ℝ) := by
      have : (s : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hsn
      linarith
    have hqlast_cast : (q last : ℝ) = (n : ℝ) - (s : ℝ) := by
      rw [hqlast, Nat.cast_sub hsn]
    let v₀ : Σ m : Fin k, Fin (q m) := ⟨i₀, ⟨0, hqi₀⟩⟩
    let c : (Σ m : Fin k, Fin (q m)) → ℝ := fun u ↦
      if u = v₀ then Real.sqrt ((n : ℝ) - (s : ℝ))
      else if u.1 = last then 1 else 0
    have hc_ne : c ≠ 0 := by
      refine Function.ne_iff.mpr ⟨⟨last, ⟨0, hqlast_pos⟩⟩, ?_⟩
      have hne : (⟨last, ⟨0, hqlast_pos⟩⟩ : Σ m : Fin k, Fin (q m)) ≠ v₀ :=
        fun h ↦ hi₀_ne_last (congrArg Sigma.fst h).symm
      simp [c, hne]
    have hc_part_last : ∑ a : Fin (q last), c ⟨last, a⟩ = (n : ℝ) - (s : ℝ) := by
      have hne : ∀ a : Fin (q last), (⟨last, a⟩ : Σ m : Fin k, Fin (q m)) ≠ v₀ :=
        fun a h ↦ hi₀_ne_last (congrArg Sigma.fst h).symm
      calc ∑ a : Fin (q last), c ⟨last, a⟩ = ∑ _a : Fin (q last), (1 : ℝ) :=
            Finset.sum_congr rfl fun a _ ↦ by simp [c, hne a]
        _ = (q last : ℝ) := by simp
        _ = (n : ℝ) - (s : ℝ) := hqlast_cast
    have hc_part_i₀ : ∑ a : Fin (q i₀), c ⟨i₀, a⟩ = Real.sqrt ((n : ℝ) - (s : ℝ)) := by
      let a₀ : Fin (q i₀) := ⟨0, hqi₀⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
      have h0 : c ⟨i₀, a₀⟩ = Real.sqrt ((n : ℝ) - (s : ℝ)) := by
        have hv : (⟨i₀, a₀⟩ : Σ m : Fin k, Fin (q m)) = v₀ := rfl
        simp [c, hv]
      have hrest : ∑ a ∈ Finset.univ.erase a₀, c ⟨i₀, a⟩ = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hne_a : a ≠ a₀ := Finset.ne_of_mem_erase ha
        have hne_v : (⟨i₀, a⟩ : Σ m : Fin k, Fin (q m)) ≠ v₀ := fun h ↦
          hne_a (Fin.ext (congrArg (fun x : Σ m : Fin k, Fin (q m) ↦ x.2.val) h))
        simp [c, hne_v, hi₀_ne_last]
      rw [h0, hrest, add_zero]
    have hc_part_other :
        ∀ m : Fin k, m ≠ i₀ → m ≠ last → ∀ a : Fin (q m), c ⟨m, a⟩ = 0 := by
      intro m hmi hml a
      have hne : (⟨m, a⟩ : Σ r : Fin k, Fin (q r)) ≠ v₀ := fun h ↦ hmi (congrArg Sigma.fst h)
      simp [c, hne, hml]
    have hc_dot : c ⬝ᵥ c = 2 * ((n : ℝ) - (s : ℝ)) := by
      rw [dotProduct, Fintype.sum_sigma,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
      have hlast_sum : ∑ a : Fin (q last), c ⟨last, a⟩ * c ⟨last, a⟩ = (n : ℝ) - (s : ℝ) := by
        have hne : ∀ a : Fin (q last), (⟨last, a⟩ : Σ m : Fin k, Fin (q m)) ≠ v₀ :=
          fun a h ↦ hi₀_ne_last (congrArg Sigma.fst h).symm
        calc ∑ a : Fin (q last), c ⟨last, a⟩ * c ⟨last, a⟩ = ∑ _a : Fin (q last), (1 : ℝ) :=
              Finset.sum_congr rfl fun a _ ↦ by simp [c, hne a]
          _ = (q last : ℝ) := by simp
          _ = (n : ℝ) - (s : ℝ) := hqlast_cast
      have hi₀_mem : i₀ ∈ Finset.univ.erase last :=
        Finset.mem_erase.mpr ⟨hi₀_ne_last, Finset.mem_univ i₀⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase last) _ hi₀_mem]
      have hi₀_sum : ∑ a : Fin (q i₀), c ⟨i₀, a⟩ * c ⟨i₀, a⟩ = (n : ℝ) - (s : ℝ) := by
        let a₀ : Fin (q i₀) := ⟨0, hqi₀⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
        have h0 : c ⟨i₀, a₀⟩ * c ⟨i₀, a₀⟩ = (n : ℝ) - (s : ℝ) := by
          have hv : (⟨i₀, a₀⟩ : Σ m : Fin k, Fin (q m)) = v₀ := rfl
          simp only [c, hv, ↓reduceIte, Real.mul_self_sqrt hns_nn]
        have hrest : ∑ a ∈ Finset.univ.erase a₀, c ⟨i₀, a⟩ * c ⟨i₀, a⟩ = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hne_a : a ≠ a₀ := Finset.ne_of_mem_erase ha
          have hne_v : (⟨i₀, a⟩ : Σ m : Fin k, Fin (q m)) ≠ v₀ := fun h ↦
            hne_a (Fin.ext (congrArg (fun x : Σ m : Fin k, Fin (q m) ↦ x.2.val) h))
          simp [c, hne_v, hi₀_ne_last]
        rw [h0, hrest, add_zero]
      have hrest :
          ∑ m ∈ (Finset.univ.erase last).erase i₀,
            ∑ a : Fin (q m), c ⟨m, a⟩ * c ⟨m, a⟩ = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun a _ ↦ ?_
        have hmi : m ≠ i₀ := Finset.ne_of_mem_erase hm
        have hml : m ≠ last := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        rw [hc_part_other m hmi hml a, mul_zero]
      rw [hlast_sum, hi₀_sum, hrest, add_zero]
      ring
    have hrow0 : (K.adjMatrix ℝ *ᵥ c) v₀ = (n : ℝ) - (s : ℝ) := by
      change (K.adjMatrix ℝ *ᵥ c) ⟨i₀, ⟨0, hqi₀⟩⟩ = _
      rw [adjMatrix_mulVec_apply, neighborFinset_completeMultipartiteGraphFin, Finset.sum_sigma]
      have hlast_mem : last ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨hi₀_ne_last.symm, Finset.mem_univ last⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _ hlast_mem]
      have hrest :
          ∑ m ∈ (Finset.univ.erase i₀).erase last, ∑ a : Fin (q m), c ⟨m, a⟩ = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun a _ ↦ ?_
        have hml : m ≠ last := Finset.ne_of_mem_erase hm
        have hmi : m ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        exact hc_part_other m hmi hml a
      rw [hc_part_last, hrest, add_zero]
    have hrow_last :
        ∀ a : Fin (q last), (K.adjMatrix ℝ *ᵥ c) ⟨last, a⟩ = Real.sqrt ((n : ℝ) - (s : ℝ)) := by
      intro a
      rw [adjMatrix_mulVec_apply, neighborFinset_completeMultipartiteGraphFin, Finset.sum_sigma]
      have hi₀_mem : i₀ ∈ Finset.univ.erase last :=
        Finset.mem_erase.mpr ⟨hi₀_ne_last, Finset.mem_univ i₀⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase last) _ hi₀_mem]
      have hrest :
          ∑ m ∈ (Finset.univ.erase last).erase i₀, ∑ b : Fin (q m), c ⟨m, b⟩ = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        have hmi : m ≠ i₀ := Finset.ne_of_mem_erase hm
        have hml : m ≠ last := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        exact hc_part_other m hmi hml b
      rw [hc_part_i₀, hrest, add_zero]
    have hc_quad :
        c ⬝ᵥ (K.adjMatrix ℝ *ᵥ c) = Real.sqrt ((n : ℝ) - (s : ℝ)) * (c ⬝ᵥ c) := by
      rw [dotProduct, Fintype.sum_sigma,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
      have hlast_sum :
          ∑ a : Fin (q last), c ⟨last, a⟩ * (K.adjMatrix ℝ *ᵥ c) ⟨last, a⟩ =
            ((n : ℝ) - (s : ℝ)) * Real.sqrt ((n : ℝ) - (s : ℝ)) := by
        have hne : ∀ a : Fin (q last), (⟨last, a⟩ : Σ m : Fin k, Fin (q m)) ≠ v₀ :=
          fun a h ↦ hi₀_ne_last (congrArg Sigma.fst h).symm
        calc ∑ a : Fin (q last), c ⟨last, a⟩ * (K.adjMatrix ℝ *ᵥ c) ⟨last, a⟩
            = ∑ _a : Fin (q last), Real.sqrt ((n : ℝ) - (s : ℝ)) :=
                Finset.sum_congr rfl fun a _ ↦ by rw [hrow_last a]; simp [c, hne a]
          _ = (q last : ℝ) * Real.sqrt ((n : ℝ) - (s : ℝ)) := by simp
          _ = ((n : ℝ) - (s : ℝ)) * Real.sqrt ((n : ℝ) - (s : ℝ)) := by rw [hqlast_cast]
      have hi₀_mem : i₀ ∈ Finset.univ.erase last :=
        Finset.mem_erase.mpr ⟨hi₀_ne_last, Finset.mem_univ i₀⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase last) _ hi₀_mem]
      have hi₀_sum :
          ∑ a : Fin (q i₀), c ⟨i₀, a⟩ * (K.adjMatrix ℝ *ᵥ c) ⟨i₀, a⟩ =
            Real.sqrt ((n : ℝ) - (s : ℝ)) * ((n : ℝ) - (s : ℝ)) := by
        let a₀ : Fin (q i₀) := ⟨0, hqi₀⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
        have h0 :
            c ⟨i₀, a₀⟩ * (K.adjMatrix ℝ *ᵥ c) ⟨i₀, a₀⟩ =
              Real.sqrt ((n : ℝ) - (s : ℝ)) * ((n : ℝ) - (s : ℝ)) := by
          have hv : (⟨i₀, a₀⟩ : Σ m : Fin k, Fin (q m)) = v₀ := rfl
          rw [hv, hrow0]
          simp [c]
        have hrest :
            ∑ a ∈ Finset.univ.erase a₀, c ⟨i₀, a⟩ * (K.adjMatrix ℝ *ᵥ c) ⟨i₀, a⟩ = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hne_a : a ≠ a₀ := Finset.ne_of_mem_erase ha
          have hne_v : (⟨i₀, a⟩ : Σ m : Fin k, Fin (q m)) ≠ v₀ := fun h ↦
            hne_a (Fin.ext (congrArg (fun x : Σ m : Fin k, Fin (q m) ↦ x.2.val) h))
          simp [c, hne_v, hi₀_ne_last]
        rw [h0, hrest, add_zero]
      have hrest :
          ∑ m ∈ (Finset.univ.erase last).erase i₀,
            ∑ a : Fin (q m), c ⟨m, a⟩ * (K.adjMatrix ℝ *ᵥ c) ⟨m, a⟩ = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun a _ ↦ ?_
        have hmi : m ≠ i₀ := Finset.ne_of_mem_erase hm
        have hml : m ≠ last := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        rw [hc_part_other m hmi hml a, zero_mul]
      rw [hlast_sum, hi₀_sum, hrest, add_zero, hc_dot]
      ring
    exact K.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne hc_quad.ge

end ExtremalComparison

end Papers.arxiv_2302_04695
