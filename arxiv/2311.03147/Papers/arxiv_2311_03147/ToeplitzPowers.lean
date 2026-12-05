module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amal S. Alali, Shahbaz Ali, Muhammad Adnan,
   Delfim F. M. Torres, "On Sharp Bounds of Local Fractional Metric Dimension for Certain
   Symmetrical Algebraic Structure Graphs", arXiv:2311.03147 (v1),
   https://arxiv.org/abs/2311.03147, DOI: https://doi.org/10.3390/sym15101911. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03147.Basic

/-!
# Repaired Theorem 4: Power-of-Two Toeplitz Graphs (`arXiv:2311.03147v1`)

This module formalizes the repaired Theorem 4 of `arXiv:2311.03147v1` (`lines 1111–1324`) for the
four-block Toeplitz family `T_{4s}⟨1, s, 2s⟩` (`2 ≤ s`), and in particular
`T_{2^k}⟨1, 2^{k-2}, 2^{k-1}⟩` (`3 ≤ k`), under standard Lean axioms:

1. **Single-source distance certificate**: `dist_from_eq_of_geodesic` establishes global
   reachability from a fixed source `v₀` and exact distances `G.dist v₀ x = f x` from a
   `1`-Lipschitz, step-decreasing certificate `f : V → ℕ` vanishing uniquely at `v₀`.
2. **Exact distances from `0` and `s` and 2-element local metric generator**:
   `tPowZeroDist` and `tPowStepDist` give exact closed-form distances from vertices `0` and `s`
   in `T_{4s}⟨1, s, 2s⟩` (`2 ≤ s`), proved via `dist_from_eq_of_geodesic`. Comparing these two
   distance functions along steps `1`, `s`, and `2s` shows that `{0, s}` is a `2`-element local
   metric generator (`toeplitz_four_step_isLocalMetricGenerator`), giving `ldim_f ≤ 2`.
3. **Triangle dual lower bound and main theorems**: `three_half_le_of_triangle` proves
   `3 / 2 ≤ G.localFracMetricDim` for every finite graph with a triangle by placing dual weight
   `1 / 2` on the triangle edges. Applying this to `{0, s, 2s}` in `T_{4s}⟨1, s, 2s⟩` (`2 ≤ s`)
   yields `(4 * s) / (4 * s - 2) ≤ 4 / 3 ≤ 3 / 2 ≤ ldim_f ≤ 2` (`toeplitz_four_step_bounds`), and
   specializing `s = 2 ^ (k - 2)` yields `theorem4_toeplitz_pow2_repaired` for all `3 ≤ k`.

## Main declarations

* `Papers.arxiv_2311_03147.dist_from_eq_of_geodesic`
* `Papers.arxiv_2311_03147.tPowZeroDist`
* `Papers.arxiv_2311_03147.tPowStepDist`
* `Papers.arxiv_2311_03147.toeplitz_four_step_dist_zero`
* `Papers.arxiv_2311_03147.toeplitz_four_step_dist_step`
* `Papers.arxiv_2311_03147.toeplitz_four_step_isLocalMetricGenerator`
* `Papers.arxiv_2311_03147.three_half_le_of_triangle`
* `Papers.arxiv_2311_03147.toeplitz_four_step_bounds`
* `Papers.arxiv_2311_03147.theorem4_toeplitz_pow2_repaired`

## Source correspondence

* Section 3, Theorem 4 (`lines 1111–1324`): `toeplitz_four_step_bounds`,
  `theorem4_toeplitz_pow2_repaired`.

## Formalization notes

* Section 3, Theorem 4 (`lines 1111–1324`) prints `T_℘<1, 2, ℘-1>` inside the display
  inequalities in place of `T_{2^k}<1, 2^{k-2}, 2^{k-1}>`, and claims the upper bound
  `2^k / 8 = 2^{k-3}` via `|R{i, h}| = 8` for `i = 2^{k-3}(n/2)`. At `k = 3`,
  `2^{3-3} = 1 < 3 / 2 ≤ ldim_f(T_8⟨1, 2, 4⟩)` (in fact `ldim_f(T_8⟨1, 2, 4⟩) = 5 / 3`).
  The repaired theorem proves `2^k / (2^k - 2) ≤ ldim_f(T_{2^k}⟨1, 2^{k-2}, 2^{k-1}⟩) ≤ 2`
  for all `3 ≤ k`.
-/

@[expose] public section

namespace Papers.arxiv_2311_03147

/-! ### 1. Single-source geodesic certificate -/

section GeodesicCertificate

/-- A single-source distance certificate `f : V → ℕ` from `v₀ : V` satisfying `f v₀ = 0`,
`f x = 0 → x = v₀`, `1`-Lipschitzness across edges, and a one-step decreasing neighbor property
proves reachability from `v₀` and exact graph distances `G.dist v₀ x = f x`. -/
theorem dist_from_eq_of_geodesic {V : Type*} {G : SimpleGraph V} (v₀ : V) (f : V → ℕ)
    (h0 : f v₀ = 0)
    (h0_imp : ∀ x, f x = 0 → x = v₀)
    (hlip : ∀ u w, G.Adj u w → f u ≤ f w + 1)
    (hstep : ∀ x, 0 < f x → ∃ w, G.Adj x w ∧ f w + 1 ≤ f x) :
    ∀ x : V, G.Reachable v₀ x ∧ G.dist v₀ x = f x := by
  have hwalk_le : ∀ {x z : V} (p : G.Walk x z), z = v₀ → f x ≤ p.length := by
    intro x z p hz
    induction p with
    | nil => subst hz; simp [h0]
    | @cons a b _ hab _ ih =>
      have := hlip a b hab
      have hih := ih hz
      rw [SimpleGraph.Walk.length_cons]
      omega
  have hwalk_ex : ∀ k : ℕ, ∀ x : V, f x ≤ k → ∃ p : G.Walk x v₀, p.length ≤ k := by
    intro k
    induction k with
    | zero =>
      intro x hle
      obtain rfl : x = v₀ := h0_imp x (Nat.le_zero.mp hle)
      exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    | succ k ih =>
      intro x hle
      by_cases hzero : f x = 0
      · obtain rfl : x = v₀ := h0_imp x hzero
        exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
      · obtain ⟨w, hxw, hfw⟩ := hstep x (Nat.pos_of_ne_zero hzero)
        obtain ⟨p, hp⟩ := ih w (by omega)
        exact ⟨SimpleGraph.Walk.cons hxw p, by simp [hp]⟩
  intro x
  obtain ⟨p, hp⟩ := hwalk_ex (f x) x le_rfl
  have hreach : G.Reachable v₀ x := ⟨p.reverse⟩
  refine ⟨hreach, le_antisymm ?_ ?_⟩
  · exact (SimpleGraph.dist_le p.reverse).trans (by simpa using hp)
  · obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
    have hle := hwalk_le q.reverse rfl
    simpa [hq] using hle

end GeodesicCertificate

/-! ### 2. Exact distances from `0` and `s` in `T_{4s}⟨1, s, 2s⟩` -/

section FourStepDistances

/-- Closed-form distance from vertex `0` in `T_{4s}⟨1, s, 2s⟩` (`2 ≤ s`) for `x < 4 * s`. -/
def tPowZeroDist (s x : ℕ) : ℕ :=
  if x < s then min x (s + 1 - x)
  else if x < 2 * s then 1 + min (x - s) (2 * s - x)
  else if x < 3 * s then 1 + min (x - 2 * s) (3 * s + 1 - x)
  else 2 + min (x - 3 * s) (4 * s - x)

/-- Definitional expansion of `tPowZeroDist`. -/
theorem tPowZeroDist_def (s x : ℕ) :
    tPowZeroDist s x =
      if x < s then min x (s + 1 - x)
      else if x < 2 * s then 1 + min (x - s) (2 * s - x)
      else if x < 3 * s then 1 + min (x - 2 * s) (3 * s + 1 - x)
      else 2 + min (x - 3 * s) (4 * s - x) := rfl

/-- Closed-form distance from vertex `s` in `T_{4s}⟨1, s, 2s⟩` (`2 ≤ s`) for `x < 4 * s`. -/
def tPowStepDist (s x : ℕ) : ℕ :=
  if x < s then min (1 + x) (s - x)
  else if x < 2 * s then min (x - s) (2 * s + 1 - x)
  else if x < 3 * s then 1 + min (x - 2 * s) (3 * s - x)
  else 1 + min (x - 3 * s) (4 * s + 1 - x)

/-- Definitional expansion of `tPowStepDist`. -/
theorem tPowStepDist_def (s x : ℕ) :
    tPowStepDist s x =
      if x < s then min (1 + x) (s - x)
      else if x < 2 * s then min (x - s) (2 * s + 1 - x)
      else if x < 3 * s then 1 + min (x - 2 * s) (3 * s - x)
      else 1 + min (x - 3 * s) (4 * s + 1 - x) := rfl

private lemma toeplitz_four_step_adj_cases {s : ℕ} {u w : Fin (4 * s)}
    (hadj : (toeplitzGraph (4 * s) ({1, s, 2 * s} : Set ℕ)).Adj u w) :
    (∃ d, (d = 1 ∨ d = s ∨ d = 2 * s) ∧ u.val + d = w.val) ∨
      (∃ d, (d = 1 ∨ d = s ∨ d = 2 * s) ∧ w.val + d = u.val) := by
  obtain ⟨_, hmem⟩ := toeplitzGraph_adj.mp hadj
  have hmem' : Nat.dist u.val w.val = 1 ∨ Nat.dist u.val w.val = s ∨
      Nat.dist u.val w.val = 2 * s := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  rcases le_total u.val w.val with h | h
  · left
    refine ⟨Nat.dist u.val w.val, hmem', ?_⟩
    rw [Nat.dist_eq_sub_of_le h]
    omega
  · right
    refine ⟨Nat.dist u.val w.val, hmem', ?_⟩
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]
    omega

private lemma tPowZeroDist_step_lip {s u d : ℕ} (hs : 2 ≤ s) (hu : u + d < 4 * s)
    (hd : d = 1 ∨ d = s ∨ d = 2 * s) :
    tPowZeroDist s u ≤ tPowZeroDist s (u + d) + 1 ∧
      tPowZeroDist s (u + d) ≤ tPowZeroDist s u + 1 := by
  rcases hd with rfl | hds | hd2s
  · rcases lt_or_ge u s with hu1 | hu1
    · rcases lt_or_ge (u + 1) s with hw1 | hw1
      · simp [tPowZeroDist, hu1, hw1]; omega
      · simp [tPowZeroDist, hu1, show ¬ u + 1 < s by omega,
          show u + 1 < 2 * s by omega]; omega
    · rcases lt_or_ge u (2 * s) with hu2 | hu2
      · rcases lt_or_ge (u + 1) (2 * s) with hw2 | hw2
        · simp [tPowZeroDist, show ¬ u < s by omega, hu2,
            show ¬ u + 1 < s by omega, hw2]; omega
        · simp [tPowZeroDist, show ¬ u < s by omega, hu2,
            show ¬ u + 1 < s by omega, show ¬ u + 1 < 2 * s by omega,
            show u + 1 < 3 * s by omega]; omega
      · rcases lt_or_ge u (3 * s) with hu3 | hu3
        · rcases lt_or_ge (u + 1) (3 * s) with hw3 | hw3
          · simp [tPowZeroDist, show ¬ u < s by omega, show ¬ u < 2 * s by omega, hu3,
              show ¬ u + 1 < s by omega, show ¬ u + 1 < 2 * s by omega, hw3]; omega
          · simp [tPowZeroDist, show ¬ u < s by omega, show ¬ u < 2 * s by omega, hu3,
              show ¬ u + 1 < s by omega, show ¬ u + 1 < 2 * s by omega,
              show ¬ u + 1 < 3 * s by omega]; omega
        · simp [tPowZeroDist, show ¬ u < s by omega, show ¬ u < 2 * s by omega,
            show ¬ u < 3 * s by omega, show ¬ u + 1 < s by omega,
            show ¬ u + 1 < 2 * s by omega, show ¬ u + 1 < 3 * s by omega]; omega
  · rw [hds] at hu ⊢
    rcases lt_or_ge u s with hu1 | hu1
    · simp [tPowZeroDist, hu1, show ¬ u + s < s by omega, show u + s < 2 * s by omega]; omega
    · rcases lt_or_ge u (2 * s) with hu2 | hu2
      · simp [tPowZeroDist, show ¬ u < s by omega, hu2, show ¬ u + s < s by omega,
          show ¬ u + s < 2 * s by omega, show u + s < 3 * s by omega]; omega
      · simp [tPowZeroDist, show ¬ u < s by omega, show ¬ u < 2 * s by omega,
          show u < 3 * s by omega, show ¬ u + s < s by omega,
          show ¬ u + s < 2 * s by omega, show ¬ u + s < 3 * s by omega]; omega
  · rw [hd2s] at hu ⊢
    rcases lt_or_ge u s with hu1 | hu1
    · simp [tPowZeroDist, hu1, show ¬ u + 2 * s < s by omega,
        show ¬ u + 2 * s < 2 * s by omega, show u + 2 * s < 3 * s by omega]; omega
    · simp [tPowZeroDist, show ¬ u < s by omega, show u < 2 * s by omega,
        show ¬ u + 2 * s < s by omega, show ¬ u + 2 * s < 2 * s by omega,
        show ¬ u + 2 * s < 3 * s by omega]; omega

private lemma tPowStepDist_step_lip {s u d : ℕ} (hs : 2 ≤ s) (hu : u + d < 4 * s)
    (hd : d = 1 ∨ d = s ∨ d = 2 * s) :
    tPowStepDist s u ≤ tPowStepDist s (u + d) + 1 ∧
      tPowStepDist s (u + d) ≤ tPowStepDist s u + 1 := by
  rcases hd with rfl | hds | hd2s
  · rcases lt_or_ge u s with hu1 | hu1
    · rcases lt_or_ge (u + 1) s with hw1 | hw1
      · simp [tPowStepDist, hu1, hw1]; omega
      · simp [tPowStepDist, hu1, show ¬ u + 1 < s by omega,
          show u + 1 < 2 * s by omega]; omega
    · rcases lt_or_ge u (2 * s) with hu2 | hu2
      · rcases lt_or_ge (u + 1) (2 * s) with hw2 | hw2
        · simp [tPowStepDist, show ¬ u < s by omega, hu2,
            show ¬ u + 1 < s by omega, hw2]; omega
        · simp [tPowStepDist, show ¬ u < s by omega, hu2,
            show ¬ u + 1 < s by omega, show ¬ u + 1 < 2 * s by omega,
            show u + 1 < 3 * s by omega]; omega
      · rcases lt_or_ge u (3 * s) with hu3 | hu3
        · rcases lt_or_ge (u + 1) (3 * s) with hw3 | hw3
          · simp [tPowStepDist, show ¬ u < s by omega, show ¬ u < 2 * s by omega, hu3,
              show ¬ u + 1 < s by omega, show ¬ u + 1 < 2 * s by omega, hw3]; omega
          · simp [tPowStepDist, show ¬ u < s by omega, show ¬ u < 2 * s by omega, hu3,
              show ¬ u + 1 < s by omega, show ¬ u + 1 < 2 * s by omega,
              show ¬ u + 1 < 3 * s by omega]; omega
        · simp [tPowStepDist, show ¬ u < s by omega, show ¬ u < 2 * s by omega,
            show ¬ u < 3 * s by omega, show ¬ u + 1 < s by omega,
            show ¬ u + 1 < 2 * s by omega, show ¬ u + 1 < 3 * s by omega]; omega
  · rw [hds] at hu ⊢
    rcases lt_or_ge u s with hu1 | hu1
    · simp [tPowStepDist, hu1, show ¬ u + s < s by omega, show u + s < 2 * s by omega]; omega
    · rcases lt_or_ge u (2 * s) with hu2 | hu2
      · simp [tPowStepDist, show ¬ u < s by omega, hu2, show ¬ u + s < s by omega,
          show ¬ u + s < 2 * s by omega, show u + s < 3 * s by omega]; omega
      · simp [tPowStepDist, show ¬ u < s by omega, show ¬ u < 2 * s by omega,
          show u < 3 * s by omega, show ¬ u + s < s by omega,
          show ¬ u + s < 2 * s by omega, show ¬ u + s < 3 * s by omega]; omega
  · rw [hd2s] at hu ⊢
    rcases lt_or_ge u s with hu1 | hu1
    · simp [tPowStepDist, hu1, show ¬ u + 2 * s < s by omega,
        show ¬ u + 2 * s < 2 * s by omega, show u + 2 * s < 3 * s by omega]; omega
    · simp [tPowStepDist, show ¬ u < s by omega, show u < 2 * s by omega,
        show ¬ u + 2 * s < s by omega, show ¬ u + 2 * s < 2 * s by omega,
        show ¬ u + 2 * s < 3 * s by omega]; omega

/-- Exact reachability and distances from vertex `0` in `T_{4s}⟨1, s, 2s⟩` for `2 ≤ s`. -/
theorem toeplitz_four_step_dist_zero {s : ℕ} (hs : 2 ≤ s) (x : Fin (4 * s)) :
    (toeplitzGraph (4 * s) ({1, s, 2 * s} : Set ℕ)).Reachable ⟨0, by omega⟩ x ∧
      (toeplitzGraph (4 * s) ({1, s, 2 * s} : Set ℕ)).dist ⟨0, by omega⟩ x =
        tPowZeroDist s x.val := by
  let G := toeplitzGraph (4 * s) ({1, s, 2 * s} : Set ℕ)
  refine dist_from_eq_of_geodesic (G := G) ⟨0, by omega⟩ (fun y ↦ tPowZeroDist s y.val) ?_ ?_ ?_
    ?_ x
  · simp [tPowZeroDist, show 0 < s by omega]
  · intro ⟨y, hy⟩ h0
    ext
    dsimp only
    rcases lt_or_ge y s with hy1 | hy1
    · simp [tPowZeroDist, hy1] at h0; omega
    · rcases lt_or_ge y (2 * s) with hy2 | hy2
      · simp [tPowZeroDist, show ¬ y < s by omega, hy2] at h0
      · rcases lt_or_ge y (3 * s) with hy3 | hy3
        · simp [tPowZeroDist, show ¬ y < s by omega, show ¬ y < 2 * s by omega, hy3] at h0
        · simp [tPowZeroDist, show ¬ y < s by omega, show ¬ y < 2 * s by omega,
            show ¬ y < 3 * s by omega] at h0
  · intro u w huw
    rcases toeplitz_four_step_adj_cases huw with ⟨d, hd, hadd⟩ | ⟨d, hd, hsub⟩
    · have h := tPowZeroDist_step_lip hs (hadd ▸ w.isLt) hd
      exact hadd ▸ h.1
    · have h := tPowZeroDist_step_lip hs (hsub ▸ u.isLt) hd
      exact hsub ▸ h.2
  · intro ⟨y, hy⟩ hpos
    dsimp only at hpos ⊢
    rcases lt_or_ge y (2 * s) with hy2 | hy2
    · rcases lt_or_ge y s with hy1 | hy1
      · have hy0 : 0 < y := by
          by_contra h
          have : y = 0 := by omega
          subst this
          simp [tPowZeroDist, hy1] at hpos
        by_cases hbranch : y ≤ s + 1 - y
        · refine ⟨⟨y - 1, by omega⟩,
            toeplitzGraph_adj_of_sub (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
          simp [tPowZeroDist, hy1, show y - 1 < s by omega]; omega
        · by_cases hnext : y + 1 < s
          · refine ⟨⟨y + 1, by omega⟩,
              toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl, ?_⟩
            simp [tPowZeroDist, hy1, hnext]; omega
          · refine ⟨⟨s, by omega⟩,
              toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
            simp [tPowZeroDist, hy1, show s < 2 * s by omega]; omega
      · by_cases hys : y = s
        · subst hys
          refine ⟨⟨0, by omega⟩,
            toeplitzGraph_adj_of_sub (d := y) (by omega) (by simp) (by dsimp; omega), ?_⟩
          simp [tPowZeroDist, show 0 < y by omega, show y < 2 * y by omega]
        · by_cases hbranch : y - s ≤ 2 * s - y
          · refine ⟨⟨y - 1, by omega⟩,
              toeplitzGraph_adj_of_sub (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
            simp [tPowZeroDist, show ¬ y < s by omega, hy2, show ¬ y - 1 < s by omega,
              show y - 1 < 2 * s by omega]; omega
          · by_cases hnext : y + 1 < 2 * s
            · refine ⟨⟨y + 1, by omega⟩,
                toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl, ?_⟩
              simp [tPowZeroDist, show ¬ y < s by omega, hy2, show ¬ y + 1 < s by omega, hnext]
              omega
            · refine ⟨⟨2 * s, by omega⟩,
                toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
              simp [tPowZeroDist, show ¬ y < s by omega, hy2, show ¬ 2 * s < s by omega,
                show 2 * s < 3 * s by omega]; omega
    · refine ⟨⟨y - 2 * s, by omega⟩,
        toeplitzGraph_adj_of_sub (d := 2 * s) (by omega) (by simp) (by dsimp; omega), ?_⟩
      rcases lt_or_ge y (3 * s) with hy3 | hy3
      · simp [tPowZeroDist, show ¬ y < s by omega, show ¬ y < 2 * s by omega, hy3,
          show y - 2 * s < s by omega]; omega
      · simp [tPowZeroDist, show ¬ y < s by omega, show ¬ y < 2 * s by omega,
          show ¬ y < 3 * s by omega, show ¬ y - 2 * s < s by omega,
          show y - 2 * s < 2 * s by omega]; omega

/-- Exact reachability and distances from vertex `s` in `T_{4s}⟨1, s, 2s⟩` for `2 ≤ s`. -/
theorem toeplitz_four_step_dist_step {s : ℕ} (hs : 2 ≤ s) (x : Fin (4 * s)) :
    (toeplitzGraph (4 * s) ({1, s, 2 * s} : Set ℕ)).Reachable ⟨s, by omega⟩ x ∧
      (toeplitzGraph (4 * s) ({1, s, 2 * s} : Set ℕ)).dist ⟨s, by omega⟩ x =
        tPowStepDist s x.val := by
  let G := toeplitzGraph (4 * s) ({1, s, 2 * s} : Set ℕ)
  refine dist_from_eq_of_geodesic (G := G) ⟨s, by omega⟩ (fun y ↦ tPowStepDist s y.val) ?_ ?_ ?_
    ?_ x
  · simp [tPowStepDist, show s < 2 * s by omega]
  · intro ⟨y, hy⟩ h0
    ext
    dsimp only
    rcases lt_or_ge y s with hy1 | hy1
    · simp [tPowStepDist, hy1] at h0; omega
    · rcases lt_or_ge y (2 * s) with hy2 | hy2
      · simp [tPowStepDist, show ¬ y < s by omega, hy2] at h0; omega
      · rcases lt_or_ge y (3 * s) with hy3 | hy3
        · simp [tPowStepDist, show ¬ y < s by omega, show ¬ y < 2 * s by omega, hy3] at h0
        · simp [tPowStepDist, show ¬ y < s by omega, show ¬ y < 2 * s by omega,
            show ¬ y < 3 * s by omega] at h0
  · intro u w huw
    rcases toeplitz_four_step_adj_cases huw with ⟨d, hd, hadd⟩ | ⟨d, hd, hsub⟩
    · have h := tPowStepDist_step_lip hs (hadd ▸ w.isLt) hd
      exact hadd ▸ h.1
    · have h := tPowStepDist_step_lip hs (hsub ▸ u.isLt) hd
      exact hsub ▸ h.2
  · intro ⟨y, hy⟩ hpos
    dsimp only at hpos ⊢
    rcases lt_or_ge y (3 * s) with hy3 | hy3
    · rcases lt_or_ge y (2 * s) with hy2 | hy2
      · rcases lt_or_ge y s with hy1 | hy1
        · by_cases hbranch : 1 + y ≤ s - y
          · by_cases hy0 : y = 0
            · subst hy0
              refine ⟨⟨s, by omega⟩,
                toeplitzGraph_adj_of_add (d := s) (by omega) (by simp) (by dsimp; omega), ?_⟩
              simp [tPowStepDist, show 0 < s by omega, show s < 2 * s by omega]; omega
            · refine ⟨⟨y - 1, by omega⟩,
                toeplitzGraph_adj_of_sub (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
              simp [tPowStepDist, hy1, show y - 1 < s by omega]; omega
          · by_cases hnext : y + 1 < s
            · refine ⟨⟨y + 1, by omega⟩,
                toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl, ?_⟩
              simp [tPowStepDist, hy1, hnext]; omega
            · refine ⟨⟨s, by omega⟩,
                toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
              simp [tPowStepDist, hy1, show s < 2 * s by omega]; omega
        · have hys : s < y := by
            by_contra h
            have : y = s := by omega
            subst this
            simp [tPowStepDist, show y < 2 * y by omega] at hpos
          by_cases hbranch : y - s ≤ 2 * s + 1 - y
          · refine ⟨⟨y - 1, by omega⟩,
              toeplitzGraph_adj_of_sub (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
            simp [tPowStepDist, show ¬ y < s by omega, hy2, show ¬ y - 1 < s by omega,
              show y - 1 < 2 * s by omega]; omega
          · by_cases hnext : y + 1 < 2 * s
            · refine ⟨⟨y + 1, by omega⟩,
                toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl, ?_⟩
              simp [tPowStepDist, show ¬ y < s by omega, hy2, show ¬ y + 1 < s by omega, hnext]
              omega
            · refine ⟨⟨2 * s, by omega⟩,
                toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
              simp [tPowStepDist, show ¬ y < s by omega, hy2, show ¬ 2 * s < s by omega,
                show 2 * s < 3 * s by omega]; omega
      · by_cases hy2s : y = 2 * s
        · subst hy2s
          refine ⟨⟨s, by omega⟩,
            toeplitzGraph_adj_of_sub (d := s) (by omega) (by simp) (by dsimp; omega), ?_⟩
          simp [tPowStepDist, show s < 2 * s by omega, show ¬ 2 * s < s by omega,
            show 2 * s < 3 * s by omega]
        · by_cases hbranch : y - 2 * s ≤ 3 * s - y
          · refine ⟨⟨y - 1, by omega⟩,
              toeplitzGraph_adj_of_sub (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
            simp [tPowStepDist, show ¬ y < s by omega, show ¬ y < 2 * s by omega, hy3,
              show ¬ y - 1 < s by omega, show ¬ y - 1 < 2 * s by omega,
              show y - 1 < 3 * s by omega]; omega
          · by_cases hnext : y + 1 < 3 * s
            · refine ⟨⟨y + 1, by omega⟩,
                toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) rfl, ?_⟩
              simp [tPowStepDist, show ¬ y < s by omega, show ¬ y < 2 * s by omega, hy3,
                show ¬ y + 1 < s by omega, show ¬ y + 1 < 2 * s by omega, hnext]; omega
            · refine ⟨⟨3 * s, by omega⟩,
                toeplitzGraph_adj_of_add (d := 1) (by omega) (by simp) (by dsimp; omega), ?_⟩
              simp [tPowStepDist, show ¬ y < s by omega, show ¬ y < 2 * s by omega, hy3,
                show ¬ 3 * s < s by omega, show ¬ 3 * s < 2 * s by omega]; omega
    · refine ⟨⟨y - 2 * s, by omega⟩,
        toeplitzGraph_adj_of_sub (d := 2 * s) (by omega) (by simp) (by dsimp; omega), ?_⟩
      simp [tPowStepDist, show ¬ y < s by omega, show ¬ y < 2 * s by omega,
        show ¬ y < 3 * s by omega, show ¬ y - 2 * s < s by omega,
        show y - 2 * s < 2 * s by omega]; omega

private lemma tPowDist_pair_ne {s u d : ℕ} (hs : 2 ≤ s) (hu : u + d < 4 * s)
    (hd : d = 1 ∨ d = s ∨ d = 2 * s) :
    tPowZeroDist s u ≠ tPowZeroDist s (u + d) ∨
      tPowStepDist s u ≠ tPowStepDist s (u + d) := by
  by_contra h
  obtain ⟨hz, hst⟩ := not_or.mp h
  push Not at hz hst
  rcases hd with rfl | hds | hd2s
  · rcases lt_or_ge u s with hu1 | hu1
    · rcases lt_or_ge (u + 1) s with hw1 | hw1
      · simp [tPowZeroDist, tPowStepDist, hu1, hw1] at hz hst; omega
      · simp [tPowZeroDist, tPowStepDist, hu1, show ¬ u + 1 < s by omega,
          show u + 1 < 2 * s by omega] at hz hst; omega
    · rcases lt_or_ge u (2 * s) with hu2 | hu2
      · rcases lt_or_ge (u + 1) (2 * s) with hw2 | hw2
        · simp [tPowZeroDist, tPowStepDist, show ¬ u < s by omega, hu2,
            show ¬ u + 1 < s by omega, hw2] at hz hst; omega
        · simp [tPowZeroDist, tPowStepDist, show ¬ u < s by omega, hu2,
            show ¬ u + 1 < s by omega, show ¬ u + 1 < 2 * s by omega,
            show u + 1 < 3 * s by omega] at hz hst; omega
      · rcases lt_or_ge u (3 * s) with hu3 | hu3
        · rcases lt_or_ge (u + 1) (3 * s) with hw3 | hw3
          · simp [tPowZeroDist, tPowStepDist, show ¬ u < s by omega, show ¬ u < 2 * s by omega,
              hu3, show ¬ u + 1 < s by omega, show ¬ u + 1 < 2 * s by omega, hw3] at hz hst
            omega
          · simp [tPowZeroDist, tPowStepDist, show ¬ u < s by omega, show ¬ u < 2 * s by omega,
              hu3, show ¬ u + 1 < s by omega, show ¬ u + 1 < 2 * s by omega,
              show ¬ u + 1 < 3 * s by omega] at hz hst
            omega
        · simp [tPowZeroDist, tPowStepDist, show ¬ u < s by omega, show ¬ u < 2 * s by omega,
            show ¬ u < 3 * s by omega, show ¬ u + 1 < s by omega,
            show ¬ u + 1 < 2 * s by omega, show ¬ u + 1 < 3 * s by omega] at hz hst
          omega
  · rw [hds] at hu hz hst
    rcases lt_or_ge u s with hu1 | hu1
    · simp [tPowZeroDist, tPowStepDist, hu1, show ¬ u + s < s by omega,
        show u + s < 2 * s by omega] at hz hst; omega
    · rcases lt_or_ge u (2 * s) with hu2 | hu2
      · simp [tPowZeroDist, tPowStepDist, show ¬ u < s by omega, hu2,
          show ¬ u + s < s by omega, show ¬ u + s < 2 * s by omega,
          show u + s < 3 * s by omega] at hz hst; omega
      · simp [tPowZeroDist, tPowStepDist, show ¬ u < s by omega, show ¬ u < 2 * s by omega,
          show u < 3 * s by omega, show ¬ u + s < s by omega,
          show ¬ u + s < 2 * s by omega, show ¬ u + s < 3 * s by omega] at hz hst; omega
  · rw [hd2s] at hu hz
    rcases lt_or_ge u s with hu1 | hu1
    · simp [tPowZeroDist, hu1, show ¬ u + 2 * s < s by omega,
        show ¬ u + 2 * s < 2 * s by omega, show u + 2 * s < 3 * s by omega] at hz; omega
    · simp [tPowZeroDist, show ¬ u < s by omega, show u < 2 * s by omega,
        show ¬ u + 2 * s < s by omega, show ¬ u + 2 * s < 2 * s by omega,
        show ¬ u + 2 * s < 3 * s by omega] at hz; omega

/-- The two-element set `{0, s}` is a local metric generator of `T_{4s}⟨1, s, 2s⟩` for every
`2 ≤ s`. -/
theorem toeplitz_four_step_isLocalMetricGenerator {s : ℕ} (hs : 2 ≤ s) :
    (toeplitzGraph (4 * s) ({1, s, 2 * s} : Set ℕ)).IsLocalMetricGenerator
      ({⟨0, by omega⟩, ⟨s, by omega⟩} : Set (Fin (4 * s))) := by
  let G := toeplitzGraph (4 * s) ({1, s, 2 * s} : Set ℕ)
  have hconn : G.Connected := toeplitzGraph_connected_of_one_mem (by omega) (by simp)
  rw [hconn.isLocalMetricGenerator_iff_dist]
  intro u w huw
  have hpair : tPowZeroDist s u.val ≠ tPowZeroDist s w.val ∨
      tPowStepDist s u.val ≠ tPowStepDist s w.val := by
    rcases toeplitz_four_step_adj_cases huw with ⟨d, hd, hadd⟩ | ⟨d, hd, hsub⟩
    · have h := tPowDist_pair_ne hs (hadd ▸ w.isLt) hd
      rwa [hadd] at h
    · have h := tPowDist_pair_ne hs (hsub ▸ u.isLt) hd
      rw [hsub] at h
      exact h.imp Ne.symm Ne.symm
  rcases hpair with h0 | hs_ne
  · refine ⟨⟨0, by omega⟩, by simp, ?_⟩
    rwa [(toeplitz_four_step_dist_zero hs u).2, (toeplitz_four_step_dist_zero hs w).2]
  · refine ⟨⟨s, by omega⟩, by simp, ?_⟩
    rwa [(toeplitz_four_step_dist_step hs u).2, (toeplitz_four_step_dist_step hs w).2]

end FourStepDistances

/-! ### 3. Triangle dual lower bound and Theorem 4 (repaired) -/

section TheoremFour

/-- Any finite graph containing a triangle `{a, b, c}` has local fractional metric dimension at
least `3 / 2`, proved via the dual edge packing placing weight `1 / 2` on the three triangle
edges. -/
theorem three_half_le_of_triangle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    (3 : ℝ) / 2 ≤ G.localFracMetricDim := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite _
  let e1 : G.edgeSet := ⟨s(a, b), hab⟩
  let e2 : G.edgeSet := ⟨s(b, c), hbc⟩
  let e3 : G.edgeSet := ⟨s(a, c), hac⟩
  let T : Finset G.edgeSet := {e1, e2, e3}
  let y : G.edgeSet → ℝ := fun e ↦ if e ∈ T then (1 : ℝ) / 2 else 0
  have h_edist_le : ∀ v x z : V, G.Adj x z → G.edist v x ≤ G.edist v z + 1 := by
    intro v x z hxz
    simpa [SimpleGraph.edist_eq_one_iff_adj.mpr hxz.symm] using
      SimpleGraph.edist_triangle (G := G) (u := v) (v := z) (w := x)
  have h_tri_edist : ∀ v : V,
      G.edist v a = G.edist v b ∨ G.edist v b = G.edist v c ∨ G.edist v a = G.edist v c := by
    intro v
    have h1 := h_edist_le v a b hab
    have h2 := h_edist_le v b a hab.symm
    have h3 := h_edist_le v b c hbc
    have h4 := h_edist_le v c b hbc.symm
    have h5 := h_edist_le v a c hac
    have h6 := h_edist_le v c a hac.symm
    rcases eq_or_ne (G.edist v a) ⊤ with ha | ha
    · rw [ha] at h1
      have hb : G.edist v b = ⊤ := by
        by_contra hb
        lift G.edist v b to ℕ using hb with db
        simp at h1
      exact Or.inl (ha.trans hb.symm)
    · lift G.edist v a to ℕ using ha with da
      have hb_ne : G.edist v b ≠ ⊤ := by
        intro hb
        rw [hb] at h2
        simp at h2
      have hc_ne : G.edist v c ≠ ⊤ := by
        intro hc
        rw [hc] at h6
        simp at h6
      lift G.edist v b to ℕ using hb_ne with db
      lift G.edist v c to ℕ using hc_ne with dc
      norm_cast at h1 h2 h3 h4 h5 h6
      rcases (by omega : da = db ∨ db = dc ∨ da = dc) with h | h | h
      · exact Or.inl (congrArg Nat.cast h)
      · exact Or.inr (Or.inl (congrArg Nat.cast h))
      · exact Or.inr (Or.inr (congrArg Nat.cast h))
  have hy : G.IsLocalResolvingDual y := by
    refine ⟨fun _ ↦ by dsimp [y]; split_ifs <;> norm_num, fun v ↦ ?_⟩
    let S := (G.resolvingEdgeFinset v).filter (· ∈ T)
    have hsum : ∑ e ∈ G.resolvingEdgeFinset v, y e = (S.card : ℝ) * ((1 : ℝ) / 2) := by
      dsimp [y, S]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : S ⊆ T := fun _ he ↦ (Finset.mem_filter.mp he).2
    have hlt : S.card < T.card := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ?_)
      rcases h_tri_edist v with h | h | h
      · refine ⟨e1, by simp [T], fun he1 ↦ ?_⟩
        have hm := (Finset.mem_filter.mp he1).1
        simp only [SimpleGraph.mem_resolvingEdgeFinset_iff, e1,
          SimpleGraph.edgeLocalResolvingNeighborhood_mk,
          SimpleGraph.mem_localResolvingNeighborhood_iff] at hm
        exact hm h
      · refine ⟨e2, by simp [T], fun he2 ↦ ?_⟩
        have hm := (Finset.mem_filter.mp he2).1
        simp only [SimpleGraph.mem_resolvingEdgeFinset_iff, e2,
          SimpleGraph.edgeLocalResolvingNeighborhood_mk,
          SimpleGraph.mem_localResolvingNeighborhood_iff] at hm
        exact hm h
      · refine ⟨e3, by simp [T], fun he3 ↦ ?_⟩
        have hm := (Finset.mem_filter.mp he3).1
        simp only [SimpleGraph.mem_resolvingEdgeFinset_iff, e3,
          SimpleGraph.edgeLocalResolvingNeighborhood_mk,
          SimpleGraph.mem_localResolvingNeighborhood_iff] at hm
        exact hm h
    have hTcard : T.card ≤ 3 := by
      dsimp [T]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have hScard : (S.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : S.card ≤ 2)
    rw [hsum]
    linarith
  have he12 : e1 ≠ e2 := by
    intro h
    have hs := congrArg Subtype.val h
    simp only [e1, e2, Sym2.eq_iff] at hs
    rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab.ne h1
    · exact hac.ne h1
  have he13 : e1 ≠ e3 := by
    intro h
    have hs := congrArg Subtype.val h
    simp only [e1, e3, Sym2.eq_iff] at hs
    rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hbc.ne h2
    · exact hab.ne h2.symm
  have he23 : e2 ≠ e3 := by
    intro h
    have hs := congrArg Subtype.val h
    simp only [e2, e3, Sym2.eq_iff] at hs
    rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab.ne h1.symm
    · exact hbc.ne h1
  have hT3 : T.card = 3 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem, Finset.card_pair he23]
    simp [he12, he13]
  have hTsum : ∑ e ∈ T, y e = (3 : ℝ) / 2 := by
    have hconst : ∀ e ∈ T, y e = (1 : ℝ) / 2 := fun _ he ↦
      ite_eq_left_iff.mpr fun h ↦ absurd he h
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hT3]
    norm_num
  have htot : (3 : ℝ) / 2 ≤ ∑ e : G.edgeSet, y e := by
    calc (3 : ℝ) / 2 = ∑ e ∈ T, y e := hTsum.symm
      _ ≤ ∑ e : G.edgeSet, y e :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by dsimp [y]; split_ifs <;> norm_num
  exact htot.trans (G.le_localFracMetricDim_of_isLocalResolvingDual hy)

/-- General four-step Toeplitz graph bounds: for every `2 ≤ s`,
`4 * s / (4 * s - 2) ≤ ldim_f(T_{4s}⟨1, s, 2s⟩) ≤ 2`. -/
theorem toeplitz_four_step_bounds {s : ℕ} (hs : 2 ≤ s) :
    (4 * s : ℝ) / ((4 * s - 2 : ℕ) : ℝ) ≤
      (toeplitzGraph (4 * s) ({1, s, 2 * s} : Set ℕ)).localFracMetricDim ∧
    (toeplitzGraph (4 * s) ({1, s, 2 * s} : Set ℕ)).localFracMetricDim ≤ 2 := by
  let G := toeplitzGraph (4 * s) ({1, s, 2 * s} : Set ℕ)
  have hub : G.localFracMetricDim ≤ 2 :=
    localFracMetricDim_le_two_of_pair_generator (toeplitz_four_step_isLocalMetricGenerator hs)
  have h0s : G.Adj ⟨0, by omega⟩ ⟨s, by omega⟩ :=
    toeplitzGraph_adj_of_add (d := s) (by omega) (by simp) (by dsimp; omega)
  have hs2s : G.Adj ⟨s, by omega⟩ ⟨2 * s, by omega⟩ :=
    toeplitzGraph_adj_of_add (d := s) (by omega) (by simp) (by dsimp; omega)
  have h02s : G.Adj ⟨0, by omega⟩ ⟨2 * s, by omega⟩ :=
    toeplitzGraph_adj_of_add (d := 2 * s) (by omega) (by simp) (by dsimp; omega)
  have h32 : (3 : ℝ) / 2 ≤ G.localFracMetricDim := three_half_le_of_triangle h0s hs2s h02s
  have hden_pos : (0 : ℝ) < ((4 * s - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * s - 2)
  have hdiv_le : (4 * s : ℝ) / ((4 * s - 2 : ℕ) : ℝ) ≤ (3 : ℝ) / 2 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hden_eq : ((4 * s - 2 : ℕ) : ℝ) = 4 * (s : ℝ) - 2 := by
      have hge : 2 ≤ 4 * s := by omega
      rw [Nat.cast_sub hge]
      push_cast
      rfl
    have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    rw [hden_eq]
    linarith
  exact ⟨hdiv_le.trans h32, hub⟩

private lemma toeplitzGraph_localFracMetricDim_congr {n m : ℕ} (hnm : n = m) {S₁ S₂ : Set ℕ}
    (hS : S₁ = S₂) :
    (toeplitzGraph n S₁).localFracMetricDim = (toeplitzGraph m S₂).localFracMetricDim := by
  subst hnm
  subst hS
  rfl

/-- **Theorem 4 (repaired)** (`arXiv:2311.03147v1`): for every `3 ≤ k`, the power-of-two Toeplitz
graph `T_{2^k}⟨1, 2^{k-2}, 2^{k-1}⟩` satisfies
`2^k / (2^k - 2) ≤ ldim_f(T_{2^k}⟨1, 2^{k-2}, 2^{k-1}⟩) ≤ 2`. -/
theorem theorem4_toeplitz_pow2_repaired {k : ℕ} (hk : 3 ≤ k) :
    ((2 ^ k : ℕ) : ℝ) / ((2 ^ k - 2 : ℕ) : ℝ) ≤
      (toeplitzGraph (2 ^ k) ({1, 2 ^ (k - 2), 2 ^ (k - 1)} : Set ℕ)).localFracMetricDim ∧
    (toeplitzGraph (2 ^ k) ({1, 2 ^ (k - 2), 2 ^ (k - 1)} : Set ℕ)).localFracMetricDim ≤ 2 := by
  let s := 2 ^ (k - 2)
  have hs : 2 ≤ s := by
    change 2 ^ 1 ≤ 2 ^ (k - 2)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h4s : 4 * s = 2 ^ k := by
    change 2 ^ 2 * 2 ^ (k - 2) = 2 ^ k
    rw [← pow_add, show 2 + (k - 2) = k by omega]
  have h2s : 2 * s = 2 ^ (k - 1) := by
    change 2 ^ 1 * 2 ^ (k - 2) = 2 ^ (k - 1)
    rw [← pow_add, show 1 + (k - 2) = k - 1 by omega]
  have hS : ({1, s, 2 * s} : Set ℕ) = {1, 2 ^ (k - 2), 2 ^ (k - 1)} := by
    rw [h2s]
  have hcongr := toeplitzGraph_localFracMetricDim_congr h4s hS
  have hbounds := toeplitz_four_step_bounds hs
  have hnum : (4 * s : ℝ) = ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h4s
  have hden : ((4 * s - 2 : ℕ) : ℝ) = ((2 ^ k - 2 : ℕ) : ℝ) := by rw [h4s]
  rw [hcongr, hnum, hden] at hbounds
  exact hbounds

end TheoremFour

end Papers.arxiv_2311_03147
