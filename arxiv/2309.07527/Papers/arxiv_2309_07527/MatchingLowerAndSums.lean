module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, Ben Lund, Oliver
   Roche-Newton, "Large Convex sets in Difference sets", arXiv:2309.07527,
   https://arxiv.org/abs/2309.07527. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07527.Basic

/-!
# Lower Bound for Convex Difference Matchings and Optimal Sum Matchings

This module proves the square-root lower bound for the maximum cardinality of a pair matching `M`
on an additively convex finite set `A ⊆ ℝ` whose restricted difference set `matchingDiff M` is
additively convex (with explicit threshold `28 ≤ #A`, via the triangular-index construction in
linearly ordered additive abelian groups), and proves the optimal `⌊n / 2⌋` matching construction
for restricted sumsets `matchingSum M`.

## Main declarations

* `Papers.arxiv_2309_07527.IsAddConvex.exists_posPairMatching_addConvex_of_triangular`
* `Papers.arxiv_2309_07527.exists_posPairMatching_addConvex_of_ge_28`
* `Papers.arxiv_2309_07527.exists_pairMatching_addConvex_sqrt`
* `Papers.arxiv_2309_07527.sqrt_le_maxPosMatchingConvexCard_of_ge_28`
* `Papers.arxiv_2309_07527.sqrt_le_maxMatchingConvexCard_of_ge_28`
* `Papers.arxiv_2309_07527.IsAddConvex.exists_pairMatching_addConvex_sum`
* `Papers.arxiv_2309_07527.exists_pairMatching_addConvex_sum`

## Source correspondence

Corresponds to the matching lower bound Theorem 1.2 (Sections 1 and 3) and the
restricted-sumset matching construction Theorem 4.1 (Section 4) of
K. Bhowmick, B. Lund, and O. Roche-Newton, *Large convex sets in difference sets*,
`arXiv:2309.07527`:

* Theorem 1.2: `Papers.arxiv_2309_07527.IsAddConvex.exists_posPairMatching_addConvex_of_triangular`,
  `Papers.arxiv_2309_07527.exists_posPairMatching_addConvex_of_ge_28`,
  `Papers.arxiv_2309_07527.exists_pairMatching_addConvex_sqrt`,
  `Papers.arxiv_2309_07527.sqrt_le_maxPosMatchingConvexCard_of_ge_28`,
  `Papers.arxiv_2309_07527.sqrt_le_maxMatchingConvexCard_of_ge_28`
* Theorem 4.1: `Papers.arxiv_2309_07527.IsAddConvex.exists_pairMatching_addConvex_sum`,
  `Papers.arxiv_2309_07527.exists_pairMatching_addConvex_sum`
-/

@[expose] public section

namespace Papers.arxiv_2309_07527

open Finset

/-! ### Private Helpers -/

private lemma tri_succ (m : ℕ) :
    (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
  rw [show (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) by ring,
    Nat.add_mul_div_left _ _ (by omega)]

private lemma tri_strictMono : StrictMono (fun m : ℕ ↦ m * (m + 1) / 2) :=
  strictMono_nat_of_lt_succ fun m ↦ by rw [tri_succ]; omega

private lemma orderEmb_sub_eq_sum_gaps {α : Type*} [AddCommGroup α] [LinearOrder α]
    (A : Finset α) (u m : ℕ) (hum : u + m < #A) :
    A.orderEmbOfFin rfl ⟨u + m, hum⟩ - A.orderEmbOfFin rfl ⟨u, by omega⟩ =
      ∑ r : Fin m,
        (A.orderEmbOfFin rfl ⟨u + r.1 + 1, by omega⟩ -
          A.orderEmbOfFin rfl ⟨u + r.1, by omega⟩) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih (by omega)]
    have hlast : (⟨u + (m + 1), hum⟩ : Fin #A) = ⟨u + m + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hlast]
    abel

private lemma gap_lt_of_lt {α : Type*} [AddCommGroup α] [LinearOrder α]
    {A : Finset α} (hA : A.IsAddConvex) {u v : ℕ} (hu : u + 1 < #A) (hv : v + 1 < #A)
    (huv : u < v) :
    A.orderEmbOfFin rfl ⟨u + 1, hu⟩ - A.orderEmbOfFin rfl ⟨u, by omega⟩ <
      A.orderEmbOfFin rfl ⟨v + 1, hv⟩ - A.orderEmbOfFin rfl ⟨v, by omega⟩ :=
  hA.gap_lt_gap (i := ⟨u, by omega⟩) (j := ⟨v, by omega⟩) hu hv (Fin.mk_lt_mk.mpr huv)

private lemma gap_le_of_le {α : Type*} [AddCommGroup α] [LinearOrder α]
    {A : Finset α} (hA : A.IsAddConvex) {u v : ℕ} (hu : u + 1 < #A) (hv : v + 1 < #A)
    (huv : u ≤ v) :
    A.orderEmbOfFin rfl ⟨u + 1, hu⟩ - A.orderEmbOfFin rfl ⟨u, by omega⟩ ≤
      A.orderEmbOfFin rfl ⟨v + 1, hv⟩ - A.orderEmbOfFin rfl ⟨v, by omega⟩ :=
  hA.gap_le_gap (i := ⟨u, by omega⟩) (j := ⟨v, by omega⟩) hu hv (Fin.mk_le_mk.mpr huv)

private lemma ceil_sqrt_triangular_le {n : ℕ} (hn : 28 ≤ n) :
    let k := Nat.ceil (Real.sqrt (n : ℝ))
    Real.sqrt (n : ℝ) ≤ (k : ℝ) ∧ k + 1 + k * (k + 1) / 2 ≤ n := by
  intro k
  have hle : Real.sqrt (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  refine ⟨hle, ?_⟩
  have hsq_le : n ≤ k ^ 2 := by
    have hreal : (n : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h := mul_self_le_mul_self (Real.sqrt_nonneg (n : ℝ)) hle
      rwa [Real.mul_self_sqrt (Nat.cast_nonneg n), ← sq] at h
    exact_mod_cast hreal
  have hk6 : 6 ≤ k := by
    by_contra hlt
    have : k ≤ 5 := by omega
    nlinarith
  rcases eq_or_lt_of_le hk6 with hk6eq | hk7
  · rw [← hk6eq]; omega
  · have hlt_real : ((k - 1 : ℕ) : ℝ) < Real.sqrt (n : ℝ) :=
      Nat.lt_ceil.mp (by omega : k - 1 < k)
    have hlt_sq : (k - 1) ^ 2 < n := by
      have hreal : (((k - 1 : ℕ) : ℝ)) ^ 2 < (n : ℝ) := by
        have h := mul_self_lt_mul_self (Nat.cast_nonneg (k - 1)) hlt_real
        rwa [Real.mul_self_sqrt (Nat.cast_nonneg n), ← sq] at h
      exact_mod_cast hreal
    have hdiv : 2 * (k * (k + 1) / 2) ≤ k * (k + 1) := Nat.mul_div_le _ 2
    let m := k - 1
    have hkm : k = m + 1 := by omega
    have hm6 : 6 ≤ m := by omega
    have hmsq : m ^ 2 < n := hlt_sq
    have hpoly : 2 * (k + 1) + k * (k + 1) ≤ 2 * (m ^ 2 + 1) := by nlinarith
    omega

/-! ### Square-Root Lower Bound for Convex Difference Matchings -/

section DifferenceMatching

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] [DecidableEq α]

/-- Given an additively convex finite set `A` in a linearly ordered additive abelian group and
`k : ℕ` satisfying `k + 1 + k * (k + 1) / 2 ≤ #A`, the triangular-index construction produces a
positive pair matching `M` on `A` of cardinality `k` whose restricted difference set
`matchingDiff M` has cardinality `k` and is additively convex. -/
theorem IsAddConvex.exists_posPairMatching_addConvex_of_triangular
    {A : Finset α} {k : ℕ} (hA : A.IsAddConvex) (hk : k + 1 + k * (k + 1) / 2 ≤ #A) :
    ∃ M : Finset (α × α), IsPosPairMatching A M ∧ #M = k ∧
      #(matchingDiff M) = k ∧ (matchingDiff M).IsAddConvex := by
  let a := A.orderEmbOfFin rfl
  let low : ℕ → ℕ := fun i ↦ k - 1 - i
  let high : ℕ → ℕ := fun i ↦ k + (i + 1) * (i + 2) / 2
  have hlow_lt : ∀ i : ℕ, i < k → low i < k := fun i hi ↦ by dsimp only [low]; omega
  have hhigh_gt : ∀ i : ℕ, k < high i := fun i ↦ by
    dsimp only [high]; rw [tri_succ]; omega
  have hhigh_lt : ∀ i : ℕ, i < k → high i < #A := fun i hi ↦ by
    dsimp only [high]
    have hle : (i + 1) * (i + 2) / 2 ≤ k * (k + 1) / 2 := tri_strictMono.monotone (by omega)
    omega
  have hlow_lt_high : ∀ i : ℕ, i < k → ∀ j : ℕ, low i < high j :=
    fun i hi j ↦ (hlow_lt i hi).trans (hhigh_gt j)
  have hhigh_strict : StrictMono high := fun i j hij ↦ by
    dsimp only [high]; exact Nat.add_lt_add_left (tri_strictMono (by omega)) k
  have hhigh_step : ∀ j : ℕ, high (j + 1) = high j + (j + 2) := fun j ↦ by
    dsimp only [high]
    have htri := tri_succ (j + 1)
    rw [show j + 1 + 1 = j + 2 by omega, show j + 1 + 2 = j + 3 by omega] at htri ⊢
    omega
  have hhigh_bound : ∀ j : ℕ, j + 1 < k → high j + (j + 2) < #A := fun j hj ↦ by
    rw [← hhigh_step j]; exact hhigh_lt (j + 1) hj
  let lowFin : Fin k → Fin #A := fun i ↦ ⟨low i.1, (hlow_lt i.1 i.2).trans (by omega)⟩
  let highFin : Fin k → Fin #A := fun i ↦ ⟨high i.1, hhigh_lt i.1 i.2⟩
  let pair : Fin k → α × α := fun i ↦ (a (highFin i), a (lowFin i))
  let M : Finset (α × α) := Finset.univ.image pair
  let e : Fin k → α := fun i ↦ a (highFin i) - a (lowFin i)
  have hpair_inj : Function.Injective pair := fun i j hij ↦ by
    have hval : low i.1 = low j.1 :=
      congrArg (fun x : Fin #A ↦ x.1) (a.injective (congrArg Prod.snd hij))
    exact Fin.ext (by dsimp only [low] at hval; omega)
  have hMcard : #M = k := by rw [card_image_of_injective _ hpair_inj, card_fin]
  have hMpos_lt : ∀ p ∈ M, p.2 < p.1 := by
    intro p hp
    rcases mem_image.mp hp with ⟨i, _, rfl⟩
    exact a.strictMono (Fin.mk_lt_mk.mpr (hlow_lt_high i.1 i.2 i.1))
  have hMpos : IsPosPairMatching A M := by
    rw [isPosPairMatching_iff, isPairMatching_iff]
    refine ⟨⟨?_, fun p hp ↦ (hMpos_lt p hp).ne', ?_⟩, hMpos_lt⟩
    · intro p hp
      rcases mem_image.mp hp with ⟨i, _, rfl⟩
      exact mem_product.mpr ⟨orderEmbOfFin_mem A rfl _, orderEmbOfFin_mem A rfl _⟩
    · intro p hp q hq hpq
      rcases mem_image.mp hp with ⟨i, _, rfl⟩
      rcases mem_image.mp hq with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h ↦ hpq (congrArg pair h)
      refine ⟨fun h ↦ hij (Fin.ext (hhigh_strict.injective
          (congrArg (fun x : Fin #A ↦ x.1) (a.injective h)))),
        (a.strictMono (Fin.mk_lt_mk.mpr (hlow_lt_high j.1 j.2 i.1))).ne',
        (a.strictMono (Fin.mk_lt_mk.mpr (hlow_lt_high i.1 i.2 j.1))).ne,
        fun h ↦ hij (Fin.ext (by
          have hval : low i.1 = low j.1 := congrArg (fun x : Fin #A ↦ x.1) (a.injective h)
          dsimp only [low] at hval; omega))⟩
  have he_mono : StrictMono e := fun i j hij ↦
    sub_lt_sub (a.strictMono (Fin.mk_lt_mk.mpr (hhigh_strict hij)))
      (a.strictMono (Fin.mk_lt_mk.mpr (by dsimp only [lowFin, low]; omega)))
  have hdiff : matchingDiff M = Finset.univ.image e := by
    ext x
    simp only [mem_matchingDiff_iff, mem_image, mem_univ, true_and, M, pair, e]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨_, ⟨i, rfl⟩, hx⟩⟩
  have hdiff_card : #(matchingDiff M) = k := by
    rw [hdiff, card_image_of_injective _ he_mono.injective, card_fin]
  have hstep : ∀ (j : ℕ) (hj : j + 1 < k),
      e ⟨j + 1, hj⟩ - e ⟨j, by omega⟩ =
        (a ⟨low (j + 1) + 1, by have := hlow_lt (j + 1) hj; omega⟩ -
          a ⟨low (j + 1), by have := hlow_lt (j + 1) hj; omega⟩) +
        ∑ r : Fin (j + 2),
          (a ⟨high j + r.1 + 1, by have := hhigh_bound j hj; omega⟩ -
            a ⟨high j + r.1, by have := hhigh_bound j hj; omega⟩) := by
    intro j hj
    have hlow_eq : lowFin ⟨j, by omega⟩ =
        ⟨low (j + 1) + 1, by have := hlow_lt (j + 1) hj; omega⟩ :=
      Fin.ext (by dsimp only [lowFin, low]; omega)
    have hhigh_eq : highFin ⟨j + 1, hj⟩ =
        ⟨high j + (j + 2), hhigh_bound j hj⟩ :=
      Fin.ext (hhigh_step j)
    have halg : e ⟨j + 1, hj⟩ - e ⟨j, by omega⟩ =
        (a (lowFin ⟨j, by omega⟩) - a (lowFin ⟨j + 1, hj⟩)) +
          (a (highFin ⟨j + 1, hj⟩) - a (highFin ⟨j, by omega⟩)) := by
      dsimp only [e]; abel
    rw [halg, hlow_eq, hhigh_eq, orderEmb_sub_eq_sum_gaps A (high j) (j + 2)]
  refine ⟨M, hMpos, hMcard, hdiff_card, ?_⟩
  rw [hdiff, isAddConvex_image_univ_iff he_mono]
  intro i hi
  have hl1 : low (i + 1) < k := hlow_lt (i + 1) (by omega)
  have hl2 : low (i + 2) < k := hlow_lt (i + 2) hi
  have hb1 : high i + (i + 2) < #A := hhigh_bound i (by omega)
  have hb2 : high (i + 1) + (i + 3) < #A := hhigh_bound (i + 1) hi
  rw [hstep i (by omega), hstep (i + 1) hi]
  have hpos : 0 <
      a ⟨low (i + 2) + 1, by omega⟩ - a ⟨low (i + 2), by omega⟩ :=
    sub_pos.mpr (a.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
  have hlast :
      a ⟨low (i + 1) + 1, by omega⟩ - a ⟨low (i + 1), by omega⟩ <
        a ⟨high (i + 1) + (i + 2) + 1, by omega⟩ - a ⟨high (i + 1) + (i + 2), by omega⟩ :=
    gap_lt_of_lt hA (by omega) (by omega) (by
      have := hlow_lt_high (i + 1) (by omega) (i + 1); omega)
  have hsum :
      ∑ r : Fin (i + 2),
          (a ⟨high i + r.1 + 1, by omega⟩ - a ⟨high i + r.1, by omega⟩) ≤
      ∑ r : Fin (i + 2),
          (a ⟨high (i + 1) + r.1 + 1, by omega⟩ - a ⟨high (i + 1) + r.1, by omega⟩) :=
    Finset.sum_le_sum fun r _ ↦
      gap_le_of_le hA (by omega) (by omega) (by have := hhigh_step i; omega)
  have hsplit :
      ∑ r : Fin (i + 3),
          (a ⟨high (i + 1) + r.1 + 1, by omega⟩ - a ⟨high (i + 1) + r.1, by omega⟩) =
        (∑ r : Fin (i + 2),
          (a ⟨high (i + 1) + r.1 + 1, by omega⟩ - a ⟨high (i + 1) + r.1, by omega⟩)) +
        (a ⟨high (i + 1) + (i + 2) + 1, by omega⟩ - a ⟨high (i + 1) + (i + 2), by omega⟩) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
  rw [hsplit]
  calc
    (a ⟨low (i + 1) + 1, by omega⟩ - a ⟨low (i + 1), by omega⟩) +
        ∑ r : Fin (i + 2), (a ⟨high i + r.1 + 1, by omega⟩ - a ⟨high i + r.1, by omega⟩)
      < (a ⟨high (i + 1) + (i + 2) + 1, by omega⟩ - a ⟨high (i + 1) + (i + 2), by omega⟩) +
        ∑ r : Fin (i + 2),
          (a ⟨high (i + 1) + r.1 + 1, by omega⟩ - a ⟨high (i + 1) + r.1, by omega⟩) :=
      add_lt_add_of_lt_of_le hlast hsum
    _ < (a ⟨low (i + 2) + 1, by omega⟩ - a ⟨low (i + 2), by omega⟩) +
        ((a ⟨high (i + 1) + (i + 2) + 1, by omega⟩ - a ⟨high (i + 1) + (i + 2), by omega⟩) +
          ∑ r : Fin (i + 2),
            (a ⟨high (i + 1) + r.1 + 1, by omega⟩ - a ⟨high (i + 1) + r.1, by omega⟩)) :=
      lt_add_of_pos_left _ hpos
    _ = (a ⟨low (i + 2) + 1, by omega⟩ - a ⟨low (i + 2), by omega⟩) +
        ((∑ r : Fin (i + 2),
            (a ⟨high (i + 1) + r.1 + 1, by omega⟩ - a ⟨high (i + 1) + r.1, by omega⟩)) +
          (a ⟨high (i + 1) + (i + 2) + 1, by omega⟩ - a ⟨high (i + 1) + (i + 2), by omega⟩)) := by
      abel

end DifferenceMatching

/-- For every additively convex finite set `A ⊆ ℝ` of cardinality `n ≥ 28`, there exists a
positive pair matching `M` on `A` such that `√n ≤ #M`, `#(matchingDiff M) = #M`, and
`matchingDiff M` is additively convex. -/
theorem exists_posPairMatching_addConvex_of_ge_28 {n : ℕ} {A : Finset ℝ}
    (hn : 28 ≤ n) (hA : A.IsAddConvex) (hAcard : #A = n) :
    ∃ M : Finset (ℝ × ℝ), IsPosPairMatching A M ∧ Real.sqrt (n : ℝ) ≤ (#M : ℝ) ∧
      #(matchingDiff M) = #M ∧ (matchingDiff M).IsAddConvex := by
  subst hAcard
  obtain ⟨hsqrt, htri⟩ := ceil_sqrt_triangular_le hn
  obtain ⟨M, hMpos, hMcard, hdiff_card, hdiff_conv⟩ :=
    IsAddConvex.exists_posPairMatching_addConvex_of_triangular hA htri
  exact ⟨M, hMpos, hMcard.symm ▸ hsqrt, hdiff_card.trans hMcard.symm, hdiff_conv⟩

/-- For all sufficiently large `n` and every additively convex finite set `A ⊆ ℝ` of
cardinality `n`, there exists a pair matching `M` on `A` with `√n ≤ #M` whose restricted
difference set `matchingDiff M` is additively convex. -/
theorem exists_pairMatching_addConvex_sqrt :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ A : Finset ℝ, A.IsAddConvex → #A = n →
      ∃ M : Finset (ℝ × ℝ), IsPairMatching A M ∧ Real.sqrt (n : ℝ) ≤ (#M : ℝ) ∧
        (matchingDiff M).IsAddConvex := by
  refine ⟨28, fun n hn A hA hAcard ↦ ?_⟩
  obtain ⟨M, hMpos, hsqrt, _, hconv⟩ := exists_posPairMatching_addConvex_of_ge_28 hn hA hAcard
  exact ⟨M, hMpos.isPairMatching, hsqrt, hconv⟩

/-- For every additively convex finite set `A ⊆ ℝ` with `28 ≤ #A`, the maximum cardinality of a
positive pair matching on `A` with additively convex restricted difference set satisfies
`√(#A) ≤ maxPosMatchingConvexCard A`. -/
theorem sqrt_le_maxPosMatchingConvexCard_of_ge_28 {A : Finset ℝ}
    (hA : A.IsAddConvex) (hcard : 28 ≤ #A) :
    Real.sqrt (#A : ℝ) ≤ (maxPosMatchingConvexCard A : ℝ) := by
  obtain ⟨M, hMpos, hsqrt, _, hconv⟩ := exists_posPairMatching_addConvex_of_ge_28 hcard hA rfl
  exact hsqrt.trans (Nat.cast_le.mpr (card_le_maxPosMatchingConvexCard hMpos hconv))

/-- For every additively convex finite set `A ⊆ ℝ` with `28 ≤ #A`, the maximum cardinality of a
pair matching on `A` with additively convex restricted difference set satisfies
`√(#A) ≤ maxMatchingConvexCard A`. -/
theorem sqrt_le_maxMatchingConvexCard_of_ge_28 {A : Finset ℝ}
    (hA : A.IsAddConvex) (hcard : 28 ≤ #A) :
    Real.sqrt (#A : ℝ) ≤ (maxMatchingConvexCard A : ℝ) :=
  (sqrt_le_maxPosMatchingConvexCard_of_ge_28 hA hcard).trans
    (Nat.cast_le.mpr (maxPosMatchingConvexCard_le_maxMatchingConvexCard A))

/-! ### Optimal Sum Matchings -/

section SumMatching

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] [DecidableEq α]

/-- Every additively convex finite set `A` in a linearly ordered additive abelian group admits a
pair matching `M` on `A` of cardinality `#A / 2` whose restricted sumset `matchingSum M` has
cardinality `#A / 2` and is additively convex. -/
theorem IsAddConvex.exists_pairMatching_addConvex_sum {A : Finset α} (hA : A.IsAddConvex) :
    ∃ M : Finset (α × α), IsPairMatching A M ∧ #M = #A / 2 ∧
      #(matchingSum M) = #A / 2 ∧ (matchingSum M).IsAddConvex := by
  let a := A.orderEmbOfFin rfl
  let m := #A / 2
  let loFin : Fin m → Fin #A := fun i ↦ ⟨i.1, by omega⟩
  let hiFin : Fin m → Fin #A := fun i ↦ ⟨m + i.1, by omega⟩
  let pair : Fin m → α × α := fun i ↦ (a (loFin i), a (hiFin i))
  let M : Finset (α × α) := Finset.univ.image pair
  let s : Fin m → α := fun i ↦ a (loFin i) + a (hiFin i)
  have hpair_inj : Function.Injective pair := fun i j hij ↦
    Fin.ext (congrArg (fun x : Fin #A ↦ x.1) (a.injective (congrArg Prod.fst hij)))
  have hMcard : #M = m := by rw [card_image_of_injective _ hpair_inj, card_fin]
  have hM : IsPairMatching A M := by
    rw [isPairMatching_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases mem_image.mp hp with ⟨i, _, rfl⟩
      exact mem_product.mpr ⟨orderEmbOfFin_mem A rfl _, orderEmbOfFin_mem A rfl _⟩
    · intro p hp
      rcases mem_image.mp hp with ⟨i, _, rfl⟩
      exact (a.strictMono (Fin.mk_lt_mk.mpr (by omega))).ne
    · intro p hp q hq hpq
      rcases mem_image.mp hp with ⟨i, _, rfl⟩
      rcases mem_image.mp hq with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h ↦ hpq (congrArg pair h)
      refine ⟨fun h ↦ hij (Fin.ext (congrArg (fun x : Fin #A ↦ x.1) (a.injective h))),
        (a.strictMono (Fin.mk_lt_mk.mpr (by omega))).ne,
        (a.strictMono (Fin.mk_lt_mk.mpr (by omega))).ne',
        fun h ↦ hij (Fin.ext (by
          have hval : m + i.1 = m + j.1 := congrArg (fun x : Fin #A ↦ x.1) (a.injective h)
          omega))⟩
  have hs_mono : StrictMono s := fun i j hij ↦
    add_lt_add (a.strictMono (Fin.mk_lt_mk.mpr hij))
      (a.strictMono (Fin.mk_lt_mk.mpr (by omega)))
  have hsum : matchingSum M = Finset.univ.image s := by
    ext x
    simp only [mem_matchingSum_iff, mem_image, mem_univ, true_and, M, pair, s]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨_, ⟨i, rfl⟩, hx⟩⟩
  have hsum_card : #(matchingSum M) = m := by
    rw [hsum, card_image_of_injective _ hs_mono.injective, card_fin]
  refine ⟨M, hM, hMcard, hsum_card, ?_⟩
  rw [hsum, isAddConvex_image_univ_iff hs_mono]
  intro i hi
  have h1 :
      a ⟨i + 1, by omega⟩ - a ⟨i, by omega⟩ <
        a ⟨i + 2, by omega⟩ - a ⟨i + 1, by omega⟩ :=
    (isAddConvex_iff.mp hA) i (by omega)
  have h2 :
      a ⟨m + (i + 1), by omega⟩ - a ⟨m + i, by omega⟩ <
        a ⟨m + (i + 2), by omega⟩ - a ⟨m + (i + 1), by omega⟩ := by
    simpa only [Nat.add_assoc] using (isAddConvex_iff.mp hA) (m + i) (by omega)
  calc
    s ⟨i + 1, by omega⟩ - s ⟨i, by omega⟩
      = (a ⟨i + 1, by omega⟩ - a ⟨i, by omega⟩) +
          (a ⟨m + (i + 1), by omega⟩ - a ⟨m + i, by omega⟩) := by
        dsimp only [s, loFin, hiFin]; abel
    _ < (a ⟨i + 2, by omega⟩ - a ⟨i + 1, by omega⟩) +
          (a ⟨m + (i + 2), by omega⟩ - a ⟨m + (i + 1), by omega⟩) :=
      add_lt_add h1 h2
    _ = s ⟨i + 2, hi⟩ - s ⟨i + 1, by omega⟩ := by
        dsimp only [s, loFin, hiFin]; abel

end SumMatching

/-- Every additively convex finite set `A ⊆ ℝ` of cardinality `n` admits a pair matching `M` on
`A` with `n / 2 ≤ #M` whose restricted sumset `matchingSum M` is additively convex. -/
theorem exists_pairMatching_addConvex_sum (n : ℕ) (A : Finset ℝ)
    (hA : A.IsAddConvex) (hAcard : #A = n) :
    ∃ M : Finset (ℝ × ℝ), IsPairMatching A M ∧ n / 2 ≤ #M ∧ (matchingSum M).IsAddConvex := by
  obtain ⟨M, hM, hMcard, _, hconv⟩ := IsAddConvex.exists_pairMatching_addConvex_sum hA
  exact ⟨M, hM, hAcard ▸ hMcard.ge, hconv⟩

end Papers.arxiv_2309_07527
