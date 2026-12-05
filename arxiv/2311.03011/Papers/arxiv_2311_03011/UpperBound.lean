module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Mantas Ališauskas, Giedrius
   Alkauskas, Valdas Dičiūnas, "Full Grid Lattice Polygons with Maximal Sum of Squares of
   Edge-Lengths", arXiv:2311.03011, https://arxiv.org/abs/2311.03011. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2311_03011.Defs

import PaperLib.Analysis.Convex.ArrangementOrder
import PaperLib.Analysis.Convex.Majorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Grid Lattice Polygons: Combinatorial Upper Bound

Formalizes Section 4.1 of Ališauskas, Alkauskas, and Dičiūnas ("The upper bound"):
for every simple grid polygon $L$ on $\mathcal{A}_n = \{1, \dots, n\}^2$,
$3 s(L) \le 2 n^2 (n^2 - 1)$, whence $3 a(n) \le 2 n^2 (n^2 - 1)$ and
$\limsup_{n \to \infty} a(n) / n^4 \le 2 / 3$.

The proof applies the rearrangement inequality (`TauCeti.sum_mul_incSort_decSort_le`) to each
coordinate sequence along the cyclic vertex shift `finRotate (n * n)`, identifying its
increasing and decreasing rearrangements with the canonical grid coordinate sequence
`j ↦ j / n + 1` and its reversal. Standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2311_03011.three_mul_gridSqSum_le`: integer coordinate-wise upper bound for any
  injective cycle on `gridFinset n`.
* `Papers.arxiv_2311_03011.two_thirds_bound_of_gridPolygon`:
  `3 * sqEdgeSum L ≤ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1)` for any `IsGridPolygon n L`.
* `Papers.arxiv_2311_03011.three_mul_seqA_le`: `3 * seqA n ≤ 2 * (n * n) * (n * n - 1)`.
* `Papers.arxiv_2311_03011.seqA_le_upper`:
  `(seqA n : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 3`.
* `Papers.arxiv_2311_03011.seqA_div_pow_four_le`: `(seqA n : ℝ) / (n : ℝ) ^ 4 ≤ 2 / 3`.
* `Papers.arxiv_2311_03011.limsup_seqA_div_pow_four_le`:
  `Filter.limsup (fun n : ℕ ↦ (seqA n : ℝ) / (n : ℝ) ^ 4) Filter.atTop ≤ 2 / 3`.

## Source correspondence

* `full-grid.tex` Section 4.1 (`lines 376-380`),
  `\subsection{The upper bound}`.

## Formalization Notes

None in Section 4.1.
-/

public section

namespace Papers.arxiv_2311_03011

open Finset

/-! ### Canonical grid coordinate rearrangement and closed-form sums -/

private def gridProdEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n * n) where
  toFun p := ⟨n * p.1.1 + p.2.1, by
    have hp1 : p.1.1 + 1 ≤ n := p.1.2
    have hp2 : p.2.1 < n := p.2.2
    calc
      n * p.1.1 + p.2.1 < n * p.1.1 + n := Nat.add_lt_add_left hp2 _
      _ = n * (p.1.1 + 1) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left n hp1⟩
  invFun j :=
    (⟨j.1 / n, Nat.div_lt_of_lt_mul j.2⟩,
     ⟨j.1 % n, Nat.mod_lt j.1 (Nat.pos_of_ne_zero fun h ↦ by simpa [h] using j.2)⟩)
  left_inv p := by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simpa [h] using p.1.2
    ext
    · simp [Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.2]
    · simp [Nat.mod_eq_of_lt p.2.2]
  right_inv j := by
    ext
    exact Nat.div_add_mod j.1 n

private def gridCoordSorted (n : ℕ) (j : Fin (n * n)) : ℝ :=
  ((j.1 / n + 1 : ℕ) : ℝ)

private lemma gridCoordSorted_monotone (n : ℕ) : Monotone (gridCoordSorted n) := by
  intro i j hij
  dsimp [gridCoordSorted]
  exact_mod_cast Nat.add_le_add_right (Nat.div_le_div_right hij) 1

private lemma gridCoordSorted_gridProdEquiv (n : ℕ) (p : Fin n × Fin n) :
    gridCoordSorted n (gridProdEquiv n p) = ((p.1.1 + 1 : ℕ) : ℝ) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simpa [h] using p.1.2
  simp [gridCoordSorted, gridProdEquiv, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.2]

private lemma gridCoordSorted_rev (n : ℕ) (j : Fin (n * n)) :
    gridCoordSorted n (Fin.rev j) = (n : ℝ) + 1 - gridCoordSorted n j := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simpa [h] using j.2
  have hq : j.1 / n < n := Nat.div_lt_of_lt_mul j.2
  have hr : j.1 % n < n := Nat.mod_lt j.1 hn
  have hdiv : n * (j.1 / n) + j.1 % n = j.1 := Nat.div_add_mod j.1 n
  have hmul1 : n * (n - 1 - j.1 / n) + n * (j.1 / n) = n * (n - 1) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hmul2 : n * (n - 1) + n = n * n := by
    calc
      n * (n - 1) + n = n * (n - 1 + 1) := by ring
      _ = n * n := by rw [Nat.sub_add_cancel hn]
  have hrev_val : (Fin.rev j).1 = n * (n - 1 - j.1 / n) + (n - 1 - j.1 % n) := by
    rw [Fin.val_rev]
    omega
  have hrev_div : (Fin.rev j).1 / n = n - 1 - j.1 / n := by
    rw [hrev_val, Nat.mul_add_div hn, Nat.div_eq_of_lt (show n - 1 - j.1 % n < n by omega),
      add_zero]
  have hnat : (Fin.rev j).1 / n + 1 = n + 1 - (j.1 / n + 1) := by
    rw [hrev_div]
    omega
  have hle : j.1 / n + 1 ≤ n + 1 := by omega
  rw [gridCoordSorted, gridCoordSorted, hnat, Nat.cast_sub hle]
  push_cast
  ring

private lemma two_mul_sum_fin_succ (n : ℕ) :
    2 * ∑ q : Fin n, ((q.1 + 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      push_cast at ih ⊢
      linarith

private lemma six_mul_sum_fin_succ_sq (n : ℕ) :
    6 * ∑ q : Fin n, ((q.1 + 1 : ℕ) : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      push_cast at ih ⊢
      linarith [show ((k : ℝ) + 1) * ((k : ℝ) + 1 + 1) * (2 * ((k : ℝ) + 1) + 1) =
          (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) + 6 * ((k : ℝ) + 1) ^ 2 by ring]

private lemma sum_gridCoordSorted (n : ℕ) :
    ∑ j : Fin (n * n), gridCoordSorted n j = (n : ℝ) * ∑ q : Fin n, ((q.1 + 1 : ℕ) : ℝ) := by
  rw [← Equiv.sum_comp (gridProdEquiv n)]
  simp_rw [gridCoordSorted_gridProdEquiv]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]

private lemma sum_gridCoordSorted_sq (n : ℕ) :
    ∑ j : Fin (n * n), (gridCoordSorted n j) ^ 2 =
      (n : ℝ) * ∑ q : Fin n, ((q.1 + 1 : ℕ) : ℝ) ^ 2 := by
  rw [← Equiv.sum_comp (gridProdEquiv n)]
  simp_rw [gridCoordSorted_gridProdEquiv]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]

private lemma three_mul_sorted_diff_sq_sum (n : ℕ) :
    3 * (2 * ∑ j : Fin (n * n), (gridCoordSorted n j) ^ 2 -
        2 * ∑ j : Fin (n * n), gridCoordSorted n j * gridCoordSorted n (Fin.rev j)) =
      (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
  have hcross :
      ∑ j : Fin (n * n), gridCoordSorted n j * gridCoordSorted n (Fin.rev j) =
        ((n : ℝ) + 1) * ∑ j : Fin (n * n), gridCoordSorted n j -
          ∑ j : Fin (n * n), (gridCoordSorted n j) ^ 2 := by
    calc
      ∑ j : Fin (n * n), gridCoordSorted n j * gridCoordSorted n (Fin.rev j)
        = ∑ j : Fin (n * n),
            (((n : ℝ) + 1) * gridCoordSorted n j - (gridCoordSorted n j) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [gridCoordSorted_rev]
          ring
      _ = ∑ j : Fin (n * n), ((n : ℝ) + 1) * gridCoordSorted n j -
            ∑ j : Fin (n * n), (gridCoordSorted n j) ^ 2 := Finset.sum_sub_distrib _ _
      _ = ((n : ℝ) + 1) * ∑ j : Fin (n * n), gridCoordSorted n j -
            ∑ j : Fin (n * n), (gridCoordSorted n j) ^ 2 := by rw [← Finset.mul_sum]
  rw [hcross, sum_gridCoordSorted, sum_gridCoordSorted_sq]
  have h1 := two_mul_sum_fin_succ n
  have h2 := six_mul_sum_fin_succ_sq n
  set S1 : ℝ := ∑ q : Fin n, ((q.1 + 1 : ℕ) : ℝ)
  set S2 : ℝ := ∑ q : Fin n, ((q.1 + 1 : ℕ) : ℝ) ^ 2
  calc
    3 * (2 * ((n : ℝ) * S2) - 2 * (((n : ℝ) + 1) * ((n : ℝ) * S1) - (n : ℝ) * S2))
      = (n : ℝ) * (2 * (6 * S2) - 3 * ((n : ℝ) + 1) * (2 * S1)) := by ring
    _ = (n : ℝ) * (2 * ((n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) -
          3 * ((n : ℝ) + 1) * ((n : ℝ) * ((n : ℝ) + 1))) := by rw [h1, h2]
    _ = (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by ring

/-! ### Rearrangement bound per coordinate -/

private lemma exists_perm_fst_eq_gridCoordSorted {n : ℕ} (v : Fin (n * n) → ℤ × ℤ)
    (hv_inj : Function.Injective v) (hv_mem : ∀ i, v i ∈ gridFinset n) :
    ∃ π : Equiv.Perm (Fin (n * n)),
      (fun i ↦ ((v i).1 : ℝ)) = gridCoordSorted n ∘ π := by
  let ψ : Fin (n * n) → Fin n × Fin n := fun i ↦
    (⟨((v i).1 - 1).toNat, by have := mem_gridFinset_iff.mp (hv_mem i); omega⟩,
     ⟨((v i).2 - 1).toNat, by have := mem_gridFinset_iff.mp (hv_mem i); omega⟩)
  have hψ_inj : Function.Injective ψ := by
    intro i j hij
    have h1 : ((v i).1 - 1).toNat = ((v j).1 - 1).toNat := by
      simpa [ψ] using congrArg (fun p : Fin n × Fin n ↦ p.1.1) hij
    have h2 : ((v i).2 - 1).toNat = ((v j).2 - 1).toNat := by
      simpa [ψ] using congrArg (fun p : Fin n × Fin n ↦ p.2.1) hij
    have hi := mem_gridFinset_iff.mp (hv_mem i)
    have hj := mem_gridFinset_iff.mp (hv_mem j)
    apply hv_inj
    ext <;> omega
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by simp⟩
  let π : Equiv.Perm (Fin (n * n)) := (Equiv.ofBijective ψ hψ_bij).trans (gridProdEquiv n)
  refine ⟨π, funext fun i ↦ ?_⟩
  change ((v i).1 : ℝ) = gridCoordSorted n (gridProdEquiv n (ψ i))
  rw [gridCoordSorted_gridProdEquiv]
  have hi := mem_gridFinset_iff.mp (hv_mem i)
  have hval : ((((ψ i).1.1 + 1 : ℕ) : ℤ)) = (v i).1 := by
    simp only [ψ]
    omega
  exact_mod_cast hval.symm

private lemma three_mul_fst_sqDiff_le {n : ℕ} (v : Fin (n * n) → ℤ × ℤ)
    (hv_inj : Function.Injective v) (hv_mem : ∀ i, v i ∈ gridFinset n) :
    3 * ∑ i : Fin (n * n), (((v (finRotate (n * n) i)).1 - (v i).1).natAbs : ℝ) ^ 2 ≤
      (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
  let x : Fin (n * n) → ℝ := fun i ↦ ((v i).1 : ℝ)
  let σ : Equiv.Perm (Fin (n * n)) := finRotate (n * n)
  obtain ⟨π, hx_eq⟩ := exists_perm_fst_eq_gridCoordSorted v hv_inj hv_mem
  have hsq :
      ∑ i : Fin (n * n), (((v (σ i)).1 - (v i).1).natAbs : ℝ) ^ 2 =
        ∑ i : Fin (n * n), (x (σ i) - x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have habs : (((v (σ i)).1 - (v i).1).natAbs : ℝ) ^ 2 =
        (((v (σ i)).1 - (v i).1 : ℤ) : ℝ) ^ 2 := by
      rw [← Int.cast_natCast ((v (σ i)).1 - (v i).1).natAbs, ← Int.cast_pow, Int.natAbs_sq,
        Int.cast_pow]
    rw [habs]
    push_cast
    rfl
  have hexpand :
      ∑ i : Fin (n * n), (x (σ i) - x i) ^ 2 =
        2 * ∑ i : Fin (n * n), (x i) ^ 2 - 2 * ∑ i : Fin (n * n), x i * (x ∘ σ) i := by
    have hrot : ∑ i : Fin (n * n), (x (σ i)) ^ 2 = ∑ i : Fin (n * n), (x i) ^ 2 :=
      Equiv.sum_comp σ (fun i ↦ (x i) ^ 2)
    calc
      ∑ i : Fin (n * n), (x (σ i) - x i) ^ 2
        = ∑ i : Fin (n * n), ((x (σ i)) ^ 2 - 2 * (x i * (x ∘ σ) i) + (x i) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp
          ring
      _ = ∑ i : Fin (n * n), (x (σ i)) ^ 2 - 2 * ∑ i : Fin (n * n), x i * (x ∘ σ) i +
            ∑ i : Fin (n * n), (x i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = 2 * ∑ i : Fin (n * n), (x i) ^ 2 - 2 * ∑ i : Fin (n * n), x i * (x ∘ σ) i := by
          rw [hrot]
          ring
  have hx_eq' : x = gridCoordSorted n ∘ π := hx_eq
  have hsum_sq : ∑ i : Fin (n * n), (x i) ^ 2 = ∑ j : Fin (n * n), (gridCoordSorted n j) ^ 2 := by
    rw [hx_eq']
    exact Equiv.sum_comp π (fun j ↦ (gridCoordSorted n j) ^ 2)
  have hinc : TauCeti.incSort x = gridCoordSorted n := by
    rw [hx_eq', TauCeti.incSort_comp_perm, TauCeti.incSort_eq_self_of_monotone
      (gridCoordSorted_monotone n)]
  have hdec : TauCeti.decSort (x ∘ σ) = gridCoordSorted n ∘ Fin.rev := by
    rw [TauCeti.decSort_comp_perm, TauCeti.decSort_eq_incSort_rev, hinc]
  have hrearr :
      ∑ j : Fin (n * n), gridCoordSorted n j * gridCoordSorted n (Fin.rev j) ≤
        ∑ i : Fin (n * n), x i * (x ∘ σ) i := by
    simpa [hinc, hdec] using TauCeti.sum_mul_incSort_decSort_le x (x ∘ σ)
  rw [hsq, hexpand, hsum_sq]
  linarith [three_mul_sorted_diff_sq_sum n]

/-! ### Finite-$n$ and asymptotic upper bounds -/

/-- For any injective vertex cycle `v : Fin (n * n) → ℤ × ℤ` on `gridFinset n`,
`3 * gridSqSum v ≤ 2 * (n * n) * (n * n - 1)`. -/
theorem three_mul_gridSqSum_le {n : ℕ} (v : Fin (n * n) → ℤ × ℤ)
    (hv_inj : Function.Injective v) (hv_mem : ∀ i, v i ∈ gridFinset n) :
    3 * gridSqSum v ≤ 2 * (n * n) * (n * n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gridSqSum_def]
  · let v' : Fin (n * n) → ℤ × ℤ := fun i ↦ ((v i).2, (v i).1)
    have hv'_inj : Function.Injective v' := by
      intro i j hij
      apply hv_inj
      ext
      · exact congrArg Prod.snd hij
      · exact congrArg Prod.fst hij
    have hv'_mem : ∀ i, v' i ∈ gridFinset n := by
      intro i
      have hi := mem_gridFinset_iff.mp (hv_mem i)
      exact mem_gridFinset_iff.mpr ⟨hi.2.2.1, hi.2.2.2, hi.1, hi.2.1⟩
    have hx := three_mul_fst_sqDiff_le v hv_inj hv_mem
    have hy := three_mul_fst_sqDiff_le v' hv'_inj hv'_mem
    have hsumR : (gridSqSum v : ℝ) =
        ∑ i : Fin (n * n), (((v (finRotate (n * n) i)).1 - (v i).1).natAbs : ℝ) ^ 2 +
          ∑ i : Fin (n * n), (((v (finRotate (n * n) i)).2 - (v i).2).natAbs : ℝ) ^ 2 := by
      rw [gridSqSum_def]
      push_cast
      rw [Finset.sum_add_distrib]
    have hreal : 3 * (gridSqSum v : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
      have hy' : 3 * ∑ i : Fin (n * n),
            (((v (finRotate (n * n) i)).2 - (v i).2).natAbs : ℝ) ^ 2 ≤
          (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := hy
      linarith
    have hnn : 1 ≤ n * n := Nat.mul_pos hn hn
    have hcast : ((2 * (n * n) * (n * n - 1) : ℕ) : ℝ) =
        2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hnn]
      push_cast
      ring
    exact_mod_cast (hreal.trans_eq hcast.symm)

/-- Combinatorial upper bound for every simple grid polygon on $\mathcal{A}_n$:
`3 * sqEdgeSum L ≤ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1)`. -/
theorem two_thirds_bound_of_gridPolygon {n : ℕ}
    {L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n)} (hL : IsGridPolygon n L) :
    3 * sqEdgeSum L ≤ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
  obtain ⟨v, hv_inj, hv_mem, rfl⟩ := hL.exists_coord_fun
  rw [sqEdgeSum_gridPolygon]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gridSqSum_def]
  · have hnat := three_mul_gridSqSum_le v hv_inj hv_mem
    have hnn : 1 ≤ n * n := Nat.mul_pos hn hn
    have hcast : ((2 * (n * n) * (n * n - 1) : ℕ) : ℝ) =
        2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hnn]
      push_cast
      ring
    rw [← hcast]
    exact_mod_cast hnat

/-- Exact integer finite-$n$ upper bound on $a(n)$: `3 * seqA n ≤ 2 * (n * n) * (n * n - 1)`. -/
theorem three_mul_seqA_le (n : ℕ) : 3 * seqA n ≤ 2 * (n * n) * (n * n - 1) := by
  by_cases hne : ∃ L : Polygon (EuclideanSpace ℝ (Fin 2)) (n * n), IsGridPolygon n L
  · obtain ⟨L, hL, hsum⟩ := exists_isGridPolygon_eq_seqA hne
    obtain ⟨v, hv_inj, hv_mem, rfl⟩ := hL.exists_coord_fun
    rw [sqEdgeSum_gridPolygon] at hsum
    have heq : gridSqSum v = seqA n := Nat.cast_injective hsum
    rw [← heq]
    exact three_mul_gridSqSum_le v hv_inj hv_mem
  · have hzero : seqA n ≤ 0 := seqA_le_of_forall fun L hL ↦ False.elim (hne ⟨L, hL⟩)
    rw [Nat.le_zero.mp hzero, mul_zero]
    exact Nat.zero_le _

/-- Real finite-$n$ upper bound on $a(n)$:
`(seqA n : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 3`. -/
theorem seqA_le_upper (n : ℕ) :
    (seqA n : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hnat : ((3 * seqA n : ℕ) : ℝ) ≤ ((2 * (n * n) * (n * n - 1) : ℕ) : ℝ) := by
      exact_mod_cast three_mul_seqA_le n
    have hnn : 1 ≤ n * n := Nat.mul_pos hn hn
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hnn] at hnat
    push_cast at hnat
    linarith

/-- Normalized finite-$n$ upper bound: `(seqA n : ℝ) / (n : ℝ) ^ 4 ≤ 2 / 3` for all `n : ℕ`. -/
theorem seqA_div_pow_four_le (n : ℕ) : (seqA n : ℝ) / (n : ℝ) ^ 4 ≤ 2 / 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; norm_num
  · have hn4 : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    have h1 := seqA_le_upper n
    have h2 : 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 3 ≤ 2 * (n : ℝ) ^ 4 / 3 := by
      have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      nlinarith
    rw [div_le_iff₀ hn4]
    calc
      (seqA n : ℝ) ≤ 2 * (n : ℝ) ^ 4 / 3 := h1.trans h2
      _ = 2 / 3 * (n : ℝ) ^ 4 := by ring

/-- Asymptotic upper bound: $\limsup_{n \to \infty} a(n) / n^4 \le 2 / 3$. -/
theorem limsup_seqA_div_pow_four_le :
    Filter.limsup (fun n : ℕ ↦ (seqA n : ℝ) / (n : ℝ) ^ 4) Filter.atTop ≤ 2 / 3 := by
  refine Filter.limsup_le_of_le ?_ (Filter.Eventually.of_forall seqA_div_pow_four_le)
  exact Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0 : ℝ)) fun n ↦ by positivity

end Papers.arxiv_2311_03011
