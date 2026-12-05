module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Ehrhart positivity for a
   certain class of panhandle matroids", arXiv:2303.04113, https://arxiv.org/abs/2303.04113.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04113.CycleOrderedPerm
public import Papers.arxiv_2303_04113.MultiHypersimplex

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Binomial

/-!
# Ehrhart Polynomials of Prism Slices and Hypersimplices via Cycle-Ordered Weighted Permutations

This module connects the combinatorial cycle-ordered weighted permutation formulas of
`Papers.arxiv_2303_04113.CycleOrderedPerm` directly to the actual Ehrhart polynomials of the
prism slices $\mathscr{R}_{k, \mathbf{c}} = \{x \in [0, c_1] \times \cdots \times [0, c_n] \mid
\sum_{i = 1}^n x_i = k\}$ and of hypersimplices
$\Delta_{k, n} = \mathrm{Matroid.hypersimplex}\ (\mathrm{Fin}\ n)\ k$.

## Main declarations

- `Papers.arxiv_2303_04113.LatticePolytope.prismSlice`,
  `Papers.arxiv_2303_04113.LatticePolytope.prismSlice_def`,
  `Papers.arxiv_2303_04113.LatticePolytope.mem_prismSlice_iff`,
  `Papers.arxiv_2303_04113.LatticePolytope.prismSlice_ones_eq_hypersimplex`:
  prism slice polytope $\mathscr{R}_{k, \mathbf{c}}$ as a unit-block weighted multi-hypersimplex
  and its specialization to `Matroid.hypersimplex (Fin n) k` at $\mathbf{c} = (1, \dots, 1)$.
- `Papers.arxiv_2303_04113.LatticePolytope.prismSliceEhrPoly`,
  `Papers.arxiv_2303_04113.LatticePolytope.prismSliceEhrPoly_def`,
  `Papers.arxiv_2303_04113.LatticePolytope.ehrCount_prismSlice_eq_sum_choose`,
  `Papers.arxiv_2303_04113.LatticePolytope.eval_prismSliceEhrPoly_eq_ehrCount`,
  `Papers.arxiv_2303_04113.LatticePolytope.factorial_mul_coeff_prismSliceEhrPoly`,
  `Papers.arxiv_2303_04113.LatticePolytope.isEhrhartPoly_unif_prismSliceEhrPoly`:
  explicit Ehrhart polynomial of $\mathscr{R}_{k, \mathbf{c}}$, exact agreement with `ehrCount`
  for all $t \in \mathbb{N}$, interval elementary symmetric coefficient expansion, and uniform
  matroid Ehrhart polynomial specialization.
- `Combinatorics.card_compatible_cowp_eq_prismSlice_coeff`,
  `Combinatorics.factorial_mul_coeff_prismSlice_eq_card_compatible_cowp`,
  `Combinatorics.factorial_mul_coeff_hypersimplex_eq_card_compatible_cowp`:
  inclusion-exclusion bijection identifying the scaled Ehrhart coefficients of
  $\mathscr{R}_{k, \mathbf{c}}$ and $\Delta_{k, n}$ with $\mathbf{c}$-compatible cycle-ordered
  weighted permutations of type $(n, m + 1, k)$.

## Source correspondence

In `main.tex`:

- Section 1 (`lines 129–133`) and Remark 2.4 (`\label{eq:def-rho}`, `lines 269–306`):
  `LatticePolytope.prismSlice`, `LatticePolytope.prismSliceEhrPoly`,
  `LatticePolytope.ehrCount_prismSlice_eq_sum_choose`,
  `LatticePolytope.eval_prismSliceEhrPoly_eq_ehrCount`,
  `LatticePolytope.factorial_mul_coeff_prismSliceEhrPoly`,
  `Combinatorics.card_compatible_cowp_eq_prismSlice_coeff`,
  `Combinatorics.factorial_mul_coeff_prismSlice_eq_card_compatible_cowp`.
- Section 2 (`\label{hypersimplex formula}`, `lines 177–182`) and Theorem 2.2
  (`\label{thm:CombInt}`, `lines 214–252`):
  `LatticePolytope.prismSlice_ones_eq_hypersimplex`,
  `LatticePolytope.isEhrhartPoly_unif_prismSliceEhrPoly`,
  `Combinatorics.factorial_mul_coeff_hypersimplex_eq_card_compatible_cowp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open Set Function Polynomial _root_.LatticePolytope _root_.Matroid
open scoped Finset Polynomial Pointwise

namespace LatticePolytope

private lemma sum_lt_ones {n : ℕ} (i : Fin n) :
    ∑ _u : Fin n with _u < i, (1 : ℕ) = i.val := by
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  exact Finset.card_bij (fun u _ ↦ u.val)
    (fun u hu ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hu).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans i.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hm)⟩, rfl⟩)
    |>.trans (Finset.card_range _)

private lemma blockSum_ones {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    blockSum (fun _ : Fin n ↦ 1) x i = x i := by
  rw [blockSum_def, sum_lt_ones i,
    show (Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val ∧ j.val < i.val + 1) = {i} by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega,
    Finset.sum_singleton]

/-- **Prism slice polytope**
$\mathscr{R}_{k, \mathbf{c}} = \{x \in [0, c_1] \times \cdots \times [0, c_n] \mid
\sum_{i = 1}^n x_i = k\}$, realized as the unit-block weighted multi-hypersimplex. -/
def prismSlice (k : ℕ) {n : ℕ} (c : Fin n → ℕ) : Set (Fin n → ℝ) :=
  weightedMultiHypersimplex (n := n) k (fun _ ↦ 1) c

/-- Definitional unfolding of `LatticePolytope.prismSlice`. -/
theorem prismSlice_def (k : ℕ) {n : ℕ} (c : Fin n → ℕ) :
    prismSlice k c = weightedMultiHypersimplex (n := n) k (fun _ ↦ 1) c := rfl

/-- Membership characterization of `LatticePolytope.prismSlice`. -/
@[simp, grind =]
theorem mem_prismSlice_iff {k n : ℕ} {c : Fin n → ℕ} {x : Fin n → ℝ} :
    x ∈ prismSlice k c ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ (c i : ℝ)) ∧ ∑ i : Fin n, x i = (k : ℝ) := by
  rw [prismSlice_def, mem_weightedMultiHypersimplex_iff]
  simp only [blockSum_ones]
  exact ⟨fun ⟨h0, hsum, hle⟩ ↦ ⟨fun i ↦ ⟨h0 i, hle i⟩, hsum⟩,
    fun ⟨hb, hsum⟩ ↦ ⟨fun i ↦ (hb i).1, hsum, fun i ↦ (hb i).2⟩⟩

/-- When all upper bounds equal `1`, the prism slice `LatticePolytope.prismSlice` coincides with
the canonical hypersimplex `Matroid.hypersimplex (Fin n) k`. -/
theorem prismSlice_ones_eq_hypersimplex (k n : ℕ) :
    prismSlice k (fun _ : Fin n ↦ 1) = _root_.Matroid.hypersimplex (Fin n) k := by
  ext x
  rw [mem_prismSlice_iff, _root_.Matroid.mem_hypersimplex_iff]
  simp only [Nat.cast_one, forall_and]
  tauto

/-- **Explicit Ehrhart polynomial** `prismSliceEhrPoly k n c : ℝ[X]` of the prism slice
$\mathscr{R}_{k, \mathbf{c}}$, defined for `1 ≤ n` by the alternating binomial sum
$\sum_{i = 0}^{k - 1} (-1)^i \sum_{v = 0}^{k - 1} \rho_{\mathbf{c}, i}(v)
\binom{(k - v) X + n - 1 - i}{n - 1}$ and `0` when `n = 0`. -/
noncomputable def prismSliceEhrPoly (k n : ℕ) (c : Fin n → ℕ) : ℝ[X] :=
  if 1 ≤ n then
    ∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℝ) ^ i) *
      ∑ v ∈ Finset.range k,
        Polynomial.C (Combinatorics.subsetWeightCount c i v : ℝ) *
          (Polynomial.C (((n - 1).factorial : ℝ)⁻¹) *
            ∏ r ∈ Finset.range (n - 1),
              (Polynomial.C ((k - v : ℕ) : ℝ) * Polynomial.X +
                Polynomial.C (((n : ℤ) - 1 - (i : ℤ) - (r : ℤ) : ℤ) : ℝ)))
  else 0

/-- Definitional unfolding of `LatticePolytope.prismSliceEhrPoly` for `1 ≤ n`. -/
theorem prismSliceEhrPoly_def (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℕ) :
    prismSliceEhrPoly k n c =
      ∑ i ∈ Finset.range k, Polynomial.C ((-1 : ℝ) ^ i) *
        ∑ v ∈ Finset.range k,
          Polynomial.C (Combinatorics.subsetWeightCount c i v : ℝ) *
            (Polynomial.C (((n - 1).factorial : ℝ)⁻¹) *
              ∏ r ∈ Finset.range (n - 1),
                (Polynomial.C ((k - v : ℕ) : ℝ) * Polynomial.X +
                  Polynomial.C (((n : ℤ) - 1 - (i : ℤ) - (r : ℤ) : ℤ) : ℝ))) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hn h

private lemma one_sub_X_pow_eq_geom_mul_poly (m : ℕ) :
    (1 - (Polynomial.X : ℚ[X]) ^ m) =
      (∑ j ∈ Finset.range m, (Polynomial.X : ℚ[X]) ^ j) * (1 - Polynomial.X) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul, ← ih]; ring

private lemma prod_one_sub_X_pow_eq_sum_powerset_ps {m : ℕ} (e : Fin m → ℕ) :
    ∏ u : Fin m, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (e u)) =
      ∑ I : Finset (Fin m),
        PowerSeries.C ((-1 : ℚ) ^ I.card) * PowerSeries.X ^ (∑ u ∈ I, e u) := by
  classical
  have hsub : ∀ u : Fin m,
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ (e u)) =
        1 + PowerSeries.C (-1 : ℚ) * PowerSeries.X ^ (e u) := fun u ↦ by simp [sub_eq_add_neg]
  simp_rw [hsub]
  rw [Finset.prod_add]
  refine Finset.sum_bij (fun I _ ↦ Finset.univ \ I)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun I₁ _ I₂ _ h ↦ by
      ext x; have hx := Finset.ext_iff.mp h x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_iff_not] at hx; exact hx)
    (fun J _ ↦ ⟨Finset.univ \ J, Finset.mem_powerset.mpr (Finset.subset_univ _), by ext x; simp⟩)
    fun I _ ↦ ?_
  simp only [Finset.prod_const_one, one_mul, Finset.prod_mul_distrib, Finset.prod_const,
    ← map_pow, Finset.prod_pow_eq_pow_sum]

private lemma coeff_invOneSubPow_mul_X_pow_eq_choose {d N E : ℕ} (hE : E ≤ N + d) :
    PowerSeries.coeff N ((PowerSeries.invOneSubPow ℚ (d + 1)).val * PowerSeries.X ^ E) =
      (((N + d - E).choose d : ℕ) : ℚ) := by
  rw [mul_comm, PowerSeries.coeff_X_pow_mul']
  split_ifs with hEN
  · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      show d + (N - E) = N + d - E by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma sum_subsets_lt_eq_sum_subsetWeightCount {R : Type*} [AddCommGroup R]
    {n k : ℕ} (c : Fin n → ℕ) (hc : ∀ u, 1 ≤ c u) (F : ℕ → ℕ → R) :
    (∑ I : Finset (Fin n) with ∑ u ∈ I, c u < k, F I.card (∑ u ∈ I, c u)) =
      ∑ i ∈ Finset.range k, ∑ v ∈ Finset.range k,
        (Combinatorics.subsetWeightCount c i v) • F i v := by
  classical
  let S := Finset.univ.filter fun I : Finset (Fin n) ↦ ∑ u ∈ I, c u < k
  have hmaps : ∀ I ∈ S, (I.card, ∑ u ∈ I, c u) ∈ Finset.range k ×ˢ Finset.range k := by
    intro I hI
    have hv : ∑ u ∈ I, c u < k := (Finset.mem_filter.mp hI).2
    have hcard_le : I.card ≤ ∑ u ∈ I, c u :=
      (by simp : I.card = ∑ _u ∈ I, 1).trans_le (Finset.sum_le_sum fun u _ ↦ hc u)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hv⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  have hvk : v < k := Finset.mem_range.mp hv
  have hfib : S.filter (fun I ↦ (I.card, ∑ u ∈ I, c u) = (i, v)) =
      ((Finset.univ : Finset (Fin n)).powersetCard i).filter fun I ↦ ∑ u ∈ I, c u = v := by
    ext I
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ hvk, h1, h2⟩⟩
  rw [Finset.sum_congr hfib fun I hI ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hI
      rw [(Finset.mem_powersetCard.mp h1).2, h2],
    Finset.sum_const, ← Combinatorics.subsetWeightCount_def]

/-- Alternating binomial coefficient formula for the Ehrhart counting function of
`LatticePolytope.prismSlice k c` at positive dilations `1 ≤ t`. -/
theorem ehrCount_prismSlice_eq_sum_choose {k n t : ℕ} {c : Fin n → ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hc : ∀ i, 1 ≤ c i) (ht : 1 ≤ t) :
    (ehrCount (prismSlice k c) t : ℤ) =
      ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
        ∑ v ∈ Finset.range k,
          (((k - v) * t + (n - 1) - i).choose (n - 1) : ℤ) *
            (Combinatorics.subsetWeightCount c i v : ℤ) := by
  classical
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [prismSlice_def,
    ehrCount_weightedMultiHypersimplex_eq_coeff_prod (by simp) (fun _ ↦ le_rfl) ht]
  let P : ℚ[X] := ∏ i : Fin n, ∑ j ∈ Finset.range (c i * t + 1), (Polynomial.X : ℚ[X]) ^ j
  have hP_coeff :
      (((∏ i : Fin n, ∑ j ∈ Finset.range (c i * t + 1),
          Polynomial.C ((j + 1 - 1).choose (1 - 1)) * (Polynomial.X : Polynomial ℕ) ^ j).coeff
            (k * t) : ℕ) : ℚ) = P.coeff (k * t) := by
    have hmap :
        (((∏ i : Fin n, ∑ j ∈ Finset.range (c i * t + 1),
            Polynomial.C ((j + 1 - 1).choose (1 - 1)) * (Polynomial.X : Polynomial ℕ) ^ j).coeff
              (k * t) : ℕ) : ℚ) =
          (Polynomial.map (Nat.castRingHom ℚ)
            (∏ i : Fin n, ∑ j ∈ Finset.range (c i * t + 1),
              Polynomial.C ((j + 1 - 1).choose (1 - 1)) *
                (Polynomial.X : Polynomial ℕ) ^ j)).coeff (k * t) := by
      rw [Polynomial.coeff_map]; rfl
    rw [hmap, Polynomial.map_prod]
    congr 2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hP_coeff, ← Polynomial.coeff_coe P (k * t)]
  have hP_ser : (P : PowerSeries ℚ) * (1 - PowerSeries.X) ^ n =
      ∏ i : Fin n, (1 - PowerSeries.X ^ (c i * t + 1)) := by
    change (Polynomial.coeToPowerSeries.ringHom (R := ℚ)
      (∏ i : Fin n, ∑ j ∈ Finset.range (c i * t + 1), (Polynomial.X : ℚ[X]) ^ j)) * _ = _
    rw [map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℚ))]
    have hpow : (1 - PowerSeries.X : PowerSeries ℚ) ^ n =
        ∏ _i : Fin n, (1 - PowerSeries.X : PowerSeries ℚ) := by
      rw [Finset.prod_const, Finset.card_fin]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hgeom := congr_arg (fun q : ℚ[X] ↦ (q : PowerSeries ℚ))
      (one_sub_X_pow_eq_geom_mul_poly (c i * t + 1)).symm
    change ((∑ j ∈ Finset.range (c i * t + 1), (Polynomial.X : ℚ[X]) ^ j : ℚ[X]) :
        PowerSeries ℚ) * (1 - PowerSeries.X) = 1 - PowerSeries.X ^ (c i * t + 1)
    simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X] using hgeom
  have hP_eq : (P : PowerSeries ℚ) = (PowerSeries.invOneSubPow ℚ n).val *
      ∏ i : Fin n, (1 - PowerSeries.X ^ (c i * t + 1)) := by
    have hinv : (PowerSeries.invOneSubPow ℚ n).val * (1 - PowerSeries.X) ^ n = 1 := by
      rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ n]
      exact Units.mul_inv (PowerSeries.invOneSubPow ℚ n)
    calc (P : PowerSeries ℚ)
        = (PowerSeries.invOneSubPow ℚ n).val * ((P : PowerSeries ℚ) * (1 - PowerSeries.X) ^ n) :=
          by rw [← mul_assoc, mul_comm (PowerSeries.invOneSubPow ℚ n).val, mul_assoc, hinv,
            mul_one]
      _ = _ := by rw [hP_ser]
  rw [hP_eq, prod_one_sub_X_pow_eq_sum_powerset_ps, Finset.mul_sum, map_sum]
  have hexp : ∀ I : Finset (Fin n),
      ∑ u ∈ I, (c u * t + 1) = (∑ u ∈ I, c u) * t + I.card := fun I ↦ by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, smul_eq_mul, mul_one]
  simp_rw [hexp]
  have hn_succ : n = (n - 1) + 1 := by omega
  have hfilter :
      (∑ I : Finset (Fin n),
        PowerSeries.coeff (k * t) ((PowerSeries.invOneSubPow ℚ n).val *
          (PowerSeries.C ((-1 : ℚ) ^ I.card) *
            PowerSeries.X ^ ((∑ u ∈ I, c u) * t + I.card)))) =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) ↦ ∑ u ∈ I, c u < k),
        (-1 : ℚ) ^ I.card *
          (((k - ∑ u ∈ I, c u) * t + (n - 1) - I.card).choose (n - 1) : ℚ) := by
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun I : Finset (Fin n) ↦ ∑ u ∈ I, c u < k) Finset.univ)]
    · refine Finset.sum_congr rfl fun I hI ↦ ?_
      have hv : ∑ u ∈ I, c u < k := (Finset.mem_filter.mp hI).2
      have hI_le : I.card ≤ n := I.card_le_univ.trans_eq (Fintype.card_fin n)
      have hvt : (∑ u ∈ I, c u) * t + t ≤ k * t := by
        simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right t hv
      rw [mul_left_comm, PowerSeries.coeff_C_mul,
        show PowerSeries.invOneSubPow ℚ n = PowerSeries.invOneSubPow ℚ ((n - 1) + 1) by
          rw [← hn_succ],
        coeff_invOneSubPow_mul_X_pow_eq_choose (by omega)]
      congr 3
      have hsub : (k - ∑ u ∈ I, c u) * t = k * t - (∑ u ∈ I, c u) * t := Nat.sub_mul k _ t
      omega
    · intro I _ hnot
      have hv : k ≤ ∑ u ∈ I, c u := le_of_not_gt fun h ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ I, h⟩)
      have hI_ne : I ≠ ∅ := fun h ↦ by subst h; simp at hv; omega
      have hI_pos : 1 ≤ I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI_ne)
      have hle_mul : k * t ≤ (∑ u ∈ I, c u) * t := Nat.mul_le_mul_right t hv
      have hkt_lt : k * t < (∑ u ∈ I, c u) * t + I.card := by omega
      rw [mul_left_comm, PowerSeries.coeff_C_mul, mul_comm _ (PowerSeries.X ^ _),
        PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hkt_lt)),
        mul_zero]
  rw [hfilter, sum_subsets_lt_eq_sum_subsetWeightCount c hc
    (fun i v ↦ (-1 : ℚ) ^ i * (((k - v) * t + (n - 1) - i).choose (n - 1) : ℚ))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [nsmul_eq_mul]; ring

private lemma descPochhammer_smeval_eq_prod (z : ℤ) :
    ∀ d : ℕ, (descPochhammer ℤ d).smeval z = ∏ r ∈ Finset.range d, (z - (r : ℤ))
  | 0 => by simp
  | d + 1 => by
    rw [descPochhammer_succ_right, smeval_mul, descPochhammer_smeval_eq_prod z d,
      Finset.prod_range_succ, smeval_sub, smeval_X, smeval_natCast]
    simp

private lemma eval_choosePoly_nat (d u : ℕ) (s : ℤ) (t : ℕ) :
    (Polynomial.C ((d.factorial : ℝ)⁻¹) *
      ∏ r ∈ Finset.range d,
        (Polynomial.C (u : ℝ) * Polynomial.X + Polynomial.C ((s - (r : ℤ) : ℤ) : ℝ))).eval
      (t : ℝ) = ((Ring.choose ((u : ℤ) * (t : ℤ) + s) d : ℤ) : ℝ) := by
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod :
      (∏ r ∈ Finset.range d,
        (Polynomial.C (u : ℝ) * Polynomial.X +
          Polynomial.C ((s - (r : ℤ) : ℤ) : ℝ)).eval (t : ℝ)) =
      (((∏ r ∈ Finset.range d, (((u : ℤ) * (t : ℤ) + s) - (r : ℤ))) : ℤ) : ℝ) := by
    rw [Int.cast_prod]
    exact Finset.prod_congr rfl fun r _ ↦ by simp; ring
  rw [hprod, ← descPochhammer_smeval_eq_prod, Ring.descPochhammer_eq_factorial_smul_choose,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))]

/-- For `1 ≤ n`, `1 ≤ k`, `∀ i, 1 ≤ c i`, and `k ≤ ∑ i, c i`, evaluating
`LatticePolytope.prismSliceEhrPoly k n c` at every `t : ℕ` (including `t = 0`) equals
`LatticePolytope.ehrCount (prismSlice k c) t`. -/
theorem eval_prismSliceEhrPoly_eq_ehrCount {k n : ℕ} {c : Fin n → ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hc : ∀ i, 1 ≤ c i) (hk_le : k ≤ ∑ i : Fin n, c i) (t : ℕ) :
    (prismSliceEhrPoly k n c).eval (t : ℝ) = (ehrCount (prismSlice k c) t : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [prismSlice_def, ehrCount_weightedMultiHypersimplex_zero (by simp) (fun _ ↦ le_rfl) hk_le,
      Nat.cast_one, prismSliceEhrPoly_def k hn c]
    simp only [Polynomial.eval_finsetSum]
    have hterm0 : ∀ i v : ℕ,
        (Polynomial.C (Combinatorics.subsetWeightCount c i v : ℝ) *
          (Polynomial.C (((n - 1).factorial : ℝ)⁻¹) *
            ∏ r ∈ Finset.range (n - 1),
              (Polynomial.C ((k - v : ℕ) : ℝ) * Polynomial.X +
                Polynomial.C (((n : ℤ) - 1 - (i : ℤ) - (r : ℤ) : ℤ) : ℝ)))).eval ((0 : ℕ) : ℝ) =
        (Combinatorics.subsetWeightCount c i v : ℝ) *
          ((Ring.choose ((n : ℤ) - 1 - (i : ℤ)) (n - 1) : ℤ) : ℝ) := fun i v ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_choosePoly_nat, Nat.cast_zero, mul_zero,
        zero_add]
    have houter0 : ∀ i : ℕ,
        (Polynomial.C ((-1 : ℝ) ^ i) *
          ∑ v ∈ Finset.range k,
            Polynomial.C (Combinatorics.subsetWeightCount c i v : ℝ) *
              (Polynomial.C (((n - 1).factorial : ℝ)⁻¹) *
                ∏ r ∈ Finset.range (n - 1),
                  (Polynomial.C ((k - v : ℕ) : ℝ) * Polynomial.X +
                    Polynomial.C (((n : ℤ) - 1 - (i : ℤ) - (r : ℤ) : ℤ) : ℝ)))).eval
          ((0 : ℕ) : ℝ) =
        (-1 : ℝ) ^ i * ∑ v ∈ Finset.range k,
          (Combinatorics.subsetWeightCount c i v : ℝ) *
            ((Ring.choose ((n : ℤ) - 1 - (i : ℤ)) (n - 1) : ℤ) : ℝ) := fun i ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
      congr 1
      exact Finset.sum_congr rfl fun v _ ↦ hterm0 i v
    rw [Finset.sum_congr rfl fun i _ ↦ houter0 i, Finset.sum_eq_single 0]
    · simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero]
      rw [Finset.sum_eq_single 0]
      · have h00 : Combinatorics.subsetWeightCount c 0 0 = 1 := by
          rw [Combinatorics.subsetWeightCount_def]
          have hfilt :
              (((Finset.univ : Finset (Fin n)).powersetCard 0).filter
                fun I ↦ ∑ j ∈ I, c j = 0) = {∅} := by
            ext I
            simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
              Finset.card_eq_zero, Finset.mem_singleton]
            exact ⟨And.left, fun h ↦ ⟨h, by simp [h]⟩⟩
          rw [hfilt, Finset.card_singleton]
        rw [h00, show (n : ℤ) - 1 = (((n - 1 : ℕ) : ℤ)) by omega, Ring.choose_natCast,
          Nat.choose_self]
        simp
      · intro v _ hv0
        have h0v : Combinatorics.subsetWeightCount c 0 v = 0 := by
          rw [Combinatorics.subsetWeightCount_def, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro I hI hsum
          have hcard := (Finset.mem_powersetCard.mp hI).2
          rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty] at hsum
          exact hv0 hsum.symm
        simp [h0v]
      · exact fun h ↦ absurd (Finset.mem_range.mpr hk) h
    · intro i _ hi0
      suffices hinner : (∑ v ∈ Finset.range k,
          (Combinatorics.subsetWeightCount c i v : ℝ) *
            ((Ring.choose ((n : ℤ) - 1 - (i : ℤ)) (n - 1) : ℤ) : ℝ)) = 0 by
        rw [hinner, mul_zero]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      by_cases hcnt : Combinatorics.subsetWeightCount c i v = 0
      · simp [hcnt]
      · obtain ⟨I, hI⟩ := Finset.card_ne_zero.mp
          (Combinatorics.subsetWeightCount_def c i v ▸ hcnt)
        obtain ⟨hIcard, hIsum⟩ := Finset.mem_filter.mp hI
        have hI_card : I.card = i := (Finset.mem_powersetCard.mp hIcard).2
        have hvk : v < k := Finset.mem_range.mp hv
        have hne_univ : I ≠ Finset.univ := fun huniv ↦ by rw [huniv] at hIsum; omega
        have hi_lt : i < n := by
          have hlt := Finset.card_lt_card
            (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ I, hne_univ⟩)
          rwa [hI_card, Finset.card_fin] at hlt
        rw [show (n : ℤ) - 1 - (i : ℤ) = (((n - 1 - i : ℕ) : ℤ)) by omega,
          Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
        simp
    · exact fun h ↦ absurd (Finset.mem_range.mpr hk) h
  · have hehr := congr_arg (Int.cast (R := ℝ))
      (ehrCount_prismSlice_eq_sum_choose hn hk hc ht)
    rw [Int.cast_natCast] at hehr
    rw [hehr, prismSliceEhrPoly_def k hn c, Polynomial.eval_finsetSum]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_choosePoly_nat]
    by_cases hi : i ≤ n
    · have hvk : v < k := Finset.mem_range.mp hv
      have huv : 1 ≤ (k - v) * t := Nat.mul_pos (by omega) ht
      have harg : (((k - v : ℕ) : ℤ) * (t : ℤ) + ((n : ℤ) - 1 - (i : ℤ))) =
          ((((k - v) * t + (n - 1) - i : ℕ) : ℤ)) := by omega
      rw [harg, Ring.choose_natCast, Int.cast_natCast, mul_comm]
    · rw [Combinatorics.subsetWeightCount_eq_zero_of_gt c (by omega)]; simp

private lemma prod_scaled_sub_eq_sum_elemSymmInterval (d u : ℕ) (s : ℤ) :
    ∏ r ∈ Finset.range d,
        (Polynomial.C (u : ℝ) * Polynomial.X + Polynomial.C ((s - (r : ℤ) : ℤ) : ℝ)) =
      ∑ m ∈ Finset.range (d + 1),
        Polynomial.C
          (((u : ℤ) ^ m * Combinatorics.elemSymmInterval (d - m) (s - (d : ℤ) + 1) s : ℤ) : ℝ) *
          (Polynomial.X : ℝ[X]) ^ m := by
  let a : ℤ := s - (d : ℤ) + 1
  have hcomp := congr_arg (fun q : ℝ[X] ↦ q.comp (Polynomial.C (u : ℝ) * Polynomial.X))
    (Combinatorics.prod_X_add_int_eq_sum_elemSymmInterval ℝ d a)
  simp only [Polynomial.prod_comp, Polynomial.sum_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.X_comp, Polynomial.C_comp, Polynomial.pow_comp] at hcomp
  have hlhs :
      (∏ r ∈ Finset.range d,
        (Polynomial.C (u : ℝ) * Polynomial.X + Polynomial.C ((s - (r : ℤ) : ℤ) : ℝ))) =
      ∏ j ∈ Finset.range d,
        (Polynomial.C (u : ℝ) * Polynomial.X + Polynomial.C ((a + (j : ℤ) : ℤ) : ℝ)) := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rw [← Finset.prod_range_reflect
        (fun j : ℕ ↦ Polynomial.C (u : ℝ) * Polynomial.X + Polynomial.C ((a + (j : ℤ) : ℤ) : ℝ))
        d]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrd : r < d := Finset.mem_range.mp hr
      congr 2
      have harg : (a + ((d - 1 - r : ℕ) : ℤ)) = s - (r : ℤ) := by dsimp only [a]; omega
      exact_mod_cast harg.symm
  rw [hlhs, hcomp, show a + (d : ℤ) - 1 = s by dsimp only [a]; ring]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
  congr 2
  push_cast
  ring

/-- Scaled `m`-th coefficient formula for `LatticePolytope.prismSliceEhrPoly k n c` (`1 ≤ n`,
`m < n`) in terms of `Combinatorics.elemSymmInterval` and `Combinatorics.subsetWeightCount`. -/
theorem factorial_mul_coeff_prismSliceEhrPoly {k n m : ℕ} (hn : 1 ≤ n) (hm : m < n)
    (c : Fin n → ℕ) :
    ((n - 1).factorial : ℝ) * (prismSliceEhrPoly k n c).coeff m =
      ((∑ v ∈ Finset.range k, ((k - v : ℕ) : ℤ) ^ m *
          ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
            Combinatorics.elemSymmInterval (n - 1 - m) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) *
            (Combinatorics.subsetWeightCount c i v : ℤ) : ℤ) : ℝ) := by
  have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← Polynomial.coeff_C_mul, prismSliceEhrPoly_def k hn c, Finset.mul_sum,
    Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range k,
      (Polynomial.C ((n - 1).factorial : ℝ) *
        (Polynomial.C ((-1 : ℝ) ^ i) *
          ∑ v ∈ Finset.range k,
            Polynomial.C (Combinatorics.subsetWeightCount c i v : ℝ) *
              (Polynomial.C (((n - 1).factorial : ℝ)⁻¹) *
                ∏ r ∈ Finset.range (n - 1),
                  (Polynomial.C ((k - v : ℕ) : ℝ) * Polynomial.X +
                    Polynomial.C (((n : ℤ) - 1 - (i : ℤ) - (r : ℤ) : ℤ) : ℝ))))).coeff m =
      ∑ v ∈ Finset.range k,
        ((k - v : ℕ) : ℝ) ^ m *
          ((-1 : ℝ) ^ i *
            (Combinatorics.elemSymmInterval (n - 1 - m) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) :
              ℝ) *
            (Combinatorics.subsetWeightCount c i v : ℝ)) := fun i _ ↦ by
    rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [mul_left_comm (Polynomial.C ((n - 1).factorial : ℝ)),
      ← mul_assoc (Polynomial.C ((n - 1).factorial : ℝ)),
      ← Polynomial.C_mul, mul_inv_cancel₀ hfac_ne, map_one, one_mul,
      prod_scaled_sub_eq_sum_elemSymmInterval,
      show (n : ℤ) - 1 - (i : ℤ) - ((n - 1 : ℕ) : ℤ) + 1 = -(i : ℤ) + 1 by omega,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single m]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
      push_cast; ring
    · intro j _ hjm
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hjm), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.mul_sum]

/-- For `1 ≤ k ≤ n`, `LatticePolytope.prismSliceEhrPoly k n (fun _ ↦ 1)` is the Ehrhart
polynomial of the uniform matroid `Matroid.unif k n` (whose base polytope is the hypersimplex
`Matroid.hypersimplex (Fin n) k`). -/
theorem isEhrhartPoly_unif_prismSliceEhrPoly {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (_root_.Matroid.unif k n).IsEhrhartPoly (prismSliceEhrPoly k n (fun _ ↦ 1)) := by
  rw [_root_.Matroid.isEhrhartPoly_iff]
  intro t
  rw [_root_.Matroid.ehrhartCount_eq_ehrCount,
    _root_.Matroid.basePolytope_unif_eq_hypersimplex hkn,
    ← prismSlice_ones_eq_hypersimplex]
  exact eval_prismSliceEhrPoly_eq_ehrCount (by omega) hk (fun _ ↦ le_rfl) (by simpa using hkn) t

end LatticePolytope

namespace Combinatorics

private lemma poly_eq_of_eval_nat_eq {p q : ℝ[X]}
    (h : ∀ t : ℕ, p.eval (t : ℝ) = q.eval (t : ℝ)) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  let N : ℕ := (p - q).roots.card + 1
  let S : Finset ℝ := (Finset.range N).image (Nat.cast : ℕ → ℝ)
  have hsub_roots : S ⊆ (p - q).roots.toFinset := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h t, sub_self]
  have hcard_S : S.card = N := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hle : S.card ≤ (p - q).roots.card :=
    (Finset.card_le_card hsub_roots).trans (Multiset.toFinset_card_le _)
  omega

/-- Inclusion-exclusion formula counting `c`-compatible cycle-ordered weighted permutations of type
`(n, m + 1, k)` in terms of `Combinatorics.elemSymmInterval` and
`Combinatorics.subsetWeightCount`. -/
theorem card_compatible_cowp_eq_prismSlice_coeff {n m k : ℕ} {c : Fin n → ℕ}
    (hn : 1 ≤ n) (hk0 : 0 < k) (hc : ∀ i, 1 ≤ c i) (hm : m < n)
    (hbd : k < ∑ i : Fin n, c i ∨ 0 < m) :
    (#{x ∈ cowpOfTypeFinset n (m + 1) k | x.IsCompatible c} : ℤ) =
      ∑ v ∈ Finset.range k, ((k - v : ℕ) : ℤ) ^ m *
        ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          elemSymmInterval (n - 1 - m) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) *
          (subsetWeightCount c i v : ℤ) := by
  classical
  let S_sub : Finset (Finset (Fin n)) := Finset.univ.filter fun A ↦ ∑ j ∈ A, c j < k
  have hmaps_sub : ∀ A ∈ S_sub, (∑ j ∈ A, c j, #A) ∈ Finset.range k ×ˢ Finset.range k := by
    intro A hA
    have hv : ∑ j ∈ A, c j < k := (Finset.mem_filter.mp hA).2
    have hcard_le : #A ≤ ∑ j ∈ A, c j :=
      (by simp : #A = ∑ _j ∈ A, 1).trans_le (Finset.sum_le_sum fun j _ ↦ hc j)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hv, Finset.mem_range.mpr (by omega)⟩
  have hrhs_subsets :
      (∑ v ∈ Finset.range k, ((k - v : ℕ) : ℤ) ^ m *
        ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i *
          elemSymmInterval (n - 1 - m) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) *
          (subsetWeightCount c i v : ℤ)) =
      ∑ A ∈ S_sub,
        (-1 : ℤ) ^ #A * ((k - ∑ j ∈ A, c j : ℕ) : ℤ) ^ m *
          elemSymmInterval (n - 1 - m) (1 - (#A : ℤ)) ((n : ℤ) - (#A : ℤ) - 1) := by
    symm
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_sub, Finset.sum_product]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvk : v < k := Finset.mem_range.mp hv
    have hfib : S_sub.filter (fun A ↦ (∑ j ∈ A, c j, #A) = (v, i)) =
        ((Finset.univ : Finset (Fin n)).powersetCard i).filter fun A ↦ ∑ j ∈ A, c j = v := by
      ext A
      simp only [S_sub, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
        Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ hvk, h2, h1⟩⟩
    have hcongr :
        (∑ A ∈ S_sub with (∑ j ∈ A, c j, #A) = (v, i),
          (-1 : ℤ) ^ #A * ((k - ∑ j ∈ A, c j : ℕ) : ℤ) ^ m *
            elemSymmInterval (n - 1 - m) (1 - (#A : ℤ)) ((n : ℤ) - (#A : ℤ) - 1)) =
        ∑ _A ∈ ((Finset.univ : Finset (Fin n)).powersetCard i).filter
            (fun A ↦ ∑ j ∈ A, c j = v),
          (-1 : ℤ) ^ i * ((k - v : ℕ) : ℤ) ^ m *
            elemSymmInterval (n - 1 - m) (1 - (i : ℤ)) ((n : ℤ) - (i : ℤ) - 1) := by
      refine Finset.sum_congr hfib fun A hA ↦ ?_
      obtain ⟨hcard, hsum⟩ := Finset.mem_filter.mp hA
      rw [(Finset.mem_powersetCard.mp hcard).2, hsum]
    rw [hcongr, Finset.sum_const, ← subsetWeightCount_def, nsmul_eq_mul,
      show elemSymmInterval (n - 1 - m) (1 - (i : ℤ)) ((n : ℤ) - (i : ℤ) - 1) =
        elemSymmInterval (n - 1 - m) (-(i : ℤ) + 1) ((n : ℤ) - 1 - (i : ℤ)) by
        congr 1 <;> ring]
    ring
  rw [hrhs_subsets]
  have hterm_eq : ∀ A ∈ S_sub,
      (-1 : ℤ) ^ #A * ((k - ∑ j ∈ A, c j : ℕ) : ℤ) ^ m *
        elemSymmInterval (n - 1 - m) (1 - (#A : ℤ)) ((n : ℤ) - (#A : ℤ) - 1) =
      ∑ x ∈ cowpOfTypeFinset n (m + 1) k with
          (∀ C ∈ permCycles x.perm, C ⊆ A ∨ Disjoint C A) ∧
          (∀ C ∈ permCycles x.perm, C ⊆ A → ∑ j ∈ C, c j ≤ x.weight C),
        (-1 : ℤ) ^ #{C ∈ permCycles x.perm | C ⊆ A} := fun A hA ↦
    signed_elemSymmInterval_eq_sum_cowp_subset hm c A (Finset.mem_filter.mp hA).2.le
  rw [Finset.sum_congr rfl hterm_eq]
  have hsum_filt :
      (∑ A ∈ S_sub,
        ∑ x ∈ cowpOfTypeFinset n (m + 1) k with
            (∀ C ∈ permCycles x.perm, C ⊆ A ∨ Disjoint C A) ∧
            (∀ C ∈ permCycles x.perm, C ⊆ A → ∑ j ∈ C, c j ≤ x.weight C),
          (-1 : ℤ) ^ #{C ∈ permCycles x.perm | C ⊆ A}) =
      ∑ A : Finset (Fin n),
        ∑ x ∈ cowpOfTypeFinset n (m + 1) k,
          if ∑ j ∈ A, c j < k ∧
              (∀ C ∈ permCycles x.perm, C ⊆ A ∨ Disjoint C A) ∧
              (∀ C ∈ permCycles x.perm, C ⊆ A → ∑ j ∈ C, c j ≤ x.weight C) then
            (-1 : ℤ) ^ #{C ∈ permCycles x.perm | C ⊆ A}
          else 0 := by
    simp_rw [S_sub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hAk : ∑ j ∈ A, c j < k <;> simp [hAk]
  rw [hsum_filt, Finset.sum_comm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  let I : Finset (Finset (Fin n)) :=
    (permCycles x.perm).filter fun C ↦ ∑ j ∈ C, c j ≤ x.weight C
  have hbij_A : ∀ A : Finset (Fin n),
      (∑ j ∈ A, c j < k ∧
        (∀ C ∈ permCycles x.perm, C ⊆ A ∨ Disjoint C A) ∧
        (∀ C ∈ permCycles x.perm, C ⊆ A → ∑ j ∈ C, c j ≤ x.weight C)) ↔
      ∃ J ∈ I.powerset, J.biUnion id = A := fun A ↦ by
    constructor
    · rintro ⟨_, hpart, hw⟩
      refine ⟨(permCycles x.perm).filter (· ⊆ A), Finset.mem_powerset.mpr fun C hC ↦ ?_, ?_⟩
      · obtain ⟨hC_cyc, hCA⟩ := Finset.mem_filter.mp hC
        exact Finset.mem_filter.mpr ⟨hC_cyc, hw C hC_cyc hCA⟩
      · ext y; simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
        refine ⟨by rintro ⟨C, ⟨_, hCA⟩, hy⟩; exact hCA hy, fun hyA ↦ ?_⟩
        refine ⟨permCycleOfElem x.perm y, ⟨permCycleOfElem_mem_permCycles x.perm y, ?_⟩,
          self_mem_permCycleOfElem x.perm y⟩
        rcases hpart _ (permCycleOfElem_mem_permCycles x.perm y) with hsub | hdisj
        · exact hsub
        · exact absurd hyA (Finset.disjoint_left.mp hdisj (self_mem_permCycleOfElem x.perm y))
    · rintro ⟨J, hJ, rfl⟩
      have hJ_sub : J ⊆ I := Finset.mem_powerset.mp hJ
      have hJ_cyc : ∀ C ∈ J, C ∈ permCycles x.perm ∧ ∑ j ∈ C, c j ≤ x.weight C := fun C hC ↦
        Finset.mem_filter.mp (hJ_sub hC)
      have hp : (J : Set (Finset (Fin n))).PairwiseDisjoint id :=
        fun _ hC₁ _ hC₂ hne ↦
          disjoint_of_mem_permCycles (hJ_cyc _ hC₁).1 (hJ_cyc _ hC₂).1 hne
      have hsum_lt : ∑ j ∈ J.biUnion id, c j < k := by
        rw [Finset.sum_biUnion hp]
        have hsum_le : ∑ C ∈ J, ∑ j ∈ C, c j ≤ ∑ C ∈ J, x.weight C :=
          Finset.sum_le_sum fun C hC ↦ (hJ_cyc C hC).2
        have hw_le : ∑ C ∈ J, x.weight C ≤ x.totalWeight := by
          rw [CycleOrderedWeightedPerm.totalWeight_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun C hC ↦ (hJ_cyc C hC).1)
            (fun _ _ _ ↦ Nat.zero_le _)
        obtain ⟨hcyc, htot⟩ := mem_cowpOfTypeFinset_iff.mp hx
        have hpos : 0 < #(permCycles x.perm) := by omega
        rcases eq_or_ne m 0 with rfl | hm0
        · have hk_lt : k < ∑ i : Fin n, c i := hbd.resolve_right (by omega)
          have hJ_empty : J = ∅ := by
            by_contra hne
            obtain ⟨C, hCJ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            have hcard_one : #(permCycles x.perm) = 1 := by omega
            obtain ⟨C₀, hC₀⟩ := Finset.card_eq_one.mp hcard_one
            have hbu := biUnion_permCycles x.perm
            simp only [hC₀, Finset.singleton_biUnion, id_eq] at hbu
            have hCC₀ : C = C₀ := Finset.mem_singleton.mp (hC₀ ▸ (hJ_cyc C hCJ).1)
            have hCw_le : x.weight C ≤ x.totalWeight := by
              rw [CycleOrderedWeightedPerm.totalWeight_def]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hJ_cyc C hCJ).1
            have hCle := (hJ_cyc C hCJ).2
            rw [hCC₀, hbu] at hCle hCw_le
            omega
          simp [hJ_empty, hk0]
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          let u : Fin #(permCycles x.perm) := ⟨m - 1, by omega⟩
          have hu_val : (u : ℕ) = m - 1 := rfl
          have hu_succ : (⟨(u : ℕ) + 1, by omega⟩ : Fin #(permCycles x.perm)) =
              ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
            Fin.ext (by dsimp only; omega)
          have hlast_c :
              x.orderedCycle ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
                permCycleOfElem x.perm ⟨0, by omega⟩ :=
            x.orderedCycle_last_eq_permCycleOfElem_zero (by omega) hpos
          have hmin_last : x.orderedCycleMin
              ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ = ⟨0, by omega⟩ := by
            rw [← x.min'_orderedCycle]
            have hzero_mem : (⟨0, by omega⟩ : Fin n) ∈
                x.orderedCycle ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
              rw [hlast_c]; exact self_mem_permCycleOfElem x.perm _
            exact le_antisymm (Finset.min'_le _ _ hzero_mem) (Fin.le_def.mpr (Nat.zero_le _))
          have hmin_ne : x.orderedCycleMin u ≠ ⟨0, by omega⟩ := by
            intro heq
            have hC_eq : x.orderedCycle u =
                x.orderedCycle ⟨#(permCycles x.perm) - 1, Nat.sub_lt hpos Nat.one_pos⟩ := by
              rw [hlast_c]
              exact eq_permCycleOfElem_of_mem (x.orderedCycle_mem_permCycles u)
                (heq ▸ x.min'_orderedCycle u ▸ Finset.min'_mem _ _)
            have hu_eq := x.orderedCycle_injective hC_eq
            have := congr_arg Fin.val hu_eq; dsimp only [u] at this; omega
          have hdes_at : x.orderPerm.IsDescentAt u := by
            rw [x.isDescentAt_orderPerm_iff]
            refine ⟨by omega, ?_⟩
            rw [hu_succ, hmin_last]
            exact Nat.pos_of_ne_zero fun h0 ↦ hmin_ne (Fin.ext h0)
          have hdes_pos : 1 ≤ x.descentCount := by
            rw [CycleOrderedWeightedPerm.descentCount_def, Equiv.Perm.descentCount_def,
              Equiv.Perm.descentSet_def]
            refine Finset.card_pos.mpr ⟨u, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hdes_at
          have hid_eq : ∑ C ∈ J, ∑ j ∈ id C, c j = ∑ C ∈ J, ∑ j ∈ C, c j := rfl
          omega
      refine ⟨hsum_lt, fun C hC ↦ ?_, fun C hC hCA ↦ ?_⟩
      · by_cases hCJ : C ∈ J
        · left; exact Finset.subset_biUnion_of_mem id hCJ
        · right; refine Finset.disjoint_left.mpr fun y hy hyU ↦ ?_
          obtain ⟨C', hC'J, hyC'⟩ := Finset.mem_biUnion.mp hyU
          exact Finset.disjoint_left.mp
            (disjoint_of_mem_permCycles hC (hJ_cyc C' hC'J).1 (fun hCC' ↦ hCJ (hCC' ▸ hC'J)))
            hy hyC'
      · by_cases hCJ : C ∈ J
        · exact (hJ_cyc C hCJ).2
        · obtain ⟨y, hy⟩ := nonempty_of_mem_permCycles hC
          obtain ⟨C', hC'J, hyC'⟩ := Finset.mem_biUnion.mp (hCA hy)
          exact absurd ((eq_permCycleOfElem_of_mem hC hy).trans
            (eq_permCycleOfElem_of_mem (hJ_cyc C' hC'J).1 hyC').symm)
            (fun hCC' ↦ hCJ (hCC' ▸ hC'J))
  have hsum_J :
      (∑ A : Finset (Fin n),
        if ∑ j ∈ A, c j < k ∧
            (∀ C ∈ permCycles x.perm, C ⊆ A ∨ Disjoint C A) ∧
            (∀ C ∈ permCycles x.perm, C ⊆ A → ∑ j ∈ C, c j ≤ x.weight C) then
          (-1 : ℤ) ^ #{C ∈ permCycles x.perm | C ⊆ A}
        else 0) =
      ∑ J ∈ I.powerset, (-1 : ℤ) ^ #J := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun A ↦ (permCycles x.perm).filter (· ⊆ A)) (fun J ↦ J.biUnion id)
      ?_ ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨_, hpart, hw⟩ := (Finset.mem_filter.mp hA).2
      exact Finset.mem_powerset.mpr fun C hC ↦ by
        obtain ⟨hC_cyc, hCA⟩ := Finset.mem_filter.mp hC
        exact Finset.mem_filter.mpr ⟨hC_cyc, hw C hC_cyc hCA⟩
    · intro J hJ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbij_A (J.biUnion id)).mpr ⟨J, hJ, rfl⟩⟩
    · intro A hA
      obtain ⟨_, hpart, _⟩ := (Finset.mem_filter.mp hA).2
      ext y; simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
      refine ⟨by rintro ⟨C, ⟨_, hCA⟩, hy⟩; exact hCA hy, fun hyA ↦ ?_⟩
      refine ⟨permCycleOfElem x.perm y, ⟨permCycleOfElem_mem_permCycles x.perm y, ?_⟩,
        self_mem_permCycleOfElem x.perm y⟩
      rcases hpart _ (permCycleOfElem_mem_permCycles x.perm y) with hsub | hdisj
      · exact hsub
      · exact absurd hyA (Finset.disjoint_left.mp hdisj (self_mem_permCycleOfElem x.perm y))
    · intro J hJ
      have hJ_sub : J ⊆ I := Finset.mem_powerset.mp hJ
      have hJ_cyc : ∀ C ∈ J, C ∈ permCycles x.perm := fun C hC ↦
        (Finset.mem_filter.mp (hJ_sub hC)).1
      ext C; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hC_cyc, hCU⟩ ↦ ?_,
        fun hCJ ↦ ⟨hJ_cyc C hCJ, Finset.subset_biUnion_of_mem id hCJ⟩⟩
      by_contra hCJ
      obtain ⟨y, hy⟩ := nonempty_of_mem_permCycles hC_cyc
      obtain ⟨C', hC'J, hyC'⟩ := Finset.mem_biUnion.mp (hCU hy)
      exact absurd ((eq_permCycleOfElem_of_mem hC_cyc hy).trans
        (eq_permCycleOfElem_of_mem (hJ_cyc C' hC'J) hyC').symm)
        (fun hCC' ↦ hCJ (hCC' ▸ hC'J))
    · intro A _; rfl
  rw [hsum_J]
  by_cases hI : I = ∅
  · simp only [hI, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero]
    split
    · rfl
    · rename_i hnot
      exfalso; apply hnot
      rw [CycleOrderedWeightedPerm.isCompatible_iff]
      intro C hC
      by_contra hlt
      have hmem : C ∈ I := Finset.mem_filter.mpr ⟨hC, Nat.not_lt.mp hlt⟩
      rw [hI] at hmem; exact Finset.notMem_empty C hmem
  · have halt : (∑ J ∈ I.powerset, (-1 : ℤ) ^ #J) = 0 := by
      simpa using (Finset.sum_powerset_neg_one_pow_card_of_nonempty
        (Finset.nonempty_iff_ne_empty.mpr hI))
    rw [halt]
    split
    · rename_i hcomp
      exfalso
      obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hI
      obtain ⟨hC_cyc, hCw⟩ := Finset.mem_filter.mp hC
      rw [CycleOrderedWeightedPerm.isCompatible_iff] at hcomp
      exact Nat.not_lt.mpr hCw (hcomp C hC_cyc)
    · rfl

/-- Combinatorial interpretation of the Ehrhart polynomial coefficients of the prism slice
`LatticePolytope.prismSlice k c`: if `p : ℝ[X]` agrees with
`LatticePolytope.ehrCount (LatticePolytope.prismSlice k c)` at all `t : ℕ`, then
`((n - 1).factorial : ℝ) * p.coeff m` equals the number of `c`-compatible cycle-ordered weighted
permutations of type `(n, m + 1, k)`. -/
theorem factorial_mul_coeff_prismSlice_eq_card_compatible_cowp {n m k : ℕ} {c : Fin n → ℕ}
    {p : ℝ[X]} (hn : 1 ≤ n) (hk0 : 0 < k) (hc : ∀ i, 1 ≤ c i)
    (hk_le : k ≤ ∑ i : Fin n, c i) (hm : m < n) (hbd : k < ∑ i : Fin n, c i ∨ 0 < m)
    (hp : ∀ t : ℕ, p.eval (t : ℝ) =
      (_root_.LatticePolytope.ehrCount (LatticePolytope.prismSlice k c) t : ℝ)) :
    ((n - 1).factorial : ℝ) * p.coeff m =
      (#{x ∈ cowpOfTypeFinset n (m + 1) k | x.IsCompatible c} : ℝ) := by
  have hp_eq : p = LatticePolytope.prismSliceEhrPoly k n c :=
    poly_eq_of_eval_nat_eq fun t ↦
      (hp t).trans (LatticePolytope.eval_prismSliceEhrPoly_eq_ehrCount hn hk0 hc hk_le t).symm
  rw [hp_eq, LatticePolytope.factorial_mul_coeff_prismSliceEhrPoly hn hm c,
    ← card_compatible_cowp_eq_prismSlice_coeff hn hk0 hc hm hbd, Int.cast_natCast]

/-- Combinatorial interpretation of the Ehrhart polynomial coefficients of the hypersimplex
$\Delta_{k, n} = (\mathrm{Matroid.unif}\ k\ n).\mathrm{basePolytope}$: for `0 < k < n` and
`m < n`, if `p : ℝ[X]` is the Ehrhart polynomial of `Matroid.unif k n`, then
`((n - 1).factorial : ℝ) * p.coeff m` equals the number of `(1, ..., 1)`-compatible cycle-ordered
weighted permutations of type `(n, m + 1, k)`. -/
theorem factorial_mul_coeff_hypersimplex_eq_card_compatible_cowp {n m k : ℕ} {p : ℝ[X]}
    (hk0 : 0 < k) (hkn : k < n) (hm : m < n)
    (hp : (_root_.Matroid.unif k n).IsEhrhartPoly p) :
    ((n - 1).factorial : ℝ) * p.coeff m =
      (#{x ∈ cowpOfTypeFinset n (m + 1) k | x.IsCompatible (fun _ ↦ 1)} : ℝ) :=
  factorial_mul_coeff_prismSlice_eq_card_compatible_cowp (c := fun _ ↦ 1) (by omega) hk0
    (fun _ ↦ le_rfl) (by simpa using hkn.le) hm (Or.inl (by simpa using hkn)) fun t ↦ by
      rw [(_root_.Matroid.isEhrhartPoly_iff.mp hp) t, _root_.Matroid.ehrhartCount_eq_ehrCount,
        _root_.Matroid.basePolytope_unif_eq_hypersimplex hkn.le,
        ← LatticePolytope.prismSlice_ones_eq_hypersimplex]

end Combinatorics

end Papers.arxiv_2303_04113
