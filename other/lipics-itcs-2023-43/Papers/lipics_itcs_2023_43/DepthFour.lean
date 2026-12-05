module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Dobrokhotova-Maikova, Alexander
   Kozachinskiy, and Vladimir Podolskii, "Constant-Depth Sorting Networks", lipics-itcs-2023-43,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.43. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_43.ColumnSort
public import Papers.lipics_itcs_2023_43.SecondCubes
import Mathlib.Tactic.FinCases

/-!
# Depth-4 Sorting Networks: Tight `Θ(n^(2/3))` Arity Bound (Theorem 11)

This module proves Theorem 11 of "Constant-Depth Sorting Networks" (Dobrokhotova-Maikova,
Kozachinskiy, and Podolskii; LIPIcs ITCS 2023): for every `n`, the minimum arity of a depth-4
sorting network on `n` wires is `Θ(n ^ (2 / 3))`.

* **Lower bound (`depth_four_lower_bound`)**: Using `joinFirstLayer`, `secondCubes_lemma_twelve`,
  `secondCubes_greedy`, and `lastLayerArity_ge_of_growingBranch`, any sorting network of depth 4 on
  `n` wires has arity at least `(1 / 10 ^ 8) * n ^ (2 / 3)`.
* **Upper bound (`depth_four_upper_bound`)**: Re-exports the `8 * n ^ (2 / 3)` ColumnSort
  construction from `exists_sorts_depth_four`.
* **Combined theorem (`theorem_11_depth_four`)**: Both bounds together.
-/

public section

namespace Papers.lipics_itcs_2023_43

section DepthFourLowerBound

private lemma rank_in_sort_aux {n : ℕ} (I : Finset (Fin n)) {k : ℕ}
    (hk : k < (I.sort (· ≤ ·)).length) :
    (I.filter (· < (I.sort (· ≤ ·))[k]'hk)).card = k := by
  have hle_sort : (I.sort (· ≤ ·)).SortedLE := (I.pairwise_sort (· ≤ ·)).sortedLE
  have hlt_sort : (I.sort (· ≤ ·)).SortedLT :=
    hle_sort.sortedLT_of_nodup (I.sort_nodup (· ≤ ·))
  set c := (I.sort (· ≤ ·))[k]'hk
  have hsub : I.filter (· < c) = ((I.sort (· ≤ ·)).take k).toFinset := by
    ext j
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨hjI, hjlt⟩
      obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hjI)
      have hrk : r < k := by
        by_contra hnot
        have hle : (I.sort (· ≤ ·))[k]'hk ≤ (I.sort (· ≤ ·))[r]'hr :=
          hle_sort.monotone_get (Fin.mk_le_mk.mpr (not_lt.mp hnot))
        rw [hreq] at hle
        exact not_le.mpr hjlt hle
      exact ⟨r, lt_min hrk hr, hreq⟩
    · rintro ⟨r, hrlt, hreq⟩
      have hr : r < (I.sort (· ≤ ·)).length := lt_of_lt_of_le hrlt (min_le_right _ _)
      refine ⟨?_, ?_⟩
      · rw [← hreq]
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hr)
      · rw [← hreq]
        exact hlt_sort.strictMono_get (Fin.mk_lt_mk.mpr (lt_of_lt_of_le hrlt (min_le_left _ _)))
  rw [hsub, List.toFinset_card_of_nodup (I.sort_nodup (· ≤ ·)).take,
    List.length_take_of_le hk.le]

private lemma mem_take_sort_iff_applyLayer_false {n : ℕ} (P : ComparatorLayer n)
    (b : Fin n → Bool) {I : Finset (Fin n)} (hI : I ∈ P.parts) (w : Fin n) :
    w ∈ (I.sort (· ≤ ·)).take (I.filter fun u => b u = false).card ↔
      w ∈ I ∧ applyLayer P b w = false := by
  set z := (I.filter fun u => b u = false).card
  constructor
  · intro hw
    rw [List.mem_take_iff_getElem] at hw
    obtain ⟨k, hkz, hk_eq⟩ := hw
    have hk_len : k < (I.sort (· ≤ ·)).length := lt_of_lt_of_le hkz (min_le_right _ _)
    have hk_z : k < z := lt_of_lt_of_le hkz (min_le_left _ _)
    have hwI : w ∈ I := by
      rw [← hk_eq]
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk_len)
    refine ⟨hwI, ?_⟩
    rw [applyLayer_bool_eq_false_iff P b hI hwI, ← hk_eq, rank_in_sort_aux I hk_len]
    exact hk_z
  · rintro ⟨hwI, hbw⟩
    rw [applyLayer_bool_eq_false_iff P b hI hwI] at hbw
    obtain ⟨k, hk_len, hk_eq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hwI)
    have hk_rank : k = (I.filter (· < w)).card := by
      rw [← hk_eq, rank_in_sort_aux I hk_len]
    have hkz : k < min z (I.sort (· ≤ ·)).length := lt_min (hk_rank ▸ hbw) hk_len
    exact List.mem_take_iff_getElem.mpr ⟨k, hkz, hk_eq⟩

private lemma list_count_map_eq_countP {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → β) (y : β) :
    (l.map f).count y = l.countP (fun x => decide (f x = y)) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.count_cons, List.countP_cons, beq_iff_eq, ih]
    by_cases h : f a = y <;> simp [h]

private lemma countP_take_sort_eq_filter_card {n : ℕ} (P : ComparatorLayer n)
    (b : Fin n → Bool) {I : Finset (Fin n)} (hI : I ∈ P.parts) (p : Fin n → Bool) :
    ((I.sort (· ≤ ·)).take (I.filter fun u => b u = false).card).countP p =
      (I.filter fun w => applyLayer P b w = false ∧ p w = true).card := by
  set L := (I.sort (· ≤ ·)).take (I.filter fun u => b u = false).card
  have hnd : L.Nodup := (I.sort_nodup (· ≤ ·)).take
  have hnd_flt : (L.filter p).Nodup := hnd.filter p
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd_flt]
  congr 1
  ext w
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨hwL, hpw⟩
    obtain ⟨hwI, hbw⟩ := (mem_take_sort_iff_applyLayer_false P b hI w).mp hwL
    exact ⟨hwI, hbw, hpw⟩
  · rintro ⟨hwI, hbw, hpw⟩
    exact ⟨(mem_take_sort_iff_applyLayer_false P b hI w).mpr ⟨hwI, hbw⟩, hpw⟩

private lemma exp_bound_aux {a n m s : ℕ} (hs : 10 ^ 4 ≤ s) (hm0 : 0 < m) (hm : m < 102 * s)
    (han : a ≤ n) (hns : n < (s + 1) ^ 3) :
    (a : ℝ) * Real.exp (-2 * (s : ℝ) ^ 2 / (m : ℝ)) < 1 := by
  set E : ℝ := 2 * (s : ℝ) ^ 2 / (m : ℝ)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hm_lt_real : (m : ℝ) < 102 * (s : ℝ) := by exact_mod_cast hm
  have hE_ge : (s : ℝ) / 51 ≤ E := by
    dsimp [E]
    rw [div_le_div_iff₀ (by norm_num) hm_pos]
    nlinarith
  have hE10_ge : (s : ℝ) / 510 ≤ E / 10 := by linarith
  have hE10_pos : 0 < E / 10 := by
    have : (0 : ℝ) < (s : ℝ) / 510 := by positivity
    linarith
  have hexp_10 : (E / 10) ^ 10 < Real.exp E := by
    have h2 : E / 10 + 1 ≤ Real.exp (E / 10) := Real.add_one_le_exp (E / 10)
    have h1 : E / 10 < Real.exp (E / 10) := by linarith
    have h3 : (E / 10) ^ 10 < (Real.exp (E / 10)) ^ 10 :=
      pow_lt_pow_left₀ h1 hE10_pos.le (by decide)
    have h4 : (Real.exp (E / 10)) ^ 10 = Real.exp E := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    linarith
  have hs1_nat : (s + 1) ^ 3 ≤ 2 * s ^ 3 := by
    have : s ^ 3 ≥ 10000 * s ^ 2 := by nlinarith
    nlinarith
  have hs7_nat : 2 * 510 ^ 10 ≤ s ^ 7 := by
    have h1 : (10 ^ 4) ^ 7 ≤ s ^ 7 := Nat.pow_le_pow_left hs 7
    have h2 : 2 * 510 ^ 10 ≤ (10 ^ 4) ^ 7 := by norm_num
    exact h2.trans h1
  have hpow_cmp : ((s : ℝ) + 1) ^ 3 ≤ ((s : ℝ) / 510) ^ 10 := by
    have hs1_le : ((s : ℝ) + 1) ^ 3 ≤ 2 * (s : ℝ) ^ 3 := by exact_mod_cast hs1_nat
    have hs7_real : (2 : ℝ) * (510 : ℝ) ^ 10 ≤ (s : ℝ) ^ 7 := by exact_mod_cast hs7_nat
    have h2 : 2 * (s : ℝ) ^ 3 * (510 : ℝ) ^ 10 ≤ (s : ℝ) ^ 10 := by
      calc
        2 * (s : ℝ) ^ 3 * (510 : ℝ) ^ 10 = (s : ℝ) ^ 3 * (2 * (510 : ℝ) ^ 10) := by ring
        _ ≤ (s : ℝ) ^ 3 * (s : ℝ) ^ 7 := by gcongr
        _ = (s : ℝ) ^ 10 := by ring
    have h3 : 2 * (s : ℝ) ^ 3 ≤ ((s : ℝ) / 510) ^ 10 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact h2
    exact hs1_le.trans h3
  have ha_lt_exp : (a : ℝ) < Real.exp E := by
    have ha_le : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
    have hn_lt : (n : ℝ) < ((s : ℝ) + 1) ^ 3 := by exact_mod_cast hns
    have hpow_le : ((s : ℝ) / 510) ^ 10 ≤ (E / 10) ^ 10 :=
      pow_le_pow_left₀ (by positivity) hE10_ge 10
    exact (((ha_le.trans_lt hn_lt).trans_le hpow_cmp).trans_le hpow_le).trans hexp_10
  have hneg_eq : -2 * (s : ℝ) ^ 2 / (m : ℝ) = -E := by
    dsimp [E]
    ring
  rw [hneg_eq, Real.exp_neg]
  have hexp_pos : 0 < Real.exp E := Real.exp_pos E
  calc
    (a : ℝ) * (Real.exp E)⁻¹ < Real.exp E * (Real.exp E)⁻¹ := by
      gcongr
    _ = 1 := mul_inv_cancel₀ hexp_pos.ne'

private lemma K_ge_two_mul_t_aux {s t m : ℕ}
    (ht : 100 * t < (s + 1) ^ 2) (hm : 33 * s ≤ m) :
    2 * t ≤ (m / 2) * (s - 1) := by
  by_cases hs1 : s ≤ 1
  · have ht0 : t = 0 := by nlinarith
    omega
  · have hm2 : 16 * s ≤ m / 2 := by omega
    have hs2 : s ≤ 2 * (s - 1) := by omega
    have hprod1 : 8 * s ^ 2 ≤ (m / 2) * (s - 1) := by
      have hmul : (16 * s) * (s - 1) ≤ (m / 2) * (s - 1) := Nat.mul_le_mul_right _ hm2
      nlinarith
    nlinarith

private lemma sum_parts_card_eq_four {n : ℕ} (P : ComparatorLayer n) :
    ∑ I ∈ P.parts, I.card = n := by
  have huniv : (Finset.univ : Finset (Fin n)) = P.parts.biUnion id := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
    exact P.exists_mem (Finset.mem_univ i)
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
  · exact hcard.symm
  · intro A hA B hB hAB
    exact P.disjoint hA hB hAB

private lemma parts_card_le_n {n : ℕ} (P : ComparatorLayer n) : P.parts.card ≤ n := by
  calc
    P.parts.card = ∑ _I ∈ P.parts, 1 := by simp
    _ ≤ ∑ I ∈ P.parts, I.card := Finset.sum_le_sum fun I hI =>
        Finset.card_pos.mpr (P.nonempty_of_mem_parts hI)
    _ = n := sum_parts_card_eq_four P

private lemma depth_four_lower_bound_large {n : ℕ} (hn : 10 ^ 12 ≤ n)
    {N : SortingNetwork n 4} (hN : N.Sorts) :
    Nat.floor ((n : ℝ) ^ ((2 : ℝ) / 3) / 100) + 1 ≤ N.arity := by
  classical
  set t : ℕ := Nat.floor ((n : ℝ) ^ ((2 : ℝ) / 3) / 100)
  set s : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 3))
  let x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hx_nonneg : 0 ≤ x := by positivity
  have hx3 : x ^ 3 = (n : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hx2 : x ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp [x]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hx_ge : (10 ^ 4 : ℝ) ≤ x := by
    by_contra hlt
    have hlt' : x < 10 ^ 4 := not_le.mp hlt
    have h3 : x ^ 3 < (10 ^ 4 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt' hx_nonneg (by decide)
    have hn_real : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hs_le_x : (s : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hx_lt_s1 : x < (s : ℝ) + 1 := Nat.lt_floor_add_one x
  have hs_ge : 10 ^ 4 ≤ s := Nat.le_floor (by exact_mod_cast hx_ge)
  have hs3_le_n : s ^ 3 ≤ n := by
    have h1 : (s : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le_x 3
    rw [hx3] at h1
    exact_mod_cast h1
  have hn_lt_s1_3 : n < (s + 1) ^ 3 := by
    have h1 : x ^ 3 < ((s : ℝ) + 1) ^ 3 := pow_lt_pow_left₀ hx_lt_s1 hx_nonneg (by decide)
    rw [hx3] at h1
    exact_mod_cast h1
  have ht_le_x2 : (t : ℝ) ≤ x ^ 2 / 100 := by
    rw [hx2]
    exact Nat.floor_le (by positivity)
  have hx2_lt_t1 : x ^ 2 / 100 < (t : ℝ) + 1 := by
    rw [hx2]
    exact Nat.lt_floor_add_one _
  have ht_ge : 10 ^ 6 ≤ t := by
    refine Nat.le_floor ?_
    rw [← hx2]
    have h1 : (10 ^ 8 : ℝ) ≤ x ^ 2 := by
      have : (10 ^ 8 : ℝ) = (10 ^ 4 : ℝ) ^ 2 := by norm_num
      rw [this]
      exact pow_le_pow_left₀ (by positivity) hx_ge 2
    push_cast
    linarith
  have h100t_lt : 100 * t < (s + 1) ^ 2 := by
    have h1 : x ^ 2 < ((s : ℝ) + 1) ^ 2 := pow_lt_pow_left₀ hx_lt_s1 hx_nonneg (by decide)
    have h2 : (100 : ℝ) * (t : ℝ) < ((s : ℝ) + 1) ^ 2 := by linarith
    exact_mod_cast h2
  have hs2_lt_100t1 : s ^ 2 < 100 * (t + 1) := by
    have h1 : (s : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le_x 2
    have h2 : (s : ℝ) ^ 2 < 100 * ((t : ℝ) + 1) := by linarith
    exact_mod_cast h2
  have h3t_le_n : 3 * t ≤ n := by nlinarith
  by_contra hnot
  have hN_le : N.arity ≤ t := by omega
  have h0_le : layerArity (N.layers ⟨0, by decide⟩) ≤ t :=
    (N.layerArity_le_arity ⟨0, by decide⟩).trans hN_le
  obtain ⟨N', hN'_sorts, hN'_parts, hN'_rest⟩ :=
    joinFirstLayer (hd := (by decide : 1 ≤ 4)) (by omega : 0 < t) h3t_le_n hN h0_le
  set P₀' : ComparatorLayer n := N'.layers ⟨0, by decide⟩
  set P₁ : ComparatorLayer n := N'.layers ⟨1, by decide⟩
  set P₂ : ComparatorLayer n := N'.layers ⟨2, by decide⟩
  set P₃ : ComparatorLayer n := N'.layers ⟨3, by decide⟩
  have hP₁_eq : P₁ = N.layers ⟨1, by decide⟩ := hN'_rest ⟨1, by decide⟩ (by decide)
  have hP₂_eq : P₂ = N.layers ⟨2, by decide⟩ := hN'_rest ⟨2, by decide⟩ (by decide)
  have hP₃_eq : P₃ = N.layers ⟨3, by decide⟩ := hN'_rest ⟨3, by decide⟩ (by decide)
  have hP₁_arity : layerArity P₁ ≤ t := by
    rw [hP₁_eq]
    exact (N.layerArity_le_arity ⟨1, by decide⟩).trans hN_le
  have hP₂_arity : layerArity P₂ ≤ t := by
    rw [hP₂_eq]
    exact (N.layerArity_le_arity ⟨2, by decide⟩).trans hN_le
  set m : ℕ := P₀'.parts.card
  set a : ℕ := P₁.parts.card
  have hm_sum_lo : m * t ≤ n := by
    calc
      m * t = ∑ _I ∈ P₀'.parts, t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ I ∈ P₀'.parts, I.card := Finset.sum_le_sum fun I hI => (hN'_parts I hI).1
      _ = n := sum_parts_card_eq_four P₀'
  have hm_sum_hi : n ≤ m * (3 * t) := by
    calc
      n = ∑ I ∈ P₀'.parts, I.card := (sum_parts_card_eq_four P₀').symm
      _ ≤ ∑ _I ∈ P₀'.parts, (3 * t) := Finset.sum_le_sum fun I hI => (hN'_parts I hI).2
      _ = m * (3 * t) := by rw [Finset.sum_const, smul_eq_mul]
  have hm_ge : 33 * s ≤ m := by
    by_contra hlt
    have hm_lt : m ≤ 33 * s - 1 := by omega
    have h1 : m * (3 * t) ≤ (33 * s - 1) * (3 * t) := Nat.mul_le_mul_right _ hm_lt
    have h2 : 100 * (3 * t) < 3 * (s + 1) ^ 2 := by omega
    have h3 : 100 * n ≤ 100 * (m * (3 * t)) := Nat.mul_le_mul_left 100 hm_sum_hi
    nlinarith
  have hm_lt : m < 102 * s := by
    by_contra hge
    have hm_ge2 : 102 * s ≤ m := not_lt.mp hge
    have h1 : 100 * (102 * s * t) ≤ 100 * (m * t) := by nlinarith
    have h2 : 100 * (m * t) < 100 * (s + 1) ^ 3 := by omega
    have h3 : 101 * t ≥ 100 * (t + 1) := by omega
    nlinarith
  have hm0 : 0 < m := by omega
  have ha0 : 0 < a := by
    rw [Finset.card_pos]
    obtain ⟨J, hJ, _⟩ := P₁.exists_mem (Finset.mem_univ ⟨0, by omega⟩)
    exact ⟨J, hJ⟩
  have ha_le_n : a ≤ n := parts_card_le_n P₁
  let equiv₀ : Fin m ≃ P₀'.parts := (P₀'.parts.equivFin).symm
  let equiv₁ : Fin a ≃ P₁.parts := (P₁.parts.equivFin).symm
  let leftOf (y : Fin n → Bool) (j : Fin m) : List (Fin a) :=
    let I := (equiv₀ j).1
    (((I.sort (· ≤ ·)).take (I.filter fun w => y w = false).card).reverse).map fun w =>
      equiv₁.symm ⟨P₁.part w, P₁.part_mem.mpr (Finset.mem_univ w)⟩
  let rightOf (y : Fin n → Bool) (i : Fin a) : List (Finset (Fin n)) :=
    let J := (equiv₁ i).1
    let b₁ := N'.evalAt y ⟨1, by decide⟩
    (((J.sort (· ≤ ·)).take (J.filter fun w => b₁ w = false).card).reverse).map fun w =>
      P₂.part w
  let stateOf (y : Fin n → Bool) : SecondCubesState m a (Finset (Fin n)) :=
    ⟨leftOf y, rightOf y⟩
  have hb₁_eval : ∀ y : Fin n → Bool, N'.evalAt y ⟨1, by decide⟩ = applyLayer P₀' y := by
    intro y
    change N'.evalAt y (⟨0, by decide⟩ : Fin 4).succ = _
    rw [N'.evalAt_succ]
    simp [P₀']
  have hb₂_eval : ∀ y : Fin n → Bool,
      N'.evalAt y ⟨2, by decide⟩ = applyLayer P₁ (N'.evalAt y ⟨1, by decide⟩) := by
    intro y
    change N'.evalAt y (⟨1, by decide⟩ : Fin 4).succ = _
    rw [N'.evalAt_succ]
    simp [P₁]
  have hbal : ∀ (y : Fin n → Bool) (i : Fin a),
      (∑ j : Fin m, ((stateOf y).left j).count i) = ((stateOf y).right i).length := by
    intro y i
    set J := (equiv₁ i).1
    have hJ : J ∈ P₁.parts := (equiv₁ i).2
    have hcount_j : ∀ j : Fin m,
        ((stateOf y).left j).count i =
          ((equiv₀ j).1.filter fun w => N'.evalAt y ⟨1, by decide⟩ w = false ∧
            P₁.part w = J).card := by
      intro j
      set I := (equiv₀ j).1
      have hI : I ∈ P₀'.parts := (equiv₀ j).2
      change (((((I.sort (· ≤ ·)).take (I.filter fun w => y w = false).card).reverse).map fun w =>
        equiv₁.symm ⟨P₁.part w, P₁.part_mem.mpr (Finset.mem_univ w)⟩).count i) = _
      rw [list_count_map_eq_countP, List.countP_reverse]
      have hp_eq : (fun w => decide (equiv₁.symm ⟨P₁.part w, P₁.part_mem.mpr (Finset.mem_univ w)⟩ =
          i)) = (fun w => decide (P₁.part w = J)) := by
        funext w
        simp only [decide_eq_decide, Equiv.symm_apply_eq]
        exact Subtype.ext_iff
      rw [hp_eq, countP_take_sort_eq_filter_card P₀' y hI]
      simp only [decide_eq_true_eq, hb₁_eval]
    have hsum_eq : (∑ j : Fin m, ((stateOf y).left j).count i) =
        ∑ I ∈ P₀'.parts, (I.filter fun w =>
          N'.evalAt y ⟨1, by decide⟩ w = false ∧ P₁.part w = J).card := by
      rw [Finset.sum_congr rfl fun j _ => hcount_j j,
        ← Finset.sum_coe_sort P₀'.parts (fun I =>
          (I.filter fun w => N'.evalAt y ⟨1, by decide⟩ w = false ∧ P₁.part w = J).card)]
      exact Fintype.sum_equiv equiv₀ _ _ fun _ => rfl
    have hbiUnion : Finset.univ.filter (fun w => N'.evalAt y ⟨1, by decide⟩ w = false ∧
          P₁.part w = J) =
        P₀'.parts.biUnion (fun I => I.filter fun w =>
          N'.evalAt y ⟨1, by decide⟩ w = false ∧ P₁.part w = J) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hw
        obtain ⟨I, hI, hwI⟩ := P₀'.exists_mem (Finset.mem_univ w)
        exact ⟨I, hI, hwI, hw⟩
      · rintro ⟨_, _, _, hw⟩
        exact hw
    have hcard_sum : (Finset.univ.filter (fun w => N'.evalAt y ⟨1, by decide⟩ w = false ∧
          P₁.part w = J)).card =
        ∑ I ∈ P₀'.parts, (I.filter fun w =>
          N'.evalAt y ⟨1, by decide⟩ w = false ∧ P₁.part w = J).card := by
      rw [hbiUnion, Finset.card_biUnion]
      intro A hA B hB hAB
      exact Finset.disjoint_left.mpr fun w hwA hwB =>
        Finset.disjoint_left.mp (P₀'.disjoint hA hB hAB)
          (Finset.mem_filter.mp hwA).1 (Finset.mem_filter.mp hwB).1
    have hflt_J : Finset.univ.filter (fun w => N'.evalAt y ⟨1, by decide⟩ w = false ∧
          P₁.part w = J) =
        J.filter (fun w => N'.evalAt y ⟨1, by decide⟩ w = false) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hw_f, hw_part⟩
        exact ⟨hw_part ▸ P₁.mem_part (Finset.mem_univ w), hw_f⟩
      · rintro ⟨hwJ, hw_f⟩
        exact ⟨hw_f, P₁.part_eq_of_mem hJ hwJ⟩
    have hright_len : ((stateOf y).right i).length =
        (J.filter fun w => N'.evalAt y ⟨1, by decide⟩ w = false).card := by
      change ((((J.sort (· ≤ ·)).take (J.filter fun w =>
        N'.evalAt y ⟨1, by decide⟩ w = false).card).reverse).map fun w => P₂.part w).length = _
      rw [List.length_map, List.length_reverse, List.length_take, Finset.length_sort]
      exact min_eq_left (Finset.card_filter_le _ _)
    rw [hsum_eq, ← hcard_sum, hflt_J, hright_len]
  have hstep_realize : ∀ (y : Fin n → Bool) (j : Fin m), (stateOf y).left j ≠ [] →
      ∃ y' : Fin n → Bool, FlipAt y y' ∧ stateOf y' = popSecondCubes (stateOf y) j := by
    intro y j hne
    set I := (equiv₀ j).1
    have hI : I ∈ P₀'.parts := (equiv₀ j).2
    set z₀ := (I.filter fun w => y w = false).card
    have hz₀_pos : 0 < z₀ := by
      by_contra h0
      have hz0 : z₀ = 0 := by omega
      apply hne
      simp [stateOf, leftOf, I, show (I.filter fun w => y w = false).card = 0 from hz0]
    have hz₀_le : z₀ ≤ I.card := Finset.card_filter_le _ _
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hz₀_pos
    rw [Finset.mem_filter] at hw₀
    let y' := Function.update y w₀ true
    have hflip : FlipAt y y' := ⟨w₀, hw₀.2, rfl⟩
    have hlt_len : z₀ - 1 < (I.sort (· ≤ ·)).length := by
      rw [Finset.length_sort]
      omega
    set c₁ := (I.sort (· ≤ ·))[z₀ - 1]'hlt_len
    have hc₁I : c₁ ∈ I := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt_len)
    have hrank_c₁ : (I.filter (· < c₁)).card = z₀ - 1 := rank_in_sort_aux I hlt_len
    have hz'_I : (I.filter fun w => y' w = false).card = z₀ - 1 := by
      have hsub : I.filter (fun w => y w = false) = insert w₀ (I.filter fun w => y' w = false) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_insert, y']
        by_cases hr : r = w₀
        · subst hr; simp [hw₀.1, hw₀.2]
        · simp [hr]
      have hnot : w₀ ∉ I.filter (fun w => y' w = false) := by simp [y']
      have hce : z₀ = (I.filter fun w => y' w = false).card + 1 := by
        change (I.filter fun w => y w = false).card = _
        rw [hsub, Finset.card_insert_of_notMem hnot]
      omega
    have htake₀ : (I.sort (· ≤ ·)).take z₀ = (I.sort (· ≤ ·)).take (z₀ - 1) ++ [c₁] := by
      have hz1 : z₀ = (z₀ - 1) + 1 := by omega
      conv_lhs => rw [hz1]
      rw [List.take_add_one, List.getElem?_eq_getElem hlt_len]
      simp [c₁]
    set i₀ : Fin a := equiv₁.symm ⟨P₁.part c₁, P₁.part_mem.mpr (Finset.mem_univ c₁)⟩
    have hleft_eq : (stateOf y').left = (popSecondCubes (stateOf y) j).left := by
      funext j'
      dsimp only [stateOf]
      have htake_j : (leftOf y j).head? = some i₀ ∧
          leftOf y' j = (leftOf y j).tail := by
        dsimp only [leftOf]
        change ((((I.sort (· ≤ ·)).take z₀).reverse).map fun w =>
            equiv₁.symm ⟨P₁.part w, P₁.part_mem.mpr (Finset.mem_univ w)⟩).head? = some i₀ ∧
          (((I.sort (· ≤ ·)).take (I.filter fun w => y' w = false).card).reverse).map
            (fun w => equiv₁.symm ⟨P₁.part w, P₁.part_mem.mpr (Finset.mem_univ w)⟩) =
          ((((I.sort (· ≤ ·)).take z₀).reverse).map fun w =>
            equiv₁.symm ⟨P₁.part w, P₁.part_mem.mpr (Finset.mem_univ w)⟩).tail
        rw [hz'_I, htake₀, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.map_cons, List.head?_cons, List.tail_cons]
        exact ⟨rfl, rfl⟩
      cases hlj : leftOf y j with
      | nil => exact absurd hlj hne
      | cons i_hd rest =>
        have hi_eq : i_hd = i₀ := by
          have := htake_j.1
          rw [hlj, List.head?_cons, Option.some.injEq] at this
          exact this
        subst hi_eq
        rw [popSecondCubes_left_eq_of_cons (stateOf y) hlj]
        by_cases hj' : j' = j
        · subst hj'
          have htail := htake_j.2
          rw [hlj, List.tail_cons] at htail
          simpa using htail
        · simp only [hj', ↓reduceIte]
          set I' := (equiv₀ j').1
          have hI' : I' ∈ P₀'.parts := (equiv₀ j').2
          have hII' : I ≠ I' := fun h => hj' (equiv₀.injective (Subtype.ext h.symm))
          have hw₀_not : w₀ ∉ I' := fun h =>
            Finset.disjoint_left.mp (P₀'.disjoint hI hI' hII') hw₀.1 h
          have hflt : I'.filter (fun w => y' w = false) = I'.filter (fun w => y w = false) := by
            refine Finset.filter_congr fun r hr => ?_
            have hrw : r ≠ w₀ := fun h => hw₀_not (h ▸ hr)
            simp [y', hrw]
          dsimp only [leftOf]
          change (((I'.sort (· ≤ ·)).take (I'.filter fun w => y' w = false).card).reverse).map _ =
            (((I'.sort (· ≤ ·)).take (I'.filter fun w => y w = false).card).reverse).map _
          rw [hflt]
    have hb₁_flip : N'.evalAt y' ⟨1, by decide⟩ =
        Function.update (N'.evalAt y ⟨1, by decide⟩) c₁ true := by
      funext w
      rw [hb₁_eval, hb₁_eval]
      by_cases hwI : w ∈ I
      · by_cases hwc₁ : w = c₁
        · subst hwc₁
          simp only [Function.update_self]
          rw [← Bool.not_eq_false, applyLayer_bool_eq_false_iff P₀' y' hI hc₁I, hz'_I, hrank_c₁]
          omega
        · rw [Function.update_of_ne hwc₁]
          apply Bool.eq_iff_iff.mpr
          simp only [← Bool.not_eq_false]
          rw [applyLayer_bool_eq_false_iff P₀' y' hI hwI,
            applyLayer_bool_eq_false_iff P₀' y hI hwI, hz'_I]
          have hne_rank : (I.filter (· < w)).card ≠ z₀ - 1 := by
            intro heq
            rcases lt_trichotomy w c₁ with hlt | rfl | hgt
            · have hss : I.filter (· < w) ⊂ I.filter (· < c₁) := by
                rw [Finset.ssubset_iff_of_subset fun r hr => by
                  rw [Finset.mem_filter] at hr ⊢
                  exact ⟨hr.1, hr.2.trans hlt⟩]
                exact ⟨w, Finset.mem_filter.mpr ⟨hwI, hlt⟩, by simp⟩
              have := Finset.card_lt_card hss
              omega
            · exact hwc₁ rfl
            · have hss : I.filter (· < c₁) ⊂ I.filter (· < w) := by
                rw [Finset.ssubset_iff_of_subset fun r hr => by
                  rw [Finset.mem_filter] at hr ⊢
                  exact ⟨hr.1, hr.2.trans hgt⟩]
                exact ⟨c₁, Finset.mem_filter.mpr ⟨hc₁I, hgt⟩, by simp⟩
              have := Finset.card_lt_card hss
              omega
          change ¬ ((I.filter (· < w)).card < z₀ - 1) ↔ ¬ ((I.filter (· < w)).card < z₀)
          omega
      · have hpart_ne : P₀'.part w ≠ I := fun h => hwI (h ▸ P₀'.mem_part (Finset.mem_univ w))
        have hw₀_not : w₀ ∉ P₀'.part w := fun h =>
          Finset.disjoint_left.mp (P₀'.disjoint (P₀'.part_mem.mpr (Finset.mem_univ w)) hI hpart_ne)
            h hw₀.1
        have hcongr : ∀ r ∈ P₀'.part w, y' r = y r := fun r hr => by
          have hrw : r ≠ w₀ := fun h => hw₀_not (h ▸ hr)
          exact Function.update_of_ne hrw true y
        have hpw : P₀'.part w ∈ P₀'.parts := P₀'.part_mem.mpr (Finset.mem_univ w)
        have hwm : w ∈ P₀'.part w := P₀'.mem_part (Finset.mem_univ w)
        have hw_ne : w ≠ c₁ := fun h => hwI (h ▸ hc₁I)
        rw [Function.update_of_ne hw_ne]
        apply Bool.eq_iff_iff.mpr
        rw [applyLayer_bool_eq_true_iff P₀' y' hpw hwm,
          applyLayer_bool_eq_true_iff P₀' y hpw hwm]
        have hflt : (P₀'.part w).filter (fun r => y' r = false) =
            (P₀'.part w).filter (fun r => y r = false) :=
          Finset.filter_congr fun r hr => by rw [hcongr r hr]
        rw [hflt]
    have hright_eq : (stateOf y').right = (popSecondCubes (stateOf y) j).right := by
      funext i
      dsimp only [stateOf]
      have hlj_head : (leftOf y j).head? = some i₀ := by
        dsimp only [leftOf]
        change ((((I.sort (· ≤ ·)).take z₀).reverse).map fun w =>
            equiv₁.symm ⟨P₁.part w, P₁.part_mem.mpr (Finset.mem_univ w)⟩).head? = some i₀
        rw [htake₀, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.map_cons, List.head?_cons]
      cases hlj : leftOf y j with
      | nil => exact absurd hlj hne
      | cons i_hd rest =>
        have hi_eq : i_hd = i₀ := by
          rw [hlj, List.head?_cons, Option.some.injEq] at hlj_head
          exact hlj_head
        subst hi_eq
        rw [popSecondCubes_right_eq_of_cons (stateOf y) hlj]
        by_cases hii₀ : i = i₀
        · subst hii₀
          simp only [↓reduceIte, rightOf]
          set J₀ := (equiv₁ i₀).1
          have hJ₀ : J₀ ∈ P₁.parts := (equiv₁ i₀).2
          have hc₁_J₀ : c₁ ∈ J₀ := by
            have hpart : P₁.part c₁ = J₀ := by
              change P₁.part c₁ = (equiv₁ i₀).1
              have h1 : equiv₁ i₀ = ⟨P₁.part c₁, P₁.part_mem.mpr (Finset.mem_univ c₁)⟩ :=
                equiv₁.apply_symm_apply _
              exact (congrArg Subtype.val h1).symm
            exact hpart ▸ P₁.mem_part (Finset.mem_univ c₁)
          have hb₁_c₁ : N'.evalAt y ⟨1, by decide⟩ c₁ = false := by
            rw [hb₁_eval, applyLayer_bool_eq_false_iff P₀' y hI hc₁I, hrank_c₁]
            omega
          set z₁ := (J₀.filter fun w => N'.evalAt y ⟨1, by decide⟩ w = false).card
          have hz₁_pos : 0 < z₁ := Finset.card_pos.mpr ⟨c₁, Finset.mem_filter.mpr ⟨hc₁_J₀, hb₁_c₁⟩⟩
          have hz₁_le : z₁ ≤ J₀.card := Finset.card_filter_le _ _
          have hz₁' : (J₀.filter fun w => N'.evalAt y' ⟨1, by decide⟩ w = false).card =
              z₁ - 1 := by
            have hsub : J₀.filter (fun w => N'.evalAt y ⟨1, by decide⟩ w = false) =
                insert c₁ (J₀.filter fun w => N'.evalAt y' ⟨1, by decide⟩ w = false) := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_insert]
              rw [hb₁_flip]
              by_cases hr : r = c₁
              · subst hr
                rw [Function.update_self]
                exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hc₁_J₀, hb₁_c₁⟩⟩
              · rw [Function.update_of_ne hr]
                simp [hr]
            have hnot : c₁ ∉ J₀.filter (fun w => N'.evalAt y' ⟨1, by decide⟩ w = false) := by
              rw [hb₁_flip, Finset.mem_filter, Function.update_self]
              intro h
              exact absurd h.2 (by decide)
            have hce : z₁ = (J₀.filter fun w => N'.evalAt y' ⟨1, by decide⟩ w =
              false).card + 1 := by
              change (J₀.filter fun w => N'.evalAt y ⟨1, by decide⟩ w = false).card = _
              rw [hsub, Finset.card_insert_of_notMem hnot]
            omega
          have hlt_len₁ : z₁ - 1 < (J₀.sort (· ≤ ·)).length := by
            rw [Finset.length_sort]
            omega
          have htake₁ : (J₀.sort (· ≤ ·)).take z₁ =
              (J₀.sort (· ≤ ·)).take (z₁ - 1) ++ [(J₀.sort (· ≤ ·))[z₁ - 1]'hlt_len₁] := by
            have hz1 : z₁ = (z₁ - 1) + 1 := by omega
            conv_lhs => rw [hz1]
            rw [List.take_add_one, List.getElem?_eq_getElem hlt_len₁]
            simp
          change (((J₀.sort (· ≤ ·)).take (J₀.filter fun w =>
              N'.evalAt y' ⟨1, by decide⟩ w = false).card).reverse).map (fun w => P₂.part w) =
            ((((J₀.sort (· ≤ ·)).take z₁).reverse).map fun w => P₂.part w).tail
          rw [hz₁', htake₁, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.map_cons, List.tail_cons]
        · simp only [hii₀, ↓reduceIte, rightOf]
          set J := (equiv₁ i).1
          have hJ : J ∈ P₁.parts := (equiv₁ i).2
          set J₀ := (equiv₁ i₀).1
          have hJ₀ : J₀ ∈ P₁.parts := (equiv₁ i₀).2
          have hJ_ne : J ≠ J₀ := fun h => hii₀ (equiv₁.injective (Subtype.ext h))
          have hc₁_J₀ : c₁ ∈ J₀ := by
            have hpart : P₁.part c₁ = J₀ := by
              have h1 : equiv₁ i₀ = ⟨P₁.part c₁, P₁.part_mem.mpr (Finset.mem_univ c₁)⟩ :=
                equiv₁.apply_symm_apply _
              exact (congrArg Subtype.val h1).symm
            exact hpart ▸ P₁.mem_part (Finset.mem_univ c₁)
          have hc₁_not : c₁ ∉ J := fun h =>
            Finset.disjoint_left.mp (P₁.disjoint hJ hJ₀ hJ_ne) h hc₁_J₀
          have hflt : J.filter (fun w => N'.evalAt y' ⟨1, by decide⟩ w = false) =
              J.filter (fun w => N'.evalAt y ⟨1, by decide⟩ w = false) := by
            rw [hb₁_flip]
            refine Finset.filter_congr fun r hr => ?_
            have hrc : r ≠ c₁ := fun h => hc₁_not (h ▸ hr)
            rw [Function.update_of_ne hrc]
          rw [hflt]
    exact ⟨y', hflip, congrArg₂ SecondCubesState.mk hleft_eq hright_eq⟩
  have hops_realize : ∀ (ops : List (Fin m)) (y : Fin n → Bool),
      ValidOpsSecond (stateOf y) ops →
      ∃ ys : Fin (ops.length + 1) → (Fin n → Bool),
        ys 0 = y ∧
        (∀ k : Fin (ops.length + 1),
          stateOf (ys k) = popListSecond (stateOf y) (ops.take k.val)) ∧
        (∀ i : ℕ, ∀ hi : i + 1 < ops.length + 1,
          FlipAt (ys ⟨i, Nat.lt_of_succ_lt hi⟩) (ys ⟨i + 1, hi⟩)) := by
    intro ops
    induction ops with
    | nil =>
      intro y _
      refine ⟨fun _ => y, rfl, fun k => by
        have hk0 : k.val = 0 := Nat.lt_one_iff.mp k.isLt
        rw [hk0, List.take_zero, popListSecond_nil], fun i hi => by
        simp only [List.length_nil] at hi; omega⟩
    | cons op rest ih =>
      intro y hval
      rcases hval with ⟨⟨i_hd, hi_hd, _⟩, hval_rest⟩
      have hne : (stateOf y).left op ≠ [] := by
        intro hnil
        simp [hnil] at hi_hd
      obtain ⟨y₁, hflip, hst₁⟩ := hstep_realize y op hne
      have hval_y₁ : ValidOpsSecond (stateOf y₁) rest := by rwa [hst₁]
      obtain ⟨ys', hy'0, hys'_st, hys'_flip⟩ := ih y₁ hval_y₁
      let ys : Fin ((op :: rest).length + 1) → (Fin n → Bool) := fun k =>
        match k with
        | ⟨0, _⟩ => y
        | ⟨k + 1, hk⟩ => ys' ⟨k, by simp only [List.length_cons] at hk; omega⟩
      refine ⟨ys, rfl, ?_, ?_⟩
      · intro k
        rcases k with ⟨k, hk⟩
        cases k with
        | zero =>
          simp only [List.take_zero, popListSecond_nil]
          rfl
        | succ k =>
          simp only [List.take_succ_cons, popListSecond_cons, ← hst₁]
          exact hys'_st ⟨k, by simp only [List.length_cons] at hk; omega⟩
      · intro i hi
        cases i with
        | zero =>
          have hys0 : ys ⟨0, Nat.lt_of_succ_lt hi⟩ = y := rfl
          have hys1 : ys ⟨0 + 1, hi⟩ = ys' ⟨0, Nat.zero_lt_succ _⟩ := rfl
          rw [hys0, hys1, show (⟨0, Nat.zero_lt_succ _⟩ : Fin (rest.length + 1)) = 0 from rfl,
            hy'0]
          exact hflip
        | succ i =>
          exact hys'_flip i (by simp only [List.length_cons] at hi; omega)
  have htwo_access : ∀ y : Fin n → Bool, 2 ≤ (accessibleColors (stateOf y)).card →
      ∃ e₁ e₂ : Fin n, e₁ ≠ e₂ ∧
        HasAccess N' ⟨3, by decide⟩ e₁ y ∧ HasAccess N' ⟨3, by decide⟩ e₂ y := by
    intro y hcard2
    obtain ⟨C₁, hC₁, C₂, hC₂, hC_ne⟩ := Finset.one_lt_card.mp hcard2
    have one_color : ∀ C ∈ accessibleColors (stateOf y),
        C ∈ P₂.parts ∧ ∃ e ∈ C, HasAccess N' ⟨3, by decide⟩ e y := by
      intro C hC
      rw [mem_accessibleColors] at hC
      obtain ⟨j, i, hlj, hri⟩ := hC
      set I := (equiv₀ j).1
      have hI : I ∈ P₀'.parts := (equiv₀ j).2
      set z₀ := (I.filter fun w => y w = false).card
      have hz₀_pos : 0 < z₀ := by
        by_contra h0
        have hz0 : z₀ = 0 := by omega
        simp [stateOf, leftOf, I, show (I.filter fun w => y w = false).card = 0 from hz0] at hlj
      have hz₀_le : z₀ ≤ I.card := Finset.card_filter_le _ _
      have hlt_len₀ : z₀ - 1 < (I.sort (· ≤ ·)).length := by
        rw [Finset.length_sort]
        omega
      set c := (I.sort (· ≤ ·))[z₀ - 1]'hlt_len₀
      have hcI : c ∈ I := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt_len₀)
      have htake₀ : (I.sort (· ≤ ·)).take z₀ = (I.sort (· ≤ ·)).take (z₀ - 1) ++ [c] := by
        have hz1 : z₀ = (z₀ - 1) + 1 := by omega
        conv_lhs => rw [hz1]
        rw [List.take_add_one, List.getElem?_eq_getElem hlt_len₀]
        simp [c]
      have hc_part : P₁.part c = (equiv₁ i).1 := by
        dsimp only [stateOf, leftOf] at hlj
        change ((((I.sort (· ≤ ·)).take z₀).reverse).map fun w =>
          equiv₁.symm ⟨P₁.part w, P₁.part_mem.mpr (Finset.mem_univ w)⟩).head? = some i at hlj
        rw [htake₀, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.map_cons, List.head?_cons, Option.some.injEq] at hlj
        have := congrArg (fun x => (equiv₁ x).1) hlj
        simpa using this
      have hc_acc : HasAccess N' ⟨1, by decide⟩ c y := by
        rw [hasAccess_level_one_iff N' (by decide : 0 < 4) c y]
        have hP_part : P₀'.part c = I := P₀'.part_eq_of_mem hI hcI
        have hrank : (I.filter (· < c)).card = z₀ - 1 := rank_in_sort_aux I hlt_len₀
        have ha0 : (⟨0, by decide⟩ : Fin 4).castSucc = 0 := rfl
        have hcount : (I.filter fun w => N'.evalAt y (⟨0, by decide⟩ : Fin 4).castSucc w =
            false).card = z₀ := by
          rw [ha0, N'.evalAt_zero]
        have ha1 : (⟨1, by decide⟩ : Fin 5) = (⟨0, by decide⟩ : Fin 4).succ := rfl
        have hP_c : P₀'.part c ∈ P₀'.parts := P₀'.part_mem.mpr (Finset.mem_univ c)
        have hc_mem : c ∈ P₀'.part c := P₀'.mem_part (Finset.mem_univ c)
        refine ⟨?_, ?_⟩
        · rw [ha1, N'.evalAt_succ, applyLayer_bool_eq_false_iff P₀' _ hP_c hc_mem, hP_part, hrank,
            hcount]
          omega
        · intro c'' hc'' hlt
          rw [hP_part] at hc''
          by_contra hnot
          have hc''_f : N'.evalAt y ⟨1, by decide⟩ c'' = false := Bool.eq_false_iff.mpr hnot
          rw [ha1, N'.evalAt_succ, applyLayer_bool_eq_false_iff P₀' _ hP_c
            (by rwa [hP_part]), hP_part] at hc''_f
          have hss : I.filter (· < c) ⊂ I.filter (· < c'') := by
            rw [Finset.ssubset_iff_of_subset fun r hr => by
              rw [Finset.mem_filter] at hr ⊢
              exact ⟨hr.1, hr.2.trans hlt⟩]
            exact ⟨c, Finset.mem_filter.mpr ⟨hcI, hlt⟩, by simp⟩
          have hlt_card := Finset.card_lt_card hss
          rw [hcount] at hc''_f
          rw [hrank] at hlt_card
          omega
      have ha1_cast : (⟨1, by decide⟩ : Fin 4).castSucc = ⟨1, by decide⟩ := rfl
      have ha1_succ : (⟨1, by decide⟩ : Fin 4).succ = ⟨2, by decide⟩ := rfl
      rw [← ha1_cast] at hc_acc
      obtain ⟨d, hd_part, hd_acc⟩ := hasAccess_after_layer_of_hasAccess N' ⟨1, by decide⟩ hc_acc
      rw [ha1_succ] at hd_acc
      set J := (equiv₁ i).1
      have hJ : J ∈ P₁.parts := (equiv₁ i).2
      have hdJ : d ∈ J := by rwa [hc_part] at hd_part
      set z₁ := (J.filter fun w => N'.evalAt y ⟨1, by decide⟩ w = false).card
      have hz₁_pos : 0 < z₁ := by
        by_contra h0
        have hz0 : z₁ = 0 := by omega
        change ((((J.sort (· ≤ ·)).take z₁).reverse).map fun w => P₂.part w).head? = some C at hri
        rw [hz0] at hri
        simp at hri
      have hz₁_le : z₁ ≤ J.card := Finset.card_filter_le _ _
      have hlt_len₁ : z₁ - 1 < (J.sort (· ≤ ·)).length := by
        rw [Finset.length_sort]
        omega
      set d₀ := (J.sort (· ≤ ·))[z₁ - 1]'hlt_len₁
      have hd₀J : d₀ ∈ J := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt_len₁)
      have htake₁ : (J.sort (· ≤ ·)).take z₁ = (J.sort (· ≤ ·)).take (z₁ - 1) ++ [d₀] := by
        have hz1 : z₁ = (z₁ - 1) + 1 := by omega
        conv_lhs => rw [hz1]
        rw [List.take_add_one, List.getElem?_eq_getElem hlt_len₁]
        simp [d₀]
      have hC_eq : P₂.part d₀ = C := by
        dsimp only [stateOf, rightOf] at hri
        change ((((J.sort (· ≤ ·)).take z₁).reverse).map fun w => P₂.part w).head? = some C at hri
        rw [htake₁, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.map_cons, List.head?_cons, Option.some.injEq] at hri
        exact hri
      have hd_eq : d = d₀ := by
        obtain ⟨hd_f, y', hfl', hd_t⟩ := hd_acc
        obtain ⟨cf, hcf, _⟩ := exists_flipPath N' hfl'
        have hcf1_J : cf ⟨1, by decide⟩ ∈ J := by
          by_contra hnotJ
          have hb₁_eq : ∀ r ∈ J, N'.evalAt y' ⟨1, by decide⟩ r =
              N'.evalAt y ⟨1, by decide⟩ r := by
            intro r hrJ
            exact (hcf ⟨1, by decide⟩).2.2 r (fun h => hnotJ (h ▸ hrJ))
          have hflt_eq : J.filter (fun r => N'.evalAt y' ⟨1, by decide⟩ r = false) =
              J.filter (fun r => N'.evalAt y ⟨1, by decide⟩ r = false) :=
            Finset.filter_congr fun r hr => by rw [hb₁_eq r hr]
          have hd_t' : applyLayer P₁ (N'.evalAt y' ⟨1, by decide⟩) d = true := by
            rw [← hb₂_eval]
            exact hd_t
          have hd_f' : applyLayer P₁ (N'.evalAt y ⟨1, by decide⟩) d = false := by
            rw [← hb₂_eval]
            exact hd_f
          rw [applyLayer_bool_eq_true_iff P₁ _ hJ hdJ, hflt_eq,
            ← applyLayer_bool_eq_true_iff P₁ _ hJ hdJ, hd_f'] at hd_t'
          contradiction
        have hz₁' : (J.filter fun r => N'.evalAt y' ⟨1, by decide⟩ r = false).card = z₁ - 1 := by
          have hsub : J.filter (fun r => N'.evalAt y ⟨1, by decide⟩ r = false) =
              insert (cf ⟨1, by decide⟩)
                (J.filter fun r => N'.evalAt y' ⟨1, by decide⟩ r = false) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_insert]
            by_cases hr : r = cf ⟨1, by decide⟩
            · subst hr
              exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hcf1_J, (hcf ⟨1, by decide⟩).1⟩⟩
            · simp only [hr, false_or, and_congr_right_iff]
              intro _
              rw [(hcf ⟨1, by decide⟩).2.2 r hr]
          have hnot : cf ⟨1, by decide⟩ ∉
              J.filter (fun r => N'.evalAt y' ⟨1, by decide⟩ r = false) := by
            intro hm
            rw [Finset.mem_filter] at hm
            exact absurd hm.2 (by rw [(hcf ⟨1, by decide⟩).2.1]; decide)
          have hce : z₁ = (J.filter fun r => N'.evalAt y' ⟨1, by decide⟩ r = false).card + 1 := by
            change (J.filter fun r => N'.evalAt y ⟨1, by decide⟩ r = false).card = _
            rw [hsub, Finset.card_insert_of_notMem hnot]
          omega
        have hlt_z₁ : (J.filter (· < d)).card < z₁ := by
          rw [← applyLayer_bool_eq_false_iff P₁ (N'.evalAt y ⟨1, by decide⟩) hJ hdJ, ← hb₂_eval]
          exact hd_f
        have hle_z₁ : z₁ - 1 ≤ (J.filter (· < d)).card := by
          rw [← hz₁', ← applyLayer_bool_eq_true_iff P₁ (N'.evalAt y' ⟨1, by decide⟩) hJ hdJ,
            ← hb₂_eval]
          exact hd_t
        have hrank_d : (J.filter (· < d)).card = z₁ - 1 := by omega
        have hrank_d₀ : (J.filter (· < d₀)).card = z₁ - 1 := rank_in_sort_aux J hlt_len₁
        rcases lt_trichotomy d d₀ with hlt | heq | hgt
        · have hss : J.filter (· < d) ⊂ J.filter (· < d₀) := by
            rw [Finset.ssubset_iff_of_subset fun r hr => by
              rw [Finset.mem_filter] at hr ⊢
              exact ⟨hr.1, hr.2.trans hlt⟩]
            exact ⟨d, Finset.mem_filter.mpr ⟨hdJ, hlt⟩, by simp⟩
          have := Finset.card_lt_card hss
          omega
        · exact heq
        · have hss : J.filter (· < d₀) ⊂ J.filter (· < d) := by
            rw [Finset.ssubset_iff_of_subset fun r hr => by
              rw [Finset.mem_filter] at hr ⊢
              exact ⟨hr.1, hr.2.trans hgt⟩]
            exact ⟨d₀, Finset.mem_filter.mpr ⟨hd₀J, hgt⟩, by simp⟩
          have := Finset.card_lt_card hss
          omega
      have ha2_cast : (⟨2, by decide⟩ : Fin 4).castSucc = ⟨2, by decide⟩ := rfl
      have ha2_succ : (⟨2, by decide⟩ : Fin 4).succ = ⟨3, by decide⟩ := rfl
      rw [← ha2_cast] at hd_acc
      obtain ⟨e, he_part, he_acc⟩ := hasAccess_after_layer_of_hasAccess N' ⟨2, by decide⟩ hd_acc
      rw [ha2_succ] at he_acc
      have heC : e ∈ C := by rwa [← hC_eq, ← hd_eq]
      have hC_part : C ∈ P₂.parts := by
        rw [← hC_eq]
        exact P₂.part_mem.mpr (Finset.mem_univ d₀)
      exact ⟨hC_part, e, heC, he_acc⟩
    obtain ⟨hC₁_part, e₁, he₁_in, he₁_acc⟩ := one_color C₁ hC₁
    obtain ⟨hC₂_part, e₂, he₂_in, he₂_acc⟩ := one_color C₂ hC₂
    have he_ne : e₁ ≠ e₂ := fun h =>
      Finset.disjoint_left.mp (P₂.disjoint hC₁_part hC₂_part hC_ne) he₁_in (h ▸ he₂_in)
    exact ⟨e₁, e₂, he_ne, he₁_acc, he₂_acc⟩
  let y₀ : Fin n → Bool := fun _ => false
  let st₀ := stateOf y₀
  have hst₀_len : ∀ j : Fin m, t ≤ (st₀.left j).length := by
    intro j
    dsimp only [st₀, stateOf, leftOf]
    have hflt : (equiv₀ j).1.filter (fun w => y₀ w = false) = (equiv₀ j).1 := by
      ext w; simp [y₀]
    rw [List.length_map, List.length_reverse, List.length_take, Finset.length_sort, hflt, min_self]
    exact (hN'_parts (equiv₀ j).1 (equiv₀ j).2).1
  have hst₀_count : ∀ i : Fin a, (∑ j : Fin m, (st₀.left j).count i) ≤ t := by
    intro i
    rw [hbal y₀ i]
    dsimp only [st₀, stateOf, rightOf]
    rw [List.length_map, List.length_reverse, List.length_take, Finset.length_sort]
    exact (min_le_right _ _).trans ((card_le_layerArity (equiv₁ i).2).trans hP₁_arity)
  have hst₀_color : ∀ C : Finset (Fin n), (∑ i : Fin a, (st₀.right i).count C) ≤ t := by
    intro C
    have hci : ∀ i : Fin a,
        ((st₀.right i).count C) ≤ ((equiv₁ i).1.filter fun w => P₂.part w = C).card := by
      intro i
      dsimp only [st₀, stateOf, rightOf]
      set J := (equiv₁ i).1
      set b₁ := N'.evalAt y₀ ⟨1, by decide⟩
      rw [list_count_map_eq_countP, List.countP_reverse]
      have hJ : J ∈ P₁.parts := (equiv₁ i).2
      rw [countP_take_sort_eq_filter_card P₁ b₁ hJ]
      refine Finset.card_le_card fun w hw => ?_
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, by simpa using hw.2.2⟩
    have hsum_le : (∑ i : Fin a, (st₀.right i).count C) ≤
        ∑ J ∈ P₁.parts, (J.filter fun w => P₂.part w = C).card := by
      calc
        ∑ i : Fin a, (st₀.right i).count C
            ≤ ∑ i : Fin a, ((equiv₁ i).1.filter fun w => P₂.part w = C).card :=
              Finset.sum_le_sum fun i _ => hci i
        _ = ∑ J ∈ P₁.parts, (J.filter fun w => P₂.part w = C).card := by
              rw [← Finset.sum_coe_sort P₁.parts (fun J =>
                (J.filter fun w => P₂.part w = C).card)]
              exact Fintype.sum_equiv equiv₁ _ _ fun _ => rfl
    have hbiUnion : (Finset.univ.filter fun w : Fin n => P₂.part w = C) =
        P₁.parts.biUnion (fun J => J.filter fun w => P₂.part w = C) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hw
        obtain ⟨J, hJ, hwJ⟩ := P₁.exists_mem (Finset.mem_univ w)
        exact ⟨J, hJ, hwJ, hw⟩
      · rintro ⟨_, _, _, hw⟩
        exact hw
    have hcard_sum : (Finset.univ.filter fun w : Fin n => P₂.part w = C).card =
        ∑ J ∈ P₁.parts, (J.filter fun w => P₂.part w = C).card := by
      rw [hbiUnion, Finset.card_biUnion]
      intro A hA B hB hAB
      exact Finset.disjoint_left.mpr fun w hwA hwB =>
        Finset.disjoint_left.mp (P₁.disjoint hA hB hAB)
          (Finset.mem_filter.mp hwA).1 (Finset.mem_filter.mp hwB).1
    rw [← hcard_sum] at hsum_le
    refine hsum_le.trans ?_
    by_cases hC : C ∈ P₂.parts
    · have hfltC : Finset.univ.filter (fun w : Fin n => P₂.part w = C) = C := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h ▸ P₂.mem_part (Finset.mem_univ w), fun h => P₂.part_eq_of_mem hC h⟩
      rw [hfltC]
      exact (card_le_layerArity hC).trans hP₂_arity
    · have hflt0 : Finset.univ.filter (fun w : Fin n => P₂.part w = C) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _ hpart
        exact hC (hpart ▸ P₂.part_mem.mpr (Finset.mem_univ w))
      rw [hflt0, Finset.card_empty]
      exact Nat.zero_le t
  have hprob : (a : ℝ) * Real.exp (-2 * (s : ℝ) ^ 2 / (m : ℝ)) < 1 :=
    exp_bound_aux hs_ge hm0 hm_lt ha_le_n hn_lt_s1_3
  have hl1 : 1 ≤ s := by omega
  have hl2 : 2 ≤ s := by omega
  have h2lt : 2 * s ≤ t := by nlinarith only [hs_ge, hs2_lt_100t1]
  have h12lm : 12 * s ≤ m := by omega
  obtain ⟨start, hstart, hsub⟩ :=
    secondCubes_lemma_twelve hm0 ha0 hl1 h2lt st₀.left hst₀_len hst₀_count hprob
  obtain ⟨ops₁, ops₂, hval, hlen₂, hacc₂⟩ :=
    secondCubes_greedy hm0 hl2 h12lm st₀ (hbal y₀) hst₀_color start hstart hsub
  obtain ⟨ys, _, hys_st, hys_flip⟩ := hops_realize (ops₁ ++ ops₂) y₀ hval
  have hK_ge : 2 * t ≤ ops₂.length := hlen₂ ▸ K_ge_two_mul_t_aux h100t_lt hm_ge
  let y_branch : Fin t → (Fin n → Bool) := fun i =>
    ys ⟨ops₁.length + t + i.val, by rw [List.length_append]; omega⟩
  have hgb : IsGrowingBranch y_branch := fun i hi => by
    have hfl := hys_flip (ops₁.length + t + i) (by rw [List.length_append]; omega)
    simpa [y_branch, add_assoc] using hfl
  have hacc : ∀ i : Fin t, ∃ e₁ e₂ : Fin n, e₁ ≠ e₂ ∧
      HasAccess N' ⟨4 - 1, by decide⟩ e₁ (y_branch i) ∧
      HasAccess N' ⟨4 - 1, by decide⟩ e₂ (y_branch i) := by
    intro i
    have hst_eq : stateOf (y_branch i) =
        popListSecond st₀ (ops₁ ++ ops₂.take (t + i.val)) := by
      have h1 := hys_st ⟨ops₁.length + t + i.val, by rw [List.length_append]; omega⟩
      have htake : (ops₁ ++ ops₂).take (ops₁.length + t + i.val) =
          ops₁ ++ ops₂.take (t + i.val) := by
        have haux : ∀ (l₁ l₂ : List (Fin m)) (k : ℕ),
            (l₁ ++ l₂).take (l₁.length + k) = l₁ ++ l₂.take k := by
          intro l₁ l₂ k
          induction l₁ with
          | nil => simp
          | cons hd tl ih => simp [Nat.succ_add, ih]
        rw [add_assoc]
        exact haux ops₁ ops₂ (t + i.val)
      rw [htake] at h1
      exact h1
    have h2 : 2 ≤ (accessibleColors (stateOf (y_branch i))).card := by
      rw [hst_eq]
      exact hacc₂ (t + i.val) (Nat.le_add_right _ _) (by omega)
    exact htwo_access (y_branch i) h2
  have hk_ge2 : 2 ≤ t + 1 := by omega
  have hres := lastLayerArity_ge_of_growingBranch (hd := (by decide : 1 ≤ 4)) (hk := hk_ge2)
    hN'_sorts (x := fun i : Fin ((t + 1) - 1) => y_branch ⟨i.val, by omega⟩)
    (fun i hi => hgb i (by omega))
    (fun i => hacc ⟨i.val, by omega⟩)
  have hlast_le : layerArity (N'.layers ⟨4 - 1, by decide⟩) ≤ t := by
    have hP3' : N'.layers ⟨4 - 1, by decide⟩ = P₃ := rfl
    rw [hP3', hP₃_eq]
    exact (N.layerArity_le_arity ⟨3, by decide⟩).trans hN_le
  omega

theorem depth_four_lower_bound (n : ℕ) (N : SortingNetwork n 4) (hN : N.Sorts) :
    (1 / 10 ^ 8 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (N.arity : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [Real.zero_rpow]
  · by_cases hlarge : 10 ^ 12 ≤ n
    · have hnat := depth_four_lower_bound_large hlarge hN
      have h1 : (n : ℝ) ^ ((2 : ℝ) / 3) / 100 <
          (Nat.floor ((n : ℝ) ^ ((2 : ℝ) / 3) / 100) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 : ((Nat.floor ((n : ℝ) ^ ((2 : ℝ) / 3) / 100) + 1 : ℕ) : ℝ) ≤ (N.arity : ℝ) := by
        exact_mod_cast hnat
      push_cast at h2
      have hnonneg : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      linarith
    · have hn_lt : n ≤ 10 ^ 12 := by omega
      have hpow : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ ((10 ^ 12 : ℝ)) ^ ((2 : ℝ) / 3) := by
        gcongr
        exact_mod_cast hn_lt
      have hpow12 : ((10 ^ 12 : ℝ)) ^ ((2 : ℝ) / 3) = (10 ^ 8 : ℝ) := by
        rw [show (10 ^ 12 : ℝ) = (10 ^ 4 : ℝ) ^ 3 by norm_num,
          ← Real.rpow_natCast (10 ^ 4 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
        norm_num
      have har_pos : (1 : ℝ) ≤ (N.arity : ℝ) := by
        exact_mod_cast N.arity_pos (Nat.pos_of_ne_zero hn0) (by decide : 0 < 4)
      rw [hpow12] at hpow
      linarith

theorem depth_four_upper_bound (n : ℕ) :
    ∃ N : SortingNetwork n 4, N.Sorts ∧ (N.arity : ℝ) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3) :=
  exists_sorts_depth_four n

/-- **Theorem 11**: For depth `4`, every sorting network on `n` wires has arity at least
`(1 / 10 ^ 8) * n ^ (2 / 3)`, and there exists a depth-4 sorting network of arity at most
`8 * n ^ (2 / 3)`. -/
theorem theorem_11_depth_four (n : ℕ) :
    (∀ N : SortingNetwork n 4, N.Sorts →
      (1 / 10 ^ 8 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (N.arity : ℝ)) ∧
    (∃ N : SortingNetwork n 4, N.Sorts ∧ (N.arity : ℝ) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
  ⟨fun N hN => depth_four_lower_bound n N hN, depth_four_upper_bound n⟩

end DepthFourLowerBound

end Papers.lipics_itcs_2023_43
