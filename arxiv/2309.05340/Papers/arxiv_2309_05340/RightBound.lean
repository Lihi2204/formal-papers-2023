module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Commutator nilpotency for
   somewhere-to-below shuffles", arXiv:2309.05340v2, https://arxiv.org/abs/2309.05340v2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05340/README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_2309_05340.Basic

import Mathlib.Data.List.OfFn
import Papers.arxiv_2309_05340.QuadraticIdentities

/-!
# Right nilpotency bound for commutators of somewhere-to-below shuffles

This module formalizes Sections 8.1–8.3 of Darij Grinberg's *Commutator nilpotency for
somewhere-to-below shuffles* (`arXiv:2309.05340v2`) under standard Lean axioms.

We introduce the elements `s_i^+ = s_i + 1` (for `i ∈ [n - 1]`) and `1` (otherwise), together with
the left ideals `H_{m,j} = ∑_{u ∈ [j, m], u ≡ m (mod 2)} A * s_u^+` of the group algebra
`A = k[S_n]`. Analyzing how `s_m^+` and `H_{m,j}` interact with `[t_i, t_j]` yields the
inductive inclusion `H_{m,j} * [t_i, t_j] ⊆ H_{m-2,j}`, the product vanishing theorem
`[t_{i_1}, t_j] ⋯ [t_{i_m}, t_j] = 0` for `i_r ∈ [j]` and `2m ≥ n - j + 2`, and the power bound
`[t_i, t_j] ^ (⌈(n - j) / 2⌉ + 1) = 0`.

## Main declarations

* `sPlus`: the element `s_i^+ ∈ k[S_n]`.
* `HLeftIdeal`: the left ideal `H_{m,j}` of `k[S_n]`.
* `sPlus_mul_somewhereToBelow_mem`, `sPlus_mul_somewhereToBelow_sub_one_mem`: parity-dependent
  ideal membership for `s_m^+ * t_j` and `s_m^+ * (t_j - 1)`.
* `mul_lie_mem_HLeftIdeal`: the inductive step `H_{m,j} * [t_i, t_j] ⊆ H_{m-2,j}` for `i ≤ j`.
* `right_bound`, `list_prod_lie_eq_zero_of_two_mul_ge`: vanishing of products
  `[t_{i_1}, t_j] ⋯ [t_{i_m}, t_j] = 0` when `i_1, …, i_m ∈ [j]` and `2 * m ≥ n - j + 2`.
* `lie_pow_eq_zero_of_two_mul_ge`, `lie_pow_ceil_eq_zero`, `lie_pow_natCeil_eq_zero`: the
  nilpotency bound `[t_i, t_j] ^ (⌈(n - j) / 2⌉ + 1) = 0`.

## Source correspondence

* Section 8.1 (`def.si+`, `def.Hkj`, `eq.def.Hkj.=0`, `rmk.Hnj`, `lem.Hkj.some-basics`,
  `lem.Hkj.some-basics-2`, `lem.Hkj.some-basics-3`, `lem.su+ip`, `lem.sj-1+0`): `sPlus`,
  `HLeftIdeal`, `HLeftIdeal_eq_bot_of_lt`, `HLeftIdeal_eq_top_of_not_mem`,
  `HLeftIdeal_mono_right`, `HLeftIdeal_mono_left`, `HLeftIdeal_sub_one_eq`, `sPlus_mul_cycIcc`,
  `sPlus_pred_mul_sub`.
* Section 8.2 (`lem.4`, `lem.4+0`, `lem.5`, `lem.6`): `sPlus_mul_somewhereToBelow_mem`,
  `sPlus_mul_somewhereToBelow_sub_one_mem`, `sPlus_mul_diff_mem`, `sPlus_mul_lie_pred_mem`,
  `mul_lie_mem_HLeftIdeal`.
* Section 8.3 (`lem.right-bound-1`, `thm.right-bound`, `lem.right-bound-m-1`,
  `cor.right-bound-m`, `cor.right-bound`): `rightParityTop`, `list_prod_lie_mem_HLeftIdeal`,
  `fin_prod_lie_mem_HLeftIdeal`, `right_bound`, `list_prod_lie_eq_zero_of_two_mul_ge`,
  `lie_pow_eq_zero_of_le`, `lie_pow_eq_zero_of_two_mul_ge`, `lie_pow_ceil_eq_zero`,
  `lie_pow_natCeil_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_05340

section Section8_1

/-- The element `s_i^+` in `k[S_n]`, defined as `s_i + 1` when `1 ≤ i < n` and `1` otherwise. -/
noncomputable def sPlus (k : Type*) [CommRing k] (n : ℕ) (i : ℤ) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  if 1 ≤ i ∧ i < n then MonoidAlgebra.single (simpleTransposition n i.toNat) (1 : k) + 1 else 1

/-- Definitional unfolding of `sPlus`. -/
theorem sPlus_def (k : Type*) [CommRing k] (n : ℕ) (i : ℤ) :
    sPlus k n i = if 1 ≤ i ∧ i < n then
      MonoidAlgebra.single (simpleTransposition n i.toNat) (1 : k) + 1 else 1 := by rfl

/-- Formula `s_i^+ = s_i + 1` for `i : ℤ` with `1 ≤ i < n`. -/
theorem sPlus_of_mem (k : Type*) [CommRing k] {n : ℕ} {i : ℤ} (h1 : 1 ≤ i) (h2 : i < n) :
    sPlus k n i = MonoidAlgebra.single (simpleTransposition n i.toNat) (1 : k) + 1 := by
  simp only [sPlus_def, h1, h2, and_self, ↓reduceIte]

/-- Formula `s_i^+ = s_i + 1` for `i : ℕ` with `1 ≤ i < n`. -/
theorem sPlus_natCast_of_mem (k : Type*) [CommRing k] {n i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) :
    sPlus k n i = MonoidAlgebra.single (simpleTransposition n i) (1 : k) + 1 := by
  rw [sPlus_of_mem k (by omega) (by omega), Int.toNat_natCast]

/-- Outside `1 ≤ i < n`, `s_i^+` equals `1`. -/
theorem sPlus_of_not_mem (k : Type*) [CommRing k] {n : ℕ} {i : ℤ} (h : ¬(1 ≤ i ∧ i < n)) :
    sPlus k n i = 1 := by simp only [sPlus_def, h, ↓reduceIte]

/-- Identification `1 + s_i = s_i^+` for `1 ≤ i < n`. -/
theorem one_add_simpleTransposition_eq_sPlus (k : Type*) [CommRing k] {n i : ℕ}
    (h1 : 1 ≤ i) (h2 : i < n) :
    1 + MonoidAlgebra.single (simpleTransposition n i) (1 : k) = sPlus k n i := by
  rw [sPlus_natCast_of_mem k h1 h2, add_comm]

/-- The left ideal `H_{m,j} = ∑_{u ∈ [j, m], u ≡ m (mod 2)} k[S_n] * s_u^+` of `k[S_n]`. -/
noncomputable def HLeftIdeal (k : Type*) [CommRing k] (n : ℕ) (m j : ℤ) :
    Ideal (MonoidAlgebra k (Equiv.Perm (Fin n))) :=
  ⨆ u ∈ Finset.filter (fun u : ℤ ↦ u ≡ m [ZMOD 2]) (Finset.Icc j m),
    Ideal.span ({sPlus k n u} : Set (MonoidAlgebra k (Equiv.Perm (Fin n))))

/-- Definitional unfolding of `HLeftIdeal`. -/
theorem HLeftIdeal_def (k : Type*) [CommRing k] (n : ℕ) (m j : ℤ) :
    HLeftIdeal k n m j =
      ⨆ u ∈ Finset.filter (fun u : ℤ ↦ u ≡ m [ZMOD 2]) (Finset.Icc j m),
        Ideal.span ({sPlus k n u} : Set (MonoidAlgebra k (Equiv.Perm (Fin n)))) := by rfl

/-- Generator membership: `s_u^+ ∈ H_{m,j}` whenever `j ≤ u ≤ m` and `u ≡ m [ZMOD 2]`. -/
theorem sPlus_mem_HLeftIdeal (k : Type*) [CommRing k] {n : ℕ} {u m j : ℤ}
    (hju : j ≤ u) (hum : u ≤ m) (hmod : u ≡ m [ZMOD 2]) :
    sPlus k n u ∈ HLeftIdeal k n m j := by
  rw [HLeftIdeal_def]
  exact Submodule.mem_iSup_of_mem u <| Submodule.mem_iSup_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hju, hum⟩, hmod⟩) (Ideal.mem_span_singleton_self _)

/-- Left-multiple membership: `a * s_u^+ ∈ H_{m,j}` whenever `j ≤ u ≤ m` and `u ≡ m [ZMOD 2]`. -/
theorem mul_sPlus_mem_HLeftIdeal (k : Type*) [CommRing k] {n : ℕ} {u m j : ℤ}
    (a : MonoidAlgebra k (Equiv.Perm (Fin n)))
    (hju : j ≤ u) (hum : u ≤ m) (hmod : u ≡ m [ZMOD 2]) :
    a * sPlus k n u ∈ HLeftIdeal k n m j :=
  Ideal.mul_mem_left _ a (sPlus_mem_HLeftIdeal k hju hum hmod)

/-- Vanishing `H_{m,j} = ⊥` whenever `m < j`. -/
theorem HLeftIdeal_eq_bot_of_lt (k : Type*) [CommRing k] (n : ℕ) {m j : ℤ} (h : m < j) :
    HLeftIdeal k n m j = ⊥ := by
  rw [HLeftIdeal_def]; simp [Finset.Icc_eq_empty (by omega : ¬j ≤ m)]

/-- When `m ∉ [n - 1]` and `j ≤ m`, `H_{m,j}` is the entire algebra `⊤`. -/
theorem HLeftIdeal_eq_top_of_not_mem (k : Type*) [CommRing k] {n : ℕ} {m j : ℤ}
    (hm : ¬(1 ≤ m ∧ m < n)) (hjm : j ≤ m) : HLeftIdeal k n m j = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← sPlus_of_not_mem k hm]
  exact sPlus_mem_HLeftIdeal k hjm le_rfl (Int.ModEq.refl m)

/-- Monotonicity `H_{m,j} ≤ H_{m,j-1}`. -/
theorem HLeftIdeal_mono_right (k : Type*) [CommRing k] (n : ℕ) (m j : ℤ) :
    HLeftIdeal k n m j ≤ HLeftIdeal k n m (j - 1) := by
  rw [HLeftIdeal_def, HLeftIdeal_def]
  refine iSup₂_le fun u hu ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hu
  exact (Ideal.span_singleton_le_iff_mem _).mpr (sPlus_mem_HLeftIdeal k (by omega) hu.1.2 hu.2)

/-- Parity-preserving monotonicity `H_{v,j} ≤ H_{w,j}` for `v ≤ w` and `v ≡ w [ZMOD 2]`. -/
theorem HLeftIdeal_mono_left (k : Type*) [CommRing k] (n : ℕ) {v w : ℤ} (j : ℤ)
    (hvw : v ≤ w) (hmod : v ≡ w [ZMOD 2]) : HLeftIdeal k n v j ≤ HLeftIdeal k n w j := by
  rw [HLeftIdeal_def, HLeftIdeal_def]
  refine iSup₂_le fun u hu ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hu
  exact (Ideal.span_singleton_le_iff_mem _).mpr
    (sPlus_mem_HLeftIdeal k hu.1.1 (hu.1.2.trans hvw) (hu.2.trans hmod))

/-- Equality `H_{m,j-1} = H_{m,j}` whenever `m ≡ j [ZMOD 2]`. -/
theorem HLeftIdeal_sub_one_eq (k : Type*) [CommRing k] (n : ℕ) {m j : ℤ} (hmod : m ≡ j [ZMOD 2]) :
    HLeftIdeal k n m (j - 1) = HLeftIdeal k n m j := by
  refine le_antisymm ?_ (HLeftIdeal_mono_right k n m j)
  rw [HLeftIdeal_def]
  refine iSup₂_le fun u hu ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hu
  have hju : j ≤ u := by
    by_contra hlt
    have heq : u = j - 1 := by omega
    rw [heq] at hu
    have hcontra := hu.2.trans hmod; dsimp only [Int.ModEq] at hcontra; omega
  exact (Ideal.span_singleton_le_iff_mem _).mpr (sPlus_mem_HLeftIdeal k hju hu.1.2 hu.2)

/-- Commutation relation `s_u^+ * (i ⟹ v) = (i ⟹ v) * s_{u-1}^+` for `1 ≤ i < u < v ≤ n`. -/
theorem sPlus_mul_cycIcc (k : Type*) [CommRing k] {n i u v : ℕ}
    (hi : 1 ≤ i) (hiu : i < u) (huv : u < v) (hv : v ≤ n) :
    sPlus k n u * MonoidAlgebra.single (cycIcc n i v) (1 : k) =
      MonoidAlgebra.single (cycIcc n i v) (1 : k) * sPlus k n ((u : ℤ) - 1) := by
  rw [sPlus_natCast_of_mem k (by omega) (by omega), sPlus_of_mem k (by omega) (by omega),
    show ((u : ℤ) - 1).toNat = u - 1 by omega]
  have hperm := simpleTransposition_mul_cycIcc hi hiu huv hv
  simp only [add_mul, mul_add, one_mul, mul_one, MonoidAlgebra.single_mul_single, hperm]

/-- Vanishing `s_{j-1}^+ * (t_j - (t_{j-1} - 1)) = 0` for `2 ≤ j ≤ n`. -/
theorem sPlus_pred_mul_sub (k : Type*) [CommRing k] {n j : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n) :
    sPlus k n (j - 1 : ℕ) *
      (somewhereToBelow k n j - (somewhereToBelow k n (j - 1) - 1)) = 0 := by
  let s : MonoidAlgebra k (Equiv.Perm (Fin n)) :=
    MonoidAlgebra.single (simpleTransposition n (j - 1)) (1 : k)
  have ht : somewhereToBelow k n (j - 1) - 1 = s * somewhereToBelow k n j := by
    have h := somewhereToBelow_eq_one_add_mul k (n := n) (ℓ := j - 1) (by omega) (by omega)
    rw [show j - 1 + 1 = j by omega] at h; rw [h, add_sub_cancel_left]
  have hss : s * s = 1 := by
    rw [MonoidAlgebra.single_mul_single, one_mul, simpleTransposition_mul_self,
      ← MonoidAlgebra.one_def]
  rw [sPlus_natCast_of_mem k (by omega) (by omega), ht]
  have ht' : somewhereToBelow k n j - s * somewhereToBelow k n j =
      (1 - s) * somewhereToBelow k n j := by rw [sub_mul, one_mul]
  have h1s : (s + 1) * (1 - s) = 1 - s * s := by
    simp only [add_mul, mul_sub, one_mul, mul_one]; abel
  rw [ht', ← mul_assoc, h1s, hss, sub_self, zero_mul]

end Section8_1

section Section8_2

private theorem sum_Ico_add_two_mul {M : Type*} [AddCommMonoid M] (a d : ℕ) (f : ℕ → M) :
    ∑ w ∈ Finset.Ico a (a + 2 * d), f w =
      ∑ s ∈ Finset.range d, (f (a + 2 * s) + f (a + 2 * s + 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : Finset.Ico a (a + 2 * (d + 1)) =
        insert (a + 2 * d + 1) (Finset.Ico a (a + 2 * d + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h2 : Finset.Ico a (a + 2 * d + 1) =
        insert (a + 2 * d) (Finset.Ico a (a + 2 * d)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ]
    abel

private theorem two_cycIcc_mem_HLeftIdeal (k : Type*) [CommRing k] {n j w : ℕ} {m : ℤ}
    (hj : 1 ≤ j) (hjw : j ≤ w) (hw : w < n) (hwm : (w : ℤ) ≤ m) (hmod : (w : ℤ) ≡ m [ZMOD 2]) :
    MonoidAlgebra.single (cycIcc n j w) (1 : k) +
        MonoidAlgebra.single (cycIcc n j (w + 1)) (1 : k) ∈
      HLeftIdeal k n m j := by
  have hcyc : cycIcc n j (w + 1) = cycIcc n j w * simpleTransposition n w := by
    simpa [Nat.add_sub_cancel] using
      cycIcc_eq_mul_simpleTransposition (n := n) (v := j) (w := w + 1) hj (by omega) (by omega)
  have heq : MonoidAlgebra.single (cycIcc n j w) (1 : k) +
      MonoidAlgebra.single (cycIcc n j (w + 1)) (1 : k) =
      MonoidAlgebra.single (cycIcc n j w) (1 : k) * sPlus k n w := by
    rw [hcyc, ← one_mul (1 : k), ← MonoidAlgebra.single_mul_single,
      sPlus_natCast_of_mem k (by omega) hw]
    simp only [mul_add, mul_one, add_comm]
  rw [heq]
  exact mul_sPlus_mem_HLeftIdeal k _ (Nat.cast_le.mpr hjw) hwm hmod

/-- For `j ∈ [n]`, `m ∈ [n + 1]`, `j < m`, and `m ≢ j (mod 2)`,
we have `s_m^+ * t_j ∈ H_{m-1,j}`. -/
theorem sPlus_mul_somewhereToBelow_mem (k : Type*) [CommRing k] {n j : ℕ} {m : ℤ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n + 1)
    (hjm : (j : ℤ) < m) (hmod : ¬(m ≡ j [ZMOD 2])) :
    sPlus k n m * somewhereToBelow k n j ∈ HLeftIdeal k n (m - 1) j := by
  by_cases htop : m = n + 1
  · rw [htop, add_sub_cancel_right,
      HLeftIdeal_eq_top_of_not_mem k (by omega) (Nat.cast_le.mpr hjn)]
    exact Submodule.mem_top
  · let kNat : ℕ := m.toNat
    have hk_eq : (kNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have hjk : j < kNat := by omega
    have hsplit : Finset.Icc j n = Finset.Icc j kNat ∪ Finset.Icc (kNat + 1) n := by
      ext w; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc j kNat) (Finset.Icc (kNat + 1) n) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
        simp only [Finset.mem_Icc] at hw1 hw2; omega
    rw [somewhereToBelow_eq_sum k hj hjn, hsplit, Finset.sum_union hdisj, mul_add]
    refine Ideal.add_mem _ ?_ ?_
    · refine Ideal.mul_mem_left _ _ ?_
      let d := (kNat + 1 - j) / 2
      have hd : kNat + 1 - j = 2 * d := by dsimp only [Int.ModEq] at hmod; omega
      have hIco : Finset.Icc j kNat = Finset.Ico j (j + 2 * d) := by
        ext w; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIco, sum_Ico_add_two_mul]
      refine sum_mem fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      refine two_cycIcc_mem_HLeftIdeal k hj (by omega) (by omega) (by omega) ?_
      dsimp only [Int.ModEq] at hmod ⊢; omega
    · rw [Finset.mul_sum]
      refine sum_mem fun w hw ↦ ?_
      rw [Finset.mem_Icc] at hw
      rw [← hk_eq, sPlus_mul_cycIcc k hj hjk hw.1 hw.2, hk_eq]
      exact mul_sPlus_mem_HLeftIdeal k _ (by omega) le_rfl (Int.ModEq.refl _)

/-- For `j ∈ [n]`, `m ∈ [n + 1]`, `j < m`, and `m ≡ j (mod 2)`, we have
`s_m^+ * (t_j - 1) ∈ H_{m-1,j}`. -/
theorem sPlus_mul_somewhereToBelow_sub_one_mem (k : Type*) [CommRing k] {n j : ℕ} {m : ℤ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n + 1)
    (hjm : (j : ℤ) < m) (hmod : m ≡ j [ZMOD 2]) :
    sPlus k n m * (somewhereToBelow k n j - 1) ∈ HLeftIdeal k n (m - 1) j := by
  by_cases htop : m = n + 1
  · rw [htop, add_sub_cancel_right,
      HLeftIdeal_eq_top_of_not_mem k (by omega) (Nat.cast_le.mpr hjn)]
    exact Submodule.mem_top
  · let kNat : ℕ := m.toNat
    have hk_eq : (kNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have hjk : j < kNat := by omega
    have hIcc1 : Finset.Icc j n = insert j (Finset.Icc (j + 1) n) := by
      ext w; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have ht_sub : somewhereToBelow k n j - 1 =
        ∑ w ∈ Finset.Icc (j + 1) n, MonoidAlgebra.single (cycIcc n j w) (1 : k) := by
      rw [somewhereToBelow_eq_sum k hj hjn, hIcc1, Finset.sum_insert (by simp), cycIcc_self,
        ← MonoidAlgebra.one_def, add_sub_cancel_left]
    have hsplit : Finset.Icc (j + 1) n = Finset.Icc (j + 1) kNat ∪ Finset.Icc (kNat + 1) n := by
      ext w; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (j + 1) kNat) (Finset.Icc (kNat + 1) n) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
        simp only [Finset.mem_Icc] at hw1 hw2; omega
    rw [ht_sub, hsplit, Finset.sum_union hdisj, mul_add]
    refine Ideal.add_mem _ ?_ ?_
    · refine Ideal.mul_mem_left _ _ ?_
      let d := (kNat - j) / 2
      have hd : kNat - j = 2 * d := by dsimp only [Int.ModEq] at hmod; omega
      have hIco : Finset.Icc (j + 1) kNat = Finset.Ico (j + 1) (j + 1 + 2 * d) := by
        ext w; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIco, sum_Ico_add_two_mul]
      refine sum_mem fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      refine two_cycIcc_mem_HLeftIdeal k hj (by omega) (by omega) (by omega) ?_
      dsimp only [Int.ModEq] at hmod ⊢; omega
    · rw [Finset.mul_sum]
      refine sum_mem fun w hw ↦ ?_
      rw [Finset.mem_Icc] at hw
      rw [← hk_eq, sPlus_mul_cycIcc k hj hjk hw.1 hw.2, hk_eq]
      exact mul_sPlus_mem_HLeftIdeal k _ (by omega) le_rfl (Int.ModEq.refl _)

/-- For `2 ≤ j ≤ n` and `u ∈ [n]` with `j - 1 ≤ u` and `u ≡ j - 1 (mod 2)`, we have
`s_u^+ * (t_j - (t_{j-1} - 1)) ∈ H_{u-1,j}`. -/
theorem sPlus_mul_diff_mem (k : Type*) [CommRing k] {n j u : ℕ}
    (hj : 2 ≤ j) (hjn : j ≤ n) (hu1 : 1 ≤ u) (hun : u ≤ n)
    (hj_le : (j : ℤ) - 1 ≤ u) (hmod : (u : ℤ) ≡ (j : ℤ) - 1 [ZMOD 2]) :
    sPlus k n u * (somewhereToBelow k n j - (somewhereToBelow k n (j - 1) - 1)) ∈
      HLeftIdeal k n ((u : ℤ) - 1) j := by
  by_cases heq : u = j - 1
  · subst heq; rw [sPlus_pred_mul_sub k hj hjn]; exact Ideal.zero_mem _
  · have hju : (j : ℤ) < u := by
      have hne : u ≠ j := fun huv ↦ by subst huv; dsimp only [Int.ModEq] at hmod; omega
      omega
    have hnotmod : ¬((u : ℤ) ≡ j [ZMOD 2]) := by dsimp only [Int.ModEq] at hmod ⊢; omega
    have ha := sPlus_mul_somewhereToBelow_mem k (by omega) hjn (by omega) (by omega) hju hnotmod
    have hb_mod : (u : ℤ) ≡ ((j - 1 : ℕ) : ℤ) [ZMOD 2] := by
      rwa [Nat.cast_sub (by omega), Nat.cast_one]
    have hb := sPlus_mul_somewhereToBelow_sub_one_mem k (n := n) (j := j - 1) (by omega)
      (by omega) (by omega) (by omega) (by omega) hb_mod
    have hideal : HLeftIdeal k n ((u : ℤ) - 1) (j - 1 : ℕ) = HLeftIdeal k n ((u : ℤ) - 1) j := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine HLeftIdeal_sub_one_eq k n ?_
      dsimp only [Int.ModEq] at hmod ⊢; omega
    rw [hideal] at hb
    rw [mul_sub]
    exact Submodule.sub_mem _ ha hb

private def mulRightIdeal {R : Type*} [Ring R] (y : R) (I : Ideal R) : Ideal R where
  carrier := { z | z * y ∈ I }
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred] at ha hb ⊢; rw [add_mul]; exact Ideal.add_mem _ ha hb
  zero_mem' := by rw [Set.mem_ofPred, zero_mul]; exact Ideal.zero_mem _
  smul_mem' a {x} hx := by
    rw [Set.mem_ofPred] at hx ⊢; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ a hx

/-- For `1 < j ≤ n`, `m ∈ [n + 1]`, `j ≤ m`, and `m ≡ j (mod 2)`, we have
`s_m^+ * [t_{j-1}, t_j] ∈ H_{m-2,j}`. -/
theorem sPlus_mul_lie_pred_mem (k : Type*) [CommRing k] {n j : ℕ} {m : ℤ}
    (hj1 : 1 < j) (hjn : j ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n + 1)
    (hjm : (j : ℤ) ≤ m) (hmod : m ≡ j [ZMOD 2]) :
    sPlus k n m * ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ ∈
      HLeftIdeal k n (m - 2) j := by
  have hcomm : ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ =
      somewhereToBelow k n (j - 1) *
        (somewhereToBelow k n j - (somewhereToBelow k n (j - 1) - 1)) := by
    have h := lie_somewhereToBelow_succ k (n := n) (i := j - 1) (by omega) (by omega)
    rwa [show j - 1 + 1 = j by omega] at h
  rw [hcomm, ← mul_assoc]
  have hnotmod : ¬(m ≡ ((j - 1 : ℕ) : ℤ) [ZMOD 2]) := by
    dsimp only [Int.ModEq] at hmod ⊢; omega
  have hmem := sPlus_mul_somewhereToBelow_mem k (by omega) (by omega) hm1 hmn (by omega) hnotmod
  let diff := somewhereToBelow k n j - (somewhereToBelow k n (j - 1) - 1)
  have hle : HLeftIdeal k n (m - 1) (j - 1 : ℕ) ≤
      mulRightIdeal diff (HLeftIdeal k n (m - 2) j) := by
    rw [HLeftIdeal_def]
    refine iSup₂_le fun u hu ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    rw [Ideal.span_singleton_le_iff_mem]
    change sPlus k n u * diff ∈ HLeftIdeal k n (m - 2) j
    let uNat : ℕ := u.toNat
    have hu_eq : (uNat : ℤ) = u := Int.toNat_of_nonneg (by omega)
    have hum : (uNat : ℤ) - 1 ≤ m - 2 := by omega
    have hum_mod : (uNat : ℤ) - 1 ≡ m - 2 [ZMOD 2] := by
      have := hu.2; dsimp only [Int.ModEq] at this ⊢; omega
    have hu_diff : sPlus k n uNat * diff ∈ HLeftIdeal k n ((uNat : ℤ) - 1) j :=
      sPlus_mul_diff_mem k (by omega) hjn (by omega) (by omega) (by omega) (by
        have := hu.2; dsimp only [Int.ModEq] at hmod this ⊢; omega)
    rw [hu_eq] at hu_diff hum hum_mod
    exact HLeftIdeal_mono_left k n j hum hum_mod hu_diff
  exact hle hmem

/-- Left ideal closure `H_{m,j} * [t_i, t_j] ⊆ H_{m-2,j}` for `i ≤ j` and `m ≡ j (mod 2)`. -/
theorem mul_lie_mem_HLeftIdeal (k : Type*) [CommRing k] {n i j : ℕ} {m : ℤ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n + 1)
    (hmod : m ≡ j [ZMOD 2]) :
    ∀ x ∈ HLeftIdeal k n m j,
      x * ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ ∈ HLeftIdeal k n (m - 2) j := by
  intro x hx
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [Ring.lie_def, sub_self, mul_zero]; exact Ideal.zero_mem _
  · let mNat : ℕ := m.toNat
    have hm_eq : (mNat : ℤ) = m := Int.toNat_of_nonneg (le_trans zero_le_one hm1)
    let y := ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆
    have hle : HLeftIdeal k n m j ≤ mulRightIdeal y (HLeftIdeal k n (m - 2) j) := by
      rw [HLeftIdeal_def]
      refine iSup₂_le fun u hu ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc, ← hm_eq] at hu
      rw [Ideal.span_singleton_le_iff_mem]
      change sPlus k n u * y ∈ HLeftIdeal k n (m - 2) j
      let a : MonoidAlgebra k (Equiv.Perm (Fin n)) :=
        ((List.Ico i (j - 1)).map
          (fun r ↦ MonoidAlgebra.single (simpleTransposition n r) (1 : k))).prod
      have hy_eq : y = a * ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ :=
        lie_somewhereToBelow_eq_prod_mul_lie k hi hlt hjn
      have hcomm : sPlus k n u * a = a * sPlus k n u := by
        by_cases hu_mem : 1 ≤ u ∧ u < n
        · rw [sPlus_of_mem k hu_mem.1 hu_mem.2]
          have hs_comm : Commute (MonoidAlgebra.single (simpleTransposition n u.toNat) (1 : k))
              a := by
            refine Commute.list_prod_right _ _ fun b hb ↦ ?_
            rw [List.mem_map] at hb; rcases hb with ⟨r, hr, rfl⟩; rw [List.Ico.mem] at hr
            exact MonoidAlgebra.single_commute_single
              (commute_simpleTransposition (Or.inr (by omega))) (Commute.one_left 1)
          rw [add_mul, mul_add, one_mul, mul_one, hs_comm.eq]
        · rw [sPlus_of_not_mem k hu_mem, one_mul, mul_one]
      have hsub := sPlus_mul_lie_pred_mem k (by omega) hjn (by omega)
        (by have := hu.1.2; omega) hu.1.1 (by
          have := hu.2; dsimp only [Int.ModEq] at this hmod ⊢; omega)
      rw [hy_eq, ← mul_assoc, hcomm, mul_assoc]
      exact Ideal.mul_mem_left _ a
        (HLeftIdeal_mono_left k n j (by omega) (by
          have := hu.2; dsimp only [Int.ModEq] at this hmod ⊢; omega) hsub)
    exact hle hx

end Section8_2

section Section8_3

/-- The unique integer `r ∈ {n, n + 1}` congruent to `j` modulo `2`. -/
def rightParityTop (n j : ℕ) : ℤ :=
  if (n : ℤ) ≡ j [ZMOD 2] then n else n + 1

/-- Definitional unfolding of `rightParityTop`. -/
theorem rightParityTop_def (n j : ℕ) :
    rightParityTop n j = if (n : ℤ) ≡ j [ZMOD 2] then (n : ℤ) else (n : ℤ) + 1 := by
  rfl

/-- Parity congruence `rightParityTop n j ≡ j [ZMOD 2]`. -/
theorem rightParityTop_modEq (n j : ℕ) : rightParityTop n j ≡ (j : ℤ) [ZMOD 2] := by
  rw [rightParityTop_def]
  split_ifs with h
  · exact h
  · dsimp only [Int.ModEq] at h ⊢; omega

/-- Lower bound `n ≤ rightParityTop n j`. -/
theorem le_rightParityTop (n j : ℕ) : (n : ℤ) ≤ rightParityTop n j := by
  rw [rightParityTop_def]; split_ifs <;> omega

/-- Upper bound `rightParityTop n j ≤ n + 1`. -/
theorem rightParityTop_le (n j : ℕ) : rightParityTop n j ≤ (n : ℤ) + 1 := by
  rw [rightParityTop_def]; split_ifs <;> omega

/-- Any product of `m` commutators `[t_{i_1}, t_j] ⋯ [t_{i_m}, t_j]` with `i_r ∈ [j]` belongs
to `H_{r - 2m, j}` where `r = rightParityTop n j`. -/
theorem list_prod_lie_mem_HLeftIdeal (k : Type*) [CommRing k] {n j : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) :
    ∀ l : List ℕ, (∀ i ∈ l, 1 ≤ i ∧ i ≤ j) →
      (l.map (fun i ↦ ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆)).prod ∈
        HLeftIdeal k n (rightParityTop n j - 2 * l.length) j := by
  intro l
  have hj' : (1 : ℤ) ≤ j := Nat.cast_le.mpr hj
  induction l using List.reverseRecOn with
  | nil =>
    intro _
    simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.cast_zero, mul_zero, sub_zero]
    rw [HLeftIdeal_eq_top_of_not_mem k (by have := le_rightParityTop n j; omega)
      (le_trans (Nat.cast_le.mpr hjn) (le_rightParityTop n j))]
    exact Submodule.mem_top
  | append_singleton l a ih =>
    intro ha
    have hl : ∀ i ∈ l, 1 ≤ i ∧ i ≤ j := fun i hi ↦ ha i (List.mem_append_left [a] hi)
    have ha_mem : 1 ≤ a ∧ a ≤ j := ha a (List.mem_append_right l (List.mem_singleton_self a))
    have ih_mem := ih hl
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
      show rightParityTop n j - 2 * ((l.length : ℤ) + 1) =
        (rightParityTop n j - 2 * l.length) - 2 by ring]
    let m : ℤ := rightParityTop n j - 2 * l.length
    by_cases hm : m ≤ 0
    · have hbot : HLeftIdeal k n m j = ⊥ := HLeftIdeal_eq_bot_of_lt k n (by omega)
      have hzero : (l.map (fun i ↦ ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆)).prod = 0 := by
        change _ ∈ HLeftIdeal k n m j at ih_mem
        rwa [hbot] at ih_mem
      rw [hzero, zero_mul]
      exact Ideal.zero_mem _
    · have hmod : m ≡ (j : ℤ) [ZMOD 2] := by
        have hr := rightParityTop_modEq n j
        dsimp only [m, Int.ModEq] at hr ⊢; omega
      exact mul_lie_mem_HLeftIdeal k ha_mem.1 ha_mem.2 hjn (by omega)
        (by have := rightParityTop_le n j; omega) hmod _ ih_mem

/-- Indexed `Fin m` formulation of `list_prod_lie_mem_HLeftIdeal`. -/
theorem fin_prod_lie_mem_HLeftIdeal (k : Type*) [CommRing k] {n j m : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (idx : Fin m → ℕ) (hidx : ∀ a, 1 ≤ idx a ∧ idx a ≤ j) :
    (List.ofFn (fun a : Fin m ↦ ⁅somewhereToBelow k n (idx a), somewhereToBelow k n j⁆)).prod ∈
      HLeftIdeal k n (rightParityTop n j - 2 * m) j := by
  have h := list_prod_lie_mem_HLeftIdeal k hj hjn (List.ofFn idx) (fun i hi ↦ by
    rw [List.mem_ofFn] at hi; rcases hi with ⟨a, rfl⟩; exact hidx a)
  rw [List.length_ofFn, List.map_ofFn] at h
  exact h

/-- Vanishing of a `List`-indexed product `[t_{i_1}, t_j] ⋯ [t_{i_m}, t_j]` when
`i_r ∈ [j]` and `n - j + 2 ≤ 2 * l.length`. -/
theorem list_prod_lie_eq_zero_of_two_mul_ge (k : Type*) [CommRing k] {n j : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (l : List ℕ) (hl : ∀ i ∈ l, 1 ≤ i ∧ i ≤ j)
    (hm : n - j + 2 ≤ 2 * l.length) :
    (l.map (fun i ↦ ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆)).prod = 0 := by
  have hmem := list_prod_lie_mem_HLeftIdeal k hj hjn l hl
  have hlt : rightParityTop n j - 2 * l.length < j := by have := rightParityTop_le n j; omega
  rwa [HLeftIdeal_eq_bot_of_lt k n hlt] at hmem

/-- Main right-bound theorem: any product `[t_{i_1}, t_j] ⋯ [t_{i_m}, t_j]` with
`i_1, …, i_m ∈ [j]` and `2 * m ≥ n - j + 2` equals `0`. -/
theorem right_bound (k : Type*) [CommRing k] {n j m : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) (hm : n - j + 2 ≤ 2 * m)
    (idx : Fin m → ℕ) (hidx : ∀ a, 1 ≤ idx a ∧ idx a ≤ j) :
    (List.ofFn (fun a : Fin m ↦
      ⁅somewhereToBelow k n (idx a), somewhereToBelow k n j⁆)).prod = 0 := by
  have hmem := fin_prod_lie_mem_HLeftIdeal k hj hjn idx hidx
  have hlt : rightParityTop n j - 2 * m < j := by have := rightParityTop_le n j; omega
  rwa [HLeftIdeal_eq_bot_of_lt k n hlt] at hmem

/-- Power vanishing `[t_i, t_j] ^ m = 0` when `1 ≤ i ≤ j ≤ n` and `n - j + 2 ≤ 2 * m`. -/
theorem lie_pow_eq_zero_of_le (k : Type*) [CommRing k] {n i j m : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n) (hm : n - j + 2 ≤ 2 * m) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ ^ m = 0 := by
  have h := right_bound k (by omega) hjn hm (fun _ : Fin m ↦ i) (fun _ ↦ ⟨hi, hij⟩)
  rwa [List.ofFn_const, List.prod_replicate] at h

/-- Power vanishing `[t_i, t_j] ^ m = 0` for arbitrary `i, j ∈ [n]` with `n - j + 2 ≤ 2 * m`. -/
theorem lie_pow_eq_zero_of_two_mul_ge (k : Type*) [CommRing k] {n i j m : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) (hm : n - j + 2 ≤ 2 * m) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ ^ m = 0 := by
  rcases le_or_gt i j with hij | hji
  · exact lie_pow_eq_zero_of_le k hi hij hjn hm
  · have hswap := lie_pow_eq_zero_of_le k hj hji.le hin (m := m) (by omega)
    have hskew : ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ =
        -⁅somewhereToBelow k n j, somewhereToBelow k n i⁆ := by
      simp only [Ring.lie_def, neg_sub]
    rw [hskew, neg_pow, hswap, mul_zero]

/-- Nilpotency `[t_i, t_j] ^ (⌈(n - j) / 2⌉ + 1) = 0` using the integer ceiling on `ℝ`. -/
theorem lie_pow_ceil_eq_zero (k : Type*) [CommRing k] {n i j : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ ^
      (Int.toNat (⌈((n : ℝ) - (j : ℝ)) / 2⌉ + 1)) = 0 := by
  have hceil_nonneg : (0 : ℤ) ≤ ⌈((n : ℝ) - (j : ℝ)) / 2⌉ :=
    Int.ceil_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr hjn])
  let m : ℕ := Int.toNat (⌈((n : ℝ) - (j : ℝ)) / 2⌉ + 1)
  have hm_int : (m : ℤ) = ⌈((n : ℝ) - (j : ℝ)) / 2⌉ + 1 := Int.toNat_of_nonneg (by omega)
  have hm_cast : (m : ℝ) = (⌈((n : ℝ) - (j : ℝ)) / 2⌉ : ℝ) + 1 := by exact_mod_cast hm_int
  have hreal : ((n - j + 2 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
    have hle := Int.le_ceil (((n : ℝ) - (j : ℝ)) / 2)
    rw [Nat.cast_add, Nat.cast_sub hjn, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat, hm_cast]
    linarith
  exact lie_pow_eq_zero_of_two_mul_ge k hi hin hj hjn (Nat.cast_le.mp hreal)

/-- Nilpotency `[t_i, t_j] ^ (⌈(n - j) / 2⌉₊ + 1) = 0` using `Nat.ceil` on `ℝ`. -/
theorem lie_pow_natCeil_eq_zero (k : Type*) [CommRing k] {n i j : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ ^
      (Nat.ceil (((n - j : ℕ) : ℝ) / 2) + 1) = 0 := by
  have hceil_nonneg : (0 : ℤ) ≤ ⌈((n : ℝ) - (j : ℝ)) / 2⌉ :=
    Int.ceil_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr hjn])
  rw [show Nat.ceil (((n - j : ℕ) : ℝ) / 2) + 1 =
    Int.toNat (⌈((n : ℝ) - (j : ℝ)) / 2⌉ + 1) by rw [Nat.cast_sub hjn, ← Int.ceil_toNat]; omega]
  exact lie_pow_ceil_eq_zero k hi hin hj hjn

end Section8_3

end Papers.arxiv_2309_05340
