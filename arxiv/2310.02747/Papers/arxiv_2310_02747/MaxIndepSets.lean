module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Arras, Felix Joos, "Independent
   Sets in Discrete Tori of Odd Sidelength", arXiv:2310.02747, https://arxiv.org/abs/2310.02747,
   DOI: https://doi.org/10.1137/24m1703288. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02747.Preliminaries

import Mathlib.Tactic.FinCases

/-!
# Maximum Independent Sets in Discrete Tori of Odd Sidelength

This module classifies and counts the maximum independent sets in the $n$-dimensional discrete
torus $\mathbb{Z}_m^n$ for odd $m \ge 3$ and $n \ge 1$, and establishes the intersection bound for
distinct maximum independent sets in $\mathbb{Z}_3^n$, from Section 3 of Patrick Arras and Felix
Joos, *Independent Sets in Discrete Tori of Odd Sidelength* (`arXiv:2310.02747`), proved under
standard Lean axioms.

## Main declarations

- **Upper bound on independent set size**: `card_indepSet_le_discreteTorus`,
  `indepNum_discreteTorus_le`.
- **Gap sets, signed coordinate sums, and the $\iota_n$ construction**: `gapSet`, `gapSet_def`,
  `mem_gapSet_iff`, `mem_gapSet_iff_val`, `card_gapSet`, `not_adj_of_mem_gapSet`,
  `iotaCoordSum`, `iotaCoordSum_def`, `iotaCoordSum_ones_eq_vertexClass`, `iotaFinset`,
  `iotaFinset_def`, `mem_iotaFinset_iff`, `isIndepSet_iotaFinset`, `card_iotaFinset`,
  `iotaFinset_mem_maxIndepFinsets`, `indepNum_discreteTorus`, `iotaMap`, `iotaMap_def`,
  `iotaMap_coe`, `iotaFinset_injective`, `iotaMap_injective`.
- **Disjointness characterization**: `disjoint_iotaFinset_implies`.
- **Bijectivity, enumeration, and torus automorphisms**: `iotaMap_bijective`,
  `maxIndepCount_discreteTorus`, `iotaFinset_zero_ones_eq_biUnion_classSet`,
  `iotaFinset_one_ones_eq_biUnion_classSet`, `torusShiftIso`, `torusShiftIso_def`,
  `torusShiftIso_apply`, `torusShiftIso_symm_apply`, `map_iotaFinset_zero_ones`,
  `exists_torusIso_image_iota_eq`.
- **Intersection bound in $\mathbb{Z}_3^n$**: `card_inter_maxIndep_three_le_real`,
  `card_inter_maxIndep_three_le`.

## Source correspondence

Corresponds to `indepsets_odd_tori.tex` (`arXiv:2310.02747`),
Section 3 (`Lower bounds`):
- `\label{lem: max size of maxindepset}`: `card_indepSet_le_discreteTorus`,
  `indepNum_discreteTorus_le`.
- `\label{lem: generate maxindepsets}`: `gapSet`, `iotaCoordSum`, `iotaFinset`, `iotaMap`,
  `isIndepSet_iotaFinset`, `card_iotaFinset`, `iotaFinset_mem_maxIndepFinsets`,
  `indepNum_discreteTorus`, `iotaMap_injective`, `iotaFinset_injective`.
- `\label{lem: only disjoint if shifted}`: `disjoint_iotaFinset_implies`.
- `\label{lem: no further maxindepsets}`: `iotaMap_bijective`, `maxIndepCount_discreteTorus`,
  `torusShiftIso`, `map_iotaFinset_zero_ones`, `exists_torusIso_image_iota_eq`.
- `\label{lem: intersection maxindepsets}`: `card_inter_maxIndep_three_le_real`,
  `card_inter_maxIndep_three_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_02747

/-! ### 1. Upper Bound on Independent Sets in $\mathbb{Z}_m^n$ -/

section UpperBound

private lemma fin_add_one_ne_self_of_two_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) (a : Fin m) :
    a + 1 ≠ a := by
  intro h
  have h1 : (1 : Fin m) = 0 := by
    calc (1 : Fin m) = (a + 1) - a := (add_sub_cancel_left a 1).symm
      _ = a - a := by rw [h]
      _ = 0 := sub_self a
  have hv := congrArg Fin.val h1
  change 1 % m = 0 % m at hv
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hv
  omega

private lemma cycleGraph_adj_add_one_of_two_le {m : ℕ} [NeZero m] (hm : 2 ≤ m) (v : Fin m) :
    (SimpleGraph.cycleGraph m).Adj v (v + 1) := by
  rcases m with _ | _ | k
  · omega
  · omega
  · rw [SimpleGraph.cycleGraph_adj]
    right
    simp

private lemma card_indepSet_cycleGraph_le {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {J : Finset (Fin m)} (hJ : (SimpleGraph.cycleGraph m).IsIndepSet (J : Set (Fin m))) :
    J.card ≤ m / 2 := by
  let J' : Finset (Fin m) := J.map (Equiv.subRight (1 : Fin m)).toEmbedding
  have hdisj : Disjoint J J' := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    rcases Finset.mem_map.mp hv' with ⟨w, hw, hvw⟩
    change w - 1 = v at hvw
    have hw_eq : w = v + 1 := eq_add_of_sub_eq hvw
    have hne : v ≠ v + 1 := (fin_add_one_ne_self_of_two_le hm v).symm
    exact hJ hv (hw_eq ▸ hw) hne (cycleGraph_adj_add_one_of_two_le hm v)
  have hle : (J ∪ J').card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Fintype.card_fin] at hle
  omega

/-- Every independent set in $\mathbb{Z}_m^n$ ($m \ge 2$, $n \ge 1$) has cardinality at most
$m^{n-1} \lfloor m/2 \rfloor$. -/
theorem card_indepSet_le_discreteTorus {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {I : Finset (Fin n → Fin m)}
    (hI : (discreteTorus m n).IsIndepSet (I : Set (Fin n → Fin m))) :
    I.card ≤ m ^ (n - 1) * (m / 2) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero =>
    let J : Finset (Fin m) := I.map (torusOneIso m).toEquiv.toEmbedding
    have hJ : (SimpleGraph.cycleGraph m).IsIndepSet (J : Set (Fin m)) := by
      intro a ha b hb hab hadj
      rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h ↦ hab (congrArg (torusOneIso m) h)
      exact hI hu hv huv ((torusOneIso m).map_adj_iff.mp hadj)
    simpa [J] using card_indepSet_cycleGraph_le hm hJ
  | succ k ih =>
    have hsum : I.card = ∑ q : Fin m, (sliceFinset I q).card := card_eq_sum_card_sliceFinset I
    have hterm : ∀ q : Fin m, (sliceFinset I q).card ≤ m ^ k * (m / 2) := fun q ↦ by
      simpa using ih (by omega) (isIndepSet_sliceFinset hI q)
    calc I.card
        = ∑ q : Fin m, (sliceFinset I q).card := hsum
      _ ≤ ∑ _q : Fin m, m ^ k * (m / 2) := Finset.sum_le_sum fun q _ ↦ hterm q
      _ = m * (m ^ k * (m / 2)) := by simp [Finset.sum_const]
      _ = m ^ (k + 1 + 1 - 1) * (m / 2) := by rw [Nat.add_sub_cancel]; ring

/-- Upper bound on the independence number $\alpha(\mathbb{Z}_m^n) \le m^{n-1} \lfloor m/2 \rfloor$
for $m \ge 2$ and $n \ge 1$. -/
theorem indepNum_discreteTorus_le {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (discreteTorus m n).indepNum ≤ m ^ (n - 1) * (m / 2) := by
  obtain ⟨I, hI⟩ := (discreteTorus m n).exists_isNIndepSet_indepNum
  exact hI.card_eq ▸ card_indepSet_le_discreteTorus hm hn hI.isIndepSet

end UpperBound

/-! ### 2. The $\iota_n$ Construction and Lower Bound on $\alpha(\mathbb{Z}_m^n)$ -/

section IotaConstruction

/-- The gap set $\{q, q+2, \dots, q+m-3\} \subseteq \mathbb{Z}_m$ of cardinality
$\lfloor m/2 \rfloor$ starting at `q`. -/
def gapSet (m : ℕ) [NeZero m] (q : Fin m) : Finset (Fin m) :=
  (Finset.range (m / 2)).image fun k ↦ q + Fin.ofNat m (2 * k)

/-- Definitional unfolding of `gapSet`. -/
lemma gapSet_def (m : ℕ) [NeZero m] (q : Fin m) :
    gapSet m q = (Finset.range (m / 2)).image fun k ↦ q + Fin.ofNat m (2 * k) := rfl

@[simp, grind =]
lemma mem_gapSet_iff {m : ℕ} [NeZero m] (q a : Fin m) :
    a ∈ gapSet m q ↔ ∃ k < m / 2, q + Fin.ofNat m (2 * k) = a := by
  simp [gapSet_def]

private lemma odd_eq_two_mul_div_add_one {m : ℕ} (hodd : Odd m) : m = 2 * (m / 2) + 1 := by
  rcases hodd with ⟨r, rfl⟩
  omega

private lemma ofNat_add_ofNat (m : ℕ) [NeZero m] (a b : ℕ) :
    Fin.ofNat m (a + b) = Fin.ofNat m a + Fin.ofNat m b :=
  Fin.ext (by simp [Fin.val_add, Nat.add_mod])

private lemma fin_two_eq_one_add_one {m : ℕ} [NeZero m] : (2 : Fin m) = 1 + 1 := by
  change Fin.ofNat m (1 + 1) = Fin.ofNat m 1 + Fin.ofNat m 1
  exact ofNat_add_ofNat m 1 1

private lemma fin_three_eq {m : ℕ} [NeZero m] : (3 : Fin m) = 1 + 1 + 1 := by
  change Fin.ofNat m (1 + 1 + 1) = Fin.ofNat m 1 + Fin.ofNat m 1 + Fin.ofNat m 1
  rw [ofNat_add_ofNat, ofNat_add_ofNat]

private lemma val_neg_ofNat {m : ℕ} [NeZero m] {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    (-Fin.ofNat m k).val = m - k := by
  have hne : Fin.ofNat m k ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt hkm] at hv
    omega
  rw [Fin.val_neg]
  split_ifs with h0
  · exact False.elim (hne h0)
  · rw [Fin.val_ofNat, Nat.mod_eq_of_lt hkm]

/-- Value-level characterization of membership in `gapSet m q` for odd `m`. -/
lemma mem_gapSet_iff_val {m : ℕ} [NeZero m] (hodd : Odd m) (q a : Fin m) :
    a ∈ gapSet m q ↔ (a - q).val < m - 1 ∧ Even (a - q).val := by
  have hm_eq := odd_eq_two_mul_div_add_one hodd
  rw [mem_gapSet_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hlt : 2 * k < m - 1 := by omega
    have hsub : ((q + Fin.ofNat m (2 * k)) - q).val = 2 * k := by
      rw [add_sub_cancel_left, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsub]
    exact ⟨hlt, even_two_mul k⟩
  · rintro ⟨hlt, heven⟩
    rcases heven with ⟨k, hk⟩
    have h2k : (a - q).val = 2 * k := by omega
    refine ⟨k, by omega, ?_⟩
    have hcast : Fin.ofNat m (2 * k) = a - q :=
      Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), h2k])
    rw [hcast, add_sub_cancel]

/-- For every positive `m`, `gapSet m q` has cardinality `m / 2`. -/
lemma card_gapSet {m : ℕ} [NeZero m] (q : Fin m) :
    (gapSet m q).card = m / 2 := by
  rw [gapSet_def, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
  have hsub : Fin.ofNat m (2 * k₁) = Fin.ofNat m (2 * k₂) := add_left_cancel heq
  have hval := congrArg Fin.val hsub
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- No two elements of `gapSet m q` are adjacent in `cycleGraph m` for odd `m ≥ 3`. -/
lemma not_adj_of_mem_gapSet {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) {q a b : Fin m}
    (ha : a ∈ gapSet m q) (hb : b ∈ gapSet m q) :
    ¬ (SimpleGraph.cycleGraph m).Adj a b := by
  rw [mem_gapSet_iff_val hodd] at ha hb
  rcases ha with ⟨ha_lt, ha_even⟩
  rcases hb with ⟨hb_lt, hb_even⟩
  have hadj_iff : ∀ x y : Fin m, (x - q).val < m - 1 → (y - q).val < m - 1 →
      Even (x - q).val → Even (y - q).val → x - y ≠ 1 := by
    intro x y hx_lt hy_lt hx_ev hy_ev hxy
    have hdiff : (x - q) - (y - q) = 1 := by
      calc (x - q) - (y - q) = x - y := by abel
        _ = 1 := hxy
    have h1 : (1 : Fin m).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have hv : ((x - q) - (y - q)).val = 1 := by
      rw [← h1]
      exact congrArg Fin.val hdiff
    rcases le_or_gt (y - q) (x - q) with hle | hlt
    · rw [Fin.sub_val_of_le hle] at hv
      rcases hx_ev with ⟨rx, hrx⟩
      rcases hy_ev with ⟨ry, hry⟩
      omega
    · have hsub := Fin.coe_sub_iff_lt.mpr hlt
      change ((x - q) - (y - q)).val = m + (x - q).val - (y - q).val at hsub
      rw [hsub] at hv
      omega
  rcases m with _ | _ | k
  · omega
  · omega
  · rw [SimpleGraph.cycleGraph_adj]
    rintro (h | h)
    · exact hadj_iff a b ha_lt hb_lt ha_even hb_even h
    · exact hadj_iff b a hb_lt ha_lt hb_even ha_even h

private lemma mem_gapSet_add_iff {m : ℕ} [NeZero m] (q s a : Fin m) :
    a + s ∈ gapSet m (q + s) ↔ a ∈ gapSet m q := by
  simp only [mem_gapSet_iff]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h
  · calc q + Fin.ofNat m (2 * k) = (q + s + Fin.ofNat m (2 * k)) - s := by abel
      _ = (a + s) - s := by rw [h]
      _ = a := add_sub_cancel_right a s
  · calc q + s + Fin.ofNat m (2 * k) = (q + Fin.ofNat m (2 * k)) + s := by abel
      _ = a + s := by rw [h]

private lemma self_mem_gapSet {m : ℕ} [NeZero m] (hm : 2 ≤ m) (q : Fin m) : q ∈ gapSet m q :=
  (mem_gapSet_iff q q).mpr ⟨0, by omega, by simp⟩

private lemma not_sub_one_mem_gapSet {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m)
    (q : Fin m) : q - 1 ∉ gapSet m q := by
  rw [mem_gapSet_iff_val hodd]
  have h1 : (q - 1 : Fin m) - q = -Fin.ofNat m 1 := by
    change (q - 1 : Fin m) - q = -(1 : Fin m); abel
  rw [h1, val_neg_ofNat (by omega) (by omega)]
  omega

private lemma not_sub_two_mem_gapSet {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m)
    (q : Fin m) : q - 2 ∉ gapSet m q := by
  rw [mem_gapSet_iff_val hodd]
  have h2 : (q - 2 : Fin m) - q = -Fin.ofNat m 2 := by
    change (q - 2 : Fin m) - q = -(2 : Fin m); rw [fin_two_eq_one_add_one]; abel
  rw [h2, val_neg_ofNat (by omega) (by omega)]
  rintro ⟨_, ⟨r, hr⟩⟩
  rcases hodd with ⟨k, rfl⟩
  omega

/-- The signed coordinate sum $v_1 + \sum_{i=1}^{n-1} \varepsilon_i v_{i+1} \pmod m$. -/
def iotaCoordSum {m n : ℕ} [NeZero m] (hn : 1 ≤ n) (ε : Fin (n - 1) → ℤˣ)
    (v : Fin n → Fin m) : Fin m :=
  v ⟨0, hn⟩ + ∑ i : Fin (n - 1), (ε i : ℤ) • v ⟨i.1 + 1, by omega⟩

/-- Definitional unfolding of `iotaCoordSum`. -/
lemma iotaCoordSum_def {m n : ℕ} [NeZero m] (hn : 1 ≤ n) (ε : Fin (n - 1) → ℤˣ)
    (v : Fin n → Fin m) :
    iotaCoordSum hn ε v = v ⟨0, hn⟩ + ∑ i : Fin (n - 1), (ε i : ℤ) • v ⟨i.1 + 1, by omega⟩ :=
  rfl

@[simp]
lemma iotaCoordSum_ones_eq_vertexClass {m n : ℕ} [NeZero m] (hn : 1 ≤ n) (v : Fin n → Fin m) :
    iotaCoordSum hn (fun _ ↦ 1) v = vertexClass v := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [iotaCoordSum_def, vertexClass_def, Fin.sum_univ_succ]
  simp only [Units.val_one, one_smul]
  rfl

private lemma iotaCoordSum_single_zero {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (ε : Fin (n - 1) → ℤˣ) (a : Fin m) :
    iotaCoordSum hn ε (fun j : Fin n ↦ if j.1 = 0 then a else 0) = a := by
  simp [iotaCoordSum_def]

private lemma iotaCoordSum_pair {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (ε : Fin (n - 1) → ℤˣ) (a b : Fin m) (i₀ : Fin (n - 1)) :
    iotaCoordSum hn ε (fun j : Fin n ↦ if j.1 = 0 then a else if j.1 = i₀.1 + 1 then b else 0) =
      a + (ε i₀ : ℤ) • b := by
  rw [iotaCoordSum_def, Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    have hne : i.1 ≠ i₀.1 := Fin.val_ne_of_ne hi
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ i₀))

private lemma iotaCoordSum_snoc {m k : ℕ} [NeZero m] (ε : Fin k → ℤˣ) (e : ℤˣ)
    (u : Fin (k + 1) → Fin m) (q : Fin m) :
    iotaCoordSum (by omega : 1 ≤ k + 2) (Fin.snoc ε e) (Fin.snoc u q) =
      iotaCoordSum (by omega : 1 ≤ k + 1) ε u + (e : ℤ) • q := by
  rw [iotaCoordSum_def, iotaCoordSum_def]
  have h0 : (Fin.snoc u q : Fin (k + 2) → Fin m) ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
    change (Fin.snoc u q : Fin (k + 2) → Fin m) (⟨0, by omega⟩ : Fin (k + 1)).castSucc =
      u ⟨0, by omega⟩
    rw [Fin.snoc_castSucc]
  rw [h0]
  change u ⟨0, by omega⟩ +
      ∑ i : Fin (k + 1), ((Fin.snoc ε e : Fin (k + 1) → ℤˣ) i : ℤ) •
        (Fin.snoc u q : Fin (k + 2) → Fin m) ⟨i.1 + 1, by omega⟩ =
    u ⟨0, by omega⟩ + (∑ i : Fin k, (ε i : ℤ) • u ⟨i.1 + 1, by omega⟩) + (e : ℤ) • q
  rw [Fin.sum_univ_castSucc, ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he : (Fin.snoc ε e : Fin (k + 1) → ℤˣ) i.castSucc = ε i := Fin.snoc_castSucc _ _ _
    have hu : (Fin.snoc u q : Fin (k + 2) → Fin m) ⟨i.castSucc.1 + 1, by omega⟩ =
        u ⟨i.1 + 1, by omega⟩ := by
      change (Fin.snoc u q : Fin (k + 2) → Fin m)
          (⟨i.1 + 1, by omega⟩ : Fin (k + 1)).castSucc = u ⟨i.1 + 1, by omega⟩
      rw [Fin.snoc_castSucc]
    rw [he, hu]
  · have he : (Fin.snoc ε e : Fin (k + 1) → ℤˣ) (Fin.last k) = e := Fin.snoc_last _ _
    have hq : (Fin.snoc u q : Fin (k + 2) → Fin m) ⟨(Fin.last k).1 + 1, by omega⟩ = q := by
      change (Fin.snoc u q : Fin (k + 2) → Fin m) (Fin.last (k + 1)) = q
      rw [Fin.snoc_last]
    rw [he, hq]

/-- The candidate maximum independent set $\iota_n(q, \varepsilon)$ in $\mathbb{Z}_m^n$. -/
def iotaFinset (m n : ℕ) [NeZero m] (hn : 1 ≤ n) (x : Fin m × (Fin (n - 1) → ℤˣ)) :
    Finset (Fin n → Fin m) :=
  Finset.univ.filter fun v ↦ iotaCoordSum hn x.2 v ∈ gapSet m x.1

/-- Definitional unfolding of `iotaFinset`. -/
lemma iotaFinset_def (m n : ℕ) [NeZero m] (hn : 1 ≤ n) (x : Fin m × (Fin (n - 1) → ℤˣ)) :
    iotaFinset m n hn x = Finset.univ.filter fun v ↦ iotaCoordSum hn x.2 v ∈ gapSet m x.1 := rfl

@[simp, grind =]
lemma mem_iotaFinset_iff {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (x : Fin m × (Fin (n - 1) → ℤˣ)) (v : Fin n → Fin m) :
    v ∈ iotaFinset m n hn x ↔ iotaCoordSum hn x.2 v ∈ gapSet m x.1 := by
  simp [iotaFinset_def]

private lemma cycleGraph_adj_iotaCoordSum {m n : ℕ} [NeZero m] (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ε : Fin (n - 1) → ℤˣ) {u v : Fin n → Fin m} (hadj : (discreteTorus m n).Adj u v) :
    (SimpleGraph.cycleGraph m).Adj (iotaCoordSum hn ε u) (iotaCoordSum hn ε v) := by
  rw [discreteTorus_adj_iff hm] at hadj
  rcases hadj with ⟨j, hdiff, heq⟩
  have hsub_eq : ∃ s : ℤˣ, iotaCoordSum hn ε u - iotaCoordSum hn ε v = (s : ℤ) • (u j - v j) := by
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
      have hsum : (∑ i : Fin (n - 1), (ε i : ℤ) • u ⟨i.1 + 1, by omega⟩) =
          ∑ i : Fin (n - 1), (ε i : ℤ) • v ⟨i.1 + 1, by omega⟩ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ j := by
          intro h; have hv := congrArg Fin.val h; rw [hj_eq] at hv; simp at hv
        rw [heq _ hne]
      refine ⟨1, ?_⟩
      rw [iotaCoordSum_def, iotaCoordSum_def, hsum, add_sub_add_right_eq_sub, hj_eq,
        Units.val_one, one_smul]
    · let i₀ : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
      have hi₀_eq : (⟨i₀.1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [i₀]; omega)
      have h0 : u ⟨0, hn⟩ = v ⟨0, hn⟩ := heq ⟨0, hn⟩ (fun h ↦ hj0 (congrArg Fin.val h).symm)
      have hsum_er :
          (∑ i ∈ Finset.univ.erase i₀, (ε i : ℤ) • u ⟨i.1 + 1, by omega⟩) =
            ∑ i ∈ Finset.univ.erase i₀, (ε i : ℤ) • v ⟨i.1 + 1, by omega⟩ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne_i : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hne_j : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ j := by
          intro h; apply hne_i; ext; have := congrArg Fin.val h; dsimp [i₀] at *; omega
        rw [heq _ hne_j]
      have hu_split := Finset.add_sum_erase Finset.univ
        (fun i : Fin (n - 1) ↦ (ε i : ℤ) • u ⟨i.1 + 1, by omega⟩) (Finset.mem_univ i₀)
      have hv_split := Finset.add_sum_erase Finset.univ
        (fun i : Fin (n - 1) ↦ (ε i : ℤ) • v ⟨i.1 + 1, by omega⟩) (Finset.mem_univ i₀)
      refine ⟨ε i₀, ?_⟩
      rw [iotaCoordSum_def, iotaCoordSum_def, h0, add_sub_add_left_eq_sub, ← hu_split, ← hv_split,
        hsum_er, add_sub_add_right_eq_sub, hi₀_eq, ← smul_sub]
  rcases hsub_eq with ⟨s, hs⟩
  have hcyc : ∀ a b : Fin m, (a - b = 1 ∨ b - a = 1) → (SimpleGraph.cycleGraph m).Adj a b := by
    intro a b hab
    rcases m with _ | _ | k
    · omega
    · omega
    · rw [SimpleGraph.cycleGraph_adj]; exact hab
  apply hcyc
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [Units.val_one, one_smul] at hs
    rcases hdiff with h | h
    · exact Or.inl (hs.trans h)
    · right; calc iotaCoordSum hn ε v - iotaCoordSum hn ε u
          = -(iotaCoordSum hn ε u - iotaCoordSum hn ε v) := (neg_sub _ _).symm
        _ = -(u j - v j) := by rw [hs]
        _ = v j - u j := neg_sub _ _
        _ = 1 := h
  · simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at hs
    have hs' : iotaCoordSum hn ε v - iotaCoordSum hn ε u = u j - v j := by
      calc iotaCoordSum hn ε v - iotaCoordSum hn ε u
          = -(iotaCoordSum hn ε u - iotaCoordSum hn ε v) := (neg_sub _ _).symm
        _ = -(-(u j - v j)) := by rw [hs]
        _ = u j - v j := neg_neg _
    rcases hdiff with h | h
    · exact Or.inr (hs'.trans h)
    · left
      calc iotaCoordSum hn ε u - iotaCoordSum hn ε v = -(u j - v j) := hs
        _ = v j - u j := neg_sub _ _
        _ = 1 := h

/-- For odd $m \ge 3$ and $n \ge 1$, every $\iota_n(q, \varepsilon)$ is an independent set in
$\mathbb{Z}_m^n$. -/
theorem isIndepSet_iotaFinset {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) (hn : 1 ≤ n)
    (x : Fin m × (Fin (n - 1) → ℤˣ)) :
    (discreteTorus m n).IsIndepSet (iotaFinset m n hn x : Set (Fin n → Fin m)) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, mem_iotaFinset_iff] at hu hv
  exact not_adj_of_mem_gapSet hm hodd hu hv (cycleGraph_adj_iotaCoordSum (by omega) hn x.2 hadj)

/-- For odd $m \ge 3$ and $n \ge 1$, every $\iota_n(q, \varepsilon)$ has cardinality
$m^{n-1} \lfloor m/2 \rfloor$. -/
theorem card_iotaFinset {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    (x : Fin m × (Fin (n - 1) → ℤˣ)) :
    (iotaFinset m n hn x).card = m ^ (n - 1) * (m / 2) := by
  have hbij : (iotaFinset m n hn x).card =
      (gapSet m x.1 ×ˢ (Finset.univ : Finset (Fin (n - 1) → Fin m))).card := by
    refine Finset.card_bij
      (fun v _ ↦ (iotaCoordSum hn x.2 v, fun i : Fin (n - 1) ↦ v ⟨i.1 + 1, by omega⟩)) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_product.mpr ⟨(mem_iotaFinset_iff hn x v).mp hv, Finset.mem_univ _⟩
    · intro v₁ _ v₂ _ heq
      rcases Prod.mk.inj heq with ⟨hsum, htail⟩
      funext j
      by_cases hj : j.1 = 0
      · have hj0 : j = ⟨0, hn⟩ := Fin.ext hj
        rw [hj0]
        have htail' : ∀ i : Fin (n - 1), v₁ ⟨i.1 + 1, by omega⟩ = v₂ ⟨i.1 + 1, by omega⟩ :=
          congrFun htail
        have hsum_tail :
            (∑ i : Fin (n - 1), (x.2 i : ℤ) • v₁ ⟨i.1 + 1, by omega⟩) =
              ∑ i : Fin (n - 1), (x.2 i : ℤ) • v₂ ⟨i.1 + 1, by omega⟩ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [htail' i]
        rw [iotaCoordSum_def, iotaCoordSum_def, hsum_tail] at hsum
        exact add_right_cancel hsum
      · let i : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
        have hi_eq : (⟨i.1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [i]; omega)
        simpa [hi_eq] using congrFun htail i
    · rintro ⟨a, w⟩ haw
      obtain ⟨ha, -⟩ := Finset.mem_product.mp haw
      let v : Fin n → Fin m := fun j ↦
        if hj : j.1 = 0 then a - ∑ i : Fin (n - 1), (x.2 i : ℤ) • w i else w ⟨j.1 - 1, by omega⟩
      have hv_sum : iotaCoordSum hn x.2 v = a := by
        rw [iotaCoordSum_def]
        have h0 : v ⟨0, hn⟩ = a - ∑ i : Fin (n - 1), (x.2 i : ℤ) • w i := by simp [v]
        have htail :
            (∑ i : Fin (n - 1), (x.2 i : ℤ) • v ⟨i.1 + 1, by omega⟩) =
              ∑ i : Fin (n - 1), (x.2 i : ℤ) • w i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [v]
        rw [h0, htail, sub_add_cancel]
      refine ⟨v, (mem_iotaFinset_iff hn x v).mpr (hv_sum ▸ ha), Prod.ext hv_sum ?_⟩
      ext i
      simp [v]
  rw [hbij, Finset.card_product, card_gapSet x.1, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- For odd $m \ge 3$ and $n \ge 1$, $\iota_n(q, \varepsilon)$ is a maximum independent set in
$\mathbb{Z}_m^n$. -/
theorem iotaFinset_mem_maxIndepFinsets {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m)
    (hn : 1 ≤ n) (x : Fin m × (Fin (n - 1) → ℤˣ)) :
    iotaFinset m n hn x ∈ (discreteTorus m n).maxIndepFinsets := by
  rw [SimpleGraph.mem_maxIndepFinsets_iff]
  refine ⟨isIndepSet_iotaFinset hm hodd hn x, fun t ht ↦ ?_⟩
  rw [card_iotaFinset hn x]
  exact card_indepSet_le_discreteTorus (by omega) hn ht

/-- Exact independence number $\alpha(\mathbb{Z}_m^n) = m^{n-1} \lfloor m/2 \rfloor$ for odd
$m \ge 3$ and $n \ge 1$. -/
theorem indepNum_discreteTorus {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (hn : 1 ≤ n) :
    (discreteTorus m n).indepNum = m ^ (n - 1) * (m / 2) := by
  have : NeZero m := ⟨by omega⟩
  refine le_antisymm (indepNum_discreteTorus_le (by omega) hn) ?_
  calc m ^ (n - 1) * (m / 2)
      = (iotaFinset m n hn (0, fun _ ↦ 1)).card := (card_iotaFinset hn _).symm
    _ ≤ (discreteTorus m n).indepNum := (isIndepSet_iotaFinset hm hodd hn _).card_le_indepNum

/-- The parametrization map $\iota_n : \mathbb{Z}_m \times \{\pm 1\}^{n-1} \to
\mathcal{I}^*(\mathbb{Z}_m^n)$ for odd $m \ge 3$ and $n \ge 1$. -/
def iotaMap (m n : ℕ) [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) (hn : 1 ≤ n)
    (x : Fin m × (Fin (n - 1) → ℤˣ)) : (discreteTorus m n).maxIndepFinsets :=
  ⟨iotaFinset m n hn x, iotaFinset_mem_maxIndepFinsets hm hodd hn x⟩

/-- Definitional unfolding of `iotaMap`. -/
lemma iotaMap_def (m n : ℕ) [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) (hn : 1 ≤ n)
    (x : Fin m × (Fin (n - 1) → ℤˣ)) :
    iotaMap m n hm hodd hn x =
      ⟨iotaFinset m n hn x, iotaFinset_mem_maxIndepFinsets hm hodd hn x⟩ := rfl

@[simp]
lemma iotaMap_coe {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) (hn : 1 ≤ n)
    (x : Fin m × (Fin (n - 1) → ℤˣ)) :
    ((iotaMap m n hm hodd hn x : (discreteTorus m n).maxIndepFinsets) : Finset (Fin n → Fin m)) =
      iotaFinset m n hn x := rfl

/-- The map $x \mapsto \iota_n(x)$ on parameters is injective for odd $m \ge 3$ and $n \ge 1$. -/
theorem iotaFinset_injective {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) (hn : 1 ≤ n) :
    Function.Injective (iotaFinset m n hn) := by
  rintro ⟨q, ε⟩ ⟨q', ε'⟩ heq
  have hq : q = q' := by
    by_contra hne
    let v : Fin n → Fin m := fun j ↦ if j.1 = 0 then q else 0
    let v' : Fin n → Fin m := fun j ↦ if j.1 = 0 then q' else 0
    have hq_mem : q ∈ gapSet m q' := by
      have hv_in : v ∈ iotaFinset m n hn (q, ε) := by
        rw [mem_iotaFinset_iff, iotaCoordSum_single_zero]; exact self_mem_gapSet (by omega) q
      rw [heq, mem_iotaFinset_iff, iotaCoordSum_single_zero] at hv_in
      exact hv_in
    have hq'_mem : q' ∈ gapSet m q := by
      have hv'_in : v' ∈ iotaFinset m n hn (q', ε') := by
        rw [mem_iotaFinset_iff, iotaCoordSum_single_zero]; exact self_mem_gapSet (by omega) q'
      rw [← heq, mem_iotaFinset_iff, iotaCoordSum_single_zero] at hv'_in
      exact hv'_in
    have h1 := ((mem_gapSet_iff_val hodd q' q).mp hq_mem).2
    have h2 := ((mem_gapSet_iff_val hodd q q').mp hq'_mem).2
    have hnz : q - q' ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < (q - q').val := Nat.pos_of_ne_zero fun h ↦ hnz (Fin.ext h)
    have hsum_val : (q - q').val + (q' - q).val = m := by
      have hneg : q' - q = -(q - q') := (neg_sub q q').symm
      rw [hneg, Fin.val_neg (q - q')]
      split_ifs with h0
      · exact False.elim (hnz h0)
      · have := (q - q').isLt; omega
    rcases h1 with ⟨r1, hr1⟩
    rcases h2 with ⟨r2, hr2⟩
    rcases hodd with ⟨k, hk⟩
    omega
  subst hq
  refine Prod.ext rfl (funext fun i₀ ↦ ?_)
  by_contra hne
  let v : Fin n → Fin m := fun j ↦
    if j.1 = 0 then q - 1 else if j.1 = i₀.1 + 1 then 1 else 0
  have hv_iff : v ∈ iotaFinset m n hn (q, ε) ↔ v ∈ iotaFinset m n hn (q, ε') := by rw [heq]
  dsimp only [v] at hv_iff
  simp only [mem_iotaFinset_iff, iotaCoordSum_pair] at hv_iff
  rcases Int.units_eq_one_or (ε i₀) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ε' i₀) with h2 | h2
  · exact hne (h1.trans h2.symm)
  · have lhs : (q - 1) + ((ε i₀ : ℤ) • (1 : Fin m)) ∈ gapSet m q := by
      rw [h1]; simp [self_mem_gapSet (by omega) q]
    have rhs := hv_iff.mp lhs
    rw [h2] at rhs
    have hr : (q - 1) + ((-1 : ℤˣ) : ℤ) • (1 : Fin m) = q - 2 := by
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
      rw [fin_two_eq_one_add_one]
      abel
    rw [hr] at rhs
    exact not_sub_two_mem_gapSet hm hodd q rhs
  · have rhs : (q - 1) + ((ε' i₀ : ℤ) • (1 : Fin m)) ∈ gapSet m q := by
      rw [h2]; simp [self_mem_gapSet (by omega) q]
    have lhs := hv_iff.mpr rhs
    rw [h1] at lhs
    have hl : (q - 1) + ((-1 : ℤˣ) : ℤ) • (1 : Fin m) = q - 2 := by
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
      rw [fin_two_eq_one_add_one]
      abel
    rw [hl] at lhs
    exact not_sub_two_mem_gapSet hm hodd q lhs
  · exact hne (h1.trans h2.symm)

/-- The map $\iota_n$ is injective for odd $m \ge 3$ and $n \ge 1$. -/
theorem iotaMap_injective {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) (hn : 1 ≤ n) :
    Function.Injective (iotaMap m n hm hodd hn) := fun _ _ h ↦
  iotaFinset_injective hm hodd hn (congrArg Subtype.val h)

end IotaConstruction

/-! ### 3. Disjointness Characterization of $\iota_n(x)$ -/

section DisjointCharacterization

private lemma eq_of_disjoint_iotaFinset_add_one {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m)
    (hn : 1 ≤ n) {q : Fin m} {ε ε' : Fin (n - 1) → ℤˣ}
    (hdisj : Disjoint (iotaFinset m n hn (q, ε)) (iotaFinset m n hn (q + 1, ε'))) :
    ε' = ε := by
  funext i₀
  by_contra hne
  let v : Fin n → Fin m := fun j ↦
    if j.1 = 0 then q - 1 else if j.1 = i₀.1 + 1 then (ε i₀ : ℤ) • (1 : Fin m) else 0
  have hv_mem : v ∈ iotaFinset m n hn (q, ε) := by
    dsimp only [v]
    rw [mem_iotaFinset_iff, iotaCoordSum_pair, ← mul_smul]
    have hsq : (ε i₀ : ℤ) * (ε i₀ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (ε i₀) with h | h <;> simp [h]
    rw [hsq, one_smul, sub_add_cancel]
    exact self_mem_gapSet (by omega) q
  have hv_mem' : v ∈ iotaFinset m n hn (q + 1, ε') := by
    dsimp only [v]
    rw [mem_iotaFinset_iff, iotaCoordSum_pair, ← mul_smul]
    have hprod : (ε' i₀ : ℤ) * (ε i₀ : ℤ) = -1 := by
      rcases Int.units_eq_one_or (ε' i₀) with h1 | h1 <;>
        rcases Int.units_eq_one_or (ε i₀) with h2 | h2
      · exact False.elim (hne (h1.trans h2.symm))
      · simp [h1, h2]
      · simp [h1, h2]
      · exact False.elim (hne (h1.trans h2.symm))
    rw [hprod, neg_smul, one_smul]
    have hsub2 : q - 1 + -(1 : Fin m) = q - 2 := by
      rw [fin_two_eq_one_add_one]; abel
    rw [hsub2, mem_gapSet_iff_val hodd]
    have hm_eq := odd_eq_two_mul_div_add_one hodd
    have hval : ((q - 2) - (q + 1) : Fin m).val = m - 3 := by
      have h3 : (q - 2 : Fin m) - (q + 1) = -Fin.ofNat m 3 := by
        change (q - 2 : Fin m) - (q + 1) = -(3 : Fin m)
        rw [fin_two_eq_one_add_one, fin_three_eq]; abel
      rw [h3]
      rcases eq_or_lt_of_le hm with rfl | hm4
      · simp
      · exact val_neg_ofNat (by omega) hm4
    rw [hval]
    refine ⟨by omega, ?_⟩
    rcases hodd with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  exact Finset.disjoint_left.mp hdisj hv_mem hv_mem'

/-- If $\iota_n(x)$ and $\iota_n(x')$ are disjoint, then $x$ and $x'$ share the same sign vector
and have shifts differing by $\pm 1 \pmod m$. -/
theorem disjoint_iotaFinset_implies {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) (hn : 1 ≤ n)
    {x x' : Fin m × (Fin (n - 1) → ℤˣ)}
    (hdisj : Disjoint (iotaFinset m n hn x) (iotaFinset m n hn x')) :
    (x'.1 = x.1 + 1 ∨ x'.1 = x.1 - 1) ∧ x'.2 = x.2 := by
  rcases x with ⟨q, ε⟩
  rcases x' with ⟨q', ε'⟩
  have hshift : q' = q + 1 ∨ q' = q - 1 := by
    let u : Fin n → Fin m := fun j ↦ if j.1 = 0 then q else 0
    let u' : Fin n → Fin m := fun j ↦ if j.1 = 0 then q' else 0
    have hu_in : u ∈ iotaFinset m n hn (q, ε) := by
      rw [mem_iotaFinset_iff, iotaCoordSum_single_zero]; exact self_mem_gapSet (by omega) q
    have hu'_in : u' ∈ iotaFinset m n hn (q', ε') := by
      rw [mem_iotaFinset_iff, iotaCoordSum_single_zero]; exact self_mem_gapSet (by omega) q'
    have hu_not : q ∉ gapSet m q' := by
      have h := Finset.disjoint_left.mp hdisj hu_in
      rwa [mem_iotaFinset_iff, iotaCoordSum_single_zero] at h
    have hu'_not : q' ∉ gapSet m q := by
      have h := Finset.disjoint_right.mp hdisj hu'_in
      rwa [mem_iotaFinset_iff, iotaCoordSum_single_zero] at h
    rw [mem_gapSet_iff_val hodd] at hu_not hu'_not
    by_cases hqq' : q' = q
    · exfalso
      apply hu'_not
      rw [hqq', sub_self]
      exact ⟨by simp; omega, Even.zero⟩
    · have hnz : q' - q ≠ 0 := sub_ne_zero.mpr hqq'
      have hpos : 0 < (q' - q).val := Nat.pos_of_ne_zero fun h ↦ hnz (Fin.ext h)
      have hsum_val : (q' - q).val + (q - q').val = m := by
        have hneg : q - q' = -(q' - q) := (neg_sub q' q).symm
        rw [hneg, Fin.val_neg (q' - q)]
        split_ifs with h0
        · exact False.elim (hnz h0)
        · have := (q' - q).isLt; omega
      rcases Nat.even_or_odd (q' - q).val with hev | hod
      · have hge : m - 1 ≤ (q' - q).val := by
          by_contra hlt
          exact hu'_not ⟨by omega, hev⟩
        have hd : (q' - q).val = m - 1 := by have := (q' - q).isLt; omega
        right
        have hneg1 : q' - q = -Fin.ofNat m 1 := Fin.ext (by
          rw [hd, val_neg_ofNat (by omega) (by omega)])
        calc q' = q + (q' - q) := (add_sub_cancel q q').symm
          _ = q - 1 := by rw [hneg1]; change q + -(1 : Fin m) = q - 1; abel
      · have hev' : Even (q - q').val := by
          rcases hod with ⟨r, hr⟩
          rcases hodd with ⟨k, hk⟩
          exact ⟨k - r, by omega⟩
        have hge : m - 1 ≤ (q - q').val := by
          by_contra hlt
          exact hu_not ⟨by omega, hev'⟩
        have hd : (q' - q).val = 1 := by have := (q - q').isLt; omega
        left
        have h1 : q' - q = (1 : Fin m) := Fin.ext (by
          rw [hd]; exact (Nat.mod_eq_of_lt (by omega)).symm)
        calc q' = q + (q' - q) := (add_sub_cancel q q').symm
          _ = q + 1 := by rw [h1]
  refine ⟨hshift, ?_⟩
  rcases hshift with rfl | rfl
  · exact eq_of_disjoint_iotaFinset_add_one hm hodd hn hdisj
  · have hq : q = (q - 1) + 1 := (sub_add_cancel q 1).symm
    have hdisj' : Disjoint (iotaFinset m n hn (q - 1, ε'))
        (iotaFinset m n hn ((q - 1) + 1, ε)) := by
      rw [← hq]
      exact hdisj.symm
    exact (eq_of_disjoint_iotaFinset_add_one hm hodd hn hdisj').symm

end DisjointCharacterization

/-! ### 4. Bijectivity of $\iota_n$, Enumeration, and Torus Automorphisms -/

section BijectivityAndAutomorphisms

private lemma card_indepSet_cycleGraph_lt_of_three_missing {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hodd : Odd m) {J : Finset (Fin m)}
    (hJ : (SimpleGraph.cycleGraph m).IsIndepSet (J : Set (Fin m)))
    (q : Fin m) (hq0 : q - 1 ∉ J) (hq1 : q ∉ J) (hq2 : q + 1 ∉ J) :
    J.card < m / 2 := by
  let J' : Finset (Fin m) := J.map (Equiv.addRight (1 : Fin m)).toEmbedding
  have hdisj : Disjoint J J' := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    rcases Finset.mem_map.mp hv' with ⟨w, hw, hvw⟩
    change w + 1 = v at hvw
    have hne : w ≠ w + 1 := (fin_add_one_ne_self_of_two_le (by omega) w).symm
    exact hJ hw (hvw ▸ hv) hne (cycleGraph_adj_add_one_of_two_le (by omega) w)
  have hq_not_J' : q ∉ J' := by
    intro h
    rcases Finset.mem_map.mp h with ⟨w, hw, hwq⟩
    change w + 1 = q at hwq
    exact hq0 (eq_sub_of_add_eq hwq ▸ hw)
  have hq2_not_J' : q + 1 ∉ J' := by
    intro h
    rcases Finset.mem_map.mp h with ⟨w, hw, hwq⟩
    change w + 1 = q + 1 at hwq
    exact hq1 (add_right_cancel hwq ▸ hw)
  have hsub : J ∪ J' ⊆ Finset.univ \ {q, q + 1} := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact (Finset.mem_union.mp hx).elim hq1 hq_not_J'
    · exact (Finset.mem_union.mp hx).elim hq2 hq2_not_J'
  have hne : q ≠ q + 1 := (fin_add_one_ne_self_of_two_le (by omega) q).symm
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hne] at hcard_le
  rcases hodd with ⟨k, rfl⟩
  omega

private lemma cycleGraph_maxIndep_eq_gapSet {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m)
    {J : Finset (Fin m)} (hJ : (SimpleGraph.cycleGraph m).IsIndepSet (J : Set (Fin m)))
    (hcard : J.card = m / 2) :
    ∃ q : Fin m, J = gapSet m q := by
  have hm_eq := odd_eq_two_mul_div_add_one hodd
  let C : Finset (Fin m) := Finset.univ \ J
  let C' : Finset (Fin m) := C.map (Equiv.subRight (1 : Fin m)).toEmbedding
  have hC_card : C.card = m / 2 + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hcard]
    omega
  have hnot_disj : ¬ Disjoint C C' := by
    intro hdisj
    have hle := Finset.card_le_univ (C ∪ C')
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hC_card, Fintype.card_fin] at hle
    omega
  obtain ⟨r, hrC, hrC'⟩ := Finset.not_disjoint_iff.mp hnot_disj
  rcases Finset.mem_map.mp hrC' with ⟨s, hsC, hrs⟩
  change s - 1 = r at hrs
  have hs_eq : s = r + 1 := eq_add_of_sub_eq hrs
  have hr_not : r ∉ J := (Finset.mem_sdiff.mp hrC).2
  have hr1_not : r + 1 ∉ J := (Finset.mem_sdiff.mp (hs_eq ▸ hsC)).2
  let q : Fin m := r + 2
  let l : ℕ := m / 2
  have hl_pos : 1 ≤ l := by omega
  let f : ℕ → Fin m := fun t ↦ q + Fin.ofNat m t
  let S : Finset ℕ := (Finset.range (2 * l - 1)).filter fun t ↦ f t ∈ J
  have hf_inj : Set.InjOn f (Finset.range (2 * l - 1) : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at ht₁ ht₂
    have hcast : Fin.ofNat m t₁ = Fin.ofNat m t₂ := add_left_cancel heq
    have hval := congrArg Fin.val hcast
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    exact hval
  have hJ_sub : (J : Set (Fin m)) ⊆ f '' (Finset.range (2 * l - 1) : Set ℕ) := by
    intro v hv
    let t : ℕ := (v - q).val
    have hvq_eq : v = q + Fin.ofNat m t := by
      rw [show Fin.ofNat m t = v - q from Fin.ofNat_val_eq_self (v - q), add_sub_cancel]
    have ht_ne1 : t ≠ 2 * l - 1 := by
      intro ht
      apply hr_not
      have hvr : q + Fin.ofNat m t = r := by
        have hval : Fin.ofNat m t = -Fin.ofNat m 2 := by
          ext
          rw [Fin.val_ofNat, val_neg_ofNat (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hval]
        change r + 2 + -(2 : Fin m) = r
        abel
      rwa [← hvr, ← hvq_eq]
    have ht_ne2 : t ≠ 2 * l := by
      intro ht
      apply hr1_not
      have hvr1 : q + Fin.ofNat m t = r + 1 := by
        have hval : Fin.ofNat m t = -Fin.ofNat m 1 := by
          ext
          rw [Fin.val_ofNat, val_neg_ofNat (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hval]
        change r + 2 + -(1 : Fin m) = r + 1
        rw [fin_two_eq_one_add_one]
        abel
      rwa [← hvr1, ← hvq_eq]
    have ht_lt : t < 2 * l - 1 := by have := (v - q).isLt; omega
    exact ⟨t, by simpa using ht_lt, hvq_eq.symm⟩
  have hS_card : S.card = l := by
    have hbij : S.card = J.card := by
      refine Finset.card_bij (fun t _ ↦ f t) ?_ ?_ ?_
      · intro t ht; exact (Finset.mem_filter.mp ht).2
      · intro t₁ ht₁ t₂ ht₂ heq
        exact hf_inj (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₂).1 heq
      · intro v hv
        obtain ⟨t, ht, hft⟩ := hJ_sub hv
        exact ⟨t, Finset.mem_filter.mpr ⟨ht, hft ▸ hv⟩, hft⟩
    rw [hbij, hcard]
  have hS_indep : ∀ t, t ∈ S → t + 1 ∉ S := by
    intro t ht hts
    have htJ := (Finset.mem_filter.mp ht).2
    have htsJ := (Finset.mem_filter.mp hts).2
    have hft_eq : f (t + 1) = f t + 1 := by
      dsimp only [f]
      exact Fin.ext (by simp [Fin.val_add, Nat.add_mod, add_assoc])
    have hne : f t ≠ f t + 1 := (fin_add_one_ne_self_of_two_le (by omega) (f t)).symm
    exact hJ htJ (hft_eq ▸ htsJ) hne (cycleGraph_adj_add_one_of_two_le (by omega) (f t))
  have himg_eq : S.image (· / 2) = Finset.range l := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
      have hlt : t < 2 * l - 1 := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.card_image_of_injOn, hS_card, Finset.card_range]
      intro t₁ ht₁ t₂ ht₂ hdiv
      dsimp only at hdiv
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hsucc : t₂ = t₁ + 1 := by omega
        exact hS_indep t₁ ht₁ (hsucc ▸ ht₂)
      · have hsucc : t₁ = t₂ + 1 := by omega
        exact hS_indep t₂ ht₂ (hsucc ▸ ht₁)
  have hpair_mem : ∀ s < l, 2 * s ∈ S ∨ 2 * s + 1 ∈ S := fun s hs ↦ by
    have hmem : s ∈ S.image (· / 2) := himg_eq ▸ Finset.mem_range.mpr hs
    rcases Finset.mem_image.mp hmem with ⟨t, ht, hdiv⟩
    have hcases : t = 2 * s ∨ t = 2 * s + 1 := by omega
    rcases hcases with rfl | rfl
    · exact Or.inl ht
    · exact Or.inr ht
  have hlast_mem : 2 * (l - 1) ∈ S := by
    rcases hpair_mem (l - 1) (by omega) with h | h
    · exact h
    · exfalso; have hlt := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega
  have heven_mem : ∀ d ≤ l - 1, 2 * (l - 1 - d) ∈ S := by
    intro d
    induction d with
    | zero => intro _; simpa using hlast_mem
    | succ d ih =>
      intro hd
      have hnext : 2 * (l - 1 - d) ∈ S := ih (by omega)
      have hsucc_eq : 2 * (l - 1 - (d + 1)) + 1 + 1 = 2 * (l - 1 - d) := by omega
      have hnot : 2 * (l - 1 - (d + 1)) + 1 ∉ S := fun hmem ↦
        hS_indep _ hmem (hsucc_eq ▸ hnext)
      exact (hpair_mem (l - 1 - (d + 1)) (by omega)).resolve_right hnot
  have hgap_sub : gapSet m q ⊆ J := by
    intro v hv
    rcases (mem_gapSet_iff q v).mp hv with ⟨s, hs, hqv⟩
    have hs_mem : 2 * s ∈ S := by
      have heq : l - 1 - (l - 1 - s) = s := by omega
      simpa [heq] using heven_mem (l - 1 - s) (by omega)
    exact hqv ▸ (Finset.mem_filter.mp hs_mem).2
  refine ⟨q, (Finset.eq_of_subset_of_card_le hgap_sub ?_).symm⟩
  rw [card_gapSet q, hcard]

private lemma sum_eq_card_mul_of_le {α : Type*} [Fintype α] {f : α → ℕ} {c : ℕ}
    (hle : ∀ a, f a ≤ c) (hsum : ∑ a : α, f a = Fintype.card α * c) (a : α) :
    f a = c := by
  classical
  by_contra hne
  have hlt : f a < c := lt_of_le_of_ne (hle a) hne
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset α) f (Finset.mem_univ a)
  have her : ∑ b ∈ Finset.univ.erase a, f b ≤ (Finset.univ.erase a).card * c := by
    calc ∑ b ∈ Finset.univ.erase a, f b
        ≤ ∑ _b ∈ Finset.univ.erase a, c := Finset.sum_le_sum fun b _ ↦ hle b
      _ = (Finset.univ.erase a).card * c := by simp [Finset.sum_const]
  rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ] at her
  have hge1 : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have hlt_sum : ∑ b : α, f b < Fintype.card α * c := by
    calc ∑ b : α, f b = f a + ∑ b ∈ Finset.univ.erase a, f b := hsplit.symm
      _ < c + (Fintype.card α - 1) * c := by omega
      _ = Fintype.card α * c := by
          nth_rw 1 [← one_mul c]
          rw [← add_mul, Nat.add_sub_cancel' hge1]
  omega

/-- Every maximum independent set in $\mathbb{Z}_m^n$ ($m \ge 3$ odd, $n \ge 1$) is of the form
$\iota_n(q, \varepsilon)$, so $\iota_n$ is a bijection. -/
theorem iotaMap_bijective {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) (hn : 1 ≤ n) :
    Function.Bijective (iotaMap m n hm hodd hn) := by
  refine ⟨iotaMap_injective hm hodd hn, fun ⟨I, hI⟩ ↦ ?_⟩
  suffices hsurj : ∀ {k : ℕ} {I : Finset (Fin (k + 1) → Fin m)},
      I ∈ (discreteTorus m (k + 1)).maxIndepFinsets →
      ∃ x : Fin m × (Fin k → ℤˣ), iotaFinset m (k + 1) (by omega) x = I by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨x, hx⟩ := hsurj hI
    exact ⟨x, Subtype.ext hx⟩
  intro k
  induction k with
  | zero =>
    intro I hI
    rw [SimpleGraph.mem_maxIndepFinsets_iff,
      SimpleGraph.isMaximumIndepSet_iff_isNIndepSet_indepNum, SimpleGraph.isNIndepSet_iff] at hI
    rcases hI with ⟨hI_ind, hI_card⟩
    rw [indepNum_discreteTorus hm hodd (le_refl 1)] at hI_card
    let J : Finset (Fin m) := I.map (torusOneIso m).toEquiv.toEmbedding
    have hJ_ind : (SimpleGraph.cycleGraph m).IsIndepSet (J : Set (Fin m)) := by
      intro a ha b hb hab hadj
      rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨v, hv, rfl⟩
      exact hI_ind hu hv (fun h ↦ hab (congrArg (torusOneIso m) h))
        ((torusOneIso m).map_adj_iff.mp hadj)
    have hJ_card : J.card = m / 2 := by simpa [J] using hI_card
    obtain ⟨q, hq⟩ := cycleGraph_maxIndep_eq_gapSet hm hodd hJ_ind hJ_card
    refine ⟨(q, Fin.elim0), ?_⟩
    ext v
    rw [mem_iotaFinset_iff]
    have hsum : iotaCoordSum (by omega : 1 ≤ 0 + 1) (Fin.elim0 : Fin 0 → ℤˣ) v = v 0 := by
      rw [iotaCoordSum_def]; simp
    rw [hsum, ← torusOneIso_apply m v, ← hq]
    simp only [J, Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ (torusOneIso m).injective huv ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩
  | succ k ih =>
    intro I hI
    rw [SimpleGraph.mem_maxIndepFinsets_iff,
      SimpleGraph.isMaximumIndepSet_iff_isNIndepSet_indepNum, SimpleGraph.isNIndepSet_iff] at hI
    rcases hI with ⟨hI_ind, hI_card⟩
    rw [indepNum_discreteTorus hm hodd (by omega : 1 ≤ k + 1 + 1)] at hI_card
    have hI_card' : I.card = m * (m ^ k * (m / 2)) := by
      rw [hI_card, Nat.add_sub_cancel]; ring
    let Iq : Fin m → Finset (Fin (k + 1) → Fin m) := sliceFinset I
    have hIq_le : ∀ q : Fin m, (Iq q).card ≤ m ^ k * (m / 2) := fun q ↦ by
      simpa using card_indepSet_le_discreteTorus (by omega) (by omega : 1 ≤ k + 1)
        (isIndepSet_sliceFinset hI_ind q)
    have hIq_sum : ∑ q : Fin m, (Iq q).card = Fintype.card (Fin m) * (m ^ k * (m / 2)) := by
      rw [← card_eq_sum_card_sliceFinset I, Fintype.card_fin, hI_card']
    have hIq_card : ∀ q : Fin m, (Iq q).card = m ^ k * (m / 2) :=
      sum_eq_card_mul_of_le hIq_le hIq_sum
    have hIq_max : ∀ q : Fin m, Iq q ∈ (discreteTorus m (k + 1)).maxIndepFinsets := fun q ↦ by
      rw [SimpleGraph.mem_maxIndepFinsets_iff,
        SimpleGraph.isMaximumIndepSet_iff_isNIndepSet_indepNum, SimpleGraph.isNIndepSet_iff,
        indepNum_discreteTorus hm hodd (by omega : 1 ≤ k + 1)]
      exact ⟨isIndepSet_sliceFinset hI_ind q, by simpa using hIq_card q⟩
    choose x hx using fun q : Fin m ↦ ih (hIq_max q)
    let p : Fin m → Fin m := fun q ↦ (x q).1
    let εq : Fin m → (Fin k → ℤˣ) := fun q ↦ (x q).2
    have hdisj_add : ∀ q : Fin m, Disjoint (Iq q) (Iq (q + 1)) := fun q ↦ by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [mem_sliceFinset] at hu1 hu2
      have hne : (Fin.snoc u q : Fin (k + 2) → Fin m) ≠ Fin.snoc u (q + 1) := fun h ↦ by
        have hl : q = q + 1 := by
          simpa using congrArg (fun f : Fin (k + 2) → Fin m ↦ f (Fin.last (k + 1))) h
        exact (fin_add_one_ne_self_of_two_le (by omega) q).symm hl
      have hadj : (discreteTorus m (k + 2)).Adj (Fin.snoc u q) (Fin.snoc u (q + 1)) := by
        rw [discreteTorus_adj]
        refine ⟨Fin.last (k + 1), ?_, fun i hi ↦ ?_⟩
        · simp [cycleGraph_adj_add_one_of_two_le (by omega) q]
        · cases i using Fin.lastCases with
          | last => exact False.elim (hi rfl)
          | cast i' => simp
      exact hI_ind hu1 hu2 hne hadj
    have hstep : ∀ q : Fin m, ((p (q + 1) = p q + 1 ∨ p (q + 1) = p q - 1) ∧ εq (q + 1) = εq q) :=
      fun q ↦ by
        have hdisj' : Disjoint (iotaFinset m (k + 1) (by omega) (x q))
            (iotaFinset m (k + 1) (by omega) (x (q + 1))) := by
          rw [hx q, hx (q + 1)]; exact hdisj_add q
        exact disjoint_iotaFinset_implies hm hodd (by omega) hdisj'
    have hε_const : ∀ q : Fin m, εq q = εq 0 := by
      have hnat : ∀ r : ℕ, εq (Fin.ofNat m r) = εq 0 := fun r ↦ by
        induction r with
        | zero => simp
        | succ r ih_r =>
          calc εq (Fin.ofNat m (r + 1))
              = εq (Fin.ofNat m r + 1) := by rw [ofNat_add_ofNat]; rfl
            _ = εq (Fin.ofNat m r) := (hstep (Fin.ofNat m r)).2
            _ = εq 0 := ih_r
      intro q
      simpa [Fin.ofNat_val_eq_self] using hnat q.val
    let ε₀ : Fin k → ℤˣ := εq 0
    have hp_ne : ∀ q : Fin m, p (q - 1) ≠ p (q + 1) := by
      intro q hpeq
      have hmiss : ∃ a : Fin m, a ∉ gapSet m (p q) ∧ a ∉ gapSet m (p (q + 1)) := by
        rcases (hstep q).1 with hadd | hadd
        · refine ⟨p q - 1, not_sub_one_mem_gapSet hm hodd (p q), ?_⟩
          rw [hadd]
          have h2 : (p q + 1) - 2 = p q - 1 := by rw [fin_two_eq_one_add_one]; abel
          exact h2 ▸ not_sub_two_mem_gapSet hm hodd (p q + 1)
        · refine ⟨p q - 2, not_sub_two_mem_gapSet hm hodd (p q), ?_⟩
          rw [hadd]
          have h1 : (p q - 1) - 1 = p q - 2 := by rw [fin_two_eq_one_add_one]; abel
          exact h1 ▸ not_sub_one_mem_gapSet hm hodd (p q - 1)
      obtain ⟨a, haq, haq1⟩ := hmiss
      let w₀ : Fin (k + 1) → Fin m := fun j ↦ if j.1 = 0 then a else 0
      have hw₀q : w₀ ∉ Iq q := by
        rw [← hx q, mem_iotaFinset_iff, iotaCoordSum_single_zero]; exact haq
      have hw₀p1 : w₀ ∉ Iq (q + 1) := by
        rw [← hx (q + 1), mem_iotaFinset_iff, iotaCoordSum_single_zero]; exact haq1
      have hw₀m1 : w₀ ∉ Iq (q - 1) := by
        rw [← hx (q - 1), mem_iotaFinset_iff, iotaCoordSum_single_zero]
        change a ∉ gapSet m (p (q - 1))
        rw [hpeq]; exact haq1
      let F : (Fin (k + 1) → Fin m) → Finset (Fin m) :=
        fun w ↦ Finset.univ.filter fun r ↦ Fin.snoc w r ∈ I
      have hF_ind : ∀ w, (SimpleGraph.cycleGraph m).IsIndepSet (F w : Set (Fin m)) := by
        intro w a ha b hb hab hadj
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        have hne : (Fin.snoc w a : Fin (k + 2) → Fin m) ≠ Fin.snoc w b := fun h ↦ by
          have hl : a = b := by
            simpa using congrArg (fun f : Fin (k + 2) → Fin m ↦ f (Fin.last (k + 1))) h
          exact hab hl
        have hadj' : (discreteTorus m (k + 2)).Adj (Fin.snoc w a) (Fin.snoc w b) := by
          rw [discreteTorus_adj]
          refine ⟨Fin.last (k + 1), by simpa using hadj, fun i hi ↦ ?_⟩
          cases i using Fin.lastCases with
          | last => exact False.elim (hi rfl)
          | cast i' => simp
        exact hI_ind ha.2 hb.2 hne hadj'
      have hF_le : ∀ w, (F w).card ≤ m / 2 := fun w ↦
        card_indepSet_cycleGraph_le (by omega) (hF_ind w)
      have hFw₀_lt : (F w₀).card < m / 2 :=
        card_indepSet_cycleGraph_lt_of_three_missing hm hodd (hF_ind w₀) q
          (by simpa [F, Iq] using hw₀m1) (by simpa [F, Iq] using hw₀q)
          (by simpa [F, Iq] using hw₀p1)
      have hF_sum : ∑ w : Fin (k + 1) → Fin m, (F w).card = I.card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Fin.init) (t := Finset.univ)
          fun _ _ ↦ Finset.mem_univ _]
        refine Finset.sum_congr rfl fun w _ ↦ Finset.card_bij (fun r _ ↦ Fin.snoc w r)
          (fun r hr ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, by simp⟩)
          (fun _ _ _ _ heq ↦ by
            have hl := congrArg (fun f : Fin (k + 2) → Fin m ↦ f (Fin.last (k + 1))) heq
            rwa [Fin.snoc_last, Fin.snoc_last] at hl)
          (fun v hv ↦ by
            obtain ⟨hvI, hvw⟩ := Finset.mem_filter.mp hv
            exact ⟨v (Fin.last (k + 1)),
              Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by rw [← hvw, Fin.snoc_init_self]; exact hvI⟩,
              by rw [← hvw, Fin.snoc_init_self]⟩)
      have hlt_sum : ∑ w : Fin (k + 1) → Fin m, (F w).card <
          Fintype.card (Fin (k + 1) → Fin m) * (m / 2) := by
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (k + 1) → Fin m))
          (fun w ↦ (F w).card) (Finset.mem_univ w₀)
        have her : ∑ w ∈ Finset.univ.erase w₀, (F w).card ≤
            (Finset.univ.erase w₀).card * (m / 2) :=
          (Finset.sum_le_sum fun w _ ↦ hF_le w).trans_eq (by simp [Finset.sum_const])
        rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ] at her
        have hpos : 1 ≤ Fintype.card (Fin (k + 1) → Fin m) := Fintype.card_pos_iff.mpr ⟨w₀⟩
        calc ∑ w : Fin (k + 1) → Fin m, (F w).card
            = (F w₀).card + ∑ w ∈ Finset.univ.erase w₀, (F w).card := hsplit.symm
          _ < m / 2 + (Fintype.card (Fin (k + 1) → Fin m) - 1) * (m / 2) := by omega
          _ = Fintype.card (Fin (k + 1) → Fin m) * (m / 2) := by
              nth_rw 1 [← one_mul (m / 2)]
              rw [← add_mul, Nat.add_sub_cancel' hpos]
      rw [hF_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hI_card] at hlt_sum
      exact lt_irrefl _ hlt_sum
    let s : ℤˣ := if p 1 = p 0 + 1 then 1 else -1
    have hs1 : p 1 = p 0 + (s : ℤ) • (1 : Fin m) := by
      rcases (hstep 0).1 with h | h
      · have hp1 : p 1 = p 0 + 1 := by simpa using h
        have hs : s = 1 := by dsimp [s]; split_ifs; rfl
        simp [hs, hp1]
      · have hp1 : p 1 = p 0 - 1 := by simpa using h
        have hne : p 1 ≠ p 0 + 1 := by
          intro heq
          have h11 : p 0 + 1 = p 0 - 1 := heq.symm.trans hp1
          have h2 : (2 : Fin m) = 0 := by
            rw [fin_two_eq_one_add_one]
            calc (1 + 1 : Fin m) = (p 0 + 1) - (p 0 - 1) := by abel
              _ = (p 0 - 1) - (p 0 - 1) := by rw [h11]
              _ = 0 := sub_self _
          have hv := congrArg Fin.val h2
          change 2 % m = 0 % m at hv
          rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hv
          omega
        have hs : s = -1 := by
          dsimp [s]
          split_ifs with h'
          · exact False.elim (hne h')
          · rfl
        simp [hs, hp1]; abel
    have hof1 : Fin.ofNat m 1 = (1 : Fin m) := Fin.ext (by simp)
    have hp_pair : ∀ r : ℕ,
        p (Fin.ofNat m r) = p 0 + (s : ℤ) • Fin.ofNat m r ∧
          p (Fin.ofNat m (r + 1)) = p 0 + (s : ℤ) • Fin.ofNat m (r + 1) := by
      intro r
      induction r with
      | zero => exact ⟨by simp, by rw [hof1]; exact hs1⟩
      | succ r ih_r =>
        refine ⟨ih_r.2, ?_⟩
        have h0 := ih_r.1
        have h1 := ih_r.2
        have hstep_r := (hstep (Fin.ofNat m (r + 1))).1
        have hne_r : p (Fin.ofNat m (r + 1) - 1) ≠ p (Fin.ofNat m (r + 1) + 1) :=
          hp_ne (Fin.ofNat m (r + 1))
        have hr_sub : Fin.ofNat m (r + 1) - 1 = Fin.ofNat m r := by
          rw [ofNat_add_ofNat]; change Fin.ofNat m r + 1 - 1 = Fin.ofNat m r; abel
        have hr_add : Fin.ofNat m (r + 1) + 1 = Fin.ofNat m (r + 1 + 1) :=
          (ofNat_add_ofNat m (r + 1) 1).symm
        rw [hr_sub, h0] at hne_r
        rw [hr_add] at hstep_r hne_r
        rcases Int.units_eq_one_or s with hs_eq | hs_eq <;> rw [hs_eq] at h1 hne_r ⊢
        · simp only [Units.val_one, one_smul] at h1 hne_r ⊢
          rcases hstep_r with h | h
          · rw [h, h1, ← hr_add]; abel
          · exfalso; apply hne_r; rw [h, h1, add_sub_assoc, hr_sub]
        · simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at h1 hne_r ⊢
          rcases hstep_r with h | h
          · exfalso; apply hne_r
            rw [h, h1, show p 0 + -Fin.ofNat m (r + 1) + 1 = p 0 + -(Fin.ofNat m (r + 1) - 1)
              by abel, hr_sub]
          · rw [h, h1, ← hr_add]; abel
    have hp_all : ∀ q : Fin m, p q = p 0 + (s : ℤ) • q := fun q ↦ by
      simpa [Fin.ofNat_val_eq_self] using (hp_pair q.val).1
    refine ⟨(p 0, Fin.snoc ε₀ (-s)), ?_⟩
    ext v
    have hv_eq : v = Fin.snoc (Fin.init v) (v (Fin.last (k + 1))) := (Fin.snoc_init_self v).symm
    conv_lhs => rw [hv_eq]
    conv_rhs => rw [hv_eq]
    rw [← mem_sliceFinset (A := I)]
    change Fin.snoc (Fin.init v) (v (Fin.last (k + 1))) ∈
        iotaFinset m (k + 1 + 1) (by omega) (p 0, Fin.snoc ε₀ (-s)) ↔
      Fin.init v ∈ Iq (v (Fin.last (k + 1)))
    rw [← hx (v (Fin.last (k + 1))), mem_iotaFinset_iff, mem_iotaFinset_iff, iotaCoordSum_snoc]
    change iotaCoordSum (by omega : 1 ≤ k + 1) ε₀ (Fin.init v) +
        ((-s : ℤˣ) : ℤ) • v (Fin.last (k + 1)) ∈ gapSet m (p 0) ↔
      iotaCoordSum (by omega : 1 ≤ k + 1) (εq (v (Fin.last (k + 1)))) (Fin.init v) ∈
        gapSet m (p (v (Fin.last (k + 1))))
    rw [hε_const, hp_all (v (Fin.last (k + 1))), Units.val_neg, neg_smul]
    dsimp only [ε₀]
    have heq_add := mem_gapSet_add_iff (p 0) ((s : ℤ) • v (Fin.last (k + 1)))
      (iotaCoordSum (by omega : 1 ≤ k + 1) (εq 0) (Fin.init v) +
        -((s : ℤ) • v (Fin.last (k + 1))))
    simpa [add_assoc] using heq_add.symm

/-- Exact count of maximum independent sets in $\mathbb{Z}_m^n$ ($m \ge 3$ odd, $n \ge 1$):
$|\mathcal{I}^*(\mathbb{Z}_m^n)| = m \cdot 2^{n-1}$. -/
theorem maxIndepCount_discreteTorus {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (hn : 1 ≤ n) :
    (discreteTorus m n).maxIndepCount = m * 2 ^ (n - 1) := by
  have : NeZero m := ⟨by omega⟩
  rw [SimpleGraph.maxIndepCount_def, ← Fintype.card_coe,
    ← Fintype.card_congr (Equiv.ofBijective _ (iotaMap_bijective hm hodd hn)),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
  have h2 : Fintype.card ℤˣ = 2 := by decide
  rw [h2]

/-- $\iota_n(0, 1, \dots, 1)$ is the union of the even vertex classes $\mathcal{E}_m^n(2k)$ for
$0 \le k < \lfloor m/2 \rfloor$. -/
lemma iotaFinset_zero_ones_eq_biUnion_classSet {m n : ℕ} [NeZero m] (hn : 1 ≤ n) :
    iotaFinset m n hn (0, fun _ ↦ 1) =
      (Finset.range (m / 2)).biUnion fun k ↦ classSet m n (Fin.ofNat m (2 * k)) := by
  ext v
  simp only [mem_iotaFinset_iff, iotaCoordSum_ones_eq_vertexClass, mem_gapSet_iff, zero_add,
    Finset.mem_biUnion, Finset.mem_range, mem_classSet]
  exact exists_congr fun k ↦ and_congr_right fun _ ↦ eq_comm

/-- $\iota_n(1, 1, \dots, 1)$ is the union of the odd vertex classes $\mathcal{E}_m^n(1 + 2k)$ for
$0 \le k < \lfloor m/2 \rfloor$. -/
lemma iotaFinset_one_ones_eq_biUnion_classSet {m n : ℕ} [NeZero m] (hn : 1 ≤ n) :
    iotaFinset m n hn (1, fun _ ↦ 1) =
      (Finset.range (m / 2)).biUnion fun k ↦ classSet m n (Fin.ofNat m (1 + 2 * k)) := by
  ext v
  simp only [mem_iotaFinset_iff, iotaCoordSum_ones_eq_vertexClass, mem_gapSet_iff,
    Finset.mem_biUnion, Finset.mem_range, mem_classSet]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [ofNat_add_ofNat]
  exact eq_comm

private lemma int_unit_sq (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- Graph automorphism of $\mathbb{Z}_m^n$ translating the first coordinate by `q` and scaling each
remaining coordinate `j + 1` by `ε j ∈ {±1}`. -/
def torusShiftIso (m n : ℕ) [NeZero m] (hn : 1 ≤ n) (q : Fin m) (ε : Fin (n - 1) → ℤˣ) :
    discreteTorus m n ≃g discreteTorus m n where
  toFun u j := if hj : j.1 = 0 then u j + q else (ε ⟨j.1 - 1, by omega⟩ : ℤ) • u j
  invFun v j := if hj : j.1 = 0 then v j - q else (ε ⟨j.1 - 1, by omega⟩ : ℤ) • v j
  left_inv u := funext fun j ↦ by
    by_cases hj : j.1 = 0
    · simp [hj]
    · simp only [hj, ↓reduceDIte, ← mul_smul]
      rw [int_unit_sq, one_smul]
  right_inv v := funext fun j ↦ by
    by_cases hj : j.1 = 0
    · simp [hj]
    · simp only [hj, ↓reduceDIte, ← mul_smul]
      rw [int_unit_sq, one_smul]
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, discreteTorus_adj]
    have hcoord_eq : ∀ i : Fin n,
        ((if hi : i.1 = 0 then u i + q else (ε ⟨i.1 - 1, by omega⟩ : ℤ) • u i) =
          (if hi : i.1 = 0 then v i + q else (ε ⟨i.1 - 1, by omega⟩ : ℤ) • v i)) ↔
        u i = v i := fun i ↦ by
      by_cases hi : i.1 = 0
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
        have := congrArg ((ε ⟨i.1 - 1, by omega⟩ : ℤ) • ·) h
        simpa [← mul_smul, int_unit_sq] using this
    have hadj_cyc : ∀ j : Fin n,
        (SimpleGraph.cycleGraph m).Adj
          (if hj : j.1 = 0 then u j + q else (ε ⟨j.1 - 1, by omega⟩ : ℤ) • u j)
          (if hj : j.1 = 0 then v j + q else (ε ⟨j.1 - 1, by omega⟩ : ℤ) • v j) ↔
        (SimpleGraph.cycleGraph m).Adj (u j) (v j) := fun j ↦ by
      rcases m with _ | _ | k
      · exact False.elim (NeZero.ne 0 rfl)
      · simp [SimpleGraph.cycleGraph_one_adj]
      · by_cases hj : j.1 = 0
        · simp [hj, SimpleGraph.cycleGraph_adj]
        · simp only [hj, ↓reduceDIte, SimpleGraph.cycleGraph_adj]
          rcases Int.units_eq_one_or (ε ⟨j.1 - 1, by omega⟩) with h | h
          · simp [h]
          · simp only [h, Units.val_neg, Units.val_one, neg_smul, one_smul]
            rw [show -u j - -v j = v j - u j by abel, show -v j - -u j = u j - v j by abel,
              or_comm]
    exact exists_congr fun j ↦ and_congr (hadj_cyc j)
      (forall_congr' fun i ↦ imp_congr_right fun _ ↦ hcoord_eq i)

/-- Definitional unfolding of `torusShiftIso`. -/
lemma torusShiftIso_def (m n : ℕ) [NeZero m] (hn : 1 ≤ n) (q : Fin m)
    (ε : Fin (n - 1) → ℤˣ) (u : Fin n → Fin m) :
    torusShiftIso m n hn q ε u = fun j ↦
      if hj : j.1 = 0 then u j + q else (ε ⟨j.1 - 1, by omega⟩ : ℤ) • u j := rfl

@[simp, grind =]
lemma torusShiftIso_apply (m n : ℕ) [NeZero m] (hn : 1 ≤ n) (q : Fin m)
    (ε : Fin (n - 1) → ℤˣ) (u : Fin n → Fin m) (j : Fin n) :
    torusShiftIso m n hn q ε u j =
      if hj : j.1 = 0 then u j + q else (ε ⟨j.1 - 1, by omega⟩ : ℤ) • u j := rfl

@[simp, grind =]
lemma torusShiftIso_symm_apply (m n : ℕ) [NeZero m] (hn : 1 ≤ n) (q : Fin m)
    (ε : Fin (n - 1) → ℤˣ) (v : Fin n → Fin m) (j : Fin n) :
    (torusShiftIso m n hn q ε).symm v j =
      if hj : j.1 = 0 then v j - q else (ε ⟨j.1 - 1, by omega⟩ : ℤ) • v j := rfl

/-- The automorphism `torusShiftIso m n hn q ε` maps $\iota_n(0, 1, \dots, 1)$ to
$\iota_n(q, \varepsilon)$. -/
theorem map_iotaFinset_zero_ones {m n : ℕ} [NeZero m] (hn : 1 ≤ n) (q : Fin m)
    (ε : Fin (n - 1) → ℤˣ) :
    (iotaFinset m n hn (0, fun _ ↦ 1)).map
        (torusShiftIso m n hn q ε).toEquiv.toEmbedding =
      iotaFinset m n hn (q, ε) := by
  have hsum : ∀ v : Fin n → Fin m,
      iotaCoordSum hn (fun _ ↦ 1) ((torusShiftIso m n hn q ε).symm v) + q =
        iotaCoordSum hn ε v := fun v ↦ by
    rw [iotaCoordSum_def, iotaCoordSum_def, torusShiftIso_symm_apply]
    have h0 : (if hj : (⟨0, hn⟩ : Fin n).1 = 0 then v ⟨0, hn⟩ - q else
        (ε ⟨(⟨0, hn⟩ : Fin n).1 - 1, by omega⟩ : ℤ) • v ⟨0, hn⟩) = v ⟨0, hn⟩ - q := by
      simp
    have htail :
        (∑ i : Fin (n - 1),
          ((1 : ℤˣ) : ℤ) • (torusShiftIso m n hn q ε).symm v ⟨i.1 + 1, by omega⟩) =
          ∑ i : Fin (n - 1), (ε i : ℤ) • v ⟨i.1 + 1, by omega⟩ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [show (if hj : (⟨0, hn⟩ : Fin n).1 = 0 then v ⟨0, hn⟩ - q else
        (ε ⟨(⟨0, hn⟩ : Fin n).1 - 1, by omega⟩ : ℤ) • v ⟨0, hn⟩) = v ⟨0, hn⟩ - q from h0,
      htail]
    abel
  ext v
  simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding, mem_iotaFinset_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : u = (torusShiftIso m n hn q ε).symm (torusShiftIso m n hn q ε u) :=
      ((torusShiftIso m n hn q ε).symm_apply_apply u).symm
    have hmem := (mem_gapSet_add_iff 0 q
      (iotaCoordSum hn (fun _ ↦ 1) ((torusShiftIso m n hn q ε).symm
        (torusShiftIso m n hn q ε u)))).mpr (by rwa [← hu'])
    rwa [zero_add, hsum] at hmem
  · intro hv
    refine ⟨(torusShiftIso m n hn q ε).symm v, ?_, (torusShiftIso m n hn q ε).apply_symm_apply v⟩
    exact (mem_gapSet_add_iff 0 q
      (iotaCoordSum hn (fun _ ↦ 1) ((torusShiftIso m n hn q ε).symm v))).mp
      (by rwa [zero_add, hsum])

/-- The automorphism group of $\mathbb{Z}_m^n$ acts transitively on the set of maximum
independent sets $\mathcal{I}^*(\mathbb{Z}_m^n)$ for odd $m \ge 3$ and $n \ge 1$. -/
theorem exists_torusIso_image_iota_eq {m n : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (hn : 1 ≤ n)
    {I J : Finset (Fin n → Fin m)}
    (hI : I ∈ (discreteTorus m n).maxIndepFinsets)
    (hJ : J ∈ (discreteTorus m n).maxIndepFinsets) :
    ∃ e : discreteTorus m n ≃g discreteTorus m n,
      I.map e.toEquiv.toEmbedding = J := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨x, hx⟩ := (iotaMap_bijective hm hodd hn).2 ⟨I, hI⟩
  obtain ⟨y, hy⟩ := (iotaMap_bijective hm hodd hn).2 ⟨J, hJ⟩
  have hIx : iotaFinset m n hn x = I := congrArg Subtype.val hx
  have hJy : iotaFinset m n hn y = J := congrArg Subtype.val hy
  let e₁ : discreteTorus m n ≃g discreteTorus m n := torusShiftIso m n hn x.1 x.2
  let e₂ : discreteTorus m n ≃g discreteTorus m n := torusShiftIso m n hn y.1 y.2
  refine ⟨e₁.symm.trans e₂, ?_⟩
  have h1 : (iotaFinset m n hn (0, fun _ ↦ 1)).map e₁.toEquiv.toEmbedding = I := by
    rw [map_iotaFinset_zero_ones hn x.1 x.2, ← hIx]
  have h2 : (iotaFinset m n hn (0, fun _ ↦ 1)).map e₂.toEquiv.toEmbedding = J := by
    rw [map_iotaFinset_zero_ones hn y.1 y.2, ← hJy]
  rw [← h2, ← h1]
  ext v
  simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding, RelIso.trans_apply]
  constructor
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, by simp⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨e₁ u, ⟨u, hu, rfl⟩, by simp⟩

end BijectivityAndAutomorphisms

/-! ### 5. Intersection Bound for Maximum Independent Sets in $\mathbb{Z}_3^n$ -/

section IntersectionThree

private lemma smul_eq_smul_fin_three {c : ℤ} (hc : c = 2 ∨ c = -2) {a b : Fin 3}
    (h : c • a = c • b) : a = b := by
  rcases hc with rfl | rfl <;> fin_cases a <;> fin_cases b <;> revert h <;> decide

/-- Two distinct maximum independent sets in $\mathbb{Z}_3^n$ ($n \ge 2$) intersect in at most
$3^{n-2}$ vertices. -/
theorem card_inter_maxIndep_three_le {n : ℕ} (hn : 2 ≤ n)
    {I I' : Finset (Fin n → Fin 3)}
    (hI : I ∈ (discreteTorus 3 n).maxIndepFinsets)
    (hI' : I' ∈ (discreteTorus 3 n).maxIndepFinsets) (hne : I ≠ I') :
    (I ∩ I').card ≤ 3 ^ (n - 2) := by
  have hm : 3 ≤ 3 := le_refl 3
  have hodd : Odd 3 := ⟨1, rfl⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨⟨q, ε⟩, hx⟩ := (iotaMap_bijective hm hodd hn1).2 ⟨I, hI⟩
  obtain ⟨⟨q', ε'⟩, hx'⟩ := (iotaMap_bijective hm hodd hn1).2 ⟨I', hI'⟩
  have hIx : I = iotaFinset 3 n hn1 (q, ε) := (congrArg Subtype.val hx).symm
  have hI'x : I' = iotaFinset 3 n hn1 (q', ε') := (congrArg Subtype.val hx').symm
  have hgap3 : ∀ a b : Fin 3, a ∈ gapSet 3 b ↔ a = b := fun a b ↦ by
    simp [mem_gapSet_iff, eq_comm]
  by_cases hε : ε = ε'
  · subst hε
    have hqq' : q ≠ q' := fun h ↦ hne (by rw [hIx, hI'x, h])
    have hinter_empty : I ∩ I' = ∅ := by
      ext v
      simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      rw [hIx, hI'x, mem_iotaFinset_iff, mem_iotaFinset_iff, hgap3, hgap3]
      intro h1 h2
      exact hqq' (h1.symm.trans h2)
    simp [hinter_empty]
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n - 1), ε i₀ ≠ ε' i₀ := by
      by_contra h
      push Not at h
      exact hε (funext h)
    let j₀ : Fin n := ⟨0, hn1⟩
    let j₁ : Fin n := ⟨i₀.1 + 1, by omega⟩
    have hj_ne : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
    let Rest := {k : Fin n // k ≠ j₀ ∧ k ≠ j₁}
    let proj : (Fin n → Fin 3) → (Rest → Fin 3) := fun v k ↦ v k.1
    have hinj : Set.InjOn proj ↑(I ∩ I') := by
      intro v hv w hw hproj
      rw [Finset.mem_coe, Finset.mem_inter, hIx, hI'x, mem_iotaFinset_iff, mem_iotaFinset_iff,
        hgap3, hgap3] at hv hw
      have hagree : ∀ k : Fin n, k ≠ j₀ → k ≠ j₁ → v k = w k := fun k hk1 hk2 ↦
        congrFun hproj ⟨k, hk1, hk2⟩
      have hdiff_v : iotaCoordSum hn1 ε v - iotaCoordSum hn1 ε' v = q - q' := by
        rw [hv.1, hv.2]
      have hdiff_w : iotaCoordSum hn1 ε w - iotaCoordSum hn1 ε' w = q - q' := by
        rw [hw.1, hw.2]
      have hsub_coord : ∀ u : Fin n → Fin 3,
          iotaCoordSum hn1 ε u - iotaCoordSum hn1 ε' u =
            ∑ i : Fin (n - 1), ((ε i : ℤ) - (ε' i : ℤ)) • u ⟨i.1 + 1, by omega⟩ := fun u ↦ by
        rw [iotaCoordSum_def, iotaCoordSum_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sub_smul]
      have hagree_tail : ∀ i : Fin (n - 1), i ≠ i₀ →
          v ⟨i.1 + 1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ := fun i hi ↦ by
        refine hagree _ (fun h ↦ ?_) (fun h ↦ ?_)
        · have := congrArg Fin.val h; dsimp [j₀] at this; omega
        · apply hi; ext; have := congrArg Fin.val h; dsimp [j₁] at this; omega
      have hsum_er :
          (∑ i ∈ Finset.univ.erase i₀,
            ((ε i : ℤ) - (ε' i : ℤ)) • v ⟨i.1 + 1, by omega⟩) =
            ∑ i ∈ Finset.univ.erase i₀,
              ((ε i : ℤ) - (ε' i : ℤ)) • w ⟨i.1 + 1, by omega⟩ :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hagree_tail i (Finset.ne_of_mem_erase hi)]
      have hdiff_eq := hdiff_v.trans hdiff_w.symm
      rw [hsub_coord v, hsub_coord w,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hsum_er] at hdiff_eq
      have hcoeff : (ε i₀ : ℤ) - (ε' i₀ : ℤ) = 2 ∨ (ε i₀ : ℤ) - (ε' i₀ : ℤ) = -2 := by
        rcases Int.units_eq_one_or (ε i₀) with h1 | h1 <;>
          rcases Int.units_eq_one_or (ε' i₀) with h2 | h2
        · exact False.elim (hi₀ (h1.trans h2.symm))
        · left; simp [h1, h2]
        · right; simp [h1, h2]
        · exact False.elim (hi₀ (h1.trans h2.symm))
      have hjm : v j₁ = w j₁ := smul_eq_smul_fin_three hcoeff (add_right_cancel hdiff_eq)
      have htail_eq :
          (∑ i : Fin (n - 1), (ε i : ℤ) • v ⟨i.1 + 1, by omega⟩) =
            ∑ i : Fin (n - 1), (ε i : ℤ) • w ⟨i.1 + 1, by omega⟩ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = i₀
        · subst hi; rw [hjm]
        · rw [hagree_tail i hi]
      have hjp : v j₀ = w j₀ := by
        have hsum_eq := hv.1.trans hw.1.symm
        rw [iotaCoordSum_def, iotaCoordSum_def, htail_eq] at hsum_eq
        exact add_right_cancel hsum_eq
      funext k
      by_cases hk1 : k = j₀
      · exact hk1 ▸ hjp
      · by_cases hk2 : k = j₁
        · exact hk2 ▸ hjm
        · exact hagree k hk1 hk2
    have hcard_le : (I ∩ I').card ≤ Fintype.card (Rest → Fin 3) := by
      simpa using Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
    have hrest_card : Fintype.card Rest = n - 2 := by
      rw [Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun k : Fin n ↦ k ≠ j₀ ∧ k ≠ j₁) =
          (Finset.univ.erase j₀).erase j₁ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        tauto
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rwa [Fintype.card_fun, Fintype.card_fin, hrest_card] at hcard_le

/-- Real-valued intersection bound for two distinct maximum independent sets in $\mathbb{Z}_3^n$
($n \ge 1$): $|I \cap I'| \le 3^{n-2}$. -/
theorem card_inter_maxIndep_three_le_real {n : ℕ} (hn : 1 ≤ n)
    {I I' : Finset (Fin n → Fin 3)}
    (hI : I ∈ (discreteTorus 3 n).maxIndepFinsets)
    (hI' : I' ∈ (discreteTorus 3 n).maxIndepFinsets) (hne : I ≠ I') :
    ((I ∩ I').card : ℝ) ≤ (3 : ℝ) ^ ((n : ℤ) - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hcard1 : ∀ J : Finset (Fin 1 → Fin 3),
        J ∈ (discreteTorus 3 1).maxIndepFinsets → J.card = 1 := fun J hJ ↦ by
      rw [SimpleGraph.mem_maxIndepFinsets_iff,
        SimpleGraph.isMaximumIndepSet_iff_isNIndepSet_indepNum, SimpleGraph.isNIndepSet_iff,
        indepNum_discreteTorus (le_refl 3) ⟨1, rfl⟩ (le_refl 1)] at hJ
      simpa using hJ.2
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hcard1 I hI)
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hcard1 I' hI')
    have hab : a ≠ b := fun h ↦ hne (congrArg (fun x ↦ ({x} : Finset (Fin 1 → Fin 3))) h)
    have hinter : ({a} ∩ {b} : Finset (Fin 1 → Fin 3)) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton.mpr hab)
    rw [hinter, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hnat := card_inter_maxIndep_three_le (by omega) hI hI' hne
    have hcast : ((n : ℤ) - 2) = (((n - 2 : ℕ) : ℤ)) := by omega
    rw [hcast, zpow_natCast]
    exact_mod_cast hnat

end IntersectionThree

end Papers.arxiv_2310_02747
