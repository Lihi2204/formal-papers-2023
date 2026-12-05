module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Tuvi Etzion,
   "Permutations that Separate Close Elements, and Rectangle Packings in the Torus",
   arXiv:2306.03685, https://arxiv.org/abs/2306.03685, DOI: https://doi.org/10.37236/12711.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03685.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.GCD

/-!
# Base Structural Theory of Extremal Clash-Free Permutations

Foundational structural results for `(s, k)`-clash-free permutations of `ZMod n` with
`s = (n - 1) / k` and `n = s * k + r` (`1 ≤ r < s`, `r < k`), covering Sections 2.1–2.4 of
`arXiv:2306.03685` (Blackburn and Etzion, "Permutations that Separate Close Elements, and
Rectangle Packings in the Torus").

## Main declarations

- `Papers.arxiv_2306_03685.IsCovered`, `Papers.arxiv_2306_03685.IsFree`,
  `Papers.arxiv_2306_03685.lemma_rowcolumnfree`: every row and column contains `r` free cells.
- `Papers.arxiv_2306_03685.TouchesTop`, `Papers.arxiv_2306_03685.TouchesBottom`,
  `Papers.arxiv_2306_03685.TouchesRight`, `Papers.arxiv_2306_03685.TouchesLeft`,
  `Papers.arxiv_2306_03685.topPerm`, `Papers.arxiv_2306_03685.bottomPerm`,
  `Papers.arxiv_2306_03685.rightPerm`, `Papers.arxiv_2306_03685.leftPerm`,
  `Papers.arxiv_2306_03685.lemma_touching`: unique touching neighbors on all four sides.
- `Papers.arxiv_2306_03685.warpGraph`, `Papers.arxiv_2306_03685.weftGraph`,
  `Papers.arxiv_2306_03685.lemma_threadsize`: warp threads are cycles of length
  `n / Nat.gcd n s` and weft threads are cycles of length `n / Nat.gcd n k`.
- `Papers.arxiv_2306_03685.gapWidth`, `Papers.arxiv_2306_03685.gapHeight`,
  `Papers.arxiv_2306_03685.IsClockwise`, `Papers.arxiv_2306_03685.IsAnticlockwise`:
  gap dimensions and clockwise/anticlockwise rectangle orientation.

## Source correspondence

- `main.tex` (`sec:structure`, lines 182–249): Lemmas
  `lem:rowcolumnfree`, `lem:touching`, `lem:threadsize`, and orientation definitions.
-/

public section

namespace Papers.arxiv_2306_03685

/-! ### Shared Arithmetic and Modular Helpers -/

theorem standing_of_div {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    n = (n - 1) / k * k + (n - (n - 1) / k * k) ∧ 1 ≤ n - (n - 1) / k * k := by
  have hdiv : (n - 1) / k * k + (n - 1) % k = n - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod (n - 1) k
  have hmod : (n - 1) % k < k := Nat.mod_lt (n - 1) hk
  omega

theorem standing_bounds {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k) :
    2 ≤ s ∧ 2 ≤ k ∧ 5 ≤ n ∧ s < n ∧ k < n ∧ 2 * s < n ∧ 2 * k < n := by
  have hs2 : 2 ≤ s := by omega
  have hk2 : 2 ≤ k := by omega
  have h2s : 2 * s < n := by nlinarith
  have h2k : 2 * k < n := by nlinarith
  omega

theorem leeWeight_natCast_eq {n m : ℕ} (hn : 0 < n) (hm : 2 * m ≤ n) :
    ZMod.leeWeight (m : ZMod n) = m := by
  rw [ZMod.leeWeight_def, ZMod.val_natCast_of_lt (by omega)]
  exact min_eq_left (by omega)

theorem intCast_ne_zero_of_abs_lt {n : ℕ} {z : ℤ} (hz : z ≠ 0) (hlt : z.natAbs < n) :
    (z : ZMod n) ≠ 0 := by
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp h0)) (by omega)

theorem leeWeight_sub_lt_of_eq {n b : ℕ} [NeZero n] {a₁ a₂ : ZMod n} {z : ℤ}
    (hz1 : -(b : ℤ) < z) (hz2 : z < b) (heq : a₁ - a₂ = (z : ZMod n)) :
    ZMod.leeWeight (a₁ - a₂) < b :=
  heq ▸ lt_of_le_of_lt (leeWeight_intCast_le z) (Int.ofNat_lt.mp (by omega))

theorem clash_absurd_x {n s k : ℕ} (hsn : s < n) [NeZero n]
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) {a b : ZMod n} (zx zy : ℤ)
    (hax : a - b = (zx : ZMod n)) (hpy : π a - π b = (zy : ZMod n))
    (hzx0 : zx ≠ 0) (hzx1 : -(s : ℤ) < zx) (hzx2 : zx < s)
    (hzy1 : -(k : ℤ) < zy) (hzy2 : zy < k) : False := by
  have hab : a ≠ b := by
    rw [← sub_ne_zero, hax]
    exact intCast_ne_zero_of_abs_lt hzx0 (lt_trans (Int.ofNat_lt.mp (by omega)) hsn)
  exact absurd (hπ a b hab (leeWeight_sub_lt_of_eq hzx1 hzx2 hax))
    (not_le_of_gt (leeWeight_sub_lt_of_eq hzy1 hzy2 hpy))

theorem clash_absurd_y {n s k : ℕ} (hkn : k < n) [NeZero n]
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) {a b : ZMod n} (zx zy : ℤ)
    (hax : a - b = (zx : ZMod n)) (hpy : π a - π b = (zy : ZMod n))
    (hzx1 : -(s : ℤ) < zx) (hzx2 : zx < s)
    (hzy0 : zy ≠ 0) (hzy1 : -(k : ℤ) < zy) (hzy2 : zy < k) : False := by
  have hab : a ≠ b := fun h ↦
    intCast_ne_zero_of_abs_lt hzy0 (lt_trans (Int.ofNat_lt.mp (by omega)) hkn)
      (by rw [← hpy, h, sub_self])
  exact absurd (hπ a b hab (leeWeight_sub_lt_of_eq hzx1 hzx2 hax))
    (not_le_of_gt (leeWeight_sub_lt_of_eq hzy1 hzy2 hpy))

theorem zmod_castHom_eq_iff_exists_mul {n a : ℕ} (hn : 0 < n) (i j : ZMod n) :
    ZMod.castHom (Nat.gcd_dvd_left n a) (ZMod (Nat.gcd n a)) i =
      ZMod.castHom (Nat.gcd_dvd_left n a) (ZMod (Nat.gcd n a)) j ↔
      ∃ m : ℕ, j = i + ((m * a : ℕ) : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  set d := Nat.gcd n a
  have hdvd : d ∣ n := Nat.gcd_dvd_left n a
  constructor
  · intro hij
    have hi : ZMod.castHom hdvd (ZMod d) i = (i.val : ZMod d) := by
      simp
    have hj : ZMod.castHom hdvd (ZMod d) j = (j.val : ZMod d) := by
      simp
    obtain ⟨q, hq⟩ : (d : ℤ) ∣ (j.val : ℤ) - (i.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        sub_eq_zero, ← hi, ← hj, hij]
    let m : ℕ := ((q * Nat.gcdB n a : ℤ) : ZMod n).val
    refine ⟨m, eq_add_of_sub_eq' ?_⟩
    have hm_cast : (m : ZMod n) = ((q * Nat.gcdB n a : ℤ) : ZMod n) := ZMod.natCast_zmod_val _
    have hcast_eq : (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ZMod n) = j - i := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [Nat.cast_mul, hm_cast, ← Int.cast_natCast a, ← Int.cast_mul, ← hcast_eq, hq,
      Nat.gcd_eq_gcd_ab n a]
    have hcalc : ((n : ℤ) * Nat.gcdA n a + (a : ℤ) * Nat.gcdB n a) * q =
        (n : ℤ) * (Nat.gcdA n a * q) + q * Nat.gcdB n a * (a : ℤ) := by ring
    rw [hcalc, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      zero_add]
  · rintro ⟨m, rfl⟩
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_right n a
    have ha0 : ZMod.castHom hdvd (ZMod d) (a : ZMod n) = 0 := by
      rw [ht, Nat.cast_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [map_add, Nat.cast_mul, map_mul, ha0, mul_zero, add_zero]

theorem mul_natCast_zmod_eq_zero_iff {n a m : ℕ} (hn : 0 < n) :
    ((m * a : ℕ) : ZMod n) = 0 ↔ n / Nat.gcd n a ∣ m := by
  set d := Nat.gcd n a
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a hn
  rw [ZMod.natCast_eq_zero_iff]
  have hcop : Nat.Coprime (n / d) (a / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n a)).symm
  have ha_eq : a = d * (a / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n a)).symm
  conv_lhs => rw [hn_eq, ha_eq, ← mul_assoc, mul_comm m d, mul_assoc]
  rw [Nat.mul_dvd_mul_iff_left hd_pos]
  exact Nat.Coprime.dvd_mul_right hcop

/-! ### Section 2.1: Free and Covered Cells (`lem:rowcolumnfree`) -/

/-- A cell `c : ZMod n × ZMod n` is covered by the `s × k` rectangle packing of `π`. -/
@[expose] def IsCovered (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (c : ZMod n × ZMod n) : Prop :=
  ∃ i : ZMod n, c ∈ rectCells n s k π i

theorem isCovered_def (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (c : ZMod n × ZMod n) :
    IsCovered n s k π c = (∃ i : ZMod n, c ∈ rectCells n s k π i) := rfl

@[simp, grind =]
theorem isCovered_iff (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (c : ZMod n × ZMod n) :
    IsCovered n s k π c ↔ ∃ i : ZMod n, c ∈ rectCells n s k π i := Iff.rfl

/-- A cell `c : ZMod n × ZMod n` is free if it is not covered by any rectangle `R_i`. -/
@[expose] def IsFree (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (c : ZMod n × ZMod n) : Prop :=
  ¬ IsCovered n s k π c

theorem isFree_def (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (c : ZMod n × ZMod n) :
    IsFree n s k π c = ¬ IsCovered n s k π c := rfl

@[simp, grind =]
theorem isFree_iff (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (c : ZMod n × ZMod n) :
    IsFree n s k π c ↔ ∀ i : ZMod n, c ∉ rectCells n s k π i := by
  simp [IsFree, IsCovered]

theorem isFree_negPerm_iff {n s k : ℕ} (_hk : k ≤ n) (π : Equiv.Perm (ZMod n))
    (cx cy : ZMod n) :
    IsFree n s k (negPerm π) (cx, -cy + (k : ZMod n) - 1) ↔ IsFree n s k π (cx, cy) := by
  simp only [isFree_iff, mem_rectCells_iff, negPerm_apply, not_exists, not_and]
  constructor
  · intro h i x hx y hy hpair
    obtain ⟨hcx, hcy⟩ := Prod.mk.inj hpair
    refine h i x hx (k - 1 - y) (by omega) (Prod.ext (by rw [hcx]) ?_)
    rw [hcy, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
  · intro h i x hx y hy hpair
    obtain ⟨hcx, hcy⟩ := Prod.mk.inj hpair
    refine h i x hx (k - 1 - y) (by omega) (Prod.ext (by rw [hcx]) ?_)
    have hcy' : cy = π i + (k : ZMod n) - 1 - (y : ZMod n) := by
      calc cy = -(-cy + (k : ZMod n) - 1) + (k : ZMod n) - 1 := by ring
        _ = -(-π i + (y : ZMod n)) + (k : ZMod n) - 1 := by rw [hcy]
        _ = π i + (k : ZMod n) - 1 - (y : ZMod n) := by ring
    rw [hcy', Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring

private theorem card_col_coveredCells {n s k : ℕ} (hs : s ≤ n) (hk : k ≤ n) [NeZero n]
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (x : ZMod n)
    [DecidablePred fun y : ZMod n ↦ IsCovered n s k π (x, y)] :
    (Finset.univ.filter fun y : ZMod n ↦ IsCovered n s k π (x, y)).card = s * k := by
  have hdisj := (isClashFree_iff_pairwiseDisjoint_rectCells π).mp hπ
  let F : ℕ → Finset (ZMod n) := fun a ↦
    (Finset.range k).image fun b : ℕ ↦ π (x - (a : ZMod n)) + (b : ZMod n)
  have hset : (Finset.univ.filter fun y : ZMod n ↦ IsCovered n s k π (x, y)) =
      (Finset.range s).biUnion F := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCovered_iff, mem_rectCells_iff,
      Finset.mem_biUnion, Finset.mem_range, F, Finset.mem_image]
    exact ⟨fun ⟨i, a, ha, b, hb, hp⟩ ↦ ⟨a, ha, b, hb, by
        obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj hp
        rw [← (eq_sub_of_add_eq hx_eq.symm : i = _), ← hy_eq]⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨x - (a : ZMod n), a, ha, b, hb,
        Prod.ext (sub_add_cancel x _).symm h.symm⟩⟩
  rw [hset, Finset.card_biUnion]
  · have hcard : ∀ a ∈ Finset.range s, (F a).card = k := fun a _ ↦ by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro b₁ hb₁ b₂ hb₂ heq
      simp only [Finset.coe_range, Set.mem_Iio] at hb₁ hb₂
      have hv := congrArg ZMod.val (add_left_cancel heq)
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro a₁ ha₁ a₂ ha₂ hne
    simp only [Finset.coe_range, Set.mem_Iio] at ha₁ ha₂
    change Disjoint (F a₁) (F a₂); rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [F, Finset.mem_image, Finset.mem_range] at hy₁ hy₂
    rcases hy₁ with ⟨b₁, hb₁, rfl⟩; rcases hy₂ with ⟨b₂, hb₂, hy_eq⟩
    have hi_ne : x - (a₁ : ZMod n) ≠ x - (a₂ : ZMod n) := fun heq ↦ by
      have ha_eq : (a₁ : ZMod n) = (a₂ : ZMod n) := by
        calc (a₁ : ZMod n) = x - (x - (a₁ : ZMod n)) := (sub_sub_cancel x _).symm
          _ = x - (x - (a₂ : ZMod n)) := by rw [heq]
          _ = (a₂ : ZMod n) := sub_sub_cancel x _
      have hv := congrArg ZMod.val ha_eq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact hne hv
    have hmem1 : (x, π (x - (a₁ : ZMod n)) + (b₁ : ZMod n)) ∈
        rectCells n s k π (x - (a₁ : ZMod n)) :=
      mem_rectCells_iff.mpr ⟨a₁, ha₁, b₁, hb₁, Prod.ext (sub_add_cancel x _).symm rfl⟩
    have hmem2 : (x, π (x - (a₁ : ZMod n)) + (b₁ : ZMod n)) ∈
        rectCells n s k π (x - (a₂ : ZMod n)) :=
      mem_rectCells_iff.mpr ⟨a₂, ha₂, b₂, hb₂, Prod.ext (sub_add_cancel x _).symm hy_eq.symm⟩
    exact Finset.disjoint_left.mp (hdisj hi_ne) hmem1 hmem2

/-- Every column `x : ZMod n` contains `r` free cells (`lem:rowcolumnfree`). -/
theorem card_col_freeCells {n s k r : ℕ} (hn : n = s * k + r) (hs : s ≤ n) (hk : k ≤ n)
    [NeZero n] {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (x : ZMod n)
    [DecidablePred fun y : ZMod n ↦ IsFree n s k π (x, y)] :
    (Finset.univ.filter fun y : ZMod n ↦ IsFree n s k π (x, y)).card = r := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod n))) (p := fun y ↦ IsCovered n s k π (x, y))
  rw [Finset.card_univ, ZMod.card, card_col_coveredCells hs hk hπ x] at hpart
  have hfilt : (Finset.univ.filter fun y : ZMod n ↦ IsFree n s k π (x, y)) =
      (Finset.univ.filter fun y : ZMod n ↦ ¬ IsCovered n s k π (x, y)) := by ext y; simp [IsFree]
  rw [hfilt]; omega

/-- Every row `y : ZMod n` contains `r` free cells (`lem:rowcolumnfree`). -/
theorem card_row_freeCells {n s k r : ℕ} (hn : n = s * k + r) (hs : s ≤ n) (hk : k ≤ n)
    [NeZero n] {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (y : ZMod n)
    [DecidablePred fun x : ZMod n ↦ IsFree n s k π (x, y)] :
    (Finset.univ.filter fun x : ZMod n ↦ IsFree n s k π (x, y)).card = r := by
  classical
  have hcol := card_col_freeCells (by rw [mul_comm]; exact hn : n = k * s + r) hk hs hπ.symm y
  have heq : (Finset.univ.filter fun x : ZMod n ↦ IsFree n s k π (x, y)) =
      (Finset.univ.filter fun x : ZMod n ↦ IsFree n k s π.symm (y, x)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isFree_iff, mem_rectCells_iff,
      not_exists, not_and]
    exact ⟨fun h j b hb a ha hp ↦ by
        obtain ⟨hy_eq, hx_eq⟩ := Prod.mk.inj hp
        exact h (π.symm j) a ha b hb
          (Prod.ext (by dsimp only; rw [hx_eq])
            (by dsimp only; rw [hy_eq, Equiv.apply_symm_apply])),
      fun h i a ha b hb hp ↦ by
        obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj hp
        exact h (π i) b hb a ha
          (Prod.ext (by dsimp only; rw [hy_eq])
            (by dsimp only; rw [hx_eq, Equiv.symm_apply_apply]))⟩
  rw [heq, hcol]

/-- The discrete torus `ZMod n × ZMod n` contains `n * r` free cells. -/
theorem card_freeCells {n s k r : ℕ} (hn : n = s * k + r) (hs : s ≤ n) (hk : k ≤ n)
    [NeZero n] {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π)
    [DecidablePred (IsFree n s k π)] :
    (Finset.univ.filter (IsFree n s k π)).card = n * r := by
  classical
  have hsplit : (Finset.univ.filter (IsFree n s k π)) =
      (Finset.univ : Finset (ZMod n)).biUnion fun x : ZMod n ↦
        (Finset.univ.filter fun y : ZMod n ↦ IsFree n s k π (x, y)).map
          ⟨fun y ↦ (x, y), fun _ _ h ↦ congrArg Prod.snd h⟩ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
    exact ⟨fun h ↦ ⟨x, y, h, rfl⟩, fun ⟨a, b, hb, hab⟩ ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab; exact hb⟩
  rw [hsplit, Finset.card_biUnion]
  · have hterm : ∀ x ∈ (Finset.univ : Finset (ZMod n)),
        ((Finset.univ.filter fun y : ZMod n ↦ IsFree n s k π (x, y)).map
          ⟨fun y ↦ (x, y), fun _ _ h ↦ congrArg Prod.snd h⟩).card = r := fun x _ ↦ by
      rw [Finset.card_map, card_col_freeCells hn hs hk hπ x]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  · intro x₁ _ x₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨_, _, h1⟩; rcases h2 with ⟨_, _, h2⟩
    exact hne (by rw [(Prod.mk.inj h1).1, (Prod.mk.inj h2).1])

/-- Lemma `lem:rowcolumnfree`: every column and row contains `r` free cells (`n * r` total). -/
theorem lemma_rowcolumnfree {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkn : k < n)
    (hrk : n - (n - 1) / k * k < k) (hrs : n - (n - 1) / k * k < (n - 1) / k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n ((n - 1) / k) k π) :
    let s := (n - 1) / k
    let r := n - s * k
    (∀ x : ZMod n, ∀ [DecidablePred fun y : ZMod n ↦ IsFree n s k π (x, y)],
      (Finset.univ.filter fun y : ZMod n ↦ IsFree n s k π (x, y)).card = r) ∧
    (∀ y : ZMod n, ∀ [DecidablePred fun x : ZMod n ↦ IsFree n s k π (x, y)],
      (Finset.univ.filter fun x : ZMod n ↦ IsFree n s k π (x, y)).card = r) ∧
    (∀ [DecidablePred (IsFree n s k π)],
      (Finset.univ.filter (IsFree n s k π)).card = n * r) := by
  intro s r
  obtain ⟨hn, hr1⟩ := standing_of_div hk hkn
  obtain ⟨_, _, _, hsn, hkn', _, _⟩ := standing_bounds hn hr1 hrs hrk
  exact ⟨fun x _ ↦ @card_col_freeCells n s k r hn hsn.le hkn'.le _ π hπ x _,
    fun y _ ↦ @card_row_freeCells n s k r hn hsn.le hkn'.le _ π hπ y _,
    card_freeCells hn hsn.le hkn'.le hπ⟩

/-! ### Section 2.2: Touching Edges and Neighbor Permutations (`lem:touching`) -/

/-- Rectangle `R_j` touches the top edge of `R_i`. -/
@[expose] def TouchesTop (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i j : ZMod n) : Prop :=
  π j = π i + (k : ZMod n) ∧ ZMod.leeWeight (i - j) < s

/-- Rectangle `R_j` touches the bottom edge of `R_i`. -/
@[expose] def TouchesBottom (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i j : ZMod n) : Prop :=
  TouchesTop n s k π j i

/-- Rectangle `R_j` touches the right edge of `R_i`. -/
@[expose] def TouchesRight (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i j : ZMod n) : Prop :=
  j = i + (s : ZMod n) ∧ ZMod.leeWeight (π i - π j) < k

/-- Rectangle `R_j` touches the left edge of `R_i`. -/
@[expose] def TouchesLeft (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i j : ZMod n) : Prop :=
  TouchesRight n s k π j i

/-- Permutation mapping `i : ZMod n` to its top neighbor `j` (`π j = π i + k`). -/
@[expose] def topPerm (n s k : ℕ) (π : Equiv.Perm (ZMod n)) : Equiv.Perm (ZMod n) :=
  let _ := s
  π.trans ((Equiv.addRight (k : ZMod n)).trans π.symm)

/-- Inverse of `topPerm`, mapping `i : ZMod n` to its bottom neighbor `j` (`π j = π i - k`). -/
@[expose] def bottomPerm (n s k : ℕ) (π : Equiv.Perm (ZMod n)) : Equiv.Perm (ZMod n) :=
  (topPerm n s k π).symm

/-- Permutation mapping `i : ZMod n` to its right neighbor `i + s`. -/
@[expose] def rightPerm (n s : ℕ) : Equiv.Perm (ZMod n) :=
  Equiv.addRight (s : ZMod n)

/-- Inverse of `rightPerm`, mapping `i : ZMod n` to its left neighbor `i - s`. -/
@[expose] def leftPerm (n s : ℕ) : Equiv.Perm (ZMod n) :=
  (rightPerm n s).symm

@[simp, grind =] theorem topPerm_apply (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    topPerm n s k π i = π.symm (π i + (k : ZMod n)) := rfl

@[simp, grind =] theorem bottomPerm_apply (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    bottomPerm n s k π i = π.symm (π i - (k : ZMod n)) := by
  simp [bottomPerm, topPerm, sub_eq_add_neg]

@[simp, grind =] theorem rightPerm_apply (n s : ℕ) (i : ZMod n) :
    rightPerm n s i = i + (s : ZMod n) := rfl

@[simp, grind =] theorem leftPerm_apply (n s : ℕ) (i : ZMod n) :
    leftPerm n s i = i - (s : ZMod n) := by
  simp [leftPerm, rightPerm, sub_eq_add_neg]

@[grind =] theorem pi_topPerm (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    π (topPerm n s k π i) = π i + (k : ZMod n) := by simp

@[grind =] theorem pi_bottomPerm (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    π (bottomPerm n s k π i) = π i - (k : ZMod n) := by simp

@[grind =] theorem topPerm_bottomPerm (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    topPerm n s k π (bottomPerm n s k π i) = i := (topPerm n s k π).apply_symm_apply i

@[grind =] theorem bottomPerm_topPerm (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    bottomPerm n s k π (topPerm n s k π i) = i := (topPerm n s k π).symm_apply_apply i

@[grind =] theorem rightPerm_leftPerm (n s : ℕ) (i : ZMod n) :
    rightPerm n s (leftPerm n s i) = i := (rightPerm n s).apply_symm_apply i

@[grind =] theorem leftPerm_rightPerm (n s : ℕ) (i : ZMod n) :
    leftPerm n s (rightPerm n s i) = i := (rightPerm n s).symm_apply_apply i

@[simp, grind =] theorem topPerm_negPerm (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    topPerm n s k (negPerm π) = bottomPerm n s k π := by
  ext i; simp [negPerm, sub_eq_add_neg, neg_add_rev, add_comm]

@[simp, grind =] theorem bottomPerm_negPerm (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    bottomPerm n s k (negPerm π) = topPerm n s k π := by
  ext i; simp [negPerm, sub_eq_add_neg, add_comm]

theorem touchesTop_iff_exists_mem_rectCells {n s k : ℕ} (hs : 0 < s) (hk0 : 0 < k) (hk : k < n)
    [NeZero n] {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i j : ZMod n) :
    TouchesTop n s k π i j ↔
      ∃ x < s, (i + (x : ZMod n), π i + (k : ZMod n)) ∈ rectCells n s k π j := by
  simp only [TouchesTop, mem_rectCells_iff]
  constructor
  · rintro ⟨hpi, hlee⟩
    rcases (leeWeight_sub_lt_iff i j).mp hlee with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · refine ⟨0, hs, x, hx, 0, hk0, Prod.ext (by simp) ?_⟩
      simp [hpi]
    · refine ⟨x, hx, 0, hs, 0, hk0, Prod.ext (by simp) ?_⟩
      simp [hpi]
  · rintro ⟨x, hx, x', hx', y', hy', hpair⟩
    have hij_sub : i - j = (((x' : ℤ) - x : ℤ) : ZMod n) := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      exact sub_eq_sub_iff_add_eq_add.mpr ((congrArg Prod.fst hpair).trans (add_comm _ _))
    have hyeq := congrArg Prod.snd hpair
    have hy0 : y' = 0 := by
      by_contra hy_pos
      exact clash_absurd_y hk hπ ((x' : ℤ) - x) ((y' : ℤ) - k) hij_sub
        (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
            exact sub_eq_sub_iff_add_eq_add.mpr (hyeq.trans (add_comm _ _)))
        (by omega) (by omega) (by omega) (by omega) (by omega)
    subst hy0
    rw [Nat.cast_zero, add_zero] at hyeq
    exact ⟨hyeq.symm, leeWeight_sub_lt_of_eq (by omega) (by omega) hij_sub⟩

theorem touchesRight_iff_exists_mem_rectCells {n s k : ℕ} (hs0 : 0 < s) (hs : s < n) (hk : 0 < k)
    [NeZero n] {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i j : ZMod n) :
    TouchesRight n s k π i j ↔
      ∃ y < k, (i + (s : ZMod n), π i + (y : ZMod n)) ∈ rectCells n s k π j := by
  simp only [TouchesRight, mem_rectCells_iff]
  constructor
  · rintro ⟨rfl, hlee⟩
    rcases (leeWeight_sub_lt_iff (π i) (π (i + (s : ZMod n)))).mp hlee with
      ⟨y, hy, hpi⟩ | ⟨y, hy, hpi⟩
    · refine ⟨0, hk, 0, hs0, y, hy, Prod.ext (by simp) ?_⟩
      simp [hpi]
    · refine ⟨y, hy, 0, hs0, 0, hk, Prod.ext (by simp) ?_⟩
      simp [hpi]
  · rintro ⟨y, hy, x', hx', y', hy', hpair⟩
    have hxeq := congrArg Prod.fst hpair
    have hpi_sub : π i - π j = (((y' : ℤ) - y : ℤ) : ZMod n) := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      exact sub_eq_sub_iff_add_eq_add.mpr ((congrArg Prod.snd hpair).trans (add_comm _ _))
    have hx0 : x' = 0 := by
      by_contra hx_pos
      exact clash_absurd_x hs hπ ((x' : ℤ) - s) ((y' : ℤ) - y)
        (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
            exact sub_eq_sub_iff_add_eq_add.mpr (hxeq.trans (add_comm _ _)))
        hpi_sub (by omega) (by omega) (by omega) (by omega) (by omega)
    subst hx0
    rw [Nat.cast_zero, add_zero] at hxeq
    dsimp only at hxeq
    exact ⟨hxeq.symm, leeWeight_sub_lt_of_eq (by omega) (by omega) hpi_sub⟩

private theorem exists_not_free_of_lt {n m : ℕ} [NeZero n]
    (f : ℕ → ZMod n) (hinj : ∀ a < m, ∀ b < m, f a = f b → a = b)
    (P : ZMod n → Prop) [DecidablePred P] (hcard : (Finset.univ.filter P).card < m) :
    ∃ a < m, ¬ P (f a) := by
  classical
  let S : Finset (ZMod n) := (Finset.range m).image f
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact hinj a ha b hb hab
  have hnot : ¬ S ⊆ Finset.univ.filter P := fun hsub ↦ by
    have hle : m ≤ (Finset.univ.filter P).card := hScard ▸ Finset.card_le_card hsub
    omega
  obtain ⟨z, hzS, hzP⟩ := Finset.not_subset.mp hnot
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzS
  exact ⟨a, Finset.mem_range.mp ha, fun hPa ↦ hzP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPa⟩)⟩

theorem touchesTop_topPerm {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    TouchesTop n s k π i (topPerm n s k π i) := by
  classical
  obtain ⟨_, _, _, hsn, hkn, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  have hcard :
      (Finset.univ.filter fun x : ZMod n ↦ IsFree n s k π (x, π i + (k : ZMod n))).card < s := by
    rw [card_row_freeCells hn hsn.le hkn.le hπ _]; exact hrs
  obtain ⟨x, hx, hx_not_free⟩ := exists_not_free_of_lt (fun x : ℕ ↦ i + (x : ZMod n))
    (fun a ha b hb heq ↦ by
      have hv := congrArg ZMod.val (add_left_cancel heq)
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv)
    (fun x ↦ IsFree n s k π (x, π i + (k : ZMod n))) hcard
  simp only [isFree_iff, not_forall, not_not] at hx_not_free
  obtain ⟨j, hj⟩ := hx_not_free
  have htouch :=
    (touchesTop_iff_exists_mem_rectCells (by omega) (by omega) hkn hπ i j).mpr ⟨x, hx, hj⟩
  rwa [← (π.injective (htouch.1.trans (pi_topPerm n s k π i).symm) : j = topPerm n s k π i)]

theorem topPerm_eq_iff {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i j : ZMod n) :
    topPerm n s k π i = j ↔ TouchesTop n s k π i j :=
  ⟨by rintro rfl; exact touchesTop_topPerm hn hr1 hrs hrk hπ i,
   fun h ↦ π.injective ((pi_topPerm n s k π i).trans h.1.symm)⟩

theorem touchesBottom_bottomPerm {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    TouchesBottom n s k π i (bottomPerm n s k π i) := by
  simpa [TouchesBottom] using touchesTop_topPerm hn hr1 hrs hrk hπ (bottomPerm n s k π i)

theorem bottomPerm_eq_iff {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i j : ZMod n) :
    bottomPerm n s k π i = j ↔ TouchesBottom n s k π i j := by
  rw [TouchesBottom, bottomPerm, Equiv.symm_apply_eq, eq_comm,
    topPerm_eq_iff hn hr1 hrs hrk hπ j i]

theorem touchesRight_rightPerm {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    TouchesRight n s k π i (rightPerm n s i) := by
  classical
  obtain ⟨_, _, _, hsn, hkn, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  have hcard :
      (Finset.univ.filter fun y : ZMod n ↦ IsFree n s k π (i + (s : ZMod n), y)).card < k := by
    rw [card_col_freeCells hn hsn.le hkn.le hπ _]; exact hrk
  obtain ⟨y, hy, hy_not_free⟩ := exists_not_free_of_lt (fun y : ℕ ↦ π i + (y : ZMod n))
    (fun a ha b hb heq ↦ by
      have hv := congrArg ZMod.val (add_left_cancel heq)
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv)
    (fun y ↦ IsFree n s k π (i + (s : ZMod n), y)) hcard
  simp only [isFree_iff, not_forall, not_not] at hy_not_free
  obtain ⟨j, hj⟩ := hy_not_free
  have htouch :=
    (touchesRight_iff_exists_mem_rectCells (by omega) hsn (by omega) hπ i j).mpr ⟨y, hy, hj⟩
  have hj_eq : j = rightPerm n s i := htouch.1
  rwa [← hj_eq]

theorem rightPerm_eq_iff {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i j : ZMod n) :
    rightPerm n s i = j ↔ TouchesRight n s k π i j :=
  ⟨by rintro rfl; exact touchesRight_rightPerm hn hr1 hrs hrk hπ i, fun h ↦ h.1.symm⟩

theorem touchesLeft_leftPerm {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    TouchesLeft n s k π i (leftPerm n s i) := by
  simpa [TouchesLeft] using touchesRight_rightPerm hn hr1 hrs hrk hπ (leftPerm n s i)

theorem leftPerm_eq_iff {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i j : ZMod n) :
    leftPerm n s i = j ↔ TouchesLeft n s k π i j := by
  rw [TouchesLeft, leftPerm, Equiv.symm_apply_eq, eq_comm,
    rightPerm_eq_iff hn hr1 hrs hrk hπ j i]

/-- Lemma `lem:touching`: every rectangle `R_i` has a unique touching neighbor on each side. -/
theorem lemma_touching {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hrk : n - (n - 1) / k * k < k) (hrs : n - (n - 1) / k * k < (n - 1) / k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n ((n - 1) / k) k π) :
    let s := (n - 1) / k
    (∀ i : ZMod n, ∃! j : ZMod n, TouchesTop n s k π i j) ∧
    (∀ i : ZMod n, ∃! j : ZMod n, TouchesBottom n s k π i j) ∧
    (∀ i : ZMod n, ∃! j : ZMod n, TouchesRight n s k π i j) ∧
    (∀ i : ZMod n, ∃! j : ZMod n, TouchesLeft n s k π i j) := by
  intro s
  obtain ⟨hn, hr1⟩ := standing_of_div hk hkn
  refine ⟨fun i ↦ ⟨topPerm n s k π i, touchesTop_topPerm hn hr1 hrs hrk hπ i,
      fun j hj ↦ ((topPerm_eq_iff hn hr1 hrs hrk hπ i j).mpr hj).symm⟩,
    fun i ↦ ⟨bottomPerm n s k π i, touchesBottom_bottomPerm hn hr1 hrs hrk hπ i,
      fun j hj ↦ ((bottomPerm_eq_iff hn hr1 hrs hrk hπ i j).mpr hj).symm⟩,
    fun i ↦ ⟨rightPerm n s i, touchesRight_rightPerm hn hr1 hrs hrk hπ i,
      fun j hj ↦ ((rightPerm_eq_iff hn hr1 hrs hrk hπ i j).mpr hj).symm⟩,
    fun i ↦ ⟨leftPerm n s i, touchesLeft_leftPerm hn hr1 hrs hrk hπ i,
      fun j hj ↦ ((leftPerm_eq_iff hn hr1 hrs hrk hπ i j).mpr hj).symm⟩⟩

/-! ### Section 2.3: Warp Graph, Weft Graph, and Thread Sizes (`lem:threadsize`) -/

/-- The warp graph `Γ` on `ZMod n`, joining `i` and `j` when `R_i` and `R_j` touch horizontally. -/
@[expose] def warpGraph (n s k : ℕ) (π : Equiv.Perm (ZMod n)) : SimpleGraph (ZMod n) where
  Adj i j := i ≠ j ∧ (TouchesRight n s k π i j ∨ TouchesLeft n s k π i j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The weft graph `Δ` on `ZMod n`, joining `i` and `j` when `R_i` and `R_j` touch vertically. -/
@[expose] def weftGraph (n s k : ℕ) (π : Equiv.Perm (ZMod n)) : SimpleGraph (ZMod n) where
  Adj i j := i ≠ j ∧ (TouchesTop n s k π i j ∨ TouchesBottom n s k π i j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Canonical projection from `ZMod n` to warp threads `ZMod (Nat.gcd n s)`. -/
@[expose] def warpProj (n s : ℕ) : ZMod n →+ ZMod (Nat.gcd n s) :=
  (ZMod.castHom (Nat.gcd_dvd_left n s) (ZMod (Nat.gcd n s))).toAddMonoidHom

/-- Canonical projection from `ZMod n` to weft threads `ZMod (Nat.gcd n k)`. -/
@[expose] def weftProj (n k : ℕ) : ZMod n →+ ZMod (Nat.gcd n k) :=
  (ZMod.castHom (Nat.gcd_dvd_left n k) (ZMod (Nat.gcd n k))).toAddMonoidHom

@[simp] theorem warpProj_apply (n s : ℕ) (x : ZMod n) :
    warpProj n s x = ZMod.castHom (Nat.gcd_dvd_left n s) (ZMod (Nat.gcd n s)) x := rfl

@[simp] theorem weftProj_apply (n k : ℕ) (x : ZMod n) :
    weftProj n k x = ZMod.castHom (Nat.gcd_dvd_left n k) (ZMod (Nat.gcd n k)) x := rfl

theorem warpProj_intCast (n s : ℕ) (z : ℤ) :
    warpProj n s (z : ZMod n) = (z : ZMod (Nat.gcd n s)) := by
  rw [warpProj_apply, map_intCast]

theorem weftProj_intCast (n k : ℕ) (z : ℤ) :
    weftProj n k (z : ZMod n) = (z : ZMod (Nat.gcd n k)) := by
  rw [weftProj_apply, map_intCast]

theorem warpProj_surjective (n s : ℕ) : Function.Surjective (warpProj n s) :=
  ZMod.castHom_surjective (Nat.gcd_dvd_left n s)

theorem weftProj_surjective (n k : ℕ) : Function.Surjective (weftProj n k) :=
  ZMod.castHom_surjective (Nat.gcd_dvd_left n k)

private theorem graph_adj_of_perm {V : Type*} (f : Equiv.Perm V)
    (T : V → V → Prop) (hT : ∀ x y, f x = y ↔ T x y) (hne : ∀ x, f x ≠ x) (x y : V) :
    (x ≠ y ∧ (T x y ∨ T y x)) ↔ y = f x ∨ x = f y := by
  rw [← hT x y, ← hT y x]
  exact ⟨fun ⟨_, h⟩ ↦ h.imp Eq.symm Eq.symm,
    by rintro (rfl | rfl); exacts [⟨(hne x).symm, Or.inl rfl⟩, ⟨hne y, Or.inr rfl⟩]⟩

theorem warpGraph_adj_iff {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i j : ZMod n) :
    (warpGraph n s k π).Adj i j ↔ j = rightPerm n s i ∨ i = rightPerm n s j := by
  obtain ⟨_, _, _, hsn, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  exact graph_adj_of_perm (rightPerm n s) (TouchesRight n s k π)
    (rightPerm_eq_iff hn hr1 hrs hrk hπ) (fun x heq ↦ by
      have hs0 : (s : ZMod n) = 0 := add_eq_left.mp heq
      rw [ZMod.natCast_eq_zero_iff] at hs0
      exact absurd (Nat.le_of_dvd (by omega) hs0) (by omega)) i j

theorem weftGraph_adj_iff {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i j : ZMod n) :
    (weftGraph n s k π).Adj i j ↔ j = topPerm n s k π i ∨ i = topPerm n s k π j := by
  obtain ⟨_, _, _, _, hkn, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  exact graph_adj_of_perm (topPerm n s k π) (TouchesTop n s k π)
    (topPerm_eq_iff hn hr1 hrs hrk hπ) (fun x heq ↦ by
      have hpi := congrArg π heq; rw [pi_topPerm] at hpi
      have hk0 : (k : ZMod n) = 0 := add_eq_left.mp hpi
      rw [ZMod.natCast_eq_zero_iff] at hk0
      exact absurd (Nat.le_of_dvd (by omega) hk0) (by omega)) i j

theorem perm_pow_conj {n a : ℕ} (f φ : Equiv.Perm (ZMod n))
    (hstep : ∀ x : ZMod n, φ (f x) = φ x + (a : ZMod n)) (m : ℕ) (x : ZMod n) :
    φ ((f ^ m) x) = φ x + ((m * a : ℕ) : ZMod n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih, Nat.succ_mul, Nat.cast_add, add_assoc]

private theorem orderOf_perm_step {n a : ℕ} (hn : 0 < n) (f φ : Equiv.Perm (ZMod n))
    (hstep : ∀ x : ZMod n, φ (f x) = φ x + (a : ZMod n)) :
    orderOf f = n / Nat.gcd n a := by
  have : NeZero n := ⟨by omega⟩
  set L := n / Nat.gcd n a
  have hL_pos : 0 < L := Nat.div_pos (Nat.gcd_le_left a hn) (Nat.gcd_pos_of_pos_left a hn)
  rw [orderOf_eq_iff hL_pos]
  refine ⟨?_, fun m hm_lt hm_pos heq ↦ ?_⟩
  · ext x; apply φ.injective
    rw [perm_pow_conj f φ hstep, Equiv.Perm.one_apply,
      (mul_natCast_zmod_eq_zero_iff hn).mpr dvd_rfl, add_zero]
  · have h0 := congrArg (fun g ↦ φ (g 0)) heq
    rw [perm_pow_conj f φ hstep, Equiv.Perm.one_apply, add_eq_left] at h0
    exact absurd (Nat.le_of_dvd hm_pos ((mul_natCast_zmod_eq_zero_iff hn).mp h0)) (by omega)

theorem reachable_of_adj_perm {V : Type*} [Finite V] (G : SimpleGraph V)
    (f : Equiv.Perm V) (hadj : ∀ x y : V, G.Adj x y ↔ y = f x ∨ x = f y) (x y : V) :
    G.Reachable x y ↔ ∃ m : ℕ, (f ^ m) x = y := by
  have := Fintype.ofFinite V
  constructor
  · intro hreach; obtain ⟨w⟩ := hreach
    induction w with
    | nil => exact ⟨0, rfl⟩
    | @cons u v w huv _ ih =>
      obtain ⟨m, rfl⟩ := ih
      rcases (hadj u v).mp huv with rfl | rfl
      · exact ⟨m + 1, by rw [pow_succ, Equiv.Perm.mul_apply]⟩
      · obtain ⟨t, ht⟩ : ∃ t : ℕ, t + 1 = orderOf f :=
          ⟨orderOf f - 1, Nat.sub_add_cancel (orderOf_pos f)⟩
        refine ⟨m + t, ?_⟩
        calc (f ^ (m + t)) (f v) = (f ^ (m + t + 1)) v := by rw [pow_succ, Equiv.Perm.mul_apply]
          _ = (f ^ (m + orderOf f)) v := by rw [add_assoc, ht]
          _ = (f ^ m) ((f ^ orderOf f) v) := by rw [pow_add, Equiv.Perm.mul_apply]
          _ = (f ^ m) v := by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]
  · rintro ⟨m, rfl⟩
    induction m with
    | zero => exact SimpleGraph.Reachable.refl x
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (SimpleGraph.Adj.reachable ((hadj _ _).mpr (Or.inl rfl)))

theorem perm_pow_apply_eq_iff {V : Type*} [Finite V] (f : Equiv.Perm V)
    (hunif : ∀ (d : ℕ) (x : V), (f ^ d) x = x → f ^ d = 1) (x : V) (a b : ℕ) :
    (f ^ a) x = (f ^ b) x ↔ a % orderOf f = b % orderOf f := by
  have := Fintype.ofFinite V
  set L := orderOf f
  have hL : 0 < L := orderOf_pos f
  have hmod : ∀ m : ℕ, (f ^ m) x = (f ^ (m % L)) x := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m L, pow_add, Equiv.Perm.mul_apply]
    rw [← Equiv.Perm.mul_apply, Commute.pow_pow_self f (L * (m / L)) (m % L),
      Equiv.Perm.mul_apply, pow_mul, pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]
  constructor
  · intro heq; rw [hmod a, hmod b] at heq
    wlog hle : a % L ≤ b % L generalizing a b
    · exact (this b a heq.symm (le_of_not_ge hle)).symm
    have hdiff : (f ^ (b % L - a % L)) x = x := by
      apply (f ^ (a % L)).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle, heq]
    have hdvd := orderOf_dvd_of_pow_eq_one (hunif (b % L - a % L) x hdiff)
    have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (by have := Nat.mod_lt b hL; omega)
    omega
  · intro h; rw [hmod a, hmod b, h]

private noncomputable def componentIsoCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : Equiv.Perm V)
    (hadj : ∀ x y : V, G.Adj x y ↔ y = f x ∨ x = f y)
    (hunif : ∀ (d : ℕ) (x : V), (f ^ d) x = x → f ^ d = 1)
    {L : ℕ} (hord : orderOf f = L) (hL3 : 3 ≤ L) (x : V) :
    SimpleGraph.cycleGraph L ≃g (G.connectedComponentMk x).toSimpleGraph where
  toFun m := ⟨(f ^ m.val) x, SimpleGraph.ConnectedComponent.mem_supp_iff _ _ |>.mpr
    (SimpleGraph.ConnectedComponent.eq.mpr
      ((reachable_of_adj_perm G f hadj x _).mpr ⟨m.val, rfl⟩)).symm⟩
  invFun y := by
    have hy : ∃ m : ℕ, (f ^ m) x = y.1 := (reachable_of_adj_perm G f hadj x y.1).mp
      (SimpleGraph.ConnectedComponent.eq.mp
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _ |>.mp y.2).symm)
    exact ⟨Nat.find hy % L, Nat.mod_lt _ (by omega)⟩
  left_inv m := by
    ext
    change Nat.find _ % L = m.val
    have hspec := Nat.find_spec (p := fun t : ℕ ↦ (f ^ t) x = (f ^ m.val) x) ⟨m.val, rfl⟩
    rw [perm_pow_apply_eq_iff f hunif x, hord] at hspec
    rw [hspec, Nat.mod_eq_of_lt m.isLt]
  right_inv y := by
    ext
    have hy : ∃ t : ℕ, (f ^ t) x = y.1 := (reachable_of_adj_perm G f hadj x y.1).mp
      (SimpleGraph.ConnectedComponent.eq.mp
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _ |>.mp y.2).symm)
    have hmod : (f ^ (Nat.find hy % L)) x = (f ^ Nat.find hy) x := by
      rw [perm_pow_apply_eq_iff f hunif x, hord, Nat.mod_mod]
    exact hmod.trans (Nat.find_spec hy)
  map_rel_iff' {u v} := by
    rw [SimpleGraph.cycleGraph_adj']
    change G.Adj ((f ^ u.val) x) ((f ^ v.val) x) ↔ (u - v).val = 1 ∨ (v - u).val = 1
    rw [hadj]
    have hstep : ∀ a b : Fin L, (f ^ b.val) x = f ((f ^ a.val) x) ↔ (b - a).val = 1 := fun a b ↦ by
      have ha := a.isLt; have hb := b.isLt
      have hfa : f ((f ^ a.val) x) = (f ^ (a.val + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hfa, perm_pow_apply_eq_iff f hunif x, hord, Nat.mod_eq_of_lt hb, Fin.val_sub]
      by_cases h1 : L - a.val + b.val < L <;> by_cases h2 : a.val + 1 < L
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
      · have ha1 : a.val + 1 = L := by omega
        rw [Nat.mod_eq_of_lt h1, ha1, Nat.mod_self]; omega
      · have hsub : (L - a.val + b.val) % L = L - a.val + b.val - L := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub, Nat.mod_eq_of_lt h2]; omega
      · have ha1 : a.val + 1 = L := by omega
        have hsub : (L - a.val + b.val) % L = L - a.val + b.val - L := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub, ha1, Nat.mod_self]; omega
    rw [hstep u v, hstep v u, or_comm]

private theorem degree_of_adj_perm {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : Equiv.Perm V)
    (hadj : ∀ x y : V, G.Adj x y ↔ y = f x ∨ x = f y)
    (hunif : ∀ (d : ℕ) (x : V), (f ^ d) x = x → f ^ d = 1)
    (hL3 : 3 ≤ orderOf f) (x : V) :
    G.degree x = 2 := by
  classical
  have hset : G.neighborFinset x = {f x, f.symm x} := by
    ext y; rw [SimpleGraph.mem_neighborFinset, hadj]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl); exacts [Or.inl rfl, Or.inr (f.symm_apply_apply y).symm],
      by rintro (rfl | rfl); exacts [Or.inl rfl, Or.inr (f.apply_symm_apply x).symm]⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_pair]
  intro heq
  have h2 : (f ^ 2) (f.symm x) = f.symm x := by
    rw [pow_two, Equiv.Perm.mul_apply, f.apply_symm_apply, heq]
  exact absurd (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (hunif 2 (f.symm x) h2)))
    (by omega)

theorem orderOf_rightPerm {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k) :
    orderOf (rightPerm n s) = n / Nat.gcd n s := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  exact orderOf_perm_step (by omega) (rightPerm n s) (Equiv.refl (ZMod n)) fun _ ↦ rfl

theorem orderOf_topPerm {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (π : Equiv.Perm (ZMod n)) :
    orderOf (topPerm n s k π) = n / Nat.gcd n k := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  exact orderOf_perm_step (by omega) (topPerm n s k π) π (pi_topPerm n s k π)

theorem warpGraph_reachable_iff {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i j : ZMod n) :
    (warpGraph n s k π).Reachable i j ↔ warpProj n s i = warpProj n s j := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  rw [reachable_of_adj_perm (warpGraph n s k π) (rightPerm n s)
    (warpGraph_adj_iff hn hr1 hrs hrk hπ)]
  have hpow : ∀ m : ℕ, (rightPerm n s ^ m) i = j ↔ j = i + ((m * s : ℕ) : ZMod n) := fun m ↦ by
    have h := perm_pow_conj (rightPerm n s) (Equiv.refl (ZMod n)) (fun _ ↦ rfl) m i
    simp only [Equiv.refl_apply] at h
    rw [h, eq_comm]
  simp_rw [hpow]
  exact (zmod_castHom_eq_iff_exists_mul (by omega) i j).symm

theorem weftGraph_reachable_iff {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i j : ZMod n) :
    (weftGraph n s k π).Reachable i j ↔ weftProj n k (π i) = weftProj n k (π j) := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  rw [reachable_of_adj_perm (weftGraph n s k π) (topPerm n s k π)
    (weftGraph_adj_iff hn hr1 hrs hrk hπ)]
  have hpow : ∀ m : ℕ, (topPerm n s k π ^ m) i = j ↔ π j = π i + ((m * k : ℕ) : ZMod n) :=
    fun m ↦ by
      rw [← π.injective.eq_iff, perm_pow_conj (topPerm n s k π) π (pi_topPerm n s k π), eq_comm]
  simp_rw [hpow]
  exact (zmod_castHom_eq_iff_exists_mul (by omega) (π i) (π j)).symm

private theorem rightPerm_unif {n s : ℕ} (d : ℕ) (x : ZMod n) (hx : (rightPerm n s ^ d) x = x) :
    rightPerm n s ^ d = 1 := by
  have hstep := perm_pow_conj (rightPerm n s) (Equiv.refl (ZMod n)) (fun _ ↦ rfl) d
  have h0 := hstep x; rw [hx, Equiv.refl_apply, eq_comm, add_eq_left] at h0
  ext y; have hy := hstep y; rw [Equiv.refl_apply, Equiv.refl_apply, h0, add_zero] at hy
  exact hy

private theorem topPerm_unif {n s k : ℕ} (π : Equiv.Perm (ZMod n)) (d : ℕ) (x : ZMod n)
    (hx : (topPerm n s k π ^ d) x = x) : topPerm n s k π ^ d = 1 := by
  have hstep := perm_pow_conj (topPerm n s k π) π (pi_topPerm n s k π) d
  have h0 := hstep x; rw [hx, eq_comm, add_eq_left] at h0
  ext y; apply π.injective; rw [hstep y, h0, add_zero, Equiv.Perm.one_apply]

private theorem three_le_div_gcd {n a : ℕ} (ha : 0 < a) (h2a : 2 * a < n) :
    3 ≤ n / Nat.gcd n a := by
  set d := Nat.gcd n a
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a (by omega)
  have hd_le : d ≤ a := Nat.gcd_le_right n ha
  have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n a)
  by_contra hlt
  have hle : n / d ≤ 2 := by omega
  have hmul : d * (n / d) ≤ d * 2 := Nat.mul_le_mul_left d hle
  omega

/-- Graph isomorphism between a warp thread and `SimpleGraph.cycleGraph (n / Nat.gcd n s)`. -/
noncomputable def warpThreadIsoCycle {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    SimpleGraph.cycleGraph (n / Nat.gcd n s) ≃g
      ((warpGraph n s k π).connectedComponentMk i).toSimpleGraph := by
  obtain ⟨_, _, hn5, _, _, h2s, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  exact componentIsoCycle (warpGraph n s k π) (rightPerm n s)
    (warpGraph_adj_iff hn hr1 hrs hrk hπ) rightPerm_unif
    (orderOf_rightPerm hn hr1 hrs hrk) (three_le_div_gcd (by omega) h2s) i

/-- Graph isomorphism between a weft thread and `SimpleGraph.cycleGraph (n / Nat.gcd n k)`. -/
noncomputable def weftThreadIsoCycle {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    SimpleGraph.cycleGraph (n / Nat.gcd n k) ≃g
      ((weftGraph n s k π).connectedComponentMk i).toSimpleGraph := by
  obtain ⟨_, _, hn5, _, _, _, h2k⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  exact componentIsoCycle (weftGraph n s k π) (topPerm n s k π)
    (weftGraph_adj_iff hn hr1 hrs hrk hπ) (topPerm_unif π)
    (orderOf_topPerm hn hr1 hrs hrk π) (three_le_div_gcd (by omega) h2k) i

theorem card_warpThread {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n)
    [Fintype ((warpGraph n s k π).connectedComponentMk i).supp] :
    Fintype.card ((warpGraph n s k π).connectedComponentMk i).supp = n / Nat.gcd n s := by
  have e : Fin (n / Nat.gcd n s) ≃ ((warpGraph n s k π).connectedComponentMk i).supp :=
    (warpThreadIsoCycle hn hr1 hrs hrk hπ i).toEquiv
  rw [← Fintype.card_congr e, Fintype.card_fin]

theorem card_weftThread {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n)
    [Fintype ((weftGraph n s k π).connectedComponentMk i).supp] :
    Fintype.card ((weftGraph n s k π).connectedComponentMk i).supp = n / Nat.gcd n k := by
  have e : Fin (n / Nat.gcd n k) ≃ ((weftGraph n s k π).connectedComponentMk i).supp :=
    (weftThreadIsoCycle hn hr1 hrs hrk hπ i).toEquiv
  rw [← Fintype.card_congr e, Fintype.card_fin]

theorem degree_warpGraph {n s k r : ℕ} [NeZero n]
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n)
    [DecidableRel (warpGraph n s k π).Adj] :
    (warpGraph n s k π).degree i = 2 := by
  obtain ⟨_, _, _, _, _, h2s, _⟩ := standing_bounds hn hr1 hrs hrk
  exact degree_of_adj_perm (warpGraph n s k π) (rightPerm n s)
    (warpGraph_adj_iff hn hr1 hrs hrk hπ) rightPerm_unif
    (orderOf_rightPerm hn hr1 hrs hrk ▸ three_le_div_gcd (by omega) h2s) i

theorem degree_weftGraph {n s k r : ℕ} [NeZero n]
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n)
    [DecidableRel (weftGraph n s k π).Adj] :
    (weftGraph n s k π).degree i = 2 := by
  obtain ⟨_, _, _, _, _, _, h2k⟩ := standing_bounds hn hr1 hrs hrk
  exact degree_of_adj_perm (weftGraph n s k π) (topPerm n s k π)
    (weftGraph_adj_iff hn hr1 hrs hrk hπ) (topPerm_unif π)
    (orderOf_topPerm hn hr1 hrs hrk π ▸ three_le_div_gcd (by omega) h2k) i

/-- Lemma `lem:threadsize`: warp threads are cycles of length `n / Nat.gcd n s` and weft threads
are cycles of length `n / Nat.gcd n k`, corresponding to congruence classes mod `d_s` and `d_k`. -/
theorem lemma_threadsize {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hkn : k < n)
    (hrk : n - (n - 1) / k * k < k) (hrs : n - (n - 1) / k * k < (n - 1) / k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n ((n - 1) / k) k π) :
    let s := (n - 1) / k
    (∀ i : ZMod n,
      Nonempty (SimpleGraph.cycleGraph (n / Nat.gcd n s) ≃g
        ((warpGraph n s k π).connectedComponentMk i).toSimpleGraph) ∧
      (∀ [Fintype ((warpGraph n s k π).connectedComponentMk i).supp],
        Fintype.card ((warpGraph n s k π).connectedComponentMk i).supp = n / Nat.gcd n s) ∧
      (∀ [DecidableRel (warpGraph n s k π).Adj], (warpGraph n s k π).degree i = 2)) ∧
    (∀ i j : ZMod n,
      (warpGraph n s k π).Reachable i j ↔ warpProj n s i = warpProj n s j) ∧
    (∀ i : ZMod n,
      Nonempty (SimpleGraph.cycleGraph (n / Nat.gcd n k) ≃g
        ((weftGraph n s k π).connectedComponentMk i).toSimpleGraph) ∧
      (∀ [Fintype ((weftGraph n s k π).connectedComponentMk i).supp],
        Fintype.card ((weftGraph n s k π).connectedComponentMk i).supp = n / Nat.gcd n k) ∧
      (∀ [DecidableRel (weftGraph n s k π).Adj], (weftGraph n s k π).degree i = 2)) ∧
    (∀ i j : ZMod n,
      (weftGraph n s k π).Reachable i j ↔ weftProj n k (π i) = weftProj n k (π j)) := by
  intro s
  let r := n - s * k
  obtain ⟨hn, hr1⟩ := standing_of_div hk hkn
  refine ⟨fun i ↦ ⟨⟨warpThreadIsoCycle hn hr1 hrs hrk hπ i⟩,
      card_warpThread hn hr1 hrs hrk hπ i,
      degree_warpGraph hn hr1 hrs hrk hπ i⟩,
    warpGraph_reachable_iff hn hr1 hrs hrk hπ,
    fun i ↦ ⟨⟨weftThreadIsoCycle hn hr1 hrs hrk hπ i⟩,
      card_weftThread hn hr1 hrs hrk hπ i,
      degree_weftGraph hn hr1 hrs hrk hπ i⟩,
    weftGraph_reachable_iff hn hr1 hrs hrk hπ⟩

/-! ### Section 2.4: Gap Dimensions and Orientation (`IsClockwise`, `IsAnticlockwise`) -/

/-- Width `u_i ∈ {1, ..., s - 1}` of the gap associated with `R_i`. -/
@[expose] def gapWidth (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) : ℕ :=
  ZMod.leeWeight (topPerm n s k π i - i)

/-- Height `v_i ∈ {1, ..., k - 1}` of the gap associated with `R_i`. -/
@[expose] def gapHeight (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) : ℕ :=
  ZMod.leeWeight ((π i + (k : ZMod n)) - (π (i + (s : ZMod n)) + (k : ZMod n)))

theorem gapWidth_def (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    gapWidth n s k π i = ZMod.leeWeight (topPerm n s k π i - i) := rfl

theorem gapHeight_def (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    gapHeight n s k π i =
      ZMod.leeWeight ((π i + (k : ZMod n)) - (π (i + (s : ZMod n)) + (k : ZMod n))) := rfl

@[simp, grind =] theorem gapHeight_eq (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    gapHeight n s k π i = ZMod.leeWeight (π i - π (i + (s : ZMod n))) := by
  rw [gapHeight_def, add_sub_add_right_eq_sub]

/-- Local clockwise orientation condition at rectangle `R_i`. -/
@[expose] def IsClockwiseRect (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) : Prop :=
  (∃ u, 1 ≤ u ∧ u < s ∧ π (i + (u : ZMod n)) = π i + (k : ZMod n)) ∧
  (∃ v, 1 ≤ v ∧ v < k ∧ π (i + (s : ZMod n)) + (v : ZMod n) = π i)

/-- Local anticlockwise orientation condition at rectangle `R_i`. -/
@[expose] def IsAnticlockwiseRect (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) : Prop :=
  (∃ u, 1 ≤ u ∧ u < s ∧ π (i - (u : ZMod n)) = π i + (k : ZMod n)) ∧
  (∃ v, 1 ≤ v ∧ v < k ∧ π (i + (s : ZMod n)) = π i + (v : ZMod n))

/-- A permutation `π : Equiv.Perm (ZMod n)` is clockwise for `(s, k)`. -/
@[expose] def IsClockwise (n s k : ℕ) (π : Equiv.Perm (ZMod n)) : Prop :=
  ∀ i : ZMod n,
    (∃ u, 1 ≤ u ∧ u < s ∧ π (i + (u : ZMod n)) = π i + (k : ZMod n)) ∧
    (∃ v, 1 ≤ v ∧ v < k ∧ π (i + (s : ZMod n)) + (v : ZMod n) = π i)

/-- A permutation `π : Equiv.Perm (ZMod n)` is anticlockwise for `(s, k)`. -/
@[expose] def IsAnticlockwise (n s k : ℕ) (π : Equiv.Perm (ZMod n)) : Prop :=
  ∀ i : ZMod n,
    (∃ u, 1 ≤ u ∧ u < s ∧ π (i - (u : ZMod n)) = π i + (k : ZMod n)) ∧
    (∃ v, 1 ≤ v ∧ v < k ∧ π (i + (s : ZMod n)) = π i + (v : ZMod n))

theorem isClockwise_def (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    IsClockwise n s k π = ∀ i : ZMod n, IsClockwiseRect n s k π i := rfl

theorem isAnticlockwise_def (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    IsAnticlockwise n s k π = ∀ i : ZMod n, IsAnticlockwiseRect n s k π i := rfl

@[simp, grind =] theorem isClockwise_iff (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    IsClockwise n s k π ↔ ∀ i : ZMod n, IsClockwiseRect n s k π i := Iff.rfl

@[simp, grind =] theorem isAnticlockwise_iff (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    IsAnticlockwise n s k π ↔ ∀ i : ZMod n, IsAnticlockwiseRect n s k π i := Iff.rfl

@[grind =] theorem isClockwise_addConstPerm_iff (n s k : ℕ)
    (π : Equiv.Perm (ZMod n)) (c : ZMod n) :
    IsClockwise n s k (addConstPerm π c) ↔ IsClockwise n s k π := by
  simp only [IsClockwise, addConstPerm_apply]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ <;> obtain ⟨⟨u, hu1, hus, hu⟩, ⟨v, hv1, hvk, hv⟩⟩ := h i
  · exact ⟨⟨u, hu1, hus, add_right_cancel (by rw [hu, add_right_comm])⟩,
      ⟨v, hv1, hvk, add_right_cancel (by rw [add_right_comm, hv])⟩⟩
  · exact ⟨⟨u, hu1, hus, by rw [hu, add_right_comm]⟩, ⟨v, hv1, hvk, by rw [add_right_comm, hv]⟩⟩

@[grind =] theorem isAnticlockwise_addConstPerm_iff (n s k : ℕ)
    (π : Equiv.Perm (ZMod n)) (c : ZMod n) :
    IsAnticlockwise n s k (addConstPerm π c) ↔ IsAnticlockwise n s k π := by
  simp only [IsAnticlockwise, addConstPerm_apply]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ <;> obtain ⟨⟨u, hu1, hus, hu⟩, ⟨v, hv1, hvk, hv⟩⟩ := h i
  · exact ⟨⟨u, hu1, hus, add_right_cancel (by rw [hu, add_right_comm])⟩,
      ⟨v, hv1, hvk, add_right_cancel (by rw [hv, add_right_comm])⟩⟩
  · exact ⟨⟨u, hu1, hus, by rw [hu, add_right_comm]⟩, ⟨v, hv1, hvk, by rw [add_right_comm, hv]⟩⟩

@[grind =]
theorem isClockwise_negPerm_iff (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    IsClockwise n s k (negPerm π) ↔ IsAnticlockwise n s k π := by
  simp only [IsClockwise, IsAnticlockwise, negPerm_apply]
  constructor
  · intro h i
    obtain ⟨⟨u, hu1, hus, hu⟩, _⟩ := h (π.symm (π i + (k : ZMod n)))
    obtain ⟨_, ⟨v, hv1, hvk, hv⟩⟩ := h i
    have h1 : π (π.symm (π i + (k : ZMod n)) + (u : ZMod n)) = π i := by
      rw [Equiv.apply_symm_apply] at hu; rw [← neg_inj, hu]; ring
    have h2 : π.symm (π i + (k : ZMod n)) = i - (u : ZMod n) := eq_sub_of_add_eq (π.injective h1)
    refine ⟨⟨u, hu1, hus, by rw [← h2, Equiv.apply_symm_apply]⟩, ⟨v, hv1, hvk, ?_⟩⟩
    calc π (i + (s : ZMod n))
        = -(-π (i + (s : ZMod n)) + (v : ZMod n)) + (v : ZMod n) := by ring
      _ = -(-π i) + (v : ZMod n) := by rw [hv]
      _ = π i + (v : ZMod n) := by ring
  · intro h i
    obtain ⟨⟨u, hu1, hus, hu⟩, _⟩ := h (π.symm (π i - (k : ZMod n)))
    obtain ⟨_, ⟨v, hv1, hvk, hv⟩⟩ := h i
    have h1 : π (π.symm (π i - (k : ZMod n)) - (u : ZMod n)) = π i := by
      rw [hu, Equiv.apply_symm_apply, sub_add_cancel]
    have h2 : π.symm (π i - (k : ZMod n)) = i + (u : ZMod n) := eq_add_of_sub_eq (π.injective h1)
    exact ⟨⟨u, hu1, hus, by rw [← h2, Equiv.apply_symm_apply]; ring⟩,
      ⟨v, hv1, hvk, by rw [hv]; ring⟩⟩

@[grind =]
theorem isAnticlockwise_negPerm_iff (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    IsAnticlockwise n s k (negPerm π) ↔ IsClockwise n s k π := by
  have hneg : negPerm (negPerm π) = π := by ext x; simp [negPerm]
  conv_rhs => rw [← hneg]
  exact (isClockwise_negPerm_iff n s k (negPerm π)).symm

theorem gapWidth_of_cwRect {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (π : Equiv.Perm (ZMod n)) (i : ZMod n) (hc : IsClockwiseRect n s k π i) :
    1 ≤ gapWidth n s k π i ∧ gapWidth n s k π i < s ∧
      topPerm n s k π i = i + (gapWidth n s k π i : ZMod n) := by
  obtain ⟨_, _, _, _, _, h2s, _⟩ := standing_bounds hn hr1 hrs hrk
  obtain ⟨u, hu1, hus, hpi_u⟩ := hc.1
  have htop : topPerm n s k π i = i + (u : ZMod n) := π.injective (by rw [pi_topPerm, hpi_u])
  have hgw : gapWidth n s k π i = u := by
    rw [gapWidth_def, htop, add_sub_cancel_left, leeWeight_natCast_eq (by omega) (by omega)]
  exact ⟨hgw ▸ hu1, hgw ▸ hus, hgw ▸ htop⟩

theorem gapHeight_of_cwRect {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (π : Equiv.Perm (ZMod n)) (i : ZMod n) (hc : IsClockwiseRect n s k π i) :
    1 ≤ gapHeight n s k π i ∧ gapHeight n s k π i < k ∧
      π (i + (s : ZMod n)) + (gapHeight n s k π i : ZMod n) = π i := by
  obtain ⟨_, _, _, _, _, _, h2k⟩ := standing_bounds hn hr1 hrs hrk
  obtain ⟨v, hv1, hvk, hright⟩ := hc.2
  have hsub : π i - π (i + (s : ZMod n)) = (v : ZMod n) := by rw [← hright]; ring
  have hgh : gapHeight n s k π i = v := by
    rw [gapHeight_eq, hsub, leeWeight_natCast_eq (by omega) (by omega)]
  exact ⟨hgh ▸ hv1, hgh ▸ hvk, hgh ▸ hright⟩

theorem gapWidth_of_acwRect {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (π : Equiv.Perm (ZMod n)) (i : ZMod n) (ha : IsAnticlockwiseRect n s k π i) :
    1 ≤ gapWidth n s k π i ∧ gapWidth n s k π i < s ∧
      topPerm n s k π i = i - (gapWidth n s k π i : ZMod n) := by
  obtain ⟨_, _, hn5, _, _, h2s, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  obtain ⟨u, hu1, hus, hpi_u⟩ := ha.1
  have htop : topPerm n s k π i = i - (u : ZMod n) := π.injective (by rw [pi_topPerm, hpi_u])
  have hgw : gapWidth n s k π i = u := by
    rw [gapWidth_def, htop, sub_sub_cancel_left, ZMod.leeWeight_neg,
      leeWeight_natCast_eq (by omega) (by omega)]
  exact ⟨hgw ▸ hu1, hgw ▸ hus, hgw ▸ htop⟩

theorem gapHeight_of_acwRect {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (π : Equiv.Perm (ZMod n)) (i : ZMod n) (ha : IsAnticlockwiseRect n s k π i) :
    1 ≤ gapHeight n s k π i ∧ gapHeight n s k π i < k ∧
      π (i + (s : ZMod n)) = π i + (gapHeight n s k π i : ZMod n) := by
  obtain ⟨_, _, hn5, _, _, _, h2k⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v, hv1, hvk, hright⟩ := ha.2
  have hsub : π i - π (i + (s : ZMod n)) = -(v : ZMod n) := by rw [hright]; ring
  have hgh : gapHeight n s k π i = v := by
    rw [gapHeight_eq, hsub, ZMod.leeWeight_neg, leeWeight_natCast_eq (by omega) (by omega)]
  exact ⟨hgh ▸ hv1, hgh ▸ hvk, hgh ▸ hright⟩

private theorem top_dichotomy {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    (∃ u, 1 ≤ u ∧ u < s ∧ topPerm n s k π i = i + (u : ZMod n)) ∨
    (∃ u, 1 ≤ u ∧ u < s ∧ topPerm n s k π i = i - (u : ZMod n)) := by
  obtain ⟨_, _, _, _, hkn, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  have hne : topPerm n s k π i ≠ i := fun heq ↦ by
    have hpi := congrArg π heq; rw [pi_topPerm] at hpi
    have hk0 : (k : ZMod n) = 0 := add_eq_left.mp hpi
    rw [ZMod.natCast_eq_zero_iff] at hk0
    exact absurd (Nat.le_of_dvd (by omega) hk0) (by omega)
  rcases (leeWeight_sub_lt_iff i (topPerm n s k π i)).mp
    (touchesTop_topPerm hn hr1 hrs hrk hπ i).2 with ⟨u, hu, hi⟩ | ⟨u, hu, hj⟩
  · have hu0 : u ≠ 0 := by rintro rfl; rw [Nat.cast_zero, add_zero] at hi; exact hne hi.symm
    exact Or.inr ⟨u, by omega, hu, eq_sub_of_add_eq hi.symm⟩
  · have hu0 : u ≠ 0 := by rintro rfl; rw [Nat.cast_zero, add_zero] at hj; exact hne hj
    exact Or.inl ⟨u, by omega, hu, hj⟩

theorem right_dichotomy {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    (∃ v, 1 ≤ v ∧ v < k ∧ π (i + (s : ZMod n)) + (v : ZMod n) = π i) ∨
    (∃ v, 1 ≤ v ∧ v < k ∧ π (i + (s : ZMod n)) = π i + (v : ZMod n)) := by
  obtain ⟨_, _, _, hsn, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  have hne : π (rightPerm n s i) ≠ π i := fun heq ↦ by
    have hs0 : (s : ZMod n) = 0 := add_eq_left.mp (π.injective heq)
    rw [ZMod.natCast_eq_zero_iff] at hs0
    exact absurd (Nat.le_of_dvd (by omega) hs0) (by omega)
  rcases (leeWeight_sub_lt_iff (π i) (π (rightPerm n s i))).mp
    (touchesRight_rightPerm hn hr1 hrs hrk hπ i).2 with ⟨v, hv, hpi⟩ | ⟨v, hv, hpi⟩
  · have hv0 : v ≠ 0 := by rintro rfl; rw [Nat.cast_zero, add_zero] at hpi; exact hne hpi.symm
    exact Or.inl ⟨v, by omega, hv, hpi.symm⟩
  · have hv0 : v ≠ 0 := by rintro rfl; rw [Nat.cast_zero, add_zero] at hpi; exact hne hpi
    exact Or.inr ⟨v, by omega, hv, hpi⟩

theorem isClockwiseRect_or_isAnticlockwiseRect {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) (i : ZMod n) :
    IsClockwiseRect n s k π i ∨ IsAnticlockwiseRect n s k π i := by
  obtain ⟨_, _, _, hsn, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  have hcast : ∀ a b : ℕ, (a : ZMod n) - (b : ZMod n) = (((a : ℤ) - b : ℤ) : ZMod n) :=
    fun a b ↦ by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  rcases top_dichotomy hn hr1 hrs hrk hπ i with ⟨u, hu1, hus, htop⟩ | ⟨u, hu1, hus, htop⟩
  · have hpi_u : π (i + (u : ZMod n)) = π i + (k : ZMod n) := by rw [← htop, pi_topPerm]
    rcases right_dichotomy hn hr1 hrs hrk hπ i with ⟨v, hv1, hvk, hright⟩ | ⟨v, hv1, hvk, hright⟩
    · exact Or.inl ⟨⟨u, hu1, hus, hpi_u⟩, ⟨v, hv1, hvk, hright⟩⟩
    · exact absurd (clash_absurd_x hsn hπ (a := i + (u : ZMod n)) (b := i + (s : ZMod n))
        ((u : ℤ) - s) ((k : ℤ) - v) (by rw [← hcast]; ring) (by rw [hpi_u, hright, ← hcast]; ring)
        (by omega) (by omega) (by omega) (by omega) (by omega)) False.elim
  · have hpi_u : π (i - (u : ZMod n)) = π i + (k : ZMod n) := by rw [← htop, pi_topPerm]
    rcases right_dichotomy hn hr1 hrs hrk hπ i with ⟨v, hv1, hvk, hright⟩ | ⟨v, hv1, hvk, hright⟩
    · exfalso
      rcases top_dichotomy hn hr1 hrs hrk hπ.negPerm i with
        ⟨u', hu'1, hu's, hbot⟩ | ⟨u', hu'1, hu's, hbot⟩
      · rw [topPerm_negPerm, bottomPerm_apply] at hbot
        have hpi_bot : π (i + (u' : ZMod n)) = π i - (k : ZMod n) :=
          (congrArg π hbot).symm.trans (Equiv.apply_symm_apply π _)
        exact clash_absurd_x hsn hπ (a := i + (u' : ZMod n)) (b := i + (s : ZMod n))
          ((u' : ℤ) - s) ((v : ℤ) - k) (by rw [← hcast]; ring)
          (by rw [hpi_bot, ← hright, ← hcast]; ring)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [topPerm_negPerm, bottomPerm_apply] at hbot
        have hpi_bot : π (i - (u' : ZMod n)) = π i - (k : ZMod n) :=
          (congrArg π hbot).symm.trans (Equiv.apply_symm_apply π _)
        rcases right_dichotomy hn hr1 hrs hrk hπ (i - (s : ZMod n)) with
          ⟨v', hv'1, hv'k, hleft⟩ | ⟨v', hv'1, hv'k, hleft⟩
        · rw [sub_add_cancel] at hleft
          exact clash_absurd_x hsn hπ (a := i - (u : ZMod n)) (b := i - (s : ZMod n))
            ((s : ℤ) - u) ((k : ℤ) - v') (by rw [← hcast]; ring)
            (by rw [hpi_u, ← hleft, ← hcast]; ring)
            (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [sub_add_cancel] at hleft
          exact clash_absurd_x hsn hπ (a := i - (u' : ZMod n)) (b := i - (s : ZMod n))
            ((s : ℤ) - u') ((v' : ℤ) - k) (by rw [← hcast]; ring)
            (by rw [hpi_bot, hleft, ← hcast]; ring)
            (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact Or.inr ⟨⟨u, hu1, hus, hpi_u⟩, ⟨v, hv1, hvk, hright⟩⟩

private theorem not_isClockwiseRect_and_isAnticlockwiseRect {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    ¬ (IsClockwiseRect n s k π i ∧ IsAnticlockwiseRect n s k π i) := by
  obtain ⟨_, _, _, _, _, h2s, _⟩ := standing_bounds hn hr1 hrs hrk
  rintro ⟨⟨⟨u₁, hu₁1, hu₁s, hu₁⟩, _⟩, ⟨⟨u₂, hu₂1, hu₂s, hu₂⟩, _⟩⟩
  have hi : i + (u₁ : ZMod n) = i - (u₂ : ZMod n) := π.injective (hu₁.trans hu₂.symm)
  have hsum0 : ((u₁ + u₂ : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_add, ← add_left_cancel_iff (a := i), add_zero, ← add_assoc, hi, sub_add_cancel]
  rw [ZMod.natCast_eq_zero_iff] at hsum0
  exact absurd (Nat.le_of_dvd (by omega) hsum0) (by omega)

theorem not_isClockwise_and_isAnticlockwise {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (π : Equiv.Perm (ZMod n)) :
    ¬ (IsClockwise n s k π ∧ IsAnticlockwise n s k π) := by
  obtain ⟨_, _, hn5, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  have : NeZero n := ⟨by omega⟩
  exact fun ⟨hc, ha⟩ ↦ not_isClockwiseRect_and_isAnticlockwiseRect hn hr1 hrs hrk π 0 ⟨hc 0, ha 0⟩

end Papers.arxiv_2306_03685
