module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "Distance between consecutive
   elements of the multiplicative group of integers modulo $n$", arXiv:2311.06873,
   https://arxiv.org/abs/2311.06873v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.ZMod.CyclicMetric
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Gaps in `(ℤ / nℤ)ˣ`

Core definitions and foundational API for consecutive elements, configurations, cores,
consecutiveness cores, modular reductions, and primorial gap coefficients in `ZMod n`,
formalizing Sections 1–3 of Steven Brown, *Distance between consecutive elements of the
multiplicative group of integers modulo $n$* (`arXiv:2311.06873`).

All definitions and theorems are verified under standard Lean axioms.
-/

open scoped Pointwise

namespace Papers.arxiv_2311_06873

public section

/-! ### Multiplicative unit set `U(n)` -/

/-- The multiplicative group of units of `ZMod n`, viewed as a finite subset of `ZMod n`. -/
def unitSet (n : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter fun x : ZMod n ↦ Nat.Coprime x.val n

/-- Definitional unfolding of `unitSet`. -/
theorem unitSet_def (n : ℕ) [NeZero n] :
    unitSet n = Finset.univ.filter fun x : ZMod n ↦ Nat.Coprime x.val n := by
  rfl

/-- Membership in `unitSet n` is equivalent to coprimality of the canonical representative. -/
theorem mem_unitSet_iff_coprime {n : ℕ} [NeZero n] {x : ZMod n} :
    x ∈ unitSet n ↔ Nat.Coprime x.val n := by
  simp [unitSet_def]

/-- Membership in `unitSet n` is equivalent to being a unit in `ZMod n`. -/
@[simp]
theorem mem_unitSet_iff {n : ℕ} [NeZero n] {x : ZMod n} :
    x ∈ unitSet n ↔ IsUnit x := by
  rw [mem_unitSet_iff_coprime, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

/-- The cardinality of `unitSet n` equals Euler's totient `n.totient`. -/
theorem card_unitSet (n : ℕ) [NeZero n] : (unitSet n).card = n.totient := by
  have hbij : (unitSet n).card = ((Finset.range n).filter n.Coprime).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
    · intro x hx
      rw [mem_unitSet_iff_coprime] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), hx.symm⟩
    · intro x _ y _ hxy
      exact ZMod.val_injective n hxy
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hklt, hkcop⟩
      have hklt' : k < n := Finset.mem_range.mp hklt
      refine ⟨(k : ZMod n), ?_, ZMod.val_natCast_of_lt hklt'⟩
      rw [mem_unitSet_iff_coprime, ZMod.val_natCast_of_lt hklt']
      exact hkcop.symm
  rw [hbij, Nat.totient_eq_card_coprime]

/-- `unitSet n` is the image of `(ZMod n)ˣ` under coercion to `ZMod n`. -/
theorem unitSet_eq_image_units (n : ℕ) [NeZero n] :
    unitSet n = Finset.univ.image (Units.val : (ZMod n)ˣ → ZMod n) := by
  ext x
  simp only [mem_unitSet_iff, Finset.mem_image, Finset.mem_univ, true_and, isUnit_iff_exists_inv]
  constructor
  · rintro ⟨y, hxy⟩
    exact ⟨⟨x, y, hxy, mul_comm x y ▸ hxy⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u.inv, u.val_inv⟩

/-- Negation preserves membership in `unitSet n`. -/
theorem neg_mem_unitSet_iff {n : ℕ} [NeZero n] {x : ZMod n} :
    -x ∈ unitSet n ↔ x ∈ unitSet n := by
  simp [IsUnit.neg_iff]

/-- `1` is always an element of `unitSet n`. -/
theorem one_mem_unitSet {n : ℕ} [NeZero n] : (1 : ZMod n) ∈ unitSet n := by
  simp

/-- `0` is not in `unitSet n` whenever `1 < n`. -/
theorem zero_not_mem_unitSet {n : ℕ} [NeZero n] (hn : 1 < n) : (0 : ZMod n) ∉ unitSet n := by
  rw [mem_unitSet_iff_coprime, ZMod.val_zero, Nat.coprime_zero_left]
  omega

/-! ### Modular integer intervals `[x; y[ / nℤ` -/

/-- The image of the half-open integer interval `[x, y)` in `ZMod n`. -/
def intIntervalMod (n : ℕ) (x y : ℤ) : Finset (ZMod n) :=
  (Finset.Ico x y).image (Int.cast : ℤ → ZMod n)

/-- Definitional unfolding of `intIntervalMod`. -/
theorem intIntervalMod_def (n : ℕ) (x y : ℤ) :
    intIntervalMod n x y = (Finset.Ico x y).image (Int.cast : ℤ → ZMod n) := by
  rfl

/-- Characterization of membership in `intIntervalMod n x y`. -/
@[simp]
theorem mem_intIntervalMod_iff {n : ℕ} {x y : ℤ} {z : ZMod n} :
    z ∈ intIntervalMod n x y ↔ ∃ k : ℤ, x ≤ k ∧ k < y ∧ (k : ZMod n) = z := by
  simp [intIntervalMod_def, and_assoc]

/-- Shifting both endpoints by a multiple of `n` leaves `intIntervalMod` unchanged. -/
theorem intIntervalMod_add_mul (n : ℕ) (x y q : ℤ) :
    intIntervalMod n (x + q * n) (y + q * n) = intIntervalMod n x y := by
  ext z
  simp only [mem_intIntervalMod_iff]
  constructor
  · rintro ⟨k, hxk, hky, rfl⟩
    refine ⟨k - q * n, by omega, by omega, ?_⟩
    push_cast
    simp
  · rintro ⟨k, hxk, hky, rfl⟩
    refine ⟨k + q * n, by omega, by omega, ?_⟩
    push_cast
    simp

/-- Translating `intIntervalMod n x y` by `(a : ZMod n)` shifts both endpoints by `a`. -/
theorem intIntervalMod_translate (n : ℕ) (a x y : ℤ) :
    (intIntervalMod n x y).image ((a : ZMod n) + ·) = intIntervalMod n (a + x) (a + y) := by
  ext z
  simp only [Finset.mem_image, mem_intIntervalMod_iff]
  constructor
  · rintro ⟨w, ⟨k, hxk, hky, rfl⟩, rfl⟩
    refine ⟨a + k, by omega, by omega, ?_⟩
    push_cast
    rfl
  · rintro ⟨k, haxk, hkay, rfl⟩
    refine ⟨((k - a : ℤ) : ZMod n), ⟨k - a, by omega, by omega, rfl⟩, ?_⟩
    push_cast
    ring

/-- Any modular integer interval of length at least `n` covers all of `ZMod n`. -/
theorem intIntervalMod_of_ge_add {n : ℕ} [NeZero n] {x y : ℤ} (h : x + n ≤ y) :
    intIntervalMod n x y = Finset.univ := by
  ext z
  simp only [mem_intIntervalMod_iff, Finset.mem_univ, iff_true]
  have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
  let r : ℤ := ((z.val : ℤ) - x) % n
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hn)
  have hrn : r < n := Int.emod_lt_of_pos _ hn
  refine ⟨x + r, by omega, by omega, ?_⟩
  have hmod : (x + r : ℤ) ≡ (z.val : ℤ) [ZMOD (n : ℤ)] := by
    rw [Int.ModEq, show r = ((z.val : ℤ) - x) % n from rfl]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    ring_nf
  have hcast : ((x + r : ℤ) : ZMod n) = ((z.val : ℤ) : ZMod n) :=
    (ZMod.intCast_eq_intCast_iff (x + r) (z.val : ℤ) n).mpr hmod
  rw [hcast, Int.cast_natCast, ZMod.natCast_zmod_val]

/-! ### Consecutive subsets and consecutive elements -/

/-- A subset `A` of `E ⊆ ZMod n` is consecutive in `E` if `A = E ∩ [x; y[ / nℤ` for some `x ≤ y`.
-/
def IsConsecutive {n : ℕ} (E A : Finset (ZMod n)) : Prop :=
  A ⊆ E ∧ ∃ x y : ℤ, x ≤ y ∧ A = E ∩ intIntervalMod n x y

/-- Definitional characterization of `IsConsecutive`. -/
theorem isConsecutive_iff {n : ℕ} {E A : Finset (ZMod n)} :
    IsConsecutive E A ↔ A ⊆ E ∧ ∃ x y : ℤ, x ≤ y ∧ A = E ∩ intIntervalMod n x y :=
  Iff.rfl

/-- A consecutive subset `A` of `E` is contained in `E`. -/
theorem IsConsecutive.subset {n : ℕ} {E A : Finset (ZMod n)}
    (h : IsConsecutive E A) : A ⊆ E :=
  h.1

/-- The empty set is consecutive in any subset `E`. -/
theorem isConsecutive_empty {n : ℕ} (E : Finset (ZMod n)) :
    IsConsecutive E ∅ := by
  refine ⟨Finset.empty_subset E, 0, 0, le_rfl, ?_⟩
  ext z
  simp only [Finset.notMem_empty, Finset.mem_inter, mem_intIntervalMod_iff, false_iff, not_and]
  intro _ ⟨k, hk1, hk2, _⟩
  omega

/-- Every subset `E` is consecutive in itself. -/
theorem isConsecutive_self {n : ℕ} [NeZero n] (E : Finset (ZMod n)) :
    IsConsecutive E E := by
  refine ⟨Finset.Subset.rfl, 0, n, Int.natCast_nonneg n, ?_⟩
  rw [intIntervalMod_of_ge_add (by omega), Finset.inter_univ]

/-- Every singleton `{x}` with `x ∈ E` is consecutive in `E`. -/
theorem isConsecutive_singleton {n : ℕ} [NeZero n] {E : Finset (ZMod n)} {x : ZMod n}
    (hx : x ∈ E) : IsConsecutive E {x} := by
  refine ⟨Finset.singleton_subset_iff.mpr hx, x.val, (x.val : ℤ) + 1, by omega, ?_⟩
  ext z
  simp only [Finset.mem_singleton, Finset.mem_inter, mem_intIntervalMod_iff]
  constructor
  · rintro rfl
    exact ⟨hx, z.val, le_rfl, by omega, by simp⟩
  · rintro ⟨_, k, hk1, hk2, rfl⟩
    have hk : k = (x.val : ℤ) := by omega
    rw [hk, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Finite-window characterization of `IsConsecutive`: the interval endpoints may be restricted
to `x < n` and length `l ≤ n`. -/
theorem isConsecutive_iff_exists_nat {n : ℕ} [NeZero n] {E A : Finset (ZMod n)} :
    IsConsecutive E A ↔
      A ⊆ E ∧ ∃ x < n, ∃ l ≤ n, A = E ∩ intIntervalMod n x (x + l) := by
  rw [isConsecutive_iff]
  constructor
  · rintro ⟨hsub, x, y, hxy, hA⟩
    refine ⟨hsub, ?_⟩
    have hn : (0 : ℤ) < n := Int.natCast_pos.mpr (NeZero.pos n)
    let r : ℤ := x % n
    let q : ℤ := x / n
    have hr0 : 0 ≤ r := Int.emod_nonneg x (ne_of_gt hn)
    have hrn : r < n := Int.emod_lt_of_pos x hn
    have hxq : x = r + q * n := by
      have hdiv := Int.emod_add_mul_ediv x n
      linarith
    have hx₀_lt : r.toNat < n := by omega
    have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    let d : ℕ := (y - x).toNat
    have hd_eq : (d : ℤ) = y - x := Int.toNat_of_nonneg (by omega)
    have hyq : y = (r.toNat : ℤ) + d + q * n := by omega
    have hint : intIntervalMod n x y = intIntervalMod n (r.toNat : ℤ) ((r.toNat : ℤ) + d) := by
      conv_lhs => rw [hxq, ← hr_eq, hyq]
      exact intIntervalMod_add_mul n (r.toNat : ℤ) ((r.toNat : ℤ) + d) q
    by_cases hdn : d ≤ n
    · exact ⟨r.toNat, hx₀_lt, d, hdn, by rw [hA, hint]⟩
    · refine ⟨r.toNat, hx₀_lt, n, le_rfl, ?_⟩
      rw [hA, hint, intIntervalMod_of_ge_add (by omega), intIntervalMod_of_ge_add (by omega)]
  · rintro ⟨hsub, x, _, l, _, hA⟩
    exact ⟨hsub, x, x + l, by omega, hA⟩

/-- Translation by `c` preserves `IsConsecutive`. -/
private theorem isConsecutive_image_add {n : ℕ} [NeZero n] {E A : Finset (ZMod n)}
    (c : ZMod n) (h : IsConsecutive E A) :
    IsConsecutive (E.image (c + ·)) (A.image (c + ·)) := by
  rcases isConsecutive_iff.mp h with ⟨hsub, x, y, hxy, hA⟩
  refine isConsecutive_iff.mpr ⟨Finset.image_subset_image hsub,
    (c.val : ℤ) + x, (c.val : ℤ) + y, by omega, ?_⟩
  rw [hA, Finset.image_inter _ _ (add_right_injective c)]
  have hc : ((c.val : ℤ) : ZMod n) = c := by simp
  rw [← intIntervalMod_translate n (c.val : ℤ) x y, hc]

/-- Translation invariance of `IsConsecutive`. -/
theorem isConsecutive_image_add_iff {n : ℕ} [NeZero n] {E A : Finset (ZMod n)} {c : ZMod n} :
    IsConsecutive (E.image (c + ·)) (A.image (c + ·)) ↔ IsConsecutive E A := by
  constructor
  · intro h
    have h' := isConsecutive_image_add (-c) h
    have hE : (E.image (c + ·)).image (-c + ·) = E := by
      ext z
      simp
    have hA : (A.image (c + ·)).image (-c + ·) = A := by
      ext z
      simp
    rwa [hE, hA] at h'
  · exact isConsecutive_image_add c

/-- Two distinct elements `x, y ∈ E` are consecutive in `E` if `{x, y}` is a consecutive
subset of `E`. -/
def AreConsecutive {n : ℕ} (E : Finset (ZMod n)) (x y : ZMod n) : Prop :=
  x ∈ E ∧ y ∈ E ∧ x ≠ y ∧ IsConsecutive E {x, y}

/-- Definitional characterization of `AreConsecutive`. -/
theorem areConsecutive_iff {n : ℕ} {E : Finset (ZMod n)} {x y : ZMod n} :
    AreConsecutive E x y ↔ x ∈ E ∧ y ∈ E ∧ x ≠ y ∧ IsConsecutive E {x, y} :=
  Iff.rfl

/-- Consecutiveness of two elements is symmetric. -/
theorem AreConsecutive.symm {n : ℕ} {E : Finset (ZMod n)} {x y : ZMod n}
    (h : AreConsecutive E x y) : AreConsecutive E y x := by
  rcases areConsecutive_iff.mp h with ⟨hx, hy, hne, hcons⟩
  rw [areConsecutive_iff]
  exact ⟨hy, hx, hne.symm, by simpa [Finset.pair_comm] using hcons⟩

/-! ### Cyclic gap length -/

/-- The cyclic distance (gap length) between two elements of `ZMod n`. -/
def gapLength {n : ℕ} (x y : ZMod n) : ℕ :=
  ZMod.cyclicDist x y

/-- Definitional unfolding of `gapLength` to `ZMod.cyclicDist`. -/
theorem gapLength_def {n : ℕ} (x y : ZMod n) : gapLength x y = ZMod.cyclicDist x y := by
  rfl

/-- The gap length from an element to itself is zero. -/
@[simp]
theorem gapLength_self {n : ℕ} (x : ZMod n) : gapLength x x = 0 :=
  ZMod.cyclicDist_self x

/-- Gap length is symmetric. -/
theorem gapLength_comm {n : ℕ} (x y : ZMod n) : gapLength x y = gapLength y x :=
  ZMod.cyclicDist_comm x y

/-- Gap length is zero if and only if the two elements are equal. -/
theorem gapLength_eq_zero_iff {n : ℕ} {x y : ZMod n} : gapLength x y = 0 ↔ x = y :=
  ZMod.cyclicDist_eq_zero_iff x y

/-- Triangle inequality for `gapLength`. -/
theorem gapLength_triangle {n : ℕ} (x y z : ZMod n) :
    gapLength x z ≤ gapLength x y + gapLength y z :=
  ZMod.cyclicDist_triangle x y z

/-- Expression of `gapLength` as the minimum of the two directional representatives. -/
theorem gapLength_eq_min_val {n : ℕ} [NeZero n] (x y : ZMod n) :
    gapLength x y = min (x - y).val (y - x).val :=
  ZMod.cyclicDist_eq_min_val x y

/-- Two elements `x, y ∈ ZMod n` define a gap of length `d` in `E` if they are consecutive in `E`
and have cyclic distance `gapLength x y = d` (Definition `def:gap`). -/
def IsGap {n : ℕ} (E : Finset (ZMod n)) (x y : ZMod n) (d : ℕ) : Prop :=
  AreConsecutive E x y ∧ gapLength x y = d

/-- Definitional characterization of `IsGap`. -/
@[simp]
theorem isGap_iff {n : ℕ} {E : Finset (ZMod n)} {x y : ZMod n} {d : ℕ} :
    IsGap E x y d ↔ AreConsecutive E x y ∧ gapLength x y = d :=
  Iff.rfl

/-- Defining a gap of length `d` is symmetric in `x` and `y`. -/
theorem IsGap.symm {n : ℕ} {E : Finset (ZMod n)} {x y : ZMod n} {d : ℕ}
    (h : IsGap E x y d) : IsGap E y x d :=
  ⟨h.1.symm, (gapLength_comm x y).symm ▸ h.2⟩

/-! ### Configurations, induced configurations, and configuration length -/

/-- A subset `T ⊆ ZMod n` is a configuration if it contains `0`. -/
def IsConfiguration {n : ℕ} (T : Finset (ZMod n)) : Prop :=
  (0 : ZMod n) ∈ T

/-- Definitional characterization of `IsConfiguration`. -/
@[simp]
theorem isConfiguration_iff {n : ℕ} {T : Finset (ZMod n)} :
    IsConfiguration T ↔ (0 : ZMod n) ∈ T :=
  Iff.rfl

/-- Every configuration is nonempty. -/
theorem IsConfiguration.nonempty {n : ℕ} {T : Finset (ZMod n)} (hT : IsConfiguration T) :
    T.Nonempty :=
  ⟨0, isConfiguration_iff.mp hT⟩

/-- Taking the union of a configuration with any finite set yields a configuration. -/
theorem IsConfiguration.union_left {n : ℕ} {T₁ T₂ : Finset (ZMod n)}
    (hT₁ : IsConfiguration T₁) : IsConfiguration (T₁ ∪ T₂) :=
  isConfiguration_iff.mpr (Finset.mem_union_left T₂ (isConfiguration_iff.mp hT₁))

/-- Inserting an element into a configuration yields a configuration. -/
theorem IsConfiguration.insert {n : ℕ} {T : Finset (ZMod n)} (hT : IsConfiguration T)
    (a : ZMod n) : IsConfiguration (insert a T) :=
  isConfiguration_iff.mpr (Finset.mem_insert_of_mem (isConfiguration_iff.mp hT))

/-- The configuration induced by a finite set `F ⊆ ZMod n` at a basepoint `x`, namely `F - {x}`.
-/
def inducedConfig {n : ℕ} (F : Finset (ZMod n)) (x : ZMod n) : Finset (ZMod n) :=
  F.image (· - x)

/-- Definitional unfolding of `inducedConfig`. -/
theorem inducedConfig_def {n : ℕ} (F : Finset (ZMod n)) (x : ZMod n) :
    inducedConfig F x = F.image (· - x) := by
  rfl

/-- Membership in `inducedConfig F x` corresponds to shifted membership in `F`. -/
@[simp]
theorem mem_inducedConfig_iff {n : ℕ} {F : Finset (ZMod n)} {x t : ZMod n} :
    t ∈ inducedConfig F x ↔ x + t ∈ F := by
  simp only [inducedConfig_def, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [add_sub_cancel] using ha
  · intro h
    exact ⟨x + t, h, add_sub_cancel_left x t⟩

/-- Pointwise expression of `inducedConfig F x` as `F - {x}`. -/
theorem inducedConfig_eq_sub_singleton {n : ℕ} (F : Finset (ZMod n)) (x : ZMod n) :
    inducedConfig F x = F - {x} := by
  ext t
  simp only [mem_inducedConfig_iff, Finset.mem_sub, Finset.mem_singleton]
  constructor
  · intro h
    exact ⟨x + t, h, x, rfl, add_sub_cancel_left x t⟩
  · rintro ⟨a, ha, _, rfl, rfl⟩
    simpa [add_sub_cancel] using ha

/-- If `x ∈ F`, then `inducedConfig F x` is a configuration. -/
theorem isConfiguration_inducedConfig {n : ℕ} {F : Finset (ZMod n)} {x : ZMod n}
    (hx : x ∈ F) : IsConfiguration (inducedConfig F x) := by
  simpa [isConfiguration_iff, mem_inducedConfig_iff] using hx

/-- The length of a configuration `T ⊆ ZMod n`, defined as the maximum canonical representative
of elements of `T`. -/
def configLen {n : ℕ} (T : Finset (ZMod n)) : ℕ :=
  T.sup ZMod.val

/-- Definitional unfolding of `configLen`. -/
theorem configLen_def {n : ℕ} (T : Finset (ZMod n)) : configLen T = T.sup ZMod.val := by
  rfl

/-- Every element of `T` has canonical representative at most `configLen T`. -/
theorem val_le_configLen {n : ℕ} {T : Finset (ZMod n)} {t : ZMod n} (ht : t ∈ T) :
    t.val ≤ configLen T :=
  Finset.le_sup (f := ZMod.val) ht

/-- Characterization of upper bounds on `configLen T`. -/
theorem configLen_le_iff {n : ℕ} {T : Finset (ZMod n)} {m : ℕ} :
    configLen T ≤ m ↔ ∀ t ∈ T, t.val ≤ m :=
  Finset.sup_le_iff

/-- Every nonempty `T ⊆ ZMod n` attains `configLen T`. -/
theorem exists_mem_val_eq_configLen {n : ℕ} {T : Finset (ZMod n)} (hT : T.Nonempty) :
    ∃ t ∈ T, t.val = configLen T := by
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image T ZMod.val hT
  refine ⟨t, ht, le_antisymm (val_le_configLen ht) ?_⟩
  exact configLen_le_iff.mpr hmax

/-- For nonzero `n`, `configLen T` is strictly less than `n`. -/
theorem configLen_lt {n : ℕ} [NeZero n] (T : Finset (ZMod n)) : configLen T < n := by
  by_cases hT : T.Nonempty
  · obtain ⟨t, _, ht⟩ := exists_mem_val_eq_configLen hT
    rw [← ht]
    exact ZMod.val_lt t
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, configLen_def, Finset.sup_empty]
    exact NeZero.pos n

/-- The trivial configuration `{0}` has length `0`. -/
@[simp]
theorem configLen_singleton_zero {n : ℕ} : configLen ({0} : Finset (ZMod n)) = 0 := by
  simp [configLen_def]

/-- The pair configuration `{0, (d : ZMod n)}` with `d < n` has length `d`. -/
theorem configLen_pair_zero {n d : ℕ} (hd : d < n) :
    configLen ({0, (d : ZMod n)} : Finset (ZMod n)) = d := by
  simp [configLen_def, ZMod.val_natCast_of_lt hd]

/-! ### Configuration core `C(T, E)` and count `ν(T, E)` -/

/-- The configuration core `C(T, E)` of translates `x ∈ ZMod n` such that `x + T ⊆ E`. -/
def configCore {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) : Finset (ZMod n) :=
  Finset.univ.filter fun x : ZMod n ↦ ∀ t ∈ T, x + t ∈ E

/-- The number `ν(T, E)` of occurrences of the configuration `T` in `E`. -/
def nu {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) : ℕ :=
  (configCore T E).card

/-- Definitional unfolding of `configCore`. -/
theorem configCore_def {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) :
    configCore T E = Finset.univ.filter fun x : ZMod n ↦ ∀ t ∈ T, x + t ∈ E := by
  rfl

/-- Membership characterization for `configCore`. -/
@[simp]
theorem mem_configCore_iff {n : ℕ} [NeZero n] {T E : Finset (ZMod n)} {x : ZMod n} :
    x ∈ configCore T E ↔ ∀ t ∈ T, x + t ∈ E := by
  simp [configCore_def]

/-- Pointwise inclusion characterization for `configCore`. -/
theorem mem_configCore_iff_add_subset {n : ℕ} [NeZero n] {T E : Finset (ZMod n)} {x : ZMod n} :
    x ∈ configCore T E ↔ ({x} + T) ⊆ E := by
  rw [mem_configCore_iff]
  constructor
  · intro h y hy
    rcases Finset.mem_add.mp hy with ⟨_, hx, t, ht, rfl⟩
    rw [Finset.mem_singleton.mp hx]
    exact h t ht
  · intro h t ht
    exact h (Finset.add_mem_add (Finset.mem_singleton_self x) ht)

/-- Definitional unfolding of `nu`. -/
theorem nu_def {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) :
    nu T E = (configCore T E).card := by
  rfl

/-- The core of a union of configurations is the intersection of their cores. -/
theorem configCore_union {n : ℕ} [NeZero n] (T₁ T₂ E : Finset (ZMod n)) :
    configCore (T₁ ∪ T₂) E = configCore T₁ E ∩ configCore T₂ E := by
  ext x
  simp only [mem_configCore_iff, Finset.mem_union, Finset.mem_inter]
  exact ⟨fun h ↦ ⟨fun t ht ↦ h t (Or.inl ht), fun t ht ↦ h t (Or.inr ht)⟩,
    fun ⟨h₁, h₂⟩ t ht ↦ ht.elim (h₁ t) (h₂ t)⟩

/-- The core of the empty set is all of `ZMod n`. -/
theorem configCore_empty {n : ℕ} [NeZero n] (E : Finset (ZMod n)) :
    configCore ∅ E = Finset.univ := by
  ext x
  simp

/-- The core of `{0}` in `E` is `E` itself. -/
theorem configCore_singleton_zero {n : ℕ} [NeZero n] (E : Finset (ZMod n)) :
    configCore {0} E = E := by
  ext x
  simp

/-! ### Consecutive core `K(T, E)` and count `κ(T, E)` -/

/-- The consecutive configuration core `K(T, E)` of translates `x` for which `x + T` is
consecutive in `E`. -/
noncomputable def consecCore {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) : Finset (ZMod n) := by
  classical exact Finset.univ.filter fun x : ZMod n ↦ IsConsecutive E (T.image (x + ·))

/-- The number `κ(T, E)` of consecutive occurrences of `T` in `E`. -/
noncomputable def kappa {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) : ℕ :=
  (consecCore T E).card

/-- Definitional unfolding of `consecCore`. -/
theorem consecCore_def {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) :
    consecCore T E =
      (by classical exact Finset.univ.filter fun x : ZMod n ↦
        IsConsecutive E (T.image (x + ·))) := by
  rfl

/-- Membership characterization for `consecCore`. -/
@[simp]
theorem mem_consecCore_iff {n : ℕ} [NeZero n] {T E : Finset (ZMod n)} {x : ZMod n} :
    x ∈ consecCore T E ↔ IsConsecutive E (T.image (x + ·)) := by
  classical
  simp [consecCore_def]

/-- Pointwise sum characterization for membership in `consecCore`. -/
theorem mem_consecCore_iff_add {n : ℕ} [NeZero n] {T E : Finset (ZMod n)} {x : ZMod n} :
    x ∈ consecCore T E ↔ IsConsecutive E ({x} + T) := by
  rw [mem_consecCore_iff]
  have himg : T.image (x + ·) = {x} + T := by
    ext y
    simp only [Finset.mem_image, Finset.mem_add, Finset.mem_singleton]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨x, rfl, t, ht, h⟩, fun ⟨_, h1, t, ht, h2⟩ ↦ ⟨t, ht, h1 ▸ h2⟩⟩
  rw [himg]

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) :
    kappa T E = (consecCore T E).card := by
  rfl

/-- The consecutive core of `{0}` in `E` is `E` itself. -/
theorem consecCore_singleton_zero {n : ℕ} [NeZero n] (E : Finset (ZMod n)) :
    consecCore {0} E = E := by
  ext x
  simp only [mem_consecCore_iff, Finset.image_singleton, add_zero]
  exact ⟨fun h ↦ Finset.singleton_subset_iff.mp h.subset, isConsecutive_singleton⟩

/-! ### Complement of a configuration and forward-arc consecutive core -/

/-- The complement of a configuration `T ⊆ ZMod n` inside `[0, configLen T)`. -/
def configCompl {n : ℕ} [NeZero n] (T : Finset (ZMod n)) : Finset (ZMod n) :=
  Finset.univ.filter fun x : ZMod n ↦ x ∉ T ∧ x.val < configLen T

/-- Definitional unfolding of `configCompl`. -/
theorem configCompl_def {n : ℕ} [NeZero n] (T : Finset (ZMod n)) :
    configCompl T = Finset.univ.filter fun x : ZMod n ↦ x ∉ T ∧ x.val < configLen T := by
  rfl

/-- Membership characterization for `configCompl`. -/
@[simp]
theorem mem_configCompl_iff {n : ℕ} [NeZero n] {T : Finset (ZMod n)} {x : ZMod n} :
    x ∈ configCompl T ↔ x ∉ T ∧ x.val < configLen T := by
  simp [configCompl_def]

/-- A configuration is disjoint from its complement. -/
theorem disjoint_configCompl {n : ℕ} [NeZero n] (T : Finset (ZMod n)) :
    Disjoint T (configCompl T) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  exact (mem_configCompl_iff.mp hx').1 hx

/-- The complement of `{0}` is empty. -/
theorem configCompl_singleton_zero {n : ℕ} [NeZero n] :
    configCompl ({0} : Finset (ZMod n)) = ∅ := by
  ext x
  simp

/-- Characterization of the complement of a pair configuration `{0, (d : ZMod n)}`. -/
theorem mem_configCompl_pair_zero_iff {n d : ℕ} [NeZero n] (hd : d < n) {x : ZMod n} :
    x ∈ configCompl ({0, (d : ZMod n)} : Finset (ZMod n)) ↔ 0 < x.val ∧ x.val < d := by
  rw [mem_configCompl_iff, configLen_pair_zero hd]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨⟨hx0, _⟩, hxd⟩
    refine ⟨Nat.pos_of_ne_zero ?_, hxd⟩
    intro hval
    exact hx0 (ZMod.val_injective n (by simpa using hval))
  · rintro ⟨hx0, hxd⟩
    refine ⟨⟨?_, ?_⟩, hxd⟩
    · intro hx
      rw [hx, ZMod.val_zero] at hx0
      exact lt_irrefl 0 hx0
    · intro hx
      rw [hx, ZMod.val_natCast_of_lt hd] at hxd
      exact lt_irrefl d hxd

/-- The complement of `{0, (d : ZMod n)}` (for `0 < d < n`) has cardinality `d - 1`. -/
theorem card_configCompl_of_pair {n d : ℕ} [NeZero n] (hd0 : 0 < d) (hd : d < n) :
    (configCompl ({0, (d : ZMod n)} : Finset (ZMod n))).card = d - 1 := by
  have hbij :
      (configCompl ({0, (d : ZMod n)} : Finset (ZMod n))).card = (Finset.Ioo 0 d).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
    · intro x hx
      rw [mem_configCompl_pair_zero_iff hd] at hx
      exact Finset.mem_Ioo.mpr hx
    · intro x _ y _ hxy
      exact ZMod.val_injective n hxy
    · intro k hk
      rcases Finset.mem_Ioo.mp hk with ⟨hk0, hkd⟩
      have hkn : k < n := lt_trans hkd hd
      refine ⟨(k : ZMod n), ?_, ZMod.val_natCast_of_lt hkn⟩
      rw [mem_configCompl_pair_zero_iff hd, ZMod.val_natCast_of_lt hkn]
      exact ⟨hk0, hkd⟩
  rw [hbij, Nat.card_Ioo]
  omega

/-- The forward-arc consecutive core of `T` in `E`: translates `x ∈ configCore T E` avoiding
`x + δ ∈ E` for every `δ ∈ configCompl T`. -/
def fwdConsecCore {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) : Finset (ZMod n) :=
  (configCore T E).filter fun x ↦ ∀ δ ∈ configCompl T, x + δ ∉ E

/-- The cardinality of the forward-arc consecutive core `fwdConsecCore T E`. -/
def fwdKappa {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) : ℕ :=
  (fwdConsecCore T E).card

/-- Definitional unfolding of `fwdConsecCore`. -/
theorem fwdConsecCore_def {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) :
    fwdConsecCore T E = (configCore T E).filter fun x ↦ ∀ δ ∈ configCompl T, x + δ ∉ E := by
  rfl

/-- Membership characterization for `fwdConsecCore`. -/
@[simp]
theorem mem_fwdConsecCore_iff {n : ℕ} [NeZero n] {T E : Finset (ZMod n)} {x : ZMod n} :
    x ∈ fwdConsecCore T E ↔ x ∈ configCore T E ∧ ∀ δ ∈ configCompl T, x + δ ∉ E := by
  simp [fwdConsecCore_def]

/-- Definitional unfolding of `fwdKappa`. -/
theorem fwdKappa_def {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) :
    fwdKappa T E = (fwdConsecCore T E).card := by
  rfl

/-- The forward-arc consecutive core is contained in the configuration core. -/
theorem fwdConsecCore_subset_configCore {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) :
    fwdConsecCore T E ⊆ configCore T E :=
  Finset.filter_subset _ _

/-! ### Reduction of a configuration modulo a divisor -/

/-- The reduction of a subset `T ⊆ ZMod P` modulo `q` via canonical representatives. -/
def configModDivisor {P : ℕ} (q : ℕ) (T : Finset (ZMod P)) : Finset (ZMod q) :=
  T.image fun t : ZMod P ↦ (t.val : ZMod q)

/-- Definitional unfolding of `configModDivisor`. -/
theorem configModDivisor_def {P : ℕ} (q : ℕ) (T : Finset (ZMod P)) :
    configModDivisor q T = T.image fun t : ZMod P ↦ (t.val : ZMod q) := by
  rfl

/-- Membership characterization for `configModDivisor`. -/
@[simp]
theorem mem_configModDivisor_iff {P q : ℕ} {T : Finset (ZMod P)} {y : ZMod q} :
    y ∈ configModDivisor q T ↔ ∃ t ∈ T, (t.val : ZMod q) = y := by
  simp [configModDivisor_def]

/-- When `q ∣ P`, `configModDivisor q T` coincides with the image under `ZMod.castHom`. -/
theorem configModDivisor_eq_image_castHom {P q : ℕ} [NeZero P] (hq : q ∣ P)
    (T : Finset (ZMod P)) :
    configModDivisor q T = T.image (ZMod.castHom hq (ZMod q)) := by
  rw [configModDivisor_def]
  refine Finset.image_congr fun t _ ↦ ?_
  calc
    (t.val : ZMod q) = ZMod.castHom hq (ZMod q) (t.val : ZMod P) := by simp
    _ = ZMod.castHom hq (ZMod q) t := by rw [ZMod.natCast_zmod_val]

/-- The modular reduction of a configuration is a configuration. -/
theorem isConfiguration_configModDivisor {P q : ℕ} (T : Finset (ZMod P))
    (hT : IsConfiguration T) : IsConfiguration (configModDivisor q T) := by
  rw [isConfiguration_iff, mem_configModDivisor_iff]
  exact ⟨0, isConfiguration_iff.mp hT, by simp⟩

/-- Modular reduction distributes over union. -/
theorem configModDivisor_union {P q : ℕ} (T₁ T₂ : Finset (ZMod P)) :
    configModDivisor q (T₁ ∪ T₂) = configModDivisor q T₁ ∪ configModDivisor q T₂ := by
  simp [configModDivisor_def, Finset.image_union]

/-! ### Even sets, primorial gap coefficients, and gap counts -/

/-- The set `S_a = {0, 2, ..., 2a}` of even integers up to `2a`. -/
def evenSet (a : ℕ) : Finset ℕ :=
  (Finset.range (a + 1)).image (2 * ·)

/-- Definitional unfolding of `evenSet`. -/
theorem evenSet_def (a : ℕ) : evenSet a = (Finset.range (a + 1)).image (2 * ·) := by
  rfl

/-- Membership characterization for `evenSet a`. -/
@[simp]
theorem mem_evenSet_iff {a m : ℕ} : m ∈ evenSet a ↔ Even m ∧ m ≤ 2 * a := by
  simp only [evenSet_def, Finset.mem_image, Finset.mem_range, even_iff_exists_two_mul]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, rfl⟩, by omega⟩
  · rintro ⟨⟨k, rfl⟩, hle⟩
    exact ⟨k, by omega, rfl⟩

/-- The cardinality of `evenSet a` is `a + 1`. -/
theorem card_evenSet (a : ℕ) : (evenSet a).card = a + 1 := by
  have hinj : Function.Injective (2 * · : ℕ → ℕ) := mul_right_injective₀ (by decide)
  rw [evenSet_def, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- The inclusion-exclusion coefficient `c(a, k, P, T)` for gaps modulo `P`. -/
def primorialGapCoeff (a k P : ℕ) [NeZero P] (T : Finset (ZMod P)) : ℤ :=
  ∑ X ∈ (configCompl T).powersetCard k,
    (-1 : ℤ) ^ X.card *
      ∏ q ∈ P.primeFactors.filter (· ≤ a), ((q : ℤ) - (configModDivisor q (T ∪ X)).card)

/-- Definitional unfolding of `primorialGapCoeff`. -/
theorem primorialGapCoeff_def (a k P : ℕ) [NeZero P] (T : Finset (ZMod P)) :
    primorialGapCoeff a k P T =
      ∑ X ∈ (configCompl T).powersetCard k,
        (-1 : ℤ) ^ X.card *
          ∏ q ∈ P.primeFactors.filter (· ≤ a), ((q : ℤ) - (configModDivisor q (T ∪ X)).card) := by
  rfl

/-- The consecutive gap count `K(D, P) = κ({0, D}, U(P))`. -/
noncomputable def gapCountK (D P : ℕ) [NeZero P] : ℕ :=
  kappa ({0, (D : ZMod P)} : Finset (ZMod P)) (unitSet P)

/-- Definitional unfolding of `gapCountK`. -/
theorem gapCountK_def (D P : ℕ) [NeZero P] :
    gapCountK D P = kappa ({0, (D : ZMod P)} : Finset (ZMod P)) (unitSet P) := by
  rfl

/-- The arithmetic forward gap count of integer length `D` in `U(P)`. -/
def arithGapCount (D P : ℕ) [NeZero P] : ℕ :=
  (Finset.univ.filter fun x : ZMod P ↦
    x ∈ unitSet P ∧ x + (D : ZMod P) ∈ unitSet P ∧
      ∀ d ∈ Finset.Ioo 0 D, x + (d : ZMod P) ∉ unitSet P).card

/-- Definitional unfolding of `arithGapCount`. -/
theorem arithGapCount_def (D P : ℕ) [NeZero P] :
    arithGapCount D P =
      (Finset.univ.filter fun x : ZMod P ↦
        x ∈ unitSet P ∧ x + (D : ZMod P) ∈ unitSet P ∧
          ∀ d ∈ Finset.Ioo 0 D, x + (d : ZMod P) ∉ unitSet P).card := by
  rfl

/-- For `D < P`, `arithGapCount D P` equals the forward-arc consecutive count `fwdKappa`
for `{0, (D : ZMod P)}` in `unitSet P`. -/
theorem arithGapCount_eq_fwdKappa {D P : ℕ} [NeZero P] (hDP : D < P) :
    arithGapCount D P = fwdKappa ({0, (D : ZMod P)} : Finset (ZMod P)) (unitSet P) := by
  rw [arithGapCount_def, fwdKappa_def]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fwdConsecCore_iff,
    mem_configCore_iff, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, add_zero, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h δ hδ
    rw [mem_configCompl_pair_zero_iff hDP] at hδ
    have hmem : δ.val ∈ Finset.Ioo 0 D := Finset.mem_Ioo.mpr hδ
    simpa [ZMod.natCast_zmod_val] using h δ.val hmem
  · intro h d hd
    rcases Finset.mem_Ioo.mp hd with ⟨hd0', hdD⟩
    have hdP : d < P := lt_trans hdD hDP
    have hδ : (d : ZMod P) ∈ configCompl ({0, (D : ZMod P)} : Finset (ZMod P)) := by
      rw [mem_configCompl_pair_zero_iff hDP, ZMod.val_natCast_of_lt hdP]
      exact ⟨hd0', hdD⟩
    exact h (d : ZMod P) hδ

/-- Scoped `NeZero` instance for `primorial n`. -/
scoped instance instNeZeroPrimorial (n : ℕ) : NeZero (primorial n) := ⟨primorial_ne_zero n⟩

end

end Papers.arxiv_2311_06873
