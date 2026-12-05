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

public import PaperLib.NumberTheory.Jacobsthal.Basic
public import Papers.arxiv_2311_06873.Defs
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Configuration Counting Functions and Consecutive Core Formula

Formalization of Sections 1.2–1.3 and Section 2 of Steven Brown, *Distance between consecutive
elements of the multiplicative group of integers modulo $n$* (`arXiv:2311.06873`):

* Basic inclusion properties of configuration cores, consecutive cores, and complements.
* The inclusion-exclusion formula for the forward-arc consecutive count `fwdKappa`.
* The exact relationship between `consecCore` and `fwdConsecCore`, establishing the sharp
  complementary-arc and Jacobsthal conditions under which the alternating-sum formula equals
  `kappa`.
* Concrete examples in `U(30)` and counterexamples modulo `10` and `30` showing that the
  unconditional consecutive core cardinal formula fails without the complementary-arc condition.

All definitions and theorems are verified under standard Lean axioms.
-/

namespace Papers.arxiv_2311_06873

public section

/-! ### Basic properties of cores and configuration complements -/

/-- The core of any configuration `T` in `E` is a subset of `E`. -/
theorem configCore_subset {n : ℕ} [NeZero n] {T E : Finset (ZMod n)}
    (hT : IsConfiguration T) : configCore T E ⊆ E := by
  intro x hx
  have h0 : x + 0 ∈ E := (mem_configCore_iff.mp hx) 0 (isConfiguration_iff.mp hT)
  simpa using h0

/-- The configuration core is antitone in the configuration argument. -/
theorem configCore_anti {n : ℕ} [NeZero n] {T₁ T₂ E : Finset (ZMod n)}
    (h : T₁ ⊆ T₂) : configCore T₂ E ⊆ configCore T₁ E := by
  intro x hx
  rw [mem_configCore_iff] at hx ⊢
  exact fun t ht ↦ hx t (h ht)

/-- Every consecutive core element lies in the configuration core. -/
theorem consecCore_subset_configCore {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) :
    consecCore T E ⊆ configCore T E := by
  intro x hx
  rw [mem_consecCore_iff_add] at hx
  rw [mem_configCore_iff_add_subset]
  exact hx.subset

/-- The consecutive count `kappa T E` never exceeds the unrestricted count `nu T E`. -/
theorem kappa_le_nu {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) :
    kappa T E ≤ nu T E := by
  rw [kappa_def, nu_def]
  exact Finset.card_le_card (consecCore_subset_configCore T E)

/-- The complement of a configuration is not itself a configuration, since it omits `0`. -/
theorem not_isConfiguration_configCompl {n : ℕ} [NeZero n] {T : Finset (ZMod n)}
    (hT : IsConfiguration T) : ¬ IsConfiguration (configCompl T) := by
  intro h
  exact (mem_configCompl_iff.mp (isConfiguration_iff.mp h)).1 (isConfiguration_iff.mp hT)

/-! ### Inclusion-exclusion for the forward-arc consecutive core -/

/-- Adding a single element `δ` to `T` shrinks the configuration core. -/
theorem configCore_union_singleton_subset {n : ℕ} [NeZero n] (T E : Finset (ZMod n))
    (δ : ZMod n) : configCore (T ∪ {δ}) E ⊆ configCore T E :=
  configCore_anti Finset.subset_union_left

/-- The union of extended cores over `configCompl T` is contained in `configCore T E`. -/
private theorem biUnion_configCore_union_singleton_subset {n : ℕ} [NeZero n]
    (T E : Finset (ZMod n)) :
    ((configCompl T).biUnion fun δ ↦ configCore (T ∪ {δ}) E) ⊆ configCore T E := by
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨δ, _, hδ⟩
  exact configCore_union_singleton_subset T E δ hδ

/-- The forward-arc consecutive core is obtained by removing all extended cores
`configCore (T ∪ {δ}) E` for `δ ∈ configCompl T` from `configCore T E`. -/
theorem fwdConsecCore_eq_sdiff_biUnion {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) :
    fwdConsecCore T E =
      configCore T E \ (configCompl T).biUnion (fun δ ↦ configCore (T ∪ {δ}) E) := by
  ext x
  simp only [mem_fwdConsecCore_iff, Finset.mem_sdiff, Finset.mem_biUnion, not_exists, not_and]
  refine and_congr_right fun hx ↦ ?_
  constructor
  · intro h δ hδ hmem
    have hxd : x + δ ∈ E := (mem_configCore_iff.mp hmem) δ (Finset.mem_union_right T (by simp))
    exact h δ hδ hxd
  · intro h δ hδ hxd
    refine h δ hδ ?_
    rw [mem_configCore_iff]
    intro t ht
    rcases Finset.mem_union.mp ht with htT | htδ
    · exact (mem_configCore_iff.mp hx) t htT
    · rw [Finset.mem_singleton.mp htδ]
      exact hxd

/-- Cardinality form of `fwdConsecCore_eq_sdiff_biUnion`. -/
theorem fwdKappa_eq_nu_sub_card_biUnion {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) :
    fwdKappa T E =
      nu T E - ((configCompl T).biUnion fun δ ↦ configCore (T ∪ {δ}) E).card := by
  rw [fwdKappa_def, nu_def, fwdConsecCore_eq_sdiff_biUnion]
  exact Finset.card_sdiff_of_subset (biUnion_configCore_union_singleton_subset T E)

/-- For any nonempty finite set `X`, the intersection of `configCore (T ∪ {δ}) E` over `δ ∈ X`
equals `configCore (T ∪ X) E`. -/
theorem inf'_configCore_union_singleton {n : ℕ} [NeZero n] (T E : Finset (ZMod n))
    {X : Finset (ZMod n)} (hX : X.Nonempty) :
    X.inf' hX (fun δ ↦ configCore (T ∪ {δ}) E) = configCore (T ∪ X) E := by
  ext x
  rw [Finset.mem_inf', mem_configCore_iff]
  constructor
  · intro h t ht
    rcases Finset.mem_union.mp ht with htT | htX
    · rcases hX with ⟨δ₀, hδ₀⟩
      exact (mem_configCore_iff.mp (h δ₀ hδ₀)) t (Finset.mem_union_left _ htT)
    · exact (mem_configCore_iff.mp (h t htX)) t
        (Finset.mem_union_right _ (Finset.mem_singleton_self t))
  · intro h δ hδ
    rw [mem_configCore_iff]
    intro t ht
    rcases Finset.mem_union.mp ht with htT | htδ
    · exact h t (Finset.mem_union_left _ htT)
    · rw [Finset.mem_singleton.mp htδ]
      exact h δ (Finset.mem_union_right _ hδ)

/-- Lattice-`inf` form of `inf'_configCore_union_singleton` for nonempty `X`. -/
theorem inf_configCore_union_singleton {n : ℕ} [NeZero n] (T E : Finset (ZMod n))
    {X : Finset (ZMod n)} (hX : X.Nonempty) :
    X.inf (fun δ ↦ configCore (T ∪ {δ}) E) = configCore (T ∪ X) E := by
  rw [← Finset.inf'_eq_inf hX]
  exact inf'_configCore_union_singleton T E hX

/-- Inclusion-exclusion expansion for the cardinality of the union of extended cores over
`configCompl T`. -/
theorem card_biUnion_configCore_union_singleton {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) :
    (((configCompl T).biUnion fun δ ↦ configCore (T ∪ {δ}) E).card : ℤ) =
      ∑ X ∈ (configCompl T).powerset.erase ∅,
        (-1 : ℤ) ^ (X.card - 1) * (nu (T ∪ X) E : ℤ) := by
  rw [Finset.inclusion_exclusion_card_biUnion]
  have hfilt :
      (configCompl T).powerset.filter Finset.Nonempty = (configCompl T).powerset.erase ∅ := by
    ext X
    simp [Finset.nonempty_iff_ne_empty, and_comm]
  refine Finset.sum_bij (fun t _ ↦ t.1) ?_ ?_ ?_ ?_
  · intro t _
    exact hfilt ▸ t.2
  · intro t₁ _ t₂ _ h
    exact Subtype.ext h
  · intro X hX
    exact ⟨⟨X, hfilt.symm ▸ hX⟩, Finset.mem_univ _, rfl⟩
  · intro t _
    have hX : t.1.Nonempty := (Finset.mem_filter.mp t.2).2
    have hcard : 1 ≤ t.1.card := Finset.card_pos.mpr hX
    have hpow : (-1 : ℤ) ^ (t.1.card + 1) = (-1 : ℤ) ^ (t.1.card - 1) := by
      have hexp : t.1.card + 1 = (t.1.card - 1) + 2 := by omega
      rw [hexp, pow_add]
      ring
    rw [inf'_configCore_union_singleton T E hX, ← nu_def, hpow]

/-- Unconditional alternating-sum inclusion-exclusion identity for `fwdKappa T E`. -/
theorem fwdKappa_eq_alternating_sum {n : ℕ} [NeZero n] (T E : Finset (ZMod n)) :
    (fwdKappa T E : ℤ) =
      ∑ X ∈ (configCompl T).powerset, (-1 : ℤ) ^ X.card * (nu (T ∪ X) E : ℤ) := by
  have hle : ((configCompl T).biUnion fun δ ↦ configCore (T ∪ {δ}) E).card ≤ nu T E := by
    rw [nu_def]
    exact Finset.card_le_card (biUnion_configCore_union_singleton_subset T E)
  rw [fwdKappa_eq_nu_sub_card_biUnion, Nat.cast_sub hle,
    card_biUnion_configCore_union_singleton, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have hneg :
      (∑ X ∈ (configCompl T).powerset.erase ∅,
          -((-1 : ℤ) ^ (X.card - 1) * (nu (T ∪ X) E : ℤ))) =
        ∑ X ∈ (configCompl T).powerset.erase ∅,
          (-1 : ℤ) ^ X.card * (nu (T ∪ X) E : ℤ) := by
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    have hne : X ≠ ∅ := (Finset.mem_erase.mp hX).1
    have hpos : 1 ≤ X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hpow : -((-1 : ℤ) ^ (X.card - 1)) = (-1 : ℤ) ^ X.card := by
      have hexp : X.card = (X.card - 1) + 1 := by omega
      conv_rhs => rw [hexp, pow_succ]
      ring
    rw [← neg_mul, hpow]
  rw [hneg]
  have hmem : (∅ : Finset (ZMod n)) ∈ (configCompl T).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.add_sum_erase _ _ hmem]
  simp

/-! ### Relationship between `fwdConsecCore` and `consecCore` -/

/-- Exact arithmetic membership criterion for a canonical residue `m < n` inside a normalized
modular interval `[a, a + l) / nℤ` with `a < n` and `l ≤ n`. -/
private theorem mem_intIntervalMod_natCast_iff {n a l m : ℕ}
    (ha : a < n) (hl : l ≤ n) (hm : m < n) :
    (m : ZMod n) ∈ intIntervalMod n (a : ℤ) ((a : ℤ) + (l : ℤ)) ↔
      (a ≤ m ∧ m < a + l) ∨ (a ≤ m + n ∧ m + n < a + l) := by
  rw [mem_intIntervalMod_iff]
  constructor
  · rintro ⟨k, hak, hkal, hkm⟩
    have hdvd : (n : ℤ) ∣ k - (m : ℤ) := by
      have hcast : (k : ZMod n) = ((m : ℤ) : ZMod n) := by simpa using hkm
      have hmod : k ≡ (m : ℤ) [ZMOD (n : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff k (m : ℤ) n).mp hcast
      exact Int.modEq_iff_dvd.mp hmod.symm
    rcases hdvd with ⟨q, hq⟩
    have hq_cases : q = 0 ∨ q = 1 := by
      have hlo : -(n : ℤ) < (n : ℤ) * q := by omega
      have hhi : (n : ℤ) * q < 2 * (n : ℤ) := by omega
      have hq_gt : -1 < q := by nlinarith
      have hq_lt : q < 2 := by nlinarith
      omega
    rcases hq_cases with rfl | rfl
    · left
      omega
    · right
      omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨(m : ℤ), by omega, by omega, by simp⟩
    · refine ⟨(m : ℤ) + (n : ℤ), by omega, by omega, ?_⟩
      push_cast
      simp

/-- Four-point cyclic separation obstruction: if `p, r ∈ A` alternate cyclically with
`q, s ∈ E \ A` in canonical representative order `p.val < q.val < r.val < s.val`, then `A` is
not `E`-consecutive. -/
private theorem not_isConsecutive_of_alternating {n : ℕ} [NeZero n]
    {E A : Finset (ZMod n)} {p q r s : ZMod n}
    (hp : p ∈ A) (hr : r ∈ A) (hqE : q ∈ E) (hqA : q ∉ A) (hsE : s ∈ E) (hsA : s ∉ A)
    (hpq : p.val < q.val) (hqr : q.val < r.val) (hrs : r.val < s.val) :
    ¬ IsConsecutive E A := by
  intro hcons
  rcases isConsecutive_iff_exists_nat.mp hcons with ⟨_, a, ha, l, hl, hA⟩
  have hpI : (p.val : ZMod n) ∈ intIntervalMod n (a : ℤ) ((a : ℤ) + (l : ℤ)) := by
    rw [ZMod.natCast_zmod_val]
    exact (Finset.mem_inter.mp (hA ▸ hp)).2
  have hrI : (r.val : ZMod n) ∈ intIntervalMod n (a : ℤ) ((a : ℤ) + (l : ℤ)) := by
    rw [ZMod.natCast_zmod_val]
    exact (Finset.mem_inter.mp (hA ▸ hr)).2
  have hqI : (q.val : ZMod n) ∉ intIntervalMod n (a : ℤ) ((a : ℤ) + (l : ℤ)) := by
    rw [ZMod.natCast_zmod_val]
    intro hmem
    exact hqA (hA.symm ▸ Finset.mem_inter.mpr ⟨hqE, hmem⟩)
  have hsI : (s.val : ZMod n) ∉ intIntervalMod n (a : ℤ) ((a : ℤ) + (l : ℤ)) := by
    rw [ZMod.natCast_zmod_val]
    intro hmem
    exact hsA (hA.symm ▸ Finset.mem_inter.mpr ⟨hsE, hmem⟩)
  rw [mem_intIntervalMod_natCast_iff ha hl (ZMod.val_lt p)] at hpI
  rw [mem_intIntervalMod_natCast_iff ha hl (ZMod.val_lt r)] at hrI
  rw [mem_intIntervalMod_natCast_iff ha hl (ZMod.val_lt q)] at hqI
  rw [mem_intIntervalMod_natCast_iff ha hl (ZMod.val_lt s)] at hsI
  have hs_lt : s.val < n := ZMod.val_lt s
  omega

/-- Every element of `fwdConsecCore T E` lies in `consecCore T E`, witnessed by the forward arc
`[x.val, x.val + configLen T + 1)`. -/
theorem fwdConsecCore_subset_consecCore {n : ℕ} [NeZero n] {T E : Finset (ZMod n)}
    (hT : IsConfiguration T) : fwdConsecCore T E ⊆ consecCore T E := by
  intro x hx
  rcases mem_fwdConsecCore_iff.mp hx with ⟨hxcore, hxfwd⟩
  rw [mem_consecCore_iff, isConsecutive_iff]
  have hsub : T.image (x + ·) ⊆ E := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    exact (mem_configCore_iff.mp hxcore) t ht
  refine ⟨hsub, (x.val : ℤ), (x.val : ℤ) + (configLen T : ℤ) + 1, by omega, ?_⟩
  ext z
  simp only [Finset.mem_inter, mem_intIntervalMod_iff, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(mem_configCore_iff.mp hxcore) t ht, (x.val : ℤ) + (t.val : ℤ), by omega, ?_, ?_⟩
    · have hle : t.val ≤ configLen T := val_le_configLen ht
      omega
    · push_cast
      simp
  · rintro ⟨hzE, k, hxk, hkub, rfl⟩
    let m : ℕ := (k - (x.val : ℤ)).toNat
    have hm_le : m ≤ configLen T := by omega
    have hm_lt : m < n := lt_of_le_of_lt hm_le (configLen_lt T)
    have hk_eq : k = (x.val : ℤ) + (m : ℤ) := by omega
    have hcast : (k : ZMod n) = x + (m : ZMod n) := by
      rw [hk_eq]
      push_cast
      simp
    have hm_mem : (m : ZMod n) ∈ T := by
      by_contra hnot
      by_cases hlt : m < configLen T
      · have hcompl : (m : ZMod n) ∈ configCompl T := by
          rw [mem_configCompl_iff, ZMod.val_natCast_of_lt hm_lt]
          exact ⟨hnot, hlt⟩
        exact hxfwd (m : ZMod n) hcompl (hcast ▸ hzE)
      · have heq : m = configLen T := by omega
        obtain ⟨t, htT, htval⟩ := exists_mem_val_eq_configLen hT.nonempty
        have htm : t = (m : ZMod n) := by
          rw [heq, ← htval, ZMod.natCast_zmod_val]
        exact hnot (htm ▸ htT)
    exact ⟨(m : ZMod n), hm_mem, hcast.symm⟩

/-- For any configuration `T`, `fwdKappa T E ≤ kappa T E`. -/
theorem fwdKappa_le_kappa {n : ℕ} [NeZero n] {T E : Finset (ZMod n)}
    (hT : IsConfiguration T) : fwdKappa T E ≤ kappa T E := by
  rw [fwdKappa_def, kappa_def]
  exact Finset.card_le_card (fwdConsecCore_subset_consecCore hT)

/-- If every consecutive translate `x ∈ consecCore T E` admits an element `w ∈ E` strictly in
the complementary arc `(configLen T, n)` relative to `x`, then `consecCore T E` coincides with
`fwdConsecCore T E`. -/
theorem consecCore_eq_fwdConsecCore_of_complementary_arc {n : ℕ} [NeZero n]
    {T E : Finset (ZMod n)} (hT : IsConfiguration T)
    (harc : ∀ x ∈ consecCore T E, ∃ w ∈ E, configLen T < (w - x).val) :
    consecCore T E = fwdConsecCore T E := by
  refine Finset.Subset.antisymm ?_ (fwdConsecCore_subset_consecCore hT)
  intro x hx
  rw [mem_fwdConsecCore_iff]
  refine ⟨consecCore_subset_configCore T E hx, ?_⟩
  intro δ hδ hxd
  have hcons : IsConsecutive E (T.image (x + ·)) := mem_consecCore_iff.mp hx
  have hcons' : IsConsecutive (E.image (-x + ·)) T := by
    have himg : (T.image (x + ·)).image (-x + ·) = T := by
      ext z
      simp
    rw [← himg]
    exact isConsecutive_image_add_iff.mpr hcons
  obtain ⟨tMax, htMaxT, htMaxVal⟩ := exists_mem_val_eq_configLen hT.nonempty
  obtain ⟨w, hwE, hwVal⟩ := harc x hx
  rcases mem_configCompl_iff.mp hδ with ⟨hδnotT, hδlt⟩
  have h0T : (0 : ZMod n) ∈ T := isConfiguration_iff.mp hT
  have hδne0 : δ ≠ 0 := fun h ↦ hδnotT (h ▸ h0T)
  have h0_lt_δ : (0 : ZMod n).val < δ.val := by
    rw [ZMod.val_zero]
    exact Nat.pos_of_ne_zero (fun hv ↦ hδne0 (ZMod.val_injective n (by simpa using hv)))
  have hδE' : δ ∈ E.image (-x + ·) :=
    Finset.mem_image.mpr ⟨x + δ, hxd, by ring⟩
  have hwE' : w - x ∈ E.image (-x + ·) :=
    Finset.mem_image.mpr ⟨w, hwE, by ring⟩
  have hwnotT : w - x ∉ T := by
    intro hwT
    have hle : (w - x).val ≤ configLen T := val_le_configLen hwT
    omega
  exact not_isConsecutive_of_alternating h0T htMaxT hδE' hδnotT hwE' hwnotT
    h0_lt_δ (htMaxVal.symm ▸ hδlt) (htMaxVal.symm ▸ hwVal) hcons'

/-- By definition of the Jacobsthal function `Nat.jacobsthal n`, whenever
`L + Nat.jacobsthal n < n`, every residue `x : ZMod n` has a unit `w ∈ unitSet n` in the
complementary arc `L < (w - x).val`. -/
theorem exists_unit_in_complementary_arc_of_jacobsthal {n L : ℕ} [NeZero n]
    (hL : L + Nat.jacobsthal n < n) (x : ZMod n) :
    ∃ w ∈ unitSet n, L < (w - x).val := by
  obtain ⟨i, hi, hcop⟩ :=
    (Nat.jacobsthal_le_iff_forall_nat (NeZero.pos n)).mp le_rfl (x.val + L + 1)
  refine ⟨((x.val + L + 1 + i : ℕ) : ZMod n), ?_, ?_⟩
  · rw [mem_unitSet_iff, ZMod.isUnit_iff_coprime]
    exact hcop
  · have hsub : ((x.val + L + 1 + i : ℕ) : ZMod n) - x = ((L + 1 + i : ℕ) : ZMod n) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [hsub, ZMod.val_natCast_of_lt (by omega)]
    omega

/-- Under the sharp Jacobsthal bound `configLen T + Nat.jacobsthal n < n`, `consecCore` and
`fwdConsecCore` agree on `unitSet n`. -/
theorem consecCore_eq_fwdConsecCore_unitSet_of_jacobsthal {n : ℕ} [NeZero n]
    {T : Finset (ZMod n)} (hT : IsConfiguration T)
    (hL : configLen T + Nat.jacobsthal n < n) :
    consecCore T (unitSet n) = fwdConsecCore T (unitSet n) :=
  consecCore_eq_fwdConsecCore_of_complementary_arc hT fun x _ ↦
    exists_unit_in_complementary_arc_of_jacobsthal hL x

/-- Consecutive core cardinal formula under the complementary-arc condition. -/
theorem kappa_eq_alternating_sum_of_complementary_arc {n : ℕ} [NeZero n]
    {T E : Finset (ZMod n)} (hT : IsConfiguration T)
    (harc : ∀ x ∈ consecCore T E, ∃ w ∈ E, configLen T < (w - x).val) :
    (kappa T E : ℤ) =
      ∑ X ∈ (configCompl T).powerset, (-1 : ℤ) ^ X.card * (nu (T ∪ X) E : ℤ) := by
  rw [kappa_def, consecCore_eq_fwdConsecCore_of_complementary_arc hT harc, ← fwdKappa_def]
  exact fwdKappa_eq_alternating_sum T E

/-- Consecutive core cardinal formula in `unitSet n` under the Jacobsthal bound
`configLen T + Nat.jacobsthal n < n`. -/
theorem kappa_unitSet_eq_alternating_sum_of_jacobsthal {n : ℕ} [NeZero n]
    {T : Finset (ZMod n)} (hT : IsConfiguration T)
    (hL : configLen T + Nat.jacobsthal n < n) :
    (kappa T (unitSet n) : ℤ) =
      ∑ X ∈ (configCompl T).powerset,
        (-1 : ℤ) ^ X.card * (nu (T ∪ X) (unitSet n) : ℤ) :=
  kappa_eq_alternating_sum_of_complementary_arc hT fun x _ ↦
    exists_unit_in_complementary_arc_of_jacobsthal hL x

/-! ### Concrete examples in `U(30)` -/

/-- Explicit enumeration of the unit group `U(30)`. -/
theorem unitSet_thirty :
    unitSet 30 = ({1, 7, 11, 13, 17, 19, 23, 29} : Finset (ZMod 30)) := by
  rw [unitSet_def]
  decide

/-- Cyclic gap lengths between `1` and `7`, and between `1` and `29`, modulo `30`. -/
theorem gapLength_thirty_examples :
    gapLength (1 : ZMod 30) 7 = 6 ∧ gapLength (1 : ZMod 30) 29 = 2 := by
  rw [gapLength_eq_min_val, gapLength_eq_min_val]
  decide

/-- `{1, 7, 11}` is consecutive in `U(30)`, witnessed by `[1, 12)`. -/
theorem example_cons1 : IsConsecutive (unitSet 30) {1, 7, 11} := by
  rw [isConsecutive_iff, unitSet_thirty]
  refine ⟨by decide, 1, 12, by omega, ?_⟩
  rw [intIntervalMod_def]
  decide

/-- `{1, 7, 13}` is not consecutive in `U(30)`. -/
theorem example_cons2 : ¬ IsConsecutive (unitSet 30) {1, 7, 13} := by
  rw [unitSet_thirty]
  exact not_isConsecutive_of_alternating (p := (1 : ZMod 30)) (q := 11) (r := 13) (s := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- `1` and `7` are consecutive in `U(30)`, whereas `1` and `11` are not. -/
theorem example_cons_elements :
    AreConsecutive (unitSet 30) 1 7 ∧ ¬ AreConsecutive (unitSet 30) 1 11 := by
  constructor
  · rw [areConsecutive_iff, isConsecutive_iff, unitSet_thirty]
    refine ⟨by decide, by decide, by decide, by decide, 1, 8, by omega, ?_⟩
    rw [intIntervalMod_def]
    decide
  · intro h
    rcases areConsecutive_iff.mp h with ⟨_, _, _, hcons⟩
    rw [unitSet_thirty] at hcons
    exact not_isConsecutive_of_alternating (p := (1 : ZMod 30)) (q := 7) (r := 11) (s := 13)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hcons

/-- Induced configurations of `{1, 7, 17}` modulo `30` at basepoints `1`, `7`, and `17`. -/
theorem example_inducedConfig :
    let F : Finset (ZMod 30) := {1, 7, 17}
    inducedConfig F 1 = {0, 6, 16} ∧
      inducedConfig F 7 = {0, 10, 24} ∧
      inducedConfig F 17 = {0, 14, 20} := by
  dsimp only
  rw [inducedConfig_def, inducedConfig_def, inducedConfig_def]
  decide

/-- Configuration core of `{0, 2, 6}` in `U(30)`. -/
theorem example_configCore :
    configCore ({0, 2, 6} : Finset (ZMod 30)) (unitSet 30) = {11, 17} := by
  rw [configCore_def, unitSet_thirty]
  decide

/-- Configuration core and consecutive core of `{0, 6}` in `U(30)`. -/
theorem example_consecCore :
    configCore ({0, 6} : Finset (ZMod 30)) (unitSet 30) = {1, 7, 11, 13, 17, 23} ∧
      consecCore ({0, 6} : Finset (ZMod 30)) (unitSet 30) = {1, 23} := by
  have hcore :
      configCore ({0, 6} : Finset (ZMod 30)) (unitSet 30) = {1, 7, 11, 13, 17, 23} := by
    rw [configCore_def, unitSet_thirty]
    decide
  refine ⟨hcore, ?_⟩
  have hT : IsConfiguration ({0, 6} : Finset (ZMod 30)) := by
    rw [isConfiguration_iff]
    decide
  have hlen6 : configLen ({0, 6} : Finset (ZMod 30)) = 6 := by
    rw [configLen_def]
    decide
  have hL : configLen ({0, 6} : Finset (ZMod 30)) + Nat.jacobsthal 30 < 30 := by
    rw [hlen6, Nat.jacobsthal_thirty]
    decide
  rw [consecCore_eq_fwdConsecCore_unitSet_of_jacobsthal hT hL, fwdConsecCore_def, hcore,
    configCompl_def, hlen6, unitSet_thirty]
  decide

/-- Introductory configuration and consecutive counts in `U(30)`. -/
theorem example_intro_counts :
    nu ({0, 2} : Finset (ZMod 30)) (unitSet 30) = 3 ∧
      nu ({0, 2, 4} : Finset (ZMod 30)) (unitSet 30) = 0 ∧
      kappa ({0, 6} : Finset (ZMod 30)) (unitSet 30) = 2 ∧
      nu ({0, 6} : Finset (ZMod 30)) (unitSet 30) = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nu_def, configCore_def, unitSet_thirty]
    decide
  · rw [nu_def, configCore_def, unitSet_thirty]
    decide
  · rw [kappa_def, example_consecCore.2]
    decide
  · rw [nu_def, example_consecCore.1]
    decide

/-! ### Counterexamples to the unconditional consecutive core cardinal formula -/

/-- Explicit enumeration of `U(10)`. -/
private theorem unitSet_ten : unitSet 10 = ({1, 3, 7, 9} : Finset (ZMod 10)) := by
  rw [unitSet_def]
  decide

/-- Counterexample modulo `10` (squarefree, `2 < 10`) showing that `kappa` strictly exceeds the
alternating sum `fwdKappa` when the complementary-arc condition fails. -/
theorem thm_cccf_counterexample_ten :
    let T : Finset (ZMod 10) := {0, 8}
    2 < (10 : ℕ) ∧ Squarefree (10 : ℕ) ∧ IsConfiguration T ∧
      kappa T (unitSet 10) = 3 ∧ fwdKappa T (unitSet 10) = 0 ∧
      (∑ X ∈ (configCompl T).powerset,
        (-1 : ℤ) ^ X.card * (nu (T ∪ X) (unitSet 10) : ℤ)) ≠
        (kappa T (unitSet 10) : ℤ) := by
  dsimp only
  set T : Finset (ZMod 10) := {0, 8}
  have hsq : Squarefree (10 : ℕ) := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.squarefree_mul_iff]
    exact ⟨by decide, (by decide : Nat.Prime 2).squarefree,
      (by decide : Nat.Prime 5).squarefree⟩
  have hT : IsConfiguration T := by
    rw [isConfiguration_iff]
    decide
  have hcore : configCore T (unitSet 10) = {1, 3, 9} := by
    rw [configCore_def, unitSet_ten]
    decide
  have hconsec : consecCore T (unitSet 10) = {1, 3, 9} := by
    refine Finset.Subset.antisymm (hcore ▸ consecCore_subset_configCore T (unitSet 10)) ?_
    intro x hx
    rw [mem_consecCore_iff, isConsecutive_iff, unitSet_ten]
    fin_cases hx
    · refine ⟨by decide, 9, 12, by omega, ?_⟩
      rw [intIntervalMod_def]
      decide
    · refine ⟨by decide, 1, 4, by omega, ?_⟩
      rw [intIntervalMod_def]
      decide
    · refine ⟨by decide, 7, 10, by omega, ?_⟩
      rw [intIntervalMod_def]
      decide
  have hkappa : kappa T (unitSet 10) = 3 := by
    rw [kappa_def, hconsec]
    decide
  have hlen8 : configLen T = 8 := by
    rw [configLen_def]
    decide
  have hfwd : fwdKappa T (unitSet 10) = 0 := by
    rw [fwdKappa_def, fwdConsecCore_def, hcore, configCompl_def, hlen8, unitSet_ten]
    decide
  refine ⟨by omega, hsq, hT, hkappa, hfwd, ?_⟩
  rw [← fwdKappa_eq_alternating_sum, hfwd, hkappa]
  decide

/-- Counterexample modulo `30 = primorial 5` at the sharp Jacobsthal boundary
`configLen T + Nat.jacobsthal 30 = 30`, showing that the strict inequality in
`kappa_unitSet_eq_alternating_sum_of_jacobsthal` cannot be weakened. -/
theorem thm_cccf_counterexample_thirty :
    let T : Finset (ZMod 30) := {0, 24}
    2 < (30 : ℕ) ∧ Squarefree (30 : ℕ) ∧ primorial 5 = 30 ∧ IsConfiguration T ∧
      configLen T + Nat.jacobsthal 30 = 30 ∧
      kappa T (unitSet 30) = 2 ∧ fwdKappa T (unitSet 30) = 0 ∧
      (∑ X ∈ (configCompl T).powerset,
        (-1 : ℤ) ^ X.card * (nu (T ∪ X) (unitSet 30) : ℤ)) ≠
        (kappa T (unitSet 30) : ℤ) := by
  dsimp only
  set T : Finset (ZMod 30) := {0, 24}
  have hsq : Squarefree (30 : ℕ) := Nat.primorialProd_three ▸ Nat.squarefree_primorialProd 3
  have hprim : primorial 5 = 30 := by decide
  have hT : IsConfiguration T := by
    rw [isConfiguration_iff]
    decide
  have hlen24 : configLen T = 24 := by
    rw [configLen_def]
    decide
  have hlen : configLen T + Nat.jacobsthal 30 = 30 := by
    rw [hlen24, Nat.jacobsthal_thirty]
  have hcore : configCore T (unitSet 30) = {7, 13, 17, 19, 23, 29} := by
    rw [configCore_def, unitSet_thirty]
    decide
  have hconsec : consecCore T (unitSet 30) = {7, 29} := by
    ext x
    constructor
    · intro hx
      have hxcore : x ∈ ({7, 13, 17, 19, 23, 29} : Finset (ZMod 30)) :=
        hcore ▸ consecCore_subset_configCore T (unitSet 30) hx
      have hcons : IsConsecutive (unitSet 30) (T.image (x + ·)) := mem_consecCore_iff.mp hx
      rw [unitSet_thirty] at hcons
      fin_cases hxcore
      · decide
      · exfalso
        exact not_isConsecutive_of_alternating (p := (7 : ZMod 30)) (q := 11) (r := 13) (s := 17)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hcons
      · exfalso
        exact not_isConsecutive_of_alternating (p := (11 : ZMod 30)) (q := 13) (r := 17) (s := 19)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hcons
      · exfalso
        exact not_isConsecutive_of_alternating (p := (13 : ZMod 30)) (q := 17) (r := 19) (s := 23)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hcons
      · exfalso
        exact not_isConsecutive_of_alternating (p := (17 : ZMod 30)) (q := 19) (r := 23) (s := 29)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) hcons
      · decide
    · intro hx
      rw [mem_consecCore_iff, isConsecutive_iff, unitSet_thirty]
      fin_cases hx
      · refine ⟨by decide, 1, 8, by omega, ?_⟩
        rw [intIntervalMod_def]
        decide
      · refine ⟨by decide, 23, 30, by omega, ?_⟩
        rw [intIntervalMod_def]
        decide
  have hkappa : kappa T (unitSet 30) = 2 := by
    rw [kappa_def, hconsec]
    decide
  have hfwd : fwdKappa T (unitSet 30) = 0 := by
    rw [fwdKappa_def, fwdConsecCore_def, hcore, configCompl_def, hlen24, unitSet_thirty]
    decide
  refine ⟨by omega, hsq, hprim, hT, hlen, hkappa, hfwd, ?_⟩
  rw [← fwdKappa_eq_alternating_sum, hfwd, hkappa]
  decide

/-! ### Subset-counting characterizations of `nu` and `kappa` -/

/-- Recovering `T` from a translate `T.image (x + ·)` via `inducedConfig`. -/
private theorem inducedConfig_image_add {n : ℕ} (T : Finset (ZMod n)) (x : ZMod n) :
    inducedConfig (T.image (x + ·)) x = T := by
  ext t
  simp

/-- Recovering `F` from `inducedConfig F x` via translation by `x`. -/
private theorem image_add_inducedConfig {n : ℕ} (F : Finset (ZMod n)) (x : ZMod n) :
    (inducedConfig F x).image (x + ·) = F := by
  ext y
  simp only [Finset.mem_image, mem_inducedConfig_iff]
  exact ⟨fun ⟨t, hxt, hxy⟩ ↦ hxy ▸ hxt, fun hy ↦ ⟨y - x, by simp [hy], by ring⟩⟩

/-- For any configuration `T`, `nu T E` counts pairs `(F, x)` with `F ⊆ E`, `x ∈ F`, and
`inducedConfig F x = T`. -/
theorem nu_eq_card_sigma_inducedConfig {n : ℕ} [NeZero n] {T E : Finset (ZMod n)}
    (hT : IsConfiguration T) :
    nu T E = ((E.powerset.sigma fun F ↦ F).filter fun p ↦ inducedConfig p.1 p.2 = T).card := by
  rw [nu_def]
  refine Finset.card_bij (fun x _ ↦ ⟨T.image (x + ·), x⟩) ?_ ?_ ?_
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      exact (mem_configCore_iff.mp hx) t ht
    · exact Finset.mem_image.mpr ⟨0, isConfiguration_iff.mp hT, add_zero x⟩
    · exact inducedConfig_image_add T x
  · intro _ _ _ _ hxy
    exact congrArg Sigma.snd hxy
  · rintro ⟨F, x⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hp_sig, rfl⟩
    rcases Finset.mem_sigma.mp hp_sig with ⟨hFE, _⟩
    have hFsub : F ⊆ E := Finset.mem_powerset.mp hFE
    have himg : (inducedConfig F x).image (x + ·) = F := image_add_inducedConfig F x
    have hxcore : x ∈ configCore (inducedConfig F x) E := by
      rw [mem_configCore_iff]
      intro t ht
      exact hFsub (himg ▸ Finset.mem_image_of_mem _ ht)
    exact ⟨x, hxcore, Sigma.ext himg HEq.rfl⟩

/-- For any configuration `T`, `kappa T E` counts pairs `(F, x)` where `F ⊆ E` is `E`-consecutive,
`x ∈ F`, and `inducedConfig F x = T`. -/
theorem kappa_eq_card_sigma_inducedConfig {n : ℕ} [NeZero n] {T E : Finset (ZMod n)}
    (hT : IsConfiguration T) :
    kappa T E =
      by classical exact (((E.powerset.filter (IsConsecutive E)).sigma fun F ↦ F).filter
        fun p ↦ inducedConfig p.1 p.2 = T).card := by
  classical
  rw [kappa_def]
  refine Finset.card_bij (fun x _ ↦ ⟨T.image (x + ·), x⟩) ?_ ?_ ?_
  · intro x hx
    have hcons : IsConsecutive E (T.image (x + ·)) := mem_consecCore_iff.mp hx
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hcons.subset, hcons⟩,
        Finset.mem_image.mpr ⟨0, isConfiguration_iff.mp hT, add_zero x⟩⟩,
        inducedConfig_image_add T x⟩
  · intro _ _ _ _ hxy
    exact congrArg Sigma.snd hxy
  · rintro ⟨F, x⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hp_sig, hEq⟩
    rcases Finset.mem_sigma.mp hp_sig with ⟨hFcons, _⟩
    rcases Finset.mem_filter.mp hFcons with ⟨_, hcons⟩
    have himg : T.image (x + ·) = F := hEq ▸ image_add_inducedConfig F x
    exact ⟨x, mem_consecCore_iff.mpr (himg ▸ hcons), Sigma.ext himg HEq.rfl⟩

/-- The trivial configuration `{0}` is aperiodic under translation. -/
theorem aperiodic_singleton_zero {n : ℕ} :
    ∀ c : ZMod n, ({0} : Finset (ZMod n)).image (c + ·) = {0} → c = 0 := by
  intro c hc
  have hmem : c ∈ ({0} : Finset (ZMod n)) :=
    hc ▸ Finset.mem_image.mpr ⟨0, Finset.mem_singleton_self 0, add_zero c⟩
  exact Finset.mem_singleton.mp hmem

/-- Any configuration `T ⊆ ZMod n` with `0 < configLen T` and `2 * configLen T < n` is
aperiodic under translation. -/
theorem aperiodic_of_two_mul_configLen_lt {n : ℕ} [NeZero n] {T : Finset (ZMod n)}
    (hT : IsConfiguration T) (hpos : 0 < configLen T) (h2L : 2 * configLen T < n) :
    ∀ c : ZMod n, T.image (c + ·) = T → c = 0 := by
  intro c hc
  have hTne : T.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h, configLen_def] at hpos
  obtain ⟨tMax, htMaxT, htMaxVal⟩ := exists_mem_val_eq_configLen hTne
  have hc_mem : c ∈ T := hc ▸ Finset.mem_image.mpr ⟨0, isConfiguration_iff.mp hT, add_zero c⟩
  have hc_le : c.val ≤ configLen T := val_le_configLen hc_mem
  have hsum_lt : c.val + tMax.val < n := by omega
  have hct_mem : c + tMax ∈ T := hc ▸ Finset.mem_image_of_mem _ htMaxT
  have hct_le : (c + tMax).val ≤ configLen T := val_le_configLen hct_mem
  have hct_val : (c + tMax).val = c.val + tMax.val := by
    have hcast : c + tMax = ((c.val + tMax.val : ℕ) : ZMod n) := by
      push_cast
      simp
    rw [hcast, ZMod.val_natCast_of_lt hsum_lt]
  have hc_val0 : c.val = 0 := by omega
  exact ZMod.val_injective n (by simpa using hc_val0)

/-- Helper: if `T` is aperiodic under translation and `T.image (x + ·) = T.image (y + ·)`,
then `x = y`. -/
private theorem eq_of_image_add_eq_of_aperiodic {n : ℕ} {T : Finset (ZMod n)}
    (haper : ∀ c : ZMod n, T.image (c + ·) = T → c = 0) {x y : ZMod n}
    (hxy : T.image (x + ·) = T.image (y + ·)) : x = y := by
  have hshift : T.image ((x - y) + ·) = T := by
    have h1 : (T.image (x + ·)).image (-y + ·) = T.image ((x - y) + ·) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun t _ ↦ ?_
      dsimp only [Function.comp_def]
      ring
    have h2 : (T.image (y + ·)).image (-y + ·) = T := by
      ext t
      simp
    rw [← h1, hxy, h2]
  exact sub_eq_zero.mp (haper (x - y) hshift)

/-- When `T` is aperiodic under translation, `nu T E` counts subsets `F ⊆ E` admitting some
basepoint `x ∈ F` with `inducedConfig F x = T`. -/
theorem nu_eq_card_powerset_filter_of_aperiodic {n : ℕ} [NeZero n] {T E : Finset (ZMod n)}
    (hT : IsConfiguration T) (haper : ∀ c : ZMod n, T.image (c + ·) = T → c = 0) :
    nu T E = (E.powerset.filter fun F ↦ ∃ x ∈ F, inducedConfig F x = T).card := by
  rw [nu_def]
  refine Finset.card_bij (fun x _ ↦ T.image (x + ·)) ?_ ?_ ?_
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
      x, Finset.mem_image.mpr ⟨0, isConfiguration_iff.mp hT, add_zero x⟩,
      inducedConfig_image_add T x⟩
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    exact (mem_configCore_iff.mp hx) t ht
  · intro _ _ _ _ hxy
    exact eq_of_image_add_eq_of_aperiodic haper hxy
  · intro F hF
    rcases Finset.mem_filter.mp hF with ⟨hFE, x, _, rfl⟩
    have hFsub : F ⊆ E := Finset.mem_powerset.mp hFE
    have himg : (inducedConfig F x).image (x + ·) = F := image_add_inducedConfig F x
    have hxcore : x ∈ configCore (inducedConfig F x) E := by
      rw [mem_configCore_iff]
      intro t ht
      exact hFsub (himg ▸ Finset.mem_image_of_mem _ ht)
    exact ⟨x, hxcore, himg⟩

/-- When `T` is aperiodic under translation, `kappa T E` counts `E`-consecutive subsets `F ⊆ E`
admitting some basepoint `x ∈ F` with `inducedConfig F x = T`. -/
theorem kappa_eq_card_powerset_filter_of_aperiodic {n : ℕ} [NeZero n] {T E : Finset (ZMod n)}
    (hT : IsConfiguration T) (haper : ∀ c : ZMod n, T.image (c + ·) = T → c = 0) :
    kappa T E =
      by classical exact (E.powerset.filter fun F ↦
        IsConsecutive E F ∧ ∃ x ∈ F, inducedConfig F x = T).card := by
  classical
  rw [kappa_def]
  refine Finset.card_bij (fun x _ ↦ T.image (x + ·)) ?_ ?_ ?_
  · intro x hx
    have hcons : IsConsecutive E (T.image (x + ·)) := mem_consecCore_iff.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hcons.subset,
      hcons, x, Finset.mem_image.mpr ⟨0, isConfiguration_iff.mp hT, add_zero x⟩,
      inducedConfig_image_add T x⟩
  · intro _ _ _ _ hxy
    exact eq_of_image_add_eq_of_aperiodic haper hxy
  · intro F hF
    rcases Finset.mem_filter.mp hF with ⟨_, hcons, x, _, hEq⟩
    have himg : T.image (x + ·) = F := hEq ▸ image_add_inducedConfig F x
    exact ⟨x, mem_consecCore_iff.mpr (himg ▸ hcons), himg⟩

/-- Unconditional disproof of the unconditioned consecutive core cardinal formula (`thm:cccf`)
under all standing (`2 < n`) and local (`IsConfiguration T`) hypotheses. -/
theorem thm_cccf_unconditional_false :
    ¬ ∀ (n : ℕ) [NeZero n], 2 < n → ∀ (E T : Finset (ZMod n)), IsConfiguration T →
      (kappa T E : ℤ) =
        ∑ X ∈ (configCompl T).powerset, (-1 : ℤ) ^ X.card * (nu (T ∪ X) E : ℤ) := by
  intro h
  rcases thm_cccf_counterexample_ten with ⟨hgt, _, hT, _, _, hne⟩
  exact hne (h 10 hgt (unitSet 10) {0, 8} hT).symm

/-- Unconditional non-degenerate witness for the consecutive core cardinal formula at `n = 30`,
`E = unitSet 30`, and `T = {0, 6}`. -/
theorem kappa_eq_alternating_sum_witness :
    let T : Finset (ZMod 30) := {0, 6}
    2 < (30 : ℕ) ∧ IsConfiguration T ∧ T.card = 2 ∧ (configCompl T).Nonempty ∧
      (∀ x ∈ consecCore T (unitSet 30), ∃ w ∈ unitSet 30, configLen T < (w - x).val) ∧
      configLen T + Nat.jacobsthal 30 < 30 ∧
      (kappa T (unitSet 30) : ℤ) =
        ∑ X ∈ (configCompl T).powerset, (-1 : ℤ) ^ X.card * (nu (T ∪ X) (unitSet 30) : ℤ) := by
  dsimp only
  set T : Finset (ZMod 30) := {0, 6}
  have hT : IsConfiguration T := by
    rw [isConfiguration_iff]
    decide
  have hcard : T.card = 2 := by decide
  have hlen6 : configLen T = 6 := by
    rw [configLen_def]
    decide
  have hcompl : (configCompl T).Nonempty := by
    refine ⟨1, ?_⟩
    rw [mem_configCompl_iff, hlen6]
    decide
  have hL : configLen T + Nat.jacobsthal 30 < 30 := by
    rw [hlen6, Nat.jacobsthal_thirty]
    omega
  have harc : ∀ x ∈ consecCore T (unitSet 30), ∃ w ∈ unitSet 30, configLen T < (w - x).val :=
    fun x _ ↦ exists_unit_in_complementary_arc_of_jacobsthal hL x
  exact ⟨by omega, hT, hcard, hcompl, harc, hL,
    kappa_unitSet_eq_alternating_sum_of_jacobsthal hT hL⟩

end

end Papers.arxiv_2311_06873
