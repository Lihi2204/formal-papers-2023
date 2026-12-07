module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Stern, "On the Number of Distinct
   Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed Size", arXiv:2303.06717,
   https://arxiv.org/abs/2303.06717v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06717.Segments

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

/-!
# Segment and Rift Size Invariants

Formalization of the base shift progression $B^*(k_s, k_r)$ and Lemma
(Pedersen–Wang / Bodini–Rivals) from Section 3 of Jesse Stern, *On the Number of Distinct Tilings
of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed Size* (`arXiv:2303.06717`).

## Main declarations

- `baseShiftSet`, `isValidTiling_interval_baseShiftSet`: $B^*(k_s, k_r) =
  \{0, k_s, \dots, (k_r / k_s) k_s\}$ tiles $[k_s + k_r]$ with $[k_s]$ whenever $k_s \mid k_r$.
- `filter_snd_le_eq_baseShiftSet`: for $k_r > 0$, $k_s \mid k_r$ and
  $B \cap [0, k_s + k_r] = B^*(k_s, k_r)$.
- `maximal_Icc_card_eq_firstSegSize`, `Icc_subset_of_mem_and_prev_notMem`: every maximal
  contiguous interval in $A$ has exact length $k_s$.
- `lemma_segmentRiftSize`: Lemma  — every nonempty segment $s_i$ has
  cardinality $k_s$, and every rift $r_i$ has cardinality divisible by $k_s$.

## Source correspondence

Compiled `main.tex` (`arXiv:2303.06717`):
-  (L200–202): `lemma_segmentRiftSize`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06717

open scoped Pointwise

/-! ### 1. Basic Extraction and Maximal Contiguous Intervals -/

/-- Convenience extractor collecting the basic invariants of $(A, B) \in \mathcal{T}(\alpha, [n])$.
-/
lemma mem_tilings_interval_props {α n : ℕ} {A B : Finset ℤ}
    (h : (A, B) ∈ tilings α (interval n)) :
    0 < α ∧ IsValidTiling A B (interval n) ∧ IsCanonical B ∧ A.card = α ∧
      A ⊆ interval n ∧ (1 : ℤ) ∈ A ∧ 0 < firstSegSize A n := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · simp at h
  · obtain ⟨hT, hcan, hcard⟩ := (mem_tilings hα).mp h
    have hsub := subset_of_mem_tilings h
    have h1 := one_mem_fst_of_mem_tilings_interval h
    exact ⟨hα, hT, hcan, hcard, hsub, h1, firstSegSize_pos (n := n) h1⟩

/-- Every element $a$ of a subset $A \subseteq [n]$ lies in a unique maximal contiguous interval
$[u, v] \subseteq A$ (with $u - 1 \notin A$ and $v + 1 \notin A$). -/
theorem exists_maximal_Icc_of_mem {A : Finset ℤ} {n : ℕ} (hsub : A ⊆ interval n)
    {a : ℤ} (ha : a ∈ A) :
    ∃ u v : ℤ, u ≤ a ∧ a ≤ v ∧ Finset.Icc u v ⊆ A ∧ u - 1 ∉ A ∧ v + 1 ∉ A := by
  have haI := mem_interval.mp (hsub ha)
  have hleft_ne : ((Finset.Icc (1 : ℤ) a).filter fun z ↦ Finset.Icc z a ⊆ A).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨haI.1, le_rfl⟩, fun z hz ↦ by
      rw [Finset.mem_Icc] at hz
      have hza : z = a := by omega
      rwa [hza]⟩⟩
  set u := ((Finset.Icc (1 : ℤ) a).filter fun z ↦ Finset.Icc z a ⊆ A).min' hleft_ne
  have hu_mem := Finset.mem_filter.mp (Finset.min'_mem _ hleft_ne)
  have hright_ne : ((Finset.Icc a (n : ℤ)).filter fun z ↦ Finset.Icc a z ⊆ A).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, haI.2⟩, fun z hz ↦ by
      rw [Finset.mem_Icc] at hz
      have hza : z = a := by omega
      rwa [hza]⟩⟩
  set v := ((Finset.Icc a (n : ℤ)).filter fun z ↦ Finset.Icc a z ⊆ A).max' hright_ne
  have hv_mem := Finset.mem_filter.mp (Finset.max'_mem _ hright_ne)
  have hu_le : u ≤ a := (Finset.mem_Icc.mp hu_mem.1).2
  have ha_le : a ≤ v := (Finset.mem_Icc.mp hv_mem.1).1
  refine ⟨u, v, hu_le, ha_le, ?_, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_Icc] at hz
    rcases le_total z a with hza | haz
    · exact hu_mem.2 (Finset.mem_Icc.mpr ⟨hz.1, hza⟩)
    · exact hv_mem.2 (Finset.mem_Icc.mpr ⟨haz, hz.2⟩)
  · intro hu1A
    have hu1_ge : 1 ≤ u - 1 := (mem_interval.mp (hsub hu1A)).1
    have hsub' : Finset.Icc (u - 1) a ⊆ A := fun z hz ↦ by
      rw [Finset.mem_Icc] at hz
      rcases eq_or_lt_of_le hz.1 with rfl | hgt
      · exact hu1A
      · exact hu_mem.2 (Finset.mem_Icc.mpr ⟨by omega, hz.2⟩)
    have hmin : u ≤ u - 1 := Finset.min'_le _ (u - 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1_ge, by omega⟩, hsub'⟩)
    omega
  · intro hv1A
    have hv1_le : v + 1 ≤ n := (mem_interval.mp (hsub hv1A)).2
    have hsub' : Finset.Icc a (v + 1) ⊆ A := fun z hz ↦ by
      rw [Finset.mem_Icc] at hz
      rcases eq_or_lt_of_le hz.2 with rfl | hlt
      · exact hv1A
      · exact hv_mem.2 (Finset.mem_Icc.mpr ⟨hz.1, by omega⟩)
    have hmax : v + 1 ≤ v := Finset.le_max' _ (v + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hv1_le⟩, hsub'⟩)
    omega

/-! ### 2. Base Shift Progression $B^*(k_s, k_r)$ -/

/-- The arithmetic progression $B^*(k_s, k_r) = \{0, k_s, 2 k_s, \dots, (k_r / k_s) k_s\}$
that tiles $[k_s + k_r]$ together with $[k_s]$ when $k_s \mid k_r$. -/
def baseShiftSet (ks kr : ℕ) : Finset ℤ :=
  (Finset.range (kr / ks + 1)).image fun j : ℕ ↦ (j : ℤ) * (ks : ℤ)

lemma baseShiftSet_def (ks kr : ℕ) :
    baseShiftSet ks kr =
      (Finset.range (kr / ks + 1)).image fun j : ℕ ↦ (j : ℤ) * (ks : ℤ) := by
  unfold baseShiftSet; rfl

lemma mem_baseShiftSet {ks kr : ℕ} {b : ℤ} :
    b ∈ baseShiftSet ks kr ↔ ∃ j : ℕ, j ≤ kr / ks ∧ (j : ℤ) * (ks : ℤ) = b := by
  simp only [baseShiftSet, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

lemma zero_mem_baseShiftSet (ks kr : ℕ) : (0 : ℤ) ∈ baseShiftSet ks kr :=
  mem_baseShiftSet.mpr ⟨0, Nat.zero_le _, by simp⟩

lemma baseShiftSet_bounds {ks kr : ℕ} (hdvd : ks ∣ kr) {r : ℤ}
    (hr : r ∈ baseShiftSet ks kr) : 0 ≤ r ∧ r ≤ (kr : ℤ) := by
  obtain ⟨j, hj, rfl⟩ := mem_baseShiftSet.mp hr
  have h1 : j * ks ≤ (kr / ks) * ks := Nat.mul_le_mul_right ks hj
  rw [Nat.div_mul_cancel hdvd] at h1
  exact ⟨by positivity, by exact_mod_cast h1⟩

lemma card_baseShiftSet {ks : ℕ} (hks : 0 < ks) (kr : ℕ) :
    (baseShiftSet ks kr).card = kr / ks + 1 := by
  rw [baseShiftSet, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro i j hij
    have : (i : ℤ) = (j : ℤ) := mul_right_cancel₀ (by positivity) hij
    exact Int.ofNat.inj this

/-- $[k_s]$ and $B^*(k_s, k_r)$ form a valid translational tiling of $[k_s + k_r]$ whenever
$k_s > 0$ and $k_s \mid k_r$. -/
theorem isValidTiling_interval_baseShiftSet {ks kr : ℕ} (hks : 0 < ks) (hdvd : ks ∣ kr) :
    IsValidTiling (interval ks) (baseShiftSet ks kr) (interval (ks + kr)) := by
  have hmul : (kr / ks + 1) * ks = ks + kr := by
    rw [add_mul, one_mul, Nat.div_mul_cancel hdvd]
    omega
  rw [isValidTiling_iff]
  refine ⟨?_, ?_⟩
  · ext x
    rw [Finset.mem_add, mem_interval]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨ha1, haks⟩ := mem_interval.mp ha
      obtain ⟨hb0, hbkr⟩ := baseShiftSet_bounds hdvd hb
      omega
    · rintro ⟨hx1, hxhi⟩
      set q : ℕ := (x - 1).toNat / ks
      set r : ℕ := (x - 1).toNat % ks
      have hdiv : q * ks + r = (x - 1).toNat := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod (x - 1).toNat ks
      have hr_lt : r < ks := Nat.mod_lt _ hks
      have hq_le : q ≤ kr / ks := by
        have hlt : q * ks < (kr / ks + 1) * ks := by omega
        have : q < kr / ks + 1 := Nat.lt_of_mul_lt_mul_right hlt
        omega
      refine ⟨(r : ℤ) + 1, mem_interval.mpr ⟨by omega, by omega⟩,
        (q : ℤ) * ks, mem_baseShiftSet.mpr ⟨q, hq_le, rfl⟩, ?_⟩
      omega
  · rw [card_interval, card_interval, card_baseShiftSet hks, mul_comm, hmul]

/-- Any positive element of $B$ in a canonical tiling of $[n]$ is at least $k_s$. -/
lemma firstSegSize_le_of_mem_snd {α n : ℕ} {A B : Finset ℤ}
    (h : (A, B) ∈ tilings α (interval n)) {b : ℤ} (hb : b ∈ B) (hbpos : 0 < b) :
    (firstSegSize A n : ℤ) ≤ b := by
  obtain ⟨_, hT, hcan, _, hsub, h1, _⟩ := mem_tilings_interval_props h
  by_contra hlt
  push Not at hlt
  have hb1A : b + 1 ∈ A := firstSegment_subset A n
    (by rw [firstSegment_eq_interval hsub h1, mem_interval]; omega)
  have heq := hT.add_injOn hb1A hcan.zero_mem h1 hb (by omega)
  omega

/-- When $k_r > 0$, the elements of $B$ at most $k_s + k_r$ are precisely $B^*(k_s, k_r)$,
and in particular $k_s \mid k_r$. -/
theorem filter_snd_le_eq_baseShiftSet {α n : ℕ} {A B : Finset ℤ}
    (h : (A, B) ∈ tilings α (interval n)) (hkr : 0 < firstRiftSize A n) :
    firstSegSize A n ∣ firstRiftSize A n ∧
      B.filter (fun b ↦ b ≤ ((firstSegSize A n + firstRiftSize A n : ℕ) : ℤ)) =
        baseShiftSet (firstSegSize A n) (firstRiftSize A n) := by
  obtain ⟨_, hT, hcan, _, hsub, h1, hks⟩ := mem_tilings_interval_props h
  set ks := firstSegSize A n
  set kr := firstRiftSize A n
  have hnext : (ks : ℤ) + (kr : ℤ) + 1 ∈ A :=
    firstSegSize_add_firstRiftSize_add_one_mem hsub h1 hkr
  have hno_gap : ∀ b ∈ B, b ≤ ((ks + kr : ℕ) : ℤ) → b ≤ (kr : ℤ) := by
    intro b hb hle
    by_contra hgt
    push Not at hgt
    have ha' : (ks : ℤ) + (kr : ℤ) + 1 - b ∈ A := firstSegment_subset A n
      (by rw [firstSegment_eq_interval hsub h1, mem_interval]; omega)
    have heq := hT.add_injOn ha' hb hnext hcan.zero_mem (by omega)
    omega
  set Blo := B.filter (fun b ↦ b ≤ ((ks + kr : ℕ) : ℤ))
  have hBlo_tiling : IsValidTiling (interval ks) Blo (interval (ks + kr)) := by
    rw [isValidTiling_iff_add_subset_and_injOn]
    refine ⟨?_, ?_⟩
    · ext x
      rw [Finset.mem_add, mem_interval]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        obtain ⟨ha1, haks⟩ := mem_interval.mp ha
        obtain ⟨hbB, hble⟩ := Finset.mem_filter.mp hb
        have hb0 := hcan.nonneg hbB
        have hbkr := hno_gap b hbB hble
        omega
      · rintro ⟨hx1, hxhi⟩
        have hxI : x ∈ interval n := by
          have hle := (mem_interval.mp (hsub hnext)).2
          exact mem_interval.mpr ⟨hx1, by omega⟩
        rw [← hT.add_eq] at hxI
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hxI
        have ha1 : 1 ≤ a := (mem_interval.mp (hsub ha)).1
        have hb0 : 0 ≤ b := hcan.nonneg hb
        have ha_le_ks : a ≤ (ks : ℤ) := by
          by_contra hgt
          push Not at hgt
          have ha_fr : a ∈ firstRift A n := by
            rw [firstRift_eq_Icc hsub h1, Finset.mem_Icc]
            omega
          exact (Finset.mem_sdiff.mp (firstRift_subset A n ha_fr)).2 ha
        exact ⟨a, mem_interval.mpr ⟨ha1, ha_le_ks⟩,
          b, Finset.mem_filter.mpr ⟨hb, by omega⟩, hab⟩
    · intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq
      have ha₁A : a₁ ∈ A := firstSegment_subset A n ((firstSegment_eq_interval hsub h1).symm ▸ ha₁)
      have ha₂A : a₂ ∈ A := firstSegment_subset A n ((firstSegment_eq_interval hsub h1).symm ▸ ha₂)
      exact hT.add_injOn ha₁A (Finset.mem_filter.mp hb₁).1 ha₂A (Finset.mem_filter.mp hb₂).1 heq
  have hdvd_sum : ks ∣ ks + kr := by
    have hcard := hBlo_tiling.card_dvd
    rwa [card_interval, card_interval] at hcard
  have hdvd : ks ∣ kr := (Nat.dvd_add_right (dvd_refl ks)).mp hdvd_sum
  have hBlo_eq : Blo = baseShiftSet ks kr :=
    hBlo_tiling.right_unique_int (interval_nonempty hks)
      (isValidTiling_interval_baseShiftSet hks hdvd)
  exact ⟨hdvd, hBlo_eq⟩

/-- When $k_r > 0$, we have $B^*(k_s, k_r) \subseteq B$. -/
lemma baseShiftSet_subset_snd {α n : ℕ} {A B : Finset ℤ}
    (h : (A, B) ∈ tilings α (interval n)) (hkr : 0 < firstRiftSize A n) :
    baseShiftSet (firstSegSize A n) (firstRiftSize A n) ⊆ B := by
  have hfilt := (filter_snd_le_eq_baseShiftSet h hkr).2
  rw [← hfilt]
  exact Finset.filter_subset _ _

/-! ### 3. Segment and Rift Size Theorem -/

/-- Every maximal contiguous interval $[lo, hi] \subseteq A$ in a canonical tiling of $[n]$ has
exact length $k_s$. -/
theorem maximal_Icc_card_eq_firstSegSize {α n : ℕ} {A B : Finset ℤ}
    (h : (A, B) ∈ tilings α (interval n)) :
    ∀ lo hi : ℤ, lo ≤ hi → Finset.Icc lo hi ⊆ A → lo - 1 ∉ A → hi + 1 ∉ A →
      (Finset.Icc lo hi).card = firstSegSize A n := by
  obtain ⟨_, hT, hcan, _, hsub, h1, hks⟩ := mem_tilings_interval_props h
  set ks := firstSegSize A n
  set kr := firstRiftSize A n
  by_cases hkr0 : kr = 0
  · intro lo hi hle hIcc hlo1 hhi1
    have hA_eq : A = interval ks := by
      have hcard := (firstRiftSize_eq_zero_iff hsub h1).mp hkr0
      rw [firstSegSize_def] at hcard
      have heq := Finset.eq_of_subset_of_card_le (firstSegment_subset A n) hcard.ge
      rw [← heq, firstSegment_eq_interval hsub h1]
    have hlo_ge : 1 ≤ lo := (mem_interval.mp (hsub (hIcc (Finset.left_mem_Icc.mpr hle)))).1
    have hhi_le : hi ≤ ks := (mem_interval.mp (hA_eq ▸ hIcc (Finset.right_mem_Icc.mpr hle))).2
    have hlo_eq : lo = 1 := by
      by_contra hne
      exact hlo1 (by rw [hA_eq, mem_interval]; omega)
    have hhi_eq : hi = ks := by
      by_contra hne
      exact hhi1 (by rw [hA_eq, mem_interval]; omega)
    rw [hlo_eq, hhi_eq, Int.card_Icc]
    omega
  · have hkr_pos : 0 < kr := Nat.pos_of_ne_zero hkr0
    have hdvd : ks ∣ kr := (filter_snd_le_eq_baseShiftSet h hkr_pos).1
    have hBstar : baseShiftSet ks kr ⊆ B := baseShiftSet_subset_snd h hkr_pos
    have hks_memB : (ks : ℤ) ∈ B := hBstar (mem_baseShiftSet.mpr
      ⟨1, Nat.div_pos (Nat.le_of_dvd hkr_pos hdvd) hks, by simp⟩)
    suffices hmain : ∀ m : ℕ, ∀ lo hi : ℤ, lo.toNat = m →
        lo ≤ hi → Finset.Icc lo hi ⊆ A → lo - 1 ∉ A → hi + 1 ∉ A →
        (Finset.Icc lo hi).card = ks by
      intro lo hi hle hIcc hlo1 hhi1
      exact hmain lo.toNat lo hi rfl hle hIcc hlo1 hhi1
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro lo hi hm hle hIcc hlo1 hhi1
      have hlo_mem : lo ∈ A := hIcc (Finset.left_mem_Icc.mpr hle)
      have hhi_mem : hi ∈ A := hIcc (Finset.right_mem_Icc.mpr hle)
      have hlo1_ge : 1 ≤ lo := (mem_interval.mp (hsub hlo_mem)).1
      have hcard_le : (Finset.Icc lo hi).card ≤ ks := by
        by_contra hgt
        push Not at hgt
        have hloks : lo + (ks : ℤ) ∈ Finset.Icc lo hi := by
          rw [Int.card_Icc] at hgt; rw [Finset.mem_Icc]; omega
        have heq := hT.add_injOn (hIcc hloks) hcan.zero_mem hlo_mem hks_memB (by omega)
        omega
      by_contra hne
      have hcard_lt : (Finset.Icc lo hi).card < ks := Nat.lt_of_le_of_ne hcard_le hne
      have hhi_lt : hi - lo + 1 < ks := by rw [Int.card_Icc] at hcard_lt; omega
      have hhi1_I : hi + 1 ∈ interval n := by
        have hle_n := (mem_interval.mp (hT.add_mem hhi_mem hks_memB)).2
        exact mem_interval.mpr ⟨by omega, by omega⟩
      rw [← hT.add_eq] at hhi1_I
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hhi1_I
      have hbpos : 0 < b := by
        rcases eq_or_lt_of_le (hcan.nonneg hb) with rfl | hpos
        · rw [add_zero] at hab
          exact absurd (hab ▸ ha) hhi1
        · exact hpos
      have hb_ge : (ks : ℤ) ≤ b := firstSegSize_le_of_mem_snd h hb hbpos
      have ha_lt_lo : a < lo := by omega
      obtain ⟨u, v, hu_le_a, ha_le_v, huv_sub, hu1, hv1⟩ := exists_maximal_Icc_of_mem hsub ha
      have hu_ge1 : 1 ≤ u := (mem_interval.mp (hsub (huv_sub (Finset.left_mem_Icc.mpr
        (le_trans hu_le_a ha_le_v))))).1
      have huv_card : (Finset.Icc u v).card = ks :=
        ih u.toNat (by omega) u v rfl (le_trans hu_le_a ha_le_v) huv_sub hu1 hv1
      have hv_eq : v - u + 1 = ks := by rw [Int.card_Icc] at huv_card; omega
      have hv_lt_lo : v < lo := by
        by_contra hge
        push Not at hge
        exact hlo1 (huv_sub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      by_cases hub : u + b ≤ hi
      · have ha' : hi - b ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have heq := hT.add_injOn (huv_sub ha') hb hhi_mem hcan.zero_mem (by omega)
        omega
      · have ha'' : lo + (ks : ℤ) - b ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have heq := hT.add_injOn (huv_sub ha'') hb hlo_mem hks_memB (by omega)
        have := (Finset.mem_Icc.mp ha'').2
        omega

/-- Any element $lo \in A$ with $lo - 1 \notin A$ starts a contiguous segment
$[lo, lo + k_s - 1] \subseteq A$. -/
lemma Icc_subset_of_mem_and_prev_notMem {α n : ℕ} {A B : Finset ℤ}
    (h : (A, B) ∈ tilings α (interval n)) {lo : ℤ} (hlo : lo ∈ A) (hprev : lo - 1 ∉ A) :
    Finset.Icc lo (lo + (firstSegSize A n : ℤ) - 1) ⊆ A := by
  have hsub := subset_of_mem_tilings h
  obtain ⟨u, v, hu_le, hle_v, huv_sub, hu1, hv1⟩ := exists_maximal_Icc_of_mem hsub hlo
  have hu_eq : u = lo := by
    by_contra hne
    exact hprev (huv_sub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  subst hu_eq
  have hcard := maximal_Icc_card_eq_firstSegSize h u v hle_v huv_sub hu1 hv1
  rw [Int.card_Icc] at hcard
  have hv_eq : v = u + (firstSegSize A n : ℤ) - 1 := by omega
  exact hv_eq ▸ huv_sub

/-- Lemma: for any canonical tiling $(A, B) \in \mathcal{T}(\alpha,
[n])$, every nonempty segment $s_i$ has cardinality $k_s$ and every rift $r_i$ has cardinality
divisible by $k_s$. -/
theorem lemma_segmentRiftSize {α n : ℕ} {A B : Finset ℤ}
    (h : (A, B) ∈ tilings α (interval n)) :
    (∀ i : ℕ, (segment A n i).Nonempty → (segment A n i).card = firstSegSize A n) ∧
      (∀ i : ℕ, firstSegSize A n ∣ (rift A n i).card) := by
  obtain ⟨_, hT, hcan, _, hsub, h1, _⟩ := mem_tilings_interval_props h
  set ks := firstSegSize A n
  constructor
  · intro i hne
    obtain ⟨lo, hi, hle, hseg, hlo1, hhi1⟩ := segment_is_maximal_Icc hsub h1 hne
    rw [hseg]
    exact maximal_Icc_card_eq_firstSegSize h lo hi hle
      (hseg ▸ segment_subset A n i) hlo1 hhi1
  · intro i
    by_cases hr : (rift A n i).Nonempty
    · obtain ⟨lo, hi, _, hrift, hlo1A, hhi1A⟩ := rift_is_maximal_Icc hsub h1 hr
      rw [hrift]
      have hdisjA : ∀ z ∈ Finset.Icc lo hi, z ∉ A := fun z hz ↦
        (Finset.mem_sdiff.mp (rift_subset A n i (hrift.symm ▸ hz))).2
      have hIcc_sub : Finset.Icc lo hi ⊆ interval n := fun z hz ↦
        (Finset.mem_sdiff.mp (rift_subset A n i (hrift.symm ▸ hz))).1
      classical
      let leftEnd : ℤ → ℤ := fun a ↦
        if hne : ((Finset.Icc (1 : ℤ) a).filter fun z ↦ Finset.Icc z a ⊆ A).Nonempty then
          ((Finset.Icc (1 : ℤ) a).filter fun z ↦ Finset.Icc z a ⊆ A).min' hne
        else a
      have hleftEnd_spec : ∀ a ∈ A, ∃ v : ℤ,
          leftEnd a ≤ a ∧ a ≤ v ∧ Finset.Icc (leftEnd a) v ⊆ A ∧
            leftEnd a - 1 ∉ A ∧ v + 1 ∉ A ∧ (Finset.Icc (leftEnd a) v).card = ks := by
        intro a ha
        obtain ⟨u, v, hu_le, ha_le, huv_sub, hu1, hv1⟩ := exists_maximal_Icc_of_mem hsub ha
        have hne_a : ((Finset.Icc (1 : ℤ) a).filter fun z ↦ Finset.Icc z a ⊆ A).Nonempty :=
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(mem_interval.mp (hsub ha)).1, le_rfl⟩,
            fun z hz ↦ by
              rw [Finset.mem_Icc] at hz
              have hza : z = a := by omega
              rwa [hza]⟩⟩
        have hu_eq : leftEnd a = u := by
          simp only [leftEnd, dite_eq_left hne_a]
          apply le_antisymm
          · apply Finset.min'_le
            have hu1_ge : 1 ≤ u := (mem_interval.mp (hsub (huv_sub (Finset.left_mem_Icc.mpr
              (le_trans hu_le ha_le))))).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1_ge, hu_le⟩,
              fun z hz ↦ huv_sub (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hz).1,
                le_trans (Finset.mem_Icc.mp hz).2 ha_le⟩)⟩
          · by_contra hlt
            push Not at hlt
            have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne_a)
            exact hu1 (hmin_mem.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        rw [hu_eq]
        exact ⟨v, hu_le, ha_le, huv_sub, hu1, hv1,
          maximal_Icc_card_eq_firstSegSize h u v (le_trans hu_le ha_le) huv_sub hu1 hv1⟩
      let tag : ℤ → ℤ × ℤ := fun z ↦
        if hz : z ∈ interval n then
          let p := (hT.existsUnique_add hz).choose
          (leftEnd p.1, p.2)
        else (0, 0)
      have hcard_fiber : ∀ t ∈ (Finset.Icc lo hi).image tag,
          ((Finset.Icc lo hi).filter fun z ↦ tag z = t).card = ks := by
        intro t ht
        obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp ht
        have hz₀I : z₀ ∈ interval n := hIcc_sub hz₀
        set p₀ := (hT.existsUnique_add hz₀I).choose
        have hp₀ : p₀.1 ∈ A ∧ p₀.2 ∈ B ∧ p₀.1 + p₀.2 = z₀ :=
          (hT.existsUnique_add hz₀I).choose_spec.1
        have htag_z₀ : tag z₀ = (leftEnd p₀.1, p₀.2) := by
          simp only [tag, dite_eq_left hz₀I]
          rfl
        set u := leftEnd p₀.1
        obtain ⟨v, hu_le, hv_ge, huv_sub, hu1, hv1, huv_card⟩ := hleftEnd_spec p₀.1 hp₀.1
        have hbpos : p₀.2 ≠ 0 := fun hb0 ↦
          hdisjA z₀ hz₀ (by rw [← hp₀.2.2, hb0, add_zero]; exact hp₀.1)
        have hlo_le : lo ≤ u + p₀.2 := by
          by_contra hlt
          push Not at hlt
          have hz₀_lo := (Finset.mem_Icc.mp hz₀).1
          have ha' : lo - 1 - p₀.2 ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact hbpos (hT.add_injOn (huv_sub ha') hp₀.2.1 hlo1A hcan.zero_mem (by omega)).2
        have hhi_ge : v + p₀.2 ≤ hi := by
          by_contra hgt
          push Not at hgt
          have hz₀_hi := (Finset.mem_Icc.mp hz₀).2
          have ha' : hi + 1 - p₀.2 ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact hbpos (hT.add_injOn (huv_sub ha') hp₀.2.1 hhi1A hcan.zero_mem (by omega)).2
        have hfiber_eq : (Finset.Icc lo hi).filter (fun z ↦ tag z = tag z₀) =
            Finset.Icc (u + p₀.2) (v + p₀.2) := by
          ext z
          rw [Finset.mem_filter, htag_z₀]
          constructor
          · rintro ⟨hz, htz⟩
            have hzI : z ∈ interval n := hIcc_sub hz
            set pz := (hT.existsUnique_add hzI).choose
            have hpz : pz.1 ∈ A ∧ pz.2 ∈ B ∧ pz.1 + pz.2 = z :=
              (hT.existsUnique_add hzI).choose_spec.1
            have htz' : (leftEnd pz.1, pz.2) = (u, p₀.2) := by
              rw [← htz]
              simp only [tag, dite_eq_left hzI]
              rfl
            have hle_eq : leftEnd pz.1 = u := (Prod.mk.inj htz').1
            have hb_eq : pz.2 = p₀.2 := (Prod.mk.inj htz').2
            obtain ⟨vz, huz_le, hvz_ge, huvz_sub, _, _, _⟩ := hleftEnd_spec pz.1 hpz.1
            rw [hle_eq] at huz_le huvz_sub
            have hpz_le_v : pz.1 ≤ v := by
              by_contra hgt
              push Not at hgt
              exact hv1 (huvz_sub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            rw [Finset.mem_Icc]
            omega
          · intro hz_uv
            obtain ⟨hloz, hhiz⟩ := Finset.mem_Icc.mp hz_uv
            have hz_mem : z ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hzI : z ∈ interval n := hIcc_sub hz_mem
            refine ⟨hz_mem, ?_⟩
            have ha_mem : z - p₀.2 ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hpair : (hT.existsUnique_add hzI).choose = (z - p₀.2, p₀.2) :=
              ((hT.existsUnique_add hzI).choose_spec.2 (z - p₀.2, p₀.2)
                ⟨huv_sub ha_mem, hp₀.2.1, by omega⟩).symm
            obtain ⟨vz, huz_le, hvz_ge, huvz_sub, huz1, _, _⟩ :=
              hleftEnd_spec (z - p₀.2) (huv_sub ha_mem)
            have hleft_eq : leftEnd (z - p₀.2) = u := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hu1 (huvz_sub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
              · exact huz1 (huv_sub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
            simp only [tag, dite_eq_left hzI, hpair, hleft_eq]
        rw [hfiber_eq, Int.card_Icc]
        rw [Int.card_Icc] at huv_card
        omega
      have hsum := Finset.card_eq_sum_card_fiberwise (f := tag)
        (s := Finset.Icc lo hi) (t := (Finset.Icc lo hi).image tag)
        (fun z hz ↦ Finset.mem_image_of_mem tag hz)
      rw [hsum, Finset.sum_const_nat hcard_fiber]
      exact dvd_mul_left ks _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hr, Finset.card_empty]
      exact dvd_zero _

end Papers.arxiv_2303_06717
