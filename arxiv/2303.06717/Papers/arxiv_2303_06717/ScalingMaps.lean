module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Stern, "On the Number of Distinct
   Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed Size", arXiv:2303.06717,
   https://arxiv.org/abs/2303.06717v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06717.Enumeration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scaling Maps `scaleA` ($f_2$) and `scaleB` ($f_1$)

This module formalizes the two scaling maps from the proof of Lemma  (and
reused in Lemma ) of Stern (arXiv:2303.06717):

- `scaleA` ($f_2$) and `scaleB` ($f_1$), their injectivity, validity on `tilings`, and exact
  formulas for `firstSegSize` and `firstRiftSize` of their images.
- `exists_preimage_scaleA`, `card_filter_dvd_firstSegSize`, and
  `card_filter_dvd_firstSegSize_swap`: exact image characterizations on $\mathcal{T}(\alpha, [n])$.
- `firstSegSize_swap_eq_one_of_one_lt` and `one_lt_firstSegSize_or_swap`: mutual exclusion and
  coverage of $\{k_s(A) > 1\}$ and $\{k_s(B + \{1\}) > 1\}$ for $n \ge 2$.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2303_06717

/-! ### 1. Definitions, Membership, and Injectivity -/

/-- The tile-scaling map $f_2$ from : replaces each point $m \in A_0$ by the
$v$-element block $[(m-1)v + 1, mv]$ and scales $B_0$ by $v$. -/
def scaleA (v : ℕ) (p : Finset ℤ × Finset ℤ) : Finset ℤ × Finset ℤ :=
  (p.1.biUnion fun m ↦ Finset.Icc ((m - 1) * (v : ℤ) + 1) (m * (v : ℤ)),
   p.2.image fun b ↦ b * (v : ℤ))

/-- The dual shift-scaling map $f_1$ from , defined by conjugating `scaleA`
by `abSwapMap`. -/
def scaleB (v : ℕ) (p : Finset ℤ × Finset ℤ) : Finset ℤ × Finset ℤ :=
  abSwapMap (scaleA v (abSwapMap p))

lemma scaleA_def (v : ℕ) (p : Finset ℤ × Finset ℤ) :
    scaleA v p =
      (p.1.biUnion fun m ↦ Finset.Icc ((m - 1) * (v : ℤ) + 1) (m * (v : ℤ)),
       p.2.image fun b ↦ b * (v : ℤ)) := by
  unfold scaleA; rfl

lemma scaleB_def (v : ℕ) (p : Finset ℤ × Finset ℤ) :
    scaleB v p = abSwapMap (scaleA v (abSwapMap p)) := by
  unfold scaleB; rfl

lemma mem_scaleA_fst {v : ℕ} {p : Finset ℤ × Finset ℤ} {x : ℤ} :
    x ∈ (scaleA v p).1 ↔
      ∃ m ∈ p.1, (m - 1) * (v : ℤ) + 1 ≤ x ∧ x ≤ m * (v : ℤ) := by
  simp only [scaleA, Finset.mem_biUnion, Finset.mem_Icc]

lemma mem_scaleA_snd {v : ℕ} {p : Finset ℤ × Finset ℤ} {y : ℤ} :
    y ∈ (scaleA v p).2 ↔ ∃ b ∈ p.2, b * (v : ℤ) = y := by
  simp only [scaleA, Finset.mem_image]

lemma mem_scaleB_fst {v : ℕ} {p : Finset ℤ × Finset ℤ} {x : ℤ} :
    x ∈ (scaleB v p).1 ↔ ∃ a ∈ p.1, (a - 1) * (v : ℤ) + 1 = x := by
  simp only [scaleB, abSwapMap_def, scaleA, Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, _, rfl, rfl⟩, rfl⟩, _, rfl, rfl⟩
    exact ⟨a, ha, by ring⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(a + -1) * (v : ℤ), ⟨a + -1, ⟨a, ha, -1, rfl, rfl⟩, rfl⟩, 1, rfl, by ring⟩

lemma mem_scaleB_snd {v : ℕ} {p : Finset ℤ × Finset ℤ} {y : ℤ} :
    y ∈ (scaleB v p).2 ↔
      ∃ b ∈ p.2, b * (v : ℤ) ≤ y ∧ y ≤ b * (v : ℤ) + (v : ℤ) - 1 := by
  simp only [scaleB, abSwapMap_def, scaleA, Finset.mem_add, Finset.mem_singleton,
    Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨z, ⟨m, ⟨b, hb, _, rfl, rfl⟩, hlo, hhi⟩, _, rfl, rfl⟩
    exact ⟨b, hb, by linarith, by linarith⟩
  · rintro ⟨b, hb, hlo, hhi⟩
    refine ⟨y + 1, ⟨b + 1, ⟨b, hb, 1, rfl, rfl⟩, by linarith, by linarith⟩, -1, rfl, by ring⟩

lemma mul_mem_scaleA_fst_iff {v : ℕ} (hv : 0 < v) {p : Finset ℤ × Finset ℤ} {m : ℤ} :
    m * (v : ℤ) ∈ (scaleA v p).1 ↔ m ∈ p.1 := by
  rw [mem_scaleA_fst]
  have hvz : (0 : ℤ) < (v : ℤ) := Nat.cast_pos.mpr hv
  constructor
  · rintro ⟨m', hm', hlo, hhi⟩
    have h1 : m' - 1 < m := by nlinarith
    have h2 : m ≤ m' := by nlinarith
    have heq : m = m' := by omega
    rwa [heq]
  · intro hm
    exact ⟨m, hm, by nlinarith, le_rfl⟩

theorem scaleA_injective {v : ℕ} (hv : 0 < v) : Function.Injective (scaleA v) := by
  rintro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ h
  have h1 : (scaleA v (A₁, B₁)).1 = (scaleA v (A₂, B₂)).1 := congrArg Prod.fst h
  have h2 : (scaleA v (A₁, B₁)).2 = (scaleA v (A₂, B₂)).2 := congrArg Prod.snd h
  have hv_ne : v ≠ 0 := Nat.ne_of_gt hv
  refine Prod.ext ?_ ?_
  · ext m
    rw [← mul_mem_scaleA_fst_iff hv (p := (A₁, B₁)), h1,
      mul_mem_scaleA_fst_iff hv (p := (A₂, B₂))]
  · ext b
    have hiff : b * (v : ℤ) ∈ (scaleA v (A₁, B₁)).2 ↔ b * (v : ℤ) ∈ (scaleA v (A₂, B₂)).2 := by
      rw [h2]
    simpa [mem_scaleA_snd, hv_ne] using hiff

theorem scaleB_injective {v : ℕ} (hv : 0 < v) : Function.Injective (scaleB v) := by
  intro p₁ p₂ h
  have h1 := congrArg abSwapMap h
  simp only [scaleB, abSwapMap_involutive] at h1
  have h2 := scaleA_injective hv h1
  have h3 := congrArg abSwapMap h2
  simpa only [abSwapMap_involutive] using h3

lemma card_scaleA_fst {v : ℕ} (hv : 0 < v) (p : Finset ℤ × Finset ℤ) :
    (scaleA v p).1.card = p.1.card * v := by
  have hvz : (0 : ℤ) < (v : ℤ) := Nat.cast_pos.mpr hv
  have hdisj : Set.PairwiseDisjoint (p.1 : Set ℤ)
      (fun m ↦ Finset.Icc ((m - 1) * (v : ℤ) + 1) (m * (v : ℤ))) := by
    intro m₁ _ m₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : m₁ ≤ m₂ - 1 := by omega
      nlinarith
    · have : m₂ ≤ m₁ - 1 := by omega
      nlinarith
  rw [scaleA, Finset.card_biUnion hdisj]
  have hcard : ∀ m ∈ p.1, (Finset.Icc ((m - 1) * (v : ℤ) + 1) (m * (v : ℤ))).card = v := by
    intro m _
    rw [Int.card_Icc]
    have hsub : m * (v : ℤ) + 1 - ((m - 1) * (v : ℤ) + 1) = (v : ℤ) := by ring
    rw [hsub]
    exact Int.toNat_natCast v
  exact Finset.sum_const_nat hcard

lemma card_scaleA_snd {v : ℕ} (hv : 0 < v) (p : Finset ℤ × Finset ℤ) :
    (scaleA v p).2.card = p.2.card := by
  have hvz : (v : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv)
  rw [scaleA, Finset.card_image_of_injective _ (mul_left_injective₀ hvz)]

theorem scaleA_mem_tilings {v α₀ n₀ : ℕ} (hv : 0 < v) (hα₀ : 0 < α₀)
    {p : Finset ℤ × Finset ℤ} (hp : p ∈ tilings α₀ (interval n₀)) :
    scaleA v p ∈ tilings (v * α₀) (interval (v * n₀)) := by
  obtain ⟨hT₀, hcan₀, hcard₀⟩ := (mem_tilings hα₀).mp hp
  have hvα : 0 < v * α₀ := Nat.mul_pos hv hα₀
  have hvz : (0 : ℤ) < (v : ℤ) := Nat.cast_pos.mpr hv
  rw [mem_tilings hvα]
  refine ⟨isValidTiling_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · ext z
    rw [Finset.mem_add, mem_interval]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨m, hm, hlo, hhi⟩ := mem_scaleA_fst.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_scaleA_snd.mp hy
      have hmb : m + b ∈ interval n₀ := hT₀.add_mem hm hb
      obtain ⟨h1, h2⟩ := mem_interval.mp hmb
      rw [Nat.cast_mul]
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hz1, hzn⟩
      rw [Nat.cast_mul] at hzn
      set q : ℤ := (z - 1) / (v : ℤ)
      set r : ℤ := (z - 1) % (v : ℤ)
      have hdiv : q * (v : ℤ) + r = z - 1 := by
        have := Int.mul_ediv_add_emod (z - 1) (v : ℤ)
        linarith [mul_comm (v : ℤ) q]
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hvz)
      have hrv : r < (v : ℤ) := Int.emod_lt_of_pos _ hvz
      have hq0 : 0 ≤ q := Int.ediv_nonneg (by omega) (le_of_lt hvz)
      have hqn : q + 1 ≤ (n₀ : ℤ) := by nlinarith
      have hq_mem : q + 1 ∈ interval n₀ := mem_interval.mpr ⟨by omega, hqn⟩
      rw [← hT₀.add_eq] at hq_mem
      obtain ⟨m, hm, b, hb, hmb⟩ := Finset.mem_add.mp hq_mem
      refine ⟨(m - 1) * (v : ℤ) + 1 + r, mem_scaleA_fst.mpr ⟨m, hm, by omega, by nlinarith⟩,
        b * (v : ℤ), mem_scaleA_snd.mpr ⟨b, hb, rfl⟩, ?_⟩
      have hmb' : m - 1 + b = q := by omega
      calc
        (m - 1) * (v : ℤ) + 1 + r + b * (v : ℤ) = (m - 1 + b) * (v : ℤ) + r + 1 := by ring
        _ = q * (v : ℤ) + r + 1 := by rw [hmb']
        _ = z := by linarith
  · rw [card_scaleA_fst hv, card_scaleA_snd hv, card_interval,
      show p.1.card * v * p.2.card = v * (p.1.card * p.2.card) by ring, ← hT₀.card_eq,
      card_interval]
  · rw [isCanonical_iff]
    refine ⟨mem_scaleA_snd.mpr ⟨0, hcan₀.zero_mem, by simp⟩, ?_⟩
    intro y hy
    obtain ⟨b, hb, rfl⟩ := mem_scaleA_snd.mp hy
    exact mul_nonneg (hcan₀.nonneg hb) (le_of_lt hvz)
  · rw [card_scaleA_fst hv, hcard₀, mul_comm]

theorem scaleB_mem_tilings {v α₀ n₀ : ℕ} (hv : 0 < v) (hα₀ : 0 < α₀) (hn₀ : 0 < n₀)
    {p : Finset ℤ × Finset ℤ} (hp : p ∈ tilings α₀ (interval n₀)) :
    scaleB v p ∈ tilings α₀ (interval (v * n₀)) := by
  have hT₀ := ((mem_tilings hα₀).mp hp).1
  have hcard₀ := ((mem_tilings hα₀).mp hp).2.2
  have hdvd : α₀ ∣ n₀ := by
    have h := hT₀.card_dvd
    rwa [hcard₀, card_interval] at h
  set β₀ : ℕ := n₀ / α₀
  have hβ₀ : 0 < β₀ := Nat.div_pos (Nat.le_of_dvd hn₀ hdvd) hα₀
  have hmul : α₀ * β₀ = n₀ := Nat.mul_div_cancel' hdvd
  have hp' : p ∈ tilings α₀ (interval (α₀ * β₀)) := by rwa [hmul]
  have hswap1 : abSwapMap p ∈ tilings β₀ (interval (α₀ * β₀)) :=
    abSwapMap_mem_tilings hα₀ hβ₀ hp'
  have hsc : scaleA v (abSwapMap p) ∈ tilings (v * β₀) (interval (v * (α₀ * β₀))) :=
    scaleA_mem_tilings hv hβ₀ hswap1
  have hmul2 : v * (α₀ * β₀) = (v * β₀) * α₀ := by ring
  rw [hmul2] at hsc
  have hswap2 : abSwapMap (scaleA v (abSwapMap p)) ∈ tilings α₀ (interval ((v * β₀) * α₀)) :=
    abSwapMap_mem_tilings (Nat.mul_pos hv hβ₀) hα₀ hsc
  have hmul3 : (v * β₀) * α₀ = v * n₀ := by rw [← hmul2, hmul]
  rwa [hmul3] at hswap2

/-! ### 2. First Segment and Rift Sizes Under `scaleA` and `scaleB` -/

theorem firstSegSize_scaleA {v α₀ n₀ : ℕ} (hv : 0 < v) (hα₀ : 0 < α₀)
    {p : Finset ℤ × Finset ℤ} (hp : p ∈ tilings α₀ (interval n₀)) :
    firstSegSize (scaleA v p).1 (v * n₀) = v * firstSegSize p.1 n₀ := by
  have hvz : (0 : ℤ) < (v : ℤ) := Nat.cast_pos.mpr hv
  have hsub₀ : p.1 ⊆ interval n₀ := subset_of_mem_tilings hp
  have h1₀ : (1 : ℤ) ∈ p.1 := one_mem_fst_of_mem_tilings_interval hp
  have hsc := scaleA_mem_tilings hv hα₀ hp
  have hsub : (scaleA v p).1 ⊆ interval (v * n₀) := subset_of_mem_tilings hsc
  have h1 : (1 : ℤ) ∈ (scaleA v p).1 := one_mem_fst_of_mem_tilings_interval hsc
  set ks₀ := firstSegSize p.1 n₀
  set ks := firstSegSize (scaleA v p).1 (v * n₀)
  have hfs₀ : interval ks₀ = firstSegment p.1 n₀ := (firstSegment_eq_interval hsub₀ h1₀).symm
  have hfs : interval ks = firstSegment (scaleA v p).1 (v * n₀) :=
    (firstSegment_eq_interval hsub h1).symm
  have hIcc_sub : interval (v * ks₀) ⊆ (scaleA v p).1 := by
    intro x hx
    obtain ⟨hx1, hxu⟩ := mem_interval.mp hx
    rw [Nat.cast_mul] at hxu
    set m : ℤ := (x - 1) / (v : ℤ) + 1
    have hdiv : ((x - 1) / (v : ℤ)) * (v : ℤ) + (x - 1) % (v : ℤ) = x - 1 := by
      have := Int.mul_ediv_add_emod (x - 1) (v : ℤ)
      linarith [mul_comm (v : ℤ) ((x - 1) / (v : ℤ))]
    have hr0 : 0 ≤ (x - 1) % (v : ℤ) := Int.emod_nonneg _ (ne_of_gt hvz)
    have hrv : (x - 1) % (v : ℤ) < (v : ℤ) := Int.emod_lt_of_pos _ hvz
    have hm1 : 1 ≤ m := by
      have := Int.ediv_nonneg (by omega : 0 ≤ x - 1) (le_of_lt hvz)
      omega
    have hm_le : m ≤ (ks₀ : ℤ) := by nlinarith
    have hm_mem : m ∈ p.1 := firstSegment_subset p.1 n₀ (hfs₀ ▸ mem_interval.mpr ⟨hm1, hm_le⟩)
    exact mem_scaleA_fst.mpr ⟨m, hm_mem, by nlinarith, by nlinarith⟩
  have hle : v * ks₀ ≤ ks := by
    have hsub_fs : interval (v * ks₀) ⊆ firstSegment (scaleA v p).1 (v * n₀) := by
      intro x hx
      rw [mem_firstSegment]
      refine ⟨hIcc_sub hx, fun y hy ↦ ?_⟩
      obtain ⟨hyI, hyA⟩ := Finset.mem_sdiff.mp hy
      have hy1 : 1 ≤ y := (mem_interval.mp hyI).1
      have hxu : x ≤ ((v * ks₀ : ℕ) : ℤ) := (mem_interval.mp hx).2
      by_contra hnot
      push Not at hnot
      exact hyA (hIcc_sub (mem_interval.mpr ⟨hy1, by omega⟩))
    have hc := Finset.card_le_card hsub_fs
    rwa [card_interval, ← firstSegSize_def] at hc
  have hge : ks ≤ v * ks₀ := by
    by_cases hlt : ks₀ < n₀
    · have hnot₀ : ((ks₀ : ℤ) + 1) ∉ p.1 := firstSegSize_add_one_notMem hsub₀ h1₀ hlt
      have hnot : (((v * ks₀ : ℕ) : ℤ) + 1) ∉ (scaleA v p).1 := by
        intro hmem
        obtain ⟨m, hm, hlo, hhi⟩ := mem_scaleA_fst.mp hmem
        rw [Nat.cast_mul] at hlo hhi
        have h1' : m - 1 < (ks₀ : ℤ) + 1 := by nlinarith
        have h2' : (ks₀ : ℤ) < m := by nlinarith
        have heq : m = (ks₀ : ℤ) + 1 := by omega
        exact hnot₀ (heq ▸ hm)
      by_contra hgt
      push Not at hgt
      have hmemI : (((v * ks₀ : ℕ) : ℤ) + 1) ∈ interval ks :=
        mem_interval.mpr ⟨by omega, by omega⟩
      exact hnot (firstSegment_subset _ _ (hfs ▸ hmemI))
    · have hks₀_le : ks₀ ≤ n₀ := by
        have := Finset.card_le_card (firstSegment_subset p.1 n₀ |>.trans hsub₀)
        rwa [← firstSegSize_def, card_interval] at this
      have hks₀_eq : ks₀ = n₀ := by omega
      have hks_le : ks ≤ v * n₀ := by
        have := Finset.card_le_card (firstSegment_subset (scaleA v p).1 (v * n₀) |>.trans hsub)
        rwa [← firstSegSize_def, card_interval] at this
      rwa [hks₀_eq]
  omega

theorem firstRiftSize_scaleA {v α₀ n₀ : ℕ} (hv : 0 < v) (hα₀ : 0 < α₀)
    {p : Finset ℤ × Finset ℤ} (hp : p ∈ tilings α₀ (interval n₀)) :
    firstRiftSize (scaleA v p).1 (v * n₀) = v * firstRiftSize p.1 n₀ := by
  have hvz : (0 : ℤ) < (v : ℤ) := Nat.cast_pos.mpr hv
  have hsub₀ : p.1 ⊆ interval n₀ := subset_of_mem_tilings hp
  have h1₀ : (1 : ℤ) ∈ p.1 := one_mem_fst_of_mem_tilings_interval hp
  have hsc := scaleA_mem_tilings hv hα₀ hp
  have hsub : (scaleA v p).1 ⊆ interval (v * n₀) := subset_of_mem_tilings hsc
  have h1 : (1 : ℤ) ∈ (scaleA v p).1 := one_mem_fst_of_mem_tilings_interval hsc
  have hks := firstSegSize_scaleA hv hα₀ hp
  set ks₀ := firstSegSize p.1 n₀
  set kr₀ := firstRiftSize p.1 n₀
  set kr := firstRiftSize (scaleA v p).1 (v * n₀)
  rcases Nat.eq_zero_or_pos kr₀ with h0 | hpos
  · rw [h0, mul_zero]
    have hcard₀ : ks₀ = p.1.card := (firstRiftSize_eq_zero_iff hsub₀ h1₀).mp h0
    rw [firstRiftSize_eq_zero_iff hsub h1, hks, card_scaleA_fst hv, hcard₀, mul_comm]
  · have hkr_pos : 0 < kr := by
      by_contra hle
      have hkr0 : kr = 0 := by omega
      have hcard := (firstRiftSize_eq_zero_iff hsub h1).mp hkr0
      rw [hks, card_scaleA_fst hv, mul_comm p.1.card v] at hcard
      have hcard₀ := Nat.eq_of_mul_eq_mul_left hv hcard
      have := (firstRiftSize_eq_zero_iff hsub₀ h1₀).mpr hcard₀
      omega
    have hmem_next₀ : ((ks₀ : ℤ) + (kr₀ : ℤ) + 1) ∈ p.1 :=
      firstSegSize_add_firstRiftSize_add_one_mem hsub₀ h1₀ hpos
    have hmem_next : (((v * ks₀ : ℕ) : ℤ) + ((v * kr₀ : ℕ) : ℤ) + 1) ∈ (scaleA v p).1 := by
      refine mem_scaleA_fst.mpr ⟨(ks₀ : ℤ) + (kr₀ : ℤ) + 1, hmem_next₀, ?_, ?_⟩
      · rw [Nat.cast_mul, Nat.cast_mul]; linarith
      · rw [Nat.cast_mul, Nat.cast_mul]; nlinarith
    have hnot_between : ∀ z : ℤ,
        ((v * ks₀ : ℕ) : ℤ) < z → z ≤ ((v * ks₀ : ℕ) : ℤ) + ((v * kr₀ : ℕ) : ℤ) →
        z ∉ (scaleA v p).1 := by
      intro z hlo hhi hz
      obtain ⟨m, hm, hmlo, hmhi⟩ := mem_scaleA_fst.mp hz
      rw [Nat.cast_mul] at hlo
      rw [Nat.cast_mul, Nat.cast_mul] at hhi
      have hm_gt : (ks₀ : ℤ) < m := by nlinarith
      have hm_le : m ≤ (ks₀ : ℤ) + (kr₀ : ℤ) := by nlinarith
      have hm_in_rift : m ∈ firstRift p.1 n₀ := by
        rw [firstRift_eq_Icc hsub₀ h1₀, Finset.mem_Icc]
        omega
      exact (Finset.mem_sdiff.mp (firstRift_subset p.1 n₀ hm_in_rift)).2 hm
    have hle : kr ≤ v * kr₀ := by
      by_contra hgt
      push Not at hgt
      have hmem_r : (((v * ks₀ : ℕ) : ℤ) + ((v * kr₀ : ℕ) : ℤ) + 1) ∈
          firstRift (scaleA v p).1 (v * n₀) := by
        rw [firstRift_eq_Icc hsub h1, Finset.mem_Icc, hks]
        have : (v * kr₀ : ℤ) + 1 ≤ (kr : ℤ) := by exact_mod_cast hgt
        omega
      exact (Finset.mem_sdiff.mp (firstRift_subset _ _ hmem_r)).2 hmem_next
    have hge : v * kr₀ ≤ kr := by
      have hmem_next' : (((v * ks₀ : ℕ) : ℤ) + (kr : ℤ) + 1) ∈ (scaleA v p).1 := by
        have := firstSegSize_add_firstRiftSize_add_one_mem hsub h1 hkr_pos
        rwa [hks] at this
      by_contra hlt
      push Not at hlt
      have hltz : (kr : ℤ) + 1 ≤ ((v * kr₀ : ℕ) : ℤ) := by exact_mod_cast hlt
      exact hnot_between (((v * ks₀ : ℕ) : ℤ) + (kr : ℤ) + 1) (by omega) (by omega) hmem_next'
    omega

theorem firstSegSize_scaleB_of_two_le {v α₀ n₀ : ℕ} (hv : 2 ≤ v) (hα₀ : 0 < α₀) (hn₀ : 0 < n₀)
    {p : Finset ℤ × Finset ℤ} (hp : p ∈ tilings α₀ (interval n₀)) :
    firstSegSize (scaleB v p).1 (v * n₀) = 1 := by
  have hv_pos : 0 < v := by omega
  have hsc := scaleB_mem_tilings hv_pos hα₀ hn₀ hp
  have hsub : (scaleB v p).1 ⊆ interval (v * n₀) := subset_of_mem_tilings hsc
  have h1 : (1 : ℤ) ∈ (scaleB v p).1 := one_mem_fst_of_mem_tilings_interval hsc
  have hpos : 0 < firstSegSize (scaleB v p).1 (v * n₀) := firstSegSize_pos h1
  have hnot2 : (2 : ℤ) ∉ (scaleB v p).1 := by
    intro h2
    obtain ⟨a, _, ha⟩ := mem_scaleB_fst.mp h2
    have hvz : (2 : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv
    have : (a - 1) * (v : ℤ) = 1 := by omega
    have hdvd : (v : ℤ) ∣ 1 := ⟨a - 1, by linarith⟩
    have hle := Int.le_of_dvd (by norm_num) hdvd
    omega
  by_contra hne
  have hge2 : 2 ≤ firstSegSize (scaleB v p).1 (v * n₀) := by omega
  have h2_mem : (2 : ℤ) ∈ firstSegment (scaleB v p).1 (v * n₀) := by
    rw [firstSegment_eq_interval hsub h1, mem_interval]
    exact ⟨by norm_num, by exact_mod_cast hge2⟩
  exact hnot2 (firstSegment_subset _ _ h2_mem)

theorem firstRiftSize_scaleB_of_one_lt_seg {v α₀ n₀ : ℕ} (hv : 2 ≤ v) (hα₀ : 0 < α₀) (hn₀ : 0 < n₀)
    {p : Finset ℤ × Finset ℤ} (hp : p ∈ tilings α₀ (interval n₀))
    (hseg : 1 < firstSegSize p.1 n₀) :
    firstRiftSize (scaleB v p).1 (v * n₀) = v - 1 := by
  have hv_pos : 0 < v := by omega
  have hsub₀ : p.1 ⊆ interval n₀ := subset_of_mem_tilings hp
  have h1₀ : (1 : ℤ) ∈ p.1 := one_mem_fst_of_mem_tilings_interval hp
  have h2₀ : (2 : ℤ) ∈ p.1 := firstSegment_subset p.1 n₀ <| by
    rw [firstSegment_eq_interval hsub₀ h1₀, mem_interval]
    exact ⟨by norm_num, by exact_mod_cast hseg⟩
  have hsc := scaleB_mem_tilings hv_pos hα₀ hn₀ hp
  have hsub : (scaleB v p).1 ⊆ interval (v * n₀) := subset_of_mem_tilings hsc
  have h1 : (1 : ℤ) ∈ (scaleB v p).1 := one_mem_fst_of_mem_tilings_interval hsc
  have hks1 : firstSegSize (scaleB v p).1 (v * n₀) = 1 :=
    firstSegSize_scaleB_of_two_le hv hα₀ hn₀ hp
  have hv1_mem : ((v : ℤ) + 1) ∈ (scaleB v p).1 :=
    mem_scaleB_fst.mpr ⟨2, h2₀, by ring⟩
  have hkr_pos : 0 < firstRiftSize (scaleB v p).1 (v * n₀) := by
    by_contra h0
    have hkr0 : firstRiftSize (scaleB v p).1 (v * n₀) = 0 := by omega
    have hcard := (firstRiftSize_eq_zero_iff hsub h1).mp hkr0
    rw [hks1] at hcard
    have hcard_sc : (scaleB v p).1.card = α₀ := ((mem_tilings hα₀).mp hsc).2.2
    have h1_lt_card : 1 < p.1.card := by
      have := Finset.card_le_card (firstSegment_subset p.1 n₀)
      rw [← firstSegSize_def] at this
      omega
    have hcard₀ : p.1.card = α₀ := ((mem_tilings hα₀).mp hp).2.2
    omega
  have hno_between : ∀ z : ℤ, 1 < z → z ≤ (v : ℤ) → z ∉ (scaleB v p).1 := by
    intro z hlo hhi hz
    obtain ⟨a, ha, rfl⟩ := mem_scaleB_fst.mp hz
    have ha1 : 1 ≤ a := (mem_interval.mp (hsub₀ ha)).1
    have hvz : (2 : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv
    rcases eq_or_lt_of_le ha1 with rfl | hgt
    · linarith
    · nlinarith
  have hle : firstRiftSize (scaleB v p).1 (v * n₀) ≤ v - 1 := by
    by_contra hgt
    push Not at hgt
    have hmem_r : ((v : ℤ) + 1) ∈ firstRift (scaleB v p).1 (v * n₀) := by
      rw [firstRift_eq_Icc hsub h1, Finset.mem_Icc, hks1]
      omega
    exact (Finset.mem_sdiff.mp (firstRift_subset _ _ hmem_r)).2 hv1_mem
  have hge : v - 1 ≤ firstRiftSize (scaleB v p).1 (v * n₀) := by
    have hnext := firstSegSize_add_firstRiftSize_add_one_mem hsub h1 hkr_pos
    rw [hks1] at hnext
    by_contra hlt
    push Not at hlt
    exact hno_between (1 + (firstRiftSize (scaleB v p).1 (v * n₀) : ℤ) + 1)
      (by omega) (by omega) hnext
  omega

theorem firstRiftSize_scaleB_of_seg_eq_one {v α₀ n₀ : ℕ} (hv : 2 ≤ v) (hα₀ : 1 < α₀) (hn₀ : 0 < n₀)
    {p : Finset ℤ × Finset ℤ} (hp : p ∈ tilings α₀ (interval n₀))
    (hseg : firstSegSize p.1 n₀ = 1) :
    firstRiftSize (scaleB v p).1 (v * n₀) = (firstRiftSize p.1 n₀ + 1) * v - 1 := by
  have hv_pos : 0 < v := by omega
  have hα₀_pos : 0 < α₀ := by omega
  have hsub₀ : p.1 ⊆ interval n₀ := subset_of_mem_tilings hp
  have h1₀ : (1 : ℤ) ∈ p.1 := one_mem_fst_of_mem_tilings_interval hp
  have hcard₀ : p.1.card = α₀ := ((mem_tilings hα₀_pos).mp hp).2.2
  have hkr₀_pos : 0 < firstRiftSize p.1 n₀ := by
    by_contra h0
    have h := (firstRiftSize_eq_zero_iff hsub₀ h1₀).mp (by omega)
    omega
  have hnext₀ : (1 + (firstRiftSize p.1 n₀ : ℤ) + 1) ∈ p.1 := by
    have := firstSegSize_add_firstRiftSize_add_one_mem hsub₀ h1₀ hkr₀_pos
    rwa [hseg] at this
  have hsc := scaleB_mem_tilings hv_pos hα₀_pos hn₀ hp
  have hsub : (scaleB v p).1 ⊆ interval (v * n₀) := subset_of_mem_tilings hsc
  have h1 : (1 : ℤ) ∈ (scaleB v p).1 := one_mem_fst_of_mem_tilings_interval hsc
  have hks1 : firstSegSize (scaleB v p).1 (v * n₀) = 1 :=
    firstSegSize_scaleB_of_two_le hv hα₀_pos hn₀ hp
  have hkr_pos : 0 < firstRiftSize (scaleB v p).1 (v * n₀) := by
    by_contra h0
    have h := (firstRiftSize_eq_zero_iff hsub h1).mp (by omega)
    have hc : (scaleB v p).1.card = α₀ := ((mem_tilings hα₀_pos).mp hsc).2.2
    rw [hks1] at h
    omega
  set target : ℕ := (firstRiftSize p.1 n₀ + 1) * v - 1
  have hle1 : 1 ≤ (firstRiftSize p.1 n₀ + 1) * v := by
    have := Nat.mul_le_mul (by omega : 1 ≤ firstRiftSize p.1 n₀ + 1) hv
    omega
  have htz : (target : ℤ) = ((firstRiftSize p.1 n₀ : ℤ) + 1) * (v : ℤ) - 1 := by
    dsimp only [target]
    rw [Int.ofNat_sub hle1, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hmem_t : (1 + (target : ℤ) + 1) ∈ (scaleB v p).1 :=
    mem_scaleB_fst.mpr ⟨1 + (firstRiftSize p.1 n₀ : ℤ) + 1, hnext₀, by linarith⟩
  have hno_between : ∀ z : ℤ, 1 < z → z ≤ 1 + (target : ℤ) → z ∉ (scaleB v p).1 := by
    intro z hlo hhi hz
    obtain ⟨a, ha, rfl⟩ := mem_scaleB_fst.mp hz
    have ha1 : 1 ≤ a := (mem_interval.mp (hsub₀ ha)).1
    have hvz : (0 : ℤ) < (v : ℤ) := Nat.cast_pos.mpr hv_pos
    have ha_gt : 1 < a := by nlinarith
    have ha_le : a ≤ 1 + (firstRiftSize p.1 n₀ : ℤ) := by nlinarith
    have ha_rift : a ∈ firstRift p.1 n₀ := by
      rw [firstRift_eq_Icc hsub₀ h1₀, Finset.mem_Icc, hseg]
      omega
    exact (Finset.mem_sdiff.mp (firstRift_subset _ _ ha_rift)).2 ha
  have hle : firstRiftSize (scaleB v p).1 (v * n₀) ≤ target := by
    by_contra hgt
    push Not at hgt
    have hmem_r : (1 + (target : ℤ) + 1) ∈ firstRift (scaleB v p).1 (v * n₀) := by
      rw [firstRift_eq_Icc hsub h1, Finset.mem_Icc, hks1]
      omega
    exact (Finset.mem_sdiff.mp (firstRift_subset _ _ hmem_r)).2 hmem_t
  have hge : target ≤ firstRiftSize (scaleB v p).1 (v * n₀) := by
    have hnext := firstSegSize_add_firstRiftSize_add_one_mem hsub h1 hkr_pos
    rw [hks1] at hnext
    by_contra hlt
    push Not at hlt
    exact hno_between (1 + (firstRiftSize (scaleB v p).1 (v * n₀) : ℤ) + 1)
      (by omega) (by omega) hnext
  omega

/-! ### 3. Exact Image Characterization, Disjointness, and Coverage -/

/-- Exact preimage characterization for `scaleA v`: every tiling
$(A, B) \in \mathcal{T}(\alpha, [n])$ with $v \mid k_s(A)$ satisfies $v \mid \alpha$, $v \mid n$,
and lies in the image of `scaleA v` on $\mathcal{T}(\alpha / v, [n / v])$. -/
theorem exists_preimage_scaleA {v α n : ℕ} (hv : 0 < v) (hα : 0 < α) (hn : 0 < n)
    {p : Finset ℤ × Finset ℤ} (hp : p ∈ tilings α (interval n))
    (hdvd_ks : v ∣ firstSegSize p.1 n) :
    v ∣ α ∧ v ∣ n ∧ ∃ p₀ ∈ tilings (α / v) (interval (n / v)), scaleA v p₀ = p := by
  rcases p with ⟨A, B⟩
  obtain ⟨_, hT, _, hAcard, hsub, h1A, hks_pos⟩ := mem_tilings_interval_props hp
  have hdvd_αn : α ∣ n := by
    have h := hT.card_dvd
    rwa [hAcard, card_interval] at h
  set ks := firstSegSize A n
  set kr := firstRiftSize A n
  rcases Nat.eq_zero_or_pos kr with hkr0 | hkr_pos
  · have hks_eq : ks = α := by
      have := (firstRiftSize_eq_zero_iff hsub h1A).mp hkr0
      omega
    have hv_α : v ∣ α := hks_eq ▸ hdvd_ks
    have hv_n : v ∣ n := dvd_trans hv_α hdvd_αn
    have hα'_pos : 0 < α / v := Nat.div_pos (Nat.le_of_dvd hα hv_α) hv
    have hn'_pos : 0 < n / v := Nat.div_pos (Nat.le_of_dvd hn hv_n) hv
    have hα'_dvd_n' : (α / v) ∣ (n / v) := Nat.div_dvd_div hv_α hdvd_αn
    set p₀ := canonicalContiguousTiling (α / v) (n / v)
    have hp₀_mem : p₀ ∈ tilings (α / v) (interval (n / v)) :=
      (mem_tilingsWithSegRift.mp (canonicalContiguousTiling_mem hα'_pos hn'_pos hα'_dvd_n')).1
    have hsc_mem : scaleA v p₀ ∈ tilings α (interval n) := by
      have h := scaleA_mem_tilings hv hα'_pos hp₀_mem
      rwa [Nat.mul_div_cancel' hv_α, Nat.mul_div_cancel' hv_n] at h
    have hsc_ks : firstSegSize (scaleA v p₀).1 n = α := by
      have h0 := (mem_tilingsWithSegRift.mp (canonicalContiguousTiling_mem hα'_pos hn'_pos
        hα'_dvd_n')).2.1
      have h1 := firstSegSize_scaleA hv hα'_pos hp₀_mem
      rw [Nat.mul_div_cancel' hv_n] at h1
      rw [h1, h0, Nat.mul_div_cancel' hv_α]
    have hsc_kr : firstRiftSize (scaleA v p₀).1 n = 0 := by
      have h0 := (mem_tilingsWithSegRift.mp (canonicalContiguousTiling_mem hα'_pos hn'_pos
        hα'_dvd_n')).2.2
      have h1 := firstRiftSize_scaleA hv hα'_pos hp₀_mem
      rw [Nat.mul_div_cancel' hv_n] at h1
      rw [h1, h0, mul_zero]
    have hp_sr : (A, B) ∈ tilingsWithSegRift α n α 0 :=
      mem_tilingsWithSegRift.mpr ⟨hp, hks_eq, hkr0⟩
    have hsc_sr : scaleA v p₀ ∈ tilingsWithSegRift α n α 0 :=
      mem_tilingsWithSegRift.mpr ⟨hsc_mem, hsc_ks, hsc_kr⟩
    rw [tilingsWithSegRift_zero_eq_singleton hα hn hdvd_αn, Finset.mem_singleton] at hp_sr hsc_sr
    exact ⟨hv_α, hv_n, p₀, hp₀_mem, hsc_sr.trans hp_sr.symm⟩
  · have hp_sr : (A, B) ∈ tilingsWithSegRift α n ks kr :=
      mem_tilingsWithSegRift.mpr ⟨hp, rfl, rfl⟩
    have hspec := compressTiling_spec hkr_pos hp_sr
    obtain ⟨hks_dvd_α, hks_dvd_kr, hd_dvd_n, hcomp_mem, hcomp_ne1, hexp_eq⟩ := hspec
    have hv_α : v ∣ α := dvd_trans hdvd_ks hks_dvd_α
    have hv_n : v ∣ n := dvd_trans hv_α hdvd_αn
    have hv_kr : v ∣ kr := dvd_trans hdvd_ks hks_dvd_kr
    set ks' := ks / v
    set kr' := kr / v
    have hks'_pos : 0 < ks' := Nat.div_pos (Nat.le_of_dvd hks_pos hdvd_ks) hv
    have hkr'_pos : 0 < kr' := Nat.div_pos (Nat.le_of_dvd hkr_pos hv_kr) hv
    have hks'_mul : v * ks' = ks := Nat.mul_div_cancel' hdvd_ks
    have hkr'_mul : v * kr' = kr := Nat.mul_div_cancel' hv_kr
    have hsum_mul : v * (ks' + kr') = ks + kr := by rw [mul_add, hks'_mul, hkr'_mul]
    have hks'_dvd_α' : ks' ∣ (α / v) := Nat.div_dvd_div hdvd_ks hks_dvd_α
    have hks'_dvd_kr' : ks' ∣ kr' := Nat.div_dvd_div hdvd_ks hks_dvd_kr
    have hsum'_dvd_n' : (ks' + kr') ∣ (n / v) := by
      have hdvd_sum : v ∣ (ks + kr) := dvd_add hdvd_ks hv_kr
      have hdiv_sum : (ks + kr) / v = ks' + kr' :=
        Nat.eq_of_mul_eq_mul_left hv (by rw [Nat.mul_div_cancel' hdvd_sum, hsum_mul])
      rw [← hdiv_sum]
      exact Nat.div_dvd_div hdvd_sum hd_dvd_n
    have hα'_div : (α / v) / ks' = α / ks := by rw [Nat.div_div_eq_div_mul, hks'_mul]
    have hn'_div : (n / v) / (ks' + kr') = n / (ks + kr) := by
      rw [Nat.div_div_eq_div_mul, hsum_mul]
    have hkr'_div : kr' / ks' = kr / ks := by
      have h1 : ks * (kr' / ks') = ks * (kr / ks) := by
        calc
          ks * (kr' / ks') = v * (ks' * (kr' / ks')) := by rw [← mul_assoc, hks'_mul]
          _ = v * kr' := by rw [Nat.mul_div_cancel' hks'_dvd_kr']
          _ = kr := hkr'_mul
          _ = ks * (kr / ks) := (Nat.mul_div_cancel' hks_dvd_kr).symm
      exact Nat.eq_of_mul_eq_mul_left hks_pos h1
    set p₁ := compressTiling ks kr (A, B)
    have hp₁_mem' : p₁ ∈ tilings ((α / v) / ks') (interval ((n / v) / (ks' + kr'))) := by
      rw [hα'_div, hn'_div]; exact hcomp_mem
    have hp₁_ne1' : firstSegSize p₁.1 ((n / v) / (ks' + kr')) ≠ 1 := by
      rw [hn'_div]; exact hcomp_ne1
    set p₀ := expandTiling ks' kr' p₁
    have hp₀_sr : p₀ ∈ tilingsWithSegRift (α / v) (n / v) ks' kr' :=
      expandTiling_mem_tilingsWithSegRift hks'_pos hkr'_pos hks'_dvd_α' hks'_dvd_kr' hsum'_dvd_n'
        hp₁_mem' hp₁_ne1'
    have hp₀_mem : p₀ ∈ tilings (α / v) (interval (n / v)) :=
      (mem_tilingsWithSegRift.mp hp₀_sr).1
    refine ⟨hv_α, hv_n, p₀, hp₀_mem, ?_⟩
    rw [← hexp_eq]
    have hvz : (0 : ℤ) < (v : ℤ) := Nat.cast_pos.mpr hv
    have hks_z : (ks : ℤ) = (v : ℤ) * (ks' : ℤ) := by exact_mod_cast hks'_mul.symm
    have hsum_z : ((ks + kr : ℕ) : ℤ) = (v : ℤ) * ((ks' + kr' : ℕ) : ℤ) := by
      exact_mod_cast hsum_mul.symm
    refine Prod.ext ?_ ?_
    · ext x
      rw [mem_scaleA_fst]
      simp only [p₀, expandTiling_def, expandA_def, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨q, ⟨m, hm, hqlo, hqhi⟩, hxlo, hxhi⟩
        rw [hsum_z, hks_z]
        refine ⟨m, hm, ?_, ?_⟩ <;> nlinarith
      · rintro ⟨m, hm, hxlo, hxhi⟩
        rw [hsum_z] at hxlo
        rw [hsum_z, hks_z] at hxhi
        set q : ℤ := (x - 1) / (v : ℤ) + 1
        have hdiv : ((x - 1) / (v : ℤ)) * (v : ℤ) + (x - 1) % (v : ℤ) = x - 1 := by
          have := Int.mul_ediv_add_emod (x - 1) (v : ℤ)
          linarith [mul_comm (v : ℤ) ((x - 1) / (v : ℤ))]
        have hr0 : 0 ≤ (x - 1) % (v : ℤ) := Int.emod_nonneg _ (ne_of_gt hvz)
        have hrv : (x - 1) % (v : ℤ) < (v : ℤ) := Int.emod_lt_of_pos _ hvz
        refine ⟨q, ⟨m, hm, ?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    · ext y
      rw [mem_scaleA_snd]
      simp only [p₀, expandTiling_def, expandB_def, baseShiftSet_def, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_range, hkr'_div]
      constructor
      · rintro ⟨b', ⟨b, hb, _, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
        refine ⟨b, hb, (r : ℤ) * (ks : ℤ), ⟨r, hr, rfl⟩, ?_⟩
        rw [hsum_z, hks_z]; ring
      · rintro ⟨b, hb, _, ⟨r, hr, rfl⟩, rfl⟩
        refine ⟨b * ((ks' + kr' : ℕ) : ℤ) + (r : ℤ) * (ks' : ℤ),
          ⟨b, hb, (r : ℤ) * (ks' : ℤ), ⟨r, hr, rfl⟩, rfl⟩, ?_⟩
        rw [hsum_z, hks_z]; ring

theorem card_filter_dvd_firstSegSize {v α n : ℕ} (hv : 0 < v) (hα : 0 < α) (hn : 0 < n)
    (hvn : v ∣ n) :
    ((tilings α (interval n)).filter fun p ↦ v ∣ firstSegSize p.1 n).card =
      if v ∣ α then (tilings (α / v) (interval (n / v))).card else 0 := by
  by_cases hvα : v ∣ α
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hvα)]
    have hα'_pos : 0 < α / v := Nat.div_pos (Nat.le_of_dvd hα hvα) hv
    have himg : (tilings (α / v) (interval (n / v))).image (scaleA v) =
        (tilings α (interval n)).filter (fun p ↦ v ∣ firstSegSize p.1 n) := by
      ext p
      rw [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p₀, hp₀, rfl⟩
        have hsc := scaleA_mem_tilings hv hα'_pos hp₀
        rw [Nat.mul_div_cancel' hvα, Nat.mul_div_cancel' hvn] at hsc
        have hks := firstSegSize_scaleA hv hα'_pos hp₀
        rw [Nat.mul_div_cancel' hvn] at hks
        exact ⟨hsc, hks ▸ dvd_mul_right v _⟩
      · rintro ⟨hp, hdvd⟩
        obtain ⟨_, _, p₀, hp₀, rfl⟩ := exists_preimage_scaleA hv hα hn hp hdvd
        exact ⟨p₀, hp₀, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (scaleA_injective hv)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hvα), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro p hp hdvd
    exact hvα (exists_preimage_scaleA hv hα hn hp hdvd).1

theorem card_filter_dvd_firstSegSize_swap {v α n : ℕ} (hv : 0 < v) (hα : 0 < α) (hn : 0 < n)
    (hvn : v ∣ n) :
    ((tilings α (interval n)).filter fun p ↦ v ∣ firstSegSize (abSwapMap p).1 n).card =
      (tilings α (interval (n / v))).card := by
  by_cases hdvd : α ∣ n
  · set β := n / α
    have hβ_pos : 0 < β := Nat.div_pos (Nat.le_of_dvd hn hdvd) hα
    have hmul : α * β = n := Nat.mul_div_cancel' hdvd
    have himg : ((tilings α (interval n)).filter fun p ↦
        v ∣ firstSegSize (abSwapMap p).1 n).image abSwapMap =
        (tilings β (interval n)).filter (fun q ↦ v ∣ firstSegSize q.1 n) := by
      ext q
      rw [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨hp_mem, hdvd_s⟩ := Finset.mem_filter.mp hp
        have hp' : p ∈ tilings α (interval (α * β)) := by rwa [hmul]
        have hq_mem : abSwapMap p ∈ tilings β (interval n) := by
          rw [← hmul]; exact abSwapMap_mem_tilings hα hβ_pos hp'
        exact ⟨hq_mem, hdvd_s⟩
      · rintro ⟨hq_mem, hdvd_s⟩
        have hq' : q ∈ tilings β (interval (β * α)) := by rwa [mul_comm, hmul]
        have hp_mem : abSwapMap q ∈ tilings α (interval n) := by
          have := abSwapMap_mem_tilings hβ_pos hα hq'
          rwa [mul_comm, hmul] at this
        refine ⟨abSwapMap q, Finset.mem_filter.mpr ⟨hp_mem, ?_⟩, abSwapMap_involutive q⟩
        rwa [abSwapMap_involutive]
    have hcard_eq : ((tilings α (interval n)).filter fun p ↦
        v ∣ firstSegSize (abSwapMap p).1 n).card =
        ((tilings β (interval n)).filter fun q ↦ v ∣ firstSegSize q.1 n).card := by
      rw [← himg,
        Finset.card_image_of_injective _ (Function.Involutive.injective abSwapMap_involutive)]
    rw [hcard_eq, card_filter_dvd_firstSegSize hv hβ_pos hn hvn]
    by_cases hvβ : v ∣ β
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hvβ)]
      have hβ'_pos : 0 < β / v := Nat.div_pos (Nat.le_of_dvd hβ_pos hvβ) hv
      have hmul' : α * (β / v) = n / v :=
        Nat.eq_of_mul_eq_mul_left hv (by
          rw [← mul_assoc, mul_comm v α, mul_assoc, Nat.mul_div_cancel' hvβ, hmul,
            Nat.mul_div_cancel' hvn])
      rw [← hmul', mul_comm, cor_abSwap hβ'_pos hα, mul_comm]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hvβ)]
      have hndvd : ¬ α ∣ (n / v) := by
        intro hα_nv
        obtain ⟨q, hq⟩ := hα_nv
        have h1 : α * β = α * (v * q) := by
          calc
            α * β = n := hmul
            _ = v * (n / v) := (Nat.mul_div_cancel' hvn).symm
            _ = v * (α * q) := by rw [hq]
            _ = α * (v * q) := by ring
        exact hvβ ⟨q, Nat.eq_of_mul_eq_mul_left hα h1⟩
      symm
      rw [Finset.card_eq_zero]
      exact tilings_eq_empty_of_not_dvd (by rwa [card_interval])
  · have hemp1 : tilings α (interval n) = ∅ :=
      tilings_eq_empty_of_not_dvd (by rwa [card_interval])
    have hndvd : ¬ α ∣ (n / v) := fun h ↦ hdvd (dvd_trans h (Nat.div_dvd_of_dvd hvn))
    have hemp2 : tilings α (interval (n / v)) = ∅ :=
      tilings_eq_empty_of_not_dvd (by rwa [card_interval])
    simp [hemp1, hemp2]

lemma firstSegSize_swap_eq_one_of_one_lt {α n : ℕ} (hα : 0 < α) (hn : 0 < n)
    {p : Finset ℤ × Finset ℤ} (hp : p ∈ tilings α (interval n))
    (h1 : 1 < firstSegSize p.1 n) :
    firstSegSize (abSwapMap p).1 n = 1 := by
  rcases p with ⟨A, B⟩
  obtain ⟨_, hT, hcan, hAcard, hsub, h1A, _⟩ := mem_tilings_interval_props hp
  have hdvd : α ∣ n := by
    have h := hT.card_dvd
    rwa [hAcard, card_interval] at h
  have hβ_pos : 0 < n / α := Nat.div_pos (Nat.le_of_dvd hn hdvd) hα
  have hswap : abSwapMap (A, B) ∈ tilings (n / α) (interval n) := by
    have hp' : (A, B) ∈ tilings α (interval (α * (n / α))) := by
      rwa [Nat.mul_div_cancel' hdvd]
    have h := abSwapMap_mem_tilings hα hβ_pos hp'
    rwa [Nat.mul_div_cancel' hdvd] at h
  have hsubB : (abSwapMap (A, B)).1 ⊆ interval n := subset_of_mem_tilings hswap
  have h1B : (1 : ℤ) ∈ (abSwapMap (A, B)).1 := one_mem_fst_of_mem_tilings_interval hswap
  have hposB : 0 < firstSegSize (abSwapMap (A, B)).1 n := firstSegSize_pos h1B
  have h2A : (2 : ℤ) ∈ A := firstSegment_subset A n <| by
    rw [firstSegment_eq_interval hsub h1A, mem_interval]
    exact ⟨by norm_num, by exact_mod_cast h1⟩
  have hnot2B : (2 : ℤ) ∉ (abSwapMap (A, B)).1 := by
    intro h2B
    rw [abSwapMap_def] at h2B
    obtain ⟨b, hb, w, hw, hbe⟩ := Finset.mem_add.mp h2B
    rw [Finset.mem_singleton] at hw
    have hb1 : b = 1 := by omega
    have h1_mem_B : (1 : ℤ) ∈ B := hb1 ▸ hb
    have hinj := hT.add_injOn h2A hcan.zero_mem h1A h1_mem_B (by norm_num)
    omega
  by_contra hne
  have hge2 : 2 ≤ firstSegSize (abSwapMap (A, B)).1 n := by omega
  have h2B : (2 : ℤ) ∈ firstSegment (abSwapMap (A, B)).1 n := by
    rw [firstSegment_eq_interval hsubB h1B, mem_interval]
    exact ⟨by norm_num, by exact_mod_cast hge2⟩
  exact hnot2B (firstSegment_subset _ _ h2B)

lemma one_lt_firstSegSize_or_swap {α n : ℕ} (hα : 0 < α) (hn : 2 ≤ n)
    {p : Finset ℤ × Finset ℤ} (hp : p ∈ tilings α (interval n)) :
    1 < firstSegSize p.1 n ∨ 1 < firstSegSize (abSwapMap p).1 n := by
  rcases p with ⟨A, B⟩
  obtain ⟨_, hT, hcan, hAcard, hsub, h1A, _⟩ := mem_tilings_interval_props hp
  have hdvd : α ∣ n := by
    have h := hT.card_dvd
    rwa [hAcard, card_interval] at h
  have hβ_pos : 0 < n / α := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hα
  have hswap : abSwapMap (A, B) ∈ tilings (n / α) (interval n) := by
    have hp' : (A, B) ∈ tilings α (interval (α * (n / α))) := by
      rwa [Nat.mul_div_cancel' hdvd]
    have h := abSwapMap_mem_tilings hα hβ_pos hp'
    rwa [Nat.mul_div_cancel' hdvd] at h
  have h1B : (1 : ℤ) ∈ (abSwapMap (A, B)).1 := one_mem_fst_of_mem_tilings_interval hswap
  have h2I : (2 : ℤ) ∈ A + B := by
    rw [hT.add_eq, mem_interval]
    exact ⟨by norm_num, by exact_mod_cast hn⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp h2I
  have ha1 : 1 ≤ a := (mem_interval.mp (hsub ha)).1
  have hb0 : 0 ≤ b := hcan.nonneg hb
  have hcases : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by omega
  rcases hcases with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · left
    have hsub2 : interval 2 ⊆ firstSegment A n := by
      intro x hx
      rw [mem_firstSegment]
      have hxI := mem_interval.mp hx
      have hxA : x ∈ A := by
        have : x = 1 ∨ x = 2 := by omega
        rcases this with rfl | rfl <;> assumption
      refine ⟨hxA, fun y hy ↦ ?_⟩
      obtain ⟨hyI, hyA⟩ := Finset.mem_sdiff.mp hy
      have hy1 := (mem_interval.mp hyI).1
      by_contra hnot
      push Not at hnot
      have : y = 1 ∨ y = 2 := by omega
      rcases this with rfl | rfl <;> exact hyA ‹_›
    have hc := Finset.card_le_card hsub2
    rw [card_interval, ← firstSegSize_def] at hc
    change 1 < firstSegSize A n
    omega
  · right
    have h2B : (2 : ℤ) ∈ (abSwapMap (A, B)).1 := by
      rw [abSwapMap_def]
      exact Finset.mem_add.mpr ⟨1, hb, 1, Finset.mem_singleton_self 1, by norm_num⟩
    have hsub2 : interval 2 ⊆ firstSegment (abSwapMap (A, B)).1 n := by
      intro x hx
      rw [mem_firstSegment]
      have hxI := mem_interval.mp hx
      have hxB : x ∈ (abSwapMap (A, B)).1 := by
        have : x = 1 ∨ x = 2 := by omega
        rcases this with rfl | rfl <;> assumption
      refine ⟨hxB, fun y hy ↦ ?_⟩
      obtain ⟨hyI, hyB⟩ := Finset.mem_sdiff.mp hy
      have hy1 := (mem_interval.mp hyI).1
      by_contra hnot
      push Not at hnot
      have : y = 1 ∨ y = 2 := by omega
      rcases this with rfl | rfl <;> exact hyB ‹_›
    have hc := Finset.card_le_card hsub2
    rw [card_interval, ← firstSegSize_def] at hc
    omega

end Papers.arxiv_2303_06717
