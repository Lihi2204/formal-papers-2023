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

public import Papers.arxiv_2303_06717.BlockStructure
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

/-!
# First Exact Enumeration Formula for $\mathcal{T}(\alpha, [n])$

Formalization of Definition  and Lemmas ,
, , and  from Section 3
of Jesse Stern, *On the Number of Distinct Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With
Tiles of Fixed Size* (`arXiv:2303.06717`).

## Main declarations

- `validSegSizes`, `validRiftSizes`, `psiCount`: $\mathcal{S}$, $\mathcal{R}_{k_s}$, and
  $\Psi_{(\alpha, [n], (k_s, k_r))}$.
- `canonicalContiguousTiling`, `card_tilingsWithSegRift_zero_eq_one`, `lemma_nonRecurUpperBound`:
  the non-recursive cases $\alpha \nmid n$ and $k_r = 0$.
- `lemma_recurUpperBound`: recursive equality and vanishing outside $\mathcal{S} \times
  \mathcal{R}_{k_s}$.
- `lemma_lowerBound`: lower bound by summing $\Psi$.
- `lemma_tightBound`: exact formula $|\mathcal{T}(\alpha, [n])| =
  \sum_{k_s \in \mathcal{S}} \sum_{k_r \in \mathcal{R}_{k_s}} \Psi_{(\alpha, [n], (k_s, k_r))}$.

## Source correspondence

Compiled `main.tex` (`arXiv:2303.06717`):
-  (L219–231): `validSegSizes`, `validRiftSizes`, `psiCount`.
-  (L235–237): `lemma_tightBound`.
-  (L243–245): `lemma_lowerBound`.
-  (L270–274): `lemma_recurUpperBound`.
-  (L286–288): `lemma_nonRecurUpperBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06717

open scoped Pointwise

/-! ### 1. Definition : $\mathcal{S}$, $\mathcal{R}_{k_s}$, and $\Psi$ -/

/-- The set $\mathcal{S}(\alpha) = \{k_s \in \mathbb{Z}^+ : k_s \mid \alpha\}$ of valid first
segment sizes. -/
def validSegSizes (α : ℕ) : Finset ℕ := α.divisors

lemma validSegSizes_def (α : ℕ) : validSegSizes α = α.divisors := by
  unfold validSegSizes; rfl

lemma mem_validSegSizes {α ks : ℕ} : ks ∈ validSegSizes α ↔ ks ∣ α ∧ α ≠ 0 := by
  rw [validSegSizes_def, Nat.mem_divisors]

/-- The set $\mathcal{R}_{k_s}(\alpha, n)$ of valid first rift sizes for a given $k_s \in
\mathcal{S}(\alpha)$: when $k_s = \alpha$ the unique element is $0$,
and when $k_s < \alpha$ it consists of all $k_r > 0$ with $k_s \mid k_r$ and
$(k_s + k_r) \mid k_s (n / \alpha)$. -/
def validRiftSizes (α n ks : ℕ) : Finset ℕ :=
  if 0 < α ∧ 0 < n ∧ α ∣ n ∧ ks ∈ validSegSizes α then
    if ks = α then {0}
    else ((ks * (n / α)).divisors.filter fun d ↦ ks < d ∧ ks ∣ d).image (fun d ↦ d - ks)
  else ∅

lemma mem_validRiftSizes {α n ks kr : ℕ} (hα : 0 < α) (hn : 0 < n) (hdvd : α ∣ n)
    (hks : ks ∈ validSegSizes α) :
    kr ∈ validRiftSizes α n ks ↔
      ks ∣ kr ∧ (ks + kr) ∣ ks * (n / α) ∧ (ks = α ↔ kr = 0) := by
  have hcond : 0 < α ∧ 0 < n ∧ α ∣ n ∧ ks ∈ validSegSizes α := ⟨hα, hn, hdvd, hks⟩
  have hks_dvd : ks ∣ α := (mem_validSegSizes.mp hks).1
  have hks_pos : 0 < ks := Nat.pos_of_dvd_of_pos hks_dvd hα
  have hβ_pos : 0 < n / α := Nat.div_pos (Nat.le_of_dvd hn hdvd) hα
  unfold validRiftSizes
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
  by_cases hka : ks = α
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hka), Finset.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨dvd_zero _, ?_, ⟨fun _ ↦ rfl, fun _ ↦ hka⟩⟩
      rw [add_zero]
      exact dvd_mul_right ks _
    · rintro ⟨_, _, hiff⟩
      exact hiff.mp hka
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hka), Finset.mem_image]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨hd_div, hks_lt, hks_dvd_d⟩ := Finset.mem_filter.mp hd
      have hd_dvd := (Nat.mem_divisors.mp hd_div).1
      have hkr_pos : 0 < d - ks := Nat.sub_pos_of_lt hks_lt
      have hadd : ks + (d - ks) = d := Nat.add_sub_of_le (le_of_lt hks_lt)
      refine ⟨Nat.dvd_sub hks_dvd_d (dvd_refl ks), hadd.symm ▸ hd_dvd, ?_⟩
      exact ⟨fun h ↦ absurd h hka, fun h ↦ by omega⟩
    · rintro ⟨hks_dvd_kr, hsum_dvd, hiff⟩
      have hkr_ne0 : kr ≠ 0 := fun h0 ↦ hka (hiff.mpr h0)
      have hkr_pos : 0 < kr := Nat.pos_of_ne_zero hkr_ne0
      refine ⟨ks + kr, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hsum_dvd, by positivity⟩,
        by omega, dvd_add (dvd_refl ks) hks_dvd_kr⟩, Nat.add_sub_cancel_left ks kr⟩

/-- The recursive term $\Psi_{(\alpha, [n], (k_s, k_r))}$. -/
noncomputable def psiCount (α n ks kr : ℕ) : ℕ :=
  if ¬ (0 < α ∧ 0 < n ∧ α ∣ n) then 0
  else if kr = 0 then 1
  else (tilings (α / ks) (interval (n / (ks + kr)))).card -
    (tilingsWithSeg (α / ks) (n / (ks + kr)) 1).card

lemma psiCount_of_not_dvd {α n ks kr : ℕ} (h : ¬ α ∣ n) : psiCount α n ks kr = 0 := by
  simp [psiCount, h]

lemma psiCount_of_zero {α n ks : ℕ} (hα : 0 < α) (hn : 0 < n) (hdvd : α ∣ n) :
    psiCount α n ks 0 = 1 := by
  simp [psiCount, hα, hn, hdvd]

lemma psiCount_of_pos {α n ks kr : ℕ} (hα : 0 < α) (hn : 0 < n) (hdvd : α ∣ n) (hkr : 0 < kr) :
    psiCount α n ks kr =
      (tilings (α / ks) (interval (n / (ks + kr)))).card -
        (tilingsWithSeg (α / ks) (n / (ks + kr)) 1).card := by
  simp [psiCount, hα, hn, hdvd, Nat.ne_of_gt hkr]

/-! ### 2. Non-Recursive Cases -/

/-- The unique contiguous tiling $([\alpha], \{0, \alpha, \dots, (n/\alpha - 1)\alpha\})$ of
$[n]$ when $\alpha \mid n$. -/
def canonicalContiguousTiling (α n : ℕ) : Finset ℤ × Finset ℤ :=
  (interval α, (Finset.range (n / α)).image fun t : ℕ ↦ (t : ℤ) * (α : ℤ))

lemma canonicalContiguousTiling_mem {α n : ℕ} (hα : 0 < α) (hn : 0 < n) (hdvd : α ∣ n) :
    canonicalContiguousTiling α n ∈ tilingsWithSegRift α n α 0 := by
  have hβ_pos : 0 < n / α := Nat.div_pos (Nat.le_of_dvd hn hdvd) hα
  have hmul : (n / α) * α = n := Nat.div_mul_cancel hdvd
  have hB_eq : ((Finset.range (n / α)).image fun t : ℕ ↦ (t : ℤ) * (α : ℤ)) =
      baseShiftSet α (n - α) := by
    have hsub_dvd : α ∣ n - α := Nat.dvd_sub hdvd (dvd_refl α)
    have hdiv_eq : (n - α) / α + 1 = n / α := by
      have h1 : ((n - α) / α + 1) * α = (n / α) * α := by
        rw [add_mul, one_mul, Nat.div_mul_cancel hsub_dvd, hmul]
        exact Nat.sub_add_cancel (Nat.le_of_dvd hn hdvd)
      exact Nat.eq_of_mul_eq_mul_right hα h1
    rw [baseShiftSet_def, hdiv_eq]
  have hT_base := isValidTiling_interval_baseShiftSet hα (Nat.dvd_sub hdvd (dvd_refl α))
  have hadd_n : α + (n - α) = n := Nat.add_sub_of_le (Nat.le_of_dvd hn hdvd)
  rw [hadd_n, ← hB_eq] at hT_base
  have hcan : IsCanonical ((Finset.range (n / α)).image fun t : ℕ ↦ (t : ℤ) * (α : ℤ)) := by
    rw [isCanonical_iff]
    refine ⟨Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hβ_pos, by simp⟩, ?_⟩
    intro b hb
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
    positivity
  have hmem : canonicalContiguousTiling α n ∈ tilings α (interval n) :=
    (mem_tilings hα).mpr ⟨hT_base, hcan, card_interval α⟩
  have hsub : interval α ⊆ interval n := subset_of_mem_tilings hmem
  have h1 : (1 : ℤ) ∈ interval α := one_mem_interval hα
  have hks : firstSegSize (interval α) n = α := by
    have hfs : firstSegment (interval α) n = interval α := by
      ext x
      rw [mem_firstSegment]
      constructor
      · exact fun hx ↦ hx.1
      · intro hx
        refine ⟨hx, fun y hy ↦ ?_⟩
        obtain ⟨hyI, hyA⟩ := Finset.mem_sdiff.mp hy
        have hxI := mem_interval.mp hx
        have hy1 := (mem_interval.mp hyI).1
        by_contra hle; push Not at hle
        exact hyA (mem_interval.mpr ⟨hy1, by omega⟩)
    rw [firstSegSize_def, hfs, card_interval]
  have hkr : firstRiftSize (interval α) n = 0 :=
    (firstRiftSize_eq_zero_iff hsub h1).mpr (by rw [hks, card_interval])
  exact mem_tilingsWithSegRift.mpr ⟨hmem, hks, hkr⟩

/-- When $\alpha > 0$, $n > 0$, and $\alpha \mid n$, the unique element of
$\mathcal{T}(\alpha, [n], (\alpha, 0))$ is `canonicalContiguousTiling α n`. -/
theorem tilingsWithSegRift_zero_eq_singleton {α n : ℕ} (hα : 0 < α) (hn : 0 < n) (hdvd : α ∣ n) :
    tilingsWithSegRift α n α 0 = {canonicalContiguousTiling α n} := by
  ext p
  rw [Finset.mem_singleton]
  constructor
  · intro hp
    rcases p with ⟨A, B⟩
    obtain ⟨hmem, hks, hkr⟩ := mem_tilingsWithSegRift.mp hp
    change firstSegSize A n = α at hks
    change firstRiftSize A n = 0 at hkr
    obtain ⟨_, hT, _, hcard, hsub, h1, _⟩ := mem_tilings_interval_props hmem
    have hA_eq : A = interval α := by
      have hcard' : (firstSegment A n).card = A.card := by
        rw [← firstSegSize_def, hks, hcard]
      have hfs_eq : firstSegment A n = A :=
        Finset.eq_of_subset_of_card_le (firstSegment_subset A n) hcard'.ge
      rw [← hfs_eq, firstSegment_eq_interval hsub h1, hks]
    have hcan_mem := (mem_tilingsWithSegRift.mp (canonicalContiguousTiling_mem hα hn hdvd)).1
    have hT_can := ((mem_tilings hα).mp hcan_mem).1
    have hB_eq : B = (canonicalContiguousTiling α n).2 :=
      hT.right_unique_int (hA_eq ▸ interval_nonempty hα) (hA_eq.symm ▸ hT_can)
    exact Prod.ext hA_eq hB_eq
  · rintro rfl
    exact canonicalContiguousTiling_mem hα hn hdvd

lemma card_tilingsWithSegRift_zero_eq_one {α n : ℕ} (hα : 0 < α) (hn : 0 < n) (hdvd : α ∣ n) :
    (tilingsWithSegRift α n α 0).card = 1 := by
  rw [tilingsWithSegRift_zero_eq_singleton hα hn hdvd, Finset.card_singleton]

lemma tilingsWithSegRift_zero_eq_empty_of_ne {α n ks : ℕ} (hne : ks ≠ α) :
    tilingsWithSegRift α n ks 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨A, B⟩ hp
  obtain ⟨hmem, hks, hkr⟩ := mem_tilingsWithSegRift.mp hp
  change firstSegSize A n = ks at hks
  change firstRiftSize A n = 0 at hkr
  obtain ⟨_, _, _, hcard, hsub, h1, _⟩ := mem_tilings_interval_props hmem
  have h1' := (firstRiftSize_eq_zero_iff hsub h1).mp hkr
  omega

/-- Lemma: if $\alpha \nmid n$, then
$|\mathcal{T}(\alpha, [n], (k_s, k_r))| = 0$; otherwise, for $k_r = 0$ (which entails $k_s = \alpha$
in $\mathcal{R}_{k_s}$), $|\mathcal{T}(\alpha, [n], (\alpha, 0))| = 1$. -/
theorem lemma_nonRecurUpperBound {α n ks kr : ℕ} (hα : 0 < α) (hn : 0 < n) :
    (¬ α ∣ n → (tilingsWithSegRift α n ks kr).card = 0) ∧
      (α ∣ n → kr = 0 → ks = α → (tilingsWithSegRift α n ks kr).card = 1) := by
  refine ⟨fun hndvd ↦ ?_, fun hdvd hkr hks ↦ ?_⟩
  · have hemp : tilings α (interval n) = ∅ :=
      tilings_eq_empty_of_not_dvd (by rwa [card_interval])
    have hsub : tilingsWithSegRift α n ks kr ⊆ tilings α (interval n) :=
      fun p hp ↦ (mem_tilingsWithSegRift.mp hp).1
    rw [hemp, Finset.subset_empty] at hsub
    rw [hsub, Finset.card_empty]
  · subst hkr; subst hks
    exact card_tilingsWithSegRift_zero_eq_one hα hn hdvd

/-! ### 3. Recursive Case, ,  -/

/-- Lemma: for $\alpha \mid n$, $k_s \in \mathcal{S}$, and
$k_r \in \mathcal{R}_{k_s} \setminus \{0\}$, $\Psi_{(\alpha, [n], (k_s, k_r))} =
|\mathcal{T}(\alpha, [n], (k_s, k_r))|$; moreover, if $k_s \notin \mathcal{S}$ or
$k_r \notin \mathcal{R}_{k_s}$, then $\mathcal{T}(\alpha, [n], (k_s, k_r)) = \emptyset$. -/
theorem lemma_recurUpperBound {α n ks kr : ℕ} (hα : 0 < α) (hn : 0 < n) :
    (α ∣ n → ks ∈ validSegSizes α → kr ∈ validRiftSizes α n ks → kr ≠ 0 →
      psiCount α n ks kr =
        (tilings (α / ks) (interval (n / (ks + kr)))).card -
          (tilingsWithSeg (α / ks) (n / (ks + kr)) 1).card ∧
      psiCount α n ks kr = (tilingsWithSegRift α n ks kr).card) ∧
    (ks ∉ validSegSizes α ∨ kr ∉ validRiftSizes α n ks →
      tilingsWithSegRift α n ks kr = ∅) := by
  constructor
  · intro hdvd hks_mem hkr_mem hkr_ne0
    have hkr_pos : 0 < kr := Nat.pos_of_ne_zero hkr_ne0
    have hks_dvd_α : ks ∣ α := (mem_validSegSizes.mp hks_mem).1
    have hks_pos : 0 < ks := Nat.pos_of_dvd_of_pos hks_dvd_α hα
    obtain ⟨hks_dvd_kr, hsum_dvd_ksβ, _⟩ := (mem_validRiftSizes hα hn hdvd hks_mem).mp hkr_mem
    have hd_dvd_n : (ks + kr) ∣ n := by
      have h1 : (α / ks) * (ks + kr) ∣ (α / ks) * (ks * (n / α)) :=
        mul_dvd_mul_left (α / ks) hsum_dvd_ksβ
      have h2 : (α / ks) * (ks * (n / α)) = n := by
        rw [← mul_assoc, Nat.div_mul_cancel hks_dvd_α, Nat.mul_div_cancel' hdvd]
      rw [h2] at h1
      exact dvd_trans (dvd_mul_left (ks + kr) (α / ks)) h1
    have hpsi := psiCount_of_pos (ks := ks) hα hn hdvd hkr_pos
    have hcard := card_tilingsWithSegRift_of_pos hks_pos hkr_pos hks_dvd_α hks_dvd_kr hd_dvd_n
    exact ⟨hpsi, hpsi.trans hcard.symm⟩
  · intro hout
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨A, B⟩ hp
    obtain ⟨hmem, hks_eq, hkr_eq⟩ := mem_tilingsWithSegRift.mp hp
    change firstSegSize A n = ks at hks_eq
    change firstRiftSize A n = kr at hkr_eq
    obtain ⟨_, hT, _, hAcard, hsub, h1A, hks_pos'⟩ := mem_tilings_interval_props hmem
    have hdvd_αn : α ∣ n := by
      have h1 := hT.card_dvd
      rwa [hAcard, card_interval] at h1
    rcases Nat.eq_zero_or_pos kr with rfl | hkr_pos
    · have hks_α : ks = α := by
        have := (firstRiftSize_eq_zero_iff hsub h1A).mp hkr_eq
        omega
      subst hks_α
      have hks_in : ks ∈ validSegSizes ks := mem_validSegSizes.mpr ⟨dvd_refl ks, Nat.ne_of_gt hα⟩
      have hkr_in : 0 ∈ validRiftSizes ks n ks :=
        (mem_validRiftSizes hα hn hdvd_αn hks_in).mpr
          ⟨dvd_zero _, by simp, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
      rcases hout with h1 | h2
      · exact h1 hks_in
      · exact h2 hkr_in
    · have hspec := compressTiling_spec hkr_pos hp
      obtain ⟨hks_dvd_α, hks_dvd_kr, hd_dvd_n, hmem₀, _, _⟩ := hspec
      have hks_in : ks ∈ validSegSizes α := mem_validSegSizes.mpr ⟨hks_dvd_α, Nat.ne_of_gt hα⟩
      have hks_ne_α : ks ≠ α := by
        intro hka
        have := (firstRiftSize_eq_zero_iff hsub h1A).mpr (by omega)
        omega
      have hks_pos : 0 < ks := hks_eq ▸ hks_pos'
      have hα₀_pos : 0 < α / ks := Nat.div_pos (Nat.le_of_dvd hα hks_dvd_α) hks_pos
      have hT₀ := ((mem_tilings hα₀_pos).mp hmem₀).1
      have hA₀_card := ((mem_tilings hα₀_pos).mp hmem₀).2.2
      have hα₀_dvd_nd : (α / ks) ∣ (n / (ks + kr)) := by
        have h1 := hT₀.card_dvd
        rwa [hA₀_card, card_interval] at h1
      have hsum_dvd_ksβ : (ks + kr) ∣ ks * (n / α) := by
        obtain ⟨q, hq⟩ := hα₀_dvd_nd
        have hmul_n : (n / (ks + kr)) * (ks + kr) = n := Nat.div_mul_cancel hd_dvd_n
        have h1 : (α / ks) * ((ks + kr) * q) = (α / ks) * (ks * (n / α)) := by
          have hL : (α / ks) * ((ks + kr) * q) = n := by
            calc
              (α / ks) * ((ks + kr) * q) = ((α / ks) * q) * (ks + kr) := by
                rw [mul_comm (ks + kr) q, mul_assoc]
              _ = (n / (ks + kr)) * (ks + kr) := by rw [← hq]
              _ = n := hmul_n
          have hR : (α / ks) * (ks * (n / α)) = n := by
            rw [← mul_assoc, Nat.div_mul_cancel hks_dvd_α, Nat.mul_div_cancel' hdvd_αn]
          exact hL.trans hR.symm
        exact ⟨q, (Nat.eq_of_mul_eq_mul_left hα₀_pos h1).symm⟩
      have hkr_in : kr ∈ validRiftSizes α n ks :=
        (mem_validRiftSizes hα hn hdvd_αn hks_in).mpr
          ⟨hks_dvd_kr, hsum_dvd_ksβ, ⟨fun h ↦ absurd h hks_ne_α, fun h ↦ absurd h (by omega)⟩⟩
      rcases hout with h1 | h2
      · exact h1 hks_in
      · exact h2 hkr_in

/-- Lemma: exact enumeration formula
$|\mathcal{T}(\alpha, [n])| = \sum_{k_s \in \mathcal{S}} \sum_{k_r \in \mathcal{R}_{k_s}}
\Psi_{(\alpha, [n], (k_s, k_r))}$ for all $\alpha, n \in \mathbb{Z}^+$. -/
theorem lemma_tightBound {α n : ℕ} (hα : 0 < α) (hn : 0 < n) :
    (tilings α (interval n)).card =
      ∑ ks ∈ validSegSizes α, ∑ kr ∈ validRiftSizes α n ks, psiCount α n ks kr := by
  by_cases hdvd : α ∣ n
  · -- Partition `tilings α (interval n)` by `⟨firstSegSize p.1 n, firstRiftSize p.1 n⟩`
    let pairTag : Finset ℤ × Finset ℤ → (_ : ℕ) × ℕ :=
      fun p ↦ ⟨firstSegSize p.1 n, firstRiftSize p.1 n⟩
    let validPairs : Finset ((_ : ℕ) × ℕ) :=
      (validSegSizes α).sigma (validRiftSizes α n)
    have hmaps : ∀ p ∈ tilings α (interval n), pairTag p ∈ validPairs := by
      intro p hp
      have hne : (tilingsWithSegRift α n (firstSegSize p.1 n) (firstRiftSize p.1 n)).Nonempty :=
        ⟨p, mem_tilingsWithSegRift.mpr ⟨hp, rfl, rfl⟩⟩
      have hmem_pair : firstSegSize p.1 n ∈ validSegSizes α ∧
          firstRiftSize p.1 n ∈ validRiftSizes α n (firstSegSize p.1 n) := by
        by_contra hnot
        rw [not_and_or] at hnot
        have hemp := (lemma_recurUpperBound (ks := firstSegSize p.1 n)
          (kr := firstRiftSize p.1 n) hα hn).2 hnot
        rw [hemp] at hne
        exact Finset.not_nonempty_empty hne
      exact Finset.mem_sigma.mpr hmem_pair
    have hcard_eq := Finset.card_eq_sum_card_fiberwise (f := pairTag)
      (s := tilings α (interval n)) (t := validPairs) hmaps
    rw [hcard_eq, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ks hks ↦ Finset.sum_congr rfl fun kr hkr ↦ ?_
    have hfilt : (tilings α (interval n)).filter (fun p ↦ pairTag p = ⟨ks, kr⟩) =
        tilingsWithSegRift α n ks kr := by
      ext p
      simp only [Finset.mem_filter, mem_tilingsWithSegRift, pairTag, Sigma.mk.inj_iff, heq_eq_eq]
    rw [hfilt]
    rcases eq_or_ne kr 0 with rfl | hkr_ne0
    · have hks_α : ks = α := ((mem_validRiftSizes hα hn hdvd hks).mp hkr).2.2.mpr rfl
      subst hks_α
      rw [card_tilingsWithSegRift_zero_eq_one hα hn hdvd, psiCount_of_zero hα hn hdvd]
    · exact ((lemma_recurUpperBound hα hn).1 hdvd hks hkr hkr_ne0).2.symm
  · have hemp : tilings α (interval n) = ∅ :=
      tilings_eq_empty_of_not_dvd (by rwa [card_interval])
    rw [hemp, Finset.card_empty]
    symm
    refine Finset.sum_eq_zero fun ks _ ↦ Finset.sum_eq_zero fun kr _ ↦ psiCount_of_not_dvd hdvd

/-- Lemma: $|\mathcal{T}(\alpha, [n])| \ge
\sum_{k_s \in \mathcal{S}} \sum_{k_r \in \mathcal{R}_{k_s}} \Psi_{(\alpha, [n], (k_s, k_r))}$
for all $\alpha, n \in \mathbb{Z}^+$. -/
theorem lemma_lowerBound {α n : ℕ} (hα : 0 < α) (hn : 0 < n) :
    ∑ ks ∈ validSegSizes α, ∑ kr ∈ validRiftSizes α n ks, psiCount α n ks kr ≤
      (tilings α (interval n)).card :=
  (lemma_tightBound hα hn).ge

end Papers.arxiv_2303_06717
