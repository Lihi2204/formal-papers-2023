module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Anari, Moses Charikar, Prasanna
   Ramakrishnan, "Distortion in metric matching with ordinal preferences", arXiv:2305.12119,
   https://arxiv.org/abs/2305.12119, DOI: https://doi.org/10.1145/3580507.3597740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12119.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bourgain's Conic Cut-Metric Embedding

Self-contained proof of Bourgain's `O(log |α|)` embedding of any finite pseudometric space into a
conic combination of cut metrics (`cutDist S`), used in Section 6 (`prop:log-factors`) and
Section 7 (`thm:high-prob`) of `arXiv:2305.12119`.

## Main results

- `l1_eq_conic_cutMetric`: every 1-dimensional `ℓ₁` seminorm `|f x - f y|` on a finite type is
  an exact nonnegative linear combination of cut metrics `cutDist S x y`.
- `bourgain_cut_embedding`: every finite pseudometric `d` on `α` satisfies
  `∑ S, γ S * cutDist S x y ≤ dist x y ≤ 72 * (⌊log₂ |α|⌋ + 1) * ∑ S, γ S * cutDist S x y`
  for some nonnegative weights `γ : Finset α → ℝ`.

## References

- J. Bourgain, *On Lipschitz embedding of finite metric spaces in Hilbert space*, Israel J. Math.
  52 (1985), 46–52.
- N. Anari, M. Charikar, P. Ramakrishnan, *Distortion in metric matching with ordinal preferences*,
  EC 2023 / `arXiv:2305.12119`, Sections 6 and 7.
-/

public section

namespace Papers.arxiv_2305_12119

open Finset

private theorem telescoping_fin_Ico {N : ℕ} (g : Fin N → ℝ) {i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    ∑ r ∈ Finset.Ico i j,
      (if h : r + 1 < N then g ⟨r + 1, h⟩ - g ⟨r, by omega⟩ else 0) =
      g ⟨j, hj⟩ - g ⟨i, lt_of_le_of_lt hij hj⟩ := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    simp
  | succ j ih =>
    by_cases hij' : i ≤ j
    · rw [Finset.sum_Ico_succ_top hij', ih hij' (by omega)]
      simp only [hj, ↓reduceDIte]
      ring
    · have hi : i = j + 1 := by omega
      subst hi
      simp

/-- Every 1-dimensional `ℓ₁` pseudometric `|f x - f y|` on a finite type `α` is an exact conic
combination of cut metrics `cutDist S x y` (`S : Finset α`). -/
theorem l1_eq_conic_cutMetric {α : Type*} [Fintype α] (f : α → ℝ) :
    ∃ γ : Finset α → ℝ, (∀ S, 0 ≤ γ S) ∧
      ∀ x y : α, |f x - f y| = ∑ S : Finset α, γ S * cutDist S x y := by
  classical
  let N := Fintype.card α
  let e : Fin N ≃ α := (Fintype.equivFin α).symm
  let σ : Equiv.Perm (Fin N) := Tuple.sort (f ∘ e)
  let g : Fin N → ℝ := fun r ↦ f (e (σ r))
  have hg_mono : Monotone g := Tuple.monotone_sort (f ∘ e)
  let cutOf : Fin N → Finset α := fun r ↦
    Finset.univ.filter fun z : α ↦ (σ.symm (e.symm z)).val ≤ r.val
  let w : Fin N → ℝ := fun r ↦
    if h : r.val + 1 < N then g ⟨r.val + 1, h⟩ - g r else 0
  have hw_nonneg : ∀ r : Fin N, 0 ≤ w r := by
    intro r
    dsimp only [w]
    split_ifs with h
    · have hle : g r ≤ g ⟨r.val + 1, h⟩ := hg_mono (show r ≤ ⟨r.val + 1, h⟩ from Nat.le_succ _)
      linarith
    · exact le_rfl
  let γ : Finset α → ℝ := fun S ↦ ∑ r : Fin N, if cutOf r = S then w r else 0
  refine ⟨γ, fun S ↦ Finset.sum_nonneg fun r _ ↦ by split_ifs <;> [exact hw_nonneg r; exact le_rfl],
    ?_⟩
  have hsum_eq : ∀ x y : α,
      ∑ S : Finset α, γ S * cutDist S x y = ∑ r : Fin N, w r * cutDist (cutOf r) x y := by
    intro x y
    calc
      ∑ S : Finset α, γ S * cutDist S x y
          = ∑ S : Finset α, ∑ r : Fin N, (if cutOf r = S then w r else 0) * cutDist S x y := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [Finset.sum_mul]
      _ = ∑ r : Fin N, ∑ S : Finset α, (if cutOf r = S then w r * cutDist S x y else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
            split_ifs <;> simp
      _ = ∑ r : Fin N, w r * cutDist (cutOf r) x y := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_ite_eq]
            simp
  have hordered : ∀ x y : α,
      (σ.symm (e.symm x)).val ≤ (σ.symm (e.symm y)).val →
      |f x - f y| = ∑ r : Fin N, w r * cutDist (cutOf r) x y := by
    intro x y hij
    let ix : Fin N := σ.symm (e.symm x)
    let iy : Fin N := σ.symm (e.symm y)
    have hfx : f x = g ix := by simp [g, ix]
    have hfy : f y = g iy := by simp [g, iy]
    have hgle : g ix ≤ g iy := hg_mono hij
    have habs : |f x - f y| = g iy - g ix := by
      rw [hfx, hfy, abs_of_nonpos (by linarith)]
      ring
    rw [habs]
    have hcut_val : ∀ r : Fin N,
        w r * cutDist (cutOf r) x y =
          if ix.val ≤ r.val ∧ r.val < iy.val then w r else 0 := by
      intro r
      by_cases h1 : ix.val ≤ r.val ∧ r.val < iy.val
      · have hx_in : x ∈ cutOf r := by
          simp only [cutOf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact h1.1
        have hy_out : y ∉ cutOf r := by
          simp only [cutOf, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          exact h1.2
        have hcd : cutDist (cutOf r) x y = 1 :=
          (cutDist_eq_one_iff (cutOf r) x y).2 (by simp [hx_in, hy_out])
        simp [h1, hcd]
      · have hsame : (x ∈ cutOf r) = (y ∈ cutOf r) := by
          simp only [cutOf, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff]
          change ix.val ≤ r.val ↔ iy.val ≤ r.val
          constructor
          · intro hx; exact le_of_not_gt fun hy ↦ h1 ⟨hx, hy⟩
          · intro hy; exact le_trans hij hy
        have hcd : cutDist (cutOf r) x y = 0 := (cutDist_eq_zero_iff (cutOf r) x y).2 hsame
        simp only [hcd, mul_zero, h1, ↓reduceIte]
    simp_rw [hcut_val]
    have hbij : ∑ r : Fin N, (if ix.val ≤ r.val ∧ r.val < iy.val then w r else 0) =
        ∑ r ∈ Finset.Ico ix.val iy.val,
          (if h : r + 1 < N then g ⟨r + 1, h⟩ - g ⟨r, by omega⟩ else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun r _ ↦ r.val) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Finset.mem_Ico.2 hr
      · intro r₁ _ r₂ _ hEq; exact Fin.ext hEq
      · intro m hm
        have hmlt : m < N := lt_trans (Finset.mem_Ico.1 hm).2 iy.isLt
        exact ⟨⟨m, hmlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_Ico.1 hm⟩, rfl⟩
      · intro r _; rfl
    rw [hbij, telescoping_fin_Ico g hij iy.isLt]
  intro x y
  rw [hsum_eq]
  rcases le_total (σ.symm (e.symm x)).val (σ.symm (e.symm y)).val with hxy | hyx
  · exact hordered x y hxy
  · rw [abs_sub_comm]
    have hcomm : ∑ r : Fin N, w r * cutDist (cutOf r) x y =
        ∑ r : Fin N, w r * cutDist (cutOf r) y x :=
      Finset.sum_congr rfl fun r _ ↦ by rw [cutDist_comm]
    rw [hcomm]
    exact hordered y x hyx

/-! ### Product distribution identities over finite subsets -/

private def subsetProb {α : Type*} [DecidableEq α] (q : ℝ) (U A : Finset α) : ℝ :=
  q ^ A.card * (1 - q) ^ (U \ A).card

private theorem sum_powerset_subsetProb {α : Type*} [DecidableEq α] (q : ℝ) (U : Finset α) :
    ∑ A ∈ U.powerset, subsetProb q U A = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [subsetProb]
  | @insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ A ∈ U.powerset, subsetProb q (insert a U) A =
          (1 - q) * ∑ A ∈ U.powerset, subsetProb q U A := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.1 hA h)
        have hsdiff : insert a U \ A = insert a (U \ A) := Finset.insert_sdiff_of_notMem _ haA
        have hanot : a ∉ U \ A := fun h ↦ ha (Finset.mem_sdiff.1 h).1
        unfold subsetProb
        rw [hsdiff, Finset.card_insert_of_notMem hanot, pow_succ]
        ring
      have h2 : ∑ A ∈ U.powerset.image (insert a), subsetProb q (insert a U) A =
          q * ∑ A ∈ U.powerset, subsetProb q U A := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.1 hA h)
          have hsdiff : insert a U \ insert a A = U \ A := by
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hzU, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact ⟨hzU, fun h ↦ hnot (Or.inr h)⟩
            · rintro ⟨hzU, hzA⟩
              exact ⟨Or.inr hzU, fun h ↦ h.elim (fun he ↦ ha (he ▸ hzU)) hzA⟩
          unfold subsetProb
          rw [hsdiff, Finset.card_insert_of_notMem haA, pow_succ]
          ring
        · intro A₁ hA₁ A₂ hA₂ hEq
          have ha1 : a ∉ A₁ := fun h ↦ ha (Finset.mem_powerset.1 hA₁ h)
          have ha2 : a ∉ A₂ := fun h ↦ ha (Finset.mem_powerset.1 hA₂ h)
          ext z
          by_cases hza : z = a
          · subst hza; simp [ha1, ha2]
          · have := Finset.ext_iff.1 hEq z
            simpa [Finset.mem_insert, hza] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      rcases Finset.mem_image.1 hA2 with ⟨B, _, rfl⟩
      exact ha (Finset.mem_powerset.1 hA1 (Finset.mem_insert_self a B))

private theorem subsetProb_union_disjoint {α : Type*} [DecidableEq α] (q : ℝ)
    {U V A B : Finset α} (hUV : Disjoint U V) (hAU : A ⊆ U) (hBV : B ⊆ V) :
    subsetProb q (U ∪ V) (A ∪ B) = subsetProb q U A * subsetProb q V B := by
  have hAB : Disjoint A B := Disjoint.mono hAU hBV hUV
  have hsd : (U ∪ V) \ (A ∪ B) = (U \ A) ∪ (V \ B) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨hzU | hzV, hA, hB⟩
      · exact Or.inl ⟨hzU, hA⟩
      · exact Or.inr ⟨hzV, hB⟩
    · rintro (⟨hzU, hA⟩ | ⟨hzV, hB⟩)
      · exact ⟨Or.inl hzU, hA, fun hB ↦ Finset.disjoint_left.1 hUV hzU (hBV hB)⟩
      · exact ⟨Or.inr hzV, fun hA ↦ Finset.disjoint_left.1 hUV (hAU hA) hzV, hB⟩
  have hsd_disj : Disjoint (U \ A) (V \ B) :=
    Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hUV
  unfold subsetProb
  rw [Finset.card_union_of_disjoint hAB, hsd, Finset.card_union_of_disjoint hsd_disj,
    pow_add, pow_add]
  ring

private theorem sum_subsetProb_avoid_hit {α : Type*} [Fintype α] [DecidableEq α]
    (q : ℝ) {B₁ B₂ : Finset α} (hdisj : Disjoint B₁ B₂) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset α ↦ Disjoint A B₁ ∧ (A ∩ B₂).Nonempty),
      subsetProb q Finset.univ A =
      (1 - q) ^ B₁.card * (1 - (1 - q) ^ B₂.card) := by
  let R : Finset α := (B₁ ∪ B₂)ᶜ
  have hR_disj : Disjoint (B₁ ∪ B₂) R := disjoint_compl_right
  have hB2_R : Disjoint B₂ R := Disjoint.mono_left Finset.subset_union_right hR_disj
  have hB1_B2R : Disjoint B₁ (B₂ ∪ R) := by
    rw [Finset.disjoint_union_right]
    exact ⟨hdisj, Disjoint.mono_left Finset.subset_union_left hR_disj⟩
  have hcover : B₁ ∪ (B₂ ∪ R) = Finset.univ := by
    ext z
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true, R]
    tauto
  have hbij :
      ∑ A ∈ Finset.univ.filter (fun A : Finset α ↦ Disjoint A B₁ ∧ (A ∩ B₂).Nonempty),
        subsetProb q Finset.univ A =
      ∑ p ∈ (B₂.powerset.erase ∅) ×ˢ R.powerset,
        subsetProb q Finset.univ (p.1 ∪ p.2) := by
    refine Finset.sum_bij (fun A _ ↦ (A ∩ B₂, A ∩ R)) ?_ ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      refine Finset.mem_product.2 ⟨?_, Finset.mem_powerset.2 Finset.inter_subset_right⟩
      exact Finset.mem_erase.2
        ⟨Finset.nonempty_iff_ne_empty.1 hA.2, Finset.mem_powerset.2 Finset.inter_subset_right⟩
    · intro A₁ hA₁ A₂ hA₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hA₂
      have h1 : A₁ ∩ B₂ = A₂ ∩ B₂ := congrArg Prod.fst hEq
      have h2 : A₁ ∩ R = A₂ ∩ R := congrArg Prod.snd hEq
      ext z
      by_cases hz1 : z ∈ B₁
      · have h1' : z ∉ A₁ := Finset.disjoint_right.1 hA₁.1 hz1
        have h2' : z ∉ A₂ := Finset.disjoint_right.1 hA₂.1 hz1
        simp [h1', h2']
      · by_cases hz2 : z ∈ B₂
        · have := Finset.ext_iff.1 h1 z
          simpa [Finset.mem_inter, hz2] using this
        · have hzR : z ∈ R := by simp [R, hz1, hz2]
          have := Finset.ext_iff.1 h2 z
          simpa [Finset.mem_inter, hzR] using this
    · intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      have hp1_ne : p.1 ≠ ∅ := (Finset.mem_erase.1 hp1).1
      have hp1_sub : p.1 ⊆ B₂ := Finset.mem_powerset.1 (Finset.mem_erase.1 hp1).2
      have hp2_sub : p.2 ⊆ R := Finset.mem_powerset.1 hp2
      refine ⟨p.1 ∪ p.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_union_left]
          exact ⟨Disjoint.mono_left hp1_sub hdisj.symm,
            Disjoint.mono_left hp2_sub (Disjoint.mono_left Finset.subset_union_left hR_disj).symm⟩
        · have hsub : p.1 ⊆ (p.1 ∪ p.2) ∩ B₂ := by
            intro z hz; exact Finset.mem_inter.2 ⟨Finset.mem_union_left _ hz, hp1_sub hz⟩
          exact (Finset.nonempty_iff_ne_empty.2 hp1_ne).mono hsub
      · apply Prod.ext
        · ext z
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hz2⟩
            · exact h1
            · exact absurd hz2 (Finset.disjoint_right.1 hB2_R (hp2_sub h2))
          · intro h1; exact ⟨Or.inl h1, hp1_sub h1⟩
        · ext z
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h2, hzR⟩
            · exact absurd (hp1_sub h1) (Finset.disjoint_right.1 hB2_R hzR)
            · exact h2
          · intro h2; exact ⟨Or.inr h2, hp2_sub h2⟩
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      have hdecomp : A = A ∩ B₂ ∪ A ∩ R := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_compl]
        constructor
        · intro hzA
          have hz1 : z ∉ B₁ := Finset.disjoint_left.1 hA.1 hzA
          by_cases hz2 : z ∈ B₂
          · exact Or.inl ⟨hzA, hz2⟩
          · exact Or.inr ⟨hzA, by simp [hz1, hz2]⟩
        · rintro (⟨hzA, _⟩ | ⟨hzA, _⟩) <;> exact hzA
      congr 1
  rw [hbij, Finset.sum_product]
  have hfactor : ∀ A₂ ∈ B₂.powerset.erase ∅, ∀ A₃ ∈ R.powerset,
      subsetProb q Finset.univ (A₂ ∪ A₃) =
        (1 - q) ^ B₁.card * (subsetProb q B₂ A₂ * subsetProb q R A₃) := by
    intro A₂ hA₂ A₃ hA₃
    have h2sub : A₂ ⊆ B₂ := Finset.mem_powerset.1 (Finset.mem_erase.1 hA₂).2
    have h3sub : A₃ ⊆ R := Finset.mem_powerset.1 hA₃
    have h23 : A₂ ∪ A₃ ⊆ B₂ ∪ R := Finset.union_subset_union h2sub h3sub
    rw [← hcover, ← Finset.empty_union (A₂ ∪ A₃),
      subsetProb_union_disjoint q hB1_B2R (Finset.empty_subset B₁) h23,
      subsetProb_union_disjoint q hB2_R h2sub h3sub]
    simp [subsetProb]
  calc
    ∑ A₂ ∈ B₂.powerset.erase ∅, ∑ A₃ ∈ R.powerset, subsetProb q Finset.univ (A₂ ∪ A₃)
        = ∑ A₂ ∈ B₂.powerset.erase ∅, ∑ A₃ ∈ R.powerset,
            (1 - q) ^ B₁.card * (subsetProb q B₂ A₂ * subsetProb q R A₃) :=
          Finset.sum_congr rfl fun A₂ hA₂ ↦ Finset.sum_congr rfl fun A₃ hA₃ ↦ hfactor A₂ hA₂ A₃ hA₃
    _ = (1 - q) ^ B₁.card *
          ((∑ A₂ ∈ B₂.powerset.erase ∅, subsetProb q B₂ A₂) *
            ∑ A₃ ∈ R.powerset, subsetProb q R A₃) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A₂ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = (1 - q) ^ B₁.card * (1 - (1 - q) ^ B₂.card) := by
          rw [sum_powerset_subsetProb q R, mul_one]
          have hsum2 : ∑ A₂ ∈ B₂.powerset.erase ∅, subsetProb q B₂ A₂ =
              1 - (1 - q) ^ B₂.card := by
            have hadd := Finset.add_sum_erase B₂.powerset (subsetProb q B₂)
              (Finset.empty_mem_powerset B₂)
            rw [sum_powerset_subsetProb q B₂] at hadd
            have hempty : subsetProb q B₂ ∅ = (1 - q) ^ B₂.card := by simp [subsetProb]
            linarith
          rw [hsum2]

/-! ### Elementary exponential probability lower bound -/

private theorem avoid_hit_prob_ge {t a b : ℕ} (ht : 1 ≤ t) (ha : a ≤ 2 ^ t) (hb : 2 ^ (t - 1) ≤ b) :
    (1 / 24 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ t) ^ a * (1 - (1 - (1 / 2 : ℝ) ^ t) ^ b) := by
  let q : ℝ := (1 / 2 : ℝ) ^ t
  have hq_pos : 0 < q := by positivity
  have hq_le_half : q ≤ 1 / 2 := by
    have hpow : (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    simpa [q] using hpow
  have h1mq_pos : 0 < 1 - q := by linarith
  -- Lower bound `(1 - q)^a ≥ 1 / 8` via `1 - q ≥ exp (-2 q)`.
  have h1mq_ge : Real.exp (-2 * q) ≤ 1 - q := by
    have hmul : 1 ≤ (1 - q) * (1 + 2 * q) := by
      have : (1 - q) * (1 + 2 * q) - 1 = q * (1 - 2 * q) := by ring
      have hnn : 0 ≤ q * (1 - 2 * q) := mul_nonneg (le_of_lt hq_pos) (by linarith)
      linarith
    have hexp : 1 + 2 * q ≤ Real.exp (2 * q) := by
      have := Real.add_one_le_exp (2 * q)
      linarith
    have h1 : 1 ≤ (1 - q) * Real.exp (2 * q) :=
      le_trans hmul (mul_le_mul_of_nonneg_left hexp (le_of_lt h1mq_pos))
    have hpos_e : 0 < Real.exp (2 * q) := Real.exp_pos _
    rw [show -2 * q = -(2 * q) by ring, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ hpos_e).2 (by linarith)
  have haq_le : (a : ℝ) * q ≤ 1 := by
    have ha' : (a : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast ha
    calc
      (a : ℝ) * q ≤ (2 : ℝ) ^ t * (1 / 2 : ℝ) ^ t :=
        mul_le_mul_of_nonneg_right ha' (le_of_lt hq_pos)
      _ = (2 * (1 / 2 : ℝ)) ^ t := by rw [← mul_pow]
      _ = 1 := by norm_num
  have hpow_a : (1 / 8 : ℝ) ≤ (1 - q) ^ a := by
    have h1 : Real.exp (-2) ≤ (1 - q) ^ a := by
      calc
        Real.exp (-2) ≤ Real.exp ((a : ℝ) * (-2 * q)) := by
          apply Real.exp_le_exp.2; linarith
        _ = (Real.exp (-2 * q)) ^ a := by rw [Real.exp_nat_mul]
        _ ≤ (1 - q) ^ a := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1mq_ge a
    have hexp2_le : Real.exp 2 ≤ 8 := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hsq]
      nlinarith [Real.exp_pos 1]
    have h8 : (1 / 8 : ℝ) ≤ Real.exp (-2) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 2) hexp2_le
    exact le_trans h8 h1
  -- Upper bound `(1 - q)^b ≤ 2 / 3` via `1 - q ≤ exp (-q)`.
  have hbq_ge : (1 / 2 : ℝ) ≤ (b : ℝ) * q := by
    have hb' : (2 : ℝ) ^ (t - 1) ≤ (b : ℝ) := by exact_mod_cast hb
    have hprod : (2 : ℝ) ^ (t - 1) * q = 1 / 2 := by
      have hpow : q = (1 / 2 : ℝ) ^ (t - 1) * (1 / 2) := by
        dsimp only [q]
        rw [← pow_succ, Nat.sub_add_cancel ht]
      rw [hpow, ← mul_assoc, ← mul_pow]
      norm_num
    calc
      (1 / 2 : ℝ) = (2 : ℝ) ^ (t - 1) * q := hprod.symm
      _ ≤ (b : ℝ) * q := mul_le_mul_of_nonneg_right hb' (le_of_lt hq_pos)
  have hpow_b : (1 / 3 : ℝ) ≤ 1 - (1 - q) ^ b := by
    have h1 : (1 - q) ^ b ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have hle : 1 - q ≤ Real.exp (-q) := by
        have := Real.add_one_le_exp (-q)
        linarith
      calc
        (1 - q) ^ b ≤ (Real.exp (-q)) ^ b := pow_le_pow_left₀ (le_of_lt h1mq_pos) hle b
        _ = Real.exp ((b : ℝ) * (-q)) := (Real.exp_nat_mul (-q) b).symm
        _ ≤ Real.exp (-(1 / 2 : ℝ)) := by apply Real.exp_le_exp.2; linarith
    have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    have hinv : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      rw [Real.exp_neg]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) hexp_half
      linarith
    linarith
  nlinarith

/-! ### Bourgain's conic cut-metric embedding theorem -/

private noncomputable def setDist {α : Type*} (d : PseudoMetricSpace α)
    (A : Finset α) (x : α) : ℝ :=
  if h : A.Nonempty then (A.image fun a ↦ @dist α d.toDist x a).min' (h.image _) else 0

private theorem setDist_le {α : Type*} (d : PseudoMetricSpace α)
    {A : Finset α} {a : α} (ha : a ∈ A) (x : α) :
    setDist d A x ≤ @dist α d.toDist x a := by
  have hne : A.Nonempty := ⟨a, ha⟩
  unfold setDist
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨a, ha, rfl⟩)

private theorem le_setDist_iff {α : Type*} (d : PseudoMetricSpace α)
    {A : Finset α} (hA : A.Nonempty) (x : α) (r : ℝ) :
    r ≤ setDist d A x ↔ ∀ a ∈ A, r ≤ @dist α d.toDist x a := by
  unfold setDist
  simp only [hA, ↓reduceDIte, Finset.le_min'_iff, Finset.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

private theorem abs_setDist_sub_le {α : Type*} (d : PseudoMetricSpace α)
    (A : Finset α) (x y : α) :
    |setDist d A x - setDist d A y| ≤ @dist α d.toDist x y := by
  by_cases hA : A.Nonempty
  · have hxy : setDist d A x ≤ @dist α d.toDist x y + setDist d A y := by
      have hm := Finset.min'_mem (A.image fun a ↦ @dist α d.toDist y a) (hA.image _)
      rcases Finset.mem_image.1 hm with ⟨a, ha, hEq⟩
      have hdy : setDist d A y = @dist α d.toDist y a := by
        unfold setDist; simp only [hA, ↓reduceDIte, hEq]
      calc
        setDist d A x ≤ @dist α d.toDist x a := setDist_le d ha x
        _ ≤ @dist α d.toDist x y + @dist α d.toDist y a := d.dist_triangle x y a
        _ = @dist α d.toDist x y + setDist d A y := by rw [hdy]
    have hyx : setDist d A y ≤ @dist α d.toDist x y + setDist d A x := by
      have hm := Finset.min'_mem (A.image fun a ↦ @dist α d.toDist x a) (hA.image _)
      rcases Finset.mem_image.1 hm with ⟨a, ha, hEq⟩
      have hdx : setDist d A x = @dist α d.toDist x a := by
        unfold setDist; simp only [hA, ↓reduceDIte, hEq]
      calc
        setDist d A y ≤ @dist α d.toDist y a := setDist_le d ha y
        _ ≤ @dist α d.toDist y x + @dist α d.toDist x a := d.dist_triangle y x a
        _ = @dist α d.toDist x y + setDist d A x := by rw [d.dist_comm y x, hdx]
    rw [abs_le]
    constructor <;> linarith
  · unfold setDist
    simp only [hA, ↓reduceDIte, sub_self, abs_zero]
    exact @dist_nonneg α d x y

/-- Bourgain's conic cut-metric embedding (`Bourgain 1985`; used in Section 6 `prop:log-factors`
and Section 7 `thm:high-prob` of `arXiv:2305.12119`): every finite pseudometric space `(α, d)` is
approximated within a factor `72 * (⌊log₂ |α|⌋ + 1)` by a nonnegative linear combination of cut
metrics `cutDist S`. -/
theorem bourgain_cut_embedding {α : Type*} [Fintype α]
    (d : PseudoMetricSpace α) :
    ∃ γ : Finset α → ℝ, (∀ S, 0 ≤ γ S) ∧
      ∀ x y : α,
        ∑ S : Finset α, γ S * cutDist S x y ≤ @dist α d.toDist x y ∧
        @dist α d.toDist x y ≤
          72 * ((Nat.log 2 (Fintype.card α) : ℝ) + 1) * ∑ S : Finset α, γ S * cutDist S x y := by
  classical
  let N := Fintype.card α
  by_cases hN : N ≤ 1
  · refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun x y ↦ ?_⟩
    have hxy : x = y := by
      have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1 hN
      exact Subsingleton.elim x y
    subst hxy
    simp
  · push Not at hN
    let tMax : ℕ := Nat.log 2 N + 1
    have htMax_pos : 0 < tMax := by positivity
    have htMax_posR : (0 : ℝ) < tMax := by exact_mod_cast htMax_pos
    let q : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) ^ t
    have hprob_nonneg : ∀ t ∈ Finset.Icc 1 tMax, ∀ A : Finset α,
        0 ≤ subsetProb (q t) Finset.univ A := by
      intro t ht A
      have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
      have hq_le : q t ≤ 1 / 2 := by
        have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) ht1
        simpa [q] using this
      unfold subsetProb
      have h1 : 0 ≤ q t := by positivity
      have h2 : 0 ≤ 1 - q t := by linarith
      positivity
    -- Express each `|setDist d A x - setDist d A y|` as a conic combination of cut metrics.
    have hcut_A : ∀ A : Finset α, ∃ γA : Finset α → ℝ, (∀ S, 0 ≤ γA S) ∧
        ∀ x y : α, |setDist d A x - setDist d A y| = ∑ S : Finset α, γA S * cutDist S x y :=
      fun A ↦ l1_eq_conic_cutMetric (setDist d A)
    choose γA hγA_nn hγA_eq using hcut_A
    let γ : Finset α → ℝ := fun S ↦
      ((tMax : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 tMax,
        ∑ A : Finset α, subsetProb (q t) Finset.univ A * γA A S
    have hγ_nn : ∀ S, 0 ≤ γ S := fun S ↦
      mul_nonneg (inv_nonneg.2 (le_of_lt htMax_posR))
        (Finset.sum_nonneg fun t ht ↦ Finset.sum_nonneg fun A _ ↦
          mul_nonneg (hprob_nonneg t ht A) (hγA_nn A S))
    have hF_eq : ∀ x y : α,
        ∑ S : Finset α, γ S * cutDist S x y =
          ((tMax : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 tMax,
            ∑ A : Finset α, subsetProb (q t) Finset.univ A *
              |setDist d A x - setDist d A y| := by
      intro x y
      have h1 : ∑ S : Finset α, γ S * cutDist S x y =
          ((tMax : ℝ)⁻¹) * ∑ S : Finset α, ∑ t ∈ Finset.Icc 1 tMax,
            ∑ A : Finset α, subsetProb (q t) Finset.univ A * (γA A S * cutDist S x y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        dsimp only [γ]
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ ↦ by ring
      rw [h1]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Finset.mul_sum, ← hγA_eq A x y]
    refine ⟨γ, hγ_nn, fun x y ↦ ⟨?_, ?_⟩⟩
    · -- Upper bound: `∑ S, γ S * cutDist S x y ≤ dist x y`.
      rw [hF_eq]
      have hinner : ∀ t ∈ Finset.Icc 1 tMax,
          ∑ A : Finset α, subsetProb (q t) Finset.univ A * |setDist d A x - setDist d A y| ≤
            @dist α d.toDist x y := by
        intro t ht
        calc
          ∑ A : Finset α, subsetProb (q t) Finset.univ A * |setDist d A x - setDist d A y|
              ≤ ∑ A : Finset α, subsetProb (q t) Finset.univ A * @dist α d.toDist x y :=
                Finset.sum_le_sum fun A _ ↦
                  mul_le_mul_of_nonneg_left (abs_setDist_sub_le d A x y) (hprob_nonneg t ht A)
          _ = (∑ A : Finset α, subsetProb (q t) Finset.univ A) * @dist α d.toDist x y := by
                rw [Finset.sum_mul]
          _ = @dist α d.toDist x y := by
                have hpow : (Finset.univ : Finset (Finset α)) =
                    (Finset.univ : Finset α).powerset := by ext A; simp
                rw [hpow, sum_powerset_subsetProb, one_mul]
      calc
        ((tMax : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 tMax,
              ∑ A : Finset α, subsetProb (q t) Finset.univ A * |setDist d A x - setDist d A y|
            ≤ ((tMax : ℝ)⁻¹) * ∑ _t ∈ Finset.Icc 1 tMax, @dist α d.toDist x y :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner)
                (inv_nonneg.2 (le_of_lt htMax_posR))
        _ = ((tMax : ℝ)⁻¹) * ((tMax : ℝ) * @dist α d.toDist x y) := by
              rw [Finset.sum_const, Nat.card_Icc]
              have hcard : tMax + 1 - 1 = tMax := by omega
              rw [hcard, nsmul_eq_mul]
        _ = @dist α d.toDist x y := inv_mul_cancel_left₀ (ne_of_gt htMax_posR) _
    · -- Lower bound: `dist x y ≤ 72 * tMax * ∑ S, γ S * cutDist S x y`.
      rw [hF_eq]
      have htMax_cast : (Nat.log 2 (Fintype.card α) : ℝ) + 1 = (tMax : ℝ) := by
        dsimp only [tMax]; push_cast; rfl
      rw [htMax_cast]
      by_cases hxy0 : @dist α d.toDist x y = 0
      · rw [hxy0]
        have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 tMax,
            ∑ A : Finset α, subsetProb (q t) Finset.univ A * |setDist d A x - setDist d A y| :=
          Finset.sum_nonneg fun t ht ↦ Finset.sum_nonneg fun A _ ↦
            mul_nonneg (hprob_nonneg t ht A) (abs_nonneg _)
        positivity
      · have hxy_pos : 0 < @dist α d.toDist x y :=
          lt_of_le_of_ne (@dist_nonneg α d x y) (Ne.symm hxy0)
        -- Define closed and open metric balls and threshold radii `ρ 0, ..., ρ tMax`.
        let cBall : α → ℝ → Finset α := fun z r ↦
          Finset.univ.filter fun u : α ↦ @dist α d.toDist z u ≤ r
        let oBall : α → ℝ → Finset α := fun z r ↦
          Finset.univ.filter fun u : α ↦ @dist α d.toDist z u < r
        let D_all : Finset ℝ :=
          (Finset.univ.image fun u : α ↦ @dist α d.toDist x u) ∪
            (Finset.univ.image fun u : α ↦ @dist α d.toDist y u)
        have hD_ne : D_all.Nonempty :=
          ⟨@dist α d.toDist x x,
            Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩)⟩
        let Rset : ℕ → Finset ℝ := fun t ↦
          D_all.filter fun r ↦ 2 ^ t ≤ (cBall x r).card ∧ 2 ^ t ≤ (cBall y r).card
        have hR_ne : ∀ t, t < tMax → (Rset t).Nonempty := by
          intro t ht
          have hpow_le : 2 ^ t ≤ N := by
            have hle_log : t ≤ Nat.log 2 N := by omega
            exact le_trans (Nat.pow_le_pow_right (by norm_num) hle_log)
              (Nat.pow_log_le_self 2 (by omega))
          let rmax := D_all.max' hD_ne
          refine ⟨rmax, Finset.mem_filter.2 ⟨Finset.max'_mem D_all hD_ne, ?_, ?_⟩⟩
          · have hcx : cBall x rmax = Finset.univ := by
              ext u
              simp only [cBall, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact Finset.le_max' D_all _ (Finset.mem_union_left _
                (Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩))
            rw [hcx, Finset.card_univ]; exact hpow_le
          · have hcy : cBall y rmax = Finset.univ := by
              ext u
              simp only [cBall, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact Finset.le_max' D_all _ (Finset.mem_union_right _
                (Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩))
            rw [hcy, Finset.card_univ]; exact hpow_le
        let ρ : ℕ → ℝ := fun t ↦
          if ht0 : t = 0 then 0
          else if ht : t < tMax then min ((Rset t).min' (hR_ne t ht)) (@dist α d.toDist x y / 3)
          else @dist α d.toDist x y / 3
        have hρ_le_third : ∀ t ≤ tMax, ρ t ≤ @dist α d.toDist x y / 3 := by
          intro t _
          dsimp only [ρ]
          split_ifs
          · linarith
          · exact min_le_right _ _
          · exact le_rfl
        have hρ_cBall_ge : ∀ t, 1 ≤ t → t ≤ tMax →
            ρ (t - 1) < ρ t →
            2 ^ (t - 1) ≤ (cBall x (ρ (t - 1))).card ∧
              2 ^ (t - 1) ≤ (cBall y (ρ (t - 1))).card := by
          intro t ht1 htM hlt
          by_cases ht1' : t = 1
          · subst ht1'
            have hρ0 : ρ 0 = 0 := by simp [ρ]
            rw [hρ0]
            constructor
            · exact Finset.one_le_card.2 ⟨x, by simp [cBall]⟩
            · exact Finset.one_le_card.2 ⟨y, by simp [cBall]⟩
          · have htm_ne0 : t - 1 ≠ 0 := by omega
            have htm_lt : t - 1 < tMax := by omega
            have hρ_lt_third : ρ (t - 1) < @dist α d.toDist x y / 3 :=
              lt_of_lt_of_le hlt (hρ_le_third t htM)
            have hρ_eq : ρ (t - 1) = (Rset (t - 1)).min' (hR_ne (t - 1) htm_lt) := by
              dsimp only [ρ] at hρ_lt_third ⊢
              simp only [htm_ne0, ↓reduceDIte, htm_lt] at hρ_lt_third ⊢
              exact min_eq_left_of_lt
                (by rwa [min_lt_iff, lt_self_iff_false, or_false] at hρ_lt_third)
            rw [hρ_eq]
            exact (Finset.mem_filter.1 (Finset.min'_mem _ (hR_ne (t - 1) htm_lt))).2
        have hρ_oBall_lt : ∀ t, 1 ≤ t → t ≤ tMax →
            (oBall x (ρ t)).card < 2 ^ t ∨ (oBall y (ρ t)).card < 2 ^ t := by
          intro t ht1 htM
          by_cases htlt : t < tMax
          · by_contra hboth
            push Not at hboth
            have hne_x : (oBall x (ρ t)).Nonempty :=
              Finset.card_pos.1 (lt_of_lt_of_le (by positivity) hboth.1)
            let U := (oBall x (ρ t)).image (fun u ↦ @dist α d.toDist x u) ∪
              (oBall y (ρ t)).image (fun u ↦ @dist α d.toDist y u)
            have hU_ne : U.Nonempty := Finset.Nonempty.inl (hne_x.image _)
            let r' := U.max' hU_ne
            have hr'_in_U : r' ∈ U := Finset.max'_mem U hU_ne
            have hr'_lt : r' < ρ t := by
              rcases Finset.mem_union.1 hr'_in_U with hx' | hy'
              · rcases Finset.mem_image.1 hx' with ⟨u, hu, hEq⟩
                rw [← hEq]; exact (Finset.mem_filter.1 hu).2
              · rcases Finset.mem_image.1 hy' with ⟨u, hu, hEq⟩
                rw [← hEq]; exact (Finset.mem_filter.1 hu).2
            have hr'_in_D : r' ∈ D_all := by
              rcases Finset.mem_union.1 hr'_in_U with hx' | hy'
              · rcases Finset.mem_image.1 hx' with ⟨u, _, hEq⟩
                exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, Finset.mem_univ _, hEq⟩)
              · rcases Finset.mem_image.1 hy' with ⟨u, _, hEq⟩
                exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, Finset.mem_univ _, hEq⟩)
            have hsub_x : oBall x (ρ t) ⊆ cBall x r' := by
              intro u hu
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.le_max' U _ ?_⟩
              exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, hu, rfl⟩)
            have hsub_y : oBall y (ρ t) ⊆ cBall y r' := by
              intro u hu
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.le_max' U _ ?_⟩
              exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, hu, rfl⟩)
            have hr'_in_R : r' ∈ Rset t := Finset.mem_filter.2 ⟨hr'_in_D,
              le_trans hboth.1 (Finset.card_le_card hsub_x),
              le_trans hboth.2 (Finset.card_le_card hsub_y)⟩
            have hmin_le : (Rset t).min' (hR_ne t htlt) ≤ r' := Finset.min'_le _ _ hr'_in_R
            have hρ_le_min : ρ t ≤ (Rset t).min' (hR_ne t htlt) := by
              have ht0 : t ≠ 0 := by omega
              dsimp only [ρ]
              simp only [ht0, ↓reduceDIte, htlt, min_le_left]
            linarith
          · have ht_eq : t = tMax := by omega
            subst ht_eq
            left
            calc
              (oBall x (ρ tMax)).card ≤ (Finset.univ : Finset α).card := Finset.card_le_univ _
              _ = N := Finset.card_univ
              _ < 2 ^ tMax := Nat.lt_pow_succ_log_self (by norm_num) N
        -- Stepwise expectation bound at each scale `t ∈ Icc 1 tMax`.
        have hstep : ∀ t ∈ Finset.Icc 1 tMax,
            (1 / 24 : ℝ) * (ρ t - ρ (t - 1)) ≤
              ∑ A : Finset α, subsetProb (q t) Finset.univ A *
                |setDist d A x - setDist d A y| := by
          intro t ht
          rcases Finset.mem_Icc.1 ht with ⟨ht1, htM⟩
          by_cases hlt : ρ (t - 1) < ρ t
          · have ⟨hcx, hcy⟩ := hρ_cBall_ge t ht1 htM hlt
            have hdisj_xy : Disjoint (oBall x (ρ t)) (cBall y (ρ (t - 1))) := by
              rw [Finset.disjoint_left]
              intro u hux huy
              have h1 : @dist α d.toDist x u < ρ t := (Finset.mem_filter.1 hux).2
              have h2 : @dist α d.toDist y u ≤ ρ (t - 1) := (Finset.mem_filter.1 huy).2
              have htri := d.dist_triangle x u y
              rw [d.dist_comm u y] at htri
              have h3 := hρ_le_third t htM
              have h4 := hρ_le_third (t - 1) (by omega)
              linarith
            have hdisj_yx : Disjoint (oBall y (ρ t)) (cBall x (ρ (t - 1))) := by
              rw [Finset.disjoint_left]
              intro u huy hux
              have h1 : @dist α d.toDist y u < ρ t := (Finset.mem_filter.1 huy).2
              have h2 : @dist α d.toDist x u ≤ ρ (t - 1) := (Finset.mem_filter.1 hux).2
              have htri := d.dist_triangle x u y
              rw [d.dist_comm u y] at htri
              have h3 := hρ_le_third t htM
              have h4 := hρ_le_third (t - 1) (by omega)
              linarith
            rcases hρ_oBall_lt t ht1 htM with hox | hoy
            · let E := Finset.univ.filter
                (fun A : Finset α ↦ Disjoint A (oBall x (ρ t)) ∧ (A ∩ cBall y (ρ (t - 1))).Nonempty)
              have hprob_E : (1 / 24 : ℝ) ≤ ∑ A ∈ E, subsetProb (q t) Finset.univ A := by
                rw [sum_subsetProb_avoid_hit (q t) hdisj_xy]
                exact avoid_hit_prob_ge ht1 (le_of_lt hox) hcy
              have hgap : ∀ A ∈ E, ρ t - ρ (t - 1) ≤ |setDist d A x - setDist d A y| := by
                intro A hA
                rcases (Finset.mem_filter.1 hA).2 with ⟨hdisjA, ⟨a₀, ha₀⟩⟩
                have ha₀A : a₀ ∈ A := (Finset.mem_inter.1 ha₀).1
                have hA_ne : A.Nonempty := ⟨a₀, ha₀A⟩
                have hfx_ge : ρ t ≤ setDist d A x := by
                  rw [le_setDist_iff d hA_ne]
                  intro a haA
                  have hnot : a ∉ oBall x (ρ t) := Finset.disjoint_left.1 hdisjA haA
                  simp only [oBall, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
                  exact hnot
                have hfy_le : setDist d A y ≤ ρ (t - 1) :=
                  le_trans (setDist_le d ha₀A y) (Finset.mem_filter.1 (Finset.mem_inter.1 ha₀).2).2
                have hdiff : ρ t - ρ (t - 1) ≤ setDist d A x - setDist d A y := by linarith
                exact le_trans hdiff (le_abs_self _)
              calc
                (1 / 24 : ℝ) * (ρ t - ρ (t - 1))
                    ≤ (∑ A ∈ E, subsetProb (q t) Finset.univ A) * (ρ t - ρ (t - 1)) :=
                      mul_le_mul_of_nonneg_right hprob_E (by linarith)
                _ = ∑ A ∈ E, subsetProb (q t) Finset.univ A * (ρ t - ρ (t - 1)) :=
                      Finset.sum_mul _ _ _
                _ ≤ ∑ A ∈ E, subsetProb (q t) Finset.univ A * |setDist d A x - setDist d A y| :=
                      Finset.sum_le_sum fun A hA ↦
                        mul_le_mul_of_nonneg_left (hgap A hA) (hprob_nonneg t ht A)
                _ ≤ ∑ A : Finset α, subsetProb (q t) Finset.univ A *
                      |setDist d A x - setDist d A y| :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun A _ _ ↦
                        mul_nonneg (hprob_nonneg t ht A) (abs_nonneg _)
            · let E := Finset.univ.filter
                (fun A : Finset α ↦ Disjoint A (oBall y (ρ t)) ∧ (A ∩ cBall x (ρ (t - 1))).Nonempty)
              have hprob_E : (1 / 24 : ℝ) ≤ ∑ A ∈ E, subsetProb (q t) Finset.univ A := by
                rw [sum_subsetProb_avoid_hit (q t) hdisj_yx]
                exact avoid_hit_prob_ge ht1 (le_of_lt hoy) hcx
              have hgap : ∀ A ∈ E, ρ t - ρ (t - 1) ≤ |setDist d A x - setDist d A y| := by
                intro A hA
                rcases (Finset.mem_filter.1 hA).2 with ⟨hdisjA, ⟨a₀, ha₀⟩⟩
                have ha₀A : a₀ ∈ A := (Finset.mem_inter.1 ha₀).1
                have hA_ne : A.Nonempty := ⟨a₀, ha₀A⟩
                have hfy_ge : ρ t ≤ setDist d A y := by
                  rw [le_setDist_iff d hA_ne]
                  intro a haA
                  have hnot : a ∉ oBall y (ρ t) := Finset.disjoint_left.1 hdisjA haA
                  simp only [oBall, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
                  exact hnot
                have hfx_le : setDist d A x ≤ ρ (t - 1) :=
                  le_trans (setDist_le d ha₀A x) (Finset.mem_filter.1 (Finset.mem_inter.1 ha₀).2).2
                have hdiff : ρ t - ρ (t - 1) ≤ setDist d A y - setDist d A x := by linarith
                rw [abs_sub_comm]
                exact le_trans hdiff (le_abs_self _)
              calc
                (1 / 24 : ℝ) * (ρ t - ρ (t - 1))
                    ≤ (∑ A ∈ E, subsetProb (q t) Finset.univ A) * (ρ t - ρ (t - 1)) :=
                      mul_le_mul_of_nonneg_right hprob_E (by linarith)
                _ = ∑ A ∈ E, subsetProb (q t) Finset.univ A * (ρ t - ρ (t - 1)) :=
                      Finset.sum_mul _ _ _
                _ ≤ ∑ A ∈ E, subsetProb (q t) Finset.univ A * |setDist d A x - setDist d A y| :=
                      Finset.sum_le_sum fun A hA ↦
                        mul_le_mul_of_nonneg_left (hgap A hA) (hprob_nonneg t ht A)
                _ ≤ ∑ A : Finset α, subsetProb (q t) Finset.univ A *
                      |setDist d A x - setDist d A y| :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun A _ _ ↦
                        mul_nonneg (hprob_nonneg t ht A) (abs_nonneg _)
          · push Not at hlt
            have hle0 : (1 / 24 : ℝ) * (ρ t - ρ (t - 1)) ≤ 0 := by linarith
            exact le_trans hle0 (Finset.sum_nonneg fun A _ ↦
              mul_nonneg (hprob_nonneg t ht A) (abs_nonneg _))
        -- Telescope `∑ t ∈ Icc 1 tMax, (ρ t - ρ (t - 1)) = ρ tMax - ρ 0 = dist x y / 3`.
        have htele : ∑ t ∈ Finset.Icc 1 tMax, (ρ t - ρ (t - 1)) = @dist α d.toDist x y / 3 := by
          have hgen : ∀ m : ℕ, ∑ t ∈ Finset.Icc 1 m, (ρ t - ρ (t - 1)) = ρ m - ρ 0 := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
              rw [hIcc, Finset.sum_insert hnot, ih]
              simp only [Nat.add_sub_cancel]
              ring
          rw [hgen tMax]
          have h0 : ρ 0 = 0 := by simp [ρ]
          have hM : ρ tMax = @dist α d.toDist x y / 3 := by
            have ht0 : tMax ≠ 0 := by omega
            simp [ρ, ht0]
          rw [h0, hM, sub_zero]
        have hsum_ge : @dist α d.toDist x y / 72 ≤
            ∑ t ∈ Finset.Icc 1 tMax,
              ∑ A : Finset α, subsetProb (q t) Finset.univ A *
                |setDist d A x - setDist d A y| := by
          calc
            @dist α d.toDist x y / 72 = (1 / 24 : ℝ) * (@dist α d.toDist x y / 3) := by ring
            _ = (1 / 24 : ℝ) * ∑ t ∈ Finset.Icc 1 tMax, (ρ t - ρ (t - 1)) := by rw [htele]
            _ = ∑ t ∈ Finset.Icc 1 tMax, (1 / 24 : ℝ) * (ρ t - ρ (t - 1)) := by rw [Finset.mul_sum]
            _ ≤ ∑ t ∈ Finset.Icc 1 tMax,
                  ∑ A : Finset α, subsetProb (q t) Finset.univ A *
                    |setDist d A x - setDist d A y| := Finset.sum_le_sum hstep
        have hcancel : 72 * (tMax : ℝ) * ((tMax : ℝ)⁻¹ *
            ∑ t ∈ Finset.Icc 1 tMax,
              ∑ A : Finset α, subsetProb (q t) Finset.univ A *
                |setDist d A x - setDist d A y|) =
            72 * ∑ t ∈ Finset.Icc 1 tMax,
              ∑ A : Finset α, subsetProb (q t) Finset.univ A *
                |setDist d A x - setDist d A y| := by
          rw [mul_assoc, mul_inv_cancel_left₀ (ne_of_gt htMax_posR)]
        rw [hcancel]
        linarith

end Papers.arxiv_2305_12119

end
