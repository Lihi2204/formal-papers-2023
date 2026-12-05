module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Jan
   Kretschmann, J. Carlos Mart\'inez Mori, "Parking functions, Fubini rankings, and Boolean
   intervals in the weak order of $\mathfrak{S}_n$", arXiv:2306.14734 (v2),
   https://arxiv.org/abs/2306.14734v2 (DOI: https://doi.org/10.4310/JOC.241216213152). Original
   paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2306_14734.UnitFubiniRanking

/-!
# Fibonacci Enumeration of Weakly Increasing Unit Fubini Rankings

Formalizes the Fibonacci enumeration of weakly increasing unit Fubini rankings
$\mathrm{UFR}_n^{\uparrow}$ from Elder, Harris, Kretschmann, and Martínez Mori (*Parking
functions, Fubini rankings, and Boolean intervals in the weak order of $\mathfrak{S}_n$*,
`arxiv_v2.tex`, Section 3).

Because Mathlib defines `Nat.fib 0 = 0`, `Nat.fib 1 = 1`, `Nat.fib 2 = 1`, and
`Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1)`, `Nat.fib (n + 1)` matches the paper's
convention $F_1 = F_2 = 1$, $F_{n+1} = F_n + F_{n-1}$ (`Nat.fib 2 = 1 = F_2` for $n = 1$,
`Nat.fib 3 = 2 = F_3` for $n = 2$), and additionally agrees at $n = 0$ (`Nat.fib 1 = 1`).

## Main declarations

* `card_unitFubiniRankings_monotone`:
  `((unitFubiniRankings n).filter Monotone).card = Nat.fib (n + 1)`.
* `card_unitFubiniRankings_monotone_succ`: positive-length form for `n + 1`.
* `card_unitFubiniRankings_monotone_one`, `card_unitFubiniRankings_monotone_two`,
  `card_unitFubiniRankings_monotone_three`, `unitFubiniRankings_monotone_fin3_witnesses`,
  `unitFubiniRankings_monotone_fin3_eq`: small-length evaluations and `n = 3` witnesses.

## Source correspondence

* `arxiv_v2.tex`:
  - Section 3 (`\label{thm:fubFib}`, lines 504–523):
    `card_unitFubiniRankings_monotone`, `card_unitFubiniRankings_monotone_succ`,
    `card_unitFubiniRankings_monotone_one`, `card_unitFubiniRankings_monotone_two`.
-/

public section

namespace Papers.arxiv_2306_14734

open Combinatorics

/-! ### Weakly increasing unit Fubini rankings and Fibonacci numbers -/

section FibonacciMonotone

private theorem card_filter_lt_fin {n : ℕ} (b : ℕ) (hbn : b ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < b).card = b := by
  calc (Finset.univ.filter fun j : Fin n ↦ j.1 < b).card
      = (Finset.range b).card := Finset.card_bij (fun j _ ↦ j.1)
          (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_range.mp hx) hbn⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
    _ = b := Finset.card_range b

private theorem isUnitFubiniRanking_snoc_last {n : ℕ} {γ : Fin (n + 1) → Fin (n + 1)}
    (hγ_ufr : IsUnitFubiniRanking γ) :
    IsUnitFubiniRanking
      (Fin.snoc (fun i : Fin (n + 1) ↦ (γ i).castSucc) (Fin.last (n + 1))) := by
  let α : Fin (n + 2) → Fin (n + 2) :=
    Fin.snoc (fun i : Fin (n + 1) ↦ (γ i).castSucc) (Fin.last (n + 1))
  have hα_lt : ∀ j : Fin (n + 1), α j.castSucc < Fin.last (n + 1) := fun j ↦
    Fin.lt_def.mpr (by
      simpa only [α, Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last] using (γ j).isLt)
  have hpref_cast : ∀ v : Fin (n + 1), prefCount α v.castSucc = prefCount γ v := fun v ↦ by
    rw [prefCount_def, prefCount_def]
    refine (Finset.card_bij (fun j _ ↦ j.castSucc) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) (fun k hk ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simp [α, Fin.snoc_castSucc, hj]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rcases Fin.eq_or_lt_of_le (Fin.le_last k) with rfl | hk_lt
      · simp [α, Fin.snoc_last, Fin.ext_iff] at hk; omega
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk_lt.ne
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_inj.mp
          (by simpa [α, Fin.snoc_castSucc] using hk)⟩, rfl⟩
  have hpref_last : prefCount α (Fin.last (n + 1)) = 1 := by
    rw [prefCount_def]
    have hflt : (Finset.univ.filter fun k : Fin (n + 2) ↦ α k = Fin.last (n + 1)) =
        {Fin.last (n + 1)} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
      · rcases Fin.eq_or_lt_of_le (Fin.le_last k) with rfl | hk_lt
        · rfl
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk_lt.ne
          exact absurd hk (hα_lt j).ne
      · subst hk; simp [α]
    rw [hflt, Finset.card_singleton]
  rw [isUnitFubiniRanking_iff_isFubiniRanking_and_prefCount_le_two]
  refine ⟨isFubiniRanking_iff.mpr fun k ↦ ?_, fun v ↦ ?_⟩
  · rcases Fin.eq_or_lt_of_le (Fin.le_last k) with rfl | hk_lt
    · have hflt : (Finset.univ.filter fun j : Fin (n + 2) ↦ α j < α (Fin.last (n + 1))) =
          Finset.univ.erase (Fin.last (n + 1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        refine ⟨fun hj ↦ ⟨fun hjl ↦ by subst hjl; exact lt_irrefl _ hj, trivial⟩,
          fun hj_ne ↦ ?_⟩
        obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hj_ne.1
        simp [α, Fin.snoc_last]
      rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp [Fin.snoc_last]
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hk_lt.ne
      have hflt : (Finset.univ.filter fun j : Fin (n + 2) ↦ α j < α i.castSucc) =
          (Finset.univ.filter fun m : Fin (n + 1) ↦ γ m < γ i).map Fin.castSuccEmb := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.coe_castSuccEmb]
        refine ⟨fun hk ↦ ?_, fun ⟨m, hm, hmk⟩ ↦ ?_⟩
        · rcases Fin.eq_or_lt_of_le (Fin.le_last k) with rfl | hkl
          · simp only [α, Fin.snoc_last, Fin.snoc_castSucc] at hk
            exact absurd hk (not_lt_of_gt (Fin.castSucc_lt_last (γ i)))
          · obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hkl.ne
            exact ⟨m, by simpa [α, Fin.snoc_castSucc] using hk, rfl⟩
        · subst hmk; simpa [α, Fin.snoc_castSucc] using hm
      rw [hflt, Finset.card_map, ← isFubiniRanking_iff.mp hγ_ufr.isFubiniRanking i]
      simp [Fin.snoc_castSucc]
  · rcases Fin.eq_or_lt_of_le (Fin.le_last v) with rfl | hv_lt
    · rw [hpref_last]; omega
    · obtain ⟨w, rfl⟩ := Fin.exists_castSucc_eq.mpr hv_lt.ne
      rw [hpref_cast]; exact hγ_ufr.prefCount_le_two w

private theorem monotone_snoc_last {n : ℕ} {γ : Fin (n + 1) → Fin (n + 1)}
    (hγ_mono : Monotone γ) :
    Monotone (Fin.snoc (fun i : Fin (n + 1) ↦ (γ i).castSucc) (Fin.last (n + 1))) := by
  intro i₁ i₂ hij
  rcases Fin.eq_or_lt_of_le (Fin.le_last i₂) with rfl | hi2
  · rcases Fin.eq_or_lt_of_le (Fin.le_last i₁) with rfl | hi1
    · exact le_rfl
    · obtain ⟨j₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hi1.ne
      simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact Fin.le_last _
  · obtain ⟨j₂, rfl⟩ := Fin.exists_castSucc_eq.mpr hi2.ne
    have hi1 : i₁ ≠ Fin.last (n + 1) := fun h ↦ by
      subst h; exact absurd hij (not_le_of_gt hi2)
    obtain ⟨j₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hi1
    simp only [Fin.snoc_castSucc, Fin.castSucc_le_castSucc_iff]
    exact hγ_mono (Fin.castSucc_le_castSucc_iff.mp hij)

private theorem card_mono_ufr_last_eq {n : ℕ} :
    (((unitFubiniRankings (n + 2)).filter Monotone).filter
        fun α ↦ α (Fin.last (n + 1)) = Fin.last (n + 1)).card =
      ((unitFubiniRankings (n + 1)).filter Monotone).card := by
  refine (Finset.card_bij
    (fun γ _ ↦ Fin.snoc (fun i : Fin (n + 1) ↦ (γ i).castSucc) (Fin.last (n + 1)))
    ?_ ?_ ?_).symm
  · intro γ hγ
    simp only [Finset.mem_filter, mem_unitFubiniRankings] at hγ ⊢
    exact ⟨⟨isUnitFubiniRanking_snoc_last hγ.1, monotone_snoc_last hγ.2⟩,
      by simp [Fin.snoc_last]⟩
  · intro γ₁ _ γ₂ _ h
    funext i
    exact Fin.castSucc_inj.mp (by simpa [Fin.snoc_castSucc] using congrFun h i.castSucc)
  · intro α hα
    simp only [Finset.mem_filter, mem_unitFubiniRankings] at hα
    obtain ⟨⟨hα_ufr, hα_mono⟩, hlast⟩ := hα
    have hb := (isUnitFubiniRanking_iff_of_monotone hα_mono).mp hα_ufr
    have hlt : ∀ j : Fin (n + 1), (α j.castSucc : ℕ) < n + 1 := fun j ↦ by
      have := (hb j.castSucc).2; simp at this ⊢; omega
    let γ : Fin (n + 1) → Fin (n + 1) := fun j ↦ ⟨(α j.castSucc : ℕ), hlt j⟩
    have hγ_mono : Monotone γ := fun j₁ j₂ hij ↦
      Fin.le_def.mpr (hα_mono (Fin.castSucc_le_castSucc_iff.mpr hij))
    have hsnoc :
        Fin.snoc (fun i : Fin (n + 1) ↦ (γ i).castSucc) (Fin.last (n + 1)) = α := by
      ext k; rcases Fin.eq_or_lt_of_le (Fin.le_last k) with rfl | hk_lt
      · simp [Fin.snoc_last, hlast]
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk_lt.ne
        simp [Fin.snoc_castSucc, γ]
    have hγ_ufr : IsUnitFubiniRanking γ := by
      rw [isUnitFubiniRanking_iff_isFubiniRanking_and_prefCount_le_two]
      refine ⟨isFubiniRanking_iff.mpr fun j ↦ ?_, fun v ↦ ?_⟩
      · have hfr := isFubiniRanking_iff.mp hα_ufr.isFubiniRanking j.castSucc
        have hflt : (Finset.univ.filter fun m : Fin (n + 1) ↦ γ m < γ j).card =
            (Finset.univ.filter fun k : Fin (n + 2) ↦ α k < α j.castSucc).card := by
          refine Finset.card_bij (fun m _ ↦ m.castSucc)
            (fun m hm ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Fin.lt_def.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hm).2)⟩)
            (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) (fun k hk ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rcases Fin.eq_or_lt_of_le (Fin.le_last k) with rfl | hk_lt
          · rw [hlast] at hk
            exact absurd (lt_trans hk (Fin.lt_def.mpr (hlt j))) (lt_irrefl _)
          · obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hk_lt.ne
            exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp hk⟩, rfl⟩
        rw [hflt, ← hfr]
      · refine le_trans ?_ (hα_ufr.prefCount_le_two v.castSucc)
        rw [prefCount_def, prefCount_def]
        exact Finset.card_le_card_of_injOn Fin.castSucc
          (fun m hm ↦ by simpa [Fin.ext_iff, γ] using hm)
          (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
    exact ⟨γ, Finset.mem_filter.mpr ⟨mem_unitFubiniRankings.mpr hγ_ufr, hγ_mono⟩, hsnoc⟩

private theorem isUnitFubiniRanking_snoc_snoc {n : ℕ} {β : Fin n → Fin n}
    (hβ_ufr : IsUnitFubiniRanking β) :
    IsUnitFubiniRanking (Fin.snoc (Fin.snoc (fun i : Fin n ↦ (β i).castSucc.castSucc)
      ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
      ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) := by
  let nn : Fin (n + 2) := ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
  let α₁ : Fin (n + 1) → Fin (n + 2) := Fin.snoc (fun i : Fin n ↦ (β i).castSucc.castSucc) nn
  let α : Fin (n + 2) → Fin (n + 2) := Fin.snoc α₁ nn
  have hα_lt : ∀ i : Fin n, α i.castSucc.castSucc < nn := fun i ↦ by
    simp [α, α₁, Fin.snoc_castSucc, Fin.lt_def, nn]
  rw [isUnitFubiniRanking_iff_isFubiniRanking_and_prefCount_le_two]
  refine ⟨isFubiniRanking_iff.mpr fun k ↦ ?_, fun v ↦ ?_⟩
  · have hflt_ge : ∀ x : Fin (n + 2), α x = nn →
        (Finset.univ.filter fun j : Fin (n + 2) ↦ α j < α x) =
          Finset.univ.filter fun j : Fin (n + 2) ↦ j.1 < n := fun x hx ↦ by
      rw [hx]; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hj ↦ ?_, fun hjn ↦
        (Fin.ext rfl : j = (⟨j.1, hjn⟩ : Fin n).castSucc.castSucc) ▸ hα_lt ⟨j.1, hjn⟩⟩
      rcases Fin.eq_or_lt_of_le (Fin.le_last j) with rfl | hj2
      · simp [α, Fin.snoc_last] at hj
      · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj2.ne
        rcases Fin.eq_or_lt_of_le (Fin.le_last j') with rfl | hj1
        · simp [α, α₁, Fin.snoc_castSucc, Fin.snoc_last] at hj
        · exact hj1
    rcases Fin.eq_or_lt_of_le (Fin.le_last k) with rfl | hk2
    · rw [hflt_ge _ (Fin.snoc_last _ _), card_filter_lt_fin n (by omega)]
      simp [Fin.snoc_last]
    · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk2.ne
      rcases Fin.eq_or_lt_of_le (Fin.le_last k') with rfl | hk1
      · have hval : α (Fin.last n).castSucc = nn := by
          simp [α, α₁, Fin.snoc_castSucc, Fin.snoc_last]
        rw [hflt_ge _ hval, card_filter_lt_fin n (by omega)]; simp [Fin.snoc_castSucc]
      · obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hk1.ne
        have hflt : (Finset.univ.filter fun j : Fin (n + 2) ↦ α j < α m.castSucc.castSucc) =
            (Finset.univ.filter fun r : Fin n ↦ β r < β m).map
              (Fin.castSuccEmb.trans Fin.castSuccEmb) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.trans_apply, Fin.coe_castSuccEmb]
          refine ⟨fun hj ↦ ?_, fun ⟨r, hr, hj⟩ ↦ ?_⟩
          · rcases Fin.eq_or_lt_of_le (Fin.le_last j) with rfl | hj2
            · have hj' : α (Fin.last (n + 1)) < nn := lt_trans hj (hα_lt m)
              simp [α, Fin.snoc_last] at hj'
            · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj2.ne
              rcases Fin.eq_or_lt_of_le (Fin.le_last j') with rfl | hj1
              · have hj' : α (Fin.last n).castSucc < nn := lt_trans hj (hα_lt m)
                simp [α, α₁, Fin.snoc_castSucc, Fin.snoc_last] at hj'
              · obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hj1.ne
                exact ⟨r, by simpa [α, α₁, Fin.snoc_castSucc] using hj, rfl⟩
          · rw [← hj]
            simp only [α, α₁, Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff]
            exact hr
        rw [hflt, Finset.card_map, ← isFubiniRanking_iff.mp hβ_ufr.isFubiniRanking m]
        simp [Fin.snoc_castSucc]
  · by_cases hv_lt : v.1 < n
    · let w : Fin n := ⟨v.1, hv_lt⟩
      rw [(Fin.ext rfl : v = w.castSucc.castSucc)]
      have hcard : prefCount α w.castSucc.castSucc = prefCount β w := by
        rw [prefCount_def, prefCount_def]
        refine (Finset.card_bij (fun r _ ↦ r.castSucc.castSucc)
          (fun r hr ↦ by simpa [α, α₁, Fin.snoc_castSucc] using hr)
          (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))
          (fun k hk ↦ ?_)).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases Fin.eq_or_lt_of_le (Fin.le_last k) with rfl | hk2
        · simp [α, Fin.snoc_last, Fin.ext_iff, nn] at hk; omega
        · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk2.ne
          rcases Fin.eq_or_lt_of_le (Fin.le_last k') with rfl | hk1
          · simp [α, α₁, Fin.snoc_castSucc, Fin.snoc_last, Fin.ext_iff, nn] at hk; omega
          · obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hk1.ne
            refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_inj.mp
              (Fin.castSucc_inj.mp (by simpa [α, α₁, Fin.snoc_castSucc] using hk))⟩, rfl⟩
      rw [hcard]; exact hβ_ufr.prefCount_le_two w
    · rw [prefCount_def]
      refine (Finset.card_le_card (t := {(Fin.last n).castSucc, Fin.last (n + 1)})
          fun k hk ↦ ?_).trans Finset.card_le_two
      rcases Fin.eq_or_lt_of_le (Fin.le_last k) with rfl | hk2
      · simp
      · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk2.ne
        rcases Fin.eq_or_lt_of_le (Fin.le_last k') with rfl | hk1
        · simp
        · obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hk1.ne
          have hlt' : v.1 < n := Fin.lt_def.mp
            ((show α m.castSucc.castSucc = v from (Finset.mem_filter.mp hk).2) ▸ hα_lt m)
          omega

private theorem monotone_snoc_snoc {n : ℕ} {β : Fin n → Fin n} (hβ_mono : Monotone β) :
    Monotone (Fin.snoc (Fin.snoc (fun i : Fin n ↦ (β i).castSucc.castSucc)
      ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
      ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩) := by
  let nn : Fin (n + 2) := ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
  let α₁ : Fin (n + 1) → Fin (n + 2) := Fin.snoc (fun i : Fin n ↦ (β i).castSucc.castSucc) nn
  have hα₁_mono : Monotone α₁ := by
    intro i₁ i₂ hij
    rcases Fin.eq_or_lt_of_le (Fin.le_last i₂) with rfl | hi2
    · rcases Fin.eq_or_lt_of_le (Fin.le_last i₁) with rfl | hi1
      · exact le_rfl
      · obtain ⟨j₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hi1.ne
        simp only [α₁, Fin.snoc_last, Fin.snoc_castSucc, Fin.le_def, Fin.val_castSucc, nn]
        exact (β j₁).isLt.le
    · obtain ⟨j₂, rfl⟩ := Fin.exists_castSucc_eq.mpr hi2.ne
      have hi1 : i₁ ≠ Fin.last n := fun h ↦ by
        subst h; exact absurd hij (not_le_of_gt hi2)
      obtain ⟨j₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hi1
      simp only [α₁, Fin.snoc_castSucc, Fin.castSucc_le_castSucc_iff]
      exact hβ_mono (Fin.castSucc_le_castSucc_iff.mp hij)
  intro i₁ i₂ hij
  rcases Fin.eq_or_lt_of_le (Fin.le_last i₂) with rfl | hi2
  · rcases Fin.eq_or_lt_of_le (Fin.le_last i₁) with rfl | hi1
    · exact le_rfl
    · obtain ⟨j₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hi1.ne
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rcases Fin.eq_or_lt_of_le (Fin.le_last j₁) with rfl | hj1
      · simp [Fin.snoc_last]
      · obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hj1.ne
        simp only [Fin.snoc_castSucc, Fin.le_def, Fin.val_castSucc]
        exact (β m).isLt.le
  · obtain ⟨j₂, rfl⟩ := Fin.exists_castSucc_eq.mpr hi2.ne
    have hi1 : i₁ ≠ Fin.last (n + 1) := fun h ↦ by
      subst h; exact absurd hij (not_le_of_gt hi2)
    obtain ⟨j₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hi1
    simp only [Fin.snoc_castSucc]
    exact hα₁_mono (Fin.castSucc_le_castSucc_iff.mp hij)

private theorem card_mono_ufr_last_pred {n : ℕ} :
    (((unitFubiniRankings (n + 2)).filter Monotone).filter
        fun α ↦ α (Fin.last (n + 1)) = ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩).card =
      ((unitFubiniRankings n).filter Monotone).card := by
  let nn : Fin (n + 2) := ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
  refine (Finset.card_bij
    (fun β _ ↦ Fin.snoc (Fin.snoc (fun i : Fin n ↦ (β i).castSucc.castSucc) nn) nn)
    ?_ ?_ ?_).symm
  · intro β hβ
    simp only [Finset.mem_filter, mem_unitFubiniRankings] at hβ ⊢
    exact ⟨⟨isUnitFubiniRanking_snoc_snoc hβ.1, monotone_snoc_snoc hβ.2⟩,
      by simp [Fin.snoc_last, nn]⟩
  · intro β₁ _ β₂ _ h
    funext i
    exact Fin.castSucc_inj.mp (Fin.castSucc_inj.mp
      (by simpa [Fin.snoc_castSucc] using congrFun h i.castSucc.castSucc))
  · intro α hα
    simp only [Finset.mem_filter, mem_unitFubiniRankings] at hα
    obtain ⟨⟨hα_ufr, hα_mono⟩, hlast⟩ := hα
    have hb := (isUnitFubiniRanking_iff_of_monotone hα_mono).mp hα_ufr
    have hpred_eq : α (Fin.last n).castSucc = nn := by
      have hle : (α (Fin.last n).castSucc : ℕ) ≤ n := by
        simpa [hlast, nn] using Fin.le_def.mp (hα_mono (Fin.le_last (Fin.last n).castSucc))
      have hlb := (hb (Fin.last (n + 1))).1
      have hne_lt : (α (Fin.last n).castSucc : ℕ) + 2 ≠ n + 1 := by
        intro heq
        have hidx : (⟨(Fin.last (n + 1)).1 - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Fin.last (n + 1)).isLt⟩ : Fin (n + 2)) =
            (Fin.last n).castSucc := by ext; simp
        have hlb' := ufrLowerBound_eq_of_add_two α
          (by simp : (Fin.last (n + 1)).1 ≠ 0) (by rw [hidx]; simpa using heq)
        rw [hlb', hlast] at hlb; change n + 1 ≤ n at hlb; omega
      have hbp := (hb (Fin.last n).castSucc).1
      have hlow_p : n - 1 ≤ ufrLowerBound α (Fin.last n).castSucc :=
        ufrLowerBound_ge_sub_one α (Fin.last n).castSucc
      exact Fin.ext (by change (α (Fin.last n).castSucc : ℕ) = n; omega)
    have hlt : ∀ m : Fin n, (α m.castSucc.castSucc : ℕ) < n := fun m ↦ by
      have := (hb m.castSucc.castSucc).2; simp at this ⊢; omega
    let β : Fin n → Fin n := fun m ↦ ⟨(α m.castSucc.castSucc : ℕ), hlt m⟩
    have hβ_mono : Monotone β := fun m₁ m₂ hm ↦ Fin.le_def.mpr
      (hα_mono (Fin.castSucc_le_castSucc_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr hm)))
    have hsnoc : Fin.snoc (Fin.snoc (fun i : Fin n ↦ (β i).castSucc.castSucc) nn) nn = α := by
      ext k; rcases Fin.eq_or_lt_of_le (Fin.le_last k) with rfl | hk2
      · rw [Fin.snoc_last, hlast]
      · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk2.ne
        rcases Fin.eq_or_lt_of_le (Fin.le_last k') with rfl | hk1
        · simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact Fin.ext_iff.mp hpred_eq.symm
        · obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hk1.ne
          simp [Fin.snoc_castSucc, β]
    have hβ_ufr : IsUnitFubiniRanking β := by
      rw [isUnitFubiniRanking_iff_isFubiniRanking_and_prefCount_le_two]
      refine ⟨isFubiniRanking_iff.mpr fun m ↦ ?_, fun v ↦ ?_⟩
      · have hfr := isFubiniRanking_iff.mp hα_ufr.isFubiniRanking m.castSucc.castSucc
        have hflt : (Finset.univ.filter fun r : Fin n ↦ β r < β m).card =
            (Finset.univ.filter fun k : Fin (n + 2) ↦ α k < α m.castSucc.castSucc).card := by
          refine Finset.card_bij (fun r _ ↦ r.castSucc.castSucc)
            (fun r hr ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Fin.lt_def.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hr).2)⟩)
            (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h)) (fun k hk ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rcases Fin.eq_or_lt_of_le (Fin.le_last k) with rfl | hk2
          · rw [hlast] at hk
            exact absurd (lt_trans hk (Fin.lt_def.mpr (hlt m))) (lt_irrefl _)
          · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk2.ne
            rcases Fin.eq_or_lt_of_le (Fin.le_last k') with rfl | hk1
            · rw [hpred_eq] at hk
              exact absurd (lt_trans hk (Fin.lt_def.mpr (hlt m))) (lt_irrefl _)
            · obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hk1.ne
              exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp hk⟩, rfl⟩
        rw [hflt, ← hfr]
      · refine le_trans ?_ (hα_ufr.prefCount_le_two v.castSucc.castSucc)
        rw [prefCount_def, prefCount_def]
        exact Finset.card_le_card_of_injOn (fun r ↦ r.castSucc.castSucc)
          (fun r hr ↦ by simpa [Fin.ext_iff, β] using hr)
          (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp (Fin.castSucc_inj.mp h))
    exact ⟨β, Finset.mem_filter.mpr ⟨mem_unitFubiniRankings.mpr hβ_ufr, hβ_mono⟩, hsnoc⟩

/-- The number of weakly increasing unit Fubini rankings of length `n` equals
`Nat.fib (n + 1)`. -/
theorem card_unitFubiniRankings_monotone (n : ℕ) :
    ((unitFubiniRankings n).filter Monotone).card = Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have hall : (unitFubiniRankings 0).filter Monotone = Finset.univ := by
      ext α; simp only [Finset.mem_filter, mem_unitFubiniRankings, Finset.mem_univ, iff_true]
      exact ⟨(isUnitFubiniRanking_iff_of_monotone (fun a ↦ Fin.elim0 a)).mpr (Fin.elim0 ·),
        fun a ↦ Fin.elim0 a⟩
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]; decide
  | one =>
    have hall : (unitFubiniRankings 1).filter Monotone = Finset.univ := by
      ext α; simp only [Finset.mem_filter, mem_unitFubiniRankings, Finset.mem_univ, iff_true]
      have hmono : Monotone α := fun a b _ ↦ by rw [Fin.eq_zero a, Fin.eq_zero b]
      refine ⟨(isUnitFubiniRanking_iff_of_monotone hmono).mpr fun k ↦ ?_, hmono⟩
      rw [Fin.eq_zero k, ufrLowerBound_def]; simp [Fin.eq_zero (α 0)]
    rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_one]; decide
  | more n ih0 ih1 =>
    let S := (unitFubiniRankings (n + 2)).filter Monotone
    let nn : Fin (n + 2) := ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩
    let S1 := S.filter fun α ↦ α (Fin.last (n + 1)) = Fin.last (n + 1)
    let S2 := S.filter fun α ↦ α (Fin.last (n + 1)) = nn
    have hunion : S = S1 ∪ S2 := by
      ext α; simp only [Finset.mem_union, S1, S2, Finset.mem_filter]
      refine ⟨fun hα ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
      have hm := (Finset.mem_filter.mp hα).2
      have hb := (isUnitFubiniRanking_iff_of_monotone hm).mp (mem_unitFubiniRankings.mp
        (Finset.mem_filter.mp hα).1) (Fin.last (n + 1))
      have hlow' : n ≤ ufrLowerBound α (Fin.last (n + 1)) := by
        simpa [Fin.val_last] using ufrLowerBound_ge_sub_one α (Fin.last (n + 1))
      have hup : (α (Fin.last (n + 1)) : ℕ) ≤ n + 1 := by simpa [Fin.val_last] using hb.2
      have hbd : ufrLowerBound α (Fin.last (n + 1)) ≤ (α (Fin.last (n + 1)) : ℕ) := hb.1
      rcases (by omega : (α (Fin.last (n + 1)) : ℕ) = n + 1 ∨
          (α (Fin.last (n + 1)) : ℕ) = n) with h1 | h2
      · left; exact ⟨hα, Fin.ext (by simp [h1])⟩
      · right; exact ⟨hα, Fin.ext (by simp [nn, h2])⟩
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun α h1 h2 ↦ by
      have hv := congrArg Fin.val
        ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      simp only [Fin.val_last, nn] at hv; omega
    rw [show ((unitFubiniRankings (n + 2)).filter Monotone) = S from rfl, hunion,
      Finset.card_union_of_disjoint hdisj, show S1.card = _ from card_mono_ufr_last_eq,
      show S2.card = _ from card_mono_ufr_last_pred, ih0, ih1, add_comm, ← Nat.fib_add_two]

/-- For every positive length `n + 1`, the number of weakly increasing unit Fubini rankings
of length `n + 1` equals `Nat.fib (n + 2)`. -/
theorem card_unitFubiniRankings_monotone_succ (n : ℕ) :
    ((unitFubiniRankings (n + 1)).filter Monotone).card = Nat.fib (n + 2) :=
  card_unitFubiniRankings_monotone (n + 1)

/-- There is a unique weakly increasing unit Fubini ranking of length `1`. -/
theorem card_unitFubiniRankings_monotone_one :
    ((unitFubiniRankings 1).filter Monotone).card = 1 := by
  rw [card_unitFubiniRankings_monotone 1]; decide

/-- There are `2` weakly increasing unit Fubini rankings of length `2`. -/
theorem card_unitFubiniRankings_monotone_two :
    ((unitFubiniRankings 2).filter Monotone).card = 2 := by
  rw [card_unitFubiniRankings_monotone 2]; decide

/-- There are `3` weakly increasing unit Fubini rankings of length `3`. -/
theorem card_unitFubiniRankings_monotone_three :
    ((unitFubiniRankings 3).filter Monotone).card = 3 := by
  rw [card_unitFubiniRankings_monotone 3]; decide

/-- Concrete non-vacuity witnesses for weakly increasing unit Fubini rankings of length `3`:
the tuples `![0, 1, 2]`, `![0, 0, 2]`, and `![0, 1, 1]` all lie in
`(unitFubiniRankings 3).filter Monotone`. -/
theorem unitFubiniRankings_monotone_fin3_witnesses :
    (![0, 1, 2] : Fin 3 → Fin 3) ∈ (unitFubiniRankings 3).filter Monotone ∧
      (![0, 0, 2] : Fin 3 → Fin 3) ∈ (unitFubiniRankings 3).filter Monotone ∧
      (![0, 1, 1] : Fin 3 → Fin 3) ∈ (unitFubiniRankings 3).filter Monotone := by
  have h1m : Monotone (![0, 1, 2] : Fin 3 → Fin 3) := by decide
  have h2m : Monotone (![0, 0, 2] : Fin 3 → Fin 3) := by decide
  have h3m : Monotone (![0, 1, 1] : Fin 3 → Fin 3) := by decide
  have h1u : IsUnitFubiniRanking (![0, 1, 2] : Fin 3 → Fin 3) := by
    rw [isUnitFubiniRanking_iff_of_monotone h1m]; simp only [ufrLowerBound_def]; decide
  have h2u : IsUnitFubiniRanking (![0, 0, 2] : Fin 3 → Fin 3) := by
    rw [isUnitFubiniRanking_iff_of_monotone h2m]; simp only [ufrLowerBound_def]; decide
  have h3u : IsUnitFubiniRanking (![0, 1, 1] : Fin 3 → Fin 3) := by
    rw [isUnitFubiniRanking_iff_of_monotone h3m]; simp only [ufrLowerBound_def]; decide
  simp only [Finset.mem_filter, mem_unitFubiniRankings]
  exact ⟨⟨h1u, h1m⟩, ⟨h2u, h2m⟩, ⟨h3u, h3m⟩⟩

/-- Exact enumeration of all weakly increasing unit Fubini rankings of length `3`:
`(unitFubiniRankings 3).filter Monotone = {![0, 1, 2], ![0, 0, 2], ![0, 1, 1]}`. -/
theorem unitFubiniRankings_monotone_fin3_eq :
    (unitFubiniRankings 3).filter Monotone =
      ({![0, 1, 2], ![0, 0, 2], ![0, 1, 1]} : Finset (Fin 3 → Fin 3)) := by
  obtain ⟨h1, h2, h3⟩ := unitFubiniRankings_monotone_fin3_witnesses
  refine (Finset.eq_of_subset_of_card_le (fun α hα ↦ ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl <;> assumption
  · have hcard : ({![0, 1, 2], ![0, 0, 2], ![0, 1, 1]} : Finset (Fin 3 → Fin 3)).card = 3 := by
      decide
    rw [hcard, card_unitFubiniRankings_monotone_three]

end FibonacciMonotone

end Papers.arxiv_2306_14734
