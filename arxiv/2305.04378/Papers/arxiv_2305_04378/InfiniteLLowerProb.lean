module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.InfiniteLLowerCore

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic

/-!
# Infinite L-Shaped Young Diagrams: Green Paths and Probabilistic Inertness

This module formalizes the green-path lemmas
and the probabilistic sparsity/inertness theorem for the infinite
L-shaped zero-set `infiniteLZeroSet r s₁ s₂` with minimal counts `(0, r)` and `(s₁, s₂)`:

1. **Green dynamics, and `\label{lemma-L-inf-lb5}`**: starting from the
   colored set on `B = [-A, A] × [-H, H]` together with `Bᶜ` initially green, every green site in
   `B` at time `t` admits a length-`t` neighborhood path from `Bᶜ` with `s₂` nearby black sites at
   each horizontal step (`infL_lb4`), which short-cuts and expands to a self-avoiding path of
   length `s ≤ ρ * t` with unit vertical steps and pairwise disjoint `s₂`-element black witnesses
   at lateral moves (`infL_lb5`).
2. **Probabilistic sparsity and inertness**: finite-box probability
   bounds for saturation (`probReal_isInfLSaturatedLine_le`), assisting boxes, `(E1)`, `(E2)`, and
   failure of inertness via the disjoint-witness BK inequality (`withHighProb_infL_inert`).

## Main declarations

- `Papers.arxiv_2305_04378.infLGreenGrowth`,
  `Papers.arxiv_2305_04378.crossGrowth_subset_infLGreenGrowth`,
  `Papers.arxiv_2305_04378.IsInfLLB4Path`, `Papers.arxiv_2305_04378.infL_lb4`,
  `Papers.arxiv_2305_04378.infL_lb4_vert_diff_le`,
  `Papers.arxiv_2305_04378.IsInfLLB5Path`, `Papers.arxiv_2305_04378.infL_lb5`,
  `Papers.arxiv_2305_04378.infL_lb5_horiz_diff_le`.
- `Papers.arxiv_2305_04378.infLSatConst`,
  `Papers.arxiv_2305_04378.probReal_isInfLSaturatedLine_le`,
  `Papers.arxiv_2305_04378.withHighProb_infL_inert`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{lemma-L-inf-lb3}` (lines 3106–3173): `withHighProb_infL_inert`.
- `\label{lemma-L-inf-lb4}` (lines 3197–3210): `infL_lb4`.
- `\label{lemma-L-inf-lb5}` (lines 3220–3252): `infL_lb5`.

## Formalization Notes

None (the lower-bound lemmas `\label{lemma-L-inf-lb3}`–`\label{lemma-L-inf-lb5}` hold for all
`1 ≤ s₁`, `1 ≤ s₂ < r`, and `1 ≤ ρ` without requiring `s₁ ≤ ρ`).
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics ENNReal Finset unitInterval

/-! ### 1. Green dynamics, and `\label{lemma-L-inf-lb5}` -/

section GreenPaths

/-- Enlarged dynamics initialized with the two-stage colored set on `B` plus all sites outside
`B` occupied ("green"). -/
noncomputable def infLGreenGrowth (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    Set (ℤ × ℤ) :=
  crossGrowth (infiniteLZeroSet r s₁ s₂) ρ
    (infLColoredSet r s₁ s₂ ρ A H ξ₀ ∪ (infLBox A H : Set (ℤ × ℤ))ᶜ) t

theorem infLGreenGrowth_def (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    infLGreenGrowth r s₁ s₂ ρ A H ξ₀ t =
      crossGrowth (infiniteLZeroSet r s₁ s₂) ρ
        (infLColoredSet r s₁ s₂ ρ A H ξ₀ ∪ (infLBox A H : Set (ℤ × ℤ))ᶜ) t := by rfl

theorem crossGrowth_subset_infLGreenGrowth (r s₁ s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowth (infiniteLZeroSet r s₁ s₂) ρ ξ₀ t ⊆ infLGreenGrowth r s₁ s₂ ρ A H ξ₀ t := by
  rw [infLGreenGrowth_def]
  refine crossGrowth_mono (isLowerSet_infiniteLZeroSet r s₁ s₂) ρ (fun x hx ↦ ?_) t
  by_cases hxB : x ∈ (infLBox A H : Set (ℤ × ℤ))
  · exact Or.inl (by rw [infLColoredSet_def]; exact Or.inl (Or.inl ⟨hx, hxB⟩))
  · exact Or.inr hxB

/-- A length-`t` neighborhood path from outside `B` to `x` such that every horizontal step to
`xs i.succ` has `s₂` black sites in `B` within `ℓ∞`-distance `2 * R` of `xs i.succ`. -/
def IsInfLLB4Path (r s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) (x : ℤ × ℤ)
    (xs : Fin (t + 1) → ℤ × ℤ) : Prop :=
  xs 0 ∉ (infLBox A H : Set (ℤ × ℤ)) ∧
    xs (Fin.last t) = x ∧
    (∀ i : Fin t, xs i.succ ∈ crossNhd ρ (xs i.castSucc)) ∧
    ∀ i : Fin t, (xs i.succ).1 ≠ (xs i.castSucc).1 →
      ∃ W : Finset (ℤ × ℤ), #W = s₂ ∧
        (W : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
        ∀ z ∈ W, |z.1 - (xs i.succ).1| ≤ (2 * infLBlueRad r ρ : ℤ) ∧
          |z.2 - (xs i.succ).2| ≤ (2 * infLBlueRad r ρ : ℤ)

theorem isInfLLB4Path_def (r s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) (x : ℤ × ℤ)
    (xs : Fin (t + 1) → ℤ × ℤ) :
    IsInfLLB4Path r s₂ ρ A H ξ₀ t x xs ↔
      xs 0 ∉ (infLBox A H : Set (ℤ × ℤ)) ∧
        xs (Fin.last t) = x ∧
        (∀ i : Fin t, xs i.succ ∈ crossNhd ρ (xs i.castSucc)) ∧
        ∀ i : Fin t, (xs i.succ).1 ≠ (xs i.castSucc).1 →
          ∃ W : Finset (ℤ × ℤ), #W = s₂ ∧
            (W : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
            ∀ z ∈ W, |z.1 - (xs i.succ).1| ≤ (2 * infLBlueRad r ρ : ℤ) ∧
              |z.2 - (xs i.succ).2| ≤ (2 * infLBlueRad r ρ : ℤ) := by
  exact Iff.rfl

/-- Every `lb4` path of length `t` changes vertical coordinate by at most `t * ρ`. -/
theorem infL_lb4_vert_diff_le {r s₂ ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)} {t : ℕ} {x : ℤ × ℤ}
    {xs : Fin (t + 1) → ℤ × ℤ} (h : IsInfLLB4Path r s₂ ρ A H ξ₀ t x xs) :
    |x.2 - (xs 0).2| ≤ ((t * ρ : ℕ) : ℤ) := by
  have haux : ∀ k (hk : k ≤ t), |(xs ⟨k, by omega⟩).2 - (xs 0).2| ≤ ((k * ρ : ℕ) : ℤ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hprev := ih (by omega)
      have hstep := h.2.2.1 ⟨k, by omega⟩
      have hdy : |(xs ⟨k + 1, by omega⟩).2 - (xs ⟨k, by omega⟩).2| ≤ (ρ : ℤ) := by
        change |(xs (⟨k, by omega⟩ : Fin t).succ).2 - (xs (⟨k, by omega⟩ : Fin t).castSucc).2| ≤ _
        rcases mem_crossNhd.mp hstep with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2, sub_self, abs_zero]; positivity
        · exact h2
      have hmul : ((k + 1) * ρ : ℕ) = k * ρ + ρ := by ring
      rw [hmul]; push_cast; rw [abs_le] at hprev hdy ⊢; omega
  have hlast : xs ⟨t, by omega⟩ = x := h.2.1
  simpa [hlast] using haux t le_rfl

/-- **`\label{lemma-L-inf-lb4}`**: Under `(E1)`, `(E2)`, and inertness of the colored configuration
on `B`, every site `x` turning green by time `t` admits a length-`t` neighborhood path from `Bᶜ`
to `x` such that every horizontal step lands within `2 * R` of `s₂` black sites in `B`. -/
theorem infL_lb4 {r s₁ s₂ ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hs₂ : 1 ≤ s₂) (hr : 1 ≤ r) (hρ : 1 ≤ ρ)
    (hE1 : InfLE1 r s₁ ρ A H ξ₀) (hE2 : InfLE2 r ρ A H ξ₀)
    (hinert : IsInfLInertOnBox r s₁ s₂ ρ A H ξ₀) :
    ∀ t : ℕ, ∀ x ∈ infLGreenGrowth r s₁ s₂ ρ A H ξ₀ t,
      x ∉ infLColoredSet r s₁ s₂ ρ A H ξ₀ →
      ∃ xs : Fin (t + 1) → ℤ × ℤ, IsInfLLB4Path r s₂ ρ A H ξ₀ t x xs := by
  classical
  let K := ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))
  let S := infLColoredSet r s₁ s₂ ρ A H ξ₀
  intro t
  induction t with
  | zero =>
    intro x hx hxnotS
    rw [infLGreenGrowth_def, crossGrowth_zero] at hx
    have hxnotB : x ∉ (infLBox A H : Set (ℤ × ℤ)) := hx.resolve_left hxnotS
    exact ⟨fun _ ↦ x, hxnotB, rfl, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ t ih =>
    intro x hx hxnotS
    have happend : ∀ (y : ℤ × ℤ) (xs : Fin (t + 1) → ℤ × ℤ),
        IsInfLLB4Path r s₂ ρ A H ξ₀ t y xs → x ∈ crossNhd ρ y →
        ((x.1 ≠ y.1) → ∃ W : Finset (ℤ × ℤ), #W = s₂ ∧ (W : Set (ℤ × ℤ)) ⊆ K ∧
          ∀ z ∈ W, |z.1 - x.1| ≤ (2 * infLBlueRad r ρ : ℤ) ∧
            |z.2 - x.2| ≤ (2 * infLBlueRad r ρ : ℤ)) →
        ∃ xs' : Fin (t + 2) → ℤ × ℤ, IsInfLLB4Path r s₂ ρ A H ξ₀ (t + 1) x xs' := by
      intro y xs hxs hxy hW
      refine ⟨Fin.snoc xs x, ?_, by simp [Fin.snoc_last], fun i ↦ ?_, fun i ↦ ?_⟩
      · simpa [Fin.snoc] using hxs.1
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hxs.2.1]
          exact hxy
        · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hxs.2.2.1 j
      · refine Fin.lastCases (fun hne ↦ ?_) (fun j hne ↦ ?_) i
        · rw [Fin.succ_last, Fin.snoc_last] at hne ⊢
          rw [Fin.snoc_castSucc, hxs.2.1] at hne
          exact hW hne
        · rw [Fin.succ_castSucc, Fin.snoc_castSucc] at hne ⊢
          rw [Fin.snoc_castSucc] at hne
          exact hxs.2.2.2 j hne
    by_cases hx_prev : x ∈ infLGreenGrowth r s₁ s₂ ρ A H ξ₀ t
    · obtain ⟨xs, hxs⟩ := ih x hx_prev hxnotS
      exact happend x xs hxs (by simp [mem_crossNhd]) (fun h ↦ absurd rfl h)
    · have hxB : x ∈ (infLBox A H : Set (ℤ × ℤ)) := by
        by_contra hnotB
        have h0 : x ∈ infLGreenGrowth r s₁ s₂ ρ A H ξ₀ 0 := by
          rw [infLGreenGrowth_def, crossGrowth_zero]; exact Or.inr hnotB
        exact hx_prev (crossGrowth_mono_time _ _ _ (Nat.zero_le t) h0)
      rw [infLGreenGrowth_def, crossGrowth_succ, mem_crossStep] at hx
      have hxout := hx.resolve_left hx_prev
      rw [mem_infiniteLZeroSet_not_iff] at hxout
      let Gt := infLGreenGrowth r s₁ s₂ ρ A H ξ₀ t
      by_cases hv : ∃ y ∈ (crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ Gt, y ∉ S
      · obtain ⟨y, ⟨hyv, hyG⟩, hynotS⟩ := hv
        obtain ⟨xs, hxs⟩ := ih y hyG hynotS
        have hxy : x ∈ crossNhd ρ y := by
          rw [mem_crossNhd]; right
          have h := mem_crossVertNhd.mp hyv
          exact ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩
        exact happend y xs hxs hxy (fun hne ↦ absurd (mem_crossVertNhd.mp hyv).1.symm hne)
      · push Not at hv
        have hVle : crossVertCount ρ x Gt ≤ crossVertCount ρ x S := by
          rw [crossVertCount_def, crossVertCount_def]
          exact Set.ncard_le_ncard (fun z hz ↦ ⟨hz.1, hv z hz⟩)
            ((crossVertNhd ρ x).finite_toSet.inter_of_left S)
        have hSinert := (isInfLInertOnBox_def ..).mp hinert x hxB hxnotS
        rw [mem_infiniteLZeroSet] at hSinert
        have hVlt_r : crossVertCount ρ x Gt < r := lt_of_le_of_lt hVle hSinert.1
        have hcond : s₁ ≤ crossHorizCount ρ x Gt ∧ s₂ ≤ crossVertCount ρ x Gt :=
          hxout.resolve_left (not_le_of_gt hVlt_r)
        have hHlt : crossHorizCount ρ x S < s₁ :=
          hSinert.2.resolve_right (not_lt_of_ge (hcond.2.trans hVle))
        have hh_ex : ∃ y ∈ (crossHorizNhd ρ x : Set (ℤ × ℤ)) ∩ Gt, y ∉ S := by
          by_contra hall; push Not at hall
          have hHle : crossHorizCount ρ x Gt ≤ crossHorizCount ρ x S := by
            rw [crossHorizCount_def, crossHorizCount_def]
            exact Set.ncard_le_ncard (fun z hz ↦ ⟨hz.1, hall z hz⟩)
              ((crossHorizNhd ρ x).finite_toSet.inter_of_left S)
          omega
        obtain ⟨y, ⟨hyh, hyG⟩, hynotS⟩ := hh_ex
        obtain ⟨xs, hxs⟩ := ih y hyG hynotS
        have hxy : x ∈ crossNhd ρ y := by
          rw [mem_crossNhd]; left
          have h := mem_crossHorizNhd.mp hyh
          exact ⟨by rw [abs_sub_comm]; exact h.1, h.2.symm⟩
        refine happend y xs hxs hxy (fun _ ↦ ?_)
        have hc_not_sat : ¬ IsInfLSaturatedLine r ρ A H ξ₀ x.1 := by
          intro hsat; apply hxnotS
          rw [infLColoredSet_def]
          by_cases hbl : x ∈ ξ₀
          · exact Or.inl (Or.inl ⟨hbl, hxB⟩)
          · exact Or.inl (Or.inr ((mem_infLRedSet ..).mpr ⟨hxB, hbl, hsat⟩))
        have hV_ge : s₂ ≤ ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ S).ncard := by
          rw [← crossVertCount_def]; exact hcond.2.trans hVle
        have hρ_le_R : (ρ : ℤ) ≤ (infLBlueRad r ρ : ℤ) := by
          rw [infLBlueRad_def]; exact_mod_cast (by nlinarith : ρ ≤ 2 * r * ρ)
        by_cases hblue : ∃ z ∈ (crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ S,
            z ∈ infLFinalBlue r s₁ s₂ ρ A H ξ₀
        · obtain ⟨z, ⟨hzv, _⟩, hzB⟩ := hblue
          obtain ⟨_, ⟨V, hVcard, hVsub, hVprop⟩⟩ := infL_finalBlue_props hs₂ hr hρ hE1 hE2 hzB
          refine ⟨V, hVcard, hVsub, fun u hu ↦ ?_⟩
          have hup := hVprop u hu
          have hzv' := mem_crossVertNhd.mp hzv
          refine ⟨by rw [hup.1, hzv'.1, sub_self, abs_zero]; positivity, ?_⟩
          have h1 := hup.2; have h2 := hzv'.2
          rw [abs_lt] at h1; rw [abs_le] at h2 ⊢; omega
        · push Not at hblue
          let hfin := (crossVertNhd ρ x).finite_toSet.inter_of_left S
          have hcard_ge : s₂ ≤ #hfin.toFinset := by rwa [Set.ncard_eq_toFinset_card _ hfin] at hV_ge
          obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq hcard_ge
          have hV_mem : ∀ z ∈ V, z ∈ crossVertNhd ρ x ∧ z ∈ K := fun z hz ↦ by
            have hz' := (Set.Finite.mem_toFinset hfin).mp (hVsub hz)
            refine ⟨hz'.1, ?_⟩
            have hzS := hz'.2
            rw [show S = _ from infLColoredSet_def ..] at hzS
            rcases hzS with (hK | hR) | hB
            · exact hK
            · exact absurd ((mem_crossVertNhd.mp hz'.1).1 ▸ ((mem_infLRedSet ..).mp hR).2.2)
                hc_not_sat
            · exact absurd hB (hblue z hz')
          refine ⟨V, hVcard, fun z hz ↦ (hV_mem z hz).2, fun z hz ↦ ?_⟩
          have hzv := mem_crossVertNhd.mp (hV_mem z hz).1
          exact ⟨by rw [hzv.1, sub_self, abs_zero]; positivity, hzv.2.trans (by omega)⟩

/-- A self-avoiding path of length `s` from outside `B` to `x` making unit vertical moves
(`isLat i = false`) and lateral moves of `ℓ∞`-length at most `5 * R` (`isLat i = true`) with
pairwise disjoint `s₂`-element black witnesses within `2 * R` of each lateral landing site. -/
def IsInfLLB5Path (r s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (x : ℤ × ℤ) (s : ℕ)
    (ys : Fin (s + 1) → ℤ × ℤ) (isLat : Fin s → Bool) (W : Fin s → Finset (ℤ × ℤ)) : Prop :=
  ys 0 ∉ (infLBox A H : Set (ℤ × ℤ)) ∧
    ys (Fin.last s) = x ∧
    Function.Injective ys ∧
    (∀ i : Fin s,
      if isLat i = false then
        (ys i.succ).1 = (ys i.castSucc).1 ∧ |(ys i.succ).2 - (ys i.castSucc).2| = 1
      else
        |(ys i.succ).1 - (ys i.castSucc).1| ≤ (5 * infLBlueRad r ρ : ℤ) ∧
        |(ys i.succ).2 - (ys i.castSucc).2| ≤ (5 * infLBlueRad r ρ : ℤ) ∧
        #(W i) = s₂ ∧ (W i : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
        ∀ z ∈ W i, |z.1 - (ys i.succ).1| ≤ (2 * infLBlueRad r ρ : ℤ) ∧
          |z.2 - (ys i.succ).2| ≤ (2 * infLBlueRad r ρ : ℤ)) ∧
    (∀ i j : Fin s, i ≠ j → isLat i = true → isLat j = true → Disjoint (W i) (W j))

theorem isInfLLB5Path_def (r s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (x : ℤ × ℤ) (s : ℕ)
    (ys : Fin (s + 1) → ℤ × ℤ) (isLat : Fin s → Bool) (W : Fin s → Finset (ℤ × ℤ)) :
    IsInfLLB5Path r s₂ ρ A H ξ₀ x s ys isLat W ↔
      ys 0 ∉ (infLBox A H : Set (ℤ × ℤ)) ∧
        ys (Fin.last s) = x ∧
        Function.Injective ys ∧
        (∀ i : Fin s,
          if isLat i = false then
            (ys i.succ).1 = (ys i.castSucc).1 ∧ |(ys i.succ).2 - (ys i.castSucc).2| = 1
          else
            |(ys i.succ).1 - (ys i.castSucc).1| ≤ (5 * infLBlueRad r ρ : ℤ) ∧
            |(ys i.succ).2 - (ys i.castSucc).2| ≤ (5 * infLBlueRad r ρ : ℤ) ∧
            #(W i) = s₂ ∧ (W i : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
            ∀ z ∈ W i, |z.1 - (ys i.succ).1| ≤ (2 * infLBlueRad r ρ : ℤ) ∧
              |z.2 - (ys i.succ).2| ≤ (2 * infLBlueRad r ρ : ℤ)) ∧
        (∀ i j : Fin s, i ≠ j → isLat i = true → isLat j = true → Disjoint (W i) (W j)) := by
  exact Iff.rfl

private structure LB5Step where
  pt : ℤ × ℤ
  isLat : Bool
  wit : Finset (ℤ × ℤ)

private def ValidLB5List (r s₂ ρ A H : ℕ) (ξ₀ : Set (ℤ × ℤ)) (exactUnit : Bool)
    (y₀ : ℤ × ℤ) (L : List LB5Step) : Prop :=
  (∀ i (hi : i < L.length),
    let prev := if h0 : i = 0 then y₀ else L[i - 1].pt
    let cur := L[i]
    if cur.isLat = false then
      cur.pt.1 = prev.1 ∧
        (if exactUnit then |cur.pt.2 - prev.2| = 1 else |cur.pt.2 - prev.2| ≤ (ρ : ℤ))
    else
      |cur.pt.1 - prev.1| ≤ (5 * infLBlueRad r ρ : ℤ) ∧
      |cur.pt.2 - prev.2| ≤ (5 * infLBlueRad r ρ : ℤ) ∧
      #cur.wit = s₂ ∧ (cur.wit : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
      ∀ z ∈ cur.wit, |z.1 - cur.pt.1| ≤ (2 * infLBlueRad r ρ : ℤ) ∧
        |z.2 - cur.pt.2| ≤ (2 * infLBlueRad r ρ : ℤ)) ∧
  (∀ i (hi : i < L.length) j (hj : j < L.length), i ≠ j →
    L[i].isLat = true → L[j].isLat = true → Disjoint L[i].wit L[j].wit)

private def listEnd (y₀ : ℤ × ℤ) (L : List LB5Step) : ℤ × ℤ :=
  match L.getLast? with
  | some s => s.pt
  | none => y₀

private lemma listEnd_append_singleton (y₀ : ℤ × ℤ) (L : List LB5Step) (s : LB5Step) :
    listEnd y₀ (L ++ [s]) = s.pt := by
  simp [listEnd]

private lemma validLB5List_append_singleton {r s₂ ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)} {eu : Bool}
    {y₀ : ℤ × ℤ} {L : List LB5Step} {s : LB5Step}
    (hL : ValidLB5List r s₂ ρ A H ξ₀ eu y₀ L)
    (hs :
      let prev := listEnd y₀ L
      if s.isLat = false then
        s.pt.1 = prev.1 ∧
          (if eu then |s.pt.2 - prev.2| = 1 else |s.pt.2 - prev.2| ≤ (ρ : ℤ))
      else
        |s.pt.1 - prev.1| ≤ (5 * infLBlueRad r ρ : ℤ) ∧
        |s.pt.2 - prev.2| ≤ (5 * infLBlueRad r ρ : ℤ) ∧
        #s.wit = s₂ ∧ (s.wit : Set (ℤ × ℤ)) ⊆ ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ)) ∧
        ∀ z ∈ s.wit, |z.1 - s.pt.1| ≤ (2 * infLBlueRad r ρ : ℤ) ∧
          |z.2 - s.pt.2| ≤ (2 * infLBlueRad r ρ : ℤ))
    (hdisj : s.isLat = true → ∀ i (hi : i < L.length), L[i].isLat = true →
      Disjoint L[i].wit s.wit) :
    ValidLB5List r s₂ ρ A H ξ₀ eu y₀ (L ++ [s]) := by
  refine ⟨fun i hi ↦ ?_, fun i hi j hj hij hLi hLj ↦ ?_⟩
  · by_cases hilt : i < L.length
    · have hcur : (L ++ [s])[i] = L[i] := List.getElem_append_left hilt
      have hprev : (if h0 : i = 0 then y₀ else (L ++ [s])[i - 1].pt) =
          (if h0 : i = 0 then y₀ else L[i - 1].pt) := by
        split_ifs with h0
        · rfl
        · rw [List.getElem_append_left (by omega)]
      simpa only [hcur, hprev] using hL.1 i hilt
    · have hieq : i = L.length := by simp at hi; omega
      subst hieq
      have hcur : (L ++ [s])[L.length] = s := by simp
      have hprev : (if h0 : L.length = 0 then y₀ else (L ++ [s])[L.length - 1].pt) =
          listEnd y₀ L := by
        split_ifs with h0
        · rw [List.length_eq_zero_iff.mp h0]; rfl
        · rw [List.getElem_append_left (by omega)]
          have hne : L ≠ [] := fun h ↦ h0 (by simp [h])
          rw [listEnd, List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      simpa only [hcur, hprev] using hs
  · simp only [List.length_append, List.length_singleton] at hi hj
    by_cases hiL : i < L.length <;> by_cases hjL : j < L.length
    · rw [List.getElem_append_left hiL] at hLi ⊢
      rw [List.getElem_append_left hjL] at hLj ⊢
      exact hL.2 i hiL j hjL hij hLi hLj
    · have hjE : j = L.length := by omega
      subst hjE; rw [List.getElem_append_left hiL] at hLi ⊢
      simp only [List.getElem_append_right (le_refl L.length), Nat.sub_self,
        List.getElem_cons_zero] at hLj ⊢
      exact hdisj hLj i hiL hLi
    · have hiE : i = L.length := by omega
      subst hiE; rw [List.getElem_append_left hjL] at hLj ⊢
      simp only [List.getElem_append_right (le_refl L.length), Nat.sub_self,
        List.getElem_cons_zero] at hLi ⊢
      exact (hdisj hLi j hjL hLj).symm
    · omega

private def expandVertSteps (a b : ℤ × ℤ) : List LB5Step :=
  let d := (b.2 - a.2).natAbs
  let sg : ℤ := if a.2 ≤ b.2 then 1 else -1
  (List.range d).map fun k ↦ ⟨(a.1, a.2 + sg * ((k + 1 : ℕ) : ℤ)), false, ∅⟩

private lemma validLB5List_append_expandVert {r s₂ ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    {y₀ : ℤ × ℤ} {L : List LB5Step} {b : ℤ × ℤ}
    (hL : ValidLB5List r s₂ ρ A H ξ₀ true y₀ L)
    (hx : b.1 = (listEnd y₀ L).1) :
    ValidLB5List r s₂ ρ A H ξ₀ true y₀ (L ++ expandVertSteps (listEnd y₀ L) b) ∧
      listEnd y₀ (L ++ expandVertSteps (listEnd y₀ L) b) = b ∧
      (expandVertSteps (listEnd y₀ L) b).length = (b.2 - (listEnd y₀ L).2).natAbs ∧
      ∀ s ∈ expandVertSteps (listEnd y₀ L) b, s.isLat = false := by
  let a := listEnd y₀ L
  let d := (b.2 - a.2).natAbs
  let sg : ℤ := if a.2 ≤ b.2 then 1 else -1
  have hsg_abs : |sg| = 1 := by dsimp only [sg]; split_ifs <;> norm_num
  have hsg_end : a.2 + sg * (d : ℤ) = b.2 := by
    dsimp only [sg, d]; split_ifs with hle
    · rw [one_mul, Int.natAbs_of_nonneg (by omega)]; omega
    · have hneg : ((b.2 - a.2).natAbs : ℤ) = -(b.2 - a.2) :=
        Int.ofNat_natAbs_of_nonpos (by omega)
      omega
  have hstep_rec : ∀ n ≤ d,
      ValidLB5List r s₂ ρ A H ξ₀ true y₀
        (L ++ (List.range n).map fun k ↦ ⟨(a.1, a.2 + sg * ((k + 1 : ℕ) : ℤ)), false, ∅⟩) ∧
      listEnd y₀
        (L ++ (List.range n).map fun k ↦ ⟨(a.1, a.2 + sg * ((k + 1 : ℕ) : ℤ)), false, ∅⟩) =
        (a.1, a.2 + sg * (n : ℤ)) := by
    intro n hn
    induction n with
    | zero => exact ⟨by simpa using hL, by simp [a]⟩
    | succ n ih =>
      obtain ⟨hvn, hend⟩ := ih (by omega)
      rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
      refine ⟨validLB5List_append_singleton hvn ?_ (fun h ↦ by simp at h), ?_⟩
      · simp only [hend, ↓reduceIte, true_and]
        have hdiff : a.2 + sg * ((n + 1 : ℕ) : ℤ) - (a.2 + sg * (n : ℤ)) = sg := by
          push_cast; ring
        rw [hdiff, hsg_abs]
      · exact listEnd_append_singleton _ _ _
  obtain ⟨hv, hend⟩ := hstep_rec d le_rfl
  refine ⟨hv, ?_, by simp [expandVertSteps], fun s hs ↦ ?_⟩
  · rw [show expandVertSteps a b = (List.range d).map _ from rfl, hend, hsg_end, ← hx]
  · simp only [expandVertSteps, List.mem_map] at hs; obtain ⟨_, _, rfl⟩ := hs; rfl

private lemma exists_nodup_validLB5List {r s₂ ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)} {y₀ : ℤ × ℤ} :
    ∀ n : ℕ, ∀ L : List LB5Step, L.length ≤ n → ValidLB5List r s₂ ρ A H ξ₀ true y₀ L →
      ∃ L' : List LB5Step, L'.length ≤ L.length ∧ listEnd y₀ L' = listEnd y₀ L ∧
        ValidLB5List r s₂ ρ A H ξ₀ true y₀ L' ∧ (y₀ :: L'.map LB5Step.pt).Nodup := by
  intro n
  induction n with
  | zero =>
    intro L hlen hV
    have hnil : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst hnil; exact ⟨[], le_rfl, rfl, hV, List.nodup_singleton y₀⟩
  | succ n ih =>
    intro L hlen hV
    let verts : List (ℤ × ℤ) := y₀ :: L.map LB5Step.pt
    by_cases hnd : verts.Nodup
    · exact ⟨L, le_rfl, rfl, hV, hnd⟩
    · have hdup : ∃ i j : ℕ, ∃ (hij : i < j) (hj : j < verts.length),
          verts[i]'(hij.trans hj) = verts[j] := by
        by_contra hall; push Not at hall
        apply hnd; rw [List.nodup_iff_injective_getElem]
        intro a b hab
        rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
        · exact absurd hab (hall a.1 b.1 hlt b.2)
        · exact Fin.ext heq
        · exact absurd hab.symm (hall b.1 a.1 hgt a.2)
      obtain ⟨i, j, hij, hjlt, hveq⟩ := hdup
      have hj_le : j ≤ L.length := by simp [verts] at hjlt; omega
      let L1 : List LB5Step := L.take i ++ L.drop j
      have hL1_len : L1.length < L.length := by
        simp [L1, List.length_take, List.length_drop]; omega
      have hvert_eq : ∀ k (hk : k ≤ L.length),
          verts[k]'(by simp [verts]; omega) =
            if h0 : k = 0 then y₀ else (L[k - 1]'(by omega)).pt := by
        intro k _; cases k <;> simp [verts]
      have hsplice_pt : (if h0 : i = 0 then y₀ else (L[i - 1]'(by omega)).pt) =
          (L[j - 1]'(by omega)).pt := by
        have h1 := hvert_eq i (by omega)
        have h2 := hvert_eq j hj_le
        have hjne : j ≠ 0 := by omega
        simp only [hjne, ↓reduceDIte] at h2
        rw [← h1, ← h2]; exact hveq
      have hidx_map : ∀ k (hk : k < L1.length),
          L1[k] = L[if k < i then k else k + (j - i)]'(by
            simp only [L1, List.length_append, List.length_take, List.length_drop] at hk
            split_ifs <;> omega) := by
        intro k hk; simp only [L1]
        by_cases hki : k < i
        · have hlt_t : k < (L.take i).length := by simp [List.length_take]; omega
          rw [List.getElem_append_left hlt_t, List.getElem_take]
          simp only [hki, ↓reduceIte]
        · have hge_t : (L.take i).length ≤ k := by simp [List.length_take]; omega
          rw [List.getElem_append_right hge_t, List.getElem_drop]
          simp only [hki, ↓reduceIte, List.length_take, min_eq_left (by omega : i ≤ L.length)]
          congr 1; omega
      have hL1_valid : ValidLB5List r s₂ ρ A H ξ₀ true y₀ L1 := by
        refine ⟨fun k hk ↦ ?_, fun a ha b hb hab hLa hLb ↦ ?_⟩
        · have hcur := hidx_map k hk
          by_cases hki : k < i
          · have hprev : (if h0 : k = 0 then y₀ else L1[k - 1].pt) =
                (if h0 : k = 0 then y₀ else L[k - 1].pt) := by
              split_ifs with h0
              · rfl
              · have := hidx_map (k - 1) (by omega)
                simp only [show k - 1 < i by omega, ↓reduceIte] at this; rw [this]
            simp only [hki, ↓reduceIte] at hcur
            simpa only [hcur, hprev] using hV.1 k (by omega)
          · by_cases hkeq : k = i
            · subst hkeq
              have hcur' : L1[k] = L[j]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk
                omega) := by
                simpa [show ¬ k < k by omega, show k + (j - k) = j by omega] using hcur
              have hprev : (if h0 : k = 0 then y₀ else L1[k - 1].pt) = L[j - 1].pt := by
                split_ifs with h0
                · simpa [h0] using hsplice_pt
                · have := hidx_map (k - 1) (by omega)
                  simp only [show k - 1 < k by omega, ↓reduceIte] at this
                  rw [this]; simpa [h0] using hsplice_pt
              have hjne : j ≠ 0 := by omega
              have hVj := hV.1 j (by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk
                omega)
              simp only [hjne, ↓reduceDIte] at hVj
              simpa only [hcur', hprev] using hVj
            · have hkgt : i < k := by omega
              have hcur' : L1[k] = L[k + (j - i)]'(by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk
                omega) := by simpa [hki] using hcur
              have hprev : (if h0 : k = 0 then y₀ else L1[k - 1].pt) =
                  (L[k + (j - i) - 1]'(by
                    simp only [L1, List.length_append, List.length_take, List.length_drop] at hk
                    omega)).pt := by
                have hkne : k ≠ 0 := by omega
                simp only [hkne, ↓reduceDIte]
                have := hidx_map (k - 1) (by omega)
                simp only [show ¬ (k - 1 < i) by omega, ↓reduceIte] at this
                rw [this]; congr 2; omega
              have hjne : k + (j - i) ≠ 0 := by omega
              have hVk := hV.1 (k + (j - i)) (by
                simp only [L1, List.length_append, List.length_take, List.length_drop] at hk
                omega)
              simp only [hjne, ↓reduceDIte] at hVk
              simpa only [hcur', hprev] using hVk
        · rw [hidx_map a ha] at hLa ⊢
          rw [hidx_map b hb] at hLb ⊢
          refine hV.2 _ _ _ _ ?_ hLa hLb
          split_ifs <;> omega
      have hL1_end : listEnd y₀ L1 = listEnd y₀ L := by
        by_cases hdrop : j < L.length
        · have hne1 : L.drop j ≠ [] := fun h ↦ by
            have := congrArg List.length h; simp at this; omega
          have hneL : L ≠ [] := fun h ↦ by simp [h] at hdrop
          have hlast1 : L1.getLast? = (L.drop j).getLast? := by
            simp [L1, List.getLast?_append_of_ne_nil _ hne1]
          have hlast2 : (L.drop j).getLast? = L.getLast? := by
            rw [List.getLast?_eq_some_getLast hne1, List.getLast?_eq_some_getLast hneL,
              List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_drop]
            congr 2; simp; omega
          simp [listEnd, hlast1, hlast2]
        · have hjE : j = L.length := by omega
          have hiL : i ≤ L.length := by omega
          have h1 : L1 = L.take i := by simp [L1, List.drop_eq_nil_of_le (le_of_eq hjE.symm)]
          have hneL : L ≠ [] := fun h ↦ by simp [verts, h] at hjlt; omega
          have hLend : listEnd y₀ L = L[L.length - 1].pt := by
            rw [listEnd, List.getLast?_eq_some_getLast hneL, List.getLast_eq_getElem]
          have hL1end : listEnd y₀ L1 = if h0 : i = 0 then y₀ else (L[i - 1]'(by omega)).pt := by
            rw [h1]
            split_ifs with h0
            · simp [h0, listEnd]
            · have hnet : L.take i ≠ [] := fun h ↦ by
                have := congrArg List.length h
                simp [List.length_take, min_eq_left hiL] at this; omega
              rw [listEnd, List.getLast?_eq_some_getLast hnet, List.getLast_eq_getElem,
                List.getElem_take]
              simp [List.length_take, min_eq_left hiL]
          have hLend' : L[L.length - 1]'(by omega) = L[j - 1]'(by omega) := by congr 1; omega
          rw [hL1end, hLend, hLend']; exact hsplice_pt
      obtain ⟨L', hL'len, hL'end, hL'v, hL'nd⟩ := ih L1 (by omega) hL1_valid
      exact ⟨L', hL'len.trans hL1_len.le, hL'end.trans hL1_end, hL'v, hL'nd⟩

/-- **`\label{lemma-L-inf-lb5}`**: Any `IsInfLLB4Path` of length `t` to `x` yields a self-avoiding
`IsInfLLB5Path` of length `s ≤ ρ * t` with the same starting point `ys 0 = xs 0 ∉ B` and endpoint
`ys (Fin.last s) = x`, making unit vertical moves and lateral moves of `ℓ∞`-length at most `5 * R`
with pairwise disjoint `s₂`-element black witnesses. -/
theorem infL_lb5 {r s₂ ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hs₂ : 1 ≤ s₂) (hr : 1 ≤ r) (hρ : 1 ≤ ρ) {t : ℕ} {x : ℤ × ℤ} {xs : Fin (t + 1) → ℤ × ℤ}
    (h4 : IsInfLLB4Path r s₂ ρ A H ξ₀ t x xs) :
    ∃ s ≤ ρ * t, ∃ ys : Fin (s + 1) → ℤ × ℤ, ∃ isLat : Fin s → Bool,
      ∃ W : Fin s → Finset (ℤ × ℤ),
        ys 0 = xs 0 ∧ IsInfLLB5Path r s₂ ρ A H ξ₀ x s ys isLat W := by
  classical
  have h4' := (isInfLLB4Path_def ..).mp h4
  let K := ξ₀ ∩ (infLBox A H : Set (ℤ × ℤ))
  let W0 : Fin t → Finset (ℤ × ℤ) := fun i ↦
    if h : (xs i.succ).1 ≠ (xs i.castSucc).1 then Classical.choose (h4'.2.2.2 i h) else ∅
  have hW0 : ∀ i : Fin t, (xs i.succ).1 ≠ (xs i.castSucc).1 →
      #(W0 i) = s₂ ∧ (W0 i : Set (ℤ × ℤ)) ⊆ K ∧
      ∀ z ∈ W0 i, |z.1 - (xs i.succ).1| ≤ (2 * infLBlueRad r ρ : ℤ) ∧
        |z.2 - (xs i.succ).2| ≤ (2 * infLBlueRad r ρ : ℤ) := fun i h ↦ by
    have heq : W0 i = Classical.choose (h4'.2.2.2 i h) := by
      dsimp only [W0]; split_ifs; rfl
    rw [heq]; exact Classical.choose_spec (h4'.2.2.2 i h)
  -- Step A: backwards-greedy shortcutting on `xs`
  have hgreedy : ∀ m (hm : m ≤ t),
      ∃ L : List LB5Step, L.length ≤ m ∧ listEnd (xs 0) L = xs ⟨m, by omega⟩ ∧
        ValidLB5List r s₂ ρ A H ξ₀ false (xs 0) L ∧
        ∀ s ∈ L, s.isLat = true → ∃ k : Fin t, k.1 < m ∧
          (xs k.succ).1 ≠ (xs k.castSucc).1 ∧ s.wit = W0 k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero =>
        exact ⟨[], le_rfl, rfl, ⟨fun _ hi ↦ by simp at hi, fun _ hi ↦ by simp at hi⟩,
          fun _ hs ↦ by simp at hs⟩
      | succ m =>
        let idx : Fin t := ⟨m, by omega⟩
        by_cases hH : (xs idx.succ).1 ≠ (xs idx.castSucc).1
        · let S_hit : Finset (Fin t) := Finset.univ.filter fun k ↦
            k.1 ≤ m ∧ (xs k.succ).1 ≠ (xs k.castSucc).1 ∧ ¬ Disjoint (W0 k) (W0 idx)
          have hidx_mem : idx ∈ S_hit := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, le_rfl, hH, ?_⟩
            rw [Finset.disjoint_self_iff_empty]; intro hemp
            have hc := (hW0 idx hH).1; rw [hemp, Finset.card_empty] at hc; omega
          let k₀ : Fin t := S_hit.min' ⟨idx, hidx_mem⟩
          have hk₀_mem := Finset.mem_filter.mp (Finset.min'_mem S_hit ⟨idx, hidx_mem⟩)
          have hk₀_le : k₀.1 ≤ m := hk₀_mem.2.1
          obtain ⟨L₀, hL₀len, hL₀end, hL₀v, hL₀w⟩ := ih k₀.1 (by omega) (by omega)
          have hdist : |(xs idx.succ).1 - (xs k₀.castSucc).1| ≤ (5 * infLBlueRad r ρ : ℤ) ∧
              |(xs idx.succ).2 - (xs k₀.castSucc).2| ≤ (5 * infLBlueRad r ρ : ℤ) := by
            rw [Finset.not_disjoint_iff] at hk₀_mem
            obtain ⟨z, hz1, hz2⟩ := hk₀_mem.2.2.2
            have hb1 := (hW0 k₀ hk₀_mem.2.2.1).2.2 z hz1
            have hb2 := (hW0 idx hH).2.2 z hz2
            have hρR : (ρ : ℤ) ≤ (infLBlueRad r ρ : ℤ) := by
              rw [infLBlueRad_def]; exact_mod_cast (by nlinarith : ρ ≤ 2 * r * ρ)
            have hk_step : |(xs k₀.succ).1 - (xs k₀.castSucc).1| ≤ (ρ : ℤ) ∧
                |(xs k₀.succ).2 - (xs k₀.castSucc).2| ≤ (ρ : ℤ) := by
              rcases mem_crossNhd.mp (h4'.2.2.1 k₀) with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨h1, by rw [h2, sub_self, abs_zero]; positivity⟩
              · exact ⟨by rw [h1, sub_self, abs_zero]; positivity, h2⟩
            simp only [abs_le] at hb1 hb2 hk_step ⊢
            exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
          let step : LB5Step := ⟨xs idx.succ, true, W0 idx⟩
          refine ⟨L₀ ++ [step], by simp; omega, listEnd_append_singleton _ _ _, ?_, ?_⟩
          · refine validLB5List_append_singleton hL₀v ?_ (fun _ i hi hLi ↦ ?_)
            · simp only [step, hL₀end, Bool.true_eq_false, ↓reduceIte]
              exact ⟨hdist.1, hdist.2, (hW0 idx hH).1, (hW0 idx hH).2.1, (hW0 idx hH).2.2⟩
            · obtain ⟨k, hklt, hkH, hkw⟩ := hL₀w L₀[i] (List.getElem_mem hi) hLi
              rw [hkw]; by_contra hnotd
              have hk_in : k ∈ S_hit := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by omega, hkH, hnotd⟩
              exact absurd hklt (not_lt_of_ge (Finset.min'_le S_hit k hk_in))
          · intro s hs hlat
            simp only [List.mem_append, List.mem_singleton] at hs
            rcases hs with hs | rfl
            · obtain ⟨k, hklt, hkH, hkw⟩ := hL₀w s hs hlat
              exact ⟨k, by omega, hkH, hkw⟩
            · exact ⟨idx, Nat.lt_succ_self m, hH, rfl⟩
        · push Not at hH
          obtain ⟨L₀, hL₀len, hL₀end, hL₀v, hL₀w⟩ := ih m (Nat.lt_succ_self m) (by omega)
          let step : LB5Step := ⟨xs idx.succ, false, ∅⟩
          have hdy : |(xs idx.succ).2 - (xs idx.castSucc).2| ≤ (ρ : ℤ) := by
            rcases mem_crossNhd.mp (h4'.2.2.1 idx) with ⟨_, h2⟩ | ⟨_, h2⟩
            · rw [h2, sub_self, abs_zero]; positivity
            · exact h2
          refine ⟨L₀ ++ [step], by simp; omega, listEnd_append_singleton _ _ _, ?_, ?_⟩
          · refine validLB5List_append_singleton hL₀v ?_ (fun h ↦ by simp [step] at h)
            simp only [step, hL₀end, ↓reduceIte, Bool.false_eq_true]
            exact ⟨hH, hdy⟩
          · intro s hs hlat
            simp only [List.mem_append, List.mem_singleton] at hs
            rcases hs with hs | rfl
            · obtain ⟨k, hklt, hkH, hkw⟩ := hL₀w s hs hlat
              exact ⟨k, by omega, hkH, hkw⟩
            · simp [step] at hlat
  obtain ⟨Lg, hLg_len, hLg_end, hLg_v, _⟩ := hgreedy t le_rfl
  -- Step B: expand vertical steps to unit length while tracking lateral witness provenance
  have hexpand : ∀ L : List LB5Step, ValidLB5List r s₂ ρ A H ξ₀ false (xs 0) L →
      ∃ Le : List LB5Step, Le.length ≤ ρ * L.length ∧ listEnd (xs 0) Le = listEnd (xs 0) L ∧
        ValidLB5List r s₂ ρ A H ξ₀ true (xs 0) Le ∧
        ∀ u ∈ Le, u.isLat = true →
          ∃ k : ℕ, ∃ hk : k < L.length, L[k].isLat = true ∧ u.wit = L[k].wit := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _
      exact ⟨[], by simp, rfl, ⟨fun _ hi ↦ by simp at hi, fun _ hi ↦ by simp at hi⟩,
        fun _ hu ↦ by simp at hu⟩
    | append_singleton L s ih =>
      intro hV
      have hVL : ValidLB5List r s₂ ρ A H ξ₀ false (xs 0) L := by
        refine ⟨fun i hi ↦ ?_, fun i hi j hj hij hLi hLj ↦ ?_⟩
        · have h1 := hV.1 i (by simp; omega)
          have hcur : (L ++ [s])[i]'(by simp; omega) = L[i] := List.getElem_append_left hi
          have hprev : (if h0 : i = 0 then xs 0 else ((L ++ [s])[i - 1]'(by simp; omega)).pt) =
              (if h0 : i = 0 then xs 0 else (L[i - 1]'(by omega)).pt) := by
            split_ifs with h0
            · rfl
            · rw [List.getElem_append_left (by omega)]
          simpa only [hcur, hprev] using h1
        · have h2 := hV.2 i (by simp; omega) j (by simp; omega) hij
          rw [List.getElem_append_left hi, List.getElem_append_left hj] at h2
          exact h2 hLi hLj
      obtain ⟨Le, hLe_len, hLe_end, hLe_v, hLe_prov⟩ := ih hVL
      have hs_v := hV.1 L.length (by simp)
      have hcur_s : (L ++ [s])[L.length] = s := by simp
      have hprev_s : (if h0 : L.length = 0 then xs 0 else (L ++ [s])[L.length - 1].pt) =
          listEnd (xs 0) L := by
        split_ifs with h0
        · rw [List.length_eq_zero_iff.mp h0]; rfl
        · rw [List.getElem_append_left (by omega)]
          have hne : L ≠ [] := fun h ↦ h0 (by simp [h])
          rw [listEnd, List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      simp only [hcur_s, hprev_s] at hs_v
      by_cases hsl : s.isLat = false
      · simp only [hsl, ↓reduceIte, Bool.false_eq_true] at hs_v
        obtain ⟨hv', hend', hlen', hflat⟩ :=
          validLB5List_append_expandVert hLe_v (hLe_end ▸ hs_v.1)
        refine ⟨Le ++ expandVertSteps (listEnd (xs 0) Le) s.pt, ?_, ?_, hv', ?_⟩
        · rw [List.length_append, hlen', hLe_end, List.length_append, List.length_singleton]
          have hdle : (s.pt.2 - (listEnd (xs 0) L).2).natAbs ≤ ρ := by
            have := hs_v.2; rw [abs_le] at this; omega
          nlinarith
        · rw [hend', listEnd_append_singleton]
        · intro u hu hulat
          rw [List.mem_append] at hu
          rcases hu with huLe | huE
          · obtain ⟨k, hk, hLk, hwk⟩ := hLe_prov u huLe hulat
            refine ⟨k, by simp; omega, ?_, ?_⟩ <;> rwa [List.getElem_append_left hk]
          · exact absurd (hflat u huE) (by simp [hulat])
      · simp only [hsl] at hs_v
        have hlat_s : s.isLat = true := Bool.eq_true_of_not_eq_false hsl
        refine ⟨Le ++ [s], ?_, by rw [listEnd_append_singleton, listEnd_append_singleton],
          validLB5List_append_singleton hLe_v ?_ (fun _ i hi hLi ↦ ?_), ?_⟩
        · simp only [List.length_append, List.length_singleton]; nlinarith
        · have hs_v' := hs_v
          simp only [hsl, hLe_end] at hs_v' ⊢
          exact hs_v'
        · obtain ⟨k, hk, hLk, hwk⟩ := hLe_prov Le[i] (List.getElem_mem hi) hLi
          rw [hwk]
          have h2 := hV.2 k (by simp; omega) L.length (by simp) (by omega)
          rw [List.getElem_append_left hk] at h2
          simp only [List.getElem_append_right (le_refl L.length), Nat.sub_self,
            List.getElem_cons_zero] at h2
          exact h2 hLk hlat_s
        · intro u hu hulat
          simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with huLe | rfl
          · obtain ⟨k, hk, hLk, hwk⟩ := hLe_prov u huLe hulat
            refine ⟨k, by simp; omega, ?_, ?_⟩ <;> rwa [List.getElem_append_left hk]
          · refine ⟨L.length, by simp, ?_, ?_⟩ <;> simp [hlat_s]
  obtain ⟨Le, hLe_len, hLe_end, hLe_v, _⟩ := hexpand Lg hLg_v
  -- Step C: loop erasure and conversion to `Fin (s + 1)`
  obtain ⟨Lf, hLf_len, hLf_end, hLf_v, hLf_nd⟩ :=
    exists_nodup_validLB5List Le.length Le le_rfl hLe_v
  let s := Lf.length
  let verts : List (ℤ × ℤ) := xs 0 :: Lf.map LB5Step.pt
  have hverts_len : verts.length = s + 1 := by simp [verts, s]
  let ys : Fin (s + 1) → ℤ × ℤ := fun i ↦ verts[i.1]'(by omega)
  let isLat : Fin s → Bool := fun i ↦ Lf[i.1].isLat
  let W : Fin s → Finset (ℤ × ℤ) := fun i ↦ Lf[i.1].wit
  refine ⟨s, hLf_len.trans (hLe_len.trans (Nat.mul_le_mul_left ρ hLg_len)), ys, isLat, W, rfl,
    h4'.1, ?_, ?_, fun i ↦ ?_,
    fun i j hij hi hj ↦ hLf_v.2 i.1 i.2 j.1 j.2 (Fin.val_ne_of_ne hij) hi hj⟩
  · have hlast : ys (Fin.last s) = listEnd (xs 0) Lf := by
      cases hLf : Lf with
      | nil => simp [ys, verts, s, hLf, listEnd]
      | cons a tl =>
        have hne : a :: tl ≠ [] := List.cons_ne_nil a tl
        rw [listEnd, List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
        simp only [ys, verts, s, hLf, Fin.val_last, List.length_cons, List.map_cons,
          List.getElem_cons_succ, Nat.add_sub_cancel]
        change ((a :: tl).map LB5Step.pt)[tl.length] = (a :: tl)[tl.length].pt
        rw [List.getElem_map]
    rw [hlast, hLf_end, hLe_end, hLg_end]; exact h4'.2.1
  · intro a b hab
    have hnd_v : verts.Nodup := hLf_nd
    have hinj := List.nodup_iff_injective_getElem.mp hnd_v
    have heq := hinj (a₁ := ⟨a.1, by omega⟩) (a₂ := ⟨b.1, by omega⟩) hab
    exact Fin.ext (congrArg (Fin.val : Fin verts.length → ℕ) heq)
  · have hvi := hLf_v.1 i.1 i.2
    have hsucc : ys i.succ = Lf[i.1].pt := by simp [ys, verts]
    have hprev : ys i.castSucc =
        if h0 : i.1 = 0 then xs 0 else (Lf[i.1 - 1]'(by omega)).pt := by
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · simp [ys, verts, hi0]
      · have hne : i.1 ≠ 0 := Nat.ne_of_gt hipos
        simp only [hne, ↓reduceDIte, ys, verts, Fin.val_castSucc]
        have hstep : (xs 0 :: Lf.map LB5Step.pt)[i.1]'(by simp [s]) =
            (xs 0 :: Lf.map LB5Step.pt)[(i.1 - 1) + 1]'(by simp [s]; omega) := by
          congr 1; omega
        rw [hstep, List.getElem_cons_succ, List.getElem_map]
    simpa only [isLat, W, hsucc, hprev, ↓reduceIte] using hvi

/-- Every `lb5` path changes horizontal coordinate by at most `5 * R` per lateral move. -/
theorem infL_lb5_horiz_diff_le {r s₂ ρ A H : ℕ} {ξ₀ : Set (ℤ × ℤ)} {x : ℤ × ℤ} {s : ℕ}
    {ys : Fin (s + 1) → ℤ × ℤ} {isLat : Fin s → Bool} {W : Fin s → Finset (ℤ × ℤ)}
    (h5 : IsInfLLB5Path r s₂ ρ A H ξ₀ x s ys isLat W) :
    |x.1 - (ys 0).1| ≤
      ((#(Finset.univ.filter (fun i : Fin s ↦ isLat i = true)) *
        (5 * infLBlueRad r ρ) : ℕ) : ℤ) := by
  classical
  have haux : ∀ k (hk : k ≤ s),
      |(ys ⟨k, by omega⟩).1 - (ys 0).1| ≤
        ((#(Finset.univ.filter (fun i : Fin s ↦ i.1 < k ∧ isLat i = true)) *
          (5 * infLBlueRad r ρ) : ℕ) : ℤ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hprev := ih (by omega)
      let idx : Fin s := ⟨k, by omega⟩
      have hstep := h5.2.2.2.1 idx
      by_cases hl : isLat idx = false
      · simp only [hl, ↓reduceIte] at hstep
        have hsub : Finset.univ.filter (fun i : Fin s ↦ i.1 < k ∧ isLat i = true) ⊆
            Finset.univ.filter (fun i : Fin s ↦ i.1 < k + 1 ∧ isLat i = true) := fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨by omega, hi.2⟩
        have hle := Finset.card_le_card hsub
        rw [show (ys ⟨k + 1, by omega⟩).1 = (ys ⟨k, by omega⟩).1 from hstep.1]
        exact hprev.trans (by exact_mod_cast Nat.mul_le_mul_right _ hle)
      · simp only [hl] at hstep
        have hlt_t : isLat idx = true := Bool.eq_true_of_not_eq_false hl
        have heq_f : Finset.univ.filter (fun i : Fin s ↦ i.1 < k + 1 ∧ isLat i = true) =
            insert idx (Finset.univ.filter (fun i : Fin s ↦ i.1 < k ∧ isLat i = true)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hi1, hi2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi1 with h | h
            · exact Or.inr ⟨h, hi2⟩
            · exact Or.inl (Fin.ext h)
          · rintro (rfl | ⟨hi1, hi2⟩)
            · exact ⟨Nat.lt_succ_self k, hlt_t⟩
            · exact ⟨by omega, hi2⟩
        have hnot : idx ∉ Finset.univ.filter (fun i : Fin s ↦ i.1 < k ∧ isLat i = true) := by
          simp [idx]
        rw [heq_f, Finset.card_insert_of_notMem hnot, Nat.add_mul, Nat.one_mul]
        have hd : |(ys ⟨k + 1, by omega⟩).1 - (ys ⟨k, by omega⟩).1| ≤
            (5 * infLBlueRad r ρ : ℤ) := hstep.1
        push_cast at hprev hd ⊢; rw [abs_le] at hprev hd ⊢; omega
  have heq : Finset.univ.filter (fun i : Fin s ↦ i.1 < s ∧ isLat i = true) =
      Finset.univ.filter (fun i : Fin s ↦ isLat i = true) := by
    ext i; simp
  have := haux s le_rfl
  rw [heq] at this
  have hlast : ys ⟨s, by omega⟩ = x := h5.2.1
  simpa [hlast] using this

end GreenPaths

/-! ### 2. Probabilistic bounds for `(E1)`, `(E2)`, and `\label{lemma-L-inf-lb3}` -/

section ProbabilisticInertness

private lemma measurableSet_of_inter_finset {ι : Type*} (F : Finset ι) {E : Set (Set ι)}
    (hdep : ∀ S : Set ι, S ∈ E ↔ S ∩ (F : Set ι) ∈ E) : MeasurableSet E := by
  classical
  have heq : E = ⋃ K ∈ F.powerset.filter (fun K : Finset ι ↦ (K : Set ι) ∈ E),
      ({S : Set ι | (K : Set ι) ⊆ S} ∩ ⋂ x ∈ F \ K, {S : Set ι | x ∉ S}) := by
    ext S
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_sdiff, exists_prop]
    refine ⟨fun hS ↦ ?_, fun ⟨K, ⟨hKF, hKE⟩, hKS, hdisj⟩ ↦ ?_⟩
    · let K : Finset ι := F.filter (fun x ↦ x ∈ S)
      have hKeq : (K : Set ι) = S ∩ (F : Set ι) := by
        ext x; simp [K, and_comm]
      refine ⟨K, ⟨Finset.filter_subset _ _, hKeq ▸ (hdep S).mp hS⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · exact (Finset.mem_filter.mp hx).2
      · intro hxS; exact hx.2 (Finset.mem_filter.mpr ⟨hx.1, hxS⟩)
    · have hKeq : S ∩ (F : Set ι) = (K : Set ι) := by
        ext x; simp only [Set.mem_inter_iff, Finset.mem_coe]
        refine ⟨fun ⟨hxS, hxF⟩ ↦ ?_, fun hxK ↦ ⟨hKS hxK, hKF hxK⟩⟩
        by_contra hxK; exact hdisj x ⟨hxF, hxK⟩ hxS
      exact (hdep S).mpr (hKeq ▸ hKE)
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun K _ ↦ (measurableSet_subset_finset K).inter ?_
  refine Finset.measurableSet_biInter _ fun x _ ↦ ?_
  have hmem : {S : Set ι | x ∉ S} = {S : Set ι | (({x} : Finset ι) : Set ι) ⊆ S}ᶜ := by
    ext S; simp
  rw [hmem]
  exact (measurableSet_subset_finset ({x} : Finset ι)).compl

private lemma probReal_isInfLSatRow_le (r ρ A H : ℕ) (c y : ℤ) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | IsInfLSatRow r ρ A H ξ₀ c y} ≤
      ((1 + (2 * infLSatDist r ρ + 1) ^ 2 : ℕ) : ℝ) * (p : ℝ) := by
  classical
  let Ix := Finset.Icc (c - (infLSatDist r ρ : ℤ)) (c + (infLSatDist r ρ : ℤ))
  have hIcard : #Ix = 2 * infLSatDist r ρ + 1 := by
    dsimp only [Ix]; rw [Int.card_Icc]; omega
  let pairs := (Ix ×ˢ Ix).filter (fun ab ↦ ab.1 ≠ ab.2)
  have hsub : {ξ₀ : Set (ℤ × ℤ) | IsInfLSatRow r ρ A H ξ₀ c y} ⊆
      {ξ₀ | (({(c, y)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ∪
        ⋃ ab ∈ pairs, {ξ₀ | (({(ab.1, y), (ab.2, y)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} := by
    intro ξ₀ h
    change IsInfLSatRow r ρ A H ξ₀ c y at h
    rw [isInfLSatRow_def] at h
    rcases h with h1 | ⟨x₁, x₂, hne, hd1, hd2, hb1, hb2⟩
    · exact Or.inl (by simpa using h1.1)
    · right
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨(x₁, x₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr (by rw [abs_le] at hd1; omega),
         Finset.mem_Icc.mpr (by rw [abs_le] at hd2; omega)⟩, hne⟩, ?_⟩
      intro z hz; rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hb1.1
      · exact hb2.1
  have hm1 := measureReal_mono (μ := setBer((Set.univ : Set (ℤ × ℤ)), p)) hsub (measure_ne_top _ _)
  have hm2 := measureReal_union_le (μ := setBer((Set.univ : Set (ℤ × ℤ)), p))
    {ξ₀ | (({(c, y)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀}
    (⋃ ab ∈ pairs, {ξ₀ | (({(ab.1, y), (ab.2, y)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀})
  have hm3 := measureReal_biUnion_finset_le (μ := setBer((Set.univ : Set (ℤ × ℤ)), p)) pairs
    (fun ab ↦ {ξ₀ | (({(ab.1, y), (ab.2, y)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀})
  have hsingle : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | (({(c, y)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} = (p : ℝ) := by
    simpa using setBernoulli_real_subset_finset p
      (Set.subset_univ (({(c, y)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)))
  have hpair : ∀ ab ∈ pairs, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | (({(ab.1, y), (ab.2, y)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} =
      (p : ℝ) ^ 2 := fun ab hab ↦ by
    have hne : (ab.1, y) ≠ (ab.2, y) := fun h ↦ (Finset.mem_filter.mp hab).2 (Prod.mk.inj h).1
    have hc : #({(ab.1, y), (ab.2, y)} : Finset (ℤ × ℤ)) = 2 := Finset.card_pair hne
    simpa [hc] using setBernoulli_real_subset_finset p
      (Set.subset_univ (({(ab.1, y), (ab.2, y)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)))
  have hsum_le : ∑ ab ∈ pairs,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | (({(ab.1, y), (ab.2, y)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} ≤
      (((2 * infLSatDist r ρ + 1) ^ 2 : ℕ) : ℝ) * (p : ℝ) := by
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul]
    have hcard : #pairs ≤ (2 * infLSatDist r ρ + 1) ^ 2 := by
      calc #pairs ≤ #(Ix ×ˢ Ix) := Finset.card_le_card (Finset.filter_subset _ _)
        _ = (2 * infLSatDist r ρ + 1) ^ 2 := by rw [Finset.card_product, hIcard, sq]
    have hp2 : (p : ℝ) ^ 2 ≤ (p : ℝ) := by
      nlinarith [unitInterval.nonneg p, unitInterval.le_one p]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hp2 (by positivity))
  calc (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | IsInfLSatRow r ρ A H ξ₀ c y}
      ≤ (p : ℝ) + (((2 * infLSatDist r ρ + 1) ^ 2 : ℕ) : ℝ) * (p : ℝ) := by linarith
    _ = ((1 + (2 * infLSatDist r ρ + 1) ^ 2 : ℕ) : ℝ) * (p : ℝ) := by push_cast; ring

/-- Combinatorial constant bounding the saturation probability of a vertical line. -/
def infLSatConst (r ρ : ℕ) : ℕ :=
  ((infLSatDist r ρ + 1) * (1 + (2 * infLSatDist r ρ + 1) ^ 2)) ^ r

/-- Upper bound on the probability that a fixed vertical line `x = c` is saturated inside `B`. -/
theorem probReal_isInfLSaturatedLine_le (r ρ A H : ℕ) (c : ℤ) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | IsInfLSaturatedLine r ρ A H ξ₀ c} ≤
      (infLSatConst r ρ : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ r := by
  classical
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  let Y := Finset.Icc (-(H : ℤ)) (H : ℤ)
  have hYcard : #Y = 2 * H + 1 := by dsimp only [Y]; rw [Int.card_Icc]; omega
  let rowWin : ℤ → Finset (Finset ℤ) := fun y₀ ↦
    (Finset.Icc y₀ (y₀ + (infLSatDist r ρ : ℤ))).powersetCard r
  have hsub : {ξ₀ : Set (ℤ × ℤ) | IsInfLSaturatedLine r ρ A H ξ₀ c} ⊆
      ⋃ y₀ ∈ Y, ⋃ S ∈ rowWin y₀, ⋂ y ∈ S, {ξ₀ | IsInfLSatRow r ρ A H ξ₀ c y} := by
    intro ξ₀ hsat
    change IsInfLSaturatedLine r ρ A H ξ₀ c at hsat
    rw [isInfLSaturatedLine_def] at hsat
    obtain ⟨_, y₀, hy₀, S, hSc, hSw, hSs⟩ := hsat
    simp only [Set.mem_iUnion, Set.mem_iInter, exists_prop]
    refine ⟨y₀, Finset.mem_Icc.mpr (abs_le.mp hy₀), S,
      Finset.mem_powersetCard.mpr ⟨fun y hy ↦ Finset.mem_Icc.mpr (hSw y hy), hSc⟩, hSs⟩
  have hrow_prod : ∀ y₀ : ℤ, ∀ S ∈ rowWin y₀,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        (⋂ y ∈ S, {ξ₀ | IsInfLSatRow r ρ A H ξ₀ c y}) ≤
        (((1 + (2 * infLSatDist r ρ + 1) ^ 2 : ℕ) : ℝ) * (p : ℝ)) ^ r := by
    intro y₀ S hS
    have hSc : #S = r := (Finset.mem_powersetCard.mp hS).2
    have hdisj : (S : Set ℤ).PairwiseDisjoint (fun y : ℤ ↦ (Set.univ : Set ℤ) ×ˢ {y}) := by
      intro y₁ _ y₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hz1 hz2; exact hne (hz1.2.symm.trans hz2.2)
    have hmeas : ∀ y ∈ S, MeasurableSet {ξ₀ : Set (ℤ × ℤ) | IsInfLSatRow r ρ A H ξ₀ c y} :=
      fun y _ ↦ measurableSet_of_inter_finset (infLBox A H) fun ξ₀ ↦ by
        simp only [Set.mem_ofPred_eq, isInfLSatRow_def, Set.inter_assoc, Set.inter_self]
    have hdep : ∀ y ∈ S, ∀ ξ₀ : Set (ℤ × ℤ),
        ξ₀ ∈ {ξ | IsInfLSatRow r ρ A H ξ c y} ↔
          ξ₀ ∩ ((Set.univ : Set ℤ) ×ˢ {y}) ∈ {ξ | IsInfLSatRow r ρ A H ξ c y} := fun y _ ξ₀ ↦ by
      simp only [Set.mem_ofPred_eq, isInfLSatRow_def, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_univ, Set.mem_singleton_iff, and_true]
    rw [setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint _ _ S hdisj hmeas hdep]
    calc ∏ y ∈ S, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | IsInfLSatRow r ρ A H ξ₀ c y}
        ≤ ∏ _y ∈ S, (((1 + (2 * infLSatDist r ρ + 1) ^ 2 : ℕ) : ℝ) * (p : ℝ)) := by
          gcongr with y _
          exact probReal_isInfLSatRow_le r ρ A H c y p
      _ = (((1 + (2 * infLSatDist r ρ + 1) ^ 2 : ℕ) : ℝ) * (p : ℝ)) ^ r := by
          rw [Finset.prod_const, hSc]
  have hle : (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | IsInfLSaturatedLine r ρ A H ξ₀ c} ≤
      ∑ y₀ ∈ Y, ∑ S ∈ rowWin y₀,
        (((1 + (2 * infLSatDist r ρ + 1) ^ 2 : ℕ) : ℝ) * (p : ℝ)) ^ r :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans <|
      Finset.sum_le_sum fun y₀ _ ↦ (measureReal_biUnion_finset_le _ _).trans <|
        Finset.sum_le_sum fun S hS ↦ hrow_prod y₀ S hS)
  have hinner : ∀ y₀ ∈ Y, ∑ _S ∈ rowWin y₀,
      (((1 + (2 * infLSatDist r ρ + 1) ^ 2 : ℕ) : ℝ) * (p : ℝ)) ^ r ≤
      (infLSatConst r ρ : ℝ) * (p : ℝ) ^ r := fun y₀ _ ↦ by
    rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
    have hcard : #(rowWin y₀) ≤ (infLSatDist r ρ + 1) ^ r := by
      dsimp only [rowWin]
      rw [Finset.card_powersetCard, Int.card_Icc]
      have hsz : (y₀ + (infLSatDist r ρ : ℤ) + 1 - y₀).toNat = infLSatDist r ρ + 1 := by omega
      rw [hsz]; exact Nat.choose_le_pow _ _
    have hcR : (#(rowWin y₀) : ℝ) ≤ ((infLSatDist r ρ + 1) ^ r : ℕ) := by exact_mod_cast hcard
    have hmul := mul_le_mul_of_nonneg_right hcR (by positivity :
      0 ≤ (((1 + (2 * infLSatDist r ρ + 1) ^ 2 : ℕ) : ℝ) ^ r * (p : ℝ) ^ r))
    calc (#(rowWin y₀) : ℝ) *
          ((((1 + (2 * infLSatDist r ρ + 1) ^ 2 : ℕ) : ℝ) ^ r) * (p : ℝ) ^ r)
        ≤ (((infLSatDist r ρ + 1) ^ r : ℕ) : ℝ) *
          ((((1 + (2 * infLSatDist r ρ + 1) ^ 2 : ℕ) : ℝ) ^ r) * (p : ℝ) ^ r) := hmul
      _ = (infLSatConst r ρ : ℝ) * (p : ℝ) ^ r := by
          simp only [infLSatConst]; push_cast; rw [mul_pow]; ring
  calc (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | IsInfLSaturatedLine r ρ A H ξ₀ c}
      ≤ ∑ _y₀ ∈ Y, (infLSatConst r ρ : ℝ) * (p : ℝ) ^ r :=
        hle.trans (Finset.sum_le_sum hinner)
    _ = (infLSatConst r ρ : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ r := by
        rw [Finset.sum_const, hYcard, nsmul_eq_mul]; ring

private def infLAssistConst (r ρ : ℕ) : ℕ :=
  ((2 * infLSatDist r ρ + 1) * (2 * ρ + 1)) ^ r

private lemma probReal_infLAssistEvent_le (r ρ A H : ℕ) (c : ℤ) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (infLAssistEvent r ρ A H c) ≤
      (infLAssistConst r ρ : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ r := by
  classical
  let Y := Finset.Icc (-(H : ℤ)) (H : ℤ)
  have hYcard : #Y = 2 * H + 1 := by dsimp only [Y]; rw [Int.card_Icc]; omega
  let box : ℤ → Finset (ℤ × ℤ) := fun y₀ ↦
    Finset.Icc (c - (infLSatDist r ρ : ℤ)) (c + (infLSatDist r ρ : ℤ)) ×ˢ
      Finset.Icc (y₀ - (ρ : ℤ)) (y₀ + (ρ : ℤ))
  have hbox_card : ∀ y₀, #(box y₀) = (2 * infLSatDist r ρ + 1) * (2 * ρ + 1) := fun y₀ ↦ by
    dsimp only [box]; rw [Finset.card_product, Int.card_Icc, Int.card_Icc]; congr 1 <;> omega
  have hsub : infLAssistEvent r ρ A H c ⊆
      ⋃ y₀ ∈ Y, ⋃ W ∈ (box y₀).powersetCard r, {ξ₀ | (W : Set (ℤ × ℤ)) ⊆ ξ₀} := by
    intro ξ₀ h
    rw [infLAssistEvent_def] at h
    obtain ⟨y₀, hy₀, W, hWc, hWsub, hWbnd⟩ := h
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨y₀, Finset.mem_Icc.mpr (abs_le.mp hy₀), W,
      Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, hWc⟩, fun z hz ↦ (hWsub hz).1⟩
    have hb := hWbnd z hz
    simp only [abs_le] at hb
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩
  calc (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (infLAssistEvent r ρ A H c)
      ≤ ∑ y₀ ∈ Y, ∑ W ∈ (box y₀).powersetCard r,
          (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | (W : Set (ℤ × ℤ)) ⊆ ξ₀} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans <|
          (measureReal_biUnion_finset_le _ _).trans <|
            Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ = ∑ y₀ ∈ Y, (#((box y₀).powersetCard r) : ℝ) * (p : ℝ) ^ r := by
        refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
        have hterm : ∀ W ∈ (box y₀).powersetCard r,
            (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | (W : Set (ℤ × ℤ)) ⊆ ξ₀} =
              (p : ℝ) ^ r := fun W hW ↦ by
          rw [setBernoulli_real_subset_finset p (Set.subset_univ (W : Set (ℤ × ℤ))),
            (Finset.mem_powersetCard.mp hW).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _y₀ ∈ Y, (infLAssistConst r ρ : ℝ) * (p : ℝ) ^ r := by
        refine Finset.sum_le_sum fun y₀ _ ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg p.2.1 r)
        have hle : #((box y₀).powersetCard r) ≤ infLAssistConst r ρ := by
          rw [Finset.card_powersetCard, hbox_card y₀]; exact Nat.choose_le_pow _ _
        exact_mod_cast hle
    _ = (infLAssistConst r ρ : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ r := by
        rw [Finset.sum_const, hYcard, nsmul_eq_mul]; ring

private lemma probReal_compl_infLE1_le (r s₁ ρ A H : ℕ) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | InfLE1 r s₁ ρ A H ξ₀}ᶜ ≤
      (((infLNearbyDist r ρ + 1) * infLSatConst r ρ) ^ s₁ : ℕ) *
        ((2 * A + 1 : ℕ) : ℝ) * ((2 * H + 1 : ℕ) : ℝ) ^ s₁ * (p : ℝ) ^ (r * s₁) := by
  classical
  let C0 := Finset.Icc (-(A : ℤ)) (A : ℤ)
  have hC0card : #C0 = 2 * A + 1 := by dsimp only [C0]; rw [Int.card_Icc]; omega
  let funcs : ℤ → Finset (Fin s₁ → ℤ) := fun c₀ ↦
    Fintype.piFinset fun _ : Fin s₁ ↦ Finset.Icc c₀ (c₀ + (infLNearbyDist r ρ : ℤ))
  have hsub : {ξ₀ : Set (ℤ × ℤ) | InfLE1 r s₁ ρ A H ξ₀}ᶜ ⊆
      ⋃ c₀ ∈ C0, ⋃ cs ∈ funcs c₀, disjointWitnessEvent (infLBox A H) s₁
        (fun i ↦ {ξ | IsInfLSaturatedLine r ρ A H ξ (cs i)}) := by
    intro ξ₀ hnot
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, infLE1_def] at hnot
    push Not at hnot
    obtain ⟨c₀, hc₀, cs, _, hcsw, hdw⟩ := hnot
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨c₀, Finset.mem_Icc.mpr (abs_le.mp hc₀), cs,
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (hcsw i), hdw⟩
  have hdw_le : ∀ (c₀ : ℤ) (cs : Fin s₁ → ℤ),
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (disjointWitnessEvent (infLBox A H) s₁
        (fun i ↦ {ξ | IsInfLSaturatedLine r ρ A H ξ (cs i)})) ≤
        ((infLSatConst r ρ : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ r) ^ s₁ := fun _ cs ↦ by
    refine (setBernoulli_real_disjoint_witnesses_le (infLBox A H) p s₁
      (fun i ↦ isUpperSet_isInfLSaturatedLine r ρ A H (cs i))
      (fun i ξ ↦ isInfLSaturatedLine_iff_inter_box r ρ A H (cs i) ξ)).trans ?_
    calc ∏ i : Fin s₁, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            {ξ | IsInfLSaturatedLine r ρ A H ξ (cs i)}
        ≤ ∏ _i : Fin s₁, ((infLSatConst r ρ : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ r) := by
          gcongr with i _
          exact probReal_isInfLSaturatedLine_le r ρ A H (cs i) p
      _ = ((infLSatConst r ρ : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ r) ^ s₁ := by
          rw [Finset.prod_const, Finset.card_fin]
  have hfc : ∀ c₀ : ℤ, #(funcs c₀) = (infLNearbyDist r ρ + 1) ^ s₁ := fun c₀ ↦ by
    dsimp only [funcs]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Int.card_Icc]
    congr 1; omega
  calc (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | InfLE1 r s₁ ρ A H ξ₀}ᶜ
      ≤ ∑ c₀ ∈ C0, ∑ cs ∈ funcs c₀,
          ((infLSatConst r ρ : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ r) ^ s₁ :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans <|
          (measureReal_biUnion_finset_le _ _).trans <|
            Finset.sum_le_sum fun c₀ _ ↦ (measureReal_biUnion_finset_le _ _).trans <|
              Finset.sum_le_sum fun cs _ ↦ hdw_le c₀ cs
    _ = (((infLNearbyDist r ρ + 1) * infLSatConst r ρ) ^ s₁ : ℕ) *
          ((2 * A + 1 : ℕ) : ℝ) * ((2 * H + 1 : ℕ) : ℝ) ^ s₁ * (p : ℝ) ^ (r * s₁) := by
        simp only [Finset.sum_const, hfc, hC0card, nsmul_eq_mul]
        push_cast; rw [mul_pow, mul_pow, mul_pow, ← pow_mul]; ring

private lemma probReal_compl_infLE2_le {r : ℕ} (hr : 1 ≤ r) (ρ A H : ℕ) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | InfLE2 r ρ A H ξ₀}ᶜ ≤
      (((2 * infLE2Diam r ρ + 1) ^ 2) ^ (2 * r) : ℕ) *
        ((2 * A + 1 : ℕ) : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ (2 * r) := by
  classical
  let win : ℤ × ℤ → Finset (ℤ × ℤ) := fun u ↦
    Finset.Icc (u.1 - (infLE2Diam r ρ : ℤ)) (u.1 + (infLE2Diam r ρ : ℤ)) ×ˢ
      Finset.Icc (u.2 - (infLE2Diam r ρ : ℤ)) (u.2 + (infLE2Diam r ρ : ℤ))
  have hwc : ∀ u, #(win u) = (2 * infLE2Diam r ρ + 1) ^ 2 := fun u ↦ by
    dsimp only [win]; rw [Finset.card_product, Int.card_Icc, Int.card_Icc, sq]
    congr 1 <;> omega
  have hsub : {ξ₀ : Set (ℤ × ℤ) | InfLE2 r ρ A H ξ₀}ᶜ ⊆
      ⋃ u ∈ infLBox A H, ⋃ S ∈ (win u).powersetCard (2 * r), {ξ₀ | (S : Set (ℤ × ℤ)) ⊆ ξ₀} := by
    intro ξ₀ hnot
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, infLE2_def] at hnot
    push Not at hnot
    obtain ⟨S0, hS0sub, hS0diam, hS0ge⟩ := hnot
    obtain ⟨S, hSS0, hSc⟩ := Finset.exists_subset_card_eq hS0ge
    obtain ⟨u, huS⟩ := Finset.card_pos.mp (hSc ▸ (by omega : 0 < 2 * r))
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨u, (hS0sub (hSS0 huS)).2, S, Finset.mem_powersetCard.mpr ⟨fun v hv ↦ ?_, hSc⟩,
      fun v hv ↦ (hS0sub (hSS0 hv)).1⟩
    have hd := hS0diam v (hSS0 hv) u (hSS0 huS)
    simp only [abs_le] at hd
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩
  calc (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | InfLE2 r ρ A H ξ₀}ᶜ
      ≤ ∑ u ∈ infLBox A H, ∑ S ∈ (win u).powersetCard (2 * r),
          (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | (S : Set (ℤ × ℤ)) ⊆ ξ₀} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans <|
          (measureReal_biUnion_finset_le _ _).trans <|
            Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ = ∑ u ∈ infLBox A H, (#((win u).powersetCard (2 * r)) : ℝ) * (p : ℝ) ^ (2 * r) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hterm : ∀ S ∈ (win u).powersetCard (2 * r),
            (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ | (S : Set (ℤ × ℤ)) ⊆ ξ₀} =
              (p : ℝ) ^ (2 * r) := fun S hS ↦ by
          rw [setBernoulli_real_subset_finset p (Set.subset_univ (S : Set (ℤ × ℤ))),
            (Finset.mem_powersetCard.mp hS).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _u ∈ infLBox A H, (((2 * infLE2Diam r ρ + 1) ^ 2) ^ (2 * r) : ℕ) * (p : ℝ) ^ (2 * r) := by
        refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg p.2.1 _)
        have hle : #((win u).powersetCard (2 * r)) ≤ ((2 * infLE2Diam r ρ + 1) ^ 2) ^ (2 * r) := by
          rw [Finset.card_powersetCard, hwc u]; exact Nat.choose_le_pow _ _
        exact_mod_cast hle
    _ = (((2 * infLE2Diam r ρ + 1) ^ 2) ^ (2 * r) : ℕ) *
          ((2 * A + 1 : ℕ) : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ (2 * r) := by
        rw [Finset.sum_const, card_infLBox, nsmul_eq_mul]; push_cast; ring

private def infLLB3Const (r s₁ ρ : ℕ) : ℕ :=
  (2 * infLSatDist r ρ + 1) ^ (s₁ - 1) * (infLSatConst r ρ) ^ (s₁ - 1) * infLAssistConst r ρ

private lemma probReal_not_inert_on_E1_E2_le {r s₁ s₂ ρ A H : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hr : 1 ≤ r) (hρ : 1 ≤ ρ) (p : unitInterval) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | InfLE1 r s₁ ρ A H ξ₀ ∧ InfLE2 r ρ A H ξ₀ ∧ ¬ IsInfLInertOnBox r s₁ s₂ ρ A H ξ₀} ≤
      (infLLB3Const r s₁ ρ : ℝ) * ((2 * A + 1 : ℕ) : ℝ) *
        ((2 * H + 1 : ℕ) : ℝ) ^ s₁ * (p : ℝ) ^ (r * s₁) := by
  classical
  let C0 := Finset.Icc (-(A : ℤ)) (A : ℤ)
  have hC0card : #C0 = 2 * A + 1 := by dsimp only [C0]; rw [Int.card_Icc]; omega
  let funcs : ℤ → Finset (Fin (s₁ - 1) → ℤ) := fun c ↦
    Fintype.piFinset fun _ : Fin (s₁ - 1) ↦
      Finset.Icc (c - (infLSatDist r ρ : ℤ)) (c + (infLSatDist r ρ : ℤ))
  have hfc : ∀ c : ℤ, #(funcs c) = (2 * infLSatDist r ρ + 1) ^ (s₁ - 1) := fun c ↦ by
    dsimp only [funcs]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Int.card_Icc]
    congr 1; omega
  let ev : ℤ → (Fin (s₁ - 1) → ℤ) → Fin s₁ → Set (Set (ℤ × ℤ)) := fun c cs i ↦
    if hi : i.1 < s₁ - 1 then {ξ | IsInfLSaturatedLine r ρ A H ξ (cs ⟨i.1, hi⟩)}
    else infLAssistEvent r ρ A H c
  have hsub : {ξ₀ | InfLE1 r s₁ ρ A H ξ₀ ∧ InfLE2 r ρ A H ξ₀ ∧
      ¬ IsInfLInertOnBox r s₁ s₂ ρ A H ξ₀} ⊆
      ⋃ c ∈ C0, ⋃ cs ∈ funcs c, disjointWitnessEvent (infLBox A H) s₁ (ev c cs) := by
    intro ξ₀ ⟨hE1, hE2, hnot⟩
    obtain ⟨c, hc, cs, _, hcsd, hdw⟩ :=
      infL_lb3_not_inert_implies_disjoint_witness hs₁ hs₂ hr hρ hE1 hE2 hnot
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨c, Finset.mem_Icc.mpr (abs_le.mp hc), cs, Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_Icc.mpr (by have := hcsd i; rw [abs_le] at this; omega), hdw⟩
  have hdw_le : ∀ (c : ℤ) (cs : Fin (s₁ - 1) → ℤ),
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (disjointWitnessEvent (infLBox A H) s₁ (ev c cs)) ≤
        (infLSatConst r ρ : ℝ) ^ (s₁ - 1) * (infLAssistConst r ρ : ℝ) *
          ((2 * H + 1 : ℕ) : ℝ) ^ s₁ * (p : ℝ) ^ (r * s₁) := fun c cs ↦ by
    have hupper : ∀ i : Fin s₁, IsUpperSet (ev c cs i) := fun i ↦ by
      dsimp only [ev]; split_ifs
      · exact isUpperSet_isInfLSaturatedLine r ρ A H _
      · exact isUpperSet_infLAssistEvent r ρ A H c
    have hdep : ∀ i : Fin s₁, ∀ ξ : Set (ℤ × ℤ),
        ξ ∈ ev c cs i ↔ ξ ∩ (infLBox A H : Set (ℤ × ℤ)) ∈ ev c cs i := fun i ξ ↦ by
      dsimp only [ev]; split_ifs
      · exact isInfLSaturatedLine_iff_inter_box r ρ A H _ ξ
      · exact infLAssistEvent_iff_inter_box r ρ A H c ξ
    refine (setBernoulli_real_disjoint_witnesses_le (infLBox A H) p s₁ hupper hdep).trans ?_
    have hlast_eq : ∏ i : Fin s₁, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (ev c cs i) =
        (∏ i : Fin (s₁ - 1), (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ | IsInfLSaturatedLine r ρ A H ξ (cs i)}) *
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (infLAssistEvent r ρ A H c) := by
      have hs1_eq : s₁ = (s₁ - 1) + 1 := (Nat.sub_add_cancel hs₁).symm
      let e : Fin s₁ ≃ Fin ((s₁ - 1) + 1) := finCongr hs1_eq
      rw [← Equiv.prod_comp e.symm, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hlt : (e.symm i.castSucc).1 < s₁ - 1 := by simp [e, i.2]
        dsimp only [ev]; simp only [hlt, ↓reduceDIte]
        have hfin : (⟨(e.symm i.castSucc).1, hlt⟩ : Fin (s₁ - 1)) = i := Fin.ext (by simp [e])
        rw [hfin]
      · have hnot : ¬ (e.symm (Fin.last (s₁ - 1))).1 < s₁ - 1 := by simp [e]
        dsimp only [ev]; simp only [hnot, ↓reduceDIte]
    rw [hlast_eq]
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
    have hp1 : ∏ i : Fin (s₁ - 1), (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ | IsInfLSaturatedLine r ρ A H ξ (cs i)} ≤
        ((infLSatConst r ρ : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ r) ^ (s₁ - 1) := by
      calc _ ≤ ∏ _i : Fin (s₁ - 1),
              ((infLSatConst r ρ : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ r) := by
            gcongr with i _
            exact probReal_isInfLSaturatedLine_le r ρ A H (cs i) p
        _ = _ := by rw [Finset.prod_const, Finset.card_fin]
    have hp2 := probReal_infLAssistEvent_le r ρ A H c p
    calc _ ≤ ((infLSatConst r ρ : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ r) ^ (s₁ - 1) *
            ((infLAssistConst r ρ : ℝ) * ((2 * H + 1 : ℕ) : ℝ) * (p : ℝ) ^ r) :=
          mul_le_mul hp1 hp2 measureReal_nonneg (by positivity)
      _ = (infLSatConst r ρ : ℝ) ^ (s₁ - 1) * (infLAssistConst r ρ : ℝ) *
            ((2 * H + 1 : ℕ) : ℝ) ^ s₁ * (p : ℝ) ^ (r * s₁) := by
          have hs1' : s₁ - 1 + 1 = s₁ := Nat.sub_add_cancel hs₁
          have hpow1 : (((2 * H + 1 : ℕ) : ℝ) ^ (s₁ - 1)) * ((2 * H + 1 : ℕ) : ℝ) =
              ((2 * H + 1 : ℕ) : ℝ) ^ s₁ := by rw [← pow_succ, hs1']
          have hpow2 : (((p : ℝ) ^ r) ^ (s₁ - 1)) * (p : ℝ) ^ r = (p : ℝ) ^ (r * s₁) := by
            rw [← pow_succ, hs1', ← pow_mul]
          rw [mul_pow, mul_pow]
          calc _ = (infLSatConst r ρ : ℝ) ^ (s₁ - 1) * (infLAssistConst r ρ : ℝ) *
                ((((2 * H + 1 : ℕ) : ℝ) ^ (s₁ - 1)) * ((2 * H + 1 : ℕ) : ℝ)) *
                ((((p : ℝ) ^ r) ^ (s₁ - 1)) * (p : ℝ) ^ r) := by ring
            _ = _ := by rw [hpow1, hpow2]
  calc (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | InfLE1 r s₁ ρ A H ξ₀ ∧ InfLE2 r ρ A H ξ₀ ∧ ¬ IsInfLInertOnBox r s₁ s₂ ρ A H ξ₀}
      ≤ ∑ c ∈ C0, ∑ _cs ∈ funcs c,
          ((infLSatConst r ρ : ℝ) ^ (s₁ - 1) * (infLAssistConst r ρ : ℝ) *
            ((2 * H + 1 : ℕ) : ℝ) ^ s₁ * (p : ℝ) ^ (r * s₁)) :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans <|
          (measureReal_biUnion_finset_le _ _).trans <|
            Finset.sum_le_sum fun c _ ↦ (measureReal_biUnion_finset_le _ _).trans <|
              Finset.sum_le_sum fun cs _ ↦ hdw_le c cs
    _ = (infLLB3Const r s₁ ρ : ℝ) * ((2 * A + 1 : ℕ) : ℝ) *
          ((2 * H + 1 : ℕ) : ℝ) ^ s₁ * (p : ℝ) ^ (r * s₁) := by
        simp only [Finset.sum_const, hfc, hC0card, nsmul_eq_mul, infLLB3Const]
        push_cast; ring

/-- Complement-probability form of `\label{lemma-L-inf-lb3}`: under `1 ≤ s₁`, `1 ≤ s₂ < r`,
`1 ≤ ρ`, `1 ≤ A p`, `H p ≤ A p * p^{-s₂}`, and `A p * p^{γ - s₂} → 0`, the probability that
`(E1) ∧ (E2) ∧ IsInfLInertOnBox` fails tends to `0`. -/
theorem tendsto_probReal_compl_infL_inert {r s₁ s₂ ρ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r) (hρ : 1 ≤ ρ)
    {A H : unitInterval → ℕ}
    (hA1 : ∀ᶠ p in smallProbFilter, 1 ≤ A p)
    (hH_le : ∀ᶠ p in smallProbFilter, (H p : ℝ) ≤ (A p : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)))
    (hA_small : Tendsto (fun p ↦ (A p : ℝ) * (p : ℝ) ^ (infiniteLGamma r s₁ s₂ - (s₂ : ℝ)))
      smallProbFilter (nhds 0)) :
    Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
        IsInfLInertOnBox r s₁ s₂ ρ (A p) (H p) ξ₀}ᶜ)
      smallProbFilter (nhds 0) := by
  have hr : 1 ≤ r := by omega
  have h1s1_term : Tendsto (fun p : unitInterval ↦
      ((2 * A p + 1 : ℕ) : ℝ) * ((2 * H p + 1 : ℕ) : ℝ) ^ s₁ * (p : ℝ) ^ (r * s₁))
      smallProbFilter (nhds 0) := by
    have hpow : Tendsto (fun p : unitInterval ↦
        (3 : ℝ) ^ (1 + s₁) *
          ((A p : ℝ) * (p : ℝ) ^ (infiniteLGamma r s₁ s₂ - (s₂ : ℝ))) ^ (1 + s₁))
        smallProbFilter (nhds 0) := by
      simpa using ((hA_small.pow (1 + s₁)).const_mul ((3 : ℝ) ^ (1 + s₁)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Eventually.of_forall fun p ↦ by have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1; positivity) ?_
    filter_upwards [eventually_pos_smallProbFilter, hA1, hH_le] with p hp hA1p hHp
    have hA_ge1 : (1 : ℝ) ≤ (A p : ℝ) := by exact_mod_cast hA1p
    have hA2 : ((2 * A p + 1 : ℕ) : ℝ) ≤ 3 * (A p : ℝ) := by push_cast; linarith
    have hp_s2_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (-(s₂ : ℝ)) := by
      rw [Real.rpow_neg hp.le, Real.rpow_natCast]
      exact (one_le_inv₀ (pow_pos hp s₂)).mpr (pow_le_one₀ hp.le (unitInterval.le_one p))
    have hH2 : ((2 * H p + 1 : ℕ) : ℝ) ≤ 3 * (A p : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)) := by
      push_cast; nlinarith
    have hgamma_id : (infiniteLGamma r s₁ s₂ - (s₂ : ℝ)) * ((1 + s₁ : ℕ) : ℝ) =
        ((r * s₁ : ℕ) : ℝ) - ((s₁ : ℝ) * (s₂ : ℝ)) := by
      rw [infiniteLGamma_sub_s2]; push_cast
      have hne : (1 : ℝ) + (s₁ : ℝ) ≠ 0 := by positivity
      field_simp
    have hexp_eq : ((p : ℝ) ^ (-(s₂ : ℝ))) ^ s₁ * (p : ℝ) ^ (r * s₁) =
        ((p : ℝ) ^ (infiniteLGamma r s₁ s₂ - (s₂ : ℝ))) ^ (1 + s₁) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp.le,
        ← Real.rpow_natCast (p : ℝ) (r * s₁), ← Real.rpow_add hp,
        ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp.le, hgamma_id]
      congr 1; ring
    calc ((2 * A p + 1 : ℕ) : ℝ) * ((2 * H p + 1 : ℕ) : ℝ) ^ s₁ * (p : ℝ) ^ (r * s₁)
        ≤ (3 * (A p : ℝ)) * (3 * (A p : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ))) ^ s₁ * (p : ℝ) ^ (r * s₁) := by
          gcongr
      _ = (3 : ℝ) ^ (1 + s₁) * (A p : ℝ) ^ (1 + s₁) *
            (((p : ℝ) ^ (-(s₂ : ℝ))) ^ s₁ * (p : ℝ) ^ (r * s₁)) := by
          rw [mul_pow, mul_pow, pow_add, pow_add, pow_one, pow_one]; ring
      _ = (3 : ℝ) ^ (1 + s₁) *
            ((A p : ℝ) * (p : ℝ) ^ (infiniteLGamma r s₁ s₂ - (s₂ : ℝ))) ^ (1 + s₁) := by
          rw [hexp_eq, mul_pow]; ring
  have hE2_term : Tendsto (fun p : unitInterval ↦
      ((2 * A p + 1 : ℕ) : ℝ) * ((2 * H p + 1 : ℕ) : ℝ) * (p : ℝ) ^ (2 * r))
      smallProbFilter (nhds 0) := by
    have hdiff_pos : 0 < 2 * ((r : ℝ) - infiniteLGamma r s₁ s₂) + (s₂ : ℝ) := by
      have hlt := infiniteLGamma_lt_r (s₁ := s₁) hs₂r
      have : (0 : ℝ) < (s₂ : ℝ) := by exact_mod_cast hs₂
      linarith
    have hpow : Tendsto (fun p : unitInterval ↦
        9 * ((A p : ℝ) * (p : ℝ) ^ (infiniteLGamma r s₁ s₂ - (s₂ : ℝ))) ^ 2 *
          (p : ℝ) ^ (2 * ((r : ℝ) - infiniteLGamma r s₁ s₂) + (s₂ : ℝ)))
        smallProbFilter (nhds 0) := by
      simpa using (((hA_small.pow 2).const_mul 9).mul
        (tendsto_rpow_pos_zero_smallProbFilter hdiff_pos))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Eventually.of_forall fun p ↦ by have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1; positivity) ?_
    filter_upwards [eventually_pos_smallProbFilter, hA1, hH_le] with p hp hA1p hHp
    have hA_ge1 : (1 : ℝ) ≤ (A p : ℝ) := by exact_mod_cast hA1p
    have hA2 : ((2 * A p + 1 : ℕ) : ℝ) ≤ 3 * (A p : ℝ) := by push_cast; linarith
    have hp_s2_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (-(s₂ : ℝ)) := by
      rw [Real.rpow_neg hp.le, Real.rpow_natCast]
      exact (one_le_inv₀ (pow_pos hp s₂)).mpr (pow_le_one₀ hp.le (unitInterval.le_one p))
    have hH2 : ((2 * H p + 1 : ℕ) : ℝ) ≤ 3 * (A p : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)) := by
      push_cast; nlinarith
    have hexp_eq : (p : ℝ) ^ (-(s₂ : ℝ)) * (p : ℝ) ^ (2 * r) =
        ((p : ℝ) ^ (infiniteLGamma r s₁ s₂ - (s₂ : ℝ))) ^ 2 *
          (p : ℝ) ^ (2 * ((r : ℝ) - infiniteLGamma r s₁ s₂) + (s₂ : ℝ)) := by
      rw [← Real.rpow_natCast (p : ℝ) (2 * r), ← Real.rpow_add hp,
        ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
      congr 1; push_cast; ring
    calc ((2 * A p + 1 : ℕ) : ℝ) * ((2 * H p + 1 : ℕ) : ℝ) * (p : ℝ) ^ (2 * r)
        ≤ (3 * (A p : ℝ)) * (3 * (A p : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ))) * (p : ℝ) ^ (2 * r) := by
          gcongr
      _ = 9 * (A p : ℝ) ^ 2 * ((p : ℝ) ^ (-(s₂ : ℝ)) * (p : ℝ) ^ (2 * r)) := by ring
      _ = 9 * ((A p : ℝ) * (p : ℝ) ^ (infiniteLGamma r s₁ s₂ - (s₂ : ℝ))) ^ 2 *
            (p : ℝ) ^ (2 * ((r : ℝ) - infiniteLGamma r s₁ s₂) + (s₂ : ℝ)) := by
          rw [hexp_eq, mul_pow]; ring
  let C1 : ℝ := (((infLNearbyDist r ρ + 1) * infLSatConst r ρ) ^ s₁ : ℕ)
  let C2 : ℝ := (((2 * infLE2Diam r ρ + 1) ^ 2) ^ (2 * r) : ℕ)
  let C3 : ℝ := (infLLB3Const r s₁ ρ : ℝ)
  have hsum : Tendsto (fun p : unitInterval ↦
      (C1 + C3) * (((2 * A p + 1 : ℕ) : ℝ) * ((2 * H p + 1 : ℕ) : ℝ) ^ s₁ * (p : ℝ) ^ (r * s₁)) +
      C2 * (((2 * A p + 1 : ℕ) : ℝ) * ((2 * H p + 1 : ℕ) : ℝ) * (p : ℝ) ^ (2 * r)))
      smallProbFilter (nhds 0) := by
    simpa using (h1s1_term.const_mul (C1 + C3)).add (hE2_term.const_mul C2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun p ↦ ?_)
  have hsub : {ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
      IsInfLInertOnBox r s₁ s₂ ρ (A p) (H p) ξ₀}ᶜ ⊆
      ({ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀}ᶜ ∪ {ξ₀ | InfLE2 r ρ (A p) (H p) ξ₀}ᶜ) ∪
      {ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
        ¬ IsInfLInertOnBox r s₁ s₂ ρ (A p) (H p) ξ₀} := by
    intro ξ₀ h; by_cases h1 : InfLE1 r s₁ ρ (A p) (H p) ξ₀
    · by_cases h2 : InfLE2 r ρ (A p) (H p) ξ₀
      · exact Or.inr ⟨h1, h2, fun h3 ↦ h ⟨h1, h2, h3⟩⟩
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  have h1 := probReal_compl_infLE1_le r s₁ ρ (A p) (H p) p
  have h2 := probReal_compl_infLE2_le hr ρ (A p) (H p) p
  have h3 := probReal_not_inert_on_E1_E2_le (A := A p) (H := H p) hs₁ hs₂ hr hρ p
  have hm := measureReal_mono (μ := setBer((Set.univ : Set (ℤ × ℤ)), p)) hsub (measure_ne_top _ _)
  have hu1 := measureReal_union_le (μ := setBer((Set.univ : Set (ℤ × ℤ)), p))
    ({ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀}ᶜ ∪ {ξ₀ | InfLE2 r ρ (A p) (H p) ξ₀}ᶜ)
    {ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
      ¬ IsInfLInertOnBox r s₁ s₂ ρ (A p) (H p) ξ₀}
  have hu2 := measureReal_union_le (μ := setBer((Set.univ : Set (ℤ × ℤ)), p))
    {ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀}ᶜ {ξ₀ | InfLE2 r ρ (A p) (H p) ξ₀}ᶜ
  dsimp only [C1, C2, C3] at *
  linarith

/-- **`\label{lemma-L-inf-lb3}`**: Under `1 ≤ s₁`, `1 ≤ s₂ < r`, and `1 ≤ ρ`, whenever
`1 ≤ A p`, `H p ≤ A p * p^{-s₂}` eventually, and `A p * p^{γ - s₂} → 0` as `p → 0⁺`, the events
`(E1)`, `(E2)`, and inertness of the two-stage colored configuration on `B = [-A, A] × [-H, H]`
all hold with high probability. -/
theorem withHighProb_infL_inert {r s₁ s₂ ρ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r) (hρ : 1 ≤ ρ)
    {A H : unitInterval → ℕ}
    (hA1 : ∀ᶠ p in smallProbFilter, 1 ≤ A p)
    (hH_le : ∀ᶠ p in smallProbFilter, (H p : ℝ) ≤ (A p : ℝ) * (p : ℝ) ^ (-(s₂ : ℝ)))
    (hA_small : Tendsto (fun p ↦ (A p : ℝ) * (p : ℝ) ^ (infiniteLGamma r s₁ s₂ - (s₂ : ℝ)))
      smallProbFilter (nhds 0)) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
        IsInfLInertOnBox r s₁ s₂ ρ (A p) (H p) ξ₀}) := by
  have hmeas : ∀ p : unitInterval, MeasurableSet
      {ξ₀ | InfLE1 r s₁ ρ (A p) (H p) ξ₀ ∧ InfLE2 r ρ (A p) (H p) ξ₀ ∧
        IsInfLInertOnBox r s₁ s₂ ρ (A p) (H p) ξ₀} := fun p ↦ by
    refine measurableSet_of_inter_finset (infLBox (A p) (H p)) fun ξ₀ ↦ ?_
    have hE1 : InfLE1 r s₁ ρ (A p) (H p) ξ₀ ↔
        InfLE1 r s₁ ρ (A p) (H p) (ξ₀ ∩ (infLBox (A p) (H p) : Set (ℤ × ℤ))) := by
      simp only [infLE1_def, disjointWitnessEvent_def, Set.mem_ofPred_eq]
      refine forall₅_congr fun _ _ _ _ _ ↦ not_congr <| exists_congr fun W ↦
        and_congr_right fun hWF ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
          forall_congr' fun i ↦ ⟨fun h z hz ↦ ⟨h hz, hWF i hz⟩, fun h z hz ↦ (h hz).1⟩
    have hE2 : InfLE2 r ρ (A p) (H p) ξ₀ ↔
        InfLE2 r ρ (A p) (H p) (ξ₀ ∩ (infLBox (A p) (H p) : Set (ℤ × ℤ))) := by
      simp only [infLE2_def, Set.inter_assoc, Set.inter_self]
    have hR : infLRedSet r ρ (A p) (H p) (ξ₀ ∩ (infLBox (A p) (H p) : Set (ℤ × ℤ))) =
        infLRedSet r ρ (A p) (H p) ξ₀ := by
      ext z; simp only [mem_infLRedSet, Set.mem_inter_iff]
      rw [← isInfLSaturatedLine_iff_inter_box]; tauto
    have hBseq : ∀ t, infLBlueSeq r s₁ s₂ ρ (A p) (H p)
        (ξ₀ ∩ (infLBox (A p) (H p) : Set (ℤ × ℤ))) t = infLBlueSeq r s₁ s₂ ρ (A p) (H p) ξ₀ t := by
      intro t; induction t with
      | zero => simp only [infLBlueSeq_zero]
      | succ t ih => simp only [infLBlueSeq_succ, ih, infLBlueStep_inter_box]
    have hCol : infLColoredSet r s₁ s₂ ρ (A p) (H p)
        (ξ₀ ∩ (infLBox (A p) (H p) : Set (ℤ × ℤ))) = infLColoredSet r s₁ s₂ ρ (A p) (H p) ξ₀ := by
      simp only [infLColoredSet_def, infLFinalBlue_def, Set.inter_assoc, Set.inter_self, hR, hBseq]
    simp only [Set.mem_ofPred_eq, isInfLInertOnBox_def, hE1, hE2, hCol]
  rw [withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hmeas)]
  exact tendsto_probReal_compl_infL_inert hs₁ hs₂ hs₂r hρ hA1 hH_le hA_small

end ProbabilisticInertness

end Papers.arxiv_2305_04378
