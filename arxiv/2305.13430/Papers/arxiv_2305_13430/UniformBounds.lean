module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beth Bjorkman, Esther Conrad, "Introduction
   to Robust Power Domination", arXiv:2305.13430 (v1), https://arxiv.org/abs/2305.13430.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PowerDomination.Extremal
public import Papers.arxiv_2305_13430.GeneralBounds

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Bounds for Robust Power Domination (Part II: Extremal & Uniform Bounds)

This module formalizes the second half of Section 3 (*General bounds*) of Bjorkman and Conrad,
*Introduction to Robust Power Domination* (`arXiv:2305.13430v1`), including:

- exact values of the uniform power domination parameter `s(G)` (Definition 3.8) for `S_{16}`,
  `K_{3,3}`, and `K_{3,m}` (`m ≥ 4`);
- Proposition 3.9 (`robustPowerDominationNumber_eq_add_of_le_maxUniform`), Theorem 3.10
  (`robustPowerDominationNumber_le_ceil_uniform`), the asymptotic strict improvement over
  Proposition 3.3 (`uniform_slope_lt_powerDomNumber`,
  `exists_threshold_robust_lt_succ_mul_powerDomNumber`), and Corollary 3.11
  (`robustPowerDominationNumber_le_ceil_uniform_of_eq_two`);
- Theorem 3.6 (`powerDomNumber_le_card_div_three`, `powerDomNumber_eq_card_div_three_iff`,
  Zhao–Kang–Chang 2006) and Corollary 3.7 (`robustPowerDominationNumber_le_succ_mul_card_div_three`,
  `robustPowerDominationNumber_eq_succ_mul_card_div_three_zero_iff`,
  `robustPowerDominationNumber_eq_succ_mul_card_div_three_pos_iff`).
-/

public section

namespace Papers.arxiv_2305_13430

open SimpleGraph

universe u

variable {V : Type u}

/-! ### Uniform power domination parameter `s(G)` examples (Section 3) -/

/-- **Section 3 Example** (`s(S_{16}) = 1`): in the 16-vertex star graph `S_{16}`, the unique
vertex forming a singleton power dominating set is the center, so `s(S_{16}) = 1`. -/
theorem maxUniformPowerDomSetSize_star16 :
    maxUniformPowerDomSetSize (starGraph (0 : Fin 16)) = 1 := by
  classical
  set G : SimpleGraph (Fin 16) := starGraph (0 : Fin 16)
  have hgp : G.powerDomNumber = 1 := powerDomNumber_starGraph (0 : Fin 16)
  apply le_antisymm
  · obtain ⟨A, hAcard, hA⟩ := exists_maxUniformPowerDomSet G
    rw [← hAcard]
    have hsub : A ⊆ {0} := by
      intro x hx
      rw [Finset.mem_singleton]
      by_contra hx0
      have hPDS : G.IsPowerDominatingSet ({x} : Set (Fin 16)) := by
        simpa using hA {x} (Finset.singleton_subset_iff.mpr hx) (by simp [hgp])
      have hB : G.setClosedNeighborSet ({x} : Set (Fin 16)) = {0, x} := by
        ext y
        rw [mem_setClosedNeighborSet]
        simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
        constructor
        · rintro (rfl | ⟨w, rfl, hadj⟩)
          · exact Or.inr rfl
          · rw [starGraph_adj] at hadj
            rcases hadj.2 with rfl | rfl
            · exact absurd rfl hx0
            · exact Or.inl rfl
        · rintro (rfl | rfl)
          · exact Or.inr ⟨x, rfl, by simp [G, starGraph_adj, hx0]⟩
          · exact Or.inl rfl
      have hex2 : ∃ u v : Fin 16, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ x ∧ v ≠ x ∧ u ≠ v := by
        let R : Finset (Fin 16) := (Finset.univ.erase 0).erase x
        have hRcard : 2 ≤ R.card := by
          have h1 : x ∈ Finset.univ.erase (0 : Fin 16) :=
            Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
          rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
        refine ⟨u, v, ?_, ?_, ?_, ?_, huv⟩
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        · exact (Finset.mem_erase.mp hu).1
        · exact (Finset.mem_erase.mp hv).1
      obtain ⟨u, v, hu0, hv0, hux, hvx, huv⟩ := hex2
      have hfix : G.zeroForcingStep ({0, x} : Set (Fin 16)) = {0, x} := by
        apply Set.Subset.antisymm _ (subset_zeroForcingStep G _)
        intro y hy
        rw [mem_zeroForcingStep] at hy
        rcases hy with hy | ⟨w, hzf⟩
        · exact hy
        · obtain ⟨_, hyB, hwy, huniq⟩ := (zeroForces_iff G _ w y).mp hzf
          rw [starGraph_adj] at hwy
          rcases hwy.2 with rfl | rfl
          · have h1 := huniq u (by simp [G, starGraph_adj, hu0.symm]) (by simp [hu0, hux])
            have h2 := huniq v (by simp [G, starGraph_adj, hv0.symm]) (by simp [hv0, hvx])
            exact absurd (h1.trans h2.symm) huv
          · exact absurd (Set.mem_insert 0 {x}) hyB
      have hcl : G.zeroForcingClosure ({0, x} : Set (Fin 16)) = {0, x} := by
        rw [← zeroForcingStep_iterate_natCard_eq_zeroForcingClosure]
        have hiter : ∀ t, (G.zeroForcingStep)^[t] ({0, x} : Set (Fin 16)) = {0, x} := by
          intro t; induction t with
          | zero => rfl
          | succ t ih => rw [Function.iterate_succ_apply', ih, hfix]
        exact hiter _
      rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_iff, hB, hcl] at hPDS
      have : u ∈ ({0, x} : Set (Fin 16)) := by rw [hPDS]; trivial
      simp [hu0, hux] at this
    calc A.card ≤ ({0} : Finset (Fin 16)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton 0
  · rw [← hgp]
    exact powerDomNumber_le_maxUniformPowerDomSetSize G

/-- **Section 3 Example** (`s(K_{3,3}) = 6`): every pair of vertices in `K_{3,3}` is a power
dominating set, so `s(K_{3,3}) = 6`. -/
theorem maxUniformPowerDomSetSize_K33 :
    maxUniformPowerDomSetSize (completeBipartiteGraph (Fin 3) (Fin 3)) = 6 := by
  classical
  set G := completeBipartiteGraph (Fin 3) (Fin 3)
  have hgp : G.powerDomNumber = 2 :=
    powerDomNumber_completeBipartiteGraph (by omega) (by omega)
  apply le_antisymm
  · obtain ⟨A, hAcard, _⟩ := exists_maxUniformPowerDomSet G
    rw [← hAcard]
    calc A.card ≤ Fintype.card (Fin 3 ⊕ Fin 3) := Finset.card_le_univ A
      _ = 6 := by simp
  · have hA : ∀ B ⊆ (Finset.univ : Finset (Fin 3 ⊕ Fin 3)),
        B.card = G.powerDomNumber → G.IsPowerDominatingSet (B : Set (Fin 3 ⊕ Fin 3)) := by
      intro B _ hBcard
      rw [hgp] at hBcard
      rw [isPowerDominatingSet_completeBipartiteGraph_iff (by omega) (by omega)]
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hBcard
      cases a with
      | inl x₁ =>
        cases b with
        | inl x₂ =>
          right; left
          have hsub : ({Sum.inl x₁, Sum.inl x₂} : Set (Fin 3 ⊕ Fin 3)) ⊆
              ((({Sum.inl x₁, Sum.inl x₂} : Finset (Fin 3 ⊕ Fin 3)) : Set (Fin 3 ⊕ Fin 3)) ∩
                Set.range Sum.inl) := by
            rintro _ (rfl | rfl)
            · exact ⟨by simp, x₁, rfl⟩
            · exact ⟨by simp, x₂, rfl⟩
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_pair hab] at hle
          omega
        | inr y₂ => exact Or.inl ⟨⟨x₁, by simp⟩, ⟨y₂, by simp⟩⟩
      | inr y₁ =>
        cases b with
        | inl x₂ => exact Or.inl ⟨⟨x₂, by simp⟩, ⟨y₁, by simp⟩⟩
        | inr y₂ =>
          right; right
          have hsub : ({Sum.inr y₁, Sum.inr y₂} : Set (Fin 3 ⊕ Fin 3)) ⊆
              ((({Sum.inr y₁, Sum.inr y₂} : Finset (Fin 3 ⊕ Fin 3)) : Set (Fin 3 ⊕ Fin 3)) ∩
                Set.range Sum.inr) := by
            rintro _ (rfl | rfl)
            · exact ⟨by simp, y₁, rfl⟩
            · exact ⟨by simp, y₂, rfl⟩
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_pair hab] at hle
          omega
    have hle := le_maxUniformPowerDomSetSize hA
    simpa using hle

/-- Helper for complete bipartite graphs `K_{3,m}` (`m ≥ 4`): `s(K_{3,m}) = 4`. -/
theorem maxUniformPowerDomSetSize_K3m {m : ℕ} (hm : 4 ≤ m) :
    maxUniformPowerDomSetSize (completeBipartiteGraph (Fin 3) (Fin m)) = 4 := by
  classical
  set G := completeBipartiteGraph (Fin 3) (Fin m)
  have hgp : G.powerDomNumber = 2 :=
    powerDomNumber_completeBipartiteGraph (by omega) (by omega)
  apply le_antisymm
  · obtain ⟨A, hAcard, hA⟩ := exists_maxUniformPowerDomSet G
    rw [← hAcard]
    let A_L : Finset (Fin 3 ⊕ Fin m) := A.filter (fun v ↦ v.isLeft)
    let A_R : Finset (Fin 3 ⊕ Fin m) := A.filter (fun v ↦ !v.isLeft)
    have hsplit : A.card = A_L.card + A_R.card := by
      have h := Finset.card_filter_add_card_filter_not (s := A) (p := fun v ↦ v.isLeft)
      simpa [A_L, A_R] using h.symm
    have hL : A_L.card ≤ 3 := by
      have hsub : A_L ⊆ Finset.univ.image (Sum.inl : Fin 3 → Fin 3 ⊕ Fin m) := by
        intro v hv
        have hvL : v.isLeft = true := (Finset.mem_filter.mp hv).2
        cases v with
        | inl x => exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
        | inr _ => simp at hvL
      calc A_L.card ≤ (Finset.univ.image (Sum.inl : Fin 3 → Fin 3 ⊕ Fin m)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
        _ = 3 := by simp
    have hR : A_R.card ≤ 1 := by
      by_contra hgt
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < A_R.card)
      have huA : u ∈ A := (Finset.mem_filter.mp hu).1
      have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
      have huR : (!u.isLeft) = true := (Finset.mem_filter.mp hu).2
      have hvR : (!v.isLeft) = true := (Finset.mem_filter.mp hv).2
      cases u with
      | inl _ => simp at huR
      | inr y₁ =>
        cases v with
        | inl _ => simp at hvR
        | inr y₂ =>
          have hBsub : ({Sum.inr y₁, Sum.inr y₂} : Finset (Fin 3 ⊕ Fin m)) ⊆ A := by
            intro z hz
            rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hPDS := hA {Sum.inr y₁, Sum.inr y₂} hBsub (by rw [Finset.card_pair huv, hgp])
          rw [isPowerDominatingSet_completeBipartiteGraph_iff (by omega) (by omega)] at hPDS
          rcases hPDS with ⟨⟨x, hx⟩, _⟩ | hX | hY
          · simp at hx
          · have hempty : (({Sum.inr y₁, Sum.inr y₂} : Finset (Fin 3 ⊕ Fin m)) :
                Set (Fin 3 ⊕ Fin m)) ∩ Set.range Sum.inl = ∅ := by
              ext z; simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert,
                Finset.mem_singleton, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
              rintro (rfl | rfl) ⟨_, h⟩ <;> simp at h
            rw [hempty, Set.ncard_empty] at hX
            omega
          · have hle := Set.ncard_le_ncard
              (Set.inter_subset_left
                (s := (({Sum.inr y₁, Sum.inr y₂} : Finset (Fin 3 ⊕ Fin m)) :
                  Set (Fin 3 ⊕ Fin m)))
                (t := Set.range Sum.inr))
              (Set.toFinite _)
            rw [Set.ncard_coe_finset, Finset.card_pair huv] at hle
            omega
    omega
  · let y₀ : Fin m := ⟨0, by omega⟩
    let A : Finset (Fin 3 ⊕ Fin m) := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr y₀}
    have hAcard : A.card = 4 := by simp [A]
    have hA : ∀ B ⊆ A, B.card = G.powerDomNumber →
        G.IsPowerDominatingSet (B : Set (Fin 3 ⊕ Fin m)) := by
      intro B hBA hBcard
      rw [hgp] at hBcard
      rw [isPowerDominatingSet_completeBipartiteGraph_iff (by omega) (by omega)]
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hBcard
      have haA : a ∈ A := hBA (by simp)
      have hbA : b ∈ A := hBA (by simp)
      cases a with
      | inl x₁ =>
        cases b with
        | inl x₂ =>
          right; left
          have hsub : ({Sum.inl x₁, Sum.inl x₂} : Set (Fin 3 ⊕ Fin m)) ⊆
              ((({Sum.inl x₁, Sum.inl x₂} : Finset (Fin 3 ⊕ Fin m)) : Set (Fin 3 ⊕ Fin m)) ∩
                Set.range Sum.inl) := by
            rintro _ (rfl | rfl)
            · exact ⟨by simp, x₁, rfl⟩
            · exact ⟨by simp, x₂, rfl⟩
          have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_pair hab] at hle
          omega
        | inr y₂ => exact Or.inl ⟨⟨x₁, by simp⟩, ⟨y₂, by simp⟩⟩
      | inr y₁ =>
        cases b with
        | inl x₂ => exact Or.inl ⟨⟨x₂, by simp⟩, ⟨y₁, by simp⟩⟩
        | inr y₂ =>
          have hy₁ : y₁ = y₀ := by simpa [A] using haA
          have hy₂ : y₂ = y₀ := by simpa [A] using hbA
          exact absurd (by rw [hy₁, hy₂]) hab
    have hle := le_maxUniformPowerDomSetSize hA
    omega

/-! ### Uniform power domination bounds (Proposition 3.9, Theorem 3.10, Corollary 3.11) -/

/-- **Proposition 3.9** (`prop:gpklowQ`): if `k + γ_P(G) ≤ s(G)`, then `γ̈_P^k(G) = k + γ_P(G)`. -/
theorem robustPowerDominationNumber_eq_add_of_le_maxUniform [Finite V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ}
    (h : k + G.powerDomNumber ≤ maxUniformPowerDomSetSize G) :
    robustPowerDominationNumber G k = k + G.powerDomNumber := by
  classical
  apply le_antisymm
  · obtain ⟨A, hAcard, hA⟩ := exists_maxUniformPowerDomSet G
    obtain ⟨T, hTA, hTcard⟩ := Finset.exists_subset_card_eq (hAcard ▸ h)
    have hTrPDS : IsRobustPowerDominatingSet G k T.val := by
      rw [isRobustPowerDominatingSet_iff_sub]
      intro F hFT hFk
      have hnd : (T.val - F).Nodup := Multiset.nodup_of_le (Multiset.sub_le_self _ _) T.nodup
      have hcard_rem : (T.val - F).toFinset.card = T.card - F.card := by
        rw [Multiset.toFinset_card_of_nodup hnd, Multiset.card_sub hFT]
        rfl
      have hge : G.powerDomNumber ≤ (T.val - F).toFinset.card := by omega
      obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hge
      have hBA : B ⊆ A := by
        intro w hw
        have hwR : w ∈ T.val - F := Multiset.mem_toFinset.mp (hBsub hw)
        exact hTA (Finset.mem_val.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hwR))
      have hBPDS : G.IsPowerDominatingSet (B : Set V) := hA B hBA hBcard
      refine hBPDS.mono ?_
      intro w hw
      exact Multiset.mem_toFinset.mp (hBsub hw)
    have hle := robustPowerDominationNumber_le_of_isRobustPowerDominatingSet hTrPDS
    exact hle.trans (le_of_eq hTcard)
  · have hlow := powerDomNumber_add_le_robust G k
    omega

private lemma sum_range_min_sub_mul (p q : ℕ) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, min q (p - i * q) = min p (n * q) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul]
    omega

private lemma multiset_card_le_toFinset_card_mul [DecidableEq V] (R : Multiset V) (q : ℕ)
    (hcnt : ∀ w : V, R.count w ≤ q) : R.card ≤ R.toFinset.card * q := by
  calc R.card = ∑ w ∈ R.toFinset, R.count w := (Multiset.toFinset_sum_count_eq R).symm
    _ ≤ ∑ _w ∈ R.toFinset, q := Finset.sum_le_sum (fun w _ ↦ hcnt w)
    _ = R.toFinset.card * q := by simp

/-- **Theorem 3.10** (`thm:gpQbound`): if `2 ≤ γ_P(G) < s(G)` and `k ≥ 1`, then
`γ̈_P^k(G) ≤ ⌈(s(G) * (k + γ_P(G) - 1)) / (s(G) - γ_P(G) + 1)⌉`. -/
theorem robustPowerDominationNumber_le_ceil_uniform [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hgp : 2 ≤ G.powerDomNumber)
    (hlt : G.powerDomNumber < maxUniformPowerDomSetSize G) (hk : 1 ≤ k) :
    (robustPowerDominationNumber G k : ℤ) ≤
      ⌈((maxUniformPowerDomSetSize G : ℝ) * (k + G.powerDomNumber - 1)) /
        ((maxUniformPowerDomSetSize G : ℝ) - G.powerDomNumber + 1)⌉ := by
  classical
  set s : ℕ := maxUniformPowerDomSetSize G
  set g : ℕ := G.powerDomNumber
  have hs_pos : 0 < s := by omega
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
  have hdenR : (0 : ℝ) < (s : ℝ) - (g : ℝ) + 1 := by
    have : (g : ℝ) < (s : ℝ) := Nat.cast_lt.mpr hlt
    linarith
  have hnumR : (0 : ℝ) ≤ (s : ℝ) * ((k : ℝ) + (g : ℝ) - 1) := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgp
    nlinarith
  set x : ℝ := ((s : ℝ) * ((k : ℝ) + (g : ℝ) - 1)) / ((s : ℝ) - (g : ℝ) + 1)
  have hx_nonneg : 0 ≤ x := div_nonneg hnumR hdenR.le
  have hceil_nonneg : 0 ≤ ⌈x⌉ := Int.ceil_nonneg hx_nonneg
  let p : ℕ := ⌈x⌉.toNat
  have hp_int : (p : ℤ) = ⌈x⌉ := Int.toNat_of_nonneg hceil_nonneg
  have hp_real : (p : ℝ) = (⌈x⌉ : ℝ) := by exact_mod_cast hp_int
  have hps_nonneg : (0 : ℝ) ≤ (p : ℝ) / (s : ℝ) := div_nonneg (Nat.cast_nonneg p) hsR.le
  let q : ℕ := ⌈(p : ℝ) / (s : ℝ)⌉.toNat
  have hq_int : (q : ℤ) = ⌈(p : ℝ) / (s : ℝ)⌉ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg hps_nonneg)
  have hq_real : (q : ℝ) = (⌈(p : ℝ) / (s : ℝ)⌉ : ℝ) := by exact_mod_cast hq_int
  have hp_le_sq : p ≤ s * q := by
    have h1 : (p : ℝ) / (s : ℝ) ≤ (q : ℝ) := by
      rw [hq_real]; exact Int.le_ceil _
    have h2 : (p : ℝ) ≤ (s : ℝ) * (q : ℝ) := by
      rw [div_le_iff₀ hsR] at h1
      linarith
    exact_mod_cast h2
  have hkey : (g - 1) * q + 1 + k ≤ p := by
    set y : ℝ := ((k : ℝ) + (g : ℝ) - 1) / ((s : ℝ) - (g : ℝ) + 1)
    have hq_eq : ⌈(p : ℝ) / (s : ℝ)⌉ = ⌈y⌉ := by
      have h1 := ceil_ceil_add_div_eq 0 hs_pos x
      simp only [Int.cast_zero, add_zero] at h1
      rw [hp_real, h1]
      congr 1
      dsimp [x, y]
      have hs0 : (s : ℝ) ≠ 0 := hsR.ne'
      have hd0 : (s : ℝ) - (g : ℝ) + 1 ≠ 0 := hdenR.ne'
      field_simp
    have hmult := nat_mul_ceil_le_ceil_mul y (by omega : 1 ≤ g - 1)
    have hc_eq :
        ((g - 1 : ℕ) : ℝ) * y + (((k : ℤ) + (g : ℤ) - 2 : ℤ) : ℝ) = x + ((-1 : ℤ) : ℝ) := by
      have hg1 : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ g)]; simp
      rw [hg1]
      push_cast
      dsimp [x, y]
      have hd0 : (s : ℝ) - (g : ℝ) + 1 ≠ 0 := hdenR.ne'
      field_simp
      ring
    have hceil_shift :
        ⌈((g - 1 : ℕ) : ℝ) * y⌉ + ((k : ℤ) + (g : ℤ) - 2) = ⌈x⌉ - 1 := by
      rw [← Int.ceil_add_intCast, hc_eq, Int.ceil_add_intCast]
      ring
    have hint : ((g - 1 : ℕ) : ℤ) * (q : ℤ) + 1 + (k : ℤ) ≤ (p : ℤ) := by
      rw [hp_int, hq_int, hq_eq]
      have hg_int : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ g)]; simp
      linarith
    exact_mod_cast hint
  obtain ⟨A, hAcard, hA⟩ := exists_maxUniformPowerDomSet G
  let e : Fin s ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAcard])).symm
  let m : Fin s → ℕ := fun i ↦ min q (p - i.1 * q)
  let S : Multiset V :=
    (Finset.univ : Finset (Fin s)).val.bind (fun i ↦ Multiset.replicate (m i) (e i).1)
  have hS_card : S.card = p := by
    have hbind : S.card = ∑ i : Fin s, m i := by
      simp [S, Multiset.card_bind, Finset.sum_eq_multiset_sum]
    rw [hbind]
    have hsum : ∑ i : Fin s, m i = ∑ i ∈ Finset.range s, min q (p - i * q) := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ min q (p - i * q)) s]
    rw [hsum, sum_range_min_sub_mul p q s, Nat.min_eq_left hp_le_sq]
  have hS_mem : ∀ w ∈ S, w ∈ A := by
    intro w hw
    simp only [S, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and,
      Multiset.mem_replicate] at hw
    obtain ⟨i, _, rfl⟩ := hw
    exact (e i).2
  have hS_count : ∀ w : V, S.count w ≤ q := by
    intro w
    have hcb : S.count w = ∑ i : Fin s, (Multiset.replicate (m i) (e i).1).count w := by
      simp [S, Multiset.count_bind, Finset.sum_eq_multiset_sum]
    rw [hcb]
    by_cases hwA : w ∈ A
    · let i₀ : Fin s := e.symm ⟨w, hwA⟩
      have hsingle : ∑ i : Fin s, (Multiset.replicate (m i) (e i).1).count w =
          (Multiset.replicate (m i₀) (e i₀).1).count w := by
        apply Finset.sum_eq_single i₀
        · intro i _ hi
          rw [Multiset.count_replicate]
          have hne : (e i).1 ≠ w := by
            intro heq
            apply hi
            apply e.injective
            apply Subtype.ext
            simpa [i₀] using heq
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsingle, Multiset.count_replicate]
      split_ifs
      · exact Nat.min_le_left q _
      · exact Nat.zero_le q
    · have hzero : ∑ i : Fin s, (Multiset.replicate (m i) (e i).1).count w = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [Multiset.count_replicate]
        have hne : (e i).1 ≠ w := fun h ↦ hwA (h ▸ (e i).2)
        simp [hne]
      rw [hzero]
      exact Nat.zero_le q
  have hS_rPDS : IsRobustPowerDominatingSet G k S := by
    rw [isRobustPowerDominatingSet_iff_sub]
    intro F hFS hFk
    set R : Multiset V := S - F
    have hR_card : (g - 1) * q + 1 ≤ R.card := by
      rw [Multiset.card_sub hFS, hS_card]
      omega
    have hR_cnt : ∀ w : V, R.count w ≤ q := fun w ↦
      (Multiset.count_le_of_le w (Multiset.sub_le_self S F)).trans (hS_count w)
    have hbound := multiset_card_le_toFinset_card_mul R q hR_cnt
    have hsupp_ge : g ≤ R.toFinset.card := by
      by_contra hlt_g
      have hle1 : R.toFinset.card ≤ g - 1 := by omega
      have hmul := Nat.mul_le_mul_right q hle1
      omega
    obtain ⟨B, hBR, hBcard⟩ := Finset.exists_subset_card_eq hsupp_ge
    have hBA : B ⊆ A := fun w hw ↦
      hS_mem w (Multiset.mem_of_le (Multiset.sub_le_self S F) (Multiset.mem_toFinset.mp (hBR hw)))
    have hBPDS : G.IsPowerDominatingSet (B : Set V) := hA B hBA hBcard
    refine hBPDS.mono ?_
    intro w hw
    exact Multiset.mem_toFinset.mp (hBR hw)
  have hle := robustPowerDominationNumber_le_of_isRobustPowerDominatingSet hS_rPDS
  rw [hS_card] at hle
  rw [← hp_int]
  exact_mod_cast hle

/-- **Section 3 prose slope comparison** (after `thm:gpQbound`): when `2 ≤ γ_P(G) < s(G)`, the
linear coefficient `s(G) / (s(G) - γ_P(G) + 1)` in Theorem 3.10 is strictly less than `γ_P(G)`. -/
theorem uniform_slope_lt_powerDomNumber {G : SimpleGraph V}
    (hgp : 2 ≤ G.powerDomNumber) (hlt : G.powerDomNumber < maxUniformPowerDomSetSize G) :
    (maxUniformPowerDomSetSize G : ℝ) /
        ((maxUniformPowerDomSetSize G : ℝ) - G.powerDomNumber + 1) <
      (G.powerDomNumber : ℝ) := by
  have hg2 : (2 : ℝ) ≤ (G.powerDomNumber : ℝ) := by exact_mod_cast hgp
  have hg_lt_s : (G.powerDomNumber : ℝ) < (maxUniformPowerDomSetSize G : ℝ) := by
    exact_mod_cast hlt
  set s : ℝ := (maxUniformPowerDomSetSize G : ℝ)
  set g : ℝ := (G.powerDomNumber : ℝ)
  have hden : 0 < s - g + 1 := by linarith
  rw [div_lt_iff₀ hden]
  have hprod : 0 < (s - g) * (g - 1) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- **Section 3 prose asymptotic improvement** (after `thm:gpQbound`): when `2 ≤ γ_P(G) < s(G)`,
for all sufficiently large `k` Theorem 3.10 strictly improves the upper bound `(k + 1) · γ_P(G)`
of Proposition 3.3. -/
theorem exists_threshold_robust_lt_succ_mul_powerDomNumber [Finite V] {G : SimpleGraph V}
    (hgp : 2 ≤ G.powerDomNumber) (hlt : G.powerDomNumber < maxUniformPowerDomSetSize G) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      robustPowerDominationNumber G k < (k + 1) * G.powerDomNumber := by
  set s : ℕ := maxUniformPowerDomSetSize G
  set g : ℕ := G.powerDomNumber
  refine ⟨s + 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hceil := robustPowerDominationNumber_le_ceil_uniform hgp hlt hk1
  have hsR : (g : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (show g + 1 ≤ s by omega)
  have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgp
  have hkR : (s : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : (0 : ℝ) < (s : ℝ) - (g : ℝ) + 1 := by linarith
  have hstrict_real :
      ((s : ℝ) * ((k : ℝ) + (g : ℝ) - 1)) / ((s : ℝ) - (g : ℝ) + 1) ≤
        (((k + 1) * g - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ (k + 1) * g := by nlinarith [hk1, hgp]
    rw [Nat.cast_sub h1, div_le_iff₀ hden]
    push_cast
    have hdiff : (((k : ℝ) + 1) * (g : ℝ) - 1) * ((s : ℝ) - (g : ℝ) + 1) -
        (s : ℝ) * ((k : ℝ) + (g : ℝ) - 1) =
        ((g : ℝ) - 1) * ((k : ℝ) * ((s : ℝ) - (g : ℝ)) - ((g : ℝ) - 1)) := by ring
    have hks : (k : ℝ) ≤ (k : ℝ) * ((s : ℝ) - (g : ℝ)) := by nlinarith
    have hfac : 0 ≤ ((g : ℝ) - 1) * ((k : ℝ) * ((s : ℝ) - (g : ℝ)) - ((g : ℝ) - 1)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hceil_le :
      ⌈((s : ℝ) * ((k : ℝ) + (g : ℝ) - 1)) / ((s : ℝ) - (g : ℝ) + 1)⌉ ≤
        (((k + 1) * g - 1 : ℕ) : ℤ) :=
    Int.ceil_le.mpr (by exact_mod_cast hstrict_real)
  have hle_nat : robustPowerDominationNumber G k ≤ (k + 1) * g - 1 := by
    exact_mod_cast hceil.trans hceil_le
  have hpos_prod : 1 ≤ (k + 1) * g := by nlinarith [hk1, hgp]
  omega

/-- **Corollary 3.11** (`cor:2Qbound`): if `γ_P(G) = 2 < s(G)` and `k ≥ 1`, then
`γ̈_P^k(G) ≤ ⌈(s(G) * (k + 1)) / (s(G) - 1)⌉`. -/
theorem robustPowerDominationNumber_le_ceil_uniform_of_eq_two [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hgp : G.powerDomNumber = 2)
    (hlt : 2 < maxUniformPowerDomSetSize G) (hk : 1 ≤ k) :
    (robustPowerDominationNumber G k : ℤ) ≤
      ⌈((maxUniformPowerDomSetSize G : ℝ) * (k + 1)) /
        ((maxUniformPowerDomSetSize G : ℝ) - 1)⌉ := by
  have h := robustPowerDominationNumber_le_ceil_uniform (G := G) (k := k)
    (by omega) (by omega) hk
  rw [hgp] at h
  have heq :
      ((maxUniformPowerDomSetSize G : ℝ) * ((k : ℝ) + (2 : ℕ) - 1)) /
        ((maxUniformPowerDomSetSize G : ℝ) - (2 : ℕ) + 1) =
      ((maxUniformPowerDomSetSize G : ℝ) * ((k : ℝ) + 1)) /
        ((maxUniformPowerDomSetSize G : ℝ) - 1) := by
    push_cast
    ring
  rwa [heq] at h

/-! ### Theorem 3.6 (Zhao–Kang–Chang) and Corollary 3.7 -/

/-- **Theorem 3.6, upper bound** (`thm:powdomnover3`, Zhao–Kang–Chang 2006 Theorem 3): for every
finite connected graph `G` of order `n ≥ 3`, `γ_P(G) ≤ n / 3`. -/
theorem powerDomNumber_le_card_div_three [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Nat.card V) :
    (G.powerDomNumber : ℝ) ≤ (Nat.card V : ℝ) / 3 := by
  have h3 : (3 : ℝ) * (G.powerDomNumber : ℝ) ≤ (Nat.card V : ℝ) := by
    exact_mod_cast three_mul_powerDomNumber_le_natCard hconn hn
  linarith

/-- **Theorem 3.6, equality characterization** (`thm:powdomnover3`, Zhao–Kang–Chang 2006
Theorem 3): for a finite connected graph `G` of order `n ≥ 3`, `γ_P(G) = n / 3` if and only if
`G` belongs to the Zhao–Kang–Chang family (`G.IsZKCGraph`) or `G ≃g K_{3,3}`. -/
theorem powerDomNumber_eq_card_div_three_iff [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Nat.card V) :
    (G.powerDomNumber : ℝ) = (Nat.card V : ℝ) / 3 ↔
      G.IsZKCGraph ∨ Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  rw [← three_mul_powerDomNumber_eq_natCard_iff hconn hn]
  constructor
  · intro h
    have hR : ((3 * G.powerDomNumber : ℕ) : ℝ) = (Nat.card V : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  · intro h
    have hR : (3 : ℝ) * (G.powerDomNumber : ℝ) = (Nat.card V : ℝ) := by exact_mod_cast h
    linarith

private lemma robustPowerDominationNumber_zkcGraph {W : Type*} [Finite W]
    (H : SimpleGraph W) (tri : W → Prop) (k : ℕ) :
    robustPowerDominationNumber (zkcGraph H tri) k = (k + 1) * Nat.card W := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  set G₀ := zkcGraph H tri
  apply le_antisymm
  · calc robustPowerDominationNumber G₀ k
        ≤ (k + 1) * G₀.powerDomNumber := robust_le_succ_mul_powerDomNumber G₀ k
      _ = (k + 1) * Nat.card W := by rw [powerDomNumber_zkcGraph]
  · rw [le_robustPowerDominationNumber_iff]
    intro S hS
    have hfiber : ∀ w : W, k + 1 ≤ (S.filter (fun p : W × Fin 3 ↦ p.1 = w)).card := by
      intro w
      by_contra hlt
      set Fw : Multiset (W × Fin 3) := S.filter (fun p ↦ p.1 = w)
      have hFw_le : Fw ≤ S := Multiset.filter_le _ S
      have hFw_card : Fw.card ≤ k := by omega
      have hPDS := (isRobustPowerDominatingSet_iff_sub.mp hS) Fw hFw_le hFw_card
      have hmiss : ∀ i : Fin 3, (w, i) ∉ S - Fw := by
        intro i hmem
        rw [Multiset.mem_sub, Multiset.count_filter] at hmem
        simp at hmem
      let C : Set (W × Fin 3) := {p | p.1 ≠ w ∨ p.2 = 0}
      have hNsub : G₀.setClosedNeighborSet {p | p ∈ S - Fw} ⊆ C := by
        intro p hp
        rw [mem_setClosedNeighborSet] at hp
        rcases hp with hpT | ⟨q, hqT, hqp⟩
        · by_cases hpw : p.1 = w
          · exact absurd (hpw ▸ hpT) (hmiss p.2)
          · exact Or.inl hpw
        · by_cases hpw : p.1 = w
          · rcases (zkcGraph_adj H tri q p).mp hqp with ⟨_, hp0, _⟩ | ⟨hqp1, _⟩
            · exact Or.inr hp0
            · exact absurd ((hqp1.trans hpw) ▸ hqT) (hmiss q.2)
          · exact Or.inl hpw
      have hCclosed : G₀.zeroForcingStep C = C := by
        apply Set.Subset.antisymm _ (subset_zeroForcingStep G₀ C)
        intro p hp
        rw [mem_zeroForcingStep] at hp
        rcases hp with hpC | ⟨u, hu⟩
        · exact hpC
        · obtain ⟨huC, hpnotC, hup, huniq⟩ := (zeroForces_iff G₀ C u p).mp hu
          have hpw : p.1 = w ∧ p.2 ≠ 0 := by
            simp only [C, Set.mem_ofPred_eq, not_or, not_ne_iff] at hpnotC
            exact hpnotC
          have huw : u = (w, 0) := by
            rcases (zkcGraph_adj H tri u p).mp hup with ⟨_, hp0, _⟩ | ⟨hup1, _⟩
            · exact absurd hp0 hpw.2
            · have hu1 : u.1 = w := hup1.trans hpw.1
              have hu0 : u.2 = 0 := by
                rcases huC with huw' | hu0
                · exact absurd hu1 huw'
                · exact hu0
              exact Prod.ext hu1 hu0
          subst huw
          have h1 : (w, (1 : Fin 3)) = p := huniq (w, 1)
            ((zkcGraph_adj H tri _ _).mpr
              (Or.inr ⟨rfl, Or.inl ⟨rfl, show (1 : Fin 3) ≠ 0 by decide⟩⟩))
            (by simp [C])
          have h2 : (w, (2 : Fin 3)) = p := huniq (w, 2)
            ((zkcGraph_adj H tri _ _).mpr
              (Or.inr ⟨rfl, Or.inl ⟨rfl, show (2 : Fin 3) ≠ 0 by decide⟩⟩))
            (by simp [C])
          have h12 : (1 : Fin 3) = 2 := congrArg Prod.snd (h1.trans h2.symm)
          exact absurd h12 (by decide)
      have hcl := zeroForcingClosure_subset_of_zeroForcingStep_eq hNsub hCclosed
      rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_iff] at hPDS
      rw [hPDS] at hcl
      have hmem : (w, (1 : Fin 3)) ∈ C := hcl trivial
      simp [C] at hmem
    have hsum_card : ∀ M : Multiset (W × Fin 3),
        ∑ w : W, (M.filter (fun p : W × Fin 3 ↦ p.1 = w)).card = M.card := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | @cons q T ih =>
        have hstep : ∀ w : W,
            ((q ::ₘ T).filter (fun p : W × Fin 3 ↦ p.1 = w)).card =
              (if q.1 = w then 1 else 0) + (T.filter (fun p ↦ p.1 = w)).card := by
          intro w
          rw [Multiset.filter_cons]
          split_ifs <;> simp [Nat.add_comm]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Multiset.card_cons]
        simp [Nat.add_comm]
    calc (k + 1) * Nat.card W
        = (k + 1) * Fintype.card W := by rw [Nat.card_eq_fintype_card]
      _ = ∑ _w : W, (k + 1) := by simp [Nat.mul_comm]
      _ ≤ ∑ w : W, (S.filter (fun p : W × Fin 3 ↦ p.1 = w)).card :=
          Finset.sum_le_sum (fun w _ ↦ hfiber w)
      _ = S.card := hsum_card S

private lemma robust_lt_two_mul_succ_K33 {k : ℕ} (hk : 1 ≤ k) :
    robustPowerDominationNumber (completeBipartiteGraph (Fin 3) (Fin 3)) k < 2 * (k + 1) := by
  set G₀ := completeBipartiteGraph (Fin 3) (Fin 3)
  have hgp : G₀.powerDomNumber = 2 := powerDomNumber_completeBipartiteGraph (by omega) (by omega)
  have hs : maxUniformPowerDomSetSize G₀ = 6 := maxUniformPowerDomSetSize_K33
  by_cases hk4 : k ≤ 4
  · have h := robustPowerDominationNumber_eq_add_of_le_maxUniform (G := G₀) (k := k) (by omega)
    omega
  · have h := robustPowerDominationNumber_le_ceil_uniform_of_eq_two (G := G₀) (k := k)
      hgp (by omega) hk
    rw [hs] at h
    have hstrict : ((6 : ℝ) * ((k : ℝ) + 1)) / ((6 : ℝ) - 1) ≤ ((2 * (k + 1) - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * (k + 1))]
      have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 5 ≤ k by omega)
      push_cast
      linarith
    have hceil_le : ⌈((6 : ℝ) * ((k : ℝ) + 1)) / ((6 : ℝ) - 1)⌉ ≤ ((2 * (k + 1) - 1 : ℕ) : ℤ) :=
      Int.ceil_le.mpr (by exact_mod_cast hstrict)
    have hnat : robustPowerDominationNumber G₀ k ≤ 2 * (k + 1) - 1 := by
      exact_mod_cast h.trans hceil_le
    omega

/-- **Corollary 3.7, upper bound**: for every finite connected graph `G` of order `n ≥ 3` and every
`k ≥ 0`, `3 * γ̈_P^k(G) ≤ (k + 1) * n` (equivalently `γ̈_P^k(G) ≤ (k + 1) * (n / 3)`). -/
theorem three_mul_robustPowerDominationNumber_le [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Nat.card V) (k : ℕ) :
    3 * robustPowerDominationNumber G k ≤ (k + 1) * Nat.card V := by
  have h1 := robust_le_succ_mul_powerDomNumber G k
  have h2 := three_mul_powerDomNumber_le_natCard hconn hn
  nlinarith

/-- **Corollary 3.7, real upper bound**: `γ̈_P^k(G) ≤ (k + 1) * (n / 3)`. -/
theorem robustPowerDominationNumber_le_succ_mul_card_div_three [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Nat.card V) (k : ℕ) :
    (robustPowerDominationNumber G k : ℝ) ≤ (k + 1 : ℝ) * ((Nat.card V : ℝ) / 3) := by
  have h : (3 : ℝ) * (robustPowerDominationNumber G k : ℝ) ≤
      ((k + 1 : ℝ) * (Nat.card V : ℝ)) := by
    exact_mod_cast three_mul_robustPowerDominationNumber_le hconn hn k
  linarith

/-- **Corollary 3.7 (`k = 0` equality)**: for `k = 0`, `γ̈_P^0(G) = (0 + 1) * (n / 3)` holds if
and only if `G ∈ 𝒯 ∪ {K_{3,3}}`. -/
theorem robustPowerDominationNumber_eq_succ_mul_card_div_three_zero_iff [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 3 ≤ Nat.card V) :
    (robustPowerDominationNumber G 0 : ℝ) = ((0 : ℕ) + 1 : ℝ) * ((Nat.card V : ℝ) / 3) ↔
      G.IsZKCGraph ∨ Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  rw [robustPowerDominationNumber_zero, Nat.cast_zero, zero_add, one_mul]
  exact powerDomNumber_eq_card_div_three_iff hconn hn

/-- **Corollary 3.7 (`k ≥ 1` natural-number equality)**: for `k ≥ 1`,
`3 * γ̈_P^k(G) = (k + 1) * n` holds if and only if `G` belongs to the Zhao–Kang–Chang family `𝒯`. -/
theorem three_mul_robustPowerDominationNumber_eq_pos_iff [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Nat.card V) {k : ℕ} (hk : 1 ≤ k) :
    3 * robustPowerDominationNumber G k = (k + 1) * Nat.card V ↔ G.IsZKCGraph := by
  constructor
  · intro heq
    have h1 := robust_le_succ_mul_powerDomNumber G k
    have h2 := three_mul_powerDomNumber_le_natCard hconn hn
    have hgp_eq : 3 * G.powerDomNumber = Nat.card V := by nlinarith
    have hrob_eq : robustPowerDominationNumber G k = (k + 1) * G.powerDomNumber := by nlinarith
    rcases (three_mul_powerDomNumber_eq_natCard_iff hconn hn).mp hgp_eq with hzkc | hK33
    · exact hzkc
    · exfalso
      cases hK33 with
      | intro e =>
        have hiso := robustPowerDominationNumber_eq_of_iso e k
        have hgpK : G.powerDomNumber = 2 := by
          rw [e.powerDomNumber_eq]
          exact powerDomNumber_completeBipartiteGraph (by omega) (by omega)
        have hlt := robust_lt_two_mul_succ_K33 hk
        rw [hiso, hgpK] at hrob_eq
        omega
  · intro hzkc
    rw [isZKCGraph_def] at hzkc
    rcases hzkc with ⟨U, tri, _, hne⟩
    cases hne with
    | intro e =>
      have _ : Finite U := Set.finite_coe_iff.mpr (Set.toFinite U)
      rw [robustPowerDominationNumber_eq_of_iso e k, robustPowerDominationNumber_zkcGraph,
        Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_fin]
      ring

/-- **Corollary 3.7 (`k ≥ 1` real equality)**: for `k ≥ 1`, `γ̈_P^k(G) = (k + 1) * (n / 3)` holds
if and only if `G` belongs to the Zhao–Kang–Chang family `𝒯`. -/
theorem robustPowerDominationNumber_eq_succ_mul_card_div_three_pos_iff [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 3 ≤ Nat.card V) {k : ℕ} (hk : 1 ≤ k) :
    (robustPowerDominationNumber G k : ℝ) = (k + 1 : ℝ) * ((Nat.card V : ℝ) / 3) ↔
      G.IsZKCGraph := by
  rw [← three_mul_robustPowerDominationNumber_eq_pos_iff hconn hn hk]
  constructor
  · intro h
    have hR : ((3 * robustPowerDominationNumber G k : ℕ) : ℝ) =
        (((k + 1) * Nat.card V : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  · intro h
    have hR : (3 : ℝ) * (robustPowerDominationNumber G k : ℝ) =
        ((k + 1 : ℝ) * (Nat.card V : ℝ)) := by exact_mod_cast h
    linarith

end Papers.arxiv_2305_13430

end
