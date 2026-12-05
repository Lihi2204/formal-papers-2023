module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "On the Limit of the
   Positive $\ell$-Degree Turán Problem", arXiv:2302.08123, https://arxiv.org/abs/2302.08123v1,
   DOI: https://doi.org/10.37236/11912. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SetFamily.Shadow
public import Papers.arxiv_2302_08123.Defs
public import Papers.arxiv_2302_08123.RealChoose

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lovász's Kruskal–Katona Form and Lemma 2 (`lemma_kk`)

This module proves Lovász's real-parameter Kruskal–Katona theorem (`kruskal_katona_shadow_real`,
`lovasz_kruskal_katona_real`) and Lemma 2 (`lemma_kk`) of Oleg Pikhurko,
*On the Limit of the Positive $\ell$-Degree Turán Problem* (`arXiv:2302.08123`): if a `k`-uniform
hypergraph `G` on `m` vertices with `e > 0` edges satisfies
`δ_ℓ^+(G) ≥ γ m^{k - ℓ} / (k - ℓ)!`, then `e ≥ γ^{k / (k - ℓ)} m^k / k!`.

## Main declarations

* `Papers.arxiv_2302_08123.kruskal_katona_shadow_real`
* `Papers.arxiv_2302_08123.lovasz_kruskal_katona_real`
* `Papers.arxiv_2302_08123.lemma_kk`

## Source correspondence

* `LimitPositiveCodegreeDensity.tex` (`arXiv:2302.08123`):
  - Section 2, Lemma 2: `kruskal_katona_shadow_real`,
    `lovasz_kruskal_katona_real`, `lemma_kk`.
-/

@[expose] public section

open Finset Real Set TauCeti TauCeti.UniformHypergraph
open scoped FinsetFamily

namespace Papers.arxiv_2302_08123

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_mem : a ∈ insert a t := Finset.mem_insert_self a t
    have hfa : 0 ≤ f a := hf a ha_mem
    have hga : 0 ≤ g a := le_trans hfa (hfg a ha_mem)
    have hft : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a ha_mem)
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hft hga

/-- **Lovász's real-parameter Kruskal–Katona theorem (1-step shadow)**: if `𝒜` is an `r`-uniform
family on `Fin n` (`r ≥ 1`) and `#𝒜 ≥ realChoose x r` with `x ≥ r`, then
`#(∂ 𝒜) ≥ realChoose x (r - 1)`. -/
theorem kruskal_katona_shadow_real {n r : ℕ} (hr : 1 ≤ r) (𝒜 : Finset (Finset (Fin n)))
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized r) {x : ℝ} (hx : (r : ℝ) ≤ x)
    (hcard : realChoose x r ≤ (#𝒜 : ℝ)) :
    realChoose x (r - 1) ≤ (#(∂ 𝒜) : ℝ) := by
  induction r generalizing n 𝒜 x with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simp only [Nat.add_sub_cancel, realChoose_zero]
      have hpos : (0 : ℝ) < (#𝒜 : ℝ) := by
        have h1 : (1 : ℝ) ≤ realChoose x 1 := by
          have : realChoose (1 : ℝ) 1 = 1 := by
            rw [realChoose_def]
            simp
          calc (1 : ℝ) = realChoose (1 : ℝ) 1 := this.symm
            _ ≤ realChoose x 1 := realChoose_monoOn 1 (Set.mem_Ici.mpr (by norm_num))
                (Set.mem_Ici.mpr (by norm_num; linarith)) (by simpa using hx)
        linarith
      have hne : 𝒜.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
      rcases hne with ⟨e, he⟩
      have he1 : #e = 1 := h𝒜 he
      rcases Finset.card_eq_one.mp he1 with ⟨a, rfl⟩
      have hemp : ∅ ∈ ∂ 𝒜 := Finset.mem_shadow_iff.mpr
        ⟨{a}, he, a, Finset.mem_singleton_self a, Finset.erase_singleton a⟩
      have h1 : 1 ≤ #(∂ 𝒜) := Finset.one_le_card.mpr ⟨∅, hemp⟩
      exact_mod_cast h1
    · have h𝒜_pos : 1 ≤ #𝒜 := by
        have h1 : (1 : ℝ) ≤ realChoose x (r + 1) := by
          have hself : realChoose ((r + 1 : ℕ) : ℝ) (r + 1) = 1 := by
            rw [realChoose_natCast, Nat.choose_self, Nat.cast_one]
          calc (1 : ℝ) = realChoose ((r + 1 : ℕ) : ℝ) (r + 1) := hself.symm
            _ ≤ realChoose x (r + 1) :=
              realChoose_monoOn (r + 1) (Set.mem_Ici.mpr (sub_le_self _ zero_le_one))
                (Set.mem_Ici.mpr ((sub_le_self _ zero_le_one).trans hx)) hx
        have hpos : (0 : ℝ) < (#𝒜 : ℝ) := by linarith
        exact Nat.cast_pos.mp hpos
      obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_realChoose_eq (by omega : 1 ≤ r + 1) h𝒜_pos
      have hxx₀ : x ≤ x₀ := by
        by_contra hgt
        push Not at hgt
        have hlt := realChoose_strictMonoOn (r + 1) (by omega)
          (Set.mem_Ici.mpr ((sub_le_self _ zero_le_one).trans hx₀))
          (Set.mem_Ici.mpr ((sub_le_self _ zero_le_one).trans hx)) hgt
        linarith
      have hxr_mem : x ∈ Set.Ici ((r : ℝ) - 1) := by
        have hle : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
        exact Set.mem_Ici.mpr (by linarith)
      have hx₀r_mem : x₀ ∈ Set.Ici ((r : ℝ) - 1) := by
        have hle : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
        exact Set.mem_Ici.mpr (by linarith)
      have hx_le_x₀_r : realChoose x r ≤ realChoose x₀ r :=
        realChoose_monoOn r hxr_mem hx₀r_mem hxx₀
      suffices hmain : realChoose x₀ ((r + 1) - 1) ≤ (#(∂ 𝒜) : ℝ) by
        simp only [Nat.add_sub_cancel] at hmain ⊢
        linarith
      set m : ℕ := ⌊x₀⌋₊
      have hmx_nat : r + 1 ≤ m := Nat.le_floor (by exact_mod_cast hx₀)
      have hmx : (m : ℝ) ≤ x₀ := Nat.floor_le (by linarith)
      have hxm1 : x₀ < (m : ℝ) + 1 := Nat.lt_floor_add_one x₀
      by_cases hbig : (m + 1).choose (r + 1) ≤ #𝒜
      · let N : ℕ := max n (m + 1)
        let emb : Fin n ↪ Fin N := Fin.castLEEmb (le_max_left n (m + 1))
        let 𝒜' : Finset (Finset (Fin N)) := 𝒜.map ⟨Finset.map emb, Finset.map_injective emb⟩
        have h𝒜'_sized : (𝒜' : Set (Finset (Fin N))).Sized (r + 1) := by
          intro s hs
          rcases Finset.mem_map.mp (Finset.mem_coe.mp hs) with ⟨t, ht, rfl⟩
          simp [h𝒜 ht]
        have h𝒜'_card : (m + 1).choose (r + 1) ≤ #𝒜' := by simpa [𝒜'] using hbig
        have hkk := Finset.kruskal_katona_lovasz_form (i := 1) (by omega)
          (show r + 1 ≤ m + 1 by omega) (le_max_right n (m + 1)) h𝒜'_sized h𝒜'_card
        have hshad_eq : #(∂ 𝒜') = #(∂ 𝒜) := by
          symm
          refine Finset.card_bij (fun (s : Finset (Fin n)) _ ↦ s.map emb) ?_
            (fun _ _ _ _ h ↦ Finset.map_injective emb h) ?_
          · intro s hs
            rcases Finset.mem_shadow_iff.mp hs with ⟨t, ht, a, hat, rfl⟩
            refine Finset.mem_shadow_iff.mpr ⟨t.map emb,
              Finset.mem_map.mpr ⟨t, ht, rfl⟩, emb a, Finset.mem_map_of_mem emb hat, ?_⟩
            rw [Finset.map_erase]
          · intro s' hs'
            rcases Finset.mem_shadow_iff.mp hs' with ⟨t', ht', a', ha't', rfl⟩
            rcases Finset.mem_map.mp ht' with ⟨t, ht, rfl⟩
            rcases Finset.mem_map.mp ha't' with ⟨a, hat, rfl⟩
            refine ⟨t.erase a, Finset.mem_shadow_iff.mpr ⟨t, ht, a, hat, rfl⟩, ?_⟩
            simp only [Function.Embedding.coeFn_mk]
            rw [Finset.map_erase]
        have hm1_mem : ((m + 1 : ℕ) : ℝ) ∈ Set.Ici ((r : ℝ) - 1) := by
          have hle : (r : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show r ≤ m + 1 by omega)
          exact Set.mem_Ici.mpr (by linarith)
        have hle_m1 : realChoose x₀ r ≤ realChoose ((m + 1 : ℕ) : ℝ) r :=
          realChoose_monoOn r hx₀r_mem hm1_mem (by push_cast; linarith)
        rw [realChoose_natCast] at hle_m1
        simp only [Nat.add_sub_cancel]
        have hkk' : (((m + 1).choose r : ℝ)) ≤ (#(∂ 𝒜) : ℝ) := by
          rw [← hshad_eq]
          exact_mod_cast (show (m + 1).choose r ≤ #(∂^[1] 𝒜') from hkk)
        linarith
      · push Not at hbig
        rcases eq_or_lt_of_le hmx with hxm_eq | hmx_lt
        · rw [← hxm_eq, realChoose_natCast] at hx₀_eq ⊢
          let N : ℕ := max n m
          let emb : Fin n ↪ Fin N := Fin.castLEEmb (le_max_left n m)
          let 𝒜' : Finset (Finset (Fin N)) := 𝒜.map ⟨Finset.map emb, Finset.map_injective emb⟩
          have h𝒜'_sized : (𝒜' : Set (Finset (Fin N))).Sized (r + 1) := by
            intro s hs
            rcases Finset.mem_map.mp (Finset.mem_coe.mp hs) with ⟨t, ht, rfl⟩
            simp [h𝒜 ht]
          have h𝒜'_card : m.choose (r + 1) ≤ #𝒜' := by
            have hcast : (m.choose (r + 1) : ℝ) ≤ (#𝒜' : ℝ) := by
              simpa [𝒜'] using le_of_eq hx₀_eq
            exact_mod_cast hcast
          have hkk := Finset.kruskal_katona_lovasz_form (i := 1) (by omega)
            hmx_nat (le_max_right n m) h𝒜'_sized h𝒜'_card
          have hshad_eq : #(∂ 𝒜') = #(∂ 𝒜) := by
            symm
            refine Finset.card_bij (fun (s : Finset (Fin n)) _ ↦ s.map emb) ?_
              (fun _ _ _ _ h ↦ Finset.map_injective emb h) ?_
            · intro s hs
              rcases Finset.mem_shadow_iff.mp hs with ⟨t, ht, a, hat, rfl⟩
              refine Finset.mem_shadow_iff.mpr ⟨t.map emb,
                Finset.mem_map.mpr ⟨t, ht, rfl⟩, emb a, Finset.mem_map_of_mem emb hat, ?_⟩
              rw [Finset.map_erase]
            · intro s' hs'
              rcases Finset.mem_shadow_iff.mp hs' with ⟨t', ht', a', ha't', rfl⟩
              rcases Finset.mem_map.mp ht' with ⟨t, ht, rfl⟩
              rcases Finset.mem_map.mp ha't' with ⟨a, hat, rfl⟩
              refine ⟨t.erase a, Finset.mem_shadow_iff.mpr ⟨t, ht, a, hat, rfl⟩, ?_⟩
              simp only [Function.Embedding.coeFn_mk]
              rw [Finset.map_erase]
          simp only [Nat.add_sub_cancel]
          rw [← hshad_eq]
          exact_mod_cast (show m.choose r ≤ #(∂^[1] 𝒜') from hkk)
        · have hm_choose_lt : (m.choose (r + 1) : ℝ) < (#𝒜 : ℝ) := by
            rw [← realChoose_natCast]
            have hm_mem : (m : ℝ) ∈ Set.Ici (((r + 1 : ℕ) : ℝ) - 1) := by
              have hle : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmx_nat
              exact Set.mem_Ici.mpr (by linarith)
            have hlt := realChoose_strictMonoOn (r + 1) (by omega)
              hm_mem (Set.mem_Ici.mpr ((sub_le_self _ zero_le_one).trans hx₀)) hmx_lt
            linarith
          have hm_choose_lt_nat : m.choose (r + 1) < #𝒜 := by exact_mod_cast hm_choose_lt
          let R : ℕ := #𝒜 - m.choose (r + 1)
          have hR_pos : 1 ≤ R := by omega
          have hR_lt : R < m.choose r := by
            have hpasc : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) :=
              Nat.choose_succ_succ m r
            omega
          let N : ℕ := max n (m + 1)
          let emb : Fin n ↪ Fin N := Fin.castLEEmb (le_max_left n (m + 1))
          let 𝒜' : Finset (Finset (Fin N)) := 𝒜.map ⟨Finset.map emb, Finset.map_injective emb⟩
          have h𝒜'_sized : (𝒜' : Set (Finset (Fin N))).Sized (r + 1) := by
            intro s hs
            rcases Finset.mem_map.mp (Finset.mem_coe.mp hs) with ⟨t, ht, rfl⟩
            simp [h𝒜 ht]
          let S_m : Finset (Fin N) :=
            Finset.univ.filter fun u : Fin N ↦ u.1 < m
          have hSm_card : #S_m = m := by
            have hbij : #S_m = #(Finset.range m) := by
              refine Finset.card_bij (fun u _ ↦ u.1)
                (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
                (fun _ _ _ _ h ↦ Fin.ext h) ?_
              intro i hi
              have hilt : i < N := lt_of_lt_of_le (Finset.mem_range.mp hi)
                (le_trans (Nat.le_succ m) (le_max_right n (m + 1)))
              exact ⟨⟨i, hilt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩,
                rfl⟩
            rwa [Finset.card_range] at hbij
          let topVertex : Fin N := ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right n (m + 1))⟩
          have htop_notMem : topVertex ∉ S_m := by
            simp [S_m, topVertex]
          let allR : Finset (Finset (Fin N)) := S_m.powersetCard r
          have hallR_card : #allR = m.choose r := by
            rw [Finset.card_powersetCard, hSm_card]
          obtain ⟨ℬ₀, hℬ₀sub, hℬ₀card⟩ := Finset.exists_subset_card_eq (show R ≤ #allR by omega)
          have hℬ₀_init : ∃ ℬ₁ : Finset (Finset (Fin N)),
              #ℬ₁ = R ∧ (∀ B ∈ ℬ₁, B ⊆ S_m ∧ #B = r) ∧ Finset.Colex.IsInitSeg ℬ₁ r := by
            have hR_le : R ≤ #(Finset.univ.filter fun B : Finset (Fin N) ↦
                #B = r ∧ ∀ u ∈ B, u.1 < m) := by
              have heq_f : (Finset.univ.filter fun B : Finset (Fin N) ↦
                  #B = r ∧ ∀ u ∈ B, u.1 < m) = allR := by
                ext B
                simp only [allR, S_m, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_powersetCard, Finset.subset_iff]
                tauto
              rw [heq_f, hallR_card]
              exact hR_lt.le
            let colexAll : Finset (Colex (Finset (Fin N))) :=
              ((Finset.univ : Finset (Fin N)).powersetCard r).image toColex
            have hcard_colexAll : #colexAll = N.choose r := by
              rw [Finset.card_image_of_injective _ toColex.injective, Finset.card_powersetCard,
                Finset.card_univ, Fintype.card_fin]
            have hR_le_all : R ≤ #colexAll := by
              rw [hcard_colexAll]
              calc R ≤ m.choose r := hR_lt.le
                _ ≤ N.choose r :=
                  Nat.choose_le_choose r (le_trans (Nat.le_succ m) (le_max_right n (m + 1)))
            let iso : Fin #colexAll ≃o colexAll := colexAll.orderIsoOfFin rfl
            let idxR : Finset (Fin #colexAll) := Finset.univ.filter fun i : Fin #colexAll ↦ i.1 < R
            have hidxR_card : #idxR = R := by
              have himg : Finset.univ.image (fun j : Fin R ↦ (⟨j.1, lt_of_lt_of_le j.2 hR_le_all⟩ :
                  Fin #colexAll)) = idxR := by
                ext i
                simp only [idxR, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
                refine ⟨?_, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩
                rintro ⟨j, rfl⟩
                exact j.2
              rw [← himg, Finset.card_image_of_injective]
              · simp
              · intro a b h
                exact Fin.ext (congrArg (Fin.val : Fin #colexAll → ℕ) h)
            let ℬ₁ : Finset (Finset (Fin N)) := idxR.image fun i ↦ toColex.symm (iso i).1
            have hℬ₁_card : #ℬ₁ = R := by
              rw [Finset.card_image_of_injective _ (fun i j h ↦
                iso.injective (Subtype.ext (toColex.symm.injective h))), hidxR_card]
            have hℬ₁_mem_full : ∀ B ∈ ℬ₁, B.card = r := by
              intro B hB
              rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
              have hi := (iso i).2
              rcases Finset.mem_image.mp hi with ⟨A, hA, hEq⟩
              rw [← hEq, Equiv.symm_apply_apply]
              exact (Finset.mem_powersetCard.mp hA).2
            have hℬ₁_mem_allR : ∀ B ∈ ℬ₁, B ∈ allR := by
              intro B hB
              rcases Finset.mem_image.mp hB with ⟨iB, hiB, rfl⟩
              have hiB_lt : iB.1 < R := (Finset.mem_filter.mp hiB).2
              by_contra hnot_allR
              let Bset := toColex.symm (iso iB).1
              have hnot_sub : ¬ Bset ⊆ S_m := fun hsub ↦
                hnot_allR (Finset.mem_powersetCard.mpr ⟨hsub, hℬ₁_mem_full _ hB⟩)
              obtain ⟨u₀, hu₀B, hu₀Not⟩ := Finset.not_subset.mp hnot_sub
              have hum : m ≤ u₀.1 := by
                simp only [S_m, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu₀Not
                exact hu₀Not
              have hlt_allR : ∀ A ∈ allR, toColex A < toColex Bset := fun A hA ↦ by
                have hA_sub : A ⊆ S_m := (Finset.mem_powersetCard.mp hA).1
                have hu₀NotA : u₀ ∉ A := fun hu₀A ↦ by
                  have := (Finset.mem_filter.mp (hA_sub hu₀A)).2
                  omega
                have hne : (Bset \ A).Nonempty := ⟨u₀, Finset.mem_sdiff.mpr ⟨hu₀B, hu₀NotA⟩⟩
                let u := (Bset \ A).max' hne
                have hu_sdiff := Finset.max'_mem (Bset \ A) hne
                rw [Finset.Colex.lt_iff_exists_filter_lt]
                refine ⟨u, hu_sdiff, ?_⟩
                ext z
                simp only [Finset.mem_filter]
                refine and_congr_left fun hz ↦ ?_
                have hz_not : z ∉ Bset \ A := fun hmem ↦
                  not_lt_of_ge (Finset.le_max' (Bset \ A) z hmem) hz
                rw [Finset.mem_sdiff, not_and_or, not_not] at hz_not
                constructor
                · intro hzA
                  have hu₀_le : u₀ ≤ u :=
                    Finset.le_max' (Bset \ A) u₀ (Finset.mem_sdiff.mpr ⟨hu₀B, hu₀NotA⟩)
                  have hzm := (Finset.mem_filter.mp (hA_sub hzA)).2
                  have hu_le_z : u.1 < z.1 := Fin.lt_def.mp hz
                  have hu₀_le_u : u₀.1 ≤ u.1 := Fin.le_def.mp hu₀_le
                  omega
                · intro hzB
                  exact hz_not.resolve_left (not_not.mpr hzB)
              have hallR_sub : allR ⊆ ℬ₁ := by
                intro A hA
                have hA_mem : toColex A ∈ colexAll := Finset.mem_image.mpr
                  ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                    (Finset.mem_powersetCard.mp hA).2⟩, rfl⟩
                let iA : Fin #colexAll := iso.symm ⟨toColex A, hA_mem⟩
                have hiA_lt : iA.1 < R := by
                  by_contra hge
                  push Not at hge
                  have hle_colex : (iso iB).1 ≤ (iso iA).1 := iso.monotone (by omega : iB ≤ iA)
                  have hEqA : (iso iA).1 = toColex A :=
                    congrArg Subtype.val (iso.apply_symm_apply _)
                  rw [hEqA, ← Equiv.apply_symm_apply toColex (iso iB).1] at hle_colex
                  exact not_lt_of_ge hle_colex (hlt_allR A hA)
                refine Finset.mem_image.mpr
                  ⟨iA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA_lt⟩, ?_⟩
                have hEqA : (iso iA).1 = toColex A := congrArg Subtype.val (iso.apply_symm_apply _)
                rw [hEqA, Equiv.symm_apply_apply]
              have hcard_le := Finset.card_le_card hallR_sub
              rw [hallR_card, hℬ₁_card] at hcard_le
              omega
            refine ⟨ℬ₁, hℬ₁_card, fun B hB ↦ Finset.mem_powersetCard.mp (hℬ₁_mem_allR B hB),
              ⟨hℬ₁_mem_full, fun A B hA ⟨hBA, hB_card⟩ ↦ ?_⟩⟩
            rcases Finset.mem_image.mp hA with ⟨iA, hiA, rfl⟩
            have hiA_lt : iA.1 < R := (Finset.mem_filter.mp hiA).2
            have hB_mem : toColex B ∈ colexAll := Finset.mem_image.mpr
              ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB_card⟩, rfl⟩
            let iB : Fin #colexAll := iso.symm ⟨toColex B, hB_mem⟩
            have hEqB : (iso iB).1 = toColex B := congrArg Subtype.val (iso.apply_symm_apply _)
            have hiB_le_iA : iB ≤ iA := by
              by_contra hgt
              push Not at hgt
              have hle_colex : (iso iA).1 ≤ (iso iB).1 := iso.monotone (le_of_lt hgt)
              rw [hEqB, ← Equiv.apply_symm_apply toColex (iso iA).1] at hle_colex
              exact not_lt_of_ge hle_colex hBA
            refine Finset.mem_image.mpr ⟨iB, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_le_of_lt hiB_le_iA hiA_lt⟩, ?_⟩
            rw [hEqB, Equiv.symm_apply_apply]
          obtain ⟨ℬ₁, hℬ₁_card, hℬ₁_prop, hℬ₁_init⟩ := hℬ₀_init
          let 𝒞 : Finset (Finset (Fin N)) :=
            S_m.powersetCard (r + 1) ∪ ℬ₁.image (insert topVertex)
          have h𝒞_disj : Disjoint (S_m.powersetCard (r + 1)) (ℬ₁.image (insert topVertex)) := by
            rw [Finset.disjoint_left]
            intro C hC1 hC2
            rcases Finset.mem_image.mp hC2 with ⟨B, _, rfl⟩
            exact htop_notMem ((Finset.mem_powersetCard.mp hC1).1 (Finset.mem_insert_self _ _))
          have h𝒞_card : #𝒞 = #𝒜' := by
            rw [Finset.card_union_of_disjoint h𝒞_disj, Finset.card_powersetCard, hSm_card,
              Finset.card_image_of_injOn, hℬ₁_card]
            · have : #𝒜' = #𝒜 := Finset.card_map _
              omega
            · intro B₁ hB₁ B₂ hB₂ hEq
              have h1 : topVertex ∉ B₁ := fun h ↦ htop_notMem ((hℬ₁_prop B₁ hB₁).1 h)
              have h2 : topVertex ∉ B₂ := fun h ↦ htop_notMem ((hℬ₁_prop B₂ hB₂).1 h)
              calc B₁ = (insert topVertex B₁).erase topVertex := (Finset.erase_insert h1).symm
                _ = (insert topVertex B₂).erase topVertex := by rw [hEq]
                _ = B₂ := Finset.erase_insert h2
          have h𝒞_init : Finset.Colex.IsInitSeg 𝒞 (r + 1) := by
            refine ⟨fun C hC ↦ ?_, fun C D hC ⟨hDC, hD_card⟩ ↦ ?_⟩
            · rcases Finset.mem_union.mp hC with hC1 | hC2
              · exact (Finset.mem_powersetCard.mp hC1).2
              · rcases Finset.mem_image.mp hC2 with ⟨B, hB, rfl⟩
                have hnot : topVertex ∉ B := fun h ↦ htop_notMem ((hℬ₁_prop B hB).1 h)
                rw [Finset.card_insert_of_notMem hnot, (hℬ₁_prop B hB).2]
            · rcases Finset.mem_union.mp hC with hC1 | hC2
              · have hC_sub : C ⊆ S_m := (Finset.mem_powersetCard.mp hC1).1
                have hD_sub : D ⊆ S_m := by
                  intro u₀ hu₀D
                  by_contra hu₀Not
                  have hu₀NotC : u₀ ∉ C := fun hu₀C ↦ hu₀Not (hC_sub hu₀C)
                  have hne : (D \ C).Nonempty := ⟨u₀, Finset.mem_sdiff.mpr ⟨hu₀D, hu₀NotC⟩⟩
                  let u := (D \ C).max' hne
                  have hu_sdiff := Finset.max'_mem (D \ C) hne
                  have hlt : toColex C < toColex D := by
                    rw [Finset.Colex.lt_iff_exists_filter_lt]
                    refine ⟨u, hu_sdiff, ?_⟩
                    ext z
                    simp only [Finset.mem_filter]
                    refine and_congr_left fun hz ↦ ?_
                    have hz_not : z ∉ D \ C := fun hmem ↦
                      not_lt_of_ge (Finset.le_max' (D \ C) z hmem) hz
                    rw [Finset.mem_sdiff, not_and_or, not_not] at hz_not
                    constructor
                    · intro hzC
                      have hu₀_le : u₀ ≤ u :=
                        Finset.le_max' (D \ C) u₀ (Finset.mem_sdiff.mpr ⟨hu₀D, hu₀NotC⟩)
                      have hzm := (Finset.mem_filter.mp (hC_sub hzC)).2
                      have hum : m ≤ u₀.1 := by
                        simp only [S_m, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
                          at hu₀Not
                        exact hu₀Not
                      have hu_le_z : u.1 < z.1 := Fin.lt_def.mp hz
                      have hu₀_le_u : u₀.1 ≤ u.1 := Fin.le_def.mp hu₀_le
                      omega
                    · intro hzD
                      exact hz_not.resolve_left (not_not.mpr hzD)
                  exact not_lt_of_ge hDC.le hlt
                exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hD_sub, hD_card⟩)
              · rcases Finset.mem_image.mp hC2 with ⟨B, hB, rfl⟩
                by_cases hD_sub : D ⊆ S_m
                · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hD_sub, hD_card⟩)
                · refine Finset.mem_union_right _ ?_
                  have hD_max_le : ∀ u₀ ∈ D, u₀.1 ≤ m := by
                    intro u₀ hu₀D
                    by_contra hum_gt
                    push Not at hum_gt
                    have hu₀NotC : u₀ ∉ insert topVertex B := fun hu₀C ↦ by
                      rcases Finset.mem_insert.mp hu₀C with rfl | hu₀B
                      · dsimp only [topVertex] at hum_gt; omega
                      · have := (Finset.mem_filter.mp ((hℬ₁_prop B hB).1 hu₀B)).2
                        omega
                    have hne : (D \ insert topVertex B).Nonempty :=
                      ⟨u₀, Finset.mem_sdiff.mpr ⟨hu₀D, hu₀NotC⟩⟩
                    let u := (D \ insert topVertex B).max' hne
                    have hu_sdiff := Finset.max'_mem (D \ insert topVertex B) hne
                    have hlt : toColex (insert topVertex B) < toColex D := by
                      rw [Finset.Colex.lt_iff_exists_filter_lt]
                      refine ⟨u, hu_sdiff, ?_⟩
                      ext z
                      simp only [Finset.mem_filter]
                      refine and_congr_left fun hz ↦ ?_
                      have hz_not : z ∉ D \ insert topVertex B := fun hmem ↦
                        not_lt_of_ge (Finset.le_max' (D \ insert topVertex B) z hmem) hz
                      rw [Finset.mem_sdiff, not_and_or, not_not] at hz_not
                      constructor
                      · intro hzC
                        have hu₀_le : u₀ ≤ u := Finset.le_max' (D \ insert topVertex B) u₀
                          (Finset.mem_sdiff.mpr ⟨hu₀D, hu₀NotC⟩)
                        have hu_lt_z : u.1 < z.1 := Fin.lt_def.mp hz
                        have hu₀_le_u : u₀.1 ≤ u.1 := Fin.le_def.mp hu₀_le
                        rcases Finset.mem_insert.mp hzC with rfl | hzB
                        · dsimp only [topVertex] at hu_lt_z; omega
                        · have := (Finset.mem_filter.mp ((hℬ₁_prop B hB).1 hzB)).2
                          omega
                      · intro hzD
                        exact hz_not.resolve_left (not_not.mpr hzD)
                    exact not_lt_of_ge hDC.le hlt
                  have htop_mem_D : topVertex ∈ D := by
                    obtain ⟨u, huD, huNot⟩ := Finset.not_subset.mp hD_sub
                    have hum : m ≤ u.1 := by
                      simp only [S_m, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at huNot
                      exact huNot
                    have hum' : u.1 ≤ m := hD_max_le u huD
                    have heq : u = topVertex := Fin.ext (by dsimp only [topVertex]; omega)
                    rwa [← heq]
                  let B' : Finset (Fin N) := D.erase topVertex
                  have hB'_card : #B' = r := by
                    rw [Finset.card_erase_of_mem htop_mem_D, hD_card]
                    omega
                  have hB'_colex : toColex B' ≤ toColex B := by
                    rw [Finset.Colex.lt_iff_exists_filter_lt] at hDC
                    rcases hDC with ⟨k, hkSdiff, hz⟩
                    obtain ⟨hkC, hkD⟩ := Finset.mem_sdiff.mp hkSdiff
                    have hkne : k ≠ topVertex := fun h ↦ hkD (h ▸ htop_mem_D)
                    have hkB : k ∈ B := (Finset.mem_insert.mp hkC).resolve_left hkne
                    have hkB' : k ∉ B' := fun h ↦ hkD (Finset.mem_of_mem_erase h)
                    rw [le_iff_eq_or_lt]
                    right
                    rw [Finset.Colex.lt_iff_exists_filter_lt]
                    refine ⟨k, Finset.mem_sdiff.mpr ⟨hkB, hkB'⟩, ?_⟩
                    ext z
                    simp only [B', Finset.mem_filter, Finset.mem_erase]
                    refine and_congr_left fun hzk ↦ ?_
                    have hz_iff : z ∈ insert topVertex B ↔ z ∈ D := by
                      have hmem := Finset.ext_iff.mp hz z
                      simpa only [Finset.mem_filter, hzk, and_true] using hmem.symm
                    constructor
                    · intro hzB'
                      exact (Finset.mem_insert.mp (hz_iff.mpr hzB'.2)).resolve_left hzB'.1
                    · intro hzB
                      have hzne : z ≠ topVertex := fun h ↦ htop_notMem (h ▸ (hℬ₁_prop B hB).1 hzB)
                      exact ⟨hzne, hz_iff.mp (Finset.mem_insert_of_mem hzB)⟩
                  have hB'_mem : B' ∈ ℬ₁ := by
                    rcases eq_or_lt_of_le hB'_colex with heq | hlt
                    · rwa [toColex_inj.mp heq]
                    · exact hℬ₁_init.2 hB ⟨hlt, hB'_card⟩
                  exact Finset.mem_image.mpr ⟨B', hB'_mem, Finset.insert_erase htop_mem_D⟩
          have hkk_C := Finset.kruskal_katona h𝒜'_sized h𝒞_card.le h𝒞_init
          have hshad_C : m.choose r + #(∂ ℬ₁) ≤ #(∂ 𝒞) := by
            have hsub1 : S_m.powersetCard r ⊆ ∂ 𝒞 := by
              intro B hB
              obtain ⟨hB_sub, hB_card⟩ := Finset.mem_powersetCard.mp hB
              have hB_lt : #B < #S_m := by rw [hB_card, hSm_card]; omega
              obtain ⟨u, huSm, huNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hB_lt
              refine Finset.mem_shadow_iff.mpr ⟨insert u B,
                Finset.mem_union_left _ (Finset.mem_powersetCard.mpr
                  ⟨Finset.insert_subset huSm hB_sub,
                    by rw [Finset.card_insert_of_notMem huNot, hB_card]⟩),
                u, Finset.mem_insert_self u B, Finset.erase_insert huNot⟩
            have hsub2 : (∂ ℬ₁).image (insert topVertex) ⊆ ∂ 𝒞 := by
              intro s hs
              rcases Finset.mem_image.mp hs with ⟨C', hC', rfl⟩
              rcases Finset.mem_shadow_iff.mp hC' with ⟨B, hB, a, haB, rfl⟩
              have hnot_B : topVertex ∉ B := fun h ↦ htop_notMem ((hℬ₁_prop B hB).1 h)
              have hne_a : a ≠ topVertex := fun h ↦ hnot_B (h ▸ haB)
              refine Finset.mem_shadow_iff.mpr ⟨insert topVertex B,
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨B, hB, rfl⟩),
                a, Finset.mem_insert_of_mem haB, ?_⟩
              rw [Finset.erase_insert_of_ne hne_a.symm]
            have hdisj_sh : Disjoint (S_m.powersetCard r) ((∂ ℬ₁).image (insert topVertex)) := by
              rw [Finset.disjoint_left]
              intro s hs1 hs2
              rcases Finset.mem_image.mp hs2 with ⟨C', _, rfl⟩
              exact htop_notMem ((Finset.mem_powersetCard.mp hs1).1 (Finset.mem_insert_self _ _))
            have hunion_sub : S_m.powersetCard r ∪ (∂ ℬ₁).image (insert topVertex) ⊆ ∂ 𝒞 :=
              Finset.union_subset hsub1 hsub2
            have hcard_u := Finset.card_le_card hunion_sub
            rw [Finset.card_union_of_disjoint hdisj_sh, Finset.card_powersetCard, hSm_card,
              Finset.card_image_of_injOn] at hcard_u
            · exact hcard_u
            · intro C₁ hC₁ C₂ hC₂ hEq
              rcases Finset.mem_shadow_iff.mp hC₁ with ⟨B₁, hB₁, a₁, _, rfl⟩
              rcases Finset.mem_shadow_iff.mp hC₂ with ⟨B₂, hB₂, a₂, _, rfl⟩
              have h1 : topVertex ∉ B₁.erase a₁ := fun h ↦
                htop_notMem ((hℬ₁_prop B₁ hB₁).1 (Finset.mem_of_mem_erase h))
              have h2 : topVertex ∉ B₂.erase a₂ := fun h ↦
                htop_notMem ((hℬ₁_prop B₂ hB₂).1 (Finset.mem_of_mem_erase h))
              calc B₁.erase a₁ = (insert topVertex (B₁.erase a₁)).erase topVertex :=
                    (Finset.erase_insert h1).symm
                _ = (insert topVertex (B₂.erase a₂)).erase topVertex := by rw [hEq]
                _ = B₂.erase a₂ := Finset.erase_insert h2
          obtain ⟨y, hy, hyeq⟩ := exists_realChoose_eq hr1 hR_pos
          have hℬ₁_sized : (ℬ₁ : Set (Finset (Fin N))).Sized r := fun B hB ↦ (hℬ₁_prop B hB).2
          have hih := ih hr1 ℬ₁ hℬ₁_sized hy (by rw [hyeq, hℬ₁_card])
          have hrel_y : realChoose x₀ (r + 1) - realChoose (m : ℝ) (r + 1) = realChoose y r := by
            rw [hyeq, realChoose_natCast, hx₀_eq]
            have hR_cast : (R : ℝ) = (#𝒜 : ℝ) - (m.choose (r + 1) : ℝ) :=
              Nat.cast_sub hm_choose_lt_nat.le
            linarith
          have hstep := realChoose_step_ineq hr1 (by exact_mod_cast hmx_nat)
            hmx hxm1.le hy hrel_y
          have hshad_eq : #(∂ 𝒜') = #(∂ 𝒜) := by
            symm
            refine Finset.card_bij (fun (s : Finset (Fin n)) _ ↦ s.map emb) ?_
              (fun _ _ _ _ h ↦ Finset.map_injective emb h) ?_
            · intro s hs
              rcases Finset.mem_shadow_iff.mp hs with ⟨t, ht, a, hat, rfl⟩
              refine Finset.mem_shadow_iff.mpr ⟨t.map emb,
                Finset.mem_map.mpr ⟨t, ht, rfl⟩, emb a, Finset.mem_map_of_mem emb hat, ?_⟩
              rw [Finset.map_erase]
            · intro s' hs'
              rcases Finset.mem_shadow_iff.mp hs' with ⟨t', ht', a', ha't', rfl⟩
              rcases Finset.mem_map.mp ht' with ⟨t, ht, rfl⟩
              rcases Finset.mem_map.mp ha't' with ⟨a, hat, rfl⟩
              refine ⟨t.erase a, Finset.mem_shadow_iff.mpr ⟨t, ht, a, hat, rfl⟩, ?_⟩
              simp only [Function.Embedding.coeFn_mk]
              rw [Finset.map_erase]
          simp only [Nat.add_sub_cancel]
          have hcomb : (m.choose r : ℝ) + (#(∂ ℬ₁) : ℝ) ≤ (#(∂ 𝒜) : ℝ) := by
            rw [← hshad_eq]
            have h1 : m.choose r + #(∂ ℬ₁) ≤ #(∂ 𝒞) := hshad_C
            have h2 : #(∂ 𝒞) ≤ #(∂ 𝒜') := hkk_C
            exact_mod_cast le_trans h1 h2
          rw [realChoose_natCast] at hstep
          linarith

/-- **Lovász's real-parameter Kruskal–Katona theorem (iterated `ℓ`-shadow)**: for any `0 ≤ ℓ ≤ k`
and `k`-uniform hypergraph `G` on `V` with `#G.edges = e ≥ 1` and `realChoose x k = e` (`x ≥ k`),
the number of `ℓ`-subsets of `V` covered by at least one edge of `G` is at least
`realChoose x ℓ`. -/
theorem lovasz_kruskal_katona_real {k ℓ : ℕ} (hℓk : ℓ ≤ k) {V : Type*} [Finite V] [DecidableEq V]
    (G : UniformHypergraph k V) {x : ℝ} (hx : (k : ℝ) ≤ x)
    (hcard : realChoose x k ≤ (#G.edges : ℝ)) :
    realChoose x ℓ ≤ (#(G.edges.biUnion (fun e ↦ e.powersetCard ℓ)) : ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  let eqV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let 𝒜 : Finset (Finset (Fin (Fintype.card V))) :=
    G.edges.map ⟨Finset.map eqV.toEmbedding, Finset.map_injective eqV.toEmbedding⟩
  have h𝒜_sized : (𝒜 : Set (Finset (Fin (Fintype.card V)))).Sized k := by
    intro s hs
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hs) with ⟨e, he, rfl⟩
    simp [G.edge_card e he]
  have h𝒜_card : realChoose x k ≤ (#𝒜 : ℝ) := by simpa [𝒜] using hcard
  have hiter_sized : ∀ j ≤ k, ((∂^[j] 𝒜 : Finset (Finset (Fin (Fintype.card V)))) :
      Set (Finset (Fin (Fintype.card V)))).Sized (k - j) := by
    intro j hj
    induction j with
    | zero => simpa using h𝒜_sized
    | succ j ih =>
      intro s hs
      rw [Function.iterate_succ_apply'] at hs
      rcases Finset.mem_shadow_iff.mp hs with ⟨t, ht, a, hat, rfl⟩
      rw [Finset.card_erase_of_mem hat, ih (by omega) ht]
      omega
  have hiter : ∀ j ≤ k, realChoose x (k - j) ≤ (#(∂^[j] 𝒜) : ℝ) := by
    intro j hj
    induction j with
    | zero => simpa using h𝒜_card
    | succ j ih =>
      have hk_sub : 1 ≤ k - j := by omega
      have hx_sub : ((k - j : ℕ) : ℝ) ≤ x := by
        have : k - j ≤ k := Nat.sub_le k j
        have hcast : ((k - j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      have hshad := kruskal_katona_shadow_real hk_sub (∂^[j] 𝒜)
        (hiter_sized j (by omega)) hx_sub (ih (by omega))
      rw [Function.iterate_succ_apply', Nat.sub_succ]
      exact hshad
  have h_ell := hiter (k - ℓ) (Nat.sub_le k ℓ)
  rw [Nat.sub_sub_self hℓk] at h_ell
  have hcard_shad : #(∂^[k - ℓ] 𝒜) = #(G.edges.biUnion (fun e ↦ e.powersetCard ℓ)) := by
    refine Finset.card_bij (fun s _ ↦ s.map eqV.symm.toEmbedding) ?_
      (fun _ _ _ _ h ↦ Finset.map_injective eqV.symm.toEmbedding h) ?_
    · intro s hs
      rw [Finset.mem_shadow_iterate_iff_exists_sdiff] at hs
      rcases hs with ⟨t, ht, hst, hdiff⟩
      rcases Finset.mem_map.mp ht with ⟨e, he, rfl⟩
      have hsub_e : s.map eqV.symm.toEmbedding ⊆ e := by
        intro v hv
        rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
        rcases Finset.mem_map.mp (hst hu) with ⟨w, hw, hEq⟩
        simpa [← hEq] using hw
      have hcard_s : #(s.map eqV.symm.toEmbedding) = ℓ := by
        rw [Finset.card_map]
        simp only [Function.Embedding.coeFn_mk] at hst hdiff
        have hcard_le_e : #s ≤ #(e.map eqV.toEmbedding) := Finset.card_le_card hst
        have ht_card : #(e.map eqV.toEmbedding) = k := by simp [G.edge_card e he]
        rw [Finset.card_sdiff_of_subset hst, ht_card] at hdiff
        rw [ht_card] at hcard_le_e
        omega
      exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_powersetCard.mpr ⟨hsub_e, hcard_s⟩⟩
    · intro L hL
      rcases Finset.mem_biUnion.mp hL with ⟨e, he, hLe⟩
      obtain ⟨hsub, hcardL⟩ := Finset.mem_powersetCard.mp hLe
      refine ⟨L.map eqV.toEmbedding, ?_, by ext v; simp⟩
      rw [Finset.mem_shadow_iterate_iff_exists_sdiff]
      refine ⟨e.map eqV.toEmbedding, Finset.mem_map.mpr ⟨e, he, rfl⟩,
        Finset.map_subset_map.mpr hsub, ?_⟩
      rw [Finset.card_sdiff_of_subset (Finset.map_subset_map.mpr hsub), Finset.card_map,
        Finset.card_map, G.edge_card e he, hcardL]
  rw [hcard_shad] at h_ell
  exact h_ell

/-- **Lemma 2 (`lm:KK` in Pikhurko, `arXiv:2302.08123`)**: Let `0 ≤ ℓ < k` be integers and `γ ≥ 0`
be a real number. If a `k`-uniform hypergraph `G` on `m` vertices with `e > 0` edges satisfies
`δ_ℓ^+(G) ≥ γ m^{k - ℓ} / (k - ℓ)!`, then `e ≥ γ^{k / (k - ℓ)} m^k / k!`. -/
theorem lemma_kk {k ℓ : ℕ} (hℓk : ℓ < k) {γ : ℝ} (hγ : 0 ≤ γ) {V : Type*} [Fintype V]
    (G : UniformHypergraph k V) (he_pos : 0 < #G.edges)
    (hdeg : γ * (Fintype.card V : ℝ) ^ (k - ℓ) / ((k - ℓ).factorial : ℝ) ≤
      (minPosCodegree ℓ G : ℝ)) :
    γ ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) * (Fintype.card V : ℝ) ^ k / (k.factorial : ℝ) ≤
      (#G.edges : ℝ) := by
  classical
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · have hexp_ne : (k : ℝ) / ((k - ℓ : ℕ) : ℝ) ≠ 0 := by
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have hkl_ne : ((k - ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k - ℓ ≠ 0 by omega)
      exact div_ne_zero hk_ne hkl_ne
    rw [Real.zero_rpow hexp_ne, zero_mul, zero_div]
    positivity
  · have hk_pos : 1 ≤ k := by omega
    obtain ⟨x, hx, hxeq⟩ := exists_realChoose_eq hk_pos he_pos
    let covered := G.edges.biUnion (fun e ↦ e.powersetCard ℓ)
    have hlam_ge : realChoose x ℓ ≤ (#covered : ℝ) :=
      lovasz_kruskal_katona_real hℓk.le G hx (le_of_eq hxeq)
    -- Double-count pairs `(K, L)` with `K ∈ G.edges`, `L ⊆ K`, `#L = ℓ`
    have hdouble :
        ∑ L ∈ covered, subDegree G L = #G.edges * k.choose ℓ := by
      have h1 : ∑ L ∈ covered, subDegree G L =
          ∑ L ∈ covered, ∑ K ∈ G.edges, if L ⊆ K then 1 else 0 := by
        refine Finset.sum_congr rfl fun L _ ↦ ?_
        rw [subDegree_def, Finset.card_filter]
      have h2 : ∀ K ∈ G.edges, (∑ L ∈ covered, if L ⊆ K then 1 else 0) = k.choose ℓ := by
        intro K hK
        rw [← Finset.card_filter]
        have heq : covered.filter (· ⊆ K) = K.powersetCard ℓ := by
          ext L
          simp only [covered, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨e, he, hLe, hLcard⟩, hLK⟩ ↦ ⟨hLK, hLcard⟩,
            fun ⟨hLK, hLcard⟩ ↦ ⟨⟨K, hK, hLK, hLcard⟩, hLK⟩⟩
        rw [heq, Finset.card_powersetCard, G.edge_card K hK]
      rw [h1, Finset.sum_comm, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
    have hsum_ge : #covered * minPosCodegree ℓ G ≤ #G.edges * k.choose ℓ := by
      rw [← hdouble]
      calc #covered * minPosCodegree ℓ G
          = ∑ _L ∈ covered, minPosCodegree ℓ G := by simp
        _ ≤ ∑ L ∈ covered, subDegree G L := by
          refine Finset.sum_le_sum fun L hL ↦ ?_
          rcases Finset.mem_biUnion.mp hL with ⟨e, he, hLe⟩
          obtain ⟨hsub, hcardL⟩ := Finset.mem_powersetCard.mp hLe
          have hpos : 0 < subDegree G L := by
            rw [subDegree_def]
            exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hsub⟩⟩
          exact minPosCodegree_le_subDegree hcardL hpos
    have hxl_pos : 0 < realChoose x ℓ :=
      realChoose_pos (by
        have hle : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hℓk.le
        linarith)
    have hcomb_real :
        realChoose x ℓ * (γ * (Fintype.card V : ℝ) ^ (k - ℓ) / ((k - ℓ).factorial : ℝ)) ≤
          realChoose x k * (k.choose ℓ : ℝ) := by
      have hcast : ((#covered : ℝ)) * (minPosCodegree ℓ G : ℝ) ≤
          (#G.edges : ℝ) * (k.choose ℓ : ℝ) := by exact_mod_cast hsum_ge
      rw [← hxeq] at hcast
      calc realChoose x ℓ * (γ * (Fintype.card V : ℝ) ^ (k - ℓ) / ((k - ℓ).factorial : ℝ))
          ≤ (#covered : ℝ) * (minPosCodegree ℓ G : ℝ) :=
            mul_le_mul hlam_ge hdeg (by positivity) (by positivity)
        _ ≤ realChoose x k * (k.choose ℓ : ℝ) := hcast
    -- Cancel common positive factors to get `γ * m^(k - ℓ) ≤ ∏_{i=ℓ}^{k-1} (x - i)`
    have hsplit_prod :
        (∏ i ∈ Finset.range k, (x - (i : ℝ))) =
          (∏ i ∈ Finset.range ℓ, (x - (i : ℝ))) *
            (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) := by
      have huni : Finset.range ℓ ∪ Finset.Ico ℓ k = Finset.range k := by
        ext i; simp; omega
      have hdisj : Disjoint (Finset.range ℓ) (Finset.Ico ℓ k) :=
        Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by simp at hi1 hi2; omega
      rw [← huni, Finset.prod_union hdisj]
    have hchoose_fac :
        (k.choose ℓ : ℝ) * (ℓ.factorial : ℝ) * ((k - ℓ).factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hℓk.le
    have htail_ge :
        γ * (Fintype.card V : ℝ) ^ (k - ℓ) ≤ ∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ)) := by
      have h1 :
          (∏ i ∈ Finset.range ℓ, (x - (i : ℝ))) / (ℓ.factorial : ℝ) *
            (γ * (Fintype.card V : ℝ) ^ (k - ℓ) / ((k - ℓ).factorial : ℝ)) ≤
          ((∏ i ∈ Finset.range ℓ, (x - (i : ℝ))) *
            (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ)))) / (k.factorial : ℝ) * (k.choose ℓ : ℝ) := by
        simpa only [realChoose_def, hsplit_prod] using hcomb_real
      have h2 :
          ((∏ i ∈ Finset.range ℓ, (x - (i : ℝ))) *
            (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ)))) / (k.factorial : ℝ) * (k.choose ℓ : ℝ) =
          (∏ i ∈ Finset.range ℓ, (x - (i : ℝ))) / (ℓ.factorial : ℝ) *
            ((∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) / ((k - ℓ).factorial : ℝ)) := by
        rw [← hchoose_fac]
        have hf1 : (ℓ.factorial : ℝ) ≠ 0 := by positivity
        have hf2 : ((k - ℓ).factorial : ℝ) ≠ 0 := by positivity
        have hkcl_ne : (k.choose ℓ : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hℓk.le).ne'
        field_simp [hf1, hf2, hkcl_ne]
      rw [h2] at h1
      have h3 := le_of_mul_le_mul_left h1 hxl_pos
      have hf2_pos : (0 : ℝ) < ((k - ℓ).factorial : ℝ) := by positivity
      exact (div_le_div_iff_of_pos_right hf2_pos).mp h3
    -- Power inequality: `(∏_{i=ℓ}^{k-1} (x - i))^k ≤ (∏_{i=0}^{k-1} (x - i))^(k - ℓ)`
    have hpow_ineq :
        (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) ^ k ≤
          (∏ i ∈ Finset.range k, (x - (i : ℝ))) ^ (k - ℓ) := by
      rw [hsplit_prod, mul_pow]
      have hk_split : k = ℓ + (k - ℓ) := (Nat.add_sub_of_le hℓk.le).symm
      have hpow_l :
          (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) ^ k =
            (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) ^ ℓ *
              (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) ^ (k - ℓ) := by
        calc (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) ^ k
            = (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) ^ (ℓ + (k - ℓ)) := by rw [← hk_split]
          _ = (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) ^ ℓ *
                (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) ^ (k - ℓ) := pow_add _ _ _
      rw [hpow_l]
      have htail_nn : 0 ≤ ∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ)) := by
        refine Finset.prod_nonneg fun i hi ↦ ?_
        have : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hi).2.le
        linarith
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg htail_nn _)
      -- Compare `∏_{i=ℓ}^{k-1} (x - i)^ℓ` with `∏_{j=0}^{ℓ-1} (x - j)^(k - ℓ)`
      have hxl1 : 0 ≤ x - (ℓ : ℝ) + 1 := by
        have : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hℓk.le
        linarith
      have hA :
          (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) ^ ℓ ≤ (x - (ℓ : ℝ) + 1) ^ ((k - ℓ) * ℓ) := by
        calc (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) ^ ℓ
            ≤ (∏ _i ∈ Finset.Ico ℓ k, (x - (ℓ : ℝ) + 1)) ^ ℓ := by
              refine pow_le_pow_left₀ htail_nn (prod_le_prod_nonneg _
                (fun i hi ↦ by
                  have : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hi).2.le
                  linarith)
                (fun i hi ↦ by
                  have h2 : (ℓ : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hi).1
                  linarith)) ℓ
          _ = ((x - (ℓ : ℝ) + 1) ^ (k - ℓ)) ^ ℓ := by
              rw [Finset.prod_const, Nat.card_Ico]
          _ = (x - (ℓ : ℝ) + 1) ^ ((k - ℓ) * ℓ) := (pow_mul _ _ _).symm
      have hB :
          (x - (ℓ : ℝ) + 1) ^ (ℓ * (k - ℓ)) ≤ (∏ j ∈ Finset.range ℓ, (x - (j : ℝ))) ^ (k - ℓ) := by
        calc (x - (ℓ : ℝ) + 1) ^ (ℓ * (k - ℓ))
            = ((x - (ℓ : ℝ) + 1) ^ ℓ) ^ (k - ℓ) := pow_mul _ _ _
          _ = (∏ _j ∈ Finset.range ℓ, (x - (ℓ : ℝ) + 1)) ^ (k - ℓ) := by
              rw [Finset.prod_const, Finset.card_range]
          _ ≤ (∏ j ∈ Finset.range ℓ, (x - (j : ℝ))) ^ (k - ℓ) := by
              refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ hxl1)
                (prod_le_prod_nonneg (Finset.range ℓ)
                  (f := fun _ ↦ x - (ℓ : ℝ) + 1) (g := fun j ↦ x - (j : ℝ))
                  (fun _ _ ↦ hxl1)
                  (fun j hj ↦ by
                    have hle : j + 1 ≤ ℓ := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
                    have hcast : (j : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hle
                    linarith)) (k - ℓ)
      rw [Nat.mul_comm (k - ℓ) ℓ] at hA
      exact hA.trans hB
    have hV_pos : 0 < Fintype.card V := by
      rcases Finset.card_pos.mp he_pos with ⟨e, he⟩
      have hek : #e = k := G.edge_card e he
      have hle : #e ≤ Fintype.card V := Finset.card_le_univ e
      omega
    have hV_real_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV_pos
    have h_rpow :
        γ ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) * (Fintype.card V : ℝ) ^ k ≤
          ∏ i ∈ Finset.range k, (x - (i : ℝ)) := by
      have hkl_pos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < k - ℓ by omega)
      have hstep1 :
          (γ * (Fintype.card V : ℝ) ^ (k - ℓ)) ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) ≤
            (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) htail_ge (by positivity)
      have hstep2 :
          ((∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ))) ^ (k - ℓ) =
            (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) ^ k := by
        have htail_nn : 0 ≤ ∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ)) := by
          refine Finset.prod_nonneg fun i hi ↦ ?_
          have : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hi).2.le
          linarith
        rw [← Real.rpow_natCast, ← Real.rpow_mul htail_nn,
          div_mul_cancel₀ _ hkl_pos.ne', Real.rpow_natCast]
      have hprod_pos : 0 < ∏ i ∈ Finset.range k, (x - (i : ℝ)) := by
        refine Finset.prod_pos fun i hi ↦ ?_
        have hle : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
        have hcast : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hle
        linarith
      have hstep3 :
          (∏ i ∈ Finset.Ico ℓ k, (x - (i : ℝ))) ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) ≤
            ∏ i ∈ Finset.range k, (x - (i : ℝ)) := by
        refine le_of_pow_le_pow_left₀ (show k - ℓ ≠ 0 by omega) hprod_pos.le ?_
        rw [hstep2]
        exact hpow_ineq
      have hmul_rpow :
          (γ * (Fintype.card V : ℝ) ^ (k - ℓ)) ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) =
            γ ^ ((k : ℝ) / ((k - ℓ : ℕ) : ℝ)) * (Fintype.card V : ℝ) ^ k := by
        rw [Real.mul_rpow hγ (by positivity), ← Real.rpow_natCast (Fintype.card V : ℝ) (k - ℓ),
          ← Real.rpow_mul hV_real_pos.le, mul_div_cancel₀ _ hkl_pos.ne', Real.rpow_natCast]
      rw [← hmul_rpow]
      exact hstep1.trans hstep3
    rw [← hxeq, realChoose_def]
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr h_rpow

end Papers.arxiv_2302_08123
