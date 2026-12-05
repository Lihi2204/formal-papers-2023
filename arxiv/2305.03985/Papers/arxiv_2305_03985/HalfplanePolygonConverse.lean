module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.HalfplanePolygon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1 (Part b): Fact 3.4, Well-Behaved Polygons, and Regular-to-Polygon Converse

This module completes the polygon characterization of Section 3.1 (`main.tex:585-611`):

* `HCompatiblePolygon.fact_consecutive_edges` (**Fact 3.4**, `main.tex:592-608`).
* `IsWellBehaved` and `isWellBehaved_iff_valid`.
* `exists_hCompatiblePolygon_of_isRegular`: every regular family `R ⊆ H` arises from an
  `H`-compatible convex polygon whose vertices are pairwise boundary-line intersections of `R`
  and whose interior point is the centroid of its first three vertices.
-/

public section

namespace Papers.arxiv_2305_03985

namespace HCompatiblePolygon

variable {H : Finset Halfplane} (Γ : HCompatiblePolygon H)

/-- **Fact 3.4 (`main.tex:592-608`)**: If `t` edges of an `H`-compatible convex polygon `Γ` have
their halfplanes simultaneously containing a point in `S'`, then `t` *consecutive* edges of `Γ`
also have their halfplanes simultaneously containing a point in `S'`. -/
theorem fact_consecutive_edges (S' : Finset (Point 2)) {t : ℕ}
    (I : Finset (Fin Γ.r)) (hIcard : I.card = t)
    (hinter : (hpInter (fsetImage Γ.edgeHp I) ∩ (S' : Set (Point 2))).Nonempty) :
    ∃ start : Fin Γ.r,
      (hpInter (fsetImage (fun j : Fin t ↦
        Γ.edgeHp ⟨(start.1 + j.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩) Finset.univ) ∩
        (S' : Set (Point 2))).Nonempty := by
  classical
  obtain ⟨q, hqInter, hqS'⟩ := hinter
  rcases eq_or_ne t 0 with rfl | ht0
  · refine ⟨⟨0, Γ.r_pos⟩, q, ?_, hqS'⟩
    simp [mem_hpInter_iff]
  · have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr ht0) with rfl | ht2
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hIcard
      subst hi₀
      refine ⟨i₀, q, ?_, hqS'⟩
      rw [mem_hpInter_iff]
      intro K hK
      obtain ⟨j, _, rfl⟩ := mem_fsetImage.mp hK
      have hj0 : j.1 = 0 := by omega
      have hidx : (⟨(i₀.1 + j.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) = i₀ := by
        apply Fin.ext; simp only [hj0, add_zero, Nat.mod_eq_of_lt i₀.2]
      rw [hidx]
      exact mem_hpInter_iff.mp hqInter (Γ.edgeHp i₀) (mem_fsetImage.mpr ⟨i₀, by simp, rfl⟩)
    · -- `2 ≤ t`, and `t < Γ.r` because `hpInter Γ.hpSet = ∅`.
      let R := fsetImage Γ.edgeHp I
      have hRsub : R ⊆ Γ.hpSet := by
        intro K hK
        obtain ⟨i, _, rfl⟩ := mem_fsetImage.mp hK
        exact mem_fsetImage.mpr ⟨i, Finset.mem_univ i, rfl⟩
      have hRirr : IsIrreducible R := isIrreducible_subset hRsub Γ.isIrreducible_hpSet
      have hRnot : hpUnion R ≠ Set.univ := fun hu ↦
        Γ.hpUnion_ne_univ (Set.eq_univ_of_subset (hpUnion_mono hRsub) hu)
      obtain ⟨L, hLnd, hLfin, hLangBnd, hLangInc⟩ := fact_2propR_ii hRirr hRnot ⟨q, hqInter⟩
      have hRcard : R.card = t := by
        dsimp only [R]
        rw [fsetImage_eq_image, Finset.card_image_of_injective I Γ.edgeHp_injective, hIcard]
      have hLlen : L.length = t := by
        rw [← card_toFset_of_nodup hLnd, hLfin, hRcard]
      have hL0mem : L[0]'(by omega) ∈ R := hLfin ▸ mem_toFset.mpr (List.getElem_mem (by omega))
      have hLlmem : L[t - 1]'(by omega) ∈ R := hLfin ▸ mem_toFset.mpr (List.getElem_mem (by omega))
      obtain ⟨iStart, _, heqStart⟩ := mem_fsetImage.mp hL0mem
      obtain ⟨iEnd, _, heqEnd⟩ := mem_fsetImage.mp hLlmem
      let mEnd : ℕ := (iEnd.1 + Γ.r - iStart.1) % Γ.r
      have hmEnd_lt : mEnd < Γ.r := Nat.mod_lt _ Γ.r_pos
      have hidx_of : ∀ i : Fin Γ.r,
          (⟨(iStart.1 + (i.1 + Γ.r - iStart.1) % Γ.r) % Γ.r,
            Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) = i :=
        fun i ↦ Fin.ext (cyc_add_sub_mod Γ.r_pos iStart i)
      have hidx_end : (⟨(iStart.1 + mEnd) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) = iEnd :=
        hidx_of iEnd
      have hlast_bnd := hLangBnd ⟨t - 1, by omega⟩ (by change 0 < t - 1; omega)
      have hcum_end_pos : 0 < Γ.cumHpAngle iStart mEnd := by
        rw [← Γ.hpAngle_eq_cumHpAngle iStart hmEnd_lt, hidx_end, heqStart, heqEnd]
        exact hlast_bnd.1
      have hcum_end_lt : Γ.cumHpAngle iStart mEnd < Real.pi := by
        rw [← Γ.hpAngle_eq_cumHpAngle iStart hmEnd_lt, hidx_end, heqStart, heqEnd]
        exact hlast_bnd.2
      have hmEnd_pos : 0 < mEnd := by
        by_contra h0
        have h0' : mEnd = 0 := by omega
        rw [h0', cumHpAngle_zero] at hcum_end_pos
        linarith
      -- Every `i ∈ I` has offset `(i - iStart) mod r ≤ mEnd`, forcing `t ≤ mEnd + 1`.
      have hoff_le : ∀ i ∈ I, (i.1 + Γ.r - iStart.1) % Γ.r ≤ mEnd := by
        intro i hiI
        let mi := (i.1 + Γ.r - iStart.1) % Γ.r
        have hmi_lt : mi < Γ.r := Nat.mod_lt _ Γ.r_pos
        have hmemL : Γ.edgeHp i ∈ L := mem_toFset.mp (hLfin.symm ▸ mem_fsetImage.mpr ⟨i, hiI, rfl⟩)
        obtain ⟨k, hklen, hLk⟩ := List.getElem_of_mem hmemL
        have hang_le : hpAngle (Γ.edgeHp iStart) (Γ.edgeHp i) ≤
            hpAngle (Γ.edgeHp iStart) (Γ.edgeHp iEnd) := by
          rw [heqStart, heqEnd, ← hLk]
          by_cases hk0 : k = 0
          · subst hk0
            have h0 : hpAngle (L[0]'(by omega)) (L[0]'(by omega)) = 0 :=
              cwAngle_self (L[0]'(by omega)).normal_ne_zero
            rw [h0]; exact hlast_bnd.1.le
          · by_cases hkl : k = t - 1
            · subst hkl; exact le_rfl
            · exact (hLangInc ⟨k, hklen⟩ ⟨t - 1, by omega⟩
                (by change 0 < k; omega) (by change k < t - 1; omega)).le
        have hcum_le : Γ.cumHpAngle iStart mi ≤ Γ.cumHpAngle iStart mEnd := by
          rw [← Γ.hpAngle_eq_cumHpAngle iStart hmi_lt, ← Γ.hpAngle_eq_cumHpAngle iStart hmEnd_lt,
            hidx_of i, hidx_end]
          exact hang_le
        by_contra hgt
        push Not at hgt
        have := Γ.cumHpAngle_strictMono iStart hgt
        linarith
      have ht_le_arc : t ≤ mEnd + 1 := by
        let off : Fin Γ.r → ℕ := fun i ↦ (i.1 + Γ.r - iStart.1) % Γ.r
        have hinj : Set.InjOn off (I : Set (Fin Γ.r)) := by
          intro i₁ _ i₂ _ heq
          have h1 := hidx_of i₁
          have h2 := hidx_of i₂
          dsimp only [off] at heq
          rw [← h1, ← h2, heq]
        have hsub : I.image off ⊆ Finset.range (mEnd + 1) := by
          intro x hx
          obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (by dsimp only [off]; have := hoff_le i hiI; omega)
        have h1 : t = (I.image off).card := by
          rw [Finset.card_image_of_injOn hinj, hIcard]
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_range] at h2
        omega
      -- Apply Fact 3.2(ii) to the clockwise arc `E` from `iStart` to `iEnd`.
      let E : Fin (mEnd + 1) → Halfplane :=
        fun s ↦ Γ.edgeHp ⟨(iStart.1 + s.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩
      have hE0 : E ⟨0, by omega⟩ = Γ.edgeHp iStart := by
        dsimp only [E]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt iStart.2]
      have hEl : E ⟨mEnd, by omega⟩ = Γ.edgeHp iEnd := by
        dsimp only [E]; rw [hidx_end]
      have hEsub : fsetImage E Finset.univ ⊆ Γ.hpSet := by
        intro K hK
        obtain ⟨s, _, rfl⟩ := mem_fsetImage.mp hK
        exact mem_fsetImage.mpr ⟨⟨(iStart.1 + s.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩,
          Finset.mem_univ _, rfl⟩
      have hEirr : IsIrreducible (fsetImage E Finset.univ) :=
        isIrreducible_subset hEsub Γ.isIrreducible_hpSet
      have hEinc : ∀ a b : Fin (mEnd + 1), 0 < a.1 → a.1 < b.1 →
          0 < hpAngle (E ⟨0, by omega⟩) (E a) ∧
          hpAngle (E ⟨0, by omega⟩) (E a) < hpAngle (E ⟨0, by omega⟩) (E b) := by
        intro a b ha hab
        rw [hE0]
        dsimp only [E]
        rw [Γ.hpAngle_eq_cumHpAngle iStart (by omega), Γ.hpAngle_eq_cumHpAngle iStart (by omega)]
        have h0 := Γ.cumHpAngle_strictMono iStart ha
        rw [cumHpAngle_zero] at h0
        exact ⟨h0, Γ.cumHpAngle_strictMono iStart hab⟩
      have hElast : hpAngle (E ⟨0, by omega⟩) (E ⟨mEnd + 1 - 1, by omega⟩) ≤ Real.pi := by
        have hidx_l : (⟨mEnd + 1 - 1, by omega⟩ : Fin (mEnd + 1)) = ⟨mEnd, by omega⟩ := by
          apply Fin.ext; simp
        rw [hE0, hidx_l, hEl]
        have h1 : hpAngle (Γ.edgeHp iStart) (Γ.edgeHp iEnd) = Γ.cumHpAngle iStart mEnd := by
          rw [← Γ.hpAngle_eq_cumHpAngle iStart hmEnd_lt, hidx_end]
        linarith
      have hEinter := fact_2propH_ii (t := mEnd + 1) (by omega) E hEinc hElast hEirr
      have hqE : q ∈ hpInter (fsetImage E Finset.univ) := by
        rw [hEinter]
        have hidx_l : (⟨mEnd + 1 - 1, by omega⟩ : Fin (mEnd + 1)) = ⟨mEnd, by omega⟩ := by
          apply Fin.ext; simp
        rw [hE0, hidx_l, hEl]
        exact ⟨mem_hpInter_iff.mp hqInter _ (heqStart ▸ hL0mem),
               mem_hpInter_iff.mp hqInter _ (heqEnd ▸ hLlmem)⟩
      refine ⟨iStart, q, ?_, hqS'⟩
      rw [mem_hpInter_iff]
      intro K hK
      obtain ⟨j, _, rfl⟩ := mem_fsetImage.mp hK
      exact mem_hpInter_iff.mp hqE _ (mem_fsetImage.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)

end HCompatiblePolygon

/-- An `H`-compatible convex polygon `Γ` is *well-behaved* for `(S, S', k)` if no point of `S`
lies in its open interior and no `k + 1` consecutive edge halfplanes contain a common point in
`S'` (`main.tex:610-611`). -/
@[expose] def IsWellBehaved {H : Finset Halfplane} (S S' : Finset (Point 2)) (k : ℕ)
    (Γ : HCompatiblePolygon H) : Prop :=
  (∀ p ∈ S, p ∉ Γ.interior) ∧
  (∀ start : Fin Γ.r,
    (hpInter (fsetImage (fun j : Fin (k + 1) ↦
      Γ.edgeHp ⟨(start.1 + j.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩) Finset.univ) ∩
      (S' : Set (Point 2))) = ∅)

/-- Equivalence between well-behaved `H`-compatible convex polygons and valid solutions with
membership `≤ k` (`main.tex:586-611`). -/
theorem isWellBehaved_iff_valid {H : Finset Halfplane} (S S' : Finset (Point 2)) (k : ℕ)
    (Γ : HCompatiblePolygon H) :
    IsWellBehaved S S' k Γ ↔ IsSetCover S Γ.hpSet ∧ memb S' Γ.hpSet ≤ k := by
  classical
  constructor
  · rintro ⟨hnoInt, hconsec⟩
    refine ⟨(Γ.isSetCover_iff_no_interior S).mpr hnoInt, ?_⟩
    rw [memb_le_iff]
    intro p hp
    by_contra hgt
    push Not at hgt
    let Ip : Finset (Fin Γ.r) := Finset.univ.filter fun i ↦ p ∈ Γ.edgeHp i
    have hcard_eq : Ip.card = pointMemb p Γ.hpSet := by
      rw [pointMemb_eq_card_filter]
      have himg : Ip.image Γ.edgeHp = Γ.hpSet.filter (fun K ↦ p ∈ K) := by
        ext K
        simp only [Finset.mem_image, Finset.mem_filter, Ip, Finset.mem_univ, true_and,
          HCompatiblePolygon.mem_hpSet_iff]
        constructor
        · rintro ⟨i, hpK, rfl⟩; exact ⟨⟨i, rfl⟩, hpK⟩
        · rintro ⟨⟨i, rfl⟩, hpK⟩; exact ⟨i, hpK, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ Γ.edgeHp_injective]
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (s := Ip) (n := k + 1) (by omega)
    have hne : (hpInter (fsetImage Γ.edgeHp I) ∩ (S' : Set (Point 2))).Nonempty := by
      refine ⟨p, ?_, hp⟩
      rw [mem_hpInter_iff]
      intro K hK
      obtain ⟨i, hiI, rfl⟩ := mem_fsetImage.mp hK
      exact (Finset.mem_filter.mp (hIsub hiI)).2
    obtain ⟨start, hstart⟩ := Γ.fact_consecutive_edges S' I hIcard hne
    rw [hconsec start] at hstart
    exact Set.not_nonempty_empty hstart
  · rintro ⟨hcov, hmemb⟩
    refine ⟨(Γ.isSetCover_iff_no_interior S).mp hcov, fun start ↦ ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p ⟨hpI, hpS'⟩
    by_cases hkr : k + 1 ≤ Γ.r
    · let E : Finset (Fin Γ.r) := Finset.univ.image
        fun j : Fin (k + 1) ↦ (⟨(start.1 + j.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r)
      have hinj : Function.Injective
          (fun j : Fin (k + 1) ↦ (⟨(start.1 + j.1) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r)) := by
        intro j₁ j₂ hEq
        have hval := congrArg Fin.val hEq
        dsimp only at hval
        apply Fin.ext
        have h1 := j₁.2; have h2 := j₂.2; have hs := start.2
        have hmod : ∀ j : Fin (k + 1),
            (start.1 + j.1) % Γ.r =
              if start.1 + j.1 < Γ.r then start.1 + j.1 else start.1 + j.1 - Γ.r := fun j ↦ by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod j₁, hmod j₂] at hval
        split_ifs at hval <;> omega
      have hEcard : E.card = k + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hsub : E.image Γ.edgeHp ⊆ Γ.hpSet.filter (fun K ↦ p ∈ K) := by
        intro K hK
        obtain ⟨i, hiE, rfl⟩ := Finset.mem_image.mp hK
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hiE
        refine Finset.mem_filter.mpr ⟨mem_fsetImage.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
        exact mem_hpInter_iff.mp hpI _ (mem_fsetImage.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      have hle1 : k + 1 ≤ pointMemb p Γ.hpSet := by
        rw [pointMemb_eq_card_filter]
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Γ.edgeHp_injective, hEcard] at h1
        exact h1
      have hle2 : pointMemb p Γ.hpSet ≤ k := (pointMemb_le_memb hpS').trans hmemb
      omega
    · -- `Γ.r ≤ k`, so `k + 1` consecutive edges wrap around and cover all edges of `Γ`.
      have hfull : p ∈ hpInter Γ.hpSet := by
        rw [mem_hpInter_iff]
        intro K hK
        obtain ⟨i, _, rfl⟩ := mem_fsetImage.mp hK
        let off : ℕ := (i.1 + Γ.r - start.1) % Γ.r
        have hoff : off < k + 1 := lt_of_lt_of_le (Nat.mod_lt _ Γ.r_pos) (by omega)
        have hidx : (⟨(start.1 + off) % Γ.r, Nat.mod_lt _ Γ.r_pos⟩ : Fin Γ.r) = i :=
          Fin.ext (cyc_add_sub_mod Γ.r_pos start i)
        rw [← hidx]
        exact mem_hpInter_iff.mp hpI _
          (mem_fsetImage.mpr ⟨⟨off, hoff⟩, Finset.mem_univ _, rfl⟩)
      rw [isRegular_hpInter_empty Γ.isRegular_hpSet] at hfull
      exact hfull

/-! ### Converse: Every Regular Family Induces an `H`-Compatible Convex Polygon -/

/-- Step 0–1 for `exists_hCompatiblePolygon_of_isRegular`: sorting a regular family by
normal ray angle produces a nodup list `L` of length `≥ 3` with strictly increasing ray
angles, total consecutive angle sum `2π`, and every consecutive angle in `(0, π)`. -/
private theorem regular_sorted_angles {R : Finset Halfplane} (hreg : IsRegular R) :
    ∃ (L : List Halfplane) (hr3 : 3 ≤ L.length),
      let hrpos : 0 < L.length := by omega
      L.Nodup ∧
      toFset L = R ∧
      (∀ (a b : Fin L.length), a.1 < b.1 → rayAngle L[a].normal < rayAngle L[b].normal) ∧
      (∑ i : Fin L.length, hpAngle L[i] L[cycNext hrpos i] = 2 * Real.pi) ∧
      (∀ i : Fin L.length, 0 < hpAngle L[i] L[cycNext hrpos i]) ∧
      (∀ i : Fin L.length, hpAngle L[i] L[cycNext hrpos i] < Real.pi) ∧
      (∀ i : Fin L.length, det2 L[i].normal L[cycNext hrpos i].normal < 0) := by
  classical
  have hcard3 : 3 ≤ R.card := isRegular_card_ge_three hreg
  let key : Halfplane → ℝ := fun K ↦ rayAngle K.normal
  obtain ⟨L, hperm, hsorted⟩ :
      ∃ L : List Halfplane, L.Perm R.toList ∧ L.Pairwise (fun K J ↦ key K ≤ key J) :=
    ⟨(timeSortByKey key R.toList).ret, timeSortByKey_perm key R.toList,
     timeSortByKey_sorted key R.toList⟩
  have hnd : L.Nodup := hperm.nodup_iff.mpr R.nodup_toList
  have hfin : toFset L = R := by
    ext K; simp only [mem_toFset, hperm.mem_iff, Finset.mem_toList]
  have hlen : L.length = R.card := by rw [← card_toFset_of_nodup hnd, hfin]
  have hr3 : 3 ≤ L.length := by omega
  have hrpos : 0 < L.length := by omega
  have hmemR : ∀ k : Fin L.length, L[k] ∈ R := fun k ↦ by
    have hk := List.getElem_mem k.2; rw [← mem_toFset, hfin] at hk; exact hk
  have he1 : mkPt2 1 0 ≠ 0 := fun h ↦ by
    have := congrArg (fun p : Point 2 ↦ p 0) h; simp at this
  have hlt_key : ∀ (a b : Fin L.length), a.1 < b.1 → key L[a] < key L[b] := by
    intro a b hab
    have hle : key L[a] ≤ key L[b] := List.pairwise_iff_getElem.mp hsorted a.1 b.1 a.2 b.2 hab
    by_contra hnotlt
    have heq : key L[a] = key L[b] := le_antisymm hle (le_of_not_gt hnotlt)
    have hne : L[a] ≠ L[b] := fun h ↦ by
      have := (List.nodup_iff_injective_getElem.mp hnd) h; omega
    have hang0 : hpAngle L[a] L[b] = 0 :=
      cwAngle_eq_zero_of_cwAngle_eq he1 L[a].normal_ne_zero L[b].normal_ne_zero heq
    rcases hp_subset_or_subset_of_hpAngle_zero hang0 with hsub | hsub
    · refine hreg.1 L[a] (hmemR a) ((isRedundant_iff_subset (hmemR a)).mpr fun x hx ↦ ?_)
      rw [fsetErase_eq_erase]
      exact mem_hpUnion_iff.mpr ⟨L[b], Finset.mem_erase.mpr ⟨hne.symm, hmemR b⟩, hsub hx⟩
    · refine hreg.1 L[b] (hmemR b) ((isRedundant_iff_subset (hmemR b)).mpr fun x hx ↦ ?_)
      rw [fsetErase_eq_erase]
      exact mem_hpUnion_iff.mpr ⟨L[a], Finset.mem_erase.mpr ⟨hne, hmemR a⟩, hsub hx⟩
  have hhp_sum : ∑ i : Fin L.length, hpAngle L[i] L[cycNext hrpos i] = 2 * Real.pi := by
    have hterm : ∀ i : Fin L.length,
        hpAngle L[i] L[cycNext hrpos i] =
          key L[cycNext hrpos i] - key L[i] +
            if i.1 + 1 = L.length then 2 * Real.pi else 0 := by
      intro i
      simp only [hpAngle_eq_cwAngle, cwAngle_eq_rayAngle_sub_add_windBit L[i].normal_ne_zero
        L[cycNext hrpos i].normal_ne_zero, key]
      by_cases hlast : i.1 + 1 = L.length
      · have hnx0 : cycNext hrpos i = ⟨0, hrpos⟩ := by
          apply Fin.ext; simp [cycNext_val, hlast]
        let i0 : Fin L.length := ⟨0, hrpos⟩
        simp only [hlast, ↓reduceIte, hnx0]
        have hlt0 : rayAngle L[i0].normal < rayAngle L[i].normal :=
          hlt_key i0 i (by change 0 < i.1; omega)
        rw [windBit_eq_one_of_lt hlt0]; simp
      · have hnx_gt : i.1 < (cycNext hrpos i).1 := by
          simp only [cycNext_val, Nat.mod_eq_of_lt (show i.1 + 1 < L.length by omega)]; omega
        simp only [hlast, ↓reduceIte]
        have hlt_nx : rayAngle L[i].normal < rayAngle L[cycNext hrpos i].normal :=
          hlt_key i (cycNext hrpos i) hnx_gt
        rw [windBit_eq_zero_of_le hlt_nx.le]; simp
    calc ∑ i : Fin L.length, hpAngle L[i] L[cycNext hrpos i]
        = ∑ i : Fin L.length, ((key L[cycNext hrpos i] - key L[i]) +
            if i.1 + 1 = L.length then 2 * Real.pi else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (∑ i : Fin L.length, key L[cycNext hrpos i] - ∑ i : Fin L.length, key L[i]) +
          ∑ i : Fin L.length, (if i.1 + 1 = L.length then 2 * Real.pi else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 0 + 2 * Real.pi := by
          have htele : ∑ i : Fin L.length, key L[cycNext hrpos i] = ∑ i : Fin L.length, key L[i] :=
            Fintype.sum_equiv (cycNextEquiv hrpos) _ _ fun _ ↦ rfl
          have hlast_eq : ∑ i : Fin L.length, (if i.1 + 1 = L.length then 2 * Real.pi else 0) =
              2 * Real.pi := by
            let ilast : Fin L.length := ⟨L.length - 1, by omega⟩
            have hconv : ∑ i : Fin L.length, (if i.1 + 1 = L.length then 2 * Real.pi else 0) =
                ∑ i : Fin L.length, (if i = ilast then 2 * Real.pi else 0) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hiff : (i.1 + 1 = L.length) ↔ i = ilast := by
                simp only [Fin.ext_iff, ilast]; omega
              simp only [hiff]
            rw [hconv, Finset.sum_ite_eq']
            simp
          rw [htele, sub_self, hlast_eq]
      _ = 2 * Real.pi := zero_add _
  have hhp_pos : ∀ i : Fin L.length, 0 < hpAngle L[i] L[cycNext hrpos i] := by
    intro i
    simp only [hpAngle_eq_cwAngle, cwAngle_eq_rayAngle_sub_add_windBit L[i].normal_ne_zero
      L[cycNext hrpos i].normal_ne_zero]
    by_cases hlast : i.1 + 1 = L.length
    · let i0 : Fin L.length := ⟨0, hrpos⟩
      have hnx0 : cycNext hrpos i = i0 := by apply Fin.ext; simp [cycNext_val, hlast, i0]
      simp only [hnx0]
      have hlt0 := hlt_key i0 i (by change 0 < i.1; omega)
      rw [windBit_eq_one_of_lt hlt0]
      have h1 : 0 ≤ rayAngle L[i0].normal := cwAngle_nonneg (mkPt2 1 0) _
      have h2 : rayAngle L[i].normal < 2 * Real.pi := cwAngle_lt_two_pi (mkPt2 1 0) _
      push_cast; linarith
    · have hnx_gt : i.1 < (cycNext hrpos i).1 := by
        simp only [cycNext_val, Nat.mod_eq_of_lt (show i.1 + 1 < L.length by omega)]; omega
      have hlt_nx := hlt_key i (cycNext hrpos i) hnx_gt
      rw [windBit_eq_zero_of_le hlt_nx.le]
      dsimp only [key] at hlt_nx; push_cast; linarith
  have hhp_lt_pi : ∀ i : Fin L.length, hpAngle L[i] L[cycNext hrpos i] < Real.pi := by
    intro i
    by_contra hge
    push Not at hge
    have hrem_le : hpAngle L[cycNext hrpos i] L[i] ≤ Real.pi := by
      have hsym := cwAngle_symm_add L[i].normal_ne_zero L[cycNext hrpos i].normal_ne_zero
        (hhp_pos i).ne'
      simp only [hpAngle_eq_cwAngle] at hge ⊢; linarith
    have hall_le : ∀ j : Fin L.length,
        hpAngle L[cycNext hrpos i] L[j] ≤ hpAngle L[cycNext hrpos i] L[i] := by
      intro j
      have h1 := cwAngle_eq_rayAngle_sub_add_windBit L[cycNext hrpos i].normal_ne_zero
        L[j].normal_ne_zero
      have h2 := cwAngle_eq_rayAngle_sub_add_windBit L[cycNext hrpos i].normal_ne_zero
        L[i].normal_ne_zero
      simp only [hpAngle_eq_cwAngle, h1, h2]
      by_cases hlast : i.1 + 1 = L.length
      · let i0 : Fin L.length := ⟨0, hrpos⟩
        have hnx0 : cycNext hrpos i = i0 := by apply Fin.ext; simp [cycNext_val, hlast, i0]
        simp only [hnx0]
        have h0j : rayAngle L[i0].normal ≤ rayAngle L[j].normal := by
          rcases eq_or_lt_of_le (Nat.zero_le j.1) with h0 | hpos
          · have : j = i0 := Fin.ext h0.symm; simp only [this, le_refl]
          · exact (hlt_key i0 j hpos).le
        have hji : rayAngle L[j].normal ≤ rayAngle L[i].normal := by
          rcases eq_or_lt_of_le (show j.1 ≤ i.1 by omega) with heq | hlt
          · have : j = i := Fin.ext heq; simp only [this, le_refl]
          · exact (hlt_key j i hlt).le
        have h0i : rayAngle L[i0].normal ≤ rayAngle L[i].normal := h0j.trans hji
        rw [windBit_eq_zero_of_le h0j, windBit_eq_zero_of_le h0i]
        simp only [Nat.cast_zero, mul_zero, add_zero]
        linarith
      · have hnx_val : (cycNext hrpos i).1 = i.1 + 1 := by
          simp [cycNext_val, Nat.mod_eq_of_lt (show i.1 + 1 < L.length by omega)]
        have hni : rayAngle L[i].normal < rayAngle L[cycNext hrpos i].normal :=
          hlt_key i (cycNext hrpos i) (by omega)
        rw [windBit_eq_one_of_lt hni]
        by_cases hjle : j.1 ≤ i.1
        · have hji : rayAngle L[j].normal ≤ rayAngle L[i].normal := by
            rcases eq_or_lt_of_le hjle with heq | hlt
            · simp only [Fin.ext heq, le_refl]
            · exact (hlt_key j i hlt).le
          have hjn : rayAngle L[j].normal < rayAngle L[cycNext hrpos i].normal :=
            lt_of_le_of_lt hji hni
          rw [windBit_eq_one_of_lt hjn]; push_cast; linarith
        · have hnj : rayAngle L[cycNext hrpos i].normal ≤ rayAngle L[j].normal := by
            rcases eq_or_lt_of_le (show (cycNext hrpos i).1 ≤ j.1 by omega) with heq | hlt
            · have : cycNext hrpos i = j := Fin.ext heq; simp only [this, le_refl]
            · exact (hlt_key (cycNext hrpos i) j hlt).le
          rw [windBit_eq_zero_of_le hnj]
          have hjb : rayAngle L[j].normal < 2 * Real.pi := cwAngle_lt_two_pi (mkPt2 1 0) _
          have hi0 : 0 ≤ rayAngle L[i].normal := cwAngle_nonneg (mkPt2 1 0) _
          push_cast; linarith
    rcases eq_or_lt_of_le hrem_le with heqpi | hltpi
    · have hv_ne : L[cycNext hrpos i].tangent ≠ 0 := by
        intro h0
        have ha : L[cycNext hrpos i].a = 0 := by
          have := congrArg (fun u : Point 2 ↦ u 1) h0; simpa [Halfplane.tangent_eq_mkPt2] using this
        have hb : L[cycNext hrpos i].b = 0 := by
          have := congrArg (fun u : Point 2 ↦ u 0) h0; simpa [Halfplane.tangent_eq_mkPt2] using this
        have hns := L[cycNext hrpos i].norm_sq; rw [ha, hb] at hns; norm_num at hns
      refine not_isBounded_of_recession_dir hreg.2.1 hv_ne (fun K hKR ↦ ?_) hreg.2.2
      obtain ⟨j, hjlen, rfl⟩ := List.getElem_of_mem (mem_toFset.mp (hfin.symm ▸ hKR))
      let jf : Fin L.length := ⟨j, hjlen⟩
      have hle : cwAngle L[cycNext hrpos i].normal L[j].normal ≤ Real.pi := by
        have h := hall_le jf; rw [heqpi] at h; exact h
      have hdet_le : det2 L[cycNext hrpos i].normal L[j].normal ≤ 0 := by
        by_contra hpos; push Not at hpos
        have hgt := (cwAngle_gt_pi_iff L[cycNext hrpos i].normal_ne_zero
          L[j].normal_ne_zero).mpr hpos
        linarith
      have hdot : dot2 L[j].normal L[cycNext hrpos i].tangent =
          det2 L[cycNext hrpos i].normal L[j].normal := by
        simp only [dot2_eq_coords, det2_eq_coords, Halfplane.normal_eq_mkPt2,
          Halfplane.tangent_eq_mkPt2, mkPt2_zero, mkPt2_one]; ring
      linarith
    · let ni := L[cycNext hrpos i]
      let hi := L[i]
      have hv_ne : -(ni.normal + hi.normal) ≠ 0 := by
        intro h0
        have hadd : ni.normal + hi.normal = 0 := neg_eq_zero.mp h0
        have ha : hi.a = -ni.a := by
          have := congrArg (fun u : Point 2 ↦ u 0) hadd
          simp only [PiLp.add_apply, PiLp.zero_apply, Halfplane.normal_eq_mkPt2, mkPt2_zero] at this
          linarith
        have hb : hi.b = -ni.b := by
          have := congrArg (fun u : Point 2 ↦ u 1) hadd
          simp only [PiLp.add_apply, PiLp.zero_apply, Halfplane.normal_eq_mkPt2, mkPt2_one] at this
          linarith
        have hpi := (hpAngle_eq_pi_iff_normal_neg ni hi).mpr ⟨ha, hb⟩
        linarith
      refine not_isBounded_of_recession_dir hreg.2.1 hv_ne (fun K hKR ↦ ?_) hreg.2.2
      obtain ⟨j, hjlen, rfl⟩ := List.getElem_of_mem (mem_toFset.mp (hfin.symm ▸ hKR))
      let jf : Fin L.length := ⟨j, hjlen⟩
      have hcs : -1 ≤ dot2 ni.normal hi.normal := by
        simp only [dot2_eq_coords, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
        nlinarith [ni.norm_sq, hi.norm_sq, sq_nonneg (ni.a + hi.a), sq_nonneg (ni.b + hi.b)]
      have hdot_nx : dot2 ni.normal (-(ni.normal + hi.normal)) ≤ 0 := by
        simp only [dot2_eq_coords, PiLp.neg_apply, PiLp.add_apply, Halfplane.normal_eq_mkPt2,
          mkPt2_zero, mkPt2_one] at hcs ⊢
        nlinarith [ni.norm_sq]
      have hdot_i : dot2 hi.normal (-(ni.normal + hi.normal)) ≤ 0 := by
        simp only [dot2_eq_coords, PiLp.neg_apply, PiLp.add_apply, Halfplane.normal_eq_mkPt2,
          mkPt2_zero, mkPt2_one] at hcs ⊢
        nlinarith [hi.norm_sq]
      by_cases hj1 : jf = cycNext hrpos i
      · have : L[j] = ni := congrArg (fun k : Fin L.length ↦ L[k]) hj1
        rw [this]; exact hdot_nx
      by_cases hj2 : jf = i
      · have : L[j] = hi := congrArg (fun k : Fin L.length ↦ L[k]) hj2
        rw [this]; exact hdot_i
      have hpos_j : 0 < hpAngle ni L[j] := by
        have hnn := cwAngle_nonneg ni.normal L[j].normal
        refine lt_of_le_of_ne hnn fun h0 ↦ ?_
        have hne_lj : ni ≠ L[j] := fun heq ↦
          hj1 ((List.nodup_iff_injective_getElem.mp hnd) heq).symm
        rcases hp_subset_or_subset_of_hpAngle_zero h0.symm with hsub | hsub
        · refine hreg.1 ni (hmemR _) ((isRedundant_iff_subset (hmemR _)).mpr fun x hx ↦ ?_)
          rw [fsetErase_eq_erase]
          exact mem_hpUnion_iff.mpr ⟨L[j], Finset.mem_erase.mpr ⟨hne_lj.symm, hmemR jf⟩, hsub hx⟩
        · refine hreg.1 L[j] (hmemR jf) ((isRedundant_iff_subset (hmemR jf)).mpr fun x hx ↦ ?_)
          rw [fsetErase_eq_erase]
          exact mem_hpUnion_iff.mpr ⟨ni, Finset.mem_erase.mpr ⟨hne_lj, hmemR _⟩, hsub hx⟩
      have hlt_j : hpAngle ni L[j] < hpAngle ni hi := by
        refine lt_of_le_of_ne (hall_le jf) fun heq ↦ ?_
        have h0 := cwAngle_eq_zero_of_cwAngle_eq ni.normal_ne_zero L[j].normal_ne_zero
          hi.normal_ne_zero heq
        have hne_ji : L[j] ≠ hi := fun h ↦ hj2 ((List.nodup_iff_injective_getElem.mp hnd) h)
        rcases hp_subset_or_subset_of_hpAngle_zero h0 with hsub | hsub
        · refine hreg.1 L[j] (hmemR jf) ((isRedundant_iff_subset (hmemR jf)).mpr fun x hx ↦ ?_)
          rw [fsetErase_eq_erase]
          exact mem_hpUnion_iff.mpr ⟨hi, Finset.mem_erase.mpr ⟨hne_ji.symm, hmemR i⟩, hsub hx⟩
        · refine hreg.1 hi (hmemR i) ((isRedundant_iff_subset (hmemR i)).mpr fun x hx ↦ ?_)
          rw [fsetErase_eq_erase]
          exact mem_hpUnion_iff.mpr ⟨L[j], Finset.mem_erase.mpr ⟨hne_ji, hmemR jf⟩, hsub hx⟩
      obtain ⟨α, β, hα, hβ, hcomb⟩ := pos_comb_of_cwAngle_between
        ni.normal_ne_zero L[j].normal_ne_zero hi.normal_ne_zero hpos_j hlt_j hltpi
      rw [hcomb]
      have hlin : dot2 (α • ni.normal + β • hi.normal) (-(ni.normal + hi.normal)) =
          α * dot2 ni.normal (-(ni.normal + hi.normal)) +
          β * dot2 hi.normal (-(ni.normal + hi.normal)) := by
        simp only [dot2_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hlin]; nlinarith
  have hturn : ∀ i : Fin L.length, det2 L[i].normal L[cycNext hrpos i].normal < 0 := fun i ↦
    (cwAngle_pos_and_lt_pi_iff L[i].normal_ne_zero L[cycNext hrpos i].normal_ne_zero).mp
      ⟨hhp_pos i, hhp_lt_pi i⟩
  exact ⟨L, hr3, hnd, hfin, hlt_key, hhp_sum, hhp_pos, hhp_lt_pi, hturn⟩

/-- Step 2 for `exists_hCompatiblePolygon_of_isRegular`: each consecutive intersection vertex
`verts i = hpIntersect L[prev i] L[i]` lies strictly outside every non-incident halfplane `L[j]`. -/
private theorem regular_vertex_separation {R : Finset Halfplane} (hreg : IsRegular R)
    {L : List Halfplane} (hr3 : 3 ≤ L.length) (hnd : L.Nodup) (hfin : toFset L = R)
    (hlt_key : ∀ (a b : Fin L.length), a.1 < b.1 → rayAngle L[a].normal < rayAngle L[b].normal)
    (hhp_pos : ∀ i : Fin L.length, 0 < hpAngle L[i] L[cycNext (by omega : 0 < L.length) i])
    (hhp_lt_pi : ∀ i : Fin L.length, hpAngle L[i] L[cycNext (by omega : 0 < L.length) i] < Real.pi)
    (hturn : ∀ i : Fin L.length,
      det2 L[i].normal L[cycNext (by omega : 0 < L.length) i].normal < 0)
    (j i : Fin L.length)
    (hj1 : j ≠ cycPrev (by omega : 0 < L.length) i) (hj2 : j ≠ i) :
    L[j].eval (hpIntersect L[cycPrev (by omega : 0 < L.length) i] L[i]) < 0 := by
  classical
  have hrpos : 0 < L.length := by omega
  have hmemR : ∀ k : Fin L.length, L[k] ∈ R := fun k ↦ by
    have hk := List.getElem_mem k.2; rw [← mem_toFset, hfin] at hk; exact hk
  let verts : Fin L.length → Point 2 := fun k ↦ hpIntersect L[cycPrev hrpos k] L[k]
  have heval_left : ∀ k : Fin L.length, L[k].eval (verts k) = 0 := fun k ↦ by
    have hdet : det2 L[cycPrev hrpos k].normal L[k].normal < 0 := by
      simpa only [cycNext_prev] using hturn (cycPrev hrpos k)
    exact hpIntersect_eval₂ hdet.ne
  have heval_right : ∀ k : Fin L.length, L[k].eval (verts (cycNext hrpos k)) = 0 := fun k ↦ by
    dsimp only [verts]
    simp only [cycPrev_next]
    exact hpIntersect_eval₁ (hturn k).ne
  change L[j].eval (verts i) < 0
  by_contra hge
  push Not at hge
  let R3 : Finset Halfplane := toFset [L[cycPrev hrpos i], L[i], L[j]]
  have hR3sub : R3 ⊆ R := by
    intro K hK
    simp only [R3, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl | rfl <;> exact hmemR _
  have hR3irr : IsIrreducible R3 := isIrreducible_subset hR3sub hreg.1
  have hR3not : hpUnion R3 ≠ Set.univ := fun hu ↦
    hreg.2.1 (Set.eq_univ_of_subset (hpUnion_mono hR3sub) hu)
  have hv_in : verts i ∈ hpInter R3 := by
    rw [mem_hpInter_iff]
    intro K hK
    simp only [R3, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl | rfl
    · rw [Halfplane.mem_iff_eval]
      have h : L[cycPrev hrpos i].eval (verts i) = 0 := by
        simpa only [cycNext_prev] using heval_right (cycPrev hrpos i)
      linarith
    · rw [Halfplane.mem_iff_eval, heval_left i]
    · exact hge
  obtain ⟨L3, hL3nd, hL3fin, hL3bnd, hL3inc⟩ := fact_2propR_ii hR3irr hR3not ⟨verts i, hv_in⟩
  have hne_pi : cycPrev hrpos i ≠ i := by
    intro h0
    have h1 : det2 L[cycPrev hrpos i].normal L[i].normal < 0 := by
      simpa only [cycNext_prev] using hturn (cycPrev hrpos i)
    simp only [h0, det2_self] at h1
    linarith
  have hR3card : R3.card = 3 := by
    have hnd3 : [L[cycPrev hrpos i], L[i], L[j]].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨fun h ↦ hne_pi ((List.nodup_iff_injective_getElem.mp hnd) h),
               fun h ↦ hj1 ((List.nodup_iff_injective_getElem.mp hnd) h).symm⟩,
              fun h ↦ hj2 ((List.nodup_iff_injective_getElem.mp hnd) h).symm⟩
    rw [card_toFset_of_nodup hnd3]; rfl
  have hL3len : L3.length = 3 := by rw [← card_toFset_of_nodup hL3nd, hL3fin, hR3card]
  have hL3inj : ∀ {a b : ℕ} (ha : a < L3.length) (hb : b < L3.length), L3[a] = L3[b] → a = b :=
    fun {a b} ha hb h ↦ by
      have := (List.nodup_iff_injective_getElem.mp hL3nd)
        (show (fun k : Fin L3.length ↦ L3[k]) ⟨a, ha⟩ = (fun k : Fin L3.length ↦ L3[k]) ⟨b, hb⟩
          from h)
      exact congrArg Fin.val this
  have h0ne1 : L3[0]'(by omega) ≠ L3[1]'(by omega) := fun h ↦ by
    have := hL3inj (by omega) (by omega) h; omega
  have h2ne1 : L3[2]'(by omega) ≠ L3[1]'(by omega) := fun h ↦ by
    have := hL3inj (by omega) (by omega) h; omega
  have h0ne2 : L3[0]'(by omega) ≠ L3[2]'(by omega) := fun h ↦ by
    have := hL3inj (by omega) (by omega) h; omega
  have hnot_mid_j : L3[1]'(by omega) ≠ L[j] := by
    intro hmid
    have h0mem : L3[0]'(by omega) ∈ R3 :=
      hL3fin ▸ mem_toFset.mpr (List.getElem_mem (l := L3) (n := 0) (by omega))
    have h2mem : L3[2]'(by omega) ∈ R3 :=
      hL3fin ▸ mem_toFset.mpr (List.getElem_mem (l := L3) (n := 2) (by omega))
    simp only [R3, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at h0mem h2mem
    have h0ne1' : L3[0]'(by omega) ≠ L[j] := hmid ▸ h0ne1
    have h2ne1' : L3[2]'(by omega) ≠ L[j] := hmid ▸ h2ne1
    have hpair : (L3[0]'(by omega) = L[cycPrev hrpos i] ∧ L3[2]'(by omega) = L[i]) ∨
                 (L3[0]'(by omega) = L[i] ∧ L3[2]'(by omega) = L[cycPrev hrpos i]) := by
      rcases h0mem with h0 | h0 | h0
      · rcases h2mem with h2 | h2 | h2
        · exact (h0ne2 (h0.trans h2.symm)).elim
        · exact Or.inl ⟨h0, h2⟩
        · exact (h2ne1' h2).elim
      · rcases h2mem with h2 | h2 | h2
        · exact Or.inr ⟨h0, h2⟩
        · exact (h0ne2 (h0.trans h2.symm)).elim
        · exact (h2ne1' h2).elim
      · exact (h0ne1' h0).elim
    rcases hpair with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · have hlt_ang : hpAngle L[cycPrev hrpos i] L[j] < hpAngle L[cycPrev hrpos i] L[i] := by
        rw [← h0, ← hmid, ← h2]
        exact hL3inc ⟨1, by omega⟩ ⟨2, by omega⟩ Nat.zero_lt_one Nat.one_lt_two
      have h1 := cwAngle_eq_rayAngle_sub_add_windBit L[cycPrev hrpos i].normal_ne_zero
        L[j].normal_ne_zero
      have h2' := cwAngle_eq_rayAngle_sub_add_windBit L[cycPrev hrpos i].normal_ne_zero
        L[i].normal_ne_zero
      simp only [hpAngle_eq_cwAngle, h1, h2'] at hlt_ang
      by_cases hi0 : i.1 = 0
      · let ilast : Fin L.length := ⟨L.length - 1, by omega⟩
        let i0 : Fin L.length := ⟨0, hrpos⟩
        have hprev_last : cycPrev hrpos i = ilast := by
          apply Fin.ext
          simp [cycPrev_val, hi0, ilast, Nat.mod_eq_of_lt (show L.length - 1 < L.length by omega)]
        have hj_gt0 : i0.1 < j.1 := by
          change 0 < j.1; by_contra h; exact hj2 (Fin.ext (by omega))
        have hj_lt : j.1 < ilast.1 := by
          change j.1 < L.length - 1
          by_contra h
          exact hj1 (by rw [hprev_last]; exact Fin.ext (by change j.1 = L.length - 1; omega))
        have hlt1 := hlt_key i0 j hj_gt0
        have hlt2 := hlt_key j ilast hj_lt
        have hi_eq : i = i0 := Fin.ext hi0
        simp only [hprev_last] at hlt_ang
        simp only [hi_eq] at hlt_ang
        rw [windBit_eq_one_of_lt hlt2, windBit_eq_one_of_lt (lt_trans hlt1 hlt2)] at hlt_ang
        linarith
      · have hprev_val : (cycPrev hrpos i).1 = i.1 - 1 := by
          simp only [cycPrev_val]
          rw [show i.1 + L.length - 1 = (i.1 - 1) + L.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hpi_lt : rayAngle L[cycPrev hrpos i].normal < rayAngle L[i].normal :=
          hlt_key (cycPrev hrpos i) i (by omega)
        rw [windBit_eq_zero_of_le hpi_lt.le] at hlt_ang
        by_cases hjlt : j.1 < (cycPrev hrpos i).1
        · have hjp : rayAngle L[j].normal < rayAngle L[cycPrev hrpos i].normal := hlt_key j _ hjlt
          rw [windBit_eq_one_of_lt hjp] at hlt_ang
          have h1' : rayAngle L[i].normal < 2 * Real.pi := cwAngle_lt_two_pi (mkPt2 1 0) _
          have h2'' : 0 ≤ rayAngle L[j].normal := cwAngle_nonneg (mkPt2 1 0) _
          push_cast at hlt_ang; linarith
        · have hjgt : i.1 < j.1 := by
            have hne1 : j.1 ≠ (cycPrev hrpos i).1 := fun h ↦ hj1 (Fin.ext h)
            have hne2 : j.1 ≠ i.1 := fun h ↦ hj2 (Fin.ext h)
            omega
          have hij := hlt_key i j hjgt
          rw [windBit_eq_zero_of_le (lt_trans hpi_lt hij).le] at hlt_ang
          linarith
    · have hlt_pi2 : hpAngle L[i] L[cycPrev hrpos i] < Real.pi := by
        rw [← h0, ← h2]
        exact (hL3bnd ⟨2, by omega⟩ Nat.zero_lt_two).2
      have hlt_pi1 : hpAngle L[cycPrev hrpos i] L[i] < Real.pi := by
        simpa only [cycNext_prev] using hhp_lt_pi (cycPrev hrpos i)
      have hpos1 : 0 < hpAngle L[cycPrev hrpos i] L[i] := by
        simpa only [cycNext_prev] using hhp_pos (cycPrev hrpos i)
      have hsym := cwAngle_symm_add L[cycPrev hrpos i].normal_ne_zero L[i].normal_ne_zero hpos1.ne'
      simp only [hpAngle_eq_cwAngle] at hlt_pi1 hlt_pi2; linarith
  have hmid_eval0 : (L3[1]'(by omega)).eval (verts i) = 0 := by
    have h1mem : L3[1]'(by omega) ∈ R3 :=
      hL3fin ▸ mem_toFset.mpr (List.getElem_mem (l := L3) (n := 1) (by omega))
    simp only [R3, mem_toFset, List.mem_cons, List.not_mem_nil, or_false] at h1mem
    rcases h1mem with h1 | h1 | h1
    · rw [h1]; simpa only [cycNext_prev] using heval_right (cycPrev hrpos i)
    · rw [h1]; exact heval_left i
    · exact (hnot_mid_j h1).elim
  have h0_nn : (0 : ℝ) ≤ (L3[0]'(by omega)).eval (verts i) :=
    Halfplane.mem_iff_eval.mp <| mem_hpInter_iff.mp hv_in _
      (hL3fin ▸ mem_toFset.mpr (List.getElem_mem (l := L3) (n := 0) (by omega)))
  have h2_nn : (0 : ℝ) ≤ (L3[2]'(by omega)).eval (verts i) :=
    Halfplane.mem_iff_eval.mp <| mem_hpInter_iff.mp hv_in _
      (hL3fin ▸ mem_toFset.mpr (List.getElem_mem (l := L3) (n := 2) (by omega)))
  obtain ⟨α, β, hα, hβ, hcomb⟩ := pos_comb_of_cwAngle_between
    (L3[0]'(by omega)).normal_ne_zero (L3[1]'(by omega)).normal_ne_zero
    (L3[2]'(by omega)).normal_ne_zero
    (hL3bnd ⟨1, by omega⟩ Nat.zero_lt_one).1
    (hL3inc ⟨1, by omega⟩ ⟨2, by omega⟩ Nat.zero_lt_one Nat.one_lt_two)
    (hL3bnd ⟨2, by omega⟩ Nat.zero_lt_two).2
  have ha_c : (L3[1]'(by omega)).a = α * (L3[0]'(by omega)).a + β * (L3[2]'(by omega)).a := by
    have := congrArg (fun v : Point 2 ↦ v 0) hcomb; simpa [Halfplane.normal_eq_mkPt2] using this
  have hb_c : (L3[1]'(by omega)).b = α * (L3[0]'(by omega)).b + β * (L3[2]'(by omega)).b := by
    have := congrArg (fun v : Point 2 ↦ v 1) hcomb; simpa [Halfplane.normal_eq_mkPt2] using this
  have hdiff_c : ∀ x : Point 2,
      (L3[1]'(by omega)).eval x -
        (α * (L3[0]'(by omega)).eval x + β * (L3[2]'(by omega)).eval x) =
      (L3[1]'(by omega)).c -
        (α * (L3[0]'(by omega)).c + β * (L3[2]'(by omega)).c) := fun x ↦ by
    simp only [Halfplane.eval_eq_linear, ha_c, hb_c]; ring
  have hc_le : (L3[1]'(by omega)).c ≤ α * (L3[0]'(by omega)).c + β * (L3[2]'(by omega)).c := by
    have hv0 := hdiff_c (verts i)
    rw [hmid_eval0] at hv0
    nlinarith
  have h1R3 : L3[1]'(by omega) ∈ R3 :=
    hL3fin ▸ mem_toFset.mpr (List.getElem_mem (l := L3) (n := 1) (by omega))
  refine hR3irr (L3[1]'(by omega)) h1R3 ((isRedundant_iff_subset h1R3).mpr fun x hx ↦ ?_)
  rw [fsetErase_eq_erase]
  have hx1 : (0 : ℝ) ≤ (L3[1]'(by omega)).eval x := Halfplane.mem_iff_eval.mp hx
  have hpos : (0 : ℝ) ≤ α * (L3[0]'(by omega)).eval x + β * (L3[2]'(by omega)).eval x := by
    linarith [hdiff_c x]
  by_cases hx0 : (0 : ℝ) ≤ (L3[0]'(by omega)).eval x
  · exact mem_hpUnion_iff.mpr ⟨L3[0]'(by omega),
      Finset.mem_erase.mpr
        ⟨h0ne1, hL3fin ▸ mem_toFset.mpr (List.getElem_mem (l := L3) (n := 0) (by omega))⟩,
      Halfplane.mem_iff_eval.mpr hx0⟩
  · have hx2 : (0 : ℝ) ≤ (L3[2]'(by omega)).eval x := by nlinarith
    exact mem_hpUnion_iff.mpr ⟨L3[2]'(by omega),
      Finset.mem_erase.mpr
        ⟨h2ne1, hL3fin ▸ mem_toFset.mpr (List.getElem_mem (l := L3) (n := 2) (by omega))⟩,
      Halfplane.mem_iff_eval.mpr hx2⟩

/-- Step 3–4 for `exists_hCompatiblePolygon_of_isRegular`: the centroid of the first three
vertices lies strictly inside, edges orient positively along `-tangent`, and every sector
`verts i → verts (next i)` winds clockwise around `center`. -/
private theorem regular_centroid_and_edges {L : List Halfplane} (hr3 : 3 ≤ L.length)
    (hturn : ∀ i : Fin L.length,
      det2 L[i].normal L[cycNext (by omega : 0 < L.length) i].normal < 0)
    (heval_sep : ∀ (j i : Fin L.length),
      j ≠ cycPrev (by omega : 0 < L.length) i → j ≠ i →
      L[j].eval (hpIntersect L[cycPrev (by omega : 0 < L.length) i] L[i]) < 0) :
    let hrpos : 0 < L.length := by omega
    let verts : Fin L.length → Point 2 := fun i ↦ hpIntersect L[cycPrev hrpos i] L[i]
    let center : Point 2 :=
      (1 / 3 : ℝ) • verts ⟨0, hrpos⟩ +
      (1 / 3 : ℝ) • verts ⟨1, by omega⟩ +
      (1 / 3 : ℝ) • verts ⟨2, by omega⟩
    (∀ j : Fin L.length, L[j].eval center < 0) ∧
    (∀ i : Fin L.length, L[i].eval (verts i) = 0) ∧
    (∀ i : Fin L.length, L[i].eval (verts (cycNext hrpos i)) = 0) ∧
    (∀ i : Fin L.length,
      ∃ lam : ℝ, 0 < lam ∧ verts (cycNext hrpos i) - verts i = lam • (-L[i].tangent)) ∧
    (∀ i : Fin L.length, det2 (verts i - center) (verts (cycNext hrpos i) - center) < 0) := by
  have hrpos : 0 < L.length := by omega
  let verts : Fin L.length → Point 2 := fun i ↦ hpIntersect L[cycPrev hrpos i] L[i]
  have heval_left : ∀ i : Fin L.length, L[i].eval (verts i) = 0 := fun i ↦ by
    have hdet : det2 L[cycPrev hrpos i].normal L[i].normal < 0 := by
      simpa only [cycNext_prev] using hturn (cycPrev hrpos i)
    exact hpIntersect_eval₂ hdet.ne
  have heval_right : ∀ i : Fin L.length, L[i].eval (verts (cycNext hrpos i)) = 0 := fun i ↦ by
    dsimp only [verts]
    simp only [cycPrev_next]
    exact hpIntersect_eval₁ (hturn i).ne
  let center : Point 2 :=
    (1 / 3 : ℝ) • verts ⟨0, hrpos⟩ +
    (1 / 3 : ℝ) • verts ⟨1, by omega⟩ +
    (1 / 3 : ℝ) • verts ⟨2, by omega⟩
  have hcenter_neg : ∀ j : Fin L.length, L[j].eval center < 0 := by
    intro j
    have hev : L[j].eval center =
        (1 / 3 : ℝ) * (L[j].eval (verts ⟨0, hrpos⟩) +
          L[j].eval (verts ⟨1, by omega⟩) + L[j].eval (verts ⟨2, by omega⟩)) := by
      simp only [center, Halfplane.eval_eq_linear, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hle : ∀ i : Fin L.length, L[j].eval (verts i) ≤ 0 := fun i ↦ by
      by_cases h1 : j = cycPrev hrpos i
      · simp only [h1]
        have h : L[cycPrev hrpos i].eval (verts i) = 0 := by
          simpa only [cycNext_prev] using heval_right (cycPrev hrpos i)
        exact h.le
      by_cases h2 : j = i
      · simp only [h2]; exact (heval_left i).le
      exact (heval_sep j i h1 h2).le
    have hone : L[j].eval (verts ⟨0, hrpos⟩) < 0 ∨ L[j].eval (verts ⟨1, by omega⟩) < 0 ∨
        L[j].eval (verts ⟨2, by omega⟩) < 0 := by
      by_cases h0 : j ≠ cycPrev hrpos ⟨0, hrpos⟩ ∧ j ≠ ⟨0, hrpos⟩
      · exact Or.inl (heval_sep j ⟨0, hrpos⟩ h0.1 h0.2)
      by_cases h1 : j ≠ cycPrev hrpos ⟨1, by omega⟩ ∧ j ≠ ⟨1, by omega⟩
      · exact Or.inr (Or.inl (heval_sep j ⟨1, by omega⟩ h1.1 h1.2))
      by_cases h2 : j ≠ cycPrev hrpos ⟨2, by omega⟩ ∧ j ≠ ⟨2, by omega⟩
      · exact Or.inr (Or.inr (heval_sep j ⟨2, by omega⟩ h2.1 h2.2))
      exfalso
      push Not at h0 h1 h2
      have hcyc : ∀ a : Fin L.length, j = cycPrev hrpos a → a = cycNext hrpos j := fun a h ↦ by
        rw [h, cycNext_prev]
      have hc0 : (⟨0, hrpos⟩ : Fin L.length) = j ∨
          (⟨0, hrpos⟩ : Fin L.length) = cycNext hrpos j := by
        by_cases h : j = ⟨0, hrpos⟩
        · exact Or.inl h.symm
        · exact Or.inr (hcyc _ (by by_contra hne; exact h (h0 hne)))
      have hc1 : (⟨1, by omega⟩ : Fin L.length) = j ∨
          (⟨1, by omega⟩ : Fin L.length) = cycNext hrpos j := by
        by_cases h : j = ⟨1, by omega⟩
        · exact Or.inl h.symm
        · exact Or.inr (hcyc _ (by by_contra hne; exact h (h1 hne)))
      have hc2 : (⟨2, by omega⟩ : Fin L.length) = j ∨
          (⟨2, by omega⟩ : Fin L.length) = cycNext hrpos j := by
        by_cases h : j = ⟨2, by omega⟩
        · exact Or.inl h.symm
        · exact Or.inr (hcyc _ (by by_contra hne; exact h (h2 hne)))
      rcases hc0 with h0' | h0' <;> rcases hc1 with h1' | h1' <;> rcases hc2 with h2' | h2'
      · have := congrArg Fin.val (h0'.trans h1'.symm); simp at this
      · have := congrArg Fin.val (h0'.trans h1'.symm); simp at this
      · have := congrArg Fin.val (h0'.trans h2'.symm); simp at this
      · have := congrArg Fin.val (h1'.trans h2'.symm); simp at this
      · have := congrArg Fin.val (h1'.trans h2'.symm); simp at this
      · have := congrArg Fin.val (h0'.trans h2'.symm); simp at this
      · have := congrArg Fin.val (h0'.trans h1'.symm); simp at this
      · have := congrArg Fin.val (h0'.trans h1'.symm); simp at this
    rw [hev]
    have h0' := hle ⟨0, hrpos⟩
    have h1' := hle ⟨1, by omega⟩
    have h2' := hle ⟨2, by omega⟩
    rcases hone with h | h | h <;> linarith
  have hedge_pos : ∀ i : Fin L.length,
      ∃ lam : ℝ, 0 < lam ∧ verts (cycNext hrpos i) - verts i = lam • (-L[i].tangent) := by
    intro i
    let a := verts i
    let b := verts (cycNext hrpos i)
    let K := L[i]
    have ha : K.eval a = 0 := heval_left i
    have hb : K.eval b = 0 := heval_right i
    let lam : ℝ := dot2 (b - a) (-K.tangent)
    have hvec : b - a = lam • (-K.tangent) := by
      have hdot0 : K.a * (b 0 - a 0) + K.b * (b 1 - a 1) = 0 := by
        simp only [Halfplane.eval_eq_linear] at ha hb; linarith
      refine pt2_ext ?_ ?_
      · simp only [lam, dot2_eq_coords, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul,
          Halfplane.tangent_eq_mkPt2, mkPt2_zero, mkPt2_one]
        linear_combination -(b 0 - a 0) * K.norm_sq + K.a * hdot0
      · simp only [lam, dot2_eq_coords, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul,
          Halfplane.tangent_eq_mkPt2, mkPt2_zero, mkPt2_one]
        linear_combination -(b 1 - a 1) * K.norm_sq + K.b * hdot0
    have hnb : L[cycNext hrpos i].eval b = 0 := heval_left (cycNext hrpos i)
    have hna : L[cycNext hrpos i].eval a < 0 := by
      refine heval_sep (cycNext hrpos i) i ?_ ?_
      · intro h
        have h1 := congrArg (cycNext hrpos) h
        rw [cycNext_prev] at h1
        have hval := congrArg Fin.val h1
        simp only [cycNext_val, Nat.mod_add_mod] at hval
        have hi := i.2
        by_cases hlt : i.1 + 2 < L.length
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
      · intro h
        have h1 := hturn i; simp only [h, det2_self] at h1; linarith
    have hdiff_nx : L[cycNext hrpos i].eval b - L[cycNext hrpos i].eval a =
        lam * (-det2 L[i].normal L[cycNext hrpos i].normal) := by
      have hb_eq : b = a + lam • (-K.tangent) := by rw [← hvec]; abel
      rw [hb_eq, Halfplane.eval_add_smul_vec]
      have hdot : dot2 L[cycNext hrpos i].normal (-K.tangent) =
          -det2 L[i].normal L[cycNext hrpos i].normal := by
        simp only [K, dot2_eq_coords, det2_eq_coords, PiLp.neg_apply, Halfplane.normal_eq_mkPt2,
          Halfplane.tangent_eq_mkPt2,
          mkPt2_zero, mkPt2_one]
        ring
      rw [hdot]; ring
    have hdt := hturn i
    have hlam : 0 < lam := by nlinarith
    exact ⟨lam, hlam, hvec⟩
  have hcw_edge : ∀ i : Fin L.length,
      det2 (verts i - center) (verts (cycNext hrpos i) - center) < 0 := by
    intro i
    obtain ⟨lam, hlam, hvec⟩ := hedge_pos i
    have hba : verts (cycNext hrpos i) - center =
        (verts i - center) + (verts (cycNext hrpos i) - verts i) := by abel
    rw [hba, hvec]
    have hdet_eq : det2 (verts i - center) ((verts i - center) + lam • (-L[i].tangent)) =
        lam * L[i].eval center := by
      have ha := heval_left i
      simp only [det2_eq_coords, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul, Halfplane.tangent_eq_mkPt2, mkPt2_zero, mkPt2_one]
      simp only [Halfplane.eval_eq_linear] at ha ⊢
      linear_combination -lam * ha
    rw [hdet_eq]
    exact mul_neg_of_pos_of_neg hlam (hcenter_neg i)
  exact ⟨hcenter_neg, heval_left, heval_right, hedge_pos, hcw_edge⟩

/-- Step 5 for `exists_hCompatiblePolygon_of_isRegular`: telescoping identity showing the
clockwise winding sum around `center` equals `2π`. -/
private theorem regular_wind_sum {r : ℕ} (hrpos : 0 < r)
    (hp : Fin r → Halfplane) (verts : Fin r → Point 2) (center : Point 2)
    (hhp_sum : ∑ i : Fin r, hpAngle (hp i) (hp (cycNext hrpos i)) = 2 * Real.pi)
    (hhp_pos : ∀ i : Fin r, 0 < hpAngle (hp i) (hp (cycNext hrpos i)))
    (hhp_lt_pi : ∀ i : Fin r, hpAngle (hp i) (hp (cycNext hrpos i)) < Real.pi)
    (hturn : ∀ i : Fin r, det2 (hp i).normal (hp (cycNext hrpos i)).normal < 0)
    (hedge_pos : ∀ i : Fin r,
      ∃ lam : ℝ, 0 < lam ∧ verts (cycNext hrpos i) - verts i = lam • (-(hp i).tangent))
    (hcw_edge : ∀ i : Fin r, det2 (verts i - center) (verts (cycNext hrpos i) - center) < 0) :
    ∑ i : Fin r, cwAngle (verts i - center) (verts (cycNext hrpos i) - center) = 2 * Real.pi := by
  let u : Fin r → Point 2 := fun i ↦ verts i - center
  let e : Fin r → Point 2 := fun i ↦ verts (cycNext hrpos i) - verts i
  have hu_ne : ∀ i, u i ≠ 0 := fun i h0 ↦ by
    have h := hcw_edge i; rw [show verts i - center = 0 from h0] at h; simp [det2_eq_coords] at h
  have he_ne : ∀ i, e i ≠ 0 := fun i h0 ↦ by
    obtain ⟨lam, hlam, hv⟩ := hedge_pos i
    change verts (cycNext hrpos i) - verts i = 0 at h0
    rw [hv] at h0
    have ht0 : -(hp i).tangent = 0 := (smul_eq_zero.mp h0).resolve_left hlam.ne'
    have ha : (hp i).a = 0 := by
      have := congrArg (fun v : Point 2 ↦ v 1) ht0; simpa [Halfplane.tangent_eq_mkPt2] using this
    have hb : (hp i).b = 0 := by
      have := congrArg (fun v : Point 2 ↦ v 0) ht0; simpa [Halfplane.tangent_eq_mkPt2] using this
    have hns := (hp i).norm_sq; rw [ha, hb] at hns; norm_num at hns
  have hcw_e : ∀ i,
      cwAngle (e i) (e (cycNext hrpos i)) = hpAngle (hp i) (hp (cycNext hrpos i)) := by
    intro i
    obtain ⟨lam₁, hlam₁, he₁⟩ := hedge_pos i
    obtain ⟨lam₂, hlam₂, he₂⟩ := hedge_pos (cycNext hrpos i)
    let n₁ := (hp i).normal
    let n₂ := (hp (cycNext hrpos i)).normal
    have hdet : det2 (e i) (e (cycNext hrpos i)) = lam₁ * lam₂ * det2 n₁ n₂ := by
      simp only [e, he₁, he₂, n₁, n₂, det2_eq_coords, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        Halfplane.tangent_eq_mkPt2, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]; ring
    have hdot : dot2 (e i) (e (cycNext hrpos i)) = lam₁ * lam₂ * dot2 n₁ n₂ := by
      simp only [e, he₁, he₂, n₁, n₂, dot2_eq_coords, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
        Halfplane.tangent_eq_mkPt2, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]; ring
    have hn₁ : ‖toComplex n₁‖ = 1 := by
      have : ‖toComplex n₁‖ ^ 2 = 1 := by
        rw [norm_sq_toComplex]; simp only [n₁, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
        exact (hp i).norm_sq
      nlinarith [norm_nonneg (toComplex n₁)]
    have hn₂ : ‖toComplex n₂‖ = 1 := by
      have : ‖toComplex n₂‖ ^ 2 = 1 := by
        rw [norm_sq_toComplex]; simp only [n₂, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
        exact (hp (cycNext hrpos i)).norm_sq
      nlinarith [norm_nonneg (toComplex n₂)]
    have hne₁ : ‖toComplex (e i)‖ = lam₁ := by
      have : ‖toComplex (e i)‖ ^ 2 = lam₁ ^ 2 := by
        rw [norm_sq_toComplex]
        simp only [e, he₁, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Halfplane.tangent_eq_mkPt2,
          mkPt2_zero, mkPt2_one]
        nlinarith [(hp i).norm_sq]
      nlinarith [norm_nonneg (toComplex (e i))]
    have hne₂ : ‖toComplex (e (cycNext hrpos i))‖ = lam₂ := by
      have : ‖toComplex (e (cycNext hrpos i))‖ ^ 2 = lam₂ ^ 2 := by
        rw [norm_sq_toComplex]
        simp only [e, he₂, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Halfplane.tangent_eq_mkPt2,
          mkPt2_zero, mkPt2_one]
        nlinarith [(hp (cycNext hrpos i)).norm_sq]
      nlinarith [norm_nonneg (toComplex (e (cycNext hrpos i)))]
    have hcos : Real.cos (cwAngle (e i) (e (cycNext hrpos i))) =
        Real.cos (hpAngle (hp i) (hp (cycNext hrpos i))) := by
      simp only [hpAngle_eq_cwAngle]
      rw [cos_cwAngle (he_ne i) (he_ne (cycNext hrpos i)),
          cos_cwAngle (hp i).normal_ne_zero (hp (cycNext hrpos i)).normal_ne_zero,
          hdot, hne₁, hne₂, hn₁, hn₂]
      field_simp [hlam₁.ne', hlam₂.ne']
      rfl
    have hlt₁ := (cwAngle_pos_and_lt_pi_iff (he_ne i) (he_ne (cycNext hrpos i))).mpr
      (by rw [hdet]; exact mul_neg_of_pos_of_neg (mul_pos hlam₁ hlam₂) (hturn i))
    exact Real.injOn_cos ⟨hlt₁.1.le, hlt₁.2.le⟩ ⟨(hhp_pos i).le, (hhp_lt_pi i).le⟩ hcos
  have hstep : ∀ i : Fin r,
      cwAngle (u i) (u (cycNext hrpos i)) + cwAngle (u (cycNext hrpos i)) (e i) =
        cwAngle (u i) (e (cycPrev hrpos i)) + cwAngle (e (cycPrev hrpos i)) (e i) := by
    intro i
    have he_sub : e i = u (cycNext hrpos i) - u i := by simp only [e, u]; abel
    have hdet_ue : det2 (u i) (e i) < 0 := by
      have : det2 (u i) (e i) = det2 (u i) (u (cycNext hrpos i)) := by
        rw [he_sub]; simp only [det2_eq_coords, PiLp.sub_apply]; ring
      rw [this]; exact hcw_edge i
    have hdet_une : det2 (u (cycNext hrpos i)) (e i) < 0 := by
      have : det2 (u (cycNext hrpos i)) (e i) = det2 (u i) (u (cycNext hrpos i)) := by
        rw [he_sub]; simp only [det2_eq_coords, PiLp.sub_apply]; ring
      rw [this]; exact hcw_edge i
    have hdet_uep : det2 (u i) (e (cycPrev hrpos i)) < 0 := by
      have hp_nx : cycNext hrpos (cycPrev hrpos i) = i := cycNext_prev hrpos i
      have hsub : e (cycPrev hrpos i) = u i - u (cycPrev hrpos i) := by
        simp only [e, u, hp_nx]; abel
      have h1 : det2 (u i) (e (cycPrev hrpos i)) = det2 (u (cycPrev hrpos i)) (u i) := by
        rw [hsub]; simp only [det2_eq_coords, PiLp.sub_apply]; ring
      rw [h1]
      have hc := hcw_edge (cycPrev hrpos i)
      change det2 (u (cycPrev hrpos i)) (u (cycNext hrpos (cycPrev hrpos i))) < 0 at hc
      rwa [hp_nx] at hc
    have hdet_epe : det2 (e (cycPrev hrpos i)) (e i) < 0 := by
      have hp_nx : cycNext hrpos (cycPrev hrpos i) = i := cycNext_prev hrpos i
      have h1 := hcw_e (cycPrev hrpos i)
      rw [hp_nx] at h1
      rw [← cwAngle_pos_and_lt_pi_iff (he_ne (cycPrev hrpos i)) (he_ne i), h1]
      have hpos' := hhp_pos (cycPrev hrpos i)
      have hlt' := hhp_lt_pi (cycPrev hrpos i)
      rw [hp_nx] at hpos' hlt'
      exact ⟨hpos', hlt'⟩
    have hang_ue := (cwAngle_pos_and_lt_pi_iff (hu_ne i) (he_ne i)).mpr hdet_ue
    have hang_uu :=
      (cwAngle_pos_and_lt_pi_iff (hu_ne i) (hu_ne (cycNext hrpos i))).mpr (hcw_edge i)
    have hang_uep := (cwAngle_pos_and_lt_pi_iff (hu_ne i) (he_ne (cycPrev hrpos i))).mpr hdet_uep
    have hlt1 : cwAngle (u i) (u (cycNext hrpos i)) < cwAngle (u i) (e i) := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt'
      · have h0 := cwAngle_eq_zero_of_cwAngle_eq (hu_ne i) (he_ne i) (hu_ne (cycNext hrpos i)) heq
        have hd0 := ((cwAngle_eq_zero_iff (he_ne i) (hu_ne (cycNext hrpos i))).mp h0).1
        have hswap : det2 (e i) (u (cycNext hrpos i)) = -det2 (u (cycNext hrpos i)) (e i) := by
          simp only [det2_eq_coords]; ring
        linarith
      · have hadd := cwAngle_add_of_lt (hu_ne i) (he_ne i) (hu_ne (cycNext hrpos i)) hlt'
        have hd := (cwAngle_pos_and_lt_pi_iff (he_ne i) (hu_ne (cycNext hrpos i))).mp
          ⟨hadd.2, by linarith [hadd.1, hang_uu.2, hang_ue.1]⟩
        have hswap : det2 (e i) (u (cycNext hrpos i)) = -det2 (u (cycNext hrpos i)) (e i) := by
          simp only [det2_eq_coords]; ring
        linarith
    have hlt2 : cwAngle (u i) (e (cycPrev hrpos i)) < cwAngle (u i) (e i) := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt'
      · have h0 := cwAngle_eq_zero_of_cwAngle_eq (hu_ne i) (he_ne i) (he_ne (cycPrev hrpos i)) heq
        have hd0 := ((cwAngle_eq_zero_iff (he_ne i) (he_ne (cycPrev hrpos i))).mp h0).1
        have hswap : det2 (e i) (e (cycPrev hrpos i)) = -det2 (e (cycPrev hrpos i)) (e i) := by
          simp only [det2_eq_coords]; ring
        linarith
      · have hadd := cwAngle_add_of_lt (hu_ne i) (he_ne i) (he_ne (cycPrev hrpos i)) hlt'
        have hd := (cwAngle_pos_and_lt_pi_iff (he_ne i) (he_ne (cycPrev hrpos i))).mp
          ⟨hadd.2, by linarith [hadd.1, hang_uep.2, hang_ue.1]⟩
        have hswap : det2 (e i) (e (cycPrev hrpos i)) = -det2 (e (cycPrev hrpos i)) (e i) := by
          simp only [det2_eq_coords]; ring
        linarith
    have h1 := (cwAngle_add_of_lt (hu_ne i) (hu_ne (cycNext hrpos i)) (he_ne i) hlt1).1
    have h2 := (cwAngle_add_of_lt (hu_ne i) (he_ne (cycPrev hrpos i)) (he_ne i) hlt2).1
    linarith
  have hsum_eq : ∑ i : Fin r, (cwAngle (u i) (u (cycNext hrpos i)) +
      cwAngle (u (cycNext hrpos i)) (e i)) =
      ∑ i : Fin r, (cwAngle (u i) (e (cycPrev hrpos i)) +
        cwAngle (e (cycPrev hrpos i)) (e i)) :=
    Finset.sum_congr rfl fun i _ ↦ hstep i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_eq
  have hcancel : ∑ i : Fin r, cwAngle (u (cycNext hrpos i)) (e i) =
      ∑ i : Fin r, cwAngle (u i) (e (cycPrev hrpos i)) := by
    refine Fintype.sum_equiv (cycNextEquiv hrpos) _ _ fun i ↦ ?_
    simp only [cycNextEquiv_apply, cycPrev_next]
  have hshift : ∑ i : Fin r, cwAngle (e (cycPrev hrpos i)) (e i) =
      ∑ i : Fin r, hpAngle (hp i) (hp (cycNext hrpos i)) := by
    have h1 : ∑ i : Fin r, cwAngle (e (cycPrev hrpos i)) (e i) =
        ∑ i : Fin r, cwAngle (e i) (e (cycNext hrpos i)) := by
      refine (Fintype.sum_equiv (cycNextEquiv hrpos) _ _ fun i ↦ ?_).symm
      simp only [cycNextEquiv_apply, cycPrev_next]
    rw [h1]
    exact Finset.sum_congr rfl fun i _ ↦ hcw_e i
  linarith

/-- Every regular family `R ⊆ H` is the edge-halfplane set of an `H`-compatible convex polygon
whose vertices are pairwise line intersections `hpIntersect` of `R` and whose interior point
`center` is the centroid of its first three vertices. -/
theorem exists_hCompatiblePolygon_of_isRegular {H R : Finset Halfplane}
    (hRH : R ⊆ H) (hreg : IsRegular R) :
    ∃ Γ : HCompatiblePolygon H,
      Γ.hpSet = R ∧
      (∀ i : Fin Γ.r, Γ.verts i = hpIntersect (Γ.edgeHp (Γ.prev i)) (Γ.edgeHp i)) ∧
      Γ.center = (1 / 3 : ℝ) • Γ.verts ⟨0, Γ.r_pos⟩ +
                 (1 / 3 : ℝ) • Γ.verts ⟨1, by have := Γ.hr; omega⟩ +
                 (1 / 3 : ℝ) • Γ.verts ⟨2, by have := Γ.hr; omega⟩ := by
  obtain ⟨L, hr3, hnd, hfin, hlt_key, hhp_sum, hhp_pos, hhp_lt_pi, hturn⟩ :=
    regular_sorted_angles hreg
  have hrpos : 0 < L.length := by omega
  have heval_sep := regular_vertex_separation hreg hr3 hnd hfin hlt_key hhp_pos hhp_lt_pi hturn
  obtain ⟨hcenter_neg, heval_left, heval_right, hedge_pos, hcw_edge⟩ :=
    regular_centroid_and_edges hr3 hturn heval_sep
  let verts : Fin L.length → Point 2 := fun i ↦ hpIntersect L[cycPrev hrpos i] L[i]
  let center : Point 2 :=
    (1 / 3 : ℝ) • verts ⟨0, hrpos⟩ +
    (1 / 3 : ℝ) • verts ⟨1, by omega⟩ +
    (1 / 3 : ℝ) • verts ⟨2, by omega⟩
  have hwind : ∑ i : Fin L.length,
      cwAngle (verts i - center) (verts (cycNext hrpos i) - center) = 2 * Real.pi :=
    regular_wind_sum hrpos (fun i ↦ L[i]) verts center hhp_sum hhp_pos hhp_lt_pi hturn
      hedge_pos hcw_edge
  refine ⟨{
    r := L.length
    hr := hr3
    edgeHp := fun i ↦ L[i]
    verts := verts
    center := center
    mem_H := fun i ↦ hRH (hfin ▸ mem_toFset.mpr (List.getElem_mem i.2))
    center_neg := hcenter_neg
    eval_left := heval_left
    eval_right := heval_right
    cw_edge := hcw_edge
    cw_turn := hturn
    wind_sum := hwind
  }, ?_, fun _ ↦ rfl, rfl⟩
  ext K
  simp only [HCompatiblePolygon.mem_hpSet_iff]
  rw [← hfin, mem_toFset]
  constructor
  · rintro ⟨i, rfl⟩; exact List.getElem_mem i.2
  · intro hKL
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hKL
    exact ⟨⟨i, hi⟩, rfl⟩

end Papers.arxiv_2305_03985
