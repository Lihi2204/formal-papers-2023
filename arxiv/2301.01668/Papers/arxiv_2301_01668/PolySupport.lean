module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexiang Huang and Qing Xiang, "Construction
   of storage codes of rate approaching one on triangle-free graphs", arXiv:2301.01668v1,
   https://arxiv.org/abs/2301.01668v1. Original paper copyright (c) 2023 Hexiang Huang and Qing
   Xiang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, theorems, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied. See
   Papers/arxiv-2301.01668/README.md.
-/

public import Papers.arxiv_2301_01668.BargZemor
public import Papers.arxiv_2301_01668.IdealRates

/-!
# Polynomial Support and Coefficient Infrastructure (`arxiv-2301.01668`)

Helper API for extracting binary vector supports of elements of `ParityPolyRing ι`, evaluating
monomial and shifted-monomial coefficients, verifying ideal inclusions of block products into
annihilator ideals, and connecting Cayley-graph storage codes to annihilator ideal rates.

## Main declarations

* `Papers.«arxiv-2301.01668».ParityPolyRing.polySupport`, `polySupport_def`, `mem_polySupport_iff`,
  `polyOfSubset_polySupport`, `polyOfSubset_sdiff_zero_eq`: support finset of `q : ParityPolyRing ι`
  and recovery of `q = polyOfSubset (polySupport q)`.
* `Papers.«arxiv-2301.01668».ParityPolyRing.zmod2_eq_zero_or_one`, `zmod2_eq_one_of_ne_zero`,
  `zmod2_eq_zero_of_ne_one`: binary scalar exhaustiveness in `ZMod 2`.
* `Papers.«arxiv-2301.01668».ParityPolyRing.coeff_sigmaMap_add`, `coeff_monom_eq`,
  `coeff_shiftedMonom_eq`, `coeff_polyOfSubset_eq`, `coeff_shiftedMonom_mul_monom`,
  `shiftedMonom_ne_zero`: coordinate evaluations in `wordSpaceEquiv`.
* `Papers.«arxiv-2301.01668».ParityPolyRing.polyOfSubset_eq_iff`,
  `polyOfSubset_insert_zero_annIdeal_eq`, `prod_sum_span_le_annIdeal`,
  `sum_span_genX_add_one_image`, `idealRate_annIdeal_le_of_odd_inter_polySupport`:
  annihilator inclusion and upper-bound transfer lemmas.
* `Papers.«arxiv-2301.01668».linearIndependent_three_of_sum_ne_zero`,
  `Papers.«arxiv-2301.01668».codeRate_checkedBy_addCayley_eq_idealRate_annIdeal`,
  `Papers.«arxiv-2301.01668».checkedByAddCayleyEquivAnnIdeal`:
  triangle-free linear independence and Cayley-code to annihilator-ideal rate transfer.

## Source correspondence

Supports the constructions in Section 2 (`\label{hammingRate}`, `\label{constrution}`,
`\label{FinalConstruction}`) of `main.tex` (`arXiv:2301.01668`).

-/

@[expose] public section

namespace Papers.arxiv_2301_01668

open SimpleGraph (addCayley)

namespace ParityPolyRing

/-- Binary scalar dichotomy in `ZMod 2`: every element is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  rcases (by omega : a.val = 0 ∨ a.val = 1) with h | h
  · left; rw [← ZMod.natCast_zmod_val a, h]; simp
  · right; rw [← ZMod.natCast_zmod_val a, h]; simp

/-- A nonzero element of `ZMod 2` equals `1`. -/
theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 :=
  (zmod2_eq_zero_or_one a).resolve_left ha

/-- An element of `ZMod 2` different from `1` equals `0`. -/
theorem zmod2_eq_zero_of_ne_one {a : ZMod 2} (ha : a ≠ 1) : a = 0 :=
  (zmod2_eq_zero_or_one a).resolve_right ha

/-- The finset of binary vectors appearing with coefficient `1` in `q : ParityPolyRing ι`. -/
noncomputable def polySupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ParityPolyRing ι) : Finset (ι → ZMod 2) :=
  Finset.univ.filter fun v ↦ (wordSpaceEquiv ι).symm q v = 1

theorem polySupport_def {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ParityPolyRing ι) :
    polySupport q = Finset.univ.filter fun v ↦ (wordSpaceEquiv ι).symm q v = 1 := rfl

@[simp, grind =]
theorem mem_polySupport_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ParityPolyRing ι) (v : ι → ZMod 2) :
    v ∈ polySupport q ↔ (wordSpaceEquiv ι).symm q v = 1 := by
  simp [polySupport_def]

/-- Every element `q : ParityPolyRing ι` equals `polyOfSubset (polySupport q)`. -/
@[simp]
theorem polyOfSubset_polySupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ParityPolyRing ι) : polyOfSubset (polySupport q) = q := by
  apply (wordSpaceEquiv ι).symm.injective
  ext v
  have hpoly : polyOfSubset (polySupport q) = ∑ w ∈ polySupport q, sigmaMap w :=
    polyOfSubset_def _
  rw [hpoly, map_sum]
  simp only [wordSpaceEquiv_symm_sigmaMap, Finset.sum_apply, Pi.single_apply]
  by_cases hv : v ∈ polySupport q
  · rw [Finset.sum_eq_single v]
    · simp [(mem_polySupport_iff q v).mp hv]
    · intro w _ hne; simp [hne.symm]
    · intro habs; exact absurd hv habs
  · have hz : (wordSpaceEquiv ι).symm q v = 0 :=
      zmod2_eq_zero_of_ne_one (mt (mem_polySupport_iff q v).mpr hv)
    rw [hz, Finset.sum_eq_zero]
    intro w hw
    have hne : w ≠ v := fun h ↦ hv (h ▸ hw)
    simp [hne.symm]

/-- When `0 ∈ polySupport q`, inserting `0` into `polySupport q \ {0}` recovers `polySupport q`
and `polyOfSubset (insert 0 (polySupport q \ {0})) = q`. -/
theorem polyOfSubset_sdiff_zero_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ParityPolyRing ι} (h0 : (0 : ι → ZMod 2) ∈ polySupport q) :
    polyOfSubset (insert 0 (polySupport q \ {0})) = q := by
  rw [Finset.insert_eq, Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0),
    polyOfSubset_polySupport]

@[simp, grind =]
theorem coeff_sigmaMap_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ZMod 2) :
    (wordSpaceEquiv ι).symm (sigmaMap u) v = if v = u then 1 else 0 := by
  rw [wordSpaceEquiv_symm_sigmaMap]
  simp [Pi.single_apply, eq_comm]

/-- Coordinate evaluation of a square-free monomial `monom s` in `wordSpaceEquiv`. -/
theorem coeff_monom_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (v : ι → ZMod 2) :
    (wordSpaceEquiv ι).symm (monom s) v =
      if v = (fun i ↦ if i ∈ s then 1 else 0) then 1 else 0 := by
  rw [monom_eq_sigmaMap_indicator, coeff_sigmaMap_add]

/-- Coordinate evaluation of a shifted monomial `shiftedMonom s` in `wordSpaceEquiv`. -/
theorem coeff_shiftedMonom_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (v : ι → ZMod 2) :
    (wordSpaceEquiv ι).symm (shiftedMonom s) v =
      if ∀ i, v i = 1 → i ∈ s then 1 else 0 := by
  have hind : shiftedMonom s = ∑ t ∈ s.powerset, monom t := by
    rw [shiftedMonom_def]
    have hexp : ∏ i ∈ s, (genX i + 1 : ParityPolyRing ι) =
        ∑ t ∈ s.powerset, ∏ i ∈ t, genX i := by
      have h := Finset.prod_add_one (R := ParityPolyRing ι) (f := genX) s
      simpa [add_comm] using h
    simpa [monom_def] using hexp
  rw [hind, map_sum, Finset.sum_apply]
  let supp : Finset ι := Finset.univ.filter (fun i ↦ v i = 1)
  have hv : v = fun i ↦ if i ∈ supp then 1 else 0 := by
    ext i
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : v i = 1
    · simp [h1]
    · simp [zmod2_eq_zero_of_ne_one h1]
  have hsub : supp ⊆ s ↔ ∀ i, v i = 1 → i ∈ s := by
    simp [supp, Finset.subset_iff]
  simp_rw [coeff_monom_eq]
  by_cases hs : supp ∈ s.powerset
  · have hst : ∀ i, v i = 1 → i ∈ s := hsub.mp (Finset.mem_powerset.mp hs)
    rw [ite_eq_left hst, Finset.sum_eq_single supp]
    · rw [ite_eq_left hv]
    · intro t _ hts
      refine ite_eq_right fun hvt ↦ hts ?_
      ext i
      have hi := congrFun hvt i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, supp]
      by_cases hmem : i ∈ t <;> simp [hmem] at hi <;> simp [hi, hmem]
    · intro hns; exact absurd hs hns
  · have hnst : ¬ (∀ i, v i = 1 → i ∈ s) := fun h ↦ hs (Finset.mem_powerset.mpr (hsub.mpr h))
    rw [ite_eq_right hnst, Finset.sum_eq_zero]
    intro t ht
    refine ite_eq_right fun hvt ↦ hs ?_
    rw [Finset.mem_powerset]
    intro i hi
    have hvi : v i = 1 := (Finset.mem_filter.mp hi).2
    rw [hvt] at hvi
    have hit : i ∈ t := by
      by_contra hnt
      simp [hnt] at hvi
    exact (Finset.mem_powerset.mp ht) hit

/-- Every shifted monomial `shiftedMonom s` is nonzero in `ParityPolyRing ι`. -/
theorem shiftedMonom_ne_zero {ι : Type*} [Finite ι] (s : Finset ι) :
    (shiftedMonom s : ParityPolyRing ι) ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  intro h0
  have hcoeff := congrFun (congrArg (wordSpaceEquiv ι).symm h0) (fun i ↦ if i ∈ s then 1 else 0)
  rw [map_zero, Pi.zero_apply, coeff_shiftedMonom_eq] at hcoeff
  have hall : ∀ i, (if i ∈ s then (1 : ZMod 2) else 0) = 1 → i ∈ s := fun i hi ↦ by
    by_contra hns
    simp [hns] at hi
  rw [ite_eq_left hall] at hcoeff
  exact one_ne_zero hcoeff

/-- Coordinate evaluation of `polyOfSubset S'` in `wordSpaceEquiv`. -/
theorem coeff_polyOfSubset_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) (v : ι → ZMod 2) :
    (wordSpaceEquiv ι).symm (polyOfSubset S') v = if v ∈ S' then 1 else 0 := by
  rw [polyOfSubset_def, map_sum, Finset.sum_apply]
  simp_rw [coeff_sigmaMap_add]
  by_cases hv : v ∈ S'
  · rw [ite_eq_left hv, Finset.sum_eq_single v]
    · simp
    · intro w _ hne; simp [hne.symm]
    · intro hnv; exact absurd hv hnv
  · rw [ite_eq_right hv, Finset.sum_eq_zero]
    intro w hw
    have hne : v ≠ w := fun h ↦ hv (h ▸ hw)
    simp [hne]

/-- `polyOfSubset` is injective on `Finset (ι → ZMod 2)`. -/
theorem polyOfSubset_eq_iff {ι : Type*} [Fintype ι]
    (S₁ S₂ : Finset (ι → ZMod 2)) : polyOfSubset S₁ = polyOfSubset S₂ ↔ S₁ = S₂ := by
  classical
  constructor
  · intro heq
    ext v
    have h1 := congrFun (congrArg (wordSpaceEquiv ι).symm heq) v
    rw [coeff_polyOfSubset_eq, coeff_polyOfSubset_eq] at h1
    by_cases hv1 : v ∈ S₁ <;> by_cases hv2 : v ∈ S₂ <;> simp [hv1, hv2] at h1 ⊢
  · rintro rfl; rfl

/-- When `0 ∉ S`, `annIdeal (polyOfSubset (insert 0 S)) = annIdeal (polyOfSubset S + 1)`. -/
theorem polyOfSubset_insert_zero_annIdeal_eq {ι : Type*} [Fintype ι]
    {S : Finset (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ S) :
    annIdeal (polyOfSubset (insert 0 S)) = annIdeal (polyOfSubset S + 1) := by
  rw [polyOfSubset_def, Finset.sum_insert h0, sigmaMap_zero, ← polyOfSubset_def, add_comm]

/-- Expansion of `monom h * shiftedMonom b` when `Disjoint h b`. -/
theorem prod_shifted_add_sub {ι : Type*} [DecidableEq ι]
    (h b : Finset ι) (hd : Disjoint h b) :
    monom h * shiftedMonom b = ∑ t ∈ b.powerset, monom (h ∪ t) := by
  rw [shiftedMonom_def]
  have hexp : ∏ i ∈ b, (genX i + 1 : ParityPolyRing ι) = ∑ t ∈ b.powerset, monom t := by
    have h0 := Finset.prod_add_one (R := ParityPolyRing ι) (f := genX) b
    simpa [monom_def, add_comm] using h0
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [monom_mul_monom]
  congr 1
  have hdt : Disjoint h t := hd.mono_right (Finset.mem_powerset.mp ht)
  ext i
  simp only [Finset.mem_symmDiff, Finset.mem_union]
  by_cases hi : i ∈ h
  · simp [hi, Finset.disjoint_left.mp hdt hi]
  · simp [hi]

/-- Coordinate evaluation of `monom h * shiftedMonom b` when `Disjoint h b`. -/
theorem coeff_shiftedMonom_mul_monom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h b : Finset ι) (hd : Disjoint h b) (v : ι → ZMod 2) :
    (wordSpaceEquiv ι).symm (monom h * shiftedMonom b) v =
      if (∀ i ∈ h, v i = 1) ∧ (∀ i ∉ h, v i = 1 → i ∈ b) then 1 else 0 := by
  rw [prod_shifted_add_sub h b hd, map_sum, Finset.sum_apply]
  simp_rw [coeff_monom_eq]
  let t0 : Finset ι := Finset.univ.filter (fun i ↦ v i = 1 ∧ i ∉ h)
  have hv_cond : ((∀ i ∈ h, v i = 1) ∧ (∀ i ∉ h, v i = 1 → i ∈ b)) ↔
      t0 ⊆ b ∧ v = fun i ↦ if i ∈ h ∪ t0 then 1 else 0 := by
    constructor
    · rintro ⟨hh, hb⟩
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · have hi' := (Finset.mem_filter.mp hi).2
        exact hb i hi'.2 hi'.1
      · ext i
        by_cases hih : i ∈ h
        · simp [hih, hh i hih]
        · by_cases hv1 : v i = 1
          · simp [t0, hih, hv1]
          · simp [t0, hih, zmod2_eq_zero_of_ne_one hv1]
    · rintro ⟨ht0, hv_eq⟩
      refine ⟨fun i hi ↦ ?_, fun i hih h1 ↦ ?_⟩
      · rw [hv_eq]
        simp [hi]
      · rw [hv_eq] at h1
        simp only [Finset.mem_union, hih, false_or] at h1
        by_cases hit : i ∈ t0
        · exact ht0 hit
        · simp [hit] at h1
  by_cases hc : (∀ i ∈ h, v i = 1) ∧ (∀ i ∉ h, v i = 1 → i ∈ b)
  · obtain ⟨ht0, hveq⟩ := hv_cond.mp hc
    rw [ite_eq_left hc, Finset.sum_eq_single t0]
    · rw [ite_eq_left hveq]
    · intro t ht hne
      refine ite_eq_right fun hvt ↦ hne ?_
      have hdt : Disjoint h t := hd.mono_right (Finset.mem_powerset.mp ht)
      ext i
      have hi := congrFun hvt i
      by_cases hih : i ∈ h
      · simp [t0, hih, Finset.disjoint_left.mp hdt hih]
      · simp only [t0, Finset.mem_filter, Finset.mem_univ, true_and, hih, not_false_eq_true,
          and_true]
        by_cases hit : i ∈ t
        · simp [hit] at hi; simp [hi, hit]
        · simp [hit, hih] at hi; simp [hi, hit]
    · intro hnt; exact absurd (Finset.mem_powerset.mpr ht0) hnt
  · rw [ite_eq_right hc, Finset.sum_eq_zero]
    intro t ht
    refine ite_eq_right fun hvt ↦ hc ?_
    rw [hv_cond]
    have hdt : Disjoint h t := hd.mono_right (Finset.mem_powerset.mp ht)
    have ht_eq : t0 = t := by
      ext i
      by_cases hih : i ∈ h
      · simp [t0, hih, Finset.disjoint_left.mp hdt hih]
      · have hi := congrFun hvt i
        simp only [t0, Finset.mem_filter, Finset.mem_univ, true_and, hih, not_false_eq_true,
          and_true]
        by_cases hit : i ∈ t
        · simp [hit] at hi; simp [hi, hit]
        · simp [hit, hih] at hi; simp [hi, hit]
    rw [ht_eq]
    exact ⟨Finset.mem_powerset.mp ht, hvt⟩

/-- An ideal product of sums of shifted-generator principal ideals `∏ k ∈ t, ∑ i ∈ vars k,
⟨x_i + 1⟩` lies inside `annIdeal f` whenever every transversal choice `∏ k ∈ t, (x_{g k} + 1)`
annihilates `f`. -/
theorem prod_sum_span_le_annIdeal {ι κ : Type*} [Nonempty ι]
    (t : Finset κ) (vars : κ → Finset ι) (f : ParityPolyRing ι)
    (h : ∀ g : κ → ι, (∀ k ∈ t, g k ∈ vars k) → (∏ k ∈ t, (genX (g k) + 1)) * f = 0) :
    (∏ k ∈ t, ∑ i ∈ vars k, Ideal.span {genX i + 1}) ≤ annIdeal f := by
  classical
  induction t using Finset.induction generalizing f with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top, top_le_iff]
    have h0 := h (fun _ ↦ Classical.arbitrary ι) (fun _ hk ↦ by simp at hk)
    rw [Finset.prod_empty, one_mul] at h0
    ext a
    simp [mem_annIdeal_iff, h0]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Ideal.mul_le]
    intro r hr s hs
    rw [mem_annIdeal_iff, mul_assoc, mul_comm s f, ← mem_annIdeal_iff]
    have hle : (∑ i ∈ vars a, Ideal.span {genX i + 1}) ≤ annIdeal (f * s) := by
      rw [sum_span_genX_add_one_eq_iSup, iSup_le_iff]
      intro i
      rw [iSup_le_iff]
      intro hi
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change genX i + 1 ∈ annIdeal (f * s)
      rw [mem_annIdeal_iff, show (genX i + 1) * (f * s) = s * ((genX i + 1) * f) by ring,
        ← mem_annIdeal_iff]
      refine (ih ((genX i + 1) * f) fun g hg ↦ ?_) hs
      have hg' := h (Function.update g a i) fun k hk ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hkt
        · simpa using hi
        · have hne : k ≠ a := fun hka ↦ ha (hka ▸ hkt)
          rw [Function.update_of_ne hne]
          exact hg k hkt
      rw [Finset.prod_insert ha, Function.update_self] at hg'
      have hprod : (∏ k ∈ t, (genX (Function.update g a i k) + 1 : ParityPolyRing ι)) =
          ∏ k ∈ t, (genX (g k) + 1) :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hne : k ≠ a := fun hka ↦ ha (hka ▸ hk)
          rw [Function.update_of_ne hne]
      rw [hprod] at hg'
      simpa [mul_left_comm, mul_assoc] using hg'
    exact hle hr

/-- Rewrites an ideal sum over `α` via `f : α → ι` as an ideal sum over `Finset.univ.image f`. -/
theorem sum_span_genX_add_one_image {α ι : Type*} [Fintype α] [DecidableEq ι] (f : α → ι) :
    (∑ a : α, Ideal.span {genX (f a) + 1} : Ideal (ParityPolyRing ι)) =
      ∑ j ∈ Finset.univ.image f, Ideal.span {genX j + 1} := by
  rw [Ideal.sum_eq_sup, Ideal.sum_eq_sup, Finset.sup_image]
  rfl

/-- Upper rate bound on `annIdeal q` from an odd intersection of `polySupport q` on coordinates
`T`. -/
theorem idealRate_annIdeal_le_of_odd_inter_polySupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ParityPolyRing ι) (T : Finset ι)
    [DecidablePred fun w : ι → ZMod 2 ↦ ∀ i ∈ T, w i = 1]
    (hodd : Odd ((polySupport q).filter fun w ↦ ∀ i ∈ T, w i = 1).card) :
    idealRate (annIdeal q) ≤ 1 - 1 / (2 : ℝ) ^ T.card := by
  rw [← polyOfSubset_polySupport q, idealRate_def]
  exact codeRate_annIdeal_le_of_odd_inter (polySupport q) T hodd

end ParityPolyRing

/-- In characteristic 2, if `0 ∉ S` and no three elements of `S` sum to `0`, then any three
distinct elements of `S` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_three_of_sum_ne_zero {ι : Type*}
    {S : Finset (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ S)
    (hsum : ∀ w₁ ∈ S, ∀ w₂ ∈ S, ∀ w₃ ∈ S, w₁ + w₂ + w₃ ≠ 0)
    {w₁ w₂ w₃ : ι → ZMod 2}
    (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) (hw₃ : w₃ ∈ S)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) :
    LinearIndependent (ZMod 2) ![w₁, w₂, w₃] := by
  have add_eq_zero_imp : ∀ x y : ι → ZMod 2, x + y = 0 → x = y := fun x y hxy ↦ by
    ext j
    have hj := congrFun hxy j
    rw [Pi.add_apply, Pi.zero_apply, ← CharTwo.sub_eq_add, sub_eq_zero] at hj
    exact hj
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hs : a 0 • w₁ + a 1 • w₂ + a 2 • w₃ = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using ha
  have hc0 : a 0 = 0 := by
    rcases ParityPolyRing.zmod2_eq_zero_or_one (a 0) with ha0 | ha0
    · exact ha0
    · rcases ParityPolyRing.zmod2_eq_zero_or_one (a 1) with ha1 | ha1 <;>
        rcases ParityPolyRing.zmod2_eq_zero_or_one (a 2) with ha2 | ha2
      · simp only [ha0, ha1, ha2, one_smul, zero_smul, add_zero] at hs
        exact absurd (hs ▸ hw₁) h0
      · simp only [ha0, ha1, ha2, one_smul, zero_smul, add_zero] at hs
        exact absurd (add_eq_zero_imp _ _ hs) h13
      · simp only [ha0, ha1, ha2, one_smul, zero_smul, add_zero] at hs
        exact absurd (add_eq_zero_imp _ _ hs) h12
      · simp only [ha0, ha1, ha2, one_smul] at hs
        exact absurd hs (hsum w₁ hw₁ w₂ hw₂ w₃ hw₃)
  have hc1 : a 1 = 0 := by
    rcases ParityPolyRing.zmod2_eq_zero_or_one (a 1) with ha1 | ha1
    · exact ha1
    · rcases ParityPolyRing.zmod2_eq_zero_or_one (a 2) with ha2 | ha2
      · simp only [hc0, ha1, ha2, zero_smul, one_smul, zero_add, add_zero] at hs
        exact absurd (hs ▸ hw₂) h0
      · simp only [hc0, ha1, ha2, zero_smul, one_smul, zero_add] at hs
        exact absurd (add_eq_zero_imp _ _ hs) h23
  have hc2 : a 2 = 0 := by
    rcases ParityPolyRing.zmod2_eq_zero_or_one (a 2) with ha2 | ha2
    · exact ha2
    · simp only [hc0, hc1, ha2, zero_smul, one_smul, zero_add] at hs
      exact absurd (hs ▸ hw₃) h0
  intro i
  fin_cases i <;> assumption

/-- Linear equivalence between the Cayley-graph storage code checked by
`cosetParityMatrix (addCayley S)` and `annIdeal q` whenever `0 ∉ S` and
`polyOfSubset (insert 0 S) = q`. -/
noncomputable def checkedByAddCayleyEquivAnnIdeal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ S)
    {q : ParityPolyRing ι} (hq : ParityPolyRing.polyOfSubset (insert 0 S) = q)
    [DecidableRel (addCayley (S : Set (ι → ZMod 2))).Adj] :
    (cosetParityMatrix (addCayley (S : Set (ι → ZMod 2)))).checkedBy ≃ₗ[ZMod 2]
      (ParityPolyRing.annIdeal q : Ideal (ParityPolyRing ι)) :=
  let heq : cosetParityMatrix (addCayley (S : Set (ι → ZMod 2))) = cosetMatrix (insert 0 S) := by
    convert (cosetMatrix_insert_zero_eq_cosetParityMatrix h0).symm
  let eMat : (cosetParityMatrix (addCayley (S : Set (ι → ZMod 2)))).checkedBy ≃ₗ[ZMod 2]
      (cosetMatrix (insert 0 S)).checkedBy :=
    LinearEquiv.ofEq _ _ (congrArg Matrix.checkedBy heq)
  let eAnn : (ParityPolyRing.annIdeal (ParityPolyRing.polyOfSubset (insert 0 S)) :
      Ideal (ParityPolyRing ι)) ≃ₗ[ZMod 2]
      (ParityPolyRing.annIdeal q : Ideal (ParityPolyRing ι)) :=
    { toFun := fun x ↦ ⟨x.1, hq ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hq ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  eMat.trans ((ParityPolyRing.checkedByCosetMatrixEquivAnn (insert 0 S)).trans eAnn)

@[simp, grind =]
theorem coe_checkedByAddCayleyEquivAnnIdeal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ S)
    {q : ParityPolyRing ι} (hq : ParityPolyRing.polyOfSubset (insert 0 S) = q)
    [DecidableRel (addCayley (S : Set (ι → ZMod 2))).Adj]
    (c : (cosetParityMatrix (addCayley (S : Set (ι → ZMod 2)))).checkedBy) :
    (checkedByAddCayleyEquivAnnIdeal h0 hq c : ParityPolyRing ι) =
      ParityPolyRing.wordSpaceEquiv ι c.1 :=
  rfl

@[simp, grind =]
theorem coe_checkedByAddCayleyEquivAnnIdeal_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ S)
    {q : ParityPolyRing ι} (hq : ParityPolyRing.polyOfSubset (insert 0 S) = q)
    [DecidableRel (addCayley (S : Set (ι → ZMod 2))).Adj]
    (y : (ParityPolyRing.annIdeal q : Ideal (ParityPolyRing ι))) :
    ((checkedByAddCayleyEquivAnnIdeal h0 hq).symm y : (ι → ZMod 2) → ZMod 2) =
      (ParityPolyRing.wordSpaceEquiv ι).symm y.1 :=
  rfl

/-- Equality between the Cayley-graph storage code rate and `idealRate (annIdeal q)` whenever
`0 ∉ S` and `polyOfSubset (insert 0 S) = q`. -/
theorem codeRate_checkedBy_addCayley_eq_idealRate_annIdeal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ S)
    {q : ParityPolyRing ι} (hq : ParityPolyRing.polyOfSubset (insert 0 S) = q)
    [DecidableRel (addCayley (S : Set (ι → ZMod 2))).Adj] :
    codeRate (ZMod 2) (cosetParityMatrix (addCayley (S : Set (ι → ZMod 2)))).checkedBy =
      ParityPolyRing.idealRate (ParityPolyRing.annIdeal q) := by
  have heq : cosetParityMatrix (addCayley (S : Set (ι → ZMod 2))) = cosetMatrix (insert 0 S) := by
    convert (cosetMatrix_insert_zero_eq_cosetParityMatrix h0).symm
  rw [heq, ParityPolyRing.codeRate_checkedBy_cosetMatrix_eq, hq, ParityPolyRing.idealRate_def]

end Papers.arxiv_2301_01668
