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

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2306_14734.WeakOrderBijection

/-!
# Rank-Decomposed Enumeration of Unit Fubini Rankings and Weak-Order Boolean Intervals

Formalizes the rank decomposition and closed-form enumerative formulas (including the Lah-number
specialization at rank `1`) for unit Fubini rankings and Boolean intervals in the right weak order
$W(\mathfrak{S}_n)$ from Elder, Harris, Kretschmann, and Martínez Mori (*Parking functions, Fubini
rankings, and Boolean intervals in the weak order of $\mathfrak{S}_n$*,
`arxiv_v2.tex`, Sections 1 and 5).

## Main declarations

* **Total and rank-decomposed cardinalities**:
  `card_weakBooleanIntervals_eq_card_unitFubiniRankings`,
  `card_weakBooleanIntervalsOfRank_eq_zero_of_lt`, `weakBooleanIntervals_eq_biUnion_rank`,
  `card_weakBooleanIntervals_eq_sum_rank`, `card_unitFubiniRankings_eq_sum_rank`.
* **Closed formula for rank-`k` Boolean intervals and specializations**:
  `two_pow_mul_card_weakBooleanIntervalsOfRank`, `two_pow_dvd_factorial_mul_choose`,
  `card_weakBooleanIntervalsOfRank_eq`, `card_weakBooleanIntervalsOfRank_eq_div_mul`,
  `card_weakBooleanIntervalsOfRank_cast`, `card_ufrRank_eq`, `card_ufrDistinctRanks_eq`,
  `card_weakBooleanIntervalsOfRank_eq_choose_mul_prod`, `card_weakBooleanIntervalsOfRank_zero`,
  `card_weakBooleanIntervalsOfRank_one`, `card_weakBooleanIntervalsOfRank_one_cast`,
  `card_weakBooleanIntervalsOfRank_one_eq_lahNumber`, `card_ufrDistinctRanks_one`,
  `card_ufrDistinctRanks_one_eq_lahNumber`, `card_weakBooleanIntervalsOfRank_two`,
  `card_weakBooleanIntervalsOfRank_two_cast`.

## Source correspondence

* `arxiv_v2.tex`:
  - Section 5 (`\label{cor:ofmain}` lines 802–804):
    `card_weakBooleanIntervals_eq_card_unitFubiniRankings`.
  - Section 1 (`\label{newFormulaThm}`, `\label{eq: f(n,k)}` lines 148–163) and Section 5
    (lines 844–873, including `\label{eq:864}` and the Lah-number remark):
    `two_pow_mul_card_weakBooleanIntervalsOfRank`, `card_weakBooleanIntervalsOfRank_eq_div_mul`,
    `card_weakBooleanIntervalsOfRank_cast`, `card_ufrDistinctRanks_eq`,
    `card_weakBooleanIntervalsOfRank_eq_choose_mul_prod`, `card_weakBooleanIntervalsOfRank_zero`,
    `card_weakBooleanIntervalsOfRank_one`, `card_weakBooleanIntervalsOfRank_one_cast`,
    `card_weakBooleanIntervalsOfRank_one_eq_lahNumber`, `card_ufrDistinctRanks_one`,
    `card_ufrDistinctRanks_one_eq_lahNumber`, `card_weakBooleanIntervalsOfRank_two`,
    `card_weakBooleanIntervalsOfRank_two_cast`.
-/

public section

namespace Papers.arxiv_2306_14734

open Combinatorics
open scoped Nat

/-! ### Total Boolean intervals and rank decomposition -/

section TotalAndRank

/-- The total number of Boolean intervals in the right weak order on `Equiv.Perm (Fin n)` equals
the number of unit Fubini rankings of length `n`. -/
theorem card_weakBooleanIntervals_eq_card_unitFubiniRankings (n : ℕ) :
    (weakBooleanIntervals n).card = (unitFubiniRankings n).card := by
  have h := Fintype.card_congr (ufrEquivWeakBooleanInterval n)
  rw [Fintype.card_coe, Fintype.card_coe] at h
  exact h.symm

/-- There are no Boolean intervals of rank `k` in `W(S_n)` when `n < 2 * k`. -/
theorem card_weakBooleanIntervalsOfRank_eq_zero_of_lt {n k : ℕ} (hk : n < 2 * k) :
    (weakBooleanIntervalsOfRank n k).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨v, w⟩ hp
  obtain ⟨I, _, hnc, rfl, _⟩ := isWeakBooleanIntervalOfRank_iff.mp
    (mem_weakBooleanIntervalsOfRank.mp hp)
  have hle := two_mul_card_le_of_isNonconsecutive hnc
  omega

/-- `weakBooleanIntervals n` is the disjoint union of `weakBooleanIntervalsOfRank n k` for
`k ∈ Finset.range (n / 2 + 1)`. -/
theorem weakBooleanIntervals_eq_biUnion_rank (n : ℕ) :
    weakBooleanIntervals n =
      (Finset.range (n / 2 + 1)).biUnion (weakBooleanIntervalsOfRank n) := by
  ext ⟨v, w⟩
  simp only [mem_weakBooleanIntervals, Finset.mem_biUnion, Finset.mem_range,
    mem_weakBooleanIntervalsOfRank]
  constructor
  · intro hvw
    obtain ⟨I, hsub, hnc, hw⟩ := isWeakBooleanInterval_iff.mp hvw
    have hle := two_mul_card_le_of_isNonconsecutive hnc
    exact ⟨I.card, by omega, isWeakBooleanIntervalOfRank_iff.mpr ⟨I, hsub, hnc, rfl, hw⟩⟩
  · rintro ⟨k, _, hvw⟩
    obtain ⟨I, hsub, hnc, _, hw⟩ := isWeakBooleanIntervalOfRank_iff.mp hvw
    exact isWeakBooleanInterval_iff.mpr ⟨I, hsub, hnc, hw⟩

private theorem pairwiseDisjoint_weakBooleanIntervalsOfRank (n : ℕ) :
    ((Finset.range (n / 2 + 1) : Set ℕ)).PairwiseDisjoint (weakBooleanIntervalsOfRank n) := by
  intro k₁ _ k₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  rintro ⟨v, w⟩ h1 h2
  have hk₁ := ((isWeakBooleanIntervalOfRank_def k₁ v w).mp (mem_weakBooleanIntervalsOfRank.mp h1)).2
  have hk₂ := ((isWeakBooleanIntervalOfRank_def k₂ v w).mp (mem_weakBooleanIntervalsOfRank.mp h2)).2
  exact hne (hk₁.eq_of_isBooleanPosetOfRank hk₂)

/-- The total number of Boolean intervals in `W(S_n)` equals the sum over `k < n / 2 + 1` of the
numbers of Boolean intervals of rank `k`. -/
theorem card_weakBooleanIntervals_eq_sum_rank (n : ℕ) :
    (weakBooleanIntervals n).card =
      ∑ k ∈ Finset.range (n / 2 + 1), (weakBooleanIntervalsOfRank n k).card := by
  rw [weakBooleanIntervals_eq_biUnion_rank,
    Finset.card_biUnion (fun k₁ hk₁ k₂ hk₂ hne ↦
      pairwiseDisjoint_weakBooleanIntervalsOfRank n hk₁ hk₂ hne)]

/-- The number of unit Fubini rankings of length `n` equals the sum over `k < n / 2 + 1` of the
counts of unit Fubini rankings with `(Finset.univ.image α).card + k = n`. -/
theorem card_unitFubiniRankings_eq_sum_rank (n : ℕ) :
    (unitFubiniRankings n).card =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ((unitFubiniRankings n).filter fun α ↦ (Finset.univ.image α).card + k = n).card := by
  rw [← card_weakBooleanIntervals_eq_card_unitFubiniRankings,
    card_weakBooleanIntervals_eq_sum_rank]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (card_ufrRank_eq_card_weakBooleanIntervalsOfRank n k).symm

end TotalAndRank

/-! ### Closed formula for rank-`k` Boolean intervals -/

section RankFormula

private def ufrShift {m : ℕ} (S : Finset (Fin m)) (j : Fin m) : ℕ :=
  (S.filter (· < j)).card

private lemma ufrShift_add_le {n k : ℕ} {S : Finset (Fin (n - k))} (hS : S.card = k)
    (j : Fin (n - k)) :
    j.1 + ufrShift S j + (if j ∈ S then 1 else 0) < n := by
  have hcard : ufrShift S j + (if j ∈ S then 1 else 0) ≤ S.card := by
    split_ifs with hj
    · have hsub : insert j (S.filter (· < j)) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hj
        · exact (Finset.mem_filter.mp hx').1
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem (by simp [Finset.mem_filter])] at hle
    · rw [add_zero]
      exact Finset.card_le_card (Finset.filter_subset _ _)
  have hjlt := j.isLt
  omega

private def ufrSpot {n k : ℕ} (S : Finset (Fin (n - k))) (hS : S.card = k)
    (j : Fin (n - k)) : Fin n :=
  ⟨j.1 + ufrShift S j, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (ufrShift_add_le hS j)⟩

private lemma ufrSpot_strictMono {n k : ℕ} (S : Finset (Fin (n - k))) (hS : S.card = k) :
    StrictMono (ufrSpot S hS) := by
  intro j₁ j₂ hj
  have hsub : S.filter (· < j₁) ⊆ S.filter (· < j₂) := fun x hx ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hj⟩
  have hle : ufrShift S j₁ ≤ ufrShift S j₂ := Finset.card_le_card hsub
  change j₁.1 + ufrShift S j₁ < j₂.1 + ufrShift S j₂
  have hlt := Fin.lt_def.mp hj
  omega

private lemma sum_filter_lt_ite_two_one {m : ℕ} (S : Finset (Fin m)) (j : Fin m) :
    ∑ r ∈ Finset.univ.filter (· < j), (if r ∈ S then 2 else 1) = j.1 + ufrShift S j := by
  have hrew : ∀ r : Fin m, (if r ∈ S then 2 else 1) = 1 + (if r ∈ S then 1 else 0) :=
    fun r ↦ by split_ifs <;> rfl
  simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard_lt : (Finset.univ.filter fun r : Fin m ↦ r < j).card = j.1 := by
    calc (Finset.univ.filter fun r : Fin m ↦ r < j).card
        = (Finset.range j.1).card := Finset.card_bij (fun r _ ↦ r.1)
            (fun r hr ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hr).2))
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun x hx ↦ ⟨⟨x, (Finset.mem_range.mp hx).trans j.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
      _ = j.1 := Finset.card_range j.1
  have hsum_ite :
      ∑ r ∈ Finset.univ.filter (· < j), (if r ∈ S then 1 else 0) = ufrShift S j := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext r; simp [and_comm]
  rw [hcard_lt, hsum_ite]

private noncomputable def ufrCount {n k : ℕ} (S : Finset (Fin (n - k))) (hS : S.card = k) :
    Fin n →₀ ℕ :=
  ∑ j : Fin (n - k), Finsupp.single (ufrSpot S hS j) (if j ∈ S then 2 else 1)

private lemma ufrCount_apply_ufrSpot {n k : ℕ} (S : Finset (Fin (n - k))) (hS : S.card = k)
    (j : Fin (n - k)) :
    ufrCount S hS (ufrSpot S hS j) = if j ∈ S then 2 else 1 := by
  rw [ufrCount, Finset.sum_apply', Finset.sum_eq_single j]
  · simp
  · intro r _ hrj
    exact Finsupp.single_eq_of_ne fun h ↦ hrj ((ufrSpot_strictMono S hS).injective h.symm)
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma ufrCount_apply_of_notMem {n k : ℕ} (S : Finset (Fin (n - k))) (hS : S.card = k)
    {v : Fin n} (hv : ∀ j : Fin (n - k), v ≠ ufrSpot S hS j) :
    ufrCount S hS v = 0 := by
  rw [ufrCount, Finset.sum_apply']
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact Finsupp.single_eq_of_ne (hv j)

private lemma ufrCount_le_two {n k : ℕ} (S : Finset (Fin (n - k))) (hS : S.card = k) (v : Fin n) :
    ufrCount S hS v ≤ 2 := by
  by_cases hv : ∃ j, v = ufrSpot S hS j
  · obtain ⟨j, rfl⟩ := hv
    rw [ufrCount_apply_ufrSpot]
    split_ifs <;> omega
  · push Not at hv
    rw [ufrCount_apply_of_notMem S hS hv]
    exact Nat.zero_le _

private lemma degree_ufrCount {n k : ℕ} (hm : 2 * k ≤ n) (S : Finset (Fin (n - k)))
    (hS : S.card = k) :
    (ufrCount S hS).degree = n := by
  rw [Finsupp.degree_eq_sum]
  simp_rw [ufrCount, Finset.sum_apply']
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin (n - k),
      (∑ v : Fin n, Finsupp.single (ufrSpot S hS j) (if j ∈ S then 2 else 1) v) =
        1 + (if j ∈ S then 1 else 0) := fun j ↦ by
    rw [Finset.sum_eq_single (ufrSpot S hS j)]
    · simp; split_ifs <;> omega
    · intro v _ hv; exact Finsupp.single_eq_of_ne hv
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcf : (Finset.univ : Finset (Fin (n - k))).card = n - k := Fintype.card_fin (n - k)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hcf, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
    show (Finset.univ.filter fun j : Fin (n - k) ↦ j ∈ S) = S from by ext j; simp, hS]
  omega

private lemma prod_factorial_ufrCount {n k : ℕ} (S : Finset (Fin (n - k))) (hS : S.card = k) :
    ((ufrCount S hS).prod fun _ m ↦ m !) = 2 ^ k := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero)]
  let img : Finset (Fin n) := Finset.univ.image (ufrSpot S hS)
  have hout : ∀ v : Fin n, v ∈ Finset.univ → v ∉ img → (ufrCount S hS v)! = 1 := fun v _ hv ↦ by
    have hnot : ∀ j : Fin (n - k), v ≠ ufrSpot S hS j := fun j heq ↦
      hv (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq.symm⟩)
    rw [ufrCount_apply_of_notMem S hS hnot, Nat.factorial_zero]
  rw [← Finset.prod_subset (Finset.subset_univ img) hout,
    Finset.prod_image (fun _ _ _ _ h ↦ (ufrSpot_strictMono S hS).injective h)]
  have hfac : ∀ j : Fin (n - k), (ufrCount S hS (ufrSpot S hS j))! =
      if j ∈ S then 2 else 1 := fun j ↦ by
    rw [ufrCount_apply_ufrSpot]
    split_ifs <;> rfl
  simp_rw [hfac, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  rw [show (Finset.univ.filter fun j : Fin (n - k) ↦ j ∈ S) = S from by ext j; simp, hS]

private lemma card_image_filter_lt {m n : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) (j : Fin m) :
    ((Finset.univ.image f).filter (· < f j)).card = j.1 := by
  have heq : (Finset.univ.image f).filter (· < f j) = (Finset.univ.filter (· < j)).image f := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨r, rfl⟩, hr⟩
      exact ⟨r, hf.lt_iff_lt.mp hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r, rfl⟩, hf hr⟩
  rw [heq, Finset.card_image_of_injective _ hf.injective]
  exact Finset.card_bij (fun r _ ↦ r.1)
    (fun r hr ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hr).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_range.mp hx).trans j.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩) |>.trans
    (Finset.card_range j.1)

private lemma strictMono_eq_of_image_eq {m n : ℕ} {f g : Fin m → Fin n}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  funext j
  have hmem : f j ∈ Finset.univ.image g := himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
  have hcard : j.1 = r.1 := by
    rw [← card_image_filter_lt hf j, ← hr, himg, card_image_filter_lt hg r]
  rw [← hr, Fin.ext hcard]

private lemma ufrCount_injOn {n k : ℕ} {S₁ S₂ : Finset (Fin (n - k))}
    (h₁ : S₁.card = k) (h₂ : S₂.card = k) (heq : ufrCount S₁ h₁ = ufrCount S₂ h₂) :
    S₁ = S₂ := by
  have himg : Finset.univ.image (ufrSpot S₁ h₁) = Finset.univ.image (ufrSpot S₂ h₂) := by
    have hiff : ∀ S (hS : S.card = k) (v : Fin n),
        v ∈ Finset.univ.image (ufrSpot S hS) ↔ 0 < ufrCount S hS v := by
      intro S hS v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        rw [ufrCount_apply_ufrSpot]
        split_ifs <;> omega
      · intro hpos
        by_contra hno
        push Not at hno
        rw [ufrCount_apply_of_notMem S hS fun j hj ↦ hno j hj.symm] at hpos
        omega
    ext v
    rw [hiff S₁ h₁ v, hiff S₂ h₂ v, heq]
  have hf := strictMono_eq_of_image_eq (ufrSpot_strictMono S₁ h₁) (ufrSpot_strictMono S₂ h₂) himg
  ext j
  have hv := congrArg (fun c : Fin n →₀ ℕ ↦ c (ufrSpot S₁ h₁ j) = 2) heq
  have hv' : ufrCount S₁ h₁ (ufrSpot S₁ h₁ j) = 2 ↔ ufrCount S₂ h₂ (ufrSpot S₂ h₂ j) = 2 := by
    simpa [hf] using hv
  rw [ufrCount_apply_ufrSpot, ufrCount_apply_ufrSpot] at hv'
  simpa using hv'

private lemma mem_ufrRank_mp {n k : ℕ} {α : Fin n → Fin n}
    (hα_mem : α ∈ unitFubiniRankings n) (hrank : (Finset.univ.image α).card + k = n) :
    ∃ (S : Finset (Fin (n - k))) (hS : S.card = k), occupationCount α = ufrCount S hS := by
  have hα := mem_unitFubiniRankings.mp hα_mem
  let V : Finset (Fin n) := Finset.univ.image α
  have hV_card : V.card = n - k := by dsimp [V]; omega
  let e : Fin (n - k) ≃o V := V.orderIsoOfFin hV_card
  let S : Finset (Fin (n - k)) := Finset.univ.filter fun j ↦ prefCount α (e j).1 = 2
  have hpref_sum_V : ∑ j : Fin (n - k), prefCount α (e j).1 = n := by
    have h1 : ∑ j : Fin (n - k), prefCount α (e j).1 = ∑ v ∈ V, prefCount α v :=
      Finset.sum_bij (fun j _ ↦ (e j).1) (fun j _ ↦ (e j).2)
        (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
        (fun v hv ↦ ⟨e.symm ⟨v, hv⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
    have h2 : ∑ v ∈ V, prefCount α v = ∑ v : Fin n, prefCount α v := by
      refine Finset.sum_subset (Finset.subset_univ V) fun v _ hv ↦ ?_
      rw [prefCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      exact hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    rw [h1, h2, sum_prefCount]
  have hpref_e : ∀ j : Fin (n - k), prefCount α (e j).1 = if j ∈ S then 2 else 1 := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e j).2
    have hpos : 0 < prefCount α (e j).1 := by
      rw [prefCount_def]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hle := hα.prefCount_le_two (e j).1
    split_ifs with hjS
    · exact (Finset.mem_filter.mp hjS).2
    · have hne : prefCount α (e j).1 ≠ 2 :=
        fun h ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
  have hS_card : S.card = k := by
    have hsum : ∑ j : Fin (n - k), (1 + (if j ∈ S then 1 else 0)) =
        ∑ j : Fin (n - k), prefCount α (e j).1 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hpref_e j]; split_ifs <;> rfl
    rw [hpref_sum_V] at hsum
    have hcf : (Finset.univ : Finset (Fin (n - k))).card = n - k := Fintype.card_fin (n - k)
    rw [Finset.sum_add_distrib, Finset.sum_const, hcf, smul_eq_mul, mul_one,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
      show (Finset.univ.filter fun j : Fin (n - k) ↦ j ∈ S) = S from by ext j; simp] at hsum
    omega
  have he_eq : ∀ j : Fin (n - k), (e j).1 = ufrSpot S hS_card j := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e j).2
    have hfr := isFubiniRanking_iff.mp hα.isFubiniRanking i
    rw [hi, ← sum_prefCount_lt] at hfr
    have hsub_sum : ∑ v ∈ Finset.univ.filter (· < (e j).1), prefCount α v =
        ∑ v ∈ V.filter (· < (e j).1), prefCount α v := by
      refine (Finset.sum_subset (fun v hv ↦ ?_) fun v hv hvV ↦ ?_).symm
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      · obtain ⟨_, hvt⟩ := Finset.mem_filter.mp hv
        rw [prefCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro c hc
        exact hvV (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨c, Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩, hvt⟩)
    have hV_sum : ∑ v ∈ V.filter (· < (e j).1), prefCount α v =
        ∑ r ∈ Finset.univ.filter (· < j), prefCount α (e r).1 := by
      refine (Finset.sum_bij (fun r _ ↦ (e r).1)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨(e r).2, e.strictMono (Finset.mem_filter.mp hr).2⟩)
        (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)).symm
      obtain ⟨hvV, hvt⟩ := Finset.mem_filter.mp hv
      refine ⟨e.symm ⟨v, hvV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      exact Subtype.mk_lt_mk.mpr hvt
    rw [hsub_sum, hV_sum] at hfr
    have hsum_ite : ∑ r ∈ Finset.univ.filter (· < j), prefCount α (e r).1 =
        j.1 + ufrShift S j := by
      rw [← sum_filter_lt_ite_two_one S j]
      exact Finset.sum_congr rfl fun r _ ↦ hpref_e r
    exact Fin.ext (hfr.trans hsum_ite)
  refine ⟨S, hS_card, ?_⟩
  ext v
  rw [← prefCount_eq_occupationCount]
  by_cases hv : ∃ j : Fin (n - k), v = ufrSpot S hS_card j
  · obtain ⟨j, rfl⟩ := hv
    rw [← he_eq j, hpref_e j, he_eq j, ufrCount_apply_ufrSpot]
  · push Not at hv
    have hvV : v ∉ V := fun hv_mem ↦
      hv (e.symm ⟨v, hv_mem⟩) ((show v = (e (e.symm ⟨v, hv_mem⟩)).1 by simp).trans (he_eq _))
    rw [ufrCount_apply_of_notMem S hS_card hv, prefCount_def, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro i hi
    exact hvV (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)

private lemma mem_ufrRank_mpr {n k : ℕ} (hm : 2 * k ≤ n) {α : Fin n → Fin n}
    (S : Finset (Fin (n - k))) (hS : S.card = k) (hocc : occupationCount α = ufrCount S hS) :
    α ∈ unitFubiniRankings n ∧ (Finset.univ.image α).card + k = n := by
  have hpref : ∀ v : Fin n, prefCount α v = ufrCount S hS v := fun v ↦ by
    rw [prefCount_eq_occupationCount, hocc]
  have hfr : IsFubiniRanking α := by
    rw [isFubiniRanking_iff]
    intro i
    have hpos : 0 < ufrCount S hS (α i) := by
      rw [← hpref, prefCount_def]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hex : ∃ j : Fin (n - k), α i = ufrSpot S hS j := by
      by_contra hno
      push Not at hno
      rw [ufrCount_apply_of_notMem S hS hno] at hpos
      omega
    obtain ⟨j, hj⟩ := hex
    have hcard : (Finset.univ.filter fun c : Fin n ↦ α c < α i).card =
        ∑ v ∈ Finset.univ.filter (· < α i), ufrCount S hS v := by
      rw [← sum_prefCount_lt]
      exact Finset.sum_congr rfl fun v _ ↦ hpref v
    have hsum_spot : ∑ r ∈ Finset.univ.filter (· < j), ufrCount S hS (ufrSpot S hS r) =
        ∑ v ∈ Finset.univ.filter (· < ufrSpot S hS j), ufrCount S hS v := by
      rw [← Finset.sum_image (f := fun v ↦ ufrCount S hS v)
        (fun _ _ _ _ h ↦ (ufrSpot_strictMono S hS).injective h)]
      refine Finset.sum_subset (fun v hv ↦ ?_) (fun v _ hv_not ↦ ?_)
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ufrSpot_strictMono S hS (Finset.mem_filter.mp hr).2⟩
      · refine ufrCount_apply_of_notMem S hS fun r hr ↦ hv_not ?_
        obtain ⟨_, hv_lt⟩ := Finset.mem_filter.mp ‹v ∈ Finset.univ.filter (· < ufrSpot S hS j)›
        refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hr.symm⟩
        exact (ufrSpot_strictMono S hS).lt_iff_lt.mp (hr ▸ hv_lt)
    rw [hcard, hj, ← hsum_spot]
    simp_rw [ufrCount_apply_ufrSpot]
    exact (sum_filter_lt_ite_two_one S j).symm
  have hufr : IsUnitFubiniRanking α :=
    (isUnitFubiniRanking_iff_isFubiniRanking_and_prefCount_le_two α).mpr
      ⟨hfr, fun v ↦ hpref v ▸ ufrCount_le_two S hS v⟩
  have himg : Finset.univ.image α = Finset.univ.image (ufrSpot S hS) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hpos : 0 < ufrCount S hS (α i) := by
        rw [← hpref, prefCount_def]
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      by_contra hno
      push Not at hno
      rw [ufrCount_apply_of_notMem S hS fun j hj ↦ hno j hj.symm] at hpos
      omega
    · rintro ⟨j, rfl⟩
      have hpos : 0 < prefCount α (ufrSpot S hS j) := by
        rw [hpref, ufrCount_apply_ufrSpot]; split_ifs <;> omega
      rw [prefCount_def] at hpos
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hcard_img : (Finset.univ.image α).card = n - k := by
    rw [himg, Finset.card_image_of_injective _ (ufrSpot_strictMono S hS).injective,
      Finset.card_univ, Fintype.card_fin]
  exact ⟨mem_unitFubiniRankings.mpr hufr, by omega⟩

private lemma mem_ufrRank_iff_exists_ufrCount {n k : ℕ} (hm : 2 * k ≤ n) (α : Fin n → Fin n) :
    (α ∈ unitFubiniRankings n ∧ (Finset.univ.image α).card + k = n) ↔
      ∃ (S : Finset (Fin (n - k))) (hS : S.card = k), occupationCount α = ufrCount S hS :=
  ⟨fun ⟨hα, hrank⟩ ↦ mem_ufrRank_mp hα hrank, fun ⟨S, hS, hocc⟩ ↦ mem_ufrRank_mpr hm S hS hocc⟩

/-- Multiplicative form of the rank-`k` Boolean interval count (valid for all `n, k : ℕ`):
`2 ^ k * (weakBooleanIntervalsOfRank n k).card = n ! * (n - k).choose k`. -/
theorem two_pow_mul_card_weakBooleanIntervalsOfRank (n k : ℕ) :
    2 ^ k * (weakBooleanIntervalsOfRank n k).card = n ! * (n - k).choose k := by
  by_cases hm : 2 * k ≤ n
  · rw [← card_ufrRank_eq_card_weakBooleanIntervalsOfRank]
    let P := (Finset.univ : Finset (Fin (n - k))).powersetCard k
    let fiber (S : Finset (Fin (n - k))) : Finset (Fin n → Fin n) :=
      if hS : S ∈ P then
        Finset.univ.filter fun α ↦ occupationCount α = ufrCount S (Finset.mem_powersetCard.mp hS).2
      else ∅
    have hfiber_eq : ∀ (S : Finset (Fin (n - k))) (hS : S ∈ P),
        fiber S = Finset.univ.filter fun α ↦
          occupationCount α = ufrCount S (Finset.mem_powersetCard.mp hS).2 := by
      intro S hS
      dsimp [fiber]
      split_ifs
      rfl
    have hdecomp :
        (unitFubiniRankings n).filter (fun α ↦ (Finset.univ.image α).card + k = n) =
          P.biUnion fiber := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_biUnion, mem_ufrRank_iff_exists_ufrCount hm]
      constructor
      · rintro ⟨S, hS, hocc⟩
        have hSP : S ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
        refine ⟨S, hSP, ?_⟩
        rw [hfiber_eq S hSP, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hocc⟩
      · rintro ⟨S, hSP, hmem⟩
        rw [hfiber_eq S hSP, Finset.mem_filter] at hmem
        exact ⟨S, (Finset.mem_powersetCard.mp hSP).2, hmem.2⟩
    have hdisj : (P : Set (Finset (Fin (n - k)))).PairwiseDisjoint fiber := by
      intro S₁ hS₁ S₂ hS₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro α ha1 ha2
      rw [hfiber_eq S₁ (Finset.mem_coe.mp hS₁), Finset.mem_filter] at ha1
      rw [hfiber_eq S₂ (Finset.mem_coe.mp hS₂), Finset.mem_filter] at ha2
      exact hne (ufrCount_injOn (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₁)).2
        (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS₂)).2 (ha1.2.symm.trans ha2.2))
    have hcard_fiber : ∀ S ∈ P, 2 ^ k * (fiber S).card = n ! := by
      intro S hS
      have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hmult :=
        card_filter_occupationCount_eq (ufrCount S hS_card) (degree_ufrCount hm S hS_card)
      rw [prod_factorial_ufrCount, mul_comm] at hmult
      rw [hfiber_eq S hS]
      exact hmult
    have hsum :
        2 ^ k * ((unitFubiniRankings n).filter fun α ↦ (Finset.univ.image α).card + k = n).card =
          ∑ _S ∈ P, n ! := by
      rw [hdecomp, Finset.card_biUnion hdisj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S hS ↦ hcard_fiber S hS
    rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, mul_comm]
  · have hlt : n < 2 * k := by omega
    rw [card_weakBooleanIntervalsOfRank_eq_zero_of_lt hlt, mul_zero,
      Nat.choose_eq_zero_of_lt (by omega : n - k < k), mul_zero]

/-- Divisibility `2 ^ k ∣ n ! * (n - k).choose k` for all `n, k : ℕ`. -/
theorem two_pow_dvd_factorial_mul_choose (n k : ℕ) : 2 ^ k ∣ n ! * (n - k).choose k :=
  ⟨(weakBooleanIntervalsOfRank n k).card, (two_pow_mul_card_weakBooleanIntervalsOfRank n k).symm⟩

private lemma two_pow_dvd_factorial_two_mul (k : ℕ) : 2 ^ k ∣ (2 * k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (2 * (k + 1))! = 2 * ((k + 1) * (2 * k + 1) * (2 * k)!) := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [pow_succ', hmul]
    exact mul_dvd_mul_left 2 (dvd_mul_of_dvd_right ih _)

private lemma two_pow_dvd_factorial_of_two_mul_le {n k : ℕ} (hm : 2 * k ≤ n) : 2 ^ k ∣ n ! :=
  (two_pow_dvd_factorial_two_mul k).trans (Nat.factorial_dvd_factorial hm)

/-- Closed formula for `(weakBooleanIntervalsOfRank n k).card` in `ℕ` using division before
multiplication: `(weakBooleanIntervalsOfRank n k).card = n ! * (n - k).choose k / 2 ^ k`. -/
theorem card_weakBooleanIntervalsOfRank_eq (n k : ℕ) :
    (weakBooleanIntervalsOfRank n k).card = n ! * (n - k).choose k / 2 ^ k := by
  rw [← two_pow_mul_card_weakBooleanIntervalsOfRank,
    Nat.mul_div_cancel_left _ (pow_pos (by decide : 0 < 2) k)]

/-- Exact rank-`k` Boolean interval count in `ℕ` with factorial division first, valid for all
`n, k : ℕ`: `(weakBooleanIntervalsOfRank n k).card = (n ! / 2 ^ k) * (n - k).choose k`. -/
theorem card_weakBooleanIntervalsOfRank_eq_div_mul (n k : ℕ) :
    (weakBooleanIntervalsOfRank n k).card = (n ! / 2 ^ k) * (n - k).choose k := by
  by_cases hm : 2 * k ≤ n
  · have hdvd := two_pow_dvd_factorial_of_two_mul_le hm
    have hmul : 2 ^ k * ((n ! / 2 ^ k) * (n - k).choose k) =
        2 ^ k * (weakBooleanIntervalsOfRank n k).card := by
      rw [← mul_assoc, Nat.mul_div_cancel' hdvd, two_pow_mul_card_weakBooleanIntervalsOfRank]
    exact (Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) k) hmul).symm
  · have hlt : n < 2 * k := by omega
    rw [card_weakBooleanIntervalsOfRank_eq_zero_of_lt hlt,
      Nat.choose_eq_zero_of_lt (by omega : n - k < k), mul_zero]

/-- Rank-`k` Boolean interval count in any field `K` of characteristic `0` (valid for all
`n, k : ℕ`):
`((weakBooleanIntervalsOfRank n k).card : K) = (n ! : K) / 2 ^ k * ((n - k).choose k : K)`. -/
theorem card_weakBooleanIntervalsOfRank_cast {K : Type*} [Field K] [CharZero K] (n k : ℕ) :
    ((weakBooleanIntervalsOfRank n k).card : K) =
      (n ! : K) / (2 : K) ^ k * ((n - k).choose k : K) := by
  have hcast : ((2 ^ k * (weakBooleanIntervalsOfRank n k).card : ℕ) : K) =
      ((n ! * (n - k).choose k : ℕ) : K) :=
    congrArg (Nat.cast : ℕ → K) (two_pow_mul_card_weakBooleanIntervalsOfRank n k)
  push_cast at hcast
  have h2k : (2 : K) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [div_mul_eq_mul_div, eq_div_iff h2k, mul_comm _ ((2 : K) ^ k), hcast]

/-- Closed formula for unit Fubini rankings of length `n` with `c + k = n` distinct ranks
(valid for all `n, k : ℕ`). -/
theorem card_ufrRank_eq (n k : ℕ) :
    ((unitFubiniRankings n).filter fun α ↦ (Finset.univ.image α).card + k = n).card =
      (n ! / 2 ^ k) * (n - k).choose k :=
  (card_ufrRank_eq_card_weakBooleanIntervalsOfRank n k).trans
    (card_weakBooleanIntervalsOfRank_eq_div_mul n k)

/-- For `0 < n`, the number of unit Fubini rankings of length `n` with `n - k` distinct ranks is
`(n ! / 2 ^ k) * (n - k).choose k`. -/
theorem card_ufrDistinctRanks_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((unitFubiniRankings n).filter fun α ↦ (Finset.univ.image α).card = n - k).card =
      (n ! / 2 ^ k) * (n - k).choose k :=
  (card_ufrDistinctRanks_eq_card_weakBooleanIntervalsOfRank hn k).trans
    (card_weakBooleanIntervalsOfRank_eq_div_mul n k)

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  have hev := Nat.even_mul_pred_self m
  rw [Nat.choose_two_right, Nat.mul_div_cancel' hev.two_dvd]

private lemma two_pow_mul_factorial_mul_prod_choose_two {n k : ℕ} (hm : 2 * k ≤ n) :
    2 ^ k * ((n - 2 * k)! * ∏ i ∈ Finset.range k, (n - 2 * i).choose 2) = n ! := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
    have htwo : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := two_mul_choose_two (m + 2)
    have hfac : (m + 2)! = (m + 2) * (m + 1) * m ! := by simp [Nat.factorial_succ]; ring
    have hprod_succ :
        ∏ i ∈ Finset.range (k + 1), (m + 2 - 2 * i).choose 2 =
          (m + 2).choose 2 * ∏ i ∈ Finset.range k, (m - 2 * i).choose 2 := by
      rw [Finset.prod_range_succ', mul_zero, tsub_zero, mul_comm]
      exact congrArg _ (Finset.prod_congr rfl fun i _ ↦
        congrArg (fun x ↦ Nat.choose x 2) (by omega))
    have ih_m := ih (n := m) (by omega)
    rw [hprod_succ, show m + 2 - 2 * (k + 1) = m - 2 * k from by omega, pow_succ']
    calc 2 * 2 ^ k * ((m - 2 * k)! *
          ((m + 2).choose 2 * ∏ i ∈ Finset.range k, (m - 2 * i).choose 2))
        = (2 * (m + 2).choose 2) *
            (2 ^ k * ((m - 2 * k)! * ∏ i ∈ Finset.range k, (m - 2 * i).choose 2)) := by
          ring
      _ = (m + 2) * (m + 1) * m ! := by rw [htwo, ih_m]
      _ = (m + 2)! := hfac.symm

/-- Sequential-block product formula for rank-`k` Boolean intervals:
`(weakBooleanIntervalsOfRank n k).card` equals
`(n - k).choose k * (n - 2 * k)! * ∏ i ∈ Finset.range k, (n - 2 * i).choose 2`. -/
theorem card_weakBooleanIntervalsOfRank_eq_choose_mul_prod (n k : ℕ) :
    (weakBooleanIntervalsOfRank n k).card =
      (n - k).choose k * (n - 2 * k)! * ∏ i ∈ Finset.range k, (n - 2 * i).choose 2 := by
  by_cases hm : 2 * k ≤ n
  · have hmul : 2 ^ k *
        ((n - k).choose k * (n - 2 * k)! * ∏ i ∈ Finset.range k, (n - 2 * i).choose 2) =
        2 ^ k * (weakBooleanIntervalsOfRank n k).card := by
      calc 2 ^ k * ((n - k).choose k * (n - 2 * k)! * ∏ i ∈ Finset.range k, (n - 2 * i).choose 2)
          = (2 ^ k * ((n - 2 * k)! * ∏ i ∈ Finset.range k, (n - 2 * i).choose 2)) *
              (n - k).choose k := by ring
        _ = n ! * (n - k).choose k := by rw [two_pow_mul_factorial_mul_prod_choose_two hm]
        _ = 2 ^ k * (weakBooleanIntervalsOfRank n k).card :=
            (two_pow_mul_card_weakBooleanIntervalsOfRank n k).symm
    exact (Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) k) hmul).symm
  · have hlt : n < 2 * k := by omega
    rw [card_weakBooleanIntervalsOfRank_eq_zero_of_lt hlt,
      Nat.choose_eq_zero_of_lt (by omega : n - k < k), zero_mul, zero_mul]

/-- Specialization `k = 0`: the number of rank-`0` Boolean intervals in `W(S_n)` is `n!`. -/
theorem card_weakBooleanIntervalsOfRank_zero (n : ℕ) :
    (weakBooleanIntervalsOfRank n 0).card = n ! := by
  simp [card_weakBooleanIntervalsOfRank_eq_div_mul]

/-- Specialization `k = 1` in `ℕ`: the number of rank-`1` Boolean intervals (edges) in `W(S_n)`
is `n! * (n - 1) / 2` (Lah numbers). -/
theorem card_weakBooleanIntervalsOfRank_one (n : ℕ) :
    (weakBooleanIntervalsOfRank n 1).card = n ! * (n - 1) / 2 := by
  rw [card_weakBooleanIntervalsOfRank_eq]; simp

/-- Specialization `k = 1` in a field `K` of characteristic `0` (requiring `1 ≤ n`):
`((weakBooleanIntervalsOfRank n 1).card : K) = (n ! : K) * ((n : K) - 1) / 2`. -/
theorem card_weakBooleanIntervalsOfRank_one_cast {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) :
    ((weakBooleanIntervalsOfRank n 1).card : K) = (n ! : K) * ((n : K) - 1) / 2 := by
  rw [card_weakBooleanIntervalsOfRank_cast]
  simp [Nat.cast_sub hn]
  ring

/-- Specialization `k = 1` in terms of Lah numbers: `(weakBooleanIntervalsOfRank n 1).card` equals
the unsigned Lah number `Nat.lahNumber n 2` (OEIS A001286 shifted). -/
theorem card_weakBooleanIntervalsOfRank_one_eq_lahNumber (n : ℕ) :
    (weakBooleanIntervalsOfRank n 1).card = Nat.lahNumber n 2 := by
  by_cases hn : n < 2
  · rw [card_weakBooleanIntervalsOfRank_eq_zero_of_lt (by omega : n < 2 * 1),
      Nat.lahNumber_eq_zero_of_lt hn]
  · have h1 : 2 * (weakBooleanIntervalsOfRank n 1).card = n ! * (n - 1) := by
      have h := two_pow_mul_card_weakBooleanIntervalsOfRank n 1
      rwa [pow_one, Nat.choose_one_right] at h
    have h2 : 2 * Nat.lahNumber n 2 = n ! * (n - 1) := by
      have h := Nat.factorial_mul_lahNumber (by omega : 1 ≤ n) (by omega : 1 ≤ 2)
      rwa [show (2 : ℕ)! = 2 from by decide, show (2 - 1 : ℕ) = 1 from rfl,
        Nat.choose_one_right] at h
    exact Nat.mul_left_cancel (by decide : 0 < 2) (h1.trans h2.symm)

/-- Unit Fubini rankings of length `n ≥ 1` with `n - 1` distinct ranks are enumerated by the Lah
numbers `n! * (n - 1) / 2`. -/
theorem card_ufrDistinctRanks_one {n : ℕ} (hn : 1 ≤ n) :
    ((unitFubiniRankings n).filter fun α ↦ (Finset.univ.image α).card = n - 1).card =
      n ! * (n - 1) / 2 := by
  rw [card_ufrDistinctRanks_eq_card_weakBooleanIntervalsOfRank (by omega) 1,
    card_weakBooleanIntervalsOfRank_one]

/-- Unit Fubini rankings of length `n ≥ 1` with `n - 1` distinct ranks are enumerated by the Lah
numbers `Nat.lahNumber n 2`. -/
theorem card_ufrDistinctRanks_one_eq_lahNumber {n : ℕ} (hn : 1 ≤ n) :
    ((unitFubiniRankings n).filter fun α ↦ (Finset.univ.image α).card = n - 1).card =
      Nat.lahNumber n 2 := by
  rw [card_ufrDistinctRanks_eq_card_weakBooleanIntervalsOfRank (by omega) 1,
    card_weakBooleanIntervalsOfRank_one_eq_lahNumber]

/-- Specialization `k = 2` in `ℕ`: the number of rank-`2` Boolean intervals (4-cycles) in `W(S_n)`
is `n! * (n - 2) * (n - 3) / 8`. -/
theorem card_weakBooleanIntervalsOfRank_two (n : ℕ) :
    (weakBooleanIntervalsOfRank n 2).card = n ! * (n - 2) * (n - 3) / 8 := by
  by_cases hn4 : 4 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn4
    have h2 : (m + 4 - 2).choose 2 = (m + 2) * (m + 1) / 2 := by
      rw [show m + 4 - 2 = m + 2 from rfl, Nat.choose_two_right,
        show m + 2 - 1 = m + 1 from rfl]
    have h4 : 4 ∣ (m + 4)! := two_pow_dvd_factorial_of_two_mul_le (n := m + 4) (k := 2) hn4
    have h2e : 2 ∣ (m + 2) * (m + 1) := by
      simpa using (Nat.even_mul_pred_self (m + 2)).two_dvd
    have hdvd8 : 8 ∣ (m + 4)! * (m + 2) * (m + 1) := by
      obtain ⟨a, ha⟩ := h4
      obtain ⟨b, hb⟩ := h2e
      exact ⟨a * b, by rw [mul_assoc, ha, hb]; ring⟩
    have hmul : 8 * (((m + 4)! / 4) * ((m + 2) * (m + 1) / 2)) =
        8 * ((m + 4)! * (m + 4 - 2) * (m + 4 - 3) / 8) := by
      rw [show m + 4 - 2 = m + 2 from rfl, show m + 4 - 3 = m + 1 from rfl,
        Nat.mul_div_cancel' hdvd8]
      calc 8 * (((m + 4)! / 4) * ((m + 2) * (m + 1) / 2))
          = (4 * ((m + 4)! / 4)) * (2 * ((m + 2) * (m + 1) / 2)) := by ring
        _ = (m + 4)! * ((m + 2) * (m + 1)) := by
            rw [Nat.mul_div_cancel' h4, Nat.mul_div_cancel' h2e]
        _ = (m + 4)! * (m + 2) * (m + 1) := by ring
    rw [card_weakBooleanIntervalsOfRank_eq_div_mul, h2, show (2 : ℕ) ^ 2 = 4 from by decide]
    exact Nat.mul_left_cancel (by decide : 0 < 8) hmul
  · have hlt : n < 2 * 2 := by omega
    rw [card_weakBooleanIntervalsOfRank_eq_zero_of_lt hlt]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> decide

/-- Specialization `k = 2` in a field `K` of characteristic `0` (requiring `2 ≤ n`):
`((weakBooleanIntervalsOfRank n 2).card : K) = (n ! : K) * ((n : K) - 2) * ((n : K) - 3) / 8`. -/
theorem card_weakBooleanIntervalsOfRank_two_cast {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) :
    ((weakBooleanIntervalsOfRank n 2).card : K) =
      (n ! : K) * ((n : K) - 2) * ((n : K) - 3) / 8 := by
  rw [card_weakBooleanIntervalsOfRank_cast]
  rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
  · norm_num
  · have h2 : (((n - 2).choose 2 : ℕ) : K) = ((n : K) - 2) * ((n : K) - 3) / 2 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn3
      have hmul : 2 * (m + 3 - 2).choose 2 = (m + 1) * m := two_mul_choose_two (m + 1)
      have hcast := congrArg (Nat.cast : ℕ → K) hmul
      push_cast at hcast
      have hcast' :
          2 * ((m + 3 - 2).choose 2 : K) = ((↑(m + 3) : K) - 2) * ((↑(m + 3) : K) - 3) := by
        rw [show m + 3 - 2 = m + 1 from rfl, hcast]
        push_cast
        ring
      exact (eq_div_iff (by norm_num : (2 : K) ≠ 0)).mpr (by rw [mul_comm, hcast'])
    rw [h2]
    ring

end RankFormula

end Papers.arxiv_2306_14734
