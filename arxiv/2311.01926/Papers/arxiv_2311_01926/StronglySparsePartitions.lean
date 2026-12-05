module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Beanland, Hung Viet Chu, "On
   Schreier-type Sets, Partitions, and Compositions", arXiv:2311.01926,
   https://arxiv.org/abs/2311.01926v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01926.StrongSchreierPartitions

/-!
# Strongly Sparse $\ell$-Strong Schreier Sets and Distinct Partitions (Section 2)

Formalizes the strongly sparse counterpart of the boundary-to-partition bijection in Section 2 of
Kevin Beanland and Hùng Việt Chu, *On Schreier-type Sets, Partitions, and Compositions*
(`arXiv:2311.01926v1`):

- **Source correspondence**:
  - Strongly sparse counterpart of `\label{l1}` (Equation `\eqref{e39}`, `main.tex` lines 428–429):
    `auxStronglySparseBoundaryCardMinEquivDistinctPartitionsPartsGeDiff`,
    `card_auxStronglySparseBoundaryCardMinFinset` ($|\mathcal{F}^s_{n, \ell, k+1, \ell k + q}| =
    |\mathcal{E}^d_{n, \ell+1, k, q}|$).
  - Strongly sparse counterparts of `\label{c1}`, `\label{cl1}` (`main.tex` lines
    426–431): `card_distinctPartitionsPartsGeExact_eq_card_auxStronglySparseBoundaryCardFinset`,
    `card_distinctPartitionsPartsGe_eq_card_auxStronglySparseBoundaryFinset_add_one`,
    `claim_unitTopTwoDiffStep_iff_not_isStronglySparse_erase_succ`.
  - Identity `\eqref{e32}` (`\label{m1}`, `main.tex` line 231):
    `card_strongSchreierStronglySparseFinset` ($|\mathcal{A}^s_{n, \ell}| =
    \sum_{i = 0}^{n - 1} |\mathcal{E}^d_{i, \ell + 1}|$).
- **Source discrepancies**:
  - `erratum_section2_subscript_counterexample`: witnesses the subscript discrepancy in Section 2
    (`main.tex` line 429), where the lower-bound subscript $\ell$ on $\mathcal{E}^d_{n, \ell, k, q}$
    should be $\ell + 1$.
-/

public section

namespace Papers.arxiv_2311_01926

/-! ### 1. List-level step-one difference helpers -/

private theorem lastTwoDiffEq_addLast_stepOne {ds : List ℕ} {q ℓ : ℕ}
    (h : LastTwoStepOne ds) (hq : 1 ≤ q) :
    LastTwoDiffEq q ((addLast (q - 1) ds).map (· + ℓ)) := by
  induction ds with
  | nil => simp at h
  | cons a rest ih =>
    cases rest with
    | nil => simp at h
    | cons b tail =>
      cases tail with
      | nil =>
        simp only [lastTwoStepOne_pair] at h
        simp only [addLast_cons_cons, addLast_singleton, List.map_cons, List.map_nil,
          lastTwoDiffEq_pair]
        omega
      | cons c more =>
        simp only [lastTwoStepOne_cons_cons_cons] at h
        have hih := ih h
        cases more <;>
          simpa [addLast_cons_cons, addLast_singleton, List.map_cons,
            lastTwoDiffEq_cons_cons_cons] using hih

private theorem subLast_ne_nil' {c : ℕ} {l : List ℕ} (hl : l ≠ []) : subLast c l ≠ [] := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x rest => cases rest <;> simp

private theorem lastTwoStepOne_cons_of_ne_nil' {x y : ℕ} {rest : List ℕ} (h : rest ≠ []) :
    LastTwoStepOne (x :: y :: rest) ↔ LastTwoStepOne (y :: rest) := by
  cases rest with
  | nil => exact absurd rfl h
  | cons z tail => exact lastTwoStepOne_cons_cons_cons x y z tail

private theorem subLast_map_sub_stepOne {l : List ℕ} {ℓ q : ℕ}
    (hl : l.Pairwise (· < ·)) (hge : ∀ x ∈ l, ℓ + 1 ≤ x)
    (hdiff : LastTwoDiffEq q l) (hq : 1 ≤ q) :
    (∀ d ∈ subLast (q - 1) (l.map (· - ℓ)), 1 ≤ d) ∧
    (subLast (q - 1) (l.map (· - ℓ))).Pairwise (· < ·) ∧
    LastTwoStepOne (subLast (q - 1) (l.map (· - ℓ))) ∧
    (addLast (q - 1) (subLast (q - 1) (l.map (· - ℓ)))).map (· + ℓ) = l := by
  induction l with
  | nil => simp at hdiff
  | cons a rest ih =>
    cases rest with
    | nil => simp at hdiff
    | cons b tail =>
      cases tail with
      | nil =>
        rw [List.pairwise_cons] at hl
        have hab : a < b := hl.1 b List.mem_cons_self
        have ha : ℓ + 1 ≤ a := hge a List.mem_cons_self
        have hb : ℓ + 1 ≤ b := hge b (List.mem_cons_of_mem a List.mem_cons_self)
        simp only [lastTwoDiffEq_pair] at hdiff
        have hba : b - ℓ - (q - 1) = (a - ℓ) + 1 := by omega
        simp only [List.map_cons, List.map_nil, subLast_cons_cons, subLast_singleton,
          addLast_cons_cons, addLast_singleton, List.mem_cons,
          List.not_mem_nil, or_false, List.pairwise_cons, forall_eq, lastTwoStepOne_pair, hba]
        refine ⟨?_, ⟨by omega, ⟨fun _ h ↦ False.elim h, List.Pairwise.nil⟩⟩, trivial, ?_⟩
        · rintro d (rfl | rfl) <;> omega
        · congr 1
          · omega
          · congr 1
            omega
      | cons c more =>
        rw [List.pairwise_cons] at hl
        simp only [lastTwoDiffEq_cons_cons_cons] at hdiff
        have hrec := ih hl.2 (fun x hx ↦ hge x (List.mem_cons_of_mem a hx)) hdiff
        obtain ⟨hpos', hlt', hstep', hback'⟩ := hrec
        have ha : ℓ + 1 ≤ a := hge a List.mem_cons_self
        have hab : a < b := hl.1 b List.mem_cons_self
        have hsub_ne : subLast (q - 1) ((c - ℓ) :: more.map (· - ℓ)) ≠ [] :=
          subLast_ne_nil' (List.cons_ne_nil _ _)
        simp only [List.map_cons, subLast_cons_cons, addLast_cons_cons]
          at hpos' hlt' hstep' hback' ⊢
        refine ⟨?_, ?_, (lastTwoStepOne_cons_of_ne_nil' hsub_ne).mpr hstep', ?_⟩
        · intro d hd
          simp only [List.mem_cons] at hd
          rcases hd with hda | hd'
          · omega
          · exact hpos' d (List.mem_cons.mpr hd')
        · rw [List.pairwise_cons]
          refine ⟨fun z hz ↦ ?_, hlt'⟩
          simp only [List.mem_cons] at hz
          rcases hz with hzb | hz'
          · omega
          · have hb_lt_z : b - ℓ < z := (List.pairwise_cons.mp hlt').1 z hz'
            omega
        · rw [List.cons.injEq]
          exact ⟨by omega, hback'⟩

/-! ### 2. Strongly sparse boundary-to-partition bijection and fixed-part-count identities -/

private def forwardAuxStronglySparse {n ℓ k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q)
    (F : auxStronglySparseBoundaryCardMinFinset n ℓ (k + 1) (ℓ * k + q)) :
    distinctPartitionsPartsGeDiff n (ℓ + 1) k q := by
  rcases F with ⟨F, hF⟩
  simp only [auxStronglySparseBoundaryCardMinFinset_def, auxStronglySparseBoundaryFinset_def,
    Finset.mem_filter, Finset.mem_powerset] at hF
  obtain ⟨⟨hsub, _, hn1F, hSSp, _, hstepTop⟩, hcard, hex⟩ := hF
  have hne : F.Nonempty := hex.1
  have hmin : F.min' hne = ℓ * k + q := hex.2
  let s := F.sort (· ≤ ·)
  let ds := consecutiveDiffs s
  have hds_len : ds.length = k := by
    rw [length_consecutiveDiffs, Finset.length_sort, hcard]; omega
  have hds_ne : ds ≠ [] := by
    intro h; rw [h] at hds_len; simp at hds_len; omega
  have hds_pos : ∀ d ∈ ds, 1 ≤ d := consecutiveDiffs_pos_of_pairwise_lt (pairwise_lt_sort F)
  have hmax : F.max' hne = n + 1 :=
    le_antisymm (Finset.max'_le F hne (n + 1) fun x hx ↦ (Finset.mem_Icc.mp (hsub hx)).2)
      (Finset.le_max' F (n + 1) hn1F)
  have hsum : ds.sum + (ℓ * k + q) = n + 1 := by
    have hs := sum_consecutiveDiffs_of_pairwise_le (Finset.pairwise_sort F (· ≤ ·))
      (sort_ne_nil_of_nonempty hne)
    rwa [head_sort_eq_min' hne, hmin, getLast_sort_eq_max' hne, hmax] at hs
  let partsList := (addLast (q - 1) ds).map (· + ℓ)
  have hparts_ge : ∀ x ∈ partsList, ℓ + 1 ≤ x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy1 := mem_addLast_ge hds_pos y hy
    omega
  have hparts_sum : partsList.sum = n := by
    dsimp [partsList]
    rw [sum_addLast_map_add ds (q - 1) ℓ hds_ne, hds_len]
    omega
  have hparts_card : partsList.length = k := by
    simp [partsList, hds_len]
  have hparts_lt : partsList.Pairwise (· < ·) :=
    (pairwise_lt_addLast hSSp).map (· + ℓ) fun a b hab ↦ Nat.add_lt_add_right hab ℓ
  have hparts_le : partsList.Pairwise (· ≤ ·) := hparts_lt.imp fun h ↦ h.le
  have hparts_nd : partsList.Nodup := hparts_lt.imp fun h ↦ h.ne
  have hfilt : (↑partsList : Multiset ℕ).filter (· ≠ 0) = ↑partsList := by
    rw [Multiset.filter_eq_self]
    intro x hx
    have := hparts_ge x (Multiset.mem_coe.mp hx); omega
  have hparts_sort : (↑partsList : Multiset ℕ).sort (· ≤ ·) = partsList := by
    have hperm : ((↑partsList : Multiset ℕ).sort (· ≤ ·)).Perm partsList := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ Nat.le_antisymm h₁ h₂)
      (Multiset.pairwise_sort _ _) hparts_le
  let p := Nat.Partition.ofSums n ↑partsList (by simpa using hparts_sum)
  have hp_parts : p.parts = ↑partsList := by
    dsimp [p, Nat.Partition.ofSums_parts]; exact hfilt
  refine ⟨p, ?_⟩
  simp only [distinctPartitionsPartsGeDiff_def, distinctPartitionsPartsGe_def,
    partitionsPartsGe_def,
    Nat.Partition.restricted, Nat.Partition.distincts, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and, hp_parts]
  refine ⟨⟨fun i hi ↦ hparts_ge i (Multiset.mem_coe.mp hi), Multiset.coe_nodup.mpr hparts_nd⟩,
    by simpa using hparts_card, ?_⟩
  rw [topTwoPartDiff_eq_iff_lastTwoDiffEq (by rw [hp_parts]; simpa [hparts_card] using hk),
    hp_parts, hparts_sort]
  exact lastTwoDiffEq_addLast_stepOne (hasUnitTopTwoDiffStep_iff_lastTwoStepOne.mp hstepTop) hq

private def backwardAuxStronglySparse {n ℓ k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q)
    (p : distinctPartitionsPartsGeDiff n (ℓ + 1) k q) :
    auxStronglySparseBoundaryCardMinFinset n ℓ (k + 1) (ℓ * k + q) := by
  rcases p with ⟨p, hp⟩
  simp only [distinctPartitionsPartsGeDiff_def, distinctPartitionsPartsGe_def,
    partitionsPartsGe_def,
    Nat.Partition.restricted, Nat.Partition.distincts, Finset.mem_inter, Finset.mem_filter,
    Finset.mem_univ, true_and] at hp
  obtain ⟨⟨hge, hnd⟩, hcard, hdiff⟩ := hp
  let l := p.parts.sort (· ≤ ·)
  have hl_len : l.length = k := by simp [l, hcard]
  have hl_ne : l ≠ [] := by intro h; rw [h] at hl_len; simp at hl_len; omega
  have hl_le : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hl_nd : l.Nodup := (Multiset.coe_nodup).mp ((Multiset.sort_eq p.parts (· ≤ ·)).symm ▸ hnd)
  have hl_lt : l.Pairwise (· < ·) :=
    (hl_le.and hl_nd).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne
  have hl_ge : ∀ x ∈ l, ℓ + 1 ≤ x := fun x hx ↦
    hge x ((Multiset.mem_sort (· ≤ ·)).mp hx)
  have hl_sum : l.sum = n := by
    have : (↑l : Multiset ℕ) = p.parts := Multiset.sort_eq _ _
    rw [← Multiset.sum_coe, this, p.parts_sum]
  have hlast_diff : LastTwoDiffEq q l :=
    (topTwoPartDiff_eq_iff_lastTwoDiffEq (by omega)).mp hdiff
  obtain ⟨hds_pos, hds_lt, hstepLast, _⟩ := subLast_map_sub_stepOne hl_lt hl_ge hlast_diff hq
  let ds := subLast (q - 1) (l.map (· - ℓ))
  have hds_len : ds.length = k := by simp [ds, hl_len]
  have hq_le_last : q - 1 ≤ l.getLast hl_ne - ℓ := by
    have : ∀ xs : List ℕ, (hne : xs ≠ []) → (∀ x ∈ xs, ℓ + 1 ≤ x) →
        LastTwoDiffEq q xs → q - 1 ≤ xs.getLast hne - ℓ := by
      intro xs hne hxs hd
      induction xs with
      | nil => exact absurd rfl hne
      | cons a rest ih =>
        cases rest with
        | nil => simp at hd
        | cons b tail =>
          cases tail with
          | nil =>
            simp only [lastTwoDiffEq_pair] at hd
            have ha := hxs a List.mem_cons_self
            simp only [List.getLast_cons_cons, List.getLast_singleton]
            omega
          | cons c more =>
            simp only [lastTwoDiffEq_cons_cons_cons] at hd
            simp only [List.getLast_cons (List.cons_ne_nil b (c :: more))]
            exact ih _ (fun x hx ↦ hxs x (List.mem_cons_of_mem a hx)) hd
    exact this l hl_ne hl_ge hlast_diff
  have hds_sum : ds.sum + (q - 1) + ℓ * k = n := by
    rw [← hl_sum, ← hl_len]
    exact sum_subLast_map_sub l (q - 1) ℓ hl_ne hl_ge hq_le_last
  let F := (prefixSums (ℓ * k + q) ds).toFinset
  have hsort : F.sort (· ≤ ·) = prefixSums (ℓ * k + q) ds :=
    sort_toFinset_prefixSums (ℓ * k + q) hds_pos
  have hF_ne : F.Nonempty := by
    refine ⟨ℓ * k + q, List.mem_toFinset.mpr ?_⟩
    cases ds <;> simp
  have hF_min : F.min' hF_ne = ℓ * k + q := by
    rw [← head_sort_eq_min' hF_ne]; simp [hsort]
  have hF_max : F.max' hF_ne = n + 1 := by
    rw [← getLast_sort_eq_max' hF_ne]; simp only [hsort, getLast_prefixSums]; omega
  have hF_card : F.card = k + 1 := by
    rw [← Finset.length_sort (· ≤ ·), hsort, length_prefixSums, hds_len]
  have hF_sub : F ⊆ Finset.Icc 1 (n + 1) := by
    intro x hx
    refine Finset.mem_Icc.mpr ⟨?_, hF_max ▸ Finset.le_max' F x hx⟩
    have hx' : ℓ * k + q ≤ x := hF_min ▸ Finset.min'_le F x hx
    omega
  refine ⟨F, ?_⟩
  simp only [auxStronglySparseBoundaryCardMinFinset_def, auxStronglySparseBoundaryFinset_def,
    Finset.mem_filter, Finset.mem_powerset]
  refine ⟨⟨hF_sub, by omega, hF_max ▸ Finset.max'_mem F hF_ne,
    by rw [isStronglySparse_def, hsort, consecutiveDiffs_prefixSums]; exact hds_lt,
    fun _ ↦ by rw [hF_card, hF_min]; simp; omega,
    hasUnitTopTwoDiffStep_iff_lastTwoStepOne.mpr
      (by rw [hsort, consecutiveDiffs_prefixSums]; exact hstepLast)⟩, hF_card, hF_ne, hF_min⟩

/-- Explicit bijection
$\mathcal{F}^s_{n, \ell, k+1, \ell k + q} \simeq \mathcal{E}^d_{n, \ell+1, k, q}$
for $k \ge 2$ and $q \ge 1$. -/
def auxStronglySparseBoundaryCardMinEquivDistinctPartitionsPartsGeDiff {n ℓ k q : ℕ}
    (hk : 2 ≤ k) (hq : 1 ≤ q) :
    auxStronglySparseBoundaryCardMinFinset n ℓ (k + 1) (ℓ * k + q) ≃
      distinctPartitionsPartsGeDiff n (ℓ + 1) k q where
  toFun := forwardAuxStronglySparse hk hq
  invFun := backwardAuxStronglySparse hk hq
  left_inv F := by
    rcases F with ⟨F, hF⟩
    have hF' := hF
    ext1
    simp only [auxStronglySparseBoundaryCardMinFinset_def, auxStronglySparseBoundaryFinset_def,
      Finset.mem_filter, Finset.mem_powerset] at hF'
    obtain ⟨⟨_, _, _, hSSp, _, _⟩, _, hex⟩ := hF'
    have hne : F.Nonempty := hex.1
    have hmin : F.min' hne = ℓ * k + q := hex.2
    let s := F.sort (· ≤ ·)
    let ds := consecutiveDiffs s
    have hds_pos : ∀ d ∈ ds, 1 ≤ d := consecutiveDiffs_pos_of_pairwise_lt (pairwise_lt_sort F)
    let partsList := (addLast (q - 1) ds).map (· + ℓ)
    have hfilt : (↑partsList : Multiset ℕ).filter (· ≠ 0) = ↑partsList := by
      rw [Multiset.filter_eq_self]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hx)
      have := mem_addLast_ge hds_pos y hy; omega
    have hparts_le : partsList.Pairwise (· ≤ ·) :=
      (pairwise_le_addLast (hSSp.imp fun h ↦ h.le)).map (· + ℓ)
        fun a b hab ↦ Nat.add_le_add_right hab ℓ
    have hparts_sort : (↑partsList : Multiset ℕ).sort (· ≤ ·) = partsList := by
      have hperm : ((↑partsList : Multiset ℕ).sort (· ≤ ·)).Perm partsList := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ Nat.le_antisymm h₁ h₂)
        (Multiset.pairwise_sort _ _) hparts_le
    have hhead : s.head (sort_ne_nil_of_nonempty hne) = ℓ * k + q :=
      (head_sort_eq_min' hne).trans hmin
    have hps : prefixSums (ℓ * k + q) ds = s := by
      rw [← hhead]
      exact prefixSums_consecutiveDiffs (sort_ne_nil_of_nonempty hne) (Finset.pairwise_sort F _)
    have hf_parts : (forwardAuxStronglySparse hk hq ⟨F, hF⟩).1.parts = ↑partsList := by
      dsimp only [forwardAuxStronglySparse, Nat.Partition.ofSums_parts]; exact hfilt
    have hback_eq : (backwardAuxStronglySparse hk hq
        (forwardAuxStronglySparse hk hq ⟨F, hF⟩)).1 =
        (prefixSums (ℓ * k + q) (subLast (q - 1)
          (((forwardAuxStronglySparse hk hq ⟨F, hF⟩).1.parts.sort (· ≤ ·)).map
            (· - ℓ)))).toFinset := rfl
    rw [hback_eq, hf_parts, hparts_sort]
    dsimp only [partsList]
    rw [addLast_map_add_subLast_map_sub, hps]
    exact Finset.sort_toFinset F (· ≤ ·)
  right_inv p := by
    rcases p with ⟨p, hpMem⟩
    have hp := hpMem
    ext1
    apply Nat.Partition.ext
    simp only [distinctPartitionsPartsGeDiff_def, distinctPartitionsPartsGe_def,
      partitionsPartsGe_def,
      Nat.Partition.restricted, Nat.Partition.distincts, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp
    obtain ⟨⟨hge, hnd⟩, hcard, hdiff⟩ := hp
    let l := p.parts.sort (· ≤ ·)
    have hl_len : l.length = k := by simp [l, hcard]
    have hl_le : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    have hl_nd : l.Nodup := (Multiset.coe_nodup).mp ((Multiset.sort_eq p.parts (· ≤ ·)).symm ▸ hnd)
    have hl_lt : l.Pairwise (· < ·) :=
      (hl_le.and hl_nd).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne
    have hl_ge : ∀ x ∈ l, ℓ + 1 ≤ x := fun x hx ↦
      hge x ((Multiset.mem_sort (· ≤ ·)).mp hx)
    have hlast_diff : LastTwoDiffEq q l :=
      (topTwoPartDiff_eq_iff_lastTwoDiffEq (by omega)).mp hdiff
    obtain ⟨hds_pos, _, _, hback⟩ := subLast_map_sub_stepOne hl_lt hl_ge hlast_diff hq
    let ds := subLast (q - 1) (l.map (· - ℓ))
    have hsort : (prefixSums (ℓ * k + q) ds).toFinset.sort (· ≤ ·) = prefixSums (ℓ * k + q) ds :=
      sort_toFinset_prefixSums (ℓ * k + q) hds_pos
    have hfilt : (↑l : Multiset ℕ).filter (· ≠ 0) = ↑l := by
      rw [Multiset.filter_eq_self]
      intro x hx
      have := hl_ge x (Multiset.mem_coe.mp hx); omega
    have hb_val : (backwardAuxStronglySparse hk hq ⟨p, hpMem⟩).1 =
        (prefixSums (ℓ * k + q) ds).toFinset := rfl
    dsimp only [forwardAuxStronglySparse]
    rw [Nat.Partition.ofSums_parts, hb_val, hsort, consecutiveDiffs_prefixSums, hback, hfilt]
    exact Multiset.sort_eq p.parts (· ≤ ·)

/-- **Strongly sparse Lemma `l1`** (`arXiv:2311.01926`, Section 3): for $n \ge \ell + 1$, $k \ge 2$,
and $q \ge 1$, $|\mathcal{F}^s_{n, \ell, k+1, \ell k + q}| = |\mathcal{E}^d_{n, \ell+1, k, q}|$. -/
theorem card_auxStronglySparseBoundaryCardMinFinset {n ℓ k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) :
    (auxStronglySparseBoundaryCardMinFinset n ℓ (k + 1) (ℓ * k + q)).card =
      (distinctPartitionsPartsGeDiff n (ℓ + 1) k q).card := by
  simp only [← Fintype.card_coe]
  exact Fintype.card_congr
    (auxStronglySparseBoundaryCardMinEquivDistinctPartitionsPartsGeDiff hk hq)

/-- **Strongly sparse Corollary `c1`**: for $n \ge \ell + 1$ and $k \ge 2$,
$|\mathcal{E}^d_{n, \ell+1, k}| = |\mathcal{F}^s_{n, \ell, k+1}|$. -/
theorem card_distinctPartitionsPartsGeExact_eq_card_auxStronglySparseBoundaryCardFinset
    {n ℓ k : ℕ} (hk : 2 ≤ k) :
    (distinctPartitionsPartsGeExact n (ℓ + 1) k).card =
      (auxStronglySparseBoundaryCardFinset n ℓ (k + 1)).card := by
  have h1 : distinctPartitionsPartsGeExact n (ℓ + 1) k =
      (Finset.Icc 1 (n + 1)).biUnion fun q ↦ distinctPartitionsPartsGeDiff n (ℓ + 1) k q := by
    ext p
    simp only [distinctPartitionsPartsGeExact_def, distinctPartitionsPartsGeDiff_def,
      distinctPartitionsPartsGe_def, Nat.Partition.distincts, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hp
      obtain ⟨⟨hge, hnd⟩, hcard⟩ := hp
      let s := p.parts.sort (· ≤ ·)
      have hs_len : s.length = k := by simp [s, hcard]
      have hs_ne : s ≠ [] := by intro h; rw [h] at hs_len; simp at hs_len; omega
      have hs_le : s.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
      have hs_nd : s.Nodup :=
        (Multiset.coe_nodup).mp ((Multiset.sort_eq p.parts (· ≤ ·)).symm ▸ hnd)
      have hs_lt : s.Pairwise (· < ·) :=
        (hs_le.and hs_nd).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne
      have hpos_d : 1 ≤ topTwoPartDiff p := by
        change 1 ≤ s[s.length - 1]?.getD 0 - s[s.length - 2]?.getD 0
        rw [List.getElem?_eq_getElem (by omega : s.length - 1 < s.length),
          List.getElem?_eq_getElem (by omega : s.length - 2 < s.length)]
        simp only [Option.getD_some]
        have hlt2 := (List.pairwise_iff_getElem.mp hs_lt) (s.length - 2) (s.length - 1)
          (by omega) (by omega) (by omega)
        omega
      have hd_le : topTwoPartDiff p ≤ n + 1 := by
        have hmem : s[s.length - 1] ∈ p.parts := by
          rw [← List.getLast_eq_getElem hs_ne]
          exact (Multiset.mem_sort (· ≤ ·)).mp (List.getLast_mem hs_ne)
        have hle := Nat.Partition.le_of_mem_parts hmem
        change s[s.length - 1]?.getD 0 - s[s.length - 2]?.getD 0 ≤ n + 1
        rw [List.getElem?_eq_getElem (by omega : s.length - 1 < s.length)]
        simp only [Option.getD_some]
        omega
      refine ⟨topTwoPartDiff p, ⟨hpos_d, hd_le⟩, ⟨⟨hge, hnd⟩, hcard, rfl⟩⟩
    · rintro ⟨_, _, ⟨⟨hge, hnd⟩, hcard, _⟩⟩
      exact ⟨⟨hge, hnd⟩, hcard⟩
  have hdisj1 : (Finset.Icc 1 (n + 1) : Set ℕ).PairwiseDisjoint
      fun q ↦ distinctPartitionsPartsGeDiff n (ℓ + 1) k q := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun p hpa hpb ↦ ?_
    simp only [distinctPartitionsPartsGeDiff_def, Finset.mem_filter] at hpa hpb
    omega
  have h2 : auxStronglySparseBoundaryCardFinset n ℓ (k + 1) =
      (Finset.Icc 1 (n + 1)).biUnion fun q ↦
        auxStronglySparseBoundaryCardMinFinset n ℓ (k + 1) (ℓ * k + q) := by
    ext F
    simp only [auxStronglySparseBoundaryCardMinFinset_def, auxStronglySparseBoundaryCardFinset_def,
      auxStronglySparseBoundaryFinset_def, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, h3, hn1F, hSSp, hSch, hstepTop⟩, hcard⟩
      have hne : F.Nonempty := ⟨n + 1, hn1F⟩
      have hmin_ge : ℓ * k + 1 ≤ F.min' hne := by
        have := hSch hne; rw [hcard] at this; simpa using this
      have hmin_le : F.min' hne ≤ n + 1 :=
        (Finset.mem_Icc.mp (hsub (Finset.min'_mem F hne))).2
      refine ⟨F.min' hne - ℓ * k, ⟨by omega, by omega⟩,
        ⟨hsub, h3, hn1F, hSSp, hSch, hstepTop⟩, hcard, hne, by omega⟩
    · rintro ⟨_, _, hF, hcard, _⟩
      exact ⟨hF, hcard⟩
  have hdisj2 : (Finset.Icc 1 (n + 1) : Set ℕ).PairwiseDisjoint
      fun q ↦ auxStronglySparseBoundaryCardMinFinset n ℓ (k + 1) (ℓ * k + q) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun F hFa hFb ↦ ?_
    simp only [auxStronglySparseBoundaryCardMinFinset_def, Finset.mem_filter] at hFa hFb
    obtain ⟨_, _, hne₁, hmin₁⟩ := hFa
    obtain ⟨_, _, hne₂, hmin₂⟩ := hFb
    omega
  rw [h1, Finset.card_biUnion hdisj1, h2, Finset.card_biUnion hdisj2]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  exact (card_auxStronglySparseBoundaryCardMinFinset hk (Finset.mem_Icc.mp hq).1).symm

/-- **Strongly sparse Corollary `c2`**: for $n \ge \ell + 1$,
$|\mathcal{E}^d_{n, \ell+1}| = |\mathcal{F}^s_{n, \ell}| + 1$. -/
theorem card_distinctPartitionsPartsGe_eq_card_auxStronglySparseBoundaryFinset_add_one
    {n ℓ : ℕ} (hn : ℓ + 1 ≤ n) :
    (distinctPartitionsPartsGe n (ℓ + 1)).card =
      (auxStronglySparseBoundaryFinset n ℓ).card + 1 := by
  have h1 : distinctPartitionsPartsGe n (ℓ + 1) =
      {Nat.Partition.indiscrete n} ∪
        (Finset.Icc 2 n).biUnion fun k ↦ distinctPartitionsPartsGeExact n (ℓ + 1) k := by
    ext p
    simp only [distinctPartitionsPartsGe_def, distinctPartitionsPartsGeExact_def,
      partitionsPartsGe_def, Nat.Partition.restricted, Nat.Partition.distincts, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hge, hnd⟩
      have hne_parts : p.parts ≠ 0 := by
        intro h0
        have hsum := p.parts_sum
        rw [h0, Multiset.sum_zero] at hsum
        omega
      have hpos_card : 1 ≤ p.parts.card := Multiset.card_pos.mpr hne_parts
      have hcard_le_n : p.parts.card ≤ n := by
        have hle : p.parts.card ≤ p.parts.sum := by
          have hpos : ∀ a ∈ p.parts, 1 ≤ a := fun a ha ↦ p.parts_pos ha
          generalize p.parts = ms at hpos ⊢
          induction ms using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            have ha : 1 ≤ a := hpos a (Multiset.mem_cons_self a s)
            have ih' := ih fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx)
            simp only [Multiset.card_cons, Multiset.sum_cons]
            omega
        rw [p.parts_sum] at hle; exact hle
      rcases eq_or_lt_of_le hpos_card with h1c | h2c
      · left
        have h1c' : p.parts.card = 1 := h1c.symm
        obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1c'
        have han : a = n := by
          have hsum := p.parts_sum
          rw [ha, Multiset.sum_singleton] at hsum; exact hsum
        apply Nat.Partition.ext
        rw [ha, han, Nat.Partition.indiscrete_parts (by omega)]
      · right
        exact ⟨p.parts.card, ⟨h2c, hcard_le_n⟩, ⟨hge, hnd⟩, rfl⟩
    · rintro (rfl | ⟨_, _, ⟨hge, hnd⟩, _⟩)
      · refine ⟨fun i hi ↦ ?_, ?_⟩
        · rw [Nat.Partition.indiscrete_parts (by omega), Multiset.mem_singleton] at hi
          omega
        · rw [Nat.Partition.indiscrete_parts (by omega)]
          exact Multiset.nodup_singleton n
      · exact ⟨hge, hnd⟩
  have hdisj_top : Disjoint ({Nat.Partition.indiscrete n} : Finset n.Partition)
      ((Finset.Icc 2 n).biUnion fun k ↦ distinctPartitionsPartsGeExact n (ℓ + 1) k) := by
    refine Finset.disjoint_singleton_left.mpr fun h ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_Icc, distinctPartitionsPartsGeExact_def,
      Finset.mem_filter] at h
    obtain ⟨k, ⟨hk2, _⟩, _, hcard⟩ := h
    rw [Nat.Partition.indiscrete_parts (by omega), Multiset.card_singleton] at hcard
    omega
  have hdisj1 : (Finset.Icc 2 n : Set ℕ).PairwiseDisjoint
      fun k ↦ distinctPartitionsPartsGeExact n (ℓ + 1) k := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun p hpa hpb ↦ ?_
    simp only [distinctPartitionsPartsGeExact_def, Finset.mem_filter] at hpa hpb
    omega
  have h2 : auxStronglySparseBoundaryFinset n ℓ =
      (Finset.Icc 2 n).biUnion fun k ↦ auxStronglySparseBoundaryCardFinset n ℓ (k + 1) := by
    ext F
    simp only [auxStronglySparseBoundaryFinset_def, auxStronglySparseBoundaryCardFinset_def,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, h3, hn1F, hSSp, hSch, hstepTop⟩
      have hcard_le : F.card ≤ n + 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      refine ⟨F.card - 1, ⟨by omega, by omega⟩,
        ⟨hsub, h3, hn1F, hSSp, hSch, hstepTop⟩, by omega⟩
    · rintro ⟨_, _, hF, _⟩
      exact hF
  have hdisj2 : (Finset.Icc 2 n : Set ℕ).PairwiseDisjoint
      fun k ↦ auxStronglySparseBoundaryCardFinset n ℓ (k + 1) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun F hFa hFb ↦ ?_
    simp only [auxStronglySparseBoundaryCardFinset_def, Finset.mem_filter] at hFa hFb
    omega
  rw [h1, Finset.card_union_of_disjoint hdisj_top, Finset.card_singleton,
    Finset.card_biUnion hdisj1, h2, Finset.card_biUnion hdisj2, Nat.add_comm 1]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact card_distinctPartitionsPartsGeExact_eq_card_auxStronglySparseBoundaryCardFinset
    (Finset.mem_Icc.mp hk).1

/-! ### 3. Strongly sparse Claim `cl1` and Theorem `m1`, Identity \eqref{e32} -/

/-- **Strongly sparse Claim `cl1`**: for $A \subseteq \{1, \ldots, n + 1\}$ strongly sparse with
$|A| \ge 3$, $n + 1 \in A$, and $n \notin A$, replacing $n + 1$ by $n$ fails to be strongly sparse
if and only if $n + a_{p-1} = 2 a_p$. -/
theorem claim_unitTopTwoDiffStep_iff_not_isStronglySparse_erase_succ {n : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 (n + 1)) (h3 : 3 ≤ A.card) (hn1A : n + 1 ∈ A) (hnA : n ∉ A)
    (hSSp : IsStronglySparse A) :
    HasUnitTopTwoDiffStep A ↔ ¬ IsStronglySparse (insert n (A.erase (n + 1))) := by
  let s := A.sort (· ≤ ·)
  have hs_len : s.length = A.card := Finset.length_sort _
  have hs_lt : s.Pairwise (· < ·) := pairwise_lt_sort A
  have hs_mem_lt : ∀ x ∈ s, x ≤ n + 1 := fun x hx ↦
    (Finset.mem_Icc.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp hx))).2
  have hsubLast_lt : (subLast 1 s).Pairwise (· < ·) := by
    have : ∀ xs : List ℕ, xs.Pairwise (· < ·) → (∀ x ∈ xs, x ≤ n + 1) →
        n ∉ xs → n + 1 ∈ xs → (subLast 1 xs).Pairwise (· < ·) := by
      intro xs hlt hle hn_xs hn1_xs
      induction xs with
      | nil => simp at hn1_xs
      | cons a rest ih =>
        cases rest with
        | nil =>
          simp only [subLast_singleton]
          exact List.pairwise_singleton _ _
        | cons b tail =>
          rw [List.pairwise_cons] at hlt
          simp only [subLast_cons_cons, List.pairwise_cons]
          have hnot_a : a ≠ n := fun h ↦ hn_xs (h ▸ List.mem_cons_self)
          have hnot_n_rest : n ∉ b :: tail := fun h ↦ hn_xs (List.mem_cons_of_mem a h)
          have hle_a : a ≤ n + 1 := hle a List.mem_cons_self
          have hab : a < b := hlt.1 b List.mem_cons_self
          have hb_le : b ≤ n + 1 := hle b (List.mem_cons_of_mem a List.mem_cons_self)
          have ha_lt_n : a < n := by omega
          have hn1_rest : n + 1 ∈ b :: tail := by
            rcases List.mem_cons.mp hn1_xs with rfl | h
            · omega
            · exact h
          have hih := ih hlt.2 (fun x hx ↦ hle x (List.mem_cons_of_mem a hx))
            hnot_n_rest hn1_rest
          refine ⟨fun z hz ↦ ?_, hih⟩
          cases tail with
          | nil =>
            simp only [subLast_singleton, List.mem_singleton] at hz
            have hb_eq : b = n + 1 := by simp at hn1_rest; exact hn1_rest.symm
            omega
          | cons c more =>
            simp only [subLast_cons_cons, List.pairwise_cons, List.mem_cons] at hih hz
            rcases hz with rfl | hz'
            · exact hab
            · exact lt_trans hab (hih.1 z hz')
    exact this s hs_lt hs_mem_lt (by simpa [s] using hnA) (by simpa [s] using hn1A)
  have hB_sort : (insert n (A.erase (n + 1))).sort (· ≤ ·) = subLast 1 s := by
    have hnd : (subLast 1 s).Nodup := hsubLast_lt.imp fun h ↦ h.ne
    have hle : (subLast 1 s).Pairwise (· ≤ ·) := hsubLast_lt.imp fun h ↦ h.le
    have hperm : ((insert n (A.erase (n + 1))).sort (· ≤ ·)).Perm (subLast 1 s) := by
      rw [← Multiset.coe_eq_coe, Finset.sort_eq]
      have hset : (insert n (A.erase (n + 1))) = (subLast 1 s).toFinset := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase, List.mem_toFinset]
        have : ∀ xs : List ℕ, xs.Pairwise (· < ·) → (∀ y ∈ xs, y ≤ n + 1) →
            n ∉ xs → n + 1 ∈ xs → (x ∈ subLast 1 xs ↔ x = n ∨ (x ≠ n + 1 ∧ x ∈ xs)) := by
          intro xs hlt hle hn_xs hn1_xs
          induction xs with
          | nil => simp at hn1_xs
          | cons a rest ih =>
            cases rest with
            | nil =>
              simp only [List.mem_singleton] at hn1_xs
              subst hn1_xs
              simp [subLast_singleton]
            | cons b tail =>
              rw [List.pairwise_cons] at hlt
              have ha_le : a ≤ n + 1 := hle a List.mem_cons_self
              have hab : a < b := hlt.1 b List.mem_cons_self
              have hb_le : b ≤ n + 1 := hle b (List.mem_cons_of_mem a List.mem_cons_self)
              have hnot_a : a ≠ n := fun h ↦ hn_xs (h ▸ List.mem_cons_self)
              have ha_lt_n : a < n := by omega
              have hn1_rest : n + 1 ∈ b :: tail := by
                rcases List.mem_cons.mp hn1_xs with rfl | h
                · omega
                · exact h
              have hrec := ih hlt.2 (fun y hy ↦ hle y (List.mem_cons_of_mem a hy))
                (fun h ↦ hn_xs (List.mem_cons_of_mem a h)) hn1_rest
              simp only [subLast_cons_cons, List.mem_cons] at hrec ⊢
              constructor
              · rintro (rfl | hx)
                · right; exact ⟨by omega, Or.inl rfl⟩
                · rcases hrec.mp hx with rfl | ⟨hne1, hmem⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hne1, Or.inr hmem⟩
              · rintro (rfl | ⟨hne1, rfl | hmem⟩)
                · right; exact hrec.mpr (Or.inl rfl)
                · left; rfl
                · right; exact hrec.mpr (Or.inr ⟨hne1, hmem⟩)
        rw [this s hs_lt hs_mem_lt (by simpa [s] using hnA) (by simpa [s] using hn1A)]
        simp [s]
      rw [hset, List.toFinset_val, hnd.dedup]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ Nat.le_antisymm h₁ h₂)
      (Finset.pairwise_sort _ _) hle
  rw [hasUnitTopTwoDiffStep_iff_lastTwoStepOne, isStronglySparse_def, hB_sort]
  have hmain : ∀ xs : List ℕ, 3 ≤ xs.length → xs.Pairwise (· < ·) →
      (consecutiveDiffs xs).Pairwise (· < ·) →
      (LastTwoStepOne (consecutiveDiffs xs) ↔
        ¬ (consecutiveDiffs (subLast 1 xs)).Pairwise (· < ·)) := by
    intro xs hlen hlt hssp
    induction xs with
    | nil => simp at hlen
    | cons a rest ih =>
      cases rest with
      | nil => simp at hlen
      | cons b tail =>
        cases tail with
        | nil => simp at hlen
        | cons c more =>
          cases more with
          | nil =>
            rw [List.pairwise_cons] at hlt
            have hab : a < b := hlt.1 b List.mem_cons_self
            have hbc : b < c := (List.pairwise_cons.mp hlt.2).1 c List.mem_cons_self
            simp [consecutiveDiffs_cons_cons, consecutiveDiffs_singleton,
              subLast_cons_cons, subLast_singleton, lastTwoStepOne_pair] at hssp ⊢
            omega
          | cons d tail2 =>
            rw [List.pairwise_cons] at hlt
            rw [consecutiveDiffs_cons_cons, List.pairwise_cons] at hssp
            have hrec := ih (by simp) hlt.2 hssp.2
            have hba_lt : b - a < c - b := by
              rw [consecutiveDiffs_cons_cons] at hssp
              exact hssp.1 (c - b) List.mem_cons_self
            cases tail2 with
            | nil =>
              have hcb_lt_dc : c - b < d - c :=
                (List.pairwise_cons.mp hssp.2).1 (d - c) List.mem_cons_self
              simp only [consecutiveDiffs_cons_cons, consecutiveDiffs_singleton,
                subLast_cons_cons, subLast_singleton, lastTwoStepOne_cons_cons_cons,
                lastTwoStepOne_pair, List.pairwise_cons] at hrec ⊢
              constructor
              · intro hstep hpw
                exact (hrec.mp hstep) hpw.2
              · intro hnot
                refine hrec.mpr fun hpw2 ↦ hnot ⟨fun z hz ↦ ?_, hpw2⟩
                have hcb_lt_d1 : c - b < d - 1 - c := hpw2.1 (d - 1 - c) List.mem_cons_self
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with hzc | hzd <;> omega
            | cons e tail3 =>
              have hcb_lt_dc : c - b < d - c :=
                (List.pairwise_cons.mp hssp.2).1 (d - c) List.mem_cons_self
              simp only [consecutiveDiffs_cons_cons, subLast_cons_cons,
                lastTwoStepOne_cons_cons_cons, List.pairwise_cons] at hrec ⊢
              constructor
              · intro hstep hpw
                exact (hrec.mp hstep) hpw.2
              · intro hnot
                refine hrec.mpr fun hpw2 ↦ hnot ⟨fun z hz ↦ ?_, hpw2⟩
                simp only [List.mem_cons] at hz
                rcases hz with rfl | hz'
                · exact hba_lt
                · rcases hz' with hzd | hz''
                  · omega
                  · have hdc_lt_z : d - c < z := hpw2.2.1 z hz''
                    omega
  exact hmain s (by omega) hs_lt hSSp

/-- Step recurrence for $|\mathcal{A}^s_{n, \ell}|$ when $n \ge \ell + 1$:
$|\mathcal{A}^s_{n+1, \ell}| = |\mathcal{A}^s_{n, \ell}| + |\mathcal{E}^d_{n, \ell+1}|$. -/
theorem card_strongSchreierStronglySparseFinset_succ_of_le {n ℓ : ℕ} (hn : ℓ + 1 ≤ n) :
    (strongSchreierStronglySparseFinset (n + 1) ℓ).card =
      (strongSchreierStronglySparseFinset n ℓ).card +
        (distinctPartitionsPartsGe n (ℓ + 1)).card := by
  let f : Finset ℕ → Finset ℕ := fun B ↦ insert (n + 1) (B.erase n)
  have hf_inj : Set.InjOn f (strongSchreierStronglySparseFinset n ℓ) := by
    intro B₁ hB₁ B₂ hB₂ heq
    simp only [Finset.mem_coe, strongSchreierStronglySparseFinset_def, Finset.mem_filter,
      Finset.mem_powerset] at hB₁ hB₂
    have hn1_1 : n + 1 ∉ B₁ := fun h ↦ by
      have := (Finset.mem_Icc.mp (hB₁.1 h)).2; omega
    have hn1_2 : n + 1 ∉ B₂ := fun h ↦ by
      have := (Finset.mem_Icc.mp (hB₂.1 h)).2; omega
    have her : ∀ B : Finset ℕ, n ∈ B → n + 1 ∉ B → insert n ((f B).erase (n + 1)) = B := by
      intro B hnB hn1B
      dsimp [f]
      rw [Finset.erase_insert (fun h ↦ hn1B (Finset.mem_of_mem_erase h)),
        Finset.insert_erase hnB]
    rw [← her B₁ hB₁.2.1 hn1_1, ← her B₂ hB₂.2.1 hn1_2, heq]
  have hsplit : strongSchreierStronglySparseFinset (n + 1) ℓ =
      (strongSchreierStronglySparseFinset n ℓ).image f ∪
        ({{n, n + 1}} ∪ auxStronglySparseBoundaryFinset n ℓ) := by
    ext A
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      strongSchreierStronglySparseFinset_def, auxStronglySparseBoundaryFinset_def,
        Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hn1A, hSSp, hSch⟩
      by_cases hnA : n ∈ A
      · by_cases hcard2 : A.card ≤ 2
        · right; left
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (· ▸ hnA) (· ▸ hn1A)⟩
          by_contra hne_both
          push Not at hne_both
          have h3 : 3 ≤ A.card := by
            have : ({x, n, n + 1} : Finset ℕ) ⊆ A := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> assumption
            have h3c : ({x, n, n + 1} : Finset ℕ).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp
              · simp [hne_both.1, hne_both.2]
            exact h3c ▸ Finset.card_le_card this
          omega
        · -- Impossible: if `n ∈ A`, `n + 1 ∈ A`, `3 ≤ A.card`, and `IsStronglySparse A`,
          -- the top difference is `(n + 1) - n = 1`, leaving no positive smaller difference.
          exfalso
          have h3 : 3 ≤ A.card := by omega
          let s := A.sort (· ≤ ·)
          have hs_lt : s.Pairwise (· < ·) := pairwise_lt_sort A
          have hs_mem_le : ∀ x ∈ s, x ≤ n + 1 := fun x hx ↦
            (Finset.mem_Icc.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp hx))).2
          have : ∀ xs : List ℕ, 3 ≤ xs.length → xs.Pairwise (· < ·) →
              (consecutiveDiffs xs).Pairwise (· < ·) → (∀ x ∈ xs, x ≤ n + 1) →
              n ∈ xs → n + 1 ∈ xs → False := by
            intro xs hlen hlt hssp hle hn_xs hn1_xs
            induction xs with
            | nil => simp at hlen
            | cons a rest ih =>
              cases rest with
              | nil => simp at hlen
              | cons b tail =>
                cases tail with
                | nil => simp at hlen
                | cons c more =>
                  cases more with
                  | nil =>
                    rw [List.pairwise_cons] at hlt
                    have hab : a < b := hlt.1 b List.mem_cons_self
                    have hbc : b < c := (List.pairwise_cons.mp hlt.2).1 c List.mem_cons_self
                    have hc_le : c ≤ n + 1 := hle c (by simp)
                    have hn_in : n = a ∨ n = b ∨ n = c := by simpa using hn_xs
                    have hn1_in : n + 1 = a ∨ n + 1 = b ∨ n + 1 = c := by simpa using hn1_xs
                    simp [consecutiveDiffs_cons_cons, consecutiveDiffs_singleton] at hssp
                    omega
                  | cons d tail2 =>
                    rw [List.pairwise_cons] at hlt
                    rw [consecutiveDiffs_cons_cons, List.pairwise_cons] at hssp
                    have ha_le : a ≤ n + 1 := hle a List.mem_cons_self
                    have hab : a < b := hlt.1 b List.mem_cons_self
                    have hbc : b < c := (List.pairwise_cons.mp hlt.2).1 c List.mem_cons_self
                    have hcd : c < d := (List.pairwise_cons.mp (List.pairwise_cons.mp hlt.2).2).1
                      d List.mem_cons_self
                    have hd_le : d ≤ n + 1 := hle d (by simp)
                    have hn_rest : n ∈ b :: c :: d :: tail2 := by
                      rcases List.mem_cons.mp hn_xs with rfl | h
                      · omega
                      · exact h
                    have hn1_rest : n + 1 ∈ b :: c :: d :: tail2 := by
                      rcases List.mem_cons.mp hn1_xs with rfl | h
                      · omega
                      · exact h
                    exact ih (by simp) hlt.2 hssp.2
                      (fun x hx ↦ hle x (List.mem_cons_of_mem a hx)) hn_rest hn1_rest
          exact this s (by simpa [s] using h3) hs_lt hSSp hs_mem_le
            (by simpa [s] using hnA) (by simpa [s] using hn1A)
      · -- `n ∉ A`
        by_cases hcard2 : A.card ≤ 2
        · left
          let B := insert n (A.erase (n + 1))
          have hB_card : B.card = A.card := by
            dsimp [B]
            rw [Finset.card_insert_of_notMem (fun h ↦ hnA (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hn1A]
            have hpos : 1 ≤ A.card :=
              (Finset.nonempty_of_ne_empty (by intro h; simp [h] at hn1A)).card_pos
            omega
          refine ⟨B, ⟨?_, Finset.mem_insert_self _ _,
            isStronglySparse_of_card_le_two (by omega), ?_⟩, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx_er
            · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
            · obtain ⟨hne1, hxA⟩ := Finset.mem_erase.mp hx_er
              have h1 := (Finset.mem_Icc.mp (hsub hxA)).1
              have h2 := (Finset.mem_Icc.mp (hsub hxA)).2
              exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
          · intro hB_ne
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hB_ne.card_pos) with h1c | h2c
            · rw [← h1c]
              simp only [Nat.sub_self, mul_zero, zero_add]
              refine Finset.le_min' B _ 1 fun x hx ↦ ?_
              rcases Finset.mem_insert.mp hx with rfl | hx_er
              · omega
              · exact (Finset.mem_Icc.mp (hsub (Finset.mem_of_mem_erase hx_er))).1
            · have hA2 : A.card = 2 := by omega
              have hB2 : B.card = 2 := by omega
              have hA_ne : A.Nonempty := ⟨n + 1, hn1A⟩
              have hminA : ℓ * 1 + 1 ≤ A.min' hA_ne := by
                have := hSch hA_ne; rw [hA2] at this; exact this
              have hmin_lt : A.min' hA_ne < n + 1 := by
                refine lt_of_le_of_ne (Finset.min'_le A (n + 1) hn1A) fun heq ↦ ?_
                have hA1 : A = {n + 1} := by
                  ext x; simp only [Finset.mem_singleton]
                  exact ⟨fun hx ↦ le_antisymm (Finset.mem_Icc.mp (hsub hx)).2
                    (heq ▸ Finset.min'_le A x hx), fun hx ↦ hx ▸ hn1A⟩
                rw [hA1, Finset.card_singleton] at hA2; omega
              have hmin_mem_B : A.min' hA_ne ∈ B :=
                Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hmin_lt.ne, Finset.min'_mem A hA_ne⟩)
              have hB_min : B.min' hB_ne = A.min' hA_ne := by
                refine le_antisymm (Finset.min'_le B _ hmin_mem_B)
                  (Finset.le_min' B _ _ fun x hx ↦ ?_)
                rcases Finset.mem_insert.mp hx with rfl | hx_er
                · omega
                · exact Finset.min'_le A x (Finset.mem_of_mem_erase hx_er)
              rw [hB2, hB_min]; exact hminA
          · dsimp [f, B]
            rw [Finset.erase_insert (fun h ↦ hnA (Finset.mem_of_mem_erase h)),
              Finset.insert_erase hn1A]
        · have h3 : 3 ≤ A.card := by omega
          by_cases hstepTop : HasUnitTopTwoDiffStep A
          · right; right
            exact ⟨hsub, h3, hn1A, hSSp, hSch, hstepTop⟩
          · left
            let B := insert n (A.erase (n + 1))
            have hB_ssp : IsStronglySparse B := by
              by_contra hnot
              exact hstepTop ((claim_unitTopTwoDiffStep_iff_not_isStronglySparse_erase_succ
                hsub h3 hn1A hnA hSSp).mpr hnot)
            have hB_card : B.card = A.card := by
              dsimp [B]
              rw [Finset.card_insert_of_notMem (fun h ↦ hnA (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem hn1A]
              omega
            refine ⟨B, ⟨?_, Finset.mem_insert_self _ _, hB_ssp, ?_⟩, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx_er
              · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
              · obtain ⟨hne1, hxA⟩ := Finset.mem_erase.mp hx_er
                have h1 := (Finset.mem_Icc.mp (hsub hxA)).1
                have h2 := (Finset.mem_Icc.mp (hsub hxA)).2
                exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
            · intro hB_ne
              have hA_ne : A.Nonempty := ⟨n + 1, hn1A⟩
              have hmin_lt_n : A.min' hA_ne < n := by
                by_contra hge_n
                have hsub_pair : A ⊆ {n, n + 1} := by
                  intro x hx
                  have h1 : n ≤ x := by have := Finset.min'_le A x hx; omega
                  have h2 : x ≤ n + 1 := (Finset.mem_Icc.mp (hsub hx)).2
                  simp only [Finset.mem_insert, Finset.mem_singleton]; omega
                have hle2 : A.card ≤ ({n, n + 1} : Finset ℕ).card := Finset.card_le_card hsub_pair
                have hc2 : ({n, n + 1} : Finset ℕ).card ≤ 2 :=
                  (Finset.card_pair (Nat.ne_of_lt (Nat.lt_succ_self n))).le
                omega
              have hmin_mem_B : A.min' hA_ne ∈ B :=
                Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, Finset.min'_mem A hA_ne⟩)
              have hB_min : B.min' hB_ne = A.min' hA_ne := by
                refine le_antisymm (Finset.min'_le B _ hmin_mem_B)
                  (Finset.le_min' B _ _ fun x hx ↦ ?_)
                rcases Finset.mem_insert.mp hx with rfl | hx_er
                · exact hmin_lt_n.le
                · exact Finset.min'_le A x (Finset.mem_of_mem_erase hx_er)
              rw [hB_card, hB_min]
              exact hSch hA_ne
            · dsimp [f, B]
              rw [Finset.erase_insert (fun h ↦ hnA (Finset.mem_of_mem_erase h)),
                Finset.insert_erase hn1A]
    · -- Reverse inclusion
      rintro (⟨B, ⟨hsub, hnB, hSSp, hSch⟩, rfl⟩ | rfl | ⟨hsub, h3, hn1A, hSSp, hSch, _⟩)
      · have hn1B : n + 1 ∉ B := fun h ↦ by
          have := (Finset.mem_Icc.mp (hsub h)).2; omega
        have hB_ne : B.Nonempty := ⟨n, hnB⟩
        have hf_card : (f B).card = B.card := by
          dsimp [f]
          rw [Finset.card_insert_of_notMem (fun h ↦ hn1B (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hnB]
          have := hB_ne.card_pos; omega
        refine ⟨?_, Finset.mem_insert_self _ _, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx_er
          · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
          · obtain ⟨_, hxB⟩ := Finset.mem_erase.mp hx_er
            have h1 := (Finset.mem_Icc.mp (hsub hxB)).1
            have h2 := (Finset.mem_Icc.mp (hsub hxB)).2
            exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
        · by_cases hcard2 : B.card ≤ 2
          · exact isStronglySparse_of_card_le_two (by omega)
          · have hsort_fB : (f B).sort (· ≤ ·) = addLast 1 (B.sort (· ≤ ·)) := by
              let s := B.sort (· ≤ ·)
              have hs_lt : s.Pairwise (· < ·) := pairwise_lt_sort B
              have hs_le_n : ∀ x ∈ s, x ≤ n := fun x hx ↦
                (Finset.mem_Icc.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp hx))).2
              have hadd_lt : (addLast 1 s).Pairwise (· < ·) := pairwise_lt_addLast hs_lt
              have hnd : (addLast 1 s).Nodup := hadd_lt.imp fun h ↦ h.ne
              have hle : (addLast 1 s).Pairwise (· ≤ ·) := hadd_lt.imp fun h ↦ h.le
              have hperm : ((f B).sort (· ≤ ·)).Perm (addLast 1 s) := by
                rw [← Multiset.coe_eq_coe, Finset.sort_eq]
                have hset : f B = (addLast 1 s).toFinset := by
                  ext x
                  simp only [f, Finset.mem_insert, Finset.mem_erase, List.mem_toFinset]
                  have : ∀ xs : List ℕ, xs.Pairwise (· < ·) → (∀ y ∈ xs, y ≤ n) →
                      n ∈ xs → (x ∈ addLast 1 xs ↔ x = n + 1 ∨ (x ≠ n ∧ x ∈ xs)) := by
                    intro xs hlt hle_xs hn_xs
                    induction xs with
                    | nil => simp at hn_xs
                    | cons a rest ih =>
                      cases rest with
                      | nil =>
                        simp only [List.mem_singleton] at hn_xs
                        subst hn_xs
                        simp [addLast_singleton]
                      | cons b tail =>
                        rw [List.pairwise_cons] at hlt
                        have ha_le : a ≤ n := hle_xs a List.mem_cons_self
                        have hab : a < b := hlt.1 b List.mem_cons_self
                        have hb_le : b ≤ n := hle_xs b (List.mem_cons_of_mem a List.mem_cons_self)
                        have hn_rest : n ∈ b :: tail := by
                          rcases List.mem_cons.mp hn_xs with rfl | h
                          · omega
                          · exact h
                        have hrec := ih hlt.2 (fun y hy ↦ hle_xs y (List.mem_cons_of_mem a hy))
                          hn_rest
                        simp only [addLast_cons_cons, List.mem_cons] at hrec ⊢
                        constructor
                        · rintro (rfl | hx)
                          · right; exact ⟨by omega, Or.inl rfl⟩
                          · rcases hrec.mp hx with rfl | ⟨hnen, hmem⟩
                            · exact Or.inl rfl
                            · exact Or.inr ⟨hnen, Or.inr hmem⟩
                        · rintro (rfl | ⟨hnen, rfl | hmem⟩)
                          · right; exact hrec.mpr (Or.inl rfl)
                          · left; rfl
                          · right; exact hrec.mpr (Or.inr ⟨hnen, hmem⟩)
                  rw [this s hs_lt hs_le_n (by simpa [s] using hnB)]
                  simp [s]
                rw [hset, List.toFinset_val, hnd.dedup]
              exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ Nat.le_antisymm h₁ h₂)
                (Finset.pairwise_sort _ _) hle
            have hdiffs_add : ∀ xs : List ℕ, xs.Pairwise (· ≤ ·) →
                (consecutiveDiffs xs).Pairwise (· < ·) →
                (consecutiveDiffs (addLast 1 xs)).Pairwise (· < ·) := by
              intro xs hle_xs hssp_xs
              induction xs with
              | nil => simp [addLast_nil]
              | cons a rest ih =>
                cases rest with
                | nil => simp [addLast_singleton]
                | cons b tail =>
                  cases tail with
                  | nil => simp [addLast_cons_cons, addLast_singleton]
                  | cons c more =>
                    rw [List.pairwise_cons] at hle_xs
                    rw [consecutiveDiffs_cons_cons, List.pairwise_cons] at hssp_xs
                    have hbc : b ≤ c := (List.pairwise_cons.mp hle_xs.2).1 c List.mem_cons_self
                    have hba_lt : b - a < c - b := by
                      rw [consecutiveDiffs_cons_cons] at hssp_xs
                      exact hssp_xs.1 (c - b) List.mem_cons_self
                    have hrec := ih hle_xs.2 hssp_xs.2
                    cases more with
                    | nil =>
                      simp only [addLast_cons_cons, addLast_singleton,
                        consecutiveDiffs_cons_cons, consecutiveDiffs_singleton,
                        List.pairwise_cons, List.mem_singleton] at hrec ⊢
                      refine ⟨fun z hz ↦ ?_, hrec⟩
                      omega
                    | cons d tail2 =>
                      simp only [addLast_cons_cons, consecutiveDiffs_cons_cons,
                        List.pairwise_cons] at hrec ⊢
                      refine ⟨fun z hz ↦ ?_, hrec⟩
                      simp only [List.mem_cons] at hz
                      rcases hz with rfl | hz'
                      · exact hba_lt
                      · exact lt_trans hba_lt (hrec.1 z hz')
            rw [isStronglySparse_def, hsort_fB]
            exact hdiffs_add _ (Finset.pairwise_sort B _) hSSp
        · intro hf_ne
          have hmin_le : B.min' hB_ne ≤ (f B).min' hf_ne := by
            refine Finset.le_min' _ _ _ fun x hx ↦ ?_
            rcases Finset.mem_insert.mp hx with rfl | hx_er
            · exact (Finset.mem_Icc.mp (hsub (Finset.min'_mem B hB_ne))).2.trans (Nat.le_succ n)
            · exact Finset.min'_le B x (Finset.mem_of_mem_erase hx_er)
          rw [hf_card]
          exact (hSch hB_ne).trans hmin_le
      · refine ⟨fun x hx ↦ ?_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          isStronglySparse_of_card_le_two (by simp), fun hne ↦ ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have hc : ({n, n + 1} : Finset ℕ).card = 2 :=
            Finset.card_pair (Nat.ne_of_lt (Nat.lt_succ_self n))
          have hmin : ({n, n + 1} : Finset ℕ).min' hne = n := by
            refine le_antisymm (Finset.min'_le _ n (Finset.mem_insert_self _ _))
              (Finset.le_min' _ _ _ fun x hx ↦ ?_)
            simp at hx; omega
          rw [hc, hmin]; omega
      · exact ⟨hsub, hn1A, hSSp, hSch⟩
  have hdisj_left : Disjoint ((strongSchreierStronglySparseFinset n ℓ).image f)
      ({{n, n + 1}} ∪ auxStronglySparseBoundaryFinset n ℓ) := by
    refine Finset.disjoint_left.mpr fun A hA1 hA2 ↦ ?_
    obtain ⟨B, hB_in, rfl⟩ := Finset.mem_image.mp hA1
    have hn_not : n ∉ f B := by simp [f]
    simp only [Finset.mem_union, Finset.mem_singleton, auxStronglySparseBoundaryFinset_def,
      Finset.mem_filter] at hA2
    rcases hA2 with heq | ⟨_, h3, _, _, _, hstepTop⟩
    · exact hn_not (heq ▸ Finset.mem_insert_self _ _)
    · simp only [strongSchreierStronglySparseFinset_def, Finset.mem_filter,
        Finset.mem_powerset] at hB_in
      have hn1B : n + 1 ∉ B := fun h ↦ by
        have := (Finset.mem_Icc.mp (hB_in.1 h)).2; omega
      have hback : insert n ((f B).erase (n + 1)) = B := by
        dsimp [f]
        rw [Finset.erase_insert (fun h ↦ hn1B (Finset.mem_of_mem_erase h)),
          Finset.insert_erase hB_in.2.1]
      have hf_mem : f B ∈ strongSchreierStronglySparseFinset (n + 1) ℓ := by
        rw [hsplit]; exact Finset.mem_union_left _ hA1
      simp only [strongSchreierStronglySparseFinset_def, Finset.mem_filter,
        Finset.mem_powerset] at hf_mem
      have hnot_ssp := (claim_unitTopTwoDiffStep_iff_not_isStronglySparse_erase_succ
        hf_mem.1 h3 hf_mem.2.1 hn_not hf_mem.2.2.1).mp hstepTop
      rw [hback] at hnot_ssp
      exact hnot_ssp hB_in.2.2.1
  have hdisj_right : Disjoint ({{n, n + 1}} : Finset (Finset ℕ))
      (auxStronglySparseBoundaryFinset n ℓ) := by
    refine Finset.disjoint_singleton_left.mpr fun h ↦ ?_
    simp only [auxStronglySparseBoundaryFinset_def, Finset.mem_filter] at h
    have hc : ({n, n + 1} : Finset ℕ).card ≤ 2 :=
      (Finset.card_pair (Nat.ne_of_lt (Nat.lt_succ_self n))).le
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj_left,
    Finset.card_union_of_disjoint hdisj_right, Finset.card_image_of_injOn hf_inj,
    Finset.card_singleton, Nat.add_comm 1,
    card_distinctPartitionsPartsGe_eq_card_auxStronglySparseBoundaryFinset_add_one hn]

/-- Cumulative distinct-partition identity for strongly sparse $\ell$-strong Schreier sets:
for all $n \ge 1$ and $\ell \ge 0$,
$|\mathcal{A}^s_{n, \ell}| = \sum_{i = 0}^{n - 1} |\mathcal{E}^d_{i, \ell + 1}|$. -/
theorem card_strongSchreierStronglySparseFinset {n ℓ : ℕ} (hn : 1 ≤ n) :
    (strongSchreierStronglySparseFinset n ℓ).card =
      ∑ i ∈ Finset.range n, (distinctPartitionsPartsGe i (ℓ + 1)).card := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero =>
    have hA1 : strongSchreierStronglySparseFinset 1 ℓ = {{1}} := by
      ext A
      simp only [strongSchreierStronglySparseFinset_def, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, h1A, _⟩
        ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h1A⟩
        have := Finset.mem_Icc.mp (hsub hx); omega
      · rintro rfl
        exact ⟨Finset.Subset.refl _, Finset.mem_singleton_self 1,
          isStronglySparse_of_card_le_two (by simp), isStrongSchreier_singleton_iff.mpr le_rfl⟩
    have hEd0 : distinctPartitionsPartsGe 0 (ℓ + 1) = {default} := by
      ext p
      simp [distinctPartitionsPartsGe_def, partitionsPartsGe_def, Nat.Partition.restricted,
        Nat.Partition.distincts, Subsingleton.elim p default]
    simp [hA1, hEd0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    by_cases hle : ℓ + 1 ≤ k + 1
    · exact card_strongSchreierStronglySparseFinset_succ_of_le hle
    · push Not at hle
      have hA_eq : ∀ m : ℕ, 1 ≤ m → m ≤ ℓ + 1 →
          strongSchreierStronglySparseFinset m ℓ = {{m}} := by
        intro m hm1 hml
        ext A
        simp only [strongSchreierStronglySparseFinset_def, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, hmA, _, hSch⟩
          have hne : A.Nonempty := ⟨m, hmA⟩
          have hcard1 : A.card = 1 := by
            by_contra hne1
            have h2 : 2 ≤ A.card := by have := hne.card_pos; omega
            have hmin_ge : ℓ * (A.card - 1) + 1 ≤ A.min' hne := hSch hne
            have hmin_lt : A.min' hne < m := by
              refine lt_of_le_of_ne (Finset.min'_le A m hmA) fun heq ↦ ?_
              have hA1 : A = {m} := by
                ext x; simp only [Finset.mem_singleton]
                exact ⟨fun hx ↦ le_antisymm (Finset.mem_Icc.mp (hsub hx)).2
                  (heq ▸ Finset.min'_le A x hx), fun hx ↦ hx ▸ hmA⟩
              rw [hA1, Finset.card_singleton] at h2; omega
            have h1_le_sub : 1 ≤ A.card - 1 := by omega
            have hmul : ℓ * 1 ≤ ℓ * (A.card - 1) := Nat.mul_le_mul_left ℓ h1_le_sub
            omega
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard1
          rw [Finset.mem_singleton.mp hmA]
        · rintro rfl
          exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩),
            Finset.mem_singleton_self m, isStronglySparse_of_card_le_two (by simp),
            isStrongSchreier_singleton_iff.mpr hm1⟩
      have hEd0 : distinctPartitionsPartsGe (k + 1) (ℓ + 1) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
        simp only [distinctPartitionsPartsGe_def, partitionsPartsGe_def, Nat.Partition.restricted,
          Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hne : p.parts ≠ 0 := by
          intro h0; have := p.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hx1 := hp.1 x hx
        have hx2 := Nat.Partition.le_of_mem_parts hx
        omega
      rw [hA_eq (k + 1 + 1) (by omega) (by omega), hA_eq (k + 1) (by omega) (by omega),
        hEd0, Finset.card_singleton, Finset.card_singleton, Finset.card_empty, Nat.add_zero]

/-- Counterexample witnessing the subscript discrepancy in `arXiv:2311.01926v1`, Section 2
(`main.tex` line 429): the source writes
$|\mathcal{F}^s_{n,\ell,k+1,\ell k+q}| = |\mathcal{E}^d_{n,\ell,k,q}|$ with lower-bound subscript
$\ell$ instead of $\ell + 1$. At $(\ell, n, k, q) = (1, 4, 2, 2)$,
$|\mathcal{F}^s_{4,1,3,4}| = 0 \ne 1 = |\mathcal{E}^d_{4,1,2,2}|$ (witnessed by the partition
$4 = 1 + 3$), whereas with $\ell + 1 = 2$, $|\mathcal{E}^d_{4,2,2,2}| = 0$. -/
theorem erratum_section2_subscript_counterexample :
    (auxStronglySparseBoundaryCardMinFinset 4 1 3 4).card = 0 ∧
    1 ≤ (distinctPartitionsPartsGeDiff 4 1 2 2).card ∧
    (distinctPartitionsPartsGeDiff 4 2 2 2).card = 0 := by
  have hF0 : (auxStronglySparseBoundaryCardMinFinset 4 1 3 4).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro A hA
    simp only [auxStronglySparseBoundaryCardMinFinset_def, auxStronglySparseBoundaryFinset_def,
      Finset.mem_filter, Finset.mem_powerset] at hA
    obtain ⟨⟨hsub, _, _, _, _, _⟩, hcard, hne, hmin⟩ := hA
    have hsub45 : A ⊆ ({4, 5} : Finset ℕ) := by
      intro x hx
      have hx15 := Finset.mem_Icc.mp (hsub hx)
      have hx4 : 4 ≤ x := hmin ▸ Finset.min'_le A x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hle2 : A.card ≤ 2 := (Finset.card_le_card hsub45).trans (Finset.card_le_two)
    omega
  have hEd2 : (distinctPartitionsPartsGeDiff 4 2 2 2).card = 0 := by
    have h := card_auxStronglySparseBoundaryCardMinFinset (n := 4) (ℓ := 1) (k := 2) (q := 2)
      le_rfl (by omega)
    exact h.symm.trans hF0
  let p₁₃ : Nat.Partition 4 := ⟨(1 ::ₘ 3 ::ₘ 0 : Multiset ℕ),
    fun hi ↦ by simp at hi; omega, by simp⟩
  have hp₁₃_mem : p₁₃ ∈ distinctPartitionsPartsGeDiff 4 1 2 2 := by
    simp only [distinctPartitionsPartsGeDiff_def, distinctPartitionsPartsGe_def,
      partitionsPartsGe_def,
      Nat.Partition.restricted, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_inter,
      Finset.mem_univ, true_and]
    refine ⟨⟨fun i hi ↦ ?_, ?_⟩, rfl, ?_⟩
    · simp [p₁₃] at hi
      omega
    · simp [p₁₃]
    · have hsort : p₁₃.parts.sort (· ≤ ·) = [1, 3] := by
        have hperm : (p₁₃.parts.sort (· ≤ ·)).Perm [1, 3] := by
          rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
          rfl
        exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ Nat.le_antisymm h₁ h₂)
          (Multiset.pairwise_sort _ _) (by simp)
      change (p₁₃.parts.sort (· ≤ ·))[(p₁₃.parts.sort (· ≤ ·)).length - 1]?.getD 0 -
        (p₁₃.parts.sort (· ≤ ·))[(p₁₃.parts.sort (· ≤ ·)).length - 2]?.getD 0 = 2
      rw [hsort]
      rfl
  exact ⟨hF0, Finset.one_le_card.mpr ⟨p₁₃, hp₁₃_mem⟩, hEd2⟩

end Papers.arxiv_2311_01926
