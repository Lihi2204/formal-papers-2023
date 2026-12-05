module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas M. Chen,
"On the Structure of Permutation Invariant Parking", arXiv:2311.15699,
https://arxiv.org/abs/2311.15699. Original paper copyright (c) 2023 Douglas M. Chen,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2311_15699.DegreeChar

/-!
# Invariant Solution Set, Sum Avoidance, and Extremality

Section 4 of Douglas M. Chen, *"On the Structure of Permutation Invariant Parking"*
(`arXiv:2311.15699`): the invariant solution set `\mathcal{W}(y)`, entrywise membership of
permutation-invariant parking assortments in `\mathcal{W}(y)`, prefix-sum upper bounds and
characterization of constant car-length vectors, binary subset-sum representation via essential
sums `\mathcal{S}(y)` and the sharp cardinality bound `#\mathcal{W}(y) ≤ 2 ^ (n - 1)`, complete
enumeration of `\mathcal{W}(y)`, `\chi(y)`, `\mathrm{PA}^{\mathrm{inv},\uparrow}_n(y)`, and
`\mathrm{PA}^{\mathrm{inv}}_n(y)` for superdecreasing car lengths, necessary almost-superdecreasing
conditions for `#\mathcal{W}(y) = 2 ^ (n - 1)` together with the counterexample `(7, 5, 3, 1)` to
sufficiency, and the universal stars-and-bars bound on `#\mathrm{PA}^{\mathrm{inv},\uparrow}_n(y)`.

## Main declarations

* `Papers.arxiv_2311_15699.mem_invariantSolutions_of_isInvariantParkingAssortment`: every coordinate
  of an invariant parking assortment belongs to `Papers.arxiv_2311_15699.invariantSolutions`.
* `Papers.arxiv_2311_15699.le_sum_init_of_mem_invariantSolutions_of_nonconstant`,
  `Papers.arxiv_2311_15699.const_iff_one_add_sum_init_mem_invariantSolutions`,
  `Papers.arxiv_2311_15699.example_1332_mem_invariantSolutions`: sharp prefix-sum upper bound on
  `\mathcal{W}(y)` for non-constant `y`, constant-vector characterization via
  `1 + ∑_{j < n - 1} y j ∈ \mathcal{W}(y)`, and equality witness `y = (1, 3, 3, 2)`.
* `Papers.arxiv_2311_15699.essentialSums`, `Papers.arxiv_2311_15699.essentialSums_def`,
  `Papers.arxiv_2311_15699.mem_essentialSums`,
  `Papers.arxiv_2311_15699.essentialSums_eq_image_powerset`,
  `Papers.arxiv_2311_15699.exists_binary_comb_of_mem_invariantSolutions`,
  `Papers.arxiv_2311_15699.invariantSolutions_subset_one_add_essentialSums`,
  `Papers.arxiv_2311_15699.card_invariantSolutions_le_two_pow`: essential sums `\mathcal{S}(y)`,
  binary combination representation, inclusion `\mathcal{W}(y) ⊆ 1 + \mathcal{S}(y)`, and bound
  `#\mathcal{W}(y) ≤ 2 ^ (n - 1)`.
* `Papers.arxiv_2311_15699.IsSuperdecreasing`, `Papers.arxiv_2311_15699.isSuperdecreasing_def`,
  `Papers.arxiv_2311_15699.isSuperdecreasing_iff`,
  `Papers.arxiv_2311_15699.instDecidableIsSuperdecreasing`,
  `Papers.arxiv_2311_15699.invariantSolutions_eq_one_add_essentialSums_of_isSuperdecreasing`,
  `Papers.arxiv_2311_15699.card_invariantSolutions_of_isSuperdecreasing`,
  `Papers.arxiv_2311_15699.parkingChar_eq_one_of_isSuperdecreasing`,
  `Papers.arxiv_2311_15699.nondecInvariantParkingAssortments_eq_of_isSuperdecreasing`,
  `Papers.arxiv_2311_15699.card_nondecInvariantParkingAssortments_of_isSuperdecreasing`,
  `Papers.arxiv_2311_15699.card_invariantParkingAssortments_of_isSuperdecreasing`,
  `Papers.arxiv_2311_15699.isSuperdecreasing_example_8421`: superdecreasing car lengths, exact
  structure and enumeration of invariant solution and assortment sets, and intended-domain witness
  `(8, 4, 2, 1)`.
* `Papers.arxiv_2311_15699.first_ge_of_one_add_tail_sum_mem_invariantSolutions`,
  `Papers.arxiv_2311_15699.almostSuperdecreasing_of_card_invariantSolutions_eq`,
  `Papers.arxiv_2311_15699.example_7531_almostSuperdecreasing_card_lt`: maximal first-entry lemma,
  necessary almost-superdecreasing condition for `#\mathcal{W}(y) = 2 ^ (n - 1)`, and
  counterexample `(7, 5, 3, 1)` to sufficiency.
* `Papers.arxiv_2311_15699.mem_nondecInvariantParkingAssortments_structure`,
  `Papers.arxiv_2311_15699.card_nondecInvariantParkingAssortments_le_choose`: decomposition of
  nondecreasing invariant parking assortments into `{1}^{n - \chi(y)} × \mathcal{W}(y)^{\chi(y)}`
  and universal binomial bound
  `#\mathrm{PA}^{\mathrm{inv},\uparrow}_n(y) ≤ (2 ^ (n - 1) + n - 2).choose (n - 1)`.

## Source correspondence

* Section 1 (`\label{section: introduction}`): `\label{mainthm: invsolset}` parts
  `\label{mainthm: invsolset nonconstant}`, `\label{mainthm: invsolset size bound}`,
  `\label{mainthm: invsolset supdec}` (`\label{eqn: supdec}`),
  `\label{mainthm: invsolset neccequality}` (`\label{eqn: almostsupdec}`), and
  `\label{mainthm: PAINVNDbound}`.
* Section 4 (`\label{section: sdlengths}`): `\label{lemma: invsolset}`, constant-length remark and
  `(1, 3, 3, 2)` example, `\label{lemma: bincomb}`, `\label{claim: bincombisuniq}`,
  `\label{claim: correctcarspark}`, `\label{lemma: sufffirstentrymax}`, `(7, 5, 3, 1)` remark, and
  proofs of `\label{mainthm: invsolset}` and `\label{mainthm: PAINVNDbound}`.
-/

public section

namespace Papers.arxiv_2311_15699

/-! ### Entrywise membership in the invariant solution set -/

private lemma singleNonOnePref_comp_swap_last {n : ℕ} (hn : 0 < n) (w : ℕ) (k : Fin n) :
    singleNonOnePref n w ∘ Equiv.swap k ⟨n - 1, by omega⟩ =
      Function.update (fun _ : Fin n ↦ 1) k w := by
  set iLast : Fin n := ⟨n - 1, by omega⟩
  have hiLast : iLast.1 = n - 1 := rfl
  ext j
  simp only [Function.comp_apply, singleNonOnePref_apply]
  split_ifs with h
  · have hswap : Equiv.swap k iLast j = iLast := Fin.ext (by omega)
    have hjk : j = k :=
      (Equiv.swap k iLast).injective (hswap.trans (Equiv.swap_apply_left k iLast).symm)
    subst hjk; simp
  · have hjk : j ≠ k := fun hjk ↦ h (by subst hjk; simp only [Equiv.swap_apply_left]; omega)
    simp [Function.update_of_ne hjk]

private lemma isInvariantParkingAssortment_singleNonOnePref_iff {n : ℕ} (hn : 0 < n)
    {y : Fin n → ℕ} {w : ℕ} :
    IsInvariantParkingAssortment y (singleNonOnePref n w) ↔
      ∀ k : Fin n, IsParkingAssortment y (Function.update (fun _ : Fin n ↦ 1) k w) := by
  set iLast : Fin n := ⟨n - 1, by omega⟩
  have hiLast : iLast.1 = n - 1 := rfl
  rw [isInvariantParkingAssortment_iff]
  constructor
  · intro h k
    rw [← singleNonOnePref_comp_swap_last hn w k]
    exact h (Equiv.swap k iLast)
  · intro h σ
    let k : Fin n := σ.symm iLast
    have heq : singleNonOnePref n w ∘ σ = Function.update (fun _ : Fin n ↦ 1) k w := by
      ext j
      simp only [Function.comp_apply, singleNonOnePref_apply]
      split_ifs with hv
      · have hs : σ j = iLast := Fin.ext (by omega)
        have hjk : j = k := by dsimp [k]; rw [← hs, Equiv.symm_apply_apply]
        subst hjk; simp
      · have hjk : j ≠ k := fun hjk ↦ hv (by
          subst hjk; simp only [k, Equiv.apply_symm_apply]; omega)
        simp [Function.update_of_ne hjk]
    rw [heq]
    exact h k

/-- Every coordinate of a permutation-invariant parking assortment `x` for positive car lengths `y`
belongs to `Combinatorics.invariantSolutions y`. -/
theorem mem_invariantSolutions_of_isInvariantParkingAssortment {n : ℕ} {y x : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) (hx : IsInvariantParkingAssortment y x) (i : Fin n) :
    x i ∈ invariantSolutions y := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by have := i.2; omega)
  rw [mem_invariantSolutions hn]
  have hiter : ∀ S : Finset (Fin n),
      IsInvariantParkingAssortment y (fun j ↦ if j ∈ S then 1 else x j) := by
    intro S
    induction S using Finset.induction with
    | empty => simpa using hx
    | insert r S' _ ih =>
      have hupd : (fun j ↦ if j ∈ insert r S' then 1 else x j) =
          Function.update (fun j ↦ if j ∈ S' then 1 else x j) r 1 := by
        ext j
        by_cases hj : j = r
        · subst hj; simp
        · simp [hj]
      rw [hupd]
      exact isInvariantParkingAssortment_update_one hy ih r
  have herase := hiter (Finset.univ.erase i)
  have heq_upd : (fun j : Fin n ↦ if j ∈ Finset.univ.erase i then 1 else x j) =
      Function.update (fun _ : Fin n ↦ 1) i (x i) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [heq_upd, ← singleNonOnePref_comp_swap_last hn (x i) i,
    isInvariantParkingAssortment_comp_equiv] at herase
  exact herase

/-! ### Two-interval `parkingStep` helpers and constant-vector characterization -/

private lemma parkingRun_pred_succ {n : ℕ} (hn : 0 < n) (m : ℕ) (y x : Fin n → ℕ) :
    parkingRun m y x n =
      parkingStep m (y ⟨n - 1, by omega⟩) (x ⟨n - 1, by omega⟩) (parkingRun m y x (n - 1)) := by
  cases n with
  | zero => omega
  | succ k => exact parkingRun_succ_of_lt m y x (Nat.lt_succ_self k)

private lemma parkingStep_Icc_union_left {m len A C D : ℕ} (hlen : 0 < len)
    (hAC : A + len < C) (hm : A + len ≤ m) :
    parkingStep m len 1 (some (Finset.Icc 1 A ∪ Finset.Icc C D)) =
      some (Finset.Icc 1 (A + len) ∪ Finset.Icc C D) := by
  rw [parkingStep_eq_some_iff hlen]
  refine ⟨A + 1, by omega, by omega, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_Icc, Finset.mem_union] at hq1 hq2
    omega
  · intro q hq1 hq2 ⟨_, hdisj⟩
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hq1, by omega⟩))
  · ext q; simp only [Finset.mem_union, Finset.mem_Icc]; omega

private lemma parkingStep_Icc_union_right {m len A s D : ℕ} (hlen : 0 < len)
    (hAs : A ≤ s) (hsD : s < D) (hgap : s < A + len) (hm : D + len ≤ m) :
    parkingStep m len 1 (some (Finset.Icc 1 A ∪ Finset.Icc (s + 1) D)) =
      some (Finset.Icc 1 A ∪ Finset.Icc (s + 1) (D + len)) := by
  rw [parkingStep_eq_some_iff hlen]
  refine ⟨D + 1, by omega, by omega, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_Icc, Finset.mem_union] at hq1 hq2
    omega
  · intro q hq1 hq2 ⟨_, hdisj⟩
    rcases le_or_gt q A with hqA | hqA
    · exact Finset.disjoint_left.mp hdisj
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hq1, hqA⟩))
    · rcases le_or_gt q s with hqs | hqs
      · exact Finset.disjoint_left.mp hdisj
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      · exact Finset.disjoint_left.mp hdisj
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
          (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  · ext q; simp only [Finset.mem_union, Finset.mem_Icc]; omega

private lemma sum_init_add_last {n : ℕ} (hn : 0 < n) (y : Fin n → ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n), y j) + y ⟨n - 1, by omega⟩ =
      ∑ j : Fin n, y j := by
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.1 + 1 < n) = Finset.univ.erase iLast := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · intro hj hjeq; subst hjeq; dsimp [iLast] at hj; omega
    · intro hne; have : j.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h); have := j.2; omega
  rw [hfilt, add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ iLast)]

private lemma le_one_add_sum_init_of_mem_invariantSolutions {n : ℕ} {y : Fin n → ℕ} {w : ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i) (hw : w ∈ invariantSolutions y) :
    w ≤ 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n), y j := by
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hinv : IsInvariantParkingAssortment y (singleNonOnePref n w) :=
    (mem_invariantSolutions hn).mp hw
  have hpa := hinv.isParkingAssortment
  have hw_last : singleNonOnePref n w iLast = w := by
    simp only [singleNonOnePref_apply, iLast, ite_eq_left_iff]; omega
  have h1w : 1 ≤ w := hw_last ▸ hpa.one_le iLast
  have hbnd := (isParkingAssortment_of_monotone_iff hy
    (fun i ↦ ⟨hpa.one_le i, hpa.le_sum i⟩) (monotone_singleNonOnePref h1w)).mp hpa iLast
  rw [hw_last] at hbnd
  have hfilt : (Finset.univ.filter (· < iLast)) =
      Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, iLast]
    have := j.2; omega
  rwa [hfilt] at hbnd

private lemma sum_filter_lt_succ {n r : ℕ} (hr : r < n) (S : Finset (Fin n)) (y : Fin n → ℕ) :
    ∑ i ∈ S.filter (fun i ↦ i.1 < r + 1), y i =
      (∑ i ∈ S.filter (fun i ↦ i.1 < r), y i) + if (⟨r, hr⟩ : Fin n) ∈ S then y ⟨r, hr⟩ else 0 := by
  set ir : Fin n := ⟨r, hr⟩
  split_ifs with hir
  · have hfilt : S.filter (fun i ↦ i.1 < r + 1) = insert ir (S.filter fun i ↦ i.1 < r) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨hi, hlt⟩ ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt)).imp
        (fun heq ↦ Fin.ext heq) (⟨hi, ·⟩), ?_⟩
      rintro (rfl | ⟨hi, hlt⟩)
      · exact ⟨hir, Nat.lt_succ_self _⟩
      · exact ⟨hi, Nat.lt_succ_of_lt hlt⟩
    rw [hfilt, Finset.sum_insert (by simp [ir]), add_comm]
  · rw [add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hi, hlt⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hlt⟩ ↦ ⟨hi, Nat.lt_succ_of_lt hlt⟩⟩
    exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun heq ↦ hir ((Fin.ext heq : i = ir) ▸ hi)

private lemma parkingRun_update_one_add_sum_init {n : ℕ} {y : Fin n → ℕ} (hn : 0 < n)
    (hy : ∀ i, 0 < y i) {k : Fin n} (hk : k.1 + 1 < n)
    (hyk : y k ≤ y ⟨n - 1, by omega⟩) :
    parkingRun (∑ j, y j) y
      (Function.update (fun _ : Fin n ↦ 1) k
        (1 + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n), y j)) (n - 1) =
      some (Finset.Icc 1
          ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n), y j) - y k) ∪
        Finset.Icc
          ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n), y j) + 1)
          ((∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n), y j) + y k)) := by
  set S := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n), y j
  let m := ∑ j, y j
  let x' := Function.update (fun _ : Fin n ↦ 1) k (1 + S)
  have hm : S + y ⟨n - 1, by omega⟩ = m := sum_init_add_last hn y
  have hyk_le_S : y k ≤ S :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  let U : Finset (Fin n) := Finset.univ.erase k
  let B : ℕ → ℕ := fun r ↦ ∑ j ∈ U.filter (fun j ↦ j.1 < r), y j
  have hstep_all : ∀ r, k.1 + 1 ≤ r → r ≤ n - 1 →
      parkingRun m y x' r = some (Finset.Icc 1 (B r) ∪ Finset.Icc (S + 1) (S + y k)) := by
    intro r hr0
    induction r, hr0 using Nat.le_induction with
    | base =>
      intro _
      have hrun_k : parkingRun m y x' k.1 =
          some (Finset.Icc 1 (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1), y j)) := by
        refine parkingRun_eq_some_Icc_of_le_prefix_sum (by omega) (fun j hj ↦ ?_)
          (Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _)
        have hjk : j ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hj
        exact ⟨hy j, by simp [x', Function.update_of_ne hjk],
          by simp [x', Function.update_of_ne hjk]⟩
      have hBk : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1), y j) = B (k.1 + 1) := by
        dsimp only [B]; rw [sum_filter_lt_succ k.2 U y]
        have hk_not : (⟨k.1, k.2⟩ : Fin n) ∉ U := by simp [U]
        simp only [hk_not, ↓reduceIte, add_zero]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          true_and, U]
        exact ⟨fun hj ↦ ⟨fun h ↦ by subst h; omega, hj⟩, And.right⟩
      have hBk_le : B (k.1 + 1) ≤ S :=
        Finset.sum_le_sum_of_subset fun j hj ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, by have := (Finset.mem_filter.mp hj).2; omega⟩
      have hk_eq : (⟨k.1, k.2⟩ : Fin n) = k := Fin.ext rfl
      rw [parkingRun_succ_of_lt m y x' k.2, hk_eq, hrun_k, hBk]
      simp only [x', Function.update_self]
      have hdisj : Disjoint (Finset.Icc (1 + S) (1 + S + y k - 1))
          (Finset.Icc 1 (B (k.1 + 1))) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2; simp only [Finset.mem_Icc] at hq1 hq2; omega
      rw [parkingStep_eq_some_of_disjoint (hy k) (by omega) hdisj]
      congr 2; ext q; simp only [Finset.mem_Icc]; omega
    | succ r hr_ge ih =>
      intro hr_le
      have hr_lt : r < n := by omega
      let jr : Fin n := ⟨r, hr_lt⟩
      have hjr_ne : jr ≠ k := fun h ↦ by have hv := congrArg Fin.val h; dsimp [jr] at hv; omega
      have hB_succ : B (r + 1) = B r + y jr := by
        dsimp only [B]; rw [sum_filter_lt_succ hr_lt U y]
        have hjr_mem : jr ∈ U := Finset.mem_erase.mpr ⟨hjr_ne, Finset.mem_univ jr⟩
        simp [jr, hjr_mem]
      have hB_succ_le : B (r + 1) + y k ≤ S := by
        have hdisj_k : k ∉ U.filter (fun j ↦ j.1 < r + 1) := by simp [U]
        have hsub : insert k (U.filter fun j ↦ j.1 < r + 1) ⊆
            Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n) := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          · have hj1 := (Finset.mem_filter.mp hj').2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hsum_le := Finset.sum_le_sum_of_subset (f := y) hsub
        rw [Finset.sum_insert hdisj_k, add_comm] at hsum_le
        exact hsum_le
      rw [parkingRun_succ_of_lt m y x' hr_lt, ih (by omega)]
      change parkingStep m (y jr) (x' jr) _ = _
      simp only [x', Function.update_of_ne hjr_ne]
      rw [parkingStep_Icc_union_left (hy jr) (by omega) (by omega), ← hB_succ]
  have hBn : B (n - 1) = S - y k := by
    have heq : U.filter (fun j ↦ j.1 < n - 1) =
        (Finset.univ.filter fun j : Fin n ↦ j.1 + 1 < n).erase k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, U]
      exact ⟨fun ⟨hjk, hj1⟩ ↦ ⟨hjk, by omega⟩, fun ⟨hjk, hj1⟩ ↦ ⟨hjk, by omega⟩⟩
    dsimp only [B]
    rw [heq]
    have hk_mem : k ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    have hadd := Finset.add_sum_erase _ y hk_mem
    change y k + ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ j.1 + 1 < n).erase k, y j = S at hadd
    omega
  rw [hstep_all (n - 1) (by omega) le_rfl, hBn]

/-- Alternate characterization of constant car-length vectors: a positive car-length vector
`y : Fin n → ℕ` (`0 < n`) is constant iff `1 + ∑_{j < n - 1} y j` belongs to
`Combinatorics.invariantSolutions y`. -/
theorem const_iff_one_add_sum_init_mem_invariantSolutions {n : ℕ} {y : Fin n → ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i) :
    (∀ i j : Fin n, y i = y j) ↔
      1 + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n), y j ∈
        invariantSolutions y := by
  set S := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n), y j
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hm : S + y iLast = ∑ j : Fin n, y j := sum_init_add_last hn y
  rw [mem_invariantSolutions hn, isInvariantParkingAssortment_singleNonOnePref_iff hn]
  constructor
  · intro hconst k
    by_cases hk : k.1 + 1 < n
    · have hyk_eq : y k = y iLast := hconst k iLast
      have hrun := parkingRun_update_one_add_sum_init hn hy hk hyk_eq.le
      have hyk_le_S : y k ≤ S :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      rw [isParkingAssortment_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases hik : i = k
        · subst hik; simp only [Function.update_self]; have := hy iLast; omega
        · simp only [Function.update_of_ne hik]; have := hy iLast; omega
      · rw [parkingOutcome_def, parkingRun_pred_succ hn, hrun]
        have hne_lk : iLast ≠ k := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [iLast] at hv; omega
        change (parkingStep _ (y iLast)
          (Function.update (fun _ : Fin n ↦ 1) k (1 + S) iLast) _).isSome
        simp only [Function.update_of_ne hne_lk]
        rw [parkingStep_Icc_union_left (hy iLast) (by omega) (by omega)]
        rfl
    · have hk_eq : k = iLast := Fin.ext (by dsimp [iLast]; omega)
      subst hk_eq
      have hupd_eq : Function.update (fun _ : Fin n ↦ 1) iLast (1 + S) =
          singleNonOnePref n (1 + S) := by
        rw [← singleNonOnePref_comp_swap_last hn (1 + S) iLast, Equiv.swap_self]; rfl
      rw [hupd_eq]
      refine (isParkingAssortment_of_monotone_iff hy (fun i ↦ ?_)
        (monotone_singleNonOnePref (Nat.le_add_right 1 S))).mpr fun i ↦ ?_
      · simp only [singleNonOnePref_apply]
        split_ifs <;> (have := hy iLast; omega)
      · simp only [singleNonOnePref_apply]
        split_ifs with hi
        · have hi_eq : i = iLast := Fin.ext (by dsimp [iLast]; omega)
          subst hi_eq
          have hfilt : (Finset.univ.filter (· < iLast)) =
              Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, iLast]
            have := j.2; omega
          rw [hfilt]
        · exact Nat.le_add_right 1 _
  · intro hall
    suffices hlast : ∀ k : Fin n, y k = y iLast from
      fun i j ↦ (hlast i).trans (hlast j).symm
    intro k
    by_cases hk : k.1 + 1 < n
    · have hpa := hall k
      obtain ⟨pos, _, hle, hub, _, _, _⟩ := exists_parkedPositions_of_isParkingAssortment hy hpa
      have hyk_le : y k ≤ y iLast := by
        have h1 : 1 + S ≤ pos k := by simpa using hle k
        have h2 := hub k
        have := hy k; omega
      by_contra hne
      have hyk_lt : y k < y iLast := lt_of_le_of_ne hyk_le hne
      have hyk_le_S : y k ≤ S :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      have hrun := parkingRun_update_one_add_sum_init hn hy hk hyk_le
      have hout := hpa.parkingOutcome_eq_some hy
      rw [parkingOutcome_def, parkingRun_pred_succ hn, hrun] at hout
      have hne_lk : iLast ≠ k := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [iLast] at hv; omega
      change parkingStep _ (y iLast)
        (Function.update (fun _ : Fin n ↦ 1) k (1 + S) iLast) _ = _ at hout
      simp only [Function.update_of_ne hne_lk] at hout
      obtain ⟨p, _, _, _, _, hunion⟩ := (parkingStep_eq_some_iff (hy iLast)).mp hout
      have hS_mem : S ∈ Finset.Icc 1 (∑ j, y j) :=
        Finset.mem_Icc.mpr ⟨by have := hy k; omega, by omega⟩
      have hm_mem : S + y iLast ∈ Finset.Icc 1 (∑ j, y j) :=
        Finset.mem_Icc.mpr ⟨by have := hy iLast; omega, by omega⟩
      rw [hunion, Finset.mem_union] at hS_mem hm_mem
      have hS_not : S ∉ Finset.Icc 1 (S - y k) ∪ Finset.Icc (S + 1) (S + y k) := by
        simp only [Finset.mem_union, Finset.mem_Icc]; have := hy k; omega
      have hm_not : S + y iLast ∉ Finset.Icc 1 (S - y k) ∪ Finset.Icc (S + 1) (S + y k) := by
        simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hS_p : S ∈ Finset.Icc p (p + y iLast - 1) := hS_mem.resolve_left hS_not
      have hm_p : S + y iLast ∈ Finset.Icc p (p + y iLast - 1) := hm_mem.resolve_left hm_not
      simp only [Finset.mem_Icc] at hS_p hm_p
      omega
    · have hk_eq : k = iLast := Fin.ext (by dsimp [iLast]; omega)
      rw [hk_eq]

/-- For any non-constant positive car-length vector `y : Fin n → ℕ`, every `w` in
`Combinatorics.invariantSolutions y` satisfies `w ≤ ∑_{j < n - 1} y j`. -/
theorem le_sum_init_of_mem_invariantSolutions_of_nonconstant {n : ℕ} {y : Fin n → ℕ} {w : ℕ}
    (hy : ∀ i, 0 < y i) (hnc : ∃ i j : Fin n, y i ≠ y j) (hw : w ∈ invariantSolutions y) :
    w ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 + 1 < n), y j := by
  obtain ⟨i₀, j₀, hij⟩ := hnc
  have hn : 0 < n := Nat.pos_of_ne_zero (by have := i₀.2; omega)
  have hle := le_one_add_sum_init_of_mem_invariantSolutions hn hy hw
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact absurd
      ((const_iff_one_add_sum_init_mem_invariantSolutions hn hy).mpr hw i₀ j₀) hij
  · omega

/-- Sharpness witness for the non-constant upper bound: `y = (1, 3, 3, 2)` is non-constant and
attains `7 = y 0 + y 1 + y 2 ∈ invariantSolutions ![1, 3, 3, 2]`. -/
theorem example_1332_mem_invariantSolutions :
    (∃ i j : Fin 4, (![1, 3, 3, 2] : Fin 4 → ℕ) i ≠ (![1, 3, 3, 2] : Fin 4 → ℕ) j) ∧
      7 ∈ invariantSolutions ![1, 3, 3, 2] := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  rw [mem_invariantSolutions (by decide),
    isInvariantParkingAssortment_singleNonOnePref_iff (by decide)]
  intro k
  fin_cases k <;> decide

/-! ### Essential sums, binary combinations, and `2 ^ (n - 1)` cardinality bound -/

/-- The finset `\mathcal{S}(y)` of *essential sums* `b^T y` with `b ∈ {0} × {0, 1}^{n - 1}`. -/
@[expose]
def essentialSums {n : ℕ} (y : Fin n → ℕ) : Finset ℕ :=
  ((Fintype.piFinset fun i : Fin n ↦
    if i.1 = 0 then ({0} : Finset ℕ) else ({0, 1} : Finset ℕ))).image
      (fun b ↦ ∑ i : Fin n, b i * y i)

theorem essentialSums_def {n : ℕ} (y : Fin n → ℕ) :
    essentialSums y =
      ((Fintype.piFinset fun i : Fin n ↦
        if i.1 = 0 then ({0} : Finset ℕ) else ({0, 1} : Finset ℕ))).image
          (fun b ↦ ∑ i : Fin n, b i * y i) := by rfl

@[simp, grind =]
theorem mem_essentialSums {n : ℕ} {y : Fin n → ℕ} {s : ℕ} :
    s ∈ essentialSums y ↔
      ∃ b : Fin n → ℕ, (∀ i : Fin n, i.1 = 0 → b i = 0) ∧
        (∀ i : Fin n, b i = 0 ∨ b i = 1) ∧ ∑ i : Fin n, b i * y i = s := by
  rw [essentialSums_def, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [Fintype.mem_piFinset] at hb
    refine ⟨b, fun i hi0 ↦ ?_, fun i ↦ ?_, rfl⟩
    · have hbi := hb i
      simp only [hi0, ↓reduceIte, Finset.mem_singleton] at hbi
      exact hbi
    · have hbi := hb i
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte, Finset.mem_singleton] at hbi
        exact Or.inl hbi
      · simp only [hi0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hbi
        exact hbi
  · rintro ⟨b, hb0, hb01, rfl⟩
    refine ⟨b, Fintype.mem_piFinset.mpr fun i ↦ ?_, rfl⟩
    by_cases hi0 : i.1 = 0
    · simp [hi0, hb0 i hi0]
    · simp [hi0, hb01 i]

/-- Subset-sum representation of `Combinatorics.essentialSums`: `\mathcal{S}(y)` is the image of
all subsets of `{1, …, n - 1}` under `T ↦ ∑ i ∈ T, y i`. -/
theorem essentialSums_eq_image_powerset {n : ℕ} (y : Fin n → ℕ) :
    essentialSums y =
      (Finset.univ.filter fun i : Fin n ↦ 0 < i.1).powerset.image (fun T ↦ ∑ i ∈ T, y i) := by
  ext s
  rw [mem_essentialSums, Finset.mem_image]
  constructor
  · rintro ⟨b, hb0, hb01, rfl⟩
    refine ⟨Finset.univ.filter fun i : Fin n ↦ b i = 1, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro i hi
      have hbi : b i = 1 := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      by_contra hnot
      have hi0 : i.1 = 0 := by omega
      have := hb0 i hi0; omega
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hb01 i with h | h <;> simp [h]
  · rintro ⟨T, hT, rfl⟩
    rw [Finset.mem_powerset] at hT
    refine ⟨fun i ↦ if i ∈ T then 1 else 0, fun i hi0 ↦ ?_, fun i ↦ ?_, ?_⟩
    · have hi_not : i ∉ T := fun h ↦ by have := (Finset.mem_filter.mp (hT h)).2; omega
      simp [hi_not]
    · by_cases hi : i ∈ T <;> simp [hi]
    · simp [Finset.sum_ite_mem]

private lemma card_tail_filter (n : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ 0 < i.1).card = n - 1 := by
  cases n with
  | zero => simp
  | succ m =>
    have heq : (Finset.univ.filter fun i : Fin (m + 1) ↦ 0 < i.1) = Finset.univ.erase 0 := by
      ext i
      cases i using Fin.cases with
      | zero => simp
      | succ j => simp
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin, Nat.add_sub_cancel]

private lemma prefix_subset_of_isParkingAssortment {n : ℕ} (hn : 0 < n)
    {y x : Fin n → ℕ} (hy : ∀ i, 0 < y i) (hx : IsParkingAssortment y x) :
    ∃ T ⊆ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1),
      x ⟨0, hn⟩ = 1 + ∑ i ∈ T, y i ∧
      (∀ i ∈ T, x i < x ⟨0, hn⟩) ∧
      ∀ p : Fin n, 0 < p.1 → x p = 1 →
        (∀ j : Fin n, 0 < j.1 → j < p → x ⟨0, hn⟩ - 1 < y j) →
        y p ≤ x ⟨0, hn⟩ - 1 → p ∈ T := by
  set z : Fin n := ⟨0, hn⟩
  have hz_val : z.1 = 0 := rfl
  have h1w : 1 ≤ x z := hx.one_le z
  obtain ⟨pos, _, hle, hub, hpair, hunion, hmin⟩ :=
    exists_parkedPositions_of_isParkingAssortment hy hx
  have hpos0 : pos z = x z := by
    by_contra hne
    have hlt : x z < pos z := lt_of_le_of_ne (hle z) (Ne.symm hne)
    refine hmin z (x z) le_rfl hlt ⟨by have := hub z; omega, ?_⟩
    have hempty : Finset.univ.filter (· < z) = ∅ := by
      ext j; simp [Fin.lt_def, hz_val]
    simp [hempty]
  let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ pos i < x z
  have hT_sub : T ⊆ Finset.univ.filter fun i : Fin n ↦ 0 < i.1 := by
    intro i hi
    have hlt : pos i < x z := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    by_contra h0
    have hi_eq : i = z := Fin.ext (by omega)
    rw [hi_eq, hpos0] at hlt
    exact lt_irrefl _ hlt
  have hbi : (T.biUnion fun i ↦ Finset.Icc (pos i) (pos i + y i - 1)) =
      Finset.Icc 1 (x z - 1) := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, T]
    constructor
    · rintro ⟨i, hpos_lt, hq1, hq2⟩
      have hiz : i ≠ z := fun h ↦ lt_irrefl _ (by rwa [h, hpos0] at hpos_lt)
      have h1_pos : 1 ≤ pos i := (hx.one_le i).trans (hle i)
      have hdisj : Disjoint (Finset.Icc (pos i) (pos i + y i - 1))
          (Finset.Icc (pos z) (pos z + y z - 1)) := hpair hiz
      rw [hpos0] at hdisj
      have hub_i : pos i + y i - 1 ≤ x z - 1 := by
        by_contra hgt
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (Finset.mem_Icc.mpr ⟨le_rfl, by have := hy z; omega⟩)
      omega
    · rintro ⟨hq1, hq2⟩
      have hq_all : q ∈ Finset.Icc 1 (∑ j, y j) := by
        refine Finset.mem_Icc.mpr ⟨hq1, ?_⟩
        have := hub z; rw [hpos0] at this; have := hy z; omega
      rw [← hunion, Finset.mem_biUnion] at hq_all
      obtain ⟨i, _, hi⟩ := hq_all
      rw [Finset.mem_Icc] at hi
      exact ⟨i, by omega, hi⟩
  have hsum_T : ∑ i ∈ T, y i = x z - 1 := by
    have hcard := congrArg Finset.card hbi
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hpair hij), Nat.card_Icc] at hcard
    have hcard_each : ∑ i ∈ T, (Finset.Icc (pos i) (pos i + y i - 1)).card = ∑ i ∈ T, y i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Nat.card_Icc]; have := hy i; omega
    rw [hcard_each] at hcard
    omega
  refine ⟨T, hT_sub, by omega,
    fun i hi ↦ (hle i).trans_lt (Finset.mem_filter.mp hi).2,
    fun p hp0 hxp hprev hyp ↦ ?_⟩
  have hpos_p_eq : pos p = 1 := by
    have h1_p : 1 ≤ pos p := hxp ▸ hle p
    by_contra hne
    have h1_lt : 1 < pos p := lt_of_le_of_ne h1_p (Ne.symm hne)
    refine hmin p 1 hxp.le h1_lt ⟨?_, ?_⟩
    · have := hub z; rw [hpos0] at this; have := hy z; have := hy p; omega
    · rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hjp : j < p := (Finset.mem_filter.mp hj).2
      have hw_le_posj : x z ≤ pos j := by
        by_cases hj0 : j.1 = 0
        · have hj_eq : j = z := Fin.ext hj0
          rw [hj_eq, hpos0]
        · have hj_gt : x z - 1 < y j := hprev j (by omega) hjp
          by_contra hlt_w
          have hj_in_T : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hlt_w⟩
          have hyj_le : y j ≤ ∑ i ∈ T, y i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj_in_T
          omega
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_Icc] at hq1 hq2
      omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
  have := hy p; omega

/-- Every element `w` of `Combinatorics.invariantSolutions y` (`0 < n`, positive car lengths `y`)
has the binary combination form `w = 1 + ∑ i, b i * y i` with `b 0 = 0` and `b i ∈ {0, 1}`. -/
theorem exists_binary_comb_of_mem_invariantSolutions {n : ℕ} {y : Fin n → ℕ} {w : ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i) (hw : w ∈ invariantSolutions y) :
    ∃ b : Fin n → ℕ, b ⟨0, hn⟩ = 0 ∧ (∀ i : Fin n, b i = 0 ∨ b i = 1) ∧
      w = 1 + ∑ i : Fin n, b i * y i := by
  have hx₀ : IsParkingAssortment y (Function.update (fun _ : Fin n ↦ 1) ⟨0, hn⟩ w) :=
    ((isInvariantParkingAssortment_singleNonOnePref_iff hn).mp
      ((mem_invariantSolutions hn).mp hw)) ⟨0, hn⟩
  obtain ⟨T, hT_sub, hw_eq, _, _⟩ := prefix_subset_of_isParkingAssortment hn hy hx₀
  simp only [Function.update_self] at hw_eq
  refine ⟨fun i ↦ if i ∈ T then 1 else 0, ?_, fun i ↦ ?_, ?_⟩
  · have hnot : (⟨0, hn⟩ : Fin n) ∉ T := fun h ↦ by
      have h0 := (Finset.mem_filter.mp (hT_sub h)).2
      exact Nat.lt_irrefl 0 h0
    simp [hnot]
  · by_cases hi : i ∈ T <;> simp [hi]
  · rw [hw_eq]
    simp [Finset.sum_ite_mem]

/-- For `0 < n` and positive car lengths `y`, `\mathcal{W}(y) ⊆ 1 + \mathcal{S}(y)`. -/
theorem invariantSolutions_subset_one_add_essentialSums {n : ℕ} {y : Fin n → ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i) :
    invariantSolutions y ⊆ (essentialSums y).image (1 + ·) := by
  intro w hw
  obtain ⟨b, hb0, hb01, rfl⟩ := exists_binary_comb_of_mem_invariantSolutions hn hy hw
  refine Finset.mem_image.mpr ⟨∑ i : Fin n, b i * y i, mem_essentialSums.mpr ?_, rfl⟩
  refine ⟨b, fun i hi0 ↦ ?_, hb01, rfl⟩
  have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0
  rwa [hi_eq]

private lemma card_essentialSums_le_two_pow {n : ℕ} (y : Fin n → ℕ) :
    (essentialSums y).card ≤ 2 ^ (n - 1) := by
  rw [essentialSums_eq_image_powerset]
  exact Finset.card_image_le.trans (by rw [Finset.card_powerset, card_tail_filter])

/-- For `0 < n` and positive car lengths `y`, `#(invariantSolutions y) ≤ 2 ^ (n - 1)`. -/
theorem card_invariantSolutions_le_two_pow {n : ℕ} {y : Fin n → ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i) :
    (invariantSolutions y).card ≤ 2 ^ (n - 1) :=
  (Finset.card_le_card (invariantSolutions_subset_one_add_essentialSums hn hy)).trans
    (Finset.card_image_le.trans (card_essentialSums_le_two_pow y))

/-! ### Superdecreasing car lengths and exact enumeration -/

/-- A car-length vector `y : Fin n → ℕ` is *superdecreasing* if each coordinate except the last
strictly exceeds the sum of all subsequent coordinates: `∑_{i > j} y i < y j` for `j.1 + 1 < n`. -/
def IsSuperdecreasing {n : ℕ} (y : Fin n → ℕ) : Prop :=
  ∀ j : Fin n, j.1 + 1 < n → ∑ i ∈ Finset.univ.filter (j < ·), y i < y j

theorem isSuperdecreasing_def {n : ℕ} (y : Fin n → ℕ) :
    IsSuperdecreasing y =
      (∀ j : Fin n, j.1 + 1 < n → ∑ i ∈ Finset.univ.filter (j < ·), y i < y j) := by rfl

theorem isSuperdecreasing_iff {n : ℕ} {y : Fin n → ℕ} :
    IsSuperdecreasing y ↔
      ∀ j : Fin n, j.1 + 1 < n → ∑ i ∈ Finset.univ.filter (j < ·), y i < y j := by rfl

/-- Computable decidability instance for `Combinatorics.IsSuperdecreasing`. -/
instance instDecidableIsSuperdecreasing {n : ℕ} (y : Fin n → ℕ) :
    Decidable (IsSuperdecreasing y) :=
  decidable_of_iff (∀ j : Fin n, j.1 + 1 < n → ∑ i ∈ Finset.univ.filter (j < ·), y i < y j)
    isSuperdecreasing_iff.symm

private lemma sum_gt_lt_of_isSuperdecreasing {n : ℕ} {y : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) (hsup : IsSuperdecreasing y) (j : Fin n) :
    ∑ i ∈ Finset.univ.filter (j < ·), y i < y j := by
  by_cases hj : j.1 + 1 < n
  · exact isSuperdecreasing_iff.mp hsup j hj
  · have hempty : Finset.univ.filter (j < ·) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Finset.notMem_empty,
        iff_false]
      have := i.2; have := j.2; omega
    rw [hempty, Finset.sum_empty]
    exact hy j

private lemma eq_of_sum_eq_of_isSuperdecreasing {n : ℕ} {y : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) (hsup : IsSuperdecreasing y) {T₁ T₂ : Finset (Fin n)}
    (hsum : ∑ i ∈ T₁, y i = ∑ i ∈ T₂, y i) : T₁ = T₂ := by
  by_contra hne
  have hsd_ne : (symmDiff T₁ T₂).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne; ext i
    have hnot : i ∉ symmDiff T₁ T₂ := hempty ▸ Finset.notMem_empty i
    simp only [Finset.mem_symmDiff] at hnot
    tauto
  set k := (symmDiff T₁ T₂).min' hsd_ne
  have hk_mem : k ∈ symmDiff T₁ T₂ := Finset.min'_mem _ hsd_ne
  have hlt_eq : T₁.filter (· < k) = T₂.filter (· < k) := by
    ext i
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hi, hik⟩ ↦ ⟨?_, hik⟩, fun ⟨hi, hik⟩ ↦ ⟨?_, hik⟩⟩
    · by_contra hi2
      exact not_le_of_gt hik (Finset.min'_le _ i (Finset.mem_symmDiff.mpr (Or.inl ⟨hi, hi2⟩)))
    · by_contra hi1
      exact not_le_of_gt hik (Finset.min'_le _ i (Finset.mem_symmDiff.mpr (Or.inr ⟨hi, hi1⟩)))
  have hsplit : ∀ T : Finset (Fin n),
      ∑ i ∈ T, y i = (∑ i ∈ T.filter (· < k), y i) +
        (if k ∈ T then y k else 0) + ∑ i ∈ T.filter (k < ·), y i := by
    intro T
    have hdisj1 : Disjoint (T.filter (· < k)) (T.filter (k ≤ ·)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt h1 h2
    have hunion1 : T = T.filter (· < k) ∪ T.filter (k ≤ ·) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hi ↦ (lt_or_ge i k).imp (⟨hi, ·⟩) (⟨hi, ·⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hge_split : ∑ i ∈ T.filter (k ≤ ·), y i =
        (if k ∈ T then y k else 0) + ∑ i ∈ T.filter (k < ·), y i := by
      split_ifs with hkT
      · have hins : T.filter (k ≤ ·) = insert k (T.filter (k < ·)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hi, hki⟩ ↦ (eq_or_lt_of_le hki).imp Eq.symm (⟨hi, ·⟩),
            fun h ↦ h.elim (fun hik ↦ ⟨hik ▸ hkT, hik.ge⟩) fun ⟨hi, hki⟩ ↦ ⟨hi, hki.le⟩⟩
        rw [hins, Finset.sum_insert (by simp)]
      · have heq : T.filter (k ≤ ·) = T.filter (k < ·) := by
          ext i; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hi, hki⟩ ↦ ⟨hi, lt_of_le_of_ne hki fun h ↦ hkT (h ▸ hi)⟩,
            fun ⟨hi, hki⟩ ↦ ⟨hi, hki.le⟩⟩
        rw [heq, zero_add]
    conv_lhs => rw [hunion1]
    rw [Finset.sum_union hdisj1, hge_split, add_assoc]
  have h1 := hsplit T₁
  have h2 := hsplit T₂
  rw [hlt_eq] at h1
  have hgt_bound : ∀ T : Finset (Fin n), ∑ i ∈ T.filter (k < ·), y i < y k := fun T ↦
    (Finset.sum_le_sum_of_subset fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩).trans_lt
      (sum_gt_lt_of_isSuperdecreasing hy hsup k)
  rcases Finset.mem_symmDiff.mp hk_mem with ⟨hk1, hk2⟩ | ⟨hk2, hk1⟩
  · simp only [hk1, hk2, ↓reduceIte] at h1 h2
    have := hgt_bound T₂; omega
  · simp only [hk1, hk2, ↓reduceIte] at h1 h2
    have := hgt_bound T₁; omega

private lemma card_essentialSums_of_isSuperdecreasing {n : ℕ} {y : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) (hsup : IsSuperdecreasing y) :
    (essentialSums y).card = 2 ^ (n - 1) := by
  rw [essentialSums_eq_image_powerset, Finset.card_image_iff.mpr, Finset.card_powerset,
    card_tail_filter]
  intro T₁ _ T₂ _ hsum
  exact eq_of_sum_eq_of_isSuperdecreasing hy hsup hsum

private lemma first_pref_isParkingAssortment_of_isSuperdecreasing {n : ℕ} (hn : 0 < n)
    {y : Fin n → ℕ} (hy : ∀ i, 0 < y i) (hsup : IsSuperdecreasing y)
    {T : Finset (Fin n)} (hT : T ⊆ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1)) :
    IsParkingAssortment y
      (Function.update (fun _ : Fin n ↦ 1) ⟨0, hn⟩ (1 + ∑ i ∈ T, y i)) := by
  set z : Fin n := ⟨0, hn⟩
  have hz_val : z.1 = 0 := rfl
  set s := ∑ i ∈ T, y i
  let m := ∑ i : Fin n, y i
  let x₀ := Function.update (fun _ : Fin n ↦ 1) z (1 + s)
  have hz_not_T : z ∉ T := fun h ↦ by
    have h0 := (Finset.mem_filter.mp (hT h)).2; omega
  have hsz_le_m : s + y z ≤ m := by
    have hsub : insert z T ⊆ Finset.univ := fun _ _ ↦ Finset.mem_univ _
    have hle := Finset.sum_le_sum_of_subset (f := y) hsub
    rw [Finset.sum_insert hz_not_T, add_comm] at hle
    exact hle
  let TC : Finset (Fin n) := (Finset.univ.filter fun i : Fin n ↦ 0 < i.1) \ T
  let A : ℕ → ℕ := fun r ↦ ∑ i ∈ T.filter (fun i ↦ i.1 < r), y i
  let B : ℕ → ℕ := fun r ↦ ∑ i ∈ TC.filter (fun i ↦ i.1 < r), y i
  have hrun : ∀ r, 1 ≤ r → r ≤ n →
      parkingRun m y x₀ r =
        some (Finset.Icc 1 (A r) ∪ Finset.Icc (s + 1) (s + y z + B r)) := by
    intro r hr1
    induction r, hr1 using Nat.le_induction with
    | base =>
      intro _
      have hA1 : A 1 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi0 := (Finset.mem_filter.mp (hT (Finset.mem_filter.mp hi).1)).2
          have hi1 := (Finset.mem_filter.mp hi).2; omega
      have hB1 : B 1 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2
          have hi1 := (Finset.mem_filter.mp hi).2; omega
      rw [parkingRun_succ_of_lt m y x₀ hn, parkingRun_zero, hA1, hB1]
      change parkingStep m (y z) (x₀ z) (some ∅) = _
      simp only [x₀, Function.update_self, Nat.add_zero]
      rw [parkingStep_eq_some_of_disjoint (hy z) (by omega) (by simp)]
      congr 1; ext q
      simp only [Finset.mem_union, Finset.notMem_empty, Finset.mem_Icc, false_or]
      have := hy z; omega
    | succ r _ ih =>
      intro hr_le
      have hr_lt : r < n := Nat.lt_of_succ_le hr_le
      let ir : Fin n := ⟨r, hr_lt⟩
      have hir_ne : ir ≠ z := fun h ↦ by have hv := congrArg Fin.val h; dsimp [ir, z] at hv; omega
      have hA_split : s = A r + ∑ i ∈ T.filter (fun i ↦ r ≤ i.1), y i := by
        have hdisj : Disjoint (T.filter fun i ↦ i.1 < r) (T.filter fun i ↦ r ≤ i.1) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt h1 h2
        have hunion : T = T.filter (fun i ↦ i.1 < r) ∪ T.filter (fun i ↦ r ≤ i.1) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun hi ↦ (lt_or_ge i.1 r).imp (⟨hi, ·⟩) (⟨hi, ·⟩),
            fun h ↦ h.elim And.left And.left⟩
        calc s = ∑ i ∈ T.filter (fun i ↦ i.1 < r) ∪ T.filter (fun i ↦ r ≤ i.1), y i := by
              rw [← hunion]
          _ = A r + ∑ i ∈ T.filter (fun i ↦ r ≤ i.1), y i := Finset.sum_union hdisj
      rw [parkingRun_succ_of_lt m y x₀ hr_lt, ih (Nat.le_of_succ_le hr_le)]
      change parkingStep m (y ir) (x₀ ir) _ = _
      simp only [x₀, Function.update_of_ne hir_ne]
      by_cases hirT : ir ∈ T
      · have hirTC : ir ∉ TC := fun h ↦ (Finset.mem_sdiff.mp h).2 hirT
        have hA_succ : A (r + 1) = A r + y ir := by
          dsimp only [A]; rw [sum_filter_lt_succ hr_lt T y]; simp [ir, hirT]
        have hB_succ : B (r + 1) = B r := by
          dsimp only [B]; rw [sum_filter_lt_succ hr_lt TC y]; simp [ir, hirTC]
        have hyir_le : y ir ≤ ∑ i ∈ T.filter (fun i ↦ r ≤ i.1), y i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hirT, le_rfl⟩)
        rw [parkingStep_Icc_union_left (hy ir) (by omega) (by omega), ← hA_succ, ← hB_succ]
      · have hirTC : ir ∈ TC :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [ir]; omega⟩,
            hirT⟩
        have hA_succ : A (r + 1) = A r := by
          dsimp only [A]; rw [sum_filter_lt_succ hr_lt T y]; simp [ir, hirT]
        have hB_succ : B (r + 1) = B r + y ir := by
          dsimp only [B]; rw [sum_filter_lt_succ hr_lt TC y]; simp [ir, hirTC]
        have hgap_lt : ∑ i ∈ T.filter (fun i ↦ r ≤ i.1), y i < y ir := by
          refine (Finset.sum_le_sum_of_subset fun i hi ↦ ?_).trans_lt
            (sum_gt_lt_of_isSuperdecreasing hy hsup ir)
          obtain ⟨hiT, hri⟩ := Finset.mem_filter.mp hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, Fin.lt_def.mpr ?_⟩
          exact lt_of_le_of_ne hri fun heq ↦ hirT ((Fin.ext heq.symm : i = ir) ▸ hiT)
        have htot_le : s + y z + B (r + 1) ≤ m := by
          let F := TC.filter (fun i ↦ i.1 < r + 1)
          have hdisj_TB : Disjoint T F := Finset.disjoint_left.mpr fun _ hiT hiF ↦
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hiF).1).2 hiT
          have hz_not_U : z ∉ T ∪ F := by
            simp only [Finset.mem_union, hz_not_T, false_or, F, TC, Finset.mem_filter,
              Finset.mem_sdiff, hz_val]
            omega
          have hsub_U : insert z (T ∪ F) ⊆ Finset.univ := fun _ _ ↦ Finset.mem_univ _
          have hle := Finset.sum_le_sum_of_subset (f := y) hsub_U
          rw [Finset.sum_insert hz_not_U, Finset.sum_union hdisj_TB] at hle
          change y z + (s + B (r + 1)) ≤ m at hle
          omega
        rw [parkingStep_Icc_union_right (hy ir) (by omega) (by have := hy z; omega)
          (by omega) (by omega), ← hA_succ,
          show s + y z + B r + y ir = s + y z + B (r + 1) by omega]
  rw [isParkingAssortment_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hiz : i = z
    · subst hiz; simp only [Function.update_self]; have := hy z; omega
    · simp only [Function.update_of_ne hiz]; have := hy z; omega
  · rw [parkingOutcome_def, hrun n hn le_rfl]
    rfl

/-- For `0 < n` and superdecreasing positive car lengths `y`,
`\mathcal{W}(y) = 1 + \mathcal{S}(y)`. -/
theorem invariantSolutions_eq_one_add_essentialSums_of_isSuperdecreasing {n : ℕ} {y : Fin n → ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i) (hsup : IsSuperdecreasing y) :
    invariantSolutions y = (essentialSums y).image (1 + ·) := by
  refine Finset.Subset.antisymm (invariantSolutions_subset_one_add_essentialSums hn hy) ?_
  intro w hw
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
  rw [essentialSums_eq_image_powerset, Finset.mem_image] at hs
  obtain ⟨T, hT_pow, rfl⟩ := hs
  have hT : T ⊆ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1) := Finset.mem_powerset.mp hT_pow
  rw [mem_invariantSolutions hn, isInvariantParkingAssortment_singleNonOnePref_iff hn]
  intro k
  by_cases hk0 : k.1 = 0
  · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
    rw [hk_eq]
    exact first_pref_isParkingAssortment_of_isSuperdecreasing hn hy hsup hT
  · let z : Fin n := ⟨0, hn⟩
    set s := ∑ i ∈ T, y i
    have hs_lt_y0 : s < y z :=
      (Finset.sum_le_sum_of_subset fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp (hT hi)).2⟩).trans_lt
        (sum_gt_lt_of_isSuperdecreasing hy hsup z)
    have hy0_le_m : y z ≤ ∑ j, y j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ z)
    rw [isParkingAssortment_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hik : i = k
      · subst hik; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hik]; have := hy z; omega
    · rw [parkingOutcome_def, parkingRun_eq_some_Icc_of_le_prefix_sum le_rfl
        (fun i _ ↦ ?_) (Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _)]
      · rfl
      · refine ⟨hy i, ?_, ?_⟩
        · by_cases hik : i = k
          · subst hik; simp
          · simp [Function.update_of_ne hik]
        · by_cases hik : i = k
          · subst hik
            simp only [Function.update_self]
            have hz_lt_k : z < i := Fin.lt_def.mpr (by dsimp [z]; omega)
            have hy0_le : y z ≤ ∑ j ∈ Finset.univ.filter (· < i), y j :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_lt_k⟩)
            omega
          · simp [Function.update_of_ne hik]

/-- For `0 < n` and superdecreasing positive car lengths `y`,
`#(invariantSolutions y) = 2 ^ (n - 1)`. -/
theorem card_invariantSolutions_of_isSuperdecreasing {n : ℕ} {y : Fin n → ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i) (hsup : IsSuperdecreasing y) :
    (invariantSolutions y).card = 2 ^ (n - 1) := by
  rw [invariantSolutions_eq_one_add_essentialSums_of_isSuperdecreasing hn hy hsup,
    Finset.card_image_of_injective _ (add_right_injective 1),
    card_essentialSums_of_isSuperdecreasing hy hsup]

private lemma parkingChar_le_one_of_isSuperdecreasing {n : ℕ} {y : Fin n → ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i) (hsup : IsSuperdecreasing y) :
    parkingChar y ≤ 1 := by
  by_contra hgt
  have hge2 : 2 ≤ parkingChar y := by omega
  obtain ⟨x, hx_mem, hx_deg⟩ :=
    exists_mem_invariantParkingAssortments_parkingDegree_eq_of_le hy hge2
  have hx : IsInvariantParkingAssortment y x := mem_invariantParkingAssortments.mp hx_mem
  rw [parkingDegree_def, Finset.card_eq_two] at hx_deg
  obtain ⟨a, b, hab_ne, hfilt⟩ := hx_deg
  have ha_mem : a ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 1) := by rw [hfilt]; simp
  have hb_mem : b ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 1) := by rw [hfilt]; simp
  have ha_ne1 : x a ≠ 1 := (Finset.mem_filter.mp ha_mem).2
  have hb_ne1 : x b ≠ 1 := (Finset.mem_filter.mp hb_mem).2
  have hex_pair : ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ 1 < x i₁ ∧ x i₁ ≤ x i₂ := by
    have ha1 := hx.isParkingAssortment.one_le a
    have hb1 := hx.isParkingAssortment.one_le b
    rcases le_total (x a) (x b) with hle | hle
    · exact ⟨a, b, hab_ne, by omega, hle⟩
    · exact ⟨b, a, hab_ne.symm, by omega, hle⟩
  obtain ⟨i₁, i₂, hi_ne, hw₁_gt, hw_le⟩ := hex_pair
  have hw₁_mem : x i₁ ∈ invariantSolutions y :=
    mem_invariantSolutions_of_isInvariantParkingAssortment hy hx i₁
  rw [invariantSolutions_eq_one_add_essentialSums_of_isSuperdecreasing hn hy hsup,
    Finset.mem_image] at hw₁_mem
  obtain ⟨s₁, hs₁, hw₁_eq⟩ := hw₁_mem
  rw [essentialSums_eq_image_powerset, Finset.mem_image] at hs₁
  obtain ⟨T₁, hT₁_pow, rfl⟩ := hs₁
  have hT₁ : T₁ ⊆ Finset.univ.filter (fun i : Fin n ↦ 0 < i.1) := Finset.mem_powerset.mp hT₁_pow
  have hT₁_ne : T₁.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hw₁_eq
    omega
  obtain ⟨k, hk_T₁⟩ := hT₁_ne
  have hk_ne_z : k ≠ ⟨0, hn⟩ := fun h ↦ by
    have h0 := (Finset.mem_filter.mp (hT₁ hk_T₁)).2; rw [h] at h0; exact Nat.lt_irrefl 0 h0
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ i₁
  have hτ₁_z : τ₁ ⟨0, hn⟩ = i₁ := Equiv.swap_apply_left ⟨0, hn⟩ i₁
  have hτ₁k_ne : τ₁ k ≠ i₁ := fun h ↦ hk_ne_z (τ₁.injective (h.trans hτ₁_z.symm))
  let σ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ k) i₂ * τ₁
  have hσ_z : σ ⟨0, hn⟩ = i₁ := by
    simp [σ, Equiv.Perm.mul_apply, hτ₁_z, Equiv.swap_apply_of_ne_of_ne hτ₁k_ne.symm hi_ne]
  have hσ_k : σ k = i₂ := by simp [σ, Equiv.Perm.mul_apply]
  have hxσ : IsParkingAssortment y (x ∘ σ) := isInvariantParkingAssortment_iff.mp hx σ
  obtain ⟨T₂, _, hsum_T₂, hlt_T₂, _⟩ := prefix_subset_of_isParkingAssortment hn hy hxσ
  simp only [Function.comp_apply, hσ_z] at hsum_T₂
  have hT_eq : T₂ = T₁ := eq_of_sum_eq_of_isSuperdecreasing hy hsup (by omega)
  have hk_lt := hlt_T₂ k (hT_eq ▸ hk_T₁)
  simp only [Function.comp_apply, hσ_k, hσ_z] at hk_lt
  omega

/-- Every superdecreasing positive car-length vector `y : Fin n → ℕ` with `2 ≤ n` has
characteristic `1`. -/
theorem parkingChar_eq_one_of_isSuperdecreasing {n : ℕ} {y : Fin n → ℕ}
    (hn2 : 2 ≤ n) (hy : ∀ i, 0 < y i) (hsup : IsSuperdecreasing y) :
    parkingChar y = 1 := by
  have hn : 0 < n := by omega
  have hle : parkingChar y ≤ 1 := parkingChar_le_one_of_isSuperdecreasing hn hy hsup
  let i₁ : Fin n := ⟨1, hn2⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hs_mem : y i₁ ∈ essentialSums y := by
    rw [essentialSums_eq_image_powerset, Finset.mem_image]
    refine ⟨{i₁}, Finset.mem_powerset.mpr fun j hj ↦ ?_, by simp⟩
    rw [Finset.mem_singleton.mp hj]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i₁]⟩
  have hw_mem : 1 + y i₁ ∈ invariantSolutions y := by
    rw [invariantSolutions_eq_one_add_essentialSums_of_isSuperdecreasing hn hy hsup]
    exact Finset.mem_image_of_mem _ hs_mem
  have hinv : IsInvariantParkingAssortment y (singleNonOnePref n (1 + y i₁)) :=
    (mem_invariantSolutions hn).mp hw_mem
  have hdeg_pos : 1 ≤ parkingDegree (singleNonOnePref n (1 + y i₁)) := by
    rw [parkingDegree_def, Finset.one_le_card]
    refine ⟨iLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hval : iLast.1 + 1 = n := by dsimp [iLast]; omega
    simp only [singleNonOnePref_apply, hval, ↓reduceIte]
    have := hy i₁; omega
  have hge1 : 1 ≤ parkingChar y := hdeg_pos.trans (parkingDegree_le_parkingChar hinv)
  omega

/-- For `0 < n` and superdecreasing positive car lengths `y`, the nondecreasing invariant parking
assortments of `y` are precisely `(1^{n - 1}, 1 + s)` for `s ∈ essentialSums y`. -/
theorem nondecInvariantParkingAssortments_eq_of_isSuperdecreasing {n : ℕ} {y : Fin n → ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i) (hsup : IsSuperdecreasing y) :
    nondecInvariantParkingAssortments y =
      (essentialSums y).image (fun s ↦ singleNonOnePref n (1 + s)) := by
  let iLast : Fin n := ⟨n - 1, by omega⟩
  have hchar_le : parkingChar y ≤ 1 := parkingChar_le_one_of_isSuperdecreasing hn hy hsup
  ext x
  rw [mem_nondecInvariantParkingAssortments, Finset.mem_image]
  constructor
  · rintro ⟨hx_inv, hx_mono⟩
    have hx_deg : parkingDegree x ≤ 1 := (parkingDegree_le_parkingChar hx_inv).trans hchar_le
    have hx_init_one : ∀ i : Fin n, i.1 + 1 < n → x i = 1 := by
      intro i hi
      by_contra hne1
      have h1_lt : 1 < x i := lt_of_le_of_ne (hx_inv.isParkingAssortment.one_le i) (Ne.symm hne1)
      have hlast_ne1 : x iLast ≠ 1 := by
        have hle_last : x i ≤ x iLast := hx_mono (Fin.le_def.mpr (by dsimp [iLast]; omega))
        omega
      have hi_ne_last : i ≠ iLast := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [iLast] at hv; omega
      have hsub : ({i, iLast} : Finset (Fin n)) ⊆ Finset.univ.filter (fun j ↦ x j ≠ 1) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1⟩
        · rw [Finset.mem_singleton.mp hj']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_ne1⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hi_ne_last, ← parkingDegree_def] at hcard
      omega
    have hw_mem : x iLast ∈ invariantSolutions y :=
      mem_invariantSolutions_of_isInvariantParkingAssortment hy hx_inv iLast
    rw [invariantSolutions_eq_one_add_essentialSums_of_isSuperdecreasing hn hy hsup,
      Finset.mem_image] at hw_mem
    obtain ⟨s, hs, hs_eq⟩ := hw_mem
    refine ⟨s, hs, ?_⟩
    ext i
    simp only [singleNonOnePref_apply]
    split_ifs with hi
    · have hi_eq : i = iLast := Fin.ext (by dsimp [iLast]; omega)
      rw [hi_eq, hs_eq]
    · exact (hx_init_one i (by have := i.2; omega)).symm
  · rintro ⟨s, hs, rfl⟩
    have hw_mem : 1 + s ∈ invariantSolutions y := by
      rw [invariantSolutions_eq_one_add_essentialSums_of_isSuperdecreasing hn hy hsup]
      exact Finset.mem_image_of_mem _ hs
    exact ⟨(mem_invariantSolutions hn).mp hw_mem,
      monotone_singleNonOnePref (Nat.le_add_right 1 s)⟩

/-- For `0 < n` and superdecreasing positive car lengths `y`,
`#(nondecInvariantParkingAssortments y) = 2 ^ (n - 1)`. -/
theorem card_nondecInvariantParkingAssortments_of_isSuperdecreasing {n : ℕ} {y : Fin n → ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i) (hsup : IsSuperdecreasing y) :
    (nondecInvariantParkingAssortments y).card = 2 ^ (n - 1) := by
  let iLast : Fin n := ⟨n - 1, by omega⟩
  rw [nondecInvariantParkingAssortments_eq_of_isSuperdecreasing hn hy hsup,
    Finset.card_image_of_injective, card_essentialSums_of_isSuperdecreasing hy hsup]
  intro s₁ s₂ h
  have hval := congrFun h iLast
  have hl : iLast.1 + 1 = n := by dsimp [iLast]; omega
  simp only [singleNonOnePref_apply, hl, ↓reduceIte] at hval
  omega

/-- For `0 < n` and superdecreasing positive car lengths `y`,
`#(invariantParkingAssortments y) = 2 ^ (n - 1) * n - n + 1`. -/
theorem card_invariantParkingAssortments_of_isSuperdecreasing {n : ℕ} {y : Fin n → ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i) (hsup : IsSuperdecreasing y) :
    (invariantParkingAssortments y).card = 2 ^ (n - 1) * n - n + 1 := by
  have hchar_le : parkingChar y ≤ 1 := parkingChar_le_one_of_isSuperdecreasing hn hy hsup
  let P : Finset (ℕ × Fin n) := ((invariantSolutions y).erase 1) ×ˢ Finset.univ
  let φ : ℕ × Fin n → (Fin n → ℕ) := fun p ↦ Function.update (fun _ : Fin n ↦ 1) p.2 p.1
  have hdecomp : invariantParkingAssortments y = insert (fun _ : Fin n ↦ 1) (P.image φ) := by
    ext x
    simp only [mem_invariantParkingAssortments, Finset.mem_insert, Finset.mem_image, P, φ]
    constructor
    · intro hx
      have hdeg : parkingDegree x ≤ 1 := (parkingDegree_le_parkingChar hx).trans hchar_le
      rcases Nat.eq_zero_or_pos (parkingDegree x) with h0 | hpos
      · exact Or.inl (parkingDegree_eq_zero_iff.mp h0)
      · have hdeg1 : parkingDegree x = 1 := by omega
        rw [parkingDegree_def, Finset.card_eq_one] at hdeg1
        obtain ⟨k, hk_filt⟩ := hdeg1
        have hk_mem : k ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 1) := by
          rw [hk_filt]; simp
        have hxk_ne1 : x k ≠ 1 := (Finset.mem_filter.mp hk_mem).2
        have hxk_mem : x k ∈ invariantSolutions y :=
          mem_invariantSolutions_of_isInvariantParkingAssortment hy hx k
        refine Or.inr ⟨(x k, k), Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hxk_ne1, hxk_mem⟩, Finset.mem_univ k⟩, ?_⟩
        ext j
        by_cases hjk : j = k
        · subst hjk; simp
        · have hj_not : j ∉ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 1) := by
            rw [hk_filt, Finset.mem_singleton]; exact hjk
          have hxj_eq1 : x j = 1 := by
            by_contra hne
            exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [Function.update_of_ne hjk, hxj_eq1]
    · rintro (rfl | ⟨⟨w, k⟩, hwk, rfl⟩)
      · exact isInvariantParkingAssortment_const_one hy
      · have hw_mem : w ∈ invariantSolutions y :=
          Finset.mem_of_mem_erase (Finset.mem_product.mp hwk).1
        rw [← singleNonOnePref_comp_swap_last hn w k, isInvariantParkingAssortment_comp_equiv]
        exact (mem_invariantSolutions hn).mp hw_mem
  have hnot_in : (fun _ : Fin n ↦ 1) ∉ P.image φ := by
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
      and_true, not_exists, not_and, P, φ]
    rintro ⟨w, k⟩ ⟨hw_ne, _⟩ heq
    have hval := congrFun heq k
    simp only [Function.update_self] at hval
    exact hw_ne hval
  have hinj : Set.InjOn φ P := by
    rintro ⟨w₁, k₁⟩ h₁ ⟨w₂, k₂⟩ _ heq
    have hw₁_ne : w₁ ≠ 1 := (Finset.mem_erase.mp (Finset.mem_product.mp h₁).1).1
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      have hv := congrFun heq k₁
      simp only [φ, Function.update_self, Function.update_of_ne hne] at hv
      exact hw₁_ne hv
    subst hk_eq
    have hv := congrFun heq k₁
    simp only [φ, Function.update_self] at hv
    exact Prod.ext hv rfl
  have hcard_P : P.card = (2 ^ (n - 1) - 1) * n := by
    dsimp only [P]
    rw [Finset.card_product, Finset.card_erase_of_mem (one_mem_invariantSolutions hn hy),
      card_invariantSolutions_of_isSuperdecreasing hn hy hsup, Finset.card_fin]
  rw [hdecomp, Finset.card_insert_of_notMem hnot_in, Finset.card_image_of_injOn hinj, hcard_P,
    Nat.sub_mul, one_mul]

/-- Concrete intended-domain witness: `y = (8, 4, 2, 1)` is superdecreasing. -/
theorem isSuperdecreasing_example_8421 : IsSuperdecreasing ![8, 4, 2, 1] := by
  decide

/-! ### Necessary conditions for `#\mathcal{W}(y) = 2 ^ (n - 1)` and `(7, 5, 3, 1)` remark -/

/-- If `1 + ∑_{j > 0} y j` belongs to `Combinatorics.invariantSolutions y` (`0 < n`, positive car
lengths `y`), then `y 0` is a maximum coordinate of `y`. -/
theorem first_ge_of_one_add_tail_sum_mem_invariantSolutions {n : ℕ} {y : Fin n → ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i)
    (hmem : 1 + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.1), y j ∈ invariantSolutions y)
    (k : Fin n) : y k ≤ y ⟨0, hn⟩ := by
  let z : Fin n := ⟨0, hn⟩
  set S := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.1), y j
  have hsum : y z + S = ∑ j : Fin n, y j := by
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ 0 < j.1) = Finset.univ.erase z := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun hj hjeq ↦ by subst hjeq; exact Nat.lt_irrefl 0 hj,
        fun hne ↦ Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv)⟩
    dsimp only [S]
    rw [hfilt, Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  have hpa : IsParkingAssortment y (Function.update (fun _ : Fin n ↦ 1) k (1 + S)) :=
    ((isInvariantParkingAssortment_singleNonOnePref_iff hn).mp
      ((mem_invariantSolutions hn).mp hmem)) k
  obtain ⟨pos, _, hle, hub, _, _, _⟩ := exists_parkedPositions_of_isParkingAssortment hy hpa
  have h1 : 1 + S ≤ pos k := by simpa using hle k
  have h2 := hub k
  have hyk := hy k
  change y k ≤ y z
  omega

/-- Necessary almost-superdecreasing condition for attaining the `2 ^ (n - 1)` bound: if `2 ≤ n`,
all car lengths are positive, and `#(invariantSolutions y) = 2 ^ (n - 1)`, then `y 1 ≤ y 0` and
`∑_{i > j} y i < y j` for every `j` with `1 ≤ j.1` and `j.1 + 1 < n`. -/
theorem almostSuperdecreasing_of_card_invariantSolutions_eq {n : ℕ} {y : Fin n → ℕ}
    (hn : 2 ≤ n) (hy : ∀ i, 0 < y i) (hcard : (invariantSolutions y).card = 2 ^ (n - 1)) :
    y ⟨1, by omega⟩ ≤ y ⟨0, by omega⟩ ∧
      ∀ j : Fin n, 1 ≤ j.1 → j.1 + 1 < n → ∑ i ∈ Finset.univ.filter (j < ·), y i < y j := by
  have hn0 : 0 < n := by omega
  let tail : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < i.1
  have hsub : invariantSolutions y ⊆ (essentialSums y).image (1 + ·) :=
    invariantSolutions_subset_one_add_essentialSums hn0 hy
  have hcard_ess_le : (essentialSums y).card ≤ 2 ^ (n - 1) := card_essentialSums_le_two_pow y
  have hcard_img_le : ((essentialSums y).image (1 + ·)).card ≤ 2 ^ (n - 1) :=
    Finset.card_image_le.trans hcard_ess_le
  have heq_sol : invariantSolutions y = (essentialSums y).image (1 + ·) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hcard_ess : (essentialSums y).card = 2 ^ (n - 1) := by
    have := Finset.card_le_card hsub
    have := Finset.card_image_le (f := (1 + ·)) (s := essentialSums y)
    omega
  have hcard_pow : tail.powerset.card = 2 ^ (n - 1) := by
    rw [Finset.card_powerset, card_tail_filter]
  have hinj_pow : Set.InjOn (fun T : Finset (Fin n) ↦ ∑ i ∈ T, y i) tail.powerset := by
    apply Finset.injOn_of_card_image_eq
    rw [← essentialSums_eq_image_powerset, hcard_ess, hcard_pow]
  have htail_mem : 1 + ∑ j ∈ tail, y j ∈ invariantSolutions y := by
    rw [heq_sol, Finset.mem_image]
    refine ⟨∑ j ∈ tail, y j, ?_, rfl⟩
    rw [essentialSums_eq_image_powerset, Finset.mem_image]
    exact ⟨tail, Finset.mem_powerset_self tail, rfl⟩
  refine ⟨first_ge_of_one_add_tail_sum_mem_invariantSolutions hn0 hy htail_mem ⟨1, by omega⟩, ?_⟩
  suffices hind : ∀ k : ℕ, ∀ j : Fin n, j.1 = k → 1 ≤ j.1 → j.1 + 1 < n →
      ∑ i ∈ Finset.univ.filter (j < ·), y i < y j by
    intro j hj1 hj2
    exact hind j.1 j rfl hj1 hj2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p hp_eq hp1 _
    by_contra hnot_lt
    let Tp : Finset (Fin n) := Finset.univ.filter (p < ·)
    have hTp_tail : Tp ∈ tail.powerset := by
      rw [Finset.mem_powerset]
      intro i hi
      have hpi : p < i := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by have : p.1 < i.1 := hpi; omega⟩
    set sp := ∑ i ∈ Tp, y i
    have hmem_sp : 1 + sp ∈ invariantSolutions y := by
      rw [heq_sol, Finset.mem_image]
      refine ⟨sp, ?_, rfl⟩
      rw [essentialSums_eq_image_powerset, Finset.mem_image]
      exact ⟨Tp, hTp_tail, rfl⟩
    have hx₀ : IsParkingAssortment y (Function.update (fun _ : Fin n ↦ 1) ⟨0, hn0⟩ (1 + sp)) :=
      ((isInvariantParkingAssortment_singleNonOnePref_iff hn0).mp
        ((mem_invariantSolutions hn0).mp hmem_sp)) ⟨0, hn0⟩
    obtain ⟨T', hT'_sub, hsp_eq, _, hp_mem_imp⟩ := prefix_subset_of_isParkingAssortment hn0 hy hx₀
    simp only [Function.update_self, Nat.add_sub_cancel_left] at hsp_eq hp_mem_imp
    have hp_ne_z : p ≠ ⟨0, hn0⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    have hp_in_T' : p ∈ T' := by
      refine hp_mem_imp p (by omega) (by simp [Function.update_of_ne hp_ne_z])
        (fun j _ hjp ↦ ?_) (by omega)
      have hj_lt_k : j.1 < k := hp_eq ▸ hjp
      have hj_ih : ∑ i ∈ Finset.univ.filter (j < ·), y i < y j :=
        ih j.1 hj_lt_k j rfl (by omega) (by omega)
      have hsub_jp : Tp ⊆ Finset.univ.filter (j < ·) := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hjp.trans (Finset.mem_filter.mp hi).2⟩
      have hle_sum : sp ≤ ∑ i ∈ Finset.univ.filter (j < ·), y i :=
        Finset.sum_le_sum_of_subset hsub_jp
      omega
    have hT'_eq : T' = Tp :=
      hinj_pow (Finset.mem_powerset.mpr hT'_sub) hTp_tail (by dsimp only; omega)
    rw [hT'_eq] at hp_in_T'
    exact lt_irrefl p (Finset.mem_filter.mp hp_in_T').2

/-- Counterexample `y = (7, 5, 3, 1)` showing that the almost-superdecreasing necessary condition
is not sufficient for `#(invariantSolutions y) = 2 ^ (n - 1)`: `y` satisfies `y 1 ≤ y 0` and
`∑_{i > j} y i < y j` for `j ∈ {1, 2}`, yet `invariantSolutions ![7, 5, 3, 1]` equals
`{1, 2, 4, 5, 6, 7, 9}` and has cardinality `7 < 8`. -/
theorem example_7531_almostSuperdecreasing_card_lt :
    (![7, 5, 3, 1] : Fin 4 → ℕ) 1 ≤ (![7, 5, 3, 1] : Fin 4 → ℕ) 0 ∧
      (∀ j : Fin 4, 1 ≤ j.1 → j.1 + 1 < 4 →
        ∑ i ∈ Finset.univ.filter (j < ·), (![7, 5, 3, 1] : Fin 4 → ℕ) i <
          (![7, 5, 3, 1] : Fin 4 → ℕ) j) ∧
      invariantSolutions ![7, 5, 3, 1] = {1, 2, 4, 5, 6, 7, 9} ∧
      (invariantSolutions ![7, 5, 3, 1]).card = 7 := by
  let y₀ : Fin 4 → ℕ := ![7, 5, 3, 1]
  have hy₀ : ∀ i : Fin 4, 0 < y₀ i := by decide
  have hsol : invariantSolutions y₀ = {1, 2, 4, 5, 6, 7, 9} := by
    have hsub := invariantSolutions_subset_one_add_essentialSums (by decide) hy₀
    have hess : (essentialSums y₀).image (1 + ·) = {1, 2, 4, 5, 6, 7, 9, 10} := by
      rw [essentialSums_eq_image_powerset]; decide
    rw [hess] at hsub
    have hnot10 : 10 ∉ invariantSolutions y₀ := by
      intro h10
      have hpa := ((isInvariantParkingAssortment_singleNonOnePref_iff (by decide)).mp
        ((mem_invariantSolutions (by decide)).mp h10)) 1
      have heq : Function.update (fun _ : Fin 4 ↦ 1) 1 10 = ![1, 10, 1, 1] := by
        ext i; fin_cases i <;> rfl
      rw [heq] at hpa
      exact absurd hpa (by decide)
    have hmem_each : ∀ w ∈ ({1, 2, 4, 5, 6, 7, 9} : Finset ℕ), w ∈ invariantSolutions y₀ := by
      intro w hw
      rw [mem_invariantSolutions (by decide),
        isInvariantParkingAssortment_singleNonOnePref_iff (by decide)]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro k; fin_cases k <;> decide)
    ext w
    refine ⟨fun hw ↦ ?_, hmem_each w⟩
    have hc := hsub hw
    by_cases h10 : w = 10
    · exact absurd (h10 ▸ hw) hnot10
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢; omega
  refine ⟨by decide, by decide, hsol, ?_⟩
  change (invariantSolutions y₀).card = 7
  rw [hsol]
  decide

/-! ### Nondecreasing invariant assortment decomposition and universal binomial bound -/

/-- Every nondecreasing permutation-invariant parking assortment `x` for positive car lengths `y`
belongs to `{1}^{n - \chi(y)} × \mathcal{W}(y)^{\chi(y)}`: its first `n - parkingChar y` entries
equal `1`, and its remaining `parkingChar y` entries belong to `Combinatorics.invariantSolutions y`.
-/
theorem mem_nondecInvariantParkingAssortments_structure {n : ℕ} {y x : Fin n → ℕ}
    (hy : ∀ i, 0 < y i) (hx : x ∈ nondecInvariantParkingAssortments y) :
    (∀ i : Fin n, i.1 < n - parkingChar y → x i = 1) ∧
      (∀ i : Fin n, n - parkingChar y ≤ i.1 → x i ∈ invariantSolutions y) := by
  obtain ⟨hx_inv, hx_mono⟩ := mem_nondecInvariantParkingAssortments.mp hx
  refine ⟨fun i hi ↦ ?_,
    fun i _ ↦ mem_invariantSolutions_of_isInvariantParkingAssortment hy hx_inv i⟩
  by_contra hne1
  have h1_lt : 1 < x i := lt_of_le_of_ne (hx_inv.isParkingAssortment.one_le i) (Ne.symm hne1)
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ i.1 ≤ j.1
  have hS_sub : S ⊆ Finset.univ.filter (fun j : Fin n ↦ x j ≠ 1) := by
    intro j hj
    have hij : i ≤ j := Fin.le_def.mpr (Finset.mem_filter.mp hj).2
    have hxj : 1 < x j := h1_lt.trans_le (hx_mono hij)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
  have hS_card : S.card = n - i.1 := by
    have hbij : S.card = (Finset.univ : Finset (Fin (n - i.1))).card :=
      Finset.card_bij (fun j hj ↦ ⟨j.1 - i.1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          have hv := congrArg Fin.val heq; dsimp at hv
          exact Fin.ext (by omega))
        (fun t _ ↦ ⟨⟨i.1 + t.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
    rw [hbij, Finset.card_fin]
  have hdeg_le : S.card ≤ parkingChar y :=
    (Finset.card_le_card hS_sub).trans
      (parkingDegree_def x ▸ parkingDegree_le_parkingChar hx_inv)
  omega

private lemma eq_of_strictMono_image_eq {k : ℕ} {φ₁ φ₂ : Fin k → ℕ}
    (h₁ : StrictMono φ₁) (h₂ : StrictMono φ₂)
    (himg : Finset.univ.image φ₁ = Finset.univ.image φ₂) : φ₁ = φ₂ := by
  suffices hall : ∀ r : ℕ, ∀ j : Fin k, j.1 = r → φ₁ j = φ₂ j by
    ext j; exact hall j.1 j rfl
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro j hjr
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : φ₁ j ∈ Finset.univ.image φ₂ :=
        himg ▸ Finset.mem_image_of_mem φ₁ (Finset.mem_univ j)
      obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hmem
      rcases lt_or_ge i j with hij | hij
      · have hih := ih i.1 (hjr ▸ hij) i rfl
        have := h₁ hij; omega
      · have := h₂.monotone hij; omega
    · have hmem : φ₂ j ∈ Finset.univ.image φ₁ :=
        himg.symm ▸ Finset.mem_image_of_mem φ₂ (Finset.mem_univ j)
      obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hmem
      rcases lt_or_ge i j with hij | hij
      · have hih := ih i.1 (hjr ▸ hij) i rfl
        have := h₂ hij; omega
      · have := h₁.monotone hij; omega

private lemma choose_multichoose_mono_right {M c₁ c₂ : ℕ} (hM : 1 ≤ M) (hc : c₁ ≤ c₂) :
    (M + c₁ - 1).choose c₁ ≤ (M + c₂ - 1).choose c₂ := by
  induction c₂, hc using Nat.le_induction with
  | base => exact le_rfl
  | succ c _ ih =>
    have heq : M + (c + 1) - 1 = (M + c - 1) + 1 := by omega
    rw [heq, Nat.choose_succ_succ]
    exact ih.trans (Nat.le_add_right _ _)

/-- Universal upper bound on the number of nondecreasing permutation-invariant parking assortments:
for any `0 < n` and positive car-length vector `y : Fin n → ℕ`,
`#(nondecInvariantParkingAssortments y) ≤ (2 ^ (n - 1) + n - 2).choose (n - 1)`. -/
theorem card_nondecInvariantParkingAssortments_le_choose {n : ℕ} {y : Fin n → ℕ}
    (hn : 0 < n) (hy : ∀ i, 0 < y i) :
    (nondecInvariantParkingAssortments y).card ≤ (2 ^ (n - 1) + n - 2).choose (n - 1) := by
  let W : Finset ℕ := invariantSolutions y
  let C : ℕ := parkingChar y
  have h1_mem : 1 ∈ W := one_mem_invariantSolutions hn hy
  have hW_pos : 1 ≤ W.card := Finset.one_le_card.mpr ⟨1, h1_mem⟩
  have hW_ub : W.card ≤ 2 ^ (n - 1) := card_invariantSolutions_le_two_pow hn hy
  have hC_ub : C ≤ n - 1 := parkingChar_le_pred hy
  let rk : ℕ → ℕ := fun a ↦ (W.filter (· < a)).card
  have hrk_lt : ∀ {a : ℕ}, a ∈ W → rk a < W.card := by
    intro a ha
    have hsub : W.filter (· < a) ⊆ W.erase a := fun b hb ↦
      Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hb).1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ha] at hle
    change rk a ≤ W.card - 1 at hle
    omega
  have hrk_mono : Monotone rk := fun a b hab ↦
    Finset.card_le_card fun q hq ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1,
        (Finset.mem_filter.mp hq).2.trans_le hab⟩
  have hrk_inj : Set.InjOn rk W := by
    intro a ha b hb heq
    by_contra hne
    have hlt_imp : ∀ {u v : ℕ}, u ∈ W → u < v → rk u + 1 ≤ rk v := fun {u v} hu huv ↦ by
      have hnot : u ∉ W.filter (· < u) := by simp
      have hsub : insert u (W.filter (· < u)) ⊆ W.filter (· < v) := fun q hq ↦
        (Finset.mem_insert.mp hq).elim (fun hqu ↦ Finset.mem_filter.mpr ⟨hqu ▸ hu, hqu ▸ huv⟩)
          fun hq' ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hq').1, (Finset.mem_filter.mp hq').2.trans huv⟩
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem hnot] at hc
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hlt_imp ha hlt; omega
    · have := hlt_imp hb hgt; omega
  let idx : Fin C → Fin n := fun j ↦ ⟨n - C + j.1, by omega⟩
  let ψ : (Fin n → ℕ) → Fin C → ℕ := fun x j ↦ rk (x (idx j)) + j.1
  let F : (Fin n → ℕ) → Finset ℕ := fun x ↦ Finset.univ.image (ψ x)
  have hψ_strict : ∀ {x : Fin n → ℕ}, Monotone x → StrictMono (ψ x) := by
    intro x hx_mono j₁ j₂ hj
    have hidx_le : idx j₁ ≤ idx j₂ :=
      Fin.le_def.mpr (by dsimp [idx]; have : j₁.1 < j₂.1 := hj; omega)
    have hrk_le : rk (x (idx j₁)) ≤ rk (x (idx j₂)) := hrk_mono (hx_mono hidx_le)
    have hj_lt : j₁.1 < j₂.1 := hj
    dsimp only [ψ]
    omega
  have hmaps : ∀ x ∈ nondecInvariantParkingAssortments y,
      F x ∈ (Finset.range (W.card + C - 1)).powersetCard C := by
    intro x hx
    obtain ⟨_, hx_W⟩ := mem_nondecInvariantParkingAssortments_structure hy hx
    have hx_mono := (mem_nondecInvariantParkingAssortments.mp hx).2
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_range]
      have hx_mem : x (idx j) ∈ W := hx_W (idx j) (by dsimp [idx]; omega)
      have := hrk_lt hx_mem
      have := j.2
      dsimp only [ψ]
      omega
    · rw [Finset.card_image_of_injective _ (hψ_strict hx_mono).injective, Finset.card_fin]
  have hinj : Set.InjOn F (nondecInvariantParkingAssortments y) := by
    intro x₁ hx₁ x₂ hx₂ hFeq
    obtain ⟨hx₁_1, hx₁_W⟩ := mem_nondecInvariantParkingAssortments_structure hy hx₁
    obtain ⟨hx₂_1, hx₂_W⟩ := mem_nondecInvariantParkingAssortments_structure hy hx₂
    have hm₁ := (mem_nondecInvariantParkingAssortments.mp hx₁).2
    have hm₂ := (mem_nondecInvariantParkingAssortments.mp hx₂).2
    have hψ_eq := eq_of_strictMono_image_eq (hψ_strict hm₁) (hψ_strict hm₂) hFeq
    ext i
    by_cases hi : i.1 < n - C
    · rw [hx₁_1 i hi, hx₂_1 i hi]
    · let j : Fin C := ⟨i.1 - (n - C), by omega⟩
      have hi_eq : i = idx j := Fin.ext (by dsimp [idx, j]; omega)
      rw [hi_eq]
      have hv := congrFun hψ_eq j
      dsimp only [ψ] at hv
      have hrk_eq : rk (x₁ (idx j)) = rk (x₂ (idx j)) := by omega
      exact hrk_inj (hx₁_W (idx j) (by dsimp [idx]; omega))
        (hx₂_W (idx j) (by dsimp [idx]; omega)) hrk_eq
  have hcard_F : (nondecInvariantParkingAssortments y).card ≤ (W.card + C - 1).choose C := by
    have hle := Finset.card_le_card_of_injOn F hmaps hinj
    rwa [Finset.card_powersetCard, Finset.card_range] at hle
  have hstep1 : (W.card + C - 1).choose C ≤ (2 ^ (n - 1) + C - 1).choose C :=
    Nat.choose_le_choose C (by omega)
  have hstep2 : (2 ^ (n - 1) + C - 1).choose C ≤ (2 ^ (n - 1) + (n - 1) - 1).choose (n - 1) :=
    choose_multichoose_mono_right Nat.one_le_two_pow hC_ub
  have htop_eq : 2 ^ (n - 1) + (n - 1) - 1 = 2 ^ (n - 1) + n - 2 := by
    have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  exact hcard_F.trans (hstep1.trans (htop_eq ▸ hstep2))

end Papers.arxiv_2311_15699
