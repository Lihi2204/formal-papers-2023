module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando León-Saavedra, M. del Carmen
   Listán-García, María Pilar Romero de la Rosa, "Classical theorems through convergence
   methods", arXiv:2307.02237, https://arxiv.org/abs/2307.02237. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02237.SummabilityBasic

/-!
# Matrix Sliding-Hump Subseries Non-Convergence Helper

Auxiliary sliding-hump construction for Corollary 2.5 (`orliczPettis_matrix`) of
`arXiv:2307.02237v1`: for any regular real matrix `A : ℕ → ℕ → ℝ` and any non-summable
nonnegative sequence `a : ℕ → ℝ`, there exists a subset `M : Set ℕ` whose subseries partial
sums `N ↦ ∑ k ∈ Finset.range N, M.indicator a k` fail to be `A`-convergent
(`exists_subset_not_matrixConvergent_of_not_summable_nonneg`).

## Source correspondence

* Section 2, Corollary 2.5 (`main.tex:240-248`):
  `exists_subset_not_matrixConvergent_of_not_summable_nonneg`.

## Formalization Notes

None in this file; see `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2307_02237

private noncomputable def iterChoice {α : Type*} (x₀ : α) (step : ℕ → α → α) : ℕ → α
  | 0 => x₀
  | n + 1 => step n (iterChoice x₀ step n)

private lemma iterChoice_zero {α : Type*} (x₀ : α) (step : ℕ → α → α) :
    iterChoice x₀ step 0 = x₀ := rfl

private lemma iterChoice_succ {α : Type*} (x₀ : α) (step : ℕ → α → α) (n : ℕ) :
    iterChoice x₀ step (n + 1) = step n (iterChoice x₀ step n) := rfl

private lemma tendsto_finset_range_sum {f : ℕ → ℕ → ℝ} (N : ℕ)
    (hf : ∀ j < N, Tendsto (fun i ↦ f i j) atTop (𝓝 0)) :
    Tendsto (fun i ↦ ∑ j ∈ Finset.range N, f i j) atTop (𝓝 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simpa [Finset.sum_range_succ] using
      (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf N (Nat.lt_succ_self N))

private lemma abs_tsum_le_tsum_abs {f : ℕ → ℝ} (hf : Summable fun j ↦ |f j|) :
    |∑' j : ℕ, f j| ≤ ∑' j : ℕ, |f j| := by
  have hf' : Summable fun j ↦ ‖f j‖ := by simpa only [Real.norm_eq_abs] using hf
  have h := norm_tsum_le_tsum_norm hf'
  simpa only [Real.norm_eq_abs] using h

private structure HumpState where
  row : ℕ
  midJ : ℕ
  cut : ℕ
  cum : ℝ

/-- Case 1 (bounded `a_k`): sliding-hump counterexample for regular real matrices. -/
private lemma exists_subset_not_matrixConvergent_of_bdd_nonneg
    {A : ℕ → ℕ → ℝ} (hA : IsRegularRealMatrix A) {a : ℕ → ℝ} {B : ℝ}
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k) (ha_le : ∀ k : ℕ, a k ≤ B) (ha_nsum : ¬ Summable a) :
    ∃ M : Set ℕ, ¬ ∃ L : ℝ,
      IsMatrixConvergentTo A (fun N : ℕ ↦ ∑ k ∈ Finset.range N, M.indicator a k) L := by
  by_contra hall
  push Not at hall
  have hB0 : 0 ≤ B := (ha_nonneg 0).trans (ha_le 0)
  obtain ⟨hcol, hbnd, hrowsum⟩ := (isRegularRealMatrix_iff A).mp hA
  have hrowabs : ∀ i : ℕ, Summable (fun j ↦ |A i j|) := fun i ↦ (hbnd.choose_spec i).1
  have hS_top : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg ha_nonneg).mp ha_nsum
  let upperCum : ℕ → ℝ := Nat.rec 0 fun r acc ↦ acc + 4 * ((r : ℝ) + 1) + B
  have hupper_nonneg : ∀ r : ℕ, 0 ≤ upperCum r := by
    intro r
    induction r with
    | zero => exact le_rfl
    | succ r ih => dsimp [upperCum]; positivity
  have hstep :
      ∀ (r : ℕ) (st : HumpState),
        0 ≤ st.cum → st.cum ≤ upperCum r →
        ∃ st' : HumpState,
          st.row < st'.row ∧ st.cut < st'.midJ ∧ st'.midJ < st'.cut ∧
          st'.cum = st.cum + ∑ k ∈ Finset.Ico st.cut st'.midJ, a k ∧
          4 * ((r : ℝ) + 1) ≤ st'.cum ∧ st'.cum ≤ upperCum (r + 1) ∧
          (3 : ℝ) / 4 ≤ ∑' j : ℕ, A st'.row j ∧
          (∑ j ∈ Finset.range st'.midJ, |A st'.row j| * st'.cum ≤ 1 / 8) ∧
          ∀ s ≤ st'.row, ∀ Mhi ≥ st'.cut,
            ∑ j ∈ Finset.Ico st'.cut Mhi, |A s j| * upperCum (r + 2) ≤ (1 / 2 : ℝ) ^ (r + 5) := by
    intro r st _ hcum_up
    have hIco_top : Tendsto (fun N ↦ ∑ k ∈ Finset.Ico st.cut N, a k) atTop atTop := by
      refine (tendsto_atTop_add_const_right atTop (-∑ k ∈ Finset.range st.cut, a k)
        hS_top).congr' ?_
      filter_upwards [eventually_ge_atTop st.cut] with N hN
      rw [Finset.sum_Ico_eq_sub _ hN, sub_eq_add_neg]
    let P (N : ℕ) : Prop := st.cut < N ∧ 4 * ((r : ℝ) + 1) ≤ ∑ k ∈ Finset.Ico st.cut N, a k
    have hexP : ∃ N, P N :=
      ((eventually_gt_atTop st.cut).and
        (tendsto_atTop.mp hIco_top (4 * ((r : ℝ) + 1)))).exists
    classical
    let nextJ : ℕ := Nat.find hexP
    have hnextJ_spec : P nextJ := Nat.find_spec hexP
    have hnextJ_gt : st.cut < nextJ := hnextJ_spec.1
    have hnextJ_ge : 4 * ((r : ℝ) + 1) ≤ ∑ k ∈ Finset.Ico st.cut nextJ, a k := hnextJ_spec.2
    have hnextJ_sum_le : ∑ k ∈ Finset.Ico st.cut nextJ, a k ≤ 4 * ((r : ℝ) + 1) + B := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : nextJ ≠ 0)
      rw [hm, Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp (hm ▸ hnextJ_gt))]
      by_cases hcut_eq : st.cut = m
      · rw [hcut_eq]
        simp only [Finset.Ico_self, Finset.sum_empty, zero_add]
        linarith [ha_le m, Nat.cast_nonneg (α := ℝ) r]
      · have hlt_m : st.cut < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (hm ▸ hnextJ_gt)) hcut_eq
        have hnot : ¬ P m := Nat.find_min hexP (by omega : m < nextJ)
        have hlt_sum : ∑ k ∈ Finset.Ico st.cut m, a k < 4 * ((r : ℝ) + 1) := by
          by_contra hge
          exact hnot ⟨hlt_m, not_lt.mp hge⟩
        linarith [ha_le m]
    let nextCum : ℝ := st.cum + ∑ k ∈ Finset.Ico st.cut nextJ, a k
    have hnextCum_ge : 4 * ((r : ℝ) + 1) ≤ nextCum := by linarith
    have hnextCum_le : nextCum ≤ upperCum (r + 1) := by
      dsimp [nextCum, upperCum]
      linarith
    have hfin_lim :
        Tendsto (fun i ↦ ∑ j ∈ Finset.range nextJ, |A i j| * nextCum) atTop (𝓝 0) :=
      tendsto_finset_range_sum nextJ fun j _ ↦ by
        simpa using (hcol j).abs.mul_const nextCum
    obtain ⟨nextRow, ⟨hrow_gt, hrow_sum⟩, hrow_fin⟩ :=
      (((eventually_gt_atTop st.row).and
        ((tendsto_order.mp hrowsum).1 ((3 : ℝ) / 4) (by norm_num))).and
        ((tendsto_order.mp hfin_lim).2 ((1 : ℝ) / 8) (by norm_num))).exists
    let U : ℝ := upperCum (r + 2)
    have hU0 : 0 ≤ U := hupper_nonneg (r + 2)
    have htail_bound :
        ∀ s : ℕ, ∃ N0 : ℕ,
          (∑' j : ℕ, |A s j| * U) - ∑ j ∈ Finset.range N0, |A s j| * U ≤
            (1 / 2 : ℝ) ^ (r + 5) := by
      intro s
      have hs_lim := ((hrowabs s).mul_right U).hasSum.tendsto_sum_nat
      have hpos_pow : (0 : ℝ) < (1 / 2 : ℝ) ^ (r + 5) := by positivity
      obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hs_lim) ((1 / 2 : ℝ) ^ (r + 5)) hpos_pow
      refine ⟨N0, ?_⟩
      have hd := hN0 N0 le_rfl
      rw [Real.dist_eq, abs_sub_comm] at hd
      exact (le_abs_self _).trans hd.le
    choose N0 hN0 using htail_bound
    let nextCut : ℕ := max (nextJ + 1) ((Finset.range (nextRow + 1)).sup N0)
    have hnextCut_gt : nextJ < nextCut :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self nextJ) (le_max_left _ _)
    refine ⟨⟨nextRow, nextJ, nextCut, nextCum⟩, hrow_gt, hnextJ_gt, hnextCut_gt, rfl,
      hnextCum_ge, hnextCum_le, hrow_sum.le, hrow_fin.le, fun s hs Mhi hMhi ↦ ?_⟩
    dsimp only at hMhi ⊢
    have hN0_le : N0 s ≤ nextCut :=
      (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))).trans (le_max_right _ _)
    have hsum_le_tsum :
        ∑ j ∈ Finset.range Mhi, |A s j| * U ≤ ∑' j : ℕ, |A s j| * U :=
      ((hrowabs s).mul_right U).sum_le_tsum (Finset.range Mhi) fun j _ ↦
        mul_nonneg (abs_nonneg _) hU0
    have hsum_mono :
        ∑ j ∈ Finset.range (N0 s), |A s j| * U ≤
          ∑ j ∈ Finset.range nextCut, |A s j| * U :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN0_le) fun j _ _ ↦
        mul_nonneg (abs_nonneg _) hU0
    rw [Finset.sum_Ico_eq_sub _ hMhi]
    linarith [hN0 s]
  let Pack := Σ r : ℕ, { st : HumpState // 0 ≤ st.cum ∧ st.cum ≤ upperCum r }
  let stepPack (_ : ℕ) (p : Pack) : Pack :=
    let hex := hstep p.1 p.2.1 p.2.2.1 p.2.2.2
    ⟨p.1 + 1, Classical.choose hex,
      by
        have h5 := (Classical.choose_spec hex).2.2.2.2.1
        linarith [Nat.cast_nonneg (α := ℝ) p.1],
      (Classical.choose_spec hex).2.2.2.2.2.1⟩
  let go : ℕ → Pack := iterChoice ⟨0, ⟨⟨0, 0, 0, 0⟩, le_rfl, le_rfl⟩⟩ stepPack
  have hgo_fst : ∀ r : ℕ, (go r).1 = r := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      change (stepPack r (go r)).1 = r + 1
      dsimp [stepPack]
      rw [ih]
  let st (r : ℕ) : HumpState := (go r).2.1
  have hst0 : st 0 = ⟨0, 0, 0, 0⟩ := rfl
  have hst_up (r : ℕ) : (st r).cum ≤ upperCum r := by
    have h : (st r).cum ≤ upperCum (go r).1 := (go r).2.2.2
    rwa [hgo_fst r] at h
  have hst_succ (p : ℕ) :
      (st p).row < (st (p + 1)).row ∧
      (st p).cut < (st (p + 1)).midJ ∧
      (st (p + 1)).midJ < (st (p + 1)).cut ∧
      (st (p + 1)).cum = (st p).cum + ∑ k ∈ Finset.Ico (st p).cut (st (p + 1)).midJ, a k ∧
      4 * ((p : ℝ) + 1) ≤ (st (p + 1)).cum ∧
      (st (p + 1)).cum ≤ upperCum (p + 1) ∧
      (3 : ℝ) / 4 ≤ ∑' j : ℕ, A (st (p + 1)).row j ∧
      (∑ j ∈ Finset.range (st (p + 1)).midJ, |A (st (p + 1)).row j| * (st (p + 1)).cum ≤ 1 / 8) ∧
      ∀ s ≤ (st (p + 1)).row, ∀ Mhi ≥ (st (p + 1)).cut,
        ∑ j ∈ Finset.Ico (st (p + 1)).cut Mhi, |A s j| * upperCum (p + 2) ≤
          (1 / 2 : ℝ) ^ (p + 5) := by
    suffices h :
        ∀ r : ℕ, (go p).1 = r →
          (st p).row < (st (p + 1)).row ∧
          (st p).cut < (st (p + 1)).midJ ∧
          (st (p + 1)).midJ < (st (p + 1)).cut ∧
          (st (p + 1)).cum = (st p).cum + ∑ k ∈ Finset.Ico (st p).cut (st (p + 1)).midJ, a k ∧
          4 * ((r : ℝ) + 1) ≤ (st (p + 1)).cum ∧
          (st (p + 1)).cum ≤ upperCum (r + 1) ∧
          (3 : ℝ) / 4 ≤ ∑' j : ℕ, A (st (p + 1)).row j ∧
          (∑ j ∈ Finset.range (st (p + 1)).midJ,
            |A (st (p + 1)).row j| * (st (p + 1)).cum ≤ 1 / 8) ∧
          ∀ s ≤ (st (p + 1)).row, ∀ Mhi ≥ (st (p + 1)).cut,
            ∑ j ∈ Finset.Ico (st (p + 1)).cut Mhi, |A s j| * upperCum (r + 2) ≤
              (1 / 2 : ℝ) ^ (r + 5) from h p (hgo_fst p)
    rintro r rfl
    exact Classical.choose_spec (hstep (go p).1 (go p).2.1 (go p).2.2.1 (go p).2.2.2)
  have hcut_strictMono : StrictMono fun r ↦ (st r).cut :=
    strictMono_nat_of_lt_succ fun p ↦ (hst_succ p).2.1.trans (hst_succ p).2.2.1
  have hrow_strictMono : StrictMono fun r ↦ (st r).row :=
    strictMono_nat_of_lt_succ fun p ↦ (hst_succ p).1
  let M : Set ℕ := ⋃ r : ℕ, (Finset.Ico (st r).cut (st (r + 1)).midJ : Set ℕ)
  have hM_in (r : ℕ) {k : ℕ} (hk : k ∈ Finset.Ico (st r).cut (st (r + 1)).midJ) : k ∈ M :=
    Set.mem_iUnion.mpr ⟨r, hk⟩
  have hM_not_in (r : ℕ) {k : ℕ} (hk : k ∈ Finset.Ico (st (r + 1)).midJ (st (r + 1)).cut) :
      k ∉ M := by
    rw [Finset.mem_Ico] at hk
    rw [Set.mem_iUnion, not_exists]
    intro m
    simp only [Finset.coe_Ico, Set.mem_Ico, not_and_or, not_lt, not_le]
    rcases le_or_gt m r with hmr | hmr
    · right
      have hm_le : (st (m + 1)).midJ ≤ (st (r + 1)).midJ := by
        rcases eq_or_lt_of_le hmr with rfl | hlt
        · exact le_rfl
        · exact (((hst_succ m).2.2.1.trans_le
            (hcut_strictMono.monotone (Nat.succ_le_of_lt hlt))).trans (hst_succ r).2.1).le
      exact hm_le.trans hk.1
    · left
      exact hk.2.trans_le (hcut_strictMono.monotone (Nat.succ_le_of_lt hmr))
  let S_M (j : ℕ) : ℝ := ∑ k ∈ Finset.range j, M.indicator a k
  have hSM_nonneg : ∀ j : ℕ, 0 ≤ S_M j := fun j ↦
    Finset.sum_nonneg fun k _ ↦ by by_cases hk : k ∈ M <;> simp [hk, ha_nonneg k]
  have hSM_block :
      ∀ r : ℕ,
        S_M (st r).cut = (st r).cum ∧
        (∀ j ∈ Finset.Ico (st (r + 1)).midJ ((st (r + 1)).cut + 1),
          S_M j = (st (r + 1)).cum) ∧
        (∀ j ∈ Finset.Ico (st r).cut ((st (r + 1)).cut + 1),
          S_M j ≤ (st (r + 1)).cum) := by
    intro r
    induction r with
    | zero =>
      have h0 : S_M (st 0).cut = (st 0).cum := by simp [S_M, hst0]
      have hmid :
          ∀ j ∈ Finset.Ico (st 1).midJ ((st 1).cut + 1), S_M j = (st 1).cum := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hsplit :
            S_M j = S_M (st 0).cut +
              (∑ k ∈ Finset.Ico (st 0).cut (st 1).midJ, M.indicator a k) +
              ∑ k ∈ Finset.Ico (st 1).midJ j, M.indicator a k := by
          dsimp [S_M]
          rw [← Finset.sum_range_add_sum_Ico _ ((hst_succ 0).2.1.le.trans hj.1),
            ← Finset.sum_Ico_consecutive _ (hst_succ 0).2.1.le hj.1, ← add_assoc]
        have h1 :
            ∑ k ∈ Finset.Ico (st 0).cut (st 1).midJ, M.indicator a k =
              ∑ k ∈ Finset.Ico (st 0).cut (st 1).midJ, a k :=
          Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem (hM_in 0 hk) a
        have h2 : ∑ k ∈ Finset.Ico (st 1).midJ j, M.indicator a k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            exact Set.indicator_of_notMem
              (hM_not_in 0
                (Finset.mem_Ico.mpr ⟨hk.1, Nat.lt_of_lt_of_le hk.2 (Nat.le_of_lt_succ hj.2)⟩)) a
        rw [hsplit, h0, h1, h2, add_zero, (hst_succ 0).2.2.2.1]
      refine ⟨h0, hmid, fun j hj ↦ ?_⟩
      rw [Finset.mem_Ico] at hj
      have hj_le : j ≤ (st 1).cut := Nat.le_of_lt_succ hj.2
      have hmono : S_M j ≤ S_M (st 1).cut :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj_le) fun k _ _ ↦ by
          by_cases hk : k ∈ M <;> simp [hk, ha_nonneg k]
      exact hmono.trans_eq (hmid (st 1).cut
        (Finset.mem_Ico.mpr ⟨(hst_succ 0).2.2.1.le, Nat.lt_succ_self _⟩))
    | succ p ih =>
      have hcut_p1 : S_M (st (p + 1)).cut = (st (p + 1)).cum :=
        ih.2.1 (st (p + 1)).cut
          (Finset.mem_Ico.mpr ⟨(hst_succ p).2.2.1.le, Nat.lt_succ_self _⟩)
      have hmid :
          ∀ j ∈ Finset.Ico (st (p + 2)).midJ ((st (p + 2)).cut + 1), S_M j = (st (p + 2)).cum := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hsplit :
            S_M j = S_M (st (p + 1)).cut +
              (∑ k ∈ Finset.Ico (st (p + 1)).cut (st (p + 2)).midJ, M.indicator a k) +
              ∑ k ∈ Finset.Ico (st (p + 2)).midJ j, M.indicator a k := by
          dsimp [S_M]
          rw [← Finset.sum_range_add_sum_Ico _ ((hst_succ (p + 1)).2.1.le.trans hj.1),
            ← Finset.sum_Ico_consecutive _ (hst_succ (p + 1)).2.1.le hj.1, ← add_assoc]
        have h1 :
            ∑ k ∈ Finset.Ico (st (p + 1)).cut (st (p + 2)).midJ, M.indicator a k =
              ∑ k ∈ Finset.Ico (st (p + 1)).cut (st (p + 2)).midJ, a k :=
          Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem (hM_in (p + 1) hk) a
        have h2 : ∑ k ∈ Finset.Ico (st (p + 2)).midJ j, M.indicator a k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            exact Set.indicator_of_notMem
              (hM_not_in (p + 1)
                (Finset.mem_Ico.mpr ⟨hk.1, Nat.lt_of_lt_of_le hk.2 (Nat.le_of_lt_succ hj.2)⟩)) a
        rw [hsplit, hcut_p1, h1, h2, add_zero, (hst_succ (p + 1)).2.2.2.1]
      refine ⟨hcut_p1, hmid, fun j hj ↦ ?_⟩
      rw [Finset.mem_Ico] at hj
      have hj_le : j ≤ (st (p + 2)).cut := Nat.le_of_lt_succ hj.2
      have hmono : S_M j ≤ S_M (st (p + 2)).cut :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj_le) fun k _ _ ↦ by
          by_cases hk : k ∈ M <;> simp [hk, ha_nonneg k]
      exact hmono.trans_eq (hmid (st (p + 2)).cut
        (Finset.mem_Ico.mpr ⟨(hst_succ (p + 1)).2.2.1.le, Nat.lt_succ_self _⟩))
  obtain ⟨L_M, σ_M, hσ_M_sum, hσ_M_lim⟩ := hall M
  have hrow_lower : ∀ p : ℕ, 3 * ((p : ℝ) + 1) - 3 / 8 ≤ σ_M (st (p + 1)).row := by
    intro p
    let r : ℕ := p + 1
    have hr_pos : 0 < (st r).cum := by
      have := (hst_succ p).2.2.2.2.1
      linarith [Nat.cast_nonneg (α := ℝ) p]
    have hcum_le_U : (st r).cum ≤ upperCum (p + 2) := by
      have h1 := hst_up r
      dsimp [r, upperCum] at h1 ⊢
      linarith [Nat.cast_nonneg (α := ℝ) (p + 1)]
    have hmain_part :
        3 * ((p : ℝ) + 1) - 3 / 16 ≤
          ∑ j ∈ Finset.Ico (st r).midJ (st r).cut, A (st r).row j * S_M j := by
      have hconst :
          ∑ j ∈ Finset.Ico (st r).midJ (st r).cut, A (st r).row j * S_M j =
            (∑ j ∈ Finset.Ico (st r).midJ (st r).cut, A (st r).row j) * (st r).cum := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        rw [(hSM_block p).2.1 j (Finset.mem_Ico.mpr ⟨hj.1, Nat.lt_succ_of_lt hj.2⟩)]
      rw [hconst]
      have hdecomp :
          ∑ j ∈ Finset.Ico (st r).midJ (st r).cut, A (st r).row j =
            (∑' j : ℕ, A (st r).row j) - (∑ j ∈ Finset.range (st r).midJ, A (st r).row j) -
              ((∑' j : ℕ, A (st r).row j) - ∑ j ∈ Finset.range (st r).cut, A (st r).row j) := by
        rw [Finset.sum_Ico_eq_sub _ (hst_succ p).2.2.1.le]
        ring
      have h1_le :
          |(∑ j ∈ Finset.range (st r).midJ, A (st r).row j) * (st r).cum| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos hr_pos]
        exact ((mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hr_pos.le).trans_eq
          (Finset.sum_mul _ _ _)).trans (hst_succ p).2.2.2.2.2.2.2.1
      have htail_A :
          |((∑' j : ℕ, A (st r).row j) - ∑ j ∈ Finset.range (st r).cut, A (st r).row j) *
            (st r).cum| ≤ (1 / 2 : ℝ) ^ (p + 5) := by
        rw [abs_mul, abs_of_pos hr_pos]
        let U : ℝ := upperCum (p + 2)
        have hU0 : 0 ≤ U := hupper_nonneg (p + 2)
        have hsA : Summable (fun j ↦ A (st r).row j) := (hrowabs (st r).row).of_abs
        have htsum_eq :
            (∑' j : ℕ, A (st r).row j) - ∑ j ∈ Finset.range (st r).cut, A (st r).row j =
              ∑' k : ℕ, A (st r).row (k + (st r).cut) := by
          have hsplit_A := hsA.sum_add_tsum_nat_add (st r).cut
          linarith
        rw [htsum_eq]
        have hs_shift : Summable fun k : ℕ ↦ |A (st r).row (k + (st r).cut)| :=
          (hrowabs (st r).row).comp_injective (add_left_injective _)
        have htail_abs :
            |∑' k : ℕ, A (st r).row (k + (st r).cut)| ≤
              ∑' k : ℕ, |A (st r).row (k + (st r).cut)| :=
          abs_tsum_le_tsum_abs hs_shift
        have htail_tsum :
            (∑' k : ℕ, |A (st r).row (k + (st r).cut)|) * U =
              (∑' j : ℕ, |A (st r).row j| * U) -
                ∑ j ∈ Finset.range (st r).cut, |A (st r).row j| * U := by
          have h2 := ((hrowabs (st r).row).mul_right U).sum_add_tsum_nat_add (st r).cut
          have h4 :
              (∑' k : ℕ, |A (st r).row (k + (st r).cut)|) * U =
                ∑' k : ℕ, |A (st r).row (k + (st r).cut)| * U :=
            (hs_shift.tsum_mul_right U).symm
          linarith [h2]
        have hsum_U : Summable (fun j : ℕ ↦ |A (st r).row j| * U) :=
          (hrowabs (st r).row).mul_right U
        have hlim_tail := hsum_U.hasSum.tendsto_sum_nat
        have hdiff_le :
            (∑' j : ℕ, |A (st r).row j| * U) -
              ∑ j ∈ Finset.range (st r).cut, |A (st r).row j| * U ≤
              (1 / 2 : ℝ) ^ (p + 5) := by
          have ht0 :
              Tendsto (fun Mhi : ℕ ↦
                (∑ j ∈ Finset.range Mhi, |A (st r).row j| * U) -
                  ∑ j ∈ Finset.range (st r).cut, |A (st r).row j| * U)
                atTop
                (𝓝 ((∑' j : ℕ, |A (st r).row j| * U) -
                  ∑ j ∈ Finset.range (st r).cut, |A (st r).row j| * U)) :=
            hlim_tail.sub tendsto_const_nhds
          refine le_of_tendsto ht0 ?_
          filter_upwards [eventually_ge_atTop (st r).cut] with Mhi hMhi
          rw [← Finset.sum_Ico_eq_sub _ hMhi]
          exact (hst_succ p).2.2.2.2.2.2.2.2 (st r).row le_rfl Mhi hMhi
        calc |∑' k : ℕ, A (st r).row (k + (st r).cut)| * (st r).cum
            ≤ (∑' k : ℕ, |A (st r).row (k + (st r).cut)|) * U :=
              mul_le_mul htail_abs hcum_le_U (go r).2.2.1 (tsum_nonneg fun _ ↦ abs_nonneg _)
          _ = (∑' j : ℕ, |A (st r).row j| * U) -
                ∑ j ∈ Finset.range (st r).cut, |A (st r).row j| * U := htail_tsum
          _ ≤ (1 / 2 : ℝ) ^ (p + 5) := hdiff_le
      have hpow_le : (1 / 2 : ℝ) ^ (p + 5) ≤ 1 / 16 := by
        have h5 : (1 / 2 : ℝ) ^ (p + 5) ≤ (1 / 2 : ℝ) ^ 5 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num]
      rw [hdecomp, sub_mul, sub_mul]
      have hprod_ge : 3 * ((p : ℝ) + 1) ≤ (∑' j : ℕ, A (st r).row j) * (st r).cum := by
        have := mul_le_mul_of_nonneg_left (hst_succ p).2.2.2.2.1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
        have := mul_le_mul_of_nonneg_right (hst_succ p).2.2.2.2.2.2.1 hr_pos.le
        linarith
      linarith [(abs_le.mp h1_le).2, (abs_le.mp htail_A).2]
    have hprefix_le :
        |∑ j ∈ Finset.range (st r).midJ, A (st r).row j * S_M j| ≤ 1 / 8 := by
      have hmid_le_cut : (st r).midJ ≤ (st r).cut := (hst_succ p).2.2.1.le
      have hSM_le_cum : ∀ j ∈ Finset.range (st r).midJ, S_M j ≤ (st r).cum := fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have hmono : S_M j ≤ S_M (st r).cut :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hj.le.trans hmid_le_cut))
            fun k _ _ ↦ by by_cases hk : k ∈ M <;> simp [hk, ha_nonneg k]
        exact hmono.trans_eq (hSM_block r).1
      calc |∑ j ∈ Finset.range (st r).midJ, A (st r).row j * S_M j|
          ≤ ∑ j ∈ Finset.range (st r).midJ, |A (st r).row j * S_M j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (st r).midJ, |A (st r).row j| * (st r).cum := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [abs_mul, abs_of_nonneg (hSM_nonneg j)]
            exact mul_le_mul_of_nonneg_left (hSM_le_cum j hj) (abs_nonneg _)
        _ ≤ 1 / 8 := (hst_succ p).2.2.2.2.2.2.2.1
    have hpart_ge :
        ∀ m : ℕ, r ≤ m →
          3 * ((p : ℝ) + 1) - 3 / 8 ≤
            ∑ j ∈ Finset.range (st m).cut, A (st r).row j * S_M j := by
      intro m hrm
      have hsplit_all :
          ∑ j ∈ Finset.range (st m).cut, A (st r).row j * S_M j =
            (∑ j ∈ Finset.range (st r).midJ, A (st r).row j * S_M j) +
              (∑ j ∈ Finset.Ico (st r).midJ (st r).cut, A (st r).row j * S_M j) +
              ∑ j ∈ Finset.Ico (st r).cut (st m).cut, A (st r).row j * S_M j := by
        rw [← Finset.sum_range_add_sum_Ico _
              ((hst_succ p).2.2.1.le.trans (hcut_strictMono.monotone hrm)),
          ← Finset.sum_Ico_consecutive _ (hst_succ p).2.2.1.le (hcut_strictMono.monotone hrm),
          ← add_assoc]
      have htail_Ico :
          |∑ j ∈ Finset.Ico (st r).cut (st m).cut, A (st r).row j * S_M j| ≤ 1 / 16 := by
        have h_ico_sum :
            ∀ k : ℕ, r ≤ k →
              |∑ j ∈ Finset.Ico (st r).cut (st k).cut, A (st r).row j * S_M j| ≤
                ∑ t ∈ Finset.Ico r k, (1 / 2 : ℝ) ^ (t + 4) := by
          intro k hrk
          induction k, hrk using Nat.le_induction with
          | base => simp
          | succ k hrk ih =>
            rw [← Finset.sum_Ico_consecutive _ (hcut_strictMono.monotone hrk)
                  (hcut_strictMono.monotone (Nat.le_succ k)),
              Finset.sum_Ico_succ_top hrk]
            have hstep_abs :
                |∑ j ∈ Finset.Ico (st k).cut (st (k + 1)).cut, A (st r).row j * S_M j| ≤
                  (1 / 2 : ℝ) ^ (k + 4) := by
              have hk1 : 1 ≤ k := (Nat.succ_le_succ (Nat.zero_le p)).trans hrk
              have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
              have hcum_k1 : (st (k + 1)).cum ≤ upperCum (k - 1 + 2) := by
                have h1 := hst_up (k + 1)
                have hk2 : k - 1 + 2 = k + 1 := by omega
                rwa [hk2]
              have hstep_k := (hst_succ (k - 1)).2.2.2.2.2.2.2.2 (st r).row
                (hrow_strictMono.monotone (hrk.trans (by omega : k ≤ k - 1 + 1)))
                (st (k + 1)).cut
                (by rw [hk_eq]; exact (hcut_strictMono.monotone (Nat.le_succ k)))
              rw [hk_eq] at hstep_k
              have hpow_eq : (1 / 2 : ℝ) ^ (k - 1 + 5) = (1 / 2 : ℝ) ^ (k + 4) := by
                congr 1; omega
              rw [hpow_eq] at hstep_k
              calc |∑ j ∈ Finset.Ico (st k).cut (st (k + 1)).cut, A (st r).row j * S_M j|
                  ≤ ∑ j ∈ Finset.Ico (st k).cut (st (k + 1)).cut, |A (st r).row j * S_M j| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ j ∈ Finset.Ico (st k).cut (st (k + 1)).cut,
                      |A (st r).row j| * upperCum (k - 1 + 2) := by
                    refine Finset.sum_le_sum fun j hj ↦ ?_
                    rw [Finset.mem_Ico] at hj
                    rw [abs_mul, abs_of_nonneg (hSM_nonneg j)]
                    exact mul_le_mul_of_nonneg_left
                      (((hSM_block k).2.2 j
                        (Finset.mem_Ico.mpr ⟨hj.1, Nat.lt_succ_of_lt hj.2⟩)).trans hcum_k1)
                      (abs_nonneg _)
                _ ≤ (1 / 2 : ℝ) ^ (k + 4) := hstep_k
            exact (abs_add_le _ _).trans (add_le_add ih hstep_abs)
        have hgeom : ∑ t ∈ Finset.Ico r m, (1 / 2 : ℝ) ^ (t + 4) ≤ 1 / 16 := by
          have hsub_range :
              ∑ t ∈ Finset.Ico r m, (1 / 2 : ℝ) ^ (t + 4) ≤
                ∑ t ∈ Finset.Ico 1 m, (1 / 2 : ℝ) ^ (t + 4) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun x hx ↦ Finset.mem_Ico.mpr
                ⟨(Nat.succ_le_succ (Nat.zero_le p)).trans (Finset.mem_Ico.mp hx).1,
                  (Finset.mem_Ico.mp hx).2⟩)
              fun _ _ _ ↦ by positivity
          have hshift_ico :
              ∑ t ∈ Finset.Ico 1 m, (1 / 2 : ℝ) ^ (t + 4) =
                ∑ u ∈ Finset.range (m - 1), (1 / 2 : ℝ) ^ (u + 5) := by
            rw [Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun u _ ↦ congrArg ((1 / 2 : ℝ) ^ ·) (by omega)
          have hfactor :
              ∑ u ∈ Finset.range (m - 1), (1 / 2 : ℝ) ^ (u + 5) =
                (1 / 2 : ℝ) ^ 5 * ∑ u ∈ Finset.range (m - 1), (1 / 2 : ℝ) ^ u := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← pow_add, add_comm 5 u]
          have hgeom_m : ∑ u ∈ Finset.range (m - 1), (1 / 2 : ℝ) ^ u ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hpow0 : 0 ≤ (1 / 2 : ℝ) ^ (m - 1) := by positivity
            have hdiv : ((1 / 2 : ℝ) ^ (m - 1) - 1) / (1 / 2 - 1) =
                2 - 2 * (1 / 2 : ℝ) ^ (m - 1) := by ring
            linarith
          nlinarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num]
        exact (h_ico_sum m hrm).trans hgeom
      rw [hsplit_all]
      linarith [(abs_le.mp hprefix_le).1, (abs_le.mp htail_Ico).1]
    have hlim_row :
        Tendsto (fun d : ℕ ↦ ∑ j ∈ Finset.range (st (d + r)).cut, A (st r).row j * S_M j)
          atTop (𝓝 (σ_M (st r).row)) := by
      have hsub_strict : StrictMono fun d : ℕ ↦ (st (d + r)).cut :=
        hcut_strictMono.comp (strictMono_nat_of_lt_succ fun d ↦ by omega)
      have ht := (hσ_M_sum (st r).row).comp hsub_strict.tendsto_atTop
      exact ht.congr fun d ↦ by simp [Function.comp_apply, smul_eq_mul]; rfl
    exact ge_of_tendsto' hlim_row fun d ↦ hpart_ge (d + r) (Nat.le_add_left r d)
  have hrow_shift_strict : StrictMono fun p : ℕ ↦ (st (p + 1)).row :=
    hrow_strictMono.comp (strictMono_nat_of_lt_succ fun p ↦ by omega)
  have hσ_sub : Tendsto (fun p : ℕ ↦ σ_M (st (p + 1)).row) atTop (𝓝 L_M) :=
    hσ_M_lim.comp hrow_shift_strict.tendsto_atTop
  have htop_bound : Tendsto (fun p : ℕ ↦ 3 * ((p : ℝ) + 1) - 3 / 8) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
      (by norm_num : (0 : ℝ) < 3)).atTop_add tendsto_const_nhds
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop.mp htop_bound (L_M + 1)).exists
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hσ_sub 1 zero_lt_one
  let n : ℕ := max N₁ N₂
  have hN₁_le : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_left _ _)
  have h2 := hN₂ n (le_max_right _ _)
  have h3 := hrow_lower n
  rw [Real.dist_eq] at h2
  linarith [(abs_lt.mp h2).2]

private structure RowStepState where
  m : ℕ
  cut : ℕ
  cum : ℝ

/-- Case 2 (unbounded `a_k`, slow row tail): a single row `i` fails Cauchy for some `M`. -/
private lemma exists_subset_not_matrixConvergent_of_row_tail_not_tendsto_zero
    {A : ℕ → ℕ → ℝ} (hA : IsRegularRealMatrix A) {a : ℕ → ℝ}
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k) {i : ℕ}
    (htail_not : ¬ Tendsto (fun m : ℕ ↦ a m * |∑' j : ℕ, A i (j + m + 1)|) atTop (𝓝 0)) :
    ∃ M : Set ℕ, ¬ ∃ L : ℝ,
      IsMatrixConvergentTo A (fun N : ℕ ↦ ∑ k ∈ Finset.range N, M.indicator a k) L := by
  by_contra hall
  push Not at hall
  have hrowabs : Summable (fun j ↦ |A i j|) :=
    (((isRegularRealMatrix_iff A).mp hA).2.1.choose_spec i).1
  have hsA : Summable (fun j ↦ A i j) := hrowabs.of_abs
  rw [Metric.tendsto_atTop] at htail_not
  push Not at htail_not
  obtain ⟨ε, hε, hfreq⟩ := htail_not
  have hstep :
      ∀ (prev : RowStepState),
        0 ≤ prev.cum →
        ∃ nxt : RowStepState,
          prev.cut < nxt.m ∧ nxt.m < nxt.cut ∧
          nxt.cum = prev.cum + a nxt.m ∧
          0 ≤ nxt.cum ∧
          ε ≤ a nxt.m * |∑' j : ℕ, A i (j + nxt.m + 1)| ∧
          (∑' j : ℕ, |A i (j + nxt.cut)|) * nxt.cum ≤ ε / 8 := by
    intro prev hC0
    obtain ⟨m, hm_ge, hm_eps⟩ := hfreq (prev.cut + 1)
    have hm_gt : prev.cut < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self prev.cut) hm_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (ha_nonneg m) (abs_nonneg _))] at hm_eps
    let U : ℝ := prev.cum + a m + 1
    have hU0 : 0 < U := by linarith [ha_nonneg m]
    have hlim_tail := ((hrowabs.mul_right U).hasSum.tendsto_sum_nat)
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hlim_tail) (ε / 8) (by positivity)
    let cut : ℕ := max (m + 1) N0
    refine ⟨⟨m, cut, prev.cum + a m⟩, hm_gt,
      Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _), rfl,
      by linarith [ha_nonneg m], hm_eps, ?_⟩
    have hN0_le : N0 ≤ cut := le_max_right _ _
    have hd := hN0 cut hN0_le
    rw [Real.dist_eq, abs_sub_comm] at hd
    have htsum_eq :
        (∑' j : ℕ, |A i (j + cut)|) * U =
          (∑' j : ℕ, |A i j| * U) - ∑ j ∈ Finset.range cut, |A i j| * U := by
      have h2 := (hrowabs.mul_right U).sum_add_tsum_nat_add cut
      have h4 : (∑' j : ℕ, |A i (j + cut)|) * U = ∑' j : ℕ, |A i (j + cut)| * U :=
        ((hrowabs.comp_injective (add_left_injective cut)).tsum_mul_right U).symm
      linarith [h2]
    have hle1 :
        (∑' j : ℕ, |A i (j + cut)|) * (prev.cum + a m) ≤ (∑' j : ℕ, |A i (j + cut)|) * U :=
      mul_le_mul_of_nonneg_left (by linarith) (tsum_nonneg fun _ ↦ abs_nonneg _)
    linarith [(le_abs_self _).trans hd.le]
  let stepRow (_ : ℕ) (p : { s : RowStepState // 0 ≤ s.cum }) :
      { s : RowStepState // 0 ≤ s.cum } :=
    let hex := hstep p.1 p.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).2.2.2.1⟩
  let go : ℕ → { s : RowStepState // 0 ≤ s.cum } := iterChoice ⟨⟨0, 0, 0⟩, le_rfl⟩ stepRow
  let m (k : ℕ) : ℕ := (go (k + 1)).1.m
  let cut (k : ℕ) : ℕ := (go (k + 1)).1.cut
  let cum (k : ℕ) : ℝ := (go k).1.cum
  have hgo_spec (k : ℕ) := Classical.choose_spec (hstep (go k).1 (go k).2)
  have hm_lt_cut (k : ℕ) : m k < cut k := (hgo_spec k).2.1
  have hcut_lt_m (k : ℕ) : cut k < m (k + 1) := (hgo_spec (k + 1)).1
  have hm_strict : StrictMono m :=
    strictMono_nat_of_lt_succ fun k ↦ (hm_lt_cut k).trans (hcut_lt_m k)
  let M : Set ℕ := Set.range m
  let S_M (j : ℕ) : ℝ := ∑ u ∈ Finset.range j, M.indicator a u
  have hSM_nonneg : ∀ j : ℕ, 0 ≤ S_M j := fun j ↦
    Finset.sum_nonneg fun u _ ↦ by by_cases hu : u ∈ M <;> simp [hu, ha_nonneg u]
  have hSM_eq (k : ℕ) :
      (∀ j ∈ Finset.Ioc (m k) (cut k), S_M j = cum (k + 1)) ∧
      (∀ j ∈ Finset.Ioc (cut k) (m (k + 1)), S_M j = cum (k + 1)) := by
    have hbase : S_M (m k + 1) = cum (k + 1) := by
      induction k with
      | zero =>
        dsimp [S_M, M]
        have hm0_pos : 0 < m 0 := (hgo_spec 0).1
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun u hu ↦ ?_, zero_add]
        · rw [Set.indicator_of_mem (Set.mem_range_self 0)]
          have h0 : cum 1 = (go 0).1.cum + a (m 0) := (hgo_spec 0).2.2.1
          have h00 : (go 0).1.cum = 0 := rfl
          linarith
        · rw [Finset.mem_range] at hu
          refine Set.indicator_of_notMem ?_ a
          rintro ⟨t, rfl⟩
          have : m 0 ≤ m t := hm_strict.monotone (Nat.zero_le t)
          omega
      | succ k ih =>
        have hsplit :
            S_M (m (k + 1) + 1) =
              S_M (m k + 1) + (∑ u ∈ Finset.Ico (m k + 1) (m (k + 1)), M.indicator a u) +
                M.indicator a (m (k + 1)) := by
          dsimp [S_M]
          rw [Finset.sum_range_succ,
            ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt (hm_strict (Nat.lt_succ_self k)))]
        have hzero : ∑ u ∈ Finset.Ico (m k + 1) (m (k + 1)), M.indicator a u = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          rw [Finset.mem_Ico] at hu
          refine Set.indicator_of_notMem ?_ a
          rintro ⟨t, rfl⟩
          rcases le_or_gt t k with htk | htk
          · have : m t ≤ m k := hm_strict.monotone htk
            omega
          · have : m (k + 1) ≤ m t := hm_strict.monotone (Nat.succ_le_of_lt htk)
            omega
        rw [hsplit, ih, hzero, add_zero, Set.indicator_of_mem (Set.mem_range_self (k + 1))]
        exact (hgo_spec (k + 1)).2.2.1.symm
    have hconst : ∀ j ∈ Finset.Ioc (m k) (m (k + 1)), S_M j = cum (k + 1) := by
      intro j hj
      rw [Finset.mem_Ioc] at hj
      have hsplit :
          S_M j = S_M (m k + 1) + ∑ u ∈ Finset.Ico (m k + 1) j, M.indicator a u := by
        dsimp [S_M]
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj.1)]
      have hzero : ∑ u ∈ Finset.Ico (m k + 1) j, M.indicator a u = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        rw [Finset.mem_Ico] at hu
        refine Set.indicator_of_notMem ?_ a
        rintro ⟨t, rfl⟩
        rcases le_or_gt t k with htk | htk
        · have : m t ≤ m k := hm_strict.monotone htk
          omega
        · have : m (k + 1) ≤ m t := hm_strict.monotone (Nat.succ_le_of_lt htk)
          omega
      rw [hsplit, hbase, hzero, add_zero]
    exact ⟨fun j hj ↦ hconst j (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hj).1,
        (Finset.mem_Ioc.mp hj).2.trans (hcut_lt_m k).le⟩),
      fun j hj ↦ hconst j (Finset.mem_Ioc.mpr ⟨(hm_lt_cut k).trans (Finset.mem_Ioc.mp hj).1,
        (Finset.mem_Ioc.mp hj).2⟩)⟩
  obtain ⟨_, σ_M, hσ_M_sum, _⟩ := hall M
  have hconv := (hσ_M_sum i).congr fun N ↦ by simp [smul_eq_mul]; rfl
  rw [Metric.tendsto_atTop] at hconv
  obtain ⟨N0, hN0⟩ := hconv (ε / 4) (by positivity)
  obtain ⟨k, hk⟩ := (tendsto_atTop.mp hm_strict.tendsto_atTop (max N0 1)).exists
  have hcut_k_ge : N0 ≤ cut k := (le_max_left _ _).trans (hk.trans (hm_lt_cut k).le)
  have hcut_k1_ge : N0 ≤ cut (k + 1) :=
    hcut_k_ge.trans ((hcut_lt_m k).trans (hm_lt_cut (k + 1))).le
  have hd1 := hN0 (cut k) hcut_k_ge
  have hd2 := hN0 (cut (k + 1)) hcut_k1_ge
  rw [Real.dist_eq] at hd1 hd2
  change |∑ j ∈ Finset.range (cut k), A i j * S_M j - σ_M i| < ε / 4 at hd1
  change |∑ j ∈ Finset.range (cut (k + 1)), A i j * S_M j - σ_M i| < ε / 4 at hd2
  have hdiff_small :
      |(∑ j ∈ Finset.range (cut (k + 1)), A i j * S_M j) -
        (∑ j ∈ Finset.range (cut k), A i j * S_M j)| < ε / 2 := by
    have htri :=
      abs_sub_le (∑ j ∈ Finset.range (cut (k + 1)), A i j * S_M j) (σ_M i)
        (∑ j ∈ Finset.range (cut k), A i j * S_M j)
    rw [abs_sub_comm (σ_M i)] at htri
    linarith
  have hcut_le : cut k ≤ cut (k + 1) := ((hcut_lt_m k).trans (hm_lt_cut (k + 1))).le
  have hsplit :
      (∑ j ∈ Finset.range (cut (k + 1)), A i j * S_M j) -
        (∑ j ∈ Finset.range (cut k), A i j * S_M j) =
        (∑ j ∈ Finset.Ico (cut k) (m (k + 1) + 1), A i j * S_M j) +
          ∑ j ∈ Finset.Ico (m (k + 1) + 1) (cut (k + 1)), A i j * S_M j := by
    rw [← Finset.sum_Ico_eq_sub _ hcut_le,
      ← Finset.sum_Ico_consecutive _ ((Nat.le_of_lt (hcut_lt_m k)).trans (Nat.le_succ _))
        (Nat.succ_le_of_lt (hm_lt_cut (k + 1)))]
  have hpart1_le :
      |∑ j ∈ Finset.Ico (cut k) (m (k + 1) + 1), A i j * S_M j| ≤ ε / 8 := by
    have hconst1 :
        ∑ j ∈ Finset.Ico (cut k) (m (k + 1) + 1), A i j * S_M j =
          (∑ j ∈ Finset.Ico (cut k) (m (k + 1) + 1), A i j) * cum (k + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      rcases eq_or_lt_of_le hj.1 with rfl | hj_gt
      · rw [(hSM_eq k).1 (cut k) (Finset.mem_Ioc.mpr ⟨hm_lt_cut k, le_rfl⟩)]
      · rw [(hSM_eq k).2 j (Finset.mem_Ioc.mpr ⟨hj_gt, Nat.lt_succ_iff.mp hj.2⟩)]
    rw [hconst1, abs_mul, abs_of_nonneg (go (k + 1)).2]
    have hsum_abs :
        |∑ j ∈ Finset.Ico (cut k) (m (k + 1) + 1), A i j| ≤
          ∑' j : ℕ, |A i (j + cut k)| := by
      calc |∑ j ∈ Finset.Ico (cut k) (m (k + 1) + 1), A i j|
          ≤ ∑ j ∈ Finset.Ico (cut k) (m (k + 1) + 1), |A i j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u ∈ Finset.range (m (k + 1) + 1 - cut k), |A i (u + cut k)| := by
            rw [Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun u _ ↦ by ring_nf
        _ ≤ ∑' u : ℕ, |A i (u + cut k)| :=
            (hrowabs.comp_injective (add_left_injective (cut k))).sum_le_tsum _ fun _ _ ↦
              abs_nonneg _
    exact (mul_le_mul_of_nonneg_right hsum_abs (go (k + 1)).2).trans (hgo_spec k).2.2.2.2.2
  have hpart2_ge :
      3 * ε / 4 ≤ |∑ j ∈ Finset.Ico (m (k + 1) + 1) (cut (k + 1)), A i j * S_M j| := by
    have hconst2 :
        ∑ j ∈ Finset.Ico (m (k + 1) + 1) (cut (k + 1)), A i j * S_M j =
          (∑ j ∈ Finset.Ico (m (k + 1) + 1) (cut (k + 1)), A i j) * cum (k + 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      rw [(hSM_eq (k + 1)).1 j (Finset.mem_Ioc.mpr ⟨Nat.lt_of_succ_le hj.1, hj.2.le⟩)]
    have htail_diff :
        ∑ j ∈ Finset.Ico (m (k + 1) + 1) (cut (k + 1)), A i j =
          (∑' j : ℕ, A i (j + m (k + 1) + 1)) - ∑' j : ℕ, A i (j + cut (k + 1)) := by
      have heq1 :
          (∑' j : ℕ, A i (j + m (k + 1) + 1)) =
            (∑' j : ℕ, A i j) - ∑ j ∈ Finset.range (m (k + 1) + 1), A i j := by
        rw [← hsA.sum_add_tsum_nat_add (m (k + 1) + 1)]
        have : (∑' j : ℕ, A i (j + (m (k + 1) + 1))) = ∑' j : ℕ, A i (j + m (k + 1) + 1) :=
          tsum_congr fun j ↦ by ring_nf
        linarith
      have heq2 :
          (∑' j : ℕ, A i (j + cut (k + 1))) =
            (∑' j : ℕ, A i j) - ∑ j ∈ Finset.range (cut (k + 1)), A i j := by
        rw [← hsA.sum_add_tsum_nat_add (cut (k + 1))]
        ring
      rw [Finset.sum_Ico_eq_sub _ (Nat.succ_le_of_lt (hm_lt_cut (k + 1))), heq1, heq2]
      ring
    have hcum_k2 : cum (k + 2) = cum (k + 1) + a (m (k + 1)) := (hgo_spec (k + 1)).2.2.1
    have hrem1 : |cum (k + 1) * ∑' j : ℕ, A i (j + m (k + 1) + 1)| ≤ ε / 8 := by
      rw [abs_mul, abs_of_nonneg (go (k + 1)).2, mul_comm]
      have hsub_le :
          |∑' j : ℕ, A i (j + m (k + 1) + 1)| ≤ ∑' j : ℕ, |A i (j + cut k)| := by
        have hpos_tail :
            |∑' j : ℕ, A i (j + m (k + 1) + 1)| ≤ ∑' j : ℕ, |A i (j + m (k + 1) + 1)| :=
          abs_tsum_le_tsum_abs (hrowabs.comp_injective (add_left_injective (m (k + 1) + 1)))
        have htail_mono :
            ∑' j : ℕ, |A i (j + m (k + 1) + 1)| ≤ ∑' j : ℕ, |A i (j + cut k)| := by
          have hs_cut : Summable fun x : ℕ ↦ |A i (x + cut k)| :=
            hrowabs.comp_injective (add_left_injective (cut k))
          rw [← hs_cut.sum_add_tsum_nat_add (m (k + 1) + 1 - cut k)]
          have hnonneg_pref :
              0 ≤ ∑ u ∈ Finset.range (m (k + 1) + 1 - cut k), |A i (u + cut k)| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          have heq_shift :
              (∑' j : ℕ, |A i (j + (m (k + 1) + 1 - cut k) + cut k)|) =
                ∑' j : ℕ, |A i (j + m (k + 1) + 1)| := by
            refine tsum_congr fun j ↦ congrArg (fun x ↦ |A i x|) ?_
            have := Nat.succ_le_of_lt (hcut_lt_m k)
            omega
          linarith
        exact hpos_tail.trans htail_mono
      exact (mul_le_mul_of_nonneg_right hsub_le (go (k + 1)).2).trans (hgo_spec k).2.2.2.2.2
    have hrem2 : |cum (k + 2) * ∑' j : ℕ, A i (j + cut (k + 1))| ≤ ε / 8 := by
      rw [abs_mul, abs_of_nonneg (go (k + 2)).2, mul_comm]
      have habs_cut1 :
          |∑' j : ℕ, A i (j + cut (k + 1))| ≤ ∑' j : ℕ, |A i (j + cut (k + 1))| :=
        abs_tsum_le_tsum_abs (hrowabs.comp_injective (add_left_injective (cut (k + 1))))
      exact (mul_le_mul_of_nonneg_right habs_cut1 (go (k + 2)).2).trans (hgo_spec (k + 1)).2.2.2.2.2
    have hmain_term : ε ≤ |a (m (k + 1)) * ∑' j : ℕ, A i (j + m (k + 1) + 1)| := by
      rw [abs_mul, abs_of_nonneg (ha_nonneg _)]
      exact (hgo_spec (k + 1)).2.2.2.2.1
    rw [hconst2, htail_diff, sub_mul, hcum_k2, mul_add]
    let T1 : ℝ := ∑' j : ℕ, A i (j + m (k + 1) + 1)
    let T2 : ℝ := ∑' j : ℕ, A i (j + cut (k + 1))
    change |cum (k + 1) * T1| ≤ ε / 8 at hrem1
    change |cum (k + 2) * T2| ≤ ε / 8 at hrem2
    change ε ≤ |a (m (k + 1)) * T1| at hmain_term
    change 3 * ε / 4 ≤ |T1 * cum (k + 1) + T1 * a (m (k + 1)) - T2 * (cum (k + 1) + a (m (k + 1)))|
    have htri1 := abs_sub_le (a (m (k + 1)) * T1) (-cum (k + 1) * T1) 0
    have htri2 := abs_sub_le (T1 * cum (k + 1) + T1 * a (m (k + 1)))
      (T2 * (cum (k + 1) + a (m (k + 1)))) 0
    simp only [sub_zero] at htri1 htri2
    have habs_neg : |-cum (k + 1) * T1| = |cum (k + 1) * T1| := by rw [neg_mul, abs_neg]
    have heq_alg :
        a (m (k + 1)) * T1 - -cum (k + 1) * T1 = T1 * cum (k + 1) + T1 * a (m (k + 1)) := by
      ring
    rw [heq_alg, habs_neg] at htri1
    have hrem2' : |T2 * (cum (k + 1) + a (m (k + 1)))| ≤ ε / 8 := by
      rwa [mul_comm, ← hcum_k2]
    linarith
  rw [hsplit] at hdiff_small
  let S1 : ℝ := ∑ j ∈ Finset.Ico (cut k) (m (k + 1) + 1), A i j * S_M j
  let S2 : ℝ := ∑ j ∈ Finset.Ico (m (k + 1) + 1) (cut (k + 1)), A i j * S_M j
  change |S1 + S2| < ε / 2 at hdiff_small
  change |S1| ≤ ε / 8 at hpart1_le
  change 3 * ε / 4 ≤ |S2| at hpart2_ge
  have htri3 : |S2| ≤ |S1 + S2| + |S1| := by
    have h := abs_sub_le S2 (-S1) 0
    simp only [sub_zero, sub_neg_eq_add, add_comm S2 S1, abs_neg] at h
    exact h
  linarith

private structure FastStepState where
  rows : ℕ → ℕ
  m : ℕ
  row : ℕ
  cut : ℕ
  cum : ℝ

/-- Case 3 (unbounded `a_k`, fast row tails): sliding-hump counterexample for regular matrices. -/
private lemma exists_subset_not_matrixConvergent_of_unbdd_fast_tail
    {A : ℕ → ℕ → ℝ} (hA : IsRegularRealMatrix A) {a : ℕ → ℝ}
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k) (ha_unbdd : ∀ B : ℝ, ∃ k : ℕ, B < a k)
    (htail_zero : ∀ i : ℕ, Tendsto (fun m : ℕ ↦ a m * |∑' j : ℕ, A i (j + m + 1)|) atTop (𝓝 0)) :
    ∃ M : Set ℕ, ¬ ∃ L : ℝ,
      IsMatrixConvergentTo A (fun N : ℕ ↦ ∑ k ∈ Finset.range N, M.indicator a k) L := by
  by_contra hall
  push Not at hall
  obtain ⟨hcol, hbnd, hrowsum⟩ := (isRegularRealMatrix_iff A).mp hA
  have hrowabs : ∀ i : ℕ, Summable (fun j ↦ |A i j|) := fun i ↦ (hbnd.choose_spec i).1
  have hsA : ∀ i : ℕ, Summable (fun j ↦ A i j) := fun i ↦ (hrowabs i).of_abs
  have hstep :
      ∀ (r : ℕ) (prev : FastStepState),
        0 ≤ prev.cum →
        ∃ nxt : FastStepState,
          prev.cut < nxt.m ∧
          (∀ s < r, prev.rows s < nxt.row) ∧
          nxt.m < nxt.row ∧ nxt.row < nxt.cut ∧
          nxt.cum = prev.cum + a nxt.m ∧
          0 ≤ nxt.cum ∧
          4 * ((r : ℝ) + 1) ≤ a nxt.m ∧
          (∀ s < r, a nxt.m * |∑' j : ℕ, A (prev.rows s) (j + nxt.m + 1)| ≤ (1 / 2 : ℝ) ^ (r + 5)) ∧
          (3 : ℝ) / 4 ≤ ∑' j : ℕ, A nxt.row j ∧
          (∑ j ∈ Finset.range (nxt.m + 1), |A nxt.row j| * nxt.cum ≤ 1 / 8) ∧
          (∀ s ≤ r,
            nxt.rows s ≤ nxt.cut ∧
            (∑' j : ℕ, |A (nxt.rows s) (j + nxt.cut)|) * nxt.cum ≤ 1 / 16) ∧
          (∀ s < r, nxt.rows s = prev.rows s) ∧
          nxt.rows r = nxt.row := by
    intro r prev hcum0
    have hsmall_all :
        ∀ᶠ m in atTop,
          prev.cut < m ∧
          ∀ s ∈ Finset.range r,
            a m * |∑' j : ℕ, A (prev.rows s) (j + m + 1)| < (1 / 2 : ℝ) ^ (r + 5) := by
      refine (eventually_gt_atTop prev.cut).and ?_
      rw [eventually_all_finset]
      intro s _
      exact (tendsto_order.mp (htail_zero (prev.rows s))).2 ((1 / 2 : ℝ) ^ (r + 5)) (by positivity)
    obtain ⟨N_small, hN_small⟩ := eventually_atTop.mp hsmall_all
    let B1 : ℝ := max (4 * ((r : ℝ) + 1)) (∑ k ∈ Finset.range N_small, a k)
    obtain ⟨nextM, hnextM_gt_B⟩ := ha_unbdd B1
    have hnextM_ge_N : N_small ≤ nextM := by
      by_contra hlt
      have hmem : nextM ∈ Finset.range N_small := Finset.mem_range.mpr (not_le.mp hlt)
      have hle_sum : a nextM ≤ ∑ k ∈ Finset.range N_small, a k :=
        Finset.single_le_sum (fun k _ ↦ ha_nonneg k) hmem
      linarith [le_max_right (4 * ((r : ℝ) + 1)) (∑ k ∈ Finset.range N_small, a k)]
    have hnextM_gt_cut : prev.cut < nextM := (hN_small nextM hnextM_ge_N).1
    have hnextM_ge_4 : 4 * ((r : ℝ) + 1) ≤ a nextM :=
      (le_max_left _ _).trans hnextM_gt_B.le
    have hnextM_tail :
        ∀ s < r, a nextM * |∑' j : ℕ, A (prev.rows s) (j + nextM + 1)| ≤ (1 / 2 : ℝ) ^ (r + 5) :=
      fun s hs ↦ ((hN_small nextM hnextM_ge_N).2 s (Finset.mem_range.mpr hs)).le
    let nextCum : ℝ := prev.cum + a nextM
    have hnextCum_pos : 0 < nextCum := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have hfin_lim :
        Tendsto (fun i ↦ ∑ j ∈ Finset.range (nextM + 1), |A i j| * nextCum) atTop (𝓝 0) :=
      tendsto_finset_range_sum (nextM + 1) fun j _ ↦ by
        simpa using (hcol j).abs.mul_const nextCum
    let rowBound : ℕ := max nextM ((Finset.range r).sup prev.rows)
    obtain ⟨nextRow, ⟨hrow_gt, hrow_sum⟩, hrow_fin⟩ :=
      (((eventually_gt_atTop rowBound).and
        ((tendsto_order.mp hrowsum).1 ((3 : ℝ) / 4) (by norm_num))).and
        ((tendsto_order.mp hfin_lim).2 ((1 : ℝ) / 8) (by norm_num))).exists
    have hnextM_lt_row : nextM < nextRow := (le_max_left _ _).trans_lt hrow_gt
    have hrows_lt_row : ∀ s < r, prev.rows s < nextRow := fun s hs ↦
      ((Finset.le_sup (Finset.mem_range.mpr hs)).trans (le_max_right _ _)).trans_lt hrow_gt
    let rowAt (s : ℕ) : ℕ := if s = r then nextRow else prev.rows s
    have htail_cut :
        ∀ s : ℕ, ∃ N0 : ℕ,
          (∑' j : ℕ, |A (rowAt s) (j + N0)|) * nextCum ≤ 1 / 16 := by
      intro s
      have hs_lim := ((hrowabs (rowAt s)).mul_right nextCum).hasSum.tendsto_sum_nat
      obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hs_lim) (1 / 16) (by norm_num)
      refine ⟨N0, ?_⟩
      have hd := hN0 N0 le_rfl
      rw [Real.dist_eq, abs_sub_comm] at hd
      have htsum_eq :
          (∑' j : ℕ, |A (rowAt s) (j + N0)|) * nextCum =
            (∑' j : ℕ, |A (rowAt s) j| * nextCum) -
              ∑ j ∈ Finset.range N0, |A (rowAt s) j| * nextCum := by
        have h2 := ((hrowabs (rowAt s)).mul_right nextCum).sum_add_tsum_nat_add N0
        have h4 :
            (∑' j : ℕ, |A (rowAt s) (j + N0)|) * nextCum =
              ∑' j : ℕ, |A (rowAt s) (j + N0)| * nextCum :=
          (((hrowabs (rowAt s)).comp_injective (add_left_injective N0)).tsum_mul_right nextCum).symm
        linarith [h2]
      linarith [(le_abs_self _).trans hd.le]
    choose N0 hN0 using htail_cut
    let nextCut : ℕ := max (nextRow + 1) ((Finset.range (r + 1)).sup N0)
    refine ⟨⟨rowAt, nextM, nextRow, nextCut, nextCum⟩, hnextM_gt_cut, hrows_lt_row,
      hnextM_lt_row, Nat.lt_of_lt_of_le (Nat.lt_succ_self nextRow) (le_max_left _ _),
      rfl, hnextCum_pos.le, hnextM_ge_4, hnextM_tail, hrow_sum.le, hrow_fin.le,
      fun s hs ↦ ?_, fun s hs ↦ by simp [rowAt, Nat.ne_of_lt hs], by simp [rowAt]⟩
    have hN0_le : N0 s ≤ nextCut :=
      (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))).trans (le_max_right _ _)
    have hmono :
        ∑' j : ℕ, |A (rowAt s) (j + nextCut)| ≤ ∑' j : ℕ, |A (rowAt s) (j + N0 s)| := by
      have hs_N0 : Summable fun j : ℕ ↦ |A (rowAt s) (j + N0 s)| :=
        (hrowabs (rowAt s)).comp_injective (add_left_injective (N0 s))
      rw [← hs_N0.sum_add_tsum_nat_add (nextCut - N0 s)]
      have hpref0 :
          0 ≤ ∑ u ∈ Finset.range (nextCut - N0 s), |A (rowAt s) (u + N0 s)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have heq_sh :
          (∑' j : ℕ, |A (rowAt s) (j + (nextCut - N0 s) + N0 s)|) =
            ∑' j : ℕ, |A (rowAt s) (j + nextCut)| :=
        tsum_congr fun j ↦ congrArg (fun x ↦ |A (rowAt s) x|) (by omega)
      linarith
    refine ⟨?_, (mul_le_mul_of_nonneg_right hmono hnextCum_pos.le).trans (hN0 s)⟩
    dsimp [rowAt]
    split_ifs with hsr
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self nextRow) (le_max_left _ _))
    · exact (hrows_lt_row s (lt_of_le_of_ne hs hsr)).le.trans
        (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self nextRow) (le_max_left _ _)))
  let FastPack := Σ r : ℕ, { st : FastStepState // 0 ≤ st.cum }
  let stepFast (_ : ℕ) (p : FastPack) : FastPack :=
    let hex := hstep p.1 p.2.1 p.2.2
    ⟨p.1 + 1, Classical.choose hex, (Classical.choose_spec hex).2.2.2.2.2.1⟩
  let goM : ℕ → FastPack := iterChoice ⟨0, ⟨⟨fun _ ↦ 0, 0, 0, 0, 0⟩, le_rfl⟩⟩ stepFast
  have hgoM_fst : ∀ r : ℕ, (goM r).1 = r := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      change (stepFast r (goM r)).1 = r + 1
      dsimp [stepFast]
      rw [ih]
  let st (p : ℕ) : FastStepState := (goM (p + 1)).2.1
  let m (p : ℕ) : ℕ := (st p).m
  let row (p : ℕ) : ℕ := (st p).row
  let cut (p : ℕ) : ℕ := (st p).cut
  let cum (p : ℕ) : ℝ := (st p).cum
  have hstepSpec (p : ℕ) := Classical.choose_spec (hstep (goM p).1 (goM p).2.1 (goM p).2.2)
  have hst_eq (p : ℕ) :
      st p = Classical.choose (hstep (goM p).1 (goM p).2.1 (goM p).2.2) := rfl
  have hspec (p : ℕ) :
      (goM p).2.1.cut < m p ∧
      (∀ s < p, (goM p).2.1.rows s < row p) ∧
      m p < row p ∧ row p < cut p ∧
      cum p = (goM p).2.1.cum + a (m p) ∧
      0 ≤ cum p ∧
      4 * ((p : ℝ) + 1) ≤ a (m p) ∧
      (∀ s < p,
        a (m p) * |∑' j : ℕ, A ((goM p).2.1.rows s) (j + m p + 1)| ≤ (1 / 2 : ℝ) ^ (p + 5)) ∧
      (3 : ℝ) / 4 ≤ ∑' j : ℕ, A (row p) j ∧
      (∑ j ∈ Finset.range (m p + 1), |A (row p) j| * cum p ≤ 1 / 8) ∧
      (∀ s ≤ p,
        (st p).rows s ≤ cut p ∧
        (∑' j : ℕ, |A ((st p).rows s) (j + cut p)|) * cum p ≤ 1 / 16) ∧
      (∀ s < p, (st p).rows s = (goM p).2.1.rows s) ∧
      (st p).rows p = row p := by
    have h := hstepSpec p
    rw [← hst_eq p, hgoM_fst p] at h
    exact h
  have hgoM_row_eq : ∀ {q s : ℕ}, s < q → (goM q).2.1.rows s = row s := by
    intro q
    induction q with
    | zero => intro s hs; omega
    | succ q ih =>
      intro s hs
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with rfl | hlt
      · exact (hspec s).2.2.2.2.2.2.2.2.2.2.2.2
      · exact ((hspec q).2.2.2.2.2.2.2.2.2.2.2.1 s hlt).trans (ih hlt)
  have hcut_lt_m (p : ℕ) : cut p < m (p + 1) := (hspec (p + 1)).1
  have hm_lt_row (p : ℕ) : m p < row p := (hspec p).2.2.1
  have hrow_lt_cut (p : ℕ) : row p < cut p := (hspec p).2.2.2.1
  have hm_strict : StrictMono m :=
    strictMono_nat_of_lt_succ fun p ↦ (hm_lt_row p).trans ((hrow_lt_cut p).trans (hcut_lt_m p))
  have hrow_strict : StrictMono row :=
    strictMono_nat_of_lt_succ fun p ↦
      (hrow_lt_cut p).trans ((hcut_lt_m p).trans (hm_lt_row (p + 1)))
  have hcut_strict : StrictMono cut :=
    strictMono_nat_of_lt_succ fun p ↦
      (hcut_lt_m p).trans ((hm_lt_row (p + 1)).trans (hrow_lt_cut (p + 1)))
  let M : Set ℕ := Set.range m
  let S_M (j : ℕ) : ℝ := ∑ u ∈ Finset.range j, M.indicator a u
  have hSM_nonneg : ∀ j : ℕ, 0 ≤ S_M j := fun j ↦
    Finset.sum_nonneg fun u _ ↦ by by_cases hu : u ∈ M <;> simp [hu, ha_nonneg u]
  have hSM_const (p : ℕ) : ∀ j ∈ Finset.Ioc (m p) (m (p + 1)), S_M j = cum p := by
    have hbase : S_M (m p + 1) = cum p := by
      induction p with
      | zero =>
        dsimp [S_M, M]
        have hm0_pos : 0 < m 0 := (hspec 0).1
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun u hu ↦ ?_, zero_add,
          Set.indicator_of_mem (Set.mem_range_self 0)]
        · have h0 : cum 0 = (goM 0).2.1.cum + a (m 0) := (hspec 0).2.2.2.2.1
          have h00 : (goM 0).2.1.cum = 0 := rfl
          linarith
        · rw [Finset.mem_range] at hu
          refine Set.indicator_of_notMem ?_ a
          rintro ⟨t, rfl⟩
          have : m 0 ≤ m t := hm_strict.monotone (Nat.zero_le t)
          omega
      | succ p ih =>
        have hsplit :
            S_M (m (p + 1) + 1) =
              S_M (m p + 1) + (∑ u ∈ Finset.Ico (m p + 1) (m (p + 1)), M.indicator a u) +
                M.indicator a (m (p + 1)) := by
          dsimp [S_M]
          rw [Finset.sum_range_succ,
            ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt (hm_strict (Nat.lt_succ_self p)))]
        have hzero : ∑ u ∈ Finset.Ico (m p + 1) (m (p + 1)), M.indicator a u = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          rw [Finset.mem_Ico] at hu
          refine Set.indicator_of_notMem ?_ a
          rintro ⟨t, rfl⟩
          rcases le_or_gt t p with htp | htp
          · have : m t ≤ m p := hm_strict.monotone htp
            omega
          · have : m (p + 1) ≤ m t := hm_strict.monotone (Nat.succ_le_of_lt htp)
            omega
        rw [hsplit, ih, hzero, add_zero, Set.indicator_of_mem (Set.mem_range_self (p + 1))]
        exact (hspec (p + 1)).2.2.2.2.1.symm
    intro j hj
    rw [Finset.mem_Ioc] at hj
    have hsplit :
        S_M j = S_M (m p + 1) + ∑ u ∈ Finset.Ico (m p + 1) j, M.indicator a u := by
      dsimp [S_M]
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj.1)]
    have hzero : ∑ u ∈ Finset.Ico (m p + 1) j, M.indicator a u = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [Finset.mem_Ico] at hu
      refine Set.indicator_of_notMem ?_ a
      rintro ⟨t, rfl⟩
      rcases le_or_gt t p with htp | htp
      · have : m t ≤ m p := hm_strict.monotone htp
        omega
      · have : m (p + 1) ≤ m t := hm_strict.monotone (Nat.succ_le_of_lt htp)
        omega
    rw [hsplit, hbase, hzero, add_zero]
  obtain ⟨L_M, σ_M, hσ_M_sum, hσ_M_lim⟩ := hall M
  have hrow_lower : ∀ r : ℕ, 3 * ((r : ℝ) + 1) - 1 / 2 ≤ σ_M (row r) := by
    intro r
    have hcum_ge : 4 * ((r : ℝ) + 1) ≤ cum r := by
      linarith [(hspec r).2.2.2.2.2.2.1, (hspec r).2.2.2.2.1, (goM r).2.2]
    have hcum_pos : 0 < cum r := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have hpref_le : |∑ j ∈ Finset.range (m r + 1), A (row r) j * S_M j| ≤ 1 / 8 := by
      have hSM_le : ∀ j ∈ Finset.range (m r + 1), S_M j ≤ cum r := fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have hmono : S_M j ≤ S_M (m r + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono ((Nat.le_of_lt_succ hj).trans (Nat.le_succ _))) fun u _ _ ↦ by
              by_cases hu : u ∈ M <;> simp [hu, ha_nonneg u]
        exact hmono.trans_eq (hSM_const r (m r + 1)
          (Finset.mem_Ioc.mpr
            ⟨Nat.lt_succ_self _, Nat.succ_le_of_lt (hm_strict (Nat.lt_succ_self r))⟩))
      calc |∑ j ∈ Finset.range (m r + 1), A (row r) j * S_M j|
          ≤ ∑ j ∈ Finset.range (m r + 1), |A (row r) j * S_M j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (m r + 1), |A (row r) j| * cum r := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [abs_mul, abs_of_nonneg (hSM_nonneg j)]
            exact mul_le_mul_of_nonneg_left (hSM_le j hj) (abs_nonneg _)
        _ ≤ 1 / 8 := (hspec r).2.2.2.2.2.2.2.2.2.1
    have hmain_ge :
        3 * ((r : ℝ) + 1) - 3 / 16 ≤
          ∑ j ∈ Finset.Ico (m r + 1) (cut r), A (row r) j * S_M j := by
      have hconst_r :
          ∑ j ∈ Finset.Ico (m r + 1) (cut r), A (row r) j * S_M j =
            (∑ j ∈ Finset.Ico (m r + 1) (cut r), A (row r) j) * cum r := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        rw [hSM_const r j (Finset.mem_Ioc.mpr ⟨Nat.lt_of_succ_le hj.1,
          hj.2.le.trans (hcut_lt_m r).le⟩)]
      rw [hconst_r]
      have hdecomp :
          ∑ j ∈ Finset.Ico (m r + 1) (cut r), A (row r) j =
            (∑' j : ℕ, A (row r) j) - (∑ j ∈ Finset.range (m r + 1), A (row r) j) -
              ∑' j : ℕ, A (row r) (j + cut r) := by
        have hsplit_A := (hsA (row r)).sum_add_tsum_nat_add (cut r)
        rw [Finset.sum_Ico_eq_sub _ (Nat.succ_le_of_lt ((hm_lt_row r).trans (hrow_lt_cut r))),
          ← hsplit_A]
        ring
      have h1_le : |(∑ j ∈ Finset.range (m r + 1), A (row r) j) * cum r| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_pos hcum_pos]
        exact ((mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hcum_pos.le).trans_eq
          (Finset.sum_mul _ _ _)).trans (hspec r).2.2.2.2.2.2.2.2.2.1
      have h2_le : |(∑' j : ℕ, A (row r) (j + cut r)) * cum r| ≤ 1 / 16 := by
        rw [abs_mul, abs_of_pos hcum_pos]
        have habs_t :
            |∑' j : ℕ, A (row r) (j + cut r)| ≤ ∑' j : ℕ, |A (row r) (j + cut r)| :=
          abs_tsum_le_tsum_abs ((hrowabs (row r)).comp_injective (add_left_injective (cut r)))
        have hspec_rr := ((hspec r).2.2.2.2.2.2.2.2.2.2.1 r le_rfl).2
        have hst_rr : (st r).rows r = row r := hgoM_row_eq (Nat.lt_succ_self r)
        rw [hst_rr] at hspec_rr
        exact (mul_le_mul_of_nonneg_right habs_t hcum_pos.le).trans hspec_rr
      rw [hdecomp, sub_mul, sub_mul]
      have hprod_ge : 3 * ((r : ℝ) + 1) ≤ (∑' j : ℕ, A (row r) j) * cum r := by
        have := mul_le_mul_of_nonneg_left hcum_ge (by norm_num : (0 : ℝ) ≤ 3 / 4)
        have := mul_le_mul_of_nonneg_right (hspec r).2.2.2.2.2.2.2.2.1 hcum_pos.le
        linarith
      linarith [(abs_le.mp h1_le).2, (abs_le.mp h2_le).2]
    have hpart_ge :
        ∀ q : ℕ, r ≤ q →
          3 * ((r : ℝ) + 1) - 1 / 2 ≤
            ∑ j ∈ Finset.range (cut q), A (row r) j * S_M j := by
      intro q hrq
      have hcut_rq : cut r ≤ cut q := hcut_strict.monotone hrq
      have hsplit_all :
          ∑ j ∈ Finset.range (cut q), A (row r) j * S_M j =
            (∑ j ∈ Finset.range (m r + 1), A (row r) j * S_M j) +
              (∑ j ∈ Finset.Ico (m r + 1) (cut r), A (row r) j * S_M j) +
              ∑ j ∈ Finset.Ico (cut r) (cut q), A (row r) j * S_M j := by
        rw [← Finset.sum_range_add_sum_Ico _
              ((Nat.succ_le_of_lt ((hm_lt_row r).trans (hrow_lt_cut r))).trans hcut_rq),
          ← Finset.sum_Ico_consecutive _
              (Nat.succ_le_of_lt ((hm_lt_row r).trans (hrow_lt_cut r))) hcut_rq,
          ← add_assoc]
      have hcum_telescope :
          ∀ p : ℕ, r ≤ p → cum p = cum r + ∑ t ∈ Finset.Ioc r p, a (m t) := by
        intro p hrp
        induction p, hrp using Nat.le_induction with
        | base => simp
        | succ p hrp ihp =>
          rw [Finset.sum_Ioc_succ_top hrp, ← add_assoc, ← ihp]
          exact (hspec (p + 1)).2.2.2.2.1
      have htail_Ico :
          |∑ j ∈ Finset.Ico (cut r) (cut q), A (row r) j * S_M j| ≤ 3 / 16 := by
        have hSM_decomp :
            ∀ j ∈ Finset.Ico (cut r) (cut q),
              S_M j = cum r +
                ∑ t ∈ Finset.Ioc r q, if m t < j then a (m t) else 0 := by
          intro j hj
          rw [Finset.mem_Ico] at hj
          have hex_p :
              ∀ (q' : ℕ), r ≤ q' → ∀ u : ℕ, cut r ≤ u → u < cut q' →
                ∃ p ∈ Finset.Icc r q', m p < u ∧ u ≤ m (p + 1) := by
            intro q' hrq'
            induction q', hrq' using Nat.le_induction with
            | base =>
              intro u hu1 hu2
              exact ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
                Nat.lt_of_succ_le
                  ((Nat.succ_le_of_lt ((hm_lt_row r).trans (hrow_lt_cut r))).trans hu1),
                hu2.le.trans (hcut_lt_m r).le⟩
            | succ q' hrq' ih =>
              intro u hu1 hu2
              by_cases hu_m : u ≤ m (q' + 1)
              · by_cases hu_q : u < cut q'
                · obtain ⟨p, hp, hmp1, hmp2⟩ := ih u hu1 hu_q
                  exact ⟨p, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hp).1,
                    (Finset.mem_Icc.mp hp).2.trans (Nat.le_succ q')⟩, hmp1, hmp2⟩
                · exact ⟨q', Finset.mem_Icc.mpr ⟨hrq', Nat.le_succ q'⟩,
                    ((hm_lt_row q').trans (hrow_lt_cut q')).trans_le (not_lt.mp hu_q), hu_m⟩
              · exact ⟨q' + 1, Finset.mem_Icc.mpr ⟨hrq'.trans (Nat.le_succ q'), le_rfl⟩,
                  not_le.mp hu_m, hu2.le.trans (hcut_lt_m (q' + 1)).le⟩
          obtain ⟨p, hp, hmp1, hmp2⟩ := hex_p q hrq j hj.1 hj.2
          obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp hp
          rw [hSM_const p j (Finset.mem_Ioc.mpr ⟨hmp1, hmp2⟩)]
          have hsum_ioc :
              ∀ q' : ℕ, p ≤ q' →
                (∑ t ∈ Finset.Ioc r q', if m t < j then a (m t) else 0) =
                  ∑ t ∈ Finset.Ioc r p, a (m t) := by
            intro q' hpq'
            induction q', hpq' using Nat.le_induction with
            | base =>
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              rw [Finset.mem_Ioc] at ht
              have hlt : m t < j := (hm_strict.monotone ht.2).trans_lt hmp1
              exact ite_eq_left hlt
            | succ q' hqp' ih =>
              rw [Finset.sum_Ioc_succ_top (hp1.trans hqp')]
              have hnot : ¬ m (q' + 1) < j :=
                not_lt.mpr
                  (hmp2.trans (hm_strict.monotone (Nat.succ_le_of_lt (Nat.lt_succ_of_le hqp'))))
              rw [ite_eq_right hnot, add_zero, ih]
          rw [hcum_telescope p hp1, hsum_ioc q hp2]
        have hswap :
            ∑ j ∈ Finset.Ico (cut r) (cut q), A (row r) j * S_M j =
              (∑ j ∈ Finset.Ico (cut r) (cut q), A (row r) j) * cum r +
                ∑ t ∈ Finset.Ioc r q,
                  a (m t) * ∑ j ∈ Finset.Ico (m t + 1) (cut q), A (row r) j := by
          have heq1 :
              ∑ j ∈ Finset.Ico (cut r) (cut q), A (row r) j * S_M j =
                (∑ j ∈ Finset.Ico (cut r) (cut q), A (row r) j) * cum r +
                  ∑ j ∈ Finset.Ico (cut r) (cut q),
                    ∑ t ∈ Finset.Ioc r q, A (row r) j * (if m t < j then a (m t) else 0) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [hSM_decomp j hj, mul_add, Finset.mul_sum]
          rw [heq1]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.mem_Ioc] at ht
          have hcut_r_le_mt : cut r ≤ m t + 1 := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht.1) with heq | hlt
            · rw [← heq]
              exact (hcut_lt_m r).le.trans (Nat.le_succ _)
            · have h1 : cut r ≤ cut (t - 1) := hcut_strict.monotone (by omega : r ≤ t - 1)
              have h2 : cut (t - 1) ≤ m t := by
                have h3 := (hcut_lt_m (t - 1)).le
                have h4 : t - 1 + 1 = t := by omega
                rwa [h4] at h3
              exact h1.trans (h2.trans (Nat.le_succ (m t)))
          have hmt_le_cut_q : m t + 1 ≤ cut q :=
            (Nat.succ_le_of_lt ((hm_lt_row t).trans (hrow_lt_cut t))).trans
              (hcut_strict.monotone ht.2)
          rw [← Finset.sum_Ico_consecutive _ hcut_r_le_mt hmt_le_cut_q, Finset.mul_sum]
          have hleft0 :
              ∑ j ∈ Finset.Ico (cut r) (m t + 1),
                A (row r) j * (if m t < j then a (m t) else 0) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_Ico] at hj
              have hnot : ¬ m t < j := by omega
              rw [ite_eq_right hnot, mul_zero]
          rw [hleft0, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          have hlt : m t < j := by omega
          rw [ite_eq_left hlt, mul_comm]
        rw [hswap]
        have hterm0 :
            |(∑ j ∈ Finset.Ico (cut r) (cut q), A (row r) j) * cum r| ≤ 1 / 16 := by
          rw [abs_mul, abs_of_pos hcum_pos]
          have habs_ico :
              |∑ j ∈ Finset.Ico (cut r) (cut q), A (row r) j| ≤
                ∑' j : ℕ, |A (row r) (j + cut r)| := by
            calc |∑ j ∈ Finset.Ico (cut r) (cut q), A (row r) j|
                ≤ ∑ j ∈ Finset.Ico (cut r) (cut q), |A (row r) j| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ u ∈ Finset.range (cut q - cut r), |A (row r) (u + cut r)| := by
                  rw [Finset.sum_Ico_eq_sum_range]
                  refine Finset.sum_congr rfl fun u _ ↦ congrArg (fun x ↦ |A (row r) x|) (by ring)
              _ ≤ ∑' u : ℕ, |A (row r) (u + cut r)| :=
                  ((hrowabs (row r)).comp_injective (add_left_injective (cut r))).sum_le_tsum _
                    fun _ _ ↦ abs_nonneg _
          have hspec_rr := ((hspec r).2.2.2.2.2.2.2.2.2.2.1 r le_rfl).2
          have hst_rr : (st r).rows r = row r := hgoM_row_eq (Nat.lt_succ_self r)
          rw [hst_rr] at hspec_rr
          exact (mul_le_mul_of_nonneg_right habs_ico hcum_pos.le).trans hspec_rr
        have hterm_split :
            |∑ t ∈ Finset.Ioc r q,
              a (m t) * ∑ j ∈ Finset.Ico (m t + 1) (cut q), A (row r) j| ≤
            (∑ t ∈ Finset.Ioc r q, a (m t) * |∑' j : ℕ, A (row r) (j + m t + 1)|) +
              (∑ t ∈ Finset.Ioc r q, a (m t)) * |∑' j : ℕ, A (row r) (j + cut q)| := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
          rw [Finset.mem_Ioc] at ht
          have hmt_le_cut_q : m t + 1 ≤ cut q :=
            (Nat.succ_le_of_lt ((hm_lt_row t).trans (hrow_lt_cut t))).trans
              (hcut_strict.monotone ht.2)
          have hico_eq :
              ∑ j ∈ Finset.Ico (m t + 1) (cut q), A (row r) j =
                (∑' j : ℕ, A (row r) (j + m t + 1)) - ∑' j : ℕ, A (row r) (j + cut q) := by
            have heq1 :
                (∑' j : ℕ, A (row r) (j + m t + 1)) =
                  (∑' j : ℕ, A (row r) j) - ∑ j ∈ Finset.range (m t + 1), A (row r) j := by
              rw [← (hsA (row r)).sum_add_tsum_nat_add (m t + 1)]
              have : (∑' j : ℕ, A (row r) (j + (m t + 1))) = ∑' j : ℕ, A (row r) (j + m t + 1) :=
                tsum_congr fun j ↦ by ring_nf
              linarith
            have heq2 :
                (∑' j : ℕ, A (row r) (j + cut q)) =
                  (∑' j : ℕ, A (row r) j) - ∑ j ∈ Finset.range (cut q), A (row r) j := by
              rw [← (hsA (row r)).sum_add_tsum_nat_add (cut q)]
              ring
            rw [Finset.sum_Ico_eq_sub _ hmt_le_cut_q, heq1, heq2]
            ring
          rw [hico_eq, abs_mul, abs_of_nonneg (ha_nonneg (m t)), ← mul_add]
          exact mul_le_mul_of_nonneg_left
            (abs_sub (∑' j : ℕ, A (row r) (j + m t + 1)) (∑' j : ℕ, A (row r) (j + cut q)))
            (ha_nonneg (m t))
        have hsum_fast :
            ∑ t ∈ Finset.Ioc r q, a (m t) * |∑' j : ℕ, A (row r) (j + m t + 1)| ≤ 1 / 16 := by
          have hle_pow :
              ∑ t ∈ Finset.Ioc r q, a (m t) * |∑' j : ℕ, A (row r) (j + m t + 1)| ≤
                ∑ t ∈ Finset.Ioc r q, (1 / 2 : ℝ) ^ (t + 5) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            rw [Finset.mem_Ioc] at ht
            have hst_t := (hspec t).2.2.2.2.2.2.2.1 r ht.1
            rw [hgoM_row_eq ht.1] at hst_t
            exact hst_t
          have hsub_range :
              ∑ t ∈ Finset.Ioc r q, (1 / 2 : ℝ) ^ (t + 5) ≤
                ∑ t ∈ Finset.range (q + 1), (1 / 2 : ℝ) ^ (t + 5) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ h ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp h).2))
              fun _ _ _ ↦ by positivity
          have hfactor :
              ∑ t ∈ Finset.range (q + 1), (1 / 2 : ℝ) ^ (t + 5) =
                (1 / 2 : ℝ) ^ 5 * ∑ t ∈ Finset.range (q + 1), (1 / 2 : ℝ) ^ t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← pow_add, add_comm 5 t]
          have hgeom_q : ∑ t ∈ Finset.range (q + 1), (1 / 2 : ℝ) ^ t ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hpow0 : 0 ≤ (1 / 2 : ℝ) ^ (q + 1) := by positivity
            have hdiv :
                ((1 / 2 : ℝ) ^ (q + 1) - 1) / (1 / 2 - 1) =
                  2 - 2 * (1 / 2 : ℝ) ^ (q + 1) := by ring
            linarith
          nlinarith [show (1 / 2 : ℝ) ^ 5 = 1 / 32 by norm_num]
        have hsum_cutq :
            (∑ t ∈ Finset.Ioc r q, a (m t)) * |∑' j : ℕ, A (row r) (j + cut q)| ≤ 1 / 16 := by
          have hsum_le_cumq : ∑ t ∈ Finset.Ioc r q, a (m t) ≤ cum q := by
            linarith [hcum_telescope q hrq, (hspec r).2.2.2.2.2.1]
          have habs_cutq :
              |∑' j : ℕ, A (row r) (j + cut q)| ≤ ∑' j : ℕ, |A (row r) (j + cut q)| :=
            abs_tsum_le_tsum_abs ((hrowabs (row r)).comp_injective (add_left_injective (cut q)))
          have hspec_qr := ((hspec q).2.2.2.2.2.2.2.2.2.2.1 r hrq).2
          have hst_qr : (st q).rows r = row r := hgoM_row_eq (Nat.lt_succ_of_le hrq)
          rw [hst_qr] at hspec_qr
          calc (∑ t ∈ Finset.Ioc r q, a (m t)) * |∑' j : ℕ, A (row r) (j + cut q)|
              ≤ (∑' j : ℕ, |A (row r) (j + cut q)|) * cum q := by
                rw [mul_comm]
                exact mul_le_mul habs_cutq hsum_le_cumq
                  (Finset.sum_nonneg fun _ _ ↦ ha_nonneg _) (tsum_nonneg fun _ ↦ abs_nonneg _)
            _ ≤ 1 / 16 := hspec_qr
        exact (abs_add_le _ _).trans (by linarith)
      rw [hsplit_all]
      linarith [(abs_le.mp hpref_le).1, (abs_le.mp htail_Ico).1]
    have hlim_row :
        Tendsto (fun d : ℕ ↦ ∑ j ∈ Finset.range (cut (d + r)), A (row r) j * S_M j)
          atTop (𝓝 (σ_M (row r))) := by
      have hsub_strict : StrictMono fun d : ℕ ↦ cut (d + r) :=
        hcut_strict.comp (strictMono_nat_of_lt_succ fun d ↦ by omega)
      have ht := (hσ_M_sum (row r)).comp hsub_strict.tendsto_atTop
      exact ht.congr fun d ↦ by simp [Function.comp_apply, smul_eq_mul]; rfl
    exact ge_of_tendsto' hlim_row fun d ↦ hpart_ge (d + r) (Nat.le_add_left r d)
  have hσ_sub : Tendsto (fun r : ℕ ↦ σ_M (row r)) atTop (𝓝 L_M) :=
    hσ_M_lim.comp hrow_strict.tendsto_atTop
  have htop_bound : Tendsto (fun r : ℕ ↦ 3 * ((r : ℝ) + 1) - 1 / 2) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
      (by norm_num : (0 : ℝ) < 3)).atTop_add tendsto_const_nhds
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop.mp htop_bound (L_M + 1)).exists
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hσ_sub 1 zero_lt_one
  let n : ℕ := max N₁ N₂
  have hN₁_le : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_left _ _)
  have h2 := hN₂ n (le_max_right _ _)
  have h3 := hrow_lower n
  rw [Real.dist_eq] at h2
  linarith [(abs_lt.mp h2).2]

/-- For any regular real matrix `A` and non-summable nonnegative real sequence `a`, there exists
a subset `M : Set ℕ` whose subseries partial sums are not `A`-convergent. -/
theorem exists_subset_not_matrixConvergent_of_not_summable_nonneg
    {A : ℕ → ℕ → ℝ} (hA : IsRegularRealMatrix A) {a : ℕ → ℝ}
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k) (ha_nsum : ¬ Summable a) :
    ∃ M : Set ℕ, ¬ ∃ L : ℝ,
      IsMatrixConvergentTo A (fun N : ℕ ↦ ∑ k ∈ Finset.range N, M.indicator a k) L := by
  by_cases hbdd : ∃ B : ℝ, ∀ k : ℕ, a k ≤ B
  · obtain ⟨B, hB⟩ := hbdd
    exact exists_subset_not_matrixConvergent_of_bdd_nonneg hA ha_nonneg hB ha_nsum
  · push Not at hbdd
    by_cases htail :
        ∀ i : ℕ, Tendsto (fun m : ℕ ↦ a m * |∑' j : ℕ, A i (j + m + 1)|) atTop (𝓝 0)
    · exact exists_subset_not_matrixConvergent_of_unbdd_fast_tail hA ha_nonneg hbdd htail
    · push Not at htail
      obtain ⟨i, hi⟩ := htail
      exact exists_subset_not_matrixConvergent_of_row_tail_not_tendsto_zero hA ha_nonneg hi

end Papers.arxiv_2307_02237
