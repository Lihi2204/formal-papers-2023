module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Guoce Xin, Yingrui Zhang,
   "Inverting the General Order Sweep Map", arXiv:2307.15357v2, https://arxiv.org/abs/2307.15357v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15357.BalancedDiagram
public import Papers.arxiv_2307_15357.VerticalShift
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tightness of Algorithm $\mathrm{VIB}$ and Bijectivity of the Order Sweep Map

Formalization of Section 4 (Theorem 16, Algorithm $\mathrm{InvOSweep}$) and Theorem 5 of Ying Wang,
Guoce Xin, and Yingrui Zhang, *"Inverting the General Order Sweep Map"* (`arXiv:2307.15357v2`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_15357.rankDist`: rank-sequence distance $|R' - R| = \sum_{i} (r_i' - r_i)$.
- `Papers.arxiv_2307_15357.vibIter_rank_le_of_isBalanced`,
  `Papers.arxiv_2307_15357.vib_rank_le_of_isBalanced`: minimality of $\mathrm{VIB}(T_0)$ below
  every balanced increasing rank sequence dominating $T_0$.
- `Papers.arxiv_2307_15357.vib_eq_of_minRank_le`,
  `Papers.arxiv_2307_15357.vib_rank_eq_of_minRank_le`: Theorem 16,
  tightness of Algorithm $\mathrm{VIB}$ on $R^{(0)} \preceq R \preceq \widetilde{R}$.
- `Papers.arxiv_2307_15357.vib_minDiagram_isStableDiagram`,
  `Papers.arxiv_2307_15357.vib_minDiagram_rank_zero`: $\mathrm{VIB}(T(D, R^{(0)}))$ is stable
  (Step 3 of $\mathrm{HPath}$ is never used) and preserves $r_1 = 0$ when $0 < N$.
- `Papers.arxiv_2307_15357.invOSweep`, `Papers.arxiv_2307_15357.invOSweepDyck`: Algorithm
  $\mathrm{InvOSweep}$.
- `Papers.arxiv_2307_15357.osweepDyck_bijective`, `Papers.arxiv_2307_15357.osweepDyckEquiv`,
  `Papers.arxiv_2307_15357.sweepDyck_bijective`: Theorem 5,
  bijectivity of $\mathrm{Osweep}^\phi$ and $\mathrm{sweep}$ on $\mathcal{D}_M$.
- `Papers.arxiv_2307_15357.figGenSweep_dyck_witness`: non-vacuity witness on Figure 4
  (`\label{fig:GenSweep}`, `X-Ordersweep.png`).

## Source correspondence

- `arXiv:2307.15357v2` (`1_OrderSweepGeneral.tex`), Theorem 5 (`\label{t-mainresult}`,
  lines 296--299), Figure 4 (`\label{fig:GenSweep}`, `X-Ordersweep.png`), and Section 4
  (`\label{s-VIB}`, lines 585--657).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_15357

/-! ### 1. Rank Distance and Minimality Below Any Balanced Increasing Diagram -/

/-- Distance $|R' - R| = \sum_{i=1}^N (r_i' - r_i)$ between two rank sequences. -/
def rankDist {N : ℕ} (R R' : Fin N → ℤ) : ℤ :=
  ∑ i : Fin N, (R' i - R i)

theorem rankDist_def {N : ℕ} (R R' : Fin N → ℤ) :
    rankDist R R' = ∑ i : Fin N, (R' i - R i) := by rfl

theorem rankDist_nonneg {N : ℕ} {R R' : Fin N → ℤ} (h : ∀ i : Fin N, R i ≤ R' i) :
    0 ≤ rankDist R R' :=
  Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (h i)

theorem rankDist_eq_zero_iff {N : ℕ} {R R' : Fin N → ℤ} (h : ∀ i : Fin N, R i ≤ R' i) :
    rankDist R R' = 0 ↔ R = R' := by
  refine ⟨fun hz ↦ funext fun i ↦ ?_, fun heq ↦ by subst heq; simp [rankDist_def]⟩
  rw [rankDist_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (h j)] at hz
  have h0 := hz i (Finset.mem_univ i)
  omega

private lemma card_filter_le_succ {N : ℕ} (f : Fin N → ℤ) (n : ℕ) :
    (Finset.univ.filter fun i : Fin N ↦ f i ≤ (n : ℤ) + 1).card =
      (Finset.univ.filter fun i : Fin N ↦ f i ≤ (n : ℤ)).card +
        (Finset.univ.filter fun i : Fin N ↦ f i = (n : ℤ) + 1).card := by
  have hunion : (Finset.univ.filter fun i : Fin N ↦ f i ≤ (n : ℤ) + 1) =
      (Finset.univ.filter fun i : Fin N ↦ f i ≤ (n : ℤ)) ∪
        (Finset.univ.filter fun i : Fin N ↦ f i = (n : ℤ) + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin N ↦ f i ≤ (n : ℤ))
      (Finset.univ.filter fun i : Fin N ↦ f i = (n : ℤ) + 1) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma rowCount_nat_eq_card_sub {N : ℕ} {T : PathDiagram N}
    (hpos_rank : ∀ i : Fin N, 0 ≤ T.rank i) (hpos_end : ∀ i : Fin N, 0 ≤ T.endRank i)
    (n : ℕ) :
    T.rowCount n =
      ((Finset.univ.filter fun i : Fin N ↦ T.rank i ≤ n).card : ℤ) -
        ((Finset.univ.filter fun i : Fin N ↦ T.endRank i ≤ n).card : ℤ) := by
  induction n with
  | zero =>
    have hdiff := T.rowCount_sub_rowCount_pred 0
    have hm1 : T.rowCount (0 - 1) = 0 :=
      T.rowCount_eq_zero_of_lt_bot (B := 0) (fun i ↦ ⟨hpos_rank i, hpos_end i⟩) (by omega)
    rw [hm1, sub_zero, T.startCount_def, T.endCount_def] at hdiff
    have hr : (Finset.univ.filter fun i : Fin N ↦ T.rank i ≤ (0 : ℤ)) =
        Finset.univ.filter fun i : Fin N ↦ T.rank i = 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hpos_rank i
      omega
    have he : (Finset.univ.filter fun i : Fin N ↦ T.endRank i ≤ (0 : ℤ)) =
        Finset.univ.filter fun i : Fin N ↦ T.endRank i = 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hpos_end i
      omega
    simp only [Nat.cast_zero]
    rw [hr, he]
    exact hdiff
  | succ m ih =>
    have hdiff := T.rowCount_sub_rowCount_pred ((m : ℤ) + 1)
    have hpred : (m : ℤ) + 1 - 1 = (m : ℤ) := by ring
    rw [hpred, ih, T.startCount_def, T.endCount_def] at hdiff
    have hrc := card_filter_le_succ T.rank m
    have hec := card_filter_le_succ T.endRank m
    push_cast at hdiff hrc hec ⊢
    omega

private lemma rowCount_eq_card_rank_le_sub_endRank_le {N : ℕ} {T : PathDiagram N}
    (hpos_rank : ∀ i : Fin N, 0 ≤ T.rank i) (hpos_end : ∀ i : Fin N, 0 ≤ T.endRank i)
    {k : ℤ} (hk : 0 ≤ k) :
    T.rowCount k =
      ((Finset.univ.filter fun i : Fin N ↦ T.rank i ≤ k).card : ℤ) -
        ((Finset.univ.filter fun i : Fin N ↦ T.endRank i ≤ k).card : ℤ) := by
  have hkm : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  simpa [hkm] using rowCount_nat_eq_card_sub hpos_rank hpos_end k.toNat

/-- Iterated `vibStep` starting from any increasing positive diagram `T₀` never exceeds any
balanced increasing rank sequence `S` dominating `T₀.rank`. -/
theorem vibIter_rank_le_of_isBalanced {N : ℕ} {T₀ : PathDiagram N}
    (hpos : T₀.IsPositiveDiagram) {S : Fin N → ℤ} (hSinc : Monotone S)
    (hSbal : (PathDiagram.mk T₀.path S).IsBalanced) (hle : ∀ i : Fin N, T₀.rank i ≤ S i)
    (s : ℕ) (j : Fin N) :
    (vibStep^[s] T₀).rank j ≤ S j := by
  let T_S : PathDiagram N := PathDiagram.mk T₀.path S
  have hS_pos_rank : ∀ i : Fin N, 0 ≤ T_S.rank i := fun i ↦
    le_trans (((PathDiagram.isPositiveDiagram_iff _).mp hpos).2.1 i) (hle i)
  have hS_pos_end : ∀ i : Fin N, 0 ≤ T_S.endRank i := fun i ↦ by
    have h0 := ((PathDiagram.isPositiveDiagram_iff _).mp hpos).2.2 i
    have hle_i := hle i
    simp only [T_S, PathDiagram.endRank_apply] at h0 ⊢
    omega
  induction s generalizing j with
  | zero => exact hle j
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    let T := vibStep^[m] T₀
    have hTpos : T.IsPositiveDiagram := vibIter_isPositiveDiagram hpos m
    have hTpath : T.path = T₀.path := vibIter_path T₀ m
    cases hrow : lowestPosRow? T with
    | none =>
      rw [vibStep_eq_self_of_forall_rowCount_nonpos ((lowestPosRow?_eq_none_iff T).mp hrow)]
      exact ih j
    | some k =>
      obtain ⟨i, hi_rank, hi_right, hstep⟩ := vibStep_eq_shiftArrowUp hrow
      rw [hstep, PathDiagram.shiftArrowUp_rank_apply]
      split_ifs with hj
      · rw [hj]
        have hik : k ≤ S i := hi_rank ▸ ih i
        by_contra hnot
        have hSik : S i = k := by omega
        have hTinc : Monotone T.rank :=
          (PathDiagram.isIncreasing_iff _).mp ((PathDiagram.isPositiveDiagram_iff _).mp hTpos).1
        have hTrank_set : (Finset.univ.filter fun a : Fin N ↦ T.rank a ≤ k) =
            Finset.univ.filter fun a : Fin N ↦ a ≤ i := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ha ↦ ?_, fun ha ↦ hi_rank ▸ hTinc ha⟩
          by_contra hna
          have hia : i < a := lt_of_not_ge hna
          have hle1 : k ≤ T.rank a := hi_rank ▸ hTinc (le_of_lt hia)
          have heq : T.rank a = k := le_antisymm ha hle1
          exact hna (hi_right a heq)
        have hSrank_set : (Finset.univ.filter fun a : Fin N ↦ T_S.rank a ≤ k) =
            Finset.univ.filter fun a : Fin N ↦ a ≤ i := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ha ↦ ?_, fun ha ↦ hSik ▸ hSinc ha⟩
          by_contra hna
          have hia : i < a := lt_of_not_ge hna
          have hTa : T.rank a ≠ k := fun heq ↦ hna (hi_right a heq)
          have hle1 : k ≤ T.rank a := hi_rank ▸ hTinc (le_of_lt hia)
          have hle2 : T.rank a ≤ T_S.rank a := ih a
          omega
        have hSend_sub : (Finset.univ.filter fun a : Fin N ↦ T_S.endRank a ≤ k) ⊆
            Finset.univ.filter fun a : Fin N ↦ T.endRank a ≤ k := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, PathDiagram.endRank_apply]
            at ha ⊢
          have hle_a : T.rank a ≤ T_S.rank a := ih a
          change T.rank a + T.path a ≤ k
          rw [hTpath]
          change S a + T₀.path a ≤ k at ha
          change T.rank a ≤ S a at hle_a
          omega
        have hk_nonneg : 0 ≤ k :=
          hi_rank ▸ ((PathDiagram.isPositiveDiagram_iff _).mp hTpos).2.1 i
        have hTrc := rowCount_eq_card_rank_le_sub_endRank_le
          ((PathDiagram.isPositiveDiagram_iff _).mp hTpos).2.1
          ((PathDiagram.isPositiveDiagram_iff _).mp hTpos).2.2 hk_nonneg
        have hSrc := rowCount_eq_card_rank_le_sub_endRank_le hS_pos_rank hS_pos_end hk_nonneg
        have hS0 : T_S.rowCount k = 0 := (PathDiagram.isBalanced_iff _).mp hSbal k
        have hTpos_row : 0 < T.rowCount k := ((lowestPosRow?_eq_some_iff T k).mp hrow).1
        have hcard_end := Finset.card_le_card hSend_sub
        rw [hTrank_set] at hTrc
        rw [hSrank_set, hS0] at hSrc
        omega
      · exact ih j

/-- Algorithm $\mathrm{VIB}(T_0)$ stays pointwise below every balanced increasing rank sequence
dominating $T_0$. -/
theorem vib_rank_le_of_isBalanced {N : ℕ} {T₀ : PathDiagram N}
    (hpos : T₀.IsPositiveDiagram) {S : Fin N → ℤ} (hSinc : Monotone S)
    (hSbal : (PathDiagram.mk T₀.path S).IsBalanced) (hle : ∀ i : Fin N, T₀.rank i ≤ S i)
    (j : Fin N) :
    (vib T₀).rank j ≤ S j := by
  rw [vib_def]
  exact vibIter_rank_le_of_isBalanced hpos hSinc hSbal hle (vibFuel T₀) j

/-! ### 2. Tightness of Algorithm $\mathrm{VIB}$ -/

/-- If $R$ is any weakly increasing sequence with $R^{(0)} \preceq R \preceq \widetilde{R}$
(where $\widetilde{R}$ is the rank sequence output by Algorithm $\mathrm{VIB}$ on the minimal
diagram $T(D, R^{(0)})$), then running $\mathrm{VIB}$ from $T(D, R)$ yields the exact same
diagram $T(D, \widetilde{R})$. -/
theorem vib_eq_of_minRank_le {N : ℕ} {D : Fin N → ℤ} (hD : IsDyckPath D)
    {R : Fin N → ℤ} (hinc : Monotone R)
    (hle_min : ∀ i : Fin N, minRank D i ≤ R i)
    (hle_vib : ∀ i : Fin N, R i ≤ (vib (minDiagram D)).rank i) :
    vib (PathDiagram.mk D R) = vib (minDiagram D) := by
  let T_M := minDiagram D
  let T_R : PathDiagram N := PathDiagram.mk D R
  have hM_pos : T_M.IsPositiveDiagram := minDiagram_isPositive D
  have hR_pos : T_R.IsPositiveDiagram := by
    rw [PathDiagram.isPositiveDiagram_iff, PathDiagram.isIncreasing_iff]
    refine ⟨hinc, fun i ↦ ?_, fun i ↦ ?_⟩
    · have h0 := ((PathDiagram.isPositiveDiagram_iff _).mp hM_pos).2.1 i
      have hmin_i := hle_min i
      simp only [T_M, T_R, minDiagram_rank] at h0 ⊢
      omega
    · have h0 := ((PathDiagram.isPositiveDiagram_iff _).mp hM_pos).2.2 i
      have hmin_i := hle_min i
      simp only [T_M, T_R, PathDiagram.endRank_apply, minDiagram_rank, minDiagram_path]
        at h0 ⊢
      omega
  have hD_R : IsDyckPath T_R.path := hD
  have hD_M : IsDyckPath T_M.path := by simpa [T_M, minDiagram_path] using hD
  have hM_bal : (vib T_M).IsBalanced := vib_isBalanced hD_M hM_pos
  have hM_inc : (vib T_M).IsIncreasing :=
    vib_isIncreasing ((PathDiagram.isPositiveDiagram_iff _).mp hM_pos).1
  have hR_bal : (vib T_R).IsBalanced := vib_isBalanced hD_R hR_pos
  have hR_inc : (vib T_R).IsIncreasing :=
    vib_isIncreasing ((PathDiagram.isIncreasing_iff T_R).mpr hinc)
  have hM_bal' : (PathDiagram.mk T_R.path (vib T_M).rank).IsBalanced := by
    have heq : PathDiagram.mk T_R.path (vib T_M).rank = vib T_M := by
      ext i
      · change D i = (vib T_M).path i
        rw [vib_path, minDiagram_path]
      · rfl
    rwa [heq]
  have hR_bal' : (PathDiagram.mk T_M.path (vib T_R).rank).IsBalanced := by
    have heq : PathDiagram.mk T_M.path (vib T_R).rank = vib T_R := by
      ext i
      · dsimp only [T_M]
        rw [minDiagram_path, vib_path]
      · rfl
    rwa [heq]
  have h1 : ∀ j : Fin N, (vib T_R).rank j ≤ (vib T_M).rank j :=
    vib_rank_le_of_isBalanced hR_pos ((PathDiagram.isIncreasing_iff _).mp hM_inc) hM_bal' hle_vib
  have h2 : ∀ j : Fin N, (vib T_M).rank j ≤ (vib T_R).rank j :=
    vib_rank_le_of_isBalanced hM_pos ((PathDiagram.isIncreasing_iff _).mp hR_inc) hR_bal'
      fun i ↦ by
        dsimp only [T_M]
        rw [minDiagram_rank]
        exact le_trans (hle_min i) (rank_le_vib T_R i)
  ext i
  · rw [vib_path, vib_path, minDiagram_path]
  · exact le_antisymm (h1 i) (h2 i)

/-- Tightness of Algorithm $\mathrm{VIB}$ on $R^{(0)} \preceq R \preceq \widetilde{R}$ in rank
sequence form. -/
theorem vib_rank_eq_of_minRank_le {N : ℕ} {D : Fin N → ℤ} (hD : IsDyckPath D)
    {R : Fin N → ℤ} (hinc : Monotone R)
    (hle_min : ∀ i : Fin N, minRank D i ≤ R i)
    (hle_vib : ∀ i : Fin N, R i ≤ (vib (minDiagram D)).rank i) :
    (vib (PathDiagram.mk D R)).rank = (vib (minDiagram D)).rank :=
  congrArg PathDiagram.rank (vib_eq_of_minRank_le hD hinc hle_min hle_vib)

/-! ### 3. Algorithm $\mathrm{InvOSweep}$ and Bijectivity of the Order Sweep Map -/

/-- By tightness of Algorithm $\mathrm{VIB}$, `vib (minDiagram D)` is already stable for every
`φInv`, so Step 3 of Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$ is never used. -/
theorem vib_minDiagram_isStableDiagram {N : ℕ} (φInv : PermSeq) {D : Fin N → ℤ}
    (hD : IsDyckPath D) :
    IsStableDiagram φInv (vib (minDiagram D)) := by
  set T := vib (minDiagram D)
  have hpos_M : (minDiagram D).IsPositiveDiagram := minDiagram_isPositive D
  have hD_M : IsDyckPath (minDiagram D).path := by simpa [minDiagram_path] using hD
  have hT_pos : T.IsPositiveDiagram := vib_isPositiveDiagram hpos_M
  have hT_inc : T.IsIncreasing := ((PathDiagram.isPositiveDiagram_iff _).mp hT_pos).1
  have hT_nonneg : ∀ a : Fin N, 0 ≤ T.rank a :=
    ((PathDiagram.isPositiveDiagram_iff _).mp hT_pos).2.1
  have hT_bal : T.IsBalanced := vib_isBalanced hD_M hpos_M
  by_contra hnot
  set T' := hpathStep3 φInv T
  have hT'_inc : T'.IsIncreasing := hpathStep3_isIncreasing φInv hT_inc hT_bal
  have hT'_bal : T'.IsBalanced := hpathStep3_isBalanced φInv hT_bal
  have hT'_nonneg : ∀ a : Fin N, 0 ≤ T'.rank a := hpathStep3_rank_nonneg φInv hT_bal hT_nonneg
  have hT'_pos : T'.IsPositiveDiagram :=
    isPositiveDiagram_of_isIncreasing_of_isBalanced hT'_inc hT'_bal hT'_nonneg
  have hT'_path : T'.path = D := by
    rw [hpathStep3_path, vib_path, minDiagram_path]
  have hT'_pos_mk : (PathDiagram.mk D T'.rank).IsPositiveDiagram := by
    simpa [hT'_path] using hT'_pos
  have hmin_le : ∀ i : Fin N, minRank D i ≤ T'.rank i :=
    minRank_le_of_isPositiveDiagram hT'_pos_mk
  have hle_vib : ∀ i : Fin N, T'.rank i ≤ T.rank i := fun i ↦ by
    rw [hpathStep3_rank]
    split_ifs <;> omega
  have hvib_eq : vib (PathDiagram.mk D T'.rank) = T :=
    vib_eq_of_minRank_le hD ((PathDiagram.isIncreasing_iff _).mp hT'_inc) hmin_le hle_vib
  have hT'_mk : PathDiagram.mk D T'.rank = T' := by
    ext i
    · exact (congrFun hT'_path i).symm
    · rfl
  rw [hT'_mk, vib_eq_self_of_isBalanced hT'_bal] at hvib_eq
  have hlt := hpathStep3_rank_sum_lt φInv hT_bal hT_nonneg hnot
  change (∑ i : Fin N, (T'.rank i).toNat) < ∑ i : Fin N, (T.rank i).toNat at hlt
  rw [hvib_eq] at hlt
  exact lt_irrefl _ hlt

/-- For any nonempty Dyck path `D`, the balanced diagram `vib (minDiagram D)` starts at rank `0`
(`r_1 = 0`). -/
theorem vib_minDiagram_rank_zero {N : ℕ} {D : Fin N → ℤ} (hD : IsDyckPath D) (hN : 0 < N) :
    (vib (minDiagram D)).rank ⟨0, hN⟩ = 0 := by
  set T := vib (minDiagram D)
  have hpos_M : (minDiagram D).IsPositiveDiagram := minDiagram_isPositive D
  have hD_M : IsDyckPath (minDiagram D).path := by simpa [minDiagram_path] using hD
  have hT_pos : T.IsPositiveDiagram := vib_isPositiveDiagram hpos_M
  have hT_inc : T.IsIncreasing := ((PathDiagram.isPositiveDiagram_iff _).mp hT_pos).1
  have hT_bal : T.IsBalanced := vib_isBalanced hD_M hpos_M
  have hr0_nonneg : 0 ≤ T.rank ⟨0, hN⟩ := ((PathDiagram.isPositiveDiagram_iff _).mp hT_pos).2.1 _
  by_contra hne
  have hr0_pos : 1 ≤ T.rank ⟨0, hN⟩ := by omega
  let S : Fin N → ℤ := fun i ↦ T.rank i - 1
  let T_S : PathDiagram N := PathDiagram.mk D S
  have hS_inc : Monotone S := fun a b hab ↦
    sub_le_sub_right ((PathDiagram.isIncreasing_iff _).mp hT_inc hab) 1
  have hS_nonneg : ∀ i : Fin N, 0 ≤ S i := fun i ↦ by
    have hle : T.rank ⟨0, hN⟩ ≤ T.rank i :=
      (PathDiagram.isIncreasing_iff _).mp hT_inc (Fin.le_def.mpr (Nat.zero_le i.1))
    dsimp only [S]
    omega
  have hT_path : T.path = D := by rw [vib_path, minDiagram_path]
  have hS_bal : T_S.IsBalanced := by
    rw [PathDiagram.isBalanced_iff]
    intro j
    rw [PathDiagram.rowCount_eq_sum_arrowRowContrib]
    have hrow1 := (PathDiagram.isBalanced_iff T).mp hT_bal (j + 1)
    rw [PathDiagram.rowCount_eq_sum_arrowRowContrib] at hrow1
    convert hrow1 using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PathDiagram.arrowRowContrib_def, PathDiagram.arrowRowContrib_def]
    have hr : T_S.HasRedSeg i j ↔ T.HasRedSeg i (j + 1) := by
      rw [PathDiagram.hasRedSeg_iff, PathDiagram.hasRedSeg_iff, hT_path]
      change T.rank i - 1 ≤ j ∧ j < T.rank i - 1 + D i ↔
        T.rank i ≤ j + 1 ∧ j + 1 < T.rank i + D i
      omega
    have hb : T_S.HasBlueSeg i j ↔ T.HasBlueSeg i (j + 1) := by
      rw [PathDiagram.hasBlueSeg_iff, PathDiagram.hasBlueSeg_iff, hT_path]
      change T.rank i - 1 + D i ≤ j ∧ j < T.rank i - 1 ↔
        T.rank i + D i ≤ j + 1 ∧ j + 1 < T.rank i
      omega
    simp only [hr, hb]
  have hS_end_nonneg : ∀ i : Fin N, 0 ≤ T_S.endRank i := fun i ↦ by
    have hpos_end : 0 < T_S.endCount (T_S.endRank i) := by
      rw [T_S.endCount_def, Finset.card_pos]; exact ⟨i, by simp⟩
    rw [← T_S.startCount_eq_endCount_of_isBalanced hS_bal, T_S.startCount_def, Finset.card_pos]
      at hpos_end
    obtain ⟨b, hb⟩ := hpos_end
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    change T_S.rank b = T_S.endRank i at hb
    rw [← hb]
    exact hS_nonneg b
  have hS_pos : T_S.IsPositiveDiagram :=
    (PathDiagram.isPositiveDiagram_iff T_S).mpr
      ⟨(PathDiagram.isIncreasing_iff T_S).mpr hS_inc, hS_nonneg, hS_end_nonneg⟩
  have hvib_eq := vib_eq_of_minRank_le hD hS_inc (minRank_le_of_isPositiveDiagram hS_pos)
    (fun i ↦ by dsimp only [S, T]; omega)
  rw [vib_eq_self_of_isBalanced hS_bal] at hvib_eq
  have hrank := congrArg (fun X : PathDiagram N ↦ X.rank ⟨0, hN⟩) hvib_eq
  change S ⟨0, hN⟩ = T.rank ⟨0, hN⟩ at hrank
  dsimp only [S] at hrank
  omega

/-- Algorithm $\mathrm{InvOSweep}$ on a path sequence `D` for permutation sequence `φ`:
construct the minimal positive diagram $T(D, R^{(0)})$, balance it via $\mathrm{VIB}$, and
recover the preimage via $\mathrm{HPath}^{\phi_k^{-1}}$. -/
def invOSweep {N : ℕ} (φ : PermSeq) (D : Fin N → ℤ) : Fin N → ℤ :=
  hpath φ.inv (vib (minDiagram D))

theorem invOSweep_def {N : ℕ} (φ : PermSeq) (D : Fin N → ℤ) :
    invOSweep φ D = hpath φ.inv (vib (minDiagram D)) := by rfl

theorem isDyckPath_invOSweep {N : ℕ} (φ : PermSeq) {D : Fin N → ℤ} (hD : IsDyckPath D) :
    IsDyckPath (invOSweep φ D) := by
  have hpos := minDiagram_isPositive D
  have hD_M : IsDyckPath (minDiagram D).path := by simpa [minDiagram_path] using hD
  have hTpos := vib_isPositiveDiagram hpos
  rw [invOSweep_def]
  exact hpath_isDyckPath φ.inv ((PathDiagram.isPositiveDiagram_iff _).mp hTpos).1
    (vib_isBalanced hD_M hpos) ((PathDiagram.isPositiveDiagram_iff _).mp hTpos).2.1

theorem pathType_invOSweep {N : ℕ} (φ : PermSeq) {D : Fin N → ℤ} (hD : IsDyckPath D) :
    pathType (invOSweep φ D) = pathType D := by
  have hpos := minDiagram_isPositive D
  have hD_M : IsDyckPath (minDiagram D).path := by simpa [minDiagram_path] using hD
  have hTpos := vib_isPositiveDiagram hpos
  rw [invOSweep_def, pathType_hpath φ.inv ((PathDiagram.isPositiveDiagram_iff _).mp hTpos).1
    (vib_isBalanced hD_M hpos) ((PathDiagram.isPositiveDiagram_iff _).mp hTpos).2.1,
    vib_path, minDiagram_path]

theorem osweep_invOSweep_eq {N : ℕ} (φ : PermSeq) {D : Fin N → ℤ} (hD : IsDyckPath D) :
    osweep φ (invOSweep φ D) = D := by
  have hpos := minDiagram_isPositive D
  have hD_M : IsDyckPath (minDiagram D).path := by simpa [minDiagram_path] using hD
  have hTpos := vib_isPositiveDiagram hpos
  rw [invOSweep_def, osweep_hpath_eq_vpath φ ((PathDiagram.isPositiveDiagram_iff _).mp hTpos).1
    (vib_isBalanced hD_M hpos) ((PathDiagram.isPositiveDiagram_iff _).mp hTpos).2.1,
    vib_vpath, PathDiagram.vpath_def, minDiagram_path]

/-- Algorithm $\mathrm{InvOSweep}$ restricted as a self-map on `DyckPaths M`. -/
def invOSweepDyck (φ : PermSeq) {M : Multiset ℤ} (D : DyckPaths M) : DyckPaths M :=
  ⟨invOSweep φ D.1, by rw [pathType_invOSweep φ D.2.2, D.2.1], isDyckPath_invOSweep φ D.2.2⟩

@[simp]
theorem invOSweepDyck_coe (φ : PermSeq) {M : Multiset ℤ} (D : DyckPaths M) :
    (invOSweepDyck φ D).1 = invOSweep φ D.1 := by rfl

theorem osweepDyck_invOSweepDyck (φ : PermSeq) {M : Multiset ℤ} (D : DyckPaths M) :
    osweepDyck φ (invOSweepDyck φ D) = D := by
  ext i
  rw [osweepDyck_coe, invOSweepDyck_coe, osweep_invOSweep_eq φ D.2.2]

/-- For every multiset `M` of integers and every permutation sequence `φ`, the Order sweep map
`osweepDyck φ` is a bijection on `DyckPaths M`. -/
theorem osweepDyck_bijective (φ : PermSeq) (M : Multiset ℤ) :
    Function.Bijective (osweepDyck φ (M := M)) := by
  have : Finite (DyckPaths M) := finite_dyckPaths M
  rw [← Finite.injective_iff_bijective, Finite.injective_iff_surjective]
  exact fun D ↦ ⟨invOSweepDyck φ D, osweepDyck_invOSweepDyck φ D⟩

/-- Bundled equivalence `DyckPaths M ≃ DyckPaths M` induced by the Order sweep bijection. -/
noncomputable def osweepDyckEquiv (φ : PermSeq) (M : Multiset ℤ) : DyckPaths M ≃ DyckPaths M :=
  Equiv.ofBijective (osweepDyck φ (M := M)) (osweepDyck_bijective φ M)

theorem invOSweepDyck_osweepDyck (φ : PermSeq) {M : Multiset ℤ} (D : DyckPaths M) :
    invOSweepDyck φ (osweepDyck φ D) = D :=
  (osweepDyck_bijective φ M).1 (by rw [osweepDyck_invOSweepDyck])

/-- The classical sweep map restricted as a self-map on `DyckPaths M`. -/
def sweepDyck {M : Multiset ℤ} (D : DyckPaths M) : DyckPaths M :=
  ⟨sweep D.1, by rw [pathType_sweep, D.2.1], isDyckPath_sweep_of_isDyckPath D.2.2⟩

@[simp]
theorem sweepDyck_coe {M : Multiset ℤ} (D : DyckPaths M) : (sweepDyck D).1 = sweep D.1 := by rfl

theorem sweepDyck_eq_osweepDyck_revPermSeq (M : Multiset ℤ) :
    (sweepDyck (M := M)) = osweepDyck revPermSeq (M := M) := by
  funext D
  ext i
  rw [sweepDyck_coe, osweepDyck_coe, osweep_revPermSeq_eq_sweep]

/-- The classical sweep map is a bijection on `DyckPaths M`. -/
theorem sweepDyck_bijective (M : Multiset ℤ) :
    Function.Bijective (sweepDyck (M := M)) := by
  rw [sweepDyck_eq_osweepDyck_revPermSeq]
  exact osweepDyck_bijective revPermSeq M

/-- Every nonempty `DyckPaths M` satisfies `M.sum = 0`. -/
theorem sum_eq_zero_of_nonempty_dyckPaths {M : Multiset ℤ} (h : Nonempty (DyckPaths M)) :
    M.sum = 0 := by
  obtain ⟨D⟩ := h
  rw [← D.2.1, sum_pathType]
  exact D.2.2.sum_eq_zero

private lemma prefixSum_eq_range_sum {N : ℕ} (P : Fin N → ℤ) {k : ℕ} (hk : k ≤ N) :
    prefixSum P k = ((List.range k).map fun i ↦ if h : i < N then P ⟨i, h⟩ else 0).sum := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < N := hk
    rw [prefixSum_succ P hm, ih (Nat.le_of_succ_le hk), List.range_succ, List.map_append,
      List.sum_append]
    simp [hm]

/-- Non-vacuity witness: `D = ![2, -2, 0, 0, 1, 1, -2, 2, 2, -1, 2, -3, -2]` is a general Dyck
path with `M.sum = 0`. -/
theorem figGenSweep_dyck_witness :
    let D : Fin 13 → ℤ := ![2, -2, 0, 0, 1, 1, -2, 2, 2, -1, 2, -3, -2]
    IsDyckPath D ∧ (pathType D).sum = 0 := by
  intro D
  have hsum : ∑ i : Fin 13, D i = 0 := by
    rw [← prefixSum_length D, prefixSum_eq_range_sum D le_rfl]
    decide
  refine ⟨?_, by rw [sum_pathType, hsum]⟩
  rw [isDyckPath_iff]
  refine ⟨hsum, fun i ↦ ?_⟩
  rw [prefixSum_eq_range_sum D i.2.le]
  fin_cases i <;> decide

end Papers.arxiv_2307_15357
