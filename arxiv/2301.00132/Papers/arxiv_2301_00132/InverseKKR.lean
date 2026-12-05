module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Mucciconi, Makiko Sasada, Tomohiro
   Sasamoto, Hayate Suda, "Relationships between two linearizations of the box-ball system:
   Kerov–Kirillov–Reshetikhin bijection and slot configuration", arXiv:2301.00132,
   https://arxiv.org/abs/2301.00132. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00132.SequentialKKR

/-!
# Inverse Sequential KKR Algorithm and Two-Sided Bijection `kkrEquiv`

Constructs the inverse sequential KKR step `kkrInvStep`, finite reconstruction `kkrInv`,
two-sided inverse identities `kkr_kkrInv` and `kkrInv_kkr`, and bijection `kkrEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 4. Inverse KKR Algorithm and Two-Sided Bijection `kkrEquiv` -/

/-- If `1 ≤ m` and `1 ≤ μ.rowMult m`, the bottom cell `(μ.colLen (m - 1) - 1, m - 1)` of column
`m - 1` is a corner of `μ`. -/
theorem isCorner_bottom_col_of_pos_rowMult {μ : YoungDiagram} {m : ℕ}
    (hm1 : 1 ≤ m) (hmult : 1 ≤ μ.rowMult m) :
    μ.IsCorner (μ.colLen (m - 1) - 1, m - 1) := by
  have hdiff := μ.colLen_sub_colLen_add_eq_sum_rowMult (m - 1) 1
  rw [Nat.sub_add_cancel hm1, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_add_cancel hm1] at hdiff
  rw [YoungDiagram.isCorner_def]
  refine ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega), ?_, ?_⟩
  · rw [YoungDiagram.mem_iff_lt_colLen, show m - 1 + 1 = m by omega]; omega
  · rw [YoungDiagram.mem_iff_lt_colLen, show μ.colLen (m - 1) - 1 + 1 = μ.colLen (m - 1) by omega]
    exact lt_irrefl _

/-- Removing the bottom corner `(μ.colLen (m - 1) - 1, m - 1)` of column `m - 1` (when `1 ≤ m` and
`1 ≤ μ.rowMult m`) yields a diagram whose `incrementCol (m - 1)` recovers `μ`. -/
theorem incrementCol_erase_bottom_col {μ : YoungDiagram} {m : ℕ}
    (hm1 : 1 ≤ m) (hmult : 1 ≤ μ.rowMult m) :
    ((μ.erase (μ.colLen (m - 1) - 1, m - 1)).incrementCol (m - 1) = μ) ∧
      (m - 1 = 0 ∨
        (μ.erase (μ.colLen (m - 1) - 1, m - 1)).colLen (m - 1) <
          (μ.erase (μ.colLen (m - 1) - 1, m - 1)).colLen (m - 1 - 1)) := by
  have hcorn := isCorner_bottom_col_of_pos_rowMult hm1 hmult
  have hdiff := μ.colLen_sub_colLen_add_eq_sum_rowMult (m - 1) 1
  rw [Nat.sub_add_cancel hm1, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_add_cancel hm1] at hdiff
  have hcol_erase :
      (μ.erase (μ.colLen (m - 1) - 1, m - 1)).colLen (m - 1) = μ.colLen (m - 1) - 1 := by
    rw [hcorn.colLen_erase, ite_eq_left rfl]
  have hadd_cond :
      m - 1 = 0 ∨
        (μ.erase (μ.colLen (m - 1) - 1, m - 1)).colLen (m - 1) <
          (μ.erase (μ.colLen (m - 1) - 1, m - 1)).colLen (m - 1 - 1) := by
    rcases Nat.eq_zero_or_pos (m - 1) with h0 | hkpos
    · exact .inl h0
    · right
      rw [hcol_erase, hcorn.colLen_erase, ite_eq_right (by omega : m - 1 ≠ m - 1 - 1)]
      have hanti := μ.colLen_anti (m - 1 - 1) (m - 1) (by omega)
      omega
  refine ⟨?_, hadd_cond⟩
  dsimp only [YoungDiagram.incrementCol]
  rw [PaperLib.YoungDiagram.incrementCol_def, ite_eq_left hadd_cond, hcol_erase]
  exact hcorn.addCell_erase

/-- Auxiliary inverse step at a positive site `x + 1` given `x`. -/
def kkrInvStepSucc (rc' : RiggedConfig) (x : ℕ) : RiggedConfig × Bool :=
  if hadm : rc'.IsAdmissibleAt (x + 1) then
    match hmin : rc'.minSingularLen (x + 1) with
    | none => (rc', false)
    | some m =>
      have hmin_iff := RiggedConfig.minSingularLen_eq_some_iff.mp hmin
      have hsing := hmin_iff.1
      have hm1 : 1 ≤ m := hsing.1
      have hmult : 1 ≤ rc'.shape.rowMult m := hsing.pos_rowMult
      have hinc := incrementCol_erase_bottom_col hm1 hmult
      ({ shape := rc'.shape.erase (rc'.shape.colLen (m - 1) - 1, m - 1)
         riggings := fun l ↦
           if l = m then (rc'.riggings m).dropLast
           else if 1 ≤ m - 1 ∧ l = m - 1 then
             rc'.riggings (m - 1) ++
               [vacancy (rc'.shape.erase (rc'.shape.colLen (m - 1) - 1, m - 1)) (m - 1) x]
           else rc'.riggings l
         riggings_zero := by
           rw [ite_eq_right (by omega : 0 ≠ m), ite_eq_right (by omega : ¬(1 ≤ m - 1 ∧ 0 = m - 1)),
             rc'.riggings_zero]
         length_riggings := fun l _ ↦ by
           have hrm := PaperLib.YoungDiagram.rowMult_incrementCol hinc.2 l
           dsimp only [YoungDiagram.incrementCol] at hinc
           rw [hinc.1, show m - 1 + 1 = m by omega] at hrm
           split_ifs with h1 h2
           · rw [h1] at hrm ⊢
             rw [ite_eq_left rfl] at hrm
             rw [List.length_dropLast, rc'.length_riggings_all, hrm]; omega
           · obtain ⟨hk1, hlk⟩ := h2
             rw [hlk] at hrm ⊢
             rw [ite_eq_right (by omega : m - 1 ≠ m), ite_eq_left ⟨hk1, rfl⟩] at hrm
             have hpos_ν := PaperLib.YoungDiagram.pos_rowMult_of_lt_colLen_pred
               (μ := rc'.shape.erase (rc'.shape.colLen (m - 1) - 1, m - 1)) hk1
               (hinc.2.resolve_left (by omega))
             rw [List.length_append, List.length_singleton, rc'.length_riggings_all, hrm]; omega
           · rw [ite_eq_right h1, ite_eq_right h2] at hrm
             rw [rc'.length_riggings_all, hrm]
         pairwise_le := fun l ↦ by
           split_ifs with h1 h2
           · exact (rc'.pairwise_le m).sublist (List.dropLast_sublist _)
           · obtain ⟨hk1, _⟩ := h2
             rw [List.pairwise_append]
             refine ⟨rc'.pairwise_le (m - 1), List.pairwise_singleton _ _, fun r hr _ hb ↦ ?_⟩
             rw [List.mem_singleton] at hb; subst hb
             have hlt_k :=
               lt_vacancy_of_not_isSingularRow hadm hk1 (hmin_iff.2 (m - 1) (by omega)) hr
             have hvac := vacancy_incrementCol hinc.2 (m - 1) x
             rw [hinc.1, ite_eq_left le_rfl] at hvac
             omega
           · exact rc'.pairwise_le l
         lower_bound := fun l hl1 r hr ↦ by
           split_ifs at hr with h1 h2
           · rw [h1]
             exact rc'.lower_bound m hm1 r (List.dropLast_subset _ hr)
           · obtain ⟨hk1, hlk⟩ := h2
             rw [hlk]
             rw [List.mem_append, List.mem_singleton] at hr
             rcases hr with hr | rfl
             · exact rc'.lower_bound (m - 1) hk1 r hr
             · have hm_ne : rc'.riggings m ≠ [] := by
                 rw [← List.length_pos_iff, rc'.length_riggings_all]; exact hmult
               have hlast_eq : (rc'.riggings m).getLast hm_ne = vacancy rc'.shape m (x + 1) := by
                 have hl := hsing.2
                 rw [List.getLast?_eq_getLast_of_ne_nil hm_ne] at hl
                 exact Option.some.inj hl
               have hlo_m : -(m : ℤ) ≤ (rc'.riggings m).getLast hm_ne :=
                 rc'.lower_bound m hm1 _ (List.getLast_mem hm_ne)
               have hvac_m := vacancy_incrementCol hinc.2 (m - 1 + 1) x
               rw [hinc.1, show m - 1 + 1 = m by omega,
                 ite_eq_right (by omega : ¬ m ≤ m - 1)] at hvac_m
               set ν := rc'.shape.erase (rc'.shape.colLen (m - 1) - 1, m - 1)
               have hdiff_vac : vacancy ν m x =
                   vacancy ν (m - 1) x - 2 * (ν.colLen (m - 1) : ℤ) := by
                 rw [vacancy_def, vacancy_def, show m = (m - 1) + 1 by omega]
                 dsimp only [YoungDiagram.colPrefixSum]
                 rw [PaperLib.YoungDiagram.colPrefixSum_succ]
                 push_cast; ring
               rw [hlast_eq, hvac_m, hdiff_vac] at hlo_m
               have hm_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub hm1
               rw [hm_cast]
               omega
           · exact rc'.lower_bound l hl1 r hr }, true)
  else (rc', false)

/-- One-step **inverse KKR update** `kkrInvStep rc' y`: returns `(rc', false)` at `y = 0`, and
`kkrInvStepSucc rc' x` at `y = x + 1`. -/
def kkrInvStep (rc' : RiggedConfig) : ℕ → RiggedConfig × Bool
  | 0 => (rc', false)
  | x + 1 => kkrInvStepSucc rc' x

theorem kkrInvStep_def (rc' : RiggedConfig) (y : ℕ) :
    kkrInvStep rc' y =
      match y with
      | 0 => (rc', false)
      | x + 1 => kkrInvStepSucc rc' x := by cases y <;> rfl

@[simp, grind =]
theorem kkrInvStep_zero (rc' : RiggedConfig) : kkrInvStep rc' 0 = (rc', false) := rfl

@[simp, grind =]
theorem kkrInvStep_succ (rc' : RiggedConfig) (x : ℕ) :
    kkrInvStep rc' (x + 1) = kkrInvStepSucc rc' x := rfl

/-- When `rc'` has no singular rows at `x + 1`, `kkrInvStep` leaves `rc'` unchanged and outputs
`false`. -/
theorem kkrInvStep_of_minSingularLen_eq_none {rc' : RiggedConfig} {x : ℕ}
    (hadm : rc'.IsAdmissibleAt (x + 1)) (hnone : rc'.minSingularLen (x + 1) = none) :
    kkrInvStep rc' (x + 1) = (rc', false) := by
  rw [kkrInvStep_succ]; unfold kkrInvStepSucc; rw [dite_eq_left_of_eq_true (eq_true hadm)]
  split
  · rfl
  · rename_i m hsome; rw [hnone] at hsome; cases hsome

/-- When `rc'.minSingularLen (x + 1) = some m`, `kkrInvStep` outputs `true`, erases one cell from
row length `m` down to `m - 1`, and updates the riggings accordingly. -/
theorem kkrInvStep_of_minSingularLen_eq_some {rc' : RiggedConfig} {x m : ℕ}
    (hadm : rc'.IsAdmissibleAt (x + 1)) (hsome : rc'.minSingularLen (x + 1) = some m) :
    let k := m - 1
    let ν := rc'.shape.erase (rc'.shape.colLen k - 1, k)
    (kkrInvStep rc' (x + 1)).2 = true ∧
      (kkrInvStep rc' (x + 1)).1.shape = ν ∧
      ∀ l, (kkrInvStep rc' (x + 1)).1.riggings l =
        if l = m then (rc'.riggings m).dropLast
        else if 1 ≤ k ∧ l = k then rc'.riggings k ++ [vacancy ν k x]
        else rc'.riggings l := by
  dsimp only
  rw [kkrInvStep_succ]
  unfold kkrInvStepSucc
  rw [dite_eq_left_of_eq_true (eq_true hadm)]
  split
  · rename_i hnone; rw [hsome] at hnone; cases hnone
  · rename_i m' hsome'
    obtain rfl : m' = m := Option.some.inj (hsome'.symm.trans hsome)
    exact ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- `kkrInvStep` maps admissible configurations at `x + 1` to admissible configurations at `x`. -/
theorem kkrInvStep_isAdmissibleAt {rc' : RiggedConfig} {x : ℕ}
    (hadm : rc'.IsAdmissibleAt (x + 1)) :
    (kkrInvStep rc' (x + 1)).1.IsAdmissibleAt x := by
  cases hmin : rc'.minSingularLen (x + 1) with
  | none =>
    rw [kkrInvStep_of_minSingularLen_eq_none hadm hmin]
    intro l hl1 r hr
    change r ≤ vacancy rc'.shape l x
    have hnot := (RiggedConfig.minSingularLen_eq_none_iff.mp hmin) l
    have hlt := lt_vacancy_of_not_isSingularRow hadm hl1 hnot hr
    rw [vacancy_succ_pos] at hlt
    omega
  | some m =>
    obtain ⟨_, hshape, hrig⟩ := kkrInvStep_of_minSingularLen_eq_some hadm hmin
    have hmin_iff := RiggedConfig.minSingularLen_eq_some_iff.mp hmin
    have hsing := hmin_iff.1
    have hinc := incrementCol_erase_bottom_col hsing.1 hsing.pos_rowMult
    intro l hl1 r hr
    rw [hrig l] at hr
    rw [hshape]
    split_ifs at hr with h1 h2
    · rw [h1]
      have hle := hadm m hsing.1 r (List.dropLast_subset _ hr)
      have hvac := vacancy_incrementCol hinc.2 m x
      rw [hinc.1, ite_eq_right (by have := hsing.1; omega : ¬ m ≤ m - 1)] at hvac
      omega
    · obtain ⟨hk1, hlk⟩ := h2
      rw [hlk]
      rw [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · have hlt_k := lt_vacancy_of_not_isSingularRow hadm hk1
          (hmin_iff.2 (m - 1) (by have := hsing.1; omega)) hr
        have hvac := vacancy_incrementCol hinc.2 (m - 1) x
        rw [hinc.1, ite_eq_left le_rfl] at hvac
        omega
      · exact le_rfl
    · have hvac := vacancy_incrementCol hinc.2 l x
      rw [hinc.1] at hvac
      by_cases hlk : l ≤ m - 1
      · have hlt_l := lt_vacancy_of_not_isSingularRow hadm hl1
          (hmin_iff.2 l (by have := hsing.1; omega)) hr
        rw [ite_eq_left hlk] at hvac; omega
      · have hle_l := hadm l hl1 r hr
        rw [ite_eq_right hlk] at hvac; omega

/-- Left-inverse law: `kkrInvStep (kkrStep rc x b) (x + 1) = (rc, b)` for every admissible `rc`. -/
theorem kkrInvStep_kkrStep {rc : RiggedConfig} {x : ℕ} (hadm : rc.IsAdmissibleAt x) (b : Bool) :
    kkrInvStep (kkrStep rc x b) (x + 1) = (rc, b) := by
  have hadm' : (kkrStep rc x b).IsAdmissibleAt (x + 1) := kkrStep_isAdmissibleAt hadm b
  cases b
  · rw [kkrInvStep_of_minSingularLen_eq_none hadm' (minSingularLen_kkrStep_false hadm),
      kkrStep_false]
  · obtain ⟨hb, hshape, hrig⟩ :=
      kkrInvStep_of_minSingularLen_eq_some hadm' (minSingularLen_kkrStep_true hadm)
    set k := rc.maxSingularLen x
    have hadd_rc := rc.addable_maxSingularLen x
    have haddable := (PaperLib.YoungDiagram.isAddable_colLen_iff rc.shape k).mpr hadd_rc
    have hν_eq :
        (kkrStep rc x true).shape.erase ((kkrStep rc x true).shape.colLen k - 1, k) = rc.shape := by
      rw [kkrStep_true_shape hadm]
      have hcol_inc : (rc.shape.incrementCol k).colLen k = rc.shape.colLen k + 1 := by
        dsimp only [YoungDiagram.incrementCol]
        rw [PaperLib.YoungDiagram.colLen_incrementCol hadd_rc k, ite_eq_left rfl]
      rw [hcol_inc, Nat.add_sub_cancel]
      dsimp only [YoungDiagram.incrementCol]
      rw [PaperLib.YoungDiagram.incrementCol_def, ite_eq_left hadd_rc]
      exact haddable.erase_addCell
    have hshape_eq : (kkrInvStep (kkrStep rc x true) (x + 1)).1.shape = rc.shape := by
      rw [hshape, Nat.add_sub_cancel, hν_eq]
    refine Prod.ext (RiggedConfig.ext hshape_eq fun l ↦ ?_) hb
    rw [hrig l, Nat.add_sub_cancel]
    split_ifs with h1 h2
    · rw [h1, kkrStep_true_riggings hadm (k + 1)]
      dsimp only
      rw [ite_eq_left rfl, List.dropLast_concat]
    · obtain ⟨hk1, hlk⟩ := h2
      rw [hlk, kkrStep_true_riggings hadm k, hν_eq]
      dsimp only
      rw [ite_eq_right (by omega : k ≠ k + 1), ite_eq_left ⟨hk1, rfl⟩]
      have hsing_k := rc.isSingularRow_maxSingularLen hk1
      have hne_k : rc.riggings k ≠ [] := by
        rw [← List.length_pos_iff, rc.length_riggings_all]; exact hsing_k.pos_rowMult
      have hlast_k : (rc.riggings k).getLast hne_k = vacancy rc.shape k x := by
        have hl := hsing_k.2
        rw [List.getLast?_eq_getLast_of_ne_nil hne_k] at hl
        exact Option.some.inj hl
      rw [← hlast_k, List.dropLast_append_getLast hne_k]
    · rw [kkrStep_true_riggings hadm l]
      dsimp only
      rw [ite_eq_right h1, ite_eq_right h2]

/-- Right-inverse law: `kkrStep` recovers `rc'` from `kkrInvStep rc' (x + 1)` whenever `rc'` is
admissible at `x + 1`. -/
theorem kkrStep_kkrInvStep {rc' : RiggedConfig} {x : ℕ} (hadm : rc'.IsAdmissibleAt (x + 1)) :
    kkrStep (kkrInvStep rc' (x + 1)).1 x (kkrInvStep rc' (x + 1)).2 = rc' := by
  have hadm_prev := kkrInvStep_isAdmissibleAt hadm
  cases hmin : rc'.minSingularLen (x + 1) with
  | none =>
    rw [kkrInvStep_of_minSingularLen_eq_none hadm hmin, kkrStep_false]
  | some m =>
    obtain ⟨hb, hshape, hrig⟩ := kkrInvStep_of_minSingularLen_eq_some hadm hmin
    have hsing := (RiggedConfig.minSingularLen_eq_some_iff.mp hmin).1
    have hinc := incrementCol_erase_bottom_col hsing.1 hsing.pos_rowMult
    set rc := (kkrInvStep rc' (x + 1)).1
    have hnot_sing_gt : ∀ l, m - 1 < l → ¬ rc.IsSingularRow l x := by
      intro l hkl ⟨hl1, hlast⟩
      rw [hrig l, hshape] at hlast
      have hvac := vacancy_incrementCol hinc.2 l x
      rw [hinc.1, ite_eq_right (by omega : ¬ l ≤ m - 1)] at hvac
      split_ifs at hlast with h1 h2
      · rw [h1] at hvac hlast
        have hne : (rc'.riggings m).dropLast ≠ [] := by intro h; rw [h] at hlast; simp at hlast
        rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq] at hlast
        have hle := hadm m hsing.1 _ (List.dropLast_subset _ (List.getLast_mem hne))
        omega
      · omega
      · have hne : rc'.riggings l ≠ [] := by intro h; rw [h] at hlast; simp at hlast
        rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq] at hlast
        have hle := hadm l hl1 _ (List.getLast_mem hne)
        omega
    have hmax_rc : rc.maxSingularLen x = m - 1 := by
      rcases Nat.eq_zero_or_pos (m - 1) with hk0 | hkpos
      · rw [hk0, RiggedConfig.maxSingularLen_eq_zero_iff]
        intro l hsl
        exact hnot_sing_gt l (by have := hsl.1; omega) hsl
      · have hsing_k : rc.IsSingularRow (m - 1) x := by
          refine ⟨hkpos, ?_⟩
          rw [hrig (m - 1), hshape, ite_eq_right (by have := hsing.1; omega : m - 1 ≠ m),
            ite_eq_left ⟨hkpos, rfl⟩, List.getLast?_concat]
        refine le_antisymm ?_ (rc.le_maxSingularLen_of_isSingularRow hsing_k)
        by_contra hgt
        exact hnot_sing_gt (rc.maxSingularLen x) (Nat.lt_of_not_ge hgt)
          (rc.isSingularRow_maxSingularLen (by omega))
    rw [hb]
    have hshape_out : (kkrStep rc x true).shape = rc'.shape := by
      rw [kkrStep_true_shape hadm_prev, hmax_rc, hshape, hinc.1]
    refine RiggedConfig.ext hshape_out fun l ↦ ?_
    rw [kkrStep_true_riggings hadm_prev l]
    dsimp only
    rw [hmax_rc, hshape, hinc.1, show m - 1 + 1 = m by have := hsing.1; omega]
    split_ifs with h1 h2
    · rw [h1, hrig m, ite_eq_left rfl]
      have hm_ne : rc'.riggings m ≠ [] := by
        rw [← List.length_pos_iff, rc'.length_riggings_all]; exact hsing.pos_rowMult
      have hlast_m : (rc'.riggings m).getLast hm_ne = vacancy rc'.shape m (x + 1) := by
        have hl := hsing.2
        rw [List.getLast?_eq_getLast_of_ne_nil hm_ne] at hl
        exact Option.some.inj hl
      rw [← hlast_m, List.dropLast_append_getLast hm_ne]
    · obtain ⟨hk1, hlk⟩ := h2
      rw [hlk, hrig (m - 1), ite_eq_right (by have := hsing.1; omega : m - 1 ≠ m),
        ite_eq_left ⟨hk1, rfl⟩, List.dropLast_concat]
    · rw [hrig l, ite_eq_right h1, ite_eq_right h2]

/-- Multi-step backward KKR state `kkrInvState rc X d`, stepping `d` times down from cutoff `X`. -/
def kkrInvState (rc : RiggedConfig) (X : ℕ) : ℕ → RiggedConfig
  | 0 => rc
  | d + 1 => (kkrInvStep (kkrInvState rc X d) (X - d)).1

/-- Reconstructed half-line configuration from running `kkrInvStep` down from cutoff `X`. -/
def kkrInvConfig (rc : RiggedConfig) (X : ℕ) : BBSConfig := fun y ↦
  if 1 ≤ y ∧ y ≤ X then (kkrInvStep (kkrInvState rc X (X - y)) y).2 else false

/-- Reconstructed configuration `kkrInvConfig` is normalized to `false` at site `0`. -/
theorem kkrInvConfig_zero (rc : RiggedConfig) (X : ℕ) : kkrInvConfig rc X 0 = false := by
  simp [kkrInvConfig]

/-- Reconstructed configuration `kkrInvConfig rc X` vanishes strictly beyond cutoff `X`. -/
theorem kkrInvConfig_gt {rc : RiggedConfig} {X y : ℕ} (hy : X < y) :
    kkrInvConfig rc X y = false := by simp [kkrInvConfig]; omega

/-- Reconstructed configuration `kkrInvConfig rc X` has finitely many balls. -/
theorem hasFiniteBalls_kkrInvConfig (rc : RiggedConfig) (X : ℕ) :
    (kkrInvConfig rc X).HasFiniteBalls :=
  BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mpr ⟨X, fun _ hy ↦ kkrInvConfig_gt hy⟩

private theorem kkrInvState_isAdmissibleAt {rc : RiggedConfig} {X : ℕ}
    (hadm : rc.IsAdmissibleAt X) :
    ∀ d, d ≤ X → (kkrInvState rc X d).IsAdmissibleAt (X - d) := by
  intro d; induction d with
  | zero => intro _; simpa [kkrInvState] using hadm
  | succ d ih =>
    intro hd; have ih' := ih (by omega)
    have hsub : X - d = (X - (d + 1)) + 1 := by omega
    rw [hsub] at ih'
    change (kkrInvStep (kkrInvState rc X d) (X - d)).1.IsAdmissibleAt (X - (d + 1))
    rw [hsub]; exact kkrInvStep_isAdmissibleAt ih'

private theorem kkrSeq_kkrInvConfig_eq_kkrInvState {rc : RiggedConfig} {X : ℕ}
    (hadm : rc.IsAdmissibleAt X) :
    ∀ y, y ≤ X → kkrSeq (kkrInvConfig rc X) y = kkrInvState rc X (X - y) := by
  intro y; induction y with
  | zero =>
    intro _; simp only [kkrSeq_zero, Nat.sub_zero]
    exact (RiggedConfig.isAdmissibleAt_zero_iff.mp
      (by simpa using kkrInvState_isAdmissibleAt hadm X le_rfl)).symm
  | succ y ih =>
    intro hy; rw [kkrSeq_succ, ih (by omega)]
    have hcfg : kkrInvConfig rc X (y + 1) =
        (kkrInvStep (kkrInvState rc X (X - (y + 1))) (y + 1)).2 := by simp [kkrInvConfig, hy]
    have hst : kkrInvState rc X (X - y) =
        (kkrInvStep (kkrInvState rc X (X - (y + 1))) (y + 1)).1 := by
      rw [show X - y = (X - (y + 1)) + 1 by omega, kkrInvState,
        show X - (X - (y + 1)) = y + 1 by omega]
    have hadm_y1 : (kkrInvState rc X (X - (y + 1))).IsAdmissibleAt (y + 1) := by
      have h := kkrInvState_isAdmissibleAt hadm (X - (y + 1)) (by omega)
      rwa [show X - (X - (y + 1)) = y + 1 by omega] at h
    rw [hst, hcfg, kkrStep_kkrInvStep hadm_y1]

private theorem kkrInvState_kkrSeq {η : BBSConfig} (X : ℕ) :
    ∀ d, d ≤ X → kkrInvState (kkrSeq η X) X d = kkrSeq η (X - d) := by
  intro d; induction d with
  | zero => intro _; simp [kkrInvState]
  | succ d ih =>
    intro hd; simp only [kkrInvState, ih (by omega)]
    rw [show X - d = (X - (d + 1)) + 1 by omega, kkrSeq_succ,
      kkrInvStep_kkrStep (kkrSeq_isAdmissibleAt η _)]

/-- Explicit strict vacancy cutoff `rc.strictCutoff` for any rigged configuration `rc`: at every
site `X ≥ rc.strictCutoff`, `rc` is admissible at `X` and has no singular rows at `X + 1`. -/
def RiggedConfig.strictCutoff (rc : RiggedConfig) : ℕ :=
  2 * rc.shape.card +
    ((Finset.Icc 1 (rc.shape.rowLen 0)).sup fun k ↦
      ((rc.riggings k).foldr max 0).toNat) + 1

theorem RiggedConfig.strictCutoff_def (rc : RiggedConfig) :
    rc.strictCutoff =
      2 * rc.shape.card +
        ((Finset.Icc 1 (rc.shape.rowLen 0)).sup fun k ↦
          ((rc.riggings k).foldr max 0).toNat) + 1 := rfl

private theorem le_foldr_max_zero {l : List ℤ} {r : ℤ} (hr : r ∈ l) : r ≤ l.foldr max 0 := by
  induction l with
  | nil => nomatch hr
  | cons _ _ ih =>
    rw [List.mem_cons] at hr; simp only [List.foldr_cons]
    exact hr.elim (fun h ↦ h ▸ le_max_left _ _) (fun h ↦ (ih h).trans (le_max_right _ _))

private theorem zero_le_foldr_max_zero (l : List ℤ) : (0 : ℤ) ≤ l.foldr max 0 := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => simp only [List.foldr_cons]; exact ih.trans (le_max_right _ _)

/-- For `X ≥ rc.strictCutoff` and `1 ≤ k`, every rigging in `rc.riggings k` is strictly smaller
than `vacancy rc.shape k X`. -/
theorem RiggedConfig.lt_vacancy_of_strictCutoff_le (rc : RiggedConfig) {X k : ℕ}
    (hX : rc.strictCutoff ≤ X) (hk1 : 1 ≤ k) {r : ℤ} (hr : r ∈ rc.riggings k) :
    r < vacancy rc.shape k X := by
  have hkle : k ≤ rc.shape.rowLen 0 := by
    by_contra hgt
    rw [rc.riggings_eq_nil_of_rowLen_zero_lt (Nat.lt_of_not_ge hgt)] at hr; nomatch hr
  have hr_fold := le_foldr_max_zero hr
  have htonat := (Int.toNat_of_nonneg (zero_le_foldr_max_zero (rc.riggings k))).symm
  have hsup := Finset.le_sup (f := fun l ↦ ((rc.riggings l).foldr max 0).toNat)
    (Finset.mem_Icc.mpr ⟨hk1, hkle⟩)
  have hcol_le := (PaperLib.YoungDiagram.colPrefixSum_mono_right rc.shape hkle).trans
    (PaperLib.YoungDiagram.colPrefixSum_eq_card_of_rowLen_zero_le le_rfl).le
  rw [strictCutoff_def] at hX; rw [vacancy_def]; dsimp only [YoungDiagram.colPrefixSum]; omega

/-- Every rigged configuration `rc` is admissible at any cutoff `X ≥ rc.strictCutoff`. -/
theorem RiggedConfig.isAdmissibleAt_of_strictCutoff_le (rc : RiggedConfig) {X : ℕ}
    (hX : rc.strictCutoff ≤ X) : rc.IsAdmissibleAt X :=
  fun _ hk1 _ hr ↦ (rc.lt_vacancy_of_strictCutoff_le hX hk1 hr).le

/-- Inverse KKR map from `RiggedConfig` to normalized finite-ball configurations
`{η : BBSConfig // η 0 = false ∧ η.HasFiniteBalls}`. -/
def kkrInv (rc : RiggedConfig) : {η : BBSConfig // η 0 = false ∧ η.HasFiniteBalls} :=
  ⟨kkrInvConfig rc rc.strictCutoff,
    kkrInvConfig_zero rc rc.strictCutoff,
    hasFiniteBalls_kkrInvConfig rc rc.strictCutoff⟩

theorem kkrInv_def (rc : RiggedConfig) :
    kkrInv rc =
      ⟨kkrInvConfig rc rc.strictCutoff,
        kkrInvConfig_zero rc rc.strictCutoff,
        hasFiniteBalls_kkrInvConfig rc rc.strictCutoff⟩ := rfl

/-- Forward-after-inverse identity: `kkr` recovers `rc` from `kkrInv rc`. -/
theorem kkr_kkrInv (rc : RiggedConfig) :
    kkr (kkrInv rc).1 (kkrInv rc).2.2 = rc := by
  rw [kkr_eq_kkrSeq_of_forall_gt_eq_false (kkrInv rc).2.2
    (X := rc.strictCutoff) (fun _ hy ↦ kkrInvConfig_gt hy)]
  change kkrSeq (kkrInvConfig rc rc.strictCutoff) rc.strictCutoff = rc
  rw [kkrSeq_kkrInvConfig_eq_kkrInvState (rc.isAdmissibleAt_of_strictCutoff_le le_rfl)
    rc.strictCutoff le_rfl, Nat.sub_self]
  rfl

/-- Beyond `rc.strictCutoff`, `rc` has no singular rows at `Y + 1` for any `Y ≥ rc.strictCutoff`. -/
theorem RiggedConfig.minSingularLen_eq_none_of_strictCutoff_le (rc : RiggedConfig) {Y : ℕ}
    (hY : rc.strictCutoff ≤ Y) : rc.minSingularLen (Y + 1) = none := by
  rw [minSingularLen_eq_none_iff]
  intro k ⟨hk1, hlast⟩
  have hne : rc.riggings k ≠ [] := by intro h; rw [h] at hlast; simp at hlast
  rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq] at hlast
  have hlt := rc.lt_vacancy_of_strictCutoff_le (X := Y + 1) (by omega) hk1 (List.getLast_mem hne)
  omega

private theorem kkrInvState_succ_cutoff {rc : RiggedConfig} {Y : ℕ}
    (hY : rc.strictCutoff ≤ Y) :
    ∀ d, kkrInvState rc (Y + 1) (d + 1) = kkrInvState rc Y d := by
  intro d; induction d with
  | zero =>
    change (kkrInvStep rc (Y + 1)).1 = rc
    rw [kkrInvStep_of_minSingularLen_eq_none
      (rc.isAdmissibleAt_of_strictCutoff_le (by omega))
      (rc.minSingularLen_eq_none_of_strictCutoff_le hY)]
  | succ d ih =>
    change (kkrInvStep (kkrInvState rc (Y + 1) (d + 1)) (Y + 1 - (d + 1))).1 =
      (kkrInvStep (kkrInvState rc Y d) (Y - d)).1
    rw [ih, Nat.succ_sub_succ]

private theorem kkrInvConfig_succ_cutoff {rc : RiggedConfig} {Y : ℕ}
    (hY : rc.strictCutoff ≤ Y) :
    kkrInvConfig rc (Y + 1) = kkrInvConfig rc Y := by
  funext y; dsimp only [kkrInvConfig]
  by_cases hy1 : 1 ≤ y
  · by_cases hyY : y ≤ Y
    · rw [ite_eq_left ⟨hy1, by omega⟩, ite_eq_left ⟨hy1, hyY⟩,
        show Y + 1 - y = (Y - y) + 1 by omega, kkrInvState_succ_cutoff hY (Y - y)]
    · by_cases hyY1 : y = Y + 1
      · subst hyY1
        rw [ite_eq_left ⟨by omega, le_rfl⟩, ite_eq_right (by omega), Nat.sub_self]
        change (kkrInvStep rc (Y + 1)).2 = false
        rw [kkrInvStep_of_minSingularLen_eq_none
          (rc.isAdmissibleAt_of_strictCutoff_le (by omega))
          (rc.minSingularLen_eq_none_of_strictCutoff_le hY)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Cutoff-invariance of `kkrInvConfig`: any cutoff `X ≥ rc.strictCutoff` produces the same
configuration as `rc.strictCutoff`. -/
theorem kkrInvConfig_eq_of_strictCutoff_le (rc : RiggedConfig) {X : ℕ}
    (hX : rc.strictCutoff ≤ X) :
    kkrInvConfig rc X = kkrInvConfig rc rc.strictCutoff := by
  obtain ⟨m, rfl⟩ : ∃ m, X = rc.strictCutoff + m := ⟨X - rc.strictCutoff, by omega⟩
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, kkrInvConfig_succ_cutoff (by omega), ih (by omega)]

/-- Executing `kkrInvConfig` on `kkrSeq η X` at cutoff `X` recovers `η` on `[1, X]`. -/
theorem kkrInvConfig_kkrSeq_apply {η : BBSConfig} {X y : ℕ} (hy1 : 1 ≤ y) (hyX : y ≤ X) :
    kkrInvConfig (kkrSeq η X) X y = η y := by
  dsimp only [kkrInvConfig]
  rw [ite_eq_left ⟨hy1, hyX⟩, kkrInvState_kkrSeq X (X - y) (by omega)]
  have hsub : X - (X - y) = (y - 1) + 1 := by omega
  have hy_eq : y = (y - 1) + 1 := by omega
  conv_lhs => rw [hsub]
  rw [hy_eq, Nat.add_sub_cancel, kkrSeq_succ,
    kkrInvStep_kkrStep (kkrSeq_isAdmissibleAt η (y - 1))]

/-- Inverse-after-forward identity: `kkrInv (kkr η hfin)` recovers `η` whenever `η 0 = false`. -/
theorem kkrInv_kkr {η : BBSConfig} (h0 : η 0 = false) (hfin : η.HasFiniteBalls) :
    (kkrInv (kkr η hfin)).1 = η := by
  obtain ⟨X₀, hX₀⟩ := BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp hfin
  let X := max X₀ (kkr η hfin).strictCutoff
  have hX_gt : ∀ y, X < y → η y = false := fun y hy ↦ hX₀ y (by omega)
  have hrc_eq : kkr η hfin = kkrSeq η X := kkr_eq_kkrSeq_of_forall_gt_eq_false hfin hX_gt
  change kkrInvConfig (kkr η hfin) (kkr η hfin).strictCutoff = η
  have hcut : kkrInvConfig (kkr η hfin) (kkr η hfin).strictCutoff =
      kkrInvConfig (kkr η hfin) X :=
    (kkrInvConfig_eq_of_strictCutoff_le (kkr η hfin) (le_max_right X₀ _)).symm
  rw [hcut, congrArg (fun r ↦ kkrInvConfig r X) hrc_eq]
  funext y
  rcases Nat.eq_zero_or_pos y with rfl | hypos
  · rw [kkrInvConfig_zero, h0]
  · by_cases hyX : y ≤ X
    · exact kkrInvConfig_kkrSeq_apply hypos hyX
    · rw [kkrInvConfig_gt (Nat.lt_of_not_ge hyX), hX_gt y (Nat.lt_of_not_ge hyX)]

/-- **Kerov-Kirillov-Reshetikhin bijection** `kkrEquiv` between normalized finite-ball half-line
box-ball configurations `{η : BBSConfig // η 0 = false ∧ η.HasFiniteBalls}` and rank-one rigged
configurations `RiggedConfig`. -/
noncomputable def kkrEquiv :
    {η : BBSConfig // η 0 = false ∧ η.HasFiniteBalls} ≃ RiggedConfig where
  toFun η := kkr η.1 η.2.2
  invFun := kkrInv
  left_inv η := Subtype.ext (kkrInv_kkr η.2.1 η.2.2)
  right_inv := kkr_kkrInv

@[simp, grind =]
theorem kkrEquiv_apply (η : {η : BBSConfig // η 0 = false ∧ η.HasFiniteBalls}) :
    kkrEquiv η = kkr η.1 η.2.2 := rfl

@[simp, grind =]
theorem kkrEquiv_symm_apply (rc : RiggedConfig) :
    kkrEquiv.symm rc = kkrInv rc := rfl

/-- Total cell count of `(kkr η hfin).shape` equals `η.totalBalls hfin`. -/
@[simp, grind =]
theorem card_shape_kkr {η : BBSConfig} (hfin : η.HasFiniteBalls) :
    (kkr η hfin).shape.card = η.totalBalls hfin := by
  obtain ⟨X, hX⟩ := BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mp hfin
  rw [kkr_eq_kkrSeq_of_forall_gt_eq_false hfin hX, card_shape_kkrSeq,
    BBSConfig.totalBalls_eq_sum_Icc hfin hX]

/-- Positive and negative witnesses for `IsSingularRow`, `IsFirstEntrySingular`, and
`IsAdmissibleAt` (at site `x = 1` on `kkrStep .empty 0 true`). -/
theorem exists_riggedConfig_predicate_witnesses :
    (∃ rc : RiggedConfig, rc.IsSingularRow 1 1 ∧ ¬ rc.IsSingularRow 2 1) ∧
    (∃ rc : RiggedConfig, rc.IsFirstEntrySingular 1 1 ∧ ¬ rc.IsFirstEntrySingular 2 1) ∧
    (∃ rc : RiggedConfig, rc.IsAdmissibleAt 1 ∧ ¬ rc.IsAdmissibleAt 0) := by
  let rc1 := kkrStep .empty 0 true
  have hadm0 : RiggedConfig.empty.IsAdmissibleAt 0 := RiggedConfig.isAdmissibleAt_empty 0
  have hadm1 : rc1.IsAdmissibleAt 1 := kkrStep_isAdmissibleAt hadm0 true
  have hmin1 : rc1.minSingularLen 1 = some 1 := by
    simpa [rc1] using minSingularLen_kkrStep_true hadm0
  have hsing1 : rc1.IsSingularRow 1 1 := (RiggedConfig.minSingularLen_eq_some_iff.mp hmin1).1
  have hrig1 : rc1.riggings 1 = [vacancy (RiggedConfig.empty.shape.incrementCol 0) 1 1] := by
    simpa [rc1] using kkrStep_true_riggings hadm0 1
  have hrig2 : rc1.riggings 2 = [] := by
    change (kkrStep .empty 0 true).riggings 2 = []
    rw [kkrStep_true_riggings hadm0 2]
    dsimp only
    rw [RiggedConfig.maxSingularLen_empty, ite_eq_right (by decide : 2 ≠ 0 + 1),
      ite_eq_right (by decide : ¬(1 ≤ 0 ∧ 2 = 0)), RiggedConfig.empty_riggings]
  have hnotsing2 : ¬ rc1.IsSingularRow 2 1 := by simp [RiggedConfig.isSingularRow_iff, hrig2]
  have hfirst1 : rc1.IsFirstEntrySingular 1 1 := by
    refine ⟨le_rfl, ?_⟩
    rw [hrig1, List.head?_cons]
    have hs : rc1.shape = RiggedConfig.empty.shape.incrementCol 0 := by
      change (kkrStep .empty 0 true).shape = _
      rw [kkrStep_true_shape hadm0, RiggedConfig.maxSingularLen_empty]
    rw [hs]
  have hnotfirst2 : ¬ rc1.IsFirstEntrySingular 2 1 := by
    simp [RiggedConfig.isFirstEntrySingular_iff, hrig2]
  have hnotadm0 : ¬ rc1.IsAdmissibleAt 0 := by
    rw [RiggedConfig.isAdmissibleAt_zero_iff]; intro heq
    have hr := congrArg (fun r ↦ r.riggings 1) heq; simp [hrig1] at hr
  exact ⟨⟨rc1, hsing1, hnotsing2⟩, ⟨rc1, hfirst1, hnotfirst2⟩, ⟨rc1, hadm1, hnotadm0⟩⟩


end Papers.arxiv_2301_00132
