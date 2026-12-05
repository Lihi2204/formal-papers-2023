module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.PathSplicingBatch

/-!
# Path Absorption Clean-Up and Hamiltonian Threshold Reductions (Section 5.1)

Prefix-reversal cycle closing (`cycleCloseRules`), adaptive path-absorption and cycle-closing
continuation converting `hasPathOrderGe (n - ⌊ε n⌋₊)` (`ε ∈ (0, 1 / 20]`) into `hamiltonianProp`
in `80 √ε n + 26 n^{3/4}` rounds (`exists_pathAbsorption_continuation`), and asymptotic threshold
reductions for `hamiltonianProp` under standard Lean axioms for *Power of $k$ Choices in the
Semi-Random Graph Process* by Paweł Prałat and Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `exists_pathAbsorption_continuation`: adaptive continuation strategy converting
  `hasPathOrderGe (n - ⌊ε * n⌋₊)` (`ε ∈ (0, 1 / 20]`) into `hamiltonianProp` in at most
  `80 √ε n + 26 n^{3/4}` rounds with failure probability at most `44 exp(-n^{1/4} / 16)`.
* `semiRandomTau_hamiltonianProp_le_of_hasPathOrderGe`,
  `evenSemiRandomTau_hamiltonianProp_le_of_hasPathOrderGe`,
  `semiRandomTau_hamiltonianProp_le_of_forall_pos_hasPathOrderGe`,
  `evenSemiRandomTau_hamiltonianProp_le_of_forall_pos_hasPathOrderGe`: asymptotic clean-up
  reductions from almost-spanning paths to `hamiltonianProp`.

## Source correspondence

Source file: `main.tex`:
* Section 5.1 path absorption and cycle-closing clean-up (`\label{sec:ham_upperbound}`,
  lines 645--648): `exists_pathAbsorption_continuation`,
  `semiRandomTau_hamiltonianProp_le_of_hasPathOrderGe`,
  `semiRandomTau_hamiltonianProp_le_of_forall_pos_hasPathOrderGe`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph NNReal Sym2 Topology

/-! ### Section 1: Prefix-Reversal Cycle Closing and Absorption Schedule -/

section AbsorptionSchedule

private noncomputable def chordWindow (n R_A : ℕ) [NeZero n] : WindowRule n where
  len := R_A
  act _ _ hge _ hist _ :=
    (longestPathList (semiRandomGraphOfHist (hist ∘ Fin.castLE hge)))[0]?.getD 0

private noncomputable def closeWindow (n R_A R_B : ℕ) [NeZero n] : WindowRule n where
  len := R_B
  act T_B _ _ _ hist _ :=
    if hR : R_A ≤ T_B then
      (longestPathList
        (semiRandomGraphOfHist (hist ∘ Fin.castLE (by omega : T_B - R_A ≤ _))))[n - 1]?.getD 0
    else 0

private noncomputable def cycleCloseRules (n : ℕ) [NeZero n] : List (WindowRule n) :=
  [chordWindow n (4 * qEnd n), closeWindow n (4 * qEnd n) (⌈xFourth n⌉₊ * qEnd n)]

private def chordIndices {n : ℕ} (L : List (Fin n)) (slice_A : List (Fin n × Fin n)) :
    Finset ℕ :=
  (Finset.Ico 2 (n - 1)).filter fun j ↦
    ∃ uv ∈ slice_A, L[j]? = some uv.1 ∧ L[0]? = some uv.2

private lemma chordIndices_mono {n : ℕ} (L : List (Fin n)) (s₁ s₂ : List (Fin n × Fin n))
    (hsub : ∀ uv ∈ s₁, uv ∈ s₂) : chordIndices L s₁ ⊆ chordIndices L s₂ := by
  intro j hj; simp only [chordIndices, Finset.mem_filter] at hj ⊢
  obtain ⟨hj_mem, uv, huv, h1, h2⟩ := hj; exact ⟨hj_mem, uv, hsub uv huv, h1, h2⟩

private lemma prob_cycleClose_transition {n k : ℕ} [NeZero n] [NeZero k]
    (h40 : 40 ≤ xFourth n) (t₁ : ℕ) (ws₁ : List (WindowRule n)) (S₁ : SemiRandomStrategy n k) :
    let ws := ws₁ ++ cycleCloseRules n
    let S := schedCont t₁ ws S₁
    let T_A := t₁ + totalWindowLen ws₁
    (S.historyPMF T_A).toMeasure.real
        {hist₀ | hasPathOrderGe n (semiRandomGraphOfHist hist₀)} -
      2 * Real.exp (-xFourth n / 8) ≤
      S.probGraph hamiltonianProp (t₁ + totalWindowLen ws) := by
  classical
  dsimp only
  have hx2_ge : (1600 : ℝ) ≤ xFourth n ^ 2 := by nlinarith [h40, xFourth_nonneg n]
  have hn_r : (2560000 : ℝ) ≤ (n : ℝ) := by rw [← xFourth_pow_four n]; nlinarith
  have hn : 2560000 ≤ n := by exact_mod_cast hn_r
  let q_c := qEnd n; let R_A := 4 * q_c; let R_B := ⌈xFourth n⌉₊ * q_c
  let w_A := chordWindow n R_A; let w_B := closeWindow n R_A R_B
  let T_A := t₁ + totalWindowLen ws₁
  have hqc_lo : Real.sqrt (n : ℝ) + 1 ≤ (q_c : ℝ) := by
    dsimp only [q_c]; rw [qEnd_def]; push_cast; linarith [Nat.le_ceil (Real.sqrt (n : ℝ))]
  have hqc_hi : (q_c : ℝ) ≤ Real.sqrt (n : ℝ) + 2 := by
    dsimp only [q_c]; rw [qEnd_def]; push_cast
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))]
  have hqc_lt_half : 2 * q_c + 10 ≤ n := by
    have hsq : Real.sqrt (n : ℝ) * 1600 ≤ (n : ℝ) := by
      rw [← xFourth_sq n, ← xFourth_pow_four n]; nlinarith [sq_nonneg (xFourth n)]
    have h1 : (2 * (q_c : ℝ) + 10) ≤ (n : ℝ) := by
      have : (1600 : ℝ) ≤ Real.sqrt (n : ℝ) := by rw [← xFourth_sq n]; exact hx2_ge
      linarith
    exact_mod_cast (show ((2 * q_c + 10 : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; linarith)
  let Start_A : (Fin T_A → Fin n × Fin n) → Prop :=
    fun hist₀ ↦ hasPathOrderGe n (semiRandomGraphOfHist hist₀)
  let Mid_A : (Fin (T_A + R_A) → Fin n × Fin n) → Prop := fun hist₁ ↦
    let G₀ := semiRandomGraphOfHist (hist₁ ∘ Fin.castLE (Nat.le_add_right T_A R_A))
    hasPathOrderGe n G₀ ∧
      q_c ≤ (chordIndices (longestPathList G₀) (histSlice hist₁ T_A R_A le_rfl)).card
  let Phi_A : ∀ s : ℕ, s ≤ w_A.len → (Fin (T_A + s) → Fin n × Fin n) → ℕ := fun s _ hist ↦
    let G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T_A s))
    (chordIndices (longestPathList G₀) (histSlice hist T_A s le_rfl)).card
  let GoodU_A : ∀ s : ℕ, s < w_A.len → (Fin (T_A + s) → Fin n × Fin n) → Finset (Fin n) :=
    fun s _ hist ↦
      let G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T_A s))
      let L := longestPathList G₀
      let J := chordIndices L (histSlice hist T_A s le_rfl)
      if hlen : L.length = n then
        ((Finset.Ico 2 (n - 1)).attach.filter (fun j ↦ j.1 ∉ J)).image fun j ↦
          L[j.1]'(by have := (Finset.mem_Ico.mp j.2).2; omega)
      else ∅
  have hwin_A := prob_schedWindow (k := k) t₁ ws₁ [w_B] w_A S₁
    Start_A Mid_A Phi_A GoodU_A q_c (p := 1 / 2) (ε := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ by
      dsimp only [w_A, chordWindow, R_A]
      have hsub : ((q_c - 1 : ℕ) : ℝ) ≤ (q_c : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      push_cast at hsub ⊢; linarith)
    (fun s hs hist u _ ↦ by
      dsimp only [Phi_A]; rw [snoc_comp_castLE (Nat.le_add_right T_A s), histSlice_snoc]
      exact Finset.card_le_card (chordIndices_mono _ _ _ fun _ h ↦ List.mem_append_left _ h))
    (fun s hs hist u hst _ hu ↦ by
      dsimp only [Phi_A] at hu ⊢; rw [snoc_comp_castLE (Nat.le_add_right T_A s), histSlice_snoc]
      set G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T_A s))
      set L := longestPathList G₀
      have hlenL : L.length = n := length_longestPathList_eq_n hst
      dsimp only [GoodU_A] at hu; split_ifs at hu with hcond_L
      · obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp hu
        have hj_ico := Finset.mem_Ico.mp j.2
        have hact : w_A.act T_A (T_A + s) (Nat.le_add_right T_A s) (by omega) hist
            (L[j.1]'(by omega)) = L[0]'(by omega) := by
          dsimp only [w_A, chordWindow]; rw [List.getElem?_eq_getElem (by omega)]; rfl
        rw [hact]
        have hsub : insert j.1 (chordIndices L (histSlice hist T_A s le_rfl)) ⊆
            chordIndices L (histSlice hist T_A s le_rfl ++
              [(L[j.1]'(by omega), L[0]'(by omega))]) := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp only [chordIndices, Finset.mem_filter, Finset.mem_Ico]
            exact ⟨hj_ico, (L[j.1]'(by omega), L[0]'(by omega)),
              List.mem_append_right _ (List.mem_singleton_self _),
              List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)⟩
          · exact chordIndices_mono _ _ _ (fun _ h ↦ List.mem_append_left _ h) hx'
        calc (chordIndices L (histSlice hist T_A s le_rfl)).card + 1
            = (insert j.1 (chordIndices L (histSlice hist T_A s le_rfl))).card :=
              (Finset.card_insert_of_notMem (Finset.mem_filter.mp hj_mem).2).symm
          _ ≤ _ := Finset.card_le_card hsub
      · exact (hcond_L hlenL).elim)
    (fun s hs hist hst hlt ↦ by
      dsimp only [Phi_A] at hlt
      set G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (Nat.le_add_right T_A s))
      set L := longestPathList G₀
      have hlenL : L.length = n := length_longestPathList_eq_n hst
      dsimp only [GoodU_A]; split_ifs with hcond_L
      · have hndL := nodup_longestPathList G₀
        rw [Finset.card_image_of_injOn fun j₁ _ j₂ _ heq ↦ by
          have h1 := (Finset.mem_Ico.mp j₁.2).2; have h2 := (Finset.mem_Ico.mp j₂.2).2
          exact Subtype.ext ((List.Nodup.getElem_inj_iff hndL).mp heq)]
        have hcompl : n - 3 - q_c ≤
            ((Finset.Ico 2 (n - 1)).attach.filter fun j ↦
              j.1 ∉ chordIndices L (histSlice hist T_A s le_rfl)).card := by
          have hadd := Finset.card_filter_add_card_filter_not
            (s := (Finset.Ico 2 (n - 1)).attach)
            (fun j ↦ j.1 ∈ chordIndices L (histSlice hist T_A s le_rfl))
          simp only [Finset.card_attach, Nat.card_Ico] at hadd
          have hsub_le : ((Finset.Ico 2 (n - 1)).attach.filter fun j ↦
              j.1 ∈ chordIndices L (histSlice hist T_A s le_rfl)).card ≤
              (chordIndices L (histSlice hist T_A s le_rfl)).card := by
            rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
            refine Finset.card_le_card fun x hx ↦ ?_
            obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx; exact (Finset.mem_filter.mp hj).2
          omega
        have hnat : n ≤ 2 * (n - 3 - q_c) := by omega
        have hreal : (n : ℝ) ≤ 2 * (((Finset.Ico 2 (n - 1)).attach.filter fun j ↦
            j.1 ∉ chordIndices L (histSlice hist T_A s le_rfl)).card : ℝ) := by
          exact_mod_cast hnat.trans (Nat.mul_le_mul_left 2 hcompl)
        linarith
      · exact (hcond_L hlenL).elim)
    (fun hist₁ hst hphi ↦ ⟨hst, hphi⟩)
  let T_B := t₁ + totalWindowLen (ws₁ ++ [w_A])
  have hT_B_eq : T_B = T_A + R_A := by dsimp only [T_B, T_A, w_A, chordWindow]; simp [Nat.add_assoc]
  let p_B : ℝ := (q_c : ℝ) / (n : ℝ); let ε_B : ℝ := p_B / 2
  have hp_B_pos : 0 < p_B := by
    have : (0 : ℝ) < (q_c : ℝ) := by dsimp only [q_c]; rw [qEnd_def]; positivity
    dsimp only [p_B]; positivity
  have hp_B_le : p_B ≤ 1 := by
    dsimp only [p_B]; rw [div_le_one (Nat.cast_pos.mpr (NeZero.pos n))]
    exact_mod_cast (by omega : q_c ≤ n)
  let Mid_B : (Fin T_B → Fin n × Fin n) → Prop := fun hist₁ ↦ Mid_A (hist₁ ∘ Fin.castLE hT_B_eq.ge)
  let Finish_B : (Fin (T_B + w_B.len) → Fin n × Fin n) → Prop :=
    fun hist₂ ↦ hamiltonianProp (semiRandomGraphOfHist hist₂)
  let hasClose (L : List (Fin n)) (sA sB : List (Fin n × Fin n)) : Prop :=
    ∃ j ∈ chordIndices L sA, ∃ uv ∈ sB, L[j - 1]? = some uv.1 ∧ L[n - 1]? = some uv.2
  let Phi_B : ∀ s : ℕ, s ≤ w_B.len → (Fin (T_B + s) → Fin n × Fin n) → ℕ := fun s _ hist ↦
    let G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (by omega : T_A ≤ T_B + s))
    if hasClose (longestPathList G₀) (histSlice hist T_A R_A (by omega))
      (histSlice hist T_B s le_rfl) then 1 else 0
  let GoodU_B : ∀ s : ℕ, s < w_B.len → (Fin (T_B + s) → Fin n × Fin n) → Finset (Fin n) :=
    fun s _ hist ↦
      let G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (by omega : T_A ≤ T_B + s))
      let L := longestPathList G₀
      let J := chordIndices L (histSlice hist T_A R_A (by omega))
      if hlen : L.length = n then
        J.attach.image fun j ↦
          L[j.1 - 1]'(by have := Finset.mem_Ico.mp (Finset.mem_filter.mp j.2).1; omega)
      else ∅
  have hwin_B := prob_schedWindow (k := k) t₁ (ws₁ ++ [w_A]) [] w_B S₁
    Mid_B Finish_B Phi_B GoodU_B 1 (p := p_B) (ε := ε_B) hp_B_pos hp_B_le
    (by dsimp only [ε_B]; positivity)
    (fun _ ↦ by
      simp only [Nat.sub_self, Nat.cast_zero]
      exact mul_nonneg (by dsimp only [ε_B]; linarith) (Nat.cast_nonneg _))
    (fun s hs hist u _ ↦ by
      dsimp only [Phi_B]; rw [snoc_comp_castLE (by omega : T_A ≤ T_B + s),
        histSlice_snoc_prefix (by omega : T_A + R_A ≤ T_B + s), histSlice_snoc]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; obtain ⟨j, hj, uv, huv, e1, e2⟩ := h1
        exact ⟨j, hj, uv, List.mem_append_left _ huv, e1, e2⟩
      · exact zero_le_one
      · exact le_rfl)
    (fun s hs hist u hst hlt hu ↦ by
      dsimp only [Phi_B] at hlt ⊢; rw [snoc_comp_castLE (by omega : T_A ≤ T_B + s),
        histSlice_snoc_prefix (by omega : T_A + R_A ≤ T_B + s), histSlice_snoc]
      dsimp only [Mid_B, Mid_A] at hst
      have hst_c : ((hist ∘ Fin.castLE (Nat.le_add_right T_B s)) ∘ Fin.castLE hT_B_eq.ge) ∘
          Fin.castLE (Nat.le_add_right T_A R_A) =
          hist ∘ Fin.castLE (by omega : T_A ≤ T_B + s) := rfl
      rw [hst_c] at hst
      set G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (by omega : T_A ≤ T_B + s))
      set L := longestPathList G₀
      have hlenL : L.length = n := length_longestPathList_eq_n hst.1
      dsimp only [GoodU_B] at hu; split_ifs at hu with hcond_L
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        have hj_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp j.2).1
        have hact : w_B.act T_B (T_B + s) (Nat.le_add_right T_B s) (by omega) hist
            (L[j.1 - 1]'(by omega)) = L[n - 1]'(by omega) := by
          dsimp only [w_B, closeWindow]
          split_ifs with hR
          · have hsub_T : T_B - R_A = T_A := by omega
            have hcast_G : semiRandomGraphOfHist
                (hist ∘ Fin.castLE (by omega : T_B - R_A ≤ T_B + s)) = G₀ := by
              have haux : ∀ {a : ℕ} (ha : a = T_A) (hle : a ≤ T_B + s),
                  semiRandomGraphOfHist (hist ∘ Fin.castLE hle) = G₀ := by
                intro a ha _; subst ha; rfl
              exact haux hsub_T _
            rw [hcast_G]; change L[n - 1]?.getD 0 = _; rw [List.getElem?_eq_getElem (by omega)]; rfl
          · exact (hR (by omega : R_A ≤ T_B)).elim
        rw [hact]
        have hcl_new : hasClose L (histSlice hist T_A R_A (by omega))
            (histSlice hist T_B s le_rfl ++ [(L[j.1 - 1]'(by omega), L[n - 1]'(by omega))]) :=
          ⟨j.1, j.2, (L[j.1 - 1]'(by omega), L[n - 1]'(by omega)),
            List.mem_append_right _ (List.mem_singleton_self _),
            List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hcl_new).elim]
        split_ifs at hlt ⊢ with h0 <;> omega
      · exact (hcond_L hlenL).elim)
    (fun s hs hist hst _ ↦ by
      dsimp only [Mid_B, Mid_A] at hst
      have hst_c : ((hist ∘ Fin.castLE (Nat.le_add_right T_B s)) ∘ Fin.castLE hT_B_eq.ge) ∘
          Fin.castLE (Nat.le_add_right T_A R_A) =
          hist ∘ Fin.castLE (by omega : T_A ≤ T_B + s) := rfl
      have hsl : histSlice ((hist ∘ Fin.castLE (Nat.le_add_right T_B s)) ∘ Fin.castLE hT_B_eq.ge)
          T_A R_A le_rfl = histSlice hist T_A R_A (by omega) := by
        rw [histSlice_castLE, histSlice_castLE]
      rw [hst_c, hsl] at hst
      set G₀ := semiRandomGraphOfHist (hist ∘ Fin.castLE (by omega : T_A ≤ T_B + s))
      set L := longestPathList G₀
      have hlenL : L.length = n := length_longestPathList_eq_n hst.1
      dsimp only [GoodU_B]; split_ifs with hcond_L
      · have hndL := nodup_longestPathList G₀
        rw [Finset.card_image_of_injOn fun j₁ _ j₂ _ heq ↦ by
          have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp j₁.2).1
          have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp j₂.2).1
          have := (List.Nodup.getElem_inj_iff hndL).mp heq; exact Subtype.ext (by omega)]
        dsimp only [p_B]
        rw [Finset.card_attach, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
        exact_mod_cast hst.2
      · exact (hcond_L hlenL).elim)
    (fun hist₂ hst hphi ↦ by
      dsimp only [Phi_B] at hphi; split_ifs at hphi with hcl
      · obtain ⟨j, hj, uv₂, huv₂, hu2_1, hu2_2⟩ := hcl
        simp only [chordIndices, Finset.mem_filter, Finset.mem_Ico] at hj
        obtain ⟨hj_ico, uv₁, huv₁, hu1_1, hu1_2⟩ := hj
        let hist_B := hist₂ ∘ Fin.castLE (Nat.le_add_right T_B w_B.len)
        let hist_A := hist₂ ∘ Fin.castLE (by omega : T_A ≤ T_B + w_B.len)
        let G_B := semiRandomGraphOfHist hist_B; let G_A := semiRandomGraphOfHist hist_A
        let L := longestPathList G_A
        dsimp only [Mid_B, Mid_A] at hst
        have hst_c : (hist_B ∘ Fin.castLE hT_B_eq.ge) ∘ Fin.castLE (Nat.le_add_right T_A R_A) =
            hist_A := rfl
        rw [hst_c] at hst
        have hlenL : L.length = n := length_longestPathList_eq_n hst.1
        change L[j]? = some uv₁.1 at hu1_1; change L[0]? = some uv₁.2 at hu1_2
        change L[j - 1]? = some uv₂.1 at hu2_1; change L[n - 1]? = some uv₂.2 at hu2_2
        obtain ⟨e₁, _, he₁_lt, he₁⟩ := exists_isLink_of_mem_histSlice huv₁
        obtain ⟨e₂, he₂_ge, _, he₂⟩ := exists_isLink_of_mem_histSlice huv₂
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hu1_1 hu1_2 hu2_1 hu2_2
        rw [← hu1_1, ← hu1_2] at he₁; rw [← hu2_1, ← hu2_2] at he₂
        have he₂_not : e₂ ∉ E(G_B) := by
          intro he_mem; rw [edgeSet_semiRandomGraphOfHist] at he_mem
          simp only [Set.mem_ofPred_eq] at he_mem; omega
        exact hamiltonianProp_of_prefixReversal
          (semiRandomGraphOfHist_castLE_isSpanningSubgraph (Nat.le_add_right T_B w_B.len) hist₂)
          (vertexSet_semiRandomGraphOfHist hist₂)
          ((isPathList_longestPathList G_A).mono
            (semiRandomGraphOfHist_castLE_isSpanningSubgraph (by omega : T_A ≤ T_B) hist_B).le)
          hlenL (by omega) (by omega) (by omega) he₂_not he₁.symm he₂
      · omega)
  have hws_eq1 : ws₁ ++ w_A :: [w_B] = ws₁ ++ cycleCloseRules n := by
    simp [cycleCloseRules, w_A, w_B, R_A, R_B, q_c]
  have hws_eq2 : (ws₁ ++ [w_A]) ++ w_B :: [] = ws₁ ++ cycleCloseRules n := by
    simp [cycleCloseRules, w_A, w_B, R_A, R_B, q_c]
  rw [hws_eq1] at hwin_A; rw [hws_eq2] at hwin_B
  have hexp_A : Real.exp (-(w_A.len : ℝ) * (1 / 4 : ℝ) ^ 2 / (2 * (1 / 2 : ℝ))) ≤
      Real.exp (-xFourth n / 8) := by
    refine Real.exp_le_exp.mpr ?_; dsimp only [w_A, chordWindow, R_A]
    have h1 : xFourth n ≤ (q_c : ℝ) := by
      have : Real.sqrt (n : ℝ) = xFourth n ^ 2 := (xFourth_sq n).symm
      nlinarith [xFourth_nonneg n, hqc_lo]
    push_cast
    have : -(4 * (q_c : ℝ)) * (1 / 4 : ℝ) ^ 2 / (2 * (1 / 2 : ℝ)) = -(q_c : ℝ) / 4 := by ring
    linarith
  have hexp_B : Real.exp (-(w_B.len : ℝ) * ε_B ^ 2 / (2 * p_B)) ≤
      Real.exp (-xFourth n / 8) := by
    refine Real.exp_le_exp.mpr ?_
    have heq : -(w_B.len : ℝ) * ε_B ^ 2 / (2 * p_B) =
        -((w_B.len : ℝ) * (q_c : ℝ)) / (8 * (n : ℝ)) := by
      dsimp only [ε_B, p_B]; have hp_ne : p_B ≠ 0 := hp_B_pos.ne'
      field_simp [hp_ne, Nat.cast_ne_zero.mpr (NeZero.ne n)]; ring
    rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
    dsimp only [w_B, closeWindow, R_B]
    have h1 : xFourth n ≤ (⌈xFourth n⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (n : ℝ) ≤ (q_c : ℝ) ^ 2 := by
      have : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      nlinarith [Real.sqrt_nonneg (n : ℝ), hqc_lo]
    push_cast; nlinarith [xFourth_nonneg n]
  let S := schedCont t₁ (ws₁ ++ cycleCloseRules n) S₁
  have hmid_eq : (S.historyPMF T_B).toMeasure.real {hist₁ | Mid_B hist₁} =
      (S.historyPMF (T_A + w_A.len)).toMeasure.real {hist₁ | Mid_A hist₁} :=
    historyPMF_measureReal_preimage_castLE (le_of_eq hT_B_eq.symm) S {hist₁ | Mid_A hist₁}
  have hfin_eq : T_B + w_B.len = t₁ + totalWindowLen (ws₁ ++ cycleCloseRules n) := by
    dsimp only [T_B, T_A, w_A, w_B, cycleCloseRules, chordWindow, closeWindow, R_A, R_B, q_c]
    simp; omega
  have hfin_prob : (S.historyPMF (T_B + w_B.len)).toMeasure.real {hist | Finish_B hist} =
      S.probGraph hamiltonianProp (t₁ + totalWindowLen (ws₁ ++ cycleCloseRules n)) := by
    rw [SemiRandomStrategy.probGraph_def]
    have haux : ∀ {a b : ℕ} (h : a = b),
        (S.historyPMF a).toMeasure.real {hist | hamiltonianProp (semiRandomGraphOfHist hist)} =
        (S.historyPMF b).toMeasure.real {hist | hamiltonianProp (semiRandomGraphOfHist hist)} :=
      fun h ↦ by subst h; rfl
    exact haux hfin_eq
  change (S.historyPMF (t₁ + totalWindowLen ws₁)).toMeasure.real {hist₀ | Start_A hist₀} -
      Real.exp (-(w_A.len : ℝ) * (1 / 4 : ℝ) ^ 2 / (2 * (1 / 2 : ℝ))) ≤
    (S.historyPMF (T_A + w_A.len)).toMeasure.real {hist | Mid_A hist} at hwin_A
  change (S.historyPMF T_B).toMeasure.real {hist₀ | Mid_B hist₀} -
      Real.exp (-(w_B.len : ℝ) * ε_B ^ 2 / (2 * p_B)) ≤
    (S.historyPMF (T_B + w_B.len)).toMeasure.real {hist | Finish_B hist} at hwin_B
  rw [hmid_eq, hfin_prob] at hwin_B; linarith

/-- **Adaptive Path Absorption and Cycle-Closing Continuation**: for every `ε ∈ (0, 1 / 20]` and
`n, k ≥ 1`, there exists an explicit continuation duration `R ≤ 80 √ε n + 26 n^{3/4}` such that
any `t₁`-round `k`-strategy `S₁` extends to a `k`-strategy `S` achieving `hamiltonianProp` at
round `t₁ + R` with probability at least
`S₁.probGraph (hasPathOrderGe (n - ⌊ε n⌋₊)) t₁ - 44 exp(-n^{1/4} / 16)`. -/
theorem exists_pathAbsorption_continuation {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20)
    (n k : ℕ) [NeZero n] [NeZero k] :
    ∃ R : ℕ, (R : ℝ) ≤ 80 * Real.sqrt ε * (n : ℝ) + 26 * xFourth n ^ 3 ∧
      ∀ (t₁ : ℕ) (S₁ : SemiRandomStrategy n k), ∃ S : SemiRandomStrategy n k,
        S₁.probGraph (hasPathOrderGe (n - ⌊ε * (n : ℝ)⌋₊)) t₁ -
            44 * Real.exp (-xFourth n / 16) ≤
          S.probGraph hamiltonianProp (t₁ + R) := by
  by_cases h40 : 40 ≤ xFourth n
  · have hx2_ge : (1600 : ℝ) ≤ xFourth n ^ 2 := by nlinarith [h40, xFourth_nonneg n]
    have hn_r : (2560000 : ℝ) ≤ (n : ℝ) := by rw [← xFourth_pow_four n]; nlinarith
    have hn : 2560000 ≤ n := by exact_mod_cast hn_r
    let u₀ := ⌊ε * (n : ℝ)⌋₊; let fuel := ⌈xFourth n⌉₊ + 10
    let ws := dyadicSchedule n fuel u₀ ++
      spliceBatchRules n (rFour n) 0 (qEnd n) ++ cycleCloseRules n
    have hu₀_le : u₀ ≤ n / 20 := by
      have hreal : (u₀ : ℝ) ≤ (n : ℝ) / 20 :=
        (Nat.floor_le (by positivity)).trans (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
      have hnat : 20 * u₀ ≤ n := by exact_mod_cast (show ((20 * u₀ : ℕ) : ℝ) ≤ (n : ℝ) by
        push_cast; linarith)
      omega
    obtain ⟨hfinU, hlen_dyad, hprob_dyad⟩ :=
      dyadicSchedule_bounds (k := k) (by omega) fuel u₀ hu₀_le
    have hfinU_le : finalU n fuel u₀ ≤ rFour n :=
      hfinU (hu₀_le.trans ((Nat.div_le_self n 20).trans (nat_le_two_pow_ceil_xFourth n)))
    have hr4_hi : (rFour n : ℝ) ≤ xFourth n + 3 := by
      rw [rFour_def]; push_cast; linarith [Nat.ceil_lt_add_one (xFourth_nonneg n)]
    have hqe_hi : (qEnd n : ℝ) ≤ xFourth n ^ 2 + 2 := by
      rw [qEnd_def]; push_cast
      linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ)), xFourth_sq n]
    have hend_u : rFour n ≤ n / 20 := by
      have hnat : 20 * rFour n ≤ n := by
        have hx2 : 40 * xFourth n ≤ xFourth n ^ 2 := by nlinarith [xFourth_nonneg n]
        have hx3 : 40 * (xFourth n ^ 2) ≤ xFourth n ^ 3 := by
          nlinarith [sq_nonneg (xFourth n)]
        have hx4 : 40 * (xFourth n ^ 3) ≤ xFourth n ^ 4 := by
          nlinarith [pow_nonneg (xFourth_nonneg n) 3]
        exact_mod_cast (show ((20 * rFour n : ℕ) : ℝ) ≤ (n : ℝ) by
          rw [← xFourth_pow_four n]; push_cast; linarith)
      omega
    have hend_uq : rFour n * qEnd n ≤ n / 8 := by
      have hnat : 8 * (rFour n * qEnd n) ≤ n := by
        have hx3 : 0 ≤ xFourth n ^ 3 := pow_nonneg (xFourth_nonneg n) 3
        have h1 : (rFour n : ℝ) * (qEnd n : ℝ) ≤ (xFourth n + 3) * (xFourth n ^ 2 + 2) :=
          mul_le_mul hr4_hi hqe_hi (Nat.cast_nonneg _) (by positivity)
        have h2 : 8 * ((xFourth n + 3) * (xFourth n ^ 2 + 2)) ≤ xFourth n ^ 4 := by
          have : 40 * (xFourth n ^ 3) ≤ xFourth n ^ 4 := by nlinarith
          have : 40 * (xFourth n ^ 2) ≤ xFourth n ^ 3 := by nlinarith [sq_nonneg (xFourth n)]
          nlinarith [xFourth_nonneg n]
        exact_mod_cast (show ((8 * (rFour n * qEnd n) : ℕ) : ℝ) ≤ (n : ℝ) by
          rw [← xFourth_pow_four n]; push_cast; linarith)
      omega
    refine ⟨totalWindowLen ws, ?_, fun t₁ S₁ ↦ ⟨schedCont t₁ ws S₁, ?_⟩⟩
    · dsimp only [ws]; rw [totalWindowLen_append, totalWindowLen_append, Nat.cast_add, Nat.cast_add]
      have hdyad_bound : (totalWindowLen (dyadicSchedule n fuel u₀) : ℝ) ≤
          80 * Real.sqrt ε * (n : ℝ) + xFourth n ^ 3 := by
        have h1 : Real.sqrt ((u₀ : ℝ) * (n : ℝ)) ≤ Real.sqrt ε * (n : ℝ) := by
          calc Real.sqrt ((u₀ : ℝ) * (n : ℝ))
              ≤ Real.sqrt (ε * (n : ℝ) * (n : ℝ)) := Real.sqrt_le_sqrt
                (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg n))
            _ = Real.sqrt (ε * (n : ℝ) ^ 2) := by ring_nf
            _ = Real.sqrt ε * (n : ℝ) := by
                rw [Real.sqrt_mul hε0.le, Real.sqrt_sq (Nat.cast_nonneg n)]
        have hfuel_r : (fuel : ℝ) ≤ xFourth n ^ 3 := by
          dsimp only [fuel]; push_cast
          nlinarith [Nat.ceil_lt_add_one (xFourth_nonneg n), xFourth_nonneg n]
        linarith
      have hend_bound : (totalWindowLen (spliceBatchRules n (rFour n) 0 (qEnd n)) : ℝ) ≤
          22 * xFourth n ^ 3 := by
        rw [totalWindowLen_spliceBatchRules]
        have hdiv_le : ((rFour n - 0) * n) / ((0 + 1) * qEnd n) ≤ rFour n * qEnd n := by
          simp only [Nat.sub_zero, zero_add, one_mul]; refine Nat.div_le_of_le_mul ?_
          have hsq : n ≤ qEnd n ^ 2 := by
            have h1 : Real.sqrt (n : ℝ) ≤ (qEnd n : ℝ) := by
              rw [qEnd_def]; push_cast; linarith [Nat.le_ceil (Real.sqrt (n : ℝ))]
            have hreal : (n : ℝ) ≤ ((qEnd n : ℕ) : ℝ) ^ 2 := by
              calc (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
                _ ≤ ((qEnd n : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
            exact_mod_cast hreal
          calc rFour n * n ≤ rFour n * qEnd n ^ 2 := Nat.mul_le_mul_left _ hsq
            _ = qEnd n * (rFour n * qEnd n) := by ring
        have hnat1 : 16 * rFour n * qEnd n +
            (((rFour n - 0) * n) / ((0 + 1) * qEnd n) + 1) ≤ 17 * rFour n * qEnd n + 1 := by
          calc 16 * rFour n * qEnd n + (((rFour n - 0) * n) / ((0 + 1) * qEnd n) + 1)
              ≤ 16 * rFour n * qEnd n + (rFour n * qEnd n + 1) := by gcongr
            _ = 17 * rFour n * qEnd n + 1 := by ring
        have h1 : ((16 * rFour n * qEnd n +
            (((rFour n - 0) * n) / ((0 + 1) * qEnd n) + 1) : ℕ) : ℝ) ≤
            ((17 * rFour n * qEnd n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat1
        have hprod_le : (rFour n : ℝ) * (qEnd n : ℝ) ≤ (xFourth n + 3) * (xFourth n ^ 2 + 2) :=
          mul_le_mul hr4_hi hqe_hi (Nat.cast_nonneg _) (by positivity)
        have hx3_bd : 17 * ((xFourth n + 3) * (xFourth n ^ 2 + 2)) + 1 ≤ 22 * xFourth n ^ 3 := by
          have : 40 * (xFourth n ^ 2) ≤ xFourth n ^ 3 := by nlinarith [sq_nonneg (xFourth n)]
          nlinarith [xFourth_nonneg n]
        push_cast at h1 ⊢; linarith
      have hcyc_bound : (totalWindowLen (cycleCloseRules n) : ℝ) ≤ 3 * xFourth n ^ 3 := by
        dsimp only [cycleCloseRules, chordWindow, closeWindow]
        simp only [totalWindowLen_cons, totalWindowLen_nil, add_zero, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat]
        have hceil_le : (⌈xFourth n⌉₊ : ℝ) ≤ xFourth n + 1 :=
          (Nat.ceil_lt_add_one (xFourth_nonneg n)).le
        have hprod_c : (⌈xFourth n⌉₊ : ℝ) * (qEnd n : ℝ) ≤ (xFourth n + 1) * (xFourth n ^ 2 + 2) :=
          mul_le_mul hceil_le hqe_hi (Nat.cast_nonneg _) (by positivity)
        have : 40 * (xFourth n ^ 2) ≤ xFourth n ^ 3 := by nlinarith [sq_nonneg (xFourth n)]
        nlinarith [xFourth_nonneg n]
      linarith
    · let S := schedCont t₁ ws S₁
      have hp1 := hprob_dyad t₁ [] (spliceBatchRules n (rFour n) 0 (qEnd n) ++ cycleCloseRules n) S₁
      dsimp only at hp1
      simp only [List.nil_append] at hp1
      rw [← List.append_assoc] at hp1
      have hp2 := prob_spliceBatch_transition (k := k) (u_max := rFour n) (u_rem := 0)
        (q := qEnd n) (by rw [qEnd_def]; omega) (by rw [rFour_def]; omega)
        hend_u hend_uq (by omega) t₁ (dyadicSchedule n fuel u₀) (cycleCloseRules n) S₁
      have hp3 := prob_cycleClose_transition (k := k) h40 t₁
        (dyadicSchedule n fuel u₀ ++ spliceBatchRules n (rFour n) 0 (qEnd n)) S₁
      dsimp only at hp2 hp3
      have hmono_end :
          (S.historyPMF (t₁ + totalWindowLen (dyadicSchedule n fuel u₀))).toMeasure.real
              {hist | hasPathOrderGe (n - finalU n fuel u₀) (semiRandomGraphOfHist hist)} ≤
            (S.historyPMF (t₁ + totalWindowLen (dyadicSchedule n fuel u₀))).toMeasure.real
              {hist | hasPathOrderGe (n - rFour n) (semiRandomGraphOfHist hist)} :=
        measureReal_mono (fun _ h ↦ hasPathOrderGe_anti_order (by omega) h) (measure_ne_top _ _)
      have hstart_eq :
          (S.historyPMF (t₁ + totalWindowLen ([] : List (WindowRule n)))).toMeasure.real
              {hist₀ | hasPathOrderGe (n - u₀) (semiRandomGraphOfHist hist₀)} =
            S₁.probGraph (hasPathOrderGe (n - u₀)) t₁ := by
        rw [historyPMF_measureReal_eq_of_eq S (hasPathOrderGe (n - u₀))
          (by simp : t₁ + totalWindowLen ([] : List (WindowRule n)) = t₁),
          SemiRandomStrategy.probGraph_def]
        dsimp only [S]; rw [historyPMF_schedCont_self]
      have hexp_end : 2 * Real.exp (-(rFour n : ℝ) / 4) ≤
          2 * Real.exp (-xFourth n / 8) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have h1 : xFourth n ≤ (rFour n : ℝ) := by
          rw [rFour_def]; push_cast; linarith [Nat.le_ceil (xFourth n)]
        linarith
      have hsum_err : ((fuel : ℝ) + 2) * (2 * Real.exp (-xFourth n / 8)) ≤
          44 * Real.exp (-xFourth n / 16) := by
        set z : ℝ := xFourth n / 16
        have hz_nn : 0 ≤ z := by dsimp only [z]; positivity
        have hexp_z := Real.add_one_le_exp z
        have hfuel_z : (fuel : ℝ) + 2 ≤ 22 * Real.exp z := by
          have : (fuel : ℝ) + 2 ≤ 16 * z + 13 := by
            dsimp only [fuel, z]; push_cast; linarith [Nat.ceil_lt_add_one (xFourth_nonneg n)]
          linarith
        have hsplit : Real.exp (-xFourth n / 8) = Real.exp (-z) * Real.exp (-z) := by
          rw [← Real.exp_add]; congr 1; dsimp only [z]; ring
        have hmul1 : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
        calc ((fuel : ℝ) + 2) * (2 * Real.exp (-xFourth n / 8))
            = 2 * (((fuel : ℝ) + 2) * Real.exp (-z)) * Real.exp (-z) := by rw [hsplit]; ring
          _ ≤ 2 * ((22 * Real.exp z) * Real.exp (-z)) * Real.exp (-z) := by gcongr
          _ = 44 * Real.exp (-xFourth n / 16) := by
              rw [mul_assoc 22, hmul1]; dsimp only [z]; ring_nf
      have hT3_eq : t₁ + totalWindowLen (dyadicSchedule n fuel u₀ ++
          spliceBatchRules n (rFour n) 0 (qEnd n)) =
          t₁ + totalWindowLen (dyadicSchedule n fuel u₀) +
            totalWindowLen (spliceBatchRules n (rFour n) 0 (qEnd n)) := by
        rw [totalWindowLen_append, Nat.add_assoc]
      rw [hT3_eq] at hp3; simp only [Nat.sub_zero] at hp2
      dsimp only [S, ws] at hmono_end hstart_eq ⊢
      rw [hstart_eq] at hp1
      linarith
  · push Not at h40
    refine ⟨0, ?_, fun t₁ S₁ ↦ ⟨S₁, ?_⟩⟩
    · simp only [Nat.cast_zero]
      have : 0 ≤ xFourth n ^ 3 := pow_nonneg (xFourth_nonneg n) 3; positivity
    · simp only [add_zero]
      have hprob_le : S₁.probGraph (hasPathOrderGe (n - ⌊ε * (n : ℝ)⌋₊)) t₁ ≤ 1 :=
        S₁.probGraph_le_one _ _
      have hexp_ge : 1 ≤ 44 * Real.exp (-xFourth n / 16) := by
        have h2 : Real.exp (-5 / 2) ≤ Real.exp (-xFourth n / 16) :=
          Real.exp_le_exp.mpr (by linarith)
        have he_half : Real.exp (1 / 2) ≤ 2 := by
          have hneg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
            have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
          have hmul : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2)]
        have hinv : Real.exp (5 / 2) ≤ 32 := by
          calc Real.exp (5 / 2) = Real.exp (1 / 2) ^ 5 := by
                rw [← Real.exp_nat_mul]; congr 1; norm_num
            _ ≤ 2 ^ 5 := pow_le_pow_left₀ (Real.exp_pos _).le he_half 5
            _ = 32 := by norm_num
        have h3 : (1 / 44 : ℝ) ≤ Real.exp (-5 / 2) := by
          rw [show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by ring, Real.exp_neg, inv_eq_one_div,
            le_div_iff₀ (Real.exp_pos _)]; linarith
        linarith
      linarith [S₁.probGraph_nonneg hamiltonianProp t₁]

end AbsorptionSchedule

/-! ### Section 2: Asymptotic Threshold Reductions to Hamiltonian Cycles -/

section AsymptoticReductions

private lemma limsup_add_const_le_of_le {u : ℕ → ℝ≥0∞} {a b : ℝ≥0∞}
    (hu : Filter.limsup u Filter.atTop ≤ a) :
    Filter.limsup (fun n ↦ u n + b) Filter.atTop ≤ a + b := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c ⊤ with rfl | _
  · exact le_top
  have hbc : b ≤ c := le_trans le_add_self hc.le
  have hcb : a < c - b := by
    by_contra! h
    have hle : c ≤ a + b := by
      rw [← add_tsub_cancel_of_le hbc, add_comm a b]
      exact add_le_add_right h b
    exact absurd hc (not_lt_of_ge hle)
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_lt_of_limsup_lt (hu.trans_lt hcb)] with n hn
  rw [← add_tsub_cancel_of_le hbc, add_comm (u n) b]
  exact add_le_add_right hn.le b

private lemma tendsto_xFourth_atTop : Tendsto xFourth Filter.atTop Filter.atTop := by
  have h := (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop
  exact h.congr fun n ↦ (xFourth_def n).symm

private lemma tendsto_pathAbsorption_sublinear :
    Tendsto (fun n : ℕ ↦ 26 * xFourth n ^ 3 / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hdom : Tendsto (fun n : ℕ ↦ 26 * (xFourth n)⁻¹) Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_xFourth_atTop).const_mul 26
  refine hdom.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h4 : xFourth n ^ 4 = (n : ℝ) := xFourth_pow_four n
  have hx0 : xFourth n ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at h4
    exact absurd h4.symm (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  rw [← h4]; field_simp [hx0]

private lemma tendsto_pathAbsorption_err :
    Tendsto (fun n : ℕ ↦ 44 * Real.exp (-xFourth n / 16)) Filter.atTop (nhds 0) := by
  have hlin : Tendsto (fun n : ℕ ↦ xFourth n / 16) Filter.atTop Filter.atTop :=
    tendsto_xFourth_atTop.atTop_div_const (by norm_num)
  have hcomp := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul 44
  simpa only [Function.comp_apply, mul_zero, ← neg_div] using hcomp

/-- **Hamiltonian Clean-Up Reduction (All Orders)**: if for `0 < ε ≤ 1 / 20` and every
`q ∈ (0, 1)` eventually some `k`-strategy reaches a path of order at least `n - ⌊ε n⌋₊` by round
`t₁ n` with `limsup (t₁ n / n) ≤ ENNReal.ofReal c` (`0 ≤ c`), then
`semiRandomTau hamiltonianProp k ≤ ENNReal.ofReal (c + 80 * √ε)`. -/
theorem semiRandomTau_hamiltonianProp_le_of_hasPathOrderGe {k : ℕ} (hk : 1 ≤ k)
    {c ε : ℝ} (hc : 0 ≤ c) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20) {t₁ : ℕ → ℕ}
    (ht₁ : Filter.limsup (fun n : ℕ ↦ (t₁ n : ℝ≥0∞) / (n : ℝ≥0∞)) Filter.atTop ≤ ENNReal.ofReal c)
    (hS₁ : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in Filter.atTop,
      ∀ [NeZero n], ∃ S : SemiRandomStrategy n k,
        q ≤ S.probGraph (hasPathOrderGe (n - ⌊ε * (n : ℝ)⌋₊)) (t₁ n)) :
    semiRandomTau hamiltonianProp k ≤ ENNReal.ofReal (c + 80 * Real.sqrt ε) := by
  let _ : NeZero k := ⟨by omega⟩
  have hfor_delta : ∀ δ : ℝ, 0 < δ →
      semiRandomTau hamiltonianProp k ≤ ENNReal.ofReal (c + 80 * Real.sqrt ε + δ) := by
    intro δ hδ
    let R_fn : ℕ → ℕ := fun n ↦
      if h : 0 < n then
        let _ : NeZero n := ⟨Nat.ne_of_gt h⟩
        (exists_pathAbsorption_continuation hε0 hε1 n k).choose
      else 0
    let t_tot : ℕ → ℕ := fun n ↦ t₁ n + R_fn n
    refine semiRandomTau_le_of_eventually_exists isMonotoneGraphProp_hamiltonianProp
      (t := t_tot) ?_ ?_
    · have hlim_extra : ∀ᶠ n : ℕ in Filter.atTop,
          (t_tot n : ℝ≥0∞) / (n : ℝ≥0∞) ≤
            (t₁ n : ℝ≥0∞) / (n : ℝ≥0∞) + ENNReal.ofReal (80 * Real.sqrt ε + δ) := by
        filter_upwards [eventually_gt_atTop 0,
          tendsto_pathAbsorption_sublinear.eventually (Iio_mem_nhds hδ)] with n hn hextra
        let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
        have hR_spec := (exists_pathAbsorption_continuation hε0 hε1 n k).choose_spec
        have hR_le : (R_fn n : ℝ) ≤ (80 * Real.sqrt ε + δ) * (n : ℝ) := by
          have hR_eq : R_fn n = (exists_pathAbsorption_continuation hε0 hε1 n k).choose := by
            simp [R_fn, hn]
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hextra_mul := (div_lt_iff₀ hn_pos).mp hextra
          rw [hR_eq]; linarith [hR_spec.1]
        rw [show t_tot n = t₁ n + R_fn n from rfl, Nat.cast_add, ENNReal.add_div]
        refine add_le_add le_rfl ?_
        have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        rw [ENNReal.div_le_iff_le_mul (Or.inl hn_ne) (Or.inl (ENNReal.natCast_ne_top n)),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast n,
          ← ENNReal.ofReal_mul' (Nat.cast_nonneg n)]
        exact ENNReal.ofReal_le_ofReal hR_le
      calc
        Filter.limsup (fun n : ℕ ↦ (t_tot n : ℝ≥0∞) / (n : ℝ≥0∞)) Filter.atTop
          ≤ Filter.limsup (fun n : ℕ ↦
              (t₁ n : ℝ≥0∞) / (n : ℝ≥0∞) + ENNReal.ofReal (80 * Real.sqrt ε + δ)) Filter.atTop :=
            limsup_le_limsup hlim_extra
        _ ≤ ENNReal.ofReal c + ENNReal.ofReal (80 * Real.sqrt ε + δ) :=
            limsup_add_const_le_of_le ht₁
        _ = ENNReal.ofReal (c + 80 * Real.sqrt ε + δ) := by
            rw [← ENNReal.ofReal_add hc (by positivity), add_assoc]
    · intro q hq
      have hq' : (q + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq.1, hq.2], by linarith [hq.2]⟩
      filter_upwards [eventually_gt_atTop 0, hS₁ ((q + 1) / 2) hq',
        tendsto_pathAbsorption_err.eventually
          (Iio_mem_nhds (show 0 < (1 - q) / 2 by linarith [hq.2]))] with n hn hS herr _
      obtain ⟨S₁, hS₁_prob⟩ := hS
      have hR_spec := (exists_pathAbsorption_continuation hε0 hε1 n k).choose_spec
      have hR_eq : R_fn n = (exists_pathAbsorption_continuation hε0 hε1 n k).choose := by
        simp [R_fn, hn]
      obtain ⟨S, hS_prob⟩ := hR_spec.2 (t₁ n) S₁
      exact ⟨S, by
        rw [show t_tot n = t₁ n + R_fn n from rfl, hR_eq]
        linarith⟩
  have hne_top : semiRandomTau hamiltonianProp k ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfor_delta 1 zero_lt_one)
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun δ hδ ↦
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hfor_delta δ hδ))

/-- **Hamiltonian Clean-Up Reduction (Even Orders)**: corollary of
`semiRandomTau_hamiltonianProp_le_of_hasPathOrderGe` along `n = 2 * m`. -/
theorem evenSemiRandomTau_hamiltonianProp_le_of_hasPathOrderGe {k : ℕ} (hk : 1 ≤ k)
    {c ε : ℝ} (hc : 0 ≤ c) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 20) {t₁ : ℕ → ℕ}
    (ht₁ : Filter.limsup (fun n : ℕ ↦ (t₁ n : ℝ≥0∞) / (n : ℝ≥0∞)) Filter.atTop ≤ ENNReal.ofReal c)
    (hS₁ : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in Filter.atTop,
      ∀ [NeZero n], ∃ S : SemiRandomStrategy n k,
        q ≤ S.probGraph (hasPathOrderGe (n - ⌊ε * (n : ℝ)⌋₊)) (t₁ n)) :
    evenSemiRandomTau hamiltonianProp k ≤ ENNReal.ofReal (c + 80 * Real.sqrt ε) :=
  (evenSemiRandomTau_le_semiRandomTau hamiltonianProp k).trans
    (semiRandomTau_hamiltonianProp_le_of_hasPathOrderGe hk hc hε0 hε1 ht₁ hS₁)

/-- **Vanishing-Deficit Hamiltonian Clean-Up Reduction**: if for every `ε ∈ (0, 1 / 20]` some
schedule `t₁` with `limsup (t₁ n / n) ≤ ENNReal.ofReal (c + ε)` reaches
`hasPathOrderGe (n - ⌊ε n⌋₊)` a.a.s., then `semiRandomTau hamiltonianProp k ≤ ENNReal.ofReal c`. -/
theorem semiRandomTau_hamiltonianProp_le_of_forall_pos_hasPathOrderGe {k : ℕ} (hk : 1 ≤ k)
    {c : ℝ} (hc : 0 ≤ c)
    (hforall : ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 20), ∃ t₁ : ℕ → ℕ,
      Filter.limsup (fun n : ℕ ↦ (t₁ n : ℝ≥0∞) / (n : ℝ≥0∞)) Filter.atTop ≤
        ENNReal.ofReal (c + ε) ∧
      ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in Filter.atTop,
        ∀ [NeZero n], ∃ S : SemiRandomStrategy n k,
          q ≤ S.probGraph (hasPathOrderGe (n - ⌊ε * (n : ℝ)⌋₊)) (t₁ n)) :
    semiRandomTau hamiltonianProp k ≤ ENNReal.ofReal c := by
  have hfor_delta : ∀ δ : ℝ, 0 < δ → semiRandomTau hamiltonianProp k ≤ ENNReal.ofReal (c + δ) := by
    intro δ hδ
    let ε : ℝ := min (1 / 20 : ℝ) (min (δ / 2) ((δ / 160) ^ 2))
    have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hε1 : ε ≤ 1 / 20 := min_le_left _ _
    obtain ⟨t₁, ht₁, hS₁⟩ := hforall ε ⟨hε0, hε1⟩
    have htau := semiRandomTau_hamiltonianProp_le_of_hasPathOrderGe hk (by linarith) hε0 hε1 ht₁ hS₁
    have hsqrt_le : 80 * Real.sqrt ε ≤ δ / 2 := by
      have hε_sq : ε ≤ (δ / 160) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : Real.sqrt ε ≤ δ / 160 := by
        simpa [Real.sqrt_sq (by linarith : 0 ≤ δ / 160)] using Real.sqrt_le_sqrt hε_sq
      linarith
    have hε_half : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact htau.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hne_top : semiRandomTau hamiltonianProp k ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfor_delta 1 zero_lt_one)
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun δ hδ ↦
    ENNReal.toReal_le_of_le_ofReal (by linarith) (hfor_delta δ hδ))

/-- **Even-Order Vanishing-Deficit Hamiltonian Clean-Up Reduction**. -/
theorem evenSemiRandomTau_hamiltonianProp_le_of_forall_pos_hasPathOrderGe {k : ℕ} (hk : 1 ≤ k)
    {c : ℝ} (hc : 0 ≤ c)
    (hforall : ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 20), ∃ t₁ : ℕ → ℕ,
      Filter.limsup (fun n : ℕ ↦ (t₁ n : ℝ≥0∞) / (n : ℝ≥0∞)) Filter.atTop ≤
        ENNReal.ofReal (c + ε) ∧
      ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in Filter.atTop,
        ∀ [NeZero n], ∃ S : SemiRandomStrategy n k,
          q ≤ S.probGraph (hasPathOrderGe (n - ⌊ε * (n : ℝ)⌋₊)) (t₁ n)) :
    evenSemiRandomTau hamiltonianProp k ≤ ENNReal.ofReal c :=
  (evenSemiRandomTau_le_semiRandomTau hamiltonianProp k).trans
    (semiRandomTau_hamiltonianProp_le_of_forall_pos_hasPathOrderGe hk hc hforall)

end AsymptoticReductions

end Papers.arxiv_2302_13330
