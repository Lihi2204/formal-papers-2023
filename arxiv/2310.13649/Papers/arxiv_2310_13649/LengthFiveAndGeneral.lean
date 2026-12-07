module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, "Long increasing subsequences
   and non-algebraicity", arXiv:2310.13649v6, https://arxiv.org/abs/2310.13649v6, DOI:
   https://doi.org/10.46298/dmtcs.12539. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13649.ToolsAndBounds

/-!
# Exact Enumeration for `k = 3` and Non-Algebraicity of `Av(A_{k,k})`

Formalization of the main non-algebraicity theorems of Section 3 of Miklos Bona's paper
*Long increasing subsequences and non-algebraicity* (`arXiv:2310.13649`, `DMTCS` vol. 26:1,
doi `10.46298/dmtcs.12539`):

1. `Papers.«arxiv-2310.13649».avCount_patternA_three`: exact formula `|Av_n(A_{3,3})| = 2^(n - 1)`
   for all `n ≥ 1`.
2. `Papers.«arxiv-2310.13649».general_theorem`: Theorem `\label{general}`, two-sided bounds for
   `|Av_n(A_{k,k})|` for all `k ≥ 3` and `n ≥ 1`.
3. `Papers.«arxiv-2310.13649».squeeze_chain`, `Papers.«arxiv-2310.13649».nonalg_theorem`:
   equation `(\ref{squeeze-chain})` and Theorem `\label{nonalg-theorem}` proving
   `Conjecture \ref{nonalg}` unconditionally.
4. `Papers.«arxiv-2310.13649».odd_gt_three_nonalg`: Section 3.2 theorem proving non-algebraicity of
   `A_{A_{k,k}}(z)` for all odd `k > 3`.

## Source correspondence

Compiled source: `finallongtail_qed_right_aligned.tex`:
- Section 3.1 (lines 250-259): `squeeze_chain`, `nonalg_theorem`.
- Section 3.2 (lines 262-288): `general_theorem`, `avCount_patternA_three`, `odd_gt_three_nonalg`.
-/

public section

open scoped Polynomial PowerSeries BigOperators

namespace Papers.arxiv_2310_13649

private theorem avoidsFinset_132_231_top_edge {m : ℕ}
    (ω : Equiv.Perm (Fin (m + 2)))
    (hω : ω ∈ avoidsSet (m + 2)
      ({PatternPerm.perm132, PatternPerm.perm231} : Set PatternPerm)) :
    ω.symm (Fin.last (m + 1)) = 0 ∨ ω.symm (Fin.last (m + 1)) = Fin.last (m + 1) := by
  let j := ω.symm (Fin.last (m + 1))
  by_contra hnot
  push Not at hnot
  have hj0 : 0 < j := Fin.pos_iff_ne_zero.mpr hnot.1
  have hjl : j < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last j) hnot.2
  have hωj : ω j = Fin.last (m + 1) := ω.apply_symm_apply _
  have h0ne : ω 0 ≠ ω (Fin.last (m + 1)) := fun h ↦ by
    have h0eq := congrArg Fin.val (ω.injective h)
    simp at h0eq
  have h0lt : ω 0 < ω j := lt_of_le_of_ne ((Fin.le_last (ω 0)).trans_eq hωj.symm) fun h ↦
    hj0.ne (ω.injective h)
  have hllt : ω (Fin.last (m + 1)) < ω j :=
    lt_of_le_of_ne ((Fin.le_last (ω (Fin.last (m + 1)))).trans_eq hωj.symm) fun h ↦
      hjl.ne' (ω.injective h)
  rw [mem_avoidsSet] at hω
  rcases lt_or_gt_of_ne h0ne with h0l | hl0
  · exact (Equiv.Perm.avoidsPattern_perm132_iff ω).mp
      (hω PatternPerm.perm132 (by simp)) 0 j (Fin.last (m + 1)) hj0 hjl ⟨h0l, hllt⟩
  · exact (Equiv.Perm.avoidsPattern_perm231_iff ω).mp
      (hω PatternPerm.perm231 (by simp)) 0 j (Fin.last (m + 1)) hj0 hjl ⟨hl0, h0lt⟩

private noncomputable def dropAtTopZero {m : ℕ} (ω : Equiv.Perm (Fin (m + 2)))
    (h0 : ω 0 = Fin.last (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  have hlt : ∀ x : Fin (m + 1), (ω x.succ).val < m + 1 := fun x ↦ by
    have hne : ω x.succ ≠ Fin.last (m + 1) := fun h ↦
      Fin.succ_ne_zero x (ω.injective (h.trans h0.symm))
    have hle := (ω x.succ).isLt
    have hne' : (ω x.succ).val ≠ m + 1 := fun h ↦ hne (Fin.ext h)
    omega
  Equiv.ofBijective (fun x : Fin (m + 1) ↦ ⟨(ω x.succ).val, hlt x⟩)
    (Finite.injective_iff_bijective.mp fun _ _ hab ↦ by
      have hv := congrArg Fin.val hab; dsimp at hv
      exact Fin.succ_injective _ (ω.injective (Fin.ext hv)))

private theorem dropAtTopZero_succ {m : ℕ} (ω : Equiv.Perm (Fin (m + 2)))
    (h0 : ω 0 = Fin.last (m + 1)) (x : Fin (m + 1)) :
    (dropAtTopZero ω h0 x).val = (ω x.succ).val :=
  rfl

private noncomputable def dropAtTopLast {m : ℕ} (ω : Equiv.Perm (Fin (m + 2)))
    (hl : ω (Fin.last (m + 1)) = Fin.last (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  have hlt : ∀ x : Fin (m + 1), (ω x.castSucc).val < m + 1 := fun x ↦ by
    have hne : ω x.castSucc ≠ Fin.last (m + 1) := fun h ↦ by
      have h1 := congrArg Fin.val (ω.injective (h.trans hl.symm))
      simp at h1; omega
    have hle := (ω x.castSucc).isLt
    have hne' : (ω x.castSucc).val ≠ m + 1 := fun h ↦ hne (Fin.ext h)
    omega
  Equiv.ofBijective (fun x : Fin (m + 1) ↦ ⟨(ω x.castSucc).val, hlt x⟩)
    (Finite.injective_iff_bijective.mp fun _ _ hab ↦ by
      have hv := congrArg Fin.val hab; dsimp at hv
      exact Fin.castSucc_injective _ (ω.injective (Fin.ext hv)))

private theorem dropAtTopLast_castSucc {m : ℕ} (ω : Equiv.Perm (Fin (m + 2)))
    (hl : ω (Fin.last (m + 1)) = Fin.last (m + 1)) (x : Fin (m + 1)) :
    (dropAtTopLast ω hl x).val = (ω x.castSucc).val :=
  rfl

private def prependTop {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 2)) :=
  { toFun := Fin.cases (Fin.last (m + 1)) (fun x ↦ (σ x).castSucc)
    invFun := Fin.lastCases 0 (fun y ↦ (σ.symm y).succ)
    left_inv := fun x ↦ Fin.cases (by simp) (fun _ ↦ by simp) x
    right_inv := fun y ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) y }

private theorem prependTop_zero {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    prependTop σ 0 = Fin.last (m + 1) := by
  change Fin.cases (Fin.last (m + 1)) (fun x ↦ (σ x).castSucc) 0 = Fin.last (m + 1)
  simp

private theorem prependTop_succ {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1)) :
    prependTop σ x.succ = (σ x).castSucc := by
  change Fin.cases (Fin.last (m + 1)) (fun y ↦ (σ y).castSucc) x.succ = (σ x).castSucc
  simp

private def appendTopPerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 2)) :=
  { toFun := Fin.lastCases (Fin.last (m + 1)) (fun x ↦ (σ x).castSucc)
    invFun := Fin.lastCases (Fin.last (m + 1)) (fun y ↦ (σ.symm y).castSucc)
    left_inv := fun x ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) x
    right_inv := fun y ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) y }

private theorem appendTopPerm_last {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    appendTopPerm σ (Fin.last (m + 1)) = Fin.last (m + 1) := by
  change Fin.lastCases (Fin.last (m + 1)) (fun x ↦ (σ x).castSucc) (Fin.last (m + 1)) =
    Fin.last (m + 1)
  simp

private theorem appendTopPerm_castSucc {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1)) :
    appendTopPerm σ x.castSucc = (σ x).castSucc := by
  change Fin.lastCases (Fin.last (m + 1)) (fun y ↦ (σ y).castSucc) x.castSucc = (σ x).castSucc
  simp

/-- Exact enumeration (Section 3.2): `|Av_n(A_{3,3})| = 2^(n - 1)` for all `1 ≤ n`. -/
theorem avCount_patternA_three {n : ℕ} (hn : 1 ≤ n) :
    avCount (patternA 3 (by decide)) n = 2 ^ (n - 1) := by
  rw [patternA_three_eq]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    have h1 :
        avoidsSet 1 ({PatternPerm.perm132, PatternPerm.perm231} : Set PatternPerm) =
          {1} := by
      ext ω
      rw [mem_avoidsSet, Finset.mem_singleton, Subsingleton.elim ω 1]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, iff_true]
      exact ⟨by decide, by decide⟩
    rw [avCount_def, Finset.coe_insert, Finset.coe_singleton, show 0 + 1 = 1 by rfl, h1,
      Finset.card_singleton]
    norm_num
  | succ m ih =>
    have h_av_drop0 : ∀ (ω : Equiv.Perm (Fin (m + 2))) (h0 : ω 0 = Fin.last (m + 1)),
        ω ∈ avoidsSet (m + 2)
            ({PatternPerm.perm132, PatternPerm.perm231} : Set PatternPerm) →
          dropAtTopZero ω h0 ∈
            avoidsSet (m + 1)
              ({PatternPerm.perm132, PatternPerm.perm231} : Set PatternPerm) := by
      intro ω h0 hω
      rw [mem_avoidsSet] at hω ⊢
      intro π hπ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hπ
      rcases hπ with rfl | rfl
      · rw [Equiv.Perm.avoidsPattern_perm132_iff]
        intro i j k hij hjk hlt
        refine (Equiv.Perm.avoidsPattern_perm132_iff ω).mp
          (hω PatternPerm.perm132 (by simp)) i.succ j.succ k.succ
          (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hjk) ?_
        exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt.1), Fin.lt_def.mpr (Fin.lt_def.mp hlt.2)⟩
      · rw [Equiv.Perm.avoidsPattern_perm231_iff]
        intro i j k hij hjk hlt
        refine (Equiv.Perm.avoidsPattern_perm231_iff ω).mp
          (hω PatternPerm.perm231 (by simp)) i.succ j.succ k.succ
          (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hjk) ?_
        exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt.1), Fin.lt_def.mpr (Fin.lt_def.mp hlt.2)⟩
    have h_av_dropL : ∀ (ω : Equiv.Perm (Fin (m + 2)))
          (hl : ω (Fin.last (m + 1)) = Fin.last (m + 1)),
        ω ∈ avoidsSet (m + 2)
            ({PatternPerm.perm132, PatternPerm.perm231} : Set PatternPerm) →
          dropAtTopLast ω hl ∈
            avoidsSet (m + 1)
              ({PatternPerm.perm132, PatternPerm.perm231} : Set PatternPerm) := by
      intro ω hl hω
      rw [mem_avoidsSet] at hω ⊢
      intro π hπ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hπ
      rcases hπ with rfl | rfl
      · rw [Equiv.Perm.avoidsPattern_perm132_iff]
        intro i j k hij hjk hlt
        refine (Equiv.Perm.avoidsPattern_perm132_iff ω).mp
          (hω PatternPerm.perm132 (by simp)) i.castSucc j.castSucc k.castSucc
          (Fin.castSucc_lt_castSucc_iff.mpr hij) (Fin.castSucc_lt_castSucc_iff.mpr hjk) ?_
        exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt.1), Fin.lt_def.mpr (Fin.lt_def.mp hlt.2)⟩
      · rw [Equiv.Perm.avoidsPattern_perm231_iff]
        intro i j k hij hjk hlt
        refine (Equiv.Perm.avoidsPattern_perm231_iff ω).mp
          (hω PatternPerm.perm231 (by simp)) i.castSucc j.castSucc k.castSucc
          (Fin.castSucc_lt_castSucc_iff.mpr hij) (Fin.castSucc_lt_castSucc_iff.mpr hjk) ?_
        exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt.1), Fin.lt_def.mpr (Fin.lt_def.mp hlt.2)⟩
    have h_av_pre : ∀ σ ∈ avoidsSet (m + 1)
          ({PatternPerm.perm132, PatternPerm.perm231} : Set PatternPerm),
        prependTop σ ∈ avoidsSet (m + 2)
          ({PatternPerm.perm132, PatternPerm.perm231} : Set PatternPerm) := by
      intro σ hσ
      rw [mem_avoidsSet] at hσ ⊢
      intro π hπ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hπ
      rcases hπ with rfl | rfl
      · rw [Equiv.Perm.avoidsPattern_perm132_iff]
        intro i j k hij hjk hlt
        cases i using Fin.cases with
        | zero =>
          have hmax : prependTop σ j ≤ prependTop σ 0 := Fin.le_last _
          exact hmax.not_gt (hlt.1.trans hlt.2)
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact absurd hij (Fin.not_lt_zero _)
          | succ j' =>
            cases k using Fin.cases with
            | zero => exact absurd (hij.trans hjk) (Fin.not_lt_zero _)
            | succ k' =>
              refine (Equiv.Perm.avoidsPattern_perm132_iff σ).mp
                (hσ PatternPerm.perm132 (by simp)) i' j' k'
                (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjk) ?_
              exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt.1), Fin.lt_def.mpr (Fin.lt_def.mp hlt.2)⟩
      · rw [Equiv.Perm.avoidsPattern_perm231_iff]
        intro i j k hij hjk hlt
        cases i using Fin.cases with
        | zero =>
          have hmax : prependTop σ j ≤ prependTop σ 0 := Fin.le_last _
          exact hmax.not_gt hlt.2
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact absurd hij (Fin.not_lt_zero _)
          | succ j' =>
            cases k using Fin.cases with
            | zero => exact absurd (hij.trans hjk) (Fin.not_lt_zero _)
            | succ k' =>
              refine (Equiv.Perm.avoidsPattern_perm231_iff σ).mp
                (hσ PatternPerm.perm231 (by simp)) i' j' k'
                (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjk) ?_
              exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt.1), Fin.lt_def.mpr (Fin.lt_def.mp hlt.2)⟩
    have h_av_app : ∀ σ ∈ avoidsSet (m + 1)
          ({PatternPerm.perm132, PatternPerm.perm231} : Set PatternPerm),
        appendTopPerm σ ∈ avoidsSet (m + 2)
          ({PatternPerm.perm132, PatternPerm.perm231} : Set PatternPerm) := by
      intro σ hσ
      rw [mem_avoidsSet] at hσ ⊢
      intro π hπ
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hπ
      rcases hπ with rfl | rfl
      · rw [Equiv.Perm.avoidsPattern_perm132_iff]
        intro i j k hij hjk hlt
        cases k using Fin.lastCases with
        | last =>
          rw [appendTopPerm_last] at hlt
          exact (Fin.le_last _).not_gt hlt.2
        | cast k' =>
          cases j using Fin.lastCases with
          | last => exact absurd hjk (not_lt_of_ge (Fin.le_last _))
          | cast j' =>
            cases i using Fin.lastCases with
            | last => exact absurd (hij.trans hjk) (not_lt_of_ge (Fin.le_last _))
            | cast i' =>
              rw [appendTopPerm_castSucc, appendTopPerm_castSucc, appendTopPerm_castSucc] at hlt
              refine (Equiv.Perm.avoidsPattern_perm132_iff σ).mp
                (hσ PatternPerm.perm132 (by simp)) i' j' k'
                (Fin.castSucc_lt_castSucc_iff.mp hij) (Fin.castSucc_lt_castSucc_iff.mp hjk) ?_
              exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt.1), Fin.lt_def.mpr (Fin.lt_def.mp hlt.2)⟩
      · rw [Equiv.Perm.avoidsPattern_perm231_iff]
        intro i j k hij hjk hlt
        cases k using Fin.lastCases with
        | last =>
          rw [appendTopPerm_last] at hlt
          exact (Fin.le_last _).not_gt (hlt.1.trans hlt.2)
        | cast k' =>
          cases j using Fin.lastCases with
          | last => exact absurd hjk (not_lt_of_ge (Fin.le_last _))
          | cast j' =>
            cases i using Fin.lastCases with
            | last => exact absurd (hij.trans hjk) (not_lt_of_ge (Fin.le_last _))
            | cast i' =>
              rw [appendTopPerm_castSucc, appendTopPerm_castSucc, appendTopPerm_castSucc] at hlt
              refine (Equiv.Perm.avoidsPattern_perm231_iff σ).mp
                (hσ PatternPerm.perm231 (by simp)) i' j' k'
                (Fin.castSucc_lt_castSucc_iff.mp hij) (Fin.castSucc_lt_castSucc_iff.mp hjk) ?_
              exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt.1), Fin.lt_def.mpr (Fin.lt_def.mp hlt.2)⟩
    have hbij :
        avoidsSet (m + 2)
            ({PatternPerm.perm132, PatternPerm.perm231} : Set PatternPerm) ≃
          Bool × avoidsSet (m + 1)
            ({PatternPerm.perm132, PatternPerm.perm231} : Set PatternPerm) :=
      { toFun := fun ⟨ω, hω⟩ ↦
          if h0 : ω 0 = Fin.last (m + 1) then
            (true, ⟨dropAtTopZero ω h0, h_av_drop0 ω h0 hω⟩)
          else
            have hl : ω (Fin.last (m + 1)) = Fin.last (m + 1) := by
              rcases avoidsFinset_132_231_top_edge ω hω with h | h
              · exact absurd (by simpa [h] using ω.apply_symm_apply (Fin.last (m + 1))) h0
              · simpa [h] using ω.apply_symm_apply (Fin.last (m + 1))
            (false, ⟨dropAtTopLast ω hl, h_av_dropL ω hl hω⟩)
        invFun := fun
          | (true, ⟨σ, hσ⟩) => ⟨prependTop σ, h_av_pre σ hσ⟩
          | (false, ⟨σ, hσ⟩) => ⟨appendTopPerm σ, h_av_app σ hσ⟩
        left_inv := fun ⟨ω, hω⟩ ↦ Subtype.ext <| by
          by_cases h0 : ω 0 = Fin.last (m + 1)
          · simp only [h0, ↓reduceDIte]
            ext x
            cases x using Fin.cases with
            | zero => rw [prependTop_zero, h0]
            | succ x' => rw [prependTop_succ, Fin.val_castSucc, dropAtTopZero_succ]
          · simp only [h0, ↓reduceDIte]
            have hl : ω (Fin.last (m + 1)) = Fin.last (m + 1) := by
              rcases avoidsFinset_132_231_top_edge ω hω with h | h
              · exact absurd (by simpa [h] using ω.apply_symm_apply (Fin.last (m + 1))) h0
              · simpa [h] using ω.apply_symm_apply (Fin.last (m + 1))
            ext x
            cases x using Fin.lastCases with
            | last => rw [appendTopPerm_last, hl]
            | cast x' => rw [appendTopPerm_castSucc, Fin.val_castSucc, dropAtTopLast_castSucc]
        right_inv := fun
          | (true, ⟨σ, hσ⟩) => by
            have h0 : prependTop σ 0 = Fin.last (m + 1) := prependTop_zero σ
            simp only [h0, ↓reduceDIte]
            ext1; · rfl
            · ext1; ext x; rw [dropAtTopZero_succ, prependTop_succ, Fin.val_castSucc]
          | (false, ⟨σ, hσ⟩) => by
            have h0 : appendTopPerm σ 0 ≠ Fin.last (m + 1) := by
              intro h
              have hcast : (0 : Fin (m + 2)) = Fin.castSucc (0 : Fin (m + 1)) := rfl
              rw [hcast, appendTopPerm_castSucc] at h
              have hv := congrArg Fin.val h
              have hlt := (σ 0).isLt
              dsimp at hv; omega
            simp only [h0, ↓reduceDIte]
            ext1; · rfl
            · ext1; ext x
              rw [dropAtTopLast_castSucc, appendTopPerm_castSucc, Fin.val_castSucc] }
    have hcard := Fintype.card_congr hbij
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool] at hcard
    rw [avCount_def] at ih ⊢
    simp only [Finset.coe_insert, Finset.coe_singleton] at ih ⊢
    rw [hcard, ih (Nat.le_add_left 1 m)]
    simp only [Nat.add_sub_cancel]
    ring

/-- **Theorem (`\label{general}`)** (`k ≥ 3`, `n ≥ 1`): two-sided asymptotic bounds for
`|Av_n(A_{k,k})|`. -/
theorem general_theorem {k : ℕ} (hk : 3 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (((k : ℝ) - 2) ^ 2 + 1) ^ n / (n : ℝ) ^ (((k : ℝ) ^ 2 - 4 * k + 3) / 2) ≤
        (avCount (patternA k (by omega)) n : ℝ) ∧
      (avCount (patternA k (by omega)) n : ℝ) ≤
        C * (((k : ℝ) - 2) ^ 2 + 1) ^ n / (n : ℝ) ^ (((k : ℝ) ^ 2 - 4 * k + 3) / 2) := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, fun n hn ↦ ?_⟩
    rw [avCount_patternA_three hn]
    have hexp0 : ((((3 : ℕ) : ℝ) ^ 2 - 4 * ((3 : ℕ) : ℝ) + 3) / 2 : ℝ) = 0 := by norm_num
    have hbase2 : ((((3 : ℕ) : ℝ) - 2) ^ 2 + 1 : ℝ) = 2 := by norm_num
    rw [hexp0, Real.rpow_zero, div_one, hbase2]
    have hpow : (1 / 2 : ℝ) * (2 : ℝ) ^ n = ((2 ^ (n - 1) : ℕ) : ℝ) := by
      push_cast
      have hn' : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn', pow_succ]
      ring
    rw [hpow]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨C₁, hC₁, hfirst⟩ := first_general hk4
    obtain ⟨c₁, hc₁, hsecond⟩ := second_general hk4
    let B1 : ℝ := ((k : ℝ) - 2) ^ 2 + 1
    let e : ℝ := ((k : ℝ) ^ 2 - 4 * k + 3) / 2
    let c₀ := c₁ / ((k : ℝ) - 1)
    have hc₀_pos : 0 < c₀ := by
      have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
      exact div_pos hc₁ (sub_pos.mpr hk1)
    have hB1_pos : 0 < B1 := by positivity
    let s := Finset.Icc 1 (k - 2)
    have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    let ratio : ℕ → ℝ := fun n ↦
      (avCount (patternA k (by omega)) n : ℝ) / (B1 ^ n / (n : ℝ) ^ e)
    have hratio_pos : ∀ n : ℕ, 1 ≤ n → 0 < ratio n := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hnum : (0 : ℝ) < avCount (patternA k (by omega)) n := by
        exact_mod_cast one_le_avCount_patternA (k := k) (by omega) n
      exact div_pos hnum (div_pos (pow_pos hB1_pos n) (Real.rpow_pos_of_pos hn_pos e))
    let c := min c₀ (s.inf' hs ratio)
    let C := max C₁ (s.sup' hs ratio)
    have hc_pos : 0 < c := lt_min hc₀_pos (by
      rw [Finset.lt_inf'_iff]; intro n hn; exact hratio_pos n (Finset.mem_Icc.mp hn).1)
    have hC_pos : 0 < C := lt_max_of_lt_left hC₁
    refine ⟨c, C, hc_pos, hC_pos, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hden_pos : 0 < B1 ^ n / (n : ℝ) ^ e :=
      div_pos (pow_pos hB1_pos n) (Real.rpow_pos_of_pos hn_pos e)
    by_cases hkn : k - 2 ≤ n
    · obtain ⟨hlo_fc, hhi_fc⟩ := firstchain_general (by omega) hkn
      have hlo_sum := hsecond n hkn
      have hhi_sum := hfirst n hn
      have hlo_av : c₀ * B1 ^ n / (n : ℝ) ^ e ≤ (avCount (patternA k (by omega)) n : ℝ) := by
        have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (4 : ℝ) ≤ k := by exact_mod_cast hk4
          linarith
        have h1 : (1 / ((k : ℝ) - 1)) * (c₁ * B1 ^ n / (n : ℝ) ^ e) ≤
            (1 / ((k : ℝ) - 1)) * ∑ i ∈ Finset.Icc (k - 2) n,
              ((Equiv.Perm.avoidsFinset i
                (PatternPerm.increasingPerm (k - 1) (by omega))).card : ℝ) *
                (n.choose (n - i) : ℝ) :=
          mul_le_mul_of_nonneg_left hlo_sum (by positivity)
        have h2 : c₀ * B1 ^ n / (n : ℝ) ^ e =
            (1 / ((k : ℝ) - 1)) * (c₁ * B1 ^ n / (n : ℝ) ^ e) := by
          dsimp [c₀]; ring
        exact (h2 ▸ h1).trans hlo_fc
      have hhi_av : (avCount (patternA k (by omega)) n : ℝ) ≤ C₁ * B1 ^ n / (n : ℝ) ^ e :=
        hhi_fc.trans hhi_sum
      refine ⟨?_, ?_⟩
      · calc c * B1 ^ n / (n : ℝ) ^ e = c * (B1 ^ n / (n : ℝ) ^ e) := mul_div_assoc _ _ _
          _ ≤ c₀ * (B1 ^ n / (n : ℝ) ^ e) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hden_pos.le
          _ = c₀ * B1 ^ n / (n : ℝ) ^ e := (mul_div_assoc _ _ _).symm
          _ ≤ (avCount (patternA k (by omega)) n : ℝ) := hlo_av
      · calc (avCount (patternA k (by omega)) n : ℝ) ≤ C₁ * B1 ^ n / (n : ℝ) ^ e := hhi_av
          _ = C₁ * (B1 ^ n / (n : ℝ) ^ e) := mul_div_assoc _ _ _
          _ ≤ C * (B1 ^ n / (n : ℝ) ^ e) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hden_pos.le
          _ = C * B1 ^ n / (n : ℝ) ^ e := (mul_div_assoc _ _ _).symm
    · have hns : n ∈ s := Finset.mem_Icc.mpr ⟨hn, by omega⟩
      have h1 : c ≤ ratio n := (min_le_right _ _).trans (Finset.inf'_le _ hns)
      have h2 : ratio n ≤ C := (Finset.le_sup' ratio hns).trans (le_max_right _ _)
      rw [le_div_iff₀ hden_pos, ← mul_div_assoc] at h1
      rw [div_le_iff₀ hden_pos, ← mul_div_assoc] at h2
      exact ⟨h1, h2⟩

/-- **Equation (`\ref{squeeze-chain}`)** (`1 ≤ n`):
`c * 10^n / n^4 ≤ |Av_n(A_{5,5})| ≤ C * 10^n / n^4`. -/
theorem squeeze_chain :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      c * (10 : ℝ) ^ n / (n : ℝ) ^ 4 ≤ (avCount (patternA 5 (by decide)) n : ℝ) ∧
        (avCount (patternA 5 (by decide)) n : ℝ) ≤ C * (10 : ℝ) ^ n / (n : ℝ) ^ 4 := by
  obtain ⟨c, C, hc, hC, h⟩ := general_theorem (k := 5) (by decide)
  refine ⟨c, C, hc, hC, fun n hn ↦ ?_⟩
  have hn' := h n hn
  have h10 : (((5 : ℕ) : ℝ) - 2) ^ 2 + 1 = 10 := by norm_num
  have h4 : (n : ℝ) ^ ((((5 : ℕ) : ℝ) ^ 2 - 4 * ((5 : ℕ) : ℝ) + 3) / 2) = (n : ℝ) ^ 4 := by
    rw [show ((((5 : ℕ) : ℝ) ^ 2 - 4 * ((5 : ℕ) : ℝ) + 3) / 2 : ℝ) = (4 : ℕ) by norm_num,
      Real.rpow_natCast]
  simpa only [h10, h4] using hn'

/-- **Theorem (`\label{nonalg-theorem}`)** (unconditional proof of `Conjecture \ref{nonalg}`):
the generating series `A_{A_{5,5}}(z)` is not algebraic over `ℂ[X]`. -/
theorem nonalg_theorem : conjectureNonAlg := by
  rw [conjectureNonAlg_def, ← map_avSeries (algebraMap ℝ ℂ)]
  obtain ⟨c, C, hc, hC, h⟩ := squeeze_chain
  refine bostan_lemma (avSeries ℝ (patternA 5 (by decide))) (m := 4) (by decide) hc hC
    (K := 10) (by norm_num) fun n hn ↦ ?_
  simpa only [coeff_avSeries] using h n hn

/-- **Theorem (Section 3.2, lines 281-283)**: for every odd integer `k > 3`, the generating
series `A_{A_{k,k}}(z)` is not algebraic over `ℂ[X]`. -/
theorem odd_gt_three_nonalg {k : ℕ} (hk : 3 < k) (hodd : Odd k) :
    ¬ IsAlgebraic ℂ[X] (avSeries ℂ (patternA k (by omega))) := by
  obtain ⟨t, rfl⟩ := hodd
  have ht : 2 ≤ t := by omega
  let m : ℕ := ((2 * t + 1) ^ 2 - 4 * (2 * t + 1) + 3) / 2
  have hm_eq : 2 * m = (2 * t + 1) ^ 2 - 4 * (2 * t + 1) + 3 := by
    dsimp [m]
    refine Nat.mul_div_cancel' ⟨2 * t * t - 2 * t, ?_⟩
    zify [show 4 * (2 * t + 1) ≤ (2 * t + 1) ^ 2 by nlinarith,
      show 2 * t ≤ 2 * t * t by nlinarith]
    ring
  have hm_gt : 1 < m := by
    have h4 : 4 ≤ (2 * t + 1) ^ 2 - 4 * (2 * t + 1) + 3 := by
      have hsq : 4 * (2 * t + 1) + 1 ≤ (2 * t + 1) ^ 2 := by nlinarith
      omega
    omega
  have hm_real : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ ((((2 * t + 1 : ℕ) : ℝ) ^ 2 - 4 * ((2 * t + 1 : ℕ) : ℝ) + 3) / 2) =
        (n : ℝ) ^ m := fun n _ ↦ by
    have hm_cast : (m : ℝ) =
        (((2 * t + 1 : ℕ) : ℝ) ^ 2 - 4 * ((2 * t + 1 : ℕ) : ℝ) + 3) / 2 := by
      have hcast : ((2 * m : ℕ) : ℝ) =
          (((2 * t + 1 : ℕ) : ℝ) ^ 2 - 4 * ((2 * t + 1 : ℕ) : ℝ) + 3) := by
        have hle : 4 * (2 * t + 1) ≤ (2 * t + 1) ^ 2 := by nlinarith
        have hnat := congrArg (Nat.cast (R := ℝ)) hm_eq
        push_cast [hle] at hnat ⊢
        exact hnat
      linarith [show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring]
    rw [← hm_cast, Real.rpow_natCast]
  obtain ⟨c, C, hc, hC, h⟩ := general_theorem (k := 2 * t + 1) (by omega)
  have hK : 0 < (((2 * t + 1 : ℕ) : ℝ) - 2) ^ 2 + 1 := by positivity
  rw [← map_avSeries (algebraMap ℝ ℂ)]
  refine bostan_lemma (avSeries ℝ (patternA (2 * t + 1) (by omega))) hm_gt hc hC hK fun n hn ↦ ?_
  simpa only [coeff_avSeries, hm_real n hn] using h n hn

end Papers.arxiv_2310_13649
