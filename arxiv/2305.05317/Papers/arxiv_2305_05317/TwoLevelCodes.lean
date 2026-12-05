module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Wu, W. Lu, X. P. Qin, and X. W. Cao
   (Xia Wu, Wei Lu, Xupu Qin, Xiwang Cao), "Minimal Linear Codes Constructed from hierarchical
   posets with two levels", arXiv:2305.05317 (v1), https://arxiv.org/abs/2305.05317v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05317.BaseCodeD0
public import Papers.arxiv_2305_05317.PosetIdeals

/-!
# Minimality Classification of Binary Linear Codes from Two-Level Hierarchical Posets

This module formalizes the complete minimality classification of binary linear codes constructed
from arbitrary finite families of order ideals $\mathcal{I} = \{I_1, \dots, I_t\}$ ($I_i = [m]
\cup B_i$, $B_i \neq \emptyset$) in hierarchical posets with two levels $\mathbb{H}(m, m + l)$
from Section 3 (Theorem `\label{33}`) of X. Wu, W. Lu, X. P. Qin, and X. W. Cao, *"Minimal Linear
Codes Constructed from hierarchical posets with two levels"* (`arXiv:2305.05317v1`), proved under
standard Lean axioms inside `namespace Papers.arxiv_2305_05317`:

1. **Minimality classification on $D = D_0 \cup D_1$ (`Theorem33`)**:
   - `twoLevelCode_isMinimal_of_two_lt` (`\label{33}(1)`: $m > 2, l \ge 2 \implies \mathcal{C}(D)$
     minimal).
   - `twoLevelCode_isMinimal_iff_of_eq_two` (`\label{33}(2)`: $m = 2, l \ge 2 \implies
     \mathcal{C}(D)$ minimal iff $\forall i,\ \lvert B_i \rvert < l$).
   - `twoLevelCode_not_isMinimal_of_le_one` (`\label{33}(3)`: $m \ge 2, l = 1 \implies
     \mathcal{C}(D)$ not minimal).
   - `twoLevelCode_isMinimal_of_eq_one_exists_eq` (`\label{33}(4)(i)`: $m = 1, l \ge 1, \exists
     i_0,\ \lvert B_{i_0} \rvert = l \implies \mathcal{C}(D)$ minimal).
   - `twoLevelCode_not_isMinimal_of_eq_one_exists_sub_one` (`\label{33}(4)(ii)`: $m = 1, l \ge 1,
     (\forall i,\ \lvert B_i \rvert \le l - 1) \wedge (\exists i_0,\ \lvert B_{i_0} \rvert =
     l - 1) \implies \mathcal{C}(D)$ not minimal).
   - `twoLevelCode_isMinimal_of_eq_one_forall_lt_sub_one` (`\label{33}(4)(iii)`: $m = 1, l \ge 1,
     \forall i,\ \lvert B_i \rvert < l - 1 \implies \mathcal{C}(D)$ minimal, using the Hamming
     weight parity dichotomy on $\mathbf{u}_2$).
   - `twoLevelCode_isMinimal_iff_of_eq_one`, `twoLevelCode_isMinimal_iff`, and
     `twoLevelCode_multiset_isMinimal_iff`.
2. **Literal order-ideal complement counterparts (`ComplOrderIdealCodes`)**:
   - `complOrderIdealCode_isMinimal_iff_twoLevelCode` and `complOrderIdealCode_isMinimal_iff`
     (together with every individual regime `(1)`–`(4)(iii)`), transferring each statement from
     `definingSetD m l B` to `complOrderIdealSet m l B hB` via `complOrderIdealSet_eq` and
     `isMinimalLinearCode_insert_zero_iff`.

## Main declarations

* `Papers.arxiv_2305_05317.twoLevelCode_isMinimal_of_two_lt`
* `Papers.arxiv_2305_05317.twoLevelCode_isMinimal_iff_of_eq_two`
* `Papers.arxiv_2305_05317.twoLevelCode_not_isMinimal_of_le_one`
* `Papers.arxiv_2305_05317.twoLevelCode_isMinimal_of_eq_one_exists_eq`
* `Papers.arxiv_2305_05317.twoLevelCode_not_isMinimal_of_eq_one_exists_sub_one`
* `Papers.arxiv_2305_05317.twoLevelCode_isMinimal_of_eq_one_forall_lt_sub_one`
* `Papers.arxiv_2305_05317.twoLevelCode_isMinimal_iff_of_eq_one`
* `Papers.arxiv_2305_05317.twoLevelCode_isMinimal_iff`
* `Papers.arxiv_2305_05317.twoLevelCode_multiset_isMinimal_iff`
* `Papers.arxiv_2305_05317.complOrderIdealCode_isMinimal_iff_twoLevelCode`
* `Papers.arxiv_2305_05317.complOrderIdealCode_isMinimal_of_two_lt`
* `Papers.arxiv_2305_05317.complOrderIdealCode_isMinimal_iff_of_eq_two`
* `Papers.arxiv_2305_05317.complOrderIdealCode_not_isMinimal_of_le_one`
* `Papers.arxiv_2305_05317.complOrderIdealCode_isMinimal_of_eq_one_exists_eq`
* `Papers.arxiv_2305_05317.complOrderIdealCode_not_isMinimal_of_eq_one_exists_sub_one`
* `Papers.arxiv_2305_05317.complOrderIdealCode_isMinimal_of_eq_one_forall_lt_sub_one`
* `Papers.arxiv_2305_05317.complOrderIdealCode_isMinimal_iff_of_eq_one`
* `Papers.arxiv_2305_05317.complOrderIdealCode_isMinimal_iff`

## Source correspondence

* `main.tex` (`arXiv:2305.05317v1`):
  * Section 3, Theorem `\label{33}(1)`: `twoLevelCode_isMinimal_of_two_lt`,
    `complOrderIdealCode_isMinimal_of_two_lt`.
  * Section 3, Theorem `\label{33}(2)`: `twoLevelCode_isMinimal_iff_of_eq_two`,
    `complOrderIdealCode_isMinimal_iff_of_eq_two`.
  * Section 3, Theorem `\label{33}(3)`: `twoLevelCode_not_isMinimal_of_le_one`,
    `complOrderIdealCode_not_isMinimal_of_le_one`.
  * Section 3, Theorem `\label{33}(4)(i)`: `twoLevelCode_isMinimal_of_eq_one_exists_eq`,
    `complOrderIdealCode_isMinimal_of_eq_one_exists_eq`.
  * Section 3, Theorem `\label{33}(4)(ii)`: `twoLevelCode_not_isMinimal_of_eq_one_exists_sub_one`,
    `complOrderIdealCode_not_isMinimal_of_eq_one_exists_sub_one`.
  * Section 3, Theorem `\label{33}(4)(iii)`: `twoLevelCode_isMinimal_of_eq_one_forall_lt_sub_one`,
    `complOrderIdealCode_isMinimal_of_eq_one_forall_lt_sub_one`.
  * Section 3, Theorem `\label{33}` combined equivalence: `twoLevelCode_isMinimal_iff`,
    `twoLevelCode_multiset_isMinimal_iff`, `complOrderIdealCode_isMinimal_iff`.
-/

public section

namespace Papers.arxiv_2305_05317

open Finset Matrix Set

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_ne_zero_iff_eq_one {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

private lemma zero_ne_one_fin {m : ℕ} (hm : 0 < m) : (0 : Fin m → ZMod 2) ≠ 1 := by
  intro h
  have := congrFun h ⟨0, hm⟩
  simp at this

private lemma one_ne_zero_fin {l : ℕ} (hl : 0 < l) : (1 : Fin l → ZMod 2) ≠ 0 :=
  (zero_ne_one_fin hl).symm

private lemma linearIndependent_fin_one {κ : Type*} (v : Fin 1 → (κ → ZMod 2))
    (hv : v 0 ≠ 0) : LinearIndependent (ZMod 2) v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  fin_cases i
  rw [Fin.sum_univ_one] at hc
  rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0
  · exact hc0
  · simp [hc0, hv] at hc

private lemma linearIndependent_map_finSplitEquiv_right {m l : ℕ}
    {γ : Fin l → (Fin l → ZMod 2)} (hγ : LinearIndependent (ZMod 2) γ) :
    LinearIndependent (ZMod 2) (fun j : Fin l ↦ (finSplitEquiv m l).symm (0, γ j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc2 := congrArg (fun x ↦ (finSplitEquiv m l x).2) hc
  simp only [map_sum, LinearEquiv.map_smul, map_zero, (finSplitEquiv m l).apply_symm_apply,
    Prod.snd_sum, Prod.smul_snd, Prod.snd_zero] at hc2
  exact Fintype.linearIndependent_iff.mp hγ c hc2

private lemma definingSetD1_eq_empty_of_exists_card_eq {m l t : ℕ}
    {B : Fin t → Finset (Fin l)} (hB : ∃ i : Fin t, (B i).card = l) :
    definingSetD1 m l B = ∅ := by
  obtain ⟨i0, hi0⟩ := hB
  have huniv : B i0 = Finset.univ := Finset.eq_univ_of_card (B i0) (by simpa using hi0)
  ext v
  simp only [mem_definingSetD1_iff, Set.mem_empty_iff_false, iff_false, not_and, not_forall,
    not_not]
  intro _
  exact ⟨i0, by simp [huniv]⟩

private lemma mem_definingSetD1_of_forall_card_lt {m l t : ℕ}
    {B : Fin t → Finset (Fin l)} (hcard : ∀ i : Fin t, (B i).card < l) :
    (finSplitEquiv m l).symm (1, 1) ∈ definingSetD1 m l B := by
  rw [finSplitEquiv_symm_mem_definingSetD1_iff]
  refine ⟨rfl, fun i hsub ↦ ?_⟩
  have huniv : (Finset.univ : Finset (Fin l)) ⊆ B i := fun j _ ↦ hsub (by simp)
  have hle : l ≤ (B i).card := by simpa using Finset.card_le_card huniv
  exact absurd (hle.trans_lt (hcard i)) (lt_irrefl _)

/-! ### 1. Minimality classification on $D = D_0 \cup D_1$ -/

section Theorem33

/-- When `m > 2` and `l ≥ 2`, the binary linear code $\mathcal{C}(D)$ is minimal. -/
theorem twoLevelCode_isMinimal_of_two_lt {m l t : ℕ} (hm : 2 < m) (hl : 2 ≤ l)
    (B : Fin t → Finset (Fin l)) :
    IsMinimalLinearCode (setDefiningCode (definingSetD m l B)) := by
  have hrank0 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (definingSetD0 m l)) =
      Fintype.card (Fin (m + l)) :=
    finrank_span_definingSetD0 (by omega) (by omega)
  have hrank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (definingSetD m l B)) =
      Fintype.card (Fin (m + l)) := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_fintype_fun_eq_card] using
        Submodule.finrank_le (Submodule.span (ZMod 2) (definingSetD m l B))
    · rw [← hrank0]
      exact Submodule.finrank_mono (Submodule.span_mono (definingSetD0_subset_definingSetD m l B))
  exact isMinimalLinearCode_set_mono_of_rank_eq (definingSetD0_subset_definingSetD m l B)
    hrank0 hrank (baseCodeD0_isMinimal_of_two_lt hm hl)

private lemma twoLevelCode_isMinimal_of_eq_two_of_lt {m l t : ℕ} (hm : m = 2) (hl : 2 ≤ l)
    {B : Fin t → Finset (Fin l)} (hcard : ∀ i : Fin t, (B i).card < l) :
    IsMinimalLinearCode (setDefiningCode (definingSetD m l B)) := by
  subst hm
  rw [isMinimalLinearCode_iff]
  simp only [mem_setDefiningCode_iff, forall_exists_index, forall_apply_eq_imp_iff]
  intro u
  by_cases hu : u = 0
  · subst hu
    refine isMinimalCodeword_iff.mpr fun b _ hsupp ↦ ?_
    have hempty : Function.support b = ∅ :=
      Set.eq_empty_of_subset (by simpa using hsupp) rfl
    exact ⟨0, by simp [Function.support_eq_empty_iff.mp hempty]⟩
  · obtain ⟨⟨u1, u2⟩, rfl⟩ := (finSplitEquiv 2 l).symm.surjective u
    have hu12 : u1 ≠ 0 ∨ u2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (by simp [h.1, h.2])
    by_cases hu1 : u1 = 0
    · subst hu1
      have hu2 : u2 ≠ 0 := hu12.resolve_left (not_not.mpr rfl)
      let γ := orthHyperplaneBasis u2 hu2
      have hγ_li := linearIndependent_orthHyperplaneBasis u2 hu2
      have hγ_dot := orthHyperplaneBasis_dotProduct u2 hu2
      let r0 : Fin (l - 1) := ⟨0, by omega⟩
      let v : Fin ((l - 1) + 2) → (Fin (2 + l) → ZMod 2) :=
        Fin.addCases (fun r : Fin (l - 1) ↦ (finSplitEquiv 2 l).symm (0, γ r))
          (fun i : Fin 2 ↦ (finSplitEquiv 2 l).symm (stdBasis 2 i, γ r0))
      refine isMinimalCodeword_of_li_in_orthSection hu v ?_ ?_
        (linearIndependent_block_right hγ_li (linearIndependent_stdBasis 2) (fun _ ↦ γ r0))
        (by omega)
      · refine Fin.addCases ?_ ?_
        · intro r
          dsimp only [v]
          rw [Fin.addCases_left]
          refine definingSetD0_subset_definingSetD 2 l B ?_
          rw [finSplitEquiv_symm_mem_definingSetD0_iff]
          exact ⟨zero_ne_one_fin (by omega), orthHyperplaneBasis_ne_zero u2 hu2 r⟩
        · intro i
          dsimp only [v]
          rw [Fin.addCases_right]
          refine definingSetD0_subset_definingSetD 2 l B ?_
          rw [finSplitEquiv_symm_mem_definingSetD0_iff]
          exact ⟨stdBasis_ne_one (by omega) i, orthHyperplaneBasis_ne_zero u2 hu2 r0⟩
      · refine Fin.addCases ?_ ?_
        · intro r
          dsimp only [v]
          rw [Fin.addCases_left, dotProduct_finSplitEquiv, zero_dotProduct, zero_add, hγ_dot]
        · intro i
          dsimp only [v]
          rw [Fin.addCases_right, dotProduct_finSplitEquiv, dotProduct_zero, zero_add, hγ_dot]
    · by_cases hu2 : u2 = 0
      · subst hu2
        by_cases hu1_one : u1 = 1
        · subst hu1_one
          let v : Fin (l + 1) → (Fin (2 + l) → ZMod 2) :=
            Fin.addCases (fun j : Fin l ↦ (finSplitEquiv 2 l).symm (0, stdBasis l j))
              (fun _ : Fin 1 ↦ (finSplitEquiv 2 l).symm (1, 1))
          have h1_li : LinearIndependent (ZMod 2) (fun _ : Fin 1 ↦ (1 : Fin 2 → ZMod 2)) :=
            linearIndependent_fin_one _ (one_ne_zero_fin (by omega))
          refine isMinimalCodeword_of_li_in_orthSection hu v ?_ ?_
            (linearIndependent_block_right (linearIndependent_stdBasis l) h1_li (fun _ ↦ 1))
            (by omega)
          · refine Fin.addCases ?_ ?_
            · intro j
              dsimp only [v]
              rw [Fin.addCases_left]
              refine definingSetD0_subset_definingSetD 2 l B ?_
              rw [finSplitEquiv_symm_mem_definingSetD0_iff]
              exact ⟨zero_ne_one_fin (by omega), stdBasis_ne_zero l j⟩
            · intro _
              dsimp only [v]
              rw [Fin.addCases_right]
              exact mem_definingSetD_iff.mpr
                (Or.inr (mem_definingSetD1_of_forall_card_lt hcard))
          · refine Fin.addCases ?_ ?_
            · intro j
              dsimp only [v]
              rw [Fin.addCases_left, dotProduct_finSplitEquiv, zero_dotProduct, dotProduct_zero,
                add_zero]
            · intro _
              dsimp only [v]
              rw [Fin.addCases_right, dotProduct_finSplitEquiv, dotProduct_zero, add_zero]
              decide
        · let β0 : Fin 2 → ZMod 2 := if u1 0 = 0 then stdBasis 2 0 else stdBasis 2 1
          have hβ0_ne0 : β0 ≠ 0 := by
            dsimp only [β0]
            split_ifs
            · exact stdBasis_ne_zero 2 0
            · exact stdBasis_ne_zero 2 1
          have hβ0_ne1 : β0 ≠ 1 := by
            dsimp only [β0]
            split_ifs
            · exact stdBasis_ne_one (by omega) 0
            · exact stdBasis_ne_one (by omega) 1
          have hβ0_dot : β0 ⬝ᵥ u1 = 0 := by
            dsimp only [β0]
            split_ifs with h0
            · rw [stdBasis_dotProduct, h0]
            · rw [stdBasis_dotProduct]
              rcases zmod2_eq_zero_or_one (u1 0) with hu10 | hu10
              · exact absurd hu10 h0
              · rcases zmod2_eq_zero_or_one (u1 1) with hu11 | hu11
                · exact hu11
                · exfalso
                  apply hu1_one
                  ext i
                  fin_cases i <;> simp [hu10, hu11]
          let j0 : Fin l := ⟨0, by omega⟩
          let v : Fin (l + 1) → (Fin (2 + l) → ZMod 2) :=
            Fin.addCases (fun j : Fin l ↦ (finSplitEquiv 2 l).symm (0, stdBasis l j))
              (fun _ : Fin 1 ↦ (finSplitEquiv 2 l).symm (β0, stdBasis l j0))
          refine isMinimalCodeword_of_li_in_orthSection hu v ?_ ?_
            (linearIndependent_block_right (linearIndependent_stdBasis l)
              (linearIndependent_fin_one _ hβ0_ne0) (fun _ ↦ stdBasis l j0))
            (by omega)
          · refine Fin.addCases ?_ ?_
            · intro j
              dsimp only [v]
              rw [Fin.addCases_left]
              refine definingSetD0_subset_definingSetD 2 l B ?_
              rw [finSplitEquiv_symm_mem_definingSetD0_iff]
              exact ⟨zero_ne_one_fin (by omega), stdBasis_ne_zero l j⟩
            · intro _
              dsimp only [v]
              rw [Fin.addCases_right]
              refine definingSetD0_subset_definingSetD 2 l B ?_
              rw [finSplitEquiv_symm_mem_definingSetD0_iff]
              exact ⟨hβ0_ne1, stdBasis_ne_zero l j0⟩
          · refine Fin.addCases ?_ ?_
            · intro j
              dsimp only [v]
              rw [Fin.addCases_left, dotProduct_finSplitEquiv, zero_dotProduct, dotProduct_zero,
                add_zero]
            · intro _
              dsimp only [v]
              rw [Fin.addCases_right, dotProduct_finSplitEquiv, dotProduct_zero, add_zero, hβ0_dot]
      · let γ := orthHyperplaneBasis u2 hu2
        have hγ_li := linearIndependent_orthHyperplaneBasis u2 hu2
        have hγ_dot := orthHyperplaneBasis_dotProduct u2 hu2
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hu2
        have hu2k : u2 k = 1 := zmod2_ne_zero_iff_eq_one.mp hk
        let γ0 : Fin l → ZMod 2 := stdBasis l k
        have hγ0_dot : γ0 ⬝ᵥ u2 = 1 := by rw [stdBasis_dotProduct, hu2k]
        let r0 : Fin (l - 1) := ⟨0, by omega⟩
        let w : Fin 2 → (Fin l → ZMod 2) := fun s ↦ if u1 s = 0 then γ r0 else γ0
        let v : Fin ((l - 1) + 2) → (Fin (2 + l) → ZMod 2) :=
          Fin.addCases (fun r : Fin (l - 1) ↦ (finSplitEquiv 2 l).symm (0, γ r))
            (fun s : Fin 2 ↦ (finSplitEquiv 2 l).symm (stdBasis 2 s, w s))
        refine isMinimalCodeword_of_li_in_orthSection hu v ?_ ?_
          (linearIndependent_block_right hγ_li (linearIndependent_stdBasis 2) w) (by omega)
        · refine Fin.addCases ?_ ?_
          · intro r
            dsimp only [v]
            rw [Fin.addCases_left]
            refine definingSetD0_subset_definingSetD 2 l B ?_
            rw [finSplitEquiv_symm_mem_definingSetD0_iff]
            exact ⟨zero_ne_one_fin (by omega), orthHyperplaneBasis_ne_zero u2 hu2 r⟩
          · intro s
            dsimp only [v]
            rw [Fin.addCases_right]
            refine definingSetD0_subset_definingSetD 2 l B ?_
            rw [finSplitEquiv_symm_mem_definingSetD0_iff]
            refine ⟨stdBasis_ne_one (by omega) s, ?_⟩
            dsimp only [w]
            split_ifs
            · exact orthHyperplaneBasis_ne_zero u2 hu2 r0
            · exact stdBasis_ne_zero l k
        · refine Fin.addCases ?_ ?_
          · intro r
            dsimp only [v]
            rw [Fin.addCases_left, dotProduct_finSplitEquiv, zero_dotProduct, zero_add, hγ_dot]
          · intro s
            dsimp only [v]
            rw [Fin.addCases_right, dotProduct_finSplitEquiv, stdBasis_dotProduct]
            dsimp only [w]
            split_ifs with hs
            · rw [hs, hγ_dot, add_zero]
            · rw [zmod2_ne_zero_iff_eq_one.mp hs, hγ0_dot]
              decide

/-- When `m = 2` and `l ≥ 2`, the binary linear code $\mathcal{C}(D)$ is minimal if and only if
`(B i).card < l` for all `i : Fin t`. -/
theorem twoLevelCode_isMinimal_iff_of_eq_two {m l t : ℕ} (hm : m = 2) (hl : 2 ≤ l)
    (B : Fin t → Finset (Fin l)) :
    IsMinimalLinearCode (setDefiningCode (definingSetD m l B)) ↔
      ∀ i : Fin t, (B i).card < l := by
  constructor
  · intro hmin
    by_contra hnot
    push Not at hnot
    obtain ⟨i0, hi0⟩ := hnot
    have hle : (B i0).card ≤ l := by
      simpa using Finset.card_le_univ (B i0)
    have hD1 : definingSetD1 m l B = ∅ :=
      definingSetD1_eq_empty_of_exists_card_eq ⟨i0, le_antisymm hle hi0⟩
    have hD : definingSetD m l B = definingSetD0 m l := by
      rw [definingSetD_def, hD1, Set.union_empty]
    rw [hD] at hmin
    exact baseCodeD0_not_isMinimal_of_eq_two hm hl hmin
  · exact twoLevelCode_isMinimal_of_eq_two_of_lt hm hl

/-- When `m ≥ 2`, `l = 1`, `0 < t`, and every `B i` is nonempty, the binary linear code
$\mathcal{C}(D)$ is not minimal. -/
theorem twoLevelCode_not_isMinimal_of_le_one {m l t : ℕ} (hm : 2 ≤ m) (hl : l = 1)
    (ht : 0 < t) {B : Fin t → Finset (Fin l)} (hB : ∀ i : Fin t, (B i).Nonempty) :
    ¬ IsMinimalLinearCode (setDefiningCode (definingSetD m l B)) := by
  subst hl
  let i0 : Fin t := ⟨0, ht⟩
  obtain ⟨j0, hj0⟩ := hB i0
  have huniv : B i0 = Finset.univ := by
    ext j
    fin_cases j
    fin_cases j0
    simpa using hj0
  have hD1 : definingSetD1 m 1 B = ∅ :=
    definingSetD1_eq_empty_of_exists_card_eq ⟨i0, by simp [huniv]⟩
  have hD : definingSetD m 1 B = definingSetD0 m 1 := by
    rw [definingSetD_def, hD1, Set.union_empty]
  rw [hD]
  exact baseCodeD0_not_isMinimal_of_le_one hm rfl

/-- When `m = 1` and `l ≥ 1`, if there exists `i0 : Fin t` with `(B i0).card = l`, then the
binary linear code $\mathcal{C}(D)$ is minimal. -/
theorem twoLevelCode_isMinimal_of_eq_one_exists_eq {m l t : ℕ} (hm : m = 1)
    {B : Fin t → Finset (Fin l)} (hB : ∃ i0 : Fin t, (B i0).card = l) :
    IsMinimalLinearCode (setDefiningCode (definingSetD m l B)) := by
  have hD1 : definingSetD1 m l B = ∅ := definingSetD1_eq_empty_of_exists_card_eq hB
  have hD : definingSetD m l B = definingSetD0 m l := by
    rw [definingSetD_def, hD1, Set.union_empty]
  rw [hD]
  exact baseCodeD0_isMinimal_of_eq_one hm l

/-- When `m = 1` and `l ≥ 1`, if `(B i).card ≤ l - 1` for all `i : Fin t` and there exists
`i0 : Fin t` with `(B i0).card = l - 1`, then the binary linear code $\mathcal{C}(D)$ is not
minimal. -/
theorem twoLevelCode_not_isMinimal_of_eq_one_exists_sub_one {m l t : ℕ} (hm : m = 1) (hl : 1 ≤ l)
    {B : Fin t → Finset (Fin l)} (hle : ∀ i : Fin t, (B i).card ≤ l - 1)
    (hex : ∃ i0 : Fin t, (B i0).card = l - 1) :
    ¬ IsMinimalLinearCode (setDefiningCode (definingSetD m l B)) := by
  subst hm
  intro hmin
  obtain ⟨i0, hi0⟩ := hex
  have hlt : (B i0).card < (Finset.univ : Finset (Fin l)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j0, hj0_univ, hj0_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hsub_erase : B i0 ⊆ Finset.univ.erase j0 := fun j hj ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hj0_not (heq ▸ hj), Finset.mem_univ j⟩
  have hcard_erase : (Finset.univ.erase j0).card = (B i0).card := by
    rw [Finset.card_erase_of_mem hj0_univ, Finset.card_univ, Fintype.card_fin, hi0]
  have hBi0_eq : B i0 = Finset.univ.erase j0 :=
    Finset.eq_of_subset_of_card_le hsub_erase (le_of_eq hcard_erase)
  let D := definingSetD 1 l B
  let dSub : ↥D → (Fin (1 + l) → ZMod 2) := Subtype.val
  let u : Fin (1 + l) → ZMod 2 := (finSplitEquiv 1 l).symm (0, stdBasis l j0)
  let v : Fin (1 + l) → ZMod 2 := (finSplitEquiv 1 l).symm (1, stdBasis l j0)
  have hsupp : Function.support (codeword dSub v) ⊆ Function.support (codeword dSub u) := by
    rw [setCodeword_support_subset_iff]
    intro α hα
    obtain ⟨hαD, hαu⟩ := mem_orthSection_iff.mp hα
    refine mem_orthSection_iff.mpr ⟨hαD, ?_⟩
    obtain ⟨⟨β, γ⟩, rfl⟩ := (finSplitEquiv 1 l).symm.surjective α
    rw [dotProduct_finSplitEquiv, dotProduct_zero, dotProduct_stdBasis, zero_add] at hαu
    have hnotD1 : (finSplitEquiv 1 l).symm (β, γ) ∉ definingSetD1 1 l B := by
      rw [finSplitEquiv_symm_mem_definingSetD1_iff]
      rintro ⟨_, hnot_sub⟩
      apply hnot_sub i0
      intro j hj
      rw [hBi0_eq, Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun heq ↦ ?_, Finset.mem_univ j⟩
      rw [heq, Function.mem_support] at hj
      exact hj hαu
    have hD0 : (finSplitEquiv 1 l).symm (β, γ) ∈ definingSetD0 1 l := by
      rcases mem_definingSetD_iff.mp hαD with h0 | h1
      · exact h0
      · exact False.elim (hnotD1 h1)
    rw [finSplitEquiv_symm_mem_definingSetD0_iff] at hD0
    have hβ0 : β = 0 := by
      ext i
      fin_cases i
      rcases zmod2_eq_zero_or_one (β 0) with hb0 | hb0
      · exact hb0
      · exfalso
        apply hD0.1
        ext k
        fin_cases k
        exact hb0
    rw [dotProduct_finSplitEquiv, hβ0, zero_dotProduct, dotProduct_stdBasis, zero_add, hαu]
  have hcw_u := isMinimalLinearCode_iff.mp hmin (codeword dSub u)
    (codeword_mem_setDefiningCode D u)
  obtain ⟨a, ha⟩ := isMinimalCodeword_iff.mp hcw_u (codeword dSub v)
    (codeword_mem_setDefiningCode D v) hsupp
  have hα1 : (finSplitEquiv 1 l).symm (0, stdBasis l j0) ∈ D := by
    refine definingSetD0_subset_definingSetD 1 l B ?_
    rw [finSplitEquiv_symm_mem_definingSetD0_iff]
    exact ⟨zero_ne_one_fin Nat.one_pos, stdBasis_ne_zero l j0⟩
  have hα2 : (finSplitEquiv 1 l).symm (1, 1) ∈ D :=
    mem_definingSetD_iff.mpr
      (Or.inr (mem_definingSetD1_of_forall_card_lt (fun i ↦ by have := hle i; omega)))
  have h1 := congrFun ha ⟨_, hα1⟩
  have h2 := congrFun ha ⟨_, hα2⟩
  simp only [Pi.smul_apply, codeword_apply, smul_eq_mul, u, v, dSub] at h1 h2
  have h11 : ((1 : Fin 1 → ZMod 2) ⬝ᵥ 1) = 1 := by simp [dotProduct]
  simp only [dotProduct_finSplitEquiv, dotProduct_zero, zero_add,
    dotProduct_stdBasis, stdBasis_apply, ↓reduceIte, mul_one] at h1
  rw [dotProduct_finSplitEquiv, dotProduct_finSplitEquiv, zero_dotProduct, zero_add,
    stdBasis_dotProduct, Pi.one_apply, h11, mul_one] at h2
  have h02 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h02] at h2
  exact one_ne_zero (h1.trans h2.symm)

/-- When `m = 1` and `l ≥ 1`, if `(B i).card < l - 1` for all `i : Fin t`, then the binary linear
code $\mathcal{C}(D)$ is minimal. -/
theorem twoLevelCode_isMinimal_of_eq_one_forall_lt_sub_one {m l t : ℕ} (hm : m = 1) (hl : 1 ≤ l)
    {B : Fin t → Finset (Fin l)} (hcard : ∀ i : Fin t, (B i).card < l - 1) :
    IsMinimalLinearCode (setDefiningCode (definingSetD m l B)) := by
  subst hm
  rw [isMinimalLinearCode_iff]
  simp only [mem_setDefiningCode_iff, forall_exists_index, forall_apply_eq_imp_iff]
  intro u
  by_cases hu : u = 0
  · subst hu
    refine isMinimalCodeword_iff.mpr fun b _ hsupp ↦ ?_
    have hempty : Function.support b = ∅ :=
      Set.eq_empty_of_subset (by simpa using hsupp) rfl
    exact ⟨0, by simp [Function.support_eq_empty_iff.mp hempty]⟩
  · obtain ⟨⟨u1, u2⟩, rfl⟩ := (finSplitEquiv 1 l).symm.surjective u
    have hu12 : u1 ≠ 0 ∨ u2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (by simp [h.1, h.2])
    by_cases hu1 : u1 = 0
    · subst hu1
      have hu2 : u2 ≠ 0 := hu12.resolve_left (not_not.mpr rfl)
      let γ := orthHyperplaneBasis u2 hu2
      have hγ_li := linearIndependent_orthHyperplaneBasis u2 hu2
      have hγ_dot := orthHyperplaneBasis_dotProduct u2 hu2
      have hγ0_ex : ∃ γ0 : Fin l → ZMod 2,
          (finSplitEquiv 1 l).symm (1, γ0) ∈ definingSetD1 1 l B ∧ γ0 ⬝ᵥ u2 = 0 := by
        rcases Nat.even_or_odd (hammingNorm u2) with heven | hodd
        · refine ⟨1, mem_definingSetD1_of_hammingNorm_ge hcard ?_,
            (one_dotProduct_eq_zero_iff_even_hammingNorm u2).mpr heven⟩
          rw [hammingNorm_one]
          omega
        · obtain ⟨γ0, hwt, hdot⟩ := exists_weight_sub_one_dotProduct_zero_of_odd hodd
          exact ⟨γ0, mem_definingSetD1_of_hammingNorm_ge hcard (by omega), hdot⟩
      obtain ⟨γ0, hγ0_D1, hγ0_dot⟩ := hγ0_ex
      let v : Fin ((l - 1) + 1) → (Fin (1 + l) → ZMod 2) :=
        Fin.addCases (fun r : Fin (l - 1) ↦ (finSplitEquiv 1 l).symm (0, γ r))
          (fun _ : Fin 1 ↦ (finSplitEquiv 1 l).symm (1, γ0))
      have h1_li : LinearIndependent (ZMod 2) (fun _ : Fin 1 ↦ (1 : Fin 1 → ZMod 2)) :=
        linearIndependent_fin_one _ (one_ne_zero_fin Nat.one_pos)
      refine isMinimalCodeword_of_li_in_orthSection hu v ?_ ?_
        (linearIndependent_block_right hγ_li h1_li (fun _ ↦ γ0)) (by omega)
      · refine Fin.addCases ?_ ?_
        · intro r
          dsimp only [v]
          rw [Fin.addCases_left]
          refine definingSetD0_subset_definingSetD 1 l B ?_
          rw [finSplitEquiv_symm_mem_definingSetD0_iff]
          exact ⟨zero_ne_one_fin Nat.one_pos, orthHyperplaneBasis_ne_zero u2 hu2 r⟩
        · intro _
          dsimp only [v]
          rw [Fin.addCases_right]
          exact mem_definingSetD_iff.mpr (Or.inr hγ0_D1)
      · refine Fin.addCases ?_ ?_
        · intro r
          dsimp only [v]
          rw [Fin.addCases_left, dotProduct_finSplitEquiv, zero_dotProduct, zero_add, hγ_dot]
        · intro _
          dsimp only [v]
          rw [Fin.addCases_right, dotProduct_finSplitEquiv, dotProduct_zero, zero_add, hγ0_dot]
    · by_cases hu2 : u2 = 0
      · subst hu2
        let v : Fin l → (Fin (1 + l) → ZMod 2) :=
          fun j : Fin l ↦ (finSplitEquiv 1 l).symm (0, stdBasis l j)
        refine isMinimalCodeword_of_li_in_orthSection hu v ?_ ?_
          (linearIndependent_map_finSplitEquiv_right (linearIndependent_stdBasis l)) (by omega)
        · intro j
          refine definingSetD0_subset_definingSetD 1 l B ?_
          rw [finSplitEquiv_symm_mem_definingSetD0_iff]
          exact ⟨zero_ne_one_fin Nat.one_pos, stdBasis_ne_zero l j⟩
        · intro j
          rw [dotProduct_finSplitEquiv, zero_dotProduct, dotProduct_zero, add_zero]
      · have hu1_one : u1 = 1 := by
          ext i
          fin_cases i
          rcases zmod2_eq_zero_or_one (u1 0) with hu10 | hu10
          · exfalso
            apply hu1
            ext k
            fin_cases k
            exact hu10
          · exact hu10
        subst hu1_one
        let γ := orthHyperplaneBasis u2 hu2
        have hγ_li := linearIndependent_orthHyperplaneBasis u2 hu2
        have hγ_dot := orthHyperplaneBasis_dotProduct u2 hu2
        have hγ0_ex : ∃ γ0 : Fin l → ZMod 2,
            (finSplitEquiv 1 l).symm (1, γ0) ∈ definingSetD1 1 l B ∧ γ0 ⬝ᵥ u2 = 1 := by
          rcases Nat.even_or_odd (hammingNorm u2) with heven | hodd
          · obtain ⟨γ0, hwt, hdot⟩ := exists_weight_sub_one_dotProduct_one_of_even hu2 heven
            exact ⟨γ0, mem_definingSetD1_of_hammingNorm_ge hcard (by omega), hdot⟩
          · refine ⟨1, mem_definingSetD1_of_hammingNorm_ge hcard ?_,
              (one_dotProduct_eq_one_iff_odd_hammingNorm u2).mpr hodd⟩
            rw [hammingNorm_one]
            omega
        obtain ⟨γ0, hγ0_D1, hγ0_dot⟩ := hγ0_ex
        let v : Fin ((l - 1) + 1) → (Fin (1 + l) → ZMod 2) :=
          Fin.addCases (fun r : Fin (l - 1) ↦ (finSplitEquiv 1 l).symm (0, γ r))
            (fun _ : Fin 1 ↦ (finSplitEquiv 1 l).symm (1, γ0))
        have h1_li : LinearIndependent (ZMod 2) (fun _ : Fin 1 ↦ (1 : Fin 1 → ZMod 2)) :=
          linearIndependent_fin_one _ (one_ne_zero_fin Nat.one_pos)
        refine isMinimalCodeword_of_li_in_orthSection hu v ?_ ?_
          (linearIndependent_block_right hγ_li h1_li (fun _ ↦ γ0)) (by omega)
        · refine Fin.addCases ?_ ?_
          · intro r
            dsimp only [v]
            rw [Fin.addCases_left]
            refine definingSetD0_subset_definingSetD 1 l B ?_
            rw [finSplitEquiv_symm_mem_definingSetD0_iff]
            exact ⟨zero_ne_one_fin Nat.one_pos, orthHyperplaneBasis_ne_zero u2 hu2 r⟩
          · intro _
            dsimp only [v]
            rw [Fin.addCases_right]
            exact mem_definingSetD_iff.mpr (Or.inr hγ0_D1)
        · refine Fin.addCases ?_ ?_
          · intro r
            dsimp only [v]
            rw [Fin.addCases_left, dotProduct_finSplitEquiv, zero_dotProduct, zero_add, hγ_dot]
          · intro _
            dsimp only [v]
            rw [Fin.addCases_right, dotProduct_finSplitEquiv, hγ0_dot]
            have h11 : ((1 : Fin 1 → ZMod 2) ⬝ᵥ 1) = 1 := by simp [dotProduct]
            rw [h11]
            decide

/-- Complete minimality classification for $\mathcal{C}(D)$ when `m = 1` and `l ≥ 1`:
$\mathcal{C}(D)$ is minimal if and only if either some `B i` has cardinality `l`, or every `B i`
has cardinality strictly less than `l - 1`. -/
theorem twoLevelCode_isMinimal_iff_of_eq_one {m l t : ℕ} (hm : m = 1) (hl : 1 ≤ l)
    (B : Fin t → Finset (Fin l)) :
    IsMinimalLinearCode (setDefiningCode (definingSetD m l B)) ↔
      (∃ i : Fin t, (B i).card = l) ∨ (∀ i : Fin t, (B i).card < l - 1) := by
  constructor
  · intro hmin
    by_cases hex : ∃ i : Fin t, (B i).card = l
    · exact Or.inl hex
    · right
      push Not at hex
      have hle : ∀ i : Fin t, (B i).card ≤ l - 1 := by
        intro i
        have huniv : (B i).card ≤ l := by simpa using Finset.card_le_univ (B i)
        have hne := hex i
        omega
      by_cases hex1 : ∃ i0 : Fin t, (B i0).card = l - 1
      · exact absurd hmin (twoLevelCode_not_isMinimal_of_eq_one_exists_sub_one hm hl hle hex1)
      · push Not at hex1
        intro i
        have hi_le := hle i
        have hi_ne := hex1 i
        omega
  · rintro (hex | hlt)
    · exact twoLevelCode_isMinimal_of_eq_one_exists_eq hm hex
    · exact twoLevelCode_isMinimal_of_eq_one_forall_lt_sub_one hm hl hlt

/-- Complete minimality classification for $\mathcal{C}(D)$ across all positive integers
`m, l, t` and nonempty subsets `B i : Finset (Fin l)`. -/
theorem twoLevelCode_isMinimal_iff {m l t : ℕ} (hm : 0 < m) (hl : 0 < l) (ht : 0 < t)
    {B : Fin t → Finset (Fin l)} (hB : ∀ i : Fin t, (B i).Nonempty) :
    IsMinimalLinearCode (setDefiningCode (definingSetD m l B)) ↔
      (m = 1 ∧ ((∃ i : Fin t, (B i).card = l) ∨ (∀ i : Fin t, (B i).card < l - 1))) ∨
      (m = 2 ∧ 2 ≤ l ∧ ∀ i : Fin t, (B i).card < l) ∨
      (2 < m ∧ 2 ≤ l) := by
  constructor
  · intro hmin
    by_cases hm1 : m = 1
    · exact Or.inl ⟨hm1, (twoLevelCode_isMinimal_iff_of_eq_one hm1 hl B).mp hmin⟩
    · have hm2 : 2 ≤ m := by omega
      by_cases hl1 : l = 1
      · exact absurd hmin (twoLevelCode_not_isMinimal_of_le_one hm2 hl1 ht hB)
      · have hl2 : 2 ≤ l := by omega
        by_cases hm_eq2 : m = 2
        · exact Or.inr (Or.inl ⟨hm_eq2, hl2,
            (twoLevelCode_isMinimal_iff_of_eq_two hm_eq2 hl2 B).mp hmin⟩)
        · exact Or.inr (Or.inr ⟨by omega, hl2⟩)
  · rintro (⟨hm1, hcond⟩ | ⟨hm2, hl2, hlt⟩ | ⟨hm2, hl2⟩)
    · exact (twoLevelCode_isMinimal_iff_of_eq_one hm1 hl B).mpr hcond
    · exact (twoLevelCode_isMinimal_iff_of_eq_two hm2 hl2 B).mpr hlt
    · exact twoLevelCode_isMinimal_of_two_lt hm2 hl2 B

/-- Multiset version of `twoLevelCode_isMinimal_iff`: any defining multiset `M` whose underlying
support set equals `definingSetD m l B` generates a minimal binary linear code under the exact
same characterization. -/
theorem twoLevelCode_multiset_isMinimal_iff {m l t : ℕ} (hm : 0 < m) (hl : 0 < l) (ht : 0 < t)
    {B : Fin t → Finset (Fin l)} (hB : ∀ i : Fin t, (B i).Nonempty)
    {M : Multiset (Fin (m + l) → ZMod 2)} (hM : {x | x ∈ M} = definingSetD m l B) :
    IsMinimalLinearCode (multisetDefiningCode M) ↔
      (m = 1 ∧ ((∃ i : Fin t, (B i).card = l) ∨ (∀ i : Fin t, (B i).card < l - 1))) ∨
      (m = 2 ∧ 2 ≤ l ∧ ∀ i : Fin t, (B i).card < l) ∨
      (2 < m ∧ 2 ≤ l) := by
  rw [isMinimalLinearCode_multisetDefiningCode_iff, hM]
  exact twoLevelCode_isMinimal_iff hm hl ht hB

end Theorem33

/-! ### 2. Literal order-ideal complement counterparts -/

section ComplOrderIdealCodes

/-- Minimality of the binary linear code from the literal order-ideal complement
`complOrderIdealSet m l B hB` is equivalent to minimality of $\mathcal{C}(D)$. -/
theorem complOrderIdealCode_isMinimal_iff_twoLevelCode {m l t : ℕ} (ht : 0 < t)
    (B : Fin t → Finset (Fin l)) (hB : ∀ i : Fin t, (B i).Nonempty) :
    IsMinimalLinearCode (setDefiningCode (complOrderIdealSet m l B hB)) ↔
      IsMinimalLinearCode (setDefiningCode (definingSetD m l B)) := by
  rw [complOrderIdealSet_eq ht B hB, isMinimalLinearCode_insert_zero_iff]

/-- Literal order-ideal complement counterpart of `twoLevelCode_isMinimal_of_two_lt`. -/
theorem complOrderIdealCode_isMinimal_of_two_lt {m l t : ℕ} (hm : 2 < m) (hl : 2 ≤ l)
    (ht : 0 < t) (B : Fin t → Finset (Fin l)) (hB : ∀ i : Fin t, (B i).Nonempty) :
    IsMinimalLinearCode (setDefiningCode (complOrderIdealSet m l B hB)) := by
  rw [complOrderIdealCode_isMinimal_iff_twoLevelCode ht B hB]
  exact twoLevelCode_isMinimal_of_two_lt hm hl B

/-- Literal order-ideal complement counterpart of `twoLevelCode_isMinimal_iff_of_eq_two`. -/
theorem complOrderIdealCode_isMinimal_iff_of_eq_two {m l t : ℕ} (hm : m = 2) (hl : 2 ≤ l)
    (ht : 0 < t) (B : Fin t → Finset (Fin l)) (hB : ∀ i : Fin t, (B i).Nonempty) :
    IsMinimalLinearCode (setDefiningCode (complOrderIdealSet m l B hB)) ↔
      ∀ i : Fin t, (B i).card < l := by
  rw [complOrderIdealCode_isMinimal_iff_twoLevelCode ht B hB]
  exact twoLevelCode_isMinimal_iff_of_eq_two hm hl B

/-- Literal order-ideal complement counterpart of `twoLevelCode_not_isMinimal_of_le_one`. -/
theorem complOrderIdealCode_not_isMinimal_of_le_one {m l t : ℕ} (hm : 2 ≤ m) (hl : l = 1)
    (ht : 0 < t) {B : Fin t → Finset (Fin l)} (hB : ∀ i : Fin t, (B i).Nonempty) :
    ¬ IsMinimalLinearCode (setDefiningCode (complOrderIdealSet m l B hB)) := by
  rw [complOrderIdealCode_isMinimal_iff_twoLevelCode ht B hB]
  exact twoLevelCode_not_isMinimal_of_le_one hm hl ht hB

/-- Literal order-ideal complement counterpart of `twoLevelCode_isMinimal_of_eq_one_exists_eq`. -/
theorem complOrderIdealCode_isMinimal_of_eq_one_exists_eq {m l t : ℕ} (hm : m = 1)
    (ht : 0 < t) {B : Fin t → Finset (Fin l)} (hB : ∀ i : Fin t, (B i).Nonempty)
    (hex : ∃ i0 : Fin t, (B i0).card = l) :
    IsMinimalLinearCode (setDefiningCode (complOrderIdealSet m l B hB)) := by
  rw [complOrderIdealCode_isMinimal_iff_twoLevelCode ht B hB]
  exact twoLevelCode_isMinimal_of_eq_one_exists_eq hm hex

/-- Literal order-ideal complement counterpart of
`twoLevelCode_not_isMinimal_of_eq_one_exists_sub_one`. -/
theorem complOrderIdealCode_not_isMinimal_of_eq_one_exists_sub_one {m l t : ℕ} (hm : m = 1)
    (hl : 1 ≤ l) (ht : 0 < t) {B : Fin t → Finset (Fin l)} (hB : ∀ i : Fin t, (B i).Nonempty)
    (hle : ∀ i : Fin t, (B i).card ≤ l - 1) (hex : ∃ i0 : Fin t, (B i0).card = l - 1) :
    ¬ IsMinimalLinearCode (setDefiningCode (complOrderIdealSet m l B hB)) := by
  rw [complOrderIdealCode_isMinimal_iff_twoLevelCode ht B hB]
  exact twoLevelCode_not_isMinimal_of_eq_one_exists_sub_one hm hl hle hex

/-- Literal order-ideal complement counterpart of
`twoLevelCode_isMinimal_of_eq_one_forall_lt_sub_one`. -/
theorem complOrderIdealCode_isMinimal_of_eq_one_forall_lt_sub_one {m l t : ℕ} (hm : m = 1)
    (hl : 1 ≤ l) (ht : 0 < t) {B : Fin t → Finset (Fin l)} (hB : ∀ i : Fin t, (B i).Nonempty)
    (hcard : ∀ i : Fin t, (B i).card < l - 1) :
    IsMinimalLinearCode (setDefiningCode (complOrderIdealSet m l B hB)) := by
  rw [complOrderIdealCode_isMinimal_iff_twoLevelCode ht B hB]
  exact twoLevelCode_isMinimal_of_eq_one_forall_lt_sub_one hm hl hcard

/-- Literal order-ideal complement counterpart of `twoLevelCode_isMinimal_iff_of_eq_one`. -/
theorem complOrderIdealCode_isMinimal_iff_of_eq_one {m l t : ℕ} (hm : m = 1) (hl : 1 ≤ l)
    (ht : 0 < t) (B : Fin t → Finset (Fin l)) (hB : ∀ i : Fin t, (B i).Nonempty) :
    IsMinimalLinearCode (setDefiningCode (complOrderIdealSet m l B hB)) ↔
      (∃ i : Fin t, (B i).card = l) ∨ (∀ i : Fin t, (B i).card < l - 1) := by
  rw [complOrderIdealCode_isMinimal_iff_twoLevelCode ht B hB]
  exact twoLevelCode_isMinimal_iff_of_eq_one hm hl B

/-- Complete minimality classification for `complOrderIdealSet m l B hB`. -/
theorem complOrderIdealCode_isMinimal_iff {m l t : ℕ} (hm : 0 < m) (hl : 0 < l) (ht : 0 < t)
    {B : Fin t → Finset (Fin l)} (hB : ∀ i : Fin t, (B i).Nonempty) :
    IsMinimalLinearCode (setDefiningCode (complOrderIdealSet m l B hB)) ↔
      (m = 1 ∧ ((∃ i : Fin t, (B i).card = l) ∨ (∀ i : Fin t, (B i).card < l - 1))) ∨
      (m = 2 ∧ 2 ≤ l ∧ ∀ i : Fin t, (B i).card < l) ∨
      (2 < m ∧ 2 ≤ l) := by
  rw [complOrderIdealCode_isMinimal_iff_twoLevelCode ht B hB]
  exact twoLevelCode_isMinimal_iff hm hl ht hB

end ComplOrderIdealCodes

end Papers.arxiv_2305_05317
