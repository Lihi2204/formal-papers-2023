module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "The interplay between
   bounded ranks of tensors arising from partitions", arXiv:2310.11356,
   https://arxiv.org/abs/2310.11356v1, DOI: https://doi.org/10.1112/mtk.12277. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11356.Boundedness
public import Papers.arxiv_2310_11356.Defs
public import Papers.arxiv_2310_11356.DiagonalBound
public import Papers.arxiv_2310_11356.DualAndNaslund
public import Papers.arxiv_2310_11356.Fragmentation
public import Papers.arxiv_2310_11356.OnePartitionBoundedness
public import Papers.arxiv_2310_11356.RankBasics

/-!
# Main Results and Dichotomy (`arXiv:2310.11356`, Section 1.3)

This module proves the main dichotomy theorem (Theorem 1.10) and its tensor-rank corollary
(Corollary 1.11) from Thomas Karam's paper *The interplay between bounded ranks of tensors arising
from partitions* (`arXiv:2310.11356`), assembling Theorem 1.4 (`diagonal_bound_theorem`),
Proposition 1.5 (`refinements_do_not_decrease_rank`), Corollary 1.6 (`diagonal_bound_corollary`),
and Theorem 1.9 (`boundedness_for_two_ranks`). It also records a concrete order-4 non-vacuity
witness instantiating the hypotheses on genuine partition families.
-/

namespace Papers.arxiv_2310_11356

universe u

section MainResults

public section

private theorem familyInfFin_nonempty {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {h : ℕ} (hh : 1 ≤ h) (R : Fin h → Finset (Finpartition s))
    (hR : ∀ i, (R i).Nonempty) :
    (familyInfFin R).Nonempty := by
  have hpick : ∀ i : Fin h, ∃ P, P ∈ R i := fun i => hR i
  choose Q hQ using hpick
  exact ⟨Finset.univ.inf Q, (mem_familyInfFin hh R).mpr ⟨Q, hQ, rfl⟩⟩

private theorem boundedness_for_familyInfFin {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (R : Fin h → Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hR : ∀ i, (R i).Nonempty) (k : Fin h → ℕ) :
    ∃ C : ℕ, ∀ {F : Type u} [Field F] {n : Fin d → ℕ}
      (T : Tensor (fun j : Fin d => Fin (n j)) F Finset.univ),
      (∀ i, rRank (R i) T ≤ k i) → rRank (familyInfFin R) T ≤ C := by
  induction h with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨k 0, fun {F} _ {n} T hT => ?_⟩
      simpa [familyInfFin_one] using hT 0
    | succ l =>
      have hl : 1 ≤ l + 1 := by omega
      let R' : Fin (l + 1) → Finset (Finpartition (Finset.univ : Finset (Fin d))) :=
        fun i => R i.castSucc
      let k' : Fin (l + 1) → ℕ := fun i => k i.castSucc
      rcases ih hl R' (fun i => hR i.castSucc) k' with ⟨C₁, hC₁⟩
      have hR'_inf : (familyInfFin R').Nonempty :=
        familyInfFin_nonempty hl R' (fun i => hR i.castSucc)
      rcases boundedness_for_two_ranks.{u} hd (familyInfFin R') (R (Fin.last (l + 1)))
          hR'_inf (hR (Fin.last (l + 1))) C₁ (k (Fin.last (l + 1))) with ⟨C, hC⟩
      refine ⟨C, fun {F} _ {n} T hT => ?_⟩
      rw [familyInfFin_succ hl R]
      exact hC T (hC₁ T fun i => hT i.castSucc) (hT (Fin.last (l + 1)))

/-- Theorem 1.10, Item 1 (`arXiv:2310.11356`): if `R_[h] = R_1 ∧ ... ∧ R_h` is not finer than
`R`, then for every `n ≥ 1` and every field `F`, there exists an order-`d` tensor
`T : (Fin n)^d → F` with `R_i`-rank equal to `1` for every `i : Fin h` and `R`-rank at least
`n ^ c(d)` where `c(d) = 3^(-2^(d+1))`. -/
theorem main_theorem_part1 {d h n : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) (hn : 1 ≤ n)
    (R_fam : Fin h → Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (R : Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hR : R.Nonempty)
    (hNotRef : ¬ FamilyRefines (familyInfFin R_fam) R)
    {F : Type*} [Field F] :
    ∃ T : Tensor (fun _ : Fin d => Fin n) F Finset.univ,
      (∀ i, rRank (R_fam i) T = 1) ∧ (n : ℝ) ^ cExp d ≤ (rRank R T : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [familyRefines_def] at hNotRef
  push Not at hNotRef
  rcases hNotRef with ⟨P, hP_inf, hNotLe⟩
  rcases (mem_familyInfFin hh R_fam).mp hP_inf with ⟨Q, hQ, rfl⟩
  refine ⟨deltaPart F (α := Fin n) (Finset.univ.inf Q), fun i => ?_, ?_⟩
  · exact rRank_deltaPart_eq_one_of_le (hQ i) (Finset.inf_le (Finset.mem_univ i))
  · exact diagonal_bound_theorem hd hn (Finset.univ.inf Q) hR hNotLe

/-- Theorem 1.10, Item 2 (`arXiv:2310.11356`): if `R_[h] = R_1 ∧ ... ∧ R_h` is finer than `R`,
then for any bounds `k : Fin h → ℕ`, there exists `C : ℕ` (uniform over all fields `F : Type u`
and all dimension tuples `n : Fin d → ℕ`) such that every order-`d` tensor `T` with
`rRank (R_fam i) T ≤ k i` for all `i : Fin h` satisfies `rRank R T ≤ C`. -/
theorem main_theorem_part2 {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (R_fam : Fin h → Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hR_fam : ∀ i, (R_fam i).Nonempty)
    (R : Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hRef : FamilyRefines (familyInfFin R_fam) R)
    (k : Fin h → ℕ) :
    ∃ C : ℕ, ∀ {F : Type u} [Field F] {n : Fin d → ℕ}
      (T : Tensor (fun j : Fin d => Fin (n j)) F Finset.univ),
      (∀ i, rRank (R_fam i) T ≤ k i) → rRank R T ≤ C := by
  have hs : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hInfNe : (familyInfFin R_fam).Nonempty := familyInfFin_nonempty hh R_fam hR_fam
  rcases boundedness_for_familyInfFin.{u} hd hh R_fam hR_fam k with ⟨C, hC⟩
  refine ⟨C, fun {F} _ {n} T hT => ?_⟩
  exact (refinements_do_not_decrease_rank hs hInfNe hRef T).trans (hC T hT)

/-- Theorem 1.10 (`arXiv:2310.11356`, Main theorem): complete qualitative dichotomy characterizing
when bounded `R_i`-ranks (`i : Fin h`) imply bounded `R`-rank for order-`d` tensors. -/
theorem main_theorem {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (R_fam : Fin h → Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hR_fam : ∀ i, (R_fam i).Nonempty)
    (R : Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hR : R.Nonempty) :
    (¬ FamilyRefines (familyInfFin R_fam) R →
      ∀ {n : ℕ} (_hn : 1 ≤ n) {F : Type u} [Field F],
        ∃ T : Tensor (fun _ : Fin d => Fin n) F Finset.univ,
          (∀ i, rRank (R_fam i) T = 1) ∧ (n : ℝ) ^ cExp d ≤ (rRank R T : ℝ)) ∧
    (FamilyRefines (familyInfFin R_fam) R →
      ∀ k : Fin h → ℕ, ∃ C : ℕ, ∀ {F : Type u} [Field F] {n : Fin d → ℕ}
        (T : Tensor (fun j : Fin d => Fin (n j)) F Finset.univ),
        (∀ i, rRank (R_fam i) T ≤ k i) → rRank R T ≤ C) :=
  ⟨fun hNotRef {_n} hn {_F} _ => main_theorem_part1 hd hh hn R_fam R hR hNotRef,
    fun hRef k => main_theorem_part2.{u} hd hh R_fam hR_fam R hRef k⟩

/-- Corollary 1.11 (`arXiv:2310.11356`): if `P_1 ∧ ... ∧ P_h` is the discrete partition `⊥` for
all choices `P_i ∈ R_i`, then bounded `R_i`-ranks uniformly imply bounded tensor rank. -/
theorem bounded_tensor_rank_corollary {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (R_fam : Fin h → Finset (Finpartition (Finset.univ : Finset (Fin d))))
    (hR_fam : ∀ i, (R_fam i).Nonempty)
    (hDisc : ∀ P : Fin h → Finpartition (Finset.univ : Finset (Fin d)),
      (∀ i, P i ∈ R_fam i) → Finset.univ.inf P = ⊥)
    (k : Fin h → ℕ) :
    ∃ C : ℕ, ∀ {F : Type u} [Field F] {n : Fin d → ℕ}
      (T : Tensor (fun j : Fin d => Fin (n j)) F Finset.univ),
      (∀ i, rRank (R_fam i) T ≤ k i) → tensorRank T ≤ C := by
  have hRef : FamilyRefines (familyInfFin R_fam) (R_tr (Finset.univ : Finset (Fin d))) := by
    rw [familyRefines_def]
    intro P hP
    rcases (mem_familyInfFin hh R_fam).mp hP with ⟨Q, hQ, rfl⟩
    refine ⟨⊥, mem_R_tr.mpr rfl, ?_⟩
    rw [hDisc Q hQ]
  rcases main_theorem_part2.{u} hd hh R_fam hR_fam (R_tr Finset.univ) hRef k with ⟨C, hC⟩
  refine ⟨C, fun {F} _ {n} T hT => ?_⟩
  rw [tensorRank_def]
  exact hC T hT

/-- Non-vacuity witness on order-4 tensors: the partitions `{{0,1},{2,3}}` and `{{0,2},{1,3}}`
have discrete meet `⊥` (instantiating Corollary 1.11 and Theorem 1.10, Item 2), while
`{{0},{1,2,3}}` is not finer than `{{{0,1},{2,3}}, {{0,2},{1,3}}}` (instantiating Theorem 1.4,
Corollary 1.6, and Theorem 1.10, Item 1). -/
theorem nonvacuity_order4_naslund :
    (part01_23 ⊓ part02_13 = (⊥ : Finpartition (Finset.univ : Finset (Fin 4)))) ∧
    ¬ FamilyRefines ({part0_123} : Finset (Finpartition (Finset.univ : Finset (Fin 4))))
        {part01_23, part02_13} := by
  constructor
  · apply le_antisymm _ bot_le
    intro K hK
    rw [Finpartition.parts_inf] at hK
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hK) with ⟨⟨A, B⟩, hAB, rfl⟩
    have hKne : (A ∩ B : Finset (Fin 4)) ≠ ∅ := (Finset.mem_erase.mp hK).1
    rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
    rw [parts_part01_23] at hA
    rw [parts_part02_13] at hB
    have hcard1 : (A ∩ B).card = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> decide
    rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha⟩
    refine ⟨{a}, ?_, by rw [ha]⟩
    simp [Finpartition.parts_bot]
  · intro hRef
    rw [familyRefines_def] at hRef
    rcases hRef part0_123 (Finset.mem_singleton_self _) with ⟨Q, hQ, hle⟩
    have h123 : ({1, 2, 3} : Finset (Fin 4)) ∈ part0_123.parts := by
      rw [parts_part0_123]
      simp
    rcases hle h123 with ⟨K, hK, hsub⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · rw [parts_part01_23] at hK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl
      · exact absurd (hsub (by decide : (2 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)))) (by decide)
      · exact absurd (hsub (by decide : (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)))) (by decide)
    · rw [parts_part02_13] at hK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl
      · exact absurd (hsub (by decide : (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)))) (by decide)
      · exact absurd (hsub (by decide : (2 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)))) (by decide)

/-- Concrete non-degenerate instantiation of both branches of `main_theorem` (together with
`diagonal_bound_theorem` and `bounded_tensor_rank_corollary`) on `(Fin 2)^4 → ℚ` using the
bipartitions `part01_23`, `part02_13`, and `part0_123`. -/
theorem nonvacuity_main_theorem_order4 :
    (∃ T : Tensor (fun _ : Fin 4 => Fin 2) ℚ Finset.univ,
      rRank ({part0_123} : Finset (Finpartition (Finset.univ : Finset (Fin 4)))) T = 1 ∧
      (2 : ℝ) ^ cExp 4 ≤
        (rRank ({part01_23, part02_13} : Finset (Finpartition (Finset.univ : Finset (Fin 4))))
          T : ℝ)) ∧
    ((2 : ℝ) ^ cExp 4 ≤
      (rRank ({part01_23, part02_13} : Finset (Finpartition (Finset.univ : Finset (Fin 4))))
        (deltaPart ℚ (α := Fin 2) part0_123) : ℝ)) ∧
    (∃ C : ℕ, ∀ (T : Tensor (fun _ : Fin 4 => Fin 2) ℚ Finset.univ),
      rRank ({part01_23} : Finset (Finpartition (Finset.univ : Finset (Fin 4)))) T ≤ 1 →
      rRank ({part02_13} : Finset (Finpartition (Finset.univ : Finset (Fin 4)))) T ≤ 1 →
      rRank (R_tr (Finset.univ : Finset (Fin 4))) T ≤ C ∧ tensorRank T ≤ C) := by
  have h12 :
      part01_23 ⊓ part02_13 = (⊥ : Finpartition (Finset.univ : Finset (Fin 4))) :=
    nonvacuity_order4_naslund.1
  have hNotRef0 :
      ¬ FamilyRefines ({part0_123} : Finset (Finpartition (Finset.univ : Finset (Fin 4))))
          {part01_23, part02_13} :=
    nonvacuity_order4_naslund.2
  have hBranch1 :
      ∃ T : Tensor (fun _ : Fin 4 => Fin 2) ℚ Finset.univ,
        rRank ({part0_123} : Finset (Finpartition (Finset.univ : Finset (Fin 4)))) T = 1 ∧
        (2 : ℝ) ^ cExp 4 ≤
          (rRank ({part01_23, part02_13} : Finset (Finpartition (Finset.univ : Finset (Fin 4))))
            T : ℝ) := by
    let R_fam1 : Fin 1 → Finset (Finpartition (Finset.univ : Finset (Fin 4))) :=
      fun _ => {part0_123}
    have hR_fam1 : ∀ i, (R_fam1 i).Nonempty := fun _ => Finset.singleton_nonempty _
    have hR1 : ({part01_23, part02_13} :
        Finset (Finpartition (Finset.univ : Finset (Fin 4)))).Nonempty :=
      ⟨part01_23, Finset.mem_insert_self _ _⟩
    have hNotRef1 : ¬ FamilyRefines (familyInfFin R_fam1) {part01_23, part02_13} := by
      simpa [R_fam1, familyInfFin_one] using hNotRef0
    rcases (main_theorem.{0} (by omega : 2 ≤ 4) (by omega : 1 ≤ 1)
        R_fam1 hR_fam1 {part01_23, part02_13} hR1).1 hNotRef1 (by omega : 1 ≤ 2) (F := ℚ) with
      ⟨T, hT1, hT2⟩
    exact ⟨T, hT1 0, hT2⟩
  have hDiag :
      (2 : ℝ) ^ cExp 4 ≤
        (rRank ({part01_23, part02_13} : Finset (Finpartition (Finset.univ : Finset (Fin 4))))
          (deltaPart ℚ (α := Fin 2) part0_123) : ℝ) := by
    have hR1 : ({part01_23, part02_13} :
        Finset (Finpartition (Finset.univ : Finset (Fin 4)))).Nonempty :=
      ⟨part01_23, Finset.mem_insert_self _ _⟩
    have hNotLe : ∀ Q ∈ ({part01_23, part02_13} :
        Finset (Finpartition (Finset.univ : Finset (Fin 4)))), ¬(part0_123 ≤ Q) := by
      intro Q hQ hle
      apply hNotRef0
      rw [familyRefines_def]
      intro P hP
      rw [Finset.mem_singleton.mp hP]
      exact ⟨Q, hQ, hle⟩
    exact diagonal_bound_theorem (by omega : 2 ≤ 4) (by omega : 1 ≤ 2) part0_123 hR1 hNotLe
  have hBranch2 :
      ∃ C : ℕ, ∀ (T : Tensor (fun _ : Fin 4 => Fin 2) ℚ Finset.univ),
        rRank ({part01_23} : Finset (Finpartition (Finset.univ : Finset (Fin 4)))) T ≤ 1 →
        rRank ({part02_13} : Finset (Finpartition (Finset.univ : Finset (Fin 4)))) T ≤ 1 →
        rRank (R_tr (Finset.univ : Finset (Fin 4))) T ≤ C ∧ tensorRank T ≤ C := by
    let R_fam2 : Fin 2 → Finset (Finpartition (Finset.univ : Finset (Fin 4))) :=
      fun i => if i = 0 then {part01_23} else {part02_13}
    have hR_fam2 : ∀ i, (R_fam2 i).Nonempty := by
      intro i
      fin_cases i <;> simp [R_fam2]
    have hDisc : ∀ P : Fin 2 → Finpartition (Finset.univ : Finset (Fin 4)),
        (∀ i, P i ∈ R_fam2 i) → Finset.univ.inf P = ⊥ := by
      intro P hP
      have hP0 : P 0 = part01_23 := by simpa [R_fam2] using hP 0
      have hP1 : P 1 = part02_13 := by simpa [R_fam2] using hP 1
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [huniv, Finset.inf_insert, Finset.inf_singleton, hP0, hP1]
      exact h12
    have hRef2 : FamilyRefines (familyInfFin R_fam2) (R_tr (Finset.univ : Finset (Fin 4))) := by
      rw [familyRefines_def]
      intro P hP
      rcases (mem_familyInfFin (by omega : 1 ≤ 2) R_fam2).mp hP with ⟨Q, hQ, rfl⟩
      refine ⟨⊥, mem_R_tr.mpr rfl, ?_⟩
      rw [hDisc Q hQ]
    have hRtr : (R_tr (Finset.univ : Finset (Fin 4))).Nonempty := ⟨⊥, mem_R_tr.mpr rfl⟩
    let k : Fin 2 → ℕ := fun _ => 1
    rcases (main_theorem.{0} (by omega : 2 ≤ 4) (by omega : 1 ≤ 2)
        R_fam2 hR_fam2 (R_tr Finset.univ) hRtr).2 hRef2 k with ⟨C₁, hC₁⟩
    rcases bounded_tensor_rank_corollary.{0} (by omega : 2 ≤ 4) (by omega : 1 ≤ 2)
        R_fam2 hR_fam2 hDisc k with ⟨C₂, hC₂⟩
    refine ⟨max C₁ C₂, fun T hT0 hT1 => ?_⟩
    have hT : ∀ i : Fin 2, rRank (R_fam2 i) T ≤ k i := by
      intro i
      fin_cases i
      · simpa [R_fam2, k] using hT0
      · simpa [R_fam2, k] using hT1
    exact ⟨(hC₁ (F := ℚ) (n := fun _ => 2) T hT).trans (le_max_left _ _),
      (hC₂ (F := ℚ) (n := fun _ => 2) T hT).trans (le_max_right _ _)⟩
  exact ⟨hBranch1, hDiag, hBranch2⟩

end

end MainResults

end Papers.arxiv_2310_11356
