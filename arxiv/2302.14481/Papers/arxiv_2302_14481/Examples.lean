module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Jana Lepšová,
   "Dumont-Thomas complement numeration systems for $\mathbb{Z}$", arXiv:2302.14481,
   https://arxiv.org/abs/2302.14481, DOI: https://doi.org/10.5281/zenodo.14340125. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14481.PeriodicWitnesses

/-!
# Concrete Worked Examples and Table 1 Certification

Formalization of all concrete numerical examples and tables from Labbé–Lepšová (`arXiv:2302.14481`):

* Section 1 (`fig:intro-tree`): `tail introMorphism 2 _ 0 n _` for `n = 0..5`.
* Example 3.10 (`ex:Tribo`): exact `tail List.tribMorphism p _ 0 n _` tables for depths
  `p = 1, 2, 3`.
* Example 4.6 & Section 5 (`tab:num_systems`): closed formulas `rep_xiNonPrim_pos` and
  `rep_xiNonPrim_neg` together with verification of all entries `-10..10` across all 7 columns
  (`α`, `β`, `γ`, `δ`, `τ`, `χ`, `ξ`) of Table 1.
* Example 7.4: `wMin_trib = [0, 0, 0]`, `wMax_trib = [0, 1, 1]`, `pad_tauTrib_table` for length
  `7` on `-10..10`, and `repZd_tauTrib_neg1_8`.

## Main declarations

* `tail_intro_two_table`, `tail_trib_one_table`, `tail_trib_two_table`, `tail_trib_three_table`.
* `rep_xiNonPrim_pos`, `rep_xiNonPrim_neg`, `rep_alphaTM_table`, `rep_betaTwoUnif_table`,
  `rep_gammaFib_table`, `rep_deltaFib_table`, `rep_tauTrib_table`, `rep_chiIntro_table`,
  `rep_xiNonPrim_table`.
* `wMin_trib`, `wMax_trib`, `pad_tauTrib_table`, `repZd_tauTrib_neg1_8`.

## Source correspondence

Corresponds to `main.tex`:
* Section 1 (`fig:intro-tree`, L252–307): `tail_intro_two_table`.
* Example 3.10 (`ex:Tribo`, L817–880): `tail_trib_one_table`, `tail_trib_two_table`,
  `tail_trib_three_table`.
* Example 4.6 (L1219–1318) & Section 5 (`sec:examples`, `tab:num_systems`, L1440–1560):
  `rep_xiNonPrim_pos`, `rep_xiNonPrim_neg`, `rep_alphaTM_table`, `rep_betaTwoUnif_table`,
  `rep_gammaFib_table`, `rep_deltaFib_table`, `rep_tauTrib_table`, `rep_chiIntro_table`,
  `rep_xiNonPrim_table`.
* Example 7.4 (L1838–1934): `wMin_trib`, `wMax_trib`, `pad_tauTrib_table`,
  `repZd_tauTrib_neg1_8`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_14481

open AutomaticSequence WordMorphism

private lemma val_zero_fin {n : ℕ} [NeZero n] : (0 : Fin n).val = 0 := Fin.val_zero n

private lemma val_one_fin {n : ℕ} [NeZero n] : (1 : Fin n).val = 1 % n := by
  rcases n with _ | _ | n
  · exact absurd rfl (NeZero.ne 0)
  · simp
  · simp [Nat.mod_eq_of_lt]

private lemma val_two_fin {n : ℕ} [NeZero n] : (2 : Fin n).val = 2 % n := by
  rcases n with _ | _ | _ | n
  · exact absurd rfl (NeZero.ne 0)
  · simp
  · simp
  · rfl

section IntroTreeExample

/-- Path labels `tail introMorphism 2 _ 0 n _` for `n = 0..5` at depth `p = 2`. -/
theorem tail_intro_two_table :
    ∀ entry ∈ ([(0, [0, 0]), (1, [0, 1]), (2, [0, 2]), (3, [1, 0]), (4, [2, 0]), (5, [2, 1])] :
        List (ℕ × List (Fin introMorphism.maxImageLen))),
      ∀ hn : entry.1 < (introMorphism.iterWord 0 2).length,
        tail introMorphism 2 (by decide) 0 entry.1 hn = entry.2 := by
  refine tail_table_of_check introMorphism_mapLetter 2 (by decide) 0 _ ?_
  simp only [List.map_cons, List.map_nil, val_zero_fin, val_one_fin, val_two_fin,
    maxImageLen_introMorphism]
  decide

end IntroTreeExample

section Example3_10

/-- Concrete `tail List.tribMorphism 1 _ 0 n _` values for `n = 0, 1` at depth `p = 1`. -/
theorem tail_trib_one_table :
    ∀ entry ∈ ([(0, [0]), (1, [1])] : List (ℕ × List (Fin List.tribMorphism.maxImageLen))),
      ∀ hn : entry.1 < (List.tribMorphism.iterWord 0 1).length,
        tail List.tribMorphism 1 (by decide) 0 entry.1 hn = entry.2 := by
  refine tail_table_of_check tribMorphism_mapLetter_aux 1 (by decide) 0 _ ?_
  simp only [List.map_cons, List.map_nil, val_zero_fin, val_one_fin, maxImageLen_tribMorphism]
  decide

/-- Concrete `tail List.tribMorphism 2 _ 0 n _` values for `n = 0..3` at depth `p = 2`. -/
theorem tail_trib_two_table :
    ∀ entry ∈ ([(0, [0, 0]), (1, [0, 1]), (2, [1, 0]), (3, [1, 1])] :
        List (ℕ × List (Fin List.tribMorphism.maxImageLen))),
      ∀ hn : entry.1 < (List.tribMorphism.iterWord 0 2).length,
        tail List.tribMorphism 2 (by decide) 0 entry.1 hn = entry.2 := by
  refine tail_table_of_check tribMorphism_mapLetter_aux 2 (by decide) 0 _ ?_
  simp only [List.map_cons, List.map_nil, val_zero_fin, val_one_fin, maxImageLen_tribMorphism]
  decide

/-- Concrete `tail List.tribMorphism 3 _ 0 n _` values for `n = 0..6` at depth `p = 3`. -/
theorem tail_trib_three_table :
    ∀ entry ∈ ([(0, [0, 0, 0]), (1, [0, 0, 1]), (2, [0, 1, 0]), (3, [0, 1, 1]),
          (4, [1, 0, 0]), (5, [1, 0, 1]), (6, [1, 1, 0])] :
        List (ℕ × List (Fin List.tribMorphism.maxImageLen))),
      ∀ hn : entry.1 < (List.tribMorphism.iterWord 0 3).length,
        tail List.tribMorphism 3 (by decide) 0 entry.1 hn = entry.2 := by
  refine tail_table_of_check tribMorphism_mapLetter_aux 3 (by decide) 0 _ ?_
  simp only [List.map_cons, List.map_nil, val_zero_fin, val_one_fin, maxImageLen_tribMorphism]
  decide

end Example3_10

section Example4_6AndTable1

/-- Closed formula for positive representations of `xiNonPrim` (`ρ`): for every `n ≥ 1`,
`rep_ξ(n) = 0 :: 1 :: 0^{n-1}`. -/
theorem rep_xiNonPrim_pos (n : ℕ) (hn : 1 ≤ n) :
    rep isSubstitution_nonPrimMorphism isTwoSidedPeriodic_xiNonPrim isGrowingSeed_xiNonPrim
        (n : ℤ) =
      0 :: 1 :: List.replicate (n - 1) 0 := by
  rw [rep_eq_repWithPeriod _ _ _ isTwoSidedPeriod_xiNonPrim twoSidedPeriod_xiNonPrim]
  let seq : Fin n → List (Fin 3) × Fin 3 := fun i ↦
    if i.1 = n - 1 then ([0], 2) else ([], 2)
  have hseq : nonPrimMorphism.IsLetterAdmissibleSeq (xiNonPrim 0) seq := by
    rw [xiNonPrim_zero]
    refine isLetterAdmissibleSeq_iff.mpr ⟨isAdmissibleSeq_iff.mpr fun i hi ↦ ?_, fun _ ↦ ?_⟩
    · have hlt : i.1 ≠ n - 1 := by omega
      have hnxt : nonPrimMorphism.mapLetter (seq ⟨i.1 + 1, hi⟩).2 = [2] := by
        dsimp only [seq]
        split_ifs <;> simp [nonPrimMorphism_mapLetter]
      simp [seq, hlt, hnxt]
    · simp [seq, nonPrimMorphism_mapLetter]
  have hne : ∃ i : Fin n, n - 1 ≤ i.1 ∧ (seq i).1 ≠ [] :=
    ⟨⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, le_rfl, by simp [seq]⟩
  have hsum : nonPrimMorphism.admissibleLengthSum seq = (n : ℤ).toNat := by
    have hsplit : n = (n - 1) + 1 := by omega
    rw [Int.toNat_natCast]
    let seq' : Fin ((n - 1) + 1) → List (Fin 3) × Fin 3 := fun j ↦ seq (Fin.cast hsplit.symm j)
    have hsum_cast : nonPrimMorphism.admissibleLengthSum seq =
        nonPrimMorphism.admissibleLengthSum seq' :=
      admissibleLengthSum_cast hsplit seq
    rw [hsum_cast, admissibleLengthSum_succ]
    have htop : (seq' ⟨n - 1, by omega⟩).1 = [0] := by simp [seq', seq]
    have hbot : ∀ j : Fin (n - 1), (seq' j.castSucc).1 = [] := fun j ↦ by
      have hj : j.1 ≠ n - 1 := by omega
      simp [seq', seq, hj]
    rw [htop, expand_singleton, ← iterWord_eq_mapLetter_pow, iterWord_nonPrimMorphism_zero,
      List.length_cons, List.length_replicate, admissibleLengthSum_def]
    have hz : ∑ j : Fin (n - 1),
        ((nonPrimMorphism.pow j.1).expand (seq' j.castSucc).1).length = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hbot j, expand_nil, List.length_nil]
    rw [hz, add_zero]
    omega
  rw [repWithPeriod_pos_eq_of_decomp isSubstitution_nonPrimMorphism isTwoSidedPeriod_xiNonPrim
    isGrowingSeed_xiNonPrim (by omega : (1 : ℤ) ≤ n) (one_dvd n) hn hseq hne hsum]
  refine congrArg₂ List.cons (Fin.ext (by simp)) ?_
  refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
  rw [length_admissibleDigits] at hj₁
  apply Fin.ext
  rw [getElem_admissibleDigits]
  cases j with
  | zero =>
    simp [seq, maxImageLen_nonPrimMorphism]
  | succ j =>
    have hne_top : n - 1 - (j + 1) ≠ n - 1 := by omega
    simp only [seq, hne_top, ↓reduceIte, List.length_nil]
    have hj_rep : j < (List.replicate (n - 1) (0 : Fin nonPrimMorphism.maxImageLen)).length := by
      simpa using hj₂
    rw [List.getElem_cons_succ, List.getElem_replicate]
    simp

/-- Closed formula for negative representations of `xiNonPrim` (`ρ`): for every `n ≥ 2`,
`rep_ξ(-n) = 1 :: 0^{n-1}`. -/
theorem rep_xiNonPrim_neg (n : ℕ) (hn : 2 ≤ n) :
    rep isSubstitution_nonPrimMorphism isTwoSidedPeriodic_xiNonPrim isGrowingSeed_xiNonPrim
        (-(n : ℤ)) =
      1 :: List.replicate (n - 1) 0 := by
  rw [rep_eq_repWithPeriod _ _ _ isTwoSidedPeriod_xiNonPrim twoSidedPeriod_xiNonPrim]
  let seq : Fin (n - 1) → List (Fin 3) × Fin 3 := fun _ ↦ ([], 2)
  have hseq : nonPrimMorphism.IsLetterAdmissibleSeq (xiNonPrim (-1)) seq := by
    rw [xiNonPrim_neg_one]
    refine isLetterAdmissibleSeq_iff.mpr ⟨isAdmissibleSeq_iff.mpr fun i _ ↦ ?_, fun _ ↦ ?_⟩
    · simp [seq, nonPrimMorphism_mapLetter]
    · simp [seq, nonPrimMorphism_mapLetter]
  have hcond : nonPrimMorphism.admissibleWord
      (fun j : Fin 1 ↦ seq ⟨(n - 1) - 1 + j.1, by omega⟩) ++
      [(seq ⟨(n - 1) - 1, by omega⟩).2] ≠ nonPrimMorphism.iterWord (xiNonPrim (-1)) 1 := by
    rw [xiNonPrim_neg_one, iterWord_one, nonPrimMorphism_mapLetter, admissibleWord_one]
    simp [seq]
  have hsum : nonPrimMorphism.admissibleLengthSum seq + (-(-(n : ℤ))).toNat =
      (nonPrimMorphism.iterWord (xiNonPrim (-1)) (n - 1)).length := by
    rw [xiNonPrim_neg_one, iterWord_nonPrimMorphism_one, List.length_append,
      List.length_replicate, List.length_singleton, admissibleLengthSum_def]
    have hz : ∑ j : Fin (n - 1), ((nonPrimMorphism.pow j.1).expand (seq j).1).length = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [seq]
    rw [hz, zero_add, Int.neg_neg, Int.toNat_natCast]
    omega
  rw [repWithPeriod_neg_eq_of_decomp isSubstitution_nonPrimMorphism isTwoSidedPeriod_xiNonPrim
    isGrowingSeed_xiNonPrim (by omega : -(n : ℤ) ≤ -2) (one_dvd _) (by omega)
    ⟨Nat.zero_lt_one, by omega⟩ hseq hcond hsum]
  refine congrArg₂ List.cons (Fin.ext (by simp [Nat.mod_eq_of_lt
    isSubstitution_nonPrimMorphism.two_le_maxImageLen])) ?_
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  rw [length_admissibleDigits] at hj₁
  apply Fin.ext
  rw [getElem_admissibleDigits, List.getElem_replicate]
  simp [seq]

/-- Concrete `rep` values for `alphaTM` (Thue–Morse `ψ_TM`, seed `a|a`, `p = 2`) across
`n ∈ [-10..10]`. -/
theorem rep_alphaTM_table :
    ∀ entry ∈ ([
      (10, [0, 1, 0, 1, 0]), (9, [0, 1, 0, 0, 1]), (8, [0, 1, 0, 0, 0]),
      (7, [0, 0, 1, 1, 1]), (6, [0, 0, 1, 1, 0]), (5, [0, 0, 1, 0, 1]),
      (4, [0, 0, 1, 0, 0]), (3, [0, 1, 1]), (2, [0, 1, 0]), (1, [0, 0, 1]),
      (0, [0]), (-1, [1]), (-2, [1, 1, 0]), (-3, [1, 0, 1]), (-4, [1, 0, 0]),
      (-5, [1, 1, 0, 1, 1]), (-6, [1, 1, 0, 1, 0]), (-7, [1, 1, 0, 0, 1]),
      (-8, [1, 1, 0, 0, 0]), (-9, [1, 0, 1, 1, 1]), (-10, [1, 0, 1, 1, 0])
    ] : List (ℤ × List (Fin thueMorseWordMorphism.maxImageLen))),
      rep isSubstitution_thueMorseWordMorphism isTwoSidedPeriodic_alphaTM isGrowingSeed_alphaTM
        entry.1 = entry.2 := by
  refine rep_table_of_check isSubstitution_thueMorseWordMorphism
    thueMorseWordMorphism_mapLetter isTwoSidedPeriodic_alphaTM isGrowingSeed_alphaTM
    isTwoSidedPeriod_alphaTM twoSidedPeriod_alphaTM _ ?_
  rw [alphaTM_zero, alphaTM_neg_one]
  simp only [List.map_cons, List.map_nil, val_zero_fin, val_one_fin,
    maxImageLen_thueMorseWordMorphism]
  decide

/-- Concrete `rep` values for `betaTwoUnif` (`twoUniformMorphism` `ψ_2`, seed `b|a`, `p = 1`)
across `n ∈ [-10..10]`. -/
theorem rep_betaTwoUnif_table :
    ∀ entry ∈ ([
      (10, [0, 1, 0, 1, 0]), (9, [0, 1, 0, 0, 1]), (8, [0, 1, 0, 0, 0]),
      (7, [0, 1, 1, 1]), (6, [0, 1, 1, 0]), (5, [0, 1, 0, 1]), (4, [0, 1, 0, 0]),
      (3, [0, 1, 1]), (2, [0, 1, 0]), (1, [0, 1]), (0, [0]), (-1, [1]),
      (-2, [1, 0]), (-3, [1, 0, 1]), (-4, [1, 0, 0]), (-5, [1, 0, 1, 1]),
      (-6, [1, 0, 1, 0]), (-7, [1, 0, 0, 1]), (-8, [1, 0, 0, 0]),
      (-9, [1, 0, 1, 1, 1]), (-10, [1, 0, 1, 1, 0])
    ] : List (ℤ × List (Fin twoUniformMorphism.maxImageLen))),
      rep isSubstitution_twoUniformMorphism isTwoSidedPeriodic_betaTwoUnif
        isGrowingSeed_betaTwoUnif entry.1 = entry.2 := by
  refine rep_table_of_check isSubstitution_twoUniformMorphism
    twoUniformMorphism_mapLetter isTwoSidedPeriodic_betaTwoUnif isGrowingSeed_betaTwoUnif
    isTwoSidedPeriod_betaTwoUnif twoSidedPeriod_betaTwoUnif _ ?_
  rw [betaTwoUnif_zero, betaTwoUnif_neg_one]
  simp only [List.map_cons, List.map_nil, val_zero_fin, val_one_fin,
    maxImageLen_twoUniformMorphism]
  decide

/-- Concrete `rep` values for `gammaFib` (Fibonacci `φ`, seed `b|a`, `p = 2`) across
`n ∈ [-10..10]`. -/
theorem rep_gammaFib_table :
    ∀ entry ∈ ([
      (10, [0, 0, 1, 0, 0, 1, 0]), (9, [0, 0, 1, 0, 0, 0, 1]),
      (8, [0, 0, 1, 0, 0, 0, 0]), (7, [0, 1, 0, 1, 0]), (6, [0, 1, 0, 0, 1]),
      (5, [0, 1, 0, 0, 0]), (4, [0, 0, 1, 0, 1]), (3, [0, 0, 1, 0, 0]),
      (2, [0, 1, 0]), (1, [0, 0, 1]), (0, [0]), (-1, [1]), (-2, [1, 0, 0]),
      (-3, [1, 0, 0, 1, 0]), (-4, [1, 0, 0, 0, 1]), (-5, [1, 0, 0, 0, 0]),
      (-6, [1, 0, 0, 1, 0, 1, 0]), (-7, [1, 0, 0, 1, 0, 0, 1]),
      (-8, [1, 0, 0, 1, 0, 0, 0]), (-9, [1, 0, 0, 0, 1, 0, 1]),
      (-10, [1, 0, 0, 0, 1, 0, 0])
    ] : List (ℤ × List (Fin WordMorphism.fibonacci.maxImageLen))),
      rep WordMorphism.isSubstitution_fibonacci isTwoSidedPeriodic_gammaFib
        isGrowingSeed_gammaFib entry.1 = entry.2 := by
  refine rep_table_of_check WordMorphism.isSubstitution_fibonacci
    WordMorphism.fibonacci_mapLetter isTwoSidedPeriodic_gammaFib isGrowingSeed_gammaFib
    isTwoSidedPeriod_gammaFib twoSidedPeriod_gammaFib _ ?_
  rw [gammaFib_zero, gammaFib_neg_one]
  simp only [List.map_cons, List.map_nil, val_zero_fin, val_one_fin, maxImageLen_fibonacci]
  decide

/-- Concrete `rep` values for `deltaFib` (Fibonacci `φ`, seed `a|a`, `p = 2`) across
`n ∈ [-10..10]`. -/
theorem rep_deltaFib_table :
    ∀ entry ∈ ([
      (10, [0, 0, 1, 0, 0, 1, 0]), (9, [0, 0, 1, 0, 0, 0, 1]),
      (8, [0, 0, 1, 0, 0, 0, 0]), (7, [0, 1, 0, 1, 0]), (6, [0, 1, 0, 0, 1]),
      (5, [0, 1, 0, 0, 0]), (4, [0, 0, 1, 0, 1]), (3, [0, 0, 1, 0, 0]),
      (2, [0, 1, 0]), (1, [0, 0, 1]), (0, [0]), (-1, [1]), (-2, [1, 0, 1]),
      (-3, [1, 0, 0]), (-4, [1, 0, 1, 0, 1]), (-5, [1, 0, 1, 0, 0]),
      (-6, [1, 0, 0, 1, 0]), (-7, [1, 0, 0, 0, 1]), (-8, [1, 0, 0, 0, 0]),
      (-9, [1, 0, 1, 0, 1, 0, 1]), (-10, [1, 0, 1, 0, 1, 0, 0])
    ] : List (ℤ × List (Fin WordMorphism.fibonacci.maxImageLen))),
      rep WordMorphism.isSubstitution_fibonacci isTwoSidedPeriodic_deltaFib
        isGrowingSeed_deltaFib entry.1 = entry.2 := by
  refine rep_table_of_check WordMorphism.isSubstitution_fibonacci
    WordMorphism.fibonacci_mapLetter isTwoSidedPeriodic_deltaFib isGrowingSeed_deltaFib
    isTwoSidedPeriod_deltaFib twoSidedPeriod_deltaFib _ ?_
  rw [deltaFib_zero, deltaFib_neg_one]
  simp only [List.map_cons, List.map_nil, val_zero_fin, val_one_fin, maxImageLen_fibonacci]
  decide

private def tauTribTableList : List (ℤ × List (Fin List.tribMorphism.maxImageLen)) := [
  (10, [0, 0, 0, 1, 0, 1, 1]), (9, [0, 0, 0, 1, 0, 1, 0]),
  (8, [0, 0, 0, 1, 0, 0, 1]), (7, [0, 0, 0, 1, 0, 0, 0]),
  (6, [0, 1, 1, 0]), (5, [0, 1, 0, 1]), (4, [0, 1, 0, 0]),
  (3, [0, 0, 1, 1]), (2, [0, 0, 1, 0]), (1, [0, 0, 0, 1]),
  (0, [0]), (-1, [1]), (-2, [1, 0, 1, 0]), (-3, [1, 0, 0, 1]),
  (-4, [1, 0, 0, 0]), (-5, [1, 0, 1, 0, 1, 1, 0]),
  (-6, [1, 0, 1, 0, 1, 0, 1]), (-7, [1, 0, 1, 0, 1, 0, 0]),
  (-8, [1, 0, 1, 0, 0, 1, 1]), (-9, [1, 0, 1, 0, 0, 1, 0]),
  (-10, [1, 0, 1, 0, 0, 0, 1])
]

/-- Concrete `rep` values for `tauTrib` (Tribonacci `ψ_T`, seed `c|a`, `p = 3`) across
`n ∈ [-10..10]`. -/
theorem rep_tauTrib_table :
    ∀ entry ∈ ([
      (10, [0, 0, 0, 1, 0, 1, 1]), (9, [0, 0, 0, 1, 0, 1, 0]),
      (8, [0, 0, 0, 1, 0, 0, 1]), (7, [0, 0, 0, 1, 0, 0, 0]),
      (6, [0, 1, 1, 0]), (5, [0, 1, 0, 1]), (4, [0, 1, 0, 0]),
      (3, [0, 0, 1, 1]), (2, [0, 0, 1, 0]), (1, [0, 0, 0, 1]),
      (0, [0]), (-1, [1]), (-2, [1, 0, 1, 0]), (-3, [1, 0, 0, 1]),
      (-4, [1, 0, 0, 0]), (-5, [1, 0, 1, 0, 1, 1, 0]),
      (-6, [1, 0, 1, 0, 1, 0, 1]), (-7, [1, 0, 1, 0, 1, 0, 0]),
      (-8, [1, 0, 1, 0, 0, 1, 1]), (-9, [1, 0, 1, 0, 0, 1, 0]),
      (-10, [1, 0, 1, 0, 0, 0, 1])
    ] : List (ℤ × List (Fin List.tribMorphism.maxImageLen))),
      rep isSubstitution_tribMorphism isTwoSidedPeriodic_tauTrib isGrowingSeed_tauTrib
        entry.1 = entry.2 := by
  refine rep_table_of_check isSubstitution_tribMorphism
    tribMorphism_mapLetter_aux isTwoSidedPeriodic_tauTrib isGrowingSeed_tauTrib
    isTwoSidedPeriod_tauTrib twoSidedPeriod_tauTrib _ ?_
  rw [tauTrib_zero, tauTrib_neg_one]
  simp only [List.map_cons, List.map_nil, val_zero_fin, val_one_fin, maxImageLen_tribMorphism]
  decide

/-- Concrete `rep` values for `chiIntro` (`introMorphism` `μ`, seed `c|a`, `p = 1`) across
`n ∈ [-10..10]`. -/
theorem rep_chiIntro_table :
    ∀ entry ∈ ([
      (10, [0, 2, 0, 2]), (9, [0, 2, 0, 1]), (8, [0, 2, 0, 0]),
      (7, [0, 1, 0, 1]), (6, [0, 1, 0, 0]), (5, [0, 2, 1]), (4, [0, 2, 0]),
      (3, [0, 1, 0]), (2, [0, 2]), (1, [0, 1]), (0, [0]), (-1, [1]),
      (-2, [1, 0]), (-3, [1, 0, 2]), (-4, [1, 0, 1]), (-5, [1, 0, 0]),
      (-6, [1, 0, 2, 1]), (-7, [1, 0, 2, 0]), (-8, [1, 0, 1, 0]),
      (-9, [1, 0, 0, 2]), (-10, [1, 0, 0, 1])
    ] : List (ℤ × List (Fin introMorphism.maxImageLen))),
      rep isSubstitution_introMorphism isTwoSidedPeriodic_chiIntro isGrowingSeed_chiIntro
        entry.1 = entry.2 := by
  refine rep_table_of_check isSubstitution_introMorphism
    introMorphism_mapLetter isTwoSidedPeriodic_chiIntro isGrowingSeed_chiIntro
    isTwoSidedPeriod_chiIntro twoSidedPeriod_chiIntro _ ?_
  rw [chiIntro_zero, chiIntro_neg_one]
  simp only [List.map_cons, List.map_nil, val_zero_fin, val_one_fin, val_two_fin,
    maxImageLen_introMorphism]
  decide

/-- Concrete `rep` values for `xiNonPrim` (`nonPrimMorphism` `ρ`, seed `b|a`, `p = 1`) across
`n ∈ [-10..10]`, instantiated from `rep_xiNonPrim_pos`, `rep_xiNonPrim_neg`, `rep_zero`, and
`rep_neg_one`. -/
theorem rep_xiNonPrim_table :
    ∀ entry ∈ ([
      (10, 0 :: 1 :: List.replicate 9 0), (9, 0 :: 1 :: List.replicate 8 0),
      (8, 0 :: 1 :: List.replicate 7 0), (7, 0 :: 1 :: List.replicate 6 0),
      (6, 0 :: 1 :: List.replicate 5 0), (5, 0 :: 1 :: List.replicate 4 0),
      (4, 0 :: 1 :: List.replicate 3 0), (3, [0, 1, 0, 0]), (2, [0, 1, 0]),
      (1, [0, 1]), (0, [0]), (-1, [1]), (-2, [1, 0]), (-3, [1, 0, 0]),
      (-4, [1, 0, 0, 0]), (-5, 1 :: List.replicate 4 0), (-6, 1 :: List.replicate 5 0),
      (-7, 1 :: List.replicate 6 0), (-8, 1 :: List.replicate 7 0),
      (-9, 1 :: List.replicate 8 0), (-10, 1 :: List.replicate 9 0)
    ] : List (ℤ × List (Fin nonPrimMorphism.maxImageLen))),
      rep isSubstitution_nonPrimMorphism isTwoSidedPeriodic_xiNonPrim isGrowingSeed_xiNonPrim
        entry.1 = entry.2 := by
  intro entry hentry
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rep_xiNonPrim_pos 10 (by decide)
  · exact rep_xiNonPrim_pos 9 (by decide)
  · exact rep_xiNonPrim_pos 8 (by decide)
  · exact rep_xiNonPrim_pos 7 (by decide)
  · exact rep_xiNonPrim_pos 6 (by decide)
  · exact rep_xiNonPrim_pos 5 (by decide)
  · exact rep_xiNonPrim_pos 4 (by decide)
  · simpa using rep_xiNonPrim_pos 3 (by decide)
  · simpa using rep_xiNonPrim_pos 2 (by decide)
  · simpa using rep_xiNonPrim_pos 1 (by decide)
  · rw [rep_zero]
    exact congrArg (· :: []) (Fin.ext (by simp))
  · rw [rep_neg_one]
    exact congrArg (· :: []) (Fin.ext (by simp [Nat.mod_eq_of_lt
      isSubstitution_nonPrimMorphism.two_le_maxImageLen]))
  · simpa using rep_xiNonPrim_neg 2 (by decide)
  · simpa using rep_xiNonPrim_neg 3 (by decide)
  · simpa using rep_xiNonPrim_neg 4 (by decide)
  · exact rep_xiNonPrim_neg 5 (by decide)
  · exact rep_xiNonPrim_neg 6 (by decide)
  · exact rep_xiNonPrim_neg 7 (by decide)
  · exact rep_xiNonPrim_neg 8 (by decide)
  · exact rep_xiNonPrim_neg 9 (by decide)
  · exact rep_xiNonPrim_neg 10 (by decide)

end Example4_6AndTable1

section Example7_4

/-- Neutral minimum word `W_min = [0, 0, 0]` for Tribonacci with `p = 3`. -/
theorem wMin_trib :
    wMin List.tribMorphism isSubstitution_tribMorphism.nonErasing 3 (by decide) 0 = [0, 0, 0] := by
  rw [wMin_eq_replicate isSubstitution_tribMorphism]
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  apply Fin.ext
  have hj3 : j < 3 := by simpa using hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp

/-- Neutral maximum word `W_max = [0, 1, 1]` for Tribonacci with `p = 3` and seed `c = 2`. -/
theorem wMax_trib :
    wMax List.tribMorphism isSubstitution_tribMorphism.nonErasing 3 (by decide) 2 = [0, 1, 1] := by
  rw [wMax_def]
  have hlen : (List.tribMorphism.iterWord 2 3).length = 4 := by decide
  have hcheck : checkTailNat
      (fun a : Fin 3 ↦ match a.1 with | 0 => [0, 1] | 1 => [0, 2] | _ => [0]) 3 2
      (4 - 1, ([0, 1, 1] : List (Fin List.tribMorphism.maxImageLen)).map Fin.val) = true := by
    simp only [List.map_cons, List.map_nil, val_zero_fin, val_one_fin, maxImageLen_tribMorphism]
    decide
  have ht := tail_eq_of_checkTailNat tribMorphism_mapLetter_aux 3 (by decide) 2 hcheck
    (by rw [hlen]; decide)
  simpa [hlen] using ht

private def pad7List (w : List ℕ) : List ℕ :=
  match w with
  | [] => []
  | d :: v =>
    let m := (7 - (v.length + 1)) / 3
    if d = 0 then 0 :: ((List.replicate m [0, 0, 0]).flatten ++ v)
    else if d = 1 then 1 :: ((List.replicate m [0, 1, 1]).flatten ++ v)
    else d :: v

private lemma pad_trib_eq_of_eq {n : ℤ} {repW padW : List (Fin List.tribMorphism.maxImageLen)}
    (hrep : rep isSubstitution_tribMorphism isTwoSidedPeriodic_tauTrib
      isGrowingSeed_tauTrib n = repW)
    (hcheck : pad7List (repW.map Fin.val) = padW.map Fin.val) :
    pad List.tribMorphism isSubstitution_tribMorphism 3 (by decide) (tauTrib (-1)) (tauTrib 0) 7
        (rep isSubstitution_tribMorphism isTwoSidedPeriodic_tauTrib isGrowingSeed_tauTrib n) =
      padW := by
  rw [hrep, tauTrib_neg_one, tauTrib_zero]
  rcases repW with _ | ⟨d, v⟩
  · have hacc := (mem_accepts_twoSidedAutomaton_iff List.tribMorphism
        isSubstitution_tribMorphism _ _).mp
      (rep_mem_accepts_twoSidedAutomaton isSubstitution_tribMorphism
        isTwoSidedPeriodic_tauTrib isGrowingSeed_tauTrib n)
    rw [hrep] at hacc
    rcases hacc with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> simp at h
  · by_cases hd0 : d.1 = 0
    · have hd : d = digitZero isSubstitution_tribMorphism := Fin.ext (by simp [hd0])
      subst hd
      rw [pad_zero_cons, wMin_trib]
      refine List.map_injective_iff.mpr Fin.val_injective ?_
      rw [← hcheck]
      simp [pad7List, List.map_flatten, List.map_replicate]
    · have hd_lt : d.1 < 2 := Nat.lt_of_lt_of_eq d.isLt maxImageLen_tribMorphism
      have hd1 : d.1 = 1 := by omega
      have hd : d = digitOne isSubstitution_tribMorphism := Fin.ext (by simp [hd1])
      subst hd
      rw [pad_one_cons, wMax_trib]
      refine List.map_injective_iff.mpr Fin.val_injective ?_
      rw [← hcheck]
      simp [pad7List, List.map_flatten, List.map_replicate, Nat.mod_eq_of_lt
        isSubstitution_tribMorphism.two_le_maxImageLen]

private def tauTribPad7TableList :
    List (ℤ × List (Fin List.tribMorphism.maxImageLen)) := [
  (10, [0, 0, 0, 1, 0, 1, 1]), (9, [0, 0, 0, 1, 0, 1, 0]),
  (8, [0, 0, 0, 1, 0, 0, 1]), (7, [0, 0, 0, 1, 0, 0, 0]),
  (6, [0, 0, 0, 0, 1, 1, 0]), (5, [0, 0, 0, 0, 1, 0, 1]),
  (4, [0, 0, 0, 0, 1, 0, 0]), (3, [0, 0, 0, 0, 0, 1, 1]),
  (2, [0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 1]),
  (0, [0, 0, 0, 0, 0, 0, 0]), (-1, [1, 0, 1, 1, 0, 1, 1]),
  (-2, [1, 0, 1, 1, 0, 1, 0]), (-3, [1, 0, 1, 1, 0, 0, 1]),
  (-4, [1, 0, 1, 1, 0, 0, 0]), (-5, [1, 0, 1, 0, 1, 1, 0]),
  (-6, [1, 0, 1, 0, 1, 0, 1]), (-7, [1, 0, 1, 0, 1, 0, 0]),
  (-8, [1, 0, 1, 0, 0, 1, 1]), (-9, [1, 0, 1, 0, 0, 1, 0]),
  (-10, [1, 0, 1, 0, 0, 0, 1])
]

/-- Concrete length-`7` padded values `pad_7(rep_τ(n))` for all `n ∈ [-10..10]`. -/
theorem pad_tauTrib_table :
    ∀ entry ∈ ([
      (10, [0, 0, 0, 1, 0, 1, 1]), (9, [0, 0, 0, 1, 0, 1, 0]),
      (8, [0, 0, 0, 1, 0, 0, 1]), (7, [0, 0, 0, 1, 0, 0, 0]),
      (6, [0, 0, 0, 0, 1, 1, 0]), (5, [0, 0, 0, 0, 1, 0, 1]),
      (4, [0, 0, 0, 0, 1, 0, 0]), (3, [0, 0, 0, 0, 0, 1, 1]),
      (2, [0, 0, 0, 0, 0, 1, 0]), (1, [0, 0, 0, 0, 0, 0, 1]),
      (0, [0, 0, 0, 0, 0, 0, 0]), (-1, [1, 0, 1, 1, 0, 1, 1]),
      (-2, [1, 0, 1, 1, 0, 1, 0]), (-3, [1, 0, 1, 1, 0, 0, 1]),
      (-4, [1, 0, 1, 1, 0, 0, 0]), (-5, [1, 0, 1, 0, 1, 1, 0]),
      (-6, [1, 0, 1, 0, 1, 0, 1]), (-7, [1, 0, 1, 0, 1, 0, 0]),
      (-8, [1, 0, 1, 0, 0, 1, 1]), (-9, [1, 0, 1, 0, 0, 1, 0]),
      (-10, [1, 0, 1, 0, 0, 0, 1])
    ] : List (ℤ × List (Fin List.tribMorphism.maxImageLen))),
      pad List.tribMorphism isSubstitution_tribMorphism 3 (by decide) (tauTrib (-1)) (tauTrib 0) 7
          (rep isSubstitution_tribMorphism isTwoSidedPeriodic_tauTrib
            isGrowingSeed_tauTrib entry.1) =
        entry.2 := by
  have hall : (List.zipWith (fun a b ↦ (a.1 == b.1) &&
      (pad7List (a.2.map Fin.val) == b.2.map Fin.val))
      tauTribTableList tauTribPad7TableList).all id = true := by
    simp only [tauTribTableList, tauTribPad7TableList, List.zipWith_cons_cons,
      List.zipWith_nil_left, List.all_cons, List.all_nil, List.map_cons, List.map_nil,
      val_zero_fin, val_one_fin, maxImageLen_tribMorphism]
    decide
  intro entry hentry
  change entry ∈ tauTribPad7TableList at hentry
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hentry
  have hzip_len : (List.zipWith (fun a b ↦ (a.1 == b.1) &&
      (pad7List (a.2.map Fin.val) == b.2.map Fin.val))
      tauTribTableList tauTribPad7TableList).length = tauTribPad7TableList.length := by
    dsimp only [tauTribTableList, tauTribPad7TableList]
    decide
  have hmem_zip := List.getElem_mem (hidx.trans_eq hzip_len.symm)
  rw [List.all_eq_true] at hall
  have helem := hall _ hmem_zip
  rw [List.getElem_zipWith] at helem
  simp only [id_eq, Bool.and_eq_true, beq_iff_eq] at helem
  have hmem_rep : tauTribTableList[idx] ∈ ([
      (10, [0, 0, 0, 1, 0, 1, 1]), (9, [0, 0, 0, 1, 0, 1, 0]),
      (8, [0, 0, 0, 1, 0, 0, 1]), (7, [0, 0, 0, 1, 0, 0, 0]),
      (6, [0, 1, 1, 0]), (5, [0, 1, 0, 1]), (4, [0, 1, 0, 0]),
      (3, [0, 0, 1, 1]), (2, [0, 0, 1, 0]), (1, [0, 0, 0, 1]),
      (0, [0]), (-1, [1]), (-2, [1, 0, 1, 0]), (-3, [1, 0, 0, 1]),
      (-4, [1, 0, 0, 0]), (-5, [1, 0, 1, 0, 1, 1, 0]),
      (-6, [1, 0, 1, 0, 1, 0, 1]), (-7, [1, 0, 1, 0, 1, 0, 0]),
      (-8, [1, 0, 1, 0, 0, 1, 1]), (-9, [1, 0, 1, 0, 0, 1, 0]),
      (-10, [1, 0, 1, 0, 0, 0, 1])
    ] : List (ℤ × List (Fin List.tribMorphism.maxImageLen))) := by
    change tauTribTableList[idx] ∈ tauTribTableList
    exact List.getElem_mem _
  have hrep : rep isSubstitution_tribMorphism isTwoSidedPeriodic_tauTrib isGrowingSeed_tauTrib
      tauTribPad7TableList[idx].1 = tauTribTableList[idx].2 := by
    simpa [helem.1] using rep_tauTrib_table tauTribTableList[idx] hmem_rep
  exact pad_trib_eq_of_eq hrep helem.2

/-- Exact `ℤ^2` Tribonacci representation of `(-1, 8)`, with coordinate projections
`[1, 0, 1, 1, 0, 1, 1]` and `[0, 0, 0, 1, 0, 0, 1]`. -/
theorem repZd_tauTrib_neg1_8 :
    (repZd isSubstitution_tribMorphism isTwoSidedPeriodic_tauTrib isGrowingSeed_tauTrib
        ![-1, 8]).map (· 0) = [1, 0, 1, 1, 0, 1, 1] ∧
      (repZd isSubstitution_tribMorphism isTwoSidedPeriodic_tauTrib isGrowingSeed_tauTrib
        ![-1, 8]).map (· 1) = [0, 0, 0, 1, 0, 0, 1] := by
  have hneg1 :
      rep isSubstitution_tribMorphism isTwoSidedPeriodic_tauTrib isGrowingSeed_tauTrib (-1) =
        [1] := rep_tauTrib_table (-1, [1]) (List.mem_iff_getElem.mpr ⟨11, by simp, rfl⟩)
  have h8 :
      rep isSubstitution_tribMorphism isTwoSidedPeriodic_tauTrib isGrowingSeed_tauTrib 8 =
        [0, 0, 0, 1, 0, 0, 1] :=
    rep_tauTrib_table (8, [0, 0, 0, 1, 0, 0, 1]) (List.mem_iff_getElem.mpr ⟨2, by simp, rfl⟩)
  have hrep_eq : ∀ z : ℤ,
      repWithPeriod isSubstitution_tribMorphism 3 isTwoSidedPeriod_tauTrib
          isGrowingSeed_tauTrib z =
        rep isSubstitution_tribMorphism isTwoSidedPeriodic_tauTrib isGrowingSeed_tauTrib z :=
    fun z ↦ (rep_eq_repWithPeriod isSubstitution_tribMorphism isTwoSidedPeriodic_tauTrib
      isGrowingSeed_tauTrib isTwoSidedPeriod_tauTrib twoSidedPeriod_tauTrib z).symm
  have hsup : (Finset.univ.sup fun j : Fin 2 ↦
      (repWithPeriod isSubstitution_tribMorphism 3 isTwoSidedPeriod_tauTrib
        isGrowingSeed_tauTrib (![-1, 8] j)).length) = 7 := by
    refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) ?_
    · rcases j with ⟨_ | _ | j, hj⟩
      · simp [hrep_eq, hneg1]
      · simp [hrep_eq, h8]
      · omega
    · exact le_trans (by simp [hrep_eq, h8])
        (Finset.le_sup (f := fun j : Fin 2 ↦
          (repWithPeriod isSubstitution_tribMorphism 3 isTwoSidedPeriod_tauTrib
            isGrowingSeed_tauTrib (![-1, 8] j)).length) (Finset.mem_univ 1))
  rw [repZd_eq_repZdWithPeriod isSubstitution_tribMorphism isTwoSidedPeriodic_tauTrib
    isGrowingSeed_tauTrib isTwoSidedPeriod_tauTrib twoSidedPeriod_tauTrib]
  have hp0 := map_coord_repZdWithPeriod (d := 2) isSubstitution_tribMorphism 3
    (fun _ ↦ isTwoSidedPeriod_tauTrib) (fun _ ↦ isGrowingSeed_tauTrib) ![-1, 8] 0
  have hp1 := map_coord_repZdWithPeriod (d := 2) isSubstitution_tribMorphism 3
    (fun _ ↦ isTwoSidedPeriod_tauTrib) (fun _ ↦ isGrowingSeed_tauTrib) ![-1, 8] 1
  rw [hsup] at hp0 hp1
  have hpad0 := pad_tauTrib_table (-1, [1, 0, 1, 1, 0, 1, 1])
    (List.mem_iff_getElem.mpr ⟨11, by simp, rfl⟩)
  have hpad1 := pad_tauTrib_table (8, [0, 0, 0, 1, 0, 0, 1])
    (List.mem_iff_getElem.mpr ⟨2, by simp, rfl⟩)
  rw [← hrep_eq] at hpad0 hpad1
  exact ⟨hp0.trans hpad0, hp1.trans hpad1⟩

end Example7_4

end Papers.arxiv_2302_14481
