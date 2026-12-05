module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Adi
   Shraibman, "The Strength of Equality Oracles in Communication", lipics-itcs-2023-89, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.89. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_89.Bollobas
public import Papers.lipics_itcs_2023_89.Blocky
public import Papers.lipics_itcs_2023_89.BinaryGamma2
public import Papers.lipics_itcs_2023_89.EqualityChar
public import Papers.lipics_itcs_2023_89.EqSim
public import Papers.lipics_itcs_2023_89.SinkXor
public import Papers.lipics_itcs_2023_89.MaxRect

/-!
# The Strength of Equality Oracles in Communication (`lipics-itcs-2023-89`)

Root barrel module exporting the complete Lean 4 formalization of Toniann Pitassi, Morgan
Shirley, and Adi Shraibman, *"The Strength of Equality Oracles in Communication"* (LIPIcs ITCS
2023), together with concrete intended-domain non-vacuity witnesses.
-/

public section

namespace Papers.lipics_itcs_2023_89

open Cslib Cslib.Communication

/-- Intended-domain non-vacuity witness for blocky matrices and binary factorization norm:
the boolean equality matrix `idEq` is blocky, admits a 1-block cover, has exact binary
factorization norm `gamma2B (toNatMat idEq) = 1`, and is non-constant (`true` on equal inputs,
`false` on distinct inputs). -/
theorem nonVacuity_blocky_witness :
    let idEq : Bool → Bool → Bool := fun x y => decide (x = y)
    IsBlocky idEq ∧ blockyCoverNum idEq ≤ 1 ∧ gamma2B (toNatMat idEq) = 1 ∧
      idEq false false = true ∧ idEq false true = false := by
  intro idEq
  refine ⟨isBlocky_eq Bool, ?_, ?_, by decide, by decide⟩
  · change blockyCoverNum idEq ≤ ((1 : ℕ) : ℕ∞)
    rw [blockyCoverNum_le_iff]
    refine ⟨fun _ => idEq, fun _ => isBlocky_eq Bool, fun x y => ?_⟩
    simp
  · exact lemma17_gamma2B_eq_one_of_isBlocky_ne_zero (isBlocky_eq Bool) ⟨false, false, by decide⟩

/-- Intended-domain non-vacuity witness for the 6-coordinate Integer Inner Product family
`iip6Family`: at input length `n = 18`, `iip6Family 18` achieves `maxRect ≥ 8 / 3`, has
`existsEqComplexity ≥ 2` and `¬(npEqComplexity (iip6Family 18) ≤ 0)`, belongs to `ClasscoRPcc`,
and witnesses `¬(ClasscoRPcc ⊆ ClassNPEQcc)`. -/
theorem nonVacuity_iip6_witness :
    (8 : ℝ) / 3 ≤ maxRect (iip6Family 18) ∧
      ((2 : ℕ) : ℕ∞) ≤ existsEqComplexity (iip6Family 18) ∧
      ¬(npEqComplexity (iip6Family 18) ≤ 0) ∧
      iip6Family ∈ ClasscoRPcc ∧
      ¬(ClasscoRPcc ⊆ ClassNPEQcc) := by
  have hmr : (8 : ℝ) / 3 ≤ maxRect (iip6Family 18) := by
    simpa [Nat.reduceDiv, Nat.reducePow] using iip6Family_maxRect_ge 18
  obtain ⟨hlb1, hlb2⟩ := theorem5_iip6Family_lower_bounds 18
  have hlb1' : ((2 : ℕ) : ℕ∞) ≤ existsEqComplexity (iip6Family 18) := by
    simpa [Nat.reduceDiv] using hlb1
  have hnot0 : ¬(npEqComplexity (iip6Family 18) ≤ 0) := by
    intro hc
    have := hlb2 0 hc
    omega
  exact ⟨hmr, hlb1', hnot0, theorem28_iip6Family_coRp_and_maxRect.1, theorem5_separations.1⟩

/-- Intended-domain non-vacuity witness for the tournament sink-XOR problem: `sinkXor 3` admits a
3-bit `U·EQ^{cc}` protocol (`Lemma 26`), takes value `true` on the transitive tournament,
satisfies the unconditional `coMA^{cc}` lower bound `¬(coMaComplexity (sinkXor 1638400) ≤ 0)`,
and `sinkXorFamily ∈ ClassUPEQcc \ ClasscoMAcc` witnesses `ClassUPEQcc ≠ ClassPEQcc`. -/
theorem nonVacuity_sinkXor_witness :
    uEqComplexity (sinkXor 3) ≤ 3 ∧
      (∃ x y : BitString (Nat.choose 3 2), sinkXor 3 x y = true) ∧
      ¬(coMaComplexity (sinkXor 1638400) ≤ 0) ∧
      sinkXorFamily ∈ ClassUPEQcc ∧
      sinkXorFamily ∉ ClasscoMAcc ∧
      ClassPEQcc ≠ ClassUPEQcc := by
  have hle3 : uEqComplexity (sinkXor 3) ≤ 3 := by
    have hc : Nat.clog 2 3 = 2 := by
      refine le_antisymm (Nat.clog_le_of_le_pow (by decide)) ?_
      by_contra hlt
      have hle1 : Nat.clog 2 3 ≤ 1 := by omega
      have hpow := (Nat.le_pow_clog one_lt_two 3).trans (Nat.pow_le_pow_right (by omega) hle1)
      omega
    have h26 := lemma26_uEqComplexity_sinkXor_le 3
    rw [hc] at h26
    exact_mod_cast h26
  have htrue : ∃ x y : BitString (Nat.choose 3 2), sinkXor 3 x y = true :=
    ⟨fun _ => true, fun _ => false, sinkXor_true_false_eq_true 3 (by omega)⟩
  have hlb : ¬(coMaComplexity (sinkXor 1638400) ≤ 0) :=
    coMaComplexity_sinkXor_ge 1638400 0 (by norm_num)
  exact ⟨hle3, htrue, hlb, sinkXorFamily_mem_classUPEQcc,
    sinkXorFamily_not_mem_classcoMAcc, theorem4_classPEQcc_ne_classUPEQcc⟩

end Papers.lipics_itcs_2023_89

end
