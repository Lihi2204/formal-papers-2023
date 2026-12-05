module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Wills, Ting-Chun Lin, Min-Hsiu Hsieh,
   "General Distance Balancing for Quantum Locally Testable Codes", arXiv:2305.00689,
   https://arxiv.org/abs/2305.00689. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import Papers.arxiv_2305_00689.Defs
public import Papers.arxiv_2305_00689.QuantumLTC

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The `[[4, 2, 2]]` CSS Code Witness and Disproof of Literal Lemma 2.1 Converse

This file constructs the `[[4, 2, 2]]` CSS code `fourTwoTwoCSS` (`hX = hZ = (1 1 1 1)`) and
proves:

* Its exact parameters: commutativity, `logicalDim = 2`, `cssLocality = 4`, `xDist = zDist = 2`,
  classical component soundness `4`, and quantum soundness `2`.
* `componentSoundness_converse_counterexample`: a strict disproof of the literal converse of
  Lemma 2.1 (`\label{componentSoundness}`, `main.tex:235`), which omitted the check-ratio factor
  `min |C_X| |C_Z| / (|C_X| + |C_Z|)` (`1/2` when `|C_X| = |C_Z|`).

## Main definitions

* `Papers.arxiv_2305_00689.fourTwoTwoCheck`: the `(1 1 1 1)` single-row parity-check matrix.
* `Papers.arxiv_2305_00689.fourTwoTwoCSS`: the `[[4, 2, 2]]` CSS code.

## Main results

* `Papers.arxiv_2305_00689.logicalDim_fourTwoTwoCSS`
* `Papers.arxiv_2305_00689.cssLocality_fourTwoTwoCSS`
* `Papers.arxiv_2305_00689.dist_fourTwoTwoCSS`
* `Papers.arxiv_2305_00689.isClassicalLTC_fourTwoTwoCheck`
* `Papers.arxiv_2305_00689.isQuantumLTC_fourTwoTwoCSS_two`
* `Papers.arxiv_2305_00689.componentSoundness_converse_counterexample`
-/

public section

namespace Papers.arxiv_2305_00689

open Matrix QuantumCoding TauCeti
open scoped BigOperators

/-- The all-ones single-row parity-check matrix `(1 1 1 1)` of length `4`. -/
def fourTwoTwoCheck : Matrix (Fin 1) (Fin 4) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- The `[[4, 2, 2]]` CSS code with `hX = hZ = (1 1 1 1)`. -/
def fourTwoTwoCSS : CSSCode (Fin 4) (Fin 1) (Fin 1) where
  hX := fourTwoTwoCheck
  hZ := fourTwoTwoCheck

/-- The `X`-check matrix of `fourTwoTwoCSS` is `fourTwoTwoCheck`. -/
@[simp]
theorem fourTwoTwoCSS_hX : fourTwoTwoCSS.hX = fourTwoTwoCheck := by rfl

/-- The `Z`-check matrix of `fourTwoTwoCSS` is `fourTwoTwoCheck`. -/
@[simp]
theorem fourTwoTwoCSS_hZ : fourTwoTwoCSS.hZ = fourTwoTwoCheck := by rfl

/-- The `[[4, 2, 2]]` CSS code satisfies CSS commutativity `hX * hZᵀ = 0`. -/
theorem fourTwoTwoCSS_commutes : fourTwoTwoCSS.Commutes := by
  rw [CSSCode.commutes_iff]
  ext i j
  fin_cases i; fin_cases j
  decide

/-- The parity-check matrix `fourTwoTwoCheck` has rank `1`. -/
theorem rank_fourTwoTwoCheck : fourTwoTwoCheck.rank = 1 := by
  have hle : fourTwoTwoCheck.rank ≤ 1 := by
    simpa using Matrix.rank_le_height fourTwoTwoCheck
  have hne : fourTwoTwoCheck.rank ≠ 0 := by
    intro h0
    have hfin : Module.finrank (ZMod 2) fourTwoTwoCheck.generatedBy = 0 := by
      rw [Matrix.finrank_generatedBy, h0]
    have hbot : fourTwoTwoCheck.generatedBy = ⊥ :=
      Submodule.finrank_eq_zero.mp hfin
    have hrow : fourTwoTwoCheck.row 0 ∈ fourTwoTwoCheck.generatedBy := by
      rw [Matrix.mem_generatedBy_iff]
      exact ⟨fun _ ↦ 1, by ext q; simp [Matrix.vecMul, dotProduct, fourTwoTwoCheck]⟩
    rw [hbot, Submodule.mem_bot] at hrow
    have h1 : fourTwoTwoCheck 0 0 = 0 := congrFun hrow 0
    have h2 : fourTwoTwoCheck 0 0 = 1 := rfl
    rw [h2] at h1
    exact one_ne_zero h1
  omega

/-- The `[[4, 2, 2]]` CSS code encodes `2` logical qubits. -/
theorem logicalDim_fourTwoTwoCSS : fourTwoTwoCSS.logicalDim = 2 := by
  change Fintype.card (Fin 4) - fourTwoTwoCheck.rank - fourTwoTwoCheck.rank = 2
  rw [rank_fourTwoTwoCheck, Fintype.card_fin]

/-- The `[[4, 2, 2]]` CSS code has locality `4`. -/
theorem cssLocality_fourTwoTwoCSS : cssLocality fourTwoTwoCSS = 4 := by
  have hrow : ∀ e : Fin 1, hammingNorm (fourTwoTwoCheck.row e) = 4 := fun e ↦ by
    fin_cases e; decide
  have hcol : ∀ v : Fin 4, hammingNorm (fourTwoTwoCheck.col v) = 1 := fun v ↦ by
    fin_cases v <;> decide
  have hcl : classicalLocality fourTwoTwoCheck = 4 := by
    apply le_antisymm
    · rw [classicalLocality_le_iff]
      exact ⟨fun e ↦ (hrow e).le, fun v ↦ (hcol v).trans_le (by decide)⟩
    · have h0 := hammingNorm_row_le_classicalLocality fourTwoTwoCheck 0
      rw [hrow 0] at h0
      exact h0
  rw [cssLocality_eq_max, fourTwoTwoCSS_hX, fourTwoTwoCSS_hZ, hcl, max_self]

/-- The `[[4, 2, 2]]` CSS code has `X`-distance `2` and `Z`-distance `2`. -/
theorem dist_fourTwoTwoCSS : fourTwoTwoCSS.xDist = 2 ∧ fourTwoTwoCSS.zDist = 2 := by
  have hmem_iff : ∀ v : Fin 4 → ZMod 2, v ∈ fourTwoTwoCheck.checkedBy ↔ ∑ i : Fin 4, v i = 0 :=
    fun v ↦ by
      rw [Matrix.mem_checkedBy_iff]
      constructor
      · intro h; simpa [fourTwoTwoCheck, Matrix.mulVec, dotProduct] using congrFun h 0
      · intro h; ext i; fin_cases i; simpa [fourTwoTwoCheck, Matrix.mulVec, dotProduct] using h
  have hstab_iff : ∀ v : Fin 4 → ZMod 2,
      v ∈ fourTwoTwoCheck.generatedBy ↔ v = 0 ∨ v = fun _ ↦ 1 := fun v ↦ by
    rw [Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, rfl⟩
      rcases zmod2_eq_zero_or_one (a 0) with h0 | h1
      · left; ext i; simp [Matrix.vecMul, dotProduct, fourTwoTwoCheck, h0]
      · right; ext i; simp [Matrix.vecMul, dotProduct, fourTwoTwoCheck, h1]
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨fun _ ↦ 1, by ext i; simp [Matrix.vecMul, dotProduct, fourTwoTwoCheck]⟩
  have hge2 : (2 : ℕ∞) ≤ fourTwoTwoCSS.xDistENat := by
    rw [CSSCode.le_xDistENat_iff]
    intro v hvN hvS
    have hv0 : v ≠ 0 := fun h ↦ hvS ((hstab_iff v).mpr (Or.inl h))
    have hsum : ∑ i : Fin 4, v i = 0 := (hmem_iff v).mp hvN
    have hne1 : hammingNorm v ≠ 1 := by
      intro h1
      have hcard : (Finset.univ.filter fun i : Fin 4 ↦ v i ≠ 0).card = 1 := h1
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
      have hv_single : ∑ i : Fin 4, v i = v i₀ := by
        rw [Finset.sum_eq_single i₀]
        · intro j _ hji
          by_contra hne
          have hjmem : j ∈ Finset.univ.filter (fun i : Fin 4 ↦ v i ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          rw [hi₀, Finset.mem_singleton] at hjmem
          exact hji hjmem
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have hi₀_ne : v i₀ ≠ 0 := by
        have : i₀ ∈ Finset.univ.filter (fun i : Fin 4 ↦ v i ≠ 0) := by rw [hi₀]; simp
        exact (Finset.mem_filter.mp this).2
      rw [hv_single] at hsum
      exact hi₀_ne hsum
    have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv0
    exact_mod_cast (by omega : 2 ≤ hammingNorm v)
  have hle2 : fourTwoTwoCSS.xDistENat ≤ 2 := by
    let w : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
    have hwN : w ∈ fourTwoTwoCSS.xNormalizerCode := (hmem_iff w).mpr (by decide)
    have hwS : w ∉ fourTwoTwoCSS.xStabilizerCode := by
      intro h
      rcases (hstab_iff w).mp h with h0 | h1
      · exact absurd (congrFun h0 0) (by decide)
      · exact absurd (congrFun h1 2) (by decide)
    have hwt : hammingNorm w = 2 := by decide
    have hle := CSSCode.xDistENat_le_hammingNorm hwN hwS
    rwa [hwt] at hle
  have hxENat : fourTwoTwoCSS.xDistENat = 2 := le_antisymm hle2 hge2
  have hx : fourTwoTwoCSS.xDist = 2 := by
    rw [CSSCode.xDist_def, hxENat]; rfl
  have hz : fourTwoTwoCSS.zDist = 2 := by
    have hco : coComplex fourTwoTwoCSS = fourTwoTwoCSS := by
      ext i j <;> simp [coComplex_hX, coComplex_hZ, fourTwoTwoCSS]
    rw [← xDist_coComplex, hco, hx]
  exact ⟨hx, hz⟩

/-- The single-parity-check matrix `fourTwoTwoCheck` is a classical LTC with soundness `4`. -/
theorem isClassicalLTC_fourTwoTwoCheck : IsClassicalLTC fourTwoTwoCheck 4 := by
  rw [isClassicalLTC_iff]
  intro x
  by_cases hker : fourTwoTwoCheck *ᵥ x = 0
  · have hmem : x ∈ (fourTwoTwoCheck.checkedBy : Set (Fin 4 → ZMod 2)) :=
      Matrix.mem_checkedBy_iff.mpr hker
    rw [hammingDistInf_eq_zero_of_mem hmem]
    simp
  · have hwt1 : hammingNorm (fourTwoTwoCheck *ᵥ x) = 1 := by
      have hpos : 0 < hammingNorm (fourTwoTwoCheck *ᵥ x) := hammingNorm_pos_iff.mpr hker
      have hle : hammingNorm (fourTwoTwoCheck *ᵥ x) ≤ 1 := by
        simpa using hammingNorm_le_card_fintype (x := fourTwoTwoCheck *ᵥ x)
      omega
    have hdist1 : hammingDistInf x (fourTwoTwoCheck.checkedBy : Set (Fin 4 → ZMod 2)) ≤ 1 := by
      let c : Fin 4 → ZMod 2 := x + Pi.single 0 1
      have hne0 : (fourTwoTwoCheck *ᵥ x) 0 = 1 := by
        have h := Function.ne_iff.mp hker
        obtain ⟨i, hi⟩ := h
        fin_cases i
        exact (zmod2_eq_zero_or_one _).resolve_left hi
      have hc : c ∈ (fourTwoTwoCheck.checkedBy : Set (Fin 4 → ZMod 2)) := by
        rw [SetLike.mem_coe, Matrix.mem_checkedBy_iff]
        ext i; fin_cases i
        simp only [c, Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply]
        change (fourTwoTwoCheck *ᵥ x) 0 + (fourTwoTwoCheck *ᵥ Pi.single (0 : Fin 4) 1) 0 = 0
        have h1 : (fourTwoTwoCheck *ᵥ Pi.single (0 : Fin 4) 1) 0 = 1 := by decide
        rw [hne0, h1]
        exact zmod2_add_self 1
      calc hammingDistInf x (fourTwoTwoCheck.checkedBy : Set (Fin 4 → ZMod 2))
          ≤ hammingDist x c := hammingDistInf_le hc
        _ = hammingNorm (Pi.single (0 : Fin 4) (1 : ZMod 2)) := by
            rw [hammingDist_eq_hammingNorm_add, ← add_assoc, fun_zmod2_add_self, zero_add]
        _ = 1 := by decide
    have hdist_real : (hammingDistInf x (fourTwoTwoCheck.checkedBy : Set (Fin 4 → ZMod 2)) : ℝ) ≤
        1 := by exact_mod_cast hdist1
    rw [hwt1, Fintype.card_fin, Fintype.card_fin]
    push_cast
    linarith

/-- The `[[4, 2, 2]]` CSS code is a quantum LTC with soundness `2` (attaining the repaired bound
of Lemma 2.1). -/
theorem isQuantumLTC_fourTwoTwoCSS_two : IsQuantumLTC fourTwoTwoCSS 2 := by
  have h := componentSoundness_converse_equal fourTwoTwoCSS_commutes (by norm_num : (0 : ℝ) ≤ 4)
    isClassicalLTC_fourTwoTwoCheck isClassicalLTC_fourTwoTwoCheck
  have heq : (min (Fintype.card (Fin 1) : ℝ) (Fintype.card (Fin 1) : ℝ) /
      ((Fintype.card (Fin 1) + Fintype.card (Fin 1) : ℕ) : ℝ)) * 4 = 2 := by
    norm_num
  rwa [heq] at h

/-- **Counterexample to the literal converse of Lemma 2.1** (`\label{componentSoundness}`,
`main.tex:235`): on `fourTwoTwoCSS`, both `hX` and `hZ` are classically locally testable with
soundness `4`, yet `fourTwoTwoCSS` is NOT a quantum LTC with soundness `4` (a weight-1 pure `X`
error gives `1 / 2 < 1`). -/
theorem componentSoundness_converse_counterexample :
    fourTwoTwoCSS.Commutes ∧
      IsClassicalLTC fourTwoTwoCSS.hX 4 ∧
      IsClassicalLTC fourTwoTwoCSS.hZ 4 ∧
      ¬ IsQuantumLTC fourTwoTwoCSS 4 := by
  refine ⟨fourTwoTwoCSS_commutes, isClassicalLTC_fourTwoTwoCheck,
    isClassicalLTC_fourTwoTwoCheck, fun hQ ↦ ?_⟩
  rw [isQuantumLTC_iff_syndrome fourTwoTwoCSS_commutes] at hQ
  let e₀ : Fin 4 → ZMod 2 := Pi.single 0 1
  have hspec := hQ e₀ 0
  have hsynX : fourTwoTwoCSS.hX *ᵥ (0 : Fin 4 → ZMod 2) = 0 := Matrix.mulVec_zero _
  have hsynZ : fourTwoTwoCSS.hZ *ᵥ e₀ = fun _ ↦ 1 := by
    ext i; fin_cases i; decide
  have hwt_syn : hammingNorm (fourTwoTwoCSS.hZ *ᵥ e₀) = 1 := by
    rw [hsynZ]; decide
  have hdist : hammingDistInf e₀ (fourTwoTwoCheck.checkedBy : Set (Fin 4 → ZMod 2)) = 1 := by
    apply le_antisymm
    · calc hammingDistInf e₀ (fourTwoTwoCheck.checkedBy : Set (Fin 4 → ZMod 2))
          ≤ hammingNorm e₀ := hammingDistInf_checkedBy_le_hammingNorm _ _
        _ = 1 := by decide
    · by_contra hlt
      have h0 : hammingDistInf e₀ (fourTwoTwoCheck.checkedBy : Set (Fin 4 → ZMod 2)) = 0 := by omega
      obtain ⟨c, hc, hceq⟩ := exists_mem_hammingDist_eq_hammingDistInf e₀
        (C := (fourTwoTwoCheck.checkedBy : Set (Fin 4 → ZMod 2))) ⟨0, Submodule.zero_mem _⟩
      rw [h0, hammingDist_eq_zero] at hceq
      subst hceq
      have hcz : fourTwoTwoCheck *ᵥ e₀ = 0 := Matrix.mem_checkedBy_iff.mp hc
      have h1 : (fourTwoTwoCheck *ᵥ e₀) 0 = 1 := by decide
      rw [congrFun hcz 0] at h1
      exact zero_ne_one h1
  rw [hsynX, hammingNorm_zero, zero_add, hwt_syn, syndromeMinWeight_zero_left,
    fourTwoTwoCSS_hZ, hdist] at hspec
  norm_num at hspec

end Papers.arxiv_2305_00689
