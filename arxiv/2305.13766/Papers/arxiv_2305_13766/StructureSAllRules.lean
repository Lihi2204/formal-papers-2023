module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Élisabeth Remy, Paul Ruet, "From
   multivalued to Boolean functions: preservation of soft nested canalization",
   arXiv:2305.13766, https://arxiv.org/abs/2305.13766, DOI:
   https://doi.org/10.1016/j.tcs.2023.114277. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13766.CanalizingBoolean
public import Papers.arxiv_2305_13766.CanalizingMultivalued
public import Papers.arxiv_2305_13766.CanalizingSegments
public import PaperLib.Combinatorics.BooleanFunction.VanHam
public import Papers.arxiv_2305_13766.BiologicalRulesSmall
public import Papers.arxiv_2305_13766.BiologicalRulesC1
public import Papers.arxiv_2305_13766.BiologicalRulesC2
public import Papers.arxiv_2305_13766.StructureS

import Mathlib.Tactic

/-!
# Complete Structure `(S)` Classification Across All 48 Biological Rules (`arXiv:2305.13766`)

Determines whether `IsStructureS` holds for every one of the 48 compiled multivalued regulatory
rules in Appendix Tables `tab:MVrulesS3`, `tab:MVrulesS1`, `tab:MVrulesS2`, `tab:MVrulesC1`, and
`tab:MVrulesC2` of Remy–Ruet (`arXiv:2305.13766`), together with the text/variant rules
`atmBinRule`, `madMedTextRule`, `tkvPriority1Rule`, `cdh1RepairedRule`, and `derBinRegsRule`.

## Main declarations

- **Positive `IsStructureS` rules (25 compiled rules)**:
  `isStructureS_il12rb1Rule`, `isStructureS_il4raRule`, `isStructureS_mGshGssgRule`,
  `isStructureS_mdHRule`, `isStructureS_mQh2QRule`, `isStructureS_mTrxRule`,
  `isStructureS_cGshGssgRule`, `isStructureS_e2f3Rule` (from `tab:MVrulesS3`);
  `isStructureS_drkRule`, `isStructureS_dsor1Rule`, `isStructureS_riRule`, `isStructureS_pntRule`,
  `isStructureS_sosRule`, `isStructureS_stat92eRule`, `isStructureS_rafRule`,
  `isStructureS_mCaRule`, `isStructureS_mGpxRule`, `isStructureS_cTrxRule`,
  `isStructureS_cGpxRule` (from `tab:MVrulesS1`);
  `isStructureS_mNadhNadRule`, `isStructureS_krebsCycleRule`, `isStructureS_il2rRule`,
  `isStructureS_il4rRule` (from `tab:MVrulesS2`);
  `hasStructureS_mGrRule`, `isStructureS_mGrRule`, `hasStructureS_cGrRule`,
  `isStructureS_cGrRule` (from `tab:MVrulesC1`).
- **Negative `¬ IsStructureS` rules (23 compiled rules + 5 variants)**:
  `not_isStructureS_atmRule`, `not_isStructureS_atmBinRule`, `not_isStructureS_chekRule`,
  `not_isStructureS_twiRule`, `not_isStructureS_madMedTextRule`, `not_isStructureS_mNntRule`,
  `not_isStructureS_mNadphNadpRule`, `not_isStructureS_mTrRule`, `not_isStructureS_cCaRule`,
  `not_isStructureS_cTrRule`, `not_isStructureS_rasRule`, `not_isStructureS_tkvRule`,
  `not_isStructureS_tkvPriority1Rule`, `not_isStructureS_hopRule`, `not_isStructureS_madMedRule`,
  `not_isStructureS_eSplRule`, `not_isStructureS_vimRule`, `not_isStructureS_cdh1Rule`,
  `not_isStructureS_cdh1RepairedRule`, `not_isStructureS_emtRule`, `not_isStructureS_stat5Rule`,
  `not_isStructureS_mRosRule`, `not_isStructureS_cRosRule`, `not_isStructureS_cNadphNadpRule`,
  `not_isStructureS_derRule`, `not_isStructureS_derBinRegsRule`, `not_isStructureS_e2f1Rule`,
  `not_isStructureS_spi1Rule`.

## Source correspondence

`main.tex` (`arXiv:2305.13766`):

- `\label{structureS}` and Tables `\label{tab:MVnodesA}`–`\label{tab:MVnodesD}`,
  `\label{tab:MVrulesS3}`–`\label{tab:MVrulesC2}`: complete classification of all 48 rules.

## Formalization Notes

1. `ATM` and `CHEK` (`CHEK12`) are marked `(S)` in Table `\label{tab:MVnodesA}` and listed in
   `\label{tab:MVrulesS3}`, yet the compiled rules (`atmRule`, `atmBinRule`, `chekRule`) fail
   `IsStructureS`.
2. `Twi` is marked `(S)` in Table `\label{tab:MVnodesB}` and listed in `\label{tab:MVrulesS1}`,
   yet the compiled rule `twiRule` fails `IsStructureS`.
3. `mGR` and `cGR` have blank `Struct.` in Table `\label{tab:MVnodesA}` and appear in Table
   `\label{tab:MVrulesC1}`, yet `mGrRule` and `cGrRule` satisfy `HasStructureS` at regulator `1`
   (`mGSH_GSSG` / `cGSH_GSSG`).
-/

@[expose] public section

namespace Papers.arxiv_2305_13766

open MultivaluedFunction PaperLib.MultivaluedFunction BioRule

/-! ### Private Proof Helpers -/

section Helpers

private def mkPt {n : ℕ} {k : Fin n → ℕ} (v : Fin n → ℕ)
    (hv : ∀ i, v i < k i := by decide) : (i : Fin n) → Fin (k i) :=
  fun i ↦ ⟨v i, hv i⟩

private lemma false_of_cross_ne_one {n : ℕ} {k : Fin n → ℕ}
    {f : ((i : Fin n) → Fin (k i)) → Fin 3} {i₀ : Fin n}
    {B₁ B₂ : Finset (Fin (k i₀))} {φ : ((i : Fin n) → Fin (k i)) → Prop}
    (hf : HasStructureS f i₀ B₁ B₂ φ) {x y z : (i : Fin n) → Fin (k i)}
    (hzx : z i₀ = x i₀) (hzy : ∀ j ≠ i₀, z j = y j)
    (hx : f x = 1) (hy : f y = 2) (hz : f z ≠ 1) : False := by
  have hx1 := ((hf.2.2 x).1.mp hx).1
  have hyφ := ((hf.2.2 y).2.mp hy).2
  have hz_upd : z = Function.update y i₀ (x i₀) := funext fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simpa using hzx
    · simpa [hj] using hzy j hj
  have hzφ : φ z := hz_upd ▸ (hf.2.1 y (x i₀)).mpr hyφ
  exact hz ((hf.2.2 z).1.mpr ⟨hzx ▸ hx1, hzφ⟩)

private lemma false_of_cross_ne_two {n : ℕ} {k : Fin n → ℕ}
    {f : ((i : Fin n) → Fin (k i)) → Fin 3} {i₀ : Fin n}
    {B₁ B₂ : Finset (Fin (k i₀))} {φ : ((i : Fin n) → Fin (k i)) → Prop}
    (hf : HasStructureS f i₀ B₁ B₂ φ) {x y z : (i : Fin n) → Fin (k i)}
    (hzx : z i₀ = x i₀) (hzy : ∀ j ≠ i₀, z j = y j)
    (hx : f x = 2) (hy : f y = 1) (hz : f z ≠ 2) : False := by
  have hx2 := ((hf.2.2 x).2.mp hx).1
  have hyφ := ((hf.2.2 y).1.mp hy).2
  have hz_upd : z = Function.update y i₀ (x i₀) := funext fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simpa using hzx
    · simpa [hj] using hzy j hj
  have hzφ : φ z := hz_upd ▸ (hf.2.1 y (x i₀)).mpr hyφ
  exact hz ((hf.2.2 z).2.mpr ⟨hzx ▸ hx2, hzφ⟩)

private lemma isStructureS_of_simple {n : ℕ} {k : Fin n → ℕ}
    (f : ((i : Fin n) → Fin (k i)) → Fin 3) (i₀ : Fin n)
    (B₁ B₂ : Finset (Fin (k i₀))) (φ : ((i : Fin n) → Fin (k i)) → Prop)
    (hdisj : Disjoint B₁ B₂) (hind : ∀ x u, φ (Function.update x i₀ u) ↔ φ x)
    (heval : ∀ x, (f x = 1 ↔ x i₀ ∈ B₁ ∧ φ x) ∧ (f x = 2 ↔ x i₀ ∈ B₂ ∧ φ x)) :
    IsStructureS f :=
  ⟨i₀, B₁, B₂, φ, hdisj, hind, heval⟩

private lemma not_isStructureS_of_eq_witnesses {n : ℕ} {k : Fin n → ℕ}
    {f : ((i : Fin n) → Fin (k i)) → Fin 3}
    (h : ∀ i₀ : Fin n, ∃ x y : (i : Fin n) → Fin (k i),
      x i₀ = y i₀ ∧ f x = 1 ∧ f y = 2) :
    ¬ IsStructureS f := by
  rintro ⟨i₀, _, _, _, hf⟩
  obtain ⟨x, y, hxy, hx, hy⟩ := h i₀
  exact hf.false_of_eq_one_two hxy hx hy

end Helpers

/-! ### Table `tab:MVrulesS3` Structure `(S)` Classification -/

section TableS3StructureS

/-- `il12rb1Rule` satisfies structure `(S)` at coordinate `0`. -/
theorem isStructureS_il12rb1Rule : IsStructureS il12rb1Rule := by
  refine isStructureS_of_simple il12rb1Rule 0 {⟨0, by decide⟩} {⟨1, by decide⟩} (fun _ ↦ True)
    ?_ (fun _ _ ↦ Iff.rfl) fun x ↦ ?_
  · decide
  · have hx0 : (x 0).1 < 2 := (x 0).2
    dsimp only [il12rb1Rule]
    simp only [Finset.mem_singleton, Fin.ext_iff, and_true]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all; omega

/-- `il4raRule` satisfies structure `(S)` at coordinate `0`. -/
theorem isStructureS_il4raRule : IsStructureS il4raRule := by
  refine isStructureS_of_simple il4raRule 0 {⟨0, by decide⟩, ⟨1, by decide⟩} {⟨2, by decide⟩}
    (fun _ ↦ True) ?_ (fun _ _ ↦ Iff.rfl) fun x ↦ ?_
  · decide
  · have hx0 : (x 0).1 < 3 := (x 0).2
    dsimp only [il4raRule]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, and_true]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all; omega

/-- `mGshGssgRule` satisfies structure `(S)` at coordinate `1` (`mGPX`). -/
theorem isStructureS_mGshGssgRule : IsStructureS mGshGssgRule := by
  refine isStructureS_of_simple mGshGssgRule 1 {⟨1, by decide⟩, ⟨2, by decide⟩} {⟨0, by decide⟩}
    (fun x ↦ 1 ≤ (x 0).1) ?_ (fun _ _ ↦ by simp [Function.update_of_ne]) fun x ↦ ?_
  · decide
  · have hx0 : (x 0).1 < 3 := (x 0).2
    have hx1 : (x 1).1 < 3 := (x 1).2
    dsimp only [mGshGssgRule]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all <;> omega

/-- `mdHRule` satisfies structure `(S)` at coordinate `1` (`ATPSyn`). -/
theorem isStructureS_mdHRule : IsStructureS mdHRule := by
  refine isStructureS_of_simple mdHRule 1 {⟨1, by decide⟩} {⟨0, by decide⟩}
    (fun x ↦ 1 ≤ (x 0).1) ?_ (fun _ _ ↦ by simp [Function.update_of_ne]) fun x ↦ ?_
  · decide
  · have hx0 : (x 0).1 < 2 := (x 0).2
    have hx1 : (x 1).1 < 2 := (x 1).2
    dsimp only [mdHRule]
    simp only [Finset.mem_singleton, Fin.ext_iff]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all <;> omega

/-- `mQh2QRule` satisfies structure `(S)` at coordinate `1` (`mdH`). -/
theorem isStructureS_mQh2QRule : IsStructureS mQh2QRule := by
  refine isStructureS_of_simple mQh2QRule 1 {⟨0, by decide⟩} {⟨1, by decide⟩, ⟨2, by decide⟩}
    (fun x ↦ 1 ≤ (x 0).1) ?_ (fun _ _ ↦ by simp [Function.update_of_ne]) fun x ↦ ?_
  · decide
  · have hx0 : (x 0).1 < 2 := (x 0).2
    have hx1 : (x 1).1 < 3 := (x 1).2
    dsimp only [mQh2QRule]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all; omega

/-- `mTrxRule` satisfies structure `(S)` at coordinate `1` (`mROS`). -/
theorem isStructureS_mTrxRule : IsStructureS mTrxRule :=
  isStructureS_mGshGssgRule

/-- `cGshGssgRule` satisfies structure `(S)` at coordinate `1` (`cGPX`). -/
theorem isStructureS_cGshGssgRule : IsStructureS cGshGssgRule :=
  isStructureS_mGshGssgRule

/-- `e2f3Rule` satisfies structure `(S)` at coordinate `0` (`CHEK`). -/
theorem isStructureS_e2f3Rule : IsStructureS e2f3Rule :=
  ⟨0, e2f3S0, e2f3S0ᶜ, fun x ↦ ∀ i ≠ 0, x i ∈ e2f3A i, hasStructureS_e2f3Rule⟩

/-- Erratum (`tab:MVnodesA` / `tab:MVrulesS3`): the compiled rule `atmRule` does not satisfy
structure `(S)`. -/
theorem not_isStructureS_atmRule : ¬ IsStructureS atmRule := by
  rintro ⟨i₀, _, _, _, hf⟩
  fin_cases i₀
  · exact false_of_cross_ne_one hf (x := mkPt ![0, 0]) (y := mkPt ![1, 1]) (z := mkPt ![0, 1])
      rfl (fun j hj ↦ by fin_cases j <;> simp_all [mkPt]) (by decide) (by decide) (by decide)
  · exact false_of_cross_ne_one hf (x := mkPt ![0, 0]) (y := mkPt ![1, 1]) (z := mkPt ![1, 0])
      rfl (fun j hj ↦ by fin_cases j <;> simp_all [mkPt]) (by decide) (by decide) (by decide)

/-- The binary-input variant `atmBinRule` of `ATM`/`CHEK` also fails structure `(S)`. -/
theorem not_isStructureS_atmBinRule : ¬ IsStructureS atmBinRule := by
  rintro ⟨i₀, _, _, _, hf⟩
  fin_cases i₀
  · exact false_of_cross_ne_one hf (x := mkPt ![0, 0]) (y := mkPt ![1, 1]) (z := mkPt ![0, 1])
      rfl (fun j hj ↦ by fin_cases j <;> simp_all [mkPt]) (by decide) (by decide) (by decide)
  · exact false_of_cross_ne_one hf (x := mkPt ![0, 0]) (y := mkPt ![1, 1]) (z := mkPt ![1, 0])
      rfl (fun j hj ↦ by fin_cases j <;> simp_all [mkPt]) (by decide) (by decide) (by decide)

/-- Erratum (`tab:MVnodesA` / `tab:MVrulesS3`): the compiled rule `chekRule` does not satisfy
structure `(S)`. -/
theorem not_isStructureS_chekRule : ¬ IsStructureS chekRule := by
  rintro ⟨i₀, _, _, _, hf⟩
  fin_cases i₀
  · exact false_of_cross_ne_one hf (x := mkPt ![0, 0]) (y := mkPt ![1, 1]) (z := mkPt ![0, 1])
      rfl (fun j hj ↦ by fin_cases j <;> simp_all [mkPt]) (by decide) (by decide) (by decide)
  · exact false_of_cross_ne_one hf (x := mkPt ![0, 0]) (y := mkPt ![1, 1]) (z := mkPt ![1, 0])
      rfl (fun j hj ↦ by fin_cases j <;> simp_all [mkPt]) (by decide) (by decide) (by decide)

end TableS3StructureS

/-! ### Table `tab:MVrulesS1` and Section 4.1 Structure `(S)` Classification -/

section TableS1StructureS

/-- `drkRule` satisfies structure `(S)` at coordinate `0`. -/
theorem isStructureS_drkRule : IsStructureS drkRule := by
  refine isStructureS_of_simple drkRule 0 {⟨1, by decide⟩} {⟨2, by decide⟩} (fun _ ↦ True)
    ?_ (fun _ _ ↦ Iff.rfl) fun x ↦ ?_
  · decide
  · dsimp only [drkRule]
    simp only [Finset.mem_singleton, Fin.ext_iff, and_true]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all

/-- `dsor1Rule` satisfies structure `(S)` at coordinate `0`. -/
theorem isStructureS_dsor1Rule : IsStructureS dsor1Rule :=
  isStructureS_drkRule

/-- `riRule` satisfies structure `(S)` at coordinate `0` (`Dsor1`). -/
theorem isStructureS_riRule : IsStructureS riRule := by
  refine isStructureS_of_simple riRule 0 {⟨1, by decide⟩} {⟨2, by decide⟩} (fun x ↦ (x 1).1 = 1)
    ?_ (fun _ _ ↦ by simp [Function.update_of_ne]) fun x ↦ ?_
  · decide
  · dsimp only [riRule]
    simp only [Finset.mem_singleton, Fin.ext_iff]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all

/-- `pntRule` satisfies structure `(S)` at coordinate `0`. -/
theorem isStructureS_pntRule : IsStructureS pntRule :=
  isStructureS_drkRule

/-- `sosRule` satisfies structure `(S)` at coordinate `0`. -/
theorem isStructureS_sosRule : IsStructureS sosRule :=
  isStructureS_drkRule

/-- `stat92eRule` satisfies structure `(S)` at coordinate `0` (`Hop`). -/
theorem isStructureS_stat92eRule : IsStructureS stat92eRule :=
  ⟨0, {⟨1, by decide⟩}, {⟨2, by decide⟩}, fun x ↦ ∀ j ∈ Finset.univ.erase 0, x j ∈ stat92eA j,
    hasStructureS_stat92eRule⟩

/-- `rafRule` satisfies structure `(S)` at coordinate `0` (`Ras`). -/
theorem isStructureS_rafRule : IsStructureS rafRule := by
  refine isStructureS_of_simple rafRule 0 {⟨1, by decide⟩} {⟨2, by decide⟩}
    (fun x ↦ (x 1).1 = 1 ∧ (x 2).1 = 1 ∧ (x 3).1 = 1)
    ?_ (fun _ _ ↦ by simp [Function.update_of_ne]) fun x ↦ ?_
  · decide
  · dsimp only [rafRule]
    simp only [Finset.mem_singleton, Fin.ext_iff]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all

/-- Erratum (`tab:MVnodesB` / `tab:MVrulesS1`): the compiled rule `twiRule` does not satisfy
structure `(S)`. -/
theorem not_isStructureS_twiRule : ¬ IsStructureS twiRule := by
  rintro ⟨i₀, _, _, _, hf⟩
  fin_cases i₀
  · exact hf.false_of_eq_one_two (x := mkPt ![1, 1, 1]) (y := mkPt ![1, 0, 0])
      rfl (by decide) (by decide)
  · exact false_of_cross_ne_one hf (x := mkPt ![1, 1, 1]) (y := mkPt ![1, 0, 0])
      (z := mkPt ![1, 1, 0]) rfl (fun j hj ↦ by fin_cases j <;> simp_all [mkPt])
      (by decide) (by decide) (by decide)
  · exact false_of_cross_ne_one hf (x := mkPt ![1, 1, 1]) (y := mkPt ![1, 0, 0])
      (z := mkPt ![1, 0, 1]) rfl (fun j hj ↦ by fin_cases j <;> simp_all [mkPt])
      (by decide) (by decide) (by decide)

/-- `mCaRule` satisfies structure `(S)` at coordinate `0`. -/
theorem isStructureS_mCaRule : IsStructureS mCaRule :=
  isStructureS_drkRule

/-- `mGpxRule` satisfies structure `(S)` at coordinate `0` (`mGSH_GSSG`). -/
theorem isStructureS_mGpxRule : IsStructureS mGpxRule := by
  refine isStructureS_of_simple mGpxRule 0 {⟨1, by decide⟩} {⟨2, by decide⟩} (fun x ↦ (x 1).1 = 0)
    ?_ (fun _ _ ↦ by simp [Function.update_of_ne]) fun x ↦ ?_
  · decide
  · dsimp only [mGpxRule]
    simp only [Finset.mem_singleton, Fin.ext_iff]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all

/-- `cTrxRule` satisfies structure `(S)` at coordinate `1` (`cROS`). -/
theorem isStructureS_cTrxRule : IsStructureS cTrxRule := by
  refine isStructureS_of_simple cTrxRule 1 {⟨1, by decide⟩} {⟨0, by decide⟩} (fun x ↦ 1 ≤ (x 0).1)
    ?_ (fun _ _ ↦ by simp [Function.update_of_ne]) fun x ↦ ?_
  · decide
  · dsimp only [cTrxRule]
    simp only [Finset.mem_singleton, Fin.ext_iff]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all <;> omega

/-- `cGpxRule` satisfies structure `(S)` at coordinate `0` (`cGSH_GSSG`). -/
theorem isStructureS_cGpxRule : IsStructureS cGpxRule :=
  isStructureS_mGpxRule

/-- The Section 4.1 text formula `madMedTextRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_madMedTextRule : ¬ IsStructureS madMedTextRule := by
  rintro ⟨i₀, _, _, _, hf⟩
  fin_cases i₀
  · exact false_of_cross_ne_one hf (x := mkPt ![0, 1, 0]) (y := mkPt ![2, 0, 0])
      (z := mkPt ![0, 0, 0]) rfl (fun j hj ↦ by fin_cases j <;> simp_all [mkPt])
      (by decide) (by decide) (by decide)
  · exact hf.false_of_eq_one_two (x := mkPt ![0, 1, 0]) (y := mkPt ![2, 1, 0])
      rfl (by decide) (by decide)
  · exact hf.false_of_eq_one_two (x := mkPt ![0, 1, 0]) (y := mkPt ![2, 0, 0])
      rfl (by decide) (by decide)

end TableS1StructureS

/-! ### Table `tab:MVrulesS2` Structure `(S)` Classification -/

section TableS2StructureS

/-- `mNadhNadRule` satisfies structure `(S)` at coordinate `3` (`ETC`). -/
theorem isStructureS_mNadhNadRule : IsStructureS mNadhNadRule := by
  refine isStructureS_of_simple mNadhNadRule 3 {⟨1, by decide⟩} {⟨0, by decide⟩}
    (fun x ↦ 1 ≤ (x 0).1 ∨ (x 1).1 = 1 ∨ (x 2).1 = 1)
    ?_ (fun _ _ ↦ by simp [Function.update_of_ne]) fun x ↦ ?_
  · decide
  · dsimp only [mNadhNadRule]
    simp only [Finset.mem_singleton, Fin.ext_iff]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all <;> omega

/-- `krebsCycleRule` satisfies structure `(S)` at coordinate `0` (`mCa`). -/
theorem isStructureS_krebsCycleRule : IsStructureS krebsCycleRule := by
  refine isStructureS_of_simple krebsCycleRule 0 {⟨0, by decide⟩} {⟨1, by decide⟩, ⟨2, by decide⟩}
    (fun x ↦ (x 1).1 = 0 ∧ ((x 2).1 = 1 ∨ (x 3).1 = 1))
    ?_ (fun _ _ ↦ by simp [Function.update_of_ne]) fun x ↦ ?_
  · decide
  · have hx0 : (x 0).1 < 3 := (x 0).2
    dsimp only [krebsCycleRule]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all <;> omega

/-- `il2rRule` satisfies structure `(S)` at coordinate `0` (`IL2RA`). -/
theorem isStructureS_il2rRule : IsStructureS il2rRule := by
  refine isStructureS_of_simple il2rRule 0 {⟨0, by decide⟩} {⟨1, by decide⟩}
    (fun x ↦ (x 1).1 = 1 ∧ (x 2).1 = 1 ∧ ((x 3).1 = 1 ∨ (x 4).1 = 1))
    ?_ (fun _ _ ↦ by simp [Function.update_of_ne]) fun x ↦ ?_
  · decide
  · dsimp only [il2rRule]
    simp only [Finset.mem_singleton, Fin.ext_iff]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all

/-- `il4rRule` satisfies structure `(S)` at coordinate `0` (`IL4RA`). -/
theorem isStructureS_il4rRule : IsStructureS il4rRule :=
  ⟨0, {⟨1, by decide⟩}, {⟨2, by decide⟩},
    fun x ↦ (∀ i ∈ ({1} : Finset (Fin 4)), x i ∈ il4rA i) ∧
      (∃ j ∈ ({2, 3} : Finset (Fin 4)), x j ∈ il4rD j),
    hasStructureS_il4rRule⟩

end TableS2StructureS

/-! ### Tables `tab:MVrulesC1` and `tab:MVrulesC2` Structure `(S)` Classification -/

section TableC1C2StructureS

/-- Erratum (`tab:MVnodesA` / `tab:MVrulesC1`): `mGrRule` satisfies structure `(S)` at coordinate
`1` (`mGSH_GSSG`) with `B₁ = {0, 1}`, `B₂ = {2}`, and `φ x ↔ (x 0).1 = 1 ∨ (x 0).1 = 2`. -/
theorem hasStructureS_mGrRule :
    HasStructureS mGrRule 1 {⟨0, by decide⟩, ⟨1, by decide⟩} {⟨2, by decide⟩}
      (fun x ↦ (x 0).1 = 1 ∨ (x 0).1 = 2) := by
  refine ⟨by decide, fun _ _ ↦ by simp [Function.update_of_ne], fun x ↦ ?_⟩
  have hx1 : (x 1).1 < 3 := (x 1).2
  dsimp only [mGrRule]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  refine ⟨?_, ?_⟩ <;> split_ifs <;> simp_all <;> omega

/-- `mGrRule` satisfies structure `(S)`. -/
theorem isStructureS_mGrRule : IsStructureS mGrRule :=
  ⟨_, _, _, _, hasStructureS_mGrRule⟩

/-- Erratum (`tab:MVnodesA` / `tab:MVrulesC1`): `cGrRule` satisfies structure `(S)` at coordinate
`1` (`cGSH_GSSG`). -/
theorem hasStructureS_cGrRule :
    HasStructureS cGrRule 1 {⟨0, by decide⟩, ⟨1, by decide⟩} {⟨2, by decide⟩}
      (fun x ↦ (x 0).1 = 1 ∨ (x 0).1 = 2) :=
  hasStructureS_mGrRule

/-- `cGrRule` satisfies structure `(S)`. -/
theorem isStructureS_cGrRule : IsStructureS cGrRule :=
  isStructureS_mGrRule

/-- `mNntRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_mNntRule : ¬ IsStructureS mNntRule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![1, 1], mkPt ![1, 2], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 1], mkPt ![2, 1], rfl, by decide, by decide⟩

/-- `mNadphNadpRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_mNadphNadpRule : ¬ IsStructureS mNadphNadpRule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![1, 0], mkPt ![1, 1], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![0, 1], mkPt ![1, 1], rfl, by decide, by decide⟩

/-- `mTrRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_mTrRule : ¬ IsStructureS mTrRule := by
  rintro ⟨i₀, _, _, _, hf⟩
  fin_cases i₀
  · exact false_of_cross_ne_two hf (x := mkPt ![2, 2]) (y := mkPt ![0, 1]) (z := mkPt ![2, 1])
      rfl (fun j hj ↦ by fin_cases j <;> simp_all [mkPt]) (by decide) (by decide) (by decide)
  · exact hf.false_of_eq_one_two (x := mkPt ![0, 2]) (y := mkPt ![2, 2])
      rfl (by decide) (by decide)

/-- `cCaRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_cCaRule : ¬ IsStructureS cCaRule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![1, 0, 0, 0], mkPt ![1, 1, 0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![0, 1, 0, 0], mkPt ![1, 1, 0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![0, 0, 1, 0], mkPt ![1, 0, 1, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 0, 0, 0], mkPt ![1, 1, 0, 0], rfl, by decide, by decide⟩

/-- `cTrRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_cTrRule : ¬ IsStructureS cTrRule :=
  not_isStructureS_mTrRule

/-- `rasRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_rasRule : ¬ IsStructureS rasRule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![2, 1, 1], mkPt ![2, 0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 0, 0], mkPt ![2, 0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 0, 0], mkPt ![2, 0, 0], rfl, by decide, by decide⟩

/-- `tkvRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_tkvRule : ¬ IsStructureS tkvRule := by
  rintro ⟨i₀, _, _, _, hf⟩
  fin_cases i₀
  · exact false_of_cross_ne_one hf (x := mkPt ![0, 1, 0, 1, 0, 0])
      (y := mkPt ![2, 0, 0, 1, 0, 0]) (z := mkPt ![0, 0, 0, 1, 0, 0])
      rfl (fun j hj ↦ by fin_cases j <;> simp_all [mkPt]) (by decide) (by decide) (by decide)
  all_goals
    exact hf.false_of_eq_one_two (x := mkPt ![1, 0, 0, 1, 0, 0])
      (y := mkPt ![2, 0, 0, 1, 0, 0]) rfl (by decide) (by decide)

/-- The priority-1 variant `tkvPriority1Rule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_tkvPriority1Rule : ¬ IsStructureS tkvPriority1Rule := by
  rintro ⟨i₀, _, _, _, hf⟩
  fin_cases i₀
  · exact false_of_cross_ne_one hf (x := mkPt ![0, 1, 0, 1, 0, 0])
      (y := mkPt ![2, 0, 0, 1, 0, 0]) (z := mkPt ![0, 0, 0, 1, 0, 0])
      rfl (fun j hj ↦ by fin_cases j <;> simp_all [mkPt]) (by decide) (by decide) (by decide)
  all_goals
    exact hf.false_of_eq_one_two (x := mkPt ![1, 0, 0, 1, 0, 0])
      (y := mkPt ![2, 0, 0, 1, 0, 0]) rfl (by decide) (by decide)

/-- `hopRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_hopRule : ¬ IsStructureS hopRule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![1, 0, 0, 0, 0], mkPt ![1, 0, 1, 1, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 0, 0, 0, 0], mkPt ![1, 0, 1, 1, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 0, 1, 1, 1], mkPt ![1, 0, 1, 1, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 0, 1, 1, 1], mkPt ![1, 0, 1, 1, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 0, 0, 0, 0], mkPt ![1, 0, 1, 1, 0], rfl, by decide, by decide⟩

/-- `madMedRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_madMedRule : ¬ IsStructureS madMedRule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![2, 0, 1], mkPt ![2, 0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![2, 0, 1], mkPt ![2, 0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 0, 0], mkPt ![2, 0, 0], rfl, by decide, by decide⟩

/-- `eSplRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_eSplRule : ¬ IsStructureS eSplRule := by
  rintro ⟨i₀, _, _, _, hf⟩
  fin_cases i₀
  · exact false_of_cross_ne_two hf (x := mkPt ![1, 1, 0, 0, 0])
      (y := mkPt ![0, 1, 1, 0, 0]) (z := mkPt ![1, 1, 1, 0, 0])
      rfl (fun j hj ↦ by fin_cases j <;> simp_all [mkPt]) (by decide) (by decide) (by decide)
  · exact false_of_cross_ne_two hf (x := mkPt ![1, 1, 0, 0, 0])
      (y := mkPt ![1, 0, 1, 0, 0]) (z := mkPt ![1, 1, 1, 0, 0])
      rfl (fun j hj ↦ by fin_cases j <;> simp_all [mkPt]) (by decide) (by decide) (by decide)
  all_goals
    exact hf.false_of_eq_one_two (x := mkPt ![0, 0, 0, 0, 0])
      (y := mkPt ![1, 1, 0, 0, 0]) rfl (by decide) (by decide)

/-- `vimRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_vimRule : ¬ IsStructureS vimRule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![1, 0], mkPt ![1, 1], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![0, 1], mkPt ![1, 1], rfl, by decide, by decide⟩

/-- `cdh1Rule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_cdh1Rule : ¬ IsStructureS cdh1Rule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![0, 0], mkPt ![0, 1], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![0, 0], mkPt ![1, 0], rfl, by decide, by decide⟩

/-- The repaired variant `cdh1RepairedRule` also fails structure `(S)`. -/
theorem not_isStructureS_cdh1RepairedRule : ¬ IsStructureS cdh1RepairedRule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![0, 1], mkPt ![0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 0], mkPt ![0, 0], rfl, by decide, by decide⟩

/-- `emtRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_emtRule : ¬ IsStructureS emtRule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![1, 1], mkPt ![1, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![0, 0], mkPt ![1, 0], rfl, by decide, by decide⟩

/-- `stat5Rule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_stat5Rule : ¬ IsStructureS stat5Rule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![0, 1, 0], mkPt ![0, 2, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 0, 0], mkPt ![2, 0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 0, 0], mkPt ![2, 0, 0], rfl, by decide, by decide⟩

/-- `mRosRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_mRosRule : ¬ IsStructureS mRosRule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![0, 1, 1, 0, 0, 0], mkPt ![0, 0, 1, 0, 0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 0, 1, 0, 0, 0], mkPt ![0, 0, 1, 0, 0, 0], rfl, by decide, by decide⟩
    all_goals exact ⟨mkPt ![0, 1, 1, 0, 0, 0], mkPt ![0, 0, 1, 0, 0, 0], rfl, by decide, by decide⟩

/-- `cRosRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_cRosRule : ¬ IsStructureS cRosRule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![0, 1, 1, 0, 0, 0, 0], mkPt ![0, 0, 1, 0, 0, 0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 0, 1, 0, 0, 0, 0], mkPt ![0, 0, 1, 0, 0, 0, 0], rfl, by decide, by decide⟩
    all_goals exact
      ⟨mkPt ![0, 1, 1, 0, 0, 0, 0], mkPt ![0, 0, 1, 0, 0, 0, 0], rfl, by decide, by decide⟩

/-- `cNadphNadpRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_cNadphNadpRule : ¬ IsStructureS cNadphNadpRule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![1, 0, 0], mkPt ![1, 1, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![0, 1, 0], mkPt ![1, 1, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![1, 0, 0], mkPt ![1, 1, 0], rfl, by decide, by decide⟩

/-- `derRule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_derRule : ¬ IsStructureS derRule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![2, 0, 1, 0, 0, 1], mkPt ![2, 0, 0, 0, 0, 1], rfl, by decide, by decide⟩
    all_goals exact
      ⟨mkPt ![1, 0, 0, 0, 0, 1], mkPt ![2, 0, 0, 0, 0, 1], rfl, by decide, by decide⟩

/-- The Boolean-regulator variant `derBinRegsRule` also fails structure `(S)`. -/
theorem not_isStructureS_derBinRegsRule : ¬ IsStructureS derBinRegsRule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![2, 0, 1, 0, 0, 1], mkPt ![2, 0, 0, 0, 0, 1], rfl, by decide, by decide⟩
    all_goals exact
      ⟨mkPt ![1, 0, 0, 0, 0, 1], mkPt ![2, 0, 0, 0, 0, 1], rfl, by decide, by decide⟩

/-- `e2f1Rule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_e2f1Rule : ¬ IsStructureS e2f1Rule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨mkPt ![2, 2, 0, 1, 0, 0], mkPt ![2, 2, 1, 0, 0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![2, 2, 0, 1, 0, 0], mkPt ![2, 2, 1, 0, 0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![0, 2, 1, 0, 0, 0], mkPt ![2, 2, 1, 0, 0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![0, 2, 1, 0, 0, 0], mkPt ![2, 2, 1, 0, 0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![2, 2, 0, 1, 0, 0], mkPt ![2, 2, 1, 0, 0, 0], rfl, by decide, by decide⟩
    · exact ⟨mkPt ![2, 2, 0, 1, 0, 0], mkPt ![2, 2, 1, 0, 0, 0], rfl, by decide, by decide⟩

private def spi1Pt1 : (i : Fin 9) → Fin (spi1Arities i)
  | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩
  | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨0, by decide⟩
  | 6 => ⟨0, by decide⟩ | 7 => ⟨1, by decide⟩ | 8 => ⟨0, by decide⟩

private def spi1Pt2 : (i : Fin 9) → Fin (spi1Arities i)
  | 0 => ⟨1, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨0, by decide⟩
  | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨0, by decide⟩
  | 6 => ⟨0, by decide⟩ | 7 => ⟨0, by decide⟩ | 8 => ⟨0, by decide⟩

private def spi1Pt3 : (i : Fin 9) → Fin (spi1Arities i)
  | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩
  | 3 => ⟨0, by decide⟩ | 4 => ⟨0, by decide⟩ | 5 => ⟨1, by decide⟩
  | 6 => ⟨1, by decide⟩ | 7 => ⟨0, by decide⟩ | 8 => ⟨1, by decide⟩

private lemma spi1Rule_pt1 : spi1Rule spi1Pt1 = 1 := by simp [spi1Rule, spi1Pt1]
private lemma spi1Rule_pt2 : spi1Rule spi1Pt2 = 2 := by simp [spi1Rule, spi1Pt2]
private lemma spi1Rule_pt3 : spi1Rule spi1Pt3 = 1 := by simp [spi1Rule, spi1Pt3]

/-- `spi1Rule` does not satisfy structure `(S)`. -/
theorem not_isStructureS_spi1Rule : ¬ IsStructureS spi1Rule :=
  not_isStructureS_of_eq_witnesses fun i₀ ↦ by
    fin_cases i₀
    · exact ⟨spi1Pt1, spi1Pt2, rfl, spi1Rule_pt1, spi1Rule_pt2⟩
    · exact ⟨spi1Pt1, spi1Pt2, rfl, spi1Rule_pt1, spi1Rule_pt2⟩
    · exact ⟨spi1Pt1, spi1Pt2, rfl, spi1Rule_pt1, spi1Rule_pt2⟩
    · exact ⟨spi1Pt1, spi1Pt2, rfl, spi1Rule_pt1, spi1Rule_pt2⟩
    · exact ⟨spi1Pt1, spi1Pt2, rfl, spi1Rule_pt1, spi1Rule_pt2⟩
    · exact ⟨spi1Pt1, spi1Pt2, rfl, spi1Rule_pt1, spi1Rule_pt2⟩
    · exact ⟨spi1Pt1, spi1Pt2, rfl, spi1Rule_pt1, spi1Rule_pt2⟩
    · exact ⟨spi1Pt3, spi1Pt2, rfl, spi1Rule_pt3, spi1Rule_pt2⟩
    · exact ⟨spi1Pt1, spi1Pt2, rfl, spi1Rule_pt1, spi1Rule_pt2⟩

end TableC1C2StructureS

/-! ### Complete 48-Rule Structure `(S)` Summary -/

section Summary

/-- Summary of the structure `(S)` classification across all 48 compiled multivalued regulatory
rules: `25` rules satisfy `IsStructureS` (`8` in `tab:MVrulesS3`, `11` in `tab:MVrulesS1`, `4` in
`tab:MVrulesS2`, and `2` in `tab:MVrulesC1`), while `23` rules fail `IsStructureS` (`2` in
`tab:MVrulesS3`, `1` in `tab:MVrulesS1`, `14` in `tab:MVrulesC1`, and `6` in `tab:MVrulesC2`). -/
theorem compiledRules_structureS_summary :
    (IsStructureS il12rb1Rule ∧ IsStructureS il4raRule ∧ IsStructureS mGshGssgRule ∧
      IsStructureS mdHRule ∧ IsStructureS mQh2QRule ∧ IsStructureS mTrxRule ∧
      IsStructureS cGshGssgRule ∧ IsStructureS e2f3Rule ∧
      IsStructureS drkRule ∧ IsStructureS dsor1Rule ∧ IsStructureS riRule ∧
      IsStructureS pntRule ∧ IsStructureS sosRule ∧ IsStructureS stat92eRule ∧
      IsStructureS rafRule ∧ IsStructureS mCaRule ∧ IsStructureS mGpxRule ∧
      IsStructureS cTrxRule ∧ IsStructureS cGpxRule ∧
      IsStructureS mNadhNadRule ∧ IsStructureS krebsCycleRule ∧ IsStructureS il2rRule ∧
      IsStructureS il4rRule ∧
      IsStructureS mGrRule ∧ IsStructureS cGrRule) ∧
    (¬ IsStructureS atmRule ∧ ¬ IsStructureS chekRule ∧
      ¬ IsStructureS twiRule ∧
      ¬ IsStructureS mNntRule ∧ ¬ IsStructureS mNadphNadpRule ∧ ¬ IsStructureS mTrRule ∧
      ¬ IsStructureS cCaRule ∧ ¬ IsStructureS cTrRule ∧ ¬ IsStructureS rasRule ∧
      ¬ IsStructureS tkvRule ∧ ¬ IsStructureS hopRule ∧ ¬ IsStructureS madMedRule ∧
      ¬ IsStructureS eSplRule ∧ ¬ IsStructureS vimRule ∧ ¬ IsStructureS cdh1Rule ∧
      ¬ IsStructureS emtRule ∧ ¬ IsStructureS stat5Rule ∧
      ¬ IsStructureS mRosRule ∧ ¬ IsStructureS cRosRule ∧ ¬ IsStructureS cNadphNadpRule ∧
      ¬ IsStructureS derRule ∧ ¬ IsStructureS e2f1Rule ∧ ¬ IsStructureS spi1Rule) :=
  ⟨⟨isStructureS_il12rb1Rule, isStructureS_il4raRule, isStructureS_mGshGssgRule,
    isStructureS_mdHRule, isStructureS_mQh2QRule, isStructureS_mTrxRule,
    isStructureS_cGshGssgRule, isStructureS_e2f3Rule,
    isStructureS_drkRule, isStructureS_dsor1Rule, isStructureS_riRule,
    isStructureS_pntRule, isStructureS_sosRule, isStructureS_stat92eRule,
    isStructureS_rafRule, isStructureS_mCaRule, isStructureS_mGpxRule,
    isStructureS_cTrxRule, isStructureS_cGpxRule,
    isStructureS_mNadhNadRule, isStructureS_krebsCycleRule, isStructureS_il2rRule,
    isStructureS_il4rRule,
    isStructureS_mGrRule, isStructureS_cGrRule⟩,
   ⟨not_isStructureS_atmRule, not_isStructureS_chekRule,
    not_isStructureS_twiRule,
    not_isStructureS_mNntRule, not_isStructureS_mNadphNadpRule, not_isStructureS_mTrRule,
    not_isStructureS_cCaRule, not_isStructureS_cTrRule, not_isStructureS_rasRule,
    not_isStructureS_tkvRule, not_isStructureS_hopRule, not_isStructureS_madMedRule,
    not_isStructureS_eSplRule, not_isStructureS_vimRule, not_isStructureS_cdh1Rule,
    not_isStructureS_emtRule, not_isStructureS_stat5Rule,
    not_isStructureS_mRosRule, not_isStructureS_cRosRule, not_isStructureS_cNadphNadpRule,
    not_isStructureS_derRule, not_isStructureS_e2f1Rule, not_isStructureS_spi1Rule⟩⟩

end Summary

end Papers.arxiv_2305_13766
