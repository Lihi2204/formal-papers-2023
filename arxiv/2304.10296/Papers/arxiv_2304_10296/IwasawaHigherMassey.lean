module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandar Milivojevic, "On the behavior of Massey products under field extension",
arXiv:2304.10296, https://arxiv.org/abs/2304.10296 (J. Pure Appl. Algebra 2024,
DOI: https://doi.org/10.1016/j.jpaa.2024.107645). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Algebra.DifferentialGraded.TripleMassey
public import Papers.arxiv_2304_10296.ExteriorCDGA
public import Papers.arxiv_2304_10296.IwasawaModel

import Mathlib.Algebra.DirectSum.Basic

/-!
# Higher-Degree Real Massey Product on the Iwasawa Minimal Model (Remark 2.3)

This module formalizes Remark 2.3 of Milivojevic (`arXiv:2304.10296`): while every triple and
higher Massey product of degree-`1` classes on the real minimal model $A$ of the Iwasawa manifold
vanishes (`iwasawa_masseyTrivial_of_deg_one`), $A$ carries non-trivial higher-degree real Massey
products such as $\langle [\eta_1], [\eta_3\eta_4], [\eta_2] \rangle \subseteq H^3(A)$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum TensorProduct Finset

namespace Papers.arxiv_2304_10296

section RemarkHigherDegreeMassey

private lemma extGen_mul_mem_two' (K : Type*) [CommRing K] (m : ℕ) (i j : Fin m) :
    extGen K m i * extGen K m j ∈ degOneGrading K m 2 := by
  have h := SetLike.mul_mem_graded (extGen_mem_one K m i) (extGen_mem_one K m j)
  simpa only [show (1 : ℤ) + 1 = 2 by decide] using h

private lemma degOneGrading_two_basis_expansion {w : ExteriorAlgebra ℝ (Fin 6 → ℝ)}
    (hw : w ∈ degOneGrading ℝ 6 2) :
    ∃ f : Set.powersetCard (Fin 6) 2 → ℝ,
      w = ∑ t : Set.powersetCard (Fin 6) 2, f t • stdExteriorBasis ℝ 6 t.1 ∧
      ∀ (s₀ : Finset (Fin 6)) (hs₀ : #s₀ = 2),
        (stdExteriorBasis ℝ 6).coord s₀ w = f ⟨s₀, hs₀⟩ := by
  rw [degOneGrading_of_nonneg ℝ 6 (by decide)] at hw
  have hspan : (⟨w, hw⟩ : ⋀[ℝ]^2 (Fin 6 → ℝ)) ∈
      Submodule.span ℝ (Set.range ((Pi.basisFun ℝ (Fin 6)).exteriorPower 2)) := by
    rw [((Pi.basisFun ℝ (Fin 6)).exteriorPower 2).span_eq]; exact Submodule.mem_top
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  have hw_sum : w = ∑ t : Set.powersetCard (Fin 6) 2, f t • stdExteriorBasis ℝ 6 t.1 := by
    have hcoe := congrArg (Subtype.val : ⋀[ℝ]^2 (Fin 6 → ℝ) → ExteriorAlgebra ℝ (Fin 6 → ℝ)) hf
    rw [Finsupp.sum_fintype f
      (fun i a ↦ a • ((Pi.basisFun ℝ (Fin 6)).exteriorPower 2 i)) (fun _ ↦ zero_smul ℝ _)] at hcoe
    simp only [Submodule.coe_sum, SetLike.val_smul, ← ExteriorAlgebra.basis_eq_coe_basis] at hcoe
    exact hcoe.symm
  refine ⟨fun t ↦ f t, hw_sum, fun s₀ hs₀ ↦ ?_⟩
  rw [hw_sum, map_sum]
  have h1 : ∀ t ∈ (Finset.univ : Finset (Set.powersetCard (Fin 6) 2)), t ≠ ⟨s₀, hs₀⟩ →
      (stdExteriorBasis ℝ 6).coord s₀ (f t • stdExteriorBasis ℝ 6 t.1) = 0 := by
    intro t _ hne
    rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ite_eq_right_iff.mpr (fun heq ↦ absurd (Subtype.ext heq) hne), mul_zero]
  rw [Finset.sum_eq_single ⟨s₀, hs₀⟩ h1 (fun h ↦ absurd (Finset.mem_univ _) h),
    map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, mul_one]

private lemma sum_powersetCard2_24_35 (f : Set.powersetCard (Fin 6) 2 → ℝ)
    (h24 : #({2, 4} : Finset (Fin 6)) = 2) (h35 : #({3, 5} : Finset (Fin 6)) = 2) :
    (∑ x : Set.powersetCard (Fin 6) 2, if x.1 = {2, 4} ∨ x.1 = {3, 5} then f x else 0) =
    f ⟨{2, 4}, h24⟩ + f ⟨{3, 5}, h35⟩ := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hfilt : Finset.univ.filter (fun x : Set.powersetCard (Fin 6) 2 ↦
      x.1 = {2, 4} ∨ x.1 = {3, 5}) = {⟨{2, 4}, h24⟩, ⟨{3, 5}, h35⟩} := by
    ext x; simp [Subtype.ext_iff]
  rw [hfilt, Finset.sum_pair
    (ne_of_apply_ne Subtype.val (by decide : ({2, 4} : Finset (Fin 6)) ≠ {3, 5}))]

private lemma iwasawaGen_triple_eq {a b c : Fin 6} (hab : a < b) (hbc : b < c) :
    iwasawaGen a * (iwasawaGen b * iwasawaGen c) = stdExteriorBasis ℝ 6 {a, b, c} := by
  have hcard : ({a, b, c} : Finset (Fin 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hbc)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt hab, ne_of_lt (lt_trans hab hbc)⟩
  let s3 : Set.powersetCard (Fin 6) 3 := Set.powersetCard.ofCard hcard
  have h := ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun ℝ (Fin 6)) s3
  rw [stdExteriorBasis_def]
  change iwasawaGen a * (iwasawaGen b * iwasawaGen c) = (Pi.basisFun ℝ (Fin 6)).ExteriorAlgebra s3.1
  rw [h, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  change iwasawaGen a * (iwasawaGen b * iwasawaGen c) = ExteriorAlgebra.ιMulti ℝ 3 _
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  let f := Set.powersetCard.ofFinEmbEquiv.symm s3
  have hs3_eq : Finset.map f.toEmbedding Finset.univ = s3.1 :=
    congrArg Subtype.val (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply s3)
  have hmem : ∀ k : Fin 3, f k = a ∨ f k = b ∨ f k = c := fun k ↦ by
    have hk : f k ∈ s3.1 := by
      rw [← hs3_eq]; exact Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
    simpa only [s3, Set.powersetCard.ofCard, Finset.mem_insert, Finset.mem_singleton] using hk
  have hlt01 : (f 0).val < (f 1).val := f.strictMono (by decide : (0 : Fin 3) < 1)
  have hlt12 : (f 1).val < (f 2).val := f.strictMono (by decide : (1 : Fin 3) < 2)
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have hf0 : f 0 = a := by
    rcases hmem 0 with h0 | h0 | h0 <;> rcases hmem 1 with h1 | h1 | h1 <;>
      rcases hmem 2 with h2 | h2 | h2 <;> simp_all <;> omega
  have hf1 : f 1 = b := by
    rcases hmem 1 with h1 | h1 | h1 <;> rcases hmem 2 with h2 | h2 | h2 <;> simp_all <;> omega
  have hf2 : f 2 = c := by
    rcases hmem 2 with h2 | h2 | h2 <;> simp_all
    omega
  simp [iwasawaGen_def, extGen_def, f, hf0, hf1, hf2, Matrix.vecTail]

private lemma iwasawaDiff_pair_coord_024_035 {a b : Fin 6} (hab : a < b) :
    (stdExteriorBasis ℝ 6).coord {0, 2, 4} (iwasawaDiff (stdExteriorBasis ℝ 6 {a, b})) = 0 ∧
      (stdExteriorBasis ℝ 6).coord {0, 3, 5} (iwasawaDiff (stdExteriorBasis ℝ 6 {a, b})) = 0 := by
  have htriple : ∀ (x y z : Fin 6), x.val < 4 → y.val < 4 → z.val < 4 → y < z →
      (stdExteriorBasis ℝ 6).coord {0, 2, 4}
        (iwasawaGen x * (iwasawaGen y * iwasawaGen z)) = 0 ∧
      (stdExteriorBasis ℝ 6).coord {0, 3, 5}
        (iwasawaGen x * (iwasawaGen y * iwasawaGen z)) = 0 := by
    intro x y z hx4 hy4 hz4 hyz
    simp only [iwasawaGen_def]
    rw [← stdExteriorBasis_singleton ℝ 6 x, extGen_mul_extGen_of_lt ℝ 6 hyz]
    obtain ⟨ε, hε⟩ := stdExteriorBasis_mul_exists_smul ℝ 6 {x} {y, z}
    have hne1 : ({x} ∪ {y, z} : Finset (Fin 6)) ≠ {0, 2, 4} := by
      intro heq
      have h4 : (4 : Fin 6) ∈ ({x} ∪ {y, z} : Finset (Fin 6)) := heq ▸ by decide
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at h4
      rcases h4 with h | h | h <;> subst h <;> omega
    have hne2 : ({x} ∪ {y, z} : Finset (Fin 6)) ≠ {0, 3, 5} := by
      intro heq
      have h5 : (5 : Fin 6) ∈ ({x} ∪ {y, z} : Finset (Fin 6)) := heq ▸ by decide
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at h5
      rcases h5 with h | h | h <;> subst h <;> omega
    rw [hε, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
      Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne2), mul_zero]
    exact ⟨rfl, rfl⟩
  rw [← extGen_mul_extGen_of_lt ℝ 6 hab, iwasawaDiff_def,
    degOneExteriorDiff_leibniz ℝ 6 iwasawaDGen iwasawaDGen_mem (extGen_mem_one ℝ 6 a)]
  change (stdExteriorBasis ℝ 6).coord {0, 2, 4}
      (iwasawaDiff (iwasawaGen a) * iwasawaGen b +
        (1 : ℤ).negOnePow • (iwasawaGen a * iwasawaDiff (iwasawaGen b))) = 0 ∧
    (stdExteriorBasis ℝ 6).coord {0, 3, 5}
      (iwasawaDiff (iwasawaGen a) * iwasawaGen b +
        (1 : ℤ).negOnePow • (iwasawaGen a * iwasawaDiff (iwasawaGen b))) = 0
  by_cases ha4 : a = 4
  · subst ha4
    have hb5 : b = 5 := by
      have h5 : b = 5 := (by decide : ∀ x : Fin 6, (4 : Fin 6) < x → x = 5) b hab
      exact h5
    subst hb5
    have hd4 : iwasawaDiff (iwasawaGen 4) =
        iwasawaGen 0 * iwasawaGen 2 - iwasawaGen 1 * iwasawaGen 3 := by
      rw [iwasawaDiff_gen]; rfl
    have hd5 : iwasawaDiff (iwasawaGen 5) =
        iwasawaGen 1 * iwasawaGen 2 + iwasawaGen 0 * iwasawaGen 3 := by
      rw [iwasawaDiff_gen]; rfl
    rw [hd4, hd5, show (1 : ℤ).negOnePow = -1 by decide, Units.neg_smul, one_smul]
    have h025 : (stdExteriorBasis ℝ 6).coord {0, 2, 4}
        ((iwasawaGen 0 * iwasawaGen 2) * iwasawaGen 5) = 0 ∧
        (stdExteriorBasis ℝ 6).coord {0, 3, 5}
        ((iwasawaGen 0 * iwasawaGen 2) * iwasawaGen 5) = 0 := by
      simp only [iwasawaGen_def]
      rw [extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 2),
        ← stdExteriorBasis_singleton ℝ 6 5]
      obtain ⟨ε, hε⟩ := stdExteriorBasis_mul_exists_smul ℝ 6 {0, 2} {5}
      rw [hε, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Module.Basis.coord_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        Finsupp.single_apply, ite_eq_right_iff.mpr (by decide),
        ite_eq_right_iff.mpr (by decide), mul_zero]
      exact ⟨rfl, rfl⟩
    have h135 : (stdExteriorBasis ℝ 6).coord {0, 2, 4}
        ((iwasawaGen 1 * iwasawaGen 3) * iwasawaGen 5) = 0 ∧
        (stdExteriorBasis ℝ 6).coord {0, 3, 5}
        ((iwasawaGen 1 * iwasawaGen 3) * iwasawaGen 5) = 0 := by
      simp only [iwasawaGen_def]
      rw [extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 3),
        ← stdExteriorBasis_singleton ℝ 6 5]
      obtain ⟨ε, hε⟩ := stdExteriorBasis_mul_exists_smul ℝ 6 {1, 3} {5}
      rw [hε, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Module.Basis.coord_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        Finsupp.single_apply, ite_eq_right_iff.mpr (by decide),
        ite_eq_right_iff.mpr (by decide), mul_zero]
      exact ⟨rfl, rfl⟩
    have h412 : (stdExteriorBasis ℝ 6).coord {0, 2, 4}
        (iwasawaGen 4 * (iwasawaGen 1 * iwasawaGen 2)) = 0 ∧
        (stdExteriorBasis ℝ 6).coord {0, 3, 5}
        (iwasawaGen 4 * (iwasawaGen 1 * iwasawaGen 2)) = 0 := by
      simp only [iwasawaGen_def]
      rw [← stdExteriorBasis_singleton ℝ 6 4,
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 2)]
      obtain ⟨ε, hε⟩ := stdExteriorBasis_mul_exists_smul ℝ 6 {4} {1, 2}
      rw [hε, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Module.Basis.coord_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        Finsupp.single_apply, ite_eq_right_iff.mpr (by decide),
        ite_eq_right_iff.mpr (by decide), mul_zero]
      exact ⟨rfl, rfl⟩
    have h403 : (stdExteriorBasis ℝ 6).coord {0, 2, 4}
        (iwasawaGen 4 * (iwasawaGen 0 * iwasawaGen 3)) = 0 ∧
        (stdExteriorBasis ℝ 6).coord {0, 3, 5}
        (iwasawaGen 4 * (iwasawaGen 0 * iwasawaGen 3)) = 0 := by
      simp only [iwasawaGen_def]
      rw [← stdExteriorBasis_singleton ℝ 6 4,
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 3)]
      obtain ⟨ε, hε⟩ := stdExteriorBasis_mul_exists_smul ℝ 6 {4} {0, 3}
      rw [hε, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Module.Basis.coord_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        Finsupp.single_apply, ite_eq_right_iff.mpr (by decide),
        ite_eq_right_iff.mpr (by decide), mul_zero]
      exact ⟨rfl, rfl⟩
    simp only [sub_mul, mul_add, map_add, map_sub, map_neg,
      h025.1, h025.2, h135.1, h135.2, h412.1, h412.2, h403.1, h403.2,
      sub_self, add_zero, neg_zero, and_self]
  have ha_lt4 : a.val < 4 := by
    have h5 : a.val < 5 := (by decide : ∀ x y : Fin 6, x < y → x.val < 5) a b hab
    have ha4' : a.val ≠ 4 := fun h ↦ ha4 (Fin.ext h)
    omega
  have hda0 : iwasawaDiff (iwasawaGen a) = 0 := by
    fin_cases a <;> simp at ha_lt4 <;> simp [iwasawaDiff_gen]
  rw [hda0, zero_mul, zero_add, show (1 : ℤ).negOnePow = -1 by decide,
    Units.neg_smul, one_smul, map_neg, map_neg, neg_eq_zero, neg_eq_zero]
  revert hab
  fin_cases b <;> intro hab <;> dsimp only at hab ⊢
  · exact absurd hab (Fin.not_lt_zero a)
  · simp
  · simp
  · simp
  · rw [iwasawaDiff_gen]
    simp only [iwasawaDGen_mk_four, mul_sub, map_sub,
      (htriple a 0 2 ha_lt4 (by decide) (by decide) (by decide)).1,
      (htriple a 0 2 ha_lt4 (by decide) (by decide) (by decide)).2,
      (htriple a 1 3 ha_lt4 (by decide) (by decide) (by decide)).1,
      (htriple a 1 3 ha_lt4 (by decide) (by decide) (by decide)).2,
      sub_self, and_self]
  · rw [iwasawaDiff_gen]
    simp only [iwasawaDGen_mk_five, mul_add, map_add,
      (htriple a 1 2 ha_lt4 (by decide) (by decide) (by decide)).1,
      (htriple a 1 2 ha_lt4 (by decide) (by decide) (by decide)).2,
      (htriple a 0 3 ha_lt4 (by decide) (by decide) (by decide)).1,
      (htriple a 0 3 ha_lt4 (by decide) (by decide) (by decide)).2,
      add_zero, and_self]

private lemma iwasawaDiff_coord_024_add_035 (x : ExteriorAlgebra ℝ (Fin 6 → ℝ)) :
    (stdExteriorBasis ℝ 6).coord {0, 2, 4} (iwasawaDiff x) +
      (stdExteriorBasis ℝ 6).coord {0, 3, 5} (iwasawaDiff x) = 0 := by
  rw [← (stdExteriorBasis ℝ 6).sum_repr x, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  simp only [map_smul, smul_eq_mul, ← mul_add]
  suffices h0 : (stdExteriorBasis ℝ 6).coord {0, 2, 4} (iwasawaDiff (stdExteriorBasis ℝ 6 s)) = 0 ∧
      (stdExteriorBasis ℝ 6).coord {0, 3, 5} (iwasawaDiff (stdExteriorBasis ℝ 6 s)) = 0 by
    rw [h0.1, h0.2, add_zero, mul_zero]
  by_cases hs2 : s.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs2
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact iwasawaDiff_pair_coord_024_035 hlt
    · exact absurd rfl hij
    · rw [Finset.pair_comm i j]
      exact iwasawaDiff_pair_coord_024_035 hgt
  · have hmem : iwasawaDiff (stdExteriorBasis ℝ 6 s) ∈ degOneGrading ℝ 6 ((s.card : ℤ) + 1) :=
      degOneExteriorDiff_map_mem ℝ 6 iwasawaDGen iwasawaDGen_mem
        (stdExteriorBasis_mem_grading ℝ 6 s)
    have hcard024 : ({0, 2, 4} : Finset (Fin 6)).card = 3 := by decide
    have hcard035 : ({0, 3, 5} : Finset (Fin 6)).card = 3 := by decide
    exact ⟨coord_eq_zero_of_mem_degOneGrading_of_ne hmem (by omega),
      coord_eq_zero_of_mem_degOneGrading_of_ne hmem (by omega)⟩

private lemma iwasawa_ker2_coord_sum {w : ExteriorAlgebra ℝ (Fin 6 → ℝ)}
    (hw : w ∈ degOneGrading ℝ 6 2) (hdw : iwasawaDiff w = 0) :
    (stdExteriorBasis ℝ 6).coord {2, 4} w + (stdExteriorBasis ℝ 6).coord {3, 5} w = 0 := by
  obtain ⟨f, hw_sum, hcoord_w⟩ := degOneGrading_two_basis_expansion hw
  have htriple_123 : ∀ (x y z : Fin 6), y < z →
      (stdExteriorBasis ℝ 6).coord {1, 2, 3}
        (iwasawaGen x * (iwasawaGen y * iwasawaGen z)) =
      if x = 1 ∧ y = 2 ∧ z = 3 then 1
      else if x = 2 ∧ y = 1 ∧ z = 3 then -1
      else if x = 3 ∧ y = 1 ∧ z = 2 then 1
      else 0 := by
    intro x y z hyz
    by_cases h123 : x = 1 ∧ y = 2 ∧ z = 3
    · rcases h123 with ⟨rfl, rfl, rfl⟩
      rw [ite_eq_left_iff.mpr (by decide),
        iwasawaGen_triple_eq (by decide : (1 : Fin 6) < 2) (by decide : (2 : Fin 6) < 3),
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    by_cases h213 : x = 2 ∧ y = 1 ∧ z = 3
    · rcases h213 with ⟨rfl, rfl, rfl⟩
      have hswap : iwasawaGen 2 * (iwasawaGen 1 * iwasawaGen 3) =
          -(iwasawaGen 1 * (iwasawaGen 2 * iwasawaGen 3)) := by
        simp only [iwasawaGen_def]
        rw [← mul_assoc, extGen_mul_swap ℝ 6 2 1, neg_mul, mul_assoc]
      rw [hswap, iwasawaGen_triple_eq (by decide : (1 : Fin 6) < 2) (by decide : (2 : Fin 6) < 3),
        map_neg, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      simp
    by_cases h312 : x = 3 ∧ y = 1 ∧ z = 2
    · rcases h312 with ⟨rfl, rfl, rfl⟩
      have hswap : iwasawaGen 3 * (iwasawaGen 1 * iwasawaGen 2) =
          iwasawaGen 1 * (iwasawaGen 2 * iwasawaGen 3) := by
        simp only [iwasawaGen_def]
        rw [← mul_assoc, extGen_mul_swap ℝ 6 3 1, neg_mul, mul_assoc,
          extGen_mul_swap ℝ 6 3 2, mul_neg, neg_neg]
      rw [hswap, iwasawaGen_triple_eq (by decide : (1 : Fin 6) < 2) (by decide : (2 : Fin 6) < 3),
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h123),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h213),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h312)]
      simp only [iwasawaGen_def]
      rw [← stdExteriorBasis_singleton ℝ 6 x, extGen_mul_extGen_of_lt ℝ 6 hyz]
      obtain ⟨ε, hε⟩ := stdExteriorBasis_mul_exists_smul ℝ 6 {x} {y, z}
      rw [hε, map_zsmul, zsmul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_right_iff.mpr, mul_zero]
      intro hunion
      have hfin123 : ∀ x y z : Fin 6, y < z → ({x} ∪ {y, z} : Finset (Fin 6)) = {1, 2, 3} →
          (x = 1 ∧ y = 2 ∧ z = 3) ∨ (x = 2 ∧ y = 1 ∧ z = 3) ∨ (x = 3 ∧ y = 1 ∧ z = 2) := by
        decide
      rcases hfin123 x y z hyz hunion with h | h | h
      · exact absurd h h123
      · exact absurd h h213
      · exact absurd h h312
  have hcoord := congrArg ((stdExteriorBasis ℝ 6).coord {1, 2, 3}) hdw
  rw [map_zero, hw_sum, map_sum, map_sum] at hcoord
  have hterm : ∀ t : Set.powersetCard (Fin 6) 2,
      (stdExteriorBasis ℝ 6).coord {1, 2, 3} (f t • iwasawaDiff (stdExteriorBasis ℝ 6 t.1)) =
      if t.1 = {2, 4} ∨ t.1 = {3, 5} then -f t else 0 := by
    intro t
    rw [map_smul, smul_eq_mul]
    have hcases : ∀ {a b : Fin 6}, a < b →
        (stdExteriorBasis ℝ 6).coord {1, 2, 3} (iwasawaDiff (stdExteriorBasis ℝ 6 {a, b})) =
        if ({a, b} : Finset (Fin 6)) = {2, 4} ∨ ({a, b} : Finset (Fin 6)) = {3, 5} then
          -1 else 0 := by
      intro a b hab
      rw [← extGen_mul_extGen_of_lt ℝ 6 hab, iwasawaDiff_def,
        degOneExteriorDiff_leibniz ℝ 6 iwasawaDGen iwasawaDGen_mem (extGen_mem_one ℝ 6 a)]
      change (stdExteriorBasis ℝ 6).coord {1, 2, 3}
        (iwasawaDiff (iwasawaGen a) * iwasawaGen b +
          (1 : ℤ).negOnePow • (iwasawaGen a * iwasawaDiff (iwasawaGen b))) = _
      by_cases ha4 : a = 4
      · subst ha4
        have hb5 : b = 5 := by
          revert hab; fin_cases b <;> intro hab <;> first | exact absurd hab (by decide) | rfl
        subst hb5
        have hd4 : iwasawaDiff (iwasawaGen 4) =
            iwasawaGen 0 * iwasawaGen 2 - iwasawaGen 1 * iwasawaGen 3 := by
          rw [iwasawaDiff_gen]; rfl
        have hd5 : iwasawaDiff (iwasawaGen 5) =
            iwasawaGen 1 * iwasawaGen 2 + iwasawaGen 0 * iwasawaGen 3 := by
          rw [iwasawaDiff_gen]; rfl
        rw [hd4, hd5, show (1 : ℤ).negOnePow = -1 by decide, Units.neg_smul, one_smul]
        have hnot24 : ¬ (({4, 5} : Finset (Fin 6)) = {2, 4} ∨
            ({4, 5} : Finset (Fin 6)) = {3, 5}) := by
          decide
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot24)]
        have hc025 : (stdExteriorBasis ℝ 6).coord {1, 2, 3}
            ((iwasawaGen 0 * iwasawaGen 2) * iwasawaGen 5) = 0 := by
          simp only [iwasawaGen_def]
          rw [extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 2),
            ← stdExteriorBasis_singleton ℝ 6 5]
          obtain ⟨ε, hε⟩ := stdExteriorBasis_mul_exists_smul ℝ 6 {0, 2} {5}
          rw [hε, map_zsmul, zsmul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_apply, ite_eq_right_iff.mpr (by decide), mul_zero]
        have hc135 : (stdExteriorBasis ℝ 6).coord {1, 2, 3}
            ((iwasawaGen 1 * iwasawaGen 3) * iwasawaGen 5) = 0 := by
          simp only [iwasawaGen_def]
          rw [extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 3),
            ← stdExteriorBasis_singleton ℝ 6 5]
          obtain ⟨ε, hε⟩ := stdExteriorBasis_mul_exists_smul ℝ 6 {1, 3} {5}
          rw [hε, map_zsmul, zsmul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_apply, ite_eq_right_iff.mpr (by decide), mul_zero]
        have hc412 : (stdExteriorBasis ℝ 6).coord {1, 2, 3}
            (iwasawaGen 4 * (iwasawaGen 1 * iwasawaGen 2)) = 0 := by
          rw [htriple_123 4 1 2 (by decide)]; simp
        have hc403 : (stdExteriorBasis ℝ 6).coord {1, 2, 3}
            (iwasawaGen 4 * (iwasawaGen 0 * iwasawaGen 3)) = 0 := by
          rw [htriple_123 4 0 3 (by decide)]; simp
        simp only [sub_mul, mul_add, map_add, map_sub, map_neg, hc025, hc135, hc412, hc403,
          sub_self, add_zero, neg_zero]
      · have ha_lt4 : a.val < 4 := by
          have hab' : a.val < b.val := Fin.lt_def.mp hab
          have hb6 : b.val < 6 := b.isLt
          have ha4' : a.val ≠ 4 := fun h ↦ ha4 (Fin.ext h)
          omega
        have hda0 : iwasawaDiff (iwasawaGen a) = 0 := by
          fin_cases a <;> simp at ha_lt4 <;> simp [iwasawaDiff_gen]
        rw [hda0, zero_mul, zero_add, show (1 : ℤ).negOnePow = -1 by decide,
          Units.neg_smul, one_smul, map_neg]
        clear hda0 ha_lt4
        revert hab ha4
        fin_cases b <;> intro hab ha4 <;> dsimp only at hab ha4 ⊢
        · exact absurd hab (Fin.not_lt_zero a)
        · rw [iwasawaDiff_gen]; simp only [iwasawaDGen_mk_one]; norm_num
          have hfin1 : ∀ x : Fin 6, x < 1 →
              ¬(({x, 1} : Finset (Fin 6)) = {2, 4} ∨
                ({x, 1} : Finset (Fin 6)) = {3, 5}) := by decide
          exact not_or.mp (hfin1 a hab)
        · rw [iwasawaDiff_gen]; simp only [iwasawaDGen_mk_two]; norm_num
          have hfin2 : ∀ x : Fin 6, x < 2 →
              ¬(({x, 2} : Finset (Fin 6)) = {2, 4} ∨
                ({x, 2} : Finset (Fin 6)) = {3, 5}) := by decide
          exact not_or.mp (hfin2 a hab)
        · rw [iwasawaDiff_gen]; simp only [iwasawaDGen_mk_three]; norm_num
          have hfin3 : ∀ x : Fin 6, x < 3 →
              ¬(({x, 3} : Finset (Fin 6)) = {2, 4} ∨
                ({x, 3} : Finset (Fin 6)) = {3, 5}) := by decide
          exact not_or.mp (hfin3 a hab)
        · rw [iwasawaDiff_gen]; simp only [iwasawaDGen_mk_four]
          simp only [mul_sub, map_sub,
            htriple_123 _ _ _ (by decide : (0 : Fin 6) < 2),
            htriple_123 _ _ _ (by decide : (1 : Fin 6) < 3)]
          have hfin4 : ∀ x : Fin 6, x < 4 →
              (x = 2 ↔ (({x, 4} : Finset (Fin 6)) = {2, 4} ∨
                ({x, 4} : Finset (Fin 6)) = {3, 5})) := by decide
          simp only [Fin.reduceFinMk, Fin.isValue,
            zero_ne_one, Fin.reduceEq, and_self, ↓reduceIte, and_true, and_false]
          split_ifs with h1 h2 h2
          · norm_num
          · exact absurd ((hfin4 a hab).mp h1) h2
          · exact absurd ((hfin4 a hab).mpr h2) h1
          · norm_num
        · rw [iwasawaDiff_gen]; simp only [iwasawaDGen_mk_five]
          simp only [mul_add, map_add,
            htriple_123 _ _ _ (by decide : (1 : Fin 6) < 2),
            htriple_123 _ _ _ (by decide : (0 : Fin 6) < 3)]
          have ha_lt4' : a < 4 := by
            have h5 : a.val < 5 := (by decide : ∀ x y : Fin 6, x < y → x.val < 5) a 5 hab
            have ha4' : a.val ≠ 4 := fun h ↦ ha4 (Fin.ext h)
            exact Fin.lt_def.mpr (by omega)
          have hfin5 : ∀ x : Fin 6, x < 4 →
              (x = 3 ↔ (({x, 5} : Finset (Fin 6)) = {2, 4} ∨
                ({x, 5} : Finset (Fin 6)) = {3, 5})) := by decide
          simp only [Fin.reduceFinMk, Fin.isValue,
            zero_ne_one, Fin.reduceEq, and_self, ↓reduceIte, and_false, and_true,
            add_zero]
          split_ifs with h1 h2 h2
          · norm_num
          · exact absurd ((hfin5 a ha_lt4').mp h1) h2
          · exact absurd ((hfin5 a ha_lt4').mpr h2) h1
          · norm_num
    have hcases_t : (stdExteriorBasis ℝ 6).coord {1, 2, 3}
        (iwasawaDiff (stdExteriorBasis ℝ 6 t.1)) =
        if t.1 = {2, 4} ∨ t.1 = {3, 5} then -1 else 0 := by
      obtain ⟨i, j, hij_ne, hts⟩ := Finset.card_eq_two.mp t.2
      rcases lt_trichotomy i j with hab | rfl | hab
      · rw [hts]; exact hcases hab
      · exact absurd rfl hij_ne
      · rw [hts, Finset.pair_comm i j]; exact hcases hab
    rw [hcases_t]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun t _ ↦ by rw [LinearMap.map_smul, hterm t]] at hcoord
  have h24 : #({2, 4} : Finset (Fin 6)) = 2 := by decide
  have h35 : #({3, 5} : Finset (Fin 6)) = 2 := by decide
  rw [sum_powersetCard2_24_35 (fun x ↦ -f x) h24 h35] at hcoord
  rw [hcoord_w {2, 4} h24, hcoord_w {3, 5} h35]
  linarith

private lemma iwasawa_coord_mul_gen1_eq_zero {s₀ : Finset (Fin 6)} (hs₀ : (1 : Fin 6) ∉ s₀)
    (z : ExteriorAlgebra ℝ (Fin 6 → ℝ)) :
    (stdExteriorBasis ℝ 6).coord s₀ (z * iwasawaGen 1) = 0 := by
  rw [← (stdExteriorBasis ℝ 6).sum_repr z, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  simp only [iwasawaGen_def]
  rw [smul_mul_assoc, map_smul, ← stdExteriorBasis_singleton ℝ 6 1]
  obtain ⟨ε, hε⟩ := stdExteriorBasis_mul_exists_smul ℝ 6 t {1}
  have hne : t ∪ {1} ≠ s₀ := by
    intro heq; rw [← heq] at hs₀
    exact hs₀ (Finset.mem_union_right _ (Finset.mem_singleton_self 1))
  rw [hε, map_zsmul, zsmul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, smul_zero]

private lemma iwasawa_gen0_mul_ker2_coord_sum {v₀ : ExteriorAlgebra ℝ (Fin 6 → ℝ)}
    (hv0_mem : v₀ ∈ degOneGrading ℝ 6 2)
    (hv0_sum : (stdExteriorBasis ℝ 6).coord {2, 4} v₀ +
      (stdExteriorBasis ℝ 6).coord {3, 5} v₀ = 0) :
    (stdExteriorBasis ℝ 6).coord {0, 2, 4} (iwasawaGen 0 * v₀) +
      (stdExteriorBasis ℝ 6).coord {0, 3, 5} (iwasawaGen 0 * v₀) = 0 := by
  obtain ⟨g, hv₀_sum, hcoord_v0⟩ := degOneGrading_two_basis_expansion hv0_mem
  have h24 : #({2, 4} : Finset (Fin 6)) = 2 := by decide
  have h35 : #({3, 5} : Finset (Fin 6)) = 2 := by decide
  have hsum_v0 : g ⟨{2, 4}, h24⟩ + g ⟨{3, 5}, h35⟩ = 0 := by
    rw [← hcoord_v0 {2, 4} h24, ← hcoord_v0 {3, 5} h35]; exact hv0_sum
  rw [hv₀_sum, Finset.mul_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  have hterm0 : ∀ t : Set.powersetCard (Fin 6) 2,
      (stdExteriorBasis ℝ 6).coord {0, 2, 4} (iwasawaGen 0 * (g t • stdExteriorBasis ℝ 6 t.1)) +
        (stdExteriorBasis ℝ 6).coord {0, 3, 5}
          (iwasawaGen 0 * (g t • stdExteriorBasis ℝ 6 t.1)) =
      if t.1 = {2, 4} ∨ t.1 = {3, 5} then g t else 0 := by
    intro t
    rw [mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hcases0 : ∀ {a b : Fin 6}, a < b →
        (stdExteriorBasis ℝ 6).coord {0, 2, 4} (iwasawaGen 0 * stdExteriorBasis ℝ 6 {a, b}) +
          (stdExteriorBasis ℝ 6).coord {0, 3, 5}
            (iwasawaGen 0 * stdExteriorBasis ℝ 6 {a, b}) =
        if ({a, b} : Finset (Fin 6)) = {2, 4} ∨
            ({a, b} : Finset (Fin 6)) = {3, 5} then 1 else 0 := by
      intro a b hab
      rw [← extGen_mul_extGen_of_lt ℝ 6 hab]
      by_cases h0a : (0 : Fin 6) = a
      · subst h0a
        simp only [iwasawaGen_def]
        rw [← mul_assoc, extGen_mul_self ℝ 6 0, zero_mul, map_zero, map_zero, add_zero,
          ite_eq_right_iff.mpr]
        fin_cases b <;> decide
      · have h0lt : (0 : Fin 6) < a := lt_of_le_of_ne (Fin.zero_le a) h0a
        change (stdExteriorBasis ℝ 6).coord {0, 2, 4}
            (iwasawaGen 0 * (iwasawaGen a * iwasawaGen b)) +
          (stdExteriorBasis ℝ 6).coord {0, 3, 5}
            (iwasawaGen 0 * (iwasawaGen a * iwasawaGen b)) = _
        rw [iwasawaGen_triple_eq h0lt hab, Module.Basis.coord_apply, Module.Basis.repr_self,
          Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
          Finsupp.single_apply]
        have hfin : ∀ x y : Fin 6, (0 : Fin 6) < x → x < y →
            ((({0, x, y} : Finset (Fin 6)) = {0, 2, 4} ∨
                ({0, x, y} : Finset (Fin 6)) = {0, 3, 5}) ↔
              (({x, y} : Finset (Fin 6)) = {2, 4} ∨ ({x, y} : Finset (Fin 6)) = {3, 5})) ∧
            ¬ (({0, x, y} : Finset (Fin 6)) = {0, 2, 4} ∧
                ({0, x, y} : Finset (Fin 6)) = {0, 3, 5}) := by
          decide
        obtain ⟨hiff, hdisj⟩ := hfin a b h0lt hab
        split_ifs at hiff hdisj ⊢ <;> simp_all
    have hcases0_t :
        (stdExteriorBasis ℝ 6).coord {0, 2, 4} (iwasawaGen 0 * stdExteriorBasis ℝ 6 t.1) +
          (stdExteriorBasis ℝ 6).coord {0, 3, 5} (iwasawaGen 0 * stdExteriorBasis ℝ 6 t.1) =
        if t.1 = {2, 4} ∨ t.1 = {3, 5} then 1 else 0 := by
      obtain ⟨i, j, hij_ne, hts⟩ := Finset.card_eq_two.mp t.2
      rcases lt_trichotomy i j with hab | rfl | hab
      · rw [hts]; exact hcases0 hab
      · exact absurd rfl hij_ne
      · rw [hts, Finset.pair_comm i j]; exact hcases0 hab
    rw [← mul_add, hcases0_t]; split_ifs <;> ring
  simp_rw [hterm0]
  rw [sum_powersetCard2_24_35 g h24 h35, hsum_v0]

private lemma iwasawa_tripleMasseyCocycle_coord_sum
    (u v s₂ : ExteriorAlgebra ℝ (Fin 6 → ℝ))
    (h_gen0_v0 :
      (stdExteriorBasis ℝ 6).coord {0, 2, 4}
          (iwasawaGen 0 * (v - iwasawaGen 5 * iwasawaGen 3 - s₂ * iwasawaGen 1)) +
        (stdExteriorBasis ℝ 6).coord {0, 3, 5}
          (iwasawaGen 0 * (v - iwasawaGen 5 * iwasawaGen 3 - s₂ * iwasawaGen 1)) = 0) :
    (stdExteriorBasis ℝ 6).coord {0, 2, 4}
        (iwasawaCDGA.1.tripleMasseyCocycle 1 2 (iwasawaGen 0) (iwasawaGen 1) u v) +
      (stdExteriorBasis ℝ 6).coord {0, 3, 5}
        (iwasawaCDGA.1.tripleMasseyCocycle 1 2 (iwasawaGen 0) (iwasawaGen 1) u v) = 1 := by
  have h_v_split : v =
      (v - iwasawaGen 5 * iwasawaGen 3 - s₂ * iwasawaGen 1) +
      iwasawaGen 5 * iwasawaGen 3 + s₂ * iwasawaGen 1 := by abel
  have h_53 : iwasawaGen 0 * (iwasawaGen 5 * iwasawaGen 3) =
      -stdExteriorBasis ℝ 6 {0, 3, 5} := by
    change iwasawaGen 0 * (extGen ℝ 6 5 * extGen ℝ 6 3) = _
    rw [extGen_mul_swap ℝ 6 5 3, mul_neg]
    change -(iwasawaGen 0 * (iwasawaGen 3 * iwasawaGen 5)) = _
    rw [iwasawaGen_triple_eq (by decide : (0 : Fin 6) < 3) (by decide : (3 : Fin 6) < 5)]
  have h_term : ∀ s₀ : Finset (Fin 6), (1 : Fin 6) ∉ s₀ →
      (stdExteriorBasis ℝ 6).coord s₀ (iwasawaGen 0 * v) =
      (stdExteriorBasis ℝ 6).coord s₀
          (iwasawaGen 0 * (v - iwasawaGen 5 * iwasawaGen 3 - s₂ * iwasawaGen 1)) -
        (stdExteriorBasis ℝ 6).coord s₀ (stdExteriorBasis ℝ 6 {0, 3, 5}) := by
    intro s₀ hs₀
    conv_lhs => arg 2; rw [h_v_split]
    simp only [mul_add, ← mul_assoc (iwasawaGen 0) s₂ (iwasawaGen 1),
      iwasawa_coord_mul_gen1_eq_zero hs₀ (iwasawaGen 0 * s₂), h_53, map_add, map_neg]
    ring
  have hc1 : (stdExteriorBasis ℝ 6).coord {0, 2, 4} (stdExteriorBasis ℝ 6 {0, 3, 5}) = 0 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      ite_eq_right_iff.mpr (by decide)]
  have hc2 : (stdExteriorBasis ℝ 6).coord {0, 3, 5} (stdExteriorBasis ℝ 6 {0, 3, 5}) = 1 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  simp only [TauCeti.IsDGAlgebra.tripleMasseyCocycle_def, show (1 : ℤ).negOnePow = -1 by decide,
    show ((1 : ℤ) + 2 - 1).negOnePow = 1 by decide,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
    map_add, map_neg, iwasawa_coord_mul_gen1_eq_zero (s₀ := {0, 2, 4}) (by decide) u,
    iwasawa_coord_mul_gen1_eq_zero (s₀ := {0, 3, 5}) (by decide) u,
    h_term {0, 2, 4} (by decide), h_term {0, 3, 5} (by decide), hc1, hc2]
  linear_combination -h_gen0_v0

/-- **Remark 2.3 (`arXiv:2304.10296`)**:
On the real minimal model $A$ of the Iwasawa manifold, the higher-degree real triple Massey
product $\langle [\eta_1], [\eta_3\eta_4], [\eta_2] \rangle$ landing in $H^3(A)$ is well-defined
and non-trivial. -/
theorem iwasawa_remark_higher_degree_massey :
    let z₁ : iwasawaCDGA.1.Cohomology :=
      Ideal.Quotient.mk iwasawaCDGA.1.boundaries.asIdeal
        ⟨iwasawaGen 0, iwasawaCDGA.1.mem_cycles.mpr (by simp )⟩
    let z₂ : iwasawaCDGA.1.Cohomology :=
      Ideal.Quotient.mk iwasawaCDGA.1.boundaries.asIdeal
        ⟨iwasawaGen 2 * iwasawaGen 3, iwasawaCDGA.1.mem_cycles.mpr (by
          change degOneExteriorDiff ℝ 6 iwasawaDGen iwasawaDGen_mem
            (extGen ℝ 6 2 * extGen ℝ 6 3) = 0
          rw [degOneExteriorDiff_leibniz ℝ 6 iwasawaDGen iwasawaDGen_mem (extGen_mem_one ℝ 6 2)]
          change iwasawaDiff (iwasawaGen 2) * iwasawaGen 3 +
            (1 : ℤ).negOnePow • (iwasawaGen 2 * iwasawaDiff (iwasawaGen 3)) = 0
          simp )⟩
    let z₃ : iwasawaCDGA.1.Cohomology :=
      Ideal.Quotient.mk iwasawaCDGA.1.boundaries.asIdeal
        ⟨iwasawaGen 1, iwasawaCDGA.1.mem_cycles.mpr (by simp )⟩
    iwasawaCDGA.1.IsMasseyDefined (by omega : 2 ≤ 3) ![1, 2, 1] ![z₁, z₂, z₃] ∧
      ¬ iwasawaCDGA.1.IsMasseyTrivial (by omega : 2 ≤ 3) ![1, 2, 1] ![z₁, z₂, z₃] := by
  dsimp only
  have hd0 : iwasawaDiff (iwasawaGen 0) = 0 := by simp
  have hd1 : iwasawaDiff (iwasawaGen 1) = 0 := by simp
  have hd2 : iwasawaDiff (iwasawaGen 2) = 0 := by simp
  have hd3 : iwasawaDiff (iwasawaGen 3) = 0 := by simp
  have hd23 : iwasawaDiff (iwasawaGen 2 * iwasawaGen 3) = 0 := by
    change degOneExteriorDiff ℝ 6 iwasawaDGen iwasawaDGen_mem (extGen ℝ 6 2 * extGen ℝ 6 3) = 0
    rw [degOneExteriorDiff_leibniz ℝ 6 iwasawaDGen iwasawaDGen_mem (extGen_mem_one ℝ 6 2)]
    change iwasawaDiff (iwasawaGen 2) * iwasawaGen 3 +
      (1 : ℤ).negOnePow • (iwasawaGen 2 * iwasawaDiff (iwasawaGen 3)) = 0
    rw [hd2, hd3, zero_mul, mul_zero, smul_zero, add_zero]
  have hdu0 : iwasawaDiff (-(iwasawaGen 4 * iwasawaGen 3)) =
      (1 : ℤ).negOnePow • (iwasawaGen 0 * (iwasawaGen 2 * iwasawaGen 3)) := by
    rw [map_neg]
    change -(degOneExteriorDiff ℝ 6 iwasawaDGen iwasawaDGen_mem (extGen ℝ 6 4 * extGen ℝ 6 3)) = _
    rw [degOneExteriorDiff_leibniz ℝ 6 iwasawaDGen iwasawaDGen_mem (extGen_mem_one ℝ 6 4)]
    change -(iwasawaDiff (iwasawaGen 4) * iwasawaGen 3 +
      (1 : ℤ).negOnePow • (iwasawaGen 4 * iwasawaDiff (iwasawaGen 3))) = _
    rw [iwasawaDiff_gen, hd3, mul_zero, smul_zero, add_zero]
    simp only [iwasawaDGen_four, iwasawaGen_def]
    rw [sub_mul, mul_assoc (extGen ℝ 6 1), extGen_mul_self ℝ 6 3, mul_zero, sub_zero,
      show (1 : ℤ).negOnePow = -1 by decide, Units.neg_smul, one_smul, mul_assoc]
  have hdv0 : iwasawaDiff (iwasawaGen 5 * iwasawaGen 3) =
      (2 : ℤ).negOnePow • ((iwasawaGen 2 * iwasawaGen 3) * iwasawaGen 1) := by
    change degOneExteriorDiff ℝ 6 iwasawaDGen iwasawaDGen_mem (extGen ℝ 6 5 * extGen ℝ 6 3) = _
    rw [degOneExteriorDiff_leibniz ℝ 6 iwasawaDGen iwasawaDGen_mem (extGen_mem_one ℝ 6 5)]
    change iwasawaDiff (iwasawaGen 5) * iwasawaGen 3 +
      (1 : ℤ).negOnePow • (iwasawaGen 5 * iwasawaDiff (iwasawaGen 3)) = _
    rw [iwasawaDiff_gen, hd3, mul_zero, smul_zero, add_zero]
    simp only [iwasawaDGen_five, iwasawaGen_def]
    rw [add_mul, mul_assoc (extGen ℝ 6 0), extGen_mul_self ℝ 6 3, mul_zero, add_zero,
      show (2 : ℤ).negOnePow = 1 by decide, one_smul,
      mul_assoc (extGen ℝ 6 2), extGen_mul_swap ℝ 6 3 1, mul_neg,
      ← mul_assoc (extGen ℝ 6 2), extGen_mul_swap ℝ 6 2 1, neg_mul, neg_neg, mul_assoc]
  have hu0_mem : -(iwasawaGen 4 * iwasawaGen 3) ∈ degOneGrading ℝ 6 (1 + 2 - 1) := by
    rw [show (1 : ℤ) + 2 - 1 = 2 by decide]; exact neg_mem (extGen_mul_mem_two' ℝ 6 4 3)
  have hv0_mem : iwasawaGen 5 * iwasawaGen 3 ∈ degOneGrading ℝ 6 (2 + 1 - 1) := by
    rw [show (2 : ℤ) + 1 - 1 = 2 by decide]; exact extGen_mul_mem_two' ℝ 6 5 3
  constructor
  · rw [TauCeti.IsDGAlgebra.isMasseyDefined_iff]
    refine ⟨fun i j ↦ match i.val, j.val with
      | 0, 0 => iwasawaGen 0 | 1, 1 => iwasawaGen 2 * iwasawaGen 3 | 2, 2 => iwasawaGen 1
      | 0, 1 => -(iwasawaGen 4 * iwasawaGen 3) | 1, 2 => iwasawaGen 5 * iwasawaGen 3
      | _, _ => 0, ?_, ?_, ?_⟩
    · intro i j hij hnot
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | exact absurd hnot (by decide) |
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            TauCeti.IsDGAlgebra.masseyDegree_self, TauCeti.IsDGAlgebra.masseyDegree_three_zero_one,
            TauCeti.IsDGAlgebra.masseyDegree_three_one_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
           first | exact extGen_mem_one ℝ 6 0 | exact hu0_mem | exact extGen_mul_mem_two' ℝ 6 2 3
                 | exact hv0_mem | exact extGen_mem_one ℝ 6 1)
    · intro i; fin_cases i
      · exact ⟨iwasawaCDGA.1.mem_cycles.mpr hd0, rfl⟩
      · exact ⟨iwasawaCDGA.1.mem_cycles.mpr hd23, rfl⟩
      · exact ⟨iwasawaCDGA.1.mem_cycles.mpr hd1, rfl⟩
    · intro i j hij hnot
      have hIco01 : Finset.Ico (0 : Fin 3) 1 = {0} := by decide
      have hIco12 : Finset.Ico (1 : Fin 3) 2 = {1} := by decide
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | exact absurd hnot (by decide) |
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hIco01, hIco12,
            Finset.sum_singleton]
           first | exact hdu0 | exact hdv0)
  · rw [iwasawaCDGA.1.isTripleMasseyTrivial_iff_exists]
    rintro ⟨a₁, a₂, a₃, u, v, ⟨ha₁_mem, ha₂_mem, ha₃_mem, hu_mem, hv_mem,
      ⟨da₁, cla₁⟩, ⟨da₂, cla₂⟩, ⟨da₃, cla₃⟩, _, hdv⟩, ⟨Ψ, hΨ⟩⟩
    have uniq1 : ∀ b ∈ degOneGrading ℝ 6 1, ∀ η ∈ degOneGrading ℝ 6 1,
        ∀ (hb : iwasawaDiff b = 0) (hη : iwasawaDiff η = 0),
        Ideal.Quotient.mk iwasawaCDGA.1.boundaries.asIdeal
          ⟨b, iwasawaCDGA.1.mem_cycles.mpr hb⟩ =
        Ideal.Quotient.mk iwasawaCDGA.1.boundaries.asIdeal
          ⟨η, iwasawaCDGA.1.mem_cycles.mpr hη⟩ → b = η := by
      intro b hb η hη hb0 hη0 hcl
      have hsub : b - η ∈ LinearMap.range iwasawaDiff := by
        have h0 : Ideal.Quotient.mk iwasawaCDGA.1.boundaries.asIdeal
            ((⟨b, iwasawaCDGA.1.mem_cycles.mpr hb0⟩ : iwasawaCDGA.1.cycles) -
              ⟨η, iwasawaCDGA.1.mem_cycles.mpr hη0⟩) = 0 := by rw [RingHom.map_sub, hcl, sub_self]
        rwa [iwasawaCDGA.1.quotientMk_eq_zero_iff, iwasawaCDGA.1.mem_boundaries] at h0
      obtain ⟨s, hs_mem, hs_eq⟩ := exists_homog_preimage_of_mem_range
        iwasawaCDGA.1 1 (sub_mem hb hη) hsub
      rw [show (1 : ℤ) - 1 = 0 by decide] at hs_mem
      rw [iwasawaDiff_eq_zero_on_zero hs_mem] at hs_eq
      exact sub_eq_zero.mp hs_eq.symm
    have ha₁_eq := uniq1 a₁ ha₁_mem (iwasawaGen 0) (extGen_mem_one ℝ 6 0) da₁ hd0 cla₁
    have ha₃_eq := uniq1 a₃ ha₃_mem (iwasawaGen 1) (extGen_mem_one ℝ 6 1) da₃ hd1 cla₃
    subst ha₁_eq ha₃_eq
    obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ :
        ∃ s₂ ∈ degOneGrading ℝ 6 1, a₂ - iwasawaGen 2 * iwasawaGen 3 = iwasawaDiff s₂ := by
      have hsub : a₂ - iwasawaGen 2 * iwasawaGen 3 ∈ LinearMap.range iwasawaDiff := by
        have h0 : Ideal.Quotient.mk iwasawaCDGA.1.boundaries.asIdeal
            (⟨a₂, iwasawaCDGA.1.mem_cycles.mpr da₂⟩ -
              ⟨iwasawaGen 2 * iwasawaGen 3, iwasawaCDGA.1.mem_cycles.mpr hd23⟩) = 0 := by
          rw [RingHom.map_sub, cla₂, sub_self]
        rwa [iwasawaCDGA.1.quotientMk_eq_zero_iff, iwasawaCDGA.1.mem_boundaries] at h0
      obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ := exists_homog_preimage_of_mem_range
        iwasawaCDGA.1 2 (sub_mem ha₂_mem (extGen_mul_mem_two' ℝ 6 2 3)) hsub
      rw [show (2 : ℤ) - 1 = 1 by decide] at hs₂_mem
      exact ⟨s₂, hs₂_mem, hs₂_eq.symm⟩
    have hdv_diff : iwasawaDiff (v - iwasawaGen 5 * iwasawaGen 3 - s₂ * iwasawaGen 1) = 0 := by
      have hds2 : iwasawaDiff (s₂ * iwasawaGen 1) = iwasawaDiff s₂ * iwasawaGen 1 := by
        change degOneExteriorDiff ℝ 6 iwasawaDGen iwasawaDGen_mem (s₂ * extGen ℝ 6 1) =
          degOneExteriorDiff ℝ 6 iwasawaDGen iwasawaDGen_mem s₂ * extGen ℝ 6 1
        rw [degOneExteriorDiff_leibniz ℝ 6 iwasawaDGen iwasawaDGen_mem hs₂_mem]
        have hd1' : degOneExteriorDiff ℝ 6 iwasawaDGen iwasawaDGen_mem (extGen ℝ 6 1) = 0 := hd1
        rw [hd1', mul_zero, smul_zero, add_zero]
      rw [map_sub, map_sub, hdv, hdv0, hds2, ← hs₂_eq,
        show (2 : ℤ).negOnePow = 1 by decide, Units.val_one, Int.cast_one]
      simp only [one_smul, sub_mul]; abel
    have hv0_mem : v - iwasawaGen 5 * iwasawaGen 3 - s₂ * iwasawaGen 1 ∈ degOneGrading ℝ 6 2 := by
      refine sub_mem (sub_mem hv_mem (extGen_mul_mem_two' ℝ 6 5 3)) ?_
      have hm := SetLike.mul_mem_graded hs₂_mem (extGen_mem_one ℝ 6 1)
      change s₂ * extGen ℝ 6 1 ∈ degOneGrading ℝ 6 2
      simpa only [show (1 : ℤ) + 1 = 2 by decide] using hm
    have hv0_sum := iwasawa_ker2_coord_sum hv0_mem hdv_diff
    have h_lhs0 := iwasawaDiff_coord_024_add_035 Ψ
    have h_gen0_v0 := iwasawa_gen0_mul_ker2_coord_sum hv0_mem hv0_sum
    have h_rhs := iwasawa_tripleMasseyCocycle_coord_sum u v s₂ h_gen0_v0
    rw [hΨ, h_rhs] at h_lhs0
    exact one_ne_zero h_lhs0

end RemarkHigherDegreeMassey

end Papers.arxiv_2304_10296
