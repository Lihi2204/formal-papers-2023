module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanta Samanta, "On the Counting of
   Involutory MDS Matrices", arXiv:2310.00090 (v4), https://arxiv.org/abs/2310.00090, DOI:
   https://doi.org/10.1007/s12095-024-00756-5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2310_00090.Defs
public import Papers.arxiv_2310_00090.SubmatrixCharacterization

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples for Source Notes in `arXiv:2310.00090v4`

This module formalizes concrete counterexamples on canonical finite fields (`GaloisField 2 1` and
`GaloisField 2 2`) for Susanta Samanta, *On the Counting of Involutory MDS Matrices*
(`arXiv:2310.00090v4`, `IMDS.tex`):

1. **Theorem 4 (`\label{Th_Hadamard_singular}`, Section 5)**: the statement asserts that
   every NMDS Hadamard matrix over `𝔽_{2^r}` is nonsingular without excluding order `n = 2^1 = 2`,
   whereas the proof uses `c^{n - 2} = 0` for `c = 0` (`n - 2 > 0`, i.e., `n = 2^m ≥ 4`).
   Over `GaloisField 2 1`, `ffHadamard (![1, 1])` is a singular `2 × 2` Hadamard NMDS matrix.
2. **Theorem 5 (`\label{Th_TypeII_NMDS}`, Section 5)**: the statement asserts that no
   `2n × 2n` Type-II circulant-like matrix over `𝔽_{2^r}` is NMDS for even `n`, whereas the proof
   uses `3d + 1 < 4d` (`d ≥ 2`, i.e., even `n ≥ 4`). Over `GaloisField 2 2` (`n = 2`,
   `d = 1`), `typeIICirculantLike (![1, α])` for `α ∉ {0, 1}` is a `4 × 4` Type-II circulant-like
   NMDS matrix.
3. **Lemma 6 (`\label{Lemma_2_MDS_Counting}`, Section 4, historical v1 note)**: in
   `arXiv:2310.00090v1` (Lemma 7), the statement printed `(2^r - 1)^3 * (2^r - 3)` by a
   typographical slip, which was corrected in `arXiv:2310.00090v4` (Lemma 6) to the true count
   `(2^r - 1)^3 * (2^r - 2)`. `erratum_lemma7_mds2_count_counterexample` retains the `r = 2`
   (`GaloisField 2 2`) verification that the true count is `54 ≠ 27`.

## Main declarations

* `Papers.arxiv_2310_00090.erratum_lemma7_mds2_count_counterexample`
* `Papers.arxiv_2310_00090.erratum_theorem5_hadamard_singular_n2_counterexample`
* `Papers.arxiv_2310_00090.erratum_theorem9_typeII_nmds_n2_counterexample`
-/

public section

namespace Papers.arxiv_2310_00090

open scoped Matrix

/-! ### Erratum 1: Count of `2 × 2` MDS matrices over `GaloisField 2 2` -/

private lemma isMDSMatrix_fin2_iff {F : Type*} [Field F] [DecidableEq F]
    (M : Matrix (Fin 2) (Fin 2) F) :
    IsMDSMatrix M ↔
      M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0 ∧ M 1 1 ≠ 0 ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
  rw [isMDSMatrix_iff_forall_submatrix_isUnit (by omega)]
  constructor
  · intro h
    have h1 (i j : Fin 2) : M i j ≠ 0 := by
      have hu := h 1 le_rfl (by omega) (fun _ ↦ i) (fun _ ↦ j)
        (fun a b _ ↦ Subsingleton.elim a b) (fun a b _ ↦ Subsingleton.elim a b)
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one] at hu
      exact hu
    have h2 := h 2 (by omega) le_rfl id id Function.injective_id Function.injective_id
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two] at h2
    exact ⟨h1 0 0, h1 0 1, h1 1 0, h1 1 1, h2⟩
  · rintro ⟨h00, h01, h10, h11, hdet⟩ g hg1 hg r c hr hc
    have hg_cases : g = 1 ∨ g = 2 := by omega
    rcases hg_cases with rfl | rfl
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one,
        Matrix.submatrix_apply]
      rcases Fin.exists_fin_two.mp ⟨r 0, rfl⟩ with hr0 | hr0 <;>
        rcases Fin.exists_fin_two.mp ⟨c 0, rfl⟩ with hc0 | hc0 <;>
        simp [hr0, hc0, h00, h01, h10, h11]
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two,
        Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
        Matrix.submatrix_apply]
      have hr_cases : (r 0 = 0 ∧ r 1 = 1) ∨ (r 0 = 1 ∧ r 1 = 0) := by
        have hne : r 0 ≠ r 1 := hr.ne (by decide)
        rcases Fin.exists_fin_two.mp ⟨r 0, rfl⟩ with hr0 | hr0 <;>
          rcases Fin.exists_fin_two.mp ⟨r 1, rfl⟩ with hr1 | hr1 <;> simp_all
      have hc_cases : (c 0 = 0 ∧ c 1 = 1) ∨ (c 0 = 1 ∧ c 1 = 0) := by
        have hne : c 0 ≠ c 1 := hc.ne (by decide)
        rcases Fin.exists_fin_two.mp ⟨c 0, rfl⟩ with hc0 | hc0 <;>
          rcases Fin.exists_fin_two.mp ⟨c 1, rfl⟩ with hc1 | hc1 <;> simp_all
      rcases hr_cases with ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩ <;>
        rcases hc_cases with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩ <;>
        simp only [hr0, hr1, hc0, hc1]
      · exact hdet
      · intro h
        apply hdet
        linear_combination -h
      · intro h
        apply hdet
        linear_combination -h
      · simpa [mul_comm] using hdet

/-- **Verification of Lemma 6 (`\label{Lemma_2_MDS_Counting}`, historical v1-vs-v4 note)**:
Over `F = GaloisField 2 2` (`r = 2`), the number of `2 × 2` MDS matrices is `54`
(`= (2^2 - 1)^3 * (2^2 - 2)` as stated in `arXiv:2310.00090v4` Lemma 6), rather than
`(2^2 - 1)^3 * (2^2 - 3) = 27` (the typographical slip in `arXiv:2310.00090v1` Lemma 7). -/
theorem erratum_lemma7_mds2_count_counterexample :
    let F := GaloisField 2 2
    let _ : DecidableEq F := Classical.decEq F
    Nat.card {M : Matrix (Fin 2) (Fin 2) F // IsMDSMatrix M} = 54 ∧
      (2 ^ 2 - 1) ^ 3 * (2 ^ 2 - 3) = 27 := by
  classical
  dsimp only
  refine ⟨?_, by norm_num⟩
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  rw [Nat.card_eq_fintype_card]
  have he_pred : ∀ M : Matrix (Fin 2) (Fin 2) F,
      IsMDSMatrix M ↔
        (M 0 0 ≠ 0 ∧ M 0 1 ≠ 0 ∧ M 1 0 ≠ 0) ∧ (M 1 1 ≠ 0 ∧ M 1 1 ≠ (M 0 0)⁻¹ * M 0 1 * M 1 0) := by
    intro M
    rw [isMDSMatrix_fin2_iff]
    constructor
    · rintro ⟨h00, h01, h10, h11, hdet⟩
      refine ⟨⟨h00, h01, h10⟩, h11, fun heq ↦ hdet ?_⟩
      rw [heq]
      field_simp [h00]
      ring
    · rintro ⟨⟨h00, h01, h10⟩, h11, hne⟩
      refine ⟨h00, h01, h10, h11, fun hdet ↦ hne ?_⟩
      have hmul : M 0 0 * M 1 1 = M 0 1 * M 1 0 := sub_eq_zero.mp hdet
      calc M 1 1 = (M 0 0)⁻¹ * (M 0 0 * M 1 1) := by field_simp [h00]
        _ = (M 0 0)⁻¹ * (M 0 1 * M 1 0) := by rw [hmul]
        _ = (M 0 0)⁻¹ * M 0 1 * M 1 0 := by ring
  let P := {t : F × F × F // t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0}
  have hcardP : Fintype.card P = 27 := by
    let eP : P ≃ {x : F // x ≠ 0} × {x : F // x ≠ 0} × {x : F // x ≠ 0} :=
      { toFun := fun t ↦ (⟨t.1.1, t.2.1⟩, ⟨t.1.2.1, t.2.2.1⟩, ⟨t.1.2.2, t.2.2.2⟩)
        invFun := fun q ↦ ⟨(q.1.1, q.2.1.1, q.2.2.1), q.1.2, q.2.1.2, q.2.2.2⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    have hnz : Fintype.card {x : F // x ≠ 0} = 3 := by
      have h := Fintype.card_subtype_compl (fun x : F ↦ x = 0)
      simp only [Fintype.card_unique, hcardF] at h
      exact h
    rw [Fintype.card_congr eP, Fintype.card_prod, Fintype.card_prod, hnz]
  have hfiber : ∀ t : P,
      Fintype.card {d : F // d ≠ 0 ∧ d ≠ t.1.1⁻¹ * t.1.2.1 * t.1.2.2} = 2 := by
    intro ⟨⟨a, b, c⟩, ha, hb, hc⟩
    have hval_ne : a⁻¹ * b * c ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero ha) hb) hc
    let bad : Finset F := {0, a⁻¹ * b * c}
    have hbad_card : bad.card = 2 := Finset.card_pair hval_ne.symm
    have hsub : Fintype.card {d : F // d ≠ 0 ∧ d ≠ a⁻¹ * b * c} =
        Fintype.card {d : F // d ∉ bad} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun d ↦ ?_)
      simp [bad, not_or]
    rw [hsub, Fintype.card_subtype_compl, Fintype.card_coe, hcardF, hbad_card]
  let eTotal : {M : Matrix (Fin 2) (Fin 2) F // IsMDSMatrix M} ≃
      Σ t : P, {d : F // d ≠ 0 ∧ d ≠ t.1.1⁻¹ * t.1.2.1 * t.1.2.2} :=
    { toFun := fun M ↦
        ⟨⟨(M.1 0 0, M.1 0 1, M.1 1 0), ((he_pred M.1).mp M.2).1⟩,
          ⟨M.1 1 1, ((he_pred M.1).mp M.2).2⟩⟩
      invFun := fun s ↦
        ⟨!![s.1.1.1, s.1.1.2.1; s.1.1.2.2, s.2.1],
          (he_pred _).mpr ⟨s.1.2, s.2.2⟩⟩
      left_inv := fun ⟨M, _⟩ ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun ⟨⟨⟨_, _, _⟩, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr eTotal, Fintype.card_sigma]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, hcardP, smul_eq_mul]

/-! ### Erratum 2: Singular `2 × 2` Hadamard NMDS matrix over `GaloisField 2 1` -/

/-- **Counterexample to Theorem 4 (`\label{Th_Hadamard_singular}`) for order `n = 2`**:
Over `GaloisField 2 1`, the `2 × 2` Finite Field Hadamard matrix `M = ffHadamard (![1, 1])` is
singular (`¬ IsUnit M`) yet is a Near-MDS matrix (`IsNMDSMatrix M`). -/
theorem erratum_theorem5_hadamard_singular_n2_counterexample :
    let F := GaloisField 2 1
    let _ : DecidableEq F := Classical.decEq F
    let M : Matrix (Fin 2) (Fin 2) F := ffHadamard (m := 1) (![1, 1])
    ¬ IsUnit M ∧ IsNMDSMatrix M := by
  classical
  dsimp only
  let F := GaloisField 2 1
  let M : Matrix (Fin 2) (Fin 2) F := ffHadamard (m := 1) (![1, 1])
  have hM_entries : ∀ i j : Fin 2, M i j = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M, ffHadamard_apply_xor]
  have hnotUnit : ¬ IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp [hM_entries]
  refine ⟨hnotUnit, ?_⟩
  rw [isNMDSMatrix_iff_forall_submatrix (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · intro hMDS
    have hu := (isMDSMatrix_iff_forall_submatrix_isUnit (by omega : 1 ≤ 2) M).mp hMDS
      2 (by omega) le_rfl id id Function.injective_id Function.injective_id
    simp only [Matrix.submatrix_id_id] at hu
    exact hnotUnit hu
  · intro g hg1 hg r c _ _
    have hg_eq : g = 1 := by omega
    subst hg_eq
    refine ⟨0, Function.injective_of_subsingleton _, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
    change ¬M (r 0) (c 0) = 0
    simp [hM_entries]
  · intro g hg1 hg r c _ _
    have hg_eq : g = 1 := by omega
    subst hg_eq
    refine ⟨0, Function.injective_of_subsingleton _, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
    change ¬M (r 0) (c 0) = 0
    simp [hM_entries]

/-! ### Erratum 3: `4 × 4` Type-II circulant-like NMDS matrix over `GaloisField 2 2` (`n = 2`) -/

private lemma gf4_quad_relation {α : GaloisField 2 2} (h0 : α ≠ 0) (h1 : α ≠ 1) :
    α ^ 2 + α + 1 = 0 ∧ α ^ 3 = 1 := by
  classical
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hpow4 : α ^ 4 = α := by
    rw [← hcard]
    exact FiniteField.pow_card α
  have hfac : α * (α + 1) * (α ^ 2 + α + 1) = 0 := by
    have h4 : α ^ 4 + α = 0 := by
      rw [hpow4]
      exact CharTwo.add_self_eq_zero α
    have hid : α * (α + 1) * (α ^ 2 + α + 1) + (α ^ 4 + α) =
        α * 2 + α ^ 2 * 2 + α ^ 3 * 2 + α ^ 4 * 2 := by ring
    simp only [h4, CharTwo.two_eq_zero, mul_zero, add_zero] at hid
    exact hid
  have h01 : α * (α + 1) ≠ 0 := by
    refine mul_ne_zero h0 fun h ↦ h1 ?_
    exact CharTwo.add_eq_zero.mp h
  have hquad : α ^ 2 + α + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left h01
  have hcube : α ^ 3 = 1 := by
    have hid : (α ^ 3 + 1) + (α + 1) * (α ^ 2 + α + 1) =
        2 + α * 2 + α ^ 2 * 2 + α ^ 3 * 2 := by ring
    simp only [hquad, mul_zero, CharTwo.two_eq_zero, add_zero] at hid
    exact CharTwo.add_eq_zero.mp hid
  exact ⟨hquad, hcube⟩

private def gf4Exp : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 0
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0

private def gf4TypeIIMat {F : Type*} [Monoid F] (α : F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j ↦ α ^ gf4Exp i j

private lemma gf4_pow_mod_three {F : Type*} [Monoid F] {α : F} (hcube : α ^ 3 = 1) (k : ℕ) :
    α ^ k = α ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, hcube, one_pow, one_mul]

private lemma gf4_pow_add_pow_ne_zero {F : Type*} [Field F] [CharP F 2] {α : F}
    (hα0 : α ≠ 0) (hquad : α ^ 2 + α + 1 = 0) {a b : ℕ} (ha : a < 3) (hb : b < 3) (hab : a ≠ b) :
    α ^ a + α ^ b ≠ 0 := by
  have h1_add_α : (1 : F) + α ≠ 0 := by
    have heq : (1 : F) + α = α ^ 2 := by
      have h0 : α ^ 2 + (1 + α) = 0 := by linear_combination hquad
      exact (CharTwo.add_eq_zero.mp h0).symm
    rw [heq]
    exact pow_ne_zero 2 hα0
  have h1_add_α2 : (1 : F) + α ^ 2 ≠ 0 := by
    have heq : (1 : F) + α ^ 2 = α := by
      have h0 : α + (1 + α ^ 2) = 0 := by linear_combination hquad
      exact (CharTwo.add_eq_zero.mp h0).symm
    rw [heq]
    exact hα0
  have hα_add_α2 : α + α ^ 2 ≠ 0 := by
    have heq : α + α ^ 2 = 1 := by
      have h0 : (1 : F) + (α + α ^ 2) = 0 := by linear_combination hquad
      exact (CharTwo.add_eq_zero.mp h0).symm
    rw [heq]
    exact one_ne_zero
  interval_cases a <;> interval_cases b <;> simp_all [add_comm]

private lemma gf4TypeIIMat_det2_nonzero {F : Type*} [Field F] [CharP F 2] {α : F}
    (hα0 : α ≠ 0) (hquad : α ^ 2 + α + 1 = 0) (hcube : α ^ 3 = 1)
    (x₀ x₁ y₀ y₁ y₂ : Fin 4) (hx : x₀ ≠ x₁) (hy01 : y₀ ≠ y₁) (hy02 : y₀ ≠ y₂) (hy12 : y₁ ≠ y₂) :
    ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧
      let c : Fin 3 → Fin 4 := ![y₀, y₁, y₂]
      gf4TypeIIMat α x₀ (c j₁) * gf4TypeIIMat α x₁ (c j₂) +
        gf4TypeIIMat α x₀ (c j₂) * gf4TypeIIMat α x₁ (c j₁) ≠ 0 := by
  have hex_mod : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧
      let c : Fin 3 → Fin 4 := ![y₀, y₁, y₂]
      (gf4Exp x₀ (c j₁) + gf4Exp x₁ (c j₂)) % 3 ≠
        (gf4Exp x₀ (c j₂) + gf4Exp x₁ (c j₁)) % 3 := by
    revert x₀ x₁ y₀ y₁ y₂
    decide
  obtain ⟨j₁, j₂, hjne, hmod⟩ := hex_mod
  refine ⟨j₁, j₂, hjne, ?_⟩
  dsimp only [gf4TypeIIMat, Matrix.of_apply] at hmod ⊢
  rw [← pow_add, ← pow_add,
    gf4_pow_mod_three hcube (gf4Exp x₀ (![y₀, y₁, y₂] j₁) + gf4Exp x₁ (![y₀, y₁, y₂] j₂)),
    gf4_pow_mod_three hcube (gf4Exp x₀ (![y₀, y₁, y₂] j₂) + gf4Exp x₁ (![y₀, y₁, y₂] j₁))]
  exact gf4_pow_add_pow_ne_zero hα0 hquad
    (Nat.mod_lt _ (by decide : 0 < 3)) (Nat.mod_lt _ (by decide : 0 < 3)) hmod

private lemma gf4TypeIIMat_det3_nonzero {F : Type*} [Field F] [CharP F 2] {α : F}
    (hquad : α ^ 2 + α + 1 = 0) (hcube : α ^ 3 = 1)
    (x₀ x₁ x₂ : Fin 4) (hx01 : x₀ ≠ x₁) (hx02 : x₀ ≠ x₂) (hx12 : x₁ ≠ x₂) :
    ∃ k₀ k₁ k₂ : Fin 4, k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₁ ≠ k₂ ∧
      IsUnit ((gf4TypeIIMat α).submatrix ![x₀, x₁, x₂] ![k₀, k₁, k₂]) := by
  have hα_add_α2 : α + α ^ 2 = 1 := by
    have h0 : (1 : F) + (α + α ^ 2) = 0 := by linear_combination hquad
    exact (CharTwo.add_eq_zero.mp h0).symm
  have hex_k : ∃ k₀ k₁ k₂ : Fin 4, k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₁ ≠ k₂ ∧
      let t₀ := (gf4Exp x₀ k₀ + gf4Exp x₁ k₁ + gf4Exp x₂ k₂) % 3
      let t₁ := (gf4Exp x₀ k₀ + gf4Exp x₁ k₂ + gf4Exp x₂ k₁) % 3
      let t₂ := (gf4Exp x₀ k₁ + gf4Exp x₁ k₀ + gf4Exp x₂ k₂) % 3
      let t₃ := (gf4Exp x₀ k₁ + gf4Exp x₁ k₂ + gf4Exp x₂ k₀) % 3
      let t₄ := (gf4Exp x₀ k₂ + gf4Exp x₁ k₀ + gf4Exp x₂ k₁) % 3
      let t₅ := (gf4Exp x₀ k₂ + gf4Exp x₁ k₁ + gf4Exp x₂ k₀) % 3
      let ts := [t₀, t₁, t₂, t₃, t₄, t₅]
      (ts.count 0 % 2 ≠ ts.count 1 % 2) ∨ (ts.count 1 % 2 ≠ ts.count 2 % 2) := by
    revert x₀ x₁ x₂
    decide
  obtain ⟨k₀, k₁, k₂, hk01, hk02, hk12, hpar⟩ := hex_k
  refine ⟨k₀, k₁, k₂, hk01, hk02, hk12, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_three]
  dsimp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, gf4TypeIIMat, Matrix.of_apply]
  have hsum_mod : ∀ (e₀ e₁ e₂ : ℕ), α ^ e₀ * α ^ e₁ * α ^ e₂ = α ^ ((e₀ + e₁ + e₂) % 3) := by
    intro e₀ e₁ e₂
    rw [← pow_add, ← pow_add, gf4_pow_mod_three hcube]
  suffices α ^ ((gf4Exp x₀ k₀ + gf4Exp x₁ k₁ + gf4Exp x₂ k₂) % 3) +
      α ^ ((gf4Exp x₀ k₀ + gf4Exp x₁ k₂ + gf4Exp x₂ k₁) % 3) +
      α ^ ((gf4Exp x₀ k₁ + gf4Exp x₁ k₀ + gf4Exp x₂ k₂) % 3) +
      α ^ ((gf4Exp x₀ k₁ + gf4Exp x₁ k₂ + gf4Exp x₂ k₀) % 3) +
      α ^ ((gf4Exp x₀ k₂ + gf4Exp x₁ k₀ + gf4Exp x₂ k₁) % 3) +
      α ^ ((gf4Exp x₀ k₂ + gf4Exp x₁ k₁ + gf4Exp x₂ k₀) % 3) ≠ 0 by
    simpa only [CharTwo.sub_eq_add, hsum_mod, add_comm, add_left_comm, add_assoc] using this
  -- Each of the 6 exponents mod 3 is in `{0, 1, 2}`, so grouping equal powers of `α`
  -- over `CharP F 2` leaves `(c₀ : F) * 1 + (c₁ : F) * α + (c₂ : F) * α ^ 2` for parities `cᵢ`.
  have hterm : ∀ m : ℕ, m < 3 →
      (α ^ m : F) = (if m = 0 then 1 else 0) * 1 + (if m = 1 then 1 else 0) * α +
        (if m = 2 then 1 else 0) * α ^ 2 := by
    intro m hm
    interval_cases m <;> simp
  set t₀ := (gf4Exp x₀ k₀ + gf4Exp x₁ k₁ + gf4Exp x₂ k₂) % 3
  set t₁ := (gf4Exp x₀ k₀ + gf4Exp x₁ k₂ + gf4Exp x₂ k₁) % 3
  set t₂ := (gf4Exp x₀ k₁ + gf4Exp x₁ k₀ + gf4Exp x₂ k₂) % 3
  set t₃ := (gf4Exp x₀ k₁ + gf4Exp x₁ k₂ + gf4Exp x₂ k₀) % 3
  set t₄ := (gf4Exp x₀ k₂ + gf4Exp x₁ k₀ + gf4Exp x₂ k₁) % 3
  set t₅ := (gf4Exp x₀ k₂ + gf4Exp x₁ k₁ + gf4Exp x₂ k₀) % 3
  have ht₀ : t₀ < 3 := Nat.mod_lt _ (by decide)
  have ht₁ : t₁ < 3 := Nat.mod_lt _ (by decide)
  have ht₂ : t₂ < 3 := Nat.mod_lt _ (by decide)
  have ht₃ : t₃ < 3 := Nat.mod_lt _ (by decide)
  have ht₄ : t₄ < 3 := Nat.mod_lt _ (by decide)
  have ht₅ : t₅ < 3 := Nat.mod_lt _ (by decide)
  rw [hterm t₀ ht₀, hterm t₁ ht₁, hterm t₂ ht₂, hterm t₃ ht₃, hterm t₄ ht₄, hterm t₅ ht₅]
  have hnat_mod2 : ∀ (n : ℕ) (z : F), (n : F) * z = ((n % 2 : ℕ) : F) * z := by
    intro n z
    conv_lhs => rw [← Nat.div_add_mod n 2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      CharTwo.two_eq_zero, zero_mul, zero_add]
  have hcollect :
      ((if t₀ = 0 then (1 : F) else 0) * 1 + (if t₀ = 1 then 1 else 0) * α +
        (if t₀ = 2 then 1 else 0) * α ^ 2) +
      ((if t₁ = 0 then 1 else 0) * 1 + (if t₁ = 1 then 1 else 0) * α +
        (if t₁ = 2 then 1 else 0) * α ^ 2) +
      ((if t₂ = 0 then 1 else 0) * 1 + (if t₂ = 1 then 1 else 0) * α +
        (if t₂ = 2 then 1 else 0) * α ^ 2) +
      ((if t₃ = 0 then 1 else 0) * 1 + (if t₃ = 1 then 1 else 0) * α +
        (if t₃ = 2 then 1 else 0) * α ^ 2) +
      ((if t₄ = 0 then 1 else 0) * 1 + (if t₄ = 1 then 1 else 0) * α +
        (if t₄ = 2 then 1 else 0) * α ^ 2) +
      ((if t₅ = 0 then 1 else 0) * 1 + (if t₅ = 1 then 1 else 0) * α +
        (if t₅ = 2 then 1 else 0) * α ^ 2) =
      (([t₀, t₁, t₂, t₃, t₄, t₅].count 0 % 2 : ℕ) : F) * 1 +
        (([t₀, t₁, t₂, t₃, t₄, t₅].count 1 % 2 : ℕ) : F) * α +
        (([t₀, t₁, t₂, t₃, t₄, t₅].count 2 % 2 : ℕ) : F) * α ^ 2 := by
    rw [← hnat_mod2 _ 1, ← hnat_mod2 _ α, ← hnat_mod2 _ (α ^ 2)]
    simp only [List.count_cons, List.count_nil, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, beq_iff_eq]
    ring
  rw [hcollect]
  set c₀ := [t₀, t₁, t₂, t₃, t₄, t₅].count 0 % 2
  set c₁ := [t₀, t₁, t₂, t₃, t₄, t₅].count 1 % 2
  set c₂ := [t₀, t₁, t₂, t₃, t₄, t₅].count 2 % 2
  have hc₀ : c₀ < 2 := Nat.mod_lt _ (by decide)
  have hc₁ : c₁ < 2 := Nat.mod_lt _ (by decide)
  have hc₂ : c₂ < 2 := Nat.mod_lt _ (by decide)
  have h1_add_α : (1 : F) + α ≠ 0 := by
    intro h
    have hα2 : α ^ 2 = 0 := by
      have hid : α ^ 2 + (α ^ 2 + α + 1) + (1 + α) = 2 + α * 2 + α ^ 2 * 2 := by ring
      simp only [hquad, h, CharTwo.two_eq_zero, mul_zero, add_zero] at hid
      exact hid
    have h1 : (1 : F) = 0 := by
      calc (1 : F) = α ^ 3 := hcube.symm
        _ = α ^ 2 * α := by ring
        _ = 0 * α := by rw [hα2]
        _ = 0 := zero_mul α
    exact one_ne_zero h1
  have h1_add_α2 : (1 : F) + α ^ 2 ≠ 0 := by
    intro h
    have hα0 : α = 0 := by
      have hid : α + (α ^ 2 + α + 1) + (1 + α ^ 2) = 2 + α * 2 + α ^ 2 * 2 := by ring
      simp only [hquad, h, CharTwo.two_eq_zero, mul_zero, add_zero] at hid
      exact hid
    have h1 : (1 : F) = 0 := by
      calc (1 : F) = α ^ 3 := hcube.symm
        _ = 0 ^ 3 := by rw [hα0]
        _ = 0 := by norm_num
    exact one_ne_zero h1
  have hα0 : α ≠ 0 := by
    intro h
    have h1 : (1 : F) = 0 := by
      calc (1 : F) = α ^ 3 := hcube.symm
        _ = 0 ^ 3 := by rw [h]
        _ = 0 := by norm_num
    exact one_ne_zero h1
  dsimp only [c₀, c₁, c₂]
  rcases Nat.mod_two_eq_zero_or_one ([t₀, t₁, t₂, t₃, t₄, t₅].count 0) with hc₀ | hc₀ <;>
    rcases Nat.mod_two_eq_zero_or_one ([t₀, t₁, t₂, t₃, t₄, t₅].count 1) with hc₁ | hc₁ <;>
    rcases Nat.mod_two_eq_zero_or_one ([t₀, t₁, t₂, t₃, t₄, t₅].count 2) with hc₂ | hc₂
  · change c₀ ≠ c₁ ∨ c₁ ≠ c₂ at hpar; omega
  · rw [hc₀, hc₁, hc₂]
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add]
    exact pow_ne_zero 2 hα0
  · rw [hc₀, hc₁, hc₂]
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add, add_zero]
    exact hα0
  · rw [hc₀, hc₁, hc₂]
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, zero_add]
    rw [hα_add_α2]
    exact one_ne_zero
  · rw [hc₀, hc₁, hc₂]
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero]
    exact one_ne_zero
  · rw [hc₀, hc₁, hc₂]
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero]
    exact h1_add_α2
  · rw [hc₀, hc₁, hc₂]
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero]
    exact h1_add_α
  · change c₀ ≠ c₁ ∨ c₁ ≠ c₂ at hpar; omega

/-- **Counterexample to Theorem 5 (`\label{Th_TypeII_NMDS}`) for even `n = 2`**:
Over `F = GaloisField 2 2`, for `α ∈ F \ {0, 1}`, the `4 × 4` Type-II circulant-like matrix
`M = typeIICirculantLike (![1, α])` (`n = 2`, `d = 1`) has nonsingular
`A = Matrix.rowCirculant (![1, α])` yet is a Near-MDS matrix (`IsNMDSMatrix M`). -/
theorem erratum_theorem9_typeII_nmds_n2_counterexample :
    let F := GaloisField 2 2
    let _ : DecidableEq F := Classical.decEq F
    ∃ α : F, α ≠ 0 ∧ α ≠ 1 ∧
      IsUnit (Matrix.rowCirculant (![1, α])) ∧
      IsNMDSMatrix (typeIICirculantLike (![1, α])) := by
  classical
  dsimp only
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hex : ∃ α : F, α ∉ ({0, 1} : Finset F) := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := fun x _ ↦ hall x
    have hle : Fintype.card F ≤ ({0, 1} : Finset F).card := Finset.card_le_card hsub
    have hle2 : ({0, 1} : Finset F).card ≤ 2 := Finset.card_insert_le _ _
    omega
  obtain ⟨α, hα_mem⟩ := hex
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα_mem
  obtain ⟨hα0, hα1⟩ := hα_mem
  obtain ⟨hquad, hcube⟩ := gf4_quad_relation hα0 hα1
  have h1_add_α : 1 + α = α ^ 2 := by
    have h0 : α ^ 2 + (1 + α) = 0 := by linear_combination hquad
    exact (CharTwo.add_eq_zero.mp h0).symm
  have h1_add_α2 : 1 + α ^ 2 = α := by
    have h0 : α + (1 + α ^ 2) = 0 := by linear_combination hquad
    exact (CharTwo.add_eq_zero.mp h0).symm
  have hα_add_α2 : α + α ^ 2 = 1 := by
    have h0 : (1 : F) + (α + α ^ 2) = 0 := by linear_combination hquad
    exact (CharTwo.add_eq_zero.mp h0).symm
  let a : Fin 2 → F := ![1, α]
  let A : Matrix (Fin 2) (Fin 2) F := Matrix.rowCirculant a
  have hA_entries : A = !![1, α; α, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, a, Matrix.rowCirculant_apply]
  have huA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hA_entries, Matrix.det_fin_two,
      CharTwo.sub_eq_add]
    calc (1 : F) * 1 + α * α = 1 + α ^ 2 := by ring
      _ = α := h1_add_α2
      _ ≠ 0 := hα0
  have hA_inv : A⁻¹ = !![α ^ 2, 1; 1, α ^ 2] := by
    apply Matrix.inv_eq_right_inv
    rw [hA_entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply]
    · calc (1 : F) * α ^ 2 + α * 1 = α + α ^ 2 := by ring
        _ = 1 := hα_add_α2
    · calc (1 : F) * 1 + α * α ^ 2 = 1 + α ^ 3 := by ring
        _ = 1 + 1 := by rw [hcube]
        _ = 0 := CharTwo.add_self_eq_zero 1
    · calc α * α ^ 2 + (1 : F) * 1 = 1 + α ^ 3 := by ring
        _ = 1 + 1 := by rw [hcube]
        _ = 0 := CharTwo.add_self_eq_zero 1
    · calc α * 1 + (1 : F) * α ^ 2 = α + α ^ 2 := by ring
        _ = 1 := hα_add_α2
  have hA3_add_A : A ^ 3 + A = !![α ^ 2, 1; 1, α ^ 2] := by
    rw [hA_entries]
    have hA2 : (!![1, α; α, 1] : Matrix (Fin 2) (Fin 2) F) ^ 2 = !![α, 0; 0, α] := by
      rw [sq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
      · calc (1 : F) * 1 + α * α = 1 + α ^ 2 := by ring
          _ = α := h1_add_α2
      · calc (1 : F) * α + α * 1 = α + α := by ring
          _ = 0 := CharTwo.add_self_eq_zero α
      · calc α * 1 + (1 : F) * α = α + α := by ring
          _ = 0 := CharTwo.add_self_eq_zero α
      · calc α * α + (1 : F) * 1 = 1 + α ^ 2 := by ring
          _ = α := h1_add_α2
    have hA3 : (!![1, α; α, 1] : Matrix (Fin 2) (Fin 2) F) ^ 3 = !![α, α ^ 2; α ^ 2, α] := by
      rw [pow_succ, hA2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sq]
    rw [hA3]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.of_apply]
    · calc α + (1 : F) = 1 + α := add_comm _ _
        _ = α ^ 2 := h1_add_α
    · calc α ^ 2 + α = α + α ^ 2 := add_comm _ _
        _ = 1 := hα_add_α2
    · calc α ^ 2 + α = α + α ^ 2 := add_comm _ _
        _ = 1 := hα_add_α2
    · calc α + (1 : F) = 1 + α := add_comm _ _
        _ = α ^ 2 := h1_add_α
  let M : Matrix (Fin 4) (Fin 4) F := typeIICirculantLike a
  have hM_explicit : M = gf4TypeIIMat α := by
    apply Matrix.submatrix_injective (doubleEquiv 2).surjective (doubleEquiv 2).surjective
    dsimp only [M]
    rw [typeIICirculantLike_submatrix]
    change Matrix.fromBlocks A A⁻¹ (A ^ 3 + A) A =
      (gf4TypeIIMat α).submatrix (doubleEquiv 2) (doubleEquiv 2)
    rw [hA_inv, hA3_add_A, hA_entries]
    have hd0 : doubleEquiv 2 (Sum.inl 0) = 0 := rfl
    have hd1 : doubleEquiv 2 (Sum.inl 1) = 1 := rfl
    have hd2 : doubleEquiv 2 (Sum.inr 0) = 2 := rfl
    have hd3 : doubleEquiv 2 (Sum.inr 1) = 3 := rfl
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, hd0, hd1, hd2, hd3,
        Matrix.cons_val_zero, Matrix.cons_val_one, gf4TypeIIMat, gf4Exp, pow_zero, pow_one]
  have hM_nz : ∀ i j : Fin 4, M i j ≠ 0 := by
    intro i j
    rw [hM_explicit]
    fin_cases i <;> fin_cases j <;>
      simp [gf4TypeIIMat, gf4Exp, hα0, pow_ne_zero 2 hα0]
  have hM_symm : Mᵀ = M := by
    ext i j
    rw [Matrix.transpose_apply, hM_explicit]
    fin_cases i <;> fin_cases j <;> rfl
  have hM_rank2_rows : ∀ (r : Fin 2 → Fin 4) (c : Fin 3 → Fin 4),
      Function.Injective r → Function.Injective c →
      ∃ c' : Fin 2 → Fin 3, Function.Injective c' ∧
        IsUnit ((M.submatrix r c).submatrix id c') := by
    intro r c hr hc
    obtain ⟨j₁, j₂, hjne, hdet2⟩ := gf4TypeIIMat_det2_nonzero hα0 hquad hcube
      (r 0) (r 1) (c 0) (c 1) (c 2)
      (hr.ne (by decide)) (hc.ne (by decide)) (hc.ne (by decide)) (hc.ne (by decide))
    refine ⟨![j₁, j₂], fun a b hab ↦ ?_, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two,
        CharTwo.sub_eq_add, hM_explicit]
      have hc_eq : (![c 0, c 1, c 2] : Fin 3 → Fin 4) = c := by
        ext k
        fin_cases k <;> rfl
      simpa [hc_eq] using hdet2
  have hM_rank3_rows : ∀ (r : Fin 3 → Fin 4) (c : Fin 4 → Fin 4),
      Function.Injective r → Function.Injective c →
      ∃ c' : Fin 3 → Fin 4, Function.Injective c' ∧
        IsUnit ((M.submatrix r c).submatrix id c') := by
    intro r c hr hc
    obtain ⟨k₀, k₁, k₂, hk01, hk02, hk12, hu3⟩ := gf4TypeIIMat_det3_nonzero hquad hcube
      (r 0) (r 1) (r 2)
      (hr.ne (by decide)) (hr.ne (by decide)) (hr.ne (by decide))
    let eC : Fin 4 ≃ Fin 4 := Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).mpr
      ⟨hc, rfl⟩)
    let c' : Fin 3 → Fin 4 := ![eC.symm k₀, eC.symm k₁, eC.symm k₂]
    refine ⟨c', fun a b hab ↦ ?_, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [c', eC.symm.injective.eq_iff]
    · have hsub_eq : (M.submatrix r c).submatrix id c' = M.submatrix r ![k₀, k₁, k₂] := by
        ext i j
        have hc_apply : ∀ x : Fin 4, c (eC.symm x) = x := fun x ↦ eC.apply_symm_apply x
        simp only [Matrix.submatrix_apply, id_eq]
        fin_cases j <;> simp [c', hc_apply]
      have hr_eq : (![r 0, r 1, r 2] : Fin 3 → Fin 4) = r := by
        ext k
        fin_cases k <;> rfl
      rw [hsub_eq, hM_explicit, ← hr_eq]
      exact hu3
  refine ⟨α, hα0, hα1, huA, ?_⟩
  rw [isNMDSMatrix_iff_forall_submatrix (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · intro hMDS
    have hinj : Function.Injective (![0, 3] : Fin 2 → Fin 4) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hu := (isMDSMatrix_iff_forall_submatrix_isUnit (by omega : 1 ≤ 4) M).mp hMDS
      2 (by omega) (by omega) ![0, 3] ![0, 3] hinj hinj
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two] at hu
    apply hu
    simp [Matrix.submatrix_apply, hM_explicit, gf4TypeIIMat, gf4Exp]
  · intro g hg1 hg r c hr hc
    have hg_cases : g = 1 ∨ g = 2 ∨ g = 3 := by omega
    rcases hg_cases with rfl | rfl | rfl
    · refine ⟨0, Function.injective_of_subsingleton _, ?_⟩
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
      exact hM_nz _ _
    · obtain ⟨c', hc', hu⟩ := hM_rank2_rows c r hc hr
      refine ⟨c', hc', ?_⟩
      rw [← Matrix.isUnit_transpose]
      have htr : (((M.submatrix r c).submatrix c' id)ᵀ) = (M.submatrix c r).submatrix id c' := by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
        exact congrFun (congrFun hM_symm (c i)) (r (c' j))
      rwa [htr]
    · obtain ⟨c', hc', hu⟩ := hM_rank3_rows c r hc hr
      refine ⟨c', hc', ?_⟩
      rw [← Matrix.isUnit_transpose]
      have htr : (((M.submatrix r c).submatrix c' id)ᵀ) = (M.submatrix c r).submatrix id c' := by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
        exact congrFun (congrFun hM_symm (c i)) (r (c' j))
      rwa [htr]
  · intro g hg1 hg r c hr hc
    have hg_cases : g = 1 ∨ g = 2 ∨ g = 3 := by omega
    rcases hg_cases with rfl | rfl | rfl
    · refine ⟨0, Function.injective_of_subsingleton _, ?_⟩
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
      exact hM_nz _ _
    · exact hM_rank2_rows r c hr hc
    · exact hM_rank3_rows r c hr hc

end Papers.arxiv_2310_00090
