module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Jesús Calderón Martín, Amir
   Fernández Ouaridi, Ivan Kaygorodov, "Non-degenerate evolution algebras", arXiv:2303.00862,
   https://arxiv.org/abs/2303.00862, DOI: https://doi.org/10.1016/j.jpaa.2023.107594. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_00862/README.md.
-/

public import PaperLib.Algebra.AlgebraVariety.Basic
public import Papers.arxiv_2303_00862.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Variety of Evolution Algebras with Square of Dimension at Most One

Formalization of the evolution-algebra criterion and the affine variety `E^n` from Section 5 ("The
variety of evolution algebras with (one or zero)-dimensional square") of Calderón Martín, Fernández
Ouaridi, and Kaygorodov, *Non-degenerate evolution algebras* (`arXiv:2303.00862v1`), proved under
standard Lean axioms.

## Main declarations

- **Symmetric bilinear form diagonalization and coordinate evaluation**: `basisElem_mul_val`,
  `exists_diag_zero_one_basis`, `exists_symm_bilinForm_of_finrank_squareSubmodule_eq_one`
- **Evolution-algebra criterion**: `isEvolutionAlgebra_of_comm_finrank_squareSubmodule_le_one`,
  `isEvolutionAlgebra_complex_of_comm_finrank_squareSubmodule_eq_one`
- **The variety `E^n`**: `varietyEn`, `varietyEn_def`, `mem_varietyEn_iff`,
  `mem_varietyEn_iff_coords`, `varietyEnIdeal`, `varietyEnIdeal_def`, `varietyEn_eq_zeroLocus`,
  `isZariskiClosed_varietyEn`, `isInvariant_varietyEn`, `isEvolutionAlgebra_of_mem_varietyEn`,
  `exists_mem_varietyEn_of_evolutionAlgebra`

## Source correspondence

- `main.tex` (`arXiv:2303.00862v1`, Section 5, lines 1779–1820):
  - Theorem (lines 1785–1791): `isEvolutionAlgebra_of_comm_finrank_squareSubmodule_le_one`,
    `isEvolutionAlgebra_complex_of_comm_finrank_squareSubmodule_eq_one`.
  - Corollary (lines 1808–1810): `varietyEn`, `isZariskiClosed_varietyEn`,
    `isInvariant_varietyEn`, `isEvolutionAlgebra_of_mem_varietyEn`,
    `exists_mem_varietyEn_of_evolutionAlgebra`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2303_00862

open AlgebraVariety

/-- Evaluating the product of two standard basis elements of `c.Alg` at coordinate `k` recovers
the structure constant `c (i, j, k)`. -/
theorem basisElem_mul_val {n : ℕ} (c : AlgStruct ℂ n) (i j k : Fin n) :
    (c.basisElem i * c.basisElem j).val k = c (i, j, k) := by
  rw [LinearMap.BilinAlg.mul_val, AlgStruct.basisElem_val, AlgStruct.basisElem_val,
    AlgStruct.toBilinMap_single_single]

/-! ### 1. Orthogonalization of symmetric bilinear forms and the evolution criterion -/

section EvolutionCriterion

private theorem two_ne_zero_of_char_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := fun h2 ↦
  hchar <| neg_one_eq_one_iff.mp <|
    eq_of_sub_eq_zero (by rw [show (-1 : F) - 1 = -(2 : F) by ring, h2, neg_zero])

/-- Every symmetric bilinear form on a finite-dimensional vector space over a field of
characteristic `≠ 2` admits an orthogonal basis. -/
private theorem exists_ortho_basis_of_isSymm {F W : Type*} [Field F] (hchar : ringChar F ≠ 2)
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] :
    ∀ {m : ℕ}, Module.finrank F W = m → ∀ (B : LinearMap.BilinForm F W), B.IsSymm →
      ∃ b : Module.Basis (Fin m) F W, ∀ i j : Fin m, i ≠ j → B (b i) (b j) = 0
  | 0, hdim, _, _ =>
      ⟨(Module.finBasis F W).reindex (finCongr hdim), fun i ↦ Fin.elim0 i⟩
  | k + 1, hdim, B, hSymm => by
      classical
      have h2 : (2 : F) ≠ 0 := two_ne_zero_of_char_ne_two hchar
      by_cases hex : ∃ x : W, B x x ≠ 0
      · obtain ⟨u, hu⟩ := hex
        have hu_nz : u ≠ 0 := fun h0 ↦ hu (by rw [h0, LinearMap.BilinForm.zero_left])
        let U : Submodule F W := B.orthogonal (F ∙ u)
        have hcompl : IsCompl (F ∙ u) U := by
          constructor
          · rw [Submodule.disjoint_def]; intro y hy1 hy2
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy1
            have h0 : B u (c • u) = 0 := hy2 u (Submodule.mem_span_singleton_self u)
            rw [LinearMap.BilinForm.smul_right] at h0
            rw [(mul_eq_zero.mp h0).resolve_right hu, zero_smul]
          · rw [codisjoint_iff, eq_top_iff]; intro y _
            let c : F := B u y / B u u
            have hmem : y - c • u ∈ U := fun z hz ↦ by
              obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
              simp only [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.sub_right,
                LinearMap.BilinForm.smul_right, c]
              field_simp [hu]; ring
            rw [show y = c • u + (y - c • u) by abel]
            exact Submodule.add_mem_sup
              (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self u)) hmem
        have hdimU : Module.finrank F U = k := by
          have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
          rw [hdim, finrank_span_singleton hu_nz] at hadd; omega
        obtain ⟨bU, hbU⟩ :=
          exists_ortho_basis_of_isSymm hchar hdimU (B.restrict U) (hSymm.restrict U)
        let v : Fin (k + 1) → W := Fin.cons u fun j ↦ (bU j : W)
        have hv_li : LinearIndependent F v := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          rw [Fin.sum_univ_succ] at hg
          have hmem1 : g 0 • u ∈ F ∙ u :=
            Submodule.smul_mem _ (g 0) (Submodule.mem_span_singleton_self u)
          have hmem2 : ∑ j : Fin k, g j.succ • (bU j : W) ∈ U :=
            Submodule.sum_mem U fun j _ ↦ Submodule.smul_mem U _ (bU j).2
          have h1 : g 0 • u = 0 := Submodule.disjoint_def.mp hcompl.1 _ hmem1
            ((eq_neg_of_add_eq_zero_left hg) ▸ Submodule.neg_mem U hmem2)
          have hg0 : g 0 = 0 := (smul_eq_zero.mp h1).resolve_right hu_nz
          have hsum0 : ∑ j : Fin k, g j.succ • bU j = 0 := Subtype.ext <| by
            rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
            simpa [v, hg0, Submodule.coe_smul] using hg
          have hsucc := Fintype.linearIndependent_iff.mp bU.linearIndependent _ hsum0
          exact Fin.cases hg0 hsucc
        let b : Module.Basis (Fin (k + 1)) F W :=
          basisOfLinearIndependentOfCardEqFinrank hv_li (by simp [hdim])
        have hb_coe : (b : Fin (k + 1) → W) = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
        refine ⟨b, fun i j ↦ ?_⟩
        rw [congrFun hb_coe i, congrFun hb_coe j]
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
        · exact (hij rfl).elim
        · exact (bU j').2 u (Submodule.mem_span_singleton_self u)
        · rw [hSymm.eq]; exact (bU i').2 u (Submodule.mem_span_singleton_self u)
        · exact hbU i' j' (fun h ↦ hij (congrArg Fin.succ h))
      · push Not at hex
        refine ⟨(Module.finBasis F W).reindex (finCongr hdim), fun i j _ ↦ ?_⟩
        set x := ((Module.finBasis F W).reindex (finCongr hdim)) i
        set y := ((Module.finBasis F W).reindex (finCongr hdim)) j
        have hsum : B (x + y) (x + y) = 0 := hex (x + y)
        simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, hex x, hex y,
          hSymm.eq y x] at hsum
        exact (mul_eq_zero.mp (show (2 : F) * B x y = 0 by linear_combination hsum)).resolve_left h2

/-- Over an algebraically closed field of characteristic `≠ 2`, any symmetric bilinear form on a
finite-dimensional space admits a basis in which it is diagonal with entries `1` on the first `r`
indices and `0` thereafter. -/
theorem exists_diag_zero_one_basis {F W : Type*} [Field F] [IsAlgClosed F]
    (hchar : ringChar F ≠ 2) [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {m : ℕ} (hdim : Module.finrank F W = m) (B : LinearMap.BilinForm F W) (hSymm : B.IsSymm) :
    ∃ (r : ℕ) (_ : r ≤ m) (b : Module.Basis (Fin m) F W),
      ∀ i j : Fin m, B (b i) (b j) = if i = j ∧ i.val < r then 1 else 0 := by
  classical
  obtain ⟨b₀, hb₀⟩ := exists_ortho_basis_of_isSymm hchar hdim B hSymm
  let P : Fin m → Prop := fun i ↦ B (b₀ i) (b₀ i) ≠ 0
  let sPos : Finset (Fin m) := Finset.univ.filter P
  let sZero : Finset (Fin m) := Finset.univ.filter (fun i ↦ ¬ P i)
  let r : ℕ := sPos.card
  have hrm : r ≤ m := (Finset.card_le_univ sPos).trans_eq (Fintype.card_fin m)
  have hcardZero : sZero.card = m - r := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) P
    rw [Finset.card_univ, Fintype.card_fin] at hadd
    change r + sZero.card = m at hadd
    omega
  let ePos : Fin r ≃ {i : Fin m // i ∈ sPos} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let eZero : Fin (m - r) ≃ {i : Fin m // i ∈ sZero} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcardZero])).symm
  let eSum : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    (Equiv.sumCongr ePos eZero).trans
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i ↦
          if hi : P i then Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
          else Sum.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        left_inv := fun x ↦ by
          rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
          · simp [(Finset.mem_filter.mp hi).2]
          · simp [(Finset.mem_filter.mp hi).2]
        right_inv := fun i ↦ by by_cases hi : P i <;> simp [hi] }
  let eFin : Fin m ≃ Fin m :=
    (finCongr (Nat.add_sub_of_le hrm).symm).trans (finSumFinEquiv.symm.trans eSum)
  have hP_iff : ∀ i : Fin m, P (eFin i) ↔ i.val < r := fun i ↦ by
    by_cases hi : i.val < r
    · have heq : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le hrm).symm i) =
          Sum.inl ⟨i.val, hi⟩ := finSumFinEquiv.injective (by simp [Fin.ext_iff])
      simp only [eFin, Equiv.trans_apply, heq, eSum, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.coe_fn_mk, Sum.elim_inl]
      exact ⟨fun _ ↦ hi, fun _ ↦ (Finset.mem_filter.mp (ePos ⟨i.val, hi⟩).2).2⟩
    · have hlt : i.val - r < m - r := by omega
      have heq : finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le hrm).symm i) =
          Sum.inr ⟨i.val - r, hlt⟩ := finSumFinEquiv.injective (by
        simp [finSumFinEquiv_apply_right, Fin.ext_iff]; omega)
      simp only [eFin, Equiv.trans_apply, heq, eSum, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.coe_fn_mk, Sum.elim_inr]
      exact ⟨fun h ↦ ((Finset.mem_filter.mp (eZero ⟨i.val - r, hlt⟩).2).2 h).elim,
        fun h ↦ (hi h).elim⟩
  let b₁ : Module.Basis (Fin m) F W := b₀.reindex eFin.symm
  have hb₁_apply : ∀ i : Fin m, b₁ i = b₀ (eFin i) := fun i ↦ by
    simp [b₁, Module.Basis.reindex_apply]
  let sc : Fin m → Fˣ := fun i ↦
    if hi : i.val < r then
      have hne : B (b₁ i) (b₁ i) ≠ 0 := by rw [hb₁_apply]; exact (hP_iff i).mpr hi
      let s := Classical.choose (IsAlgClosed.isSquare (B (b₁ i) (b₁ i)))
      have hs : B (b₁ i) (b₁ i) = s * s :=
        Classical.choose_spec (IsAlgClosed.isSquare (B (b₁ i) (b₁ i)))
      Units.mk0 s⁻¹ (inv_ne_zero fun h0 ↦ hne (by rw [hs, h0, mul_zero]))
    else 1
  let b : Module.Basis (Fin m) F W := b₁.unitsSMul sc
  refine ⟨r, hrm, b, fun i j ↦ ?_⟩
  simp only [b, Module.Basis.unitsSMul_apply, Units.smul_def, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val < r
    · have hne : B (b₁ i) (b₁ i) ≠ 0 := by rw [hb₁_apply]; exact (hP_iff i).mpr hi
      set s := Classical.choose (IsAlgClosed.isSquare (B (b₁ i) (b₁ i)))
      have hs : B (b₁ i) (b₁ i) = s * s :=
        Classical.choose_spec (IsAlgClosed.isSquare (B (b₁ i) (b₁ i)))
      have hs0 : s ≠ 0 := fun h0 ↦ hne (by rw [hs, h0, mul_zero])
      have hsc : (sc i : F) = s⁻¹ := by simp [sc, hi, s]
      simp only [hi, and_self, ↓reduceIte, hsc]
      rw [hs]; field_simp
    · have h0 : B (b₁ i) (b₁ i) = 0 := by
        by_contra hne
        exact hi ((hP_iff i).mp (show B (b₀ (eFin i)) (b₀ (eFin i)) ≠ 0 by rwa [← hb₁_apply]))
      simp [hi, h0]
  · have h0 : B (b₁ i) (b₁ j) = 0 := by
      rw [hb₁_apply, hb₁_apply]; exact hb₀ (eFin i) (eFin j) (fun h ↦ hij (eFin.injective h))
    simp [hij, h0]

/-- Extract a nonzero generator `v` of `A²` and a symmetric bilinear form `B` representing
multiplication `x * y = B x y • v` whenever `A` is commutative with `dim(A²) = 1`. -/
theorem exists_symm_bilinForm_of_finrank_squareSubmodule_eq_one
    {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (hcomm : ∀ x y : A, x * y = y * x)
    (hdim : Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 1) :
    ∃ (v : A) (_ : v ≠ 0) (B : LinearMap.BilinForm F A),
      B.IsSymm ∧ (∀ x y : A, x * y = B x y • v) ∧
      NonAssocAlgebra.squareSubmodule F A = F ∙ v := by
  have hne : NonAssocAlgebra.squareSubmodule F A ≠ ⊥ := fun h0 ↦ by
    rw [h0, finrank_bot] at hdim; omega
  obtain ⟨v, hv_mem, hv_nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hspan : NonAssocAlgebra.squareSubmodule F A = F ∙ v := by
    have hle : F ∙ v ≤ NonAssocAlgebra.squareSubmodule F A :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
    have hfd : FiniteDimensional F (NonAssocAlgebra.squareSubmodule F A) :=
      Module.finite_of_finrank_pos (by omega)
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hv_nz, hdim])).symm
  let e : F ≃ₗ[F] (F ∙ v) := LinearEquiv.toSpanNonzeroSingleton F A v hv_nz
  let f : A → A → F := fun x y ↦
    e.symm ⟨x * y, hspan ▸ NonAssocAlgebra.mul_mem_squareSubmodule x y⟩
  have hf_mul : ∀ x y : A, x * y = f x y • v := fun x y ↦ by
    have h := congrArg Subtype.val
      (e.apply_symm_apply ⟨x * y, hspan ▸ NonAssocAlgebra.mul_mem_squareSubmodule x y⟩)
    exact h.symm
  let B : LinearMap.BilinForm F A :=
    LinearMap.mk₂ F f
      (fun x₁ x₂ y ↦ smul_left_injective F hv_nz (by
        change f (x₁ + x₂) y • v = (f x₁ y + f x₂ y) • v
        rw [← hf_mul, add_mul, hf_mul, hf_mul, add_smul]))
      (fun c x y ↦ smul_left_injective F hv_nz (by
        change f (c • x) y • v = (c * f x y) • v
        rw [← hf_mul, smul_mul_assoc, hf_mul, smul_smul]))
      (fun x y₁ y₂ ↦ smul_left_injective F hv_nz (by
        change f x (y₁ + y₂) • v = (f x y₁ + f x y₂) • v
        rw [← hf_mul, mul_add, hf_mul, hf_mul, add_smul]))
      (fun c x y ↦ smul_left_injective F hv_nz (by
        change f x (c • y) • v = (c * f x y) • v
        rw [← hf_mul, mul_smul_comm, hf_mul, smul_smul]))
  have hSymm : B.IsSymm := by
    rw [LinearMap.BilinForm.isSymm_def]; intro x y
    apply smul_left_injective F hv_nz
    change f x y • v = f y x • v
    rw [← hf_mul, ← hf_mul, hcomm x y]
  exact ⟨v, hv_nz, B, hSymm, hf_mul, hspan⟩

/-- Every finite-dimensional commutative algebra `A` over a field of characteristic `≠ 2` with
`dim(A²) ≤ 1` is an evolution algebra. -/
theorem isEvolutionAlgebra_of_comm_finrank_squareSubmodule_le_one
    {F A : Type*} [Field F] (hchar : ringChar F ≠ 2)
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [FiniteDimensional F A] (hcomm : ∀ x y : A, x * y = y * x)
    (hsq : Module.finrank F (NonAssocAlgebra.squareSubmodule F A) ≤ 1) :
    EvolutionAlgebra.IsEvolutionAlgebra F A := by
  by_cases h0 : Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 0
  · have hbot : NonAssocAlgebra.squareSubmodule F A = ⊥ := Submodule.finrank_eq_zero.mp h0
    let b := Module.finBasis F A
    refine ⟨Set.range b, b.reindex (Equiv.ofInjective b b.injective), fun i j _ ↦ ?_⟩
    exact (Submodule.mem_bot F).mp (hbot ▸ NonAssocAlgebra.mul_mem_squareSubmodule _ _)
  · have h1 : Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 1 := by omega
    obtain ⟨v, _, B, hSymm, hmul, _⟩ :=
      exists_symm_bilinForm_of_finrank_squareSubmodule_eq_one hcomm h1
    obtain ⟨b, hb⟩ := exists_ortho_basis_of_isSymm hchar rfl B hSymm
    let e := Equiv.ofInjective b b.injective
    refine ⟨Set.range b, b.reindex e, fun i j hij ↦ ?_⟩
    simp only [Module.Basis.reindex_apply]
    rw [hmul, hb _ _ (fun h ↦ hij (e.symm.injective h)), zero_smul]

/-- Any complex finite-dimensional commutative algebra `A` with `dim(A²) = 1` is an evolution
algebra. -/
theorem isEvolutionAlgebra_complex_of_comm_finrank_squareSubmodule_eq_one
    {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] [FiniteDimensional ℂ A]
    (hcomm : ∀ x y : A, x * y = y * x)
    (hsq : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ A) = 1) :
    EvolutionAlgebra.IsEvolutionAlgebra ℂ A :=
  isEvolutionAlgebra_of_comm_finrank_squareSubmodule_le_one
    (by rw [ringChar.eq_zero]; decide) hcomm (le_of_eq hsq)

end EvolutionCriterion

/-! ### 2. The affine variety `E^n` -/

section VarietyEnDef

/-- The variety `E^n ⊆ AlgStruct ℂ n` of `n`-dimensional complex commutative algebras whose square
has dimension at most `1` (equivalently, `n`-dimensional complex evolution algebras with
`dim(A²) ≤ 1`). -/
def varietyEn (n : ℕ) : Set (AlgStruct ℂ n) :=
  {c | (∀ x y : c.Alg, x * y = y * x) ∧
    Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ c.Alg) ≤ 1}

theorem varietyEn_def (n : ℕ) :
    varietyEn n = {c | (∀ x y : c.Alg, x * y = y * x) ∧
      Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ c.Alg) ≤ 1} := (rfl)

@[simp, grind =] theorem mem_varietyEn_iff {n : ℕ} {c : AlgStruct ℂ n} :
    c ∈ varietyEn n ↔ (∀ x y : c.Alg, x * y = y * x) ∧
      Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ c.Alg) ≤ 1 := (Iff.rfl)

private theorem comm_algStruct_iff_coords {n : ℕ} (c : AlgStruct ℂ n) :
    (∀ x y : c.Alg, x * y = y * x) ↔ ∀ i j k : Fin n, c (i, j, k) = c (j, i, k) := by
  constructor
  · intro hcomm i j k
    have h := congrArg (fun z : c.Alg ↦ z.val k) (hcomm (c.basisElem i) (c.basisElem j))
    rwa [basisElem_mul_val, basisElem_mul_val] at h
  · intro hcoord x y
    ext k
    change ∑ i, ∑ j, x.val i * y.val j * c (i, j, k) =
      ∑ i, ∑ j, y.val i * x.val j * c (i, j, k)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_comm (x.val i) (y.val j), hcoord i j k]

private theorem finrank_squareSubmodule_le_one_iff_minors {n : ℕ} (c : AlgStruct ℂ n) :
    Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ c.Alg) ≤ 1 ↔
      ∀ i₁ j₁ k₁ i₂ j₂ k₂ : Fin n,
        c (i₁, j₁, k₁) * c (i₂, j₂, k₂) = c (i₁, j₁, k₂) * c (i₂, j₂, k₁) := by
  have : FiniteDimensional ℂ c.Alg := Module.Finite.of_basis c.basis
  constructor
  · intro hle i₁ j₁ k₁ i₂ j₂ k₂
    by_cases h0 : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ c.Alg) = 0
    · have hbot : NonAssocAlgebra.squareSubmodule ℂ c.Alg = ⊥ := Submodule.finrank_eq_zero.mp h0
      have h1 : c.basisElem i₁ * c.basisElem j₁ = 0 :=
        (Submodule.mem_bot ℂ).mp (hbot ▸ NonAssocAlgebra.mul_mem_squareSubmodule _ _)
      have hc1 : c (i₁, j₁, k₁) = 0 := by
        rw [← basisElem_mul_val c i₁ j₁ k₁, h1]; rfl
      have hc1' : c (i₁, j₁, k₂) = 0 := by
        rw [← basisElem_mul_val c i₁ j₁ k₂, h1]; rfl
      rw [hc1, hc1', zero_mul, zero_mul]
    · have h1 : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ c.Alg) = 1 := by omega
      have hne : NonAssocAlgebra.squareSubmodule ℂ c.Alg ≠ ⊥ := fun hbot ↦ by
        rw [hbot, finrank_bot] at h1; omega
      obtain ⟨v, hv_mem, hv_nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hspan : NonAssocAlgebra.squareSubmodule ℂ c.Alg = ℂ ∙ v :=
        (Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
          (by rw [finrank_span_singleton hv_nz, h1])).symm
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
        (hspan ▸ NonAssocAlgebra.mul_mem_squareSubmodule (c.basisElem i₁) (c.basisElem j₁))
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
        (hspan ▸ NonAssocAlgebra.mul_mem_squareSubmodule (c.basisElem i₂) (c.basisElem j₂))
      have ha_k (k : Fin n) : c (i₁, j₁, k) = a * v.val k := by
        rw [← basisElem_mul_val c i₁ j₁ k, ← ha]; rfl
      have hb_k (k : Fin n) : c (i₂, j₂, k) = b * v.val k := by
        rw [← basisElem_mul_val c i₂ j₂ k, ← hb]; rfl
      rw [ha_k k₁, ha_k k₂, hb_k k₁, hb_k k₂]; ring
  · intro hmin
    by_cases hall : ∀ i j k : Fin n, c (i, j, k) = 0
    · have hbot : NonAssocAlgebra.squareSubmodule ℂ c.Alg = ⊥ := by
        rw [NonAssocAlgebra.squareSubmodule_def, eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
        intro x _ y _
        rw [Submodule.mem_bot]
        ext k; change ∑ i, ∑ j, x.val i * y.val j * c (i, j, k) = 0; simp [hall]
      rw [hbot, finrank_bot]; exact Nat.zero_le 1
    · push Not at hall
      obtain ⟨i₀, j₀, k₀, hc₀⟩ := hall
      let v₀ : c.Alg := c.basisElem i₀ * c.basisElem j₀
      have hv₀ : v₀ ≠ 0 := fun h ↦ hc₀ <| by
        have hval := congrArg (fun z : c.Alg ↦ z.val k₀) h
        change (c.basisElem i₀ * c.basisElem j₀).val k₀ = 0 at hval
        rwa [basisElem_mul_val] at hval
      have hsub : NonAssocAlgebra.squareSubmodule ℂ c.Alg ≤ ℂ ∙ v₀ := by
        rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
        intro x _ y _
        have hbasis (i j : Fin n) : c.basisElem i * c.basisElem j ∈ ℂ ∙ v₀ := by
          rw [Submodule.mem_span_singleton]
          refine ⟨c (i, j, k₀) / c (i₀, j₀, k₀), ?_⟩
          ext k
          change (c (i, j, k₀) / c (i₀, j₀, k₀)) * (c.basisElem i₀ * c.basisElem j₀).val k =
            (c.basisElem i * c.basisElem j).val k
          rw [basisElem_mul_val, basisElem_mul_val]
          have hm := hmin i j k i₀ j₀ k₀
          field_simp [hc₀]; linear_combination -hm
        have hxy : x * y = ∑ i : Fin n, ∑ j : Fin n,
            (x.val i * y.val j) • (c.basisElem i * c.basisElem j) := by
          ext k
          have hsum : (∑ i : Fin n, ∑ j : Fin n,
              (x.val i * y.val j) • (c.basisElem i * c.basisElem j)).val =
              ∑ i : Fin n, ∑ j : Fin n,
                (x.val i * y.val j) • (c.basisElem i * c.basisElem j).val := by
            change (LinearMap.ofBilinAlg c.toBilinMap) _ = _
            simp only [map_sum, map_smul]; rfl
          change ∑ i, ∑ j, x.val i * y.val j * c (i, j, k) = _
          rw [hsum]
          simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisElem_mul_val]
        rw [hxy]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (hbasis i j)
      calc Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ c.Alg)
          ≤ Module.finrank ℂ (ℂ ∙ v₀) := Submodule.finrank_mono hsub
        _ ≤ 1 := (finrank_span_singleton hv₀).le

/-- Coordinate characterization of `varietyEn n`: commutativity plus vanishing of all `2 × 2`
minors of the multiplication tensor. -/
theorem mem_varietyEn_iff_coords {n : ℕ} {c : AlgStruct ℂ n} :
    c ∈ varietyEn n ↔
      (∀ i j k : Fin n, c (i, j, k) = c (j, i, k)) ∧
      (∀ i₁ j₁ k₁ i₂ j₂ k₂ : Fin n,
        c (i₁, j₁, k₁) * c (i₂, j₂, k₂) = c (i₁, j₁, k₂) * c (i₂, j₂, k₁)) := by
  rw [mem_varietyEn_iff, comm_algStruct_iff_coords, finrank_squareSubmodule_le_one_iff_minors]

/-- The defining polynomial ideal of `varietyEn n` in `MvPolynomial (Fin n × Fin n × Fin n) ℂ`. -/
noncomputable def varietyEnIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n × Fin n × Fin n) ℂ) :=
  Ideal.span
    ({p | ∃ i j k : Fin n, p = MvPolynomial.X (i, j, k) - MvPolynomial.X (j, i, k)} ∪
     {p | ∃ i₁ j₁ k₁ i₂ j₂ k₂ : Fin n,
       p = MvPolynomial.X (i₁, j₁, k₁) * MvPolynomial.X (i₂, j₂, k₂) -
           MvPolynomial.X (i₁, j₁, k₂) * MvPolynomial.X (i₂, j₂, k₁)})

theorem varietyEnIdeal_def (n : ℕ) :
    varietyEnIdeal n = Ideal.span
      ({p | ∃ i j k : Fin n, p = MvPolynomial.X (i, j, k) - MvPolynomial.X (j, i, k)} ∪
       {p | ∃ i₁ j₁ k₁ i₂ j₂ k₂ : Fin n,
         p = MvPolynomial.X (i₁, j₁, k₁) * MvPolynomial.X (i₂, j₂, k₂) -
             MvPolynomial.X (i₁, j₁, k₂) * MvPolynomial.X (i₂, j₂, k₁)}) := (rfl)

/-- `varietyEn n` is the zero locus of `varietyEnIdeal n`. -/
theorem varietyEn_eq_zeroLocus (n : ℕ) :
    varietyEn n = MvPolynomial.zeroLocus ℂ (varietyEnIdeal n) := by
  ext c
  rw [mem_varietyEn_iff_coords, varietyEnIdeal_def, MvPolynomial.zeroLocus_span,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hcomm, hmin⟩ p (⟨i, j, k, rfl⟩ | ⟨i₁, j₁, k₁, i₂, j₂, k₂, rfl⟩)
    · simp [hcomm i j k]
    · simp [hmin i₁ j₁ k₁ i₂ j₂ k₂]
  · intro hzero
    refine ⟨fun i j k ↦ sub_eq_zero.mp ?_, fun i₁ j₁ k₁ i₂ j₂ k₂ ↦ sub_eq_zero.mp ?_⟩
    · simpa using hzero _ (Or.inl ⟨i, j, k, rfl⟩)
    · simpa using hzero _ (Or.inr ⟨i₁, j₁, k₁, i₂, j₂, k₂, rfl⟩)

/-- `varietyEn n` is a Zariski-closed subset of `AlgStruct ℂ n`. -/
theorem isZariskiClosed_varietyEn (n : ℕ) : IsZariskiClosed (varietyEn n) := by
  rw [varietyEn_eq_zeroLocus]
  exact isZariskiClosed_zeroLocus (varietyEnIdeal n)

/-- `varietyEn n` is `GL_n(ℂ)`-invariant under the conjugation action. -/
theorem isInvariant_varietyEn (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (c : AlgStruct ℂ n) : conjAction g c ∈ varietyEn n ↔ c ∈ varietyEn n := by
  let e : c.Alg ≃ₙₐ[ℂ] (conjAction g c).Alg := conjActionAlgEquiv g c
  have hcomm_iff : (∀ x y : (conjAction g c).Alg, x * y = y * x) ↔
      (∀ x y : c.Alg, x * y = y * x) :=
    ⟨fun h x y ↦ e.injective (by rw [map_mul, map_mul, h]),
     fun h x y ↦ by rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← map_mul, h, map_mul]⟩
  have hfin : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ (conjAction g c).Alg) =
      Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ c.Alg) := by
    rw [← NonAssocAlgebra.squareSubmodule_map e,
      LinearEquiv.finrank_map_eq (NonAssocAlgebra.toLinearEquiv e)]
  simp only [mem_varietyEn_iff, hcomm_iff, hfin]

/-- Every algebra structure `c ∈ varietyEn n` defines a complex evolution algebra. -/
theorem isEvolutionAlgebra_of_mem_varietyEn {n : ℕ} {c : AlgStruct ℂ n} (hc : c ∈ varietyEn n) :
    EvolutionAlgebra.IsEvolutionAlgebra ℂ c.Alg := by
  have : FiniteDimensional ℂ c.Alg := Module.Finite.of_basis c.basis
  exact isEvolutionAlgebra_of_comm_finrank_squareSubmodule_le_one
    (by rw [ringChar.eq_zero]; decide) hc.1 hc.2

/-- Every `n`-dimensional complex evolution algebra with `dim(A²) ≤ 1` is isomorphic to `c.Alg`
for some `c ∈ varietyEn n`. -/
theorem exists_mem_varietyEn_of_evolutionAlgebra {A : Type*} [NonUnitalNonAssocRing A]
    [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [FiniteDimensional ℂ A]
    {n : ℕ} (hdim : Module.finrank ℂ A = n)
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra ℂ A)
    (hsq : Module.finrank ℂ (NonAssocAlgebra.squareSubmodule ℂ A) ≤ 1) :
    ∃ c ∈ varietyEn n, Nonempty (A ≃ₙₐ[ℂ] c.Alg) := by
  obtain ⟨c, ⟨e⟩⟩ := exists_algStruct_algEquiv hdim
  refine ⟨c, ?_, ⟨e⟩⟩
  rcases hEvo with ⟨_, b, hb⟩
  refine ⟨fun x y ↦ by
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← map_mul, hb.comm, map_mul], ?_⟩
  rw [← NonAssocAlgebra.squareSubmodule_map e,
    LinearEquiv.finrank_map_eq (NonAssocAlgebra.toLinearEquiv e)]
  exact hsq

end VarietyEnDef

end Papers.arxiv_2303_00862
