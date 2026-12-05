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

public import Papers.arxiv_2303_00862.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Rank-One Non-Degenerate Evolution Algebras

Formalization of the classification of `n`-dimensional non-degenerate evolution algebras `A` with
`dim(A²) = 1` into the canonical models `E_n` and `I_n`, together with separation of the canonical
models `O_n`, `E_n`, `I_n` and the characteristic-`2` counterexample, from Calderón Martín,
Fernández Ouaridi, and Kaygorodov, *Non-degenerate evolution algebras* (`arXiv:2303.00862v1`),
proved under standard Lean axioms.

## Main declarations

- **Coordinate evaluation helpers**: `colOfMatrix_zero_apply`, `colOfMatrix_add_apply`,
  `colOfMatrix_neg_apply`, `colOfMatrix_smul_apply`, `colOfMatrix_sum_apply`,
  `colStdBasis_repr_apply`, `colOfMatrix_mul_eq_sum_basis`
- **Classification of rank-one non-degenerate evolution algebras and model separation**:
  `exists_sq_eq_neg_one`, `clasifd1_dim_one`, `clasifd1_dim_ge_two_of_ne_bot`,
  `clasifd1_dim_ge_two_of_eq_bot`, `clasifd1_dim_ge_two`, `clasifd1`,
  `clasifd1_char_two_counterexample`, `isEmpty_algEquiv_matZeroAlg_matEAlg`,
  `isEmpty_algEquiv_matZeroAlg_matIAlg`, `isEmpty_algEquiv_matEAlg_matIAlg`,
  `matIAlg_equiv_of_sq_eq_neg_one`

## Source correspondence

- `main.tex` (`arXiv:2303.00862v1`):
  - `\label{clasifd1}` (lines 449–485): `clasifd1_dim_one`, `clasifd1_dim_ge_two`, `clasifd1`,
    and canonical model separation (`isEmpty_algEquiv_matZeroAlg_matEAlg`,
    `isEmpty_algEquiv_matZeroAlg_matIAlg`, `isEmpty_algEquiv_matEAlg_matIAlg`,
    `matIAlg_equiv_of_sq_eq_neg_one`).

## Formalization Notes

- In `arXiv:2303.00862v1`, Section 1 (line 176) assumes only that the ground field `𝔽` is
  algebraically closed, without excluding characteristic `2`. In `\label{clasifd1}` (lines
  449–485) for `n ≥ 3`, the `3 × 3` all-ones evolution algebra over any field `F` with
  `ringChar F = 2` is non-degenerate with `dim(A²) = 1` and `(A²)² ≠ 0`, yet is not isomorphic to
  `E₃` (`clasifd1_char_two_counterexample`). The classification theorem is formalized under the
  sharp hypothesis `ringChar F ≠ 2`.
- Automorphism groups and derivations are formalized in `RankOneAutomorphisms.lean` and
  `RankOneDerivations.lean`.
-/

public section

namespace Papers.arxiv_2303_00862

@[simp] theorem colOfMatrix_zero_apply {ι R : Type*} [AddCommMonoid R]
    (M : Matrix ι ι R) (i : ι) : (0 : colOfMatrix M) i = 0 := rfl

@[simp] theorem colOfMatrix_add_apply {ι R : Type*} [AddCommMonoid R]
    (M : Matrix ι ι R) (x y : colOfMatrix M) (i : ι) : (x + y) i = x i + y i := rfl

@[simp] theorem colOfMatrix_neg_apply {ι R : Type*} [AddCommGroup R]
    (M : Matrix ι ι R) (x : colOfMatrix M) (i : ι) : (-x) i = -x i := rfl

@[simp] theorem colOfMatrix_smul_apply {ι R : Type*} [Semiring R]
    (M : Matrix ι ι R) (r : R) (x : colOfMatrix M) (i : ι) : (r • x) i = r * x i := rfl

theorem colOfMatrix_sum_apply {α ι R : Type*} [AddCommMonoid R]
    (M : Matrix ι ι R) (s : Finset α) (f : α → colOfMatrix M) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := Finset.sum_apply i s f

/-- Coordinate evaluation of `(colStdBasis M).repr` is pointwise application. -/
@[simp, grind =] theorem colStdBasis_repr_apply {ι R : Type*} [Fintype ι] [CommRing R]
    (M : Matrix ι ι R) (x : colOfMatrix M) (i : ι) : (colStdBasis M).repr x i = x i := by
  classical
  have hx := congrFun ((colStdBasis M).sum_repr x) i
  rw [colOfMatrix_sum_apply] at hx; simp only [colOfMatrix_smul_apply, colStdBasis_apply] at hx
  rw [Finset.sum_eq_single i] at hx
  · simpa using hx
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Expansion of `x * y` in `colOfMatrix M` along products of standard natural basis elements. -/
theorem colOfMatrix_mul_eq_sum_basis {ι F : Type*} [Fintype ι] [CommRing F]
    {M : Matrix ι ι F} (x y : colOfMatrix M) :
    x * y = ∑ i : ι, ∑ j : ι,
      ((colStdBasis M).repr x i * (colStdBasis M).repr y j) •
        (colStdBasis M i * colStdBasis M j) := by
  let b := colStdBasis M
  conv_lhs => rw [(b.sum_repr x).symm, (b.sum_repr y).symm]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := fun h2 ↦
  hchar <| neg_one_eq_one_iff.mp <|
    eq_of_sub_eq_zero (by rw [show (-1 : F) - 1 = -(2 : F) by ring, h2, neg_zero])

private theorem two_eq_zero_of_ringChar_eq_two {F : Type*} [Ring F] [Nontrivial F]
    (hchar : ringChar F = 2) : (2 : F) = 0 := by
  have h1 : (-1 : F) = 1 := neg_one_eq_one_iff.mpr hchar
  calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
    _ = -1 + 1 := by conv_lhs => lhs; rw [← h1]
    _ = 0 := neg_add_cancel 1

private theorem sum_fin_eq_add_two {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → R) (hrest : ∀ r : Fin n, 2 ≤ r.val → f r = 0) :
    ∑ r : Fin n, f r = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := fun h ↦ by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨he01.symm, Finset.mem_univ e1⟩)]
  have hz : ∑ r ∈ (Finset.univ.erase e0).erase e1, f r = 0 := Finset.sum_eq_zero fun r hr ↦ by
    have hr1 : r.val ≠ 1 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
    have hr0 : r.val ≠ 0 := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Fin.ext h)
    exact hrest r (by omega)
  rw [hz, add_zero]

/-! ### 1. Rank-one classification and canonical model distinguishability -/

section RankOneClassification

/-- Every algebraically closed field contains a square root of `-1`. -/
theorem exists_sq_eq_neg_one {F : Type*} [Field F] [IsAlgClosed F] :
    ∃ iRoot : F, iRoot ^ 2 = -1 := by
  obtain ⟨iRoot, hi⟩ := IsAlgClosed.isSquare (-1 : F)
  exact ⟨iRoot, by rw [sq, ← hi]⟩

private noncomputable def coordBilinForm {ι F A : Type*} [Fintype ι] [CommRing F]
    [AddCommGroup A] [Module F A] (b : Module.Basis ι F A) : LinearMap.BilinForm F A :=
  LinearMap.mk₂ F (fun x y ↦ ∑ j : ι, b.repr x j * b.repr y j)
    (fun x₁ x₂ y ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by simp [mul_assoc, Finset.mul_sum])
    (fun x y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y ↦ by simp [mul_left_comm, Finset.mul_sum])

private theorem coordBilinForm_apply {ι F A : Type*} [Fintype ι] [CommRing F]
    [AddCommGroup A] [Module F A] (b : Module.Basis ι F A) (x y : A) :
    coordBilinForm b x y = ∑ j : ι, b.repr x j * b.repr y j := rfl

private theorem coordBilinForm_isSymm {ι F A : Type*} [Fintype ι] [CommRing F]
    [AddCommGroup A] [Module F A] (b : Module.Basis ι F A) :
    (coordBilinForm b).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]; intro x y; simp only [coordBilinForm_apply, mul_comm]

private theorem coordBilinForm_nondegenerate {ι F A : Type*} [Fintype ι] [CommRing F]
    [AddCommGroup A] [Module F A] (b : Module.Basis ι F A) :
    (coordBilinForm b).Nondegenerate := by
  classical
  have heval (x : A) (j : ι) : coordBilinForm b x (b j) = b.repr x j := by
    rw [coordBilinForm_apply, b.repr_self, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  exact ⟨fun x hx ↦ b.repr.map_eq_zero_iff.mp
      (Finsupp.ext fun j ↦ (heval x j).symm.trans (hx (b j))),
    fun x hx ↦ b.repr.map_eq_zero_iff.mp (Finsupp.ext fun j ↦ by
      rw [← heval x j, (coordBilinForm_isSymm b).eq]; exact hx (b j))⟩

private theorem exists_orthonormal_basis {F W : Type*} [Field F] [IsAlgClosed F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (hchar : ringChar F ≠ 2) :
    ∀ {m : ℕ}, Module.finrank F W = m → ∀ (B : LinearMap.BilinForm F W),
      B.IsSymm → B.Nondegenerate →
      ∃ b : Module.Basis (Fin m) F W,
        (∀ i j : Fin m, i ≠ j → B (b i) (b j) = 0) ∧ ∀ i : Fin m, B (b i) (b i) = 1
  | 0, hdim, _, _, _ =>
      ⟨(Module.finBasis F W).reindex (finCongr hdim), fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | k + 1, hdim, B, hSymm, hND => by
      have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
      let bW : Module.Basis (Fin (k + 1)) F W := (Module.finBasis F W).reindex (finCongr hdim)
      have hex_diag : ∃ x : W, B x x ≠ 0 := by
        by_contra hall; push Not at hall; refine bW.ne_zero 0 (hND.1 (bW 0) fun y ↦ ?_)
        have hsum : B (bW 0 + y) (bW 0 + y) = 0 := hall (bW 0 + y)
        simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, hall (bW 0),
          hall y, hSymm.eq y (bW 0)] at hsum
        have h2B : (2 : F) * B (bW 0) y = 0 := by linear_combination hsum
        exact (mul_eq_zero.mp h2B).resolve_left h2
      obtain ⟨x, hx⟩ := hex_diag; obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (B x x)
      have hs0 : s ≠ 0 := fun h0 ↦ hx (by rw [hs, h0, mul_zero])
      let u : W := s⁻¹ • x
      have hu1 : B u u = 1 := by
        simp only [u, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]; rw [hs]
        field_simp
      have hu_nz : u ≠ 0 := fun h0 ↦
        zero_ne_one (by rw [← hu1, h0, LinearMap.BilinForm.zero_left])
      let U : Submodule F W := B.orthogonal (F ∙ u)
      have hBU_nd : (B.restrict U).Nondegenerate :=
        B.restrict_nondegenerate_orthogonal_spanSingleton hND hSymm.isRefl
          (by rw [hu1]; exact one_ne_zero)
      have hdimU : Module.finrank F U = k := by
        dsimp [U]; rw [B.finrank_orthogonal hND (F ∙ u), hdim, finrank_span_singleton hu_nz,
          Nat.add_sub_cancel]
      obtain ⟨bU, hbU_ortho, hbU_diag⟩ :=
        exists_orthonormal_basis hchar hdimU (B.restrict U) (hSymm.restrict U) hBU_nd
      let v : Fin (k + 1) → W := Fin.cons u fun j ↦ (bU j : W)
      have hv_ortho : B.iIsOrtho v := by
        rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
        · exact (hij rfl).elim
        · exact (bU j').2 u (Submodule.mem_span_singleton_self u)
        · dsimp [v]; rw [hSymm.eq]; exact (bU i').2 u (Submodule.mem_span_singleton_self u)
        · exact hbU_ortho i' j' (fun h ↦ hij (congrArg Fin.succ h))
      have hv_diag : ∀ i : Fin (k + 1), B (v i) (v i) = 1 := Fin.cases hu1 (fun j ↦ hbU_diag j)
      have hv_li : LinearIndependent F v :=
        B.linearIndependent_of_iIsOrtho hv_ortho (fun i ↦ by rw [hv_diag i]; exact one_ne_zero)
      let b : Module.Basis (Fin (k + 1)) F W :=
        basisOfLinearIndependentOfCardEqFinrank hv_li (by simp [hdim])
      have hb_coe : (b : Fin (k + 1) → W) = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
      exact ⟨b, fun i j hij ↦ by
          rw [congrFun hb_coe i, congrFun hb_coe j]
          exact LinearMap.BilinForm.iIsOrtho_def.mp hv_ortho i j hij,
        fun i ↦ by rw [congrFun hb_coe i]; exact hv_diag i⟩

/-- Any `1`-dimensional non-degenerate evolution algebra over a field `F` is isomorphic to
`matEAlg F 1`. -/
theorem clasifd1_dim_one {F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) (hdim : Module.finrank F A = 1) :
    Nonempty (A ≃ₙₐ[F] matEAlg F 1) := by
  classical
  have : FiniteDimensional F A := Module.finite_of_finrank_pos (by omega)
  rcases hEvo with ⟨s, b₀, hb₀⟩; have : Finite s := Module.Finite.finite_basis b₀
  have := Fintype.ofFinite s
  let e : s ≃ Fin 1 := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis b₀, hdim, Fintype.card_fin])
  let b₁ : Module.Basis (Fin 1) F A := b₀.reindex e
  have hb₁ : EvolutionAlgebra.IsNaturalBasis b₁ := fun i j hij ↦ by
    simp only [b₁, Module.Basis.reindex_apply]; exact hb₀ _ _ (fun h ↦ hij (e.symm.injective h))
  have hsq_nz : b₁ 0 * b₁ 0 ≠ 0 := (IsNaturalVector.of_basis b₁ hb₁ 0).mul_self_ne_zero hnd
  let c : F := b₁.repr (b₁ 0 * b₁ 0) 0
  have hrepr : b₁ 0 * b₁ 0 = c • b₁ 0 := by simpa [c] using (b₁.sum_repr (b₁ 0 * b₁ 0)).symm
  have hc : c ≠ 0 := fun h0 ↦ hsq_nz (by rw [hrepr, h0, zero_smul])
  let b : Module.Basis (Fin 1) F A := b₁.unitsSMul fun _ ↦ Units.mk0 c⁻¹ (inv_ne_zero hc)
  have hb : EvolutionAlgebra.IsNaturalBasis b := fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  have hb0 : b 0 * b 0 = b 0 := by
    simp only [b, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, smul_mul_assoc,
      mul_smul_comm, hrepr, smul_smul]; congr 1; field_simp
  have hmat : colStructureMatrix b = eAlgMatrix F 1 := by
    ext k i; fin_cases k; fin_cases i; simp [colStructureMatrix_apply, hb0, eAlgMatrix_apply]
  exact ⟨hmat ▸ equivColOfMatrix b hb⟩

private theorem exists_normalized_basis_and_bilinForm {F A : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank F A = n)
    (hsq : Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 1) :
    ∃ (v : A) (B : LinearMap.BilinForm F A),
      v ≠ 0 ∧ NonAssocAlgebra.squareSubmodule F A = (F ∙ v) ∧
      B.IsSymm ∧ B.Nondegenerate ∧ ∀ x y : A, x * y = B x y • v := by
  classical
  have : FiniteDimensional F A := Module.finite_of_finrank_pos (by omega)
  rcases hEvo with ⟨s, b₀, hb₀⟩; have : Finite s := Module.Finite.finite_basis b₀
  have := Fintype.ofFinite s
  let e : s ≃ Fin n := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis b₀, hdim, Fintype.card_fin])
  let b₁ : Module.Basis (Fin n) F A := b₀.reindex e
  have hb₁ : EvolutionAlgebra.IsNaturalBasis b₁ := fun i j hij ↦ by
    simp only [b₁, Module.Basis.reindex_apply]; exact hb₀ _ _ (fun h ↦ hij (e.symm.injective h))
  let i₀ : Fin n := ⟨0, by omega⟩; let v : A := b₁ i₀ * b₁ i₀
  have hv_nz : v ≠ 0 := (IsNaturalVector.of_basis b₁ hb₁ i₀).mul_self_ne_zero hnd
  have hspan : NonAssocAlgebra.squareSubmodule F A = (F ∙ v) :=
    eq_span_singleton_of_mem_of_finrank_eq_one hsq
      (NonAssocAlgebra.mul_mem_squareSubmodule (b₁ i₀) (b₁ i₀)) hv_nz
  have hcol (j : Fin n) : ∃ c : F, c ≠ 0 ∧ b₁ j * b₁ j = c • v := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ NonAssocAlgebra.mul_mem_squareSubmodule (b₁ j) (b₁ j))
    exact ⟨c, fun hc0 ↦ (IsNaturalVector.of_basis b₁ hb₁ j).mul_self_ne_zero hnd
      (by rw [← hc, hc0, zero_smul]), hc.symm⟩
  choose c hc_nz hc_eq using hcol; choose t ht_eq using fun j ↦ IsAlgClosed.isSquare (c j)
  have ht_nz (j : Fin n) : t j ≠ 0 := fun h0 ↦ hc_nz j (by rw [ht_eq j, h0, mul_zero])
  let b : Module.Basis (Fin n) F A :=
    b₁.unitsSMul fun j ↦ Units.mk0 (t j)⁻¹ (inv_ne_zero (ht_nz j))
  have hb : EvolutionAlgebra.IsNaturalBasis b := fun i j hij ↦ by
    simp only [b, Module.Basis.unitsSMul_apply, Units.smul_def, smul_mul_assoc, mul_smul_comm,
      hb₁ i j hij, smul_zero]
  have hb_sq (j : Fin n) : b j * b j = v := by
    simp only [b, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, smul_mul_assoc,
      mul_smul_comm, hc_eq j, ht_eq j, smul_smul]
    have h1 : (t j)⁻¹ * ((t j)⁻¹ * (t j * t j)) = 1 := by have := ht_nz j; field_simp
    rw [h1, one_smul]
  refine ⟨v, coordBilinForm b, hv_nz, hspan, coordBilinForm_isSymm b,
    coordBilinForm_nondegenerate b, fun x y ↦ ?_⟩
  rw [hb.mul_eq_sum_repr x y, coordBilinForm_apply, Finset.sum_smul]; simp only [hb_sq]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hj, zero_mul, zero_smul]

/-- Classification of `n`-dimensional (`1 ≤ n`) non-degenerate evolution algebras with
`dim(A²) = 1` and `(A²)² ≠ 0` over an algebraically closed field of characteristic `≠ 2`:
every such algebra is isomorphic to `matEAlg F n`. -/
theorem clasifd1_dim_ge_two_of_ne_bot {F A : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hchar : ringChar F ≠ 2) (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank F A = n)
    (hsq : Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 1)
    (hsq2 : NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
      (NonAssocAlgebra.squareSubmodule F A) ≠ ⊥) :
    Nonempty (A ≃ₙₐ[F] matEAlg F n) := by
  classical
  have : FiniteDimensional F A := Module.finite_of_finrank_pos (by omega)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, B, _, hspan, hB_symm, hB_nd, hmul⟩ :=
    exists_normalized_basis_and_bilinForm hEvo hnd hn hdim hsq
  have hBvv : B v v ≠ 0 := fun h0 ↦ hsq2 <| le_bot_iff.mp <| by
    rw [hspan, NonAssocAlgebra.mulSubmodule_le_iff]; intro x hx y hy
    obtain ⟨rx, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨ry, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [Submodule.mem_bot, hmul, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
      h0, mul_zero, mul_zero, zero_smul]
  let c : F := B v v; let e0 : A := c⁻¹ • v
  have he0_B : B e0 e0 = c⁻¹ := by
    simp only [e0, c, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]; field_simp
  have he0_B_nz : B e0 e0 ≠ 0 := he0_B ▸ inv_ne_zero hBvv
  have he0_nz : e0 ≠ 0 := fun h0 ↦ he0_B_nz (by rw [h0, LinearMap.BilinForm.zero_left])
  let U : Submodule F A := B.orthogonal (F ∙ e0)
  have hBU_nd : (B.restrict U).Nondegenerate :=
    B.restrict_nondegenerate_orthogonal_spanSingleton hB_nd hB_symm.isRefl he0_B_nz
  have hdimU : Module.finrank F U = n - 1 := by
    dsimp [U]; rw [B.finrank_orthogonal hB_nd (F ∙ e0), hdim, finrank_span_singleton he0_nz]
  obtain ⟨bU, hbU_ortho, hbU_diag⟩ :=
    exists_orthonormal_basis hchar hdimU (B.restrict U) (hB_symm.restrict U) hBU_nd
  obtain ⟨t, ht⟩ := IsAlgClosed.isSquare c⁻¹
  let f : Fin n → A := fun i ↦ if hi : i.val = 0 then e0 else t • (bU ⟨i.val - 1, by omega⟩ : A)
  have hf_ortho : B.iIsOrtho f := by
    rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact (hij (Fin.ext (hi.trans hj.symm))).elim
    · simp only [f, hi, hj, ↓reduceDIte, LinearMap.BilinForm.smul_right]
      rw [(bU ⟨j.val - 1, by omega⟩).2 e0 (Submodule.mem_span_singleton_self e0), mul_zero]
    · simp only [f, hi, hj, ↓reduceDIte, LinearMap.BilinForm.smul_left]
      rw [hB_symm.eq _ e0, (bU ⟨i.val - 1, by omega⟩).2 e0 (Submodule.mem_span_singleton_self e0),
        mul_zero]
    · simp only [f, hi, hj, ↓reduceDIte, LinearMap.BilinForm.smul_left,
        LinearMap.BilinForm.smul_right]
      have hne : (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ≠ ⟨j.val - 1, by omega⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; exact hij (Fin.ext (by dsimp at hv; omega))
      rw [show B (bU _) (bU _) = 0 from hbU_ortho _ _ hne, mul_zero, mul_zero]
  have hf_diag (i : Fin n) : B (f i) (f i) = c⁻¹ := by
    by_cases hi : i.val = 0
    · simp [f, hi, he0_B]
    · simp only [f, hi, ↓reduceDIte, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
      rw [show B (bU _) (bU _) = 1 from hbU_diag _, mul_one, ← ht]
  have hf_li : LinearIndependent F f :=
    B.linearIndependent_of_iIsOrtho hf_ortho (fun i ↦ by rw [hf_diag i]; exact inv_ne_zero hBvv)
  let b : Module.Basis (Fin n) F A := basisOfLinearIndependentOfCardEqFinrank hf_li (by simp [hdim])
  have hb_coe : (b : Fin n → A) = f := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hb : EvolutionAlgebra.IsNaturalBasis b := fun i j hij ↦ by
    rw [congrFun hb_coe i, congrFun hb_coe j, hmul,
      LinearMap.BilinForm.iIsOrtho_def.mp hf_ortho i j hij, zero_smul]
  have hb0 : b ⟨0, by omega⟩ = e0 := by rw [congrFun hb_coe]; simp [f]
  have hb_sq (j : Fin n) : b j * b j = b ⟨0, by omega⟩ := by
    rw [congrFun hb_coe j, hmul, hf_diag j, hb0]
  have hmat : colStructureMatrix b = eAlgMatrix F n := by
    ext k j; rw [colStructureMatrix_apply, hb_sq j, b.repr_self, Finsupp.single_apply,
      eAlgMatrix_apply]
    by_cases hk : k.val = 0
    · rw [show (⟨0, by omega⟩ : Fin n) = k from Fin.ext hk.symm]; simp [hk]
    · simp [hk, show (⟨0, by omega⟩ : Fin n) ≠ k from fun h ↦ hk (congrArg Fin.val h.symm)]
  exact ⟨hmat ▸ equivColOfMatrix b hb⟩

/-- Classification of `n`-dimensional (`2 ≤ n`) non-degenerate evolution algebras with
`dim(A²) = 1` and `(A²)² = 0` over an algebraically closed field of characteristic `≠ 2`:
every such algebra is isomorphic to `matIAlg F n iRoot` where `iRoot² = -1`. -/
theorem clasifd1_dim_ge_two_of_eq_bot {F A : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hchar : ringChar F ≠ 2) (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {n : ℕ} (hn : 2 ≤ n) (hdim : Module.finrank F A = n)
    (hsq : Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 1)
    (hsq2 : NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
      (NonAssocAlgebra.squareSubmodule F A) = ⊥) {iRoot : F} (hi : iRoot ^ 2 = -1) :
    Nonempty (A ≃ₙₐ[F] matIAlg F n iRoot) := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have : FiniteDimensional F A := Module.finite_of_finrank_pos (by omega)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, B, hv_nz, hspan, hB_symm, hB_nd, hmul⟩ :=
    exists_normalized_basis_and_bilinForm hEvo hnd (by omega) hdim hsq
  have hBvv : B v v = 0 := by
    have hv_mem : v ∈ NonAssocAlgebra.squareSubmodule F A :=
      hspan ▸ Submodule.mem_span_singleton_self v
    have hvv_mem := NonAssocAlgebra.mul_mem_mulSubmodule hv_mem hv_mem
    rw [hsq2, Submodule.mem_bot, hmul] at hvv_mem
    exact (smul_eq_zero.mp hvv_mem).resolve_right hv_nz
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : A, B v u₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_nz (hB_nd.1 v hall)
  let u : A := (B v u₀)⁻¹ • u₀
  have hBvu : B v u = 1 := by
    simp only [u, LinearMap.BilinForm.smul_right]; exact inv_mul_cancel₀ hu₀
  let w : A := -((2 : F)⁻¹ • (u * u)) + u
  have hw_def : w = (-((2 : F)⁻¹ * B u u)) • v + u := by simp only [w, hmul, smul_smul, neg_smul]
  have hBvw : B v w = 1 := by
    rw [hw_def, LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right, hBvv, mul_zero,
      zero_add, hBvu]
  have hBww : B w w = 0 := by
    rw [hw_def]; simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hBvv, hBvu, hB_symm.eq u v]
    field_simp; ring
  let f0 : A := (2 : F)⁻¹ • v + w; let f1 : A := iRoot • (w - (2 : F)⁻¹ • v)
  have hf0_diag : B f0 f0 = 1 := by
    simp only [f0, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hBvv, hBvw, hBww,
      hB_symm.eq w v]
    field_simp; ring
  have hf1_diag : B f1 f1 = 1 := by
    have hsub : B (w - (2 : F)⁻¹ • v) (w - (2 : F)⁻¹ • v) = -1 := by
      simp only [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hBvv, hBvw, hBww,
        hB_symm.eq w v]
      field_simp; ring
    simp only [f1, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hsub]
    calc iRoot * (iRoot * -1) = -(iRoot ^ 2) := by ring
      _ = 1 := by rw [hi]; ring
  have hf01_ortho : B f0 f1 = 0 := by
    simp only [f0, f1, LinearMap.BilinForm.add_left, LinearMap.BilinForm.sub_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hBvv, hBvw, hBww,
      hB_symm.eq w v]; ring
  have hf01_sum : f0 + iRoot • f1 = v := by
    have hi_smul : iRoot • f1 = (2 : F)⁻¹ • v - w := by
      simp only [f1, smul_smul, ← sq, hi, neg_one_smul, neg_sub]
    rw [hi_smul]; dsimp [f0]
    calc (2 : F)⁻¹ • v + w + ((2 : F)⁻¹ • v - w)
        = (2 * (2 : F)⁻¹) • v := by rw [two_mul, add_smul]; abel
      _ = v := by rw [mul_inv_cancel₀ h2, one_smul]
  have hf0_nz : f0 ≠ 0 := fun h0 ↦
    zero_ne_one (by rw [← hf0_diag, h0, LinearMap.BilinForm.zero_left])
  let U₁ : Submodule F A := B.orthogonal (F ∙ f0)
  have hBU₁_nd : (B.restrict U₁).Nondegenerate :=
    B.restrict_nondegenerate_orthogonal_spanSingleton hB_nd hB_symm.isRefl
      (by rw [hf0_diag]; exact one_ne_zero)
  have hBU₁_symm : (B.restrict U₁).IsSymm := hB_symm.restrict U₁
  have hdimU₁ : Module.finrank F U₁ = n - 1 := by
    dsimp [U₁]; rw [B.finrank_orthogonal hB_nd (F ∙ f0), hdim, finrank_span_singleton hf0_nz]
  have hf1_mem : f1 ∈ U₁ := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearMap.BilinForm.smul_left, hf01_ortho, mul_zero]
  let f1U : U₁ := ⟨f1, hf1_mem⟩
  have hf1U_nz : f1U ≠ 0 := fun h0 ↦
    have hzero : (B.restrict U₁) f1U f1U = 0 := by rw [h0, LinearMap.BilinForm.zero_left]
    zero_ne_one (by rw [← (show (B.restrict U₁) f1U f1U = 1 from hf1_diag), hzero])
  let U₂ : Submodule F U₁ := (B.restrict U₁).orthogonal (F ∙ f1U)
  have hBU₂_nd : ((B.restrict U₁).restrict U₂).Nondegenerate :=
    (B.restrict U₁).restrict_nondegenerate_orthogonal_spanSingleton hBU₁_nd hBU₁_symm.isRefl
      (by rw [show (B.restrict U₁) f1U f1U = 1 from hf1_diag]; exact one_ne_zero)
  have hdimU₂ : Module.finrank F U₂ = n - 2 := by
    dsimp [U₂]
    rw [(B.restrict U₁).finrank_orthogonal hBU₁_nd (F ∙ f1U), hdimU₁,
      finrank_span_singleton hf1U_nz]; omega
  obtain ⟨bU₂, hbU₂_ortho, hbU₂_diag⟩ :=
    exists_orthonormal_basis hchar hdimU₂ ((B.restrict U₁).restrict U₂)
      (hBU₁_symm.restrict U₂) hBU₂_nd
  let z : Fin (n - 2) → A := fun k ↦ ((bU₂ k : U₂) : U₁)
  have hz_f0 (k : Fin (n - 2)) : B f0 (z k) = 0 :=
    ((bU₂ k : U₂) : U₁).2 f0 (Submodule.mem_span_singleton_self f0)
  have hz_f1 (k : Fin (n - 2)) : B f1 (z k) = 0 :=
    (bU₂ k).2 f1U (Submodule.mem_span_singleton_self f1U)
  let f : Fin n → A := fun i ↦
    if hi0 : i.val = 0 then f0 else if hi1 : i.val = 1 then f1 else z ⟨i.val - 2, by omega⟩
  have hf_ortho : B.iIsOrtho f := by
    rw [LinearMap.BilinForm.iIsOrtho_def]; intro i j hij; dsimp [f]
    split_ifs with hi0 hj0 hj1 hi1 hj0' hj1' hj0'' hj1''
    · exact (hij (Fin.ext (hi0.trans hj0.symm))).elim
    · exact hf01_ortho
    · exact hz_f0 _
    · rw [hB_symm.eq f1 f0]; exact hf01_ortho
    · exact (hij (Fin.ext (hi1.trans hj1'.symm))).elim
    · exact hz_f1 _
    · rw [hB_symm.eq _ f0]; exact hz_f0 _
    · rw [hB_symm.eq _ f1]; exact hz_f1 _
    · refine hbU₂_ortho _ _ (fun h ↦ ?_)
      have hv := congrArg Fin.val h; exact hij (Fin.ext (by dsimp at hv; omega))
  have hf_diag (i : Fin n) : B (f i) (f i) = 1 := by
    dsimp [f]; split_ifs; exacts [hf0_diag, hf1_diag, hbU₂_diag _]
  have hf_li : LinearIndependent F f :=
    B.linearIndependent_of_iIsOrtho hf_ortho (fun i ↦ by rw [hf_diag i]; exact one_ne_zero)
  let b : Module.Basis (Fin n) F A := basisOfLinearIndependentOfCardEqFinrank hf_li (by simp [hdim])
  have hb_coe : (b : Fin n → A) = f := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hb : EvolutionAlgebra.IsNaturalBasis b := fun i j hij ↦ by
    rw [congrFun hb_coe i, congrFun hb_coe j, hmul,
      LinearMap.BilinForm.iIsOrtho_def.mp hf_ortho i j hij, zero_smul]
  have hb0 : b ⟨0, by omega⟩ = f0 := by rw [congrFun hb_coe]; simp [f]
  have hb1 : b ⟨1, by omega⟩ = f1 := by rw [congrFun hb_coe]; simp [f]
  have hb_sq (j : Fin n) : b j * b j = b ⟨0, by omega⟩ + iRoot • b ⟨1, by omega⟩ := by
    rw [congrFun hb_coe j, hmul, hf_diag j, one_smul, hb0, hb1, hf01_sum]
  have hmat : colStructureMatrix b = iAlgMatrix F n iRoot := by
    let e0 : Fin n := ⟨0, by omega⟩; let e1 : Fin n := ⟨1, by omega⟩
    have he10 : e1 ≠ e0 := fun h ↦ by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
    ext k j
    rw [colStructureMatrix_apply, hb_sq j, map_add, map_smul, b.repr_self, b.repr_self,
      Finsupp.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
      Finsupp.single_apply, iAlgMatrix_apply]
    change (if e0 = k then 1 else 0) + iRoot * (if e1 = k then 1 else 0) = _
    by_cases hk0 : k.val = 0
    · rw [show k = e0 from Fin.ext hk0]; simp [e0, he10]
    · by_cases hk1 : k.val = 1
      · rw [show k = e1 from Fin.ext hk1]; simp [e1, he10.symm]
      · simp [hk0, hk1, show e0 ≠ k from fun h ↦ hk0 (congrArg Fin.val h.symm),
          show e1 ≠ k from fun h ↦ hk1 (congrArg Fin.val h.symm)]
  exact ⟨hmat ▸ equivColOfMatrix b hb⟩

/-- Dichotomy for `n`-dimensional (`2 ≤ n`) non-degenerate evolution algebras with `dim(A²) = 1`
over an algebraically closed field of characteristic `≠ 2`: `A` is isomorphic to `matEAlg F n`
when `(A²)² ≠ ⊥` and to `matIAlg F n iRoot` when `(A²)² = ⊥`. -/
theorem clasifd1_dim_ge_two {F A : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hchar : ringChar F ≠ 2) (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A)
    {n : ℕ} (hn : 2 ≤ n) (hdim : Module.finrank F A = n)
    (hsq : Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 1)
    {iRoot : F} (hi : iRoot ^ 2 = -1) :
    (NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
        (NonAssocAlgebra.squareSubmodule F A) ≠ ⊥ → Nonempty (A ≃ₙₐ[F] matEAlg F n)) ∧
    (NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
        (NonAssocAlgebra.squareSubmodule F A) = ⊥ → Nonempty (A ≃ₙₐ[F] matIAlg F n iRoot)) :=
  ⟨clasifd1_dim_ge_two_of_ne_bot hchar hEvo hnd (by omega) hdim hsq,
    fun hbot ↦ clasifd1_dim_ge_two_of_eq_bot hchar hEvo hnd hn hdim hsq hbot hi⟩

/-- Full classification of `n`-dimensional non-degenerate evolution algebras with `dim(A²) = 1`
over an algebraically closed field `F` of characteristic `≠ 2`:
(1) for `n = 1`, `A` is isomorphic to `matEAlg F 1`;
(2) for `2 ≤ n`, `A` is isomorphic to `matEAlg F n` if `(A²)² ≠ ⊥` and to `matIAlg F n iRoot`
(`iRoot² = -1`) if `(A²)² = ⊥`. -/
theorem clasifd1 {F A : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hchar : ringChar F ≠ 2) (hEvo : EvolutionAlgebra.IsEvolutionAlgebra F A)
    (hnd : NonAssocAlgebra.IsNonDegenerate F A) {n : ℕ} (hdim : Module.finrank F A = n)
    (hsq : Module.finrank F (NonAssocAlgebra.squareSubmodule F A) = 1)
    {iRoot : F} (hi : iRoot ^ 2 = -1) :
    (n = 1 → Nonempty (A ≃ₙₐ[F] matEAlg F 1)) ∧
    (2 ≤ n →
      (NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
          (NonAssocAlgebra.squareSubmodule F A) ≠ ⊥ → Nonempty (A ≃ₙₐ[F] matEAlg F n)) ∧
      (NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F A)
          (NonAssocAlgebra.squareSubmodule F A) = ⊥ → Nonempty (A ≃ₙₐ[F] matIAlg F n iRoot))) :=
  ⟨fun hn1 ↦ clasifd1_dim_one hEvo hnd (hn1 ▸ hdim),
    fun hn2 ↦ clasifd1_dim_ge_two hchar hEvo hnd hn2 hdim hsq hi⟩

/-- Characteristic-`2` counterexample to the `n ≥ 3` rank-one classification without
`ringChar F ≠ 2`: over any field `F` of characteristic `2`, the `3 × 3` all-ones evolution algebra
is non-degenerate of dimension `3` with `dim(A²) = 1` and `(A²)² ≠ ⊥`, yet is not isomorphic to
`matEAlg F 3`. -/
theorem clasifd1_char_two_counterexample {F : Type*} [Field F] (hchar : ringChar F = 2) :
    let J : Matrix (Fin 3) (Fin 3) F := Matrix.of fun _ _ ↦ 1
    EvolutionAlgebra.IsEvolutionAlgebra F (colOfMatrix J) ∧
      NonAssocAlgebra.IsNonDegenerate F (colOfMatrix J) ∧
      Module.finrank F (colOfMatrix J) = 3 ∧
      Module.finrank F (NonAssocAlgebra.squareSubmodule F (colOfMatrix J)) = 1 ∧
      NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.squareSubmodule F (colOfMatrix J))
        (NonAssocAlgebra.squareSubmodule F (colOfMatrix J)) ≠ ⊥ ∧
      IsEmpty (colOfMatrix J ≃ₙₐ[F] matEAlg F 3) := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hchar
  let J : Matrix (Fin 3) (Fin 3) F := Matrix.of fun _ _ ↦ 1
  let v : colOfMatrix J := colStdBasis J 0 * colStdBasis J 0
  have hv_apply (k : Fin 3) : v k = 1 := by
    change (colStdBasis J 0 * colStdBasis J 0) k = 1; rw [colStdBasis_mul_self_apply]; rfl
  have hv_nz : v ≠ 0 := fun h0 ↦ one_ne_zero ((hv_apply 0).symm.trans (congrFun h0 0))
  have hmul_J (x y : colOfMatrix J) : x * y = (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) • v := by
    funext k; rw [colOfMatrix_mul_apply, Fin.sum_univ_three, colOfMatrix_smul_apply, hv_apply]
    simp [J, add_assoc]
  have hspan : NonAssocAlgebra.squareSubmodule F (colOfMatrix J) = (F ∙ v) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (NonAssocAlgebra.mul_mem_squareSubmodule (colStdBasis J 0) (colStdBasis J 0))))
    rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y _; rw [hmul_J]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  have hvv_nz : v * v ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0
    rw [hmul_J, colOfMatrix_smul_apply, hv_apply 0, colOfMatrix_zero_apply, mul_one,
      hv_apply 1, hv_apply 2] at h
    exact one_ne_zero (by linear_combination h - h2)
  refine ⟨isEvolutionAlgebra_colOfMatrix J,
    (isNonDegenerate_colOfMatrix_iff J).mpr fun _ ↦ ⟨0, one_ne_zero⟩,
    by rw [finrank_colOfMatrix, Fintype.card_fin],
    by rw [hspan, finrank_span_singleton hv_nz], fun hbot ↦ hvv_nz ?_, ⟨fun φ ↦ ?_⟩⟩
  · have hv_mem : v ∈ NonAssocAlgebra.squareSubmodule F (colOfMatrix J) :=
      hspan ▸ Submodule.mem_span_singleton_self v
    have hmem := NonAssocAlgebra.mul_mem_mulSubmodule hv_mem hv_mem
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  · have hprop (x z : colOfMatrix J) (hxx : x * x = 0) : (z * z) * x = 0 := by
      have hx0 := congrFun hxx 0
      rw [hmul_J, colOfMatrix_smul_apply, hv_apply, colOfMatrix_zero_apply, mul_one] at hx0
      have hsum_sq : (x 0 + x 1 + x 2) * (x 0 + x 1 + x 2) = 0 := by
        linear_combination hx0 + (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) * h2
      have hsum0 : x 0 + x 1 + x 2 = 0 := mul_self_eq_zero.mp hsum_sq
      rw [hmul_J z z, smul_mul_assoc, hmul_J v x]; simp [hv_apply, hsum0]
    let e0 : matEAlg F 3 := colStdBasis (eAlgMatrix F 3) 0
    let e1 : matEAlg F 3 := colStdBasis (eAlgMatrix F 3) 1
    have he00 : e0 * e0 = e0 := colStdBasis_mul_self_matEAlg (by decide) 0
    have he11 : e1 * e1 = e0 := colStdBasis_mul_self_matEAlg (by decide) 1
    have he01 : e0 * e1 = 0 := isNaturalBasis_colStdBasis (eAlgMatrix F 3) 0 1 (by decide)
    have he10 : e1 * e0 = 0 := isNaturalBasis_colStdBasis (eAlgMatrix F 3) 1 0 (by decide)
    have hw_sq : (e0 + e1) * (e0 + e1) = 0 := by
      rw [mul_add, add_mul, add_mul, he00, he11, he01, he10, add_zero, zero_add, ← two_smul F e0,
        h2, zero_smul]
    have hpull : φ.symm (e0 + e1) * φ.symm (e0 + e1) = 0 := by
      rw [← map_mul φ.symm, hw_sq, map_zero]
    have himg := congrArg φ (hprop (φ.symm (e0 + e1)) (φ.symm e0) hpull)
    simp only [map_mul, φ.apply_symm_apply, map_zero, he00, mul_add, he01, add_zero] at himg
    exact (colStdBasis (eAlgMatrix F 3)).ne_zero 0 himg

/-- For `0 < n` over a nontrivial commutative ring, `matZeroAlg R n` and `matEAlg R n` are not
isomorphic. -/
theorem isEmpty_algEquiv_matZeroAlg_matEAlg {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 0 < n) :
    IsEmpty (matZeroAlg R n ≃ₙₐ[R] matEAlg R n) := ⟨fun φ ↦ by
  let e0 : matEAlg R n := colStdBasis (eAlgMatrix R n) ⟨0, hn⟩
  have h1 : e0 * e0 = e0 := colStdBasis_mul_self_matEAlg hn ⟨0, hn⟩
  have h0 : e0 * e0 = 0 := by
    rw [← φ.apply_symm_apply e0, ← map_mul φ, mul_eq_zero_matZeroAlg, map_zero]
  exact (colStdBasis (eAlgMatrix R n)).ne_zero ⟨0, hn⟩ (h1.symm.trans h0)⟩

/-- For `0 < n` over a nontrivial commutative ring, `matZeroAlg R n` and `matIAlg R n iRoot` are
not isomorphic. -/
theorem isEmpty_algEquiv_matZeroAlg_matIAlg {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 0 < n) (iRoot : R) :
    IsEmpty (matZeroAlg R n ≃ₙₐ[R] matIAlg R n iRoot) := ⟨fun φ ↦ by
  let e0 : matIAlg R n iRoot := colStdBasis (iAlgMatrix R n iRoot) ⟨0, hn⟩
  have h1 : (e0 * e0) ⟨0, hn⟩ = 1 := by rw [colStdBasis_mul_self_apply, iAlgMatrix_apply]; simp
  have h0 : e0 * e0 = 0 := by
    rw [← φ.apply_symm_apply e0, ← map_mul φ, mul_eq_zero_matZeroAlg, map_zero]
  rw [h0, colOfMatrix_zero_apply] at h1; exact zero_ne_one h1⟩

/-- For `2 ≤ n` and `iRoot² = -1` over a nontrivial commutative ring, `matEAlg R n` and
`matIAlg R n iRoot` are not isomorphic because `((E_n)² )² ≠ 0` whereas `((I_n)² )² = 0`. -/
theorem isEmpty_algEquiv_matEAlg_matIAlg {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 2 ≤ n) {iRoot : R} (hi : iRoot ^ 2 = -1) :
    IsEmpty (matEAlg R n ≃ₙₐ[R] matIAlg R n iRoot) := ⟨fun φ ↦ by
  have hI_sq2 (x y : matIAlg R n iRoot) : (x * x) * (y * y) = 0 := by
    funext k; rw [colOfMatrix_mul_apply, colOfMatrix_zero_apply]
    have hcoord (j : Fin n) :
        (x * x) j * (y * y) j =
          if j.val = 0 then (∑ a, x a * x a) * (∑ b, y b * y b)
          else if j.val = 1 then -(∑ a, x a * x a) * (∑ b, y b * y b)
          else 0 := by
      rw [colOfMatrix_mul_apply, colOfMatrix_mul_apply]
      by_cases hj0 : j.val = 0
      · simp [hj0, iAlgMatrix_apply]
      · by_cases hj1 : j.val = 1
        · simp only [hj1, ↓reduceIte, iAlgMatrix_apply, ← Finset.mul_sum]
          calc (iRoot * ∑ a, x a * x a) * (iRoot * ∑ b, y b * y b)
              = (iRoot ^ 2) * (∑ a, x a * x a) * (∑ b, y b * y b) := by ring
            _ = -(∑ a, x a * x a) * (∑ b, y b * y b) := by rw [hi]; ring
        · simp [hj0, hj1, iAlgMatrix_apply]
    rw [sum_fin_eq_add_two hn _ fun r hr ↦ by
      rw [hcoord r]; simp [show r.val ≠ 0 by omega, show r.val ≠ 1 by omega]]
    rw [hcoord ⟨0, by omega⟩, hcoord ⟨1, by omega⟩]
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    by_cases hk0 : k.val = 0
    · simp [iAlgMatrix_apply, hk0]
    · by_cases hk1 : k.val = 1 <;> simp [iAlgMatrix_apply, hk0, hk1]
  let e0 : matEAlg R n := colStdBasis (eAlgMatrix R n) ⟨0, by omega⟩
  have he0 : e0 * e0 = e0 := colStdBasis_mul_self_matEAlg (by omega) ⟨0, by omega⟩
  have himg : φ e0 = 0 := by
    calc φ e0 = φ ((e0 * e0) * (e0 * e0)) := by rw [he0, he0]
      _ = (φ e0 * φ e0) * (φ e0 * φ e0) := by simp [map_mul]
      _ = 0 := hI_sq2 (φ e0) (φ e0)
  exact (colStdBasis (eAlgMatrix R n)).ne_zero ⟨0, by omega⟩
    (φ.injective (himg.trans (map_zero φ).symm))⟩

/-- Over any integral domain, the canonical algebra `matIAlg R n iRoot` is independent (up to
`R`-algebra isomorphism) of the choice of root `iRoot` of `X² + 1 = 0`. -/
theorem matIAlg_equiv_of_sq_eq_neg_one {R : Type*} [CommRing R] [IsDomain R] (n : ℕ)
    {i₁ i₂ : R} (hi₁ : i₁ ^ 2 = -1) (hi₂ : i₂ ^ 2 = -1) :
    Nonempty (matIAlg R n i₁ ≃ₙₐ[R] matIAlg R n i₂) := by
  have hfac : (i₁ - i₂) * (i₁ + i₂) = 0 := by linear_combination hi₁ - hi₂
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · rw [sub_eq_zero.mp hsub]; exact ⟨NonUnitalAlgEquiv.refl R (matIAlg R n i₂)⟩
  · rw [eq_neg_of_add_eq_zero_right hadd]
    let f : matIAlg R n i₁ → matIAlg R n (-i₁) := fun x k ↦ if k.val = 1 then -x k else x k
    let g : matIAlg R n (-i₁) → matIAlg R n i₁ := fun x k ↦ if k.val = 1 then -x k else x k
    refine ⟨{
      toFun := f, invFun := g
      left_inv := fun x ↦ funext fun k ↦ by dsimp [f, g]; split_ifs <;> simp
      right_inv := fun x ↦ funext fun k ↦ by dsimp [f, g]; split_ifs <;> simp
      map_smul' := fun r x ↦ funext fun k ↦ by
        rw [colOfMatrix_smul_apply]; dsimp [f]; split_ifs <;> ring
      map_add' := fun x y ↦ funext fun k ↦ by
        rw [colOfMatrix_add_apply]; dsimp [f]; split_ifs <;> ring
      map_mul' := fun x y ↦ funext fun k ↦ by
        have hsq_eq (j : Fin n) : f x j * f y j = x j * y j := by dsimp [f]; split_ifs <;> ring
        rw [colOfMatrix_mul_apply]; change (if k.val = 1 then -((x * y) k) else (x * y) k) = _
        rw [colOfMatrix_mul_apply]; simp only [hsq_eq, iAlgMatrix_apply]
        by_cases hk0 : k.val = 0
        · simp [hk0]
        · by_cases hk1 : k.val = 1
          · simp [hk1, ← Finset.mul_sum]
          · simp [hk0, hk1] }⟩

end RankOneClassification

end Papers.arxiv_2303_00862
