module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Lucas Callo, George Chen, Yasiru
   Jayasooriya, Leo Li, Jingni Liao, William Liu, Michael Sun, Haibing Wang, "Eigenvalue-less
   matrices from SL$_3(\mathbb{F}_7)$ to PSL$_3(\mathbb{F}_7)$", arXiv:2303.14393 (v1),
   https://arxiv.org/abs/2303.14393. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Papers.arxiv_2303_14393.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Group Sizes of `GL`, `SL`, and `PSL` over `ZMod 7`

This module formalizes the group-order calculations and simplicity of `PSL(3, ZMod 7)` from
arXiv:2303.14393v1, following both the column-counting / determinant-scaling proofs and the
orbit-stabilizer proofs on the standard basis vector `e₁`, all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2303.14393».exists_SL_first_col`: any nonzero vector in `Fin n → ZMod 7`
  (`2 ≤ n`) occurs as the first column of some matrix in `SL(n, ZMod 7)`.
- `Papers.«arxiv-2303.14393».natCard_GL2F7` and `natCard_GL2F7_val`:
  `|GL(2, ZMod 7)| = (7^2 - 1)(7^2 - 7) = 2016`.
- `Papers.«arxiv-2303.14393».natCard_GL3F7`:
  `|GL(3, ZMod 7)| = (7^3 - 1)(7^3 - 7)(7^3 - 7^2)`.
- `Papers.«arxiv-2303.14393».six_mul_natCard_SL_eq_natCard_GL` and
  `natCard_SL_eq_natCard_GL_div_six`: `6 * |SL(n, ZMod 7)| = |GL(n, ZMod 7)|` for `2 ≤ n`.
- `Papers.«arxiv-2303.14393».natCard_SL2F7` and `natCard_SL2F7_via_orbitStabilizer`:
  `|SL(2, ZMod 7)| = (7^2 - 1) * 7`.
- `Papers.«arxiv-2303.14393».natCard_SL3F7`, `natCard_SL3F7_formula`, and
  `natCard_SL3F7_via_orbitStabilizer`:
  `|SL(3, ZMod 7)| = ((7^3 - 1)(7^3 - 7)(7^3 - 7^2)) / 6 = 2^5 * 3^3 * 7^3 * 19`.
- `Papers.«arxiv-2303.14393».natCard_PSL3F7` and `isSimpleGroup_PSL3F7`:
  `PSL(3, ZMod 7)` is a simple group of order `2^5 * 3^2 * 7^3 * 19`.

## Source correspondence

- `main.tex` (arXiv:2303.14393v1), Introduction (lines 131–155),
  Section 7.1 (lines 890–996), and Section 8 (lines 3039–3066).
-/

public section

namespace Papers.arxiv_2303_14393

open Matrix
open scoped MatrixGroups

/-! ### Prescribed first column in `SL(n, ZMod 7)` -/

/-- Every nonzero vector in `Fin n → ZMod 7` (`2 ≤ n`) appears as the first column of a matrix in
`SL(n, ZMod 7)`. -/
theorem exists_SL_first_col {n : ℕ} [NeZero n] (hn : 2 ≤ n) (v : Fin n → ZMod 7) (hv : v ≠ 0) :
    ∃ M : SL(n, ZMod 7), (fun i ↦ M.1 i 0) = v := by
  classical
  let i0 : Fin n := 0
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have hval := congrArg Fin.val h
    simp [i0, i1] at hval
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  let σ : Equiv.Perm (Fin n) := Equiv.swap i0 k
  let L : Matrix (Fin n) (Fin n) (ZMod 7) :=
    Matrix.of fun i j ↦ if j = i0 then v (σ i) else if i = j then 1 else 0
  have hL_lt : L.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    have hj0 : j ≠ i0 := by
      intro h
      have hlt : i.val < i0.val := h ▸ hij'
      exact Nat.not_lt_zero i.val hlt
    have hij_ne : i ≠ j := ne_of_lt hij'
    simp [L, hj0, hij_ne]
  have hL_det : L.det = v k := by
    rw [Matrix.det_of_isLowerTriangular L hL_lt, Finset.prod_eq_single i0]
    · simp [L, σ]
    · intro i _ hi
      simp [L, hi]
    · intro hi0
      exact absurd (Finset.mem_univ i0) hi0
  have hL_det_ne : L.det ≠ 0 := by rwa [hL_det]
  let A : Matrix (Fin n) (Fin n) (ZMod 7) := L.submatrix σ id
  have hA_det_ne : A.det ≠ 0 := by
    rw [show A = L.submatrix σ id from rfl, Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, hL_det_ne]
  have hA_col : ∀ i, A i i0 = v i := fun i ↦ by simp [A, L, σ]
  let M₀ : Matrix (Fin n) (Fin n) (ZMod 7) := A.updateCol i1 ((A.det)⁻¹ • fun i ↦ A i i1)
  have hM₀_det : M₀.det = 1 := by
    rw [show M₀ = A.updateCol i1 ((A.det)⁻¹ • fun i ↦ A i i1) from rfl]
    rw [Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
    exact inv_mul_cancel₀ hA_det_ne
  refine ⟨⟨M₀, hM₀_det⟩, ?_⟩
  funext i
  change M₀ i i0 = v i
  simp [M₀, Matrix.updateCol_ne hi01, hA_col]

/-! ### Column-counting proofs for `|GL (Fin 2) (ZMod 7)|` and `|GL (Fin 3) (ZMod 7)|` -/

/-- The span of a single nonzero vector in `Fin n → ZMod 7` has cardinality `7`. -/
private lemma natCard_span_singleton_ne_zero {n : ℕ} {v : Fin n → ZMod 7} (hv : v ≠ 0) :
    Nat.card (Submodule.span (ZMod 7) ({v} : Set (Fin n → ZMod 7))) = 7 := by
  let e : ZMod 7 ≃ Submodule.span (ZMod 7) ({v} : Set (Fin n → ZMod 7)) :=
    { toFun := fun c ↦ ⟨c • v, Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
      invFun := fun w ↦ (Submodule.mem_span_singleton.mp w.2).choose
      left_inv := fun c ↦ by
        have hmem : c • v ∈ Submodule.span (ZMod 7) ({v} : Set (Fin n → ZMod 7)) :=
          Submodule.smul_mem _ c (Submodule.subset_span rfl)
        have hc := ((Submodule.mem_span_singleton (R := ZMod 7)).mp hmem).choose_spec
        exact smul_left_injective (ZMod 7) hv hc
      right_inv := fun w ↦ Subtype.ext (Submodule.mem_span_singleton.mp w.2).choose_spec }
  rw [← Nat.card_congr e]
  exact Nat.card_zmod 7

/-- The complement of the span of a nonzero vector in `Fin n → ZMod 7` has `7 ^ n - 7`
elements. -/
private lemma natCard_compl_span_singleton {n : ℕ} {v : Fin n → ZMod 7} (hv : v ≠ 0) :
    Nat.card { w : Fin n → ZMod 7 // w ∉ Submodule.span (ZMod 7) ({v} : Set (Fin n → ZMod 7)) } =
      7 ^ n - 7 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have htot : Fintype.card (Fin n → ZMod 7) = 7 ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  have hS : Fintype.card { w : Fin n → ZMod 7 //
      w ∈ Submodule.span (ZMod 7) ({v} : Set (Fin n → ZMod 7)) } = 7 := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_span_singleton_ne_zero hv
  rw [htot, hS]

/-- The span of two linearly independent vectors in `Fin n → ZMod 7` has cardinality `7 ^ 2`. -/
private lemma natCard_span_pair_linearIndependent {n : ℕ} {v₁ v₂ : Fin n → ZMod 7}
    (h : LinearIndependent (ZMod 7) ![v₁, v₂]) :
    Nat.card (Submodule.span (ZMod 7) ({v₁, v₂} : Set (Fin n → ZMod 7))) = 7 ^ 2 := by
  have hmem : ∀ w, w ∈ Submodule.span (ZMod 7) ({v₁, v₂} : Set (Fin n → ZMod 7)) ↔
      ∃ c d : ZMod 7, c • v₁ + d • v₂ = w := by
    intro w
    rw [Submodule.mem_span_pair]
  have hinj : Function.Injective (fun p : ZMod 7 × ZMod 7 ↦ p.1 • v₁ + p.2 • v₂) := by
    intro ⟨c₁, d₁⟩ ⟨c₂, d₂⟩ hEq
    dsimp only at hEq
    have hlin : (c₁ - c₂) • v₁ + (d₁ - d₂) • v₂ = 0 := by
      rw [sub_smul, sub_smul]
      rw [show (c₁ • v₁ - c₂ • v₁) + (d₁ • v₂ - d₂ • v₂) =
          (c₁ • v₁ + d₁ • v₂) - (c₂ • v₁ + d₂ • v₂) by abel, hEq, sub_self]
    have hsum : ∑ i : Fin 2, (![c₁ - c₂, d₁ - d₂] i) • (![v₁, v₂] i) = 0 := by
      simpa [Fin.sum_univ_two] using hlin
    have hzero := (Fintype.linearIndependent_iff.mp h) ![c₁ - c₂, d₁ - d₂] hsum
    have hc : c₁ = c₂ := sub_eq_zero.mp (hzero 0)
    have hd : d₁ = d₂ := sub_eq_zero.mp (hzero 1)
    exact Prod.ext hc hd
  let e : (ZMod 7 × ZMod 7) ≃ Submodule.span (ZMod 7) ({v₁, v₂} : Set (Fin n → ZMod 7)) :=
    { toFun := fun p ↦ ⟨p.1 • v₁ + p.2 • v₂, (hmem _).mpr ⟨p.1, p.2, rfl⟩⟩
      invFun := fun w ↦
        ((hmem w.1).mp w.2 |>.choose, ((hmem w.1).mp w.2).choose_spec.choose)
      left_inv := fun p ↦ by
        apply hinj
        exact ((hmem _).mp ((hmem _).mpr ⟨p.1, p.2, rfl⟩)).choose_spec.choose_spec
      right_inv := fun w ↦
        Subtype.ext ((hmem w.1).mp w.2).choose_spec.choose_spec }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_zmod]
  norm_num

/-- The complement of the span of two linearly independent vectors in `Fin n → ZMod 7` has
`7 ^ n - 7 ^ 2` elements. -/
private lemma natCard_compl_span_pair {n : ℕ} {v₁ v₂ : Fin n → ZMod 7}
    (h : LinearIndependent (ZMod 7) ![v₁, v₂]) :
    Nat.card { w : Fin n → ZMod 7 //
        w ∉ Submodule.span (ZMod 7) ({v₁, v₂} : Set (Fin n → ZMod 7)) } = 7 ^ n - 7 ^ 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have htot : Fintype.card (Fin n → ZMod 7) = 7 ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  have hS : Fintype.card { w : Fin n → ZMod 7 //
      w ∈ Submodule.span (ZMod 7) ({v₁, v₂} : Set (Fin n → ZMod 7)) } = 7 ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_span_pair_linearIndependent h
  rw [htot, hS]

/-- Two vectors in `Fin n → ZMod 7` are linearly independent iff the first is nonzero and the
second does not lie in its span. -/
private lemma linearIndependent_pair_iff {n : ℕ} (v₁ v₂ : Fin n → ZMod 7) :
    LinearIndependent (ZMod 7) ![v₁, v₂] ↔
      v₁ ≠ 0 ∧ v₂ ∉ Submodule.span (ZMod 7) ({v₁} : Set (Fin n → ZMod 7)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro h0
      have hne := h.ne_zero (0 : Fin 2)
      exact hne h0
    · intro hmem
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have hsum : ∑ i : Fin 2, (![c, -1] i) • (![v₁, v₂] i) = 0 := by
        simp [Fin.sum_univ_two, hc]
      have h1 := (Fintype.linearIndependent_iff.mp h) ![c, -1] hsum 1
      exact (by decide : (-1 : ZMod 7) ≠ 0) h1
  · rintro ⟨hv₁, hv₂⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • v₁ + g 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra hne
      apply hv₂
      rw [Submodule.mem_span_singleton]
      refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
      have hmul : g 1 • v₂ = -(g 0 • v₁) := eq_neg_of_add_eq_zero_right hsum
      calc
        (-(g 1)⁻¹ * g 0) • v₁ = (g 1)⁻¹ • (-(g 0 • v₁)) := by
          rw [neg_mul, neg_smul, mul_smul, smul_neg]
        _ = (g 1)⁻¹ • (g 1 • v₂) := by rw [hmul]
        _ = v₂ := inv_smul_smul₀ hne v₂
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hv₁
    intro i
    fin_cases i
    · exact hg0
    · exact hg1

/-- Three vectors in `Fin n → ZMod 7` are linearly independent iff the first two are linearly
independent and the third does not lie in their span. -/
private lemma linearIndependent_triple_iff {n : ℕ} (v₁ v₂ v₃ : Fin n → ZMod 7) :
    LinearIndependent (ZMod 7) ![v₁, v₂, v₃] ↔
      LinearIndependent (ZMod 7) ![v₁, v₂] ∧
        v₃ ∉ Submodule.span (ZMod 7) ({v₁, v₂} : Set (Fin n → ZMod 7)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : ∑ i : Fin 3, (![g 0, g 1, 0] i) • (![v₁, v₂, v₃] i) = 0 := by
        simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hg
      have hzero := (Fintype.linearIndependent_iff.mp h) ![g 0, g 1, 0] hsum
      intro i
      fin_cases i
      · exact hzero 0
      · exact hzero 1
    · intro hmem
      rcases Submodule.mem_span_pair.mp hmem with ⟨c, d, hcd⟩
      have hsum : ∑ i : Fin 3, (![c, d, -1] i) • (![v₁, v₂, v₃] i) = 0 := by
        simp [Fin.sum_univ_three, hcd]
      have h2 := (Fintype.linearIndependent_iff.mp h) ![c, d, -1] hsum 2
      exact (by decide : (-1 : ZMod 7) ≠ 0) h2
  · rintro ⟨h12, hv₃⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • v₁ + g 1 • v₂ + g 2 • v₃ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    have hg2 : g 2 = 0 := by
      by_contra hne
      apply hv₃
      rw [Submodule.mem_span_pair]
      refine ⟨-(g 2)⁻¹ * g 0, -(g 2)⁻¹ * g 1, ?_⟩
      have hmul : g 2 • v₃ = -(g 0 • v₁ + g 1 • v₂) := eq_neg_of_add_eq_zero_right hsum
      calc
        (-(g 2)⁻¹ * g 0) • v₁ + (-(g 2)⁻¹ * g 1) • v₂
            = (g 2)⁻¹ • (-(g 0 • v₁ + g 1 • v₂)) := by
              simp only [neg_mul, mul_smul, neg_smul, smul_neg, smul_add]
              abel
        _ = (g 2)⁻¹ • (g 2 • v₃) := by rw [hmul]
        _ = v₃ := inv_smul_smul₀ hne v₃
    have h12sum : ∑ i : Fin 2, (![g 0, g 1] i) • (![v₁, v₂] i) = 0 := by
      rw [hg2, zero_smul, add_zero] at hsum
      simpa [Fin.sum_univ_two] using hsum
    have h01 := (Fintype.linearIndependent_iff.mp h12) ![g 0, g 1] h12sum
    intro i
    fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hg2

/-- Number of linearly independent ordered pairs in `Fin n → ZMod 7`. -/
private lemma natCard_linearIndependent_pairs (n : ℕ) :
    Nat.card { p : (Fin n → ZMod 7) × (Fin n → ZMod 7) //
      LinearIndependent (ZMod 7) ![p.1, p.2] } = (7 ^ n - 1) * (7 ^ n - 7) := by
  classical
  let e : { p : (Fin n → ZMod 7) × (Fin n → ZMod 7) // LinearIndependent (ZMod 7) ![p.1, p.2] } ≃
      Σ v₁ : { v : Fin n → ZMod 7 // v ≠ 0 },
        { v₂ : Fin n → ZMod 7 // v₂ ∉ Submodule.span (ZMod 7) ({v₁.1} : Set (Fin n → ZMod 7)) } :=
    { toFun := fun ⟨⟨v₁, v₂⟩, h⟩ ↦
        ⟨⟨v₁, ((linearIndependent_pair_iff v₁ v₂).mp h).1⟩,
          ⟨v₂, ((linearIndependent_pair_iff v₁ v₂).mp h).2⟩⟩
      invFun := fun ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ ↦
        ⟨(v₁, v₂), (linearIndependent_pair_iff v₁ v₂).mpr ⟨hv₁, hv₂⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfiber : ∀ v₁ : { v : Fin n → ZMod 7 // v ≠ 0 },
      Fintype.card { v₂ : Fin n → ZMod 7 //
        v₂ ∉ Submodule.span (ZMod 7) ({v₁.1} : Set (Fin n → ZMod 7)) } = 7 ^ n - 7 := by
    intro v₁
    rw [← Nat.card_eq_fintype_card]
    exact natCard_compl_span_singleton v₁.2
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hbase : Fintype.card { v : Fin n → ZMod 7 // v ≠ 0 } = 7 ^ n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp [Fintype.card_pi, ZMod.card]
  rw [hbase]

/-- The order of `GL (Fin 2) (ZMod 7)` is `(7 ^ 2 - 1) * (7 ^ 2 - 7)`. -/
theorem natCard_GL2F7 : Nat.card (GL (Fin 2) (ZMod 7)) = (7 ^ 2 - 1) * (7 ^ 2 - 7) := by
  let ePair : { s : Fin 2 → Fin 2 → ZMod 7 // LinearIndependent (ZMod 7) s } ≃
      { p : (Fin 2 → ZMod 7) × (Fin 2 → ZMod 7) // LinearIndependent (ZMod 7) ![p.1, p.2] } :=
    { toFun := fun ⟨s, hs⟩ ↦
        ⟨(s 0, s 1), by
          have hs' : ![s 0, s 1] = s := by
            funext i; fin_cases i <;> rfl
          rwa [hs']⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨![p.1, p.2], hp⟩
      left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by funext i; fin_cases i <;> rfl)
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr ((Matrix.equiv_GL_linearindependent 2).trans ePair)]
  exact natCard_linearIndependent_pairs 2

/-- Numerical value of the order of `GL (Fin 2) (ZMod 7)`. -/
theorem natCard_GL2F7_val : Nat.card (GL (Fin 2) (ZMod 7)) = 2016 := by
  rw [natCard_GL2F7]
  norm_num

/-- The order of `GL (Fin 3) (ZMod 7)` is `(7 ^ 3 - 1) * (7 ^ 3 - 7) * (7 ^ 3 - 7 ^ 2)`. -/
theorem natCard_GL3F7 :
    Nat.card (GL (Fin 3) (ZMod 7)) = (7 ^ 3 - 1) * (7 ^ 3 - 7) * (7 ^ 3 - 7 ^ 2) := by
  classical
  let eTriple : { s : Fin 3 → Fin 3 → ZMod 7 // LinearIndependent (ZMod 7) s } ≃
      Σ p : { p : (Fin 3 → ZMod 7) × (Fin 3 → ZMod 7) // LinearIndependent (ZMod 7) ![p.1, p.2] },
        { v₃ : Fin 3 → ZMod 7 //
          v₃ ∉ Submodule.span (ZMod 7) ({p.1.1, p.1.2} : Set (Fin 3 → ZMod 7)) } :=
    { toFun := fun ⟨s, hs⟩ ↦
        have hs' : ![s 0, s 1, s 2] = s := by funext i; fin_cases i <;> rfl
        have h3 := (linearIndependent_triple_iff (s 0) (s 1) (s 2)).mp (hs'.symm ▸ hs)
        ⟨⟨(s 0, s 1), h3.1⟩, ⟨s 2, h3.2⟩⟩
      invFun := fun ⟨⟨⟨v₁, v₂⟩, h12⟩, ⟨v₃, hv₃⟩⟩ ↦
        ⟨![v₁, v₂, v₃], (linearIndependent_triple_iff v₁ v₂ v₃).mpr ⟨h12, hv₃⟩⟩
      left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by funext i; fin_cases i <;> rfl)
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr ((Matrix.equiv_GL_linearindependent 3).trans eTriple),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfiber : ∀ p : { p : (Fin 3 → ZMod 7) × (Fin 3 → ZMod 7) //
        LinearIndependent (ZMod 7) ![p.1, p.2] },
      Fintype.card { v₃ : Fin 3 → ZMod 7 //
        v₃ ∉ Submodule.span (ZMod 7) ({p.1.1, p.1.2} : Set (Fin 3 → ZMod 7)) } =
          7 ^ 3 - 7 ^ 2 := by
    intro p
    rw [← Nat.card_eq_fintype_card]
    exact natCard_compl_span_pair p.2
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [natCard_linearIndependent_pairs 3]

/-! ### Relating `|SL(n, ZMod 7)|` to `|GL (Fin n) (ZMod 7)|` -/

/-- The diagonal matrix scaling the first column by a unit `u ∈ (ZMod 7)ˣ`. -/
private def diagFirstCol {n : ℕ} (hn : 2 ≤ n) (u : (ZMod 7)ˣ) : GL (Fin n) (ZMod 7) :=
  let D (w : (ZMod 7)ˣ) : Matrix (Fin n) (Fin n) (ZMod 7) :=
    Matrix.diagonal (Function.update (1 : Fin n → ZMod 7) ⟨0, by omega⟩ (w : ZMod 7))
  ⟨D u, D u⁻¹,
    by
      simp only [D, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      funext i
      simp only [Function.update_apply, Pi.one_apply]
      split_ifs
      · rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      · exact one_mul 1,
    by
      simp only [D, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      funext i
      simp only [Function.update_apply, Pi.one_apply]
      split_ifs
      · rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      · exact one_mul 1⟩

private lemma det_diagFirstCol {n : ℕ} (hn : 2 ≤ n) (u : (ZMod 7)ˣ) :
    Matrix.GeneralLinearGroup.det (diagFirstCol hn u) = u := by
  ext
  change (Matrix.diagonal (Function.update (1 : Fin n → ZMod 7) ⟨0, by omega⟩
    (u : ZMod 7))).det = (u : ZMod 7)
  rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp

private lemma diagFirstCol_mul {n : ℕ} (hn : 2 ≤ n) (u v : (ZMod 7)ˣ) :
    diagFirstCol hn u * diagFirstCol hn v = diagFirstCol hn (u * v) := by
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_mul]
  dsimp [diagFirstCol]
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp
    · simp [hi]
  · rfl

private lemma diagFirstCol_one {n : ℕ} (hn : 2 ≤ n) : diagFirstCol hn 1 = 1 := by
  ext i j
  rw [Matrix.GeneralLinearGroup.coe_one]
  dsimp [diagFirstCol]
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · subst h
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp
    · rw [Function.update_of_ne hi]; simp
  · rfl

/-- Partitioning `GL (Fin n) (ZMod 7)` into `6`-element classes by scaling the first column by
`u ∈ (ZMod 7)ˣ` gives a bijection `SL(n, ZMod 7) × (ZMod 7)ˣ ≃ GL (Fin n) (ZMod 7)`. -/
private def equiv_SL_prod_units_GL {n : ℕ} (hn : 2 ≤ n) :
    SL(n, ZMod 7) × (ZMod 7)ˣ ≃ GL (Fin n) (ZMod 7) where
  toFun p := (p.1 : GL (Fin n) (ZMod 7)) * diagFirstCol hn p.2
  invFun M :=
    (⟨((M * diagFirstCol hn (Matrix.GeneralLinearGroup.det M)⁻¹ : GL (Fin n) (ZMod 7)) :
        Matrix (Fin n) (Fin n) (ZMod 7)), by
      have hdet : Matrix.GeneralLinearGroup.det
          (M * diagFirstCol hn (Matrix.GeneralLinearGroup.det M)⁻¹) = 1 := by
        rw [map_mul, det_diagFirstCol, mul_inv_cancel]
      exact congrArg Units.val hdet⟩,
      Matrix.GeneralLinearGroup.det M)
  left_inv := fun ⟨A, u⟩ ↦ by
    have hdet :
        Matrix.GeneralLinearGroup.det ((A : GL (Fin n) (ZMod 7)) * diagFirstCol hn u) = u := by
      rw [map_mul, Matrix.SpecialLinearGroup.coeToGL_det, det_diagFirstCol, one_mul]
    ext
    · simp only [hdet, mul_assoc, diagFirstCol_mul, mul_inv_cancel, diagFirstCol_one, mul_one]
      rfl
    · exact congrArg Units.val hdet
  right_inv := fun M ↦ by
    apply Units.ext
    have hmul : M * diagFirstCol hn (Matrix.GeneralLinearGroup.det M)⁻¹ *
        diagFirstCol hn (Matrix.GeneralLinearGroup.det M) = M := by
      rw [mul_assoc, diagFirstCol_mul, inv_mul_cancel, diagFirstCol_one, mul_one]
    have hmat : ((M * diagFirstCol hn (Matrix.GeneralLinearGroup.det M)⁻¹ :
          GL (Fin n) (ZMod 7)) : Matrix (Fin n) (Fin n) (ZMod 7)) *
        (diagFirstCol hn (Matrix.GeneralLinearGroup.det M) :
          Matrix (Fin n) (Fin n) (ZMod 7)) = (M : Matrix (Fin n) (Fin n) (ZMod 7)) :=
      congrArg Units.val hmul
    rw [Matrix.GeneralLinearGroup.coe_mul]
    exact hmat

/-- For `2 ≤ n`, `6 * |SL(n, ZMod 7)| = |GL (Fin n) (ZMod 7)|`. -/
theorem six_mul_natCard_SL_eq_natCard_GL {n : ℕ} (hn : 2 ≤ n) :
    6 * Nat.card SL(n, ZMod 7) = Nat.card (GL (Fin n) (ZMod 7)) := by
  rw [← Nat.card_congr (equiv_SL_prod_units_GL hn), Nat.card_prod, mul_comm]
  have hu : Nat.card (ZMod 7)ˣ = 6 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  rw [hu]

/-- For `2 ≤ n`, `|SL(n, ZMod 7)| = |GL (Fin n) (ZMod 7)| / 6`. -/
theorem natCard_SL_eq_natCard_GL_div_six {n : ℕ} (hn : 2 ≤ n) :
    Nat.card SL(n, ZMod 7) = Nat.card (GL (Fin n) (ZMod 7)) / 6 := by
  rw [← six_mul_natCard_SL_eq_natCard_GL hn]
  omega

/-! ### Size of `SL(2, ZMod 7)` (direct and orbit-stabilizer proofs) -/

/-- The order of `SL(2, ZMod 7)` is `(7 ^ 2 - 1) * 7`. -/
theorem natCard_SL2F7 : Nat.card SL(2, ZMod 7) = (7 ^ 2 - 1) * 7 := by
  rw [natCard_SL_eq_natCard_GL_div_six (by omega), natCard_GL2F7]
  norm_num

/-- Under left multiplication by `SL(2, ZMod 7)`, the orbit of `![1, 0]` is the set of all nonzero
vectors in `Fin 2 → ZMod 7`. -/
theorem orbit_e1_SL2 :
    MulAction.orbit SL(2, ZMod 7) (![1, 0] : Fin 2 → ZMod 7) = { v | v ≠ 0 } := by
  ext v
  simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨M, rfl⟩ h0
    have hsmul : M • (![1, 0] : Fin 2 → ZMod 7) = M.1 *ᵥ ![1, 0] := rfl
    have he1 : (![1, 0] : Fin 2 → ZMod 7) ≠ 0 := by
      intro h; exact (by decide : (1 : ZMod 7) ≠ 0) (congrFun h 0)
    have hinv : M⁻¹ • (M • (![1, 0] : Fin 2 → ZMod 7)) = ![1, 0] := inv_smul_smul M _
    rw [h0, smul_zero] at hinv
    exact he1 hinv.symm
  · intro hv
    obtain ⟨M, hM⟩ := exists_SL_first_col (by omega) v hv
    refine ⟨M, ?_⟩
    funext i
    change (M.1 *ᵥ ![1, 0]) i = v i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← congrFun hM i]

/-- The orbit of `![1, 0]` under `SL(2, ZMod 7)` has cardinality `7 ^ 2 - 1`. -/
theorem natCard_orbit_e1_SL2 :
    Nat.card (MulAction.orbit SL(2, ZMod 7) (![1, 0] : Fin 2 → ZMod 7)) = 7 ^ 2 - 1 := by
  classical
  rw [orbit_e1_SL2, Nat.card_eq_fintype_card]
  change Fintype.card { v : Fin 2 → ZMod 7 // v ≠ 0 } = 7 ^ 2 - 1
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp [Fintype.card_pi, ZMod.card]

/-- The stabilizer of `![1, 0]` in `SL(2, ZMod 7)` has cardinality `7`. -/
theorem natCard_stabilizer_e1_SL2 :
    Nat.card (MulAction.stabilizer SL(2, ZMod 7) (![1, 0] : Fin 2 → ZMod 7)) = 7 := by
  let e : ZMod 7 ≃ MulAction.stabilizer SL(2, ZMod 7) (![1, 0] : Fin 2 → ZMod 7) :=
    { toFun := fun j ↦
        ⟨⟨!![1, j; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩, by
          change (!![1, j; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) *ᵥ ![1, 0] = ![1, 0]
          funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
      invFun := fun M ↦ M.1.1 0 1
      left_inv := fun j ↦ by simp
      right_inv := fun ⟨M, hM⟩ ↦ by
        have hcol : M.1 *ᵥ ![1, 0] = ![1, 0] := hM
        have h00 : M.1 0 0 = 1 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hcol 0
        have h10 : M.1 1 0 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hcol 1
        have hdet : M.1.det = 1 := M.2
        rw [Matrix.det_fin_two, h00, h10] at hdet
        have h11 : M.1 1 1 = 1 := by simpa using hdet
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h00, h10, h11] }
  rw [← Nat.card_congr e]
  exact Nat.card_zmod 7

/-- Orbit-stabilizer proof of `|SL(2, ZMod 7)| = (7 ^ 2 - 1) * 7`. -/
theorem natCard_SL2F7_via_orbitStabilizer : Nat.card SL(2, ZMod 7) = (7 ^ 2 - 1) * 7 := by
  classical
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    SL(2, ZMod 7) (![1, 0] : Fin 2 → ZMod 7)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    natCard_orbit_e1_SL2, natCard_stabilizer_e1_SL2] at hos
  exact hos.symm

/-! ### Size of `SL(3, ZMod 7)` (direct and orbit-stabilizer proofs) -/

/-- The order of `SL(3, ZMod 7)` in terms of `|GL (Fin 3) (ZMod 7)| / 6`. -/
theorem natCard_SL3F7_formula :
    Nat.card SL(3, ZMod 7) = ((7 ^ 3 - 1) * (7 ^ 3 - 7) * (7 ^ 3 - 7 ^ 2)) / 6 := by
  rw [natCard_SL_eq_natCard_GL_div_six (by omega), natCard_GL3F7]

/-- Prime factorization of the order of `SL(3, ZMod 7)`. -/
theorem natCard_SL3F7 : Nat.card SL(3, ZMod 7) = 2 ^ 5 * 3 ^ 3 * 7 ^ 3 * 19 := by
  rw [natCard_SL3F7_formula]
  norm_num

/-- Under left multiplication by `SL(3, ZMod 7)`, the orbit of `![1, 0, 0]` is the set of all
nonzero vectors in `Fin 3 → ZMod 7`. -/
theorem orbit_e1_SL3 :
    MulAction.orbit SL(3, ZMod 7) (![1, 0, 0] : Fin 3 → ZMod 7) = { v | v ≠ 0 } := by
  ext v
  simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨M, rfl⟩ h0
    have he1 : (![1, 0, 0] : Fin 3 → ZMod 7) ≠ 0 := by
      intro h; exact (by decide : (1 : ZMod 7) ≠ 0) (congrFun h 0)
    have hinv : M⁻¹ • (M • (![1, 0, 0] : Fin 3 → ZMod 7)) = ![1, 0, 0] := inv_smul_smul M _
    rw [h0, smul_zero] at hinv
    exact he1 hinv.symm
  · intro hv
    obtain ⟨M, hM⟩ := exists_SL_first_col (by omega) v hv
    refine ⟨M, ?_⟩
    funext i
    change (M.1 *ᵥ ![1, 0, 0]) i = v i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ← congrFun hM i]

/-- The orbit of `![1, 0, 0]` under `SL(3, ZMod 7)` has cardinality `7 ^ 3 - 1`. -/
theorem natCard_orbit_e1_SL3 :
    Nat.card (MulAction.orbit SL(3, ZMod 7) (![1, 0, 0] : Fin 3 → ZMod 7)) = 7 ^ 3 - 1 := by
  classical
  rw [orbit_e1_SL3, Nat.card_eq_fintype_card]
  change Fintype.card { v : Fin 3 → ZMod 7 // v ≠ 0 } = 7 ^ 3 - 1
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp [Fintype.card_pi, ZMod.card]

/-- The stabilizer of `![1, 0, 0]` in `SL(3, ZMod 7)` has cardinality `7 ^ 3 * (7 ^ 2 - 1)`. -/
theorem natCard_stabilizer_e1_SL3 :
    Nat.card (MulAction.stabilizer SL(3, ZMod 7) (![1, 0, 0] : Fin 3 → ZMod 7)) =
      7 ^ 3 * (7 ^ 2 - 1) := by
  let e : (ZMod 7 × ZMod 7) × SL(2, ZMod 7) ≃
      MulAction.stabilizer SL(3, ZMod 7) (![1, 0, 0] : Fin 3 → ZMod 7) :=
    { toFun := fun ⟨⟨b, c⟩, N⟩ ↦
        ⟨⟨mat3 1 b c 0 (N.1 0 0) (N.1 0 1) 0 (N.1 1 0) (N.1 1 1), by
          rw [det_mat3]
          have hN : N.1 0 0 * N.1 1 1 - N.1 0 1 * N.1 1 0 = 1 := by
            rw [← Matrix.det_fin_two N.1]
            exact N.2
          linear_combination hN⟩, by
          change (mat3 1 b c 0 (N.1 0 0) (N.1 0 1) 0 (N.1 1 0) (N.1 1 1)) *ᵥ ![1, 0, 0] =
            ![1, 0, 0]
          funext i
          fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
      invFun := fun ⟨M, hM⟩ ↦
        have hcol : M.1 *ᵥ ![1, 0, 0] = ![1, 0, 0] := hM
        have h00 : M.1 0 0 = 1 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hcol 0
        have h10 : M.1 1 0 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hcol 1
        have h20 : M.1 2 0 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hcol 2
        have hdet : M.1 1 1 * M.1 2 2 - M.1 1 2 * M.1 2 1 = 1 := by
          have h := M.2
          rw [Matrix.det_fin_three, h00, h10, h20] at h
          linear_combination h
        ((M.1 0 1, M.1 0 2),
          ⟨!![M.1 1 1, M.1 1 2; M.1 2 1, M.1 2 2], by rwa [Matrix.det_fin_two_of]⟩)
      left_inv := fun ⟨⟨b, c⟩, N⟩ ↦ by
        refine Prod.ext (Prod.ext (by simp) (by simp)) ?_
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      right_inv := fun ⟨M, hM⟩ ↦ by
        have hcol : M.1 *ᵥ ![1, 0, 0] = ![1, 0, 0] := hM
        have h00 : M.1 0 0 = 1 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hcol 0
        have h10 : M.1 1 0 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hcol 1
        have h20 : M.1 2 0 = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hcol 2
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h00, h10, h20] }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod, natCard_SL2F7]
  ring

/-- Orbit-stabilizer proof of `|SL(3, ZMod 7)| = 7 ^ 3 * (7 ^ 2 - 1) * (7 ^ 3 - 1)`. -/
theorem natCard_SL3F7_via_orbitStabilizer :
    Nat.card SL(3, ZMod 7) = 7 ^ 3 * (7 ^ 2 - 1) * (7 ^ 3 - 1) := by
  classical
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    SL(3, ZMod 7) (![1, 0, 0] : Fin 3 → ZMod 7)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    natCard_orbit_e1_SL3, natCard_stabilizer_e1_SL3] at hos
  rw [← hos, mul_comm]

/-! ### Order and simplicity of `PSL(3, ZMod 7)` -/

/-- Prime factorization of the order of `PSL(3, ZMod 7)`. -/
theorem natCard_PSL3F7 : Nat.card PSL(3, ZMod 7) = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 * 19 := by
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center SL(3, ZMod 7))
  rw [natCard_SL3F7, natCard_center_SL3] at hlag
  change 2 ^ 5 * 3 ^ 3 * 7 ^ 3 * 19 = Nat.card PSL(3, ZMod 7) * 3 at hlag
  omega

/-- `PSL(3, ZMod 7)` is a simple group. -/
theorem isSimpleGroup_PSL3F7 : IsSimpleGroup PSL(3, ZMod 7) :=
  Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_three_le_card (by simp)

end Papers.arxiv_2303_14393
