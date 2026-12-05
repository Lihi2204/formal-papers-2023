module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Tom Drescher, Tim Netzer,
   "Classifying linear matrix inequalities via abstract operator systems", arXiv:2301.11054v1,
   https://arxiv.org/abs/2301.11054, DOI: https://doi.org/10.1016/j.laa.2023.10.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11054.PsdCone
public import PaperLib.Analysis.OperatorSystem.Basic
public import PaperLib.Analysis.OperatorSystem.Defs
public import PaperLib.Analysis.OperatorSystem.MatrixIsometry

/-!
# Cheung–Li–Poon Counterexample and Affine Level-2 Sections

This module formalizes the Cheung–Li–Poon counterexample and level-2 affine sections from
Section 3.5 of Berger, Drescher, and Netzer (`arXiv:2301.11054v1`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.11054».clpMap`, `Papers.«arxiv-2301.11054».clpMap_isHermitianOrderIso`,
  `Papers.«arxiv-2301.11054».clpSystem`, `Papers.«arxiv-2301.11054».clpSectionMatrix`.
- `Papers.«arxiv-2301.11054».mem_clpSystem_two_iff`,
  `Papers.«arxiv-2301.11054».mem_psdSystem_two_iff`,
  `Papers.«arxiv-2301.11054».mem_pptSystem_two_iff`.
- `Papers.«arxiv-2301.11054».clpSystem_not_subset_union_psd_ppt`,
  `Papers.«arxiv-2301.11054».not_clpSystem_le_psdSystem`,
  `Papers.«arxiv-2301.11054».not_clpSystem_le_pptSystem`,
  `Papers.«arxiv-2301.11054».not_psdSystem_le_clpSystem`,
  `Papers.«arxiv-2301.11054».not_pptSystem_le_clpSystem`,
  `Papers.«arxiv-2301.11054».not_isEasyMatrixIsometry_clpMap`.

## Source correspondence

- `OSaNRfinal.tex:337-350` (Example 3.12, `Sections.jpg`): Cheung–Li–Poon non-easy matrix
  isometry, level-2 section inequalities, and mutual non-containment with $\mathrm{Psd}_d$ and
  $\mathrm{Psd}_d^\Gamma$.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_11054

open scoped ComplexConjugate ComplexOrder Kronecker Matrix MatrixOrder OperatorSystemOrder

open OperatorSystemOrder

/-! ### The Cheung–Li–Poon Unital $*$-Isometry $\varphi : \mathrm{Mat}_d(\mathbb{C}) \to
\mathrm{Mat}_{2d-1}(\mathbb{C})$ -/

/-- The Cheung–Li–Poon map `Mat_d(ℂ) →ₗ[ℂ] Mat_{2d-1}(ℂ)` ($d \ge 2$). -/
def clpMap (d : ℕ) (hd : 2 ≤ d) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℂ where
  toFun A := Matrix.of fun p q ↦
    if p.1 = 0 then
      if q.1 = 0 then A ⟨0, by omega⟩ ⟨0, by omega⟩
      else if hq : q.1 < d then (Real.sqrt 2 : ℂ)⁻¹ * A ⟨0, by omega⟩ ⟨q.1, hq⟩
      else (Real.sqrt 2 : ℂ)⁻¹ * A ⟨q.1 - d + 1, by omega⟩ ⟨0, by omega⟩
    else if hp : p.1 < d then
      if q.1 = 0 then (Real.sqrt 2 : ℂ)⁻¹ * A ⟨p.1, hp⟩ ⟨0, by omega⟩
      else if hq : q.1 < d then A ⟨p.1, hp⟩ ⟨q.1, hq⟩
      else 0
    else
      if q.1 = 0 then (Real.sqrt 2 : ℂ)⁻¹ * A ⟨0, by omega⟩ ⟨p.1 - d + 1, by omega⟩
      else if q.1 < d then 0
      else A ⟨q.1 - d + 1, by omega⟩ ⟨p.1 - d + 1, by omega⟩
  map_add' A B := by
    ext p q
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' c A := by
    ext p q
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [mul_left_comm]

lemma clpMap_apply {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ)
    (p q : Fin (2 * d - 1)) :
    clpMap d hd A p q =
      if p.1 = 0 then
        if q.1 = 0 then A ⟨0, by omega⟩ ⟨0, by omega⟩
        else if hq : q.1 < d then (Real.sqrt 2 : ℂ)⁻¹ * A ⟨0, by omega⟩ ⟨q.1, hq⟩
        else (Real.sqrt 2 : ℂ)⁻¹ * A ⟨q.1 - d + 1, by omega⟩ ⟨0, by omega⟩
      else if hp : p.1 < d then
        if q.1 = 0 then (Real.sqrt 2 : ℂ)⁻¹ * A ⟨p.1, hp⟩ ⟨0, by omega⟩
        else if hq : q.1 < d then A ⟨p.1, hp⟩ ⟨q.1, hq⟩
        else 0
      else
        if q.1 = 0 then (Real.sqrt 2 : ℂ)⁻¹ * A ⟨0, by omega⟩ ⟨p.1 - d + 1, by omega⟩
        else if q.1 < d then 0
        else A ⟨q.1 - d + 1, by omega⟩ ⟨p.1 - d + 1, by omega⟩ := by rfl

private def finSplitEquiv (d : ℕ) (hd : 1 ≤ d) : Unit ⊕ Fin (d - 1) ≃ Fin d where
  toFun
    | .inl () => ⟨0, hd⟩
    | .inr i => ⟨i.1 + 1, by omega⟩
  invFun p := if h : p.1 = 0 then .inl () else .inr ⟨p.1 - 1, by omega⟩
  left_inv x := by rcases x with ⟨⟩ | i <;> simp
  right_inv p := by
    ext; dsimp; split_ifs with h
    · exact h.symm
    · exact Nat.sub_add_cancel (Nat.pos_of_ne_zero h)

private def clpSplitEquiv (d : ℕ) (hd : 2 ≤ d) :
    Unit ⊕ Fin (d - 1) ⊕ Fin (d - 1) ≃ Fin (2 * d - 1) where
  toFun
    | .inl () => ⟨0, by omega⟩
    | .inr (.inl i) => ⟨i.1 + 1, by omega⟩
    | .inr (.inr i) => ⟨i.1 + d, by omega⟩
  invFun p :=
    if h0 : p.1 = 0 then .inl ()
    else if h1 : p.1 < d then .inr (.inl ⟨p.1 - 1, by omega⟩)
    else .inr (.inr ⟨p.1 - d, by omega⟩)
  left_inv x := by
    rcases x with ⟨⟩ | i | i
    · simp
    · have hi : i.1 < d - 1 := i.isLt
      dsimp; simp [show i.1 + 1 < d by omega]
    · have hd0 : d ≠ 0 := by omega
      dsimp; simp [hd0, show ¬(i.1 + d < d) by omega]
  right_inv p := by
    ext; dsimp; split_ifs with h0 h1
    · exact h0.symm
    · exact Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
    · exact Nat.sub_add_cancel (not_lt.mp h1)

private lemma clpMap_e_00 {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ) (u v : Unit) :
    clpMap d hd A (clpSplitEquiv d hd (.inl u)) (clpSplitEquiv d hd (.inl v)) =
      A ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  simp [clpMap_apply, clpSplitEquiv]

private lemma clpMap_e_01 {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ)
    (u : Unit) (b : Fin (d - 1)) :
    clpMap d hd A (clpSplitEquiv d hd (.inl u)) (clpSplitEquiv d hd (.inr (.inl b))) =
      (Real.sqrt 2 : ℂ)⁻¹ * A ⟨0, by omega⟩ ⟨b.1 + 1, by omega⟩ := by
  have hb := b.isLt
  simp [clpMap_apply, clpSplitEquiv, show b.1 + 1 < d by omega]

private lemma clpMap_e_02 {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ)
    (u : Unit) (b : Fin (d - 1)) :
    clpMap d hd A (clpSplitEquiv d hd (.inl u)) (clpSplitEquiv d hd (.inr (.inr b))) =
      (Real.sqrt 2 : ℂ)⁻¹ * A ⟨b.1 + 1, by omega⟩ ⟨0, by omega⟩ := by
  have hd0 : d ≠ 0 := by omega
  simp [clpMap_apply, clpSplitEquiv, hd0, show ¬(b.1 + d < d) by omega]

private lemma clpMap_e_10 {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ)
    (a : Fin (d - 1)) (v : Unit) :
    clpMap d hd A (clpSplitEquiv d hd (.inr (.inl a))) (clpSplitEquiv d hd (.inl v)) =
      (Real.sqrt 2 : ℂ)⁻¹ * A ⟨a.1 + 1, by omega⟩ ⟨0, by omega⟩ := by
  have ha := a.isLt
  simp [clpMap_apply, clpSplitEquiv, show a.1 + 1 < d by omega]

private lemma clpMap_e_11 {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ)
    (a b : Fin (d - 1)) :
    clpMap d hd A (clpSplitEquiv d hd (.inr (.inl a)))
        (clpSplitEquiv d hd (.inr (.inl b))) =
      A ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ := by
  have ha := a.isLt
  have hb := b.isLt
  simp [clpMap_apply, clpSplitEquiv, show a.1 + 1 < d by omega, show b.1 + 1 < d by omega]

private lemma clpMap_e_12 {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ)
    (a b : Fin (d - 1)) :
    clpMap d hd A (clpSplitEquiv d hd (.inr (.inl a)))
        (clpSplitEquiv d hd (.inr (.inr b))) = 0 := by
  have ha := a.isLt
  have hd0 : d ≠ 0 := by omega
  simp [clpMap_apply, clpSplitEquiv, show a.1 + 1 < d by omega, hd0,
    show ¬(b.1 + d < d) by omega]

private lemma clpMap_e_20 {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ)
    (a : Fin (d - 1)) (v : Unit) :
    clpMap d hd A (clpSplitEquiv d hd (.inr (.inr a))) (clpSplitEquiv d hd (.inl v)) =
      (Real.sqrt 2 : ℂ)⁻¹ * A ⟨0, by omega⟩ ⟨a.1 + 1, by omega⟩ := by
  have hd0 : d ≠ 0 := by omega
  simp [clpMap_apply, clpSplitEquiv, hd0, show ¬(a.1 + d < d) by omega]

private lemma clpMap_e_21 {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ)
    (a b : Fin (d - 1)) :
    clpMap d hd A (clpSplitEquiv d hd (.inr (.inr a)))
        (clpSplitEquiv d hd (.inr (.inl b))) = 0 := by
  have hb := b.isLt
  have hd0 : d ≠ 0 := by omega
  simp [clpMap_apply, clpSplitEquiv, hd0, show ¬(a.1 + d < d) by omega,
    show b.1 + 1 < d by omega]

private lemma clpMap_e_22 {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ)
    (a b : Fin (d - 1)) :
    clpMap d hd A (clpSplitEquiv d hd (.inr (.inr a)))
        (clpSplitEquiv d hd (.inr (.inr b))) =
      A ⟨b.1 + 1, by omega⟩ ⟨a.1 + 1, by omega⟩ := by
  have hd0 : d ≠ 0 := by omega
  simp [clpMap_apply, clpSplitEquiv, hd0, show ¬(a.1 + d < d) by omega,
    show ¬(b.1 + d < d) by omega]

/-- `clpMap d hd` is unital. -/
theorem clpMap_one (d : ℕ) (hd : 2 ≤ d) : clpMap d hd 1 = 1 := by
  let e := clpSplitEquiv d hd
  ext p q
  obtain ⟨x, rfl⟩ := e.surjective p
  obtain ⟨y, rfl⟩ := e.surjective q
  rcases x with ⟨⟩ | i | i <;> rcases y with ⟨⟩ | j | j <;>
    simp [e, e.injective.eq_iff, clpMap_e_00, clpMap_e_01, clpMap_e_02, clpMap_e_10,
      clpMap_e_11, clpMap_e_12, clpMap_e_20, clpMap_e_21, clpMap_e_22, Matrix.one_apply,
      Fin.ext_iff, eq_comm]

/-- `clpMap d hd` preserves conjugate transposition. -/
theorem clpMap_conjTranspose (d : ℕ) (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ) :
    clpMap d hd Aᴴ = (clpMap d hd A)ᴴ := by
  let e := clpSplitEquiv d hd
  ext p q
  obtain ⟨x, rfl⟩ := e.surjective p
  obtain ⟨y, rfl⟩ := e.surjective q
  rw [Matrix.conjTranspose_apply]
  have hsqrt : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  rcases x with ⟨⟩ | i | i <;> rcases y with ⟨⟩ | j | j <;>
    simp [e, clpMap_e_00, clpMap_e_01, clpMap_e_02, clpMap_e_10, clpMap_e_11, clpMap_e_12,
      clpMap_e_20, clpMap_e_21, clpMap_e_22, Matrix.conjTranspose_apply, hsqrt]

private lemma inv_sqrt_two_mul_self :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv]
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = (2 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [h2]

private lemma clpMap_dotProduct_mulVec {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ)
    (w : Fin (2 * d - 1) → ℂ) :
    let x₁ : Fin d → ℂ := fun i ↦
      if i.1 = 0 then (Real.sqrt 2 : ℂ)⁻¹ * w ⟨0, by omega⟩ else w ⟨i.1, by omega⟩
    let x₂ : Fin d → ℂ := fun i ↦
      if i.1 = 0 then (Real.sqrt 2 : ℂ)⁻¹ * star (w ⟨0, by omega⟩)
      else star (w ⟨i.1 + d - 1, by omega⟩)
    star w ⬝ᵥ (clpMap d hd A *ᵥ w) = star x₁ ⬝ᵥ (A *ᵥ x₁) + star x₂ ⬝ᵥ (A *ᵥ x₂) := by
  intro x₁ x₂
  let e := clpSplitEquiv d hd
  let f := finSplitEquiv d (by omega)
  have hL : star w ⬝ᵥ (clpMap d hd A *ᵥ w) =
      ∑ a : Unit ⊕ Fin (d - 1) ⊕ Fin (d - 1), ∑ b : Unit ⊕ Fin (d - 1) ⊕ Fin (d - 1),
        star (w (e a)) * clpMap d hd A (e a) (e b) * w (e b) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [← Fintype.sum_equiv e (fun a ↦ ∑ b : Fin (2 * d - 1),
      star (w (e a)) * (clpMap d hd A (e a) b * w b)) _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Fintype.sum_equiv e (fun b ↦
      star (w (e a)) * clpMap d hd A (e a) (e b) * w (e b)) _ (fun _ ↦ by ring)]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have hR (x : Fin d → ℂ) : star x ⬝ᵥ (A *ᵥ x) =
      ∑ a : Unit ⊕ Fin (d - 1), ∑ b : Unit ⊕ Fin (d - 1),
        star (x (f a)) * A (f a) (f b) * x (f b) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [← Fintype.sum_equiv f (fun a ↦ ∑ b : Fin d,
      star (x (f a)) * (A (f a) b * x b)) _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Fintype.sum_equiv f (fun b ↦
      star (x (f a)) * A (f a) (f b) * x (f b)) _ (fun _ ↦ by ring)]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hL, hR x₁, hR x₂]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  have hx1_0 (u : Unit) : x₁ (f (.inl u)) = (Real.sqrt 2 : ℂ)⁻¹ * w (e (.inl ())) := by
    simp [x₁, f, finSplitEquiv, e, clpSplitEquiv]
  have hx1_1 (i : Fin (d - 1)) : x₁ (f (.inr i)) = w (e (.inr (.inl i))) := by
    simp [x₁, f, finSplitEquiv, e, clpSplitEquiv]
  have hx2_0 (u : Unit) : x₂ (f (.inl u)) = (Real.sqrt 2 : ℂ)⁻¹ * star (w (e (.inl ()))) := by
    simp [x₂, f, finSplitEquiv, e, clpSplitEquiv]
  have hx2_1 (i : Fin (d - 1)) : x₂ (f (.inr i)) = star (w (e (.inr (.inr i)))) := by
    simp [x₂, f, finSplitEquiv, e, clpSplitEquiv]
  have hf0 (u : Unit) : f (.inl u) = ⟨0, by omega⟩ := rfl
  have hf1 (i : Fin (d - 1)) : f (.inr i) = ⟨i.1 + 1, by omega⟩ := rfl
  have hsqrt : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  have hdef : (default : Unit) = () := rfl
  simp only [hx1_0, hx1_1, hx2_0, hx2_1]
  dsimp only [e]
  simp only [hdef, clpMap_e_00 hd, clpMap_e_01 hd, clpMap_e_02 hd, clpMap_e_10 hd,
    clpMap_e_11 hd, clpMap_e_12 hd, clpMap_e_20 hd, clpMap_e_21 hd, clpMap_e_22 hd,
    hf0, hf1, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    star_mul, star_star, hsqrt, Finset.sum_add_distrib]
  have hcombine {t00 s00₁ s00₂ t01 s01₁ t02 s10₂ t10 s10₁ t11 t20 s01₂ t22 s11₂ : ℂ}
      (h00 : t00 = s00₁ + s00₂) (h01 : t01 = s01₁) (h02 : t02 = s10₂)
      (h10 : t10 = s10₁) (h20 : t20 = s01₂) (h22 : t22 = s11₂) :
      t00 + (t01 + t02) + ((t10 + t11) + (t20 + t22)) =
        (s00₁ + s01₁ + (s10₁ + t11)) + (s00₂ + s01₂ + (s10₂ + s11₂)) := by
    subst h00 h01 h02 h10 h20 h22; ring
  refine hcombine ?_ ?_ ?_ ?_ ?_ ?_
  · have hsum2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := by
      rw [inv_sqrt_two_mul_self]; norm_num
    calc star (w (clpSplitEquiv d hd (.inl ()))) * A ⟨0, by omega⟩ ⟨0, by omega⟩ *
            w (clpSplitEquiv d hd (.inl ()))
        = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
            (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            (star (w (clpSplitEquiv d hd (.inl ()))) * A ⟨0, by omega⟩ ⟨0, by omega⟩ *
              w (clpSplitEquiv d hd (.inl ()))) := by
          rw [hsum2, one_mul]
      _ = _ := by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `clpMap d hd` is a unital Hermitian order isomorphism ($A \ge 0 \iff \varphi(A) \ge 0$). -/
theorem clpMap_isHermitianOrderIso (d : ℕ) (hd : 2 ≤ d) :
    Matrix.IsHermitianOrderIso (clpMap d hd) := by
  refine Matrix.isHermitianOrderIso_iff.mpr ⟨clpMap_one d hd, clpMap_conjTranspose d hd,
    fun A hA ↦ ?_⟩
  have hφA : (clpMap d hd A).IsHermitian := by
    rw [Matrix.IsHermitian, ← clpMap_conjTranspose, hA.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ ↦ ⟨hφA, fun w ↦ ?_⟩, fun ⟨_, hpos⟩ ↦ ⟨hA, fun v ↦ ?_⟩⟩
  · rw [clpMap_dotProduct_mulVec]
    exact add_nonneg (hpos _) (hpos _)
  · let u : ℂ := if v ⟨0, by omega⟩ = 0 then 1 else star (v ⟨0, by omega⟩) / ‖v ⟨0, by omega⟩‖
    let v' : Fin d → ℂ := fun i ↦ u * v i
    have hu_norm : star u * u = 1 := by
      by_cases hv0 : v ⟨0, by omega⟩ = 0
      · simp [u, hv0]
      · have hnum : v ⟨0, by omega⟩ * star (v ⟨0, by omega⟩) = (‖v ⟨0, by omega⟩‖ : ℂ) ^ 2 := by
          simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (v ⟨0, by omega⟩)
        have hsr : star (‖v ⟨0, by omega⟩‖ : ℂ) = (‖v ⟨0, by omega⟩‖ : ℂ) := by simp
        simp only [u, hv0, ↓reduceIte, star_div₀, star_star]
        rw [div_mul_div_comm, hnum, hsr, ← sq, div_self]
        exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0))
    have hv'_quad : star v' ⬝ᵥ (A *ᵥ v') = star v ⬝ᵥ (A *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, v', Pi.star_apply, star_mul, Finset.mul_sum]
      calc _ = ∑ x : Fin d, ∑ x_1 : Fin d,
              (star u * u) * (star (v x) * (A x x_1 * v x_1)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ x : Fin d, ∑ x_1 : Fin d, star (v x) * (A x x_1 * v x_1) := by
            simp only [hu_norm, one_mul]
    have hv'0_real : star (v' ⟨0, by omega⟩) = v' ⟨0, by omega⟩ := by
      by_cases hv0 : v ⟨0, by omega⟩ = 0
      · simp [v', hv0]
      · have huv : u * v ⟨0, by omega⟩ = (‖v ⟨0, by omega⟩‖ : ℂ) := by
          have hnum : star (v ⟨0, by omega⟩) * v ⟨0, by omega⟩ =
              ((‖v ⟨0, by omega⟩‖ ^ 2 : ℝ) : ℂ) := by
            simpa using Complex.conj_mul' (v ⟨0, by omega⟩)
          simp only [u, hv0, ↓reduceIte, div_mul_eq_mul_div]
          rw [hnum, sq, Complex.ofReal_mul,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0))]
        simp [v', huv]
    let w : Fin (2 * d - 1) → ℂ := fun p ↦
      if p.1 = 0 then (Real.sqrt 2 : ℂ) * v' ⟨0, by omega⟩
      else if hp : p.1 < d then v' ⟨p.1, hp⟩
      else star (v' ⟨p.1 - d + 1, by omega⟩)
    have hw_quad := clpMap_dotProduct_mulVec hd A w
    have hx1 : (fun i : Fin d ↦
        if i.1 = 0 then (Real.sqrt 2 : ℂ)⁻¹ * w ⟨0, by omega⟩ else w ⟨i.1, by omega⟩) = v' := by
      ext i
      by_cases hi : i.1 = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        simp [w, hi0]
      · simp [w, hi, i.2]
    have hx2 : (fun i : Fin d ↦
        if i.1 = 0 then (Real.sqrt 2 : ℂ)⁻¹ * star (w ⟨0, by omega⟩)
        else star (w ⟨i.1 + d - 1, by omega⟩)) = v' := by
      ext i
      by_cases hi : i.1 = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        have hsqrt : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
        simp [w, hi0, star_mul, hsqrt, hv'0_real, mul_comm (v' ⟨0, by omega⟩)]
      · have hi_lt : i.1 < d := i.isLt
        have hidx1 : ¬(i.1 + d - 1 = 0) := by omega
        have hidx2 : ¬(i.1 + d - 1 < d) := by omega
        have hidx3 : (⟨i.1 + d - 1 - d + 1, by omega⟩ : Fin d) = i := by
          ext; dsimp; omega
        simp [w, hi, hidx1, hidx2, hidx3]
    dsimp only at hw_quad
    rw [hx1, hx2, ← two_mul] at hw_quad
    have h2 : 0 ≤ (2 : ℂ) * (star v ⬝ᵥ (A *ᵥ v)) := by
      rw [← hv'_quad, ← hw_quad]; exact hpos w
    have h2' : 0 ≤ (2 : ℂ)⁻¹ * ((2 : ℂ) * (star v ⬝ᵥ (A *ᵥ v))) :=
      mul_nonneg (Complex.le_def.mpr ⟨by norm_num, by simp⟩) h2
    simpa [← mul_assoc] using h2'

/-- The free spectrahedron `clpSystem d hd` defined by `clpMap d hd` over `psdCone d`. -/
def clpSystem (d : ℕ) (hd : 2 ≤ d) : OperatorSystemOrder (EuclideanSpace ℂ (Fin (d * d))) :=
  freeSpectrahedronOfMap (clpMap d hd) (clpMap_isHermitianOrderIso d hd)

lemma clpSystem_def (d : ℕ) (hd : 2 ≤ d) :
    clpSystem d hd = freeSpectrahedronOfMap (clpMap d hd) (clpMap_isHermitianOrderIso d hd) := by
  rfl

@[simp] theorem levelOne_clpSystem (d : ℕ) (hd : 2 ≤ d) :
    (clpSystem d hd).levelOneCone.comap
        (euclideanSelfAdjointEquiv (d * d)).symm.toContinuousLinearMap = psdCone d := by
  rw [clpSystem_def, levelOne_freeSpectrahedronOfMap]

/-! ### Level-2 Affine Sections and Separation of $\mathcal{C}$, $\mathrm{Psd}_d$,
$\mathrm{Psd}_d^\Gamma$ -/

private def clpSectionBlocks (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) :
    Fin 2 → Fin 2 → Matrix (Fin d) (Fin d) ℂ
  | 0, 0 =>
      (3 : ℂ) • Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 +
        Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1
  | 0, 1 =>
      (x : ℂ) • Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1 +
        (y : ℂ) • Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1
  | 1, 0 =>
      (y : ℂ) • Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1 +
        (x : ℂ) • Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1
  | 1, 1 =>
      (2 : ℂ) • Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 +
        Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1

private lemma clpSectionBlocks_conjTranspose (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) (p q : Fin 2) :
    (clpSectionBlocks d hd x y q p)ᴴ = clpSectionBlocks d hd x y p q := by
  fin_cases p <;> fin_cases q <;>
    simp [clpSectionBlocks, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
      Complex.conj_ofReal, add_comm]

private def clpSectionTuple (d : ℕ) (hd : 2 ≤ d) (x y : ℝ)
    (k : Fin (d * d)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p q ↦ (hermBasis d k * clpSectionBlocks d hd x y p q).trace

private lemma isHermitian_clpSectionTuple (d : ℕ) (hd : 2 ≤ d) (x y : ℝ)
    (k : Fin (d * d)) : (clpSectionTuple d hd x y k).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, clpSectionTuple, Matrix.of_apply]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    clpSectionBlocks_conjTranspose, (isHermitian_hermBasis d k).eq, Matrix.trace_mul_comm]

/-- The two-parameter level-2 affine section matrix
$A(x, y) \in \mathrm{Her}_2(\mathrm{Mat}_d(\mathbb{C}))$. -/
def clpSectionMatrix (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) :
    selfAdjoint (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin (d * d)))) :=
  canonicalTupleGen (clpSectionTuple d hd x y) (isHermitian_clpSectionTuple d hd x y)

private lemma clpSectionMatrix_def (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) :
    clpSectionMatrix d hd x y =
      canonicalTupleGen (clpSectionTuple d hd x y) (isHermitian_clpSectionTuple d hd x y) := by
  rfl

private lemma sum_kronecker_clpSectionTuple_map {d r : ℕ} (hd : 2 ≤ d) (x y : ℝ)
    (ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) :
    (∑ k : Fin (d * d),
      (coordHermMatrixEquiv (d * d) 2 (clpSectionMatrix d hd x y) k : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        ψ (hermBasis d k)) =
      Matrix.of fun (pa : Fin 2 × Fin r) (qb : Fin 2 × Fin r) ↦
        ψ (clpSectionBlocks d hd x y pa.1 qb.1) pa.2 qb.2 := by
  ext ⟨p, a⟩ ⟨q, b⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply]
  simp_rw [clpSectionMatrix_def, coordHermMatrixEquiv_canonicalTupleGen]
  dsimp only [clpSectionTuple, Matrix.of_apply]
  have hsum : (∑ k : Fin (d * d),
      (hermBasis d k * clpSectionBlocks d hd x y p q).trace * ψ (hermBasis d k) a b) =
      ψ (∑ k : Fin (d * d), (hermBasis d k * clpSectionBlocks d hd x y p q).trace •
        hermBasis d k) a b := by
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul]
  rw [hsum, ← eq_sum_trace_hermBasis_mul]

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa using Complex.conj_mul' z

private lemma quad_two_nonneg {c r : ℝ} (h : r ^ 2 ≤ c) (u w : ℂ) :
    0 ≤ (c : ℂ) * (star u * u) + (r : ℂ) * (star u * w + star w * u) + star w * w := by
  have hr : star (r : ℂ) = (r : ℂ) := by simp
  have heq : (c : ℂ) * (star u * u) + (r : ℂ) * (star u * w + star w * u) + star w * w =
      ((c - r ^ 2 : ℝ) : ℂ) * (star u * u) +
        star (w + (r : ℂ) * u) * (w + (r : ℂ) * u) := by
    simp only [star_add, star_mul, hr, Complex.ofReal_sub, Complex.ofReal_pow]
    ring
  rw [heq, star_mul_self_eq_normSq, star_mul_self_eq_normSq]
  have h1 : 0 ≤ (c - r ^ 2) * ‖u‖ ^ 2 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)
  have h2 : 0 ≤ (c - r ^ 2) * ‖u‖ ^ 2 + ‖w + (r : ℂ) * u‖ ^ 2 := by positivity
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
  exact Complex.le_def.mpr ⟨h2, rfl⟩

private lemma quad_three_nonneg {c a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ c) (u w₁ w₂ : ℂ) :
    0 ≤ (c : ℂ) * (star u * u) + (a : ℂ) * (star u * w₁ + star w₁ * u) +
      (b : ℂ) * (star u * w₂ + star w₂ * u) + star w₁ * w₁ + star w₂ * w₂ := by
  have ha : star (a : ℂ) = (a : ℂ) := by simp
  have hb : star (b : ℂ) = (b : ℂ) := by simp
  have heq : (c : ℂ) * (star u * u) + (a : ℂ) * (star u * w₁ + star w₁ * u) +
      (b : ℂ) * (star u * w₂ + star w₂ * u) + star w₁ * w₁ + star w₂ * w₂ =
      ((c - (a ^ 2 + b ^ 2) : ℝ) : ℂ) * (star u * u) +
        star (w₁ + (a : ℂ) * u) * (w₁ + (a : ℂ) * u) +
        star (w₂ + (b : ℂ) * u) * (w₂ + (b : ℂ) * u) := by
    simp only [star_add, star_mul, ha, hb, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_pow]
    ring
  rw [heq, star_mul_self_eq_normSq, star_mul_self_eq_normSq, star_mul_self_eq_normSq]
  have h1 : 0 ≤ (c - (a ^ 2 + b ^ 2)) * ‖u‖ ^ 2 := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)
  have h2 : 0 ≤ (c - (a ^ 2 + b ^ 2)) * ‖u‖ ^ 2 + ‖w₁ + (a : ℂ) * u‖ ^ 2 +
      ‖w₂ + (b : ℂ) * u‖ ^ 2 := by positivity
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
  exact Complex.le_def.mpr ⟨h2, rfl⟩

private lemma dotProduct_single_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (a b : n) (c : ℂ) (v w : n → ℂ) :
    star v ⬝ᵥ (Matrix.single a b c *ᵥ w) = star (v a) * c * w b := by
  simp only [dotProduct, Matrix.mulVec, Matrix.single_apply, Finset.mul_sum]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp; ring
    · intro j _ hj; simp [hj.symm]
    · intro hb; exact False.elim (hb (Finset.mem_univ _))
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
  · intro ha; exact False.elim (ha (Finset.mem_univ _))

private lemma dotProduct_of_block_mulVec {r : ℕ} (M : Fin 2 → Fin 2 → Matrix (Fin r) (Fin r) ℂ)
    (v : Fin 2 × Fin r → ℂ) :
    star v ⬝ᵥ ((Matrix.of fun (pa qb : Fin 2 × Fin r) ↦ M pa.1 qb.1 pa.2 qb.2) *ᵥ v) =
      ∑ p : Fin 2, ∑ q : Fin 2,
        star (fun a ↦ v (p, a)) ⬝ᵥ (M p q *ᵥ (fun b ↦ v (q, b))) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.of_apply,
    Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]

/-- Exact level-2 membership in `psdSystem d`:
$A(x, y) \in \mathrm{Psd}_{d,2} \iff x^2 \le 3 \wedge y^2 \le 2$. -/
theorem mem_psdSystem_two_iff (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) :
    clpSectionMatrix d hd x y ∈ (psdSystem d).cone 2 ↔ x ^ 2 ≤ 3 ∧ y ^ 2 ≤ 2 := by
  have hkron := sum_kronecker_clpSectionTuple_map hd x y
    (LinearMap.id : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
  simp only [LinearMap.id_apply] at hkron
  rw [mem_psdSystem_cone_iff, hkron]
  let X := Matrix.of fun (pa qb : Fin 2 × Fin d) ↦ clpSectionBlocks d hd x y pa.1 qb.1 pa.2 qb.2
  have hX_herm : X.IsHermitian := by
    ext ⟨p, a⟩ ⟨q, b⟩
    simp only [X, Matrix.conjTranspose_apply, Matrix.of_apply]
    have h := congrFun (congrFun (clpSectionBlocks_conjTranspose d hd x y p q) a) b
    simpa [Matrix.conjTranspose_apply] using h
  have hquad (v : Fin 2 × Fin d → ℂ) : star v ⬝ᵥ (X *ᵥ v) =
      ((3 : ℂ) * (star (v (0, ⟨0, by omega⟩)) * v (0, ⟨0, by omega⟩)) +
        (x : ℂ) * (star (v (0, ⟨0, by omega⟩)) * v (1, ⟨1, by omega⟩) +
          star (v (1, ⟨1, by omega⟩)) * v (0, ⟨0, by omega⟩)) +
        star (v (1, ⟨1, by omega⟩)) * v (1, ⟨1, by omega⟩)) +
      ((2 : ℂ) * (star (v (1, ⟨0, by omega⟩)) * v (1, ⟨0, by omega⟩)) +
        (y : ℂ) * (star (v (1, ⟨0, by omega⟩)) * v (0, ⟨1, by omega⟩) +
          star (v (0, ⟨1, by omega⟩)) * v (1, ⟨0, by omega⟩)) +
        star (v (0, ⟨1, by omega⟩)) * v (0, ⟨1, by omega⟩)) := by
    calc star v ⬝ᵥ (X *ᵥ v)
        = ∑ p : Fin 2, ∑ q : Fin 2,
            star (fun a ↦ v (p, a)) ⬝ᵥ (clpSectionBlocks d hd x y p q *ᵥ (fun b ↦ v (q, b))) :=
          dotProduct_of_block_mulVec (clpSectionBlocks d hd x y) v
      _ = _ := by
          simp only [Fin.sum_univ_two, clpSectionBlocks, Matrix.add_mulVec, Matrix.smul_mulVec,
            dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single_mulVec]
          ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨hX_herm, fun v ↦ ?_⟩⟩
  · constructor
    · let v₁ : Fin 2 × Fin d → ℂ := fun pa ↦
        if pa = (0, ⟨0, by omega⟩) then 1
        else if pa = (1, ⟨1, by omega⟩) then -(x : ℂ)
        else 0
      have hv1 := hpos v₁
      have hv1_00 : v₁ (0, ⟨0, by omega⟩) = 1 := by simp [v₁]
      have hv1_11 : v₁ (1, ⟨1, by omega⟩) = -(x : ℂ) := by simp [v₁]
      have hv1_10 : v₁ (1, ⟨0, by omega⟩) = 0 := by simp [v₁]
      have hv1_01 : v₁ (0, ⟨1, by omega⟩) = 0 := by simp [v₁, Fin.ext_iff]
      have hval : star v₁ ⬝ᵥ (X *ᵥ v₁) = ((3 - x ^ 2 : ℝ) : ℂ) := by
        rw [hquad v₁, hv1_00, hv1_11, hv1_10, hv1_01]
        have hx : star (x : ℂ) = (x : ℂ) := by simp
        rw [star_one, star_zero, star_neg, hx]
        simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat]
        ring
      rw [hval] at hv1
      have hv1' : 0 ≤ 3 - x ^ 2 := by
        have hre := (Complex.le_def.mp hv1).1
        rw [Complex.zero_re, Complex.ofReal_re] at hre
        exact hre
      linarith
    · let v₂ : Fin 2 × Fin d → ℂ := fun pa ↦
        if pa = (1, ⟨0, by omega⟩) then 1
        else if pa = (0, ⟨1, by omega⟩) then -(y : ℂ)
        else 0
      have hv2 := hpos v₂
      have hv2_10 : v₂ (1, ⟨0, by omega⟩) = 1 := by simp [v₂]
      have hv2_01 : v₂ (0, ⟨1, by omega⟩) = -(y : ℂ) := by simp [v₂]
      have hv2_00 : v₂ (0, ⟨0, by omega⟩) = 0 := by simp [v₂]
      have hv2_11 : v₂ (1, ⟨1, by omega⟩) = 0 := by simp [v₂, Fin.ext_iff]
      have hval : star v₂ ⬝ᵥ (X *ᵥ v₂) = ((2 - y ^ 2 : ℝ) : ℂ) := by
        rw [hquad v₂, hv2_10, hv2_01, hv2_00, hv2_11]
        have hy : star (y : ℂ) = (y : ℂ) := by simp
        rw [star_one, star_zero, star_neg, hy]
        simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat]
        ring
      rw [hval] at hv2
      have hv2' : 0 ≤ 2 - y ^ 2 := by
        have hre := (Complex.le_def.mp hv2).1
        rw [Complex.zero_re, Complex.ofReal_re] at hre
        exact hre
      linarith
  · rw [hquad v]
    exact add_nonneg (quad_two_nonneg hx _ _) (quad_two_nonneg hy _ _)

private lemma single_swap {n : Type*} [DecidableEq n] (i j : n) (c : ℂ) (a b : n) :
    Matrix.single i j c b a = Matrix.single j i c a b := by
  simp [Matrix.single_apply, and_comm]

/-- Exact level-2 membership in `pptSystem d`:
$A(x, y) \in \mathrm{Psd}_{d,2}^\Gamma \iff x^2 \le 2 \wedge y^2 \le 3$. -/
theorem mem_pptSystem_two_iff (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) :
    clpSectionMatrix d hd x y ∈ (pptSystem d).cone 2 ↔ x ^ 2 ≤ 2 ∧ y ^ 2 ≤ 3 := by
  have htr : (∑ k : Fin (d * d),
      (coordHermMatrixEquiv (d * d) 2 (clpSectionMatrix d hd x y) k : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        (hermBasis d k)ᵀ) =
      (∑ k : Fin (d * d),
        (coordHermMatrixEquiv (d * d) 2 (clpSectionMatrix d hd y x) k : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          hermBasis d k) := by
    let tMap : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := fun c A ↦ Matrix.transpose_smul c A }
    have hkronL := sum_kronecker_clpSectionTuple_map hd x y tMap
    dsimp only [tMap, LinearMap.coe_mk, AddHom.coe_mk] at hkronL
    have hkronR := sum_kronecker_clpSectionTuple_map hd y x
      (LinearMap.id : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    simp only [LinearMap.id_apply] at hkronR
    rw [hkronL, hkronR]
    ext ⟨p, a⟩ ⟨q, b⟩
    fin_cases p <;> fin_cases q <;>
      simp [clpSectionBlocks, Matrix.transpose_apply, single_swap, add_comm]
  rw [mem_pptSystem_cone_iff, htr, ← mem_psdSystem_cone_iff, mem_psdSystem_two_iff d hd y x,
    and_comm]

private lemma d_ne_fin_add_one {d : ℕ} (i : Fin (d - 1)) : d ≠ i.1 + 1 := by
  have := i.isLt; omega

private lemma one_ne_fin_add_d {d : ℕ} (hd : 2 ≤ d) (i : Fin (d - 1)) : 1 ≠ i.1 + d := by
  omega

private lemma zero_ne_fin_add_d {d : ℕ} (hd : 2 ≤ d) (i : Fin (d - 1)) : 0 ≠ i.1 + d := by
  omega

private lemma clpMap_eq_of_split {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℂ)
    (h : ∀ x y : Unit ⊕ Fin (d - 1) ⊕ Fin (d - 1),
      clpMap d hd A (clpSplitEquiv d hd x) (clpSplitEquiv d hd y) =
        B (clpSplitEquiv d hd x) (clpSplitEquiv d hd y)) :
    clpMap d hd A = B := by
  ext p q
  obtain ⟨x, rfl⟩ := (clpSplitEquiv d hd).surjective p
  obtain ⟨y, rfl⟩ := (clpSplitEquiv d hd).surjective q
  exact h x y

private lemma clpMap_single_zero_zero {d : ℕ} (hd : 2 ≤ d) :
    clpMap d hd (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1) =
      Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 := by
  refine clpMap_eq_of_split hd _ _ fun x y ↦ ?_
  rcases x with ⟨⟩ | i | i <;> rcases y with ⟨⟩ | j | j
  all_goals
    simp only [clpMap_e_00, clpMap_e_01, clpMap_e_02, clpMap_e_10, clpMap_e_11, clpMap_e_12,
      clpMap_e_20, clpMap_e_21, clpMap_e_22]
    simp [clpSplitEquiv, Fin.ext_iff, zero_ne_fin_add_d hd]

private lemma clpMap_single_one_one {d : ℕ} (hd : 2 ≤ d) :
    clpMap d hd (Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1) =
      Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1 +
        Matrix.single ⟨d, by omega⟩ ⟨d, by omega⟩ 1 := by
  refine clpMap_eq_of_split hd _ _ fun x y ↦ ?_
  have hd0 : d ≠ 0 := by omega
  rcases x with ⟨⟩ | i | i <;> rcases y with ⟨⟩ | j | j
  all_goals
    simp only [clpMap_e_00, clpMap_e_01, clpMap_e_02, clpMap_e_10, clpMap_e_11, clpMap_e_12,
      clpMap_e_20, clpMap_e_21, clpMap_e_22]
    simp [clpSplitEquiv, Matrix.single_apply, Fin.ext_iff,
      hd0, d_ne_fin_add_one, one_ne_fin_add_d hd, and_comm]

private lemma clpMap_single_zero_one {d : ℕ} (hd : 2 ≤ d) :
    clpMap d hd (Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1) =
      (Real.sqrt 2 : ℂ)⁻¹ •
        (Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1 +
          Matrix.single ⟨d, by omega⟩ ⟨0, by omega⟩ 1) := by
  refine clpMap_eq_of_split hd _ _ fun x y ↦ ?_
  have hd0 : d ≠ 0 := by omega
  rcases x with ⟨⟩ | i | i <;> rcases y with ⟨⟩ | j | j
  all_goals
    simp only [clpMap_e_00, clpMap_e_01, clpMap_e_02, clpMap_e_10, clpMap_e_11, clpMap_e_12,
      clpMap_e_20, clpMap_e_21, clpMap_e_22]
    simp [clpSplitEquiv, Matrix.single_apply, Fin.ext_iff,
      hd0, d_ne_fin_add_one, one_ne_fin_add_d hd, zero_ne_fin_add_d hd]

private lemma clpMap_single_one_zero {d : ℕ} (hd : 2 ≤ d) :
    clpMap d hd (Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1) =
      (Real.sqrt 2 : ℂ)⁻¹ •
        (Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1 +
          Matrix.single ⟨0, by omega⟩ ⟨d, by omega⟩ 1) := by
  have hct : Matrix.single (⟨1, by omega⟩ : Fin d) (⟨0, by omega⟩ : Fin d) (1 : ℂ) =
      (Matrix.single (⟨0, by omega⟩ : Fin d) (⟨1, by omega⟩ : Fin d) (1 : ℂ))ᴴ := by
    simp [Matrix.conjTranspose_single]
  rw [hct, clpMap_conjTranspose, clpMap_single_zero_one hd]
  simp [Matrix.conjTranspose_add, Matrix.conjTranspose_single]

/-- Exact level-2 membership in `clpSystem d hd`:
$A(x, y) \in \mathcal{C}_2 \iff x^2 + y^2 \le 4$. -/
theorem mem_clpSystem_two_iff (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) :
    clpSectionMatrix d hd x y ∈ (clpSystem d hd).cone 2 ↔ x ^ 2 + y ^ 2 ≤ 4 := by
  rw [clpSystem_def, mem_freeSpectrahedronOfMap_cone_iff,
    sum_kronecker_clpSectionTuple_map hd x y (clpMap d hd)]
  let X := Matrix.of fun (pa qb : Fin 2 × Fin (2 * d - 1)) ↦
    clpMap d hd (clpSectionBlocks d hd x y pa.1 qb.1) pa.2 qb.2
  have hX_herm : X.IsHermitian := by
    ext ⟨p, a⟩ ⟨q, b⟩
    simp only [X, Matrix.conjTranspose_apply, Matrix.of_apply]
    have h := congrFun (congrFun (by
      rw [← clpMap_conjTranspose, clpSectionBlocks_conjTranspose] :
      (clpMap d hd (clpSectionBlocks d hd x y q p))ᴴ =
        clpMap d hd (clpSectionBlocks d hd x y p q)) a) b
    simpa [Matrix.conjTranspose_apply] using h
  let p0 : Fin (2 * d - 1) := ⟨0, by omega⟩
  let p1 : Fin (2 * d - 1) := ⟨1, by omega⟩
  let pd : Fin (2 * d - 1) := ⟨d, by omega⟩
  have hquad (v : Fin 2 × Fin (2 * d - 1) → ℂ) : star v ⬝ᵥ (X *ᵥ v) =
      ((3 : ℂ) * (star (v (0, p0)) * v (0, p0)) +
        ((x / Real.sqrt 2 : ℝ) : ℂ) * (star (v (0, p0)) * v (1, p1) +
          star (v (1, p1)) * v (0, p0)) +
        ((y / Real.sqrt 2 : ℝ) : ℂ) * (star (v (0, p0)) * v (1, pd) +
          star (v (1, pd)) * v (0, p0)) +
        star (v (1, p1)) * v (1, p1) + star (v (1, pd)) * v (1, pd)) +
      ((2 : ℂ) * (star (v (1, p0)) * v (1, p0)) +
        ((y / Real.sqrt 2 : ℝ) : ℂ) * (star (v (1, p0)) * v (0, p1) +
          star (v (0, p1)) * v (1, p0)) +
        ((x / Real.sqrt 2 : ℝ) : ℂ) * (star (v (1, p0)) * v (0, pd) +
          star (v (0, pd)) * v (1, p0)) +
        star (v (0, p1)) * v (0, p1) + star (v (0, pd)) * v (0, pd)) := by
    calc star v ⬝ᵥ (X *ᵥ v)
        = ∑ p : Fin 2, ∑ q : Fin 2,
            star (fun a ↦ v (p, a)) ⬝ᵥ
              (clpMap d hd (clpSectionBlocks d hd x y p q) *ᵥ (fun b ↦ v (q, b))) :=
          dotProduct_of_block_mulVec (fun p q ↦ clpMap d hd (clpSectionBlocks d hd x y p q)) v
      _ = _ := by
          simp only [Fin.sum_univ_two, clpSectionBlocks, map_add, map_smul,
            clpMap_single_zero_zero hd, clpMap_single_one_one hd, clpMap_single_zero_one hd,
            clpMap_single_one_zero hd, Matrix.add_mulVec, Matrix.smul_mulVec,
            dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single_mulVec]
          simp only [Complex.ofReal_div]
          simp only [div_eq_mul_inv]
          ring
  have hsq : (x / Real.sqrt 2) ^ 2 + (y / Real.sqrt 2) ^ 2 = (x ^ 2 + y ^ 2) / 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun hxy ↦ ⟨hX_herm, fun v ↦ ?_⟩⟩
  · let v₀ : Fin 2 × Fin (2 * d - 1) → ℂ := fun pa ↦
      if pa = (1, p0) then 1
      else if pa = (0, p1) then -((y / Real.sqrt 2 : ℝ) : ℂ)
      else if pa = (0, pd) then -((x / Real.sqrt 2 : ℝ) : ℂ)
      else 0
    have hv0 := hpos v₀
    have hv0_10 : v₀ (1, p0) = 1 := by simp [v₀]
    have hv0_00 : v₀ (0, p0) = 0 := by
      simp [v₀, p0, p1, pd, Fin.ext_iff]; omega
    have hv0_11 : v₀ (1, p1) = 0 := by
      simp [v₀, p0, p1, pd, Fin.ext_iff]
    have hv0_1d : v₀ (1, pd) = 0 := by
      simp [v₀, p0, p1, pd, Fin.ext_iff]; omega
    have hv0_01 : v₀ (0, p1) = -((y / Real.sqrt 2 : ℝ) : ℂ) := by
      simp [v₀, p0, p1, pd, Fin.ext_iff]
    have hv0_0d : v₀ (0, pd) = -((x / Real.sqrt 2 : ℝ) : ℂ) := by
      simp [v₀, p0, p1, pd, Fin.ext_iff]; omega
    have hval : star v₀ ⬝ᵥ (X *ᵥ v₀) = ((2 - (x ^ 2 + y ^ 2) / 2 : ℝ) : ℂ) := by
      rw [hquad v₀, hv0_10, hv0_00, hv0_11, hv0_1d, hv0_01, hv0_0d]
      have hsy : star ((y / Real.sqrt 2 : ℝ) : ℂ) = ((y / Real.sqrt 2 : ℝ) : ℂ) := by simp
      have hsx : star ((x / Real.sqrt 2 : ℝ) : ℂ) = ((x / Real.sqrt 2 : ℝ) : ℂ) := by simp
      rw [star_one, star_zero, star_neg, star_neg, hsy, hsx, ← hsq]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_div,
        Complex.ofReal_ofNat]
      ring
    rw [hval] at hv0
    have hv0' : 0 ≤ 2 - (x ^ 2 + y ^ 2) / 2 := by
      have hre := (Complex.le_def.mp hv0).1
      rw [Complex.zero_re, Complex.ofReal_re] at hre
      exact hre
    linarith
  · rw [hquad v]
    refine add_nonneg (quad_three_nonneg ?_ _ _ _) (quad_three_nonneg ?_ _ _ _) <;>
      linarith [hsq]

/-- $\mathcal{C}_2$ is not contained in the union
$\mathrm{Psd}_{d,2} \cup \mathrm{Psd}_{d,2}^\Gamma$ (witnessed by $A(0, 2)$). -/
theorem clpSystem_not_subset_union_psd_ppt (d : ℕ) (hd : 2 ≤ d) :
    ¬ (∀ s A, A ∈ (clpSystem d hd).cone s →
      A ∈ (psdSystem d).cone s ∨ A ∈ (pptSystem d).cone s) := by
  intro h
  have hmem : clpSectionMatrix d hd 0 2 ∈ (clpSystem d hd).cone 2 :=
    (mem_clpSystem_two_iff d hd 0 2).mpr (by norm_num)
  rcases h 2 _ hmem with h1 | h2
  · have := (mem_psdSystem_two_iff d hd 0 2).mp h1; norm_num at this
  · have := (mem_pptSystem_two_iff d hd 0 2).mp h2; norm_num at this

/-- $\mathcal{C}$ is not contained in $\mathrm{Psd}_d$. -/
theorem not_clpSystem_le_psdSystem (d : ℕ) (hd : 2 ≤ d) : ¬ (clpSystem d hd ≤ psdSystem d) := by
  intro hle
  have hmem : clpSectionMatrix d hd 0 2 ∈ (psdSystem d).cone 2 :=
    hle 2 ((mem_clpSystem_two_iff d hd 0 2).mpr (by norm_num))
  have := (mem_psdSystem_two_iff d hd 0 2).mp hmem
  norm_num at this

/-- $\mathcal{C}$ is not contained in $\mathrm{Psd}_d^\Gamma$. -/
theorem not_clpSystem_le_pptSystem (d : ℕ) (hd : 2 ≤ d) : ¬ (clpSystem d hd ≤ pptSystem d) := by
  intro hle
  have hmem : clpSectionMatrix d hd 0 2 ∈ (pptSystem d).cone 2 :=
    hle 2 ((mem_clpSystem_two_iff d hd 0 2).mpr (by norm_num))
  have := (mem_pptSystem_two_iff d hd 0 2).mp hmem
  norm_num at this

/-- $\mathrm{Psd}_d$ is not contained in $\mathcal{C}$ (witnessed by $A(\sqrt{3}, \sqrt{2})$). -/
theorem not_psdSystem_le_clpSystem (d : ℕ) (hd : 2 ≤ d) : ¬ (psdSystem d ≤ clpSystem d hd) := by
  intro hle
  have hmem : clpSectionMatrix d hd (Real.sqrt 3) (Real.sqrt 2) ∈ (psdSystem d).cone 2 :=
    (mem_psdSystem_two_iff d hd (Real.sqrt 3) (Real.sqrt 2)).mpr
      ⟨by rw [Real.sq_sqrt (by norm_num)], by rw [Real.sq_sqrt (by norm_num)]⟩
  have hclp := (mem_clpSystem_two_iff d hd (Real.sqrt 3) (Real.sqrt 2)).mp (hle 2 hmem)
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hclp
  norm_num at hclp

/-- $\mathrm{Psd}_d^\Gamma$ is not contained in $\mathcal{C}$
(witnessed by $A(\sqrt{2}, \sqrt{3})$). -/
theorem not_pptSystem_le_clpSystem (d : ℕ) (hd : 2 ≤ d) : ¬ (pptSystem d ≤ clpSystem d hd) := by
  intro hle
  have hmem : clpSectionMatrix d hd (Real.sqrt 2) (Real.sqrt 3) ∈ (pptSystem d).cone 2 :=
    (mem_pptSystem_two_iff d hd (Real.sqrt 2) (Real.sqrt 3)).mpr
      ⟨by rw [Real.sq_sqrt (by norm_num)], by rw [Real.sq_sqrt (by norm_num)]⟩
  have hclp := (mem_clpSystem_two_iff d hd (Real.sqrt 2) (Real.sqrt 3)).mp (hle 2 hmem)
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hclp
  norm_num at hclp

/-- The Cheung–Li–Poon map `clpMap d hd` ($d \ge 2$) is not an easy matrix isometry. -/
theorem not_isEasyMatrixIsometry_clpMap (d : ℕ) (hd : 2 ≤ d) :
    ¬ Matrix.IsEasyMatrixIsometry (clpMap d hd) := by
  intro heasy
  have ht := (easyMatrixIsometry_tfae_operatorSystem (clpMap_isHermitianOrderIso d hd)).out 3 1
  rcases ht.mp heasy with h | h
  · exact not_clpSystem_le_psdSystem d hd h
  · exact not_clpSystem_le_pptSystem d hd h

end Papers.arxiv_2301_11054

end
