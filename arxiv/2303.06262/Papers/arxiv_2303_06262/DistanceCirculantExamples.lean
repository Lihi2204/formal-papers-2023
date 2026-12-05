module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cervantes, Mike Krebs, "Chromatic
   numbers of Cayley graphs of abelian groups: A matrix method", arXiv:2303.06262,
   https://arxiv.org/abs/2303.06262, DOI: https://doi.org/10.1016/j.laa.2023.07.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06262.Defs
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import PaperLib.LinearAlgebra.Matrix.ElementaryOps

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-!
# Distance Graph and Circulant Graph Examples (Section 2.1)

This module formalizes the remaining Section 2.1 examples of Cervantes and Krebs
(*Chromatic numbers of Cayley graphs of abelian groups: A matrix method*, `arXiv:2303.06262`)
under standard Lean axioms:

- `\label{example-circulant}`: isomorphism `Cay(ℤ₃₅, {±6, ±10}) ≅ [[5, 0], [4, 7]]^SACG`.
- `\label{example-MX}`: disproof of the claimed kernel equality for the Zhu `{6, 10, 25}` matrix
  `[[5, 0], [-12, 5], [6, -2]]` under `e₁ ↦ 6, e₂ ↦ 10, e₃ ↦ 25`, together with both sharp
  repairs (negating `e₁ ↦ -6` in `φ` or negating the `(0, 0)` entry to `-5`).
- `\label{example-arbitrary-distance-graph}`: forward Heuberger matrix construction for arbitrary
  integer distance graphs `Cay(ℤ, {±a₁, ..., ±a_{r+1}})` (`r ≥ 2`) and its converse via the
  generalized cross product and rectangular integer Smith normal form.
- `\label{example-arbitrary-circulant-graph}`: forward Heuberger matrix construction for arbitrary
  circulant graphs, its converse via adjugates and the distance-graph converse, the coprime
  determinant gcd remark, and the SNF minor-gcd equivalence remark.
-/

public section

namespace Papers.arxiv_2303_06262

open Matrix

/-! ### Private Bezout, GCD, and summation helpers -/

section Helpers

private lemma exists_sum_mul_eq_finset_gcd {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    ∃ c : ι → ℤ, ∑ i ∈ s, a i * c i = ((s.gcd (fun i ↦ (a i).natAbs) : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨c₀, hc₀⟩ := ih
    let g₀ : ℕ := s.gcd (fun i ↦ (a i).natAbs)
    let p : ℤ := Int.gcdA (a x) (g₀ : ℤ)
    let q : ℤ := Int.gcdB (a x) (g₀ : ℤ)
    refine ⟨fun i ↦ if i = x then p else q * c₀ i, ?_⟩
    rw [Finset.sum_insert hx]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    have hsum : (∑ i ∈ s, a i * (if i = x then p else q * c₀ i)) = q * ∑ i ∈ s, a i * c₀ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ x := fun heq ↦ hx (heq ▸ hi)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
      ring
    have hbez : (Int.gcd (a x) (g₀ : ℤ) : ℤ) = a x * p + (g₀ : ℤ) * q :=
      Int.gcd_eq_gcd_ab (a x) (g₀ : ℤ)
    have hgcd_eq : Finset.gcd (insert x s) (fun i ↦ (a i).natAbs) = Int.gcd (a x) (g₀ : ℤ) := by
      rw [Finset.gcd_insert]
      simp [g₀, Int.gcd_def]
      rfl
    rw [hsum, hc₀, hgcd_eq, hbez]
    ring

private lemma closure_symmGenSet_int_eq_top {m : ℕ} (v : Fin m → ℤ)
    (hgcd : Finset.univ.gcd (fun j ↦ (v j).natAbs) = 1) :
    AddSubgroup.closure (symmGenSet v) = ⊤ := by
  obtain ⟨c, hc⟩ := exists_sum_mul_eq_finset_gcd Finset.univ v
  rw [hgcd] at hc
  rw [← stdBasisToGroup_surjective_iff]
  intro y
  refine ⟨fun j ↦ y * c j, ?_⟩
  rw [stdBasisToGroup_apply]
  calc
    ∑ k : Fin m, (y * c k) • v k = y * ∑ k : Fin m, v k * c k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mul_comm, mul_left_comm]
    _ = y * 1 := by rw [hc]; rfl
    _ = y := mul_one y

private lemma closure_symmGenSet_zmod_eq_top {m : ℕ} (n : ℕ) (v : Fin m → ℤ)
    (hgcd : Finset.univ.gcd (fun j ↦ (v j).natAbs) = 1) :
    AddSubgroup.closure (symmGenSet (fun j : Fin m ↦ (v j : ZMod n))) = ⊤ := by
  obtain ⟨c, hc⟩ := exists_sum_mul_eq_finset_gcd Finset.univ v
  rw [hgcd] at hc
  rw [← stdBasisToGroup_surjective_iff]
  intro y
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
  refine ⟨fun j ↦ k * c j, ?_⟩
  rw [stdBasisToGroup_apply]
  have hcast : (∑ j : Fin m, (k * c j) • (v j : ZMod n)) =
      ((k * ∑ j : Fin m, v j * c j : ℤ) : ZMod n) := by
    push_cast [zsmul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcast, hc]
  simp

private lemma eq_one_of_pos_of_finset_prod_eq_one {ι : Type*} (s : Finset ι) (d : ι → ℤ)
    (hd_pos : ∀ i ∈ s, 0 < d i) (hprod : ∏ i ∈ s, d i = 1) {i : ι} (hi : i ∈ s) :
    d i = 1 := by
  have hdvd : d i ∣ ∏ j ∈ s, d j := Finset.dvd_prod_of_mem d hi
  rw [hprod] at hdvd
  exact Int.eq_one_of_dvd_one (hd_pos i hi).le hdvd

private lemma sum_fin_eq_zero_add_one {r : ℕ} (hr : 1 ≤ r) (f : Fin (r + 1) → ℤ)
    (hf : ∀ i : Fin (r + 1), 1 < (i : ℕ) → f i = 0) :
    ∑ i : Fin (r + 1), f i = f 0 + f 1 := by
  have h1_val : ((1 : Fin (r + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < r + 1)]
  have h01 : (0 : Fin (r + 1)) ≠ 1 :=
    Fin.ne_of_val_ne (by rw [Fin.val_zero, h1_val]; omega)
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩)]
  have hzero : ∑ x ∈ (Finset.univ.erase (0 : Fin (r + 1))).erase 1, f x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ hf x ?_
    have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hne0 : (x : ℕ) ≠ 0 := fun h ↦ hx0 (Fin.ext (by simp [h]))
    have hne1 : (x : ℕ) ≠ 1 := fun h ↦ hx1 (Fin.ext (h.trans h1_val.symm))
    omega
  rw [hzero, add_zero]

end Helpers

/-! ### Example 1: Heuberger circulant `Cay(ℤ₃₅, {±6, ±10})` (`\label{example-circulant}`) -/

section ExampleCirculant

/-- The `2 × 2` integer Heuberger matrix representing `Cay(ℤ₃₅, {±6, ±10})`. -/
def heubergerCirculant35Matrix : Matrix (Fin 2) (Fin 2) ℤ :=
  !![5, 0; 4, 7]

/-- Definitional unfolding of `heubergerCirculant35Matrix`. -/
theorem heubergerCirculant35Matrix_def :
    heubergerCirculant35Matrix = !![(5 : ℤ), 0; 4, 7] := by rfl

/-- Entrywise evaluation of `heubergerCirculant35Matrix`. -/
@[simp] theorem heubergerCirculant35Matrix_apply (i j : Fin 2) :
    heubergerCirculant35Matrix i j = ![![(5 : ℤ), 0], ![4, 7]] i j := by rfl

private lemma symmGenSet_circulant35 :
    symmGenSet ![(6 : ZMod 35), 10] = {(6 : ZMod 35), -6, 10, -10} := by
  ext x
  simp [mem_symmGenSet_iff, Fin.exists_fin_two, or_assoc]

private lemma closure_symmGenSet_circulant35 :
    AddSubgroup.closure (symmGenSet ![(6 : ZMod 35), 10]) = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro x
  have h1 : (1 : ZMod 35) ∈ AddSubgroup.closure (symmGenSet ![(6 : ZMod 35), 10]) := by
    have h6 : (6 : ZMod 35) ∈ AddSubgroup.closure (symmGenSet ![(6 : ZMod 35), 10]) :=
      AddSubgroup.subset_closure ((mem_symmGenSet_iff _ _).mpr ⟨0, Or.inl rfl⟩)
    have hmul : (6 : ℤ) • (6 : ZMod 35) = 1 := by decide
    rw [← hmul]
    exact AddSubgroup.zsmul_mem _ h6 6
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  simpa using AddSubgroup.zsmul_mem _ h1 k

private lemma heubergerSubgroup_circulant35_eq_ker :
    heubergerSubgroup heubergerCirculant35Matrix =
      (stdBasisToGroup ![(6 : ZMod 35), 10]).ker := by
  ext v
  rw [mem_heubergerSubgroup_iff, AddMonoidHom.mem_ker, stdBasisToGroup_apply, Fin.sum_univ_two,
    zsmul_eq_mul, zsmul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  have hcast : ((v 0 : ZMod 35) * 6 + (v 1 : ZMod 35) * 10 = 0) ↔
      ((v 0 * 6 + v 1 * 10 : ℤ) : ZMod 35) = 0 := by
    push_cast; rfl
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨c, hc⟩
    have hv0 : 5 * c 0 = v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
    have hv1 : 4 * c 0 + 7 * c 1 = v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
    exact ⟨2 * c 0 + 2 * c 1, by omega⟩
  · rintro ⟨k, hk⟩
    change v 0 * 6 + v 1 * 10 = 35 * k at hk
    have hdvd5 : (5 : ℤ) ∣ v 0 :=
      (by decide : IsCoprime (5 : ℤ) 6).dvd_of_dvd_mul_left ⟨7 * k - 2 * v 1, by omega⟩
    obtain ⟨c0, hc0⟩ := hdvd5
    have hdvd7 : (7 : ℤ) ∣ v 1 - 4 * c0 :=
      (by decide : IsCoprime (7 : ℤ) 10).dvd_of_dvd_mul_left ⟨5 * k - 10 * c0, by omega⟩
    obtain ⟨c1, hc1⟩ := hdvd7
    refine ⟨![c0, c1], funext fun i ↦ ?_⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> omega

/-- `Example` (`\label{example-circulant}`): the circulant graph `Cay(ℤ₃₅, {±6, ±10})` is
isomorphic to `[[5, 0], [4, 7]]^SACG`. -/
theorem example_circulant :
    Nonempty ((Digraph.addCayley (ZMod 35) {(6 : ZMod 35), -6, 10, -10}).Iso
      (heubergerGraph heubergerCirculant35Matrix)) := by
  refine ⟨(Digraph.addCayleyEquivIso (AddEquiv.refl (ZMod 35)) ?_).trans
    (heubergerIsoAddCayley ![(6 : ZMod 35), 10] heubergerCirculant35Matrix
      closure_symmGenSet_circulant35 heubergerSubgroup_circulant35_eq_ker).symm⟩
  rw [symmGenSet_circulant35]
  simp

end ExampleCirculant

/-! ### Example 2: Zhu `{6, 10, 25}` graph (`\label{example-MX}`, erratum & sharp repairs) -/

section ExampleMX

/-- The `3 × 2` integer matrix claimed in `\label{example-MX}` for `Cay(ℤ, {±6, ±10, ±25})`. -/
def zhu61025ClaimedMatrix : Matrix (Fin 3) (Fin 2) ℤ :=
  !![5, 0; -12, 5; 6, -2]

/-- Definitional unfolding of `zhu61025ClaimedMatrix`. -/
theorem zhu61025ClaimedMatrix_def :
    zhu61025ClaimedMatrix = !![(5 : ℤ), 0; -12, 5; 6, -2] := by rfl

/-- Entrywise evaluation of `zhu61025ClaimedMatrix`. -/
@[simp] theorem zhu61025ClaimedMatrix_apply (i : Fin 3) (j : Fin 2) :
    zhu61025ClaimedMatrix i j = ![![(5 : ℤ), 0], ![-12, 5], ![6, -2]] i j := by rfl

/-- Disproof witness for `\label{example-MX}`: the first column `(5, -12, 6)^t` belongs to
`heubergerSubgroup zhu61025ClaimedMatrix` but maps to `60 ≠ 0` under `e₁ ↦ 6, e₂ ↦ 10, e₃ ↦ 25`.
-/
theorem example_MX_erratum_col_not_mem_ker :
    ![(5 : ℤ), -12, 6] ∈ heubergerSubgroup zhu61025ClaimedMatrix ∧
      ![(5 : ℤ), -12, 6] ∉ (stdBasisToGroup ![(6 : ℤ), 10, 25]).ker := by
  constructor
  · have hcol : heubergerCol zhu61025ClaimedMatrix 0 = ![(5 : ℤ), -12, 6] := by
      ext i; fin_cases i <;> simp [heubergerCol_apply]
    exact hcol ▸ heubergerCol_mem_heubergerSubgroup zhu61025ClaimedMatrix 0
  · simp [AddMonoidHom.mem_ker, stdBasisToGroup_apply, Fin.sum_univ_three]

/-- Disproof of the kernel equality claimed in `\label{example-MX}` under `e₁ ↦ 6, e₂ ↦ 10,
e₃ ↦ 25`. -/
theorem example_MX_erratum_ker_ne :
    heubergerSubgroup zhu61025ClaimedMatrix ≠ (stdBasisToGroup ![(6 : ℤ), 10, 25]).ker := by
  intro heq
  obtain ⟨hmem, hnot⟩ := example_MX_erratum_col_not_mem_ker
  exact hnot (heq ▸ hmem)

private lemma symmGenSet_6_10_25 (s : ℤ) (hs : s = 6 ∨ s = -6) :
    symmGenSet ![s, 10, 25] = {(6 : ℤ), -6, 10, -10, 25, -25} := by
  ext x
  rcases hs with rfl | rfl <;> simp [mem_symmGenSet_iff, Fin.exists_fin_succ] <;> tauto

private lemma closure_symmGenSet_6_10_25 :
    AddSubgroup.closure ({(6 : ℤ), -6, 10, -10, 25, -25} : Set ℤ) = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro x
  have h1 : (1 : ℤ) ∈ AddSubgroup.closure ({(6 : ℤ), -6, 10, -10, 25, -25} : Set ℤ) := by
    have h6 : (6 : ℤ) ∈ AddSubgroup.closure ({(6 : ℤ), -6, 10, -10, 25, -25} : Set ℤ) :=
      AddSubgroup.subset_closure (by simp)
    have h25 : (25 : ℤ) ∈ AddSubgroup.closure ({(6 : ℤ), -6, 10, -10, 25, -25} : Set ℤ) :=
      AddSubgroup.subset_closure (by simp)
    rw [show (1 : ℤ) = 25 + (-4 : ℤ) • (6 : ℤ) by norm_num]
    exact AddSubgroup.add_mem _ h25 (AddSubgroup.zsmul_mem _ h6 (-4))
  simpa using AddSubgroup.zsmul_mem _ h1 x

/-- Sharp repair 1 for `\label{example-MX}`: negating the first generator image to `e₁ ↦ -6,
e₂ ↦ 10, e₃ ↦ 25` equates `heubergerSubgroup zhu61025ClaimedMatrix` with `ker φ'`, yielding the
claimed isomorphism `Cay(ℤ, {±6, ±10, ±25}) ≅ zhu61025ClaimedMatrix^SACG`. -/
theorem example_MX_repaired_hom :
    heubergerSubgroup zhu61025ClaimedMatrix = (stdBasisToGroup ![(-6 : ℤ), 10, 25]).ker ∧
      Nonempty ((Digraph.addCayley ℤ {(6 : ℤ), -6, 10, -10, 25, -25}).Iso
        (heubergerGraph zhu61025ClaimedMatrix)) := by
  have hker : heubergerSubgroup zhu61025ClaimedMatrix =
      (stdBasisToGroup ![(-6 : ℤ), 10, 25]).ker := by
    ext v
    rw [mem_heubergerSubgroup_iff, AddMonoidHom.mem_ker, stdBasisToGroup_apply,
      Fin.sum_univ_three]
    constructor
    · rintro ⟨c, hc⟩
      have hv0 : 5 * c 0 = v 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
      have hv1 : -12 * c 0 + 5 * c 1 = v 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
      have hv2 : 6 * c 0 + -(2 * c 1) = v 2 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
      omega
    · intro hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] at hv
      have hdvd5_0 : (5 : ℤ) ∣ v 0 :=
        (by decide : IsCoprime (5 : ℤ) (-6)).dvd_of_dvd_mul_left ⟨-2 * v 1 - 5 * v 2, by omega⟩
      obtain ⟨c0, hc0⟩ := hdvd5_0
      have hdvd5_1 : (5 : ℤ) ∣ v 1 + 12 * c0 :=
        (by decide : IsCoprime (5 : ℤ) 2).dvd_of_dvd_mul_left ⟨6 * c0 - v 2, by omega⟩
      obtain ⟨c1, hc1⟩ := hdvd5_1
      refine ⟨![c0, c1], funext fun i ↦ ?_⟩
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> omega
  refine ⟨hker, ?_⟩
  have hgen : AddSubgroup.closure (symmGenSet ![(-6 : ℤ), 10, 25]) = ⊤ := by
    rw [symmGenSet_6_10_25 (-6) (Or.inr rfl), closure_symmGenSet_6_10_25]
  refine ⟨(Digraph.addCayleyEquivIso (AddEquiv.refl ℤ) ?_).trans
    (heubergerIsoAddCayley ![(-6 : ℤ), 10, 25] zhu61025ClaimedMatrix hgen hker).symm⟩
  rw [symmGenSet_6_10_25 (-6) (Or.inr rfl)]; simp

/-- Repaired `3 × 2` Heuberger matrix for `Cay(ℤ, {±6, ±10, ±25})` under the original
homomorphism `e₁ ↦ 6, e₂ ↦ 10, e₃ ↦ 25` (negating row `0`). -/
def zhu61025RepairedMatrix : Matrix (Fin 3) (Fin 2) ℤ :=
  !![-5, 0; -12, 5; 6, -2]

/-- Definitional unfolding of `zhu61025RepairedMatrix`. -/
theorem zhu61025RepairedMatrix_def :
    zhu61025RepairedMatrix = !![(-5 : ℤ), 0; -12, 5; 6, -2] := by rfl

/-- Entrywise evaluation of `zhu61025RepairedMatrix`. -/
@[simp] theorem zhu61025RepairedMatrix_apply (i : Fin 3) (j : Fin 2) :
    zhu61025RepairedMatrix i j = ![![(-5 : ℤ), 0], ![-12, 5], ![6, -2]] i j := by rfl

/-- Sharp repair 2 for `\label{example-MX}`: negating row `0` in `zhu61025ClaimedMatrix`
aligns `heubergerSubgroup zhu61025RepairedMatrix` with the kernel of `e₁ ↦ 6, e₂ ↦ 10, e₃ ↦ 25`
and yields `Cay(ℤ, {±6, ±10, ±25}) ≅ zhu61025RepairedMatrix^SACG`. -/
theorem example_MX_repaired_matrix :
    heubergerSubgroup zhu61025RepairedMatrix = (stdBasisToGroup ![(6 : ℤ), 10, 25]).ker ∧
      Nonempty ((Digraph.addCayley ℤ {(6 : ℤ), -6, 10, -10, 25, -25}).Iso
        (heubergerGraph zhu61025RepairedMatrix)) := by
  have hker : heubergerSubgroup zhu61025RepairedMatrix =
      (stdBasisToGroup ![(6 : ℤ), 10, 25]).ker := by
    ext v
    rw [mem_heubergerSubgroup_iff, AddMonoidHom.mem_ker, stdBasisToGroup_apply,
      Fin.sum_univ_three]
    constructor
    · rintro ⟨c, hc⟩
      have hv0 : -5 * c 0 = v 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
      have hv1 : -12 * c 0 + 5 * c 1 = v 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
      have hv2 : 6 * c 0 + -(2 * c 1) = v 2 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
      omega
    · intro hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] at hv
      have hdvd5_0 : (5 : ℤ) ∣ v 0 :=
        (by decide : IsCoprime (5 : ℤ) 6).dvd_of_dvd_mul_left ⟨-2 * v 1 - 5 * v 2, by omega⟩
      obtain ⟨c0, hc0⟩ := hdvd5_0
      have hdvd5_1 : (5 : ℤ) ∣ v 1 - 12 * c0 :=
        (by decide : IsCoprime (5 : ℤ) 2).dvd_of_dvd_mul_left ⟨-6 * c0 - v 2, by omega⟩
      obtain ⟨c1, hc1⟩ := hdvd5_1
      refine ⟨![-c0, c1], funext fun i ↦ ?_⟩
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> omega
  refine ⟨hker, ?_⟩
  have hgen : AddSubgroup.closure (symmGenSet ![(6 : ℤ), 10, 25]) = ⊤ := by
    rw [symmGenSet_6_10_25 6 (Or.inl rfl), closure_symmGenSet_6_10_25]
  refine ⟨(Digraph.addCayleyEquivIso (AddEquiv.refl ℤ) ?_).trans
    (heubergerIsoAddCayley ![(6 : ℤ), 10, 25] zhu61025RepairedMatrix hgen hker).symm⟩
  rw [symmGenSet_6_10_25 6 (Or.inl rfl)]; simp

end ExampleMX

/-! ### Example 3: Arbitrary integer distance graphs (`\label{example-arbitrary-distance-graph}`) -/

section ExampleArbitraryDistanceGraph

/-- Prefix greatest common divisor `g_{k+1} = gcd(a₀, ..., a_k)` (with 0-based index `k`). -/
def prefixGcd {r : ℕ} (a : Fin (r + 1) → ℤ) (k : ℕ) : ℤ :=
  (((Finset.univ.filter fun i : Fin (r + 1) ↦ (i : ℕ) ≤ k).gcd
    fun i ↦ (a i).natAbs : ℕ) : ℤ)

/-- Definitional unfolding of `prefixGcd`. -/
theorem prefixGcd_def {r : ℕ} (a : Fin (r + 1) → ℤ) (k : ℕ) :
    prefixGcd a k =
      (((Finset.univ.filter fun i : Fin (r + 1) ↦ (i : ℕ) ≤ k).gcd
        fun i ↦ (a i).natAbs : ℕ) : ℤ) := by rfl

private lemma prefixGcd_nonneg {r : ℕ} (a : Fin (r + 1) → ℤ) (k : ℕ) : 0 ≤ prefixGcd a k :=
  Int.natCast_nonneg _

private lemma prefixGcd_dvd_apply {r : ℕ} (a : Fin (r + 1) → ℤ) {k : ℕ} {i : Fin (r + 1)}
    (hi : (i : ℕ) ≤ k) : prefixGcd a k ∣ a i :=
  Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr
    (Finset.gcd_dvd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)))

private lemma prefixGcd_pos {r : ℕ} {a : Fin (r + 1) → ℤ} (ha : ∀ i, 0 < a i) (k : ℕ) :
    0 < prefixGcd a k := by
  have hdvd : prefixGcd a k ∣ a 0 := prefixGcd_dvd_apply a (Nat.zero_le k)
  refine lt_of_le_of_ne (prefixGcd_nonneg a k) (fun h0 ↦ ?_)
  rw [← h0, zero_dvd_iff] at hdvd
  exact (ha 0).ne' hdvd

private lemma prefixGcd_dvd_prefixGcd {r : ℕ} (a : Fin (r + 1) → ℤ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    prefixGcd a k₂ ∣ prefixGcd a k₁ :=
  Int.ofNat_dvd.mpr (Finset.dvd_gcd fun i hi ↦
    Finset.gcd_dvd (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, le_trans (Finset.mem_filter.mp hi).2 hk⟩))

private lemma isCoprime_prefixGcd_div {r : ℕ} {a : Fin (r + 1) → ℤ} (ha : ∀ i, 0 < a i)
    {k : ℕ} (hk : k + 1 ≤ r) :
    IsCoprime (prefixGcd a k / prefixGcd a (k + 1))
      (a ⟨k + 1, by omega⟩ / prefixGcd a (k + 1)) := by
  let g := prefixGcd a (k + 1)
  have hg_pos : 0 < g := prefixGcd_pos ha (k + 1)
  let q := prefixGcd a k / g
  let b := a ⟨k + 1, by omega⟩ / g
  have hmul_k : ((Int.gcd q b : ℕ) : ℤ) * g ∣ prefixGcd a k := by
    have h1 := mul_dvd_mul_right (Int.gcd_dvd_left q b) g
    rwa [Int.ediv_mul_cancel (prefixGcd_dvd_prefixGcd a (Nat.le_succ k))] at h1
  have hmul_a : ((Int.gcd q b : ℕ) : ℤ) * g ∣ a ⟨k + 1, by omega⟩ := by
    have h1 := mul_dvd_mul_right (Int.gcd_dvd_right q b) g
    rwa [Int.ediv_mul_cancel (prefixGcd_dvd_apply a le_rfl)] at h1
  have hdvd_nat : Int.gcd q b * g.natAbs ∣ g.natAbs := by
    have hdvd_gcd : Int.gcd q b * g.natAbs ∣
        (Finset.univ.filter fun i : Fin (r + 1) ↦ (i : ℕ) ≤ k + 1).gcd
          (fun i ↦ (a i).natAbs) := by
      refine Finset.dvd_gcd fun i hi ↦ Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr ?_)
      push_cast
      rw [abs_of_nonneg hg_pos.le]
      rcases Nat.lt_or_eq_of_le (Finset.mem_filter.mp hi).2 with hlt | heq
      · exact dvd_trans hmul_k (prefixGcd_dvd_apply a (Nat.lt_succ_iff.mp hlt))
      · exact (Fin.ext heq : i = ⟨k + 1, by omega⟩) ▸ hmul_a
    simpa [g, prefixGcd_def] using hdvd_gcd
  rw [Int.isCoprime_iff_gcd_eq_one]
  refine Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_right (Int.natAbs_pos.mpr hg_pos.ne')).mp ?_)
  simpa [one_mul] using hdvd_nat

private lemma isCoprime_prefixGcd_zero_one {r : ℕ} (hr : 1 ≤ r) {a : Fin (r + 1) → ℤ}
    (ha : ∀ i, 0 < a i) :
    IsCoprime (a 0 / prefixGcd a 1) (a 1 / prefixGcd a 1) := by
  have h0 : prefixGcd a 0 = a 0 := by
    have hfilt : (Finset.univ.filter fun i : Fin (r + 1) ↦ (i : ℕ) ≤ 0) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_zero, Nat.le_zero]
    rw [prefixGcd_def, hfilt, Finset.gcd_singleton]
    simp [(ha 0).le]
  have h1 : (⟨1, by omega⟩ : Fin (r + 1)) = 1 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < r + 1)])
  have hdiv := isCoprime_prefixGcd_div ha (k := 0) hr
  rwa [h0, h1] at hdiv

/-- The `(r + 1) × r` Heuberger matrix constructed in `\label{example-arbitrary-distance-graph}`
for an integer distance graph `Cay(ℤ, {±a₁, ..., ±a_{r+1}})`. -/
def arbitraryDistanceMatrix (r : ℕ) (a : Fin (r + 1) → ℤ)
    (u : Fin (r + 1) → Fin r → ℤ) : Matrix (Fin (r + 1)) (Fin r) ℤ :=
  Matrix.of fun i j ↦
    if (j : ℕ) = 0 then
      if (i : ℕ) = 0 then a 1 / prefixGcd a 1
      else if (i : ℕ) = 1 then -(a 0 / prefixGcd a 1)
      else 0
    else
      if (i : ℕ) ≤ (j : ℕ) then -u i j
      else if (i : ℕ) = (j : ℕ) + 1 then prefixGcd a (j : ℕ) / prefixGcd a ((j : ℕ) + 1)
      else 0

/-- Definitional unfolding of `arbitraryDistanceMatrix`. -/
theorem arbitraryDistanceMatrix_def (r : ℕ) (a : Fin (r + 1) → ℤ)
    (u : Fin (r + 1) → Fin r → ℤ) :
    arbitraryDistanceMatrix r a u = Matrix.of fun (i : Fin (r + 1)) (j : Fin r) ↦
      if (j : ℕ) = 0 then
        if (i : ℕ) = 0 then a 1 / prefixGcd a 1
        else if (i : ℕ) = 1 then -(a 0 / prefixGcd a 1)
        else 0
      else
        if (i : ℕ) ≤ (j : ℕ) then -u i j
        else if (i : ℕ) = (j : ℕ) + 1 then prefixGcd a (j : ℕ) / prefixGcd a ((j : ℕ) + 1)
        else 0 := by rfl

/-- Entrywise evaluation of `arbitraryDistanceMatrix`. -/
@[simp] theorem arbitraryDistanceMatrix_apply (r : ℕ) (a : Fin (r + 1) → ℤ)
    (u : Fin (r + 1) → Fin r → ℤ) (i : Fin (r + 1)) (j : Fin r) :
    arbitraryDistanceMatrix r a u i j =
      if (j : ℕ) = 0 then
        if (i : ℕ) = 0 then a 1 / prefixGcd a 1
        else if (i : ℕ) = 1 then -(a 0 / prefixGcd a 1)
        else 0
      else
        if (i : ℕ) ≤ (j : ℕ) then -u i j
        else if (i : ℕ) = (j : ℕ) + 1 then prefixGcd a (j : ℕ) / prefixGcd a ((j : ℕ) + 1)
        else 0 := by rfl

/-- Existence of integer Bezout coefficients `u` satisfying the column equations of
`\label{example-arbitrary-distance-graph}` for any integer tuple `a`. -/
theorem exists_bezout_arbitraryDistance {r : ℕ} (a : Fin (r + 1) → ℤ) :
    ∃ u : Fin (r + 1) → Fin r → ℤ,
      ∀ (j : Fin r), 1 ≤ (j : ℕ) →
        ∑ i : Fin (r + 1), (if (i : ℕ) ≤ (j : ℕ) then a i * u i j else 0) =
          a ⟨(j : ℕ) + 1, by omega⟩ * (prefixGcd a (j : ℕ) / prefixGcd a ((j : ℕ) + 1)) := by
  have hex : ∀ j : Fin r, ∃ c : Fin (r + 1) → ℤ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) ↦ (i : ℕ) ≤ (j : ℕ)), a i * c i =
        prefixGcd a (j : ℕ) :=
    fun j ↦ exists_sum_mul_eq_finset_gcd _ a
  choose c hc using hex
  refine ⟨fun i j ↦ c j i * (a ⟨(j : ℕ) + 1, by omega⟩ / prefixGcd a ((j : ℕ) + 1)), ?_⟩
  intro j _
  let g := prefixGcd a ((j : ℕ) + 1)
  have hg_dvd_j : g ∣ prefixGcd a (j : ℕ) := prefixGcd_dvd_prefixGcd a (Nat.le_succ _)
  have hg_dvd_a : g ∣ a ⟨(j : ℕ) + 1, by omega⟩ := prefixGcd_dvd_apply a le_rfl
  rw [← Finset.sum_filter]
  calc
    ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) ↦ (i : ℕ) ≤ (j : ℕ)),
        a i * (c j i * (a ⟨(j : ℕ) + 1, by omega⟩ / g))
        = (∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) ↦ (i : ℕ) ≤ (j : ℕ)), a i * c j i) *
            (a ⟨(j : ℕ) + 1, by omega⟩ / g) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (prefixGcd a (j : ℕ) / g * g) * (a ⟨(j : ℕ) + 1, by omega⟩ / g) := by
          rw [hc j, Int.ediv_mul_cancel hg_dvd_j]
    _ = (a ⟨(j : ℕ) + 1, by omega⟩ / g * g) * (prefixGcd a (j : ℕ) / g) := by ring
    _ = a ⟨(j : ℕ) + 1, by omega⟩ * (prefixGcd a (j : ℕ) / g) := by
          rw [Int.ediv_mul_cancel hg_dvd_a]

private lemma arbitraryDistanceMatrix_col_dot_a {r : ℕ} (a : Fin (r + 1) → ℤ)
    (u : Fin (r + 1) → Fin r → ℤ) {j : Fin r} (hj : 1 ≤ (j : ℕ)) :
    (∑ i : Fin (r + 1), heubergerCol (arbitraryDistanceMatrix r a u) j i • a i) =
      -(∑ i : Fin (r + 1), if (i : ℕ) ≤ (j : ℕ) then a i * u i j else 0) +
        a ⟨(j : ℕ) + 1, by omega⟩ *
          (prefixGcd a (j : ℕ) / prefixGcd a ((j : ℕ) + 1)) := by
  have hj0 : (j : ℕ) ≠ 0 := by omega
  let i₁ : Fin (r + 1) := ⟨(j : ℕ) + 1, by omega⟩
  have hterm : ∀ i : Fin (r + 1),
      heubergerCol (arbitraryDistanceMatrix r a u) j i • a i =
        (if (i : ℕ) ≤ (j : ℕ) then -(a i * u i j) else 0) +
          (if i = i₁ then
            a i₁ * (prefixGcd a (j : ℕ) / prefixGcd a ((j : ℕ) + 1)) else 0) := by
    intro i
    rw [heubergerCol_apply, arbitraryDistanceMatrix_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hj0 h)), smul_eq_mul]
    by_cases hle : (i : ℕ) ≤ (j : ℕ)
    · have hne : i ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₁] at hv; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), add_zero]
      ring
    · by_cases heq : (i : ℕ) = (j : ℕ) + 1
      · have hi_eq : i = i₁ := Fin.ext heq
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi_eq)), zero_add, hi_eq, mul_comm]
      · have hne : i ≠ i₁ := fun h ↦ heq (congrArg Fin.val h)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (heq h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), zero_add, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ i₁)))]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- Kernel characterization for `\label{example-arbitrary-distance-graph}` (forward construction):
`heubergerSubgroup (arbitraryDistanceMatrix r a u) = (stdBasisToGroup a).ker`. -/
theorem heubergerSubgroup_arbitraryDistanceMatrix {r : ℕ} (hr : 2 ≤ r) (a : Fin (r + 1) → ℤ)
    (ha_pos : ∀ i, 0 < a i) (u : Fin (r + 1) → Fin r → ℤ)
    (hu : ∀ (j : Fin r), 1 ≤ (j : ℕ) →
      ∑ i : Fin (r + 1), (if (i : ℕ) ≤ (j : ℕ) then a i * u i j else 0) =
        a ⟨(j : ℕ) + 1, by omega⟩ * (prefixGcd a (j : ℕ) / prefixGcd a ((j : ℕ) + 1))) :
    heubergerSubgroup (arbitraryDistanceMatrix r a u) = (stdBasisToGroup a).ker := by
  have h1_val : ((1 : Fin (r + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < r + 1)]
  refine le_antisymm ?_ ?_
  · rw [heubergerSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, stdBasisToGroup_apply]
    by_cases hj0 : (j : ℕ) = 0
    · have hsum := sum_fin_eq_zero_add_one (by omega : 1 ≤ r)
        (fun i ↦ heubergerCol (arbitraryDistanceMatrix r a u) j i • a i) fun x hx ↦ by
          have hx0 : (x : ℕ) ≠ 0 := by omega
          have hx1 : (x : ℕ) ≠ 1 := by omega
          simp [heubergerCol_apply, hj0, hx0, hx1]
      rw [hsum]
      simp only [heubergerCol_apply, arbitraryDistanceMatrix_apply, hj0, Fin.val_zero,
        h1_val, smul_eq_mul, ↓reduceIte, one_ne_zero]
      have hg1_dvd0 : prefixGcd a 1 ∣ a 0 := prefixGcd_dvd_apply a (by simp)
      have hg1_dvd1 : prefixGcd a 1 ∣ a 1 := prefixGcd_dvd_apply a (le_of_eq h1_val)
      calc
        (a 1 / prefixGcd a 1) * a 0 + -(a 0 / prefixGcd a 1) * a 1
            = (a 1 / prefixGcd a 1) * (a 0 / prefixGcd a 1 * prefixGcd a 1) -
                (a 0 / prefixGcd a 1) * (a 1 / prefixGcd a 1 * prefixGcd a 1) := by
              rw [Int.ediv_mul_cancel hg1_dvd0, Int.ediv_mul_cancel hg1_dvd1]; ring
        _ = 0 := by ring
    · have hj_ge : 1 ≤ (j : ℕ) := Nat.one_le_iff_ne_zero.mpr hj0
      rw [arbitraryDistanceMatrix_col_dot_a a u hj_ge, hu j hj_ge]
      ring
  · intro y hy
    have hclaim : ∀ k : ℕ, 1 ≤ k → k ≤ r →
        ∀ z : Fin (r + 1) → ℤ, z ∈ (stdBasisToGroup a).ker →
          (∀ i : Fin (r + 1), k < (i : ℕ) → z i = 0) →
          z ∈ heubergerSubgroup (arbitraryDistanceMatrix r a u) := by
      intro k
      induction k with
      | zero => intro hk1; omega
      | succ k ih =>
        intro hk1 hkr z hz hvan
        rw [AddMonoidHom.mem_ker, stdBasisToGroup_apply] at hz
        by_cases hk0 : k = 0
        · subst hk0
          have hz_eq : z 0 * a 0 + z 1 * a 1 = 0 := by
            have hsum := sum_fin_eq_zero_add_one (by omega : 1 ≤ r) (fun i ↦ z i • a i)
              fun x hx ↦ by simp [hvan x hx]
            rw [hsum, smul_eq_mul, smul_eq_mul] at hz
            exact hz
          let g := prefixGcd a 1
          have hg_pos : 0 < g := prefixGcd_pos ha_pos 1
          have hq0_eq : a 0 = (a 0 / g) * g :=
            (Int.ediv_mul_cancel (prefixGcd_dvd_apply a (by simp))).symm
          have hq1_eq : a 1 = (a 1 / g) * g :=
            (Int.ediv_mul_cancel (prefixGcd_dvd_apply a (le_of_eq h1_val))).symm
          have hq1_ne : a 1 / g ≠ 0 := fun h0 ↦ by
            rw [h0, zero_mul] at hq1_eq; exact (ha_pos 1).ne' hq1_eq
          have hred : z 0 * (a 0 / g) + z 1 * (a 1 / g) = 0 := by
            have hmul : (z 0 * (a 0 / g) + z 1 * (a 1 / g)) * g = 0 := by
              calc
                (z 0 * (a 0 / g) + z 1 * (a 1 / g)) * g
                    = z 0 * ((a 0 / g) * g) + z 1 * ((a 1 / g) * g) := by ring
                _ = z 0 * a 0 + z 1 * a 1 := by rw [← hq0_eq, ← hq1_eq]
                _ = 0 := hz_eq
            exact (mul_eq_zero.mp hmul).resolve_right hg_pos.ne'
          have hdvd_z0 : a 1 / g ∣ z 0 :=
            (isCoprime_prefixGcd_zero_one (by omega) ha_pos).symm.dvd_of_dvd_mul_right
              ⟨-z 1, by linarith⟩
          obtain ⟨c, hc⟩ := hdvd_z0
          have hz1_eq : z 1 = c * -(a 0 / g) := by
            have hmul : (z 1 + c * (a 0 / g)) * (a 1 / g) = 0 := by
              calc
                (z 1 + c * (a 0 / g)) * (a 1 / g)
                    = ((a 1 / g) * c) * (a 0 / g) + z 1 * (a 1 / g) := by ring
                _ = z 0 * (a 0 / g) + z 1 * (a 1 / g) := by rw [← hc]
                _ = 0 := hred
            linarith [(mul_eq_zero.mp hmul).resolve_right hq1_ne]
          let j0 : Fin r := ⟨0, by omega⟩
          have hz_col : z = c • heubergerCol (arbitraryDistanceMatrix r a u) j0 := by
            ext i
            have hj0_val : (j0 : ℕ) = 0 := rfl
            simp only [Pi.smul_apply, smul_eq_mul, heubergerCol_apply,
              arbitraryDistanceMatrix_apply]
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj0_val))]
            by_cases hi0 : (i : ℕ) = 0
            · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi0)),
                show i = 0 from Fin.ext (hi0.trans (Fin.val_zero _).symm), hc]
              ring
            · by_cases hi1 : (i : ℕ) = 1
              · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi0 h)),
                  ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi1)),
                  show i = 1 from Fin.ext (hi1.trans h1_val.symm), hz1_eq]
              · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi0 h)),
                  ite_eq_right_iff.mpr (fun h ↦ False.elim (hi1 h)), mul_zero,
                  hvan i (by omega)]
          exact hz_col ▸ AddSubgroup.zsmul_mem _ (heubergerCol_mem_heubergerSubgroup _ j0) c
        · have hk1' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          let i₀ : Fin (r + 1) := ⟨k + 1, by omega⟩
          let j₀ : Fin r := ⟨k, by omega⟩
          have hj₀_ne : (j₀ : ℕ) ≠ 0 := by simp [j₀]; omega
          have hsplit : (∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) ↦ (i : ℕ) ≤ k),
              z i * a i) + z i₀ * a i₀ = 0 := by
            have hsub : (∑ i : Fin (r + 1), z i • a i) =
                (∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) ↦ (i : ℕ) ≤ k + 1),
                  z i * a i) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun i : Fin (r + 1) ↦ (i : ℕ) ≤ k + 1)]
              have hzero : (∑ i ∈ Finset.univ.filter
                  (fun i : Fin (r + 1) ↦ ¬ (i : ℕ) ≤ k + 1), z i • a i) = 0 :=
                Finset.sum_eq_zero fun i hi ↦ by
                  simp [hvan i (Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2)]
              rw [hzero, add_zero]
              simp only [smul_eq_mul]
            have hfilt_eq : Finset.univ.filter (fun i : Fin (r + 1) ↦ (i : ℕ) ≤ k + 1) =
                insert i₀ (Finset.univ.filter (fun i : Fin (r + 1) ↦ (i : ℕ) ≤ k)) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, i₀]
              omega
            have hi₀_not : i₀ ∉ Finset.univ.filter (fun i : Fin (r + 1) ↦ (i : ℕ) ≤ k) := by
              simp [i₀]
            rw [hz.symm, hsub, hfilt_eq, Finset.sum_insert hi₀_not]
            ring
          have hdvd_sum : prefixGcd a k ∣
              ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) ↦ (i : ℕ) ≤ k), z i * a i :=
            Finset.dvd_sum fun i hi ↦
              dvd_mul_of_dvd_right (prefixGcd_dvd_apply a (Finset.mem_filter.mp hi).2) _
          have hdvd_prod : prefixGcd a k ∣ z i₀ * a i₀ := by
            have heq : z i₀ * a i₀ =
                -(∑ i ∈ Finset.univ.filter (fun i : Fin (r + 1) ↦ (i : ℕ) ≤ k), z i * a i) := by
              linarith
            exact heq ▸ hdvd_sum.neg_right
          let g := prefixGcd a (k + 1)
          have hg_pos : 0 < g := prefixGcd_pos ha_pos (k + 1)
          let q := prefixGcd a k / g
          let b := a i₀ / g
          have hq_mul : q * g = prefixGcd a k :=
            Int.ediv_mul_cancel (prefixGcd_dvd_prefixGcd a (Nat.le_succ k))
          have hb_mul : b * g = a i₀ := Int.ediv_mul_cancel (prefixGcd_dvd_apply a le_rfl)
          have hqdvd : q ∣ z i₀ * b := by
            have h1 : q * g ∣ (z i₀ * b) * g := by
              simpa [hq_mul, hb_mul, mul_assoc] using hdvd_prod
            exact (Int.mul_dvd_mul_iff_right hg_pos.ne').mp h1
          obtain ⟨c, hc⟩ := (isCoprime_prefixGcd_div ha_pos hkr).dvd_of_dvd_mul_right hqdvd
          let col := heubergerCol (arbitraryDistanceMatrix r a u) j₀
          let z' := z - c • col
          have hz'_ker : z' ∈ (stdBasisToGroup a).ker := by
            have hcol_ker : col ∈ (stdBasisToGroup a).ker := by
              rw [AddMonoidHom.mem_ker, stdBasisToGroup_apply]
              dsimp only [col]
              rw [arbitraryDistanceMatrix_col_dot_a a u hk1', hu j₀ hk1']
              ring
            have hz_mem : z ∈ (stdBasisToGroup a).ker := by
              rw [AddMonoidHom.mem_ker, stdBasisToGroup_apply]
              exact hz
            exact sub_mem hz_mem (AddSubgroup.zsmul_mem _ hcol_ker c)
          have hz'_van : ∀ i : Fin (r + 1), k < (i : ℕ) → z' i = 0 := by
            intro i hi
            simp only [z', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            rcases Nat.eq_or_lt_of_le hi with heq | hgt
            · have hi_eq : i = i₀ := Fin.ext heq.symm
              have hcol_i₀ : col i₀ = q := by
                simp [col, heubergerCol_apply, arbitraryDistanceMatrix_apply, hj₀_ne, i₀, j₀, q, g]
              rw [hi_eq, hcol_i₀, hc, mul_comm, sub_self]
            · have hcol_i : col i = 0 := by
                have hnot1 : ¬ (i : ℕ) ≤ (j₀ : ℕ) := by simp [j₀]; omega
                have hnot2 : (i : ℕ) ≠ (j₀ : ℕ) + 1 := by simp [j₀]; omega
                simp [col, heubergerCol_apply, arbitraryDistanceMatrix_apply, hj₀_ne, hnot1, hnot2]
              rw [hvan i hgt, hcol_i, mul_zero, sub_zero]
          have hz'_mem := ih hk1' (by omega) z' hz'_ker hz'_van
          have hz_eq : z = z' + c • col := by ext i; simp [z']
          rw [hz_eq]
          exact add_mem hz'_mem
            (AddSubgroup.zsmul_mem _ (heubergerCol_mem_heubergerSubgroup _ j₀) c)
    exact hclaim r (by omega) le_rfl y hy (fun i hi ↦ by omega)

/-- `Example` (`\label{example-arbitrary-distance-graph}`, forward construction): for `r ≥ 2`,
positive coprime integers `a : Fin (r + 1) → ℤ`, and Bezout coefficients `u`,
`Cay(ℤ, {±a₁, ..., ±a_{r+1}})` is isomorphic to `(arbitraryDistanceMatrix r a u)^SACG`. -/
theorem example_arbitrary_distance_graph_forward {r : ℕ} (hr : 2 ≤ r) (a : Fin (r + 1) → ℤ)
    (ha_pos : ∀ i, 0 < a i)
    (hgcd : Finset.univ.gcd (fun i ↦ (a i).natAbs) = 1)
    (u : Fin (r + 1) → Fin r → ℤ)
    (hu : ∀ (j : Fin r), 1 ≤ (j : ℕ) →
      ∑ i : Fin (r + 1), (if (i : ℕ) ≤ (j : ℕ) then a i * u i j else 0) =
        a ⟨(j : ℕ) + 1, by omega⟩ * (prefixGcd a (j : ℕ) / prefixGcd a ((j : ℕ) + 1))) :
    Nonempty ((Digraph.addCayley ℤ (symmGenSet a)).Iso
      (heubergerGraph (arbitraryDistanceMatrix r a u))) :=
  ⟨(heubergerIsoAddCayley a (arbitraryDistanceMatrix r a u)
    (closure_symmGenSet_int_eq_top a hgcd)
    (heubergerSubgroup_arbitraryDistanceMatrix hr a ha_pos u hu)).symm⟩

/-- Generalized cross product of the columns of an `(r + 1) × r` integer matrix `M`:
`(genCrossProduct M) j = (-1) ^ (j + 1) * det(M with row j deleted)`. -/
def genCrossProduct {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin r) ℤ) : Fin (r + 1) → ℤ :=
  fun j ↦ (-1 : ℤ) ^ ((j : ℕ) + 1) * (M.submatrix j.succAbove id).det

/-- Definitional unfolding of `genCrossProduct`. -/
theorem genCrossProduct_def {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin r) ℤ) :
    genCrossProduct M =
      fun (j : Fin (r + 1)) ↦ (-1 : ℤ) ^ ((j : ℕ) + 1) * (M.submatrix j.succAbove id).det := by
  rfl

/-- Entrywise evaluation of `genCrossProduct`. -/
@[simp] theorem genCrossProduct_apply {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin r) ℤ)
    (j : Fin (r + 1)) :
    genCrossProduct M j = (-1 : ℤ) ^ ((j : ℕ) + 1) * (M.submatrix j.succAbove id).det := by rfl

/-- Cofactor identity: `Mᵀ *ᵥ genCrossProduct M = 0`. -/
theorem transpose_mulVec_genCrossProduct {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin r) ℤ) :
    Mᵀ *ᵥ genCrossProduct M = 0 := by
  ext k
  let N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
    Matrix.of fun i j ↦ Fin.cases (M i k) (fun t ↦ M i t) j
  have hcol : ∀ i : Fin (r + 1), N i 0 = N i k.succ := fun i ↦ by simp [N]
  have hdet0 : N.det = 0 := det_zero_of_column_eq (Fin.succ_ne_zero k).symm hcol
  have hexp := det_succ_column N 0
  have hsub (j : Fin (r + 1)) :
      N.submatrix j.succAbove (0 : Fin (r + 1)).succAbove = M.submatrix j.succAbove id := by
    ext i t; simp [N]
  have hmul : (Mᵀ *ᵥ genCrossProduct M) k = -N.det := by
    rw [hexp, mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsub j, genCrossProduct_apply]
    simp [N, pow_succ]
    ring
  rw [hmul, hdet0, neg_zero, Pi.zero_apply]

/-- Kernel characterization for `\label{example-arbitrary-distance-graph}` (converse):
if `v = genCrossProduct M` is nonzero and primitive (`gcd(v) = 1`), then
`heubergerSubgroup M = (stdBasisToGroup v).ker`. -/
theorem heubergerSubgroup_eq_ker_genCrossProduct {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin r) ℤ)
    (hv_ne : genCrossProduct M ≠ 0)
    (hv_gcd : Finset.univ.gcd (fun j ↦ (genCrossProduct M j).natAbs) = 1) :
    heubergerSubgroup M = (stdBasisToGroup (genCrossProduct M)).ker := by
  let v := genCrossProduct M
  have hMTv : Mᵀ *ᵥ v = 0 := transpose_mulVec_genCrossProduct M
  refine le_antisymm ?_ ?_
  · rw [heubergerSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, stdBasisToGroup_apply]
    have hk : (Mᵀ *ᵥ v) k = 0 := congrFun hMTv k
    dsimp only [v] at hk
    simpa [mulVec, dotProduct, heubergerCol_apply, smul_eq_mul] using hk
  · intro c hc
    rw [AddMonoidHom.mem_ker, stdBasisToGroup_apply] at hc
    have hcv : c ⬝ᵥ v = 0 := by
      dsimp only [v]
      simpa [dotProduct, smul_eq_mul] using hc
    have hminorGcd_one : Mᵀ.minorGcd = 1 := by
      refine Int.eq_one_of_dvd_one (minorGcd_nonneg Mᵀ) ?_
      have hdvd_v : ∀ j : Fin (r + 1), Mᵀ.minorGcd ∣ v j := fun j ↦ by
        have hsub : (Mᵀ.submatrix id j.succAboveEmb).det = (M.submatrix j.succAbove id).det := by
          rw [← det_transpose, transpose_submatrix, transpose_transpose]; rfl
        have h0 := minorGcd_dvd Mᵀ j.succAboveEmb
        rw [hsub] at h0
        simpa [v, genCrossProduct_apply] using h0.mul_left ((-1 : ℤ) ^ ((j : ℕ) + 1))
      have hdvd_gcd : Mᵀ.minorGcd.natAbs ∣ Finset.univ.gcd (fun j ↦ (v j).natAbs) :=
        Finset.dvd_gcd fun j _ ↦ Int.natAbs_dvd_natAbs.mpr (hdvd_v j)
      rw [hv_gcd] at hdvd_gcd
      simpa [Int.natAbs_of_nonneg (minorGcd_nonneg Mᵀ)] using Int.ofNat_dvd.mpr hdvd_gcd
    obtain ⟨rk, hrk₁, hrk₂, U, V, d, hd_pos, _, hSNF⟩ := exists_rect_smith_normal_form Mᵀ
    have hrk_eq : rk = r := by
      by_contra hne
      have hlt : rk < r := lt_of_le_of_ne hrk₁ hne
      have hzero : Mᵀ.minorGcd = 0 := by
        rw [← minorGcd_unit_mul_unit U Mᵀ V, hSNF, minorGcd_rectDiagonal_of_lt hlt d]
      rw [hminorGcd_one] at hzero
      exact one_ne_zero hzero
    subst rk
    have hprod : ∏ i : Fin r, d i = 1 := by
      rw [← minorGcd_eq_prod_of_rect_smith_normal_form (Nat.le_succ r)
        (fun i ↦ (hd_pos i).le) hSNF, hminorGcd_one]
    have hd_one : d = fun _ : Fin r ↦ (1 : ℤ) := by
      ext i
      exact eq_one_of_pos_of_finset_prod_eq_one Finset.univ d (fun j _ ↦ hd_pos j) hprod
        (Finset.mem_univ i)
    rw [hd_one] at hSNF
    let w : Fin (r + 1) → ℤ :=
      (V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) *ᵥ Pi.single (Fin.last r) 1
    let y : Fin (r + 1) → ℤ := (↑V⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) *ᵥ v
    have hdy : rectDiagonal r (r + 1) (fun _ : Fin r ↦ (1 : ℤ)) *ᵥ y = 0 := by
      calc
        rectDiagonal r (r + 1) (fun _ : Fin r ↦ (1 : ℤ)) *ᵥ y
            = ((U : Matrix (Fin r) (Fin r) ℤ) * Mᵀ *
                (V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)) *ᵥ
                ((↑V⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) *ᵥ v) := by rw [hSNF]
        _ = (U : Matrix (Fin r) (Fin r) ℤ) *ᵥ
              (Mᵀ *ᵥ (((V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) *
                (↑V⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)) *ᵥ v)) := by
              simp [Matrix.mul_assoc, mulVec_mulVec]
        _ = 0 := by simp [hMTv]
    have hy_single : y = y (Fin.last r) • Pi.single (Fin.last r) 1 := by
      ext j
      refine Fin.lastCases (by simp) (fun i ↦ ?_) j
      have hi := congrFun hdy i
      rw [rectDiagonal_mulVec_apply, dite_eq_left ⟨i.isLt, by omega⟩, one_mul,
        Pi.zero_apply] at hi
      change y i.castSucc = 0 at hi
      rw [hi, Pi.smul_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last i), smul_zero]
    have hv_eq : v = y (Fin.last r) • w := by
      calc
        v = ((V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) *
              (↑V⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)) *ᵥ v := by simp
        _ = (V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) *ᵥ y := by rw [← mulVec_mulVec]
        _ = y (Fin.last r) • w := by conv_lhs => rw [hy_single, mulVec_smul]
    have hk_ne : y (Fin.last r) ≠ 0 := fun h0 ↦
      hv_ne (by change v = 0; rw [hv_eq, h0, zero_smul])
    have hcw : c ⬝ᵥ w = 0 := by
      rw [hv_eq, dotProduct_smul, smul_eq_mul] at hcv
      exact (mul_eq_zero.mp hcv).resolve_left hk_ne
    have hVc_last : ((V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *ᵥ c) (Fin.last r) = 0 := by
      have hdot : c ⬝ᵥ w =
          ((V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *ᵥ c) (Fin.last r) := by
        dsimp only [w]
        rw [dotProduct_mulVec, dotProduct_single, mul_one, vecMul, mulVec, dotProduct, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
      exact hdot.symm.trans hcw
    let q₀ : Fin r → ℤ := fun i ↦ ((V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *ᵥ c) i.castSucc
    have hrect_q₀ : rectDiagonal (r + 1) r (fun _ : Fin r ↦ (1 : ℤ)) *ᵥ q₀ =
        (V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *ᵥ c := by
      ext j
      refine Fin.lastCases
        (by
          rw [rectDiagonal_mulVec_apply,
            dite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.lt_irrefl r (Fin.val_last r ▸ h.1))),
            hVc_last])
        (fun i ↦ by rw [rectDiagonal_mulVec_apply, dite_eq_left ⟨i.isLt, i.isLt⟩, one_mul]; rfl) j
    have hSNF_T : (V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ * M *
        (U : Matrix (Fin r) (Fin r) ℤ)ᵀ =
        rectDiagonal (r + 1) r (fun _ : Fin r ↦ (1 : ℤ)) := by
      simpa [transpose_mul, Matrix.mul_assoc, rectDiagonal_transpose] using congrArg transpose hSNF
    have hVMU : (V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *ᵥ
        (M *ᵥ ((U : Matrix (Fin r) (Fin r) ℤ)ᵀ *ᵥ q₀)) =
        (V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *ᵥ c := by
      calc
        (V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *ᵥ
            (M *ᵥ ((U : Matrix (Fin r) (Fin r) ℤ)ᵀ *ᵥ q₀))
            = ((V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ * M *
                (U : Matrix (Fin r) (Fin r) ℤ)ᵀ) *ᵥ q₀ := by
              simp [Matrix.mul_assoc, mulVec_mulVec]
        _ = (V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *ᵥ c := by rw [hSNF_T, hrect_q₀]
    have hMc : M *ᵥ ((U : Matrix (Fin r) (Fin r) ℤ)ᵀ *ᵥ q₀) = c := by
      have hinvT : (↑V⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *
          (V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ = 1 := by
        rw [← transpose_mul, Units.mul_inv, transpose_one]
      calc
        M *ᵥ ((U : Matrix (Fin r) (Fin r) ℤ)ᵀ *ᵥ q₀)
            = ((↑V⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *
                (V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ) *ᵥ
                (M *ᵥ ((U : Matrix (Fin r) (Fin r) ℤ)ᵀ *ᵥ q₀)) := by rw [hinvT, one_mulVec]
        _ = (↑V⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *ᵥ
              ((V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *ᵥ
                (M *ᵥ ((U : Matrix (Fin r) (Fin r) ℤ)ᵀ *ᵥ q₀))) := by rw [← mulVec_mulVec]
        _ = (↑V⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *ᵥ
              ((V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *ᵥ c) := by rw [hVMU]
        _ = ((↑V⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ *
              (V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)ᵀ) *ᵥ c := by rw [mulVec_mulVec]
        _ = c := by rw [hinvT, one_mulVec]
    exact mem_heubergerSubgroup_iff.mpr ⟨(U : Matrix (Fin r) (Fin r) ℤ)ᵀ *ᵥ q₀, hMc⟩

/-- `Example` (`\label{example-arbitrary-distance-graph}`, converse): if the generalized cross
product `v = genCrossProduct M` is nonzero with `gcd(v) = 1`, then `heubergerSubgroup M =
(stdBasisToGroup v).ker` and `M^SACG ≅ Cay(ℤ, {±v₁, ..., ±v_{r+1}})`. -/
theorem example_arbitrary_distance_graph_converse {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin r) ℤ)
    (hv_ne : genCrossProduct M ≠ 0)
    (hv_gcd : Finset.univ.gcd (fun j ↦ (genCrossProduct M j).natAbs) = 1) :
    heubergerSubgroup M = (stdBasisToGroup (genCrossProduct M)).ker ∧
      Nonempty ((heubergerGraph M).Iso
        (Digraph.addCayley ℤ (symmGenSet (genCrossProduct M)))) :=
  let hker := heubergerSubgroup_eq_ker_genCrossProduct M hv_ne hv_gcd
  ⟨hker, ⟨heubergerIsoAddCayley (genCrossProduct M) M
    (closure_symmGenSet_int_eq_top _ hv_gcd) hker⟩⟩

end ExampleArbitraryDistanceGraph

/-! ### Example 4: Arbitrary circulant graphs (`\label{example-arbitrary-circulant-graph}`) -/

section ExampleArbitraryCirculantGraph

/-- The `r × r` integer Heuberger matrix constructed in
`\label{example-arbitrary-circulant-graph}` by deleting the last row of
`arbitraryDistanceMatrix r a u`. -/
def arbitraryCirculantMatrix (r : ℕ) (a : Fin (r + 1) → ℤ)
    (u : Fin (r + 1) → Fin r → ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  (arbitraryDistanceMatrix r a u).submatrix Fin.castSucc id

/-- Definitional unfolding of `arbitraryCirculantMatrix`. -/
theorem arbitraryCirculantMatrix_def (r : ℕ) (a : Fin (r + 1) → ℤ)
    (u : Fin (r + 1) → Fin r → ℤ) :
    arbitraryCirculantMatrix r a u = (arbitraryDistanceMatrix r a u).submatrix Fin.castSucc id := by
  rfl

/-- Entrywise evaluation of `arbitraryCirculantMatrix`. -/
@[simp] theorem arbitraryCirculantMatrix_apply (r : ℕ) (a : Fin (r + 1) → ℤ)
    (u : Fin (r + 1) → Fin r → ℤ) (i j : Fin r) :
    arbitraryCirculantMatrix r a u i j = arbitraryDistanceMatrix r a u i.castSucc j := by rfl

/-- Kernel characterization for `\label{example-arbitrary-circulant-graph}` (forward construction):
`heubergerSubgroup (arbitraryCirculantMatrix r a u)` equals the kernel of `e_j ↦ a_j mod n`
where `n = a (Fin.last r)`. -/
theorem heubergerSubgroup_arbitraryCirculantMatrix {r : ℕ} (hr : 2 ≤ r) (a : Fin (r + 1) → ℤ)
    (ha_pos : ∀ i, 0 < a i) (u : Fin (r + 1) → Fin r → ℤ)
    (hu : ∀ (j : Fin r), 1 ≤ (j : ℕ) →
      ∑ i : Fin (r + 1), (if (i : ℕ) ≤ (j : ℕ) then a i * u i j else 0) =
        a ⟨(j : ℕ) + 1, by omega⟩ * (prefixGcd a (j : ℕ) / prefixGcd a ((j : ℕ) + 1))) :
    let n := a (Fin.last r)
    heubergerSubgroup (arbitraryCirculantMatrix r a u) =
      (stdBasisToGroup (fun j : Fin r ↦ (a j.castSucc : ZMod n.natAbs))).ker := by
  intro n
  let M := arbitraryDistanceMatrix r a u
  let M₀ := arbitraryCirculantMatrix r a u
  have hker_dist := heubergerSubgroup_arbitraryDistanceMatrix hr a ha_pos u hu
  ext y
  rw [mem_heubergerSubgroup_iff, AddMonoidHom.mem_ker, stdBasisToGroup_apply]
  have hcast : (∑ k : Fin r, y k • (a k.castSucc : ZMod n.natAbs)) =
      ((∑ k : Fin r, y k * a k.castSucc : ℤ) : ZMod n.natAbs) := by
    push_cast [zsmul_eq_mul]; rfl
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]
  constructor
  · rintro ⟨c, hc⟩
    have hMc : M *ᵥ c ∈ (stdBasisToGroup a).ker := by
      rw [← hker_dist, mem_heubergerSubgroup_iff]; exact ⟨c, rfl⟩
    rw [AddMonoidHom.mem_ker, stdBasisToGroup_apply, Fin.sum_univ_castSucc] at hMc
    have hsplit : (∑ i : Fin r, (M *ᵥ c) i.castSucc • a i.castSucc) =
        ∑ i : Fin r, y i * a i.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hi : (M *ᵥ c) i.castSucc = y i := by
          simpa [M₀, arbitraryCirculantMatrix_apply, M, mulVec, dotProduct] using congrFun hc i
        rw [hi, smul_eq_mul]
    rw [hsplit, smul_eq_mul] at hMc
    refine ⟨-((M *ᵥ c) (Fin.last r)), ?_⟩
    change _ = a (Fin.last r) * -((M *ᵥ c) (Fin.last r))
    linarith
  · rintro ⟨k, hk⟩
    let yExt : Fin (r + 1) → ℤ := Fin.snoc y (-k)
    have hyExt_ker : yExt ∈ (stdBasisToGroup a).ker := by
      rw [AddMonoidHom.mem_ker, stdBasisToGroup_apply, Fin.sum_univ_castSucc]
      simp only [yExt, Fin.snoc_castSucc, Fin.snoc_last, smul_eq_mul]
      change (∑ i : Fin r, y i * a i.castSucc) + (-k) * n = 0
      rw [hk]; ring
    rw [← hker_dist, mem_heubergerSubgroup_iff] at hyExt_ker
    obtain ⟨c, hc⟩ := hyExt_ker
    refine ⟨c, funext fun i ↦ ?_⟩
    simpa [M₀, arbitraryCirculantMatrix_apply, M, yExt, mulVec, dotProduct] using
      congrFun hc i.castSucc

/-- `Example` (`\label{example-arbitrary-circulant-graph}`, forward construction): deleting the
last row of `arbitraryDistanceMatrix r a u` represents the circulant graph
`Cay(ℤ_n, {±a₁, ..., ±a_r})` where `n = a_{r+1}`. -/
theorem example_arbitrary_circulant_graph_forward {r : ℕ} (hr : 2 ≤ r) (a : Fin (r + 1) → ℤ)
    (ha_pos : ∀ i, 0 < a i)
    (hgcd : Finset.univ.gcd (fun i ↦ (a i).natAbs) = 1)
    (u : Fin (r + 1) → Fin r → ℤ)
    (hu : ∀ (j : Fin r), 1 ≤ (j : ℕ) →
      ∑ i : Fin (r + 1), (if (i : ℕ) ≤ (j : ℕ) then a i * u i j else 0) =
        a ⟨(j : ℕ) + 1, by omega⟩ * (prefixGcd a (j : ℕ) / prefixGcd a ((j : ℕ) + 1))) :
    let n := a (Fin.last r)
    Nonempty ((Digraph.addCayley (ZMod n.natAbs)
      (symmGenSet (fun j : Fin r ↦ (a j.castSucc : ZMod n.natAbs)))).Iso
      (heubergerGraph (arbitraryCirculantMatrix r a u))) := by
  intro n
  have hgen : AddSubgroup.closure
      (symmGenSet (fun j : Fin r ↦ (a j.castSucc : ZMod n.natAbs))) = ⊤ := by
    obtain ⟨c, hc⟩ := exists_sum_mul_eq_finset_gcd Finset.univ a
    rw [hgcd, Fin.sum_univ_castSucc] at hc
    rw [← stdBasisToGroup_surjective_iff]
    intro y
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective y
    refine ⟨fun j ↦ m * c j.castSucc, ?_⟩
    rw [stdBasisToGroup_apply]
    have hcast : (∑ j : Fin r, (m * c j.castSucc) • (a j.castSucc : ZMod n.natAbs)) =
        ((m * ∑ j : Fin r, a j.castSucc * c j.castSucc : ℤ) : ZMod n.natAbs) := by
      push_cast [zsmul_eq_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_mod : ((∑ j : Fin r, a j.castSucc * c j.castSucc : ℤ) : ZMod n.natAbs) = 1 := by
      change ∑ i : Fin r, a i.castSucc * c i.castSucc + a (Fin.last r) * c (Fin.last r) = 1 at hc
      have heq : ∑ j : Fin r, a j.castSucc * c j.castSucc = 1 - n * c (Fin.last r) := by
        change _ = 1 - a (Fin.last r) * c (Fin.last r); linarith
      rw [heq]; push_cast
      have hn0 : (n : ZMod n.natAbs) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd n n.natAbs).mpr (Int.natAbs_dvd.mpr dvd_rfl)
      simp [hn0]
    rw [hcast, Int.cast_mul, hsum_mod, mul_one]
  exact ⟨(heubergerIsoAddCayley (fun j : Fin r ↦ (a j.castSucc : ZMod n.natAbs))
    (arbitraryCirculantMatrix r a u) hgen
    (heubergerSubgroup_arbitraryCirculantMatrix hr a ha_pos u hu)).symm⟩

/-- Adjugate row-`0` identity: `genCrossProduct (M.submatrix id Fin.succ) j = -M.adjugate 0 j`.
-/
theorem genCrossProduct_deleteFirstCol_eq_neg_adjugate_row_zero {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) (j : Fin (r + 1)) :
    genCrossProduct (M.submatrix id Fin.succ) j = -M.adjugate 0 j := by
  rw [genCrossProduct_apply, ← cofactor_apply, cofactor_eq_sign_mul_minor_det]
  have hsub : (M.submatrix id Fin.succ).submatrix j.succAbove id =
      M.submatrix j.succAbove (0 : Fin (r + 1)).succAbove := by
    ext a b; simp [Fin.succAbove_zero]
  rw [hsub, Fin.val_zero, add_zero, pow_succ]
  ring

/-- `Example` (`\label{example-arbitrary-circulant-graph}`, converse): let `M'` delete column
`0` of `M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ`, `v = genCrossProduct M'`, and `n = M.det`. If
`v ≠ 0` and `gcd(v) = 1`, then `heubergerSubgroup M = (stdBasisToGroup (v · mod n)).ker` and
`M^SACG ≅ Cay(ℤ_n, {±v₁, ..., ±v_{r+1}})`. Note this holds for all `n : ℤ` including `n = 0`
(`ZMod 0 = ℤ`). -/
theorem example_arbitrary_circulant_graph_converse {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)
    (hv_ne : genCrossProduct (M.submatrix id Fin.succ) ≠ 0)
    (hv_gcd : Finset.univ.gcd (fun j ↦ (genCrossProduct (M.submatrix id Fin.succ) j).natAbs) = 1) :
    let n := M.det
    let v := genCrossProduct (M.submatrix id Fin.succ)
    heubergerSubgroup M = (stdBasisToGroup (fun j ↦ (v j : ZMod n.natAbs))).ker ∧
      Nonempty ((heubergerGraph M).Iso
        (Digraph.addCayley (ZMod n.natAbs) (symmGenSet (fun j ↦ (v j : ZMod n.natAbs))))) := by
  intro n v
  let M' := M.submatrix id Fin.succ
  have hy0_dot : ∑ j : Fin (r + 1), M j 0 * v j = -n := by
    have hadj : ∑ j : Fin (r + 1), M.adjugate 0 j * M j 0 = n := by
      simpa [Matrix.mul_apply, n] using congrFun (congrFun (adjugate_mul M) 0) 0
    calc
      ∑ j : Fin (r + 1), M j 0 * v j
          = ∑ j : Fin (r + 1), -(M.adjugate 0 j * M j 0) :=
            Finset.sum_congr rfl fun j _ ↦ by
              dsimp only [v]
              rw [genCrossProduct_deleteFirstCol_eq_neg_adjugate_row_zero]
              ring
      _ = -(∑ j : Fin (r + 1), M.adjugate 0 j * M j 0) :=
            Finset.sum_neg_distrib (s := Finset.univ) (fun j ↦ M.adjugate 0 j * M j 0)
      _ = -n := by rw [hadj]
  have hyk_dot : ∀ k : Fin r, ∑ j : Fin (r + 1), M j k.succ * v j = 0 := fun k ↦ by
    simpa [M', v, mulVec, dotProduct] using congrFun (transpose_mulVec_genCrossProduct M') k
  have hker_dist := heubergerSubgroup_eq_ker_genCrossProduct M' hv_ne hv_gcd
  have hker : heubergerSubgroup M = (stdBasisToGroup (fun j ↦ (v j : ZMod n.natAbs))).ker := by
    ext c
    rw [AddMonoidHom.mem_ker, stdBasisToGroup_apply]
    have hcast : (∑ j : Fin (r + 1), c j • (v j : ZMod n.natAbs)) =
        ((∑ j : Fin (r + 1), c j * v j : ℤ) : ZMod n.natAbs) := by
      push_cast [zsmul_eq_mul]; rfl
    rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natAbs_dvd]
    constructor
    · intro hc
      obtain ⟨q, hq⟩ := mem_heubergerSubgroup_iff.mp hc
      have hdot : ∑ j : Fin (r + 1), c j * v j = (-n) * q 0 := by
        have hsum : ∑ j : Fin (r + 1), c j * v j =
            ∑ i : Fin (r + 1), q i * ∑ j : Fin (r + 1), M j i * v j := by
          calc
            ∑ j : Fin (r + 1), c j * v j
                = ∑ j : Fin (r + 1), (∑ i : Fin (r + 1), M j i * q i) * v j :=
                  Finset.sum_congr rfl fun j _ ↦ by
                    simpa [mulVec, dotProduct] using congrArg (· * v j) (congrFun hq j).symm
            _ = ∑ j : Fin (r + 1), ∑ i : Fin (r + 1), q i * (M j i * v j) :=
                  Finset.sum_congr rfl fun j _ ↦ by
                    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
            _ = ∑ i : Fin (r + 1), ∑ j : Fin (r + 1), q i * (M j i * v j) := Finset.sum_comm
            _ = ∑ i : Fin (r + 1), q i * ∑ j : Fin (r + 1), M j i * v j :=
                  Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hsum, Fin.sum_univ_succ, hy0_dot]
        have hzero : (∑ i : Fin r, q i.succ * ∑ j : Fin (r + 1), M j i.succ * v j) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hyk_dot i, mul_zero]
        rw [hzero, add_zero]; ring
      exact ⟨-(q 0), by linarith⟩
    · rintro ⟨k, hk⟩
      let c' := c + k • heubergerCol M 0
      have hc'_ker : c' ∈ (stdBasisToGroup v).ker := by
        rw [AddMonoidHom.mem_ker, stdBasisToGroup_apply]
        calc
          ∑ j : Fin (r + 1), c' j • v j
              = (∑ j : Fin (r + 1), c j * v j) + k * ∑ j : Fin (r + 1), M j 0 * v j := by
                simp only [c', Pi.add_apply, Pi.smul_apply, heubergerCol_apply, smul_eq_mul,
                  add_mul, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = n * k + k * (-n) := by rw [hk, hy0_dot]
          _ = 0 := by ring
      rw [← hker_dist, mem_heubergerSubgroup_iff] at hc'_ker
      obtain ⟨q', hq'⟩ := hc'_ker
      have hc'_mem : c' ∈ heubergerSubgroup M := by
        rw [mem_heubergerSubgroup_iff]
        refine ⟨Fin.cons 0 q', funext fun i ↦ ?_⟩
        simpa [M', mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hq' i
      have hc_eq : c = c' - k • heubergerCol M 0 := by ext j; simp [c']
      rw [hc_eq]
      exact sub_mem hc'_mem (AddSubgroup.zsmul_mem _ (heubergerCol_mem_heubergerSubgroup M 0) k)
  exact ⟨hker, ⟨heubergerIsoAddCayley (fun j ↦ (v j : ZMod n.natAbs)) M
    (closure_symmGenSet_zmod_eq_top n.natAbs v hv_gcd) hker⟩⟩

/-- Finite-group companion to `example_arbitrary_circulant_graph_converse`: when `M.det ≠ 0`,
`sacgGroup M` is finite of cardinality `M.det.natAbs`. -/
theorem example_arbitrary_circulant_graph_converse_finite {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) (hn : M.det ≠ 0)
    (hv_ne : genCrossProduct (M.submatrix id Fin.succ) ≠ 0)
    (hv_gcd : Finset.univ.gcd (fun j ↦ (genCrossProduct (M.submatrix id Fin.succ) j).natAbs) = 1) :
    let n := M.det
    let v := genCrossProduct (M.submatrix id Fin.succ)
    Finite (sacgGroup M) ∧ Nat.card (sacgGroup M) = n.natAbs ∧
      Nonempty ((heubergerGraph M).Iso
        (Digraph.addCayley (ZMod n.natAbs) (symmGenSet (fun j ↦ (v j : ZMod n.natAbs))))) := by
  intro n v
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  obtain ⟨hker, hiso⟩ := example_arbitrary_circulant_graph_converse M hv_ne hv_gcd
  let g : Fin (r + 1) → ZMod n.natAbs := fun j ↦ (v j : ZMod n.natAbs)
  have hgen : AddSubgroup.closure (symmGenSet g) = ⊤ :=
    closure_symmGenSet_zmod_eq_top n.natAbs v hv_gcd
  let e : sacgGroup M ≃+ ZMod n.natAbs :=
    (QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (stdBasisToGroup g)
        ((stdBasisToGroup_surjective_iff g).mpr hgen))
  refine ⟨Finite.of_equiv (ZMod n.natAbs) e.symm.toEquiv, ?_, hiso⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

/-- Remark (`\label{example-arbitrary-circulant-graph}`, `main.tex:418`): if
`gcd(det M, gcd(v)) = 1`, then `gcd(v) = 1`, because `v` is `-` row `0` of `M.adjugate` and
`M.adjugate * M = M.det • 1`. -/
theorem example_arbitrary_circulant_gcd_eq_one_of_coprime_det {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ)
    (hcop : Nat.gcd M.det.natAbs
      (Finset.univ.gcd (fun j ↦ (genCrossProduct (M.submatrix id Fin.succ) j).natAbs)) = 1) :
    Finset.univ.gcd (fun j ↦ (genCrossProduct (M.submatrix id Fin.succ) j).natAbs) = 1 := by
  let v := genCrossProduct (M.submatrix id Fin.succ)
  let g := Finset.univ.gcd (fun j : Fin (r + 1) ↦ (v j).natAbs)
  have hg_dvd_adj : ∀ j : Fin (r + 1), (g : ℤ) ∣ M.adjugate 0 j := fun j ↦ by
    have hvj : (g : ℤ) ∣ v j :=
      Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ j)))
    have hadj : M.adjugate 0 j = -v j := by
      dsimp only [v]
      rw [genCrossProduct_deleteFirstCol_eq_neg_adjugate_row_zero, neg_neg]
    exact hadj ▸ hvj.neg_right
  have hg_dvd_det : (g : ℤ) ∣ M.det := by
    have h0 : (M.adjugate * M) 0 0 = M.det := by
      simpa using congrFun (congrFun (adjugate_mul M) 0) 0
    rw [← h0, Matrix.mul_apply]
    exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (hg_dvd_adj j) (M j 0)
  have hg_dvd_cop : g ∣ Nat.gcd M.det.natAbs g := by
    refine Nat.dvd_gcd ?_ dvd_rfl
    simpa [g] using Int.natAbs_dvd_natAbs.mpr hg_dvd_det
  rw [hcop] at hg_dvd_cop
  exact Nat.eq_one_of_dvd_one hg_dvd_cop

private lemma transpose_minorGcd_eq_one_iff_minorIdeal {m : ℕ}
    (B : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ) :
    Bᵀ.minorGcd = 1 ↔ B.minorIdeal (m + 1) = ⊤ := by
  constructor
  · intro hgcd
    let f : (Fin (m + 1) ↪ Fin (m + 2)) → ℤ := fun e ↦ (Bᵀ.submatrix id e).det
    let g : ℕ := Finset.univ.gcd fun e ↦ (f e).natAbs
    have hg_dvd : (g : ℤ) ∣ 1 := by
      rw [← hgcd, Bᵀ.minorGcd_def]
      exact Finset.dvd_gcd fun e _ ↦
        Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ e)))
    have hg_one : g = 1 := Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg_dvd)
    obtain ⟨c, hc⟩ := exists_sum_mul_eq_finset_gcd Finset.univ f
    rw [show Finset.univ.gcd (fun e ↦ (f e).natAbs) = 1 from hg_one] at hc
    refine (Ideal.eq_top_iff_one _).mpr ?_
    rw [show (1 : ℤ) = ∑ e, f e * c e from hc.symm]
    refine Ideal.sum_mem _ fun e _ ↦ Ideal.mul_mem_right _ _ ?_
    have he : f e = (B.submatrix e id).det := by
      dsimp only [f]
      rw [← det_transpose, transpose_submatrix, transpose_transpose]
    exact he ▸ det_submatrix_mem_minorIdeal B e id
  · intro htop
    refine Int.eq_one_of_dvd_one (minorGcd_nonneg Bᵀ) ?_
    have hle : B.minorIdeal (m + 1) ≤ Ideal.span {Bᵀ.minorGcd} := by
      rw [minorIdeal_le_iff]
      intro r c
      rw [Ideal.mem_span_singleton]
      by_cases hr : Function.Injective r
      · by_cases hc : Function.Injective c
        · let er : Fin (m + 1) ↪ Fin (m + 2) := ⟨r, hr⟩
          let σ : Equiv.Perm (Fin (m + 1)) :=
            Equiv.ofBijective c ⟨hc, Finite.injective_iff_surjective.mp hc⟩
          have hsub : B.submatrix r c = (B.submatrix er id).submatrix id σ := by
            ext i j; rfl
          have hdet : (B.submatrix r c).det =
              (Equiv.Perm.sign σ : ℤ) * (Bᵀ.submatrix id er).det := by
            rw [hsub, det_permute', ← det_transpose (B.submatrix (⇑er) id)]
            rfl
          exact hdet ▸ (minorGcd_dvd Bᵀ er).mul_left _
        · obtain ⟨i, j, hcij, hij⟩ := Function.not_injective_iff.mp hc
          rw [det_zero_of_column_eq hij (fun a ↦ by simp [hcij])]
          exact dvd_zero _
      · obtain ⟨i, j, hrij, hij⟩ := Function.not_injective_iff.mp hr
        rw [det_zero_of_row_eq hij (funext fun a ↦ by simp [hrij])]
        exact dvd_zero _
    rw [htop] at hle
    exact Ideal.mem_span_singleton.mp (hle trivial)

/-- Remark (`\label{example-arbitrary-circulant-graph}`, `main.tex:420`): for an
`(m + 2) × (m + 2)` integer matrix `M` (`n = m + 2 ≥ 2`), there exists a unimodular matrix `U`
such that the gcd of the `(m + 1) × (m + 1)` minors of `(M * U)` with its last column deleted
(captured via `minorGcd` of the transpose, of shape `(m + 1) × (m + 2)`) equals `1` if and only if
the first `m + 1` diagonal entries in the Smith normal form of `M` are all `1`. -/
theorem exists_GL_deleteLastCol_minorGcd_eq_one_iff_snf {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) :
    (∃ U : GL (Fin (m + 2)) ℤ,
      ((M * (U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)).submatrix
        id Fin.castSucc)ᵀ.minorGcd = 1) ↔
      ∃ (r : ℕ) (_ : r ≤ m + 2) (L R : GL (Fin (m + 2)) ℤ) (d : Fin r → ℤ),
        (∀ i, 0 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
          (L : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) * M *
            (R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) =
            rectDiagonal (m + 2) (m + 2) d ∧
          m + 1 ≤ r ∧ ∀ i : Fin r, (i : ℕ) < m + 1 → d i = 1 := by
  constructor
  · rintro ⟨U, hU⟩
    let B := (M * (U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)).submatrix id Fin.castSucc
    have hB_top : B.minorIdeal (m + 1) = ⊤ :=
      (transpose_minorGcd_eq_one_iff_minorIdeal B).mp hU
    have hle_MU : B.minorIdeal (m + 1) ≤
        (M * (U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)).minorIdeal (m + 1) := by
      rw [minorIdeal_le_iff]
      intro row col
      simpa [B] using det_submatrix_mem_minorIdeal
        (M * (U : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)) row (Fin.castSucc ∘ col)
    have hM_top : M.minorIdeal (m + 1) = ⊤ := by
      rw [← minorIdeal_mul_right_of_isUnit M U.isUnit (m + 1)]
      exact top_unique (hB_top ▸ hle_MU)
    obtain ⟨r, hr₁, _, L, R, d, hd_pos, hd_dvd, hSNF⟩ := exists_rect_smith_normal_form M
    let D := rectDiagonal (m + 2) (m + 2) d
    have hD_top : D.minorIdeal (m + 1) = ⊤ := by
      dsimp only [D]
      rw [← hSNF, minorIdeal_mul_right_of_isUnit _ R.isUnit,
        minorIdeal_mul_left_of_isUnit L.isUnit, hM_top]
    have hmr : m + 1 ≤ r := by
      by_contra hlt
      push Not at hlt
      have hD_bot : D.minorIdeal (m + 1) ≤ ⊥ := by
        rw [minorIdeal_le_iff]
        intro row col
        rw [Ideal.mem_bot]
        by_cases hrow : Function.Injective row
        · have hge : ∃ k : Fin (m + 1), r ≤ (row k).1 := by
            by_contra hall
            push Not at hall
            have hinj : Function.Injective (fun k : Fin (m + 1) ↦ ⟨(row k).1, hall k⟩ :
                Fin (m + 1) → Fin r) := fun k₁ k₂ hk ↦
              hrow (Fin.ext (congrArg (Fin.val (n := r)) hk))
            have hcard := Fintype.card_le_of_injective _ hinj
            simp only [Fintype.card_fin] at hcard
            omega
          obtain ⟨k, hk⟩ := hge
          exact det_eq_zero_of_row_eq_zero k fun j ↦ by
            simp [D, rectDiagonal_apply_of_ge _ _ d hk]
        · obtain ⟨i, j, hrij, hij⟩ := Function.not_injective_iff.mp hrow
          exact det_zero_of_row_eq hij (funext fun a ↦ by simp [hrij])
      rw [hD_top] at hD_bot
      exact one_ne_zero (Ideal.mem_bot.mp (hD_bot trivial))
    let i₀ : Fin r := ⟨m, by omega⟩
    have hd_i₀_dvd : d i₀ ∣ 1 := by
      have hD_span : D.minorIdeal (m + 1) ≤ Ideal.span {d i₀} := by
        rw [minorIdeal_le_iff]
        intro row col
        rw [Ideal.mem_span_singleton]
        by_cases hcol : Function.Injective col
        · have hge : ∃ k : Fin (m + 1), m ≤ (col k).1 := by
            by_contra hall
            push Not at hall
            have hinj : Function.Injective (fun k : Fin (m + 1) ↦
                ⟨(col k).1, hall k⟩ : Fin (m + 1) → Fin m) :=
              fun k₁ k₂ hk ↦ hcol (Fin.ext (congrArg (Fin.val (n := m)) hk))
            have hcard := Fintype.card_le_of_injective _ hinj
            simp only [Fintype.card_fin] at hcard
            omega
          obtain ⟨k, hk⟩ := hge
          rw [det_apply']
          refine Finset.dvd_sum fun σ _ ↦ dvd_mul_of_dvd_right ?_ _
          refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))
          change d i₀ ∣ D (row (σ k)) (col k)
          dsimp only [D]
          by_cases heq : (row (σ k) : ℕ) = (col k : ℕ)
          · by_cases hlt_r : (row (σ k) : ℕ) < r
            · rw [rectDiagonal_apply_same _ _ d _ _ heq hlt_r]
              exact hd_dvd i₀ ⟨(row (σ k) : ℕ), hlt_r⟩
                (by change m ≤ (row (σ k) : ℕ); omega)
            · rw [rectDiagonal_apply_of_ge _ _ d (Nat.le_of_not_lt hlt_r)]
              exact dvd_zero _
          · rw [rectDiagonal_apply_ne _ _ d heq]
            exact dvd_zero _
        · obtain ⟨i, j, hcij, hij⟩ := Function.not_injective_iff.mp hcol
          rw [det_zero_of_column_eq hij (fun a ↦ by simp [hcij])]
          exact dvd_zero _
      rw [hD_top] at hD_span
      exact Ideal.mem_span_singleton.mp (hD_span trivial)
    refine ⟨r, hr₁, L, R, d, hd_pos, hd_dvd, hSNF, hmr, fun i hi ↦ ?_⟩
    exact Int.eq_one_of_dvd_one (hd_pos i).le
      (dvd_trans (hd_dvd i i₀ (by change (i : ℕ) ≤ m; omega)) hd_i₀_dvd)
  · rintro ⟨r, hr, L, R, d, _, _, hSNF, hmr, hd_one⟩
    refine ⟨R, ?_⟩
    let D := rectDiagonal (m + 2) (m + 2) d
    have hMR : M * (R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) =
        (↑L⁻¹ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) * D := by
      calc
        M * (R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)
            = ((↑L⁻¹ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) *
                (L : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)) *
                (M * (R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)) := by simp
        _ = (↑L⁻¹ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) *
              ((L : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) * M *
                (R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)) := by
              simp [Matrix.mul_assoc]
        _ = (↑L⁻¹ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) * D := by rw [hSNF]
    have hD_sub : (D.submatrix id Fin.castSucc)ᵀ =
        rectDiagonal (m + 1) (m + 2) (fun _ : Fin (m + 1) ↦ (1 : ℤ)) := by
      ext i j
      simp only [transpose_apply, submatrix_apply, id_eq]
      dsimp only [D]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [rectDiagonal_apply_same (m + 2) (m + 2) d j i.castSucc (by simp [hij])
            (by omega),
          rectDiagonal_apply_same (m + 1) (m + 2) _ i j hij i.isLt,
          hd_one ⟨(j : ℕ), by omega⟩ (by change (j : ℕ) < m + 1; omega)]
      · rw [rectDiagonal_apply_ne (m + 2) (m + 2) d (fun h ↦ hij (by simpa using h.symm)),
          rectDiagonal_apply_ne (m + 1) (m + 2) _ hij]
    have hsubT : ((M * (R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)).submatrix
        id Fin.castSucc)ᵀ =
        rectDiagonal (m + 1) (m + 2) (fun _ : Fin (m + 1) ↦ (1 : ℤ)) *
          (↑L⁻¹ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)ᵀ := by
      have hmul_sub : (M * (R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)).submatrix
          id Fin.castSucc =
          (↑L⁻¹ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) * D.submatrix id Fin.castSucc := by
        rw [hMR]; ext i j; simp [Matrix.mul_apply]
      rw [hmul_sub, transpose_mul, hD_sub]
    let L' : GL (Fin (m + 2)) ℤ :=
      ⟨(↑L⁻¹ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)ᵀ,
       (L : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)ᵀ,
       by rw [← transpose_mul, Units.mul_inv, transpose_one],
       by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
    rw [hsubT]
    change (rectDiagonal (m + 1) (m + 2) (fun _ : Fin (m + 1) ↦ (1 : ℤ)) *
      (L' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)).minorGcd = 1
    rw [minorGcd_mul_unit, minorGcd_rectDiagonal_ones (Nat.le_succ (m + 1))]

end ExampleArbitraryCirculantGraph

end Papers.arxiv_2303_06262
