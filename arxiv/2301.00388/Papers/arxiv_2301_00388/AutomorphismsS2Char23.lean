module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Dolores Martín Barquero,
   Cándido Martín González, "Conservative algebras of $2$-dimensional algebras, V",
   arXiv:2301.00388, https://arxiv.org/abs/2301.00388v1, DOI:
   https://doi.org/10.33048/semi.2025.22.039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00388/README.md.
-/

public import Papers.arxiv_2301_00388.AutomorphismsS2

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Subsection 2.1 (Part 2): Characteristic 2 and 3 Automorphisms of $S_2$

Formalization of Cases (B) (`(2 : R) = 0`) and (C) (`(3 : R) = 0`), Proposition `\label{reima}`,
and intended-domain non-vacuity checks across all three regimes of Subsection 2.1 (*Conservative
algebra $S_2$*, `arXiv:2301.00388v1`, lines 562–620) by Ivan Kaygorodov, Dolores Martín Barquero,
and Cándido Martín González, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_00388.s2AutMatB`, `Papers.arxiv_2301_00388.s2AutB`,
  `Papers.arxiv_2301_00388.s2AutEquivAff2CaseB`: Case (B) (`2 = 0`) automorphisms `w₂(λ, μ)`
  and `NonUnitalAlgAut R (S2 R) ≃* aff2Subgroup R`.
- `Papers.arxiv_2301_00388.s2AutMatC`, `Papers.arxiv_2301_00388.s2AutC`,
  `Papers.arxiv_2301_00388.s2AutEquivAff2CaseC`: Case (C) (`3 = 0`) automorphisms `w₃(λ, μ)`
  and `NonUnitalAlgAut R (S2 R) ≃* aff2Subgroup R`.
- `Papers.arxiv_2301_00388.s2_aut_characterization`: Proposition `\label{reima}` across all
  three ring regimes.
- `Papers.arxiv_2301_00388.s2Aut_nonabelian_rat`,
  `Papers.arxiv_2301_00388.s2Aut_involution_zmod2`,
  `Papers.arxiv_2301_00388.s2Aut_nonabelian_zmod3`: non-vacuity over `ℚ`, `ZMod 2`, and
  `ZMod 3`.
-/

public section

namespace Papers.arxiv_2301_00388

open Matrix NonAssocAlgebra

/-! ### 1. Lower-characteristic equivalence builder and Case (B): `(2 : R) = 0` -/

section CaseBC

private noncomputable def s2AutEquivAff2Lower {R : Type*} [CommRing R]
    (mat : Rˣ → R → Matrix (Fin 4) (Fin 4) R) (aut : R → Rˣ → NonUnitalAlgAut R (S2 R))
    (haut : ∀ m l, (aut m l).rowMat (s2Basis R) = mat l m)
    (hmul : ∀ l₁ l₂ m₁ m₂, mat l₂ m₂ * mat l₁ m₁ = mat (l₁ * l₂) (m₂ + m₁ * (l₂ : R)))
    (h10 : ∀ l m, mat l m 1 0 = m) (h11 : ∀ l m, mat l m 1 1 = (l : R))
    (h22 : ∀ l m, mat l m 2 2 = ((l⁻¹ : Rˣ) : R))
    (huniq : ∀ φ : NonUnitalAlgAut R (S2 R), ∃! p : Rˣ × R, φ.rowMat (s2Basis R) = mat p.1 p.2) :
    NonUnitalAlgAut R (S2 R) ≃* aff2Subgroup R where
  toFun φ := aff2Mk (φ.rowMat (s2Basis R) 1 0) (s2AutUnitOfRowMat φ (by
    obtain ⟨⟨l, m⟩, hmat, _⟩ := huniq φ; rw [hmat, h11, h22]; exact Units.mul_inv l))
  invFun h := aut ((h.1 : Matrix (Fin 2) (Fin 2) R) 0 1) (aff2DiagUnit h)
  left_inv φ := by
    obtain ⟨⟨l, m⟩, hmat, _⟩ := huniq φ
    apply NonUnitalAlgAut.rowMat_inj (s2Basis R); dsimp only
    have hl : aff2DiagUnit (aff2Mk (φ.rowMat (s2Basis R) 1 0) (s2AutUnitOfRowMat φ
        (by rw [hmat, h11, h22]; exact Units.mul_inv l))) = l := by
      rw [aff2DiagUnit_aff2Mk]
      exact s2AutUnitOfRowMat_eq φ _ (by rw [hmat, h11])
    rw [haut, hl, aff2Mk_coe_01, hmat, h10]
  right_inv h := by
    rcases eq_aff2Mk h with ⟨x, u, rfl⟩; apply Subtype.ext; apply Units.ext; dsimp only
    rw [aff2DiagUnit_aff2Mk, aff2Mk_coe_01]
    have h10' : (aut x u).rowMat (s2Basis R) 1 0 = x := by rw [haut, h10]
    have h11' : (aut x u).rowMat (s2Basis R) 1 1 = (u : R) := by rw [haut, h11]
    have hu : s2AutUnitOfRowMat (aut x u) (by
        obtain ⟨⟨l, m⟩, hmat, _⟩ := huniq (aut x u)
        rw [hmat, h11, h22]; exact Units.mul_inv l) = u :=
      s2AutUnitOfRowMat_eq (aut x u) _ h11'
    rw [hu, h10']
  map_mul' φ ψ := by
    obtain ⟨⟨l₁, m₁⟩, h₁, _⟩ := huniq φ
    obtain ⟨⟨l₂, m₂⟩, h₂, _⟩ := huniq ψ
    have h12 : (φ * ψ).rowMat (s2Basis R) = mat (l₁ * l₂) (m₂ + m₁ * (l₂ : R)) := by
      rw [NonUnitalAlgAut.rowMat_mul, h₁, h₂, hmul]
    have hu₁ := s2AutUnitOfRowMat_eq φ (by
      obtain ⟨⟨l, m⟩, hm, _⟩ := huniq φ; rw [hm, h11, h22]; exact Units.mul_inv l)
      (by rw [h₁, h11])
    have hu₂ := s2AutUnitOfRowMat_eq ψ (by
      obtain ⟨⟨l, m⟩, hm, _⟩ := huniq ψ; rw [hm, h11, h22]; exact Units.mul_inv l)
      (by rw [h₂, h11])
    have hu12 := s2AutUnitOfRowMat_eq (φ * ψ) (by
      obtain ⟨⟨l, m⟩, hm, _⟩ := huniq (φ * ψ); rw [hm, h11, h22]; exact Units.mul_inv l)
      (by rw [h12, h11])
    change aff2Mk _ (s2AutUnitOfRowMat (φ * ψ) _) =
      aff2Mk _ (s2AutUnitOfRowMat φ _) * aff2Mk _ (s2AutUnitOfRowMat ψ _)
    rw [aff2Mk_mul, hu₁, hu₂, hu12]
    congr 1
    rw [h12, h₁, h₂, h10, h10, h10]

/-- The matrix $w_2(\lambda, \mu)$ of equation `\eqref{dnoceseht}` in Case (B) (`2 = 0`). -/
def s2AutMatB (R : Type*) [CommRing R] (l : Rˣ) (m : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else if j = 3 then m ^ 2 * ((l⁻¹ : Rˣ) : R) ^ 2 else 0
    else if i = 1 then
      if j = 0 then m else if j = 1 then (l : R)
      else if j = 2 then m ^ 2 * ((l⁻¹ : Rˣ) : R) else m ^ 3 * ((l⁻¹ : Rˣ) : R) ^ 2
    else if i = 2 then
      if j = 2 then ((l⁻¹ : Rˣ) : R) else if j = 3 then m * ((l⁻¹ : Rˣ) : R) ^ 2 else 0
    else if j = 3 then ((l⁻¹ : Rˣ) : R) ^ 2 else 0

theorem s2AutMatB_def (R : Type*) [CommRing R] (l : Rˣ) (m : R) :
    s2AutMatB R l m = Matrix.of (fun i j ↦ s2AutMatB R l m i j) := (rfl)

@[simp]
theorem s2AutMatB_apply {R : Type*} [CommRing R] (l : Rˣ) (m : R) (i j : Fin 4) :
    s2AutMatB R l m i j =
      if i = 0 then if j = 0 then 1 else if j = 3 then m ^ 2 * ((l⁻¹ : Rˣ) : R) ^ 2 else 0
      else if i = 1 then
        if j = 0 then m else if j = 1 then (l : R)
        else if j = 2 then m ^ 2 * ((l⁻¹ : Rˣ) : R) else m ^ 3 * ((l⁻¹ : Rˣ) : R) ^ 2
      else if i = 2 then
        if j = 2 then ((l⁻¹ : Rˣ) : R) else if j = 3 then m * ((l⁻¹ : Rˣ) : R) ^ 2 else 0
      else if j = 3 then ((l⁻¹ : Rˣ) : R) ^ 2 else 0 := (rfl)

@[simp]
theorem s2AutMatB_one (R : Type*) [CommRing R] : s2AutMatB R 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem s2AutMatB_mul {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (l l' : Rˣ) (m m' : R) :
    s2AutMatB R l m * s2AutMatB R l' m' = s2AutMatB R (l * l') (m + (l : R) * m') := by
  have hl : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, s2AutMatB_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, Units.val_mul,
      _root_.mul_inv_rev]
  all_goals (try (ring; done))
  · linear_combination -m' ^ 2 * ((l'⁻¹ : Rˣ) : R) ^ 2 * (1 + (l : R) * ((l⁻¹ : Rˣ) : R)) * hl -
      m * (l : R) * m' * ((l⁻¹ : Rˣ) : R) ^ 2 * ((l'⁻¹ : Rˣ) : R) ^ 2 * h2
  · linear_combination -((l : R) * m' ^ 2 * ((l'⁻¹ : Rˣ) : R)) * hl -
      (l : R) * m * m' * ((l⁻¹ : Rˣ) : R) * ((l'⁻¹ : Rˣ) : R) * h2
  · linear_combination -(m * m' ^ 2 * ((l'⁻¹ : Rˣ) : R) ^ 2 *
        (1 + (l : R) * ((l⁻¹ : Rˣ) : R)) +
      m ^ 2 * m' * ((l'⁻¹ : Rˣ) : R) ^ 2 * ((l⁻¹ : Rˣ) : R) +
      m' ^ 3 * ((l'⁻¹ : Rˣ) : R) ^ 2 * (l : R) * (1 + (l : R) * ((l⁻¹ : Rˣ) : R))) * hl -
      (m * m' ^ 2 * ((l'⁻¹ : Rˣ) : R) ^ 2 * (l : R) ^ 2 * ((l⁻¹ : Rˣ) : R) ^ 2 +
        m ^ 2 * m' * ((l'⁻¹ : Rˣ) : R) ^ 2 * (l : R) * ((l⁻¹ : Rˣ) : R) ^ 2) * h2
  · linear_combination -m' * ((l⁻¹ : Rˣ) : R) * ((l'⁻¹ : Rˣ) : R) ^ 2 * hl

theorem s2AutMatB_mul_inv {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (l : Rˣ) (m : R) :
    s2AutMatB R l m * s2AutMatB R l⁻¹ (-(m * ((l⁻¹ : Rˣ) : R))) = 1 := by
  rw [s2AutMatB_mul h2, mul_inv_cancel,
    show m + (l : R) * -(m * ((l⁻¹ : Rˣ) : R)) = 0 by linear_combination -m * l.mul_inv,
    s2AutMatB_one]

theorem s2AutMatB_inv_mul {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (l : Rˣ) (m : R) :
    s2AutMatB R l⁻¹ (-(m * ((l⁻¹ : Rˣ) : R))) * s2AutMatB R l m = 1 := by
  rw [s2AutMatB_mul h2, inv_mul_cancel,
    show -(m * ((l⁻¹ : Rˣ) : R)) + ((l⁻¹ : Rˣ) : R) * m = 0 by ring, s2AutMatB_one]

/-- The Case (B) automorphism of `S2 R` whose row matrix is `s2AutMatB R l m`. -/
noncomputable def s2AutB (R : Type*) [CommRing R] (h2 : (2 : R) = 0) (m : R) (l : Rˣ) :
    NonUnitalAlgAut R (S2 R) :=
  s2AutOfRowMat (s2AutMatB R l m) (s2AutMatB R l⁻¹ (-(m * ((l⁻¹ : Rˣ) : R))))
    (s2AutMatB_mul_inv h2 l m) (s2AutMatB_inv_mul h2 l m) (by
      have hl : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
      have h3 : (3 : R) = 1 := by linear_combination h2
      refine s2RowLin_preserves_mul_of_table (s2AutMatB R l m) (by simp) (by simp) (by simp)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals
        apply s2_ext4
        all_goals simp only [Fin.isValue, neg_smul, S2.neg_toFun, S2.smul_toFun, S2.zero_toFun,
          S2.mul_toFun_zero, S2.mul_toFun_one, S2.mul_toFun_two, S2.mul_toFun_three,
          s2RowLin_s2Basis_toFun, s2AutMatB_apply, Fin.reduceEq, ↓reduceIte, one_ne_zero, h2, h3]
        all_goals (try (ring; done))
      · linear_combination -m ^ 2 * ((l⁻¹ : Rˣ) : R) ^ 2 * h2
      · linear_combination -m ^ 2 * ((l⁻¹ : Rˣ) : R) * h2
      · linear_combination -m ^ 3 * ((l⁻¹ : Rˣ) : R) ^ 2 * h2
      · linear_combination m * h2
      · linear_combination -m ^ 2 * ((l⁻¹ : Rˣ) : R) * hl
      · linear_combination m ^ 2 * hl + m ^ 2 * h2
      · linear_combination -m ^ 3 * ((l⁻¹ : Rˣ) : R) * h2 - m ^ 3 * ((l⁻¹ : Rˣ) : R) * hl
      · linear_combination -m * ((l⁻¹ : Rˣ) : R) * h2 - m * ((l⁻¹ : Rˣ) : R) * hl
      · linear_combination -((l⁻¹ : Rˣ) : R) * hl
      · linear_combination hl)

@[simp]
theorem s2AutB_rowMat {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (m : R) (l : Rˣ) :
    (s2AutB R h2 m l).rowMat (s2Basis R) = s2AutMatB R l m :=
  s2AutOfRowMat_rowMat _ _ _ _ _

@[simp]
theorem s2AutB_toFun {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (m : R) (l : Rˣ)
    (x : S2 R) (k : Fin 4) :
    (s2AutB R h2 m l x).toFun k = ∑ i : Fin 4, x.toFun i * s2AutMatB R l m i k :=
  s2AutOfRowMat_toFun _ _ _ _ _ x k

/-- Every `φ : NonUnitalAlgAut R (S2 R)` in Case (B) (`2 = 0`) has row matrix `s2AutMatB R l m`
for unique `(l, m)`. -/
theorem s2Aut_rowMat_eq_s2AutMatB {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (φ : NonUnitalAlgAut R (S2 R)) :
    ∃! p : Rˣ × R, φ.rowMat (s2Basis R) = s2AutMatB R p.1 p.2 := by
  have h3 : (3 : R) = 1 := by linear_combination h2
  have h3reg : ∀ x : R, (3 : R) * x = 0 → x = 0 := fun x hx ↦ by simpa [h3] using hx
  obtain ⟨h00, h01, _, h20, h21, h30, h31, h32, ⟨l, hl⟩, h22_11, h33, hc21_2, hc21_3,
    hc11_2, _⟩ := s2Aut_constraints_of_three_reg h3reg φ
  set M := φ.rowMat (s2Basis R); let m : R := M 1 0
  have hli : M 1 1 * ((l⁻¹ : Rˣ) : R) = 1 := by rw [← hl]; exact Units.mul_inv l
  have h22_eq : M 2 2 = ((l⁻¹ : Rˣ) : R) := by
    rw [← one_mul ((l⁻¹ : Rˣ) : R), ← h22_11, mul_assoc, hli, mul_one]
  have h02 : M 0 2 = 0 := by linear_combination -hc21_2 + M 2 2 * M 1 0 * h2
  have hc11_0 := congrArg (fun z : S2 R ↦ z.toFun 0)
    (by rw [← aut_map_mul, s2_e1_mul_e1, aut_map_zero] : φ (s2Basis R 1) * φ (s2Basis R 1) = 0)
  simp only [S2.mul_toFun_zero, S2.zero_toFun, s2RowMat_coord, h2, zero_mul] at hc11_0
  have h12 : M 1 2 = m ^ 2 * ((l⁻¹ : Rˣ) : R) := by
    rw [show M 1 2 = ((l⁻¹ : Rˣ) : R) * (M 1 1 * M 1 2) by
      rw [← h22_eq, ← mul_assoc, h22_11, one_mul]]
    linear_combination -((l⁻¹ : Rˣ) : R) * (hc11_0 + m ^ 2 * h2)
  have h03 : M 0 3 = m ^ 2 * ((l⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← hc21_3, h3, one_mul, h22_eq, h12]; ring
  have h13 : M 1 3 = m ^ 3 * ((l⁻¹ : Rˣ) : R) ^ 2 := by
    rw [show M 1 3 = ((l⁻¹ : Rˣ) : R) * (M 1 1 * M 1 3) by
      rw [← h22_eq, ← mul_assoc, h22_11, one_mul], hc11_2, h12]; ring
  have hc13_3 := congrArg (fun z : S2 R ↦ z.toFun 3)
    (by rw [← aut_map_mul, s2_e1_mul_e3] : φ (s2Basis R 1) * φ (s2Basis R 3) = φ (s2Basis R 2))
  simp only [S2.mul_toFun_three, s2RowMat_coord] at hc13_3
  have hc13_3' : 3 * (M 1 0 * M 3 3) - 3 * (M 1 2 * M 3 2) = M 2 3 := hc13_3
  simp only [h32, mul_zero, sub_zero] at hc13_3'
  have h23 : M 2 3 = m * ((l⁻¹ : Rˣ) : R) ^ 2 := by rw [← hc13_3', h3, one_mul, h33, h22_eq]
  refine ⟨⟨l, m⟩, ?_, fun ⟨l', m'⟩ hmat ↦ Prod.ext
    (Units.ext (by simpa [M, hl] using (congrFun (congrFun hmat 1) 1).symm))
    (by simpa [M, m] using (congrFun (congrFun hmat 1) 0).symm)⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [h00, h01, h02, h03, ← hl, h12, h13, h20, h21, h22_eq, h23, h30, h31, h32, h33, m]

/-- In Case (B) (`2 = 0`), `NonUnitalAlgAut R (S2 R) ≃* aff2Subgroup R` directly via
`φ ↦ aff2Mk (φ.rowMat 1 0) l`. -/
noncomputable def s2AutEquivAff2CaseB (R : Type*) [CommRing R] (h2 : (2 : R) = 0) :
    NonUnitalAlgAut R (S2 R) ≃* aff2Subgroup R :=
  s2AutEquivAff2Lower (s2AutMatB R) (s2AutB R h2) (s2AutB_rowMat h2)
    (fun l₁ l₂ m₁ m₂ ↦ by rw [s2AutMatB_mul h2, mul_comm l₂ l₁, mul_comm (l₂ : R) m₁])
    (fun l m ↦ by simp) (fun l m ↦ by simp) (fun l m ↦ by simp) (s2Aut_rowMat_eq_s2AutMatB h2)

@[simp]
theorem s2AutEquivAff2CaseB_symm_apply {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (x : R) (t : Rˣ) :
    (s2AutEquivAff2CaseB R h2).symm (aff2Mk x t) = s2AutB R h2 x t := by
  dsimp only [s2AutEquivAff2CaseB, s2AutEquivAff2Lower]; simp

@[simp]
theorem s2AutEquivAff2CaseB_s2AutB {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (m : R) (l : Rˣ) : s2AutEquivAff2CaseB R h2 (s2AutB R h2 m l) = aff2Mk m l := by
  apply (s2AutEquivAff2CaseB R h2).symm.injective
  rw [MulEquiv.symm_apply_apply, s2AutEquivAff2CaseB_symm_apply]

@[simp]
theorem s2AutEquivAff2CaseB_coe_apply {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (φ : NonUnitalAlgAut R (S2 R)) (i j : Fin 2) :
    (((s2AutEquivAff2CaseB R h2 φ : aff2Subgroup R) : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 then (if j = 0 then 1 else φ.rowMat (s2Basis R) 1 0)
      else (if j = 0 then 0 else φ.rowMat (s2Basis R) 1 1) := by
  obtain ⟨⟨l, m⟩, hmat, _⟩ := s2Aut_rowMat_eq_s2AutMatB h2 φ
  have hφ : φ = s2AutB R h2 m l :=
    NonUnitalAlgAut.rowMat_inj (s2Basis R) (by rw [s2AutB_rowMat, hmat])
  rw [hφ, s2AutEquivAff2CaseB_s2AutB, s2AutB_rowMat]
  fin_cases i <;> fin_cases j <;> simp

/-! ### 2. Case (C): `(3 : R) = 0`, Proposition `\label{reima}`, and non-vacuity -/

/-- The matrix $w_3(\lambda, \mu)$ of equation `\eqref{drihteht}` in Case (C) (`3 = 0`). -/
def s2AutMatC (R : Type*) [CommRing R] (l : Rˣ) (m : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else if j = 2 then -(m * ((l⁻¹ : Rˣ) : R)) else 0
    else if i = 1 then
      if j = 0 then m else if j = 1 then (l : R)
      else if j = 2 then m ^ 2 * ((l⁻¹ : Rˣ) : R) else m ^ 3 * ((l⁻¹ : Rˣ) : R) ^ 2
    else if i = 2 then if j = 2 then ((l⁻¹ : Rˣ) : R) else 0
    else if j = 3 then ((l⁻¹ : Rˣ) : R) ^ 2 else 0

theorem s2AutMatC_def (R : Type*) [CommRing R] (l : Rˣ) (m : R) :
    s2AutMatC R l m = Matrix.of (fun i j ↦ s2AutMatC R l m i j) := (rfl)

@[simp]
theorem s2AutMatC_apply {R : Type*} [CommRing R] (l : Rˣ) (m : R) (i j : Fin 4) :
    s2AutMatC R l m i j =
      if i = 0 then if j = 0 then 1 else if j = 2 then -(m * ((l⁻¹ : Rˣ) : R)) else 0
      else if i = 1 then
        if j = 0 then m else if j = 1 then (l : R)
        else if j = 2 then m ^ 2 * ((l⁻¹ : Rˣ) : R) else m ^ 3 * ((l⁻¹ : Rˣ) : R) ^ 2
      else if i = 2 then if j = 2 then ((l⁻¹ : Rˣ) : R) else 0
      else if j = 3 then ((l⁻¹ : Rˣ) : R) ^ 2 else 0 := (rfl)

@[simp]
theorem s2AutMatC_one (R : Type*) [CommRing R] : s2AutMatC R 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem s2AutMatC_mul {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (l l' : Rˣ) (m m' : R) :
    s2AutMatC R l m * s2AutMatC R l' m' = s2AutMatC R (l * l') (m + (l : R) * m') := by
  have hl : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, s2AutMatC_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, one_ne_zero, ↓reduceIte, Units.val_mul,
      _root_.mul_inv_rev]
  all_goals (try (ring; done))
  · linear_combination ((l'⁻¹ : Rˣ) : R) * m' * hl
  · linear_combination -(m * m' * ((l'⁻¹ : Rˣ) : R)) * h3 -
      2 * m * m' * ((l'⁻¹ : Rˣ) : R) * hl - m' ^ 2 * ((l'⁻¹ : Rˣ) : R) * (l : R) * hl
  · linear_combination -(m ^ 2 * m' * (l : R) * ((l⁻¹ : Rˣ) : R) ^ 2 * ((l'⁻¹ : Rˣ) : R) ^ 2 +
      m * m' ^ 2 * (l : R) ^ 2 * ((l⁻¹ : Rˣ) : R) ^ 2 * ((l'⁻¹ : Rˣ) : R) ^ 2) * h3 -
      (l : R) * m' ^ 3 * ((l'⁻¹ : Rˣ) : R) ^ 2 * (1 + (l : R) * ((l⁻¹ : Rˣ) : R)) * hl

theorem s2AutMatC_mul_inv {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (l : Rˣ) (m : R) :
    s2AutMatC R l m * s2AutMatC R l⁻¹ (-(m * ((l⁻¹ : Rˣ) : R))) = 1 := by
  rw [s2AutMatC_mul h3, mul_inv_cancel,
    show m + (l : R) * -(m * ((l⁻¹ : Rˣ) : R)) = 0 by linear_combination -m * l.mul_inv,
    s2AutMatC_one]

theorem s2AutMatC_inv_mul {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (l : Rˣ) (m : R) :
    s2AutMatC R l⁻¹ (-(m * ((l⁻¹ : Rˣ) : R))) * s2AutMatC R l m = 1 := by
  rw [s2AutMatC_mul h3, inv_mul_cancel,
    show -(m * ((l⁻¹ : Rˣ) : R)) + ((l⁻¹ : Rˣ) : R) * m = 0 by ring, s2AutMatC_one]

/-- The Case (C) automorphism of `S2 R` whose row matrix is `s2AutMatC R l m`. -/
noncomputable def s2AutC (R : Type*) [CommRing R] (h3 : (3 : R) = 0) (m : R) (l : Rˣ) :
    NonUnitalAlgAut R (S2 R) :=
  s2AutOfRowMat (s2AutMatC R l m) (s2AutMatC R l⁻¹ (-(m * ((l⁻¹ : Rˣ) : R))))
    (s2AutMatC_mul_inv h3 l m) (s2AutMatC_inv_mul h3 l m) (by
      have hl : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
      have h2 : (2 : R) = -1 := by linear_combination h3
      refine s2RowLin_preserves_mul_of_table (s2AutMatC R l m) (by simp) (by simp) (by simp)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals
        apply s2_ext4
        all_goals simp only [Fin.isValue, neg_smul, S2.neg_toFun, S2.smul_toFun, S2.zero_toFun,
          S2.mul_toFun_zero, S2.mul_toFun_one, S2.mul_toFun_two, S2.mul_toFun_three,
          s2RowLin_s2Basis_toFun, s2AutMatC_apply, Fin.reduceEq, ↓reduceIte, one_ne_zero, h3, h2]
        all_goals (try (ring; done))
      · linear_combination m * ((l⁻¹ : Rˣ) : R) * h3
      · linear_combination -m * hl
      · linear_combination -m * hl
      · linear_combination 2 * m ^ 2 * hl + m ^ 2 * h3
      · linear_combination -(m ^ 3 * ((l⁻¹ : Rˣ) : R)) * hl - m ^ 3 * ((l⁻¹ : Rˣ) : R) * h3
      · linear_combination hl
      · linear_combination -((l⁻¹ : Rˣ) : R) * hl
      · linear_combination hl)

@[simp]
theorem s2AutC_rowMat {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (m : R) (l : Rˣ) :
    (s2AutC R h3 m l).rowMat (s2Basis R) = s2AutMatC R l m :=
  s2AutOfRowMat_rowMat _ _ _ _ _

@[simp]
theorem s2AutC_toFun {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (m : R) (l : Rˣ)
    (x : S2 R) (k : Fin 4) :
    (s2AutC R h3 m l x).toFun k = ∑ i : Fin 4, x.toFun i * s2AutMatC R l m i k :=
  s2AutOfRowMat_toFun _ _ _ _ _ x k

private lemma s2Aut_pattern_C {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (φ : NonUnitalAlgAut R (S2 R)) :
    φ.rowMat (s2Basis R) 0 1 = 0 ∧ φ.rowMat (s2Basis R) 0 3 = 0 ∧
      φ.rowMat (s2Basis R) 2 0 = 0 ∧ φ.rowMat (s2Basis R) 2 1 = 0 ∧
      φ.rowMat (s2Basis R) 2 3 = 0 ∧ (∀ j : Fin 4, j ≠ 3 → φ.rowMat (s2Basis R) 3 j = 0) := by
  obtain ⟨h3j, _⟩ := s2Aut_rowMat_three_eq φ
  have h01 := (s2Aut_rowMat_row0_eq_of_commRing φ).1
  have h03 : φ.rowMat (s2Basis R) 0 3 = 0 := by
    have hc3 := congrArg (fun z : S2 R ↦ z.toFun 3)
      (by rw [← aut_map_mul, s2_e0_mul_e0, aut_map_neg] :
        φ (s2Basis R 0) * φ (s2Basis R 0) = -φ (s2Basis R 0))
    simp only [S2.mul_toFun_three, S2.neg_toFun, s2RowMat_coord, h3, zero_mul, sub_zero] at hc3
    linear_combination hc3
  have he02 : φ (s2Basis R 0) * φ (s2Basis R 2) = φ (s2Basis R 2) := by
    rw [← aut_map_mul, s2_e0_mul_e2]
  have h21 : φ.rowMat (s2Basis R) 2 1 = 0 := by
    have hc1 := congrArg (fun z : S2 R ↦ z.toFun 1) he02
    simp only [S2.mul_toFun_one, s2RowMat_coord, h3, zero_mul, neg_zero, add_zero] at hc1
    exact hc1.symm
  have h23 : φ.rowMat (s2Basis R) 2 3 = 0 := by
    have hc3 := congrArg (fun z : S2 R ↦ z.toFun 3) he02
    simp only [S2.mul_toFun_three, s2RowMat_coord, h3, zero_mul, sub_zero] at hc3
    exact hc3.symm
  have h20 : φ.rowMat (s2Basis R) 2 0 = 0 := by
    have hc0 := congrArg (fun z : S2 R ↦ z.toFun 0)
      (by rw [← aut_map_mul, s2_e1_mul_e3] : φ (s2Basis R 1) * φ (s2Basis R 3) = φ (s2Basis R 2))
    simp only [S2.mul_toFun_zero, s2RowMat_coord, h3j 0 (by decide), h3j 1 (by decide),
      h3j 2 (by decide), mul_zero, sub_zero, add_zero, neg_zero] at hc0
    exact hc0.symm
  exact ⟨h01, h03, h20, h21, h23, h3j⟩

/-- Every `φ : NonUnitalAlgAut R (S2 R)` in Case (C) (`3 = 0`) has row matrix `s2AutMatC R l m`
for unique `(l, m)`. -/
theorem s2Aut_rowMat_eq_s2AutMatC {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (φ : NonUnitalAlgAut R (S2 R)) :
    ∃! p : Rˣ × R, φ.rowMat (s2Basis R) = s2AutMatC R p.1 p.2 := by
  obtain ⟨h01, h03, h20, h21, h23, h3j⟩ := s2Aut_pattern_C h3 φ
  obtain ⟨_, _, hN20, hN21, _, hN3j⟩ := s2Aut_pattern_C h3 φ⁻¹
  have h30 := h3j 0 (by decide); have h31 := h3j 1 (by decide); have h32 := h3j 2 (by decide)
  have h2neg1 : (2 : R) = -1 := by linear_combination h3
  have hMN22 : φ.rowMat (s2Basis R) 2 2 * φ⁻¹.rowMat (s2Basis R) 2 2 = 1 := by
    have h := congrFun (congrFun (φ.rowMat_mul_inv (s2Basis R)) 2) 2
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply_eq,
      h20, h21, hN3j 2 (by decide)] at h
    linear_combination h
  have hNM22 : φ⁻¹.rowMat (s2Basis R) 2 2 * φ.rowMat (s2Basis R) 2 2 = 1 := by
    have h := congrFun (congrFun (φ.rowMat_inv_mul (s2Basis R)) 2) 2
    rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply_eq, hN20, hN21, h32] at h
    linear_combination h
  have hM22u : IsUnit (φ.rowMat (s2Basis R) 2 2) := ⟨⟨_, _, hMN22, hNM22⟩, rfl⟩
  have hc13_2 := congrArg (fun z : S2 R ↦ z.toFun 2)
    (by rw [← aut_map_mul, s2_e1_mul_e3] : φ (s2Basis R 1) * φ (s2Basis R 3) = φ (s2Basis R 2))
  simp only [S2.mul_toFun_two, s2RowMat_coord, h30, h32, mul_zero, zero_add, sub_zero] at hc13_2
  have h22_eq' : φ.rowMat (s2Basis R) 2 2 =
      φ.rowMat (s2Basis R) 1 1 * φ.rowMat (s2Basis R) 3 3 := hc13_2.symm
  have hM11u : IsUnit (φ.rowMat (s2Basis R) 1 1) := isUnit_of_mul_isUnit_left (h22_eq' ▸ hM22u)
  have hc20_2 := congrArg (fun z : S2 R ↦ z.toFun 2)
    (by rw [← aut_map_mul, s2_e2_mul_e0, aut_map_smul] :
      φ (s2Basis R 2) * φ (s2Basis R 0) = (-2 : R) • φ (s2Basis R 2))
  simp only [S2.mul_toFun_two, S2.smul_toFun, s2RowMat_coord, h20, h21, h2neg1] at hc20_2
  have h00 : φ.rowMat (s2Basis R) 0 0 = 1 := hM22u.mul_right_cancel (by linear_combination hc20_2)
  have he21 : φ (s2Basis R 2) * φ (s2Basis R 1) = -φ (s2Basis R 0) := by
    rw [← aut_map_mul, s2_e2_mul_e1, aut_map_neg]
  have hc21_0 := congrArg (fun z : S2 R ↦ z.toFun 0) he21
  have hc21_2 := congrArg (fun z : S2 R ↦ z.toFun 2) he21
  simp only [S2.mul_toFun_zero, S2.mul_toFun_two, S2.neg_toFun, s2RowMat_coord, h20, h21, h00,
    h2neg1] at hc21_0 hc21_2
  have h22_11 : φ.rowMat (s2Basis R) 2 2 * φ.rowMat (s2Basis R) 1 1 = 1 := by
    linear_combination -hc21_0
  let l : Rˣ := ⟨φ.rowMat (s2Basis R) 1 1, φ.rowMat (s2Basis R) 2 2,
    mul_comm (φ.rowMat (s2Basis R) 2 2) (φ.rowMat (s2Basis R) 1 1) ▸ h22_11, h22_11⟩
  let m : R := φ.rowMat (s2Basis R) 1 0
  have h33 : φ.rowMat (s2Basis R) 3 3 = ((l⁻¹ : Rˣ) : R) ^ 2 := hM11u.mul_right_cancel (by
    have hl : (l : R) * ((l⁻¹ : Rˣ) : R) = 1 := Units.mul_inv l
    linear_combination h22_eq'.symm - ((l⁻¹ : Rˣ) : R) * hl)
  have hc01_2 := congrArg (fun z : S2 R ↦ z.toFun 2)
    (by rw [← aut_map_mul, s2_e0_mul_e1, aut_map_smul] :
      φ (s2Basis R 0) * φ (s2Basis R 1) = (-3 : R) • φ (s2Basis R 1))
  simp only [S2.mul_toFun_two, S2.smul_toFun, s2RowMat_coord, h00, h01, h3, h2neg1] at hc01_2
  have hc11_2 := congrArg (fun z : S2 R ↦ z.toFun 2)
    (by rw [← aut_map_mul, s2_e1_mul_e1, aut_map_zero] : φ (s2Basis R 1) * φ (s2Basis R 1) = 0)
  simp only [S2.mul_toFun_two, S2.zero_toFun, s2RowMat_coord, h2neg1] at hc11_2
  have h02 : φ.rowMat (s2Basis R) 0 2 = -(m * ((l⁻¹ : Rˣ) : R)) := by linear_combination hc21_2
  have h12 : φ.rowMat (s2Basis R) 1 2 = m ^ 2 * ((l⁻¹ : Rˣ) : R) := by
    rw [h02] at hc01_2; linear_combination hc01_2
  have h13 : φ.rowMat (s2Basis R) 1 3 = m ^ 3 * ((l⁻¹ : Rˣ) : R) ^ 2 := by
    have hmul : ((l⁻¹ : Rˣ) : R) * φ.rowMat (s2Basis R) 1 1 = 1 := Units.inv_mul l
    have hstep : φ.rowMat (s2Basis R) 1 1 * φ.rowMat (s2Basis R) 1 3 =
        m ^ 3 * ((l⁻¹ : Rˣ) : R) := by
      rw [h12] at hc11_2
      linear_combination hc11_2 - m ^ 3 * ((l⁻¹ : Rˣ) : R) * h3
    calc φ.rowMat (s2Basis R) 1 3
        = ((l⁻¹ : Rˣ) : R) * (φ.rowMat (s2Basis R) 1 1 * φ.rowMat (s2Basis R) 1 3) := by
          rw [← mul_assoc, hmul, one_mul]
      _ = ((l⁻¹ : Rˣ) : R) * (m ^ 3 * ((l⁻¹ : Rˣ) : R)) := by rw [hstep]
      _ = m ^ 3 * ((l⁻¹ : Rˣ) : R) ^ 2 := by ring
  refine ⟨⟨l, m⟩, ?_, fun ⟨l', m'⟩ hmat ↦ Prod.ext
    (Units.ext (by simpa [l] using (congrFun (congrFun hmat 1) 1).symm))
    (by simpa [m] using (congrFun (congrFun hmat 1) 0).symm)⟩
  set M := φ.rowMat (s2Basis R)
  have h11 : M 1 1 = (l : R) := rfl
  have h22 : M 2 2 = ((l⁻¹ : Rˣ) : R) := rfl
  have h10 : M 1 0 = m := rfl
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]

/-- In Case (C) (`3 = 0`), `NonUnitalAlgAut R (S2 R) ≃* aff2Subgroup R` directly via
`φ ↦ aff2Mk (φ.rowMat 1 0) l`. -/
noncomputable def s2AutEquivAff2CaseC (R : Type*) [CommRing R] (h3 : (3 : R) = 0) :
    NonUnitalAlgAut R (S2 R) ≃* aff2Subgroup R :=
  s2AutEquivAff2Lower (s2AutMatC R) (s2AutC R h3) (s2AutC_rowMat h3)
    (fun l₁ l₂ m₁ m₂ ↦ by rw [s2AutMatC_mul h3, mul_comm l₂ l₁, mul_comm (l₂ : R) m₁])
    (fun l m ↦ by simp) (fun l m ↦ by simp) (fun l m ↦ by simp) (s2Aut_rowMat_eq_s2AutMatC h3)

@[simp]
theorem s2AutEquivAff2CaseC_symm_apply {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (x : R) (t : Rˣ) :
    (s2AutEquivAff2CaseC R h3).symm (aff2Mk x t) = s2AutC R h3 x t := by
  dsimp only [s2AutEquivAff2CaseC, s2AutEquivAff2Lower]; simp

@[simp]
theorem s2AutEquivAff2CaseC_s2AutC {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (m : R) (l : Rˣ) : s2AutEquivAff2CaseC R h3 (s2AutC R h3 m l) = aff2Mk m l := by
  apply (s2AutEquivAff2CaseC R h3).symm.injective
  rw [MulEquiv.symm_apply_apply, s2AutEquivAff2CaseC_symm_apply]

@[simp]
theorem s2AutEquivAff2CaseC_coe_apply {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (φ : NonUnitalAlgAut R (S2 R)) (i j : Fin 2) :
    (((s2AutEquivAff2CaseC R h3 φ : aff2Subgroup R) : GL (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) i j =
      if i = 0 then (if j = 0 then 1 else φ.rowMat (s2Basis R) 1 0)
      else (if j = 0 then 0 else φ.rowMat (s2Basis R) 1 1) := by
  obtain ⟨⟨l, m⟩, hmat, _⟩ := s2Aut_rowMat_eq_s2AutMatC h3 φ
  have hφ : φ = s2AutC R h3 m l :=
    NonUnitalAlgAut.rowMat_inj (s2Basis R) (by rw [s2AutC_rowMat, hmat])
  rw [hφ, s2AutEquivAff2CaseC_s2AutC, s2AutC_rowMat]
  fin_cases i <;> fin_cases j <;> simp

/-- Proposition `\label{reima}`: in all three cases (`1/2, 1/3 ∈ R`; `1/3 ∈ R, 2R = 0`; or
`3R = 0`), `NonUnitalAlgAut R (S2 R) ≃* aff2Subgroup R`, with explicit matrix descriptions
`\eqref{tsrifeht}`, `\eqref{dnoceseht}`, and `\eqref{drihteht}`. -/
theorem s2_aut_characterization (R : Type*) [CommRing R]
    (hR : (IsUnit (2 : R) ∧ IsUnit (3 : R)) ∨ (IsUnit (3 : R) ∧ (2 : R) = 0) ∨ (3 : R) = 0) :
    Nonempty (NonUnitalAlgAut R (S2 R) ≃* aff2Subgroup R) ∧
      ((∀ (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)),
          let _ := h2.invertible; let _ := h3.invertible
          ∀ φ : NonUnitalAlgAut R (S2 R),
            ∃! p : Rˣ × R, φ.rowMat (s2Basis R) = s2AutMatA R p.1 p.2) ∧
        ((2 : R) = 0 → ∀ φ : NonUnitalAlgAut R (S2 R),
          ∃! p : Rˣ × R, φ.rowMat (s2Basis R) = s2AutMatB R p.1 p.2) ∧
        ((3 : R) = 0 → ∀ φ : NonUnitalAlgAut R (S2 R),
          ∃! p : Rˣ × R, φ.rowMat (s2Basis R) = s2AutMatC R p.1 p.2)) := by
  refine ⟨?_, ?_, s2Aut_rowMat_eq_s2AutMatB, s2Aut_rowMat_eq_s2AutMatC⟩
  · rcases hR with ⟨h2, h3⟩ | ⟨_, h2⟩ | h3
    · let _ := h2.invertible; let _ := h3.invertible; exact ⟨s2AutEquivAff2CaseA R⟩
    · exact ⟨s2AutEquivAff2CaseB R h2⟩
    · exact ⟨s2AutEquivAff2CaseC R h3⟩
  · intro h2 h3; let _ := h2.invertible; let _ := h3.invertible; exact s2Aut_rowMat_eq_s2AutMatA

section NonVacuity

private noncomputable instance instInvertibleTwoRat : Invertible (2 : ℚ) :=
  invertibleOfNonzero (by norm_num)

private noncomputable instance instInvertibleThreeRat : Invertible (3 : ℚ) :=
  invertibleOfNonzero (by norm_num)

/-- Non-vacuity check (Case A over `ℚ`): `NonUnitalAlgAut ℚ (S2 ℚ)` is non-abelian. -/
theorem s2Aut_nonabelian_rat :
    ∃ φ ψ : NonUnitalAlgAut ℚ (S2 ℚ), φ * ψ ≠ ψ * φ := by
  let u2 : ℚˣ := ⟨2, 2⁻¹, by norm_num, by norm_num⟩
  refine ⟨s2AutA ℚ 1 1, s2AutA ℚ 0 u2, fun h ↦ ?_⟩
  have h01 := congrArg (fun g : aff2Subgroup ℚ ↦ (g.1 : Matrix (Fin 2) (Fin 2) ℚ) 0 1)
    (congrArg (s2AutEquivAff2CaseA ℚ) h)
  simp only [map_mul, s2AutEquivAff2CaseA_s2AutA, aff2Mk_mul, aff2Mk_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, u2] at h01
  norm_num at h01

/-- Non-vacuity check (Case B over `ZMod 2`): `s2AutB (ZMod 2) rfl 1 1` is a nontrivial
involution. -/
theorem s2Aut_involution_zmod2 :
    ∃ φ : NonUnitalAlgAut (ZMod 2) (S2 (ZMod 2)), φ ≠ 1 ∧ φ * φ = 1 := by
  refine ⟨s2AutB (ZMod 2) rfl 1 1, fun h ↦ ?_, ?_⟩
  · have h10 := congrFun (congrFun (congrArg (fun ψ : NonUnitalAlgAut (ZMod 2) (S2 (ZMod 2)) ↦
      ψ.rowMat (s2Basis (ZMod 2))) h) 1) 0
    rw [s2AutB_rowMat, NonUnitalAlgAut.rowMat_one] at h10; revert h10; decide
  · apply (s2AutEquivAff2CaseB (ZMod 2) rfl).injective
    simp only [map_mul, s2AutEquivAff2CaseB_s2AutB, aff2Mk_mul, map_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Units.val_one, mul_one, Fin.zero_eta, Fin.isValue, Fin.mk_one, aff2Mk_apply,
        ↓reduceIte, one_ne_zero, OneMemClass.coe_one, ne_eq, zero_ne_one, not_false_eq_true,
        one_apply_ne, Matrix.one_apply_eq]
    decide

/-- Non-vacuity check (Case C over `ZMod 3`): `NonUnitalAlgAut (ZMod 3) (S2 (ZMod 3))` is
non-abelian. -/
theorem s2Aut_nonabelian_zmod3 :
    ∃ φ ψ : NonUnitalAlgAut (ZMod 3) (S2 (ZMod 3)), φ * ψ ≠ ψ * φ := by
  let u2 : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩
  refine ⟨s2AutC (ZMod 3) rfl 1 1, s2AutC (ZMod 3) rfl 0 u2, fun h ↦ ?_⟩
  have h01 := congrArg (fun g : aff2Subgroup (ZMod 3) ↦
    (g.1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1) (congrArg (s2AutEquivAff2CaseC (ZMod 3) rfl) h)
  simp only [map_mul, s2AutEquivAff2CaseC_s2AutC, aff2Mk_mul, aff2Mk_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, u2] at h01
  revert h01; decide

end NonVacuity

end CaseBC

end Papers.arxiv_2301_00388
