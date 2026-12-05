module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Symmetric Group Algebra $\mathbb{C}[\mathfrak{S}_k]$

Algebraic $*$-structure on $\mathbb{C}[\mathfrak{S}_k]$ via `MonoidAlgebra ℂ (Equiv.Perm (Fin k))`,
canonical permutation basis $u_\eta$, and identity-coefficient tracial functional $b \mapsto b(1)$.

## Main declarations

- `groupAlgStar`, `instGroupAlgStarRing`, `instGroupAlgStarModule`: conjugate-linear
  anti-multiplicative $*$-involution on $\mathbb{C}[\mathfrak{S}_k]$ (scoped `SkGroupAlgStar`).
- `groupAlgBasis`: basis elements $u_\eta \in \mathbb{C}[\mathfrak{S}_k]$.
- `unitCoeff`: linear functional $b \mapsto b(1)$ with traciality (`unitCoeff_mul_comm`) and
  positivity (`unitCoeff_mul_star_self_nonneg`).

## Source correspondence

Formalizes Definition 2.3(1) ($\mathbb{C}[\mathfrak{S}_k]$) and the tracial unit-coefficient form
of Section 2.1 of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_11439

local notation3 "SkAlg " k:arg => MonoidAlgebra ℂ (Equiv.Perm (Fin k))

section GroupAlgebra

variable {k : ℕ}

/-- Conjugate-linear anti-multiplicative $*$-involution on $\mathbb{C}[\mathfrak{S}_k]$. -/
noncomputable def groupAlgStar (b : SkAlg k) : SkAlg k :=
  b.coeff.sum fun η c ↦ MonoidAlgebra.single η⁻¹ (star c)

theorem groupAlgStar_def (b : SkAlg k) :
    groupAlgStar b = b.coeff.sum fun η c ↦ MonoidAlgebra.single η⁻¹ (star c) := by
  rw [groupAlgStar]

@[simp] theorem groupAlgStar_single (η : Equiv.Perm (Fin k)) (c : ℂ) :
    groupAlgStar (MonoidAlgebra.single η c) = MonoidAlgebra.single η⁻¹ (star c) := by
  rw [groupAlgStar_def, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

@[simp] theorem groupAlgStar_zero : groupAlgStar (0 : SkAlg k) = 0 := by
  simp [groupAlgStar_def]

@[simp] theorem groupAlgStar_one : groupAlgStar (1 : SkAlg k) = 1 := by
  rw [MonoidAlgebra.one_def, groupAlgStar_single, inv_one, star_one]

/-- Additivity of `groupAlgStar`. -/
theorem groupAlgStar_add (x y : SkAlg k) :
    groupAlgStar (x + y) = groupAlgStar x + groupAlgStar y := by
  rw [groupAlgStar_def, MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [MonoidAlgebra.single_add])

/-- Scoped `StarRing` on $\mathbb{C}[\mathfrak{S}_k]$ (`open scoped SkGroupAlgStar`). -/
@[expose, instance_reducible]
noncomputable def instGroupAlgStarRing (k : ℕ) : StarRing (SkAlg k) where
  star := groupAlgStar
  star_involutive x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact groupAlgStar_zero
    | add _ _ hu hv => rw [groupAlgStar_add, groupAlgStar_add, hu, hv]
    | single _ _ => simp
  star_mul x y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [groupAlgStar_zero]
    | add _ _ hu hv => rw [add_mul, groupAlgStar_add, groupAlgStar_add, hu, hv, mul_add]
    | single _ _ =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp [groupAlgStar_zero]
      | add _ _ hu hv => rw [mul_add, groupAlgStar_add, groupAlgStar_add, hu, hv, add_mul]
      | single _ _ => simp [MonoidAlgebra.single_mul_single, mul_inv_rev, mul_comm]
  star_add := groupAlgStar_add

scoped[SkGroupAlgStar] attribute [instance]
  Papers.arxiv_2307_11439.instGroupAlgStarRing

open scoped SkGroupAlgStar

/-- Scoped `StarModule ℂ` on $\mathbb{C}[\mathfrak{S}_k]$. -/
theorem instGroupAlgStarModule (k : ℕ) : StarModule ℂ (SkAlg k) where
  star_smul r x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hu hv => rw [smul_add, star_add, star_add, hu, hv, smul_add]
    | single η c =>
      change groupAlgStar (r • MonoidAlgebra.single η c) =
        star r • groupAlgStar (MonoidAlgebra.single η c)
      rw [MonoidAlgebra.smul_single', groupAlgStar_single, groupAlgStar_single,
        MonoidAlgebra.smul_single', star_mul', mul_comm]

scoped[SkGroupAlgStar] attribute [instance]
  Papers.arxiv_2307_11439.instGroupAlgStarModule

theorem star_eq_groupAlgStar (b : SkAlg k) : star b = groupAlgStar b := rfl

@[simp] theorem coeff_groupAlgStar (b : SkAlg k) (η : Equiv.Perm (Fin k)) :
    (star b).coeff η = star (b.coeff η⁻¹) := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hu hv =>
    rw [star_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hu, hv, star_add]
  | single _ _ =>
    classical
    simp only [star_eq_groupAlgStar, groupAlgStar_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, inv_eq_iff_eq_inv]
    split_ifs <;> simp

/-- Canonical basis element $u_\eta \in \mathbb{C}[\mathfrak{S}_k]$. -/
noncomputable def groupAlgBasis (k : ℕ) (η : Equiv.Perm (Fin k)) : SkAlg k :=
  MonoidAlgebra.single η 1

theorem groupAlgBasis_def (k : ℕ) (η : Equiv.Perm (Fin k)) :
    groupAlgBasis k η = MonoidAlgebra.single η 1 := by rw [groupAlgBasis]

@[simp] theorem groupAlgBasis_one (k : ℕ) : groupAlgBasis k 1 = 1 := by
  rw [groupAlgBasis_def, MonoidAlgebra.one_def]

@[simp] theorem groupAlgBasis_mul (k : ℕ) (η η' : Equiv.Perm (Fin k)) :
    groupAlgBasis k η * groupAlgBasis k η' = groupAlgBasis k (η * η') := by
  simp [groupAlgBasis_def, MonoidAlgebra.single_mul_single]

@[simp] theorem groupAlgBasis_star (k : ℕ) (η : Equiv.Perm (Fin k)) :
    star (groupAlgBasis k η) = groupAlgBasis k η⁻¹ := by
  simp [groupAlgBasis_def, star_eq_groupAlgStar]

/-- Linear functional extracting the identity coefficient $b(1)$ in $\mathbb{C}[\mathfrak{S}_k]$.
-/
noncomputable def unitCoeff : SkAlg k →ₗ[ℂ] ℂ where
  toFun b := b.coeff 1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem unitCoeff_def (b : SkAlg k) : unitCoeff b = b.coeff 1 := by rw [unitCoeff]; rfl

@[simp] theorem unitCoeff_one : unitCoeff (1 : SkAlg k) = 1 := by
  simp [unitCoeff_def, MonoidAlgebra.one_def]

@[simp] theorem unitCoeff_single (η : Equiv.Perm (Fin k)) (c : ℂ) :
    unitCoeff (MonoidAlgebra.single η c) = if η = 1 then c else 0 := by
  classical simp [unitCoeff_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]

@[simp] theorem unitCoeff_groupAlgBasis (k : ℕ) (η : Equiv.Perm (Fin k)) :
    unitCoeff (groupAlgBasis k η) = if η = 1 then 1 else 0 := by simp [groupAlgBasis_def]

@[simp] theorem unitCoeff_star (b : SkAlg k) : unitCoeff (star b) = star (unitCoeff b) := by
  rw [unitCoeff_def, unitCoeff_def, coeff_groupAlgStar, inv_one]

/-- Basis expansion $b = \sum_\eta b(\eta) u_\eta$ in $\mathbb{C}[\mathfrak{S}_k]$. -/
theorem groupAlg_eq_sum_basis (b : SkAlg k) :
    b = ∑ η : Equiv.Perm (Fin k), b.coeff η • groupAlgBasis k η := by
  classical
  apply MonoidAlgebra.coeff_injective; ext τ
  simp [groupAlgBasis_def, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]

/-- Coefficient extraction $\mathrm{unitCoeff}(b u_\eta^*) = b(\eta)$. -/
theorem unitCoeff_mul_star_groupAlgBasis (b : SkAlg k) (η : Equiv.Perm (Fin k)) :
    unitCoeff (b * star (groupAlgBasis k η)) = b.coeff η := by
  classical
  conv_lhs => rw [groupAlg_eq_sum_basis b]
  rw [Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul, groupAlgBasis_star, groupAlgBasis_mul,
    unitCoeff_groupAlgBasis, smul_eq_mul, mul_ite, mul_one, mul_zero, mul_inv_eq_one,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Identity coefficient formula $\mathrm{unitCoeff}(b c^*) = \sum_\eta b(\eta) \overline{c(\eta)}$.
-/
theorem unitCoeff_mul_star (b c : SkAlg k) :
    unitCoeff (b * star c) = ∑ η : Equiv.Perm (Fin k), b.coeff η * star (c.coeff η) := by
  classical
  conv_lhs => rw [groupAlg_eq_sum_basis c]
  simp only [star_sum, star_smul, Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
    unitCoeff_mul_star_groupAlgBasis, smul_eq_mul, mul_comm]

/-- Traciality of `unitCoeff` on $\mathbb{C}[\mathfrak{S}_k]$. -/
theorem unitCoeff_mul_comm (b c : SkAlg k) : unitCoeff (b * c) = unitCoeff (c * b) := by
  have hc := unitCoeff_mul_star b (star c); have hb := unitCoeff_mul_star c (star b)
  simp only [star_star] at hc hb; rw [hc, hb]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun η ↦ by
    rw [Equiv.inv_apply, coeff_groupAlgStar, coeff_groupAlgStar, inv_inv, star_star, star_star,
      mul_comm]

/-- Nonnegativity of `unitCoeff` on $b b^*$. -/
theorem unitCoeff_mul_star_self_nonneg (b : SkAlg k) :
    0 ≤ (unitCoeff (b * star b)).re ∧ (unitCoeff (b * star b)).im = 0 := by
  rw [unitCoeff_mul_star]
  simp only [Complex.re_sum, Complex.im_sum, Complex.star_def, Complex.mul_conj']
  exact ⟨Finset.sum_nonneg fun η _ ↦ by rw [← Complex.ofReal_pow, Complex.ofReal_re]; positivity,
    Finset.sum_eq_zero fun η _ ↦ by rw [← Complex.ofReal_pow, Complex.ofReal_im]⟩

end GroupAlgebra

end Papers.arxiv_2307_11439
