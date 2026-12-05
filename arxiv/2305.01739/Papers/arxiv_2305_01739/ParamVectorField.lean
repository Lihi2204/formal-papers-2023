module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatjana Petek, Valery G. Romanovski,
   "Computation of Normal Forms for Systems with Many Parameters", arXiv:2305.01739,
   https://arxiv.org/abs/2305.01739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.PoincareDulac.LieSeries
public import Papers.arxiv_2305_01739.GradedParamRing
public import Mathlib.Algebra.Lie.Subalgebra

/-!
# Parametric Vector Field Module M and Lie Brackets

This module embeds the parametric formal vector field space `M` of Petek and Romanovski into
`Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)` over any commutative ring `F`,
proves its representation and Lie-bracket closure properties, constructs the `F`-Lie subalgebra
`paramFieldLieSubalgebra` and its level filtration `levelSubmodule` / `levelGeSubmodule`, proves
level-lifting under iterated adjoint operators, and formalizes errata witnesses for `U_s^ℓ`.

## Main declarations

- `Papers.arxiv_2305_01739.shiftExp`, `Papers.arxiv_2305_01739.unshiftExp`,
  `Papers.arxiv_2305_01739.shiftNatExp`: exponent shift maps relating `x_j x^m` and `x^d`.
- `Papers.arxiv_2305_01739.MemParamField`, `Papers.arxiv_2305_01739.memParamField_iff`,
  `Papers.arxiv_2305_01739.memParamField_component_iff`,
  `Papers.arxiv_2305_01739.hadamardSMul`, `Papers.arxiv_2305_01739.paramTerm`:
  membership in `M`, `R_m`-polynomial characterization, Hadamard `F^n`-action, and monomial terms.
- `Papers.arxiv_2305_01739.paramVecCoeff`,
  `Papers.arxiv_2305_01739.paramVecCoeff_eq_zero_of_notMem`,
  `Papers.arxiv_2305_01739.coeff_eq_paramVecCoeff`: parameter-indexed representation in `M`.
- `Papers.arxiv_2305_01739.bracketCoeffVec`, `Papers.arxiv_2305_01739.lie_paramTerm`,
  `Papers.arxiv_2305_01739.paramFieldLieSubalgebra`,
  `Papers.arxiv_2305_01739.paramVecCoeff_lie`: bracket formula, subalgebra `M`, series formula.
- `Papers.arxiv_2305_01739.levelSubmodule`, `Papers.arxiv_2305_01739.levelGeSubmodule`,
  `Papers.arxiv_2305_01739.levelProj`, `Papers.arxiv_2305_01739.lie_mem_levelSubmodule`,
  `Papers.arxiv_2305_01739.iterate_ad_mem_levelSubmodule`: level filtration `U_s^ℓ ∩ M`.
- `Papers.arxiv_2305_01739.errata_minimal_witness`,
  `Papers.arxiv_2305_01739.errata_ex_degree_two_witness`,
  `Papers.arxiv_2305_01739.errata_ex_degree_one_witness`: negative-exponent witnesses in `U_s^ℓ`.

## Source correspondence

- `main.tex` (`arXiv:2305.01739v1`, Sections 3.1–3.2):
  - Space `M = M_1 × ... × M_n` and `\eqref{eq:M}`: `MemParamField`, `memParamField_iff`,
    `memParamField_component_iff`, `hadamardSMul`.
  - Representation Lemma: `paramTerm`, `paramVecCoeff`, `paramVecCoeff_eq_zero_of_notMem`,
    `coeff_eq_paramVecCoeff`, `ext_paramVecCoeff`.
  - Lemma `\ref{lem_tpm}` and Corollary (`\eqref{tpm}`, `\eqref{alphamunu}`, `\eqref{tp}`):
    `bracketCoeffVec`, `lie_paramTerm`, `MemParamField.lie`, `paramFieldLieSubalgebra`,
    `paramVecCoeff_lie`.
  - Level filtration `U_s^ℓ ∩ M` and `\eqref{ad_i}`: `levelSubmodule`, `levelGeSubmodule`,
    `levelProj`, `lie_mem_levelSubmodule`, `iterate_ad_mem_levelSubmodule`.

## Formalization Notes

In `main.tex` (`arXiv:2305.01739v1`, Section 3.2), the discussion of
`\mathcal{U}_s^\ell`, `U_s`, and its rank `\binom{\ell + s - 1}{s}` assumes every `|\mu| = s`
gives `(1 ⊙ x) a^\mu x^{L(\mu)} ∈ M`. When `Ltilde` has `-1` entries (as in `\eqref{ex}`), `L(\mu)`
can have entries `≤ -2` for `s ≥ 2` and `L_i(\mu) = -1` forces `θ_\mu` to vanish off `i` at
`s = 1`, witnessed by `errata_minimal_witness`, `errata_ex_degree_two_witness`, and
`errata_ex_degree_one_witness`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_01739

open PaperLib

/-! ### 1. Exponent shifting -/

section ShiftExp
variable {ℓ n : ℕ}

/-- Shifted integer exponent `m + e_j` representing the phase-variable exponent of `x_j x^m`. -/
def shiftExp (j : Fin n) (m : Fin n → ℤ) : Fin n → ℤ := fun i ↦ if i = j then m j + 1 else m i
theorem shiftExp_def (j : Fin n) (m : Fin n → ℤ) :
    shiftExp j m = fun i ↦ if i = j then m j + 1 else m i := rfl
@[simp, grind =] theorem shiftExp_apply (j : Fin n) (m : Fin n → ℤ) (i : Fin n) :
    shiftExp j m i = if i = j then m j + 1 else m i := rfl
theorem shiftExp_self (j : Fin n) (m : Fin n → ℤ) : shiftExp j m j = m j + 1 := by simp
theorem shiftExp_of_ne {i j : Fin n} (hij : i ≠ j) (m : Fin n → ℤ) :
    shiftExp j m i = m i := by simp [hij]

/-- Unshifted integer exponent `d - e_j` recovering `m` from `x^d` in component `j`. -/
def unshiftExp (j : Fin n) (d : Fin n →₀ ℕ) : Fin n → ℤ :=
  fun i ↦ (d i : ℤ) - if i = j then 1 else 0
theorem unshiftExp_def (j : Fin n) (d : Fin n →₀ ℕ) :
    unshiftExp j d = fun i ↦ (d i : ℤ) - if i = j then 1 else 0 := rfl
@[simp, grind =] theorem unshiftExp_apply (j : Fin n) (d : Fin n →₀ ℕ) (i : Fin n) :
    unshiftExp j d i = (d i : ℤ) - if i = j then 1 else 0 := rfl

/-- Natural-number monomial exponent corresponding to `shiftExp j m` when nonnegative. -/
def shiftNatExp (j : Fin n) (m : Fin n → ℤ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (shiftExp j m i).toNat
theorem shiftNatExp_def (j : Fin n) (m : Fin n → ℤ) :
    shiftNatExp j m = Finsupp.equivFunOnFinite.symm fun i ↦ (shiftExp j m i).toNat := rfl
@[simp, grind =] theorem shiftNatExp_apply (j : Fin n) (m : Fin n → ℤ) (i : Fin n) :
    shiftNatExp j m i = (shiftExp j m i).toNat := rfl
theorem shiftExp_nonneg_of_mem_admissible {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {m : Fin n → ℤ}
    {j : Fin n} (hm : m ∈ admissibleTargetSet Ltilde) (hpos : ∀ i : Fin n, i ≠ j → 0 ≤ m i) :
    ∀ i : Fin n, 0 ≤ shiftExp j m i := fun i ↦ by
  rw [shiftExp_apply]; split_ifs with hij
  · have := hm.1 j; omega
  · exact hpos i hij
theorem natCast_shiftNatExp_eq {j : Fin n} {m : Fin n → ℤ}
    (hm : ∀ i : Fin n, 0 ≤ shiftExp j m i) (i : Fin n) :
    (shiftNatExp j m i : ℤ) = shiftExp j m i := Int.toNat_of_nonneg (hm i)
theorem shiftNatExp_eq_iff {j : Fin n} {m : Fin n → ℤ}
    (hm : ∀ i : Fin n, 0 ≤ shiftExp j m i) (d : Fin n →₀ ℕ) :
    d = shiftNatExp j m ↔ ∀ i : Fin n, (d i : ℤ) = shiftExp j m i :=
  ⟨fun h i ↦ by rw [h, natCast_shiftNatExp_eq hm i], fun h ↦
    Finsupp.ext fun i ↦ by have hi := h i; rw [shiftNatExp_apply]; omega⟩
theorem eq_shiftExp_iff_eq_unshiftExp (j : Fin n) (d : Fin n →₀ ℕ) (m : Fin n → ℤ) :
    (∀ i : Fin n, (d i : ℤ) = shiftExp j m i) ↔ m = unshiftExp j d :=
  ⟨fun h ↦ funext fun i ↦ by have hi := h i; by_cases hij : i = j <;> simp [hij] at hi ⊢ <;> omega,
   fun h i ↦ by by_cases hij : i = j <;> simp [h, hij]⟩
theorem shiftExp_nonneg_of_eq {j : Fin n} {d : Fin n →₀ ℕ} {m : Fin n → ℤ}
    (h : ∀ i : Fin n, (d i : ℤ) = shiftExp j m i) : ∀ i : Fin n, 0 ≤ shiftExp j m i :=
  fun i ↦ by rw [← h i]; exact Int.natCast_nonneg (d i)
@[simp] theorem shiftNatExp_zero (j : Fin n) : shiftNatExp j 0 = Finsupp.single j 1 := by
  ext i; by_cases hij : i = j <;> simp [hij]
end ShiftExp

/-! ### 2. Parametric vector field space `M` and Hadamard `F^n`-module -/

section ParamFieldSpace
variable {F : Type*} [CommRing F] {ℓ n : ℕ}

/-- Membership predicate characterizing `M`: every nonzero monomial `c a^μ x^d ∂_j` satisfies
`L(μ) ∈ ℳ` and `d = L(μ) + e_j`. -/
def MemParamField (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) : Prop :=
  ∀ (j : Fin n) (d : Fin n →₀ ℕ) (μ : Fin ℓ →₀ ℕ),
    MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v) ≠ 0 →
      paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde ∧
        ∀ i : Fin n, (d i : ℤ) = shiftExp j (paramExpMap Ltilde μ) i
theorem memParamField_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :
    MemParamField Ltilde v ↔
      ∀ (j : Fin n) (d : Fin n →₀ ℕ) (μ : Fin ℓ →₀ ℕ),
        MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v) ≠ 0 →
          paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde ∧
            ∀ i : Fin n, (d i : ℤ) = shiftExp j (paramExpMap Ltilde μ) i := Iff.rfl
theorem memParamField_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :
    MemParamField Ltilde v ↔
      ∀ (j : Fin n) (d : Fin n →₀ ℕ) (μ : Fin ℓ →₀ ℕ),
        MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v) ≠ 0 →
          paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde ∧
            (fun i : Fin n ↦ (d i : ℤ)) = shiftExp j (paramExpMap Ltilde μ) := by
  simp only [memParamField_def, funext_iff]
theorem memParamField_iff_unshiftExp (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :
    MemParamField Ltilde v ↔
      ∀ (j : Fin n) (d : Fin n →₀ ℕ) (μ : Fin ℓ →₀ ℕ),
        MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v) ≠ 0 →
          unshiftExp j d ∈ admissibleTargetSet Ltilde ∧ paramExpMap Ltilde μ = unshiftExp j d := by
  refine forall₃_congr fun j d μ ↦ imp_congr_right fun _ ↦ ⟨fun ⟨hm, hd⟩ ↦ ?_, fun ⟨hm, hmu⟩ ↦ ?_⟩
  · have hmu := (eq_shiftExp_iff_eq_unshiftExp j d (paramExpMap Ltilde μ)).mp hd
    exact ⟨hmu ▸ hm, hmu⟩
  · exact ⟨hmu.symm ▸ hm, (eq_shiftExp_iff_eq_unshiftExp j d (paramExpMap Ltilde μ)).mpr hmu⟩

/-- Componentwise `R_m`-polynomial characterization of `M` when every row sum of `Ltilde` is at
least `1`. -/
theorem memParamField_component_iff {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :
    MemParamField Ltilde v ↔
      ∀ (j : Fin n) (d : Fin n →₀ ℕ),
        (Dynamics.FormalVectorField.coeff j d v ≠ 0 →
          unshiftExp j d ∈ admissibleTargetSet Ltilde) ∧
        ∃ p : MvPolynomial (Fin ℓ) F, p ∈ gradedPiece (F := F) Ltilde (unshiftExp j d) ∧
          Dynamics.FormalVectorField.coeff j d v = (p : MvPowerSeries (Fin ℓ) F) := by
  classical
  rw [memParamField_iff_unshiftExp]
  refine ⟨fun hv j d ↦ ⟨fun hne ↦ ?_, ?_⟩, fun hv j d μ hμ ↦ ?_⟩
  · obtain ⟨μ, hμ⟩ : ∃ μ, MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v) ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hne (MvPowerSeries.ext hnone)
    exact (hv j d μ hμ).1
  · set m := unshiftExp j d; set S := (paramExpMap_fiber_finite hsum m).toFinset
    refine ⟨∑ μ ∈ S, MvPolynomial.monomial μ
      (MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v)),
      mem_gradedPiece_iff.mpr (IsMPoly.sum S _ fun μ hμ ↦
        isMPoly_monomial_of_eq Ltilde ((paramExpMap_fiber_finite hsum m).mem_toFinset.mp hμ) _), ?_⟩
    ext μ; rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum, map_sum]
    simp_rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial,
      MvPowerSeries.coeff_monomial]
    by_cases hμ : paramExpMap Ltilde μ = m
    · rw [Finset.sum_eq_single μ (fun ν _ hνμ ↦ ite_eq_right fun h ↦ by subst h; exact hνμ rfl)
        (fun hn ↦ absurd ((paramExpMap_fiber_finite hsum m).mem_toFinset.mpr hμ) hn),
        ite_eq_left rfl]
    · have hc0 : MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v) = 0 := by
        by_contra hc; exact hμ (hv j d μ hc).2
      rw [hc0]; exact (Finset.sum_eq_zero fun ν hν ↦ ite_eq_right fun h ↦ by
        subst h; exact hμ ((paramExpMap_fiber_finite hsum m).mem_toFinset.mp hν)).symm
  · obtain ⟨hadm, p, hp, hpeq⟩ := hv j d
    have hne : Dynamics.FormalVectorField.coeff j d v ≠ 0 :=
      fun hz ↦ by rw [hz, map_zero] at hμ; exact hμ rfl
    rw [hpeq, MvPolynomial.coeff_coe] at hμ
    exact ⟨hadm hne, (mem_gradedPiece_iff.mp hp) μ (MvPolynomial.mem_support_iff.mpr hμ)⟩

theorem memParamField_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    MemParamField Ltilde (0 : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :=
  fun _ _ _ hμ ↦ by simp at hμ
theorem MemParamField.add {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {u v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hu : MemParamField Ltilde u) (hv : MemParamField Ltilde v) :
    MemParamField Ltilde (u + v) := fun j d μ hμ ↦ by
  rw [Dynamics.FormalVectorField.coeff_add, map_add] at hμ
  by_cases hcu : MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d u) = 0
  · rw [hcu, zero_add] at hμ; exact hv j d μ hμ
  · exact hu j d μ hcu
theorem MemParamField.neg {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {u : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hu : MemParamField Ltilde u) : MemParamField Ltilde (-u) := fun j d μ hμ ↦ by
  rw [Dynamics.FormalVectorField.coeff_neg, map_neg, neg_ne_zero] at hμ; exact hu j d μ hμ
theorem MemParamField.sub {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {u v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hu : MemParamField Ltilde u) (hv : MemParamField Ltilde v) :
    MemParamField Ltilde (u - v) := by rw [sub_eq_add_neg]; exact hu.add hv.neg
theorem MemParamField.smul {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (c : F)
    {u : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hu : MemParamField Ltilde u) : MemParamField Ltilde (c • u) := fun j d μ hμ ↦ by
  rw [Dynamics.FormalVectorField.coeff_smul_of_tower, MvPowerSeries.coeff_smul] at hμ
  exact hu j d μ (right_ne_zero_of_mul hμ)
theorem memParamField_sum {ι : Type*} (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : Finset ι)
    (f : ι → Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F))
    (hf : ∀ i ∈ s, MemParamField Ltilde (f i)) : MemParamField Ltilde (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memParamField_zero Ltilde
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Componentwise Hadamard `F^n`-action: `(φ •_H v)_j = φ_j v_j`. -/
def hadamardSMul (φ : Fin n → F)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :
    Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F) :=
  ⟨fun j ↦ MvPowerSeries.C (MvPowerSeries.C (φ j)) * v.val j⟩

/-- Scoped infix notation for the Hadamard `F^n`-action. -/
scoped infixr:73 " •_H " => hadamardSMul

theorem hadamardSMul_def (φ : Fin n → F)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :
    hadamardSMul φ v = ⟨fun j ↦ MvPowerSeries.C (MvPowerSeries.C (φ j)) * v.val j⟩ := rfl
@[simp, grind =] theorem val_hadamardSMul (φ : Fin n → F)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) (j : Fin n) :
    (hadamardSMul φ v).val j = MvPowerSeries.C (MvPowerSeries.C (φ j)) * v.val j := rfl
@[simp] theorem coeff_hadamardSMul (φ : Fin n → F)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) (j : Fin n)
    (d : Fin n →₀ ℕ) : Dynamics.FormalVectorField.coeff j d (hadamardSMul φ v) =
      MvPowerSeries.C (φ j) * Dynamics.FormalVectorField.coeff j d v := by
  rw [Dynamics.FormalVectorField.coeff_def, val_hadamardSMul, MvPowerSeries.coeff_C_mul,
    Dynamics.FormalVectorField.coeff_def]
@[simp] theorem hadamardSMul_one
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :
    hadamardSMul (fun _ ↦ (1 : F)) v = v :=
  Dynamics.FormalVectorField.ext_val_iff.mpr fun _ ↦ by simp
@[simp] theorem hadamardSMul_zero (φ : Fin n → F) :
    hadamardSMul φ (0 : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) = 0 :=
  Dynamics.FormalVectorField.ext_val_iff.mpr fun _ ↦ by simp
@[simp] theorem zero_hadamardSMul
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :
    hadamardSMul (0 : Fin n → F) v = 0 :=
  Dynamics.FormalVectorField.ext_val_iff.mpr fun _ ↦ by simp
theorem hadamardSMul_add (φ : Fin n → F)
    (u v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :
    hadamardSMul φ (u + v) = hadamardSMul φ u + hadamardSMul φ v :=
  Dynamics.FormalVectorField.ext_val_iff.mpr fun _ ↦ by simp [mul_add]
theorem add_hadamardSMul (φ ψ : Fin n → F)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :
    hadamardSMul (φ + ψ) v = hadamardSMul φ v + hadamardSMul ψ v :=
  Dynamics.FormalVectorField.ext_val_iff.mpr fun _ ↦ by simp [add_mul]
theorem hadamardSMul_mul (φ ψ : Fin n → F)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :
    hadamardSMul (φ * ψ) v = hadamardSMul φ (hadamardSMul ψ v) :=
  Dynamics.FormalVectorField.ext_val_iff.mpr fun _ ↦ by simp [mul_assoc]
theorem MemParamField.hadamardSMul {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (φ : Fin n → F)
    {v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hv : MemParamField Ltilde v) : MemParamField Ltilde (hadamardSMul φ v) := fun j d μ hμ ↦ by
  rw [coeff_hadamardSMul, MvPowerSeries.coeff_C_mul] at hμ
  exact hv j d μ (right_ne_zero_of_mul hμ)

/-- Elementary parametric vector field monomial `(θ ⊙ x) a^μ x^{L(μ)}`. -/
def paramTerm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ) (θ : Fin n → F) :
    Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F) :=
  ⟨fun j ↦ if ∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i then
    MvPowerSeries.monomial (shiftNatExp j (paramExpMap Ltilde μ)) (MvPowerSeries.monomial μ (θ j))
  else 0⟩
theorem paramTerm_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ) (θ : Fin n → F) :
    paramTerm Ltilde μ θ = ⟨fun j ↦ if ∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i then
      MvPowerSeries.monomial (shiftNatExp j (paramExpMap Ltilde μ)) (MvPowerSeries.monomial μ (θ j))
    else 0⟩ := rfl
@[simp, grind =] theorem val_paramTerm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ)
    (θ : Fin n → F) (j : Fin n) : (paramTerm Ltilde μ θ).val j =
      if ∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i then
        MvPowerSeries.monomial (shiftNatExp j (paramExpMap Ltilde μ))
          (MvPowerSeries.monomial μ (θ j)) else 0 := rfl
theorem coeff_paramTerm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ) (θ : Fin n → F)
    (j : Fin n) (d : Fin n →₀ ℕ) : Dynamics.FormalVectorField.coeff j d (paramTerm Ltilde μ θ) =
      if (∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i) ∧
          d = shiftNatExp j (paramExpMap Ltilde μ) then MvPowerSeries.monomial μ (θ j) else 0 := by
  classical
  rw [Dynamics.FormalVectorField.coeff_def, val_paramTerm]
  by_cases h1 : ∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i
  · rw [ite_eq_left h1, MvPowerSeries.coeff_monomial]; by_cases h2 : d = shiftNatExp j
      (paramExpMap Ltilde μ)
    · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
    · rw [ite_eq_right h2, ite_eq_right fun h ↦ h2 h.2]
  · rw [ite_eq_right h1, map_zero, ite_eq_right fun h ↦ h1 h.1]
theorem coeff_coeff_paramTerm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ)
    (θ : Fin n → F) (j : Fin n) (d : Fin n →₀ ℕ) (ν : Fin ℓ →₀ ℕ) :
    MvPowerSeries.coeff ν (Dynamics.FormalVectorField.coeff j d (paramTerm Ltilde μ θ)) =
      if (∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i) ∧
          d = shiftNatExp j (paramExpMap Ltilde μ) ∧ ν = μ then θ j else 0 := by
  classical
  rw [coeff_paramTerm]
  by_cases h12 : (∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i) ∧
      d = shiftNatExp j (paramExpMap Ltilde μ)
  · rw [ite_eq_left h12, MvPowerSeries.coeff_monomial]; by_cases h3 : ν = μ
    · rw [ite_eq_left h3, ite_eq_left ⟨h12.1, h12.2, h3⟩]
    · rw [ite_eq_right h3, ite_eq_right fun h ↦ h3 h.2.2]
  · rw [ite_eq_right h12, map_zero, ite_eq_right fun h ↦ h12 ⟨h.1, h.2.1⟩]
@[simp] theorem paramTerm_zero_right (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ) :
    paramTerm Ltilde μ (0 : Fin n → F) = 0 := Dynamics.FormalVectorField.ext_val_iff.mpr fun j ↦ by
  rw [val_paramTerm, Dynamics.FormalVectorField.val_zero, Pi.zero_apply]; split_ifs <;> simp
theorem paramTerm_add_right (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ)
    (θ₁ θ₂ : Fin n → F) :
    paramTerm Ltilde μ (θ₁ + θ₂) = paramTerm Ltilde μ θ₁ + paramTerm Ltilde μ θ₂ :=
  Dynamics.FormalVectorField.ext_val_iff.mpr fun j ↦ by
    rw [Dynamics.FormalVectorField.val_add, Pi.add_apply, val_paramTerm, val_paramTerm,
      val_paramTerm]; split_ifs <;> simp [map_add]
theorem paramTerm_smul_right (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ) (c : F)
    (θ : Fin n → F) : paramTerm Ltilde μ (c • θ) = c • paramTerm Ltilde μ θ :=
  Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext fun ν ↦ by
    rw [Dynamics.FormalVectorField.coeff_smul_of_tower, MvPowerSeries.coeff_smul,
      coeff_coeff_paramTerm, coeff_coeff_paramTerm]
    split_ifs <;> simp
theorem hadamardSMul_paramTerm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ)
    (φ θ : Fin n → F) : hadamardSMul φ (paramTerm Ltilde μ θ) = paramTerm Ltilde μ (φ * θ) :=
  Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext fun ν ↦ by
    rw [coeff_hadamardSMul, MvPowerSeries.coeff_C_mul, coeff_coeff_paramTerm,
      coeff_coeff_paramTerm]; split_ifs <;> simp

/-- An admissible `paramTerm Ltilde μ θ` belongs to `M`. -/
theorem memParamField_paramTerm {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {μ : Fin ℓ →₀ ℕ}
    (θ : Fin n → F) (hμ : paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde) :
    MemParamField Ltilde (paramTerm Ltilde μ θ) := fun j d ν hν ↦ by
  rw [coeff_coeff_paramTerm] at hν; split_ifs at hν with hcond
  · rcases hcond with ⟨hnonneg, rfl, rfl⟩; exact ⟨hμ, fun i ↦ natCast_shiftNatExp_eq hnonneg i⟩
  · exact (hν rfl).elim
theorem diagLinear_eq_paramTerm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) :
    Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F)
        (fun j ↦ MvPowerSeries.C (lam j)) = paramTerm Ltilde 0 lam := by
  refine Dynamics.FormalVectorField.ext_val_iff.mpr fun j ↦ ?_
  rw [Dynamics.FormalVectorField.val_diagLinear, val_paramTerm]
  have hnonneg : ∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde 0) i := fun i ↦ by
    rw [paramExpMap_zero, shiftExp_apply]; split_ifs <;> simp
  rw [ite_eq_left hnonneg, paramExpMap_zero, shiftNatExp_zero]; refine MvPowerSeries.ext fun d ↦ ?_
  classical
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, MvPowerSeries.coeff_monomial]; split_ifs
  · exact MvPowerSeries.ext fun μ ↦ by simp [MvPowerSeries.coeff_C]
  · simp
theorem memParamField_diagLinear (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) :
    MemParamField Ltilde (Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F)
      (fun j ↦ MvPowerSeries.C (lam j))) := by
  rw [diagLinear_eq_paramTerm Ltilde lam]
  exact memParamField_paramTerm lam
    ((paramExpMap_zero Ltilde).symm ▸ zero_mem_admissibleTargetSet Ltilde)
end ParamFieldSpace

/-! ### 3. Representation Lemma -/

section Representation
variable {F : Type*} [CommRing F] {ℓ n : ℕ}

/-- Parameter-indexed vector coefficient `θ_μ` of `a^μ x^{L(μ) + e_j} ∂_j`. -/
def paramVecCoeff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F))
    (μ : Fin ℓ →₀ ℕ) (j : Fin n) : F :=
  if ∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i then
    MvPowerSeries.coeff μ
      (Dynamics.FormalVectorField.coeff j (shiftNatExp j (paramExpMap Ltilde μ)) v) else 0
theorem paramVecCoeff_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) (μ : Fin ℓ →₀ ℕ)
    (j : Fin n) : paramVecCoeff Ltilde v μ j =
      if ∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i then
        MvPowerSeries.coeff μ
          (Dynamics.FormalVectorField.coeff j (shiftNatExp j (paramExpMap Ltilde μ)) v) else 0 :=
  rfl
theorem paramVecCoeff_of_nonneg {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) {μ : Fin ℓ →₀ ℕ} {j : Fin n}
    (h : ∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i) :
    paramVecCoeff Ltilde v μ j = MvPowerSeries.coeff μ
      (Dynamics.FormalVectorField.coeff j (shiftNatExp j (paramExpMap Ltilde μ)) v) := ite_eq_left h
theorem paramVecCoeff_of_not_nonneg {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) {μ : Fin ℓ →₀ ℕ} {j : Fin n}
    (h : ¬ ∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i) :
    paramVecCoeff Ltilde v μ j = 0 := ite_eq_right h
@[simp] theorem paramVecCoeff_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde (0 : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) μ =
      0 := by ext j; simp only [paramVecCoeff_def, Pi.zero_apply]; split_ifs <;> simp
@[simp] theorem paramVecCoeff_add (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (u v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) (μ : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde (u + v) μ = paramVecCoeff Ltilde u μ + paramVecCoeff Ltilde v μ := by
  ext j; simp only [Pi.add_apply, paramVecCoeff_def]; split_ifs <;> simp
@[simp] theorem paramVecCoeff_neg (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (u : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) (μ : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde (-u) μ = -paramVecCoeff Ltilde u μ := by
  ext j; simp only [Pi.neg_apply, paramVecCoeff_def]; split_ifs <;> simp
@[simp] theorem paramVecCoeff_sub (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (u v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) (μ : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde (u - v) μ = paramVecCoeff Ltilde u μ - paramVecCoeff Ltilde v μ := by
  rw [sub_eq_add_neg, paramVecCoeff_add, paramVecCoeff_neg, sub_eq_add_neg]
@[simp] theorem paramVecCoeff_smul (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (c : F)
    (u : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) (μ : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde (c • u) μ = c • paramVecCoeff Ltilde u μ := by
  ext j; simp only [Pi.smul_apply, smul_eq_mul, paramVecCoeff_def]
  split_ifs
  · simp [Dynamics.FormalVectorField.coeff_smul_of_tower]
  · simp
@[simp] theorem paramVecCoeff_hadamardSMul (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (φ : Fin n → F)
    (u : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) (μ : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde (hadamardSMul φ u) μ = φ * paramVecCoeff Ltilde u μ := by
  ext j; simp only [Pi.mul_apply, paramVecCoeff_def]; split_ifs <;> simp
@[simp] theorem paramVecCoeff_sum {ι : Type*} (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : Finset ι)
    (f : ι → Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) (μ : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde (∑ i ∈ s, f i) μ = ∑ i ∈ s, paramVecCoeff Ltilde (f i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
theorem paramVecCoeff_paramTerm {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {μ : Fin ℓ →₀ ℕ}
    {θ : Fin n → F} (hμ : paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde)
    (hθ : ∀ i : Fin n, paramExpMap Ltilde μ i = -1 → ∀ j : Fin n, j ≠ i → θ j = 0)
    (ν : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde (paramTerm Ltilde μ θ) ν = if ν = μ then θ else 0 := by
  ext j; rw [paramVecCoeff_def]
  by_cases hnonneg : ∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde ν) i <;>
    by_cases hνμ : ν = μ
  · subst hνμ; rw [ite_eq_left hnonneg, ite_eq_left rfl, coeff_coeff_paramTerm,
      ite_eq_left ⟨hnonneg, rfl, rfl⟩]
  · rw [ite_eq_left hnonneg, ite_eq_right hνμ, coeff_coeff_paramTerm,
      ite_eq_right fun h ↦ hνμ h.2.2, Pi.zero_apply]
  · subst hνμ; rw [ite_eq_right hnonneg, ite_eq_left rfl]; by_contra hθj
    exact hnonneg (shiftExp_nonneg_of_mem_admissible hμ fun i hij ↦ by
      have := hμ.1 i; have : paramExpMap Ltilde ν i ≠ -1 :=
        fun hi ↦ hθj (hθ i hi j hij.symm).symm; omega)
  · rw [ite_eq_right hnonneg, ite_eq_right hνμ, Pi.zero_apply]
theorem paramVecCoeff_ne_zero_spec {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hv : MemParamField Ltilde v) {μ : Fin ℓ →₀ ℕ} (hμ : paramVecCoeff Ltilde v μ ≠ 0) :
    paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde ∧
      ∀ i : Fin n, paramExpMap Ltilde μ i = -1 → ∀ j : Fin n, j ≠ i →
        paramVecCoeff Ltilde v μ j = 0 := by
  have hj : ∃ j : Fin n, paramVecCoeff Ltilde v μ j ≠ 0 := by
    by_contra hall; push Not at hall; exact hμ (funext hall)
  rcases hj with ⟨j₀, hj₀⟩; rw [paramVecCoeff_def] at hj₀; split_ifs at hj₀ with hnonneg
  · refine ⟨(hv j₀ (shiftNatExp j₀ (paramExpMap Ltilde μ)) μ hj₀).1, fun i hi j hji ↦ ?_⟩
    rw [paramVecCoeff_def]; split_ifs with hnonneg_j
    · exact absurd (hnonneg_j i) (by rw [shiftExp_of_ne hji.symm, hi]; omega)
    · rfl
  · exact (hj₀ rfl).elim
theorem paramVecCoeff_eq_zero_of_notMem {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hv : MemParamField Ltilde v) {μ : Fin ℓ →₀ ℕ}
    (hμ : paramExpMap Ltilde μ ∉ admissibleTargetSet Ltilde) : paramVecCoeff Ltilde v μ = 0 := by
  by_contra hne; exact hμ (paramVecCoeff_ne_zero_spec hv hne).1
theorem paramVecCoeff_eq_zero_of_neg_one {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hv : MemParamField Ltilde v) {μ : Fin ℓ →₀ ℕ} {i j : Fin n}
    (hi : paramExpMap Ltilde μ i = -1) (hji : j ≠ i) : paramVecCoeff Ltilde v μ j = 0 := by
  by_cases hμ : paramVecCoeff Ltilde v μ = 0
  · simp [hμ]
  · exact (paramVecCoeff_ne_zero_spec hv hμ).2 i hi j hji
theorem coeff_eq_paramVecCoeff {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hv : MemParamField Ltilde v) (j : Fin n) (d : Fin n →₀ ℕ) (μ : Fin ℓ →₀ ℕ) :
    MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v) =
      if (fun i : Fin n ↦ (d i : ℤ)) = shiftExp j (paramExpMap Ltilde μ) then
        paramVecCoeff Ltilde v μ j else 0 := by
  classical
  split_ifs with hd
  · have hdi := congrFun hd; have hnonneg := shiftExp_nonneg_of_eq hdi
    rw [paramVecCoeff_of_nonneg v hnonneg, (shiftNatExp_eq_iff hnonneg d).mpr hdi]
  · by_contra hc; exact hd (funext (hv j d μ hc).2)
theorem ext_paramVecCoeff {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {u v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hu : MemParamField Ltilde u) (hv : MemParamField Ltilde v)
    (h : paramVecCoeff Ltilde u = paramVecCoeff Ltilde v) : u = v :=
  Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext fun μ ↦ by
    rw [coeff_eq_paramVecCoeff hu, coeff_eq_paramVecCoeff hv, h]
end Representation

/-! ### 4. Lie bracket lemma and subalgebra `paramFieldLieSubalgebra` -/

section LieBracket
variable {F : Type*} [CommRing F] {ℓ n : ℕ}

/-- Direction vector of the Lie bracket: `α_{μ+ν} = ⟨L(ν), θ⟩ φ - ⟨L(μ), φ⟩ θ`. -/
def bracketCoeffVec (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ ν : Fin ℓ →₀ ℕ)
    (θ φ : Fin n → F) : Fin n → F :=
  (∑ j : Fin n, (paramExpMap Ltilde ν j : F) * θ j) • φ -
    (∑ j : Fin n, (paramExpMap Ltilde μ j : F) * φ j) • θ
theorem bracketCoeffVec_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ ν : Fin ℓ →₀ ℕ)
    (θ φ : Fin n → F) : bracketCoeffVec Ltilde μ ν θ φ =
      (∑ j : Fin n, (paramExpMap Ltilde ν j : F) * θ j) • φ -
        (∑ j : Fin n, (paramExpMap Ltilde μ j : F) * φ j) • θ := rfl
@[simp, grind =] theorem bracketCoeffVec_apply (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (μ ν : Fin ℓ →₀ ℕ) (θ φ : Fin n → F) (r : Fin n) :
    bracketCoeffVec Ltilde μ ν θ φ r =
      (∑ j : Fin n, (paramExpMap Ltilde ν j : F) * θ j) * φ r -
        (∑ j : Fin n, (paramExpMap Ltilde μ j : F) * φ j) * θ r := rfl
@[simp] theorem bracketCoeffVec_zero_left (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ ν : Fin ℓ →₀ ℕ)
    (φ : Fin n → F) : bracketCoeffVec Ltilde μ ν 0 φ = 0 := by ext r; simp
@[simp] theorem bracketCoeffVec_zero_right (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ ν : Fin ℓ →₀ ℕ)
    (θ : Fin n → F) : bracketCoeffVec Ltilde μ ν θ 0 = 0 := by ext r; simp
theorem bracketCoeffVec_antisymm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ ν : Fin ℓ →₀ ℕ)
    (θ φ : Fin n → F) : bracketCoeffVec Ltilde ν μ φ θ = -bracketCoeffVec Ltilde μ ν θ φ := by
  ext r; simp [sub_eq_add_neg, add_comm]

/-- Admissibility of `bracketCoeffVec` under the `M`-conditions on `(μ, θ)` and `(ν, φ)`. -/
theorem bracketCoeffVec_admissible {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {μ ν : Fin ℓ →₀ ℕ}
    {θ φ : Fin n → F} (hμ : paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde)
    (hθ : ∀ i : Fin n, paramExpMap Ltilde μ i = -1 → ∀ j : Fin n, j ≠ i → θ j = 0)
    (hν : paramExpMap Ltilde ν ∈ admissibleTargetSet Ltilde)
    (hφ : ∀ i : Fin n, paramExpMap Ltilde ν i = -1 → ∀ j : Fin n, j ≠ i → φ j = 0) :
    (paramExpMap Ltilde (μ + ν) ∉ admissibleTargetSet Ltilde →
      bracketCoeffVec Ltilde μ ν θ φ = 0) ∧
    (∀ i : Fin n, paramExpMap Ltilde (μ + ν) i = -1 →
      ∀ r : Fin n, r ≠ i → bracketCoeffVec Ltilde μ ν θ φ r = 0) := by
  have hdot : ∀ (κ₁ κ₂ : Fin ℓ →₀ ℕ) (ψ : Fin n → F),
      (∀ i : Fin n, paramExpMap Ltilde κ₁ i = -1 → ∀ j : Fin n, j ≠ i → ψ j = 0) →
      ∀ i : Fin n, paramExpMap Ltilde κ₁ i = -1 → paramExpMap Ltilde κ₂ i = 0 →
      (∑ j : Fin n, (paramExpMap Ltilde κ₂ j : F) * ψ j) = 0 := fun κ₁ κ₂ ψ hψ i hi h0 ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hψ i hi j hji, mul_zero])
      (fun hn ↦ absurd (Finset.mem_univ i) hn), h0, Int.cast_zero, zero_mul]
  refine ⟨fun hnot ↦ ?_, fun i hi r hri ↦ ?_⟩
  · rw [mem_admissibleTargetSet_iff, paramExpMap_add] at hnot
    have hsum : 0 ≤ ∑ j : Fin n, (paramExpMap Ltilde μ + paramExpMap Ltilde ν) j := by
      simpa [Finset.sum_add_distrib] using add_nonneg hμ.2.1 hν.2.1
    by_cases hge : ∀ j : Fin n, -1 ≤ (paramExpMap Ltilde μ + paramExpMap Ltilde ν) j
    · have htwo : ¬ ∀ i j : Fin n, (paramExpMap Ltilde μ + paramExpMap Ltilde ν) i = -1 →
          (paramExpMap Ltilde μ + paramExpMap Ltilde ν) j = -1 → i = j :=
        fun huniq ↦ hnot ⟨hge, hsum, ⟨μ + ν, paramExpMap_add Ltilde μ ν⟩, huniq⟩
      push Not at htwo; rcases htwo with ⟨i, j, hi, hj, hij⟩; simp only [Pi.add_apply] at hi hj
      have hmi := hμ.1 i; have hni := hν.1 i; have hmj := hμ.1 j; have hnj := hν.1 j
      have hpair : ∀ a b : Fin n, paramExpMap Ltilde μ a = -1 → paramExpMap Ltilde ν a = 0 →
          paramExpMap Ltilde μ b = 0 → paramExpMap Ltilde ν b = -1 →
          bracketCoeffVec Ltilde μ ν θ φ = 0 := fun a b hma hna hmb hnb ↦ funext fun r ↦ by
        rw [bracketCoeffVec_apply, Pi.zero_apply, hdot μ ν θ hθ a hma hna,
          hdot ν μ φ hφ b hnb hmb, zero_mul, zero_mul, sub_self]
      rcases (by omega : (paramExpMap Ltilde μ i = -1 ∧ paramExpMap Ltilde ν i = 0) ∨
          (paramExpMap Ltilde μ i = 0 ∧ paramExpMap Ltilde ν i = -1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : paramExpMap Ltilde μ j ≠ -1 := fun hm1 ↦ hij (hμ.2.2.2 i j h1 hm1)
        exact hpair i j h1 h2 (by omega) (by omega)
      · have : paramExpMap Ltilde ν j ≠ -1 := fun hn1 ↦ hij (hν.2.2.2 i j h2 hn1)
        exact hpair j i (by omega) (by omega) h1 h2
    · push Not at hge; rcases hge with ⟨i, hi⟩; simp only [Pi.add_apply] at hi
      have hmi : paramExpMap Ltilde μ i = -1 := by have := hμ.1 i; have := hν.1 i; omega
      have hni : paramExpMap Ltilde ν i = -1 := by have := hμ.1 i; have := hν.1 i; omega
      ext r; rw [bracketCoeffVec_apply, Pi.zero_apply]; by_cases hri : r = i
      · subst hri; rw [Finset.sum_eq_single r (fun k _ hkr ↦ by rw [hθ r hmi k hkr, mul_zero])
            (fun hn ↦ absurd (Finset.mem_univ r) hn), Finset.sum_eq_single r
            (fun k _ hkr ↦ by rw [hφ r hni k hkr, mul_zero])
            (fun hn ↦ absurd (Finset.mem_univ r) hn), hmi, hni]; ring
      · simp [hθ i hmi r hri, hφ i hni r hri]
  · rw [paramExpMap_add, Pi.add_apply] at hi; have hmi := hμ.1 i; have hni := hν.1 i
    rcases (by omega : (paramExpMap Ltilde μ i = -1 ∧ paramExpMap Ltilde ν i = 0) ∨
        (paramExpMap Ltilde μ i = 0 ∧ paramExpMap Ltilde ν i = -1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [bracketCoeffVec_apply, hdot μ ν θ hθ i h1 h2, hθ i h1 r hri]; simp
    · rw [bracketCoeffVec_apply, hdot ν μ φ hφ i h2 h1, hφ i h2 r hri]; simp

private lemma shiftExp_add_single {m₁ m₂ : Fin n → ℤ} {j r : Fin n} (x₁ x₂ : Fin n →₀ ℕ)
    (hx1 : ∀ i : Fin n, (x₁ i : ℤ) = shiftExp j m₁ i)
    (hx2 : ∀ i : Fin n, (x₂ i : ℤ) + ((Finsupp.single j 1 i : ℕ) : ℤ) = shiftExp r m₂ i) :
    ∀ i : Fin n, ((x₁ i + x₂ i : ℕ) : ℤ) = shiftExp r (m₁ + m₂) i := fun i ↦ by
  have h1 := hx1 i; have h2 := hx2 i; rw [Nat.cast_add]; rw [Finsupp.single_apply] at h2
  simp only [shiftExp_apply, Pi.add_apply] at h1 h2 ⊢
  by_cases hij : i = j <;> by_cases hir : i = r
  · subst hij; subst hir; simp only [↓reduceIte] at h1 h2 ⊢; omega
  · subst hij; simp only [↓reduceIte, hir] at h1 h2 ⊢; omega
  · subst hir; simp only [hij, Ne.symm hij, ↓reduceIte] at h1 h2 ⊢; omega
  · simp only [hij, Ne.symm hij, hir, ↓reduceIte] at h1 h2 ⊢; omega

private lemma coeff_mul_pderiv_param_single {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {a b : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (ha : MemParamField Ltilde a) (hb : MemParamField Ltilde b)
    (j r : Fin n) (d : Fin n →₀ ℕ) (μ ν : Fin ℓ →₀ ℕ) :
    ∑ ab ∈ Finset.antidiagonal d, ((ab.2 j : F) + 1) *
        MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j ab.1 a) *
        MvPowerSeries.coeff ν (Dynamics.FormalVectorField.coeff r (ab.2 + Finsupp.single j 1) b) =
      if (fun i : Fin n ↦ (d i : ℤ)) = shiftExp r (paramExpMap Ltilde (μ + ν)) then
        (shiftExp r (paramExpMap Ltilde ν) j : F) *
          paramVecCoeff Ltilde a μ j * paramVecCoeff Ltilde b ν r else 0 := by
  classical
  have hterm : ∀ ab ∈ Finset.antidiagonal d,
      ((ab.2 j : F) + 1) * MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j ab.1 a) *
        MvPowerSeries.coeff ν
          (Dynamics.FormalVectorField.coeff r (ab.2 + Finsupp.single j 1) b) =
      if (fun i : Fin n ↦ (ab.1 i : ℤ)) = shiftExp j (paramExpMap Ltilde μ) ∧
          (fun i : Fin n ↦ ((ab.2 + Finsupp.single j 1 : Fin n →₀ ℕ) i : ℤ)) =
            shiftExp r (paramExpMap Ltilde ν) then
        (shiftExp r (paramExpMap Ltilde ν) j : F) *
          paramVecCoeff Ltilde a μ j * paramVecCoeff Ltilde b ν r else 0 := fun ab _ ↦ by
    rw [coeff_eq_paramVecCoeff ha, coeff_eq_paramVecCoeff hb]
    by_cases h1 : (fun i : Fin n ↦ (ab.1 i : ℤ)) = shiftExp j (paramExpMap Ltilde μ)
    · by_cases h2 : (fun i : Fin n ↦ ((ab.2 + Finsupp.single j 1 : Fin n →₀ ℕ) i : ℤ)) =
          shiftExp r (paramExpMap Ltilde ν)
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
        have hj := congrFun h2 j; rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add,
          Nat.cast_one] at hj; rw [← hj]; push_cast; rfl
      · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right fun h ↦ h2 h.2]
    · rw [ite_eq_right h1, mul_zero, zero_mul, ite_eq_right fun h ↦ h1 h.1]
  rw [Finset.sum_congr rfl hterm]; split_ifs with hd
  · by_cases hpos : (∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i) ∧
        (∀ i : Fin n, 0 ≤ shiftExp r (paramExpMap Ltilde ν) i) ∧
        1 ≤ shiftExp r (paramExpMap Ltilde ν) j
    · rcases hpos with ⟨hμ0, hν0, hνj⟩
      set ab₁ := shiftNatExp j (paramExpMap Ltilde μ)
      set ab₂ := shiftNatExp r (paramExpMap Ltilde ν) - Finsupp.single j 1
      have hab₂ : ab₂ + Finsupp.single j 1 = shiftNatExp r (paramExpMap Ltilde ν) := by
        ext i; rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left rfl]; have := natCast_shiftNatExp_eq hν0 i; omega
        · rw [ite_eq_right (Ne.symm hij), tsub_zero, add_zero]
      have hab₁_i : ∀ i, (ab₁ i : ℤ) = shiftExp j (paramExpMap Ltilde μ) i :=
        natCast_shiftNatExp_eq hμ0
      have hab₂_i : ∀ i, (ab₂ i : ℤ) + ((Finsupp.single j 1 i : ℕ) : ℤ) =
          shiftExp r (paramExpMap Ltilde ν) i := fun i ↦ by
        have h := natCast_shiftNatExp_eq hν0 i; rw [← hab₂, Finsupp.add_apply, Nat.cast_add] at h
        exact h
      have hd_eq : ab₁ + ab₂ = d := Finsupp.ext fun i ↦ by
        have := shiftExp_add_single ab₁ ab₂ hab₁_i hab₂_i i
        rw [← paramExpMap_add, ← congrFun hd i, Nat.cast_inj] at this; exact this
      rw [Finset.sum_eq_single (ab₁, ab₂)
        (fun ⟨x₁, x₂⟩ _ hne ↦ ite_eq_right fun ⟨hx1, hx2⟩ ↦ hne (Prod.ext
          ((shiftNatExp_eq_iff hμ0 x₁).mpr (congrFun hx1)) (Finsupp.ext fun i ↦ by
            have h1 := congrArg (fun f : Fin n →₀ ℕ ↦ f i) ((shiftNatExp_eq_iff hν0 _).mpr
              (congrFun hx2))
            have h2 := congrArg (fun f : Fin n →₀ ℕ ↦ f i) hab₂
            rw [Finsupp.add_apply] at h1 h2; exact Nat.add_right_cancel (h1.trans h2.symm))))
        (fun hn ↦ absurd (Finset.mem_antidiagonal.mpr hd_eq) hn)]
      exact ite_eq_left ⟨funext hab₁_i, hab₂ ▸ funext (natCast_shiftNatExp_eq hν0)⟩
    · have hz : ∀ ab ∈ Finset.antidiagonal d,
          ¬ ((fun i : Fin n ↦ (ab.1 i : ℤ)) = shiftExp j (paramExpMap Ltilde μ) ∧
              (fun i : Fin n ↦ ((ab.2 + Finsupp.single j 1 : Fin n →₀ ℕ) i : ℤ)) =
                shiftExp r (paramExpMap Ltilde ν)) := fun ⟨x₁, x₂⟩ _ ⟨hx1, hx2⟩ ↦ hpos
        ⟨shiftExp_nonneg_of_eq (congrFun hx1), shiftExp_nonneg_of_eq (congrFun hx2), by
          have hj := congrFun hx2 j; rw [Finsupp.add_apply, Finsupp.single_eq_same] at hj; omega⟩
      rw [Finset.sum_eq_zero fun ab hab ↦ ite_eq_right (hz ab hab)]; symm
      by_cases hμ0 : ∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i
      · by_cases hν0 : ∀ i : Fin n, 0 ≤ shiftExp r (paramExpMap Ltilde ν) i
        · have hle : shiftExp r (paramExpMap Ltilde ν) j ≤ 0 :=
            by_contra fun hgt ↦ hpos ⟨hμ0, hν0, by omega⟩
          rw [le_antisymm hle (hν0 j), Int.cast_zero, zero_mul, zero_mul]
        · rw [paramVecCoeff_of_not_nonneg b hν0, mul_zero]
      · rw [paramVecCoeff_of_not_nonneg a hμ0, mul_zero, zero_mul]
  · refine Finset.sum_eq_zero fun ab hab ↦ ite_eq_right fun ⟨hx1, hx2⟩ ↦ hd (funext fun i ↦ ?_)
    have hsum := congrArg (fun f : Fin n →₀ ℕ ↦ (f i : ℤ)) (Finset.mem_antidiagonal.mp hab)
    have h := shiftExp_add_single ab.1 ab.2 (congrFun hx1) (fun k ↦ by
      have hk := congrFun hx2 k; rwa [Finsupp.add_apply, Nat.cast_add] at hk) i
    rw [Finsupp.add_apply] at hsum; rw [paramExpMap_add, ← h, hsum]

private lemma coeff_coeff_mul_pderiv_param {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {a b : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (ha : MemParamField Ltilde a) (hb : MemParamField Ltilde b)
    (j r : Fin n) (d : Fin n →₀ ℕ) (κ : Fin ℓ →₀ ℕ) :
    MvPowerSeries.coeff κ (MvPowerSeries.coeff d (a.val j * MvPowerSeries.pderiv j (b.val r))) =
      ∑ mn ∈ Finset.antidiagonal κ,
        if (fun i : Fin n ↦ (d i : ℤ)) = shiftExp r (paramExpMap Ltilde κ) then
          (shiftExp r (paramExpMap Ltilde mn.2) j : F) *
            paramVecCoeff Ltilde a mn.1 j * paramVecCoeff Ltilde b mn.2 r else 0 := by
  classical
  rw [MvPowerSeries.coeff_mul, map_sum]
  have hterm : ∀ ab ∈ Finset.antidiagonal d,
      MvPowerSeries.coeff κ (MvPowerSeries.coeff ab.1 (a.val j) *
          MvPowerSeries.coeff ab.2 (MvPowerSeries.pderiv j (b.val r))) =
        ∑ mn ∈ Finset.antidiagonal κ, ((ab.2 j : F) + 1) *
          MvPowerSeries.coeff mn.1 (Dynamics.FormalVectorField.coeff j ab.1 a) *
          MvPowerSeries.coeff mn.2
            (Dynamics.FormalVectorField.coeff r (ab.2 + Finsupp.single j 1) b) := fun ab _ ↦ by
    rw [MvPowerSeries.coeff_pderiv, ← mul_assoc,
      mul_comm _ (((ab.2 j : MvPowerSeries (Fin ℓ) F) + 1)),
      show ((ab.2 j : MvPowerSeries (Fin ℓ) F) + 1) = MvPowerSeries.C ((ab.2 j : F) + 1) by simp,
      MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun mn _ ↦ by
      rw [Dynamics.FormalVectorField.coeff_def, Dynamics.FormalVectorField.coeff_def, mul_assoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun mn hmn ↦ by
    rw [coeff_mul_pderiv_param_single ha hb j r d mn.1 mn.2, Finset.mem_antidiagonal.mp hmn]

/-- Master coefficient identity for the Lie bracket of two parametric formal vector fields in
`M`. -/
theorem coeff_lie_param {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {u v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hu : MemParamField Ltilde u) (hv : MemParamField Ltilde v)
    (r : Fin n) (d : Fin n →₀ ℕ) (κ : Fin ℓ →₀ ℕ) :
    MvPowerSeries.coeff κ (Dynamics.FormalVectorField.coeff r d ⁅u, v⁆) =
      if (fun i : Fin n ↦ (d i : ℤ)) = shiftExp r (paramExpMap Ltilde κ) then
        ∑ mn ∈ Finset.antidiagonal κ,
          bracketCoeffVec Ltilde mn.1 mn.2
            (paramVecCoeff Ltilde u mn.1) (paramVecCoeff Ltilde v mn.2) r else 0 := by
  classical
  rw [Dynamics.FormalVectorField.coeff_def, Dynamics.FormalVectorField.val_lie, map_sum, map_sum]
  simp_rw [map_sub, coeff_coeff_mul_pderiv_param hu hv _ r d κ,
    coeff_coeff_mul_pderiv_param hv hu _ r d κ]
  split_ifs with hd
  · simp_rw [Finset.sum_sub_distrib,
      Finset.sum_comm (s := Finset.univ) (t := Finset.antidiagonal κ)]
    have hswap :
        ∑ mn ∈ Finset.antidiagonal κ, ∑ j : Fin n,
          (shiftExp r (paramExpMap Ltilde mn.2) j : F) *
            paramVecCoeff Ltilde v mn.1 j * paramVecCoeff Ltilde u mn.2 r =
        ∑ mn ∈ Finset.antidiagonal κ, ∑ j : Fin n,
          (shiftExp r (paramExpMap Ltilde mn.1) j : F) *
            paramVecCoeff Ltilde v mn.2 j * paramVecCoeff Ltilde u mn.1 r :=
      Finset.sum_equiv (Equiv.prodComm _ _)
        (fun _ ↦ by simp [Finset.mem_antidiagonal, add_comm]) (fun _ _ ↦ rfl)
    rw [hswap, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun mn _ ↦ ?_
    rw [← Finset.sum_sub_distrib, bracketCoeffVec_apply, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjr : j = r
    · subst hjr; rw [shiftExp_self, shiftExp_self]; push_cast; ring
    · rw [shiftExp_of_ne hjr, shiftExp_of_ne hjr]
  · simp

private lemma bracketCoeffVec_paramVecCoeff_admissible {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {u v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hu : MemParamField Ltilde u) (hv : MemParamField Ltilde v) (μ ν : Fin ℓ →₀ ℕ) :
    (paramExpMap Ltilde (μ + ν) ∉ admissibleTargetSet Ltilde →
      bracketCoeffVec Ltilde μ ν (paramVecCoeff Ltilde u μ) (paramVecCoeff Ltilde v ν) = 0) ∧
    (∀ i : Fin n, paramExpMap Ltilde (μ + ν) i = -1 → ∀ r : Fin n, r ≠ i →
      bracketCoeffVec Ltilde μ ν (paramVecCoeff Ltilde u μ) (paramVecCoeff Ltilde v ν) r = 0) := by
  by_cases hμ0 : paramVecCoeff Ltilde u μ = 0
  · simp [hμ0]
  · by_cases hν0 : paramVecCoeff Ltilde v ν = 0
    · simp [hν0]
    · exact bracketCoeffVec_admissible (paramVecCoeff_ne_zero_spec hu hμ0).1
        (paramVecCoeff_ne_zero_spec hu hμ0).2 (paramVecCoeff_ne_zero_spec hv hν0).1
        (paramVecCoeff_ne_zero_spec hv hν0).2

/-- Lie-bracket closure of `M`: if `u, v ∈ M`, then `⁅u, v⁆ ∈ M`. -/
theorem MemParamField.lie {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {u v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hu : MemParamField Ltilde u) (hv : MemParamField Ltilde v) :
    MemParamField Ltilde ⁅u, v⁆ := fun r d κ hκ ↦ by
  rw [coeff_lie_param hu hv] at hκ; split_ifs at hκ with hd
  · refine ⟨?_, congrFun hd⟩; by_contra hnot; apply hκ
    refine Finset.sum_eq_zero fun mn hmn ↦ ?_
    have h0 := (bracketCoeffVec_paramVecCoeff_admissible hu hv mn.1 mn.2).1
    rw [Finset.mem_antidiagonal.mp hmn] at h0; rw [h0 hnot, Pi.zero_apply]
  · exact (hκ rfl).elim

/-- The `F`-Lie subalgebra `M` of `Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)`. -/
def paramFieldLieSubalgebra (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    LieSubalgebra F (Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) where
  carrier := {v | MemParamField Ltilde v}
  zero_mem' := memParamField_zero Ltilde
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.smul c
  lie_mem' hu hv := hu.lie hv

@[simp, grind =] theorem mem_paramFieldLieSubalgebra_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :
    v ∈ paramFieldLieSubalgebra (F := F) Ltilde ↔ MemParamField Ltilde v := Iff.rfl

/-- Series coefficient formula for the Lie bracket of two vector fields in `M`. -/
theorem paramVecCoeff_lie {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {u v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hu : MemParamField Ltilde u) (hv : MemParamField Ltilde v) (κ : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde ⁅u, v⁆ κ =
      ∑ mn ∈ Finset.antidiagonal κ,
        bracketCoeffVec Ltilde mn.1 mn.2
          (paramVecCoeff Ltilde u mn.1) (paramVecCoeff Ltilde v mn.2) := by
  ext r; rw [Finset.sum_apply, paramVecCoeff_def]; split_ifs with hnonneg
  · rw [coeff_lie_param hu hv, ite_eq_left (funext (natCast_shiftNatExp_eq hnonneg))]
  · symm; refine Finset.sum_eq_zero fun mn hmn ↦ ?_
    have hadm_mn := bracketCoeffVec_paramVecCoeff_admissible hu hv mn.1 mn.2
    rw [Finset.mem_antidiagonal.mp hmn] at hadm_mn
    by_cases hadm : paramExpMap Ltilde κ ∈ admissibleTargetSet Ltilde
    · have hex : ∃ i : Fin n, paramExpMap Ltilde κ i = -1 ∧ r ≠ i := by
        by_contra hall; push Not at hall
        exact hnonneg (shiftExp_nonneg_of_mem_admissible hadm fun i hir ↦ by
          have := hadm.1 i; have : paramExpMap Ltilde κ i ≠ -1 := fun hi1 ↦ hir (hall i hi1).symm
          omega)
      rcases hex with ⟨i, hi, hri⟩; exact hadm_mn.2 i hi r hri
    · rw [hadm_mn.1 hadm, Pi.zero_apply]

/-- Monomial Lie bracket formula on admissible parametric monomial terms. -/
theorem lie_paramTerm {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {μ ν : Fin ℓ →₀ ℕ} {θ φ : Fin n → F}
    (hμ : paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde)
    (hθ : ∀ i : Fin n, paramExpMap Ltilde μ i = -1 → ∀ j : Fin n, j ≠ i → θ j = 0)
    (hν : paramExpMap Ltilde ν ∈ admissibleTargetSet Ltilde)
    (hφ : ∀ i : Fin n, paramExpMap Ltilde ν i = -1 → ∀ j : Fin n, j ≠ i → φ j = 0) :
    ⁅paramTerm Ltilde μ θ, paramTerm Ltilde ν φ⁆ =
      paramTerm Ltilde (μ + ν) (bracketCoeffVec Ltilde μ ν θ φ) ∧
      MemParamField Ltilde ⁅paramTerm Ltilde μ θ, paramTerm Ltilde ν φ⁆ := by
  classical
  have hu := memParamField_paramTerm θ hμ; have hv := memParamField_paramTerm φ hν
  have hlie := hu.lie hv; have hadm_br := bracketCoeffVec_admissible hμ hθ hν hφ
  have hterm : MemParamField Ltilde
      (paramTerm Ltilde (μ + ν) (bracketCoeffVec Ltilde μ ν θ φ)) := by
    by_cases hadm : paramExpMap Ltilde (μ + ν) ∈ admissibleTargetSet Ltilde
    · exact memParamField_paramTerm _ hadm
    · rw [hadm_br.1 hadm, paramTerm_zero_right]; exact memParamField_zero Ltilde
  refine ⟨ext_paramVecCoeff hlie hterm (funext fun κ ↦ ?_), hlie⟩
  rw [paramVecCoeff_lie hu hv]
  have hsingle : ∀ a b : Fin ℓ →₀ ℕ,
      bracketCoeffVec Ltilde a b (paramVecCoeff Ltilde (paramTerm Ltilde μ θ) a)
        (paramVecCoeff Ltilde (paramTerm Ltilde ν φ) b) =
      if a = μ ∧ b = ν then bracketCoeffVec Ltilde μ ν θ φ else 0 := fun a b ↦ by
    rw [paramVecCoeff_paramTerm hμ hθ, paramVecCoeff_paramTerm hν hφ]
    by_cases ha : a = μ <;> by_cases hb : b = ν
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ⟨ha, hb⟩, ha, hb]
    · rw [ite_eq_right hb, bracketCoeffVec_zero_right, ite_eq_right fun h ↦ hb h.2]
    · rw [ite_eq_right ha, bracketCoeffVec_zero_left, ite_eq_right fun h ↦ ha h.1]
    · rw [ite_eq_right ha, bracketCoeffVec_zero_left, ite_eq_right fun h ↦ ha h.1]
  simp_rw [hsingle]
  have hlhs : (∑ mn ∈ Finset.antidiagonal κ,
        if mn.1 = μ ∧ mn.2 = ν then bracketCoeffVec Ltilde μ ν θ φ else 0) =
      if κ = μ + ν then bracketCoeffVec Ltilde μ ν θ φ else 0 := by
    by_cases hκ : κ = μ + ν
    · subst hκ; rw [ite_eq_left rfl, Finset.sum_eq_single (μ, ν)
        (fun ⟨a, b⟩ _ hne ↦ ite_eq_right fun ⟨ha, hb⟩ ↦ hne (Prod.ext ha hb))
        (fun hn ↦ absurd (Finset.mem_antidiagonal.mpr rfl) hn), ite_eq_left ⟨rfl, rfl⟩]
    · rw [ite_eq_right hκ]; exact Finset.sum_eq_zero fun mn hmn ↦ ite_eq_right fun ⟨ha, hb⟩ ↦
        hκ ((Finset.mem_antidiagonal.mp hmn).symm.trans (by rw [ha, hb]))
  rw [hlhs]
  by_cases hadm : paramExpMap Ltilde (μ + ν) ∈ admissibleTargetSet Ltilde
  · rw [paramVecCoeff_paramTerm hadm hadm_br.2]
  · rw [hadm_br.1 hadm, paramTerm_zero_right, paramVecCoeff_zero]; split_ifs <;> simp
end LieBracket

/-! ### 5. Level filtration `U_s^ℓ ∩ M`, level-lifting, and errata witnesses -/

section LevelFiltration
variable {F : Type*} [CommRing F] {ℓ n : ℕ}

private lemma mem_degree_pred_add {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {P : ℕ → Prop}
    {u v : paramFieldLieSubalgebra (F := F) Ltilde}
    (hu : ∀ j d μ, MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d u.1) ≠ 0 →
      P μ.degree)
    (hv : ∀ j d μ, MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v.1) ≠ 0 →
      P μ.degree) :
    ∀ j d μ, MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d (u + v).1) ≠ 0 →
      P μ.degree := fun j d μ hμ ↦ by
  change MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d (u.1 + v.1)) ≠ 0 at hμ
  rw [Dynamics.FormalVectorField.coeff_add, map_add] at hμ
  by_cases hcu : MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d u.1) = 0
  · rw [hcu, zero_add] at hμ; exact hv j d μ hμ
  · exact hu j d μ hcu

private lemma mem_degree_pred_smul {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {P : ℕ → Prop}
    (c : F) {v : paramFieldLieSubalgebra (F := F) Ltilde}
    (hv : ∀ j d μ, MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v.1) ≠ 0 →
      P μ.degree) :
    ∀ j d μ, MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d (c • v).1) ≠ 0 →
      P μ.degree := fun j d μ hμ ↦ by
  change MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d (c • v.1)) ≠ 0 at hμ
  rw [Dynamics.FormalVectorField.coeff_smul_of_tower, MvPowerSeries.coeff_smul] at hμ
  exact hv j d μ (right_ne_zero_of_mul hμ)

private lemma mem_degree_pred_lie {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {P₁ P₂ P₃ : ℕ → Prop}
    {u v : paramFieldLieSubalgebra (F := F) Ltilde}
    (hadd : ∀ a b, P₁ a → P₂ b → P₃ (a + b))
    (hu : ∀ μ, ¬ P₁ μ.degree → paramVecCoeff Ltilde u.1 μ = 0)
    (hv : ∀ ν, ¬ P₂ ν.degree → paramVecCoeff Ltilde v.1 ν = 0) :
    ∀ κ, ¬ P₃ κ.degree → paramVecCoeff Ltilde ⁅u, v⁆.1 κ = 0 := fun κ hκ ↦ by
  rw [LieSubalgebra.coe_bracket, paramVecCoeff_lie u.2 v.2]
  refine Finset.sum_eq_zero fun mn hmn ↦ ?_
  have hsum : mn.1.degree + mn.2.degree = κ.degree := by
    rw [← map_add, Finset.mem_antidiagonal.mp hmn]
  by_cases h1 : P₁ mn.1.degree
  · rw [hv mn.2 fun h2 ↦ hκ (hsum ▸ hadd _ _ h1 h2), bracketCoeffVec_zero_right]
  · rw [hu mn.1 h1, bracketCoeffVec_zero_left]

/-- The `F`-submodule `U_s^ℓ ∩ M` of parametric vector fields homogeneous of degree `s`. -/
def levelSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ) :
    Submodule F (paramFieldLieSubalgebra (F := F) Ltilde) where
  carrier := {v | ∀ (j : Fin n) (d : Fin n →₀ ℕ) (μ : Fin ℓ →₀ ℕ),
    MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v.1) ≠ 0 → μ.degree = s}
  zero_mem' _ _ _ hμ := by simp at hμ
  add_mem' hu hv := by exact mem_degree_pred_add (P := fun k ↦ k = s) hu hv
  smul_mem' c _ hv := by exact mem_degree_pred_smul (P := fun k ↦ k = s) c hv

@[simp, grind =] theorem mem_levelSubmodule_iff {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s : ℕ}
    {v : paramFieldLieSubalgebra (F := F) Ltilde} : v ∈ levelSubmodule Ltilde s ↔
      ∀ (j : Fin n) (d : Fin n →₀ ℕ) (μ : Fin ℓ →₀ ℕ),
        MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v.1) ≠ 0 → μ.degree = s :=
  Iff.rfl

theorem mem_levelSubmodule_iff_paramVecCoeff {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s : ℕ}
    {v : paramFieldLieSubalgebra (F := F) Ltilde} : v ∈ levelSubmodule Ltilde s ↔
      ∀ μ : Fin ℓ →₀ ℕ, μ.degree ≠ s → paramVecCoeff Ltilde v.1 μ = 0 := by
  refine ⟨fun hv μ hμ ↦ funext fun j ↦ ?_, fun hv j d μ hμ ↦ ?_⟩
  · rw [paramVecCoeff_def, Pi.zero_apply]; split_ifs
    · by_contra hc; exact hμ (hv j (shiftNatExp j (paramExpMap Ltilde μ)) μ hc)
    · rfl
  · rw [coeff_eq_paramVecCoeff v.2] at hμ; split_ifs at hμ
    · by_contra hdeg; exact hμ (congrFun (hv μ hdeg) j)
    · exact (hμ rfl).elim

theorem eq_sum_paramTerm_of_mem_levelSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s : ℕ}
    {v : paramFieldLieSubalgebra (F := F) Ltilde} (hv : v ∈ levelSubmodule Ltilde s) :
    v.1 = ∑ μ ∈ (Finsupp.finite_of_degree_le (σ := Fin ℓ) s).toFinset.filter
        (fun μ ↦ μ.degree = s), paramTerm Ltilde μ (paramVecCoeff Ltilde v.1 μ) := by
  classical
  set S := (Finsupp.finite_of_degree_le (σ := Fin ℓ) s).toFinset.filter (fun μ ↦ μ.degree = s)
  refine Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext fun κ ↦ ?_
  rw [Dynamics.FormalVectorField.coeff_sum, map_sum, coeff_eq_paramVecCoeff v.2]
  by_cases hκ : κ.degree = s
  · have hmem : κ ∈ S := Finset.mem_filter.mpr
      ⟨(Finsupp.finite_of_degree_le (σ := Fin ℓ) s).mem_toFinset.mpr (le_of_eq hκ), hκ⟩
    rw [Finset.sum_eq_single κ (fun μ _ hμκ ↦ by
        rw [coeff_coeff_paramTerm, ite_eq_right fun h ↦ hμκ h.2.2.symm])
      (fun hn ↦ absurd hmem hn), coeff_coeff_paramTerm]
    split_ifs with h1 h2 h3
    · rfl
    · have hnonneg := shiftExp_nonneg_of_eq (congrFun h1)
      exact absurd ⟨hnonneg, (shiftNatExp_eq_iff hnonneg d).mpr (congrFun h1), rfl⟩ h2
    · rw [h3.2.1] at h1; exact absurd (funext (natCast_shiftNatExp_eq h3.1)) h1
    · rfl
  · have h0 : (if (fun i : Fin n ↦ (d i : ℤ)) = shiftExp j (paramExpMap Ltilde κ) then
        paramVecCoeff Ltilde v.1 κ j else 0) = 0 := by
      split_ifs with hd
      · exact congrFun ((mem_levelSubmodule_iff_paramVecCoeff.mp hv) κ hκ) j
      · rfl
    rw [h0]; refine (Finset.sum_eq_zero fun μ hμ ↦ ?_).symm
    have hne : κ ≠ μ := fun h ↦ hκ (h ▸ (Finset.mem_filter.mp hμ).2)
    rw [coeff_coeff_paramTerm, ite_eq_right fun h ↦ hne h.2.2]

/-- The `F`-submodule of parametric vector fields in `M` of level at least `s`. -/
def levelGeSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ) :
    Submodule F (paramFieldLieSubalgebra (F := F) Ltilde) where
  carrier := {v | ∀ (j : Fin n) (d : Fin n →₀ ℕ) (μ : Fin ℓ →₀ ℕ),
    MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v.1) ≠ 0 → s ≤ μ.degree}
  zero_mem' _ _ _ hμ := by simp at hμ
  add_mem' hu hv := by exact mem_degree_pred_add (P := fun k ↦ s ≤ k) hu hv
  smul_mem' c _ hv := by exact mem_degree_pred_smul (P := fun k ↦ s ≤ k) c hv

@[simp, grind =] theorem mem_levelGeSubmodule_iff {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s : ℕ}
    {v : paramFieldLieSubalgebra (F := F) Ltilde} : v ∈ levelGeSubmodule Ltilde s ↔
      ∀ (j : Fin n) (d : Fin n →₀ ℕ) (μ : Fin ℓ →₀ ℕ),
        MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v.1) ≠ 0 → s ≤ μ.degree :=
  Iff.rfl

theorem mem_levelGeSubmodule_iff_paramVecCoeff {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s : ℕ}
    {v : paramFieldLieSubalgebra (F := F) Ltilde} : v ∈ levelGeSubmodule Ltilde s ↔
      ∀ μ : Fin ℓ →₀ ℕ, μ.degree < s → paramVecCoeff Ltilde v.1 μ = 0 := by
  refine ⟨fun hv μ hμ ↦ funext fun j ↦ ?_, fun hv j d μ hμ ↦ ?_⟩
  · rw [paramVecCoeff_def, Pi.zero_apply]; split_ifs
    · by_contra hc; have := hv j (shiftNatExp j (paramExpMap Ltilde μ)) μ hc; omega
    · rfl
  · rw [coeff_eq_paramVecCoeff v.2] at hμ; split_ifs at hμ
    · by_contra hlt; exact hμ (congrFun (hv μ (not_le.mp hlt)) j)
    · exact (hμ rfl).elim

@[simp] theorem levelGeSubmodule_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    levelGeSubmodule (F := F) Ltilde 0 = ⊤ := eq_top_iff.mpr fun _ _ _ _ _ _ ↦ Nat.zero_le _
theorem levelGeSubmodule_antitone (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    Antitone (levelGeSubmodule (F := F) Ltilde) := fun _ _ hst _ hv j d μ hμ ↦
  le_trans hst (hv j d μ hμ)
theorem levelSubmodule_le_levelGeSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ) :
    levelSubmodule (F := F) Ltilde s ≤ levelGeSubmodule (F := F) Ltilde s := fun _ hv j d μ hμ ↦
  le_of_eq (hv j d μ hμ).symm

@[simp] theorem iInf_levelGeSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    ⨅ s : ℕ, levelGeSubmodule (F := F) Ltilde s = ⊥ := by
  rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_iInf] at hv
  rw [Submodule.mem_bot, Subtype.ext_iff]
  refine Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext fun μ ↦ ?_
  rw [ZeroMemClass.coe_zero, Dynamics.FormalVectorField.coeff_zero, map_zero]
  by_contra hc; have hle := (hv (μ.degree + 1)) j d μ hc; omega

/-- The `F`-linear projection onto the degree-`s` parameter level `levelSubmodule Ltilde s`. -/
def levelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ) :
    paramFieldLieSubalgebra (F := F) Ltilde →ₗ[F] paramFieldLieSubalgebra (F := F) Ltilde where
  toFun v := ⟨⟨fun j d μ ↦ if μ.degree = s then MvPowerSeries.coeff μ (v.1.val j d) else 0⟩,
    fun j d μ hμ ↦ by
      rw [Dynamics.FormalVectorField.coeff_def] at hμ
      change (if μ.degree = s then MvPowerSeries.coeff μ (v.1.val j d) else 0) ≠ 0 at hμ
      split_ifs at hμ
      · exact v.2 j d μ (by rwa [Dynamics.FormalVectorField.coeff_def])
      · exact (hμ rfl).elim⟩
  map_add' u v := by
    apply Subtype.ext; refine Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext
      fun μ ↦ ?_
    simp only [Dynamics.FormalVectorField.coeff_def]
    change (if μ.degree = s then MvPowerSeries.coeff μ (u.1.val j d + v.1.val j d) else 0) =
      (if μ.degree = s then MvPowerSeries.coeff μ (u.1.val j d) else 0) +
        (if μ.degree = s then MvPowerSeries.coeff μ (v.1.val j d) else 0)
    split_ifs <;> simp
  map_smul' c v := by
    apply Subtype.ext; refine Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext
      fun μ ↦ ?_
    simp only [RingHom.id_apply, SetLike.val_smul, Dynamics.FormalVectorField.coeff_def]
    change (if μ.degree = s then
        MvPowerSeries.coeff μ (MvPowerSeries.coeff d ((c • v.1).val j)) else 0) =
      c * (if μ.degree = s then MvPowerSeries.coeff μ (v.1.val j d) else 0)
    have hcv : MvPowerSeries.coeff μ (MvPowerSeries.coeff d ((c • v.1).val j)) =
        c * MvPowerSeries.coeff μ (v.1.val j d) := by
      rw [← Dynamics.FormalVectorField.coeff_def, Dynamics.FormalVectorField.coeff_smul_of_tower,
        MvPowerSeries.coeff_smul, Dynamics.FormalVectorField.coeff_def]
      rfl
    rw [hcv]; split_ifs <;> simp

@[simp] theorem coeff_levelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ)
    (v : paramFieldLieSubalgebra (F := F) Ltilde) (j : Fin n) (d : Fin n →₀ ℕ)
    (μ : Fin ℓ →₀ ℕ) :
    MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d (levelProj Ltilde s v).1) =
      if μ.degree = s then MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v.1)
      else 0 := by
  simp only [levelProj, LinearMap.coe_mk, AddHom.coe_mk, Dynamics.FormalVectorField.coeff_def]; rfl

@[simp] theorem paramVecCoeff_levelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ)
    (v : paramFieldLieSubalgebra (F := F) Ltilde) (μ : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde (levelProj Ltilde s v).1 μ =
      if μ.degree = s then paramVecCoeff Ltilde v.1 μ else 0 := by
  ext j; rw [paramVecCoeff_def]; by_cases h2 : μ.degree = s
  · rw [ite_eq_left h2]; by_cases h1 : ∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i
    · rw [ite_eq_left h1, coeff_levelProj, ite_eq_left h2, paramVecCoeff_of_nonneg v.1 h1]
    · rw [ite_eq_right h1, paramVecCoeff_of_not_nonneg v.1 h1]
  · rw [ite_eq_right h2, Pi.zero_apply]; split_ifs
    · rw [coeff_levelProj, ite_eq_right h2]
    · rfl

theorem levelProj_mem_levelSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ)
    (v : paramFieldLieSubalgebra (F := F) Ltilde) :
    levelProj Ltilde s v ∈ levelSubmodule Ltilde s := fun j d μ hμ ↦ by
  rw [coeff_levelProj] at hμ; split_ifs at hμ with hdeg
  · exact hdeg
  · exact (hμ rfl).elim

theorem levelProj_levelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s t : ℕ)
    (v : paramFieldLieSubalgebra (F := F) Ltilde) :
    levelProj Ltilde s (levelProj Ltilde t v) = if s = t then levelProj Ltilde s v else 0 := by
  apply Subtype.ext; refine Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext
    fun μ ↦ ?_
  rw [coeff_levelProj, coeff_levelProj]; split_ifs <;> simp_all

theorem levelProj_eq_self_of_mem {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s : ℕ}
    {v : paramFieldLieSubalgebra (F := F) Ltilde} (hv : v ∈ levelSubmodule Ltilde s) :
    levelProj Ltilde s v = v := by
  apply Subtype.ext; refine Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext
    fun μ ↦ ?_
  rw [coeff_levelProj]; split_ifs with hdeg
  · rfl
  · by_contra hc; exact hdeg (hv j d μ (Ne.symm hc))

theorem mem_levelGeSubmodule_iff_levelProj {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s : ℕ}
    {v : paramFieldLieSubalgebra (F := F) Ltilde} :
    v ∈ levelGeSubmodule Ltilde s ↔ ∀ t < s, levelProj Ltilde t v = 0 := by
  refine ⟨fun hv t hts ↦ Subtype.ext (Dynamics.FormalVectorField.ext_coeff fun j d ↦
      MvPowerSeries.ext fun μ ↦ ?_), fun hv j d μ hμ ↦ ?_⟩
  · rw [coeff_levelProj, Submodule.coe_zero, Dynamics.FormalVectorField.coeff_zero, map_zero]
    split_ifs
    · by_contra hc; have := hv j d μ hc; omega
    · rfl
  · by_contra hlt
    have h0 := congrArg (fun w : paramFieldLieSubalgebra (F := F) Ltilde ↦
      MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d w.1))
      (hv μ.degree (not_le.mp hlt))
    rw [coeff_levelProj, ite_eq_left rfl, Submodule.coe_zero,
      Dynamics.FormalVectorField.coeff_zero, map_zero] at h0; exact hμ h0

/-- Level additivity of the Lie bracket: `u ∈ U_s^ℓ ∩ M`, `v ∈ U_t^ℓ ∩ M` implies
`⁅u, v⁆ ∈ U_{s+t}^ℓ ∩ M`. -/
theorem lie_mem_levelSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s t : ℕ}
    {u v : paramFieldLieSubalgebra (F := F) Ltilde}
    (hu : u ∈ levelSubmodule Ltilde s) (hv : v ∈ levelSubmodule Ltilde t) :
    ⁅u, v⁆ ∈ levelSubmodule Ltilde (s + t) :=
  mem_levelSubmodule_iff_paramVecCoeff.mpr (mem_degree_pred_lie (P₁ := fun k ↦ k = s)
    (P₂ := fun k ↦ k = t) (P₃ := fun k ↦ k = s + t) (fun _ _ ha hb ↦ by rw [ha, hb])
    (mem_levelSubmodule_iff_paramVecCoeff.mp hu) (mem_levelSubmodule_iff_paramVecCoeff.mp hv))

/-- Filtration compatibility of the Lie bracket on `levelGeSubmodule`. -/
theorem lie_mem_levelGeSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s t : ℕ}
    {u v : paramFieldLieSubalgebra (F := F) Ltilde}
    (hu : u ∈ levelGeSubmodule Ltilde s) (hv : v ∈ levelGeSubmodule Ltilde t) :
    ⁅u, v⁆ ∈ levelGeSubmodule Ltilde (s + t) :=
  mem_levelGeSubmodule_iff_paramVecCoeff.mpr fun κ hκ ↦
    mem_degree_pred_lie (P₁ := fun k ↦ s ≤ k) (P₂ := fun k ↦ t ≤ k) (P₃ := fun k ↦ s + t ≤ k)
      (fun _ _ ha hb ↦ Nat.add_le_add ha hb)
      (fun μ hμ ↦ mem_levelGeSubmodule_iff_paramVecCoeff.mp hu μ (not_le.mp hμ))
      (fun ν hν ↦ mem_levelGeSubmodule_iff_paramVecCoeff.mp hv ν (not_le.mp hν))
      κ (not_le.mpr hκ)

/-- Level-lifting under iterated adjoint action: if `u` is of level `s`, `(ad u)^i` maps level
`t` into level `i * s + t`. -/
theorem iterate_ad_mem_levelSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s t : ℕ}
    {u v : paramFieldLieSubalgebra (F := F) Ltilde}
    (hu : u ∈ levelSubmodule Ltilde s) (hv : v ∈ levelSubmodule Ltilde t) (i : ℕ) :
    ((LieAlgebra.ad F (paramFieldLieSubalgebra (F := F) Ltilde) u)^[i]) v ∈
      levelSubmodule Ltilde (i * s + t) := by
  induction i with
  | zero => simpa using hv
  | succ i ih =>
    rw [Function.iterate_succ_apply', LieAlgebra.ad_apply]
    simpa [show s + (i * s + t) = (i + 1) * s + t by ring] using lie_mem_levelSubmodule hu ih

/-- Iterated adjoint level-lifting for `levelGeSubmodule`. -/
theorem iterate_ad_mem_levelGeSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s t : ℕ}
    {u v : paramFieldLieSubalgebra (F := F) Ltilde}
    (hu : u ∈ levelGeSubmodule Ltilde s) (hv : v ∈ levelGeSubmodule Ltilde t) (i : ℕ) :
    ((LieAlgebra.ad F (paramFieldLieSubalgebra (F := F) Ltilde) u)^[i]) v ∈
      levelGeSubmodule Ltilde (i * s + t) := by
  induction i with
  | zero => simpa using hv
  | succ i ih =>
    rw [Function.iterate_succ_apply', LieAlgebra.ad_apply]
    simpa [show s + (i * s + t) = (i + 1) * s + t by ring] using lie_mem_levelGeSubmodule hu ih
end LevelFiltration

section ErrataWitnesses

/-- The `6 × 2` parameter exponent matrix of the two-dimensional benchmark system. -/
def LtildeEx : Matrix (Fin 6) (Fin 2) ℤ :=
  Matrix.of ![![1, 0], ![0, 1], ![-1, 3], ![0, 2], ![1, 0], ![0, 1]]

/-- Equation index assignment for `LtildeEx`. -/
def eqIdxEx : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]

/-- `LtildeEx` satisfies `IsParamExponents eqIdxEx LtildeEx`. -/
theorem isParamExponents_ex : IsParamExponents eqIdxEx LtildeEx := by
  refine ⟨?_, ?_, ?_⟩
  · intro q j hne; fin_cases q <;> fin_cases j <;> simp_all [eqIdxEx, LtildeEx]
  · intro q; fin_cases q <;> decide
  · intro q; fin_cases q <;> decide

/-- Minimal `n = 2, ℓ = 1` witness showing that `U_s^ℓ` can produce negative-exponent terms
outside `M`. -/
theorem errata_minimal_witness :
    let Ltilde : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of ![![-1, 3]]
    let μ : Fin 1 →₀ ℕ := 2 • Finsupp.single 0 1
    IsParamExponents ![0] Ltilde ∧ μ.degree = 2 ∧ paramExpMap Ltilde μ = ![-2, 6] ∧
      paramExpMap Ltilde μ ∉ admissibleTargetSet Ltilde ∧
      shiftExp 0 (paramExpMap Ltilde μ) 0 < 0 ∧ shiftExp 1 (paramExpMap Ltilde μ) 0 < 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, by simp, ?_, ?_, by simp [shiftExp_apply], by simp [shiftExp_apply]⟩
  · intro q j hne; fin_cases q; fin_cases j <;> simp_all
  · intro q; fin_cases q; decide
  · intro q; fin_cases q; decide
  · ext j; fin_cases j <;> simp [paramExpMap_apply]
  · intro hm; have hge := hm.1 0
    have heq : paramExpMap (Matrix.of ![![-1, 3]]) (2 • Finsupp.single 0 1) 0 = -2 := by
      simp [paramExpMap_apply]
    omega

/-- Benchmark `n = 2, ℓ = 6` witness at level `s = 2` producing negative-exponent terms outside
`M`. -/
theorem errata_ex_degree_two_witness :
    let μ : Fin 6 →₀ ℕ := 2 • Finsupp.single 2 1
    μ.degree = 2 ∧ paramExpMap LtildeEx μ = ![-2, 6] ∧
      paramExpMap LtildeEx μ ∉ admissibleTargetSet LtildeEx ∧
      shiftExp 0 (paramExpMap LtildeEx μ) 0 < 0 ∧ shiftExp 1 (paramExpMap LtildeEx μ) 0 < 0 := by
  refine ⟨by simp, ?_, ?_, by simp [shiftExp_apply, LtildeEx], by simp [shiftExp_apply, LtildeEx]⟩
  · ext j; fin_cases j <;> simp [paramExpMap_apply, LtildeEx, Fin.sum_univ_six]
  · intro hm; have hge := hm.1 0
    have heq : paramExpMap LtildeEx (2 • Finsupp.single 2 1) 0 = -2 := by
      simp [paramExpMap_apply, LtildeEx, Fin.sum_univ_six]
    omega

/-- Benchmark `n = 2, ℓ = 6` witness at level `s = 1`: `μ = Finsupp.single 2 1` maps into `ℳ` yet
every `v ∈ levelSubmodule LtildeEx 1` vanishes in its second component at `μ`. -/
theorem errata_ex_degree_one_witness {F : Type*} [CommRing F] :
    let μ : Fin 6 →₀ ℕ := Finsupp.single 2 1
    μ.degree = 1 ∧ paramExpMap LtildeEx μ = ![-1, 3] ∧
      paramExpMap LtildeEx μ ∈ admissibleTargetSet LtildeEx ∧
      shiftExp 1 (paramExpMap LtildeEx μ) 0 < 0 ∧
      ∀ v : paramFieldLieSubalgebra (F := F) LtildeEx,
        v ∈ levelSubmodule LtildeEx 1 → paramVecCoeff LtildeEx v.1 μ 1 = 0 := by
  refine ⟨by simp, ?_, paramExpMap_single_mem_admissibleTargetSet isParamExponents_ex 2,
    by simp [shiftExp_apply, LtildeEx], ?_⟩
  · ext j; fin_cases j <;> simp [paramExpMap_apply, LtildeEx, Fin.sum_univ_six]
  · intro v _
    refine paramVecCoeff_eq_zero_of_neg_one v.2 (i := 0) ?_ (by decide)
    simp [paramExpMap_apply, LtildeEx, Fin.sum_univ_six]

end ErrataWitnesses

end Papers.arxiv_2305_01739
