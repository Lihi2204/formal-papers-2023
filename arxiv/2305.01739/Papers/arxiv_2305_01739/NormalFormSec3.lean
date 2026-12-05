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

public import Papers.arxiv_2305_01739.ParamVectorField

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Parametric Systems, Homological Operator, and Lie Normalization

This module formalizes the parametric normal form foundation in `paramFieldLieSubalgebra` for
systems of the form `\dot x = \lambda \odot x + F(a, x)`: the parametric differential system and
its level projections, parametric resonance and level normal forms, the homological operator
`poundsA` and its direct-sum splitting, the level-by-level Lie normalization theorem, and an
explicit counterexample showing why forward coordinate substitution doubles nonresonant terms.

## Main declarations

- `Papers.arxiv_2305_01739.paramSystemVectorField`: parametric differential system in `M` with
  level projections at levels `0`, `1`, and `s ≥ 2`.
- `Papers.arxiv_2305_01739.IsParamResonant`, `Papers.arxiv_2305_01739.lem2`,
  `Papers.arxiv_2305_01739.IsLevelNormalFormUpTo`,
  `Papers.arxiv_2305_01739.isNormalForm_of_forall_isLevelNormalFormUpTo`: parametric resonance,
  equivalence with formal vector field resonance, and level normal forms.
- `Papers.arxiv_2305_01739.poundsA`, `Papers.arxiv_2305_01739.poundsALevel`,
  `Papers.arxiv_2305_01739.homolStepGen`, `Papers.arxiv_2305_01739.homolStepRes`: homological
  operator `\pounds^a`, its splitting on `levelSubmodule Ltilde s`, and homological solutions.
- `Papers.arxiv_2305_01739.expAdSub`, `Papers.arxiv_2305_01739.levelProj_expAdSub`,
  `Papers.arxiv_2305_01739.th_nf`,
  `Papers.arxiv_2305_01739.errata_forward_subst_counterexample`: Lie exponential inside `M`,
  level-`s` Lie normalization theorem, and inverse-substitution counterexample.

## Source correspondence

- `main.tex` (`arXiv:2305.01739v1`, Section 3.3): parametric
  differential systems (`paramSystemVectorField`), resonance and level normal form
  (`IsParamResonant`, `lem2`, `IsLevelNormalFormUpTo`), homological operator and solutions
  (`poundsA`, `homolStepGen`, `homolStepRes`), and level-`s` Lie normalization (`th_nf`).

## Formalization Notes

- In Theorem `th_nf`, the text writes `y = \exp(h_s)(x)` while the proof uses
  `\exp(\mathrm{ad}\, h_s) a`, corresponding to `x = \exp(h_s)(y)` (`pullback (expFlow h_s)`);
  `y = \exp(h_s)(x)` doubles nonresonant level-`s` terms (`errata_forward_subst_counterexample`).
-/

@[expose] public section

noncomputable section

namespace PaperLib.Dynamics.FormalVectorField

section PoincareDulacNormalForm

variable {σ R : Type*} [CommRing R] [Fintype σ]

/-- Resonance predicate for a diagonal linear part `lam` at component `j` and multi-index `d`:
`∑ i, d_i * lam_i - lam_j = 0`. -/
def IsResonant (lam : σ → R) (j : σ) (d : σ →₀ ℕ) : Prop :=
  (∑ i : σ, (d i : R) * lam i) - lam j = 0

theorem isResonant_def (lam : σ → R) (j : σ) (d : σ →₀ ℕ) :
    IsResonant lam j d ↔ (∑ i : σ, (d i : R) * lam i) - lam j = 0 := Iff.rfl

/-- A formal vector field `v` is in Poincaré–Dulac normal form with respect to `lam` if every
nonlinear nonresonant coefficient (`2 ≤ d.degree`, `¬ IsResonant lam j d`) vanishes. -/
def IsNormalForm (lam : σ → R) (v : FormalVectorField σ R) : Prop :=
  ∀ j : σ, ∀ d : σ →₀ ℕ, 2 ≤ d.degree → ¬ IsResonant lam j d → coeff j d v = 0

/-- A formal vector field `v` is in Poincaré–Dulac normal form up to total degree `k`. -/
def IsNormalFormUpTo (lam : σ → R) (k : ℕ) (v : FormalVectorField σ R) : Prop :=
  ∀ j : σ, ∀ d : σ →₀ ℕ, 2 ≤ d.degree → d.degree ≤ k → ¬ IsResonant lam j d → coeff j d v = 0

theorem isNormalForm_iff_forall_isNormalFormUpTo (lam : σ → R) (v : FormalVectorField σ R) :
    IsNormalForm lam v ↔ ∀ k : ℕ, IsNormalFormUpTo lam k v :=
  ⟨fun h _ j d hd2 _ hnr ↦ h j d hd2 hnr, fun h j d hd2 hnr ↦ h d.degree j d hd2 le_rfl hnr⟩

/-- A formal vector field `v` has vanishing resonant part with respect to `lam`. -/
def IsNonresonantPart (lam : σ → R) (v : FormalVectorField σ R) : Prop :=
  ∀ j : σ, ∀ d : σ →₀ ℕ, IsResonant lam j d → coeff j d v = 0

/-- The Poincaré–Dulac homological operator `v ↦ ⁅diagLinear lam, v⁆`. -/
def homologicalOp (lam : σ → R) (v : FormalVectorField σ R) : FormalVectorField σ R :=
  ⁅diagLinear lam, v⁆

theorem coeff_homologicalOp (lam : σ → R) (v : FormalVectorField σ R)
    (j : σ) (d : σ →₀ ℕ) :
    coeff j d (homologicalOp lam v) = ((∑ i : σ, (d i : R) * lam i) - lam j) * coeff j d v := by
  classical
  rw [homologicalOp, coeff_def, coeff_def, val_lie_diagLinear, map_sub, toDerivation_diagLinear,
    map_sum, MvPowerSeries.coeff_smul, sub_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, MvPowerSeries.coeff_C_mul]
  have hxp : MvPowerSeries.coeff d (MvPowerSeries.X i * MvPowerSeries.pderiv i (v.val j)) =
      (d i : R) * MvPowerSeries.coeff d (v.val j) := by
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    by_cases hdi : d i = 0
    · have hnot : ¬ Finsupp.single i 1 ≤ d := by
        rw [Finsupp.single_le_iff]; omega
      rw [ite_eq_right hnot, hdi, Nat.cast_zero, zero_mul]
    · have hge : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hdi)
      rw [ite_eq_left hge, one_mul, MvPowerSeries.coeff_pderiv]
      have hadd : d - Finsupp.single i 1 + Finsupp.single i 1 = d := tsub_add_cancel_of_le hge
      have hi : (((d - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : R) + 1 = (d i : R) := by
        have hnat : (d - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = d i := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        rw [← Nat.cast_add_one, hnat]
      rw [hadd, hi, mul_comm]
  rw [hxp]; ring

end PoincareDulacNormalForm

end PaperLib.Dynamics.FormalVectorField

namespace Papers.arxiv_2305_01739

open PaperLib

/-! ### 1. Parametric systems in `M` and level filtration helpers -/

section ParamSystem

variable {F : Type*} [CommRing F] {ℓ n : ℕ}

/-- A `paramTerm` whose parameter exponent maps into `admissibleTargetSet Ltilde` belongs to
`levelSubmodule Ltilde μ.degree`. -/
theorem paramTerm_mem_levelSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {μ : Fin ℓ →₀ ℕ}
    (θ : Fin n → F) (hμ : paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde) :
    (⟨paramTerm Ltilde μ θ, memParamField_paramTerm θ hμ⟩ :
        paramFieldLieSubalgebra (F := F) Ltilde) ∈ levelSubmodule Ltilde μ.degree := by
  intro j d ν hν; rw [coeff_coeff_paramTerm] at hν
  split_ifs at hν with hc; · exact hc.2.2 ▸ rfl
  · exact (hν rfl).elim

/-- The diagonal linear field `diagLinear (C ∘ lam)` belongs to `levelSubmodule Ltilde 0`. -/
theorem diagLinear_mem_levelSubmodule_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) :
    (⟨Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F)
        (MvPowerSeries.C ∘ lam), memParamField_diagLinear Ltilde lam⟩ :
        paramFieldLieSubalgebra (F := F) Ltilde) ∈ levelSubmodule Ltilde 0 := by
  have hmem := paramTerm_mem_levelSubmodule (F := F) (Ltilde := Ltilde) (μ := 0) lam
    ((paramExpMap_zero Ltilde).symm ▸ zero_mem_admissibleTargetSet Ltilde)
  rw [map_zero] at hmem
  have hsub : (⟨paramTerm Ltilde 0 lam, memParamField_paramTerm lam
      ((paramExpMap_zero Ltilde).symm ▸ zero_mem_admissibleTargetSet Ltilde)⟩ :
        paramFieldLieSubalgebra (F := F) Ltilde) =
      ⟨Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F)
        (MvPowerSeries.C ∘ lam), memParamField_diagLinear Ltilde lam⟩ :=
    Subtype.ext (diagLinear_eq_paramTerm Ltilde lam).symm
  rwa [← hsub]

private lemma degree_eq_sum_univ {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) : d.degree = ∑ i : σ, d i :=
  Finsupp.sum_fintype d (fun _ n ↦ n) (fun _ ↦ rfl)

/-- When `d` shifts `paramExpMap Ltilde μ` by `e_j`, its total degree equals
`∑ i, paramExpMap Ltilde μ i + 1`. -/
theorem degree_eq_sum_paramExpMap_add_one {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {μ : Fin ℓ →₀ ℕ} {j : Fin n} {d : Fin n →₀ ℕ}
    (hshift : ∀ i : Fin n, (d i : ℤ) = shiftExp j (paramExpMap Ltilde μ) i) :
    (d.degree : ℤ) = (∑ i : Fin n, paramExpMap Ltilde μ i) + 1 := by
  rw [degree_eq_sum_univ]; push_cast
  have hcast : ∀ i : Fin n, (d i : ℤ) = paramExpMap Ltilde μ i + if i = j then 1 else 0 :=
    fun i ↦ by rw [hshift i, shiftExp_apply]; by_cases hij : i = j <;> simp [hij]
  simp_rw [hcast, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp

/-- Every element of `M` vanishes to order at least `1` in the phase variables. -/
theorem mem_vanishingSubmodule_one_of_memParamField {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hv : MemParamField Ltilde v) :
    v ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin n) (MvPowerSeries (Fin ℓ) F) 1 := by
  rw [Dynamics.FormalVectorField.mem_vanishingSubmodule_iff_coeff]; intro j d hd
  refine MvPowerSeries.ext fun μ ↦ ?_; rw [map_zero]; by_contra hc
  obtain ⟨hadm, hshift⟩ := hv j d μ hc
  have hsum_d := degree_eq_sum_paramExpMap_add_one hshift; have hge := hadm.2.1; omega

/-- When all row sums of `Ltilde` are at least `1`, every element of `levelGeSubmodule Ltilde s`
vanishes to order at least `s + 1` in the phase variables. -/
theorem mem_vanishingSubmodule_succ_of_mem_levelGeSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) {s : ℕ}
    {v : paramFieldLieSubalgebra (F := F) Ltilde} (hv : v ∈ levelGeSubmodule Ltilde s) :
    v.1 ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin n)
      (MvPowerSeries (Fin ℓ) F) (s + 1) := by
  rw [Dynamics.FormalVectorField.mem_vanishingSubmodule_iff_coeff]; intro j d hd
  refine MvPowerSeries.ext fun μ ↦ ?_; rw [map_zero]; by_contra hc
  have hμs : s ≤ μ.degree := hv j d μ hc; obtain ⟨_, hshift⟩ := v.2 j d μ hc
  have hsum_d := degree_eq_sum_paramExpMap_add_one hshift
  have hle := degree_le_sum_paramExpMap hsum μ; omega

/-- The parametric differential system `\dot x = \lambda \odot x + F(a, x)` inside
`paramFieldLieSubalgebra Ltilde`. -/
def paramSystemVectorField (eqIdx : Fin ℓ → Fin n) (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (hL : IsParamExponents eqIdx Ltilde) (lam : Fin n → F) :
    paramFieldLieSubalgebra (F := F) Ltilde :=
  ⟨Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F) (MvPowerSeries.C ∘ lam) +
    ∑ q : Fin ℓ, paramTerm Ltilde (Finsupp.single q 1) (Pi.single (eqIdx q) (1 : F)),
    (memParamField_diagLinear Ltilde lam).add (memParamField_sum Ltilde Finset.univ _ fun q _ ↦
      memParamField_paramTerm _ (paramExpMap_single_mem_admissibleTargetSet hL q))⟩

theorem paramSystemVectorField_def (eqIdx : Fin ℓ → Fin n) (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (hL : IsParamExponents eqIdx Ltilde) (lam : Fin n → F) :
    (paramSystemVectorField (F := F) eqIdx Ltilde hL lam).1 =
      Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F)
        (MvPowerSeries.C ∘ lam) +
      ∑ q : Fin ℓ, paramTerm Ltilde (Finsupp.single q 1) (Pi.single (eqIdx q) (1 : F)) := rfl

private lemma coe_finset_sum_paramField {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {ι : Type*}
    (s : Finset ι) (f : ι → paramFieldLieSubalgebra (F := F) Ltilde) :
    (∑ k ∈ s, f k : paramFieldLieSubalgebra (F := F) Ltilde).1 = ∑ k ∈ s, (f k).1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private lemma paramTerm_single_mem_levelSubmodule_one {eqIdx : Fin ℓ → Fin n}
    {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (hL : IsParamExponents eqIdx Ltilde) (q : Fin ℓ) :
    (⟨paramTerm Ltilde (Finsupp.single q 1) (Pi.single (eqIdx q) (1 : F)),
      memParamField_paramTerm _ (paramExpMap_single_mem_admissibleTargetSet hL q)⟩ :
        paramFieldLieSubalgebra (F := F) Ltilde) ∈ levelSubmodule Ltilde 1 := by
  simpa [Finsupp.degree_single] using paramTerm_mem_levelSubmodule (F := F)
    (Pi.single (eqIdx q) (1 : F)) (paramExpMap_single_mem_admissibleTargetSet hL q)

private lemma paramSystemVectorField_eq_add_sum (eqIdx : Fin ℓ → Fin n)
    (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (hL : IsParamExponents eqIdx Ltilde) (lam : Fin n → F) :
    paramSystemVectorField (F := F) eqIdx Ltilde hL lam =
      ⟨Dynamics.FormalVectorField.diagLinear (MvPowerSeries.C ∘ lam),
        memParamField_diagLinear Ltilde lam⟩ +
      ∑ q : Fin ℓ, ⟨paramTerm Ltilde (Finsupp.single q 1) (Pi.single (eqIdx q) 1),
        memParamField_paramTerm _ (paramExpMap_single_mem_admissibleTargetSet hL q)⟩ := by
  apply Subtype.ext; change _ = _ + (∑ q : Fin ℓ, (⟨paramTerm Ltilde (Finsupp.single q 1)
    (Pi.single (eqIdx q) (1 : F)), _⟩ : paramFieldLieSubalgebra (F := F) Ltilde)).1
  rw [paramSystemVectorField_def, coe_finset_sum_paramField]

/-- Distinct-level projections of an element of `levelSubmodule Ltilde t` vanish. -/
theorem levelProj_eq_zero_of_mem_levelSubmodule_ne {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (s t : ℕ) (hst : s ≠ t) {v : paramFieldLieSubalgebra (F := F) Ltilde}
    (hv : v ∈ levelSubmodule Ltilde t) : levelProj Ltilde s v = 0 := by
  rw [← levelProj_eq_self_of_mem hv, levelProj_levelProj, ite_eq_right hst]

/-- The level-`0` projection of `paramSystemVectorField` is `diagLinear (C ∘ lam)`. -/
@[simp] theorem levelProj_zero_paramSystemVectorField (eqIdx : Fin ℓ → Fin n)
    (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (hL : IsParamExponents eqIdx Ltilde) (lam : Fin n → F) :
    levelProj Ltilde 0 (paramSystemVectorField (F := F) eqIdx Ltilde hL lam) =
      ⟨Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F)
        (MvPowerSeries.C ∘ lam), memParamField_diagLinear Ltilde lam⟩ := by
  rw [paramSystemVectorField_eq_add_sum, map_add, map_sum,
    levelProj_eq_self_of_mem (diagLinear_mem_levelSubmodule_zero Ltilde lam),
    Finset.sum_eq_zero (fun q _ ↦ levelProj_eq_zero_of_mem_levelSubmodule_ne 0 1 (by decide)
      (paramTerm_single_mem_levelSubmodule_one hL q)), add_zero]

/-- The level-`1` projection of `paramSystemVectorField` is the parameter-linear nonlinear part. -/
@[simp] theorem levelProj_one_paramSystemVectorField (eqIdx : Fin ℓ → Fin n)
    (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (hL : IsParamExponents eqIdx Ltilde) (lam : Fin n → F) :
    (levelProj Ltilde 1 (paramSystemVectorField (F := F) eqIdx Ltilde hL lam)).1 =
      ∑ q : Fin ℓ, paramTerm Ltilde (Finsupp.single q 1) (Pi.single (eqIdx q) (1 : F)) := by
  rw [paramSystemVectorField_eq_add_sum, map_add, map_sum,
    levelProj_eq_zero_of_mem_levelSubmodule_ne 1 0 (by decide)
      (diagLinear_mem_levelSubmodule_zero Ltilde lam), zero_add]
  have h1 : ∀ q : Fin ℓ, levelProj Ltilde 1
      ⟨paramTerm Ltilde (Finsupp.single q 1) (Pi.single (eqIdx q) (1 : F)),
        memParamField_paramTerm _ (paramExpMap_single_mem_admissibleTargetSet hL q)⟩ = _ :=
    fun q ↦ levelProj_eq_self_of_mem (paramTerm_single_mem_levelSubmodule_one hL q)
  simp_rw [h1, coe_finset_sum_paramField]

/-- Every projection of `paramSystemVectorField` at level `s ≥ 2` vanishes. -/
theorem levelProj_paramSystemVectorField_of_two_le (eqIdx : Fin ℓ → Fin n)
    (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (hL : IsParamExponents eqIdx Ltilde) (lam : Fin n → F)
    {s : ℕ} (hs : 2 ≤ s) :
    levelProj Ltilde s (paramSystemVectorField (F := F) eqIdx Ltilde hL lam) = 0 := by
  rw [paramSystemVectorField_eq_add_sum, map_add, map_sum,
    levelProj_eq_zero_of_mem_levelSubmodule_ne s 0 (by omega)
      (diagLinear_mem_levelSubmodule_zero Ltilde lam), zero_add]
  exact Finset.sum_eq_zero fun q _ ↦ levelProj_eq_zero_of_mem_levelSubmodule_ne s 1 (by omega)
    (paramTerm_single_mem_levelSubmodule_one hL q)

end ParamSystem

/-! ### 2. Parametric resonance and level normal form predicates -/

section ParamResonance

variable {F : Type*} [CommRing F] {ℓ n : ℕ}

/-- Parametric resonance condition `⟨L(μ), λ⟩ = 0` for parameter exponent `μ` and eigenvalue
vector `lam`. -/
def IsParamResonant (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) (μ : Fin ℓ →₀ ℕ) : Prop :=
  ∑ j : Fin n, (paramExpMap Ltilde μ j : F) * lam j = 0

instance instDecidableIsParamResonant [DecidableEq F] (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → F) (μ : Fin ℓ →₀ ℕ) : Decidable (IsParamResonant Ltilde lam μ) :=
  decidable_of_iff (∑ j : Fin n, (paramExpMap Ltilde μ j : F) * lam j = 0) Iff.rfl

theorem isParamResonant_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) (μ : Fin ℓ →₀ ℕ) :
    IsParamResonant Ltilde lam μ ↔ ∑ j : Fin n, (paramExpMap Ltilde μ j : F) * lam j = 0 := Iff.rfl
theorem isParamResonant_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) (μ : Fin ℓ →₀ ℕ) :
    IsParamResonant Ltilde lam μ ↔ ∑ j : Fin n, (paramExpMap Ltilde μ j : F) * lam j = 0 := Iff.rfl
@[simp] theorem isParamResonant_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) :
    IsParamResonant Ltilde lam 0 := by simp [IsParamResonant]
theorem isParamResonant_add {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {lam : Fin n → F}
    {μ ν : Fin ℓ →₀ ℕ} (hμ : IsParamResonant Ltilde lam μ) (hν : IsParamResonant Ltilde lam ν) :
    IsParamResonant Ltilde lam (μ + ν) := by
  rw [isParamResonant_def] at hμ hν ⊢
  simp only [paramExpMap_add, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    hμ, hν, add_zero]

private lemma sum_shiftExp_eq (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F)
    (μ : Fin ℓ →₀ ℕ) (j : Fin n) (d : Fin n →₀ ℕ)
    (hd : ∀ i : Fin n, (d i : ℤ) = shiftExp j (paramExpMap Ltilde μ) i) :
    (∑ i : Fin n, (d i : F) * lam i) - lam j =
      ∑ i : Fin n, (paramExpMap Ltilde μ i : F) * lam i := by
  have hcast : ∀ i : Fin n, (d i : F) = (paramExpMap Ltilde μ i : F) + if i = j then 1 else 0 :=
    fun i ↦ by have hi := hd i; rw [shiftExp_apply] at hi; rw [← Int.cast_natCast (d i), hi]
               by_cases hij : i = j <;> simp [hij]
  simp_rw [hcast, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ]; simp

/-- Equivalence between `Dynamics.FormalVectorField.IsResonant (C ∘ lam) j d` and
`IsParamResonant Ltilde lam μ` whenever `d = L(μ) + e_j`. -/
theorem isResonant_shiftExp_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F)
    (μ : Fin ℓ →₀ ℕ) (j : Fin n) (d : Fin n →₀ ℕ)
    (hd : ∀ i : Fin n, (d i : ℤ) = shiftExp j (paramExpMap Ltilde μ) i) :
    Dynamics.FormalVectorField.IsResonant (MvPowerSeries.C (σ := Fin ℓ) ∘ lam) j d ↔
      IsParamResonant Ltilde lam μ := by
  rw [Dynamics.FormalVectorField.isResonant_def, isParamResonant_def]
  have hsum : (∑ i : Fin n, (d i : MvPowerSeries (Fin ℓ) F) *
        (MvPowerSeries.C (σ := Fin ℓ) ∘ lam) i) - (MvPowerSeries.C (σ := Fin ℓ) ∘ lam) j =
      MvPowerSeries.C (∑ i : Fin n, (paramExpMap Ltilde μ i : F) * lam i) := by
    have hC : ∀ i : Fin n, (d i : MvPowerSeries (Fin ℓ) F) = MvPowerSeries.C (d i : F) :=
      fun i ↦ (map_natCast (MvPowerSeries.C (σ := Fin ℓ) (R := F)) (d i)).symm
    simp_rw [Function.comp_apply, hC, ← map_mul, ← map_sum, ← map_sub]
    exact congrArg MvPowerSeries.C (sum_shiftExp_eq Ltilde lam μ j d hd)
  rw [hsum]
  exact ⟨fun h ↦ by simpa using congrArg MvPowerSeries.constantCoeff h, fun h ↦ by rw [h, map_zero]⟩

/-- If `IsParamResonant Ltilde lam μ`, then every entry `(j, d)` of `(α_μ ⊙ x) a^μ x^{L(μ)}` is
resonant. -/
theorem lem2 {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {lam : Fin n → F} {μ : Fin ℓ →₀ ℕ}
    (hres : IsParamResonant Ltilde lam μ) (j : Fin n) (d : Fin n →₀ ℕ)
    (hd : ∀ i : Fin n, (d i : ℤ) = shiftExp j (paramExpMap Ltilde μ) i) :
    Dynamics.FormalVectorField.IsResonant (MvPowerSeries.C (σ := Fin ℓ) ∘ lam) j d :=
  (isResonant_shiftExp_iff Ltilde lam μ j d hd).mpr hres

/-- A parametric vector field `a ∈ M` is in normal form up to level `s` if all nonresonant
parameter coefficients with `1 ≤ μ.degree ≤ s` vanish. -/
def IsLevelNormalFormUpTo (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) (s : ℕ)
    (a : paramFieldLieSubalgebra (F := F) Ltilde) : Prop :=
  ∀ μ : Fin ℓ →₀ ℕ, 1 ≤ μ.degree → μ.degree ≤ s → ¬ IsParamResonant Ltilde lam μ →
    paramVecCoeff Ltilde a.1 μ = 0

theorem isLevelNormalFormUpTo_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) (s : ℕ)
    (a : paramFieldLieSubalgebra (F := F) Ltilde) :
    IsLevelNormalFormUpTo Ltilde lam s a ↔ ∀ μ : Fin ℓ →₀ ℕ, 1 ≤ μ.degree → μ.degree ≤ s →
      ¬ IsParamResonant Ltilde lam μ → paramVecCoeff Ltilde a.1 μ = 0 := Iff.rfl
theorem isLevelNormalFormUpTo_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) (s : ℕ)
    (a : paramFieldLieSubalgebra (F := F) Ltilde) :
    IsLevelNormalFormUpTo Ltilde lam s a ↔ ∀ μ : Fin ℓ →₀ ℕ, 1 ≤ μ.degree → μ.degree ≤ s →
      ¬ IsParamResonant Ltilde lam μ → paramVecCoeff Ltilde a.1 μ = 0 := Iff.rfl
@[simp] theorem isLevelNormalFormUpTo_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F)
    (a : paramFieldLieSubalgebra (F := F) Ltilde) :
    IsLevelNormalFormUpTo Ltilde lam 0 a := fun _ h1 h0 _ ↦ absurd (h1.trans h0) (by decide)
theorem isLevelNormalFormUpTo_mono {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {lam : Fin n → F}
    {s t : ℕ} (hst : s ≤ t) {a : paramFieldLieSubalgebra (F := F) Ltilde}
    (ha : IsLevelNormalFormUpTo Ltilde lam t a) :
    IsLevelNormalFormUpTo Ltilde lam s a := fun μ h1 hμs hnr ↦ ha μ h1 (hμs.trans hst) hnr

/-- A nonlinear phase monomial (`2 ≤ d.degree`) shifted from `paramExpMap Ltilde μ` must come
from a nonzero parameter exponent `1 ≤ μ.degree`. -/
theorem ne_zero_of_shiftExp_deg_two_le {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {j : Fin n} {d : Fin n →₀ ℕ} {μ : Fin ℓ →₀ ℕ} (hd2 : 2 ≤ d.degree)
    (hd : (fun i : Fin n ↦ (d i : ℤ)) = shiftExp j (paramExpMap Ltilde μ)) : 1 ≤ μ.degree := by
  have hμ0 : μ ≠ 0 := by
    rintro rfl; have hsing : d = Finsupp.single j 1 := Finsupp.ext fun i ↦ by
      have hi := congrFun hd i; rw [paramExpMap_zero, shiftExp_apply, Pi.zero_apply] at hi
      by_cases hij : i = j <;> simp [hij] at hi ⊢ <;> omega
    rw [hsing, Finsupp.degree_single] at hd2; omega
  exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff μ).mp hμ0))

/-- If `a ∈ M` is in normal form up to every level `s : ℕ`, then `a` is in Poincaré–Dulac normal
form with respect to `C ∘ lam`. -/
theorem isNormalForm_of_forall_isLevelNormalFormUpTo {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {lam : Fin n → F} {a : paramFieldLieSubalgebra (F := F) Ltilde}
    (ha : ∀ s : ℕ, IsLevelNormalFormUpTo Ltilde lam s a) :
    Dynamics.FormalVectorField.IsNormalForm (MvPowerSeries.C (σ := Fin ℓ) ∘ lam) a.1 := by
  intro j d hd2 hnr; refine MvPowerSeries.ext fun μ ↦ ?_
  rw [coeff_eq_paramVecCoeff a.2, map_zero]; split_ifs with hd
  · exact congrFun (ha μ.degree μ (ne_zero_of_shiftExp_deg_two_le hd2 hd) le_rfl
      (fun hp ↦ hnr (lem2 hp j d (congrFun hd)))) j
  · rfl

/-- When all row sums of `Ltilde` are at least `1`, `IsNormalForm` implies `IsLevelNormalFormUpTo`
at every level `s`. -/
theorem isLevelNormalFormUpTo_of_isNormalForm {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) {lam : Fin n → F}
    {a : paramFieldLieSubalgebra (F := F) Ltilde}
    (ha : Dynamics.FormalVectorField.IsNormalForm (MvPowerSeries.C (σ := Fin ℓ) ∘ lam) a.1)
    (s : ℕ) : IsLevelNormalFormUpTo Ltilde lam s a := by
  intro μ h1 _ hnr; ext j; rw [Pi.zero_apply, paramVecCoeff_def]; split_ifs with hnonneg
  · set d := shiftNatExp j (paramExpMap Ltilde μ)
    have hshift : ∀ i : Fin n, (d i : ℤ) = shiftExp j (paramExpMap Ltilde μ) i :=
      natCast_shiftNatExp_eq hnonneg
    have hsum_d := degree_eq_sum_paramExpMap_add_one hshift
    have hle := degree_le_sum_paramExpMap hsum μ; have hd2 : 2 ≤ d.degree := by omega
    rw [ha j d hd2 ((isResonant_shiftExp_iff Ltilde lam μ j d hshift).not.mpr hnr), map_zero]
  · rfl

/-- When all row sums of `Ltilde` are at least `1`, `IsNormalForm (C ∘ lam) a.1` is equivalent to
being in level normal form at every level `s`. -/
theorem isNormalForm_iff_forall_isLevelNormalFormUpTo {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (lam : Fin n → F)
    (a : paramFieldLieSubalgebra (F := F) Ltilde) :
    Dynamics.FormalVectorField.IsNormalForm (MvPowerSeries.C (σ := Fin ℓ) ∘ lam) a.1 ↔
      ∀ s : ℕ, IsLevelNormalFormUpTo Ltilde lam s a :=
  ⟨fun ha s ↦ isLevelNormalFormUpTo_of_isNormalForm hsum ha s,
    isNormalForm_of_forall_isLevelNormalFormUpTo⟩

/-- When all row sums of `Ltilde` are at least `1`, `levelProj 0 a = diagLinear (C ∘ lam)` implies
`homogComp 1 a.1 = diagLinear (C ∘ lam)`. -/
theorem homogComp_one_of_levelProj_zero {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) {lam : Fin n → F}
    {a : paramFieldLieSubalgebra (F := F) Ltilde}
    (ha0 : levelProj Ltilde 0 a =
      ⟨Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F)
        (MvPowerSeries.C ∘ lam), memParamField_diagLinear Ltilde lam⟩) :
    Dynamics.FormalVectorField.homogComp 1 a.1 =
      Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F)
        (MvPowerSeries.C ∘ lam) := by
  have h1 : a - levelProj Ltilde 0 a ∈ levelGeSubmodule Ltilde 1 := by
    rw [mem_levelGeSubmodule_iff_levelProj]; intro t ht
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    rw [map_sub, levelProj_levelProj, ite_eq_left rfl, sub_self]
  have hc0 := Dynamics.FormalVectorField.homogComp_eq_zero_of_mem_vanishingSubmodule
    (by decide : 1 < 1 + 1) (mem_vanishingSubmodule_succ_of_mem_levelGeSubmodule hsum h1)
  rw [Submodule.coe_sub, ha0] at hc0
  change Dynamics.FormalVectorField.homogComp 1 (a.1 -
    Dynamics.FormalVectorField.diagLinear (MvPowerSeries.C ∘ lam)) = 0 at hc0
  rwa [Dynamics.FormalVectorField.homogComp_sub,
    Dynamics.FormalVectorField.homogComp_diagLinear_one, sub_eq_zero] at hc0

end ParamResonance

/-! ### 3. Homological operator `\pounds^a`, splitting, and homological solutions -/

section HomologicalOperator

section LinearOperator

variable {F : Type*} [CommRing F] {ℓ n : ℕ}

/-- The homological operator `\pounds^a` on `paramFieldLieSubalgebra Ltilde`, acting by
`v ↦ ⁅diagLinear (C ∘ lam), v⁆`. -/
def poundsA (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) :
    paramFieldLieSubalgebra (F := F) Ltilde →ₗ[F] paramFieldLieSubalgebra (F := F) Ltilde where
  toFun v := ⟨⁅Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) F)
      (MvPowerSeries.C ∘ lam), v.1⁆, (memParamField_diagLinear Ltilde lam).lie v.2⟩
  map_add' _ _ := Subtype.ext (lie_add _ _ _)
  map_smul' c v := Subtype.ext (lie_smul c _ v.1)

theorem poundsA_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F)
    (v : paramFieldLieSubalgebra (F := F) Ltilde) :
    (poundsA Ltilde lam v).1 = ⁅Dynamics.FormalVectorField.diagLinear
      (R := MvPowerSeries (Fin ℓ) F) (MvPowerSeries.C ∘ lam), v.1⁆ := rfl
/-- `poundsA` equals the restriction of `Dynamics.FormalVectorField.homologicalOp (C ∘ lam)`
to `M`. -/
theorem poundsA_eq_lie_diagLinear (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F)
    (v : paramFieldLieSubalgebra (F := F) Ltilde) :
    (poundsA Ltilde lam v).1 =
      Dynamics.FormalVectorField.homologicalOp (MvPowerSeries.C ∘ lam) v.1 := rfl

@[simp, grind =] theorem coeff_coeff_poundsA (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F)
    (v : paramFieldLieSubalgebra (F := F) Ltilde) (j : Fin n) (d : Fin n →₀ ℕ) (μ : Fin ℓ →₀ ℕ) :
    MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d (poundsA Ltilde lam v).1) =
      (∑ i : Fin n, (paramExpMap Ltilde μ i : F) * lam i) *
        MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v.1) := by
  classical
  rw [poundsA_eq_lie_diagLinear, Dynamics.FormalVectorField.coeff_homologicalOp]
  have hC_nat : ∀ i : Fin n, (d i : MvPowerSeries (Fin ℓ) F) = MvPowerSeries.C (d i : F) :=
    fun i ↦ (map_natCast (MvPowerSeries.C (σ := Fin ℓ) (R := F)) (d i)).symm
  have hconst : (∑ i : Fin n, (d i : MvPowerSeries (Fin ℓ) F) * (MvPowerSeries.C ∘ lam) i) -
      (MvPowerSeries.C ∘ lam) j = MvPowerSeries.C ((∑ i : Fin n, (d i : F) * lam i) - lam j) := by
    simp_rw [Function.comp_apply, hC_nat, ← map_mul, ← map_sum, ← map_sub]
  by_cases hc : MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v.1) = 0
  · rw [hc, mul_zero, hconst, MvPowerSeries.coeff_C_mul, hc, mul_zero]
  · obtain ⟨_, hshift⟩ := v.2 j d μ hc
    rw [hconst, sum_shiftExp_eq Ltilde lam μ j d hshift, MvPowerSeries.coeff_C_mul]

@[simp, grind =] theorem paramVecCoeff_poundsA (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F)
    (v : paramFieldLieSubalgebra (F := F) Ltilde) (μ : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde (poundsA Ltilde lam v).1 μ =
      (∑ i : Fin n, (paramExpMap Ltilde μ i : F) * lam i) • paramVecCoeff Ltilde v.1 μ := by
  ext j; rw [Pi.smul_apply, smul_eq_mul, paramVecCoeff_def, paramVecCoeff_def]
  split_ifs; · exact coeff_coeff_poundsA Ltilde lam v j _ μ
  · rw [mul_zero]

/-- `poundsA` commutes with the Hadamard `(Fin n → F)`-action on `M`. -/
theorem poundsA_hadamardSMul (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F)
    (φ : Fin n → F) (v : paramFieldLieSubalgebra (F := F) Ltilde) :
    poundsA Ltilde lam ⟨hadamardSMul φ v.1, v.2.hadamardSMul φ⟩ =
      ⟨hadamardSMul φ (poundsA Ltilde lam v).1, (poundsA Ltilde lam v).2.hadamardSMul φ⟩ := by
  apply Subtype.ext; refine ext_paramVecCoeff (poundsA Ltilde lam _).2
    ((poundsA Ltilde lam v).2.hadamardSMul φ) (funext fun μ ↦ ?_)
  rw [paramVecCoeff_poundsA, paramVecCoeff_hadamardSMul, paramVecCoeff_hadamardSMul,
    paramVecCoeff_poundsA]; ext j; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem poundsA_levelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) (s : ℕ)
    (v : paramFieldLieSubalgebra (F := F) Ltilde) :
    poundsA Ltilde lam (levelProj Ltilde s v) = levelProj Ltilde s (poundsA Ltilde lam v) := by
  apply Subtype.ext; refine Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext
    fun μ ↦ ?_
  rw [coeff_coeff_poundsA, coeff_levelProj, coeff_levelProj, coeff_coeff_poundsA]
  split_ifs <;> simp

/-- `poundsA` preserves every level submodule `levelSubmodule Ltilde s`. -/
theorem poundsA_mem_levelSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) {s : ℕ}
    {v : paramFieldLieSubalgebra (F := F) Ltilde} (hv : v ∈ levelSubmodule Ltilde s) :
    poundsA Ltilde lam v ∈ levelSubmodule Ltilde s := by
  rw [← levelProj_eq_self_of_mem hv, poundsA_levelProj]
  exact levelProj_mem_levelSubmodule Ltilde s _

/-- The restriction `\pounds^a_s` of `poundsA` to `levelSubmodule Ltilde s`. -/
def poundsALevel (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F) (s : ℕ) :
    levelSubmodule (F := F) Ltilde s →ₗ[F] levelSubmodule (F := F) Ltilde s :=
  LinearMap.restrict (poundsA Ltilde lam) fun _ hv ↦ poundsA_mem_levelSubmodule Ltilde lam hv

@[simp, grind =] theorem coe_poundsALevel (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → F)
    (s : ℕ) (v : levelSubmodule (F := F) Ltilde s) :
    (poundsALevel Ltilde lam s v : paramFieldLieSubalgebra (F := F) Ltilde) =
      poundsA Ltilde lam v.1 := rfl

end LinearOperator

section FieldSplitting

variable {K : Type*} [Field K] {ℓ n : ℕ}

/-- The homological generator `h_s` solving `\pounds^a_s(h_s) = a_s - g_s`. -/
def homolStepGen (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) : paramFieldLieSubalgebra (F := K) Ltilde :=
  ⟨⟨fun j d μ ↦ @ite K (μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ) (Classical.propDecidable _)
      ((∑ i : Fin n, (paramExpMap Ltilde μ i : K) * lam i)⁻¹ *
        MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d a.1)) 0⟩,
  fun j d μ hμ ↦ by
    rw [Dynamics.FormalVectorField.coeff_def] at hμ
    change @ite K (μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ) (Classical.propDecidable _)
      (_ * MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d a.1)) 0 ≠ 0 at hμ
    by_cases hc : μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ
    · rw [ite_eq_left hc] at hμ; exact a.2 j d μ (right_ne_zero_of_mul hμ)
    · rw [ite_eq_right hc] at hμ; exact (hμ rfl).elim⟩

/-- The resonant part `g_s` at level `s`. -/
def homolStepRes (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) : paramFieldLieSubalgebra (F := K) Ltilde :=
  ⟨⟨fun j d μ ↦ @ite K (μ.degree = s ∧ IsParamResonant Ltilde lam μ) (Classical.propDecidable _)
      (MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d a.1)) 0⟩,
  fun j d μ hμ ↦ by
    rw [Dynamics.FormalVectorField.coeff_def] at hμ
    change @ite K (μ.degree = s ∧ IsParamResonant Ltilde lam μ) (Classical.propDecidable _)
      (MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d a.1)) 0 ≠ 0 at hμ
    by_cases hc : μ.degree = s ∧ IsParamResonant Ltilde lam μ
    · rw [ite_eq_left hc] at hμ; exact a.2 j d μ hμ
    · rw [ite_eq_right hc] at hμ; exact (hμ rfl).elim⟩

@[simp] theorem coeff_coeff_homolStepGen (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) (j : Fin n) (d : Fin n →₀ ℕ)
    (μ : Fin ℓ →₀ ℕ) :
    MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d (homolStepGen Ltilde lam s a).1) =
      @ite K (μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ) (Classical.propDecidable _)
        ((∑ i : Fin n, (paramExpMap Ltilde μ i : K) * lam i)⁻¹ *
          MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d a.1)) 0 := by
  rw [Dynamics.FormalVectorField.coeff_def]; rfl

@[simp] theorem coeff_coeff_homolStepRes (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) (j : Fin n) (d : Fin n →₀ ℕ)
    (μ : Fin ℓ →₀ ℕ) :
    MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d (homolStepRes Ltilde lam s a).1) =
      @ite K (μ.degree = s ∧ IsParamResonant Ltilde lam μ) (Classical.propDecidable _)
        (MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d a.1)) 0 := by
  rw [Dynamics.FormalVectorField.coeff_def]; rfl

private lemma paramVecCoeff_ite_cond (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (P : Prop)
    (inst : Decidable P) (v a : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) K))
    (c : K) (μ : Fin ℓ →₀ ℕ)
    (hv : ∀ j d, MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v) =
      @ite K P inst (c * MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d a)) 0) :
    paramVecCoeff Ltilde v μ = @ite (Fin n → K) P inst (c • paramVecCoeff Ltilde a μ) 0 := by
  ext j; rw [paramVecCoeff_def]
  by_cases h1 : ∀ i : Fin n, 0 ≤ shiftExp j (paramExpMap Ltilde μ) i <;> by_cases h2 : P
  · rw [ite_eq_left h1, ite_eq_left h2, hv, ite_eq_left h2, Pi.smul_apply, smul_eq_mul,
      paramVecCoeff_of_nonneg a h1]
  · rw [ite_eq_left h1, ite_eq_right h2, hv, ite_eq_right h2, Pi.zero_apply]
  · rw [ite_eq_right h1, ite_eq_left h2, Pi.smul_apply, smul_eq_mul,
      paramVecCoeff_of_not_nonneg a h1, mul_zero]
  · rw [ite_eq_right h1, ite_eq_right h2, Pi.zero_apply]

@[simp] theorem paramVecCoeff_homolStepGen (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) (μ : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde (homolStepGen Ltilde lam s a).1 μ =
      @ite (Fin n → K) (μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ) (Classical.propDecidable _)
        ((∑ i : Fin n, (paramExpMap Ltilde μ i : K) * lam i)⁻¹ • paramVecCoeff Ltilde a.1 μ) 0 :=
  paramVecCoeff_ite_cond Ltilde _ (Classical.propDecidable _) _ a.1 _ μ fun _ _ ↦
    coeff_coeff_homolStepGen ..

@[simp] theorem paramVecCoeff_homolStepRes (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) (μ : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde (homolStepRes Ltilde lam s a).1 μ =
      @ite (Fin n → K) (μ.degree = s ∧ IsParamResonant Ltilde lam μ) (Classical.propDecidable _)
        (paramVecCoeff Ltilde a.1 μ) 0 := by
  simpa using paramVecCoeff_ite_cond Ltilde _ (Classical.propDecidable _)
    (homolStepRes Ltilde lam s a).1 a.1 1 μ fun _ _ ↦ by simp

theorem homolStepGen_mem_levelSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    homolStepGen Ltilde lam s a ∈ levelSubmodule Ltilde s := fun j d μ hμ ↦ by
  rw [coeff_coeff_homolStepGen] at hμ
  by_cases hc : μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ
  · exact hc.1
  · rw [ite_eq_right hc] at hμ; exact (hμ rfl).elim

theorem homolStepRes_mem_levelSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K)
    (s : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    homolStepRes Ltilde lam s a ∈ levelSubmodule Ltilde s := fun j d μ hμ ↦ by
  rw [coeff_coeff_homolStepRes] at hμ
  by_cases hc : μ.degree = s ∧ IsParamResonant Ltilde lam μ
  · exact hc.1
  · rw [ite_eq_right hc] at hμ; exact (hμ rfl).elim

/-- `homolStepRes` lies in the kernel of `poundsA`. -/
@[simp] theorem poundsA_homolStepRes (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    poundsA Ltilde lam (homolStepRes Ltilde lam s a) = 0 := by
  apply Subtype.ext; refine ext_paramVecCoeff (poundsA Ltilde lam _).2 (memParamField_zero Ltilde)
    (funext fun μ ↦ ?_)
  rw [paramVecCoeff_poundsA, paramVecCoeff_homolStepRes, Submodule.coe_zero, paramVecCoeff_zero]
  by_cases hc : μ.degree = s ∧ IsParamResonant Ltilde lam μ
  · rw [ite_eq_left hc, (isParamResonant_def Ltilde lam μ).mp hc.2, zero_smul]
  · rw [ite_eq_right hc, smul_zero]

/-- Homological equation `\pounds^a_s(h_s) = a_s - g_s`. -/
theorem poundsA_homolStepGen (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ)
    (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    poundsA Ltilde lam (homolStepGen Ltilde lam s a) =
      levelProj Ltilde s a - homolStepRes Ltilde lam s a := by
  apply Subtype.ext; refine ext_paramVecCoeff (poundsA Ltilde lam _).2
    (levelProj Ltilde s a - homolStepRes _ _ _ _).2 (funext fun μ ↦ ?_)
  rw [paramVecCoeff_poundsA, paramVecCoeff_homolStepGen, Submodule.coe_sub, paramVecCoeff_sub,
    paramVecCoeff_levelProj, paramVecCoeff_homolStepRes]
  by_cases hdeg : μ.degree = s <;> by_cases hres : IsParamResonant Ltilde lam μ
  · rw [ite_eq_right (fun h ↦ h.2 hres), ite_eq_left hdeg, ite_eq_left ⟨hdeg, hres⟩, smul_zero,
      sub_self]
  · rw [ite_eq_left ⟨hdeg, hres⟩, ite_eq_left hdeg, ite_eq_right (fun h ↦ hres h.2), sub_zero,
      smul_smul, mul_inv_cancel₀ hres, one_smul]
  · rw [ite_eq_right (fun h ↦ hdeg h.1), ite_eq_right hdeg, ite_eq_right (fun h ↦ hdeg h.1),
      smul_zero, sub_zero]
  · rw [ite_eq_right (fun h ↦ hdeg h.1), ite_eq_right hdeg, ite_eq_right (fun h ↦ hdeg h.1),
      smul_zero, sub_zero]

private lemma filter_sum_paramTerm_eq (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ)
    (P : (Fin ℓ →₀ ℕ) → Prop) [DecidablePred P] (θ : (Fin ℓ →₀ ℕ) → Fin n → K)
    (v : paramFieldLieSubalgebra (F := K) Ltilde)
    (hv : ∀ j d κ, MvPowerSeries.coeff κ (Dynamics.FormalVectorField.coeff j d v.1) =
      if κ.degree = s ∧ P κ then
        if (fun i : Fin n ↦ (d i : ℤ)) = shiftExp j (paramExpMap Ltilde κ) then θ κ j else 0
      else 0) :
    v.1 = ∑ μ ∈ (Finsupp.finite_of_degree_le (σ := Fin ℓ) s).toFinset.filter
        (fun μ ↦ μ.degree = s ∧ P μ), paramTerm Ltilde μ (θ μ) := by
  classical
  refine Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext fun κ ↦ ?_
  rw [hv j d κ, Dynamics.FormalVectorField.coeff_sum, map_sum]; by_cases hκ : κ.degree = s ∧ P κ
  · have hmem : κ ∈ (Finsupp.finite_of_degree_le (σ := Fin ℓ) s).toFinset.filter
        (fun μ ↦ μ.degree = s ∧ P μ) := Finset.mem_filter.mpr
      ⟨(Finsupp.finite_of_degree_le (σ := Fin ℓ) s).mem_toFinset.mpr (le_of_eq hκ.1), hκ⟩
    rw [ite_eq_left hκ, Finset.sum_eq_single κ (fun μ _ hμκ ↦ by
        rw [coeff_coeff_paramTerm, ite_eq_right fun h ↦ hμκ h.2.2.symm])
      (fun hn ↦ absurd hmem hn), coeff_coeff_paramTerm]
    split_ifs with h1 h2 h2
    · rfl
    · have hnn := shiftExp_nonneg_of_eq (congrFun h1)
      exact absurd ⟨hnn, (shiftNatExp_eq_iff hnn d).mpr (congrFun h1), rfl⟩ h2
    · exfalso; apply h1; rw [h2.2.1]; exact funext (natCast_shiftNatExp_eq h2.1)
    · rfl
  · rw [ite_eq_right hκ]; symm; refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hne : κ ≠ μ := fun h ↦ hκ (h ▸ (Finset.mem_filter.mp hμ).2)
    rw [coeff_coeff_paramTerm, ite_eq_right fun h ↦ hne h.2.2]

/-- Explicit finite-sum representation of `homolStepGen` (`h_s`). -/
theorem homolStepGen_eq_sum_paramTerm [DecidableEq K] (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (s : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    (homolStepGen Ltilde lam s a).1 =
      ∑ μ ∈ (Finsupp.finite_of_degree_le (σ := Fin ℓ) s).toFinset.filter
          (fun μ ↦ μ.degree = s ∧ ¬ IsParamResonant Ltilde lam μ),
        paramTerm Ltilde μ
          ((∑ i : Fin n, (paramExpMap Ltilde μ i : K) * lam i)⁻¹ • paramVecCoeff Ltilde a.1 μ) :=
  filter_sum_paramTerm_eq Ltilde s (fun μ ↦ ¬ IsParamResonant Ltilde lam μ) _ _ fun j d κ ↦ by
    classical
    rw [coeff_coeff_homolStepGen, coeff_eq_paramVecCoeff a.2]
    split_ifs <;> simp_all [Pi.smul_apply, smul_eq_mul]

/-- Explicit finite-sum representation of `homolStepRes` (`g_s`). -/
theorem homolStepRes_eq_sum_paramTerm [DecidableEq K] (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (s : ℕ) (a : paramFieldLieSubalgebra (F := K) Ltilde) :
    (homolStepRes Ltilde lam s a).1 =
      ∑ μ ∈ (Finsupp.finite_of_degree_le (σ := Fin ℓ) s).toFinset.filter
          (fun μ ↦ μ.degree = s ∧ IsParamResonant Ltilde lam μ),
        paramTerm Ltilde μ (paramVecCoeff Ltilde a.1 μ) :=
  filter_sum_paramTerm_eq Ltilde s (fun μ ↦ IsParamResonant Ltilde lam μ) _ _ fun j d κ ↦ by
    classical
    rw [coeff_coeff_homolStepRes, coeff_eq_paramVecCoeff a.2]; split_ifs <;> rfl

/-- Direct-sum decomposition `im(\pounds^a_s) ⊔ ker(\pounds^a_s) = ⊤` on `levelSubmodule Ltilde s`
over a field `K`. -/
theorem poundsALevel_range_sup_ker (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ) :
    LinearMap.range (poundsALevel (F := K) Ltilde lam s) ⊔
      LinearMap.ker (poundsALevel (F := K) Ltilde lam s) = ⊤ := by
  rw [eq_top_iff]; intro ⟨v, hv⟩ _
  have hdecomp : (⟨v, hv⟩ : levelSubmodule (F := K) Ltilde s) =
      poundsALevel Ltilde lam s ⟨homolStepGen Ltilde lam s v,
        homolStepGen_mem_levelSubmodule Ltilde lam s v⟩ +
      ⟨homolStepRes Ltilde lam s v, homolStepRes_mem_levelSubmodule Ltilde lam s v⟩ :=
    Subtype.ext (by
      change v = poundsA Ltilde lam (homolStepGen Ltilde lam s v) + homolStepRes Ltilde lam s v
      rw [poundsA_homolStepGen, levelProj_eq_self_of_mem hv, sub_add_cancel])
  rw [hdecomp]; exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
    (LinearMap.mem_ker.mpr (Subtype.ext (poundsA_homolStepRes Ltilde lam s v)))

/-- Disjointness `im(\pounds^a_s) ⊓ ker(\pounds^a_s) = ⊥` on `levelSubmodule Ltilde s` over a
field `K`. -/
theorem poundsALevel_range_inf_ker (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ) :
    LinearMap.range (poundsALevel (F := K) Ltilde lam s) ⊓
      LinearMap.ker (poundsALevel (F := K) Ltilde lam s) = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨v, hv⟩ ⟨⟨⟨u, hu⟩, heq⟩, hker⟩; rw [Submodule.mem_bot]
  apply Subtype.ext; change v = 0
  have h1 : poundsA Ltilde lam u = v := congrArg Subtype.val heq
  have h2 : poundsA Ltilde lam v = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hker)
  apply Subtype.ext; refine ext_paramVecCoeff v.2 (memParamField_zero Ltilde) (funext fun μ ↦ ?_)
  rw [Submodule.coe_zero, paramVecCoeff_zero]; by_cases hres : IsParamResonant Ltilde lam μ
  · have := congrArg (fun w : paramFieldLieSubalgebra (F := K) Ltilde ↦
      paramVecCoeff Ltilde w.1 μ) h1
    rw [paramVecCoeff_poundsA, (isParamResonant_def Ltilde lam μ).mp hres, zero_smul] at this
    exact this.symm
  · have := congrArg (fun w : paramFieldLieSubalgebra (F := K) Ltilde ↦
      paramVecCoeff Ltilde w.1 μ) h2
    rw [paramVecCoeff_poundsA, Submodule.coe_zero, paramVecCoeff_zero] at this
    ext j; have hj := congrFun this j
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hj; exact hj.resolve_left hres

/-- Image of `levelSubmodule Ltilde s` under `poundsA Ltilde lam`. -/
def poundsAImSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ) :
    Submodule K (paramFieldLieSubalgebra (F := K) Ltilde) :=
  Submodule.map (poundsA Ltilde lam) (levelSubmodule Ltilde s)

/-- Kernel of `poundsA Ltilde lam` intersected with `levelSubmodule Ltilde s`. -/
def poundsAKerSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (lam : Fin n → K) (s : ℕ) :
    Submodule K (paramFieldLieSubalgebra (F := K) Ltilde) :=
  LinearMap.ker (poundsA Ltilde lam) ⊓ levelSubmodule Ltilde s

theorem poundsAImSubmodule_sup_poundsAKerSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (s : ℕ) :
    poundsAImSubmodule Ltilde lam s ⊔ poundsAKerSubmodule Ltilde lam s =
      levelSubmodule Ltilde s := by
  refine le_antisymm (sup_le (by rintro _ ⟨v, hv, rfl⟩; exact poundsA_mem_levelSubmodule _ _ hv)
      inf_le_right) fun v hv ↦ ?_
  have hdecomp : v = poundsA Ltilde lam (homolStepGen Ltilde lam s v) +
      homolStepRes Ltilde lam s v := by
    rw [poundsA_homolStepGen, levelProj_eq_self_of_mem hv, sub_add_cancel]
  rw [hdecomp]; exact Submodule.add_mem_sup
    ⟨homolStepGen Ltilde lam s v, homolStepGen_mem_levelSubmodule Ltilde lam s v, rfl⟩
    ⟨poundsA_homolStepRes Ltilde lam s v, homolStepRes_mem_levelSubmodule Ltilde lam s v⟩

theorem poundsAImSubmodule_inf_poundsAKerSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (lam : Fin n → K) (s : ℕ) :
    poundsAImSubmodule Ltilde lam s ⊓ poundsAKerSubmodule Ltilde lam s = ⊥ := by
  rw [eq_bot_iff]; rintro v ⟨⟨u, hu, heq⟩, hker⟩; rw [Submodule.mem_bot]
  have hmem : (⟨v, hker.2⟩ : levelSubmodule (F := K) Ltilde s) ∈
      LinearMap.range (poundsALevel (F := K) Ltilde lam s) ⊓
        LinearMap.ker (poundsALevel (F := K) Ltilde lam s) :=
    ⟨⟨⟨u, hu⟩, Subtype.ext heq⟩, LinearMap.mem_ker.mpr (Subtype.ext hker.1)⟩
  rw [poundsALevel_range_inf_ker, Submodule.mem_bot] at hmem; exact congrArg Subtype.val hmem

end FieldSplitting

end HomologicalOperator

/-! ### 4. Lie normalization theorem (`th_nf`) and inverse-substitution counterexample -/

section LieNormalization

variable {K : Type*} [Field K] [CharZero K] {ℓ n : ℕ}

omit [CharZero K] in
private lemma iterate_ad_coe (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (b f : paramFieldLieSubalgebra (F := K) Ltilde) (k : ℕ) :
    (((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde) b)^[k]) f).1 =
      ((LieAlgebra.ad (MvPowerSeries (Fin ℓ) K)
        (Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) K)) b.1)^[k]) f.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', LieAlgebra.ad_apply,
      LieAlgebra.ad_apply]; change ⁅b.1, _⁆ = _; rw [ih]

private lemma coeff_rat_smul_series (q : ℚ) (g : MvPowerSeries (Fin ℓ) K) (μ : Fin ℓ →₀ ℕ) :
    MvPowerSeries.coeff μ (q • g) = algebraMap ℚ K q * MvPowerSeries.coeff μ g := by
  have h1 : q • g = MvPowerSeries.C (algebraMap ℚ K q) * g := by
    rw [Algebra.smul_def (R := ℚ) (A := MvPowerSeries (Fin ℓ) K) q g,
      IsScalarTower.algebraMap_apply ℚ K (MvPowerSeries (Fin ℓ) K) q]; rfl
  rw [h1, MvPowerSeries.coeff_C_mul]

omit [CharZero K] in
private lemma coeff_coeff_base_smul {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (c : K)
    (v : paramFieldLieSubalgebra (F := K) Ltilde) (j : Fin n) (d : Fin n →₀ ℕ) (μ : Fin ℓ →₀ ℕ) :
    MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d (c • v).1) =
      c * MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d v.1) := by
  have hsm : (c • v).1 = c • v.1 := rfl
  rw [hsm, Dynamics.FormalVectorField.coeff_smul_of_tower, MvPowerSeries.coeff_smul]

/-- The Lie exponential `expAd b f` of elements `b, f ∈ M` (with `b ∈ F^2`) stays in `M`. -/
theorem expAd_memParamField {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (b f : paramFieldLieSubalgebra (F := K) Ltilde)
    (hb2 : b.1 ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin n)
      (MvPowerSeries (Fin ℓ) K) 2) :
    MemParamField Ltilde (Dynamics.FormalVectorField.expAd b.1 f.1 hb2) := by
  intro j d μ hμ; rw [Dynamics.FormalVectorField.coeff_expAd, map_sum] at hμ
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ; rw [coeff_rat_smul_series] at hk
  have hmem := (((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde) b)^[k]) f).2
  rw [iterate_ad_coe] at hmem; exact hmem j d μ (right_ne_zero_of_mul hk)

/-- Bundled Lie exponential series inside `paramFieldLieSubalgebra Ltilde`. -/
def expAdSub {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (b f : paramFieldLieSubalgebra (F := K) Ltilde)
    (hb2 : b.1 ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin n)
      (MvPowerSeries (Fin ℓ) K) 2) : paramFieldLieSubalgebra (F := K) Ltilde :=
  ⟨Dynamics.FormalVectorField.expAd b.1 f.1 hb2, expAd_memParamField b f hb2⟩

@[simp] theorem coe_expAdSub {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (b f : paramFieldLieSubalgebra (F := K) Ltilde)
    (hb2 : b.1 ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin n)
      (MvPowerSeries (Fin ℓ) K) 2) :
    (expAdSub b f hb2).1 = Dynamics.FormalVectorField.expAd b.1 f.1 hb2 := rfl

/-- The pullback along `exp(b)` of `f ∈ M` stays in `M`. -/
theorem pullback_expFlow_memParamField {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (b f : paramFieldLieSubalgebra (F := K) Ltilde)
    (hb2 : b.1 ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin n)
      (MvPowerSeries (Fin ℓ) K) 2) :
    MemParamField Ltilde
      (Dynamics.FormalVectorField.pullback (Dynamics.FormalVectorField.expFlow b.1 hb2) f.1) := by
  rw [Dynamics.FormalVectorField.pullback_expFlow_eq_expAd]; exact expAd_memParamField b f hb2

omit [CharZero K] in
private lemma sub_sum_levelProj_mem_levelGeSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (f : paramFieldLieSubalgebra (F := K) Ltilde) (r : ℕ) :
    f - ∑ k ∈ Finset.range (r + 1), levelProj Ltilde k f ∈ levelGeSubmodule Ltilde (r + 1) := by
  rw [mem_levelGeSubmodule_iff_levelProj]; intro t ht; rw [map_sub, map_sum, Finset.sum_eq_single t]
  · rw [levelProj_levelProj, ite_eq_left rfl, sub_self]
  · intro k _ hkt; rw [levelProj_levelProj, ite_eq_right hkt.symm]
  · intro hn; exact absurd (Finset.mem_range.mpr ht) hn

omit [CharZero K] in
private lemma iterate_ad_param_add (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (b u v : paramFieldLieSubalgebra (F := K) Ltilde) (i : ℕ) :
    ((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde) b)^[i]) (u + v) =
      ((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde) b)^[i]) u +
        ((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde) b)^[i]) v := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, map_add]

omit [CharZero K] in
private lemma iterate_ad_param_sum {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {ι : Type*}
    (b : paramFieldLieSubalgebra (F := K) Ltilde) (s : Finset ι)
    (g : ι → paramFieldLieSubalgebra (F := K) Ltilde) (i : ℕ) :
    ((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde) b)^[i]) (∑ k ∈ s, g k) =
      ∑ k ∈ s, ((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde) b)^[i]) (g k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    induction i with | zero => rfl | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, iterate_ad_param_add, ih]

omit [CharZero K] in
/-- A filtered sum over `Finset.range (N + 1)` keeping `i * s + k = r` collapses to `g i0`
whenever `i0 ≤ N` is its unique solution. -/
theorem sum_range_mul_add_eq {M : Type*} [AddCommMonoid M] {N s k r i0 : ℕ}
    (hi0 : i0 ≤ N) (huniq : ∀ i, i * s + k = r ↔ i = i0) (g : ℕ → M) :
    (∑ i ∈ Finset.range (N + 1), if i * s + k = r then g i else 0) = g i0 := by
  rw [Finset.sum_eq_single i0]
  · exact ite_eq_left ((huniq i0).mpr rfl)
  · intro i _ hi; exact ite_eq_right (fun h ↦ hi ((huniq i).mp h))
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi0)) hn

omit [CharZero K] in
private lemma sum_range_mul_add_eq_zero {M : Type*} [AddCommMonoid M] (N s k r : ℕ)
    (hnone : ∀ i, i * s + k ≠ r) (g : ℕ → M) :
    (∑ i ∈ Finset.range (N + 1), if i * s + k = r then g i else 0) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ ite_eq_right (hnone i)

/-- Exact level-`r` projection of `expAd b f` when `b ∈ levelSubmodule Ltilde s` (`1 ≤ s`). -/
theorem levelProj_expAdSub (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) {s : ℕ} (hs : 1 ≤ s)
    (b f : paramFieldLieSubalgebra (F := K) Ltilde)
    (hb2 : b.1 ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin n)
      (MvPowerSeries (Fin ℓ) K) 2)
    (hbs : b ∈ levelSubmodule Ltilde s) (r : ℕ) :
    levelProj Ltilde r (expAdSub b f hb2) =
      ∑ k ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1), if i * s + k = r then
        (algebraMap ℚ K (i.factorial : ℚ)⁻¹) •
          (((LieAlgebra.ad K (paramFieldLieSubalgebra (F := K) Ltilde) b)^[i])
            (levelProj Ltilde k f)) else 0 := by
  apply Subtype.ext; refine Dynamics.FormalVectorField.ext_coeff fun j d ↦ MvPowerSeries.ext
    fun μ ↦ ?_
  rw [coeff_levelProj, coe_expAdSub, coe_finset_sum_paramField,
    Dynamics.FormalVectorField.coeff_sum, map_sum]
  by_cases hμr : μ.degree = r
  · rw [ite_eq_left hμr]; set N := max d.degree r
    rw [Dynamics.FormalVectorField.coeff_expAd_eq_sum_of_le b.1 f.1 hb2 j
        (N := N) (le_max_left _ _), map_sum]
    set fLo := ∑ k ∈ Finset.range (r + 1), levelProj Ltilde k f; set fHi := f - fLo
    have hkillHi : ∀ i : ℕ, MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d
        (((LieAlgebra.ad K _ b)^[i]) fHi).1) = 0 := fun i ↦ by
      have hmem := iterate_ad_mem_levelGeSubmodule (levelSubmodule_le_levelGeSubmodule Ltilde s hbs)
        (sub_sum_levelProj_mem_levelGeSubmodule Ltilde f r) i
      by_contra hc; have := hmem j d μ hc; omega
    have hterm_i : ∀ i : ℕ, MvPowerSeries.coeff μ ((i.factorial : ℚ)⁻¹ •
        Dynamics.FormalVectorField.coeff j d
          ((LieAlgebra.ad (MvPowerSeries (Fin ℓ) K) _ b.1)^[i] f.1)) =
        ∑ k ∈ Finset.range (r + 1), if i * s + k = r then
          algebraMap ℚ K (i.factorial : ℚ)⁻¹ * MvPowerSeries.coeff μ
            (Dynamics.FormalVectorField.coeff j d
              (((LieAlgebra.ad K _ b)^[i]) (levelProj Ltilde k f)).1) else 0 := fun i ↦ by
      rw [coeff_rat_smul_series, ← iterate_ad_coe]
      have hlin : (((LieAlgebra.ad K _ b)^[i]) f).1 =
          ∑ k ∈ Finset.range (r + 1), (((LieAlgebra.ad K _ b)^[i]) (levelProj Ltilde k f)).1 +
          (((LieAlgebra.ad K _ b)^[i]) fHi).1 := by
        calc (((LieAlgebra.ad K _ b)^[i]) f).1
            = (((LieAlgebra.ad K _ b)^[i]) (fLo + fHi)).1 := by rw [add_sub_cancel]
          _ = (((LieAlgebra.ad K _ b)^[i]) fLo).1 + (((LieAlgebra.ad K _ b)^[i]) fHi).1 := by
              rw [iterate_ad_param_add]; rfl
          _ = _ := by simp only [fLo, iterate_ad_param_sum]; rw [coe_finset_sum_paramField]
      rw [hlin, Dynamics.FormalVectorField.coeff_add, map_add, hkillHi i, add_zero,
        Dynamics.FormalVectorField.coeff_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases heq : i * s + k = r
      · rw [ite_eq_left heq]
      · rw [ite_eq_right heq]
        have hmem := iterate_ad_mem_levelSubmodule hbs (levelProj_mem_levelSubmodule Ltilde k f) i
        have h0 : MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d
            (((LieAlgebra.ad K _ b)^[i]) (levelProj Ltilde k f)).1) = 0 := by
          by_contra hc; exact heq ((hmem j d μ hc).symm.trans hμr)
        rw [h0, mul_zero]
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm_i i),
      ← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ N + 1)) (fun i _ hi ↦ by
        rw [Finset.mem_range, not_lt] at hi; refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hmul : r + 1 ≤ i * s := by nlinarith
        exact ite_eq_right (by omega)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coe_finset_sum_paramField, Dynamics.FormalVectorField.coeff_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> [rw [coeff_coeff_base_smul];
      rw [Submodule.coe_zero, Dynamics.FormalVectorField.coeff_zero, map_zero]]
  · rw [ite_eq_right hμr]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [coe_finset_sum_paramField, Dynamics.FormalVectorField.coeff_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; split_ifs with heq
    · have hmem : (algebraMap ℚ K (i.factorial : ℚ)⁻¹ • ((LieAlgebra.ad K _ b)^[i])
          (levelProj Ltilde k f)) ∈ levelSubmodule Ltilde r := by
        rw [← heq]; exact (levelSubmodule Ltilde _).smul_mem _
          (iterate_ad_mem_levelSubmodule hbs (levelProj_mem_levelSubmodule Ltilde k f) i)
      by_contra hc; exact hμr (hmem j d μ hc)
    · rw [Submodule.coe_zero, Dynamics.FormalVectorField.coeff_zero, map_zero]

/-- For `b ∈ levelSubmodule Ltilde s` (`1 ≤ s`) and `r < s`, `expAd b f` agrees with `f` at
level `r`. -/
theorem levelProj_expAdSub_of_lt (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) {s : ℕ} (hs : 1 ≤ s)
    (b f : paramFieldLieSubalgebra (F := K) Ltilde)
    (hb2 : b.1 ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin n)
      (MvPowerSeries (Fin ℓ) K) 2)
    (hbs : b ∈ levelSubmodule Ltilde s) {r : ℕ} (hrs : r < s) :
    levelProj Ltilde r (expAdSub b f hb2) = levelProj Ltilde r f := by
  rw [levelProj_expAdSub Ltilde hs b f hb2 hbs r, Finset.sum_eq_single r]
  · rw [sum_range_mul_add_eq (Nat.zero_le r) (fun i ↦ ⟨fun h ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi; · rfl
      · have := Nat.le_mul_of_pos_left s hi; omega, fun h ↦ by subst h; simp⟩)]; simp
  · intro k hk hkr; rw [Finset.mem_range] at hk
    exact sum_range_mul_add_eq_zero r s k r (fun i ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi; · omega
      · have := Nat.le_mul_of_pos_left s hi; omega) _
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hn

/-- For `b ∈ levelSubmodule Ltilde s` (`1 ≤ s`), the level-`s` projection of `expAd b f` is
`levelProj s f + ⁅b, levelProj 0 f⁆`. -/
theorem levelProj_expAdSub_self (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) {s : ℕ} (hs : 1 ≤ s)
    (b f : paramFieldLieSubalgebra (F := K) Ltilde)
    (hb2 : b.1 ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin n)
      (MvPowerSeries (Fin ℓ) K) 2)
    (hbs : b ∈ levelSubmodule Ltilde s) :
    levelProj Ltilde s (expAdSub b f hb2) = levelProj Ltilde s f + ⁅b, levelProj Ltilde 0 f⁆ := by
  rw [levelProj_expAdSub Ltilde hs b f hb2 hbs s, Finset.sum_range_succ',
    sum_range_mul_add_eq hs (fun i ↦ ⟨fun h ↦ by
      rcases lt_trichotomy i 1 with hi0 | rfl | hi2
      · obtain rfl : i = 0 := by omega
        simp at h; omega
      · rfl
      · have := Nat.mul_le_mul_right s hi2; omega, fun h ↦ by subst h; simp⟩),
    Finset.sum_eq_single (s - 1)]
  · rw [Nat.sub_add_cancel hs, sum_range_mul_add_eq (Nat.zero_le s) (fun i ↦ ⟨fun h ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi; · rfl
      · have := Nat.le_mul_of_pos_left s hi; omega, fun h ↦ by subst h; simp⟩)]
    simp [LieAlgebra.ad_apply]
  · intro k hk hks; rw [Finset.mem_range] at hk
    exact sum_range_mul_add_eq_zero s s (k + 1) s (fun i ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi; · omega
      · have := Nat.le_mul_of_pos_left s hi; omega) _
  · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn

/-- Level-`s` Lie normalization theorem: if `a ∈ M` has `levelProj 0 a = diagLinear (C ∘ lam)`
and is in normal form up to level `s - 1` (`1 ≤ s`), and all row sums of `Ltilde` are at least `1`,
then `pullback (expFlow h_s) a` lies in `M`, preserves levels `< s`, transforms level `s` to
`g_s`, and is in normal form up to level `s`. -/
theorem th_nf (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (hsum : ∀ q : Fin ℓ, 1 ≤ ∑ j : Fin n, Ltilde q j) (lam : Fin n → K) {s : ℕ} (hs : 1 ≤ s)
    (a : paramFieldLieSubalgebra (F := K) Ltilde)
    (ha0 : levelProj Ltilde 0 a =
      ⟨Dynamics.FormalVectorField.diagLinear (R := MvPowerSeries (Fin ℓ) K)
        (MvPowerSeries.C ∘ lam), memParamField_diagLinear Ltilde lam⟩)
    (hnf : IsLevelNormalFormUpTo Ltilde lam (s - 1) a) :
    let h_s := homolStepGen Ltilde lam s a
    let hb2 : h_s.1 ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin n)
        (MvPowerSeries (Fin ℓ) K) 2 :=
      Dynamics.FormalVectorField.vanishingSubmodule_antitone (by omega : 2 ≤ s + 1)
        (mem_vanishingSubmodule_succ_of_mem_levelGeSubmodule hsum
          (levelSubmodule_le_levelGeSubmodule Ltilde s (homolStepGen_mem_levelSubmodule _ _ _ _)))
    let a' : paramFieldLieSubalgebra (F := K) Ltilde :=
      ⟨Dynamics.FormalVectorField.pullback (Dynamics.FormalVectorField.expFlow h_s.1 hb2) a.1,
        pullback_expFlow_memParamField h_s a hb2⟩
    (∀ r < s, levelProj Ltilde r a' = levelProj Ltilde r a) ∧
      levelProj Ltilde s a' = homolStepRes Ltilde lam s a ∧
      IsLevelNormalFormUpTo Ltilde lam s a' := by
  intro h_s hb2 a'
  have ha'_eq : a' = expAdSub h_s a hb2 :=
    Subtype.ext (Dynamics.FormalVectorField.pullback_expFlow_eq_expAd h_s.1 a.1 hb2)
  have hlt : ∀ r < s, levelProj Ltilde r a' = levelProj Ltilde r a := fun r hr ↦ ha'_eq ▸
    levelProj_expAdSub_of_lt Ltilde hs h_s a hb2 (homolStepGen_mem_levelSubmodule _ _ _ _) hr
  have hs_eq : levelProj Ltilde s a' = homolStepRes Ltilde lam s a := by
    have hlie : ⁅h_s, levelProj Ltilde 0 a⁆ = -poundsA Ltilde lam h_s := by
      rw [ha0, ← lie_skew]; rfl
    rw [ha'_eq, levelProj_expAdSub_self Ltilde hs h_s a hb2
      (homolStepGen_mem_levelSubmodule Ltilde lam s a), hlie, poundsA_homolStepGen]; abel
  refine ⟨hlt, hs_eq, fun μ h1 hμs hnr ↦ ?_⟩; by_cases hμeq : μ.degree = s
  · have hc := congrArg (fun w : paramFieldLieSubalgebra (F := K) Ltilde ↦
        paramVecCoeff Ltilde w.1 μ) hs_eq
    rwa [paramVecCoeff_levelProj, ite_eq_left hμeq, paramVecCoeff_homolStepRes,
      ite_eq_right (fun h ↦ hnr h.2)] at hc
  · have hc := congrArg (fun w : paramFieldLieSubalgebra (F := K) Ltilde ↦
        paramVecCoeff Ltilde w.1 μ) (hlt μ.degree (lt_of_le_of_ne hμs hμeq))
    rw [paramVecCoeff_levelProj, paramVecCoeff_levelProj, ite_eq_left rfl,
      ite_eq_left rfl] at hc; rw [hc]; exact hnf μ h1 (by omega) hnr

/-- Explicit counterexample showing why the substitution direction `y = \exp(h_s)(x)`
(`pullback (expFlow (-h_s))`) doubles nonresonant level-`s` terms from `1` to `2` on
`n = 1, ℓ = 1, Ltilde = ![![1]], lam = ![1]`. -/
theorem errata_forward_subst_counterexample :
    let eqIdx : Fin 1 → Fin 1 := ![0]
    let Ltilde : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of ![![1]]
    let lam : Fin 1 → ℚ := ![1]
    have hL : IsParamExponents eqIdx Ltilde :=
      ⟨fun q j hne ↦ by fin_cases q; fin_cases j; simp_all [eqIdx],
       fun q ↦ by fin_cases q; decide, fun q ↦ by fin_cases q; decide⟩
    have hsum : ∀ q : Fin 1, 1 ≤ ∑ j : Fin 1, Ltilde q j := fun q ↦ by fin_cases q; decide
    let a := paramSystemVectorField (F := ℚ) eqIdx Ltilde hL lam
    let h1 := homolStepGen Ltilde lam 1 a
    have hb2 : h1.1 ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin 1)
        (MvPowerSeries (Fin 1) ℚ) 2 :=
      mem_vanishingSubmodule_succ_of_mem_levelGeSubmodule hsum
        (levelSubmodule_le_levelGeSubmodule Ltilde 1 (homolStepGen_mem_levelSubmodule _ _ _ _))
    have hnb2 : (-h1).1 ∈ Dynamics.FormalVectorField.vanishingSubmodule (Fin 1)
        (MvPowerSeries (Fin 1) ℚ) 2 := neg_mem hb2
    let μ : Fin 1 →₀ ℕ := Finsupp.single 0 1
    let a_wrong : paramFieldLieSubalgebra (F := ℚ) Ltilde :=
      ⟨Dynamics.FormalVectorField.pullback (Dynamics.FormalVectorField.expFlow (-h1).1 hnb2) a.1,
        pullback_expFlow_memParamField (-h1) a hnb2⟩
    let a_right : paramFieldLieSubalgebra (F := ℚ) Ltilde :=
      ⟨Dynamics.FormalVectorField.pullback (Dynamics.FormalVectorField.expFlow h1.1 hb2) a.1,
        pullback_expFlow_memParamField h1 a hb2⟩
    paramVecCoeff Ltilde a.1 μ 0 = 1 ∧ paramVecCoeff Ltilde a_wrong.1 μ 0 = 2 ∧
      ¬ IsLevelNormalFormUpTo Ltilde lam 1 a_wrong ∧ paramVecCoeff Ltilde a_right.1 μ 0 = 0 ∧
      IsLevelNormalFormUpTo Ltilde lam 1 a_right := by
  intro eqIdx Ltilde lam hL hsum a h1 hb2 hnb2 μ a_wrong a_right
  have hres : ¬ IsParamResonant Ltilde lam μ := by
    rw [isParamResonant_def]; simp [Ltilde, lam, μ, paramExpMap_apply]
  have ha1 : paramVecCoeff Ltilde a.1 μ 0 = 1 := by
    have hlp := congrArg (fun w : Dynamics.FormalVectorField (Fin 1) (MvPowerSeries (Fin 1) ℚ) ↦
        paramVecCoeff Ltilde w μ 0) (levelProj_one_paramSystemVectorField eqIdx Ltilde hL lam)
    change paramVecCoeff Ltilde (levelProj Ltilde 1 a).1 μ 0 = _ at hlp
    rw [paramVecCoeff_levelProj, ite_eq_left (by simp [μ])] at hlp
    rw [hlp, Finset.univ_unique]; simp only [Fin.default_eq_zero, Finset.sum_singleton]
    rw [paramVecCoeff_paramTerm]
    · simp [eqIdx, μ]
    · exact paramExpMap_single_mem_admissibleTargetSet hL 0
    · intro i hi; exfalso; fin_cases i; simp [Ltilde, paramExpMap_apply] at hi
  have hwrong_eq :
      levelProj Ltilde 1 a_wrong = levelProj Ltilde 1 a + ⁅-h1, levelProj Ltilde 0 a⁆ :=
    (show a_wrong = expAdSub (-h1) a hnb2 from Subtype.ext
      (Dynamics.FormalVectorField.pullback_expFlow_eq_expAd (-h1).1 a.1 hnb2)) ▸
      levelProj_expAdSub_self Ltilde le_rfl (-h1) a hnb2
        (neg_mem (homolStepGen_mem_levelSubmodule Ltilde lam 1 a))
  have hlie_wrong : ⁅-h1, levelProj Ltilde 0 a⁆ = poundsA Ltilde lam h1 := by
    rw [levelProj_zero_paramSystemVectorField, neg_lie, ← lie_skew, neg_neg]; rfl
  have hwrong_coeff : paramVecCoeff Ltilde a_wrong.1 μ 0 = 2 := by
    have hc := congrArg (fun w : paramFieldLieSubalgebra (F := ℚ) Ltilde ↦
        paramVecCoeff Ltilde w.1 μ 0) hwrong_eq
    rw [paramVecCoeff_levelProj, ite_eq_left (by simp [μ]), hlie_wrong, poundsA_homolStepGen] at hc
    change _ = paramVecCoeff Ltilde
      (levelProj Ltilde 1 a + (levelProj Ltilde 1 a - homolStepRes Ltilde lam 1 a)).1 μ 0 at hc
    rw [hc, Submodule.coe_add, paramVecCoeff_add, Submodule.coe_sub, paramVecCoeff_sub,
      Pi.add_apply, Pi.sub_apply, paramVecCoeff_levelProj, paramVecCoeff_homolStepRes,
      ite_eq_left (by simp [μ]), ite_eq_right (fun h ↦ hres h.2), Pi.zero_apply, sub_zero, ha1]
    norm_num
  have hnotnf : ¬ IsLevelNormalFormUpTo Ltilde lam 1 a_wrong := fun hnf ↦ by
    have h0 := congrFun (hnf μ (by simp [μ]) (by simp [μ]) hres) 0
    rw [hwrong_coeff, Pi.zero_apply] at h0; norm_num at h0
  have hth := th_nf Ltilde hsum lam le_rfl a
    (levelProj_zero_paramSystemVectorField eqIdx Ltilde hL lam) (isLevelNormalFormUpTo_zero _ _ _)
  exact ⟨ha1, hwrong_coeff, hnotnf,
    congrFun (hth.2.2 μ (by simp [μ]) (by simp [μ]) hres) 0, hth.2.2⟩

end LieNormalization

end Papers.arxiv_2305_01739
