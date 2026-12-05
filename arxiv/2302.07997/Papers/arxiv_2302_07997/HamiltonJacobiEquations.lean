module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, Victor Alberto
   Zavala-Perez, "Analysis of linearized Weyl gravity via the Hamilton-Jacobi method",
   arXiv:2302.07997 (v1), https://arxiv.org/abs/2302.07997. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07997/README.md.
-/

public import Papers.arxiv_2302_07997.FrobeniusInvolution

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Fundamental Differential, Characteristic Equations, and Specializations (`eq32a`–`eq60`)

This module formalizes the Hamilton-Jacobi Hamiltonian constraint `ℋ = ℋ_c + π` (`eq19`), the
Stage-1 fundamental differential (`eq32a`) reproducing Frobenius integrability (`eq33`–`eq35`), the
full involutive fundamental differential (`eq40`), all ten Hamilton-Jacobi characteristic equations
(`eq41`–`eq51`), constraint preservation along the flow, and the pure-time (`eq52`–`eq56`) and
pure-gauge (`eq57`–`eq60`) specializations, together with explicit off-shell counterexamples for
the secondary-constraint terms omitted in `eq37`, `eq38`, `eq44`, `eq47`–`eq49`, and `eq54`.

## Main declarations

- `Papers.arxiv_2302_07997.hjHamiltonianConstraint`: Hamilton-Jacobi constraint `ℋ_c + π`
  (`eq19`).
- `Papers.arxiv_2302_07997.stage1GeneratorGrad`, `stage1FundamentalDiff`: Stage-1 fundamental
  differential (`eq32a`) and `stage1FundamentalDiff_omega0`/`_omega1`/`_omega2` (`eq33`–`eq35`).
- `Papers.arxiv_2302_07997.hjGeneratorGrad`, `fundamentalDiff`, `fundamentalDiff_eq_sum`: full
  fundamental differential (`eq40`).
- `Papers.arxiv_2302_07997.fundamentalDiff_h`–`fundamentalDiff_piK`: all 10 characteristic
  equations (`eq41`–`eq51`), including exact off-shell and on-shell forms.
- `Papers.arxiv_2302_07997.fundamentalDiff_firstClass_eq_zero`, `fundamentalDiff_hamC_eq_zero`:
  preservation of all constraints and `H_c` on `isFirstClassSurface`.
- `Papers.arxiv_2302_07997.fundamentalDiff_pureTime_h`–`fundamentalDiff_pureTime_piK`
  (`eq52`–`eq56`) and `fundamentalDiff_pureGauge_h`–`fundamentalDiff_pureGauge_K` (`eq57`–`eq60`).
- `Papers.arxiv_2302_07997.diracBracket_omega6_hamC_erratum_counterexample`,
  `diracBracket_omega7_hamC_erratum_counterexample`, `fundamentalDiff_lam_erratum_counterexample`,
  `fundamentalDiff_piH00_erratum_counterexample`, `fundamentalDiff_piH0_erratum_counterexample`,
  `fundamentalDiff_piH_erratum_counterexample`: off-shell primary-surface counterexamples.

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 2 (lines 101–215):
- `\label{eq19}` (`ℋ`): `hjHamiltonianConstraint`.
- `\label{eq32a}`–`\label{eq35}`: `stage1FundamentalDiff`,
  `stage1FundamentalDiff_omega0`–`stage1FundamentalDiff_omega2`.
- `\label{eq37}`–`\label{eq38}`: `diracBracket_omega6_hamC_erratum_counterexample`,
  `diracBracket_omega7_hamC_erratum_counterexample`.
- `\label{eq40}`–`\label{eq51}`: `fundamentalDiff`, `fundamentalDiff_eq_sum`,
  `fundamentalDiff_h`–`fundamentalDiff_piK`.
- `\label{eq52}`–`\label{eq60}`: `fundamentalDiff_pureTime_h`–`fundamentalDiff_pureTime_piK`,
  `fundamentalDiff_pureGauge_h`–`fundamentalDiff_pureGauge_K`.

## Formalization Notes

- `\label{eq37}` prints `(1/2) ∇² Ω_{(0)} + (1/2) Ω_{(6)} = 0` rather than
  `(1/2)(∇² Ω_{(0)} + Ω_{(7)})`, and `\label{eq38}` prints `+2 ∂_i Ω_{(7)}^{0i} = 0` rather than
  `-2 ∂_i Ω_{(8)}^{0i}`; counterexamples on the primary constraint surface are proved below.
- Off-shell, `\label{eq44}` includes `+ δ_{ij} Ω_{(7)} dt`, `\label{eq47}` equals
  `(1/2) Ω_{(7)} dt`, `\label{eq48}` equals `2 Ω_{(8)}^{0i} dt`, and `\label{eq49}`/`\label{eq54}`
  include `+ (1/2) δ_{ij} Ω_{(7)} dt`; the printed forms hold on `isFirstClassSurface`.
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open MeasureTheory SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. Hamilton-Jacobi Constraint (`eq19`) and Stage-1 Differential (`eq32a`–`eq35`) -/

/-- Hamilton-Jacobi Hamiltonian constraint functional `ℋ = ℋ_c + π` (`eq19`), where `π = ∂_0 S`
is the temporal Hamilton-Jacobi momentum conjugate to `t`. -/
def hjHamiltonianConstraint (z : PhaseSpace) (pi0 : ℝ) : ℝ :=
  canonicalHamVal z + pi0

lemma hjHamiltonianConstraint_def (z : PhaseSpace) (pi0 : ℝ) :
    hjHamiltonianConstraint z pi0 = canonicalHamVal z + pi0 := by rfl

@[simp]
theorem hjHamiltonianConstraint_eq_zero_iff (z : PhaseSpace) (pi0 : ℝ) :
    hjHamiltonianConstraint z pi0 = 0 ↔ pi0 = -canonicalHamVal z := by
  rw [hjHamiltonianConstraint_def]
  constructor <;> intro h <;> linarith

/-- Variational gradient of the Stage-1 Hamilton-Jacobi generator (`eq32a`) over `(t, ξ^{(0)},
ξ^{(1)}, ξ^{(2)})`. -/
def stage1GeneratorGrad (z : PhaseSpace) (dt : ℝ) (dξ0 dξ1 : 𝓢(Space3, ℝ))
    (dξ2 : Fin 3 → 𝓢(Space3, ℝ)) : PhaseSpace :=
  dt • gradHamC z + gradOmega0 dξ0 + gradOmega1 dξ1 + ∑ i : Fin 3, gradOmega2 i (dξ2 i)

lemma stage1GeneratorGrad_def (z : PhaseSpace) (dt : ℝ) (dξ0 dξ1 : 𝓢(Space3, ℝ))
    (dξ2 : Fin 3 → 𝓢(Space3, ℝ)) :
    stage1GeneratorGrad z dt dξ0 dξ1 dξ2 =
      dt • gradHamC z + gradOmega0 dξ0 + gradOmega1 dξ1 +
        ∑ i : Fin 3, gradOmega2 i (dξ2 i) := by rfl

/-- Stage-1 fundamental differential `dF` (`eq32a`) using the primary involutive constraints
`(Ω_{(0)}, Ω_{(1)}, Ω_{(2)}^{0i})`. -/
def stage1FundamentalDiff (gF z : PhaseSpace) (dt : ℝ) (dξ0 dξ1 : 𝓢(Space3, ℝ))
    (dξ2 : Fin 3 → 𝓢(Space3, ℝ)) : ℝ :=
  diracBracketGrad gF (stage1GeneratorGrad z dt dξ0 dξ1 dξ2)

lemma stage1FundamentalDiff_def (gF z : PhaseSpace) (dt : ℝ) (dξ0 dξ1 : 𝓢(Space3, ℝ))
    (dξ2 : Fin 3 → 𝓢(Space3, ℝ)) :
    stage1FundamentalDiff gF z dt dξ0 dξ1 dξ2 =
      diracBracketGrad gF (stage1GeneratorGrad z dt dξ0 dξ1 dξ2) := by rfl

private lemma diracBracketGrad_sum_right {ι : Type*} (s : Finset ι) (gF : PhaseSpace)
    (G : ι → PhaseSpace) :
    diracBracketGrad gF (∑ i ∈ s, G i) = ∑ i ∈ s, diracBracketGrad gF (G i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [Finset.sum_cons, diracBracketGrad_add_right, ih]

private lemma sum_prod_fst {ι : Type*} (s : Finset ι) (f : ι → PhaseSpace) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih => simp [Finset.sum_cons, ih]

private lemma sum_prod_snd {ι : Type*} (s : Finset ι) (f : ι → PhaseSpace) :
    (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih => simp [Finset.sum_cons, ih]

private lemma sum_fieldConfig3_k {ι : Type*} (s : Finset ι) (f : ι → FieldConfig3) :
    (∑ i ∈ s, f i).k = ∑ i ∈ s, (f i).k := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih => simp [Finset.sum_cons, ih]

private lemma sum_fieldConfig3_h {ι : Type*} (s : Finset ι) (f : ι → FieldConfig3) :
    (∑ i ∈ s, f i).h = ∑ i ∈ s, (f i).h := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih => simp [Finset.sum_cons, ih]

private lemma sum_fieldConfig3_h0 {ι : Type*} (s : Finset ι) (f : ι → FieldConfig3) :
    (∑ i ∈ s, f i).h0 = ∑ i ∈ s, (f i).h0 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih => simp [Finset.sum_cons, ih]

private lemma sum_fieldConfig3_h00 {ι : Type*} (s : Finset ι) (f : ι → FieldConfig3) :
    (∑ i ∈ s, f i).h00 = ∑ i ∈ s, (f i).h00 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih => simp [Finset.sum_cons, ih]

private lemma diracBracketGrad_pureMom_stage1 (gF z : PhaseSpace) (hg : gF.1 = 0)
    (dt : ℝ) (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ)) :
    stage1FundamentalDiff gF z dt dξ0 dξ1 dξ2 = dt * diracBracketGrad gF (gradHamC z) := by
  rw [stage1FundamentalDiff_def, stage1GeneratorGrad_def, diracBracketGrad_add_right,
    diracBracketGrad_add_right, diracBracketGrad_add_right, diracBracketGrad_smul_right,
    diracBracketGrad_sum_right]
  have h0 : diracBracketGrad gF (gradOmega0 dξ0) = 0 :=
    diracBracketGrad_eq_zero_of_pureMom hg (constraints_pureMom dξ0 0).1
  have h1 : diracBracketGrad gF (gradOmega1 dξ1) = 0 :=
    diracBracketGrad_eq_zero_of_pureMom hg (constraints_pureMom dξ1 0).2.1
  have h2 : ∀ i : Fin 3, diracBracketGrad gF (gradOmega2 i (dξ2 i)) = 0 := fun i ↦
    diracBracketGrad_eq_zero_of_pureMom hg (constraints_pureMom (dξ2 i) i).2.2.1
  rw [h0, h1]
  simp [h2]

/-- Stage-1 fundamental differential of `Ω_{(0)}[φ]` (`eq33`). -/
theorem stage1FundamentalDiff_omega0 (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ)) :
    stage1FundamentalDiff (gradOmega0 φ) z dt dξ0 dξ1 dξ2 =
      -2 * dt * l2Inner3 φ (omega6Field z) := by
  rw [diracBracketGrad_pureMom_stage1 _ z (constraints_pureMom φ 0).1, diracBracket_omega0_hamC]
  ring

/-- Stage-1 fundamental differential of `Ω_{(1)}[φ]` (`eq34`). -/
theorem stage1FundamentalDiff_omega1 (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ)) :
    stage1FundamentalDiff (gradOmega1 φ) z dt dξ0 dξ1 dξ2 =
      (1 / 2 : ℝ) * dt * l2Inner3 φ (omega7Field z) := by
  rw [diracBracketGrad_pureMom_stage1 _ z (constraints_pureMom φ 0).2.1, diracBracket_omega1_hamC]
  ring

/-- Stage-1 fundamental differential of `Ω_{(2)}^{0i}[φ]` (`eq35`). -/
theorem stage1FundamentalDiff_omega2 (i : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ)) :
    stage1FundamentalDiff (gradOmega2 i φ) z dt dξ0 dξ1 dξ2 =
      2 * dt * l2Inner3 φ (omega8Field z i) := by
  rw [diracBracketGrad_pureMom_stage1 _ z (constraints_pureMom φ i).2.2.1,
    diracBracket_omega2_hamC]
  ring

/-! ### 2. Full Fundamental Differential (`eq40`) and Characteristic Equations (`eq41`–`eq51`) -/

/-- Variational gradient of the complete involutive Hamilton-Jacobi generator (`eq40`) over time
`t` and the six involutive parameter fields `(ξ^{(0)}, ξ^{(1)}, ξ^{(2)}, ξ^{(6)}, ξ^{(7)},
ξ^{(8)})`. -/
def hjGeneratorGrad (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) : PhaseSpace :=
  dt • gradHamC z + gradOmega0 dξ0 + gradOmega1 dξ1 + (∑ i : Fin 3, gradOmega2 i (dξ2 i)) +
    gradOmega6 dξ6 + gradOmega7 dξ7 + (∑ i : Fin 3, gradOmega8 i (dξ8 i))

lemma hjGeneratorGrad_def (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    hjGeneratorGrad z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      dt • gradHamC z + gradOmega0 dξ0 + gradOmega1 dξ1 +
        (∑ i : Fin 3, gradOmega2 i (dξ2 i)) + gradOmega6 dξ6 + gradOmega7 dξ7 +
        (∑ i : Fin 3, gradOmega8 i (dξ8 i)) := by rfl

/-- Full Hamilton-Jacobi fundamental differential `dF` (`eq40`). -/
def fundamentalDiff (gF z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) : ℝ :=
  diracBracketGrad gF (hjGeneratorGrad z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8)

lemma fundamentalDiff_def (gF z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff gF z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      diracBracketGrad gF (hjGeneratorGrad z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8) := by rfl

/-- Linear expansion of `fundamentalDiff` (`eq40`). -/
theorem fundamentalDiff_eq_sum (gF z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff gF z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      dt * diracBracketGrad gF (gradHamC z) +
        diracBracketGrad gF (gradOmega0 dξ0) +
        diracBracketGrad gF (gradOmega1 dξ1) +
        (∑ i : Fin 3, diracBracketGrad gF (gradOmega2 i (dξ2 i))) +
        diracBracketGrad gF (gradOmega6 dξ6) +
        diracBracketGrad gF (gradOmega7 dξ7) +
        (∑ i : Fin 3, diracBracketGrad gF (gradOmega8 i (dξ8 i))) := by
  rw [fundamentalDiff_def, hjGeneratorGrad_def]
  simp only [diracBracketGrad_add_right, diracBracketGrad_smul_right, diracBracketGrad_sum_right]

private lemma hjGeneratorGrad_fst (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    (hjGeneratorGrad z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8).1 = dt • (gradHamC z).1 := by
  rw [hjGeneratorGrad_def]
  simp only [Prod.fst_add, sum_prod_fst,
    (constraints_pureMom dξ0 0).1, (constraints_pureMom dξ1 0).2.1,
    (constraints_pureMom dξ6 0).2.2.2.1, (constraints_pureMom dξ7 0).2.2.2.2.1]
  have h2 : (∑ i : Fin 3, (gradOmega2 i (dξ2 i)).1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (constraints_pureMom (dξ2 i) i).2.2.1
  have h8 : (∑ i : Fin 3, (gradOmega8 i (dξ8 i)).1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (constraints_pureMom (dξ8 i) i).2.2.2.2.2
  rw [h2, h8]
  abel

private lemma hjGeneratorGrad_snd_k (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    (hjGeneratorGrad z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8).2.k =
      dt • (gradHamC z).2.k + SymTensor3Field.idSmul dξ0 + hessField3 dξ7 := by
  rw [hjGeneratorGrad_def]
  simp only [Prod.snd_add, Prod.smul_snd, FieldConfig3.add_k, FieldConfig3.smul_k, sum_prod_snd,
    sum_fieldConfig3_k, gradOmega0_def, gradOmega1_def, gradPiH00_def, gradOmega6_def,
    gradOmega7_def, add_zero]
  have h2 : (∑ i : Fin 3, (gradOmega2 i (dξ2 i)).2.k) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [gradOmega2_def, gradPiH0_def]
  have h8 : (∑ i : Fin 3, (gradOmega8 i (dξ8 i)).2.k) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [gradOmega8_def]
  rw [h2, h8]
  abel

private lemma hjGeneratorGrad_snd_h (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    (hjGeneratorGrad z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8).2.h =
      dt • (gradHamC z).2.h + SymTensor3Field.idSmul dξ6 +
        ∑ i : Fin 3, symBasisVec3 i (dξ8 i) := by
  rw [hjGeneratorGrad_def]
  simp only [Prod.snd_add, Prod.smul_snd, FieldConfig3.add_h, FieldConfig3.smul_h, sum_prod_snd,
    sum_fieldConfig3_h, gradOmega0_def, gradOmega1_def, gradPiH00_def, gradOmega6_def,
    gradOmega7_def, add_zero]
  have h2 : (∑ i : Fin 3, (gradOmega2 i (dξ2 i)).2.h) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [gradOmega2_def, gradPiH0_def]
  have h8 : (∑ i : Fin 3, (gradOmega8 i (dξ8 i)).2.h) =
      ∑ i : Fin 3, symBasisVec3 i (dξ8 i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [gradOmega8_def]
  rw [h2, h8]
  abel

private lemma hjGeneratorGrad_snd_h0 (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) (i : Fin 3) :
    (hjGeneratorGrad z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8).2.h0 i = dξ2 i := by
  have hhm : (gradHamC z).2.h0 = 0 := by rw [gradHamC_def]
  rw [hjGeneratorGrad_def]
  simp only [Prod.snd_add, Prod.smul_snd, FieldConfig3.add_h0, FieldConfig3.smul_h0, hhm,
    smul_zero, sum_prod_snd, sum_fieldConfig3_h0, gradOmega0_def, gradOmega1_def, gradPiH00_def,
    gradOmega6_def, gradOmega7_def, Pi.add_apply, add_zero, zero_add]
  have h8 : (∑ r : Fin 3, (gradOmega8 r (dξ8 r)).2.h0) i = 0 := by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun r _ ↦ by simp [gradOmega8_def]
  have h2 : (∑ r : Fin 3, (gradOmega2 r (dξ2 r)).2.h0) i = dξ2 i := by
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [gradOmega2_def, gradPiH0_def]
    · intro r _ hri; simp [gradOmega2_def, gradPiH0_def, Ne.symm hri]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  rw [h2, h8, add_zero]

private lemma hjGeneratorGrad_snd_h00 (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    (hjGeneratorGrad z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8).2.h00 = dξ1 := by
  have hhm : (gradHamC z).2.h00 = 0 := by rw [gradHamC_def]
  rw [hjGeneratorGrad_def]
  simp only [Prod.snd_add, Prod.smul_snd, FieldConfig3.add_h00, FieldConfig3.smul_h00, hhm,
    smul_zero, sum_prod_snd, sum_fieldConfig3_h00, gradOmega0_def, gradOmega1_def, gradPiH00_def,
    gradOmega6_def, gradOmega7_def, add_zero, zero_add]
  have h2 : (∑ r : Fin 3, (gradOmega2 r (dξ2 r)).2.h00) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by simp [gradOmega2_def, gradPiH0_def]
  have h8 : (∑ r : Fin 3, (gradOmega8 r (dξ8 r)).2.h00) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by simp [gradOmega8_def]
  rw [h2, h8, add_zero, add_zero]

private lemma hjGeneratorGrad_fst_lam (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    (hjGeneratorGrad z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8).1.lam = 0 := by
  rw [hjGeneratorGrad_fst, FieldConfig3.smul_lam, gradHamC_fst_lam, smul_zero]

private lemma sum_symBasisVec3_entry (v : Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    (∑ r : Fin 3, symBasisVec3 r (v r)).entry i j =
      -(1 / 2 : ℝ) • (partial3 j (v i) + partial3 i (v j)) := by
  rw [SymTensor3Field.sum_entry]
  simp only [symBasisVec3_entry, Finset.sum_add_distrib, smul_add, ← Finset.smul_sum]
  have h1 : (∑ r : Fin 3, if i = r then partial3 j (v r) else 0) = partial3 j (v i) := by
    simp
  have h2 : (∑ r : Fin 3, if j = r then partial3 i (v r) else 0) = partial3 i (v j) := by
    simp
  rw [h1, h2, ← smul_add]

private lemma poissonBracketGrad_gradH_left (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (gG : PhaseSpace) :
    poissonBracketGrad (gradH i j φ) gG = l2Inner3 φ (gG.2.h.entry i j) := by
  simp [poissonBracketGrad_def, gradH_def, l2InnerFieldConfig3_def, l2InnerSym3_symBasis_left]

private lemma poissonBracketGrad_gradH0_left (i : Fin 3) (φ : 𝓢(Space3, ℝ)) (gG : PhaseSpace) :
    poissonBracketGrad (gradH0 i φ) gG = l2Inner3 φ (gG.2.h0 i) := by
  simp only [poissonBracketGrad_def, gradH0_def, l2InnerFieldConfig3_def, FieldConfig3.zero_k,
    FieldConfig3.zero_h, FieldConfig3.zero_h0, FieldConfig3.zero_h00, FieldConfig3.zero_lam,
    Pi.zero_apply, l2InnerSym3_zero_left, l2Inner3_zero_left, zero_add, add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hr; simp [hr]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

private lemma poissonBracketGrad_gradH00_left (φ : 𝓢(Space3, ℝ)) (gG : PhaseSpace) :
    poissonBracketGrad (gradH00 φ) gG = l2Inner3 φ gG.2.h00 := by
  simp [poissonBracketGrad_def, gradH00_def, l2InnerFieldConfig3_def]

private lemma poissonBracketGrad_gradK_left (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (gG : PhaseSpace) :
    poissonBracketGrad (gradK i j φ) gG = l2Inner3 φ (gG.2.k.entry i j) := by
  simp [poissonBracketGrad_def, gradK_def, l2InnerFieldConfig3_def, l2InnerSym3_symBasis_left]

private lemma poissonBracketGrad_gradPiH00_left (φ : 𝓢(Space3, ℝ)) (gG : PhaseSpace) :
    poissonBracketGrad (gradPiH00 φ) gG = -l2Inner3 φ gG.1.h00 := by
  simp [poissonBracketGrad_def, gradPiH00_def, l2InnerFieldConfig3_def]

private lemma poissonBracketGrad_gradPiH0_left (i : Fin 3) (φ : 𝓢(Space3, ℝ))
    (gG : PhaseSpace) :
    poissonBracketGrad (gradPiH0 i φ) gG = -l2Inner3 φ (gG.1.h0 i) := by
  simp only [poissonBracketGrad_def, gradPiH0_def, l2InnerFieldConfig3_def, FieldConfig3.zero_k,
    FieldConfig3.zero_h, FieldConfig3.zero_h0, FieldConfig3.zero_h00, FieldConfig3.zero_lam,
    Pi.zero_apply, l2InnerSym3_zero_left, l2Inner3_zero_left, Finset.sum_const_zero, add_zero,
    zero_add, zero_sub]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hr; simp [hr]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

private lemma poissonBracketGrad_gradPiH_left (i j : Fin 3) (φ : 𝓢(Space3, ℝ))
    (gG : PhaseSpace) :
    poissonBracketGrad (gradPiH i j φ) gG = -l2Inner3 φ (gG.1.h.entry i j) := by
  simp [poissonBracketGrad_def, gradPiH_def, l2InnerFieldConfig3_def, l2InnerSym3_symBasis_left]

private lemma poissonBracketGrad_gradPiK_left (i j : Fin 3) (φ : 𝓢(Space3, ℝ))
    (gG : PhaseSpace) :
    poissonBracketGrad (gradPiK i j φ) gG = -l2Inner3 φ (gG.1.k.entry i j) := by
  simp [poissonBracketGrad_def, gradPiK_def, l2InnerFieldConfig3_def, l2InnerSym3_symBasis_left]

/-- Characteristic equation `dh_{ij}[φ]` (`eq41`). -/
theorem fundamentalDiff_h (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradH i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      dt * l2Inner3 φ
          (2 • z.1.k.entry i j + partial3 i (z.1.h0 j) + partial3 j (z.1.h0 i)) +
        l2Inner3 φ (if i = j then dξ6 else 0) -
        (1 / 2 : ℝ) * l2Inner3 φ (partial3 j (dξ8 i) + partial3 i (dξ8 j)) := by
  rw [fundamentalDiff_def,
    diracBracketGrad_eq_poisson_of_no_lam (by simp [gradH_def]) (hjGeneratorGrad_fst_lam ..),
    poissonBracketGrad_gradH_left, hjGeneratorGrad_snd_h]
  simp only [SymTensor3Field.add_entry, SymTensor3Field.smul_entry, gradHamC_def,
    symGradVec3_entry, SymTensor3Field.idSmul_entry, sum_symBasisVec3_entry,
    l2Inner3_add_right, l2Inner3_smul_right]
  have h2n : l2Inner3 φ ((2 : ℕ) • z.1.k.entry i j) = 2 * l2Inner3 φ (z.1.k.entry i j) := by
    rw [two_smul ℕ, l2Inner3_add_right]
    ring
  rw [h2n]
  ring

/-- Characteristic equation `dh_{0i}[φ] = dξ^{(2)}_{0i}[φ]` (`eq42`). -/
theorem fundamentalDiff_h0 (i : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradH0 i φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = l2Inner3 φ (dξ2 i) := by
  rw [fundamentalDiff_def,
    diracBracketGrad_eq_poisson_of_no_lam (by simp [gradH0_def]) (hjGeneratorGrad_fst_lam ..),
    poissonBracketGrad_gradH0_left, hjGeneratorGrad_snd_h0]

/-- Characteristic equation `dh_{00}[φ] = dξ^{(1)}[φ]` (`eq43`). -/
theorem fundamentalDiff_h00 (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradH00 φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = l2Inner3 φ dξ1 := by
  rw [fundamentalDiff_def,
    diracBracketGrad_eq_poisson_of_no_lam (by simp [gradH00_def]) (hjGeneratorGrad_fst_lam ..),
    poissonBracketGrad_gradH00_left, hjGeneratorGrad_snd_h00]

/-- Exact off-shell characteristic equation `dλ^{ij}[φ]` (`eq44`). -/
theorem fundamentalDiff_lam (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradLam i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      -2 * dt * l2Inner3 φ ((spatialRicciAdjoint3 z.2.k).entry i j) := by
  rw [fundamentalDiff_def, diracBracketGrad_lam_left, hjGeneratorGrad_fst, FieldConfig3.smul_h,
    gradHamC_fst_h, SymTensor3Field.smul_entry, l2Inner3_smul_right]
  ring

/-- Expanded off-shell characteristic equation `dλ^{ij}[φ]` displaying the explicit divergence and
`+ δ_{ij} Ω_{(7)} dt` terms (`eq44`). -/
theorem fundamentalDiff_lam_expanded (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradLam i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      dt * l2Inner3 φ (-(partial3 i (divField3 z.2.k j) - laplacian3 (z.2.k.entry i j) +
          partial3 j (divField3 z.2.k i)) + (if i = j then omega7Field z else 0)) := by
  rw [fundamentalDiff_lam]
  simp only [spatialRicciAdjoint3_entry, omega7Field_apply]
  have heq : (-(partial3 i (divField3 z.2.k j) - laplacian3 (z.2.k.entry i j) +
      partial3 j (divField3 z.2.k i)) + if i = j then divDivField3 z.2.k else 0) =
      -(2 : ℝ) • ((1 / 2 : ℝ) • (partial3 i (divField3 z.2.k j) +
        partial3 j (divField3 z.2.k i) - laplacian3 (z.2.k.entry i j) -
        if i = j then divDivField3 z.2.k else 0)) := by
    ext x
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
    ring
  rw [heq]
  simp only [l2Inner3_smul_right]
  ring

/-- On the secondary constraint surface (`Ω_{(7)} = 0`), `dλ^{ij}[φ]` reduces literally to
`eq44`. -/
theorem fundamentalDiff_lam_onShell {z : PhaseSpace} (hz7 : omega7Field z = 0)
    (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradLam i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      -dt * l2Inner3 φ (partial3 i (divField3 z.2.k j) - laplacian3 (z.2.k.entry i j) +
        partial3 j (divField3 z.2.k i)) := by
  rw [fundamentalDiff_lam_expanded, hz7]
  simp only [ite_id, add_zero, l2Inner3_neg_right]
  ring

/-- Characteristic equation `dK_{ij}[φ]` (`eq45`). -/
theorem fundamentalDiff_K (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradK i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      dt * l2Inner3 φ (z.2.k.entry i j - (1 / 2 : ℝ) • partial3 i (partial3 j z.1.h00) +
          (spatialRicci3 z.1.h).entry i j) +
        l2Inner3 φ (if i = j then dξ0 else 0) +
        l2Inner3 φ (partial3 i (partial3 j dξ7)) := by
  rw [fundamentalDiff_def,
    diracBracketGrad_eq_poisson_of_no_lam (by simp [gradK_def]) (hjGeneratorGrad_fst_lam ..),
    poissonBracketGrad_gradK_left, hjGeneratorGrad_snd_k]
  simp only [SymTensor3Field.add_entry, SymTensor3Field.smul_entry, gradHamC_def,
    SymTensor3Field.sub_entry, hessField3_entry, SymTensor3Field.idSmul_entry,
    l2Inner3_add_right, l2Inner3_smul_right]

/-- Characteristic equation `dΥ_{ij}[φ] = 0` (`eq46`). -/
@[simp]
theorem fundamentalDiff_upsilon (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradUpsilon i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = 0 :=
  diracBracketGrad_upsilon_left i j φ _

/-- Exact off-shell characteristic equation `dπ^{00}[φ] = (1/2) dt Ω_{(7)}[φ]` (`eq47`). -/
theorem fundamentalDiff_piH00 (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradPiH00 φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      (1 / 2 : ℝ) * dt * l2Inner3 φ (omega7Field z) := by
  rw [fundamentalDiff_def,
    diracBracketGrad_eq_poisson_of_no_lam (by simp [gradPiH00_def]) (hjGeneratorGrad_fst_lam ..),
    poissonBracketGrad_gradPiH00_left, hjGeneratorGrad_fst, FieldConfig3.smul_h00, gradHamC_def]
  simp only [omega7Field_apply, l2Inner3_smul_right]
  ring

/-- On the secondary constraint surface (`Ω_{(7)} = 0`), `dπ^{00}[φ] = 0` (`eq47`). -/
theorem fundamentalDiff_piH00_onShell {z : PhaseSpace} (hz7 : omega7Field z = 0)
    (φ : 𝓢(Space3, ℝ)) (dt : ℝ) (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradPiH00 φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = 0 := by
  rw [fundamentalDiff_piH00, hz7]; simp

/-- Exact off-shell characteristic equation `dπ^{0i}[φ] = 2 dt Ω_{(8)}^{0i}[φ]` (`eq48`). -/
theorem fundamentalDiff_piH0 (i : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradPiH0 i φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      2 * dt * l2Inner3 φ (omega8Field z i) := by
  rw [fundamentalDiff_def,
    diracBracketGrad_eq_poisson_of_no_lam (by simp [gradPiH0_def]) (hjGeneratorGrad_fst_lam ..),
    poissonBracketGrad_gradPiH0_left, hjGeneratorGrad_fst, FieldConfig3.smul_h0, gradHamC_def,
    Pi.smul_apply]
  simp only [omega8Field_apply, l2Inner3_smul_right]
  ring

/-- On the secondary constraint surface (`Ω_{(8)}^{0i} = 0`), `dπ^{0i}[φ] = 0` (`eq48`). -/
theorem fundamentalDiff_piH0_onShell (i : Fin 3) {z : PhaseSpace} (hz8 : omega8Field z i = 0)
    (φ : 𝓢(Space3, ℝ)) (dt : ℝ) (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradPiH0 i φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = 0 := by
  rw [fundamentalDiff_piH0, hz8]; simp

/-- Exact off-shell characteristic equation `dπ^{ij}[φ]` (`eq49`). -/
theorem fundamentalDiff_piH (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradPiH i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      -dt * l2Inner3 φ ((spatialRicciAdjoint3 z.2.k).entry i j) := by
  rw [fundamentalDiff_def,
    diracBracketGrad_eq_poisson_of_no_lam (by simp [gradPiH_def]) (hjGeneratorGrad_fst_lam ..),
    poissonBracketGrad_gradPiH_left, hjGeneratorGrad_fst, FieldConfig3.smul_h, gradHamC_fst_h,
    SymTensor3Field.smul_entry, l2Inner3_smul_right]
  ring

/-- Consistency between `dλ^{ij}` (`eq44`) and `dπ^{ij}` (`eq49`): `dλ^{ij} = 2 dπ^{ij}`. -/
theorem fundamentalDiff_lam_eq_two_piH (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradLam i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      2 * fundamentalDiff (gradPiH i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 := by
  rw [fundamentalDiff_lam, fundamentalDiff_piH]; ring

/-- Expanded off-shell characteristic equation `dπ^{ij}[φ]` displaying the
`+ (1/2) δ_{ij} Ω_{(7)} dt` term (`eq49`). -/
theorem fundamentalDiff_piH_expanded (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradPiH i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      dt * l2Inner3 φ (-(1 / 2 : ℝ) • (partial3 i (divField3 z.2.k j) -
          laplacian3 (z.2.k.entry i j) + partial3 j (divField3 z.2.k i)) +
          (1 / 2 : ℝ) • (if i = j then omega7Field z else 0)) := by
  rw [fundamentalDiff_piH]
  simp only [spatialRicciAdjoint3_entry, omega7Field_apply]
  have heq : (-(1 / 2 : ℝ) • (partial3 i (divField3 z.2.k j) - laplacian3 (z.2.k.entry i j) +
      partial3 j (divField3 z.2.k i)) +
      (1 / 2 : ℝ) • (if i = j then divDivField3 z.2.k else 0)) =
      -((1 / 2 : ℝ) • (partial3 i (divField3 z.2.k j) + partial3 j (divField3 z.2.k i) -
        laplacian3 (z.2.k.entry i j) - if i = j then divDivField3 z.2.k else 0)) := by
    ext x
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
    ring
  rw [heq, l2Inner3_neg_right, l2Inner3_smul_right]
  ring

/-- On the secondary constraint surface (`Ω_{(7)} = 0`), `dπ^{ij}[φ]` reduces literally to
`eq49`. -/
theorem fundamentalDiff_piH_onShell {z : PhaseSpace} (hz7 : omega7Field z = 0)
    (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradPiH i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      -(1 / 2 : ℝ) * dt * l2Inner3 φ (partial3 i (divField3 z.2.k j) -
        laplacian3 (z.2.k.entry i j) + partial3 j (divField3 z.2.k i)) := by
  rw [fundamentalDiff_piH_expanded, hz7]
  simp only [ite_id, smul_zero, add_zero, l2Inner3_smul_right]
  ring

/-- Characteristic equation `dΠ^{ij}[φ]` in terms of `gradHamCK` (`eq50`–`eq51`). -/
theorem fundamentalDiff_piK (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradPiK i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      -dt * l2Inner3 φ ((gradHamCK z).entry i j) := by
  rw [fundamentalDiff_def,
    diracBracketGrad_eq_poisson_of_no_lam (by simp [gradPiK_def]) (hjGeneratorGrad_fst_lam ..),
    poissonBracketGrad_gradPiK_left, hjGeneratorGrad_fst, FieldConfig3.smul_k, gradHamC_def,
    SymTensor3Field.smul_entry, l2Inner3_smul_right]
  ring

/-- Expanded 7-term characteristic equation `dΠ^{ij}[φ]` (`eq50`–`eq51`). -/
theorem fundamentalDiff_piK_expanded (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradPiK i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      dt * l2Inner3 φ ((4 : ℝ) • laplacian3 (z.1.k.entry i j) -
        (3 : ℝ) • partial3 i (divField3 z.1.k j) - (3 : ℝ) • partial3 j (divField3 z.1.k i) +
        (2 : ℝ) • partial3 i (partial3 j z.1.k.trace) +
        (2 : ℝ) • (if i = j then divDivField3 z.1.k else 0) -
        (2 : ℝ) • (if i = j then laplacian3 z.1.k.trace else 0) -
        (2 : ℝ) • z.2.h.entry i j) := by
  rw [fundamentalDiff_piK]
  have heq : (-(gradHamCK z).entry i j) =
      (4 : ℝ) • laplacian3 (z.1.k.entry i j) -
        (3 : ℝ) • partial3 i (divField3 z.1.k j) - (3 : ℝ) • partial3 j (divField3 z.1.k i) +
        (2 : ℝ) • partial3 i (partial3 j z.1.k.trace) +
        (2 : ℝ) • (if i = j then divDivField3 z.1.k else 0) -
        (2 : ℝ) • (if i = j then laplacian3 z.1.k.trace else 0) -
        (2 : ℝ) • z.2.h.entry i j := by
    ext x
    simp only [gradHamCK_def, SymTensor3Field.add_entry, SymTensor3Field.sub_entry,
      SymTensor3Field.smul_entry, SymTensor3Field.laplacianOp_entry, symGradDivField3_entry,
      hessField3_entry, SymTensor3Field.idSmul_entry, neg_apply, add_apply, sub_apply,
      smul_apply, smul_eq_mul]
    ring
  have hneg : -dt * l2Inner3 φ ((gradHamCK z).entry i j) =
      dt * l2Inner3 φ (-(gradHamCK z).entry i j) := by
    rw [l2Inner3_neg_right]
    ring
  rw [hneg, heq]

/-! ### 3. Constraint Preservation and Pure-Time / Pure-Gauge Specializations (`eq52`–`eq60`) -/

private lemma fundamentalDiff_pureMom (gF z : PhaseSpace) (hg : gF.1 = 0) (dt : ℝ)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff gF z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = dt * diracBracketGrad gF (gradHamC z) := by
  rw [fundamentalDiff_eq_sum]
  have h0 : diracBracketGrad gF (gradOmega0 dξ0) = 0 :=
    diracBracketGrad_eq_zero_of_pureMom hg (constraints_pureMom dξ0 0).1
  have h1 : diracBracketGrad gF (gradOmega1 dξ1) = 0 :=
    diracBracketGrad_eq_zero_of_pureMom hg (constraints_pureMom dξ1 0).2.1
  have h2 : ∀ i : Fin 3, diracBracketGrad gF (gradOmega2 i (dξ2 i)) = 0 := fun i ↦
    diracBracketGrad_eq_zero_of_pureMom hg (constraints_pureMom (dξ2 i) i).2.2.1
  have h6 : diracBracketGrad gF (gradOmega6 dξ6) = 0 :=
    diracBracketGrad_eq_zero_of_pureMom hg (constraints_pureMom dξ6 0).2.2.2.1
  have h7 : diracBracketGrad gF (gradOmega7 dξ7) = 0 :=
    diracBracketGrad_eq_zero_of_pureMom hg (constraints_pureMom dξ7 0).2.2.2.2.1
  have h8 : ∀ i : Fin 3, diracBracketGrad gF (gradOmega8 i (dξ8 i)) = 0 := fun i ↦
    diracBracketGrad_eq_zero_of_pureMom hg (constraints_pureMom (dξ8 i) i).2.2.2.2.2
  rw [h0, h1, h6, h7]
  simp [h2, h8]

/-- Strong preservation of `Λ_{(3)}`: `dΩ_{(3)}^{ij} = 0` identically off-shell. -/
@[simp]
theorem fundamentalDiff_omega3_eq_zero (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace)
    (dt : ℝ) (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradOmega3 i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = 0 :=
  diracBracketGrad_omega3_left i j φ _

/-- Strong preservation of `Λ^{(4)}`: `dΩ^{(4)}_{ij} = 0` identically off-shell. -/
@[simp]
theorem fundamentalDiff_omega4_eq_zero (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace)
    (dt : ℝ) (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradOmega4 i j φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = 0 :=
  diracBracketGrad_omega4_left i j φ _

/-- All six first-class constraints (`eq36`) are preserved by the full fundamental differential on
`isFirstClassSurface z`. -/
theorem fundamentalDiff_firstClass_eq_zero {z : PhaseSpace} (hz : isFirstClassSurface z)
    (dt : ℝ) (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    (∀ φ, fundamentalDiff (gradOmega0 φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = 0) ∧
    (∀ φ, fundamentalDiff (gradOmega1 φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = 0) ∧
    (∀ i φ, fundamentalDiff (gradOmega2 i φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = 0) ∧
    (∀ φ, fundamentalDiff (gradOmega6 φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = 0) ∧
    (∀ φ, fundamentalDiff (gradOmega7 φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = 0) ∧
    (∀ i φ, fundamentalDiff (gradOmega8 i φ) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = 0) := by
  rcases frobenius_involution_closed hz with ⟨h0, h1, h2, h6, h7, h8⟩
  refine ⟨fun φ ↦ ?_, fun φ ↦ ?_, fun i φ ↦ ?_, fun φ ↦ ?_, fun φ ↦ ?_, fun i φ ↦ ?_⟩
  · rw [fundamentalDiff_pureMom _ z (constraints_pureMom φ 0).1, h0, mul_zero]
  · rw [fundamentalDiff_pureMom _ z (constraints_pureMom φ 0).2.1, h1, mul_zero]
  · rw [fundamentalDiff_pureMom _ z (constraints_pureMom φ i).2.2.1, h2, mul_zero]
  · rw [fundamentalDiff_pureMom _ z (constraints_pureMom φ 0).2.2.2.1, h6, mul_zero]
  · rw [fundamentalDiff_pureMom _ z (constraints_pureMom φ 0).2.2.2.2.1, h7, mul_zero]
  · rw [fundamentalDiff_pureMom _ z (constraints_pureMom φ i).2.2.2.2.2, h8, mul_zero]

/-- Conservation of the canonical Hamiltonian (`dH_c = 0`) along the fundamental differential on
`isFirstClassSurface z`. -/
theorem fundamentalDiff_hamC_eq_zero {z : PhaseSpace} (hz : isFirstClassSurface z)
    (dt : ℝ) (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradHamC z) z dt dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = 0 := by
  rcases frobenius_involution_closed hz with ⟨h0, h1, h2, h6, h7, h8⟩
  rw [fundamentalDiff_eq_sum, diracBracketGrad_self]
  simp only [diracBracketGrad_antisymm _ (gradHamC z), h0, h1, h2, h6, h7, h8, neg_zero, mul_zero,
    add_zero, Finset.sum_const_zero]

/-- Pure-time (`dξ^{(μ)} = 0`) evolution of `h_{ij}` (`eq52`). -/
theorem fundamentalDiff_pureTime_h (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ) :
    fundamentalDiff (gradH i j φ) z dt 0 0 0 0 0 0 =
      dt * l2Inner3 φ (2 • z.1.k.entry i j + partial3 i (z.1.h0 j) + partial3 j (z.1.h0 i)) := by
  rw [fundamentalDiff_h]; simp

/-- Pure-time (`dξ^{(μ)} = 0`) evolution of `K_{ij}` (`eq53`). -/
theorem fundamentalDiff_pureTime_K (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ) :
    fundamentalDiff (gradK i j φ) z dt 0 0 0 0 0 0 =
      dt * l2Inner3 φ (z.2.k.entry i j - (1 / 2 : ℝ) • partial3 i (partial3 j z.1.h00) +
        (spatialRicci3 z.1.h).entry i j) := by
  rw [fundamentalDiff_K]; simp

/-- Pure-time (`dξ^{(μ)} = 0`) evolution of `π^{ij}` off-shell (`eq54`). -/
theorem fundamentalDiff_pureTime_piH (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ) :
    fundamentalDiff (gradPiH i j φ) z dt 0 0 0 0 0 0 =
      -dt * l2Inner3 φ ((spatialRicciAdjoint3 z.2.k).entry i j) :=
  fundamentalDiff_piH i j φ z dt 0 0 0 0 0 0

/-- Pure-time (`dξ^{(μ)} = 0`) evolution of `π^{ij}` on `Ω_{(7)} = 0` (`eq54`). -/
theorem fundamentalDiff_pureTime_piH_onShell {z : PhaseSpace} (hz7 : omega7Field z = 0)
    (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (dt : ℝ) :
    fundamentalDiff (gradPiH i j φ) z dt 0 0 0 0 0 0 =
      -(1 / 2 : ℝ) * dt * l2Inner3 φ (partial3 i (divField3 z.2.k j) -
        laplacian3 (z.2.k.entry i j) + partial3 j (divField3 z.2.k i)) :=
  fundamentalDiff_piH_onShell hz7 i j φ dt 0 0 0 0 0 0

/-- Pure-time (`dξ^{(μ)} = 0`) evolution of `Π^{ij}` (`eq55`–`eq56`). -/
theorem fundamentalDiff_pureTime_piK (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) (dt : ℝ) :
    fundamentalDiff (gradPiK i j φ) z dt 0 0 0 0 0 0 =
      dt * l2Inner3 φ ((4 : ℝ) • laplacian3 (z.1.k.entry i j) -
        (3 : ℝ) • partial3 i (divField3 z.1.k j) - (3 : ℝ) • partial3 j (divField3 z.1.k i) +
        (2 : ℝ) • partial3 i (partial3 j z.1.k.trace) +
        (2 : ℝ) • (if i = j then divDivField3 z.1.k else 0) -
        (2 : ℝ) • (if i = j then laplacian3 z.1.k.trace else 0) -
        (2 : ℝ) • z.2.h.entry i j) :=
  fundamentalDiff_piK_expanded i j φ z dt 0 0 0 0 0 0

/-- Pure-gauge (`dt = 0`) transformation of `h_{ij}` (`eq57`). -/
theorem fundamentalDiff_pureGauge_h (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradH i j φ) z 0 dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      l2Inner3 φ (if i = j then dξ6 else 0) -
        (1 / 2 : ℝ) * l2Inner3 φ (partial3 j (dξ8 i) + partial3 i (dξ8 j)) := by
  rw [fundamentalDiff_h]; simp

/-- Pure-gauge (`dt = 0`) transformation of `h_{0i}` (`eq58`). -/
theorem fundamentalDiff_pureGauge_h0 (i : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradH0 i φ) z 0 dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = l2Inner3 φ (dξ2 i) :=
  fundamentalDiff_h0 i φ z 0 dξ0 dξ1 dξ2 dξ6 dξ7 dξ8

/-- Pure-gauge (`dt = 0`) transformation of `h_{00}` (`eq59`). -/
theorem fundamentalDiff_pureGauge_h00 (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradH00 φ) z 0 dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 = l2Inner3 φ dξ1 :=
  fundamentalDiff_h00 φ z 0 dξ0 dξ1 dξ2 dξ6 dξ7 dξ8

/-- Pure-gauge (`dt = 0`) transformation of `K_{ij}` (`eq60`). -/
theorem fundamentalDiff_pureGauge_K (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace)
    (dξ0 dξ1 : 𝓢(Space3, ℝ)) (dξ2 : Fin 3 → 𝓢(Space3, ℝ))
    (dξ6 dξ7 : 𝓢(Space3, ℝ)) (dξ8 : Fin 3 → 𝓢(Space3, ℝ)) :
    fundamentalDiff (gradK i j φ) z 0 dξ0 dξ1 dξ2 dξ6 dξ7 dξ8 =
      l2Inner3 φ (if i = j then dξ0 else 0) + l2Inner3 φ (partial3 i (partial3 j dξ7)) := by
  rw [fundamentalDiff_K]; simp

/-! ### 4. Off-Shell Counterexamples for Secondary-Constraint Omissions (`eq37`–`eq54`) -/

private def gaussian3 : 𝓢(Space3, ℝ) :=
  (SchwartzMap.gaussian (V := Space3) (b := (1 : ℂ)) (by norm_num)).postcompCLM Complex.reCLM

private lemma gaussian3_apply (x : Space3) : gaussian3 x = Real.exp (-‖x‖ ^ 2) := by
  simp only [gaussian3, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply,
    neg_mul, one_mul, Complex.reCLM_apply]
  have hof : -(‖x‖ ^ 2 : ℂ) = ((-‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hof, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma partial3_hasDerivAt_line (f : 𝓢(Space3, ℝ)) (i : Fin 3) (x : Space3) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • space3Basis i)) (partial3 i f x) 0 := by
  have hline : partial3 i f x = fderiv ℝ (f : Space3 → ℝ) x (space3Basis i) := by
    rw [partial3_def, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hf : HasFDerivAt (⇑f) (fderiv ℝ (⇑f) x) (x + (0 : ℝ) • space3Basis i) := by
    rw [zero_smul, add_zero]
    exact (f.differentiableAt (x := x)).hasFDerivAt
  have hg : HasDerivAt (fun t : ℝ ↦ x + t • space3Basis i) (space3Basis i) 0 := by
    have hg0 : HasDerivAt (fun t : ℝ ↦ x + t • space3Basis i) ((1 : ℝ) • space3Basis i) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (space3Basis i)).const_add x
    rwa [one_smul] at hg0
  rw [hline]
  simpa [Function.comp_def] using hf.comp_hasDerivAt 0 hg

private lemma space3_norm_sq_add_smul (i j : Fin 3) (t s : ℝ) :
    ‖t • space3Basis i + s • space3Basis j‖ ^ 2 =
      if i = j then (t + s) ^ 2 else t ^ 2 + s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, space3Basis_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma partial3_0_gaussian3_eq :
    partial3 0 gaussian3 (space3Basis 0) = -2 * Real.exp (-1) := by
  have hd1 := partial3_hasDerivAt_line gaussian3 0 (space3Basis 0)
  have hfun : (fun t : ℝ ↦ gaussian3 (space3Basis 0 + t • space3Basis 0)) =
      fun t : ℝ ↦ Real.exp (-(1 + t) ^ 2) := by
    ext t
    rw [gaussian3_apply, show space3Basis 0 + t • space3Basis 0 =
        (1 : ℝ) • space3Basis 0 + t • space3Basis 0 by simp, space3_norm_sq_add_smul]
    simp
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 + t) ^ 2)) (-2 * Real.exp (-1)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have harg : HasDerivAt (fun t : ℝ ↦ -(1 + t) ^ 2) (-2) 0 := by
      convert (hlin.pow 2).neg using 1
      norm_num
    convert harg.exp using 1
    norm_num
    ring
  rw [hfun] at hd1
  exact hd1.unique hd2

private lemma second_partial3_0_gaussian3 :
    partial3 0 (partial3 0 gaussian3) (space3Basis 0) = 2 * Real.exp (-1) := by
  have h1 : ∀ t : ℝ, partial3 0 gaussian3 (t • space3Basis 0) = -2 * t * Real.exp (-t ^ 2) := by
    intro t
    have hd1 := partial3_hasDerivAt_line gaussian3 0 (t • space3Basis 0)
    have hfun : (fun s : ℝ ↦ gaussian3 (t • space3Basis 0 + s • space3Basis 0)) =
        fun s : ℝ ↦ Real.exp (-(t + s) ^ 2) := by
      ext s
      rw [gaussian3_apply, space3_norm_sq_add_smul]
      simp
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(t + s) ^ 2))
        (-2 * t * Real.exp (-t ^ 2)) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add t
      have harg : HasDerivAt (fun s : ℝ ↦ -(t + s) ^ 2) (-2 * t) 0 := by
        convert (hlin.pow 2).neg using 1
        ring
      convert harg.exp using 1
      simp only [add_zero]
      ring
    rw [hfun] at hd1
    exact hd1.unique hd2
  have hd1 := partial3_hasDerivAt_line (partial3 0 gaussian3) 0 (space3Basis 0)
  have hfun : (fun s : ℝ ↦ partial3 0 gaussian3 (space3Basis 0 + s • space3Basis 0)) =
      fun s : ℝ ↦ -2 * (1 + s) * Real.exp (-(1 + s) ^ 2) := by
    ext s
    rw [show space3Basis 0 + s • space3Basis 0 = (1 + s) • space3Basis 0 by
      rw [add_smul, one_smul]]
    exact h1 (1 + s)
  have hd2 : HasDerivAt (fun s : ℝ ↦ -2 * (1 + s) * Real.exp (-(1 + s) ^ 2))
      (2 * Real.exp (-1)) 0 := by
    have hlin1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * (1 + s)) (-2) 0 := by
      simpa using hlin1.const_mul (-2)
    have harg : HasDerivAt (fun s : ℝ ↦ -(1 + s) ^ 2) (-2) 0 := by
      convert (hlin1.pow 2).neg using 1
      norm_num
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 + s) ^ 2)) (-2 * Real.exp (-1)) 0 := by
      convert harg.exp using 1
      norm_num
      ring
    convert hlin.mul hexp using 1
    norm_num
    ring
  rw [hfun] at hd1
  exact hd1.unique hd2

private lemma second_partial3_1_gaussian3 :
    partial3 1 (partial3 1 gaussian3) (space3Basis 0) = -2 * Real.exp (-1) := by
  have h1 : ∀ s : ℝ, partial3 1 gaussian3 (space3Basis 0 + s • space3Basis 1) =
      -2 * s * Real.exp (-1 - s ^ 2) := by
    intro s
    have hd1 := partial3_hasDerivAt_line gaussian3 1 (space3Basis 0 + s • space3Basis 1)
    have hfun :
        (fun u : ℝ ↦ gaussian3 ((space3Basis 0 + s • space3Basis 1) + u • space3Basis 1)) =
        fun u : ℝ ↦ Real.exp (-1 - (s + u) ^ 2) := by
      ext u
      rw [show (space3Basis 0 + s • space3Basis 1) + u • space3Basis 1 =
          (1 : ℝ) • space3Basis 0 + (s + u) • space3Basis 1 by
        rw [one_smul, add_smul, add_assoc]]
      rw [gaussian3_apply, space3_norm_sq_add_smul]
      simp [sub_eq_add_neg, add_comm]
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-1 - (s + u) ^ 2))
        (-2 * s * Real.exp (-1 - s ^ 2)) 0 := by
      have hlin : HasDerivAt (fun u : ℝ ↦ s + u) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add s
      have harg : HasDerivAt (fun u : ℝ ↦ -1 - (s + u) ^ 2) (-2 * s) 0 := by
        convert (hasDerivAt_const (0 : ℝ) (-1 : ℝ)).sub (hlin.pow 2) using 1
        ring
      convert harg.exp using 1
      simp only [add_zero]
      ring
    rw [hfun] at hd1
    exact hd1.unique hd2
  have hd1 := partial3_hasDerivAt_line (partial3 1 gaussian3) 1 (space3Basis 0)
  have hfun : (fun s : ℝ ↦ partial3 1 gaussian3 (space3Basis 0 + s • space3Basis 1)) =
      fun s : ℝ ↦ -2 * s * Real.exp (-1 - s ^ 2) := by
    ext s; exact h1 s
  have hd2 : HasDerivAt (fun s : ℝ ↦ -2 * s * Real.exp (-1 - s ^ 2))
      (-2 * Real.exp (-1)) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-1 - s ^ 2)) 0 0 := by
      have harg : HasDerivAt (fun s : ℝ ↦ -1 - s ^ 2) 0 0 := by
        convert (hasDerivAt_const (0 : ℝ) (-1 : ℝ)).sub (hasDerivAt_pow 2 (0 : ℝ)) using 1
        norm_num
      simpa using harg.exp
    convert hlin.mul hexp using 1
    norm_num
  rw [hfun] at hd1
  exact hd1.unique hd2

private def tracelessDiffTensor : SymTensor3Field :=
  SymTensor3Field.symBasis 0 0 gaussian3 - SymTensor3Field.symBasis 1 1 gaussian3

private lemma tracelessDiffTensor_trace : tracelessDiffTensor.trace = 0 := by
  simp [tracelessDiffTensor, SymTensor3Field.trace_apply, Fin.sum_univ_three]

private lemma tracelessDiffTensor_divField3_0 :
    divField3 tracelessDiffTensor 0 = partial3 0 gaussian3 := by
  simp only [divField3_def, tracelessDiffTensor, Fin.sum_univ_three, SymTensor3Field.sub_entry,
    SymTensor3Field.symBasis_entry]
  ext x
  simp [smul_eq_mul]
  ring

private lemma tracelessDiffTensor_divDivField3 :
    divDivField3 tracelessDiffTensor =
      partial3 0 (partial3 0 gaussian3) - partial3 1 (partial3 1 gaussian3) := by
  simp only [divDivField3_def, tracelessDiffTensor, Fin.sum_univ_three, SymTensor3Field.sub_entry,
    SymTensor3Field.symBasis_entry]
  ext x
  simp [smul_eq_mul]
  ring

private lemma tracelessDiffTensor_divDivField3_ne_zero :
    divDivField3 tracelessDiffTensor ≠ 0 := by
  intro h0
  have hev := congrFun (congrArg (fun f : 𝓢(Space3, ℝ) ↦ ⇑f) h0) (space3Basis 0)
  simp only [tracelessDiffTensor_divDivField3, sub_apply, zero_apply,
    second_partial3_0_gaussian3, second_partial3_1_gaussian3] at hev
  have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
  linarith

private lemma tracelessDiffTensor_divField3_0_ne_zero :
    divField3 tracelessDiffTensor 0 ≠ 0 := by
  intro h0
  have hev := congrFun (congrArg (fun f : 𝓢(Space3, ℝ) ↦ ⇑f) h0) (space3Basis 0)
  simp only [tracelessDiffTensor_divField3_0, zero_apply, partial3_0_gaussian3_eq] at hev
  have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
  linarith

private def omega7CounterexamplePoint : PhaseSpace :=
  (0, ⟨tracelessDiffTensor, 0, 0, 0, 0⟩)

private def omega8CounterexamplePoint : PhaseSpace :=
  (⟨0, 0, 0, 0, (2 : ℝ) • tracelessDiffTensor⟩, ⟨0, tracelessDiffTensor, 0, 0, 0⟩)

private lemma omega7CounterexamplePoint_primary :
    omega0Field omega7CounterexamplePoint = 0 ∧
    omega1Field omega7CounterexamplePoint = 0 ∧
    (∀ i, omega2Field omega7CounterexamplePoint i = 0) ∧
    omega3Field omega7CounterexamplePoint = 0 ∧
    omega4Field omega7CounterexamplePoint = 0 := by
  refine ⟨?_, ?_, fun _ ↦ ?_, ?_, ?_⟩
  · rw [omega0Field_apply]; exact tracelessDiffTensor_trace
  · rw [omega1Field_apply]; rfl
  · rw [omega2Field_apply]; rfl
  · ext i j x; simp [omega7CounterexamplePoint, omega3Field_entry]
  · rw [omega4Field_def]; rfl

private lemma omega8CounterexamplePoint_primary :
    omega0Field omega8CounterexamplePoint = 0 ∧
    omega1Field omega8CounterexamplePoint = 0 ∧
    (∀ i, omega2Field omega8CounterexamplePoint i = 0) ∧
    omega3Field omega8CounterexamplePoint = 0 ∧
    omega4Field omega8CounterexamplePoint = 0 := by
  refine ⟨?_, ?_, fun _ ↦ ?_, ?_, ?_⟩
  · rw [omega0Field_apply]; exact map_zero SymTensor3Field.trace
  · rw [omega1Field_apply]; rfl
  · rw [omega2Field_apply]; rfl
  · ext i j x
    simp only [omega8CounterexamplePoint, omega3Field_entry, SymTensor3Field.smul_entry,
      add_apply, smul_apply, smul_eq_mul, SymTensor3Field.zero_entry, zero_apply]
    ring
  · rw [omega4Field_def]; rfl

private lemma omega7CounterexamplePoint_omega7_ne_zero :
    omega7Field omega7CounterexamplePoint ≠ 0 := by
  rw [omega7Field_apply]
  exact tracelessDiffTensor_divDivField3_ne_zero

private lemma l2Inner3_omega7CounterexamplePoint_ne_zero :
    l2Inner3 (omega7Field omega7CounterexamplePoint)
      (omega7Field omega7CounterexamplePoint) ≠ 0 :=
  fun h ↦ omega7CounterexamplePoint_omega7_ne_zero ((l2Inner3_self_eq_zero_iff _).mp h)

/-- Counterexample showing `\label{eq37}` cannot have `Ω_{(6)}` in place of `Ω_{(7)}`, even on
the full primary constraint surface `Ω_{(0)} = Ω_{(1)} = Ω_{(2)}^{0i} = Λ_{(3)} = Λ^{(4)} = 0`. -/
theorem diracBracket_omega6_hamC_erratum_counterexample :
    ∃ (z : PhaseSpace) (φ : 𝓢(Space3, ℝ)),
      omega0Field z = 0 ∧ omega1Field z = 0 ∧ (∀ i, omega2Field z i = 0) ∧
      omega3Field z = 0 ∧ omega4Field z = 0 ∧
      diracBracketGrad (gradOmega6 φ) (gradHamC z) ≠
        (1 / 2 : ℝ) * l2Inner3 φ (laplacian3 (omega0Field z) + omega6Field z) := by
  let z := omega7CounterexamplePoint
  let φ := omega7Field z
  rcases omega7CounterexamplePoint_primary with ⟨h0, h1, h2, h3, h4⟩
  refine ⟨z, φ, h0, h1, h2, h3, h4, ?_⟩
  rw [diracBracket_omega6_hamC]
  have h6 : omega6Field z = 0 := by
    rw [omega6Field_apply]
    exact map_zero SymTensor3Field.trace
  rw [h0, h6, laplacian3_zero, zero_add, zero_add, l2Inner3_zero_right, mul_zero]
  intro heq
  exact l2Inner3_omega7CounterexamplePoint_ne_zero (by linarith)

/-- Counterexample showing `\label{eq38}` cannot carry `+2` in place of `-2`, even on the
full primary constraint surface `Ω_{(0)} = Ω_{(1)} = Ω_{(2)}^{0i} = Λ_{(3)} = Λ^{(4)} = 0`
(`Ω_{(6)} = Ω_{(7)} = 0`). -/
theorem diracBracket_omega7_hamC_erratum_counterexample :
    ∃ (z : PhaseSpace) (φ : 𝓢(Space3, ℝ)),
      omega0Field z = 0 ∧ omega1Field z = 0 ∧ (∀ i, omega2Field z i = 0) ∧
      omega3Field z = 0 ∧ omega4Field z = 0 ∧ omega6Field z = 0 ∧ omega7Field z = 0 ∧
      diracBracketGrad (gradOmega7 φ) (gradHamC z) ≠
        2 * l2Inner3 φ (∑ i : Fin 3, partial3 i (omega8Field z i)) := by
  let z := omega8CounterexamplePoint
  let ψ := ∑ i : Fin 3, partial3 i (omega8Field z i)
  rcases omega8CounterexamplePoint_primary with ⟨h0, h1, h2, h3, h4⟩
  have h6 : omega6Field z = 0 := by
    rw [omega6Field_apply]
    exact tracelessDiffTensor_trace
  have h7 : omega7Field z = 0 := by simp [z, omega8CounterexamplePoint, divDivField3_def]
  refine ⟨z, ψ, h0, h1, h2, h3, h4, h6, h7, ?_⟩
  rw [diracBracket_omega7_hamC]
  have hne : ψ ≠ 0 := by
    have hψ : ψ = divDivField3 tracelessDiffTensor := by
      dsimp only [ψ]
      simp_rw [omega8Field_apply]
      exact (divDivField3_eq_sum_divField3 tracelessDiffTensor).symm
    rw [hψ]
    exact tracelessDiffTensor_divDivField3_ne_zero
  intro heq
  have hl2 : l2Inner3 ψ ψ = 0 := by linarith
  exact hne ((l2Inner3_self_eq_zero_iff ψ).mp hl2)

/-- Off-shell counterexample showing `\label{eq44}` fails without `+ δ_{ij} Ω_{(7)} dt`, even
on the full primary constraint surface. -/
theorem fundamentalDiff_lam_erratum_counterexample :
    ∃ (z : PhaseSpace) (φ : 𝓢(Space3, ℝ)),
      omega0Field z = 0 ∧ omega1Field z = 0 ∧ (∀ i, omega2Field z i = 0) ∧
      omega3Field z = 0 ∧ omega4Field z = 0 ∧
      fundamentalDiff (gradLam 2 2 φ) z 1 0 0 0 0 0 0 ≠
        -(1 : ℝ) * l2Inner3 φ (partial3 2 (divField3 z.2.k 2) -
          laplacian3 (z.2.k.entry 2 2) + partial3 2 (divField3 z.2.k 2)) := by
  let z := omega7CounterexamplePoint
  let φ := omega7Field z
  rcases omega7CounterexamplePoint_primary with ⟨h0, h1, h2, h3, h4⟩
  refine ⟨z, φ, h0, h1, h2, h3, h4, ?_⟩
  rw [fundamentalDiff_lam_expanded]
  have hz22 : z.2.k.entry 2 2 = 0 := by
    simp [z, omega7CounterexamplePoint, tracelessDiffTensor]
  have hdiv2 : divField3 z.2.k 2 = 0 := by
    simp [z, omega7CounterexamplePoint, divField3_def, tracelessDiffTensor]
  have hite : (if (2 : Fin 3) = 2 then omega7Field z else 0) = omega7Field z := by simp
  rw [hz22, hdiv2, partial3_zero, laplacian3_zero, sub_zero, add_zero, l2Inner3_zero_right,
    mul_zero, hite, neg_zero, zero_add, one_mul]
  exact l2Inner3_omega7CounterexamplePoint_ne_zero

/-- Off-shell counterexample showing `\label{eq47}` (`dπ^{00} = 0`) fails when `Ω_{(7)} ≠ 0`, even
on the full primary constraint surface. -/
theorem fundamentalDiff_piH00_erratum_counterexample :
    ∃ (z : PhaseSpace) (φ : 𝓢(Space3, ℝ)),
      omega0Field z = 0 ∧ omega1Field z = 0 ∧ (∀ i, omega2Field z i = 0) ∧
      omega3Field z = 0 ∧ omega4Field z = 0 ∧
      fundamentalDiff (gradPiH00 φ) z 1 0 0 0 0 0 0 ≠ 0 := by
  let z := omega7CounterexamplePoint
  let φ := omega7Field z
  rcases omega7CounterexamplePoint_primary with ⟨h0, h1, h2, h3, h4⟩
  refine ⟨z, φ, h0, h1, h2, h3, h4, ?_⟩
  rw [fundamentalDiff_piH00]
  intro heq
  exact l2Inner3_omega7CounterexamplePoint_ne_zero (by linarith)

/-- Off-shell counterexample showing `\label{eq48}` (`dπ^{0i} = 0`) fails when `Ω_{(8)}^{0i} ≠ 0`,
even on the full primary constraint surface
`Ω_{(0)} = Ω_{(1)} = Ω_{(2)}^{0i} = Λ_{(3)} = Λ^{(4)} = 0`. -/
theorem fundamentalDiff_piH0_erratum_counterexample :
    ∃ (z : PhaseSpace) (φ : 𝓢(Space3, ℝ)),
      omega0Field z = 0 ∧ omega1Field z = 0 ∧ (∀ i, omega2Field z i = 0) ∧
      omega3Field z = 0 ∧ omega4Field z = 0 ∧ omega6Field z = 0 ∧ omega7Field z = 0 ∧
      fundamentalDiff (gradPiH0 0 φ) z 1 0 0 0 0 0 0 ≠ 0 := by
  let z := omega8CounterexamplePoint
  let φ := omega8Field z 0
  rcases omega8CounterexamplePoint_primary with ⟨h0, h1, h2, h3, h4⟩
  have h6 : omega6Field z = 0 := by
    rw [omega6Field_apply]
    exact tracelessDiffTensor_trace
  have h7 : omega7Field z = 0 := by simp [z, omega8CounterexamplePoint, divDivField3_def]
  refine ⟨z, φ, h0, h1, h2, h3, h4, h6, h7, ?_⟩
  rw [fundamentalDiff_piH0]
  have hne : omega8Field z 0 ≠ 0 := by
    rw [omega8Field_apply]
    exact tracelessDiffTensor_divField3_0_ne_zero
  intro heq
  have hl2 : l2Inner3 (omega8Field z 0) (omega8Field z 0) = 0 := by linarith
  exact hne ((l2Inner3_self_eq_zero_iff (omega8Field z 0)).mp hl2)

/-- Off-shell counterexample showing `\label{eq49}` and `\label{eq54}` fail without
`+ (1/2) δ_{ij} Ω_{(7)} dt`, even on the full primary constraint surface. -/
theorem fundamentalDiff_piH_erratum_counterexample :
    ∃ (z : PhaseSpace) (φ : 𝓢(Space3, ℝ)),
      omega0Field z = 0 ∧ omega1Field z = 0 ∧ (∀ i, omega2Field z i = 0) ∧
      omega3Field z = 0 ∧ omega4Field z = 0 ∧
      fundamentalDiff (gradPiH 2 2 φ) z 1 0 0 0 0 0 0 ≠
        -(1 / 2 : ℝ) * 1 * l2Inner3 φ (partial3 2 (divField3 z.2.k 2) -
          laplacian3 (z.2.k.entry 2 2) + partial3 2 (divField3 z.2.k 2)) := by
  let z := omega7CounterexamplePoint
  let φ := omega7Field z
  rcases omega7CounterexamplePoint_primary with ⟨h0, h1, h2, h3, h4⟩
  refine ⟨z, φ, h0, h1, h2, h3, h4, ?_⟩
  rw [fundamentalDiff_piH_expanded]
  have hz22 : z.2.k.entry 2 2 = 0 := by
    simp [z, omega7CounterexamplePoint, tracelessDiffTensor]
  have hdiv2 : divField3 z.2.k 2 = 0 := by
    simp [z, omega7CounterexamplePoint, divField3_def, tracelessDiffTensor]
  have hite : (if (2 : Fin 3) = 2 then omega7Field z else 0) = omega7Field z := by simp
  rw [hz22, hdiv2, partial3_zero, laplacian3_zero, sub_zero, add_zero, l2Inner3_zero_right,
    mul_zero, hite, smul_zero, zero_add, one_mul, l2Inner3_smul_right]
  intro heq
  exact l2Inner3_omega7CounterexamplePoint_ne_zero (by linarith)

end

end Papers.arxiv_2302_07997

end
