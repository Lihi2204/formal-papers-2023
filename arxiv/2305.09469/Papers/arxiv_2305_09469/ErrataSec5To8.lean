module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Logarithm of
   multivector in real 3D Clifford algebras", arXiv:2305.09469,
   https://arxiv.org/abs/2305.09469. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09469.Cl03Coords
public import Papers.arxiv_2305_09469.Cl30Blades
public import Papers.arxiv_2305_09469.Cl21Cases
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Counterexamples and Refutations for Sections 5–8 Errata in `arXiv:2305.09469`

Formalizes compiling counterexamples on canonical `CliffordAlgebra (realCliffordForm p q)` and
`ℝ` carriers for the mathematical errata in Sections 5–8 of `arXiv:2305.09469` (Sections 2–4
appear in `ErrataCounterexamples`):

* **Section 5 `theorem3` & Examples 10–11** (`logarithm3D.tex:1236-1389`): `f₊ = 0` (`1 + e₁`),
  omitted `a_±^(2) < 0 ∧ s = 0` (`e₁`), coupled `D_paper21`
  (`exists_D_paper21_not_mem_range_exp`), `a_±^(2) = 0 ∧ s ≤ 0` (`0`, `-1`), Eqs. `(1263)/(1267)`
  `-a_±^(2) ≠ s`, Remark `|a_±^(2)| ≤ (a₀ ± a₁₂₃)²` (`e₁`, `e₁₂ ∈ range exp`), Example 10
  `f₋ = 4 ≠ 144`, Example 11 `2 / √35`, and printed `example11_L_paper`.
* **Section 6 Examples 12, 18 & cubic root** (`logarithm3D.tex:1434, 1513, 1523-1527`): Ex 12
  `e₁ - 2 e₁₂` vs `e₁ - 2 e₂₃`, Ex 18 sign error on `artanh(1/√2)`, and `Cl(3, 0)` `e₁` root.
* **Section 7 Example 19** (`logarithm3D.tex:1610`): `coeff3` of `arctanh A₁₉` is strictly
  negative (disproving `+0.0712752 e₃`).
* **Conclusion (`Cl(3, 0)` range)** (`logarithm3D.tex:1788-1792`): `e₁ ± e₁₂ ∉ Set.range exp`
  (`e1_add_e12_not_mem_range_exp_cl30`), yet `1 + e₁` has `a₊² + a₋² = 1 ≠ 0`,
  `a₀² + a₁₂₃² = 1 ≠ 0`, and `1 + e₁ ∉ Set.range exp`.

## Main declarations

* `example11_A12Plus_paper`, `example11_L_paper`, `example12LogPaper`, `example18LogPaper`:
  literal paper expressions exhibiting the printed errata.
* `erratum_sec5_theorem3_boundaries`, `erratum_sec5_examples10_11`, `erratum_sec6_roots`,
  `erratum_sec7_example19`, `erratum_sec8_cl30_range`: formal refutations on canonical carriers.
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti Filter Topology

attribute [local instance] TauCeti.normedAlgebraRatOfReal instCompleteSpaceRealClifford

private theorem c0_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff0 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a0 := by
  rw [Subsingleton.elim h1 h2, coeff0_ofCoeffs]
private theorem c1_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff1 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a1 := by
  rw [Subsingleton.elim h1 h2, coeff1_ofCoeffs]
private theorem c2_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff2 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a2 := by
  rw [Subsingleton.elim h1 h2, coeff2_ofCoeffs]
private theorem c3_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff3 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a3 := by
  rw [Subsingleton.elim h1 h2, coeff3_ofCoeffs]
private theorem c12_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff12 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a12 := by
  rw [Subsingleton.elim h1 h2, coeff12_ofCoeffs]
private theorem c13_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff13 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a13 := by
  rw [Subsingleton.elim h1 h2, coeff13_ofCoeffs]
private theorem c23_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff23 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a23 := by
  rw [Subsingleton.elim h1 h2, coeff23_ofCoeffs]
private theorem c123_ofC {p q : ℕ} {h1 h2 : p + q = 3} (a0 a1 a2 a3 a12 a13 a23 a123 : ℝ) :
    coeff123 h1 (ofCoeffs h2 a0 a1 a2 a3 a12 a13 a23 a123) = a123 := by
  rw [Subsingleton.elim h1 h2, coeff123_ofCoeffs]

/-! ### Section 5 Errata: `Cl(2, 1)` Existence Boundaries and Examples 10–11 -/

section Section5Errata

/-- **Section 5 `theorem3` boundary & remark errata (`logarithm3D.tex:1236, 1251-1252, 1263,
1267, 1269-1270, 1282, 1336, 1341-1342`)**:
1. `1 + e₁` has `f₊ = 0 ≥ 0` and `f₋ = 0 ≥ 0`, yet lies outside `Set.range NormedSpace.exp`.
2. `e₁` has `a₊^(2) < 0, a₀ + a₁₂₃ = 0` (omitted from `1252/1270`), outside `Set.range exp`.
3. `D_paper21` permits non-existent logarithms (`exists_D_paper21_not_mem_range_exp`).
4. Remark `|a_±^(2)| ≤ (a₀ ± a₁₂₃)²` fails on `e₁` and even on `e₁₂ ∈ Set.range exp`.
5. Condition `-a₊^(2) = a₀ + a₁₂₃` (`1263/1267`) holds both inside `Set.range exp` (`4 + 2 e₁`)
   and outside `Set.range exp` (`1/2 + (√2/2) e₁`, where `f₊ < 0`).
6. When `a₊^(2) = 0` (`1251, 1341-1342`), `0` (`a₀ + a₁₂₃ = 0`, `D_plus21`) has no finite log,
   while `-1` (`a₀ + a₁₂₃ < 0`) does lie in `Set.range NormedSpace.exp`. -/
theorem erratum_sec5_theorem3_boundaries :
    let A0 : CliffordAlgebra (realCliffordForm 2 1) := 1 + e1 (by decide)
    let Ae1 : CliffordAlgebra (realCliffordForm 2 1) := e1 (by decide)
    let Ae12 : CliffordAlgebra (realCliffordForm 2 1) := e12 (by decide)
    let A_pos : CliffordAlgebra (realCliffordForm 2 1) := (4 : ℝ) • 1 + (2 : ℝ) • e1 (by decide)
    let A_neg : CliffordAlgebra (realCliffordForm 2 1) :=
      (1 / 2 : ℝ) • 1 + (Real.sqrt 2 / 2 : ℝ) • e1 (by decide)
    (0 ≤ fPlus21 A0 ∧ 0 ≤ fMinus21 A0 ∧ fPlus21 A0 = 0 ∧ A0 ∉ Set.range NormedSpace.exp) ∧
      (aPlusSq21 Ae1 < 0 ∧ coeff0 (by decide) Ae1 + coeff123 (by decide) Ae1 = 0 ∧
        aMinusSq21 Ae1 < 0 ∧ coeff0 (by decide) Ae1 - coeff123 (by decide) Ae1 = 0 ∧
        Ae1 ∉ Set.range NormedSpace.exp) ∧
      (∃ A : CliffordAlgebra (realCliffordForm 2 1),
        0 < fPlus21 A ∧ 0 < fMinus21 A ∧ aPlusSq21 A = 0 ∧
        coeff0 (by decide) A + coeff123 (by decide) A < 0 ∧ D_paper21 A ∧
        A ∉ Set.range NormedSpace.exp) ∧
      (|aPlusSq21 Ae1| > (coeff0 (by decide) Ae1 + coeff123 (by decide) Ae1) ^ 2 ∧
        Ae12 ∈ Set.range NormedSpace.exp ∧
        |aPlusSq21 Ae12| > (coeff0 (by decide) Ae12 + coeff123 (by decide) Ae12) ^ 2) ∧
      (-aPlusSq21 A_pos = coeff0 (by decide) A_pos + coeff123 (by decide) A_pos ∧
        0 < fPlus21 A_pos ∧ A_pos ∈ Set.range NormedSpace.exp ∧
        -aPlusSq21 A_neg = coeff0 (by decide) A_neg + coeff123 (by decide) A_neg ∧
        fPlus21 A_neg < 0 ∧ A_neg ∉ Set.range NormedSpace.exp) ∧
      ((aPlusSq21 (0 : CliffordAlgebra (realCliffordForm 2 1)) = 0 ∧
          coeff0 (p := 2) (q := 1) (by decide) 0 +
            coeff123 (p := 2) (q := 1) (by decide) 0 = 0 ∧
          D_plus21 (0 : CliffordAlgebra (realCliffordForm 2 1)) ∧
          (0 : CliffordAlgebra (realCliffordForm 2 1)) ∉ Set.range NormedSpace.exp) ∧
        (aPlusSq21 (-1 : CliffordAlgebra (realCliffordForm 2 1)) = 0 ∧
          coeff0 (p := 2) (q := 1) (by decide) (-1) +
            coeff123 (p := 2) (q := 1) (by decide) (-1) < 0 ∧
          (-1 : CliffordAlgebra (realCliffordForm 2 1)) ∈ Set.range NormedSpace.exp)) := by
  intro A0 Ae1 Ae12 A_pos A_neg
  have haPM21 : ∀ a0 a1 a12 a123 : ℝ,
      aPlusSq21 (ofCoeffs (by decide) a0 a1 0 0 a12 0 0 a123) = -a1 ^ 2 + a12 ^ 2 ∧
      aMinusSq21 (ofCoeffs (by decide) a0 a1 0 0 a12 0 0 a123) = -a1 ^ 2 + a12 ^ 2 :=
    fun a0 a1 a12 a123 ↦
      ⟨by rw [aPlusSq21_eq]; simp only [c1_ofC, c2_ofC, c3_ofC, c12_ofC, c13_ofC, c23_ofC]; ring,
       by rw [aMinusSq21_eq]; simp only [c1_ofC, c2_ofC, c3_ofC, c12_ofC, c13_ofC, c23_ofC]; ring⟩
  have hA0 : A0 = ofCoeffs (by decide) 1 1 0 0 0 0 0 0 := by simp [A0, ofCoeffs_def]
  have hAe1 : Ae1 = ofCoeffs (by decide) 0 1 0 0 0 0 0 0 := by simp [Ae1, ofCoeffs_def]
  have hAe12 : Ae12 = ofCoeffs (by decide) 0 0 0 0 1 0 0 0 := by simp [Ae12, ofCoeffs_def]
  have hAp : A_pos = ofCoeffs (by decide) 4 2 0 0 0 0 0 0 := by
    simp [A_pos, ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
  have hAn : A_neg = ofCoeffs (by decide) (1 / 2) (Real.sqrt 2 / 2) 0 0 0 0 0 0 := by
    simp [A_neg, ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
  have hZero : (0 : CliffordAlgebra (realCliffordForm 2 1)) =
      ofCoeffs (by decide) 0 0 0 0 0 0 0 0 := by simp [ofCoeffs_def]
  have hNeg1 : (-1 : CliffordAlgebra (realCliffordForm 2 1)) =
      ofCoeffs (by decide) (-1) 0 0 0 0 0 0 0 := by
    simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one]
  have hc0_123 : ∀ {X : CliffordAlgebra (realCliffordForm 2 1)} {a0 a1 a12 a123 : ℝ},
      X = ofCoeffs (by decide) a0 a1 0 0 a12 0 0 a123 →
      coeff0 (by decide) X = a0 ∧ coeff123 (by decide) X = a123 := fun hX ↦ by
    rw [hX, coeff0_ofCoeffs, coeff123_ofCoeffs]; exact ⟨rfl, rfl⟩
  have hA0_a := haPM21 1 1 0 0; rw [← hA0] at hA0_a; norm_num at hA0_a
  have hAe1_a := haPM21 0 1 0 0; rw [← hAe1] at hAe1_a; norm_num at hAe1_a
  have hAe12_a := haPM21 0 0 1 0; rw [← hAe12] at hAe12_a; norm_num at hAe12_a
  have hAp_a := haPM21 4 2 0 0; rw [← hAp] at hAp_a; norm_num at hAp_a
  have hAn_a := haPM21 (1 / 2) (Real.sqrt 2 / 2) 0 0; rw [← hAn] at hAn_a
  ring_nf at hAn_a; rw [Real.sq_sqrt (by norm_num)] at hAn_a; norm_num at hAn_a
  have h0_a := haPM21 0 0 0 0; rw [← hZero] at h0_a; norm_num at h0_a
  have hm1_a := haPM21 (-1) 0 0 0; rw [← hNeg1] at hm1_a; norm_num at hm1_a
  have hA0_fP : fPlus21 A0 = 0 := by
    rw [fPlus21_def, hA0_a.1, (hc0_123 hA0).1, (hc0_123 hA0).2]; norm_num
  have hA0_fM : fMinus21 A0 = 0 := by
    rw [fMinus21_def, hA0_a.2, (hc0_123 hA0).1, (hc0_123 hA0).2]; norm_num
  have hAe12_mem : Ae12 ∈ Set.range NormedSpace.exp := by
    rw [cl21_mem_range_exp_iff, cl21Exists_def, cl21BlockExists_def, cl21BlockExists_def]
    exact ⟨Or.inl (by linarith only [hAe12_a.1]), Or.inl (by linarith only [hAe12_a.2])⟩
  have hAp_mem : A_pos ∈ Set.range NormedSpace.exp := by
    rw [cl21_mem_range_exp_iff, cl21Exists_def, cl21BlockExists_def, cl21BlockExists_def]
    have hc := hc0_123 hAp
    exact ⟨Or.inr (Or.inl ⟨by linarith only [hAp_a.1], by linarith only [hc.1, hc.2],
        by nlinarith only [hAp_a.1, hc.1, hc.2]⟩),
      Or.inr (Or.inl ⟨by linarith only [hAp_a.2], by linarith only [hc.1, hc.2],
        by nlinarith only [hAp_a.2, hc.1, hc.2]⟩)⟩
  have hAn_fP : fPlus21 A_neg = -(1 / 4) := by
    rw [fPlus21_def, hAn_a.1, (hc0_123 hAn).1, (hc0_123 hAn).2]; norm_num
  have hNeg1_mem : (-1 : CliffordAlgebra (realCliffordForm 2 1)) ∈ Set.range NormedSpace.exp :=
    ⟨Real.pi • e12 (by decide), by
      rw [exp_smul_of_sq_eq_neg_one (by
        rw [e12_sq, sigWeight_of_lt _ (by decide), sigWeight_of_lt _ (by decide)]; simp),
        Real.cos_pi, Real.sin_pi]; simp⟩
  have h0f : fPlus21 (0 : CliffordAlgebra (realCliffordForm 2 1)) = 0 := by
    rw [fPlus21_def, h0_a.1, (hc0_123 hZero).1, (hc0_123 hZero).2]; norm_num
  have hc1 := hc0_123 hAe1; have hc12 := hc0_123 hAe12
  have hcp := hc0_123 hAp; have hcn := hc0_123 hAn
  refine ⟨⟨hA0_fP.ge, hA0_fM.ge, hA0_fP, not_mem_range_exp_of_fPlus21_nonpos hA0_fP.le⟩,
    ⟨by linarith only [hAe1_a.1], by linarith only [hc1.1, hc1.2], by linarith only [hAe1_a.2],
      by linarith only [hc1.1, hc1.2],
      not_mem_range_exp_of_aPlusSq21_neg (by linarith only [hAe1_a.1])
        (by linarith only [hc1.1, hc1.2])⟩,
    exists_D_paper21_not_mem_range_exp,
    ⟨by rw [hAe1_a.1, hc1.1, hc1.2]; norm_num, hAe12_mem,
      by rw [hAe12_a.1, hc12.1, hc12.2]; norm_num⟩,
    ⟨by linarith only [hAp_a.1, hcp.1, hcp.2],
      by rw [fPlus21_def, hcp.1, hcp.2, hAp_a.1]; norm_num, hAp_mem,
      by linarith only [hAn_a.1, hcn.1, hcn.2], by linarith only [hAn_fP],
      not_mem_range_exp_of_fPlus21_nonpos (by linarith only [hAn_fP])⟩,
    ⟨⟨h0_a.1, by rw [(hc0_123 hZero).1, (hc0_123 hZero).2]; norm_num,
        by rw [D_plus21_def]; simp, not_mem_range_exp_of_fPlus21_nonpos h0f.le⟩,
      ⟨hm1_a.1, by rw [(hc0_123 hNeg1).1, (hc0_123 hNeg1).2]; norm_num, hNeg1_mem⟩⟩⟩

/-- Paper's printed `A_{1,2_+}` prefactor `2 / √35` in Example 11 (`logarithm3D.tex:1380`). -/
noncomputable def example11_A12Plus_paper : CliffordAlgebra (realCliffordForm 2 1) :=
  (2 / Real.sqrt 35 * (Real.pi - Real.arctan (Real.sqrt 35 / 2))) •
    ((1 + volI (p := 2) (q := 1) (by decide)) * vbvPart (p := 2) (q := 1) (by decide) example11_A)

/-- Definitional unfolding of `example11_A12Plus_paper`. -/
theorem example11_A12Plus_paper_def :
    example11_A12Plus_paper =
      (2 / Real.sqrt 35 * (Real.pi - Real.arctan (Real.sqrt 35 / 2))) •
        ((1 + volI (p := 2) (q := 1) (by decide)) *
          vbvPart (p := 2) (q := 1) (by decide) example11_A) := (rfl)

/-- Paper's printed logarithm family for Example 11 (`logarithm3D.tex:1387-1397`), featuring the
`3 √35 π` coefficient typo in `α₁` (`logarithm3D.tex:1389`). -/
noncomputable def example11_L_paper (x : ℝ) : CliffordAlgebra (realCliffordForm 2 1) :=
  let β := Real.arctan (Real.sqrt 35 / 2)
  ofCoeffs (p := 2) (q := 1) (by decide)
    ((1 / 2 : ℝ) * (Real.log x + Real.log (Real.sqrt 156)))
    (-(1 / 20 : ℝ) * (5 * Real.sqrt 3 * Real.pi - 3 * Real.sqrt 35 * Real.pi +
      2 * Real.sqrt 35 * β))
    (Real.pi / (2 * Real.sqrt 3) + 2 / Real.sqrt 35 * Real.pi - 2 / Real.sqrt 35 * β)
    (Real.sqrt (5 / 7) * Real.pi + 5 * Real.pi / (4 * Real.sqrt 3) - Real.sqrt (5 / 7) * β)
    (-Real.sqrt (5 / 7) * Real.pi + 5 * Real.pi / (4 * Real.sqrt 3) + Real.sqrt (5 / 7) * β)
    (Real.pi / (2 * Real.sqrt 3) - 2 / Real.sqrt 35 * Real.pi + 2 / Real.sqrt 35 * β)
    ((1 / 20 : ℝ) * (5 * Real.sqrt 3 * Real.pi + 2 * Real.sqrt 35 * Real.pi -
      2 * Real.sqrt 35 * β))
    (-(1 / 4 : ℝ) * (2 * Real.log x - Real.log 156))

/-- Definitional unfolding of `example11_L_paper`. -/
theorem example11_L_paper_def (x : ℝ) :
    example11_L_paper x =
      let β := Real.arctan (Real.sqrt 35 / 2)
      ofCoeffs (p := 2) (q := 1) (by decide)
        ((1 / 2 : ℝ) * (Real.log x + Real.log (Real.sqrt 156)))
        (-(1 / 20 : ℝ) * (5 * Real.sqrt 3 * Real.pi - 3 * Real.sqrt 35 * Real.pi +
          2 * Real.sqrt 35 * β))
        (Real.pi / (2 * Real.sqrt 3) + 2 / Real.sqrt 35 * Real.pi - 2 / Real.sqrt 35 * β)
        (Real.sqrt (5 / 7) * Real.pi + 5 * Real.pi / (4 * Real.sqrt 3) - Real.sqrt (5 / 7) * β)
        (-Real.sqrt (5 / 7) * Real.pi + 5 * Real.pi / (4 * Real.sqrt 3) + Real.sqrt (5 / 7) * β)
        (Real.pi / (2 * Real.sqrt 3) - 2 / Real.sqrt 35 * Real.pi + 2 / Real.sqrt 35 * β)
        ((1 / 20 : ℝ) * (5 * Real.sqrt 3 * Real.pi + 2 * Real.sqrt 35 * Real.pi -
          2 * Real.sqrt 35 * β))
        (-(1 / 4 : ℝ) * (2 * Real.log x - Real.log 156)) := (rfl)

/-- **Section 5 Examples 10–11 (`logarithm3D.tex:1357, 1380, 1389`)**:
`fMinus21 example10_A = 4 ≠ 144`, `example11_A12Plus_paper ≠ log21_A12Plus example11_A 0`, and
`exp (example11_L_paper x)` fails to converge to `example11_A` as `x → 0₊`. -/
theorem erratum_sec5_examples10_11 :
    fMinus21 example10_A = 4 ∧ fMinus21 example10_A ≠ 144 ∧
      example11_A12Plus_paper ≠ log21_A12Plus example11_A 0 ∧
      ¬ Tendsto (fun x : ℝ ↦ NormedSpace.exp (example11_L_paper x))
        (𝓝[>] 0) (𝓝 example11_A) := by
  have hw0 : sigWeight 2 1 (by decide) 0 = 1 := sigWeight_of_lt _ (by decide)
  have hw1 : sigWeight 2 1 (by decide) 1 = 1 := sigWeight_of_lt _ (by decide)
  have hw2 : sigWeight 2 1 (by decide) 2 = -1 := sigWeight_of_le _ (by decide)
  have hfM10 : fMinus21 example10_A = 4 := (example10_cl21 0 0 0 0 0 0).2.2.2.1
  obtain ⟨haP11, _⟩ := example11_cl21 0
  have h140 : Real.sqrt 140 = 2 * Real.sqrt 35 := by
    rw [show (140 : ℝ) = 2 ^ 2 * 35 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs35_pos : 0 < Real.sqrt 35 := by positivity
  have hA12P_ne : example11_A12Plus_paper ≠ log21_A12Plus example11_A 0 := by
    rw [example11_A12Plus_paper_def, log21_A12Plus_of_pos 0 (by linarith only [haP11]),
      show coeff0 (by decide) example11_A + coeff123 (by decide) example11_A = -4 by
        rw [example11_A_def, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num,
      haP11, h140, arctan2_of_neg_of_nonneg (by norm_num) (by positivity),
      show 2 * Real.sqrt 35 / (-4 : ℝ) = -(Real.sqrt 35 / 2) by ring, Real.arctan_neg]
    simp only [Int.cast_zero, mul_zero, add_zero]
    have hmul : (1 + volI (p := 2) (q := 1) (by decide)) *
        vbvPart (p := 2) (q := 1) (by decide) example11_A =
        ofCoeffs (by decide) 0 14 8 20 (-20) (-8) 14 0 := by
      rw [example11_A_def, vbvPart_ofCoeffs, ofCoeffs_def]
      simp only [add_mul, mul_add, one_mul, mul_smul_comm, volI_mul_e1, volI_mul_e2, volI_mul_e3,
        volI_mul_e12, volI_mul_e13, volI_mul_e23, hw0, hw1, hw2,
        map_zero, zero_add, add_zero, zero_smul]; module
    intro heq; have hc1 := congrArg (coeff1 (by decide)) heq
    rw [hmul, map_smul, map_smul, coeff1_ofCoeffs] at hc1; simp only [smul_eq_mul] at hc1
    have hθ_pos : 0 < Real.pi + -Real.arctan (Real.sqrt 35 / 2) := by
      linarith only [Real.arctan_lt_pi_div_two (Real.sqrt 35 / 2), Real.pi_pos]
    have hc_eq : 2 / Real.sqrt 35 = (2 * Real.sqrt 35)⁻¹ := by
      nlinarith only [mul_pos hθ_pos (by norm_num : (0 : ℝ) < 14), hc1]
    have hc4 : (2 / Real.sqrt 35) * (2 * Real.sqrt 35) = 4 := by
      field_simp [hs35_pos.ne']; ring
    rw [hc_eq, inv_mul_cancel₀ (by positivity)] at hc4; norm_num at hc4
  have hnot_lim : ¬ Tendsto (fun x : ℝ ↦ NormedSpace.exp (example11_L_paper x))
      (𝓝[>] 0) (𝓝 example11_A) := by
    intro hlim
    let M_A : Matrix (Fin 2) (Fin 2) ℝ := (cl21EquivMatProd example11_A).1
    let M_paper : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ (cl21EquivMatProd (example11_L_paper x)).1
    have hM_const : ∀ x : ℝ, M_paper x = M_paper 1 := fun x ↦ by
      have hsub := congrArg (fun z ↦ (cl21EquivMatProd z).1)
        (show example11_L_paper x - example11_L_paper 1 =
            ((1 / 2 : ℝ) * Real.log x) • (1 - volI (p := 2) (q := 1) (by decide)) by
          rw [example11_L_paper_def, example11_L_paper_def, ofCoeffs_def, ofCoeffs_def]
          simp only [Real.log_one, zero_add, mul_zero, Algebra.algebraMap_eq_smul_one]; module)
      simp only [map_sub, map_smul, map_one, cl21EquivMatProd_volI, Prod.fst_sub, Prod.smul_fst,
        Prod.fst_one, sub_self, smul_zero] at hsub; exact sub_eq_zero.mp hsub
    have hcont1 : Continuous (fun z : CliffordAlgebra (realCliffordForm 2 1) ↦
        (cl21EquivMatProd z).1) :=
      continuous_fst.comp cl21EquivMatProd.toLinearMap.continuous_of_finiteDimensional
    have hexp_eq : NormedSpace.exp (M_paper 1) = M_A :=
      tendsto_nhds_unique tendsto_const_nhds <|
        ((hcont1.continuousAt.tendsto.comp hlim).congr fun x ↦
          cl21EquivMatProd_fst_exp _).congr fun x ↦ by
            change NormedSpace.exp (M_paper x) = _; rw [hM_const x]
    let β := Real.arctan (Real.sqrt 35 / 2); let θ := Real.pi - β
    have hs35_sq : Real.sqrt 35 ^ 2 = 35 := Real.sq_sqrt (by norm_num)
    have hs3_pos : 0 < Real.sqrt 3 := by positivity
    have h57 : Real.sqrt (5 / 7) = 5 / Real.sqrt 35 := by
      rw [show (5 / 7 : ℝ) = 5 ^ 2 / 35 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have he12_mat : (cl21EquivMatProd (e12 (p := 2) (q := 1) (by decide))).1 =
        !![0, 1; -1, 0] := by
      rw [e12_def, map_mul, Prod.fst_mul, cl21EquivMatProd_e1, cl21EquivMatProd_e2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have he13_mat : (cl21EquivMatProd (e13 (p := 2) (q := 1) (by decide))).1 =
        !![0, -1; -1, 0] := by
      rw [e13_def, map_mul, Prod.fst_mul, cl21EquivMatProd_e1, cl21EquivMatProd_e3]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have he23_mat : (cl21EquivMatProd (e23 (p := 2) (q := 1) (by decide))).1 =
        !![1, 0; 0, -1] := by
      rw [e23_def, map_mul, Prod.fst_mul, cl21EquivMatProd_e2, cl21EquivMatProd_e3]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    let μ := (1 / 2 : ℝ) * Real.log 156
    let Y : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(7 / Real.sqrt 35) * θ + Real.sqrt 35 * Real.pi / 20, -(6 / Real.sqrt 35) * θ;
         (14 / Real.sqrt 35) * θ, -((7 / Real.sqrt 35) * θ + Real.sqrt 35 * Real.pi / 20)]
    have hM1_eq : M_paper 1 = μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Y := by
      have hlog156 : Real.log (Real.sqrt 156) = (1 / 2 : ℝ) * Real.log 156 := by
        rw [Real.log_sqrt (by norm_num)]; ring
      dsimp [M_paper]; rw [example11_L_paper_def, ofCoeffs_def]
      simp only [Real.log_one, zero_add, map_add, map_smul, Algebra.algebraMap_eq_smul_one,
        map_one, Prod.fst_add, Prod.smul_fst, Prod.fst_one, cl21EquivMatProd_e1,
        cl21EquivMatProd_e2, cl21EquivMatProd_e3, he12_mat, he13_mat, he23_mat,
        cl21EquivMatProd_volI]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Y, μ, θ, β, h57, hlog156]; field_simp [hs35_pos.ne', hs3_pos.ne']; ring_nf)
      · rw [hs35_sq]; ring
      · rw [hs35_sq]; ring
    have hY_tr : Y.trace = 0 := by simp [Y, Matrix.trace_fin_two]
    have hY_det : Y.det = θ ^ 2 - (7 / 10 : ℝ) * Real.pi * θ - (7 / 80 : ℝ) * Real.pi ^ 2 := by
      rw [Matrix.det_fin_two]; simp only [Y, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hs35_pos.ne']; ring_nf
      rw [show Real.sqrt 35 ^ 4 = (Real.sqrt 35 ^ 2) ^ 2 by ring, hs35_sq]; ring
    have hθ_pos : 0 < θ := by
      dsimp [θ]; linarith only [Real.arctan_lt_pi_div_two (Real.sqrt 35 / 2), Real.pi_pos]
    have hθ_lt : θ < 3 * Real.pi / 4 := by
      have hβ_gt : Real.pi / 4 < β := by
        dsimp [β]; rw [← Real.arctan_one, Real.arctan_lt_arctan_iff]
        have : (2 : ℝ) < Real.sqrt 35 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith only [this]
      dsimp [θ]; linarith only [hβ_gt]
    have hY_det_neg : Y.det < 0 := by rw [hY_det]; nlinarith only [hθ_pos, hθ_lt, Real.pi_pos]
    have hYsq : Y * Y = (-Y.det) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := mat2_traceless_sq hY_tr
    set b := Real.sqrt (-Y.det)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (neg_pos.mpr hY_det_neg)
    have hb_sq : b ^ 2 = -Y.det := Real.sq_sqrt (neg_pos.mpr hY_det_neg).le
    let U := b⁻¹ • Y
    have hU : U * U = 1 := by
      dsimp [U]; rw [smul_mul_assoc, mul_smul_comm, smul_smul, hYsq, smul_smul,
        show b⁻¹ * b⁻¹ * -Y.det = 1 by rw [← hb_sq]; field_simp [hb_pos.ne'], one_smul]
    have hexp_M : NormedSpace.exp (M_paper 1) =
        Real.exp μ • (Real.cosh b • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sinh b • U) := by
      rw [hM1_eq, Matrix.exp_add_of_commute _ _ ((Commute.one_left Y).smul_left μ),
        mat2_exp_smul_one, show Y = b • U by
          dsimp [U]; rw [smul_smul, mul_inv_cancel₀ hb_pos.ne', one_smul],
        mat2_exp_smul_of_sq_eq_one hU b, smul_mul_assoc, one_mul]
    have htr_pos : 0 < (NormedSpace.exp (M_paper 1)).trace := by
      rw [hexp_M, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_one, show U.trace = 0 from by simp [U, Matrix.trace_smul, hY_tr],
        smul_zero, add_zero, Fintype.card_fin]
      simp only [smul_eq_mul]; positivity
    have hMA_tr : M_A.trace = -8 := by
      dsimp [M_A]; rw [example11_A_def, ofCoeffs_def]
      simp only [map_add, map_smul, Algebra.algebraMap_eq_smul_one, map_one, Prod.fst_add,
        Prod.smul_fst, Prod.fst_one, cl21EquivMatProd_e1, cl21EquivMatProd_e2,
        cl21EquivMatProd_e3, he12_mat, he13_mat, he23_mat, cl21EquivMatProd_volI]
      simp [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_fin_two]; norm_num
    rw [hexp_eq, hMA_tr] at htr_pos; linarith only [htr_pos]
  exact ⟨hfM10, by rw [hfM10]; norm_num, hA12P_ne, hnot_lim⟩

end Section5Errata

/-! ### Sections 6, 7, and Conclusion Errata -/

section Section6To8Errata

/-- Paper's printed logarithm expression for Example 12 (`logarithm3D.tex:1435-1436`). -/
noncomputable def example12LogPaper : CliffordAlgebra (realCliffordForm 3 0) :=
  (Real.log 5 / 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) -
    (Real.pi / 2) • e23 rfl + Real.arctan (1 / 2) • volI rfl

/-- Definitional unfolding of `example12LogPaper`. -/
theorem example12LogPaper_def :
    example12LogPaper =
      (Real.log 5 / 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) -
        (Real.pi / 2) • e23 rfl + Real.arctan (1 / 2) • volI rfl := (rfl)

/-- Paper's printed logarithm expression for Example 18 (`logarithm3D.tex:1511-1514`). -/
noncomputable def example18LogPaper : CliffordAlgebra (realCliffordForm 2 1) :=
  (Real.log 2 / 2) • (1 : CliffordAlgebra (realCliffordForm 2 1)) -
    ((Real.sqrt 2)⁻¹ * Real.artanh ((Real.sqrt 2)⁻¹)) • (e1 (by decide) + e13 (by decide))

/-- Definitional unfolding of `example18LogPaper`. -/
theorem example18LogPaper_def :
    example18LogPaper =
      (Real.log 2 / 2) • (1 : CliffordAlgebra (realCliffordForm 2 1)) -
        ((Real.sqrt 2)⁻¹ * Real.artanh ((Real.sqrt 2)⁻¹)) •
          (e1 (by decide) + e13 (by decide)) := (rfl)

/-- **Section 6 Examples 12, 18, and cubic root (`logarithm3D.tex:1434, 1513, 1523-1527`)**:
1. In `Cl(3, 0)`, `detCoeff (e₁ - 2 e₁₂) = 9 ≠ 25` and
   `exp example12LogPaper = e₁ - 2 e₂₃ ≠ e₁ - 2 e₁₂` (and square of half-log `≠ e₁ - 2 e₁₂`).
2. In `Cl(2, 1)`, `exp example18LogPaper = 2 - e₁ - e₁₃ ≠ 2 + e₁ + e₁₃`.
3. In `Cl(3, 0)`, `exp ((π/2) • e₁) ≠ e₁`, `exp ((π/6) • e₁) ≠ (1/2)(√3 + e₁)`, and
   `((1/2)(√3 + e₁))^3 ≠ e₁`. -/
theorem erratum_sec6_roots :
    let A12 : CliffordAlgebra (realCliffordForm 3 0) := e1 rfl - (2 : ℝ) • e12 rfl
    let A12' : CliffordAlgebra (realCliffordForm 3 0) := e1 rfl - (2 : ℝ) • e23 rfl
    let A18 : CliffordAlgebra (realCliffordForm 2 1) := 2 + e1 (by decide) + e13 (by decide)
    let R3 : CliffordAlgebra (realCliffordForm 3 0) :=
      (1 / 2 : ℝ) • (Real.sqrt 3 • (1 : CliffordAlgebra (realCliffordForm 3 0)) + e1 rfl)
    (detCoeff rfl A12 = 9 ∧ detCoeff rfl A12 ≠ 25 ∧
        NormedSpace.exp example12LogPaper = A12' ∧ A12' ≠ A12 ∧
        NormedSpace.exp ((1 / 2 : ℝ) • example12LogPaper) ^ 2 ≠ A12) ∧
      (NormedSpace.exp example18LogPaper = 2 - e1 (by decide) - e13 (by decide) ∧
        2 - e1 (by decide) - e13 (by decide) ≠ A18) ∧
      (NormedSpace.exp ((Real.pi / 2) • e1 (p := 3) (q := 0) rfl) ≠ e1 (p := 3) (q := 0) rfl ∧
        NormedSpace.exp ((1 / 3 : ℝ) • ((Real.pi / 2) • e1 (p := 3) (q := 0) rfl)) ≠ R3 ∧
        R3 ^ 3 ≠ e1 (p := 3) (q := 0) rfl) := by
  intro A12 A12' A18 R3
  have hw30 : ∀ k : Fin 3, sigWeight 3 0 rfl k = 1 := fun k ↦ sigWeight_of_lt _ (by omega)
  have hA12_coe : A12 = ofCoeffs rfl 0 1 0 0 (-2) 0 0 0 := by
    simp [A12, ofCoeffs_def, sub_eq_add_neg]
  have hdet12 : detCoeff rfl A12 = 9 := by
    rw [hA12_coe, detCoeff_eq, dotPart_eq, wedgeScalar_def]
    simp only [c0_ofC, c1_ofC, c2_ofC, c3_ofC, c12_ofC, c13_ofC, c23_ofC, c123_ofC, hw30]
    norm_num
  have h12_exp : NormedSpace.exp example12LogPaper = A12' := by
    have hcomm2 : Commute ((Real.log 5 / 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) -
        (Real.pi / 2) • e23 rfl) (Real.arctan (1 / 2) • volI rfl) :=
      (((Commute.one_left _).smul_left _).sub_left
        ((commute_volI rfl _).symm.smul_left _)).smul_right _
    have hs5_ne : Real.sqrt 5 ≠ 0 := by positivity
    rw [example12LogPaper_def, NormedSpace.exp_add_of_commute hcomm2, sub_eq_add_neg,
      NormedSpace.exp_add_of_commute (((Commute.one_left _).smul_left _).neg_right), ← neg_smul,
      NormedSpace.exp_real_smul_one, exp_smul_of_sq_eq_neg_one (e23_sq_neg_one rfl hI_30),
      exp_smul_of_sq_eq_neg_one (volI_sq_neg_one rfl hI_30), div_eq_mul_inv, Real.exp_mul,
      Real.exp_log (by norm_num), ← one_div, ← Real.sqrt_eq_rpow, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_arctan, Real.sin_arctan,
      show Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) = Real.sqrt 5 / 2 by
        rw [show (1 : ℝ) + (1 / 2) ^ 2 = 5 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
          Real.sqrt_sq (by norm_num)]]
    simp only [zero_smul, zero_add, neg_smul, one_smul, smul_mul_assoc, mul_add, mul_smul_comm,
      mul_one, one_mul, mul_neg, neg_mul, show e23 (p := 3) (q := 0) rfl * volI rfl = -e1 rfl by
        rw [e23_mul_volI rfl, hw30 1, hw30 2]; simp, smul_neg, neg_neg, smul_smul]
    rw [show 1 / (Real.sqrt 5 / 2) * Real.sqrt 5 = 2 by field_simp [hs5_ne],
      show (1 / 2 : ℝ) / (Real.sqrt 5 / 2) * Real.sqrt 5 = 1 by field_simp [hs5_ne]]
    dsimp [A12']; module
  have hA12'_ne : A12' ≠ A12 := fun h ↦ by
    rw [show A12' = ofCoeffs rfl 0 1 0 0 0 0 (-2) 0 by simp [A12', ofCoeffs_def, sub_eq_add_neg],
      hA12_coe, ofCoeffs_inj] at h; norm_num at h
  have h18_exp : NormedSpace.exp example18LogPaper = 2 - e1 (by decide) - e13 (by decide) := by
    have hw0_21 : sigWeight 2 1 (by decide) 0 = 1 := sigWeight_of_lt _ (by decide)
    have hw2_21 : sigWeight 2 1 (by decide) 2 = -1 := sigWeight_of_le _ (by decide)
    let u := (Real.sqrt 2)⁻¹ • (e1 (p := 2) (q := 1) (by decide) + e13 (by decide))
    have hs2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hu_sq : u * u = 1 := by
      dsimp [u]; rw [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, mul_add,
        e1_sq, e13_sq, e1_mul_e13, e13_mul_e1, hw0_21, hw2_21]
      simp only [map_one, one_smul, mul_neg, mul_one, neg_neg]
      rw [show (1 + e3 (p := 2) (q := 1) (by decide)) + (-e3 (by decide) + 1) =
          (2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 2 1)) by rw [two_smul]; abel,
        smul_smul, show (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 by
          rw [← pow_two, inv_pow, hs2_sq]; norm_num, one_smul]
    have hmem : (Real.sqrt 2)⁻¹ ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith only [inv_pos.mpr hs2_pos],
        inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt (by norm_num)]; norm_num)⟩
    have h1sub : Real.sqrt (1 - ((Real.sqrt 2)⁻¹) ^ 2) = (Real.sqrt 2)⁻¹ := by
      rw [inv_pow, hs2_sq, show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_one, one_div]
    rw [show example18LogPaper = (Real.log 2 / 2) •
          (1 : CliffordAlgebra (realCliffordForm 2 1)) + (-Real.artanh (Real.sqrt 2)⁻¹) • u by
          rw [example18LogPaper_def, sub_eq_add_neg, ← neg_smul]; dsimp [u]; rw [smul_smul]
          congr 2; ring,
      NormedSpace.exp_add_of_commute (((Commute.one_left u).smul_left _).smul_right _),
      NormedSpace.exp_real_smul_one, exp_smul_of_sq_eq_one hu_sq,
      show Real.exp (Real.log 2 / 2) = Real.sqrt 2 by
        rw [div_eq_mul_inv, Real.exp_mul, Real.exp_log (by norm_num), ← one_div,
          ← Real.sqrt_eq_rpow],
      Real.cosh_neg, Real.cosh_artanh hmem, Real.sinh_neg, Real.sinh_artanh hmem, h1sub,
      show (1 : ℝ) / (Real.sqrt 2)⁻¹ = Real.sqrt 2 by rw [one_div, inv_inv],
      div_self (inv_ne_zero hs2_pos.ne'), mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
      smul_smul]
    dsimp [u]
    rw [smul_mul_assoc, one_mul, smul_smul, smul_smul, Real.mul_self_sqrt (by norm_num)]
    rw [show Real.sqrt 2 * -1 * (Real.sqrt 2)⁻¹ = -1 by field_simp [hs2_pos.ne'],
      show (2 : ℝ) • (1 : CliffordAlgebra (realCliffordForm 2 1)) = 2 by
        rw [two_smul, one_add_one_eq_two]]; module
  have h18_ne : 2 - e1 (by decide) - e13 (by decide) ≠ A18 := fun h ↦ by
    have h2 : (2 : CliffordAlgebra (realCliffordForm 2 1)) = (2 : ℝ) • 1 := by
      rw [two_smul, one_add_one_eq_two]
    rw [show 2 - e1 (p := 2) (q := 1) (by decide) - e13 (by decide) =
        ofCoeffs (by decide) 2 (-1) 0 0 0 (-1) 0 0 by
          rw [h2]; simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg],
      show A18 = ofCoeffs (by decide) 2 1 0 0 0 1 0 0 by
        dsimp [A18]; rw [h2]; simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one],
      ofCoeffs_inj] at h; norm_num at h
  have he1_30_sq : e1 (p := 3) (q := 0) rfl * e1 rfl = 1 := by rw [e1_sq, hw30 0, map_one]
  have he1_coe : e1 (p := 3) (q := 0) rfl = ofCoeffs rfl 0 1 0 0 0 0 0 0 := by simp [ofCoeffs_def]
  have hexp_e1_c0 : ∀ θ : ℝ, coeff0 (p := 3) (q := 0) rfl (NormedSpace.exp (θ • e1 rfl)) =
      Real.cosh θ := fun θ ↦ by
    rw [exp_smul_of_sq_eq_one he1_30_sq, show Real.cosh θ •
        (1 : CliffordAlgebra (realCliffordForm 3 0)) + Real.sinh θ • e1 rfl =
      ofCoeffs rfl (Real.cosh θ) (Real.sinh θ) 0 0 0 0 0 0 by
        simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one], coeff0_ofCoeffs]
  have h3_1 : NormedSpace.exp ((Real.pi / 2) • e1 rfl) ≠ e1 (p := 3) (q := 0) rfl := fun h ↦ by
    have hc := congrArg (coeff0 rfl) h; rw [hexp_e1_c0, he1_coe, coeff0_ofCoeffs] at hc
    linarith only [hc, Real.cosh_pos (Real.pi / 2)]
  have h3_2 : NormedSpace.exp ((1 / 3 : ℝ) • ((Real.pi / 2) • e1 rfl)) ≠ R3 := fun h ↦ by
    rw [smul_smul, show (1 / 3 : ℝ) * (Real.pi / 2) = Real.pi / 6 by ring] at h
    have hc := congrArg (coeff0 rfl) h
    rw [hexp_e1_c0, show R3 = ofCoeffs rfl (Real.sqrt 3 / 2) (1 / 2) 0 0 0 0 0 0 by
      dsimp [R3]
      simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul, div_eq_inv_mul],
      coeff0_ofCoeffs] at hc
    have hgt1 := Real.one_lt_cosh.mpr (div_ne_zero Real.pi_ne_zero (by norm_num : (6 : ℝ) ≠ 0))
    have hlt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith only [hc, hgt1, hlt2]
  have h3_3 : R3 ^ 3 ≠ e1 (p := 3) (q := 0) rfl := fun h ↦ by
    have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hR3_cub : R3 ^ 3 = (3 * Real.sqrt 3 / 4) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
        (5 / 4 : ℝ) • e1 rfl := by
      have hR3_sq : R3 * R3 = (1 : CliffordAlgebra (realCliffordForm 3 0)) +
          (Real.sqrt 3 / 2) • e1 rfl := by
        dsimp [R3]; simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
          he1_30_sq, smul_add, smul_smul]
        rw [show (1 / 2 : ℝ) * Real.sqrt 3 * (1 / 2 * Real.sqrt 3) = 3 / 4 by
          nlinarith only [hs3]]; module
      rw [pow_succ', pow_two, hR3_sq]; dsimp [R3]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, he1_30_sq,
        smul_add, smul_smul]
      rw [show Real.sqrt 3 / 2 * (1 / 2 * Real.sqrt 3) = 3 / 4 by nlinarith only [hs3]]; module
    have hc1 := congrArg (coeff1 rfl) h
    rw [hR3_cub, show (3 * Real.sqrt 3 / 4) • (1 : CliffordAlgebra (realCliffordForm 3 0)) +
        (5 / 4 : ℝ) • e1 rfl = ofCoeffs rfl (3 * Real.sqrt 3 / 4) (5 / 4) 0 0 0 0 0 0 by
      simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one], he1_coe, coeff1_ofCoeffs,
      coeff1_ofCoeffs] at hc1; norm_num at hc1
  exact ⟨⟨hdet12, by rw [hdet12]; norm_num, h12_exp, hA12'_ne, by
      rw [pow_two, ← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
      norm_num; exact h12_exp ▸ hA12'_ne⟩, ⟨h18_exp, h18_ne⟩, ⟨h3_1, h3_2, h3_3⟩⟩

/-- **Section 7 Example 19 (`logarithm3D.tex:1610`)**: for
`A₁₉ = -1 - 5 e₁ + 7 e₂ - 9 e₃ + 7 e₁₂ - 5 e₁₃ + 9 e₂₃ + 9 I` in `Cl(3, 0)`, both `1 + A₁₉` and
`1 - A₁₉` satisfy `theoremCl30_generic`, yet the `e₃` coefficient of
`arctanh A₁₉ = (1/2)(log(1 + A₁₉) - log(1 - A₁₉))` is strictly negative (disproving
`+0.0712752 e₃`). -/
theorem erratum_sec7_example19 :
    let A19 : CliffordAlgebra (realCliffordForm 3 0) :=
      ofCoeffs rfl (-1) (-5) 7 (-9) 7 (-5) 9 9
    NormedSpace.exp (log30Generic rfl (1 + A19) 0 0) = 1 + A19 ∧
      NormedSpace.exp (log30Generic rfl (1 - A19) 0 0) = 1 - A19 ∧
      coeff3 rfl ((2 : ℝ)⁻¹ •
        (log30Generic rfl (1 + A19) 0 0 - log30Generic rfl (1 - A19) 0 0)) < 0 := by
  intro A19
  let Ap : CliffordAlgebra (realCliffordForm 3 0) := 1 + A19
  let Am : CliffordAlgebra (realCliffordForm 3 0) := 1 - A19
  have hAp_coe : Ap = ofCoeffs rfl 0 (-5) 7 (-9) 7 (-5) 9 9 := by
    dsimp [Ap, A19]; simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one]; module
  have hAm_coe : Am = ofCoeffs rfl 2 5 (-7) 9 (-7) 5 (-9) (-9) := by
    dsimp [Am, A19]; simp [ofCoeffs_def, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]; module
  have hw : ∀ k : Fin 3, sigWeight 3 0 rfl k = 1 := fun k ↦ sigWeight_of_lt rfl (by omega)
  have hs73_pos : 0 < Real.sqrt 73 := by positivity
  have hs73_sq : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have ha_vals : ∀ X : CliffordAlgebra (realCliffordForm 3 0),
      dotPart rfl X = 0 → wedgeScalar rfl X = -73 →
      aPlus30 rfl X = Real.sqrt 73 ∧ aMinus30 rfl X = -Real.sqrt 73 := fun X hdX hwX ↦ by
    have hw_ne : (2 : ℝ) * (-73) ≠ 0 := by norm_num
    have hs146 : Real.sqrt ((0 : ℝ) ^ 2 + (2 * -73) ^ 2) = 146 := by
      rw [show (0 : ℝ) ^ 2 + (2 * -73) ^ 2 = 146 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine ⟨by rw [aPlus30_def]; dsimp only; rw [hdX, hwX]
               simp only [hw_ne, ↓reduceIte, hs146]; norm_num,
      by rw [aMinus30_def]; dsimp only; rw [hdX, hwX]; simp only [hw_ne, ↓reduceIte, hs146]
         rw [show Real.sqrt (0 + 146 : ℝ) = Real.sqrt 2 * Real.sqrt 73 by
           rw [zero_add, show (146 : ℝ) = 2 * 73 by norm_num, Real.sqrt_mul (by norm_num)]]
         field_simp [hs2_pos.ne', hs73_pos.ne']; rw [Real.sq_sqrt (by norm_num), hs73_sq]⟩
  obtain ⟨hap_p, ham_p⟩ := ha_vals Ap
    (by rw [hAp_coe, dotPart_eq]
        simp only [c1_ofC, c2_ofC, c3_ofC, c12_ofC, c13_ofC, c23_ofC, hw]; norm_num)
    (by rw [hAp_coe, wedgeScalar_def]
        simp only [c1_ofC, c2_ofC, c3_ofC, c12_ofC, c13_ofC, c23_ofC]; norm_num)
  obtain ⟨hap_m, ham_m⟩ := ha_vals Am
    (by rw [hAm_coe, dotPart_eq]
        simp only [c1_ofC, c2_ofC, c3_ofC, c12_ofC, c13_ofC, c23_ofC, hw]; norm_num)
    (by rw [hAm_coe, wedgeScalar_def]
        simp only [c1_ofC, c2_ofC, c3_ofC, c12_ofC, c13_ofC, c23_ofC]; norm_num)
  have ha_p : aPlus30 rfl Ap ^ 2 + aMinus30 rfl Ap ^ 2 = 146 := by
    rw [hap_p, ham_p, neg_sq, hs73_sq]; norm_num
  have ha_m : aPlus30 rfl Am ^ 2 + aMinus30 rfl Am ^ 2 = 146 := by
    rw [hap_m, ham_m, neg_sq, hs73_sq]; norm_num
  have hkPsq_p : kPlusSq30 rfl Ap = 227 - 18 * Real.sqrt 73 := by
    rw [kPlusSq30_def, hap_p, ham_p, hAp_coe, coeff0_ofCoeffs, coeff123_ofCoeffs]
    ring_nf; rw [hs73_sq]; ring
  have hkMsq_p : kMinusSq30 rfl Ap = 227 + 18 * Real.sqrt 73 := by
    rw [kMinusSq30_def, hap_p, ham_p, hAp_coe, coeff0_ofCoeffs, coeff123_ofCoeffs]
    ring_nf; rw [hs73_sq]; ring
  have hkPsq_m : kPlusSq30 rfl Am = 231 + 22 * Real.sqrt 73 := by
    rw [kPlusSq30_def, hap_m, ham_m, hAm_coe, coeff0_ofCoeffs, coeff123_ofCoeffs]
    ring_nf; rw [hs73_sq]; ring
  have hkMsq_m : kMinusSq30 rfl Am = 231 - 22 * Real.sqrt 73 := by
    rw [kMinusSq30_def, hap_m, ham_m, hAm_coe, coeff0_ofCoeffs, coeff123_ofCoeffs]
    ring_nf; rw [hs73_sq]; ring
  have hs73_gt8 : 8 < Real.sqrt 73 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs73_lt9 : Real.sqrt 73 < 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hkPsq_p_pos : 0 < kPlusSq30 rfl Ap := by rw [hkPsq_p]; linarith only [hs73_lt9]
  have hkMsq_p_pos : 0 < kMinusSq30 rfl Ap := by rw [hkMsq_p]; linarith only [hs73_pos]
  have hkPsq_m_pos : 0 < kPlusSq30 rfl Am := by rw [hkPsq_m]; linarith only [hs73_pos]
  have hkMsq_m_pos : 0 < kMinusSq30 rfl Am := by rw [hkMsq_m]; linarith only [hs73_lt9]
  have hbx_p : log30BisectorX rfl Ap ≠ 0 := by
    have hc0p : coeff0 rfl Ap = 0 := by rw [hAp_coe, coeff0_ofCoeffs]
    rw [log30BisectorX_def, kPlus30_def, kMinus30_def, hap_p, hc0p,
      add_zero, sub_zero, ← mul_sub]
    have hlt : kPlusSq30 rfl Ap < kMinusSq30 rfl Ap := by
      rw [hkPsq_p, hkMsq_p]; linarith only [hs73_pos]
    exact (mul_pos hs73_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hkPsq_p_pos.le hlt))).ne'
  have hbx_m : log30BisectorX rfl Am ≠ 0 := by
    have hc0m : coeff0 rfl Am = 2 := by rw [hAm_coe, coeff0_ofCoeffs]
    rw [log30BisectorX_def, kPlus30_def, kMinus30_def, hap_m, hc0m]; intro h0
    have hsq := congrArg (· ^ 2) (sub_eq_zero.mp h0)
    rw [mul_pow, mul_pow, Real.sq_sqrt hkMsq_m_pos.le, Real.sq_sqrt hkPsq_m_pos.le,
      hkMsq_m, hkPsq_m] at hsq
    ring_nf at hsq; rw [show Real.sqrt 73 ^ 3 = 73 * Real.sqrt 73 by rw [pow_succ, hs73_sq],
      hs73_sq] at hsq
    linarith only [hs73_pos, hsq]
  have hc3_vbv_p : coeff3 rfl (vbvPart rfl Ap) = -9 := by
    rw [show vbvPart rfl Ap = ofCoeffs rfl 0 (-5) 7 (-9) 7 (-5) 9 0 by
      rw [hAp_coe, vbvPart_ofCoeffs]; simp [ofCoeffs_def]; abel, coeff3_ofCoeffs]
  have hc3_Ivbv_p : coeff3 rfl (volI rfl * vbvPart rfl Ap) = -7 := by
    rw [show volI (p := 3) (q := 0) rfl * vbvPart rfl Ap =
        ofCoeffs rfl 0 (-9) (-5) (-7) (-9) (-7) (-5) 0 by
      rw [hAp_coe, vbvPart_ofCoeffs]
      simp only [mul_add, mul_smul_comm, volI_mul_e1, volI_mul_e2, volI_mul_e3, volI_mul_e12,
        volI_mul_e13, volI_mul_e23, hw 0, hw 1, hw 2, one_smul, smul_neg, ofCoeffs_def,
        map_zero, zero_smul, zero_add, add_zero]; module, coeff3_ofCoeffs]
  have hc3_u_p : coeff3 rfl (unitVbv30 rfl Ap) = -(8 / Real.sqrt 73) := by
    rw [unitVbv30_def, invZ30_def, ha_p, hap_p, ham_p, neg_smul, sub_neg_eq_add, smul_mul_assoc,
      add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, map_smul, map_add, map_smul, map_smul,
      hc3_vbv_p, hc3_Ivbv_p]
    simp only [smul_eq_mul]; field_simp [hs73_pos.ne']; rw [hs73_sq]; norm_num
  have hc3_Iu_p : coeff3 rfl (volI rfl * unitVbv30 rfl Ap) = (Real.sqrt 73)⁻¹ := by
    rw [unitVbv30_def, invZ30_def, ha_p, hap_p, ham_p, neg_smul, sub_neg_eq_add, smul_mul_assoc,
      mul_smul_comm, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, mul_add, mul_smul_comm,
      mul_smul_comm, ← mul_assoc (volI rfl), volI_sq_neg_one rfl hI_30, neg_one_mul, smul_neg,
      map_smul, map_add, map_neg, map_smul, map_smul, hc3_Ivbv_p, hc3_vbv_p]
    simp only [smul_eq_mul]; field_simp [hs73_pos.ne']; rw [hs73_sq]; norm_num
  have hc3_1 : coeff3 (p := 3) (q := 0) rfl 1 = 0 := by
    rw [show (1 : CliffordAlgebra (realCliffordForm 3 0)) = ofCoeffs rfl 1 0 0 0 0 0 0 0 by
      simp [ofCoeffs_def], coeff3_ofCoeffs]
  have hc3_I : coeff3 (p := 3) (q := 0) rfl (volI rfl) = 0 := by
    rw [show volI (p := 3) (q := 0) rfl = ofCoeffs rfl 0 0 0 0 0 0 0 1 by simp [ofCoeffs_def],
      coeff3_ofCoeffs]
  have hc3_log : ∀ (X : CliffordAlgebra (realCliffordForm 3 0)) (sgn : ℝ),
      0 < kPlusSq30 rfl X → 0 < kMinusSq30 rfl X → unitVbv30 rfl X = sgn • unitVbv30 rfl Ap →
      coeff3 rfl (log30Generic rfl X 0 0) = sgn * (Real.sqrt 73)⁻¹ *
        (-2 * Real.log (kPlusSq30 rfl X / kMinusSq30 rfl X) +
          (1 / 2 : ℝ) * Real.arctan2 (log30ArctanY rfl X) (log30ArctanX rfl X)) :=
    fun X sgn hkP hkM huX ↦ by
      rw [log30Generic_def, log30GenericS_def, log30GenericLog_def, log30GenericArctan_def,
        log30GenericI_def, huX, mul_smul_comm]
      simp only [Int.cast_zero, mul_zero, add_zero, map_add, map_smul, hc3_1, hc3_I, smul_zero,
        zero_add, hc3_u_p, hc3_Iu_p]
      rw [kPlus30_def, kMinus30_def, Real.log_sqrt hkP.le, Real.log_sqrt hkM.le,
        Real.log_div hkP.ne' hkM.ne']; simp only [smul_eq_mul]; ring
  have harc_p : Real.arctan2 (log30ArctanY rfl Ap) (log30ArctanX rfl Ap) =
      Real.arctan (18 * Real.sqrt 73 / 65) - Real.pi := by
    rw [show log30ArctanX rfl Ap = -65 by
        rw [log30ArctanX_def, hap_p, ham_p, hAp_coe, coeff0_ofCoeffs, coeff123_ofCoeffs]
        ring_nf; rw [hs73_sq]; norm_num,
      show log30ArctanY rfl Ap = -18 * Real.sqrt 73 by
        rw [log30ArctanY_def, hap_p, ham_p, hAp_coe, coeff0_ofCoeffs, coeff123_ofCoeffs]; ring,
      arctan2_of_neg_of_neg (by norm_num) (by linarith only [hs73_pos])]; congr 2; ring
  have harc_m : Real.arctan2 (log30ArctanY rfl Am) (log30ArctanX rfl Am) =
      Real.pi - Real.arctan (14 * Real.sqrt 73 / 61) := by
    rw [show log30ArctanX rfl Am = -61 by
        rw [log30ArctanX_def, hap_m, ham_m, hAm_coe, coeff0_ofCoeffs, coeff123_ofCoeffs]
        ring_nf; rw [hs73_sq]; norm_num,
      show log30ArctanY rfl Am = 14 * Real.sqrt 73 by
        rw [log30ArctanY_def, hap_m, ham_m, hAm_coe, coeff0_ofCoeffs, coeff123_ofCoeffs]; ring,
      arctan2_of_neg_of_nonneg (by norm_num) (by positivity),
      show (14 * Real.sqrt 73) / (-61 : ℝ) = -(14 * Real.sqrt 73 / 61) by ring, Real.arctan_neg]
    ring
  have hlog_gt : 1 / 3 < Real.log ((kPlusSq30 rfl Ap * kPlusSq30 rfl Am) /
      (kMinusSq30 rfl Ap * kMinusSq30 rfl Am)) := by
    have h1 := Real.add_one_le_exp (-1 / 3 : ℝ)
    rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring, Real.exp_neg] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 3 : ℝ)).le
    rw [mul_inv_cancel₀ (Real.exp_pos (1 / 3 : ℝ)).ne'] at hmul
    rw [← Real.log_exp (1 / 3 : ℝ)]
    refine Real.log_lt_log (Real.exp_pos _) ?_
    calc Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by linarith only [hmul]
      _ < (kPlusSq30 rfl Ap * kPlusSq30 rfl Am) / (kMinusSq30 rfl Ap * kMinusSq30 rfl Am) := by
        rw [lt_div_iff₀ (mul_pos hkMsq_p_pos hkMsq_m_pos), hkPsq_p, hkPsq_m, hkMsq_p, hkMsq_m]
        nlinarith only [hs73_sq, hs73_gt8]
  have harctan_lt : Real.arctan (18 * Real.sqrt 73 / 65) -
      Real.arctan (14 * Real.sqrt 73 / 61) < Real.pi / 6 := by
    have hpi3 : Real.arctan (Real.sqrt 3) = Real.pi / 3 := by
      rw [← Real.tan_pi_div_three, Real.arctan_tan (by linarith only [Real.pi_pos])
        (by linarith only [Real.pi_pos])]
    have h2 : Real.pi / 3 < Real.arctan (14 * Real.sqrt 73 / 61) := by
      rw [← hpi3, Real.arctan_lt_arctan_iff]
      have hrt3 : Real.sqrt 3 < 112 / 61 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith only [hrt3, hs73_gt8]
    linarith only [Real.arctan_lt_pi_div_two (18 * Real.sqrt 73 / 65), h2]
  have hinv_eq : invZ30 rfl Am = invZ30 rfl Ap := by
    rw [invZ30_def, invZ30_def, ha_p, ha_m, hap_p, hap_m, ham_p, ham_m]
  have hvbv_neg : vbvPart rfl Am = -vbvPart rfl Ap := by
    rw [hAp_coe, hAm_coe, vbvPart_ofCoeffs, vbvPart_ofCoeffs]; module
  refine ⟨theoremCl30_generic rfl hI_30 (by rw [ha_p]; norm_num)
      hkPsq_p_pos.ne' hkMsq_p_pos.ne' (Or.inl hbx_p) 0 0,
    theoremCl30_generic rfl hI_30 (by rw [ha_m]; norm_num)
      hkPsq_m_pos.ne' hkMsq_m_pos.ne' (Or.inl hbx_m) 0 0, ?_⟩
  rw [map_smul, map_sub, hc3_log Ap 1 hkPsq_p_pos hkMsq_p_pos (one_smul _ _).symm,
    hc3_log Am (-1) hkPsq_m_pos hkMsq_m_pos (by
      rw [unitVbv30_def, unitVbv30_def, hinv_eq, hvbv_neg, mul_neg, neg_one_smul]),
    harc_p, harc_m, smul_eq_mul,
    show (2 : ℝ)⁻¹ * (1 * (Real.sqrt 73)⁻¹ *
        (-2 * Real.log (kPlusSq30 rfl Ap / kMinusSq30 rfl Ap) +
          1 / 2 * (Real.arctan (18 * Real.sqrt 73 / 65) - Real.pi)) -
        (-1 * (Real.sqrt 73)⁻¹ *
          (-2 * Real.log (kPlusSq30 rfl Am / kMinusSq30 rfl Am) +
            1 / 2 * (Real.pi - Real.arctan (14 * Real.sqrt 73 / 61))))) =
      (Real.sqrt 73)⁻¹ * ((1 / 4 : ℝ) * (Real.arctan (18 * Real.sqrt 73 / 65) -
        Real.arctan (14 * Real.sqrt 73 / 61)) -
        (Real.log (kPlusSq30 rfl Ap / kMinusSq30 rfl Ap) +
          Real.log (kPlusSq30 rfl Am / kMinusSq30 rfl Am))) by ring]
  refine mul_neg_of_pos_of_neg (inv_pos.mpr hs73_pos) ?_
  rw [← Real.log_mul (div_pos hkPsq_p_pos hkMsq_p_pos).ne'
    (div_pos hkPsq_m_pos hkMsq_m_pos).ne',
    show (kPlusSq30 rfl Ap / kMinusSq30 rfl Ap) * (kPlusSq30 rfl Am / kMinusSq30 rfl Am) =
      (kPlusSq30 rfl Ap * kPlusSq30 rfl Am) / (kMinusSq30 rfl Ap * kMinusSq30 rfl Am) by ring]
  linarith only [hlog_gt, harctan_lt, Real.pi_lt_four]

/-- **Conclusion `Cl(3, 0)` range (`logarithm3D.tex:1788-1792`)**: while
`e₁ ± e₁₂ ∉ Set.range NormedSpace.exp` (`e1_add_e12_not_mem_range_exp_cl30`), missing logarithms
in `Cl(3, 0)` are not confined to `(a₊² + a₋² = 0) ∧ (a₀² + a₁₂₃² = 0)`: `1 + e₁` satisfies
`a₊² + a₋² = 1 ≠ 0` and `a₀² + a₁₂₃² = 1 ≠ 0`, yet `detCoeff rfl (1 + e₁) = 0` and
`1 + e₁ ∉ Set.range NormedSpace.exp`. -/
theorem erratum_sec8_cl30_range :
    let A : CliffordAlgebra (realCliffordForm 3 0) := 1 + e1 rfl
    (e1 (p := 3) (q := 0) rfl + e12 rfl ∉ Set.range NormedSpace.exp ∧
        e1 (p := 3) (q := 0) rfl - e12 rfl ∉ Set.range NormedSpace.exp) ∧
      (aPlus30 rfl A ^ 2 + aMinus30 rfl A ^ 2 = 1 ∧
        coeff0 rfl A ^ 2 + coeff123 rfl A ^ 2 = 1 ∧
        detCoeff rfl A = 0 ∧ A ∉ Set.range NormedSpace.exp) := by
  intro A
  have hA : A = ofCoeffs rfl 1 1 0 0 0 0 0 0 := by simp [A, ofCoeffs_def]
  have hw : ∀ k : Fin 3, sigWeight 3 0 rfl k = 1 := fun k ↦ sigWeight_of_lt rfl (by omega)
  have hd : dotPart rfl A = 1 := by
    rw [hA, dotPart_eq]; simp only [c1_ofC, c2_ofC, c3_ofC, c12_ofC, c13_ofC, c23_ofC, hw]
    norm_num
  have hw0 : wedgeScalar rfl A = 0 := by
    rw [hA, wedgeScalar_def]; simp only [c1_ofC, c2_ofC, c3_ofC, c12_ofC, c13_ofC, c23_ofC]
    norm_num
  have haP : aPlus30 rfl A = 1 := by simp [aPlus30_def, hd, hw0]
  have haM : aMinus30 rfl A = 0 := by simp [aMinus30_def, hd, hw0]
  have hkM : kMinusSq30 rfl A = 0 := by
    rw [kMinusSq30_def, haP, haM, hA, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num
  have hdet : detCoeff rfl A = 0 := by
    rw [cl30_12_detCoeff_eq_factorized rfl hI_30, hkM, zero_mul]
  exact ⟨e1_add_e12_not_mem_range_exp_cl30,
    by rw [haP, haM]; norm_num, by rw [hA, coeff0_ofCoeffs, coeff123_ofCoeffs]; norm_num, hdet,
    fun h ↦ ((cl30_mem_range_exp_iff A).mp h) hdet⟩

end Section6To8Errata

end Papers.arxiv_2305_09469

end
