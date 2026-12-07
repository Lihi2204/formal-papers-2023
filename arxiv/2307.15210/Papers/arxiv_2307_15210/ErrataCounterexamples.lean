module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Bethan Turner, "Integrable
   scattering theory with higher derivative Hamiltonians", arXiv:2307.15210 (v1),
   https://arxiv.org/abs/2307.15210v1, DOI: https://doi.org/10.1140/epjp/s13360-023-04726-3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15210.CalogeroModels
public import Papers.arxiv_2307_15210.CalogeroMoserScattering
public import Papers.arxiv_2307_15210.Defs
public import Papers.arxiv_2307_15210.HigherChargeScattering
public import Papers.arxiv_2307_15210.LaxAndCharges
public import Papers.arxiv_2307_15210.QuantumOperators
public import Papers.arxiv_2307_15210.QuantumScattering

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2307_15210.EllipticAndExtra

/-!
# Counterexamples for Source Discrepancies in `arXiv:2307.15210v1`

Formal counterexamples on genuine carriers under all standing assumptions of `arXiv:2307.15210v1`,
supporting every entry in `Papers/arxiv_2307_15210/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_15210

open scoped InnerProductSpace Real Topology
open Filter

/-! ### 1. Printed $Q_3$ Lax $M$-Operators (`Calogero.tex:134–155`) -/

/-- Literal printed $Q_3$ Lax $M$-operator for the $A_2$-Calogero model (`Calogero.tex:134–147`),
retaining the duplicate `-i √g` in `m_i` and missing `-i √g` in `Z = g f₁ f₂ f₃`. -/
noncomputable def a2LaxM3CalogeroPaper (h : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let q := x.1
  let p := x.2
  let f1 := calogeroF (q 0 - q 1)
  let f2 := calogeroF (q 1 - q 2)
  let f3 := calogeroF (q 0 - q 2)
  let fp1 := calogeroFp (q 0 - q 1)
  let fp2 := calogeroFp (q 1 - q 2)
  let fp3 := calogeroFp (q 0 - q 2)
  let sg : ℂ := Complex.I * (Real.sqrt g : ℂ)
  let Z : ℂ := ((g * (f1 * f2 * f3) : ℝ) : ℂ)
  let m0 : ℂ := -sg * ((h (q 0 - q 1) * (p 0 + p 1) + h (q 0 - q 2) * (p 0 + p 2) : ℝ) : ℂ)
  let m1 : ℂ := -sg * ((h (q 1 - q 0) * (p 1 + p 0) + h (q 1 - q 2) * (p 1 + p 2) : ℝ) : ℂ)
  let m2 : ℂ := -sg * ((h (q 2 - q 0) * (p 2 + p 0) + h (q 2 - q 1) * (p 2 + p 1) : ℝ) : ℂ)
  sg • Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => m0
    | 0, 1 => (fp1 * (p 0 + p 1) : ℂ) - Z
    | 0, 2 => (fp3 * (p 0 + p 2) : ℂ) + Z
    | 1, 0 => (fp1 * (p 0 + p 1) : ℂ) + Z
    | 1, 1 => m1
    | 1, 2 => (fp2 * (p 1 + p 2) : ℂ) - Z
    | 2, 0 => (fp3 * (p 0 + p 2) : ℂ) - Z
    | 2, 1 => (fp2 * (p 1 + p 2) : ℂ) + Z
    | 2, 2 => m2

/-- Literal printed $Q_3$ Lax $M$-operator for the $A_2$-Calogero–Moser model
(`Calogero.tex:134–140, 149–155`). -/
noncomputable def a2LaxM3CMPaper (h : ℝ → ℝ) (g : ℝ) (x : PhaseSpace 3) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let q := x.1
  let p := x.2
  let f1 := calogeroMoserF (q 0 - q 1)
  let f2 := calogeroMoserF (q 1 - q 2)
  let f3 := calogeroMoserF (q 0 - q 2)
  let fp1 := calogeroMoserFp (q 0 - q 1)
  let fp2 := calogeroMoserFp (q 1 - q 2)
  let fp3 := calogeroMoserFp (q 0 - q 2)
  let c1 := Real.cosh (q 0 - q 1)
  let c2 := Real.cosh (q 1 - q 2)
  let c3 := Real.cosh (q 0 - q 2)
  let sg : ℂ := Complex.I * (Real.sqrt g : ℂ)
  let Z : ℂ := ((g * (f1 * f2 * f3) : ℝ) : ℂ)
  let Z1 : ℂ := Z * ((c1 * c3 : ℝ) : ℂ)
  let Z2 : ℂ := Z * ((c1 * c2 : ℝ) : ℂ)
  let Z3 : ℂ := Z * ((c3 * c2 : ℝ) : ℂ)
  let m1 : ℂ := sg * (((h (q 0 - q 2) ^ 2 / f3 ^ 2) * p 0 -
    (h (q 1 - q 2) ^ 2 / f2 ^ 2) * p 1 + (f3 ^ 2 - f2 ^ 2) * p 2 : ℝ) : ℂ)
  let m3 : ℂ := sg * (((h (q 0 - q 2) ^ 2 / f3 ^ 2) * p 2 -
    (h (q 0 - q 1) ^ 2 / f1 ^ 2) * p 1 + (f1 ^ 2 - f3 ^ 2) * p 0 : ℝ) : ℂ)
  sg • Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => m1
    | 0, 1 => (fp1 * (p 0 + p 1) : ℂ) - Z3
    | 0, 2 => (fp3 * (p 0 + p 2) : ℂ) + Z2
    | 1, 0 => (fp1 * (p 0 + p 1) : ℂ) + Z3
    | 1, 1 => 0
    | 1, 2 => (fp2 * (p 1 + p 2) : ℂ) - Z1
    | 2, 0 => (fp3 * (p 0 + p 2) : ℂ) - Z2
    | 2, 1 => (fp2 * (p 1 + p 2) : ℂ) + Z1
    | 2, 2 => m3

/-- Partially repaired $A_2$-CM $Q_3$ $M$-operator retaining only the printed sign reversal
`[f^2(q₁ - q₂) - f^2(q₁ - q₃)] p₁` in `m_3` (`Calogero.tex:153`). -/
noncomputable def a2LaxM3CMSignPaper (g : ℝ) (x : PhaseSpace 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  let q := x.1
  let p := x.2
  let f1 := calogeroMoserF (q 0 - q 1)
  let f2 := calogeroMoserF (q 1 - q 2)
  let f3 := calogeroMoserF (q 0 - q 2)
  let fp1 := calogeroMoserFp (q 0 - q 1)
  let fp2 := calogeroMoserFp (q 1 - q 2)
  let fp3 := calogeroMoserFp (q 0 - q 2)
  let c1 := Real.cosh (q 0 - q 1)
  let c2 := Real.cosh (q 1 - q 2)
  let c3 := Real.cosh (q 0 - q 2)
  let sg : ℂ := Complex.I * (Real.sqrt g : ℂ)
  let Z : ℂ := -sg * ((f1 * f2 * f3 : ℝ) : ℂ)
  let Z1 : ℂ := Z * ((c1 * c3 : ℝ) : ℂ)
  let Z2 : ℂ := Z * ((c1 * c2 : ℝ) : ℂ)
  let Z3 : ℂ := Z * ((c3 * c2 : ℝ) : ℂ)
  let m1 : ℂ := (((fp3 / f3) ^ 2 * p 0 - (fp2 / f2) ^ 2 * p 1 +
    (f3 ^ 2 - f2 ^ 2) * p 2 : ℝ) : ℂ)
  let m3 : ℂ := (((fp3 / f3) ^ 2 * p 2 - (fp1 / f1) ^ 2 * p 1 +
    (f1 ^ 2 - f3 ^ 2) * p 0 : ℝ) : ℂ)
  sg • Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => m1
    | 0, 1 => (fp1 * (p 0 + p 1) : ℂ) - Z3
    | 0, 2 => (fp3 * (p 0 + p 2) : ℂ) + Z2
    | 1, 0 => (fp1 * (p 0 + p 1) : ℂ) + Z3
    | 1, 1 => 0
    | 1, 2 => (fp2 * (p 1 + p 2) : ℂ) - Z1
    | 2, 0 => (fp3 * (p 0 + p 2) : ℂ) - Z2
    | 2, 1 => (fp2 * (p 1 + p 2) : ℂ) + Z1
    | 2, 2 => m3

private lemma linear_a2Q3_flow_props {f fp : ℝ → ℝ} (g : ℝ)
    (q₀ p₀ : EuclideanSpace ℝ (Fin 3))
    (hf : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q₀⟫_ℝ) ⟪a2Root j, q₀⟫_ℝ) :
    let v₀ := a2Q3GradP f g (q₀, p₀)
    let w₀ := -a2Q3GradQ f fp g (q₀, p₀)
    let q : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ q₀ + s • v₀
    let p : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ p₀ + s • w₀
    A2Q3FlowODE f fp g q p 0 ∧
      (∀ j : Fin 3, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) ⟪a2Root j, v₀⟫_ℝ 0) ∧
      HasDerivAt (fun s ↦ comCoord (q s, p s)) (2 * a2Q2 f g (q 0, p 0)) 0 := by
  intro v₀ w₀ q p
  have hq : HasDerivAt q v₀ 0 :=
    ((hasDerivAt_const (0 : ℝ) q₀).add ((hasDerivAt_id' (0 : ℝ)).smul_const v₀)).congr_deriv
      (by simp)
  have hp : HasDerivAt p w₀ 0 :=
    ((hasDerivAt_const (0 : ℝ) p₀).add ((hasDerivAt_id' (0 : ℝ)).smul_const w₀)).congr_deriv
      (by simp)
  have hq0 : q 0 = q₀ := by simp [q]
  have hp0 : p 0 = p₀ := by simp [p]
  have hode : A2Q3FlowODE f fp g q p 0 := by
    have hfq : ∀ j : Fin 3, HasDerivAt f (fp ⟪a2Root j, q 0⟫_ℝ) ⟪a2Root j, q 0⟫_ℝ := by
      simpa only [hq0] using hf
    rw [a2Q3FlowODE_iff_hamiltonianVectorField g hfq, hamiltonianVectorField_a2Q3 g hfq]
    rw [hq0, hp0]; exact hq.prodMk hp
  have hrel : ∀ j : Fin 3, HasDerivAt (fun s ↦ ⟪a2Root j, q s⟫_ℝ) ⟪a2Root j, v₀⟫_ℝ 0 :=
    fun j ↦ (innerSL ℝ (a2Root j)).hasFDerivAt.comp_hasDerivAt 0 hq
  have hcom : HasDerivAt (fun s ↦ comCoord (q s, p s)) (2 * a2Q2 f g (q 0, p 0)) 0 := by
    have hsum := sum_a2Q3GradP f g (q₀, p₀)
    have heq : (fun s ↦ comCoord (q s, p s)) =
        fun s ↦ (∑ i : Fin 3, q₀ i) + s * (∑ i : Fin 3, v₀ i) := funext fun s ↦ by
      rw [comCoord_def]
      simp [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [heq]
    have h0 := (hasDerivAt_const (0 : ℝ) (∑ i : Fin 3, q₀ i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (∑ i : Fin 3, v₀ i))
    refine h0.congr_deriv ?_
    rw [hq0, hp0]
    change 0 + 1 * ∑ i : Fin 3, a2Q3GradP f g (q₀, p₀) i = 2 * a2Q2 f g (q₀, p₀)
    linarith
  exact ⟨hode, hrel, hcom⟩

private lemma not_isLaxPairAt_of_re_comm_ne_zero {f : ℝ → ℝ} {g : ℝ}
    {q p : ℝ → EuclideanSpace ℝ (Fin 3)} {M : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (i j : Fin 3) (hij : i < j)
    (hne : (Matrix.adCommutator (a2LaxL f g (q 0, p 0)) (M 0) i j).re ≠ 0) :
    ¬ Matrix.IsLaxPairAt (fun s ↦ a2LaxL f g (q s, p s)) M 0 := by
  intro hlax
  rw [Matrix.isLaxPairAt_iff, Matrix.hasEntryDerivAt_iff] at hlax
  have hd_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hlax i j)
  have hconst : (fun s ↦ (a2LaxL f g (q s, p s) i j).re) = fun _ ↦ 0 := funext fun s ↦ by
    change (anLaxMatrix f g (q s) (p s) i j).re = 0
    rw [anLaxMatrix_lt f g (q s) (p s) hij]
    simp [Complex.mul_re]
  have hd0 : HasDerivAt (fun s ↦ (a2LaxL f g (q s, p s) i j).re) 0 0 :=
    hconst ▸ hasDerivAt_const 0 (0 : ℝ)
  exact hne (by simpa [Function.comp_def] using (hd_re.unique hd0))

/-- Counterexample to the printed $A_2$-Calogero $Q_3$ Lax $M$-operator (`Calogero.tex:134–147`):
along an explicit `A2Q3FlowODE` trajectory through `(q₀, p₀)` with `g = 1`, `comCoord = 0`,
`a2Q1 = 0`, and `q₀ 2 < q₀ 1 < q₀ 0`, the repaired `a2LaxM3Calogero` satisfies `Matrix.IsLaxPairAt`
whereas the printed `a2LaxM3CalogeroPaper` fails it. -/
theorem calogero_q3_laxPaper_counterexample :
    let q₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, -1, -2]
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -3, 1]
    let q : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ q₀ + s • a2Q3GradP calogeroF 1 (q₀, p₀)
    let p : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ p₀ + s • (-a2Q3GradQ calogeroF calogeroFp 1 (q₀, p₀))
    (∀ i j : Fin 3, i < j → q 0 j < q 0 i) ∧ comCoord (q 0, p 0) = 0 ∧ a2Q1 (q 0, p 0) = 0 ∧
      A2Q3FlowODE calogeroF calogeroFp 1 q p 0 ∧
      Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroF 1 (q s, p s))
        (fun s ↦ a2LaxM3Calogero 1 (q s, p s)) 0 ∧
      ¬ Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroF 1 (q s, p s))
        (fun s ↦ a2LaxM3CalogeroPaper (fun x ↦ calogeroF x ^ 2) 1 (q s, p s)) 0 := by
  intro q₀ p₀ q p
  have hfq : ∀ j : Fin 3, HasDerivAt calogeroF (calogeroFp ⟪a2Root j, q₀⟫_ℝ) ⟪a2Root j, q₀⟫_ℝ := by
    intro j; match j with
    | 0 => rw [inner_a2Root_zero]; exact hasDerivAt_calogeroF (by simp [q₀]; norm_num)
    | 1 => rw [inner_a2Root_one]; exact hasDerivAt_calogeroF (by simp [q₀]; norm_num)
    | 2 => rw [inner_a2Root_two]; exact hasDerivAt_calogeroF (by simp [q₀]; norm_num)
  obtain ⟨hode, hrel, hcom⟩ := linear_a2Q3_flow_props 1 q₀ p₀ hfq
  have hord : ∀ i j : Fin 3, i < j → q 0 j < q 0 i := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [q, q₀] <;> norm_num
  have h01 : q 0 0 - q 0 1 ≠ 0 := by simp [q, q₀]; norm_num
  have h12 : q 0 1 - q 0 2 ≠ 0 := by simp [q, q₀]; norm_num
  have h02 : q 0 0 - q 0 2 ≠ 0 := by simp [q, q₀]; norm_num
  have hlax_rep : Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroF 1 (q s, p s))
      (fun s ↦ a2LaxM3Calogero 1 (q s, p s)) 0 :=
    (isLaxPairAt_a2LaxM3Calogero_iff one_pos
      (fun j ↦ ⟨_, hrel j⟩) h01 h12 h02 hcom).mpr hode
  have hne : (Matrix.adCommutator (a2LaxL calogeroF 1 (q 0, p 0))
      (a2LaxM3CalogeroPaper (fun x ↦ calogeroF x ^ 2) 1 (q 0, p 0)) 0 1).re ≠ 0 := by
    have hq0 : q 0 = q₀ := by simp [q]
    have hp0 : p 0 = p₀ := by simp [p]
    have hL00 : a2LaxL calogeroF 1 (q₀, p₀) 0 0 = (p₀ 0 : ℂ) := anLaxMatrix_diag _ _ _ _ 0
    have hL01 : a2LaxL calogeroF 1 (q₀, p₀) 0 1 =
        Complex.I * (Real.sqrt 1 : ℂ) * (calogeroF (q₀ 0 - q₀ 1) : ℂ) :=
      anLaxMatrix_lt _ _ _ _ (by decide)
    have hL02 : a2LaxL calogeroF 1 (q₀, p₀) 0 2 =
        Complex.I * (Real.sqrt 1 : ℂ) * (calogeroF (q₀ 0 - q₀ 2) : ℂ) :=
      anLaxMatrix_lt _ _ _ _ (by decide)
    have hL11 : a2LaxL calogeroF 1 (q₀, p₀) 1 1 = (p₀ 1 : ℂ) := anLaxMatrix_diag _ _ _ _ 1
    have hL21 : a2LaxL calogeroF 1 (q₀, p₀) 2 1 =
        -Complex.I * (Real.sqrt 1 : ℂ) * (calogeroF (q₀ 1 - q₀ 2) : ℂ) :=
      anLaxMatrix_gt _ _ _ _ (by decide)
    rw [hq0, hp0, Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_three, hL00, hL01, hL02, hL11, hL21]
    simp only [a2LaxM3CalogeroPaper, calogeroF_apply, calogeroFp_apply, q₀, p₀, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Real.sqrt_one]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, sub_zero, zero_sub, one_mul, add_zero, zero_add, neg_zero]
    norm_num
  refine ⟨hord, ?_, ?_, hode, hlax_rep, not_isLaxPairAt_of_re_comm_ne_zero 0 1 (by decide) hne⟩
  · simp [comCoord_def, Fin.sum_univ_three, q, q₀]; norm_num
  · simp [a2Q1_def, p, p₀]; norm_num

/-- Counterexample to the printed $A_2$-Calogero–Moser $Q_3$ Lax $M$-operator
(`Calogero.tex:134–140, 149–155`) and its reversed `m₃` sign (`Calogero.tex:153`): along an
explicit `A2Q3FlowODE` trajectory with `g = 1`, `comCoord = 0`, `a2Q1 = 0`, and
`q₀ 2 < q₀ 1 < q₀ 0`, `a2LaxM3CM` satisfies `IsLaxPairAt`, whereas both `a2LaxM3CMPaper` and
`a2LaxM3CMSignPaper` fail it. -/
theorem calogeroMoser_q3_laxPaper_counterexample :
    let c₀ : ℝ := (Real.log 3 + Real.log 2) / 3
    let q₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.log 3 - c₀, Real.log 2 - c₀, -c₀]
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -3, 1]
    let q : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ q₀ + s • a2Q3GradP calogeroMoserF 1 (q₀, p₀)
    let p : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ p₀ + s • (-a2Q3GradQ calogeroMoserF calogeroMoserFp 1 (q₀, p₀))
    (∀ i j : Fin 3, i < j → q 0 j < q 0 i) ∧ comCoord (q 0, p 0) = 0 ∧ a2Q1 (q 0, p 0) = 0 ∧
      A2Q3FlowODE calogeroMoserF calogeroMoserFp 1 q p 0 ∧
      Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroMoserF 1 (q s, p s))
        (fun s ↦ a2LaxM3CM 1 (q s, p s)) 0 ∧
      ¬ Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroMoserF 1 (q s, p s))
        (fun s ↦ a2LaxM3CMPaper (fun x ↦ -calogeroMoserFp x) 1 (q s, p s)) 0 ∧
      ¬ Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroMoserF 1 (q s, p s))
        (fun s ↦ a2LaxM3CMSignPaper 1 (q s, p s)) 0 := by
  intro c₀ q₀ p₀ q p
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog32 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hd01 : q₀ 0 - q₀ 1 = Real.log 3 - Real.log 2 := by simp [q₀]
  have hd12 : q₀ 1 - q₀ 2 = Real.log 2 := by simp [q₀]
  have hd02 : q₀ 0 - q₀ 2 = Real.log 3 := by simp [q₀]
  have hfq : ∀ j : Fin 3,
      HasDerivAt calogeroMoserF (calogeroMoserFp ⟪a2Root j, q₀⟫_ℝ) ⟪a2Root j, q₀⟫_ℝ := by
    intro j; match j with
    | 0 => rw [inner_a2Root_zero]; exact hasDerivAt_calogeroMoserF (by rw [hd01]; linarith)
    | 1 => rw [inner_a2Root_one]; exact hasDerivAt_calogeroMoserF (by rw [hd12]; linarith)
    | 2 => rw [inner_a2Root_two]; exact hasDerivAt_calogeroMoserF (by rw [hd02]; linarith)
  obtain ⟨hode, hrel, hcom⟩ := linear_a2Q3_flow_props 1 q₀ p₀ hfq
  have hs1 : Real.sinh (q₀ 0 - q₀ 1) = 5 / 12 := by
    rw [hd01, ← Real.log_div (by norm_num) (by norm_num), Real.sinh_eq,
      Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hc1 : Real.cosh (q₀ 0 - q₀ 1) = 13 / 12 := by
    rw [hd01, ← Real.log_div (by norm_num) (by norm_num), Real.cosh_eq,
      Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hs2 : Real.sinh (q₀ 1 - q₀ 2) = 3 / 4 := by
    rw [hd12, Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hc2 : Real.cosh (q₀ 1 - q₀ 2) = 5 / 4 := by
    rw [hd12, Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hs3 : Real.sinh (q₀ 0 - q₀ 2) = 4 / 3 := by
    rw [hd02, Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hc3 : Real.cosh (q₀ 0 - q₀ 2) = 5 / 3 := by
    rw [hd02, Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hord : ∀ i j : Fin 3, i < j → q 0 j < q 0 i := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [q, q₀]; linarith
  have h01 : q 0 0 - q 0 1 ≠ 0 := by simp [q, hd01]; linarith
  have h12 : q 0 1 - q 0 2 ≠ 0 := by simp [q, hd12]; linarith
  have h02 : q 0 0 - q 0 2 ≠ 0 := by simp [q, hd02]; linarith
  have hlax_rep : Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroMoserF 1 (q s, p s))
      (fun s ↦ a2LaxM3CM 1 (q s, p s)) 0 :=
    (isLaxPairAt_a2LaxM3CM_iff one_pos
      (fun j ↦ ⟨_, hrel j⟩) h01 h12 h02 hcom).mpr hode
  have hL00 : a2LaxL calogeroMoserF 1 (q₀, p₀) 0 0 = (p₀ 0 : ℂ) := anLaxMatrix_diag _ _ _ _ 0
  have hL01 : a2LaxL calogeroMoserF 1 (q₀, p₀) 0 1 =
      Complex.I * (Real.sqrt 1 : ℂ) * (calogeroMoserF (q₀ 0 - q₀ 1) : ℂ) :=
    anLaxMatrix_lt _ _ _ _ (by decide)
  have hL02 : a2LaxL calogeroMoserF 1 (q₀, p₀) 0 2 =
      Complex.I * (Real.sqrt 1 : ℂ) * (calogeroMoserF (q₀ 0 - q₀ 2) : ℂ) :=
    anLaxMatrix_lt _ _ _ _ (by decide)
  have hL11 : a2LaxL calogeroMoserF 1 (q₀, p₀) 1 1 = (p₀ 1 : ℂ) := anLaxMatrix_diag _ _ _ _ 1
  have hL12 : a2LaxL calogeroMoserF 1 (q₀, p₀) 1 2 =
      Complex.I * (Real.sqrt 1 : ℂ) * (calogeroMoserF (q₀ 1 - q₀ 2) : ℂ) :=
    anLaxMatrix_lt _ _ _ _ (by decide)
  have hL21 : a2LaxL calogeroMoserF 1 (q₀, p₀) 2 1 =
      -Complex.I * (Real.sqrt 1 : ℂ) * (calogeroMoserF (q₀ 1 - q₀ 2) : ℂ) :=
    anLaxMatrix_gt _ _ _ _ (by decide)
  have hL22 : a2LaxL calogeroMoserF 1 (q₀, p₀) 2 2 = (p₀ 2 : ℂ) := anLaxMatrix_diag _ _ _ _ 2
  have hne1 : (Matrix.adCommutator (a2LaxL calogeroMoserF 1 (q 0, p 0))
      (a2LaxM3CMPaper (fun x ↦ -calogeroMoserFp x) 1 (q 0, p 0)) 0 1).re ≠ 0 := by
    have hq0 : q 0 = q₀ := by simp [q]
    have hp0 : p 0 = p₀ := by simp [p]
    rw [hq0, hp0, Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_three, hL00, hL01, hL02, hL11, hL21]
    simp only [a2LaxM3CMPaper, calogeroMoserF_apply, calogeroMoserFp_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Real.sqrt_one, hs1, hc1, hs2, hc2, hs3, hc3]
    simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, sub_zero, zero_sub, one_mul, add_zero, zero_add, neg_zero]
    norm_num
  have hne2 : (Matrix.adCommutator (a2LaxL calogeroMoserF 1 (q 0, p 0))
      (a2LaxM3CMSignPaper 1 (q 0, p 0)) 0 2).re ≠ 0 := by
    have hq0 : q 0 = q₀ := by simp [q]
    have hp0 : p 0 = p₀ := by simp [p]
    rw [hq0, hp0, Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_three, hL00, hL01, hL02, hL12, hL22]
    simp only [a2LaxM3CMSignPaper, calogeroMoserF_apply, calogeroMoserFp_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Real.sqrt_one, hs1, hc1, hs2, hc2, hs3, hc3]
    simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, sub_zero, zero_sub, one_mul, add_zero, zero_add, neg_zero]
    norm_num
  refine ⟨hord, ?_, ?_, hode, hlax_rep,
    not_isLaxPairAt_of_re_comm_ne_zero 0 1 (by decide) hne1,
    not_isLaxPairAt_of_re_comm_ne_zero 0 2 (by decide) hne2⟩
  · simp [comCoord_def, Fin.sum_univ_three, q, q₀]; ring
  · simp [a2Q1_def, p, p₀]; norm_num

/-! ### 2. Printed Momentum Power `(pᵢ⁻)^m < (p_{i+1}⁻)^m` (`Calogero.tex:171`) -/

/-- Counterexample to the printed exponent `m` in `(pᵢ⁻)^m < (p_{i+1}⁻)^m` (`Calogero.tex:171`):
holds at `m = 2` on `(-2, -1)` and at `m = 3` on the paper's `A₂` `Q₃` benchmark `a2SamplePQ3`
(both satisfying the true `(m - 1)` velocity ordering). -/
theorem asymptotic_momentum_pow_counterexample :
    ((-2 : ℝ) ^ (2 - 1) < (-1 : ℝ) ^ (2 - 1) ∧ ¬ ((-2 : ℝ) ^ 2 < (-1 : ℝ) ^ 2)) ∧
      (∑ i : Fin 3, a2SamplePQ3 i = 0 ∧
        a2SamplePQ3 0 ^ (3 - 1) < a2SamplePQ3 1 ^ (3 - 1) ∧
        a2SamplePQ3 1 ^ (3 - 1) < a2SamplePQ3 2 ^ (3 - 1) ∧
        ¬ (a2SamplePQ3 1 ^ 3 < a2SamplePQ3 2 ^ 3)) := by
  simp only [a2SamplePQ3_def, Fin.sum_univ_three]
  norm_num

/-! ### 3. Two-Particle $Q_2$ Exponent, `t < t₀` Asymptote, and `a_{CM}^- = a_{CM}^+`
(`Calogero.tex:216, 223, 235, 239`) -/

/-- Counterexample to the printed two-particle `∂Q_n/∂Q_2` exponent `(n - (a_l + 1))/2`
(`Calogero.tex:216, 223`): at `n = 3` (`Q_3 = Q_1 Q_2 - (1/6) Q_1^3`, `c_0 = 1, a_0 = 1`) and
`p₁ = 2, p₂ = 1, g = 1, q = 1`, the printed factor yields `3 √(7/2) ≠ 3 = twoBodyDPolyQ₂ 3 Q₁ Q₂`.
-/
theorem twoBody_exponent_paper_counterexample :
    let Q₁ := twoBodyQ 1 calogeroF 1 1 2 1
    let Q₂ := twoBodyQ 2 calogeroF 1 1 2 1
    let printed := (1 / 2 : ℝ) * (1 * (3 - 1) * Q₁ ^ 1 * Q₂ ^ (((3 : ℝ) - (1 + 1)) / 2) +
      (-1 / 6 : ℝ) * (3 - 3) * Q₁ ^ 3 * Q₂ ^ (((3 : ℝ) - (3 + 1)) / 2))
    (1 - 2 : ℝ) * twoBodyDPolyQ₂ 3 Q₁ Q₂ = 1 ^ 2 - 2 ^ 2 ∧
      deriv (fun y ↦ twoBodyQ 3 calogeroF 1 1 2 y) 1 -
        deriv (fun x ↦ twoBodyQ 3 calogeroF 1 1 x 1) 2 = (1 - 2) * twoBodyDPolyQ₂ 3 Q₁ Q₂ ∧
      printed ≠ twoBodyDPolyQ₂ 3 Q₁ Q₂ := by
  intro Q₁ Q₂ printed
  have hQ1 : Q₁ = 3 := by dsimp [Q₁]; rw [twoBodyQ_one]; norm_num
  have hQ2 : Q₂ = 7 / 2 := by
    dsimp [Q₂]; rw [twoBodyQ_two calogeroF zero_le_one, calogeroF_apply]; norm_num
  have hD0 : twoBodyDPolyQ₂ 3 Q₁ Q₂ = twoBodyDPolyQ₂ 3 (2 + 1) ((2 ^ 2 + 1 ^ 2) / 2) := by
    simp only [twoBodyDPolyQ₂_def, twoBodyExpA_of_odd (by decide : 3 % 2 = 1),
      Finset.sum_range_succ, hQ1]
    norm_num
  have hD : twoBodyDPolyQ₂ 3 Q₁ Q₂ = 3 := by
    have hmul := mul_twoBodyDPolyQ₂_eq (n := 3) (by decide) (2 : ℝ) (1 : ℝ)
    rw [← hD0] at hmul; norm_num at hmul; linarith
  refine ⟨by rw [hD]; norm_num,
    deriv_twoBodyQ_p₂_sub_p₁ (by decide) calogeroF zero_le_one 1 2 1, ?_⟩
  rw [hD]
  have hp : printed = 3 * Real.sqrt (7 / 2) := by
    dsimp [printed]; rw [hQ1, hQ2]
    norm_num [Real.rpow_def_of_pos, show ((3 : ℝ) - (1 + 1)) / 2 = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
    ring
  rw [hp]
  intro h
  have hsq : (3 * Real.sqrt (7 / 2)) ^ 2 = (3 : ℝ) ^ 2 := congrArg (· ^ 2) h
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Counterexample to the `t < t₀` linear asymptote `q(t) = K t + b` printed in
`Calogero.tex:235`: for `K > 0` and any positive separation trajectory `q t > 0` (matching
`calogeroQuadrature (-1)` as `t → -∞`), `q t - (K t + b)` cannot tend to `0` as `t → -∞`. -/
theorem twoBody_linear_asymptote_atBot_counterexample {K b : ℝ} (hK : 0 < K)
    {q : ℝ → ℝ} (hq : ∀ t, 0 < q t) :
    ¬ Tendsto (fun t ↦ q t - (K * t + b)) atBot (𝓝 0) := by
  intro ht
  obtain ⟨T, hT⟩ := eventually_atBot.mp (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  set t := min T (-(|b| + 2) / K)
  have h1 := hT t (min_le_left _ _)
  have ht_le : t ≤ -(|b| + 2) / K := min_le_right _ _
  have hKt : K * t ≤ -(|b| + 2) := by
    have := mul_le_mul_of_nonneg_left ht_le hK.le
    rwa [mul_div_cancel₀ _ hK.ne'] at this
  have hneg : K * t + b ≤ -2 := by linarith [le_abs_self b]
  linarith [hq t]

/-- Contradiction between the turning-point matching equation `Calogero.tex:231` and the printed
`a_{CM}^- = a_{CM}^+` equality in `Calogero.tex:239` whenever `g > 0, k > 0, K ≠ 0`. -/
theorem calogeroMoser_matching_const_counterexample
    {K g k aMinus aPlus q₀ q1Minus q2Minus q1Plus q2Plus δ₁ δ₂ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hK : K ≠ 0)
    (hturn : k ^ 2 * Real.sinh q₀ ^ 2 = 4 * g)
    (hmatch : calogeroMoserQuadrature (-1) K g k aMinus q₀ =
      calogeroMoserQuadrature 1 K g k aPlus q₀)
    (hasymBot : K * aMinus = q2Minus - q1Minus) (hasymTop : K * aPlus = q1Plus - q2Plus)
    (hδ₁ : δ₁ = q1Plus - q2Minus) (hδ₂ : δ₂ = q2Plus - q1Minus) (hcom : δ₁ + δ₂ = 0) :
    aMinus ≠ aPlus := by
  obtain ⟨_, ha2, _, _⟩ := calogeroMoser_turning_point_match hk hK hturn hmatch
    hasymBot hasymTop hδ₁ hδ₂ hcom
  intro heq
  have hlog_pos : 0 < Real.log (1 + 4 * g / k ^ 2) :=
    Real.log_pos (by linarith [div_pos (by positivity : 0 < 4 * g) (sq_pos_of_pos hk)])
  have hzero : (1 / K) * Real.log (1 + 4 * g / k ^ 2) = 0 := by linarith
  exact (mul_ne_zero (one_div_ne_zero hK) hlog_pos.ne') hzero

/-! ### 4. Marchioro Asymptotes (`Calogero.tex:291–294`) -/

/-- Literal printed asymptotic angle `φ = (1/3) arccos(√(κ - cos²(3φ₀)))`
(`Calogero.tex:294`, missing square on `κ`). -/
noncomputable def marchioroPhiInfPaper (g B φ₀ : ℝ) : ℝ :=
  (1 / 3 : ℝ) * Real.arccos (Real.sqrt (marchioroKappa g B - Real.cos (3 * φ₀) ^ 2))

/-- Literal printed asymptotic intercept `q_{1/2}^a` (`Calogero.tex:291`, missing `±` on
`3 cos φ`). -/
noncomputable def marchioroQInf12Paper (E g B φ₀ : ℝ) : ℝ :=
  B * Real.cos (3 * φ₀) * (3 * Real.cos (marchioroPhiInf g B φ₀) -
    Real.sqrt 3 * Real.sin (marchioroPhiInf g B φ₀)) /
    (3 * Real.sqrt E * Real.sqrt (1 + 9 * g / B ^ 2 + Real.cos (6 * φ₀)))

/-- Literal printed asymptotic intercept `q_3^a` (`Calogero.tex:292`, missing `√3`). -/
noncomputable def marchioroQInf3Paper (E g B φ₀ : ℝ) : ℝ :=
  2 * B * Real.sin (marchioroPhiInf g B φ₀) * Real.cos (3 * φ₀) /
    (3 * Real.sqrt E * Real.sqrt (1 + 9 * g / B ^ 2 + Real.cos (6 * φ₀)))

/-- Counterexample to `Calogero.tex:291–294`: for all `0 < g` (with `9g < 2B²`), `φ_paper < φ`;
and at the Figure 1 benchmark (`E = 3/2, g = 1/4, B = 4, φ₀ = -3`), `q_{1/2}^a` collapses to a
single value, `q_3^a` lies near `-0.598 ≠ -1.03612`, and total intercept sum is nonzero. -/
theorem marchioro_asymp_paper_counterexample :
    (∀ {g B φ₀ : ℝ}, 0 < g → 0 < B → 9 * g < 2 * B ^ 2 →
      Real.cos (3 * φ₀) ^ 2 < marchioroKappa g B ^ 2 →
      marchioroPhiInfPaper g B φ₀ < marchioroPhiInf g B φ₀) ∧
    (marchioroQInf12Paper (3 / 2) (1 / 4) 4 (-3) =
      marchioroQInf (3 / 2) (1 / 4) 4 (-3) 0) ∧
    (marchioroQInf12Paper (3 / 2) (1 / 4) 4 (-3) ≠
      marchioroQInf (3 / 2) (1 / 4) 4 (-3) 1) ∧
    (2 * marchioroQInf12Paper (3 / 2) (1 / 4) 4 (-3) +
      marchioroQInf (3 / 2) (1 / 4) 4 (-3) 2 ≠ 0) ∧
    (marchioroQInf (3 / 2) (1 / 4) 4 (-3) 0 + marchioroQInf (3 / 2) (1 / 4) 4 (-3) 1 +
      marchioroQInf3Paper (3 / 2) (1 / 4) 4 (-3) ≠ 0) ∧
    (marchioroQInf3Paper (3 / 2) (1 / 4) 4 (-3) ∈ Set.Ioo (-602 / 1000 : ℝ) (-596 / 1000)) := by
  have hgen : ∀ {g B φ₀ : ℝ}, 0 < g → 0 < B → 9 * g < 2 * B ^ 2 →
      Real.cos (3 * φ₀) ^ 2 < marchioroKappa g B ^ 2 →
      marchioroPhiInfPaper g B φ₀ < marchioroPhiInf g B φ₀ := by
    intro g B φ₀ hg hB hκ hcos
    have h1 : 0 < 1 - 9 * g / (2 * B ^ 2) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hκ)
    have hκ_pos : 0 < marchioroKappa g B := by rw [marchioroKappa_def]; exact Real.sqrt_pos.mpr h1
    have hκ_lt : marchioroKappa g B < 1 := by
      rw [marchioroKappa_def]; exact (Real.sqrt_lt' one_pos).mpr
        (by linarith [div_pos (by positivity : 0 < 9 * g) (by positivity : 0 < 2 * B ^ 2)])
    have hsq_lt : marchioroKappa g B ^ 2 < marchioroKappa g B := by nlinarith
    have hle1 : 0 ≤ marchioroKappa g B ^ 2 - Real.cos (3 * φ₀) ^ 2 := sub_nonneg.mpr hcos.le
    have hrt_lt : Real.sqrt (marchioroKappa g B ^ 2 - Real.cos (3 * φ₀) ^ 2) <
        Real.sqrt (marchioroKappa g B - Real.cos (3 * φ₀) ^ 2) :=
      Real.sqrt_lt_sqrt hle1 (by linarith)
    have hrt_upper : Real.sqrt (marchioroKappa g B - Real.cos (3 * φ₀) ^ 2) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [sq_nonneg (Real.cos (3 * φ₀))]⟩
    have harc := Real.arccos_lt_arccos (le_trans (by norm_num) (Real.sqrt_nonneg _))
      hrt_lt hrt_upper
    rw [marchioroPhiInfPaper, marchioroPhiInf_def]; linarith
  have hfig := marchioroQInf_fig1_bounds
  have h12_eq : marchioroQInf12Paper (3 / 2) (1 / 4) 4 (-3) =
      marchioroQInf (3 / 2) (1 / 4) 4 (-3) 0 := by
    simp only [marchioroQInf12Paper, marchioroQInf_zero]; ring
  have h12_ne : marchioroQInf12Paper (3 / 2) (1 / 4) 4 (-3) ≠
      marchioroQInf (3 / 2) (1 / 4) 4 (-3) 1 := by
    rw [h12_eq]; linarith [hfig.2.2.1.2, hfig.2.2.2.1.1]
  have hsum_q : marchioroQInf (3 / 2) (1 / 4) 4 (-3) 0 +
      marchioroQInf (3 / 2) (1 / 4) 4 (-3) 1 +
      marchioroQInf (3 / 2) (1 / 4) 4 (-3) 2 = 0 := by
    have hs := marchioroQInf_sum_eq_zero (3 / 2) (1 / 4) 4 (-3)
    rwa [Fin.sum_univ_three] at hs
  have h3_eq : marchioroQInf (3 / 2) (1 / 4) 4 (-3) 2 =
      Real.sqrt 3 * marchioroQInf3Paper (3 / 2) (1 / 4) 4 (-3) := by
    simp only [marchioroQInf_two, marchioroQInf3Paper]; ring
  have hr3_lo : (173205 / 100000 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr3_hi : Real.sqrt 3 < (173206 / 100000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 173206 / 100000)).mpr (by norm_num)
  have h3_lo : (-602 / 1000 : ℝ) < marchioroQInf3Paper (3 / 2) (1 / 4) 4 (-3) := by
    by_contra hle; rw [not_lt] at hle
    have hm := mul_le_mul hr3_lo.le (by linarith : (602 / 1000 : ℝ) ≤
      -marchioroQInf3Paper (3 / 2) (1 / 4) 4 (-3)) (by norm_num) (by positivity)
    have hnum : (1038 / 1000 : ℝ) < (173205 / 100000) * (602 / 1000) := by norm_num
    linarith [hfig.2.2.2.2.1, h3_eq]
  have h3_hi : marchioroQInf3Paper (3 / 2) (1 / 4) 4 (-3) < (-596 / 1000 : ℝ) := by
    by_contra hle; rw [not_lt] at hle
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ Real.sqrt 3)
    have hm2 := mul_le_mul_of_nonpos_right hr3_hi.le (by norm_num : (-596 / 1000 : ℝ) ≤ 0)
    have hnum : (-1035 / 1000 : ℝ) < (173206 / 100000) * (-596 / 1000) := by norm_num
    linarith [hfig.2.2.2.2.2, h3_eq]
  refine ⟨fun {_ _ _} ↦ hgen, h12_eq, h12_ne, ?_, ?_, ⟨h3_lo, h3_hi⟩⟩
  · linarith [h12_eq, hfig.2.2.1.2, hfig.2.2.2.2.2]
  · linarith [hsum_q, h3_hi, hfig.2.2.2.2.2]

/-! ### 5. $A_2$-Calogero $Q_3$ `δ₁` Velocity & Galilean Shift (`Calogero.tex:359, 365`) -/

/-- Counterexample to the printed `δ₁` expression `lim [q₁(t) - q₃(-t) - 2 (p₂^a)^2 t] = 0`
(`Calogero.tex:359`): whenever `(p₃^a)^2 ≠ (p₂^a)^2`, and specifically for the Figure 1–2
momenta `a2SampleP`, the expression diverges to `+∞` (or `-∞`) rather than tending to `0`. -/
theorem calogero_q3_delta1_paper_counterexample {q : ℝ → Fin 3 → ℝ} {qInf : Fin 3 → ℝ}
    (htop0 : Tendsto (fun t ↦ q t 0 - (qInf 2 + a2SampleP 2 ^ 2 * t)) atTop (𝓝 0))
    (hbot2 : Tendsto (fun t ↦ q t 2 - (qInf 2 + a2SampleP 2 ^ 2 * t)) atBot (𝓝 0)) :
    ¬ Tendsto (fun t ↦ q t 0 - q (-t) 2 - 2 * a2SampleP 1 ^ 2 * t) atTop (𝓝 0) := by
  have hb2 := hbot2.comp tendsto_neg_atTop_atBot
  have hrep : Tendsto (fun t ↦ q t 0 - q (-t) 2 - 2 * a2SampleP 2 ^ 2 * t) atTop (𝓝 0) := by
    simpa [sub_self] using (htop0.sub hb2).congr fun t ↦ by dsimp [Function.comp_def]; ring
  intro hbad
  have hdiff := hbad.sub hrep
  rw [sub_self] at hdiff
  have heq : (fun t ↦ (q t 0 - q (-t) 2 - 2 * a2SampleP 1 ^ 2 * t) -
        (q t 0 - q (-t) 2 - 2 * a2SampleP 2 ^ 2 * t)) =
      fun t ↦ (2 * a2SampleP 2 ^ 2 - 2 * a2SampleP 1 ^ 2) * t := funext fun t ↦ by ring
  rw [heq] at hdiff
  have hpos : 0 < 2 * a2SampleP 2 ^ 2 - 2 * a2SampleP 1 ^ 2 := by
    simp only [a2SampleP_def]; norm_num
  have htop := tendsto_id.const_mul_atTop hpos
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (hdiff.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (htop.eventually (eventually_gt_atTop (1 : ℝ)))
  have h1 := hT₁ (max T₁ T₂) (le_max_left _ _)
  have h2 := hT₂ (max T₁ T₂) (le_max_right _ _)
  dsimp only [id_eq] at h2
  linarith

/-- Counterexample to the Galilean momentum-shift claim `Calogero.tex:365` ("adds to each
velocity an overall constant `m Q_m`" for `H = Q_m`): for `m = 3` at `g = 1, Q_1 = 0, χ = 0`,
shifting `p ↦ p + 1` produces unequal velocity shifts across particles (`+5` vs `-5`), neither equal
to `3 * Q_3`. -/
theorem galileanShift_q3_paper_counterexample :
    let q₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, -1, -2]
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -3, 1]
    let ones : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    comCoord (q₀, p₀) = 0 ∧ a2Q1 (q₀, p₀) = 0 ∧ a2Q1 (q₀, p₀ + ones) = 3 ∧
      (a2Q3GradP calogeroF 1 (q₀, p₀ + ones) 0 - a2Q3GradP calogeroF 1 (q₀, p₀) 0 ≠
        a2Q3GradP calogeroF 1 (q₀, p₀ + ones) 1 - a2Q3GradP calogeroF 1 (q₀, p₀) 1) ∧
      (a2Q3GradP calogeroF 1 (q₀, p₀ + ones) 0 - a2Q3GradP calogeroF 1 (q₀, p₀) 0 ≠
        3 * a2Q3 calogeroF 1 (q₀, p₀)) := by
  simp only [comCoord_def, Fin.sum_univ_three, a2Q1_def, a2Q3GradP_zero, a2Q3GradP_one, a2Q3_def,
    inner_a2Root_zero, inner_a2Root_one, inner_a2Root_two, calogeroF_apply, PiLp.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

/-! ### 6. $A_2$-CM Ordering Contradiction & Swapped `δ₂, δ₃` (`Calogero.tex:383, 405–406`) -/

/-- Counterexample to `Calogero.tex:383`: the printed coordinate ordering `q₃ > q₂ > q₁` along
all `t` forces `p₃⁻ ≤ p₂⁻ ≤ p₁⁻` (`pMinus 2 ≤ pMinus 1 ≤ pMinus 0`), directly contradicting the
printed `p₃⁻ > p₂⁻ > p₁⁻` (`pMinus 0 < pMinus 1 < pMinus 2`) in the same line. -/
theorem a2CM_ordering_contradiction {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → Fin 3 → ℝ} {pMinus : Fin 3 → ℝ}
    (hord : ∀ t (i : Fin 2), q t i.castSucc < q t i.succ)
    (hderiv : ∀ t k, HasDerivAt (fun s ↦ q s k) (p t k) t)
    (hpBot : ∀ k, Tendsto (fun t ↦ p t k) atBot (𝓝 (pMinus k))) :
    pMinus 2 ≤ pMinus 1 ∧ pMinus 1 ≤ pMinus 0 ∧
      ¬ (pMinus 0 < pMinus 1 ∧ pMinus 1 < pMinus 2) := by
  have h1 := asymptotic_velocity_le_of_ordered (fun t ↦ hord t 0)
    (fun t ↦ hderiv t 1) (fun t ↦ hderiv t 0) (hpBot 1) (hpBot 0)
  have h2 := asymptotic_velocity_le_of_ordered (fun t ↦ hord t 1)
    (fun t ↦ hderiv t 2) (fun t ↦ hderiv t 1) (hpBot 2) (hpBot 1)
  exact ⟨h2, h1, fun h ↦ by linarith⟩

/-- Counterexample to the swapped `A₂`-CM `Q₃` phase shifts `δ₂ = 0.28929`, `δ₃ = 0.29334`
(`Calogero.tex:405–406`): the actual shifts satisfy `δ₂ > 0.29333` and `δ₃ < 0.28930`. -/
theorem a2CM_q3_delta23_swap_counterexample :
    let Δ : Fin 3 → Fin 3 → ℝ :=
      fun i j ↦ twoParticleShiftCM a2SampleG (a2SamplePQ3 i) (a2SamplePQ3 j)
    overallPhaseShift 3 Δ a2SamplePQ3 1 ≠ 28929 / 100000 ∧
      overallPhaseShift 3 Δ a2SamplePQ3 2 ≠ 29334 / 100000 := by
  have h := a2CM_q3_sample_overall_bounds
  exact ⟨by linarith [h.2.1.1], by linarith [h.2.2.1.2]⟩

/-! ### 7. Quantum Polar $Q_3$, $\sqrt{E}\,r$, `a`, and `a_ℓ` (`Calogero.tex:523–543`) -/

private noncomputable def q3CouplingDiff (g : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) : ℂ :=
  (Complex.I * ((Real.sin (3 * φ) / (6 * Real.sqrt 6 * r ^ 3) : ℝ) : ℂ)) *
    ((9 * (g : ℂ) / (Real.sin (3 * φ) : ℂ) ^ 2) *
      (polarDphi ψ r φ - 3 * ((Real.cos (3 * φ) / Real.sin (3 * φ) : ℝ) : ℂ) * (r : ℂ) *
        polarDr ψ r φ))

private lemma quantumQ3PolarPaper_eq_sub (g : ℝ) (ψ : ℝ → ℝ → ℂ) (r φ : ℝ) :
    quantumQ3PolarPaper g ψ r φ =
      (2 * Real.sqrt 2 : ℂ) * (quantumQ3Polar g ψ r φ - q3CouplingDiff g ψ r φ) := by
  have h2 : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
    exact_mod_cast (by rw [← Real.sqrt_mul (by norm_num)]; norm_num : Real.sqrt 6 =
      Real.sqrt 2 * Real.sqrt 3)
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  by_cases hS : (Real.sin (3 * φ) : ℂ) = 0
  · have hSr : Real.sin (3 * φ) = 0 := Complex.ofReal_eq_zero.mp hS
    simp [quantumQ3PolarPaper_def, quantumQ3Polar_def, q3CouplingDiff, hSr]
  · by_cases hr : (r : ℂ) = 0
    · have hrr : r = 0 := Complex.ofReal_eq_zero.mp hr
      simp [quantumQ3PolarPaper_def, quantumQ3Polar_def, q3CouplingDiff, hrr]
    · rw [quantumQ3PolarPaper_def, quantumQ3Polar_def, q3CouplingDiff]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      rw [h2]
      field_simp [hs2, hs3, hS, hr]
      ring

private lemma besselJ_nine_halves_pi_pos : 0 < Real.besselJ (9 / 2 : ℝ) π := by
  have hpi : 0 < π := Real.pi_pos
  have hpi_lt : π < (316 / 100 : ℝ) := lt_trans Real.pi_lt_d2 (by norm_num)
  have h12 : Real.besselJ (1 / 2) π = 0 := by
    rw [Real.besselJ_one_half hpi, Real.sin_pi, mul_zero]
  have hn12 : Real.besselJ (-1 / 2) π = -Real.sqrt (2 / π ^ 2) := by
    rw [Real.besselJ_neg_one_half hpi, Real.cos_pi, mul_neg_one, sq]
  have h32 : Real.besselJ (3 / 2) π = Real.sqrt (2 / π ^ 2) := by
    have hr := Real.two_mul_self_mul_besselJ (1 / 2) π
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, h12, hn12] at hr
    have h : 0 = π * (-Real.sqrt (2 / π ^ 2)) + π * Real.besselJ (3 / 2) π := by linarith
    exact mul_left_cancel₀ hpi.ne' (by linarith)
  have h52 : Real.besselJ (5 / 2) π = (3 / π) * Real.sqrt (2 / π ^ 2) := by
    have hr := Real.two_mul_self_mul_besselJ (3 / 2) π
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, h12, h32] at hr
    have h : 3 * Real.sqrt (2 / π ^ 2) = π * Real.besselJ (5 / 2) π := by linarith
    have hdiv : Real.besselJ (5 / 2) π = 3 * Real.sqrt (2 / π ^ 2) / π :=
      (eq_div_iff hpi.ne').mpr (by linarith)
    rw [hdiv]; ring
  have h72 : Real.besselJ (7 / 2) π = (15 / π ^ 2 - 1) * Real.sqrt (2 / π ^ 2) := by
    have hr := Real.two_mul_self_mul_besselJ (5 / 2) π
    rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num,
      show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num, h32, h52] at hr
    field_simp [hpi.ne'] at hr ⊢; linarith
  have h92 : Real.besselJ (9 / 2) π = (105 / π ^ 3 - 10 / π) * Real.sqrt (2 / π ^ 2) := by
    have hr := Real.two_mul_self_mul_besselJ (7 / 2) π
    rw [show (7 / 2 : ℝ) - 1 = 5 / 2 by norm_num,
      show (7 / 2 : ℝ) + 1 = 9 / 2 by norm_num, h52, h72] at hr
    field_simp [hpi.ne'] at hr ⊢; linarith
  rw [h92]
  have hc : 0 < 105 / π ^ 3 - 10 / π := by
    rw [show 105 / π ^ 3 - 10 / π = (105 - 10 * π ^ 2) / π ^ 3 by field_simp [hpi.ne']]
    have hpi2 : π ^ 2 < (316 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ hpi_lt hpi.le (by decide)
    exact div_pos (by linarith) (pow_pos hpi 3)
  exact mul_pos hc (Real.sqrt_pos.mpr (by positivity))

private lemma sin3_pi_div_twelve : Real.sin (3 * (π / 12)) = Real.sqrt 2 / 2 := by
  rw [show 3 * (π / 12) = π / 4 by ring, Real.sin_pi_div_four]

private lemma cos3_pi_div_twelve : Real.cos (3 * (π / 12)) = Real.sqrt 2 / 2 := by
  rw [show 3 * (π / 12) = π / 4 by ring, Real.cos_pi_div_four]

private lemma sin3_pi_div_twelve_ne : Real.sin (3 * (π / 12)) ≠ 0 := by
  rw [sin3_pi_div_twelve]; positivity

private lemma t4_dr1 (t θ : ℝ) :
    polarDr (fun s _ ↦ (s ^ 4 : ℂ)) t θ = (4 * t ^ 3 : ℂ) := by
  rw [polarDr_def]
  have hid := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
  exact ((hid.pow 4).congr_deriv (by simp)).deriv

private lemma t4_dr2 (t θ : ℝ) :
    polarDr (polarDr (fun s _ ↦ (s ^ 4 : ℂ))) t θ = (12 * t ^ 2 : ℂ) := by
  rw [polarDr_def]
  have hf : (fun s ↦ polarDr (fun x _ ↦ (x ^ 4 : ℂ)) s θ) =
      fun s : ℝ ↦ (4 : ℂ) * (s : ℂ) ^ 3 := by
    ext s; rw [t4_dr1 s θ]
  rw [hf]
  have hid := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
  exact (((hid.pow 3).const_mul (4 : ℂ)).congr_deriv (by simp; ring)).deriv

private lemma t4_dr3 (t θ : ℝ) :
    polarDr (polarDr (polarDr (fun s _ ↦ (s ^ 4 : ℂ)))) t θ = (24 * t : ℂ) := by
  rw [polarDr_def]
  have hf : (fun s ↦ polarDr (polarDr (fun x _ ↦ (x ^ 4 : ℂ))) s θ) =
      fun s : ℝ ↦ (12 : ℂ) * (s : ℂ) ^ 2 := by
    ext s; rw [t4_dr2 s θ]
  rw [hf]
  have hid := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
  exact (((hid.pow 2).const_mul (12 : ℂ)).congr_deriv (by simp; ring)).deriv

private lemma t4_dp0 (t θ : ℝ) :
    polarDphi (fun s _ ↦ (s ^ 4 : ℂ)) t θ = 0 := by
  rw [polarDphi_def]; exact (hasDerivAt_const θ ((t ^ 4 : ℂ))).deriv

private lemma t4_dp2 (t θ : ℝ) :
    polarDphi (polarDphi (fun s _ ↦ (s ^ 4 : ℂ))) t θ = 0 := by
  rw [polarDphi_def]; simp_rw [t4_dp0 t]; exact (hasDerivAt_const θ (0 : ℂ)).deriv

private lemma t4_dp3 (t θ : ℝ) :
    polarDphi (polarDphi (polarDphi (fun s _ ↦ (s ^ 4 : ℂ)))) t θ = 0 := by
  rw [polarDphi_def]; simp_rw [t4_dp2 t]; exact (hasDerivAt_const θ (0 : ℂ)).deriv

private lemma t4_dr_dp (t θ : ℝ) :
    polarDr (polarDphi (fun s _ ↦ (s ^ 4 : ℂ))) t θ = 0 := by
  rw [polarDr_def]; simp_rw [fun s ↦ t4_dp0 s θ]; exact (hasDerivAt_const t (0 : ℂ)).deriv

private lemma t4_dr2_dp (t θ : ℝ) :
    polarDr (polarDr (polarDphi (fun s _ ↦ (s ^ 4 : ℂ)))) t θ = 0 := by
  rw [polarDr_def]; simp_rw [fun s ↦ t4_dr_dp s θ]; exact (hasDerivAt_const t (0 : ℂ)).deriv

private lemma t4_dr_dp2 (t θ : ℝ) :
    polarDr (polarDphi (polarDphi (fun s _ ↦ (s ^ 4 : ℂ)))) t θ = 0 := by
  rw [polarDr_def]; simp_rw [fun s ↦ t4_dp2 s θ]; exact (hasDerivAt_const t (0 : ℂ)).deriv

private lemma q3Diff_t4_eq (t θ : ℝ) (ht : t ≠ 0) (hsin : Real.sin (3 * θ) ≠ 0) :
    q3CouplingDiff 1 (fun s _ ↦ (s ^ 4 : ℂ)) t θ =
      (-18 * Complex.I / (Real.sqrt 6 : ℂ)) *
        (((t * Real.cos (3 * θ) / Real.sin (3 * θ) ^ 2 : ℝ) : ℂ)) := by
  rw [q3CouplingDiff, t4_dp0, t4_dr1]
  have hs6 : (Real.sqrt 6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hS : (Real.sin (3 * θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  field_simp [hs6, hS, htC]; ring

private lemma q3True_t4_eq (t θ : ℝ) (ht : t ≠ 0) (hsin : Real.sin (3 * θ) ≠ 0) :
    quantumQ3Polar 1 (fun s _ ↦ (s ^ 4 : ℂ)) t θ =
      (-36 * Complex.I / (Real.sqrt 6 : ℂ)) *
        (((t * Real.cos (3 * θ) / Real.sin (3 * θ) ^ 2 : ℝ) : ℂ)) := by
  rw [quantumQ3Polar_def, t4_dp0, t4_dp3, t4_dp2, t4_dr2_dp, t4_dr_dp, t4_dr1, t4_dr_dp2,
    t4_dr3, t4_dr2]
  have hs6 : (Real.sqrt 6 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hS : (Real.sin (3 * θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one]
  field_simp [hs6, hS, htC]; ring

private lemma q2Polar_const_mul_phiBase (c : ℂ) (f : ℝ → ℝ → ℂ)
    (hf : ∀ t θ, t ≠ 0 → Real.sin (3 * θ) ≠ 0 →
      f t θ = c * ((t * Real.cos (3 * θ) / Real.sin (3 * θ) ^ 2 : ℝ) : ℂ)) :
    quantumQ2Polar 1 f 1 (π / 12) = c * ((-41 * Real.sqrt 2 : ℝ) : ℂ) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]; norm_num
  have hbase_pi12 : Real.cos (3 * (π / 12)) / Real.sin (3 * (π / 12)) ^ 2 = Real.sqrt 2 := by
    rw [cos3_pi_div_twelve, sin3_pi_div_twelve]
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]; rw [hsq2]
  have h_ev_t : ∀ t : ℝ, t ≠ 0 →
      (fun s ↦ f s (π / 12)) =ᶠ[nhds t] fun s ↦ c * (Real.sqrt 2 : ℂ) * (s : ℂ) :=
    fun t ht ↦ Filter.eventually_of_mem (isOpen_ne.mem_nhds ht) fun s hs ↦ by
      change f s (π / 12) = c * (Real.sqrt 2 : ℂ) * (s : ℂ)
      rw [hf s (π / 12) hs sin3_pi_div_twelve_ne, show s * Real.cos (3 * (π / 12)) /
        Real.sin (3 * (π / 12)) ^ 2 = Real.sqrt 2 * s by rw [mul_div_assoc, hbase_pi12]; ring]
      simp only [Complex.ofReal_mul]; ring
  have hdr1 : ∀ t : ℝ, t ≠ 0 → polarDr f t (π / 12) = c * (Real.sqrt 2 : ℂ) := fun t ht ↦ by
    rw [polarDr_def, (h_ev_t t ht).deriv_eq]
    have hd : HasDerivAt (fun s : ℝ ↦ c * (Real.sqrt 2 : ℂ) * (s : ℂ))
        (c * (Real.sqrt 2 : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).const_mul
        (c * (Real.sqrt 2 : ℂ))
    exact hd.deriv
  have hdr2 : polarDr (polarDr f) 1 (π / 12) = 0 := by
    rw [polarDr_def]
    have hev : (fun t ↦ polarDr f t (π / 12)) =ᶠ[nhds (1 : ℝ)] fun _ ↦ c * (Real.sqrt 2 : ℂ) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds one_ne_zero) fun t ht ↦ hdr1 t ht
    rw [hev.deriv_eq]; exact (hasDerivAt_const (1 : ℝ) (c * (Real.sqrt 2 : ℂ))).deriv
  let g0 : ℝ → ℝ := fun θ ↦ Real.cos (3 * θ) / Real.sin (3 * θ) ^ 2
  let g1 : ℝ → ℝ := fun θ ↦ 3 / Real.sin (3 * θ) - 6 / Real.sin (3 * θ) ^ 3
  let g2 : ℝ → ℝ := fun θ ↦
    -9 * Real.cos (3 * θ) / Real.sin (3 * θ) ^ 2 + 54 * Real.cos (3 * θ) / Real.sin (3 * θ) ^ 4
  have hg1 : ∀ θ : ℝ, Real.sin (3 * θ) ≠ 0 → HasDerivAt g0 (g1 θ) θ := fun θ hsin ↦ by
    have hcos : HasDerivAt (fun x ↦ Real.cos (3 * x)) (-3 * Real.sin (3 * θ)) θ :=
      ((Real.hasDerivAt_cos (3 * θ)).comp θ
        (by simpa using (hasDerivAt_id' θ).const_mul 3)).congr_deriv (by ring)
    have hsin3 : HasDerivAt (fun x ↦ Real.sin (3 * x)) (3 * Real.cos (3 * θ)) θ :=
      ((Real.hasDerivAt_sin (3 * θ)).comp θ
        (by simpa using (hasDerivAt_id' θ).const_mul 3)).congr_deriv (by ring)
    have hd := hcos.div (hsin3.pow 2) (pow_ne_zero 2 hsin)
    refine hd.congr_deriv ?_
    dsimp only [g1]; simp only [Pi.pow_apply]
    field_simp [hsin]
    rw [show Real.cos (3 * θ) ^ 2 = 1 - Real.sin (3 * θ) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (3 * θ)]]; ring
  have hg2 : ∀ θ : ℝ, Real.sin (3 * θ) ≠ 0 → HasDerivAt g1 (g2 θ) θ := fun θ hsin ↦ by
    have hsin3 : HasDerivAt (fun x ↦ Real.sin (3 * x)) (3 * Real.cos (3 * θ)) θ :=
      ((Real.hasDerivAt_sin (3 * θ)).comp θ
        (by simpa using (hasDerivAt_id' θ).const_mul 3)).congr_deriv (by ring)
    have hd1 := (hasDerivAt_const θ (3 : ℝ)).div hsin3 hsin
    have hd2 := (hasDerivAt_const θ (6 : ℝ)).div (hsin3.pow 3) (pow_ne_zero 3 hsin)
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp only [g2]; simp only [Pi.pow_apply]; field_simp [hsin]; ring
  have hOφ : IsOpen {θ : ℝ | Real.sin (3 * θ) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hdp1 : ∀ θ : ℝ, Real.sin (3 * θ) ≠ 0 → polarDphi f 1 θ = c * (g1 θ : ℂ) := fun θ hsin ↦ by
    have hev : (fun α ↦ f 1 α) =ᶠ[nhds θ] fun α ↦ c * (g0 α : ℂ) :=
      Filter.eventually_of_mem (hOφ.mem_nhds hsin) fun α hα ↦ by
        change f 1 α = c * (g0 α : ℂ)
        rw [hf 1 α one_ne_zero hα]; simp [g0]
    rw [polarDphi_def, hev.deriv_eq]
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hg1 θ hsin)).const_mul c).deriv
  have hdp2 : polarDphi (polarDphi f) 1 (π / 12) = c * (g2 (π / 12) : ℂ) := by
    have hev : (fun α ↦ polarDphi f 1 α) =ᶠ[nhds (π / 12)] fun α ↦ c * (g1 α : ℂ) :=
      Filter.eventually_of_mem (hOφ.mem_nhds sin3_pi_div_twelve_ne) fun α hα ↦ hdp1 α hα
    rw [polarDphi_def, hev.deriv_eq]
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (π / 12)
      (hg2 (π / 12) sin3_pi_div_twelve_ne)).const_mul c).deriv
  have hg2_pi12 : g2 (π / 12) = 99 * Real.sqrt 2 := by
    dsimp only [g2]; rw [cos3_pi_div_twelve, sin3_pi_div_twelve]
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]; rw [hsq2_4, hsq2]; ring
  have hsin_sq : Real.sin (3 * (π / 12)) ^ 2 = 1 / 2 := by
    rw [sin3_pi_div_twelve]; field_simp; rw [hsq2]
  rw [quantumQ2Polar_def, hdr2, hdr1 1 one_ne_zero, hdp2, hg2_pi12,
    hf 1 (π / 12) one_ne_zero sin3_pi_div_twelve_ne, one_mul, hbase_pi12, hsin_sq]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  norm_num; ring

/-- Counterexample to the printed polar $Q_3$ operator (`Calogero.tex:523–529`): at `g = 1, R = 0,
r = 1, φ = π/12` on the $C^\infty$ $R$-invariant polynomial wavefunction `u(q) = r^4` (`ψ(t, θ) =
t^4`), `quantumQ3PolarPaper` disagrees with `quantumQ3Cart` and fails `[Q_2, Q_3] = 0`. -/
theorem quantumQ3PolarPaper_counterexample :
    let u : (Fin 3 → ℝ) → ℂ := fun q ↦
      (((q 0 + q 1 - 2 * q 2) ^ 2 / 6 + (q 0 - q 1) ^ 2 / 2 : ℝ) : ℂ) ^ 2
    let ψ : ℝ → ℝ → ℂ := fun t _ ↦ (t ^ 4 : ℂ)
    (∀ R t θ, u (polarToJacobi R t θ) = ψ t θ) ∧
      quantumQ3PolarPaper 1 ψ 1 (π / 12) ≠ quantumQ3Cart 1 u (polarToJacobi 0 1 (π / 12)) ∧
      quantumQ2Polar 1 (quantumQ3PolarPaper 1 ψ) 1 (π / 12) ≠
        quantumQ3PolarPaper 1 (quantumQ2Polar 1 ψ) 1 (π / 12) := by
  intro u ψ
  have heq_u : ∀ R t θ, u (polarToJacobi R t θ) = ψ t θ := fun R t θ ↦ by
    have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hζ : polarToJacobi R t θ 0 + polarToJacobi R t θ 1 - 2 * polarToJacobi R t θ 2 =
        Real.sqrt 6 * (t * Real.cos θ) := by
      simp only [polarToJacobi_zero, polarToJacobi_one, polarToJacobi_two]
      field_simp [show Real.sqrt 6 ≠ 0 by positivity]; rw [hs6]; ring
    have hη : polarToJacobi R t θ 0 - polarToJacobi R t θ 1 = Real.sqrt 2 * (t * Real.sin θ) := by
      simp only [polarToJacobi_zero, polarToJacobi_one]
      field_simp [show Real.sqrt 2 ≠ 0 by positivity]; rw [hs2]; ring
    have hr : (polarToJacobi R t θ 0 + polarToJacobi R t θ 1 - 2 * polarToJacobi R t θ 2) ^ 2 / 6 +
        (polarToJacobi R t θ 0 - polarToJacobi R t θ 1) ^ 2 / 2 = t ^ 2 := by
      rw [hζ, hη]
      calc
        (Real.sqrt 6 * (t * Real.cos θ)) ^ 2 / 6 + (Real.sqrt 2 * (t * Real.sin θ)) ^ 2 / 2
            = (Real.sqrt 6 ^ 2 * (t ^ 2 * Real.cos θ ^ 2) / 6) +
              (Real.sqrt 2 ^ 2 * (t ^ 2 * Real.sin θ ^ 2) / 2) := by ring
        _ = t ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hs6, hs2]; ring
        _ = t ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    simp only [u, ψ, hr, Complex.ofReal_pow]; ring
  have hs6eq : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
    exact_mod_cast (by rw [← Real.sqrt_mul (by norm_num)]; norm_num :
      Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3)
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hψ_cd : ContDiff ℝ 5 (Function.uncurry ψ) := by
    change ContDiff ℝ 5 (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ 4)
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).pow 4
  have hQ3_diff : quantumQ3PolarPaper 1 ψ 1 (π / 12) ≠
      quantumQ3Cart 1 u (polarToJacobi 0 1 (π / 12)) := by
    have hu_cd : ContDiffAt ℝ 3 u (polarToJacobi 0 1 (π / 12)) := by
      have hu_all : ContDiff ℝ 3 u := by
        let pr : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
        have hlin1 : ContDiff ℝ 3 (fun q : Fin 3 → ℝ ↦ q 0 + q 1 - 2 * q 2) :=
          ((pr 0).contDiff.add (pr 1).contDiff).sub (contDiff_const.mul (pr 2).contDiff)
        have hlin2 : ContDiff ℝ 3 (fun q : Fin 3 → ℝ ↦ q 0 - q 1) :=
          (pr 0).contDiff.sub (pr 1).contDiff
        exact (Complex.ofRealCLM.contDiff.comp (((hlin1.pow 2).div_const 6).add
          ((hlin2.pow 2).div_const 2))).pow 2
      exact hu_all.contDiffAt
    rw [quantumQ3Cart_eq_quantumQ3Polar 1 one_ne_zero sin3_pi_div_twelve_ne hu_cd
      (hψ_cd.of_le (by norm_num)).contDiffAt
      (Eventually.of_forall fun p ↦ heq_u p.1 p.2.1 p.2.2),
      quantumQ3PolarPaper_eq_sub, q3True_t4_eq 1 (π / 12) one_ne_zero sin3_pi_div_twelve_ne,
      q3Diff_t4_eq 1 (π / 12) one_ne_zero sin3_pi_div_twelve_ne]
    rw [one_mul, cos3_pi_div_twelve, sin3_pi_div_twelve]
    intro hbad
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat] at hbad
    rw [hs6eq] at hbad; field_simp [hs2, hs3] at hbad
    have h0 : (Real.sqrt 2 : ℂ) = 1 := by linear_combination -hbad / 36
    have hre : Real.sqrt 2 = 1 := by simpa using congrArg Complex.re h0
    have hsq := congrArg (· ^ 2) hre
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  have hcomm_ne : quantumQ2Polar 1 (quantumQ3PolarPaper 1 ψ) 1 (π / 12) ≠
      quantumQ3PolarPaper 1 (quantumQ2Polar 1 ψ) 1 (π / 12) := by
    have htrue := quantumQ2Polar_quantumQ3Polar_comm 1 hψ_cd one_ne_zero sin3_pi_div_twelve_ne
    have hQ3_true_val : quantumQ2Polar 1 (quantumQ3Polar 1 ψ) 1 (π / 12) =
        (-36 * Complex.I / (Real.sqrt 6 : ℂ)) * ((-41 * Real.sqrt 2 : ℝ) : ℂ) :=
      q2Polar_const_mul_phiBase (-36 * Complex.I / (Real.sqrt 6 : ℂ)) (quantumQ3Polar 1 ψ)
        q3True_t4_eq
    have hQ3_paper_val : quantumQ2Polar 1 (quantumQ3PolarPaper 1 ψ) 1 (π / 12) =
        ((2 * Real.sqrt 2 : ℂ) * (-18 * Complex.I / (Real.sqrt 6 : ℂ))) *
          ((-41 * Real.sqrt 2 : ℝ) : ℂ) :=
      q2Polar_const_mul_phiBase ((2 * Real.sqrt 2 : ℂ) * (-18 * Complex.I / (Real.sqrt 6 : ℂ)))
        (quantumQ3PolarPaper 1 ψ) fun t θ ht hsin ↦ by
        rw [quantumQ3PolarPaper_eq_sub, q3True_t4_eq t θ ht hsin, q3Diff_t4_eq t θ ht hsin]
        ring
    have hQ2_ev : ∀ t θ, t ≠ 0 → Real.sin (3 * θ) ≠ 0 →
        quantumQ2Polar 1 ψ t θ =
          -8 * (t : ℂ) ^ 2 + (9 / 2 : ℂ) * (t : ℂ) ^ 2 / (Real.sin (3 * θ) : ℂ) ^ 2 := by
      intro t θ ht hsin
      rw [quantumQ2Polar_def, t4_dr2, t4_dr1, t4_dp2]
      dsimp only [ψ]
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      have hS : (Real.sin (3 * θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
        Complex.ofReal_one]
      field_simp [htC, hS]; ring
    have hdr_Q2 : polarDr (quantumQ2Polar 1 ψ) 1 (π / 12) = (2 : ℂ) := by
      have hev : (fun t ↦ quantumQ2Polar 1 ψ t (π / 12)) =ᶠ[nhds (1 : ℝ)]
          fun t ↦ (t : ℂ) ^ 2 :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds one_ne_zero) fun t ht ↦ by
          change quantumQ2Polar 1 ψ t (π / 12) = (t : ℂ) ^ 2
          rw [hQ2_ev t (π / 12) ht sin3_pi_div_twelve_ne, sin3_pi_div_twelve]
          have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
          simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
          field_simp [hs2]; rw [hsq2]; ring
      rw [polarDr_def, hev.deriv_eq]
      have hid := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 1 (hasDerivAt_id' 1)
      exact ((hid.pow 2).congr_deriv (by simp)).deriv
    have hdp_Q2 : polarDphi (quantumQ2Polar 1 ψ) 1 (π / 12) = (-54 : ℂ) := by
      have hOφ : IsOpen {θ : ℝ | Real.sin (3 * θ) ≠ 0} :=
        isOpen_ne.preimage (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      have hev : (fun θ ↦ quantumQ2Polar 1 ψ 1 θ) =ᶠ[nhds (π / 12)]
          fun θ ↦ ((-8 + (9 / 2) / Real.sin (3 * θ) ^ 2 : ℝ) : ℂ) :=
        Filter.eventually_of_mem (hOφ.mem_nhds sin3_pi_div_twelve_ne) fun θ hθ ↦ by
          change quantumQ2Polar 1 ψ 1 θ = ((-8 + (9 / 2) / Real.sin (3 * θ) ^ 2 : ℝ) : ℂ)
          rw [hQ2_ev 1 θ one_ne_zero hθ]
          simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_div,
            Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
          ring
      have hsin3 : HasDerivAt (fun x ↦ Real.sin (3 * x))
          (3 * Real.cos (3 * (π / 12))) (π / 12) :=
        ((Real.hasDerivAt_sin (3 * (π / 12))).comp (π / 12)
          (by simpa using (hasDerivAt_id' (π / 12)).const_mul 3)).congr_deriv (by ring)
      have hr_deriv :
          HasDerivAt (fun θ ↦ -8 + (9 / 2) / Real.sin (3 * θ) ^ 2) (-54 : ℝ) (π / 12) := by
        have hd := (hasDerivAt_const (π / 12) (-8 : ℝ)).add
          ((hasDerivAt_const (π / 12) (9 / 2 : ℝ)).div (hsin3.pow 2)
            (pow_ne_zero 2 sin3_pi_div_twelve_ne))
        refine hd.congr_deriv ?_
        simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        rw [cos3_pi_div_twelve, sin3_pi_div_twelve]
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [show Real.sqrt 2 ≠ 0 by positivity]; rw [hsq2]; ring
      rw [polarDphi_def, hev.deriv_eq]
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg,
        Complex.ofReal_ofNat] using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (π / 12) hr_deriv).deriv
    have hdiff_Q2 : q3CouplingDiff 1 (quantumQ2Polar 1 ψ) 1 (π / 12) =
        (-90 * Complex.I / (Real.sqrt 3 : ℂ)) := by
      rw [q3CouplingDiff, hdp_Q2, hdr_Q2, cos3_pi_div_twelve, sin3_pi_div_twelve]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
        Complex.ofReal_one]
      rw [hs6eq]
      have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      field_simp [hs2, hs3]; rw [hsq2]; ring
    rw [hQ3_paper_val, quantumQ3PolarPaper_eq_sub, ← htrue, hQ3_true_val, hdiff_Q2]
    intro hbad
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat] at hbad
    rw [hs6eq] at hbad
    field_simp [hs2, hs3] at hbad
    norm_num at hbad
  exact ⟨heq_u, hQ3_diff, hcomm_ne⟩

private lemma bessel_mode_eval_pi_div_six (g : ℝ) (hg : calogeroParamA g = 1) :
    quantumMode g (1 / 2) 0 π (π / 6) = Real.besselJ (9 / 2) π ∧
      quantumModeScaled g (Real.sqrt 1) 0 π (π / 6) = Real.besselJ (9 / 2) π := by
  have hcos : Real.cos (3 * (π / 6)) = 0 := by
    rw [show 3 * (π / 6) = π / 2 by ring, Real.cos_pi_div_two]
  have hsin : Real.sin (3 * (π / 6)) = 1 := by
    rw [show 3 * (π / 6) = π / 2 by ring, Real.sin_pi_div_two]
  have hgeg : (Polynomial.gegenbauerPoly ℝ (calogeroParamA g + 1 / 2) 0).eval 0 = 1 := by
    simp [Polynomial.gegenbauerPoly_zero]
  have hord : 3 * calogeroParamA g + 3 * ((0 : ℕ) : ℝ) + 3 / 2 = 9 / 2 := by rw [hg]; norm_num
  refine ⟨?_, ?_⟩
  · rw [quantumMode_def, show Real.sqrt (2 * (1 / 2)) * π = π by norm_num, hord, hcos, hgeg, hsin,
      Real.one_rpow, mul_one, mul_one]
  · rw [quantumModeScaled_def, show Real.sqrt 1 * π = π by norm_num, hord, hcos, hgeg, hsin,
      Real.one_rpow, mul_one, mul_one]

/-- Counterexample to the printed $\sqrt{E}\, r$ radial argument in `Calogero.tex:534`: at
`g = 3/4, E = 1, ℓ = 0, r = π, φ = π/6`, `quantumModeScaled (3/4) (√1) 0` is nonzero and has
eigenvalue `1/2 ≠ 1` under `quantumQ2Polar (3/4)`, whereas `quantumMode (3/4) 1 0` has
eigenvalue `1`. -/
theorem quantumMode_sqrtE_counterexample :
    quantumModeScaled (3 / 4) (Real.sqrt 1) 0 π (π / 6) ≠ 0 ∧
      quantumQ2Polar (3 / 4)
        (fun t θ ↦ (quantumModeScaled (3 / 4) (Real.sqrt 1) 0 t θ : ℂ)) π (π / 6) ≠
        (1 : ℂ) * (quantumModeScaled (3 / 4) (Real.sqrt 1) 0 π (π / 6) : ℂ) ∧
      quantumQ2Polar (3 / 4) (fun t θ ↦ (quantumMode (3 / 4) 1 0 t θ : ℂ)) π (π / 6) =
        (1 : ℂ) * (quantumMode (3 / 4) 1 0 π (π / 6) : ℂ) := by
  have ha : calogeroParamA (3 / 4) = 1 := by
    rw [calogeroParamA_def, show (4 : ℝ) * (3 / 4) + 1 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hval : quantumModeScaled (3 / 4) (Real.sqrt 1) 0 π (π / 6) ≠ 0 := by
    rw [(bessel_mode_eval_pi_div_six (3 / 4) ha).2]
    exact besselJ_nine_halves_pi_pos.ne'
  have hsin : 0 < Real.sin (3 * (π / 6)) := by
    rw [show 3 * (π / 6) = π / 2 by ring, Real.sin_pi_div_two]; norm_num
  have hsqrtE := quantumQ2Polar_quantumMode_sqrtE (g := 3 / 4) (E := 1) one_pos (by norm_num) 0
    Real.pi_pos hsin
  have htrue := quantumQ2Polar_quantumMode (g := 3 / 4) (E := 1) one_pos (by norm_num) 0
    Real.pi_pos hsin
  refine ⟨hval, ?_, htrue⟩
  rw [hsqrtE]
  intro hbad
  have hne : ((1 / 2 : ℝ) : ℂ) ≠ (1 : ℂ) := by norm_num
  exact hne (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hval) hbad)

/-- Literal printed Calogero parameter $a = \frac{1}{2}\sqrt{2g + 1}$ (`Calogero.tex:536`). -/
noncomputable def calogeroParamAPaper (g : ℝ) : ℝ := (1 / 2 : ℝ) * Real.sqrt (2 * g + 1)

/-- Literal printed upper ladder coefficient $a_\ell$ (`Calogero.tex:542`). -/
noncomputable def ladderCoeffAPaper (g : ℝ) (ℓ : ℕ) : ℝ :=
  ((ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 1 - Real.sqrt (2 * g + 1)) /
    (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) - g)

/-- Counterexample to the printed coupling parameter `a` (`Calogero.tex:536`) and ladder coefficient
`a_ℓ` (`Calogero.tex:542`): `(a + 1/2)(a - 1/2) ≠ g` at `g = 3/2`, the `calogeroParamAPaper` ground
mode fails `Q_2 ψ = E ψ` at `g = 3/2, E = 1/2, r = π, φ = π/6`, and `ladderCoeffAPaper 2 0`
disagrees with `ladderCoeffA 2 0`. -/
theorem quantumParamA_and_ladder_paper_counterexample :
    let ψPaper : ℝ → ℝ → ℝ := fun t θ ↦
      Real.besselJ (3 * calogeroParamAPaper (3 / 2) + 3 * (0 : ℕ) + 3 / 2)
        (Real.sqrt (2 * (1 / 2)) * t) *
        (Polynomial.gegenbauerPoly ℝ (calogeroParamAPaper (3 / 2) + 1 / 2) 0).eval
          (Real.cos (3 * θ)) *
        Real.sin (3 * θ) ^ (calogeroParamAPaper (3 / 2) + 1 / 2)
    (calogeroParamAPaper (3 / 2) + 1 / 2) * (calogeroParamAPaper (3 / 2) - 1 / 2) ≠ (3 / 2 : ℝ) ∧
      ψPaper π (π / 6) ≠ 0 ∧
      quantumQ2Polar (3 / 2) (fun t θ ↦ (ψPaper t θ : ℂ)) π (π / 6) ≠
        ((1 / 2 : ℝ) : ℂ) * (ψPaper π (π / 6) : ℂ) ∧
      ladderCoeffAPaper 2 0 ≠ ladderCoeffA 2 0 := by
  intro ψPaper
  have ha_p : calogeroParamAPaper (3 / 2) = 1 := by
    rw [calogeroParamAPaper, show (2 : ℝ) * (3 / 2) + 1 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have ha_t : calogeroParamA (3 / 4) = 1 := by
    rw [calogeroParamA_def, show (4 : ℝ) * (3 / 4) + 1 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hfun : ψPaper = quantumMode (3 / 4) (1 / 2) 0 := by
    ext t θ; simp only [ψPaper, quantumMode_def, ha_p, ha_t]
  have hnz : ψPaper π (π / 6) ≠ 0 := by
    rw [hfun, (bessel_mode_eval_pi_div_six (3 / 4) ha_t).1]
    exact besselJ_nine_halves_pi_pos.ne'
  have hsin_eq : Real.sin (3 * (π / 6)) = 1 := by
    rw [show 3 * (π / 6) = π / 2 by ring, Real.sin_pi_div_two]
  have hq_true := quantumQ2Polar_quantumMode (g := 3 / 4) (E := 1 / 2) (by norm_num) (by norm_num) 0
    Real.pi_pos (by linarith : 0 < Real.sin (3 * (π / 6)))
  have hq_diff : quantumQ2Polar (3 / 2) (fun t θ ↦ (ψPaper t θ : ℂ)) π (π / 6) -
      quantumQ2Polar (3 / 4) (fun t θ ↦ (ψPaper t θ : ℂ)) π (π / 6) =
      ((27 / (8 * π ^ 2) : ℝ) : ℂ) * (ψPaper π (π / 6) : ℂ) := by
    simp only [quantumQ2Polar_def, hsin_eq, one_pow, mul_one]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  have h_eig : quantumQ2Polar (3 / 2) (fun t θ ↦ (ψPaper t θ : ℂ)) π (π / 6) ≠
      ((1 / 2 : ℝ) : ℂ) * (ψPaper π (π / 6) : ℂ) := by
    intro hbad
    have hq_eq : quantumQ2Polar (3 / 4) (fun t θ ↦ (ψPaper t θ : ℂ)) π (π / 6) =
        ((1 / 2 : ℝ) : ℂ) * (ψPaper π (π / 6) : ℂ) := by
      simpa only [← hfun] using hq_true
    rw [hbad, hq_eq, sub_self] at hq_diff
    have hc0 : (27 / (8 * π ^ 2) : ℝ) ≠ 0 := by positivity
    exact absurd hq_diff.symm (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc0)
      (Complex.ofReal_ne_zero.mpr hnz))
  have hlad : ladderCoeffAPaper 2 0 ≠ ladderCoeffA 2 0 := by
    rw [ladderCoeffAPaper, ladderCoeffA_def, calogeroParamA_def,
      show (4 : ℝ) * 2 + 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
    intro h
    have hr5 : Real.sqrt 5 = 2 := by linarith
    have hsq := congrArg (· ^ 2) hr5
    rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  refine ⟨?_, hnz, h_eig, hlad⟩
  rw [ha_p]; norm_num

/-! ### 8. A₆-CM Phase-Shift Table Discrepancies (`Calogero.tex:473–485`) -/

/-- Counterexample to the printed $A_6$-CM phase-shift table entries $\Delta_{23} = 0.836$ and
$\Delta_{56} = 0.698$ (`Calogero.tex:478–482`) when evaluated on the reported 3-digit momenta
`a6SampleP` and `a6SampleG = 1 / 20`: 0-indexed `(1, 2)` and `(4, 5)` (corresponding to 1-indexed
`(2, 3)` and `(5, 6)` in `Calogero.tex:478–482`) satisfy `Δ_{23} ∈ (0.828, 0.829)` and
`Δ_{56} ∈ (0.696, 0.697)`. (As noted in `README.md`, `Δ_{56}` agrees with `0.698` at exact
initial-data Lax eigenvalues, whereas `Δ_{23} = 0.836` remains a genuine print discrepancy.) -/
theorem a6CM_table_discrepancies_counterexample :
    twoParticleShiftCM a6SampleG (a6SampleP 1) (a6SampleP 2) ∈
        Set.Ioo (828 / 1000 : ℝ) (829 / 1000) ∧
      twoParticleShiftCM a6SampleG (a6SampleP 4) (a6SampleP 5) ∈
        Set.Ioo (696 / 1000 : ℝ) (697 / 1000) ∧
      twoParticleShiftCM a6SampleG (a6SampleP 1) (a6SampleP 2) ≠ 836 / 1000 ∧
      twoParticleShiftCM a6SampleG (a6SampleP 4) (a6SampleP 5) ≠ 698 / 1000 := by
  have h12 := a6CM_table_bounds 1 2 (by decide)
  have h45 := a6CM_table_bounds 4 5 (by decide)
  simp only [a6TableLo_def, a6TableHi_def, Set.mem_Ioo] at h12 h45
  norm_num at h12 h45
  refine ⟨⟨by linarith [h12.1], by linarith [h12.2]⟩,
    ⟨by linarith [h45.1], by linarith [h45.2]⟩,
    ne_of_lt (lt_trans h12.2 (by norm_num)),
    ne_of_lt (lt_trans h45.2 (by norm_num))⟩

/-! ### 9. Full-Coordinate Lax Pair Center-of-Mass Gauge Freedom (`Calogero.tex:102, 156`) -/

/-- Counterexample showing that without the center-of-mass velocity condition `hcom`, the Lax
equation `dL/dt = [L, M]` alone does not imply full-coordinate Hamilton's equations
(`Calogero.tex:102, 156`): for `Q_2` (rational Calogero), `Q_3` (rational Calogero), and `Q_3`
(hyperbolic Calogero–Moser), shifting `q(s)` by `s • (1, 1, 1)` preserves `Matrix.IsLaxPairAt`
while violating `A2Q2FlowODE` / `A2Q3FlowODE`. -/
theorem laxPair_full_coord_without_hcom_counterexample :
    let q₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, -1, -2]
    let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -3, 1]
    let ones : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let q₂ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ q₀ + s • (p₀ + ones)
    let p₂ : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ p₀ + s • (-a2Q2GradQ calogeroF calogeroFp 1 q₀)
    let q₃ : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ q₀ + s • (a2Q3GradP calogeroF 1 (q₀, p₀) + ones)
    let p₃ : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ p₀ + s • (-a2Q3GradQ calogeroF calogeroFp 1 (q₀, p₀))
    let qcm : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ q₀ + s • (a2Q3GradP calogeroMoserF 1 (q₀, p₀) + ones)
    let pcm : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ p₀ + s • (-a2Q3GradQ calogeroMoserF calogeroMoserFp 1 (q₀, p₀))
    (Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroF 1 (q₂ s, p₂ s))
        (fun s ↦ a2LaxM2 calogeroF calogeroFp 1 (q₂ s)) 0 ∧
      ¬ A2Q2FlowODE calogeroF calogeroFp 1 q₂ p₂ 0) ∧
    (Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroF 1 (q₃ s, p₃ s))
        (fun s ↦ a2LaxM3Calogero 1 (q₃ s, p₃ s)) 0 ∧
      ¬ A2Q3FlowODE calogeroF calogeroFp 1 q₃ p₃ 0) ∧
    (Matrix.IsLaxPairAt (fun s ↦ a2LaxL calogeroMoserF 1 (qcm s, pcm s))
        (fun s ↦ a2LaxM3CM 1 (qcm s, pcm s)) 0 ∧
      ¬ A2Q3FlowODE calogeroMoserF calogeroMoserFp 1 qcm pcm 0) := by
  intro q₀ p₀ ones q₂ p₂ q₃ p₃ qcm pcm
  have hlin : ∀ (a b : EuclideanSpace ℝ (Fin 3)),
      HasDerivAt (fun s : ℝ ↦ a + s • b) b 0 := fun a b ↦
    ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id' (0 : ℝ)).smul_const b)).congr_deriv
      (by simp)
  have hlin0 : ∀ (a b : EuclideanSpace ℝ (Fin 3)),
      HasDerivAt (fun s : ℝ ↦ (a + s • b) 0) (b 0) 0 := fun a b ↦
    ((hasDerivAt_const (0 : ℝ) (a 0)).add ((hasDerivAt_id' (0 : ℝ)).mul_const (b 0))).congr_deriv
      (by simp)
  have hq0_ne : q₀ 0 - q₀ 1 ≠ 0 ∧ q₀ 1 - q₀ 2 ≠ 0 ∧ q₀ 0 - q₀ 2 ≠ 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [q₀] <;> norm_num
  have hq0_dist : ∀ i j : Fin 3, i ≠ j → q₀ i ≠ q₀ j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (dsimp [q₀]; norm_num)
  have hfq : ∀ j : Fin 3, HasDerivAt calogeroF (calogeroFp ⟪a2Root j, q₀⟫_ℝ) ⟪a2Root j, q₀⟫_ℝ :=
    fun j ↦ match j with
    | 0 => by rw [inner_a2Root_zero]; exact hasDerivAt_calogeroF hq0_ne.1
    | 1 => by rw [inner_a2Root_one]; exact hasDerivAt_calogeroF hq0_ne.2.1
    | 2 => by rw [inner_a2Root_two]; exact hasDerivAt_calogeroF hq0_ne.2.2
  have hfq2 : ∀ j : Fin 3,
      HasDerivAt calogeroF (calogeroFp ⟪a2Root j, q₂ 0⟫_ℝ) ⟪a2Root j, q₂ 0⟫_ℝ := by
    simpa [q₂] using hfq
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hq := hlin q₀ (p₀ + ones)
    have hp := hlin p₀ (-a2Q2GradQ calogeroF calogeroFp 1 q₀)
    have hq2_0 : q₂ 0 0 - q₂ 0 1 ≠ 0 := by
      dsimp only [q₂]; simp only [zero_smul, add_zero]; exact hq0_ne.1
    have hq2_1 : q₂ 0 1 - q₂ 0 2 ≠ 0 := by
      dsimp only [q₂]; simp only [zero_smul, add_zero]; exact hq0_ne.2.1
    have hq2_2 : q₂ 0 0 - q₂ 0 2 ≠ 0 := by
      dsimp only [q₂]; simp only [zero_smul, add_zero]; exact hq0_ne.2.2
    rw [isLaxPairAt_a2LaxM2_iff_gaugeFlow (q := q₂) (p := p₂) one_pos ⟨_, hq⟩ hfq2
      (by simp [hq2_0]) (by simp [hq2_1])
      (fun j ↦ match j with
        | 0 => by simp [hq2_0]
        | 1 => by simp [hq2_1]
        | 2 => by simp [hq2_2])
      (a2M2Compat_calogero hq2_0 hq2_1 hq2_2)]
    dsimp only [q₂, p₂]; simp only [zero_smul, add_zero]
    exact ⟨⟨1, by rw [one_smul]; exact hq⟩, hp⟩
  · intro hode
    have hq2_dist : ∀ i j : Fin 3, i ≠ j → q₂ 0 i ≠ q₂ 0 j := fun i j hij ↦ by
      dsimp only [q₂]; simp only [zero_smul, add_zero]; exact hq0_dist i j hij
    have h1 := (hlin0 q₀ (p₀ + ones)).unique
      (((a2Calogero_q2_eom_iff 1 q₂ p₂ 0 hq2_dist).mp hode).1 0)
    have hp20' : p₂ 0 0 = p₀ 0 := by simp [p₂]
    have hones0 : (p₀ + ones) 0 = p₀ 0 + 1 := by simp [ones]
    linarith
  · have hq := hlin q₀ (a2Q3GradP calogeroF 1 (q₀, p₀) + ones)
    have hp := hlin p₀ (-a2Q3GradQ calogeroF calogeroFp 1 (q₀, p₀))
    rw [isLaxPairAt_a2LaxM3Calogero_iff_gaugeFlow (q := q₃) (p := p₃) one_pos ⟨_, hq⟩
      (by dsimp only [q₃]; simp only [zero_smul, add_zero]; exact hq0_ne.1)
      (by dsimp only [q₃]; simp only [zero_smul, add_zero]; exact hq0_ne.2.1)
      (by dsimp only [q₃]; simp only [zero_smul, add_zero]; exact hq0_ne.2.2)]
    dsimp only [q₃, p₃]; simp only [zero_smul, add_zero]
    exact ⟨⟨1, by rw [one_smul]; exact hq⟩, hp⟩
  · intro hode
    have hq3_dist : ∀ i j : Fin 3, i ≠ j → q₃ 0 i ≠ q₃ 0 j := fun i j hij ↦ by
      dsimp only [q₃]; simp only [zero_smul, add_zero]; exact hq0_dist i j hij
    have h1 := (hlin0 q₀ (a2Q3GradP calogeroF 1 (q₀, p₀) + ones)).unique
      (((a2Calogero_q3_eom_iff 1 q₃ p₃ 0 hq3_dist).mp hode).1 0)
    have hq30' : ∀ i : Fin 3, q₃ 0 i = q₀ i := fun i ↦ by simp [q₃]
    have hp30' : p₃ 0 0 = p₀ 0 := by simp [p₃]
    have hgrad : a2Q3GradP calogeroF 1 (q₀, p₀) 0 =
        p₀ 0 ^ 2 + 1 * ∑ k ∈ Finset.univ.erase (0 : Fin 3), 1 / (q₀ 0 - q₀ k) ^ 2 := by
      rw [a2Q3GradP_zero, inner_a2Root_zero, inner_a2Root_two,
        show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.sum_pair (by decide)]
      simp only [calogeroF_apply, div_pow, one_pow]
    simp only [hq30', hp30'] at h1
    have hones0 : (a2Q3GradP calogeroF 1 (q₀, p₀) + ones) 0 =
        a2Q3GradP calogeroF 1 (q₀, p₀) 0 + 1 := by simp [ones]
    linarith
  · have hq := hlin q₀ (a2Q3GradP calogeroMoserF 1 (q₀, p₀) + ones)
    have hp := hlin p₀ (-a2Q3GradQ calogeroMoserF calogeroMoserFp 1 (q₀, p₀))
    rw [isLaxPairAt_a2LaxM3CM_iff_gaugeFlow (q := qcm) (p := pcm) one_pos ⟨_, hq⟩
      (by dsimp only [qcm]; simp only [zero_smul, add_zero]; exact hq0_ne.1)
      (by dsimp only [qcm]; simp only [zero_smul, add_zero]; exact hq0_ne.2.1)
      (by dsimp only [qcm]; simp only [zero_smul, add_zero]; exact hq0_ne.2.2)]
    dsimp only [qcm, pcm]; simp only [zero_smul, add_zero]
    exact ⟨⟨1, by rw [one_smul]; exact hq⟩, hp⟩
  · intro hode
    have hqcm_dist : ∀ i j : Fin 3, i ≠ j → qcm 0 i ≠ qcm 0 j := fun i j hij ↦ by
      dsimp only [qcm]; simp only [zero_smul, add_zero]; exact hq0_dist i j hij
    have h1 := (hlin0 q₀ (a2Q3GradP calogeroMoserF 1 (q₀, p₀) + ones)).unique
      (((a2CM_q3_eom_iff 1 qcm pcm 0 hqcm_dist).mp hode).1 0)
    have hqcm0' : ∀ i : Fin 3, qcm 0 i = q₀ i := fun i ↦ by simp [qcm]
    have hpcm0' : pcm 0 0 = p₀ 0 := by simp [pcm]
    have hgrad : a2Q3GradP calogeroMoserF 1 (q₀, p₀) 0 =
        p₀ 0 ^ 2 + 1 * ∑ k ∈ Finset.univ.erase (0 : Fin 3),
          1 / Real.sinh (q₀ 0 - q₀ k) ^ 2 := by
      rw [a2Q3GradP_zero, inner_a2Root_zero, inner_a2Root_two,
        show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.sum_pair (by decide)]
      simp only [calogeroMoserF_apply, div_pow, one_pow]
    simp only [hqcm0', hpcm0'] at h1
    have hones0 : (a2Q3GradP calogeroMoserF 1 (q₀, p₀) + ones) 0 =
        a2Q3GradP calogeroMoserF 1 (q₀, p₀) 0 + 1 := by simp [ones]
    linarith

end Papers.arxiv_2307_15210
