module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Koskinen, "Infinite volume Gibbs
   states of the generalized mean-field orthoplicial model", arXiv:2310.02899 (v1),
   https://arxiv.org/abs/2310.02899v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatroidHodge.LorentzianPolynomial
public import PaperLib.Combinatorics.MatroidHodge.LorentzianSupport
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2310_02899.Defs
public import Papers.arxiv_2310_02899.SimplexBasic

import PaperLib.Combinatorics.MatroidHodge.LorentzianLogConcave
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Microcanonical Entropy, Lorentzian Log-Concavity, and Uniform Bounds

Formalizes the finite-volume microcanonical entropy `microEntropy` (`s_n`), infinite-volume
limiting entropy `limitEntropy` (`s`) and its extended `EReal` forms (`limitEntropyExt`,
`negLimitEntropyE2`), concavity of `log Z_n` and `s_n` via bivariate Lorentzian polynomials,
the repaired Cauchy–Schwarz upper bound, the single-term / Stirling `liminf` lower bound, and
pointwise and compact-set uniform boundedness of `|s_n|` (`thm:microcanonical entropy regularity`)
for `arXiv:2310.02899v1`, proved under standard Lean axioms.

## Main declarations

- Entropies and extended forms: `microEntropy`, `limitEntropy`, `limitEntropy_eq_add_sqrt_sub_sq`,
  `limitEntropy_boundary`, `limitEntropy_neg`, `limitEntropyExt`, `negLimitEntropyE2`.
- Bivariate Lorentzian polynomial & concavity: `microPolyCoeff`, `microPoly`,
  `microPartitionFn_eq_eval_microPoly`, `isUltraLogConcaveFin_microPolyCoeff`,
  `hasLorentzianQuadDerivs_microPoly`, `isLorentzian_microPoly`,
  `concaveOn_log_microPartitionFn`, `concaveOn_microEntropy`, `concaveOn_microEntropy_E2`.
- Bounds and regularity: `microPartitionFn_le_exp_limitEntropy`, `microEntropy_le`,
  `microPartitionFn_ge_single_term`, `microEntropy_ge_of_ge_two`,
  `exists_abs_microEntropy_le`, `bddAbove_range_abs_microEntropy`,
  `exists_bound_microEntropy_on_compact`, `liminf_microEntropy_ge`.

## Source correspondence

Read against `main.tex` (`arXiv:2310.02899v1`):

- `sec:Heuristics` (`main.tex:184-186`) and `thm:limiting microcanonical entropy`
  (`main.tex:396`): `microEntropy`, `limitEntropy`.
- `thm:half-constrained ensemble free energy` (`main.tex:1362-1366`): `limitEntropyExt`,
  `negLimitEntropyE2`.
- `thm:microcanonical entropy regularity` (`main.tex:337-338`, `1148-1188`): concavity via
  Lorentzian polynomials (`main.tex:1148-1170`), repaired upper bound (`main.tex:1172-1176`),
  and single-term / Stirling lower bound (`main.tex:1176-1188`).

## Formalization Notes

- At `main.tex:1174`, the upper bound invoked `(n / (n - 2)) s_n(m, ρ) ≤ ...` from
  `thm:fundamental inequality` (`main.tex:298`), which is false near `|m| = ρ` because the
  `(n - 2)`-marginal of `ν_n` has singular monochromatic support; we prove the elementary
  Cauchy–Schwarz upper bound `microPartitionFn_le_exp_limitEntropy` instead.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2310_02899

/-! ### Microcanonical and Limiting Entropies -/

section EntropyDefs

/-- Finite-volume specific microcanonical entropy `s_n(m, ρ) = n⁻¹ log Z_n(mn, ρn)`
(`main.tex:184-186`). -/
noncomputable def microEntropy (n : ℕ) (m ρ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * Real.log (microPartitionFn n (m * n) (ρ * n))

/-- Definitional expansion of `microEntropy`. -/
theorem microEntropy_def :
    microEntropy = fun (n : ℕ) (m ρ : ℝ) ↦
      (n : ℝ)⁻¹ * Real.log (microPartitionFn n (m * n) (ρ * n)) := by
  rfl

/-- Evaluation of `microEntropy`. -/
theorem microEntropy_apply (n : ℕ) (m ρ : ℝ) :
    microEntropy n m ρ = (n : ℝ)⁻¹ * Real.log (microPartitionFn n (m * n) (ρ * n)) := by rfl

/-- At `n = 0`, `microEntropy 0 m ρ = 0`. -/
@[simp]
theorem microEntropy_zero (m ρ : ℝ) : microEntropy 0 m ρ = 0 := by
  simp [microEntropy_apply]

/-- For `n = 1` and `(M, N) ∈ domainA`, `microPartitionFn 1 M N = 0` because every sign vector on
`Fin 1` is monochromatic. -/
theorem microPartitionFn_one_of_mem_domainA {M N : ℝ} (h : (M, N) ∈ domainA) :
    microPartitionFn 1 M N = 0 := by
  rw [microPartitionFn_def, microMeasureRaw_of_mem_domainA h]
  have hzero : ∀ σ : Fin 1 → Bool, microSignTerm 1 σ M N = 0 := fun σ ↦ by
    rw [microSignTerm_def]
    refine ite_eq_right_iff.mpr fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ?_
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp_all
  simp [hzero]

/-- At `n = 1`, `microEntropy 1 m ρ = 0` for all `m, ρ : ℝ`. -/
@[simp]
theorem microEntropy_one (m ρ : ℝ) : microEntropy 1 m ρ = 0 := by
  rw [microEntropy_apply, Nat.cast_one, inv_one, one_mul, mul_one, mul_one]
  by_cases hρ : 0 < ρ
  · rcases lt_trichotomy |m| ρ with hlt | heq | hgt
    · rw [microPartitionFn_one_of_mem_domainA (mem_domainA_iff.mpr ⟨hρ, hlt⟩), Real.log_zero]
    · have h1 := microPartitionFn_boundary (n := 1) le_rfl hρ heq
      rw [Nat.cast_one, mul_one, mul_one] at h1
      rw [h1, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Real.log_one]
    · rw [microPartitionFn_def, microMeasureRaw_def]
      have h1 : ¬ (0 < ρ ∧ |m| < ρ) := fun ⟨_, h⟩ ↦ not_lt_of_gt hgt h
      have h2 : ¬ (0 < ρ ∧ m = ρ) := fun ⟨_, h⟩ ↦ by subst h; rw [abs_of_pos hρ] at hgt; linarith
      have h3 : ¬ (0 < ρ ∧ m = -ρ) := fun ⟨_, h⟩ ↦ by
        subst h; rw [abs_neg, abs_of_pos hρ] at hgt; linarith
      simp [h1, h2, h3]
  · rw [microPartitionFn_def, microMeasureRaw_def]
    simp [hρ]

/-- Infinite-volume limiting microcanonical entropy
`s(m, ρ) = 1 + log ((√((ρ + m) / 2) + √((ρ - m) / 2)) ^ 2)` (`main.tex:396`). -/
noncomputable def limitEntropy (m ρ : ℝ) : ℝ :=
  1 + Real.log ((Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2)

/-- Definitional expansion of `limitEntropy`. -/
theorem limitEntropy_def :
    limitEntropy = fun m ρ ↦
      1 + Real.log ((Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2) := by rfl

/-- Evaluation of `limitEntropy`. -/
@[simp]
theorem limitEntropy_apply (m ρ : ℝ) :
    limitEntropy m ρ =
      1 + Real.log ((Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2) := by rfl

private lemma add_div_two_nonneg_of_mem_domainAClosureNZ {m ρ : ℝ}
    (h : (m, ρ) ∈ domainAClosureNZ) : 0 ≤ (ρ + m) / 2 := by
  have habs := abs_le.mp (mem_domainAClosureNZ_iff.mp h).2
  linarith

private lemma sub_div_two_nonneg_of_mem_domainAClosureNZ {m ρ : ℝ}
    (h : (m, ρ) ∈ domainAClosureNZ) : 0 ≤ (ρ - m) / 2 := by
  have habs := abs_le.mp (mem_domainAClosureNZ_iff.mp h).2
  linarith

private lemma sqrt_sum_sq_eq_of_mem_domainAClosureNZ {m ρ : ℝ}
    (h : (m, ρ) ∈ domainAClosureNZ) :
    (Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2 = ρ + Real.sqrt (ρ ^ 2 - m ^ 2) := by
  have h1 := add_div_two_nonneg_of_mem_domainAClosureNZ h
  have h2 := sub_div_two_nonneg_of_mem_domainAClosureNZ h
  have hsq : Real.sqrt ((ρ + m) / 2) ^ 2 = (ρ + m) / 2 := Real.sq_sqrt h1
  have hsq2 : Real.sqrt ((ρ - m) / 2) ^ 2 = (ρ - m) / 2 := Real.sq_sqrt h2
  have hprod : 2 * Real.sqrt ((ρ + m) / 2) * Real.sqrt ((ρ - m) / 2) =
      Real.sqrt (ρ ^ 2 - m ^ 2) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc 2 * Real.sqrt ((ρ + m) / 2) * Real.sqrt ((ρ - m) / 2)
        = Real.sqrt 4 * Real.sqrt (((ρ + m) / 2) * ((ρ - m) / 2)) := by
            rw [mul_assoc, ← Real.sqrt_mul h1, ← h4]
      _ = Real.sqrt (4 * (((ρ + m) / 2) * ((ρ - m) / 2))) :=
            (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) _).symm
      _ = Real.sqrt (ρ ^ 2 - m ^ 2) := by congr 1; ring
  calc (Real.sqrt ((ρ + m) / 2) + Real.sqrt ((ρ - m) / 2)) ^ 2
      = Real.sqrt ((ρ + m) / 2) ^ 2 + Real.sqrt ((ρ - m) / 2) ^ 2 +
          2 * Real.sqrt ((ρ + m) / 2) * Real.sqrt ((ρ - m) / 2) := by ring
    _ = (ρ + m) / 2 + (ρ - m) / 2 + Real.sqrt (ρ ^ 2 - m ^ 2) := by rw [hsq, hsq2, hprod]
    _ = ρ + Real.sqrt (ρ ^ 2 - m ^ 2) := by ring

/-- Algebraic identity `s(m, ρ) = 1 + log (ρ + √(ρ² - m²))` on `domainAClosureNZ`. -/
theorem limitEntropy_eq_add_sqrt_sub_sq {m ρ : ℝ} (h : (m, ρ) ∈ domainAClosureNZ) :
    limitEntropy m ρ = 1 + Real.log (ρ + Real.sqrt (ρ ^ 2 - m ^ 2)) := by
  rw [limitEntropy_apply, sqrt_sum_sq_eq_of_mem_domainAClosureNZ h]

/-- Boundary value of `limitEntropy` on `∂𝒜 \ {0}` (`|m| = ρ`, `ρ > 0`):
`s(m, ρ) = 1 + log ρ`. -/
theorem limitEntropy_boundary {m ρ : ℝ} (hρ : 0 < ρ) (hm : |m| = ρ) :
    limitEntropy m ρ = 1 + Real.log ρ := by
  rw [limitEntropy_eq_add_sqrt_sub_sq (mem_domainAClosureNZ_iff.mpr ⟨hρ, hm.le⟩)]
  have hsq : ρ ^ 2 - m ^ 2 = 0 := by rw [← sq_abs m, hm, sub_self]
  rw [hsq, Real.sqrt_zero, add_zero]

/-- Spin-flip symmetry `s(-m, ρ) = s(m, ρ)`. -/
theorem limitEntropy_neg (m ρ : ℝ) : limitEntropy (-m) ρ = limitEntropy m ρ := by
  rw [limitEntropy_apply, limitEntropy_apply]
  have h1 : (ρ + -m) / 2 = (ρ - m) / 2 := by ring
  have h2 : (ρ - -m) / 2 = (ρ + m) / 2 := by ring
  rw [h1, h2, add_comm (Real.sqrt ((ρ - m) / 2))]

/-- Continuity of `limitEntropy` on `domainAClosureNZ`. -/
theorem continuousOn_limitEntropy :
    ContinuousOn (fun p : ℝ × ℝ ↦ limitEntropy p.1 p.2) domainAClosureNZ := by
  have heq : EqOn (fun p : ℝ × ℝ ↦ limitEntropy p.1 p.2)
      (fun p : ℝ × ℝ ↦ 1 + Real.log (p.2 + Real.sqrt (p.2 ^ 2 - p.1 ^ 2)))
      domainAClosureNZ := fun p hp ↦ limitEntropy_eq_add_sqrt_sub_sq hp
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_const.add (ContinuousOn.log ?_ fun p hp ↦ ?_)
  · exact (continuous_snd.add
      ((continuous_snd.pow 2).sub (continuous_fst.pow 2)).sqrt).continuousOn
  · exact ne_of_gt (add_pos_of_pos_of_nonneg (mem_domainAClosureNZ_iff.mp hp).1
      (Real.sqrt_nonneg _))

/-- Extended limiting microcanonical entropy on `EuclideanSpace ℝ (Fin 2)`, valued in `EReal`
(`⊥` outside `domainAClosureNZ`) (`main.tex:1364-1366`). -/
noncomputable def limitEntropyExt (v : EuclideanSpace ℝ (Fin 2)) : EReal :=
  if 0 < v 1 ∧ |v 0| ≤ v 1 then (limitEntropy (v 0) (v 1) : EReal) else ⊥

/-- Definitional expansion of `limitEntropyExt`. -/
theorem limitEntropyExt_def :
    limitEntropyExt = fun v : EuclideanSpace ℝ (Fin 2) ↦
      if 0 < v 1 ∧ |v 0| ≤ v 1 then (limitEntropy (v 0) (v 1) : EReal) else ⊥ := by rfl

/-- Evaluation of `limitEntropyExt` on `domainAClosureNZ`. -/
@[simp]
theorem limitEntropyExt_of_mem_domainAClosureNZ {v : EuclideanSpace ℝ (Fin 2)}
    (hv : (v 0, v 1) ∈ domainAClosureNZ) :
    limitEntropyExt v = (limitEntropy (v 0) (v 1) : EReal) := by
  rw [limitEntropyExt_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_domainAClosureNZ_iff.mp hv) h

/-- Evaluation of `limitEntropyExt` on `domainAE2`. -/
@[simp]
theorem limitEntropyExt_of_mem_domainAE2 {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ domainAE2) :
    limitEntropyExt v = (limitEntropy (v 0) (v 1) : EReal) := by
  have hvA := mem_domainA_iff.mp (mem_domainAE2_iff.mp hv)
  exact limitEntropyExt_of_mem_domainAClosureNZ (mem_domainAClosureNZ_iff.mpr ⟨hvA.1, hvA.2.le⟩)

/-- Evaluation of `limitEntropyExt` outside `domainAClosureNZ`. -/
@[simp]
theorem limitEntropyExt_of_notMem_domainAClosureNZ {v : EuclideanSpace ℝ (Fin 2)}
    (hv : (v 0, v 1) ∉ domainAClosureNZ) :
    limitEntropyExt v = ⊥ := by
  rw [limitEntropyExt_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (mem_domainAClosureNZ_iff.mpr h) hv

/-- Negated extended limiting entropy `-s(m, ρ)` on `EuclideanSpace ℝ (Fin 2)`, valued in `EReal`
(`⊤` outside `domainAClosureNZ`) (`main.tex:1364-1366`). -/
noncomputable def negLimitEntropyE2 (v : EuclideanSpace ℝ (Fin 2)) : EReal :=
  -limitEntropyExt v

/-- Definitional expansion of `negLimitEntropyE2`. -/
theorem negLimitEntropyE2_def :
    negLimitEntropyE2 = fun v : EuclideanSpace ℝ (Fin 2) ↦ -limitEntropyExt v := by rfl

/-- Evaluation of `negLimitEntropyE2`. -/
theorem negLimitEntropyE2_apply (v : EuclideanSpace ℝ (Fin 2)) :
    negLimitEntropyE2 v = -limitEntropyExt v := by rfl

/-- Evaluation of `negLimitEntropyE2` on `domainAClosureNZ`. -/
@[simp]
theorem negLimitEntropyE2_of_mem_domainAClosureNZ {v : EuclideanSpace ℝ (Fin 2)}
    (hv : (v 0, v 1) ∈ domainAClosureNZ) :
    negLimitEntropyE2 v = ((-limitEntropy (v 0) (v 1) : ℝ) : EReal) := by
  rw [negLimitEntropyE2_apply, limitEntropyExt_of_mem_domainAClosureNZ hv, EReal.coe_neg]

/-- Evaluation of `negLimitEntropyE2` on `domainAE2`. -/
@[simp]
theorem negLimitEntropyE2_of_mem_domainAE2 {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ domainAE2) :
    negLimitEntropyE2 v = ((-limitEntropy (v 0) (v 1) : ℝ) : EReal) := by
  rw [negLimitEntropyE2_apply, limitEntropyExt_of_mem_domainAE2 hv, EReal.coe_neg]

/-- Evaluation of `negLimitEntropyE2` outside `domainAClosureNZ`. -/
@[simp]
theorem negLimitEntropyE2_of_notMem_domainAClosureNZ {v : EuclideanSpace ℝ (Fin 2)}
    (hv : (v 0, v 1) ∉ domainAClosureNZ) :
    negLimitEntropyE2 v = ⊤ := by
  rw [negLimitEntropyE2_apply, limitEntropyExt_of_notMem_domainAClosureNZ hv, EReal.neg_bot]

end EntropyDefs

/-! ### Bivariate Lorentzian Polynomial and Concavity of `log Z_n` and `s_n` -/

section LorentzianConcavity

/-- Bivariate coefficient sequence `b_j = choose d j / ((j + 1)! (d - j + 1)!)` for `P_n`
(`main.tex:1159`). -/
noncomputable def microPolyCoeff (d : ℕ) (j : Fin (d + 1)) : ℝ :=
  (Nat.choose d j.1 : ℝ) / (((j.1 + 1).factorial * (d - j.1 + 1).factorial : ℕ) : ℝ)

/-- Definitional expansion of `microPolyCoeff`. -/
theorem microPolyCoeff_def (d : ℕ) :
    microPolyCoeff d = fun j : Fin (d + 1) ↦
      (Nat.choose d j.1 : ℝ) / (((j.1 + 1).factorial * (d - j.1 + 1).factorial : ℕ) : ℝ) := by
  rfl

/-- Evaluation of `microPolyCoeff`. -/
@[simp]
theorem microPolyCoeff_apply (d : ℕ) (j : Fin (d + 1)) :
    microPolyCoeff d j =
      (Nat.choose d j.1 : ℝ) / (((j.1 + 1).factorial * (d - j.1 + 1).factorial : ℕ) : ℝ) := by
  rfl

/-- Strict positivity of `microPolyCoeff d j`. -/
theorem microPolyCoeff_pos (d : ℕ) (j : Fin (d + 1)) : 0 < microPolyCoeff d j := by
  rw [microPolyCoeff_apply]
  refine div_pos ?_ ?_
  · exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp j.2)
  · exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

/-- Nonnegativity of `microPolyCoeff d j`. -/
theorem microPolyCoeff_nonneg (d : ℕ) (j : Fin (d + 1)) : 0 ≤ microPolyCoeff d j :=
  (microPolyCoeff_pos d j).le

/-- Degree-`d` bivariate homogenization polynomial representing `Z_{d + 2}` (`main.tex:1159`). -/
noncomputable def microPoly (d : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.bivarHomogenize d (microPolyCoeff d)

/-- Definitional expansion of `microPoly`. -/
theorem microPoly_def (d : ℕ) :
    microPoly d = MvPolynomial.bivarHomogenize d (microPolyCoeff d) := by rfl

private lemma coeff_identity_microPoly (d j : ℕ) (hj : j ≤ d) :
    ((d + 2 : ℝ) * (d + 1 : ℝ)) *
        ((Nat.choose d j : ℝ) / (((j + 1).factorial * (d - j + 1).factorial : ℕ) : ℝ)) =
      (Nat.choose (d + 2) (j + 1) : ℝ) / ((j.factorial * (d - j).factorial : ℕ) : ℝ) := by
  have hd1 : (((j + 1).factorial * (d - j + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hd2 : ((j.factorial * (d - j).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_div_assoc', div_eq_div_iff hd1 hd2]
  norm_cast
  have h1 := Nat.choose_mul_factorial_mul_factorial hj
  have h2 := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ d + 2 by omega)
  rw [show d + 2 - (j + 1) = d - j + 1 by omega] at h2
  calc (d + 2) * (d + 1) * d.choose j * (j.factorial * (d - j).factorial)
      = (d + 2) * (d + 1) * (d.choose j * j.factorial * (d - j).factorial) := by ring
    _ = (d + 2) * (d + 1) * d.factorial := by rw [h1]
    _ = (d + 2).factorial := by
      rw [Nat.factorial_succ (d + 1), Nat.factorial_succ d]; ring
    _ = (d + 2).choose (j + 1) * (j + 1).factorial * (d - j + 1).factorial := h2.symm
    _ = (d + 2).choose (j + 1) * ((j + 1).factorial * (d - j + 1).factorial) := by ring

/-- Exact polynomial representation of `Z_n(M, N)` for `2 ≤ n` and `(M, N) ∈ domainA`
(`main.tex:1159`). -/
theorem microPartitionFn_eq_eval_microPoly {n : ℕ} (hn : 2 ≤ n) {M N : ℝ}
    (h : (M, N) ∈ domainA) :
    microPartitionFn n M N =
      ((n : ℝ) * (n - 1 : ℝ) / 2) *
        MvPolynomial.eval ![(N + M) / 2, (N - M) / 2] (microPoly (n - 2)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, microPartitionFn_eq_sum_of_mem_domainA_raw (by omega) h]
  rw [microPoly_def, MvPolynomial.bivarHomogenize_def, map_sum]
  simp_rw [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hn1 : ((d + 2 : ℕ) : ℝ) - 1 = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
  have hpref : (((d + 2 : ℕ) : ℝ) * (((d + 2 : ℕ) : ℝ) - 1) / 2) =
      (1 / 2 : ℝ) * (((d + 2 : ℝ) * (d + 1 : ℝ))) := by
    rw [hn1]; push_cast; ring
  rw [hpref, mul_assoc]
  congr 1
  rw [Finset.mul_sum, show d + 2 - 1 = d + 1 by omega]
  refine Finset.sum_bij
    (fun k (hk : k ∈ Finset.Icc 1 (d + 1)) ↦
      (⟨k - 1, by have hk' := Finset.mem_Icc.mp hk; omega⟩ : Fin (d + 1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb hab ↦ by
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      have hval : a - 1 = b - 1 := congrArg Fin.val hab
      omega)
    (fun j _ ↦ ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩)
    (fun k hk ↦ ?_)
  have hk' := Finset.mem_Icc.mp hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk'.1
  have hj : j ≤ d := by omega
  simp only [Nat.add_sub_cancel]
  have hsub : d + 2 - (j + 1) - 1 = d - j := by omega
  rw [hsub]
  have hcoef := coeff_identity_microPoly d j hj
  push_cast
  calc (Nat.choose (d + 2) (j + 1) : ℝ) *
        (((N + M) / 2) ^ j / (j.factorial : ℝ)) *
        (((N - M) / 2) ^ (d - j) / ((d - j).factorial : ℝ))
      = ((Nat.choose (d + 2) (j + 1) : ℝ) / ((j.factorial * (d - j).factorial : ℕ) : ℝ)) *
          ((N + M) / 2) ^ j * ((N - M) / 2) ^ (d - j) := by push_cast; ring
    _ = ((d + 2 : ℝ) * (d + 1 : ℝ)) *
          ((Nat.choose d j : ℝ) / (((j + 1).factorial * (d - j + 1).factorial : ℕ) : ℝ)) *
          ((N + M) / 2) ^ j * ((N - M) / 2) ^ (d - j) := by rw [hcoef]
    _ = ((d + 2 : ℝ) * (d + 1 : ℝ)) *
          (microPolyCoeff d ⟨j, by omega⟩ * ((N + M) / 2) ^ j * ((N - M) / 2) ^ (d - j)) := by
        rw [microPolyCoeff_apply]; ring

private lemma factorial_succ_sq_le (a : ℕ) :
    (a + 1).factorial ^ 2 ≤ a.factorial * (a + 2).factorial := by
  calc (a + 1).factorial ^ 2
      = (a + 1) * a.factorial * (a + 1).factorial := by rw [sq, Nat.factorial_succ a]
    _ ≤ (a + 2) * a.factorial * (a + 1).factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = a.factorial * ((a + 2) * (a + 1).factorial) := by ring
    _ = a.factorial * (a + 2).factorial := by rw [Nat.factorial_succ (a + 1)]

/-- Ultra-log-concavity of the coefficient sequence `microPolyCoeff d` (`main.tex:1161-1168`). -/
theorem isUltraLogConcaveFin_microPolyCoeff (d : ℕ) :
    IsUltraLogConcaveFin (microPolyCoeff d) := by
  rw [isUltraLogConcaveFin_iff]
  intro k hk
  simp only [microPolyCoeff_apply]
  let D : ℕ → ℝ := fun j ↦ (((j + 1).factorial * (d - j + 1).factorial : ℕ) : ℝ)
  have hD_pos : ∀ j, 0 < D j := fun j ↦ by
    dsimp [D]; exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hD_le : D (k + 1) ^ 2 ≤ D k * D (k + 2) := by
    dsimp [D]
    norm_cast
    have h1 := factorial_succ_sq_le (k + 1)
    have h2 := factorial_succ_sq_le (d - k - 1)
    rw [show d - (k + 1) + 1 = (d - k - 1) + 1 by omega]
    rw [show d - k + 1 = (d - k - 1) + 2 by omega]
    rw [show d - (k + 2) + 1 = d - k - 1 by omega]
    calc ((k + 1 + 1).factorial * (d - k - 1 + 1).factorial) ^ 2
        = (k + 1 + 1).factorial ^ 2 * (d - k - 1 + 1).factorial ^ 2 := by ring
      _ ≤ ((k + 1).factorial * (k + 1 + 2).factorial) *
            ((d - k - 1).factorial * (d - k - 1 + 2).factorial) :=
          Nat.mul_le_mul h1 h2
      _ = (k + 1).factorial * (d - k - 1 + 2).factorial *
            ((k + 2 + 1).factorial * (d - k - 1).factorial) := by ring
  have hnum_nn : 0 ≤ (d.choose (k + 1) : ℝ) ^ 2 *
      ((d.choose k : ℝ) * (d.choose (k + 2) : ℝ)) := by positivity
  calc (d.choose (k + 1) : ℝ) ^ 2 *
        ((d.choose k : ℝ) / D k * ((d.choose (k + 2) : ℝ) / D (k + 2)))
      = ((d.choose (k + 1) : ℝ) ^ 2 * ((d.choose k : ℝ) * (d.choose (k + 2) : ℝ))) /
          (D k * D (k + 2)) := by ring
    _ ≤ ((d.choose (k + 1) : ℝ) ^ 2 * ((d.choose k : ℝ) * (d.choose (k + 2) : ℝ))) /
          (D (k + 1) ^ 2) :=
        div_le_div_of_nonneg_left hnum_nn (pow_pos (hD_pos (k + 1)) 2) hD_le
    _ = (d.choose k : ℝ) * (d.choose (k + 2) : ℝ) * ((d.choose (k + 1) : ℝ) / D (k + 1)) ^ 2 := by
        ring

/-- `microPoly d` has Lorentzian quadratic derivatives of degree `d`. -/
theorem hasLorentzianQuadDerivs_microPoly (d : ℕ) : (microPoly d).HasLorentzianQuadDerivs d := by
  rw [microPoly_def, MvPolynomial.hasLorentzianQuadDerivs_bivarHomogenize_iff
    (microPolyCoeff_nonneg d)]
  exact isUltraLogConcaveFin_microPolyCoeff d

/-- Exact monomial support `{a : Fin 2 →₀ ℕ | a.degree = d}` of `microPoly d`. -/
theorem support_microPoly (d : ℕ) :
    ((microPoly d).support : Set (Fin 2 →₀ ℕ)) = {a : Fin 2 →₀ ℕ | a.degree = d} := by
  ext a
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff, mem_ofPred_eq]
  have hdeg : (microPoly d).IsHomogeneous d := by
    rw [microPoly_def]; exact MvPolynomial.bivarHomogenize_isHomogeneous d (microPolyCoeff d)
  constructor
  · intro ha
    by_contra hne
    exact ha (hdeg.coeff_eq_zero hne)
  · intro ha
    have hsum : a 0 + a 1 = d := by
      have ha' := ha
      rw [Finsupp.degree_apply] at ha'
      rw [Finset.sum_subset (Finset.subset_univ a.support)
        (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_two] at ha'
      exact ha'
    have hcoeff : (microPoly d).coeff a = microPolyCoeff d ⟨a 0, by omega⟩ := by
      rw [microPoly_def, MvPolynomial.bivarHomogenize_def, MvPolynomial.coeff_sum]
      have hterm : ∀ k : Fin (d + 1),
          (MvPolynomial.C (microPolyCoeff d k) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^
            (k : ℕ) * MvPolynomial.X 1 ^ (d - (k : ℕ))).coeff a =
          if k.1 = a 0 then microPolyCoeff d k else 0 := fun k ↦ by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply,
          MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, zero_add,
          mul_one, mul_one, MvPolynomial.coeff_monomial]
        have heq_iff : Finsupp.single (0 : Fin 2) (k : ℕ) + Finsupp.single 1 (d - (k : ℕ)) = a ↔
            k.1 = a 0 := by
          constructor
          · intro heq
            have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
            simpa using h0
          · intro hk0
            ext i; fin_cases i
            · simp [hk0]
            · simp; omega
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (heq_iff.mp h1) h2
        · exact absurd (heq_iff.mpr h2) h1
        · rfl
      simp_rw [hterm]
      rw [Finset.sum_eq_single ⟨a 0, by omega⟩]
      · simp
      · intro b _ hb
        have hne : b.1 ≠ a 0 := fun h ↦ hb (Fin.ext h)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hcoeff]
    exact (microPolyCoeff_pos d ⟨a 0, by omega⟩).ne'

/-- `microPoly d` is nonzero for every `d : ℕ`. -/
theorem microPoly_ne_zero (d : ℕ) : microPoly d ≠ 0 := by
  intro h0
  have hmem : Finsupp.single (0 : Fin 2) d ∈ ((microPoly d).support : Set (Fin 2 →₀ ℕ)) := by
    rw [support_microPoly]
    simp [Finsupp.degree_single]
  rw [h0, MvPolynomial.support_zero, Finset.coe_empty] at hmem
  exact hmem

/-- `microPoly d` is a Lorentzian polynomial of degree `d` (`main.tex:1169`). -/
theorem isLorentzian_microPoly (d : ℕ) : (microPoly d).IsLorentzian d := by
  rw [MvPolynomial.isLorentzian_iff]
  refine ⟨hasLorentzianQuadDerivs_microPoly d, ?_⟩
  rw [support_microPoly]
  exact isMConvex_degree_eq d

/-- Log-concavity of the microcanonical partition function `Z_n(M, N)` on `domainA` for `2 ≤ n`
(`main.tex:1169-1170`). -/
theorem concaveOn_log_microPartitionFn {n : ℕ} (hn : 2 ≤ n) :
    ConcaveOn ℝ domainA (fun p : ℝ × ℝ ↦ Real.log (microPartitionFn n p.1 p.2)) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p ↦ ![(p.2 + p.1) / 2, (p.2 - p.1) / 2]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hlor := (isLorentzian_microPoly (n - 2)).concaveOn_log_eval (microPoly_ne_zero (n - 2))
  have hcomp : ConcaveOn ℝ (L ⁻¹' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)))
      (fun p : ℝ × ℝ ↦ Real.log (MvPolynomial.eval (L p) (microPoly (n - 2)))) :=
    hlor.comp_linearMap L
  have hsub : domainA ⊆ L ⁻¹' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)) := by
    intro p hp i _
    fin_cases i
    · exact pos_add_div_two_of_mem_domainA hp
    · exact pos_sub_div_two_of_mem_domainA hp
  have hconc_eval : ConcaveOn ℝ domainA
      (fun p : ℝ × ℝ ↦ Real.log (MvPolynomial.eval (L p) (microPoly (n - 2)))) :=
    hcomp.subset hsub convex_domainA
  let c : ℝ := (n : ℝ) * (n - 1 : ℝ) / 2
  have hc : 0 < c := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [c]; nlinarith
  have hconc_add : ConcaveOn ℝ domainA
      (fun p : ℝ × ℝ ↦ Real.log c + Real.log (MvPolynomial.eval (L p) (microPoly (n - 2)))) :=
    (concaveOn_const (Real.log c) convex_domainA).add hconc_eval
  refine hconc_add.congr fun p hp ↦ ?_
  rw [microPartitionFn_eq_eval_microPoly hn hp]
  have heval_pos : 0 < MvPolynomial.eval (L p) (microPoly (n - 2)) := by
    refine MvPolynomial.eval_pos_of_ne_zero
      (isLorentzian_microPoly (n - 2)).coeff_nonneg (microPoly_ne_zero (n - 2)) fun i ↦ ?_
    exact hsub hp i (Set.mem_univ i)
  change Real.log c + Real.log (MvPolynomial.eval (L p) (microPoly (n - 2))) =
    Real.log (c * MvPolynomial.eval (L p) (microPoly (n - 2)))
  rw [Real.log_mul hc.ne' heval_pos.ne']

/-- Concavity of the finite-volume microcanonical entropy `s_n(m, ρ)` on `domainA` for `2 ≤ n`
(`thm:microcanonical entropy regularity`, `main.tex:337-338, 1170`). -/
theorem concaveOn_microEntropy {n : ℕ} (hn : 2 ≤ n) :
    ConcaveOn ℝ domainA (fun p : ℝ × ℝ ↦ microEntropy n p.1 p.2) := by
  let S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (n : ℝ) • LinearMap.id
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsub : domainA ⊆ S ⁻¹' domainA := fun p hp ↦ by
    change ((n : ℝ) * p.1, (n : ℝ) * p.2) ∈ domainA
    rw [mem_domainA_iff] at hp ⊢
    exact ⟨mul_pos hn_pos hp.1,
      by rw [abs_mul, abs_of_pos hn_pos]; exact mul_lt_mul_of_pos_left hp.2 hn_pos⟩
  have hcomp := ((concaveOn_log_microPartitionFn hn).comp_linearMap S).subset hsub convex_domainA
  have hsmul := hcomp.smul (inv_nonneg.mpr hn_pos.le)
  refine hsmul.congr fun p _ ↦ ?_
  simp only [smul_eq_mul, Function.comp_apply, S, LinearMap.smul_apply, LinearMap.id_apply,
    Prod.smul_fst, Prod.smul_snd, microEntropy_apply]
  rw [mul_comm p.1 (n : ℝ), mul_comm p.2 (n : ℝ)]

/-- Concavity of `s_n` viewed on `domainAE2 ⊆ EuclideanSpace ℝ (Fin 2)` for `2 ≤ n`. -/
theorem concaveOn_microEntropy_E2 {n : ℕ} (hn : 2 ≤ n) :
    ConcaveOn ℝ domainAE2 (fun v : EuclideanSpace ℝ (Fin 2) ↦ microEntropy n (v 0) (v 1)) := by
  have hsub : domainAE2 ⊆ (prodToE2.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℝ × ℝ)) ⁻¹' domainA :=
    fun v hv ↦ by simpa [prodToE2_symm_apply] using mem_domainAE2_iff.mp hv
  exact (((concaveOn_microEntropy hn).comp_linearMap
    (prodToE2.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (ℝ × ℝ))).subset hsub
    convex_domainAE2).congr fun v _ ↦ by simp [prodToE2_symm_apply]

end LorentzianConcavity

/-! ### Repaired Upper Bound, Lower Bound, and Pointwise Regularity -/

section EntropyBounds

private lemma sum_sq_Icc_le_pow {n : ℕ} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (Nat.choose n k : ℝ) ^ 2 * a ^ k * b ^ (n - k) ≤
      ((Real.sqrt a + Real.sqrt b) ^ 2) ^ n := by
  let f : ℕ → ℝ := fun k ↦ (Nat.choose n k : ℝ) * (Real.sqrt a) ^ k * (Real.sqrt b) ^ (n - k)
  have hf_nn : ∀ k ∈ Finset.range (n + 1), 0 ≤ f k := fun k _ ↦ by
    dsimp [f]; positivity
  have hterm : ∀ k ∈ Finset.Icc 1 (n - 1),
      (Nat.choose n k : ℝ) ^ 2 * a ^ k * b ^ (n - k) = f k ^ 2 := fun k _ ↦ by
    dsimp [f]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, mul_comm (n - k) 2,
      pow_mul, pow_mul, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hsub : Finset.Icc 1 (n - 1) ⊆ Finset.range (n + 1) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    exact Finset.mem_range.mpr (by omega)
  calc ∑ k ∈ Finset.Icc 1 (n - 1), (Nat.choose n k : ℝ) ^ 2 * a ^ k * b ^ (n - k)
      = ∑ k ∈ Finset.Icc 1 (n - 1), f k ^ 2 := Finset.sum_congr rfl hterm
    _ ≤ ∑ k ∈ Finset.range (n + 1), f k ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ sq_nonneg (f k)
    _ ≤ (∑ k ∈ Finset.range (n + 1), f k) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg hf_nn
    _ = ((Real.sqrt a + Real.sqrt b) ^ n) ^ 2 := by
        congr 1
        have hbin := add_pow (Real.sqrt a) (Real.sqrt b) n
        rw [hbin]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [f]; ring
    _ = ((Real.sqrt a + Real.sqrt b) ^ 2) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]

/-- Repaired sharp Cauchy–Schwarz upper bound (`main.tex:1172-1176` repaired without false `L1174`):
`Z_n(mn, ρn) ≤ (1 / (2 (ρ² - m²))) exp(n s(m, ρ))` for `2 ≤ n` and `(m, ρ) ∈ domainA`. -/
theorem microPartitionFn_le_exp_limitEntropy {n : ℕ} (hn : 2 ≤ n) {m ρ : ℝ}
    (h : (m, ρ) ∈ domainA) :
    microPartitionFn n (m * n) (ρ * n) ≤
      (1 / (2 * (ρ ^ 2 - m ^ 2))) * Real.exp (n * limitEntropy m ρ) := by
  let a : ℝ := (ρ + m) / 2
  let b : ℝ := (ρ - m) / 2
  have ha : 0 < a := pos_add_div_two_of_mem_domainA h
  have hb : 0 < b := pos_sub_div_two_of_mem_domainA h
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hab_eq : 4 * a * b = ρ ^ 2 - m ^ 2 := by dsimp [a, b]; ring
  rw [microPartitionFn_eq_sum_of_mem_domainA hn h]
  have hrewrite : ∀ k ∈ Finset.Icc 1 (n - 1),
      (Nat.choose n k : ℝ) *
          (((ρ * n + m * n) / 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          (((ρ * n - m * n) / 2) ^ (n - k - 1) / ((n - k - 1).factorial : ℝ)) =
        ((n : ℝ) ^ (n - 2) / (a * b * (n.factorial : ℝ))) *
          (((k * (n - k) : ℕ) : ℝ) * ((Nat.choose n k : ℝ) ^ 2 * a ^ k * b ^ (n - k))) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := hk.1
    have hkn : k ≤ n - 1 := hk.2
    have hk_le_n : k ≤ n := by omega
    have hbinom := Nat.choose_mul_factorial_mul_factorial hk_le_n
    have hfac1 : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      have hNat : k.factorial = k * (k - 1).factorial := by
        cases k with
        | zero => omega
        | succ k' => rw [Nat.factorial_succ, Nat.add_sub_cancel]
      exact_mod_cast hNat
    have hfac2 : ((n - k).factorial : ℝ) = ((n - k : ℕ) : ℝ) * ((n - k - 1).factorial : ℝ) := by
      have hNat : (n - k).factorial = (n - k) * (n - k - 1).factorial := by
        have hpos : 0 < n - k := by omega
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [ht, Nat.factorial_succ]; simp
      exact_mod_cast hNat
    have hchoose_sq : (Nat.choose n k : ℝ) * ((k - 1).factorial : ℝ)⁻¹ *
        ((n - k - 1).factorial : ℝ)⁻¹ =
        (k : ℝ) * ((n - k : ℕ) : ℝ) * ((Nat.choose n k : ℝ) ^ 2 / (n.factorial : ℝ)) := by
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k ≠ 0)
      have hkf : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnkf : ((n - k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hbinomR : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast hbinom
      rw [hfac1, hfac2] at hbinomR
      field_simp [hk_ne, hnk_ne, hkf, hnkf, hnf]
      nlinarith [hbinomR]
    have hpows : ((ρ * n + m * n) / 2) ^ (k - 1) * ((ρ * n - m * n) / 2) ^ (n - k - 1) =
        (n : ℝ) ^ (n - 2) * (a ^ k * b ^ (n - k)) / (a * b) := by
      rw [show (ρ * n + m * n) / 2 = (n : ℝ) * a by dsimp [a]; ring]
      rw [show (ρ * n - m * n) / 2 = (n : ℝ) * b by dsimp [b]; ring]
      rw [mul_pow, mul_pow]
      have ha_pow : a ^ k = a * a ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hb_pow : b ^ (n - k) = b * b ^ (n - k - 1) := by
        conv_lhs => rw [show n - k = (n - k - 1) + 1 by omega, pow_succ']
      have hn_pow : (n : ℝ) ^ (k - 1) * (n : ℝ) ^ (n - k - 1) = (n : ℝ) ^ (n - 2) := by
        rw [← pow_add, show (k - 1) + (n - k - 1) = n - 2 by omega]
      rw [ha_pow, hb_pow]
      field_simp [ha.ne', hb.ne']
      rw [← hn_pow]
    calc (Nat.choose n k : ℝ) *
          (((ρ * n + m * n) / 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
          (((ρ * n - m * n) / 2) ^ (n - k - 1) / ((n - k - 1).factorial : ℝ))
        = (((ρ * n + m * n) / 2) ^ (k - 1) * ((ρ * n - m * n) / 2) ^ (n - k - 1)) *
            ((Nat.choose n k : ℝ) * ((k - 1).factorial : ℝ)⁻¹ * ((n - k - 1).factorial : ℝ)⁻¹) := by
          ring
      _ = ((n : ℝ) ^ (n - 2) * (a ^ k * b ^ (n - k)) / (a * b)) *
            ((k : ℝ) * ((n - k : ℕ) : ℝ) * ((Nat.choose n k : ℝ) ^ 2 / (n.factorial : ℝ))) := by
          rw [hpows, hchoose_sq]
      _ = ((n : ℝ) ^ (n - 2) / (a * b * (n.factorial : ℝ))) *
            (((k * (n - k) : ℕ) : ℝ) * ((Nat.choose n k : ℝ) ^ 2 * a ^ k * b ^ (n - k))) := by
          push_cast; ring
  rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum]
  have hquad_le : ∀ k ∈ Finset.Icc 1 (n - 1),
      ((k * (n - k) : ℕ) : ℝ) * ((Nat.choose n k : ℝ) ^ 2 * a ^ k * b ^ (n - k)) ≤
        ((n : ℝ) ^ 2 / 4) * ((Nat.choose n k : ℝ) ^ 2 * a ^ k * b ^ (n - k)) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hle : ((k * (n - k) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
      have hkn : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
        rw [Nat.cast_sub (by omega : k ≤ n)]
      push_cast; rw [hkn]
      nlinarith [sq_nonneg ((n : ℝ) - 2 * k)]
    refine mul_le_mul_of_nonneg_right hle (by positivity)
  have hsum_le : ∑ k ∈ Finset.Icc 1 (n - 1),
      ((k * (n - k) : ℕ) : ℝ) * ((Nat.choose n k : ℝ) ^ 2 * a ^ k * b ^ (n - k)) ≤
      ((n : ℝ) ^ 2 / 4) * ((Real.sqrt a + Real.sqrt b) ^ 2) ^ n := by
    calc ∑ k ∈ Finset.Icc 1 (n - 1),
          ((k * (n - k) : ℕ) : ℝ) * ((Nat.choose n k : ℝ) ^ 2 * a ^ k * b ^ (n - k))
        ≤ ∑ k ∈ Finset.Icc 1 (n - 1),
            ((n : ℝ) ^ 2 / 4) * ((Nat.choose n k : ℝ) ^ 2 * a ^ k * b ^ (n - k)) :=
          Finset.sum_le_sum hquad_le
      _ = ((n : ℝ) ^ 2 / 4) *
            ∑ k ∈ Finset.Icc 1 (n - 1), (Nat.choose n k : ℝ) ^ 2 * a ^ k * b ^ (n - k) := by
          rw [← Finset.mul_sum]
      _ ≤ ((n : ℝ) ^ 2 / 4) * ((Real.sqrt a + Real.sqrt b) ^ 2) ^ n :=
          mul_le_mul_of_nonneg_left (sum_sq_Icc_le_pow a b ha.le hb.le) (by positivity)
  have hexp_fact : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n :=
    Real.pow_div_factorial_le_exp (n : ℝ) hn_pos.le n
  have hsum_pos : 0 < (Real.sqrt a + Real.sqrt b) ^ 2 :=
    pow_pos (add_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)) 2
  have hexp_lim : Real.exp (n * limitEntropy m ρ) =
      Real.exp n * ((Real.sqrt a + Real.sqrt b) ^ 2) ^ n := by
    rw [limitEntropy_apply, mul_add, Real.exp_add, mul_one, Real.exp_nat_mul,
      Real.exp_log hsum_pos]
  have hpref_nn : 0 ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ (n - 2) / (a * b * (n.factorial : ℝ))) := by
    positivity
  have hnn_eq : (n : ℝ) ^ (n - 2) * (n : ℝ) ^ 2 = (n : ℝ) ^ n := by
    rw [← pow_add, show (n - 2) + 2 = n by omega]
  calc (1 / 2 : ℝ) * ((n : ℝ) ^ (n - 2) / (a * b * (n.factorial : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (n - 1),
          ((k * (n - k) : ℕ) : ℝ) * ((Nat.choose n k : ℝ) ^ 2 * a ^ k * b ^ (n - k)))
      = ((1 / 2 : ℝ) * ((n : ℝ) ^ (n - 2) / (a * b * (n.factorial : ℝ)))) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            ((k * (n - k) : ℕ) : ℝ) * ((Nat.choose n k : ℝ) ^ 2 * a ^ k * b ^ (n - k)) := by ring
    _ ≤ ((1 / 2 : ℝ) * ((n : ℝ) ^ (n - 2) / (a * b * (n.factorial : ℝ)))) *
          (((n : ℝ) ^ 2 / 4) * ((Real.sqrt a + Real.sqrt b) ^ 2) ^ n) :=
        mul_le_mul_of_nonneg_left hsum_le hpref_nn
    _ = (1 / (2 * (ρ ^ 2 - m ^ 2))) *
          (((n : ℝ) ^ n / (n.factorial : ℝ)) * ((Real.sqrt a + Real.sqrt b) ^ 2) ^ n) := by
        rw [← hab_eq]
        field_simp [ha.ne', hb.ne']
        nlinarith [hnn_eq]
    _ ≤ (1 / (2 * (ρ ^ 2 - m ^ 2))) * (Real.exp n * ((Real.sqrt a + Real.sqrt b) ^ 2) ^ n) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hexp_fact (by positivity)) ?_
        rw [← hab_eq]; positivity
    _ = (1 / (2 * (ρ ^ 2 - m ^ 2))) * Real.exp (n * limitEntropy m ρ) := by rw [hexp_lim]

/-- Repaired finite-volume entropy upper bound for `2 ≤ n` and `(m, ρ) ∈ domainA`:
`s_n(m, ρ) ≤ s(m, ρ) + log(1 / (2 (ρ² - m²))) / n`. -/
theorem microEntropy_le {n : ℕ} (hn : 2 ≤ n) {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    microEntropy n m ρ ≤ limitEntropy m ρ + Real.log (1 / (2 * (ρ ^ 2 - m ^ 2))) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hZ_pos : 0 < microPartitionFn n (m * n) (ρ * n) :=
    microPartitionFn_pos_of_mem_domainA hn h
  have hdiff_pos : 0 < ρ ^ 2 - m ^ 2 := by
    have h1 := pos_add_div_two_of_mem_domainA h
    have h2 := pos_sub_div_two_of_mem_domainA h
    nlinarith
  have hc_pos : 0 < 1 / (2 * (ρ ^ 2 - m ^ 2)) := by positivity
  have hlog_le := Real.log_le_log hZ_pos (microPartitionFn_le_exp_limitEntropy hn h)
  rw [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
  rw [microEntropy_apply]
  calc (n : ℝ)⁻¹ * Real.log (microPartitionFn n (m * n) (ρ * n))
      ≤ (n : ℝ)⁻¹ * (Real.log (1 / (2 * (ρ ^ 2 - m ^ 2))) + n * limitEntropy m ρ) :=
        mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hn_pos.le)
    _ = limitEntropy m ρ + Real.log (1 / (2 * (ρ ^ 2 - m ^ 2))) / n := by
        field_simp [hn_pos.ne']; ring

/-- Uniform-in-`n` pointwise upper bound on `s_n(m, ρ)` for `2 ≤ n` and `(m, ρ) ∈ domainA`. -/
theorem microEntropy_le_of_ge_two {n : ℕ} (hn : 2 ≤ n) {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    microEntropy n m ρ ≤
      limitEntropy m ρ + max (Real.log (1 / (2 * (ρ ^ 2 - m ^ 2)))) 0 / 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  refine (microEntropy_le hn h).trans ?_
  have hle : Real.log (1 / (2 * (ρ ^ 2 - m ^ 2))) / n ≤
      max (Real.log (1 / (2 * (ρ ^ 2 - m ^ 2)))) 0 / 2 :=
    calc Real.log (1 / (2 * (ρ ^ 2 - m ^ 2))) / n
        ≤ max (Real.log (1 / (2 * (ρ ^ 2 - m ^ 2)))) 0 / n :=
          div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le
      _ ≤ max (Real.log (1 / (2 * (ρ ^ 2 - m ^ 2)))) 0 / 2 :=
          div_le_div_of_nonneg_left (le_max_right _ _) (by norm_num) hn2
  linarith

/-- Single-term lower bound on `Z_n(mn, ρn)` from the `k = n - 1` summand (`main.tex:1178`). -/
theorem microPartitionFn_ge_single_term {n : ℕ} (hn : 2 ≤ n) {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    (1 / 2 : ℝ) * (n : ℝ) * (((ρ * n + m * n) / 2) ^ (n - 2) / ((n - 2).factorial : ℝ)) ≤
      microPartitionFn n (m * n) (ρ * n) := by
  rw [microPartitionFn_eq_sum_of_mem_domainA hn h, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have ha : 0 < (ρ * n + m * n) / 2 := by
    have := pos_add_div_two_of_mem_domainA h
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hb : 0 < (ρ * n - m * n) / 2 := by
    have := pos_sub_div_two_of_mem_domainA h
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hmem : n - 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsingle := Finset.single_le_sum (f := fun k ↦
      (Nat.choose n k : ℝ) *
        (((ρ * n + m * n) / 2) ^ (k - 1) / ((k - 1).factorial : ℝ)) *
        (((ρ * n - m * n) / 2) ^ (n - k - 1) / ((n - k - 1).factorial : ℝ)))
    (fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (pow_nonneg ha.le _) (Nat.cast_nonneg _)))
      (div_nonneg (pow_nonneg hb.le _) (Nat.cast_nonneg _))) hmem
  have hchoose : Nat.choose n (n - 1) = n := by
    rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
      Nat.choose_one_right]
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  have hsub2 : n - (n - 1) - 1 = 0 := by omega
  rw [hchoose, hsub1, hsub2, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    at hsingle
  exact hsingle

private lemma factorial_sub_two_le_pow (n : ℕ) (hn : 2 ≤ n) :
    (n - 2).factorial ≤ n ^ (n - 2) := by
  have hgen : ∀ k ≤ n, k.factorial ≤ n ^ k := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul hk (ih (by omega))
  exact hgen (n - 2) (by omega)

/-- Elementary pointwise lower bound on `s_n(m, ρ)` for `2 ≤ n` and `(m, ρ) ∈ domainA`. -/
theorem microEntropy_ge_of_ge_two {n : ℕ} (hn : 2 ≤ n) {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    ((n - 2 : ℕ) : ℝ) / n * Real.log ((ρ + m) / 2) ≤ microEntropy n m ρ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ha : 0 < (ρ + m) / 2 := pos_add_div_two_of_mem_domainA h
  have hfac_le : ((n - 2).factorial : ℝ) ≤ (n : ℝ) ^ (n - 2) := by
    exact_mod_cast factorial_sub_two_le_pow n hn
  have hpref_ge :
      (1 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) ^ (n - 2) / ((n - 2).factorial : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (n - 2) / ((n - 2).factorial : ℝ) :=
      (one_le_div (by exact_mod_cast Nat.factorial_pos (n - 2))).mpr hfac_le
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hZ_ge : ((ρ + m) / 2) ^ (n - 2) ≤ microPartitionFn n (m * n) (ρ * n) := by
    refine le_trans ?_ (microPartitionFn_ge_single_term hn h)
    have hrw : (1 / 2 : ℝ) * (n : ℝ) * (((ρ * n + m * n) / 2) ^ (n - 2) /
        ((n - 2).factorial : ℝ)) =
        ((1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) ^ (n - 2) / ((n - 2).factorial : ℝ))) *
          ((ρ + m) / 2) ^ (n - 2) := by
      rw [show (ρ * n + m * n) / 2 = (n : ℝ) * ((ρ + m) / 2) by ring, mul_pow]; ring
    rw [hrw]
    exact le_mul_of_one_le_left (pow_nonneg ha.le _) hpref_ge
  have hlog := Real.log_le_log (pow_pos ha (n - 2)) hZ_ge
  rw [Real.log_pow] at hlog
  rw [microEntropy_apply]
  calc ((n - 2 : ℕ) : ℝ) / n * Real.log ((ρ + m) / 2)
      = (n : ℝ)⁻¹ * (((n - 2 : ℕ) : ℝ) * Real.log ((ρ + m) / 2)) := by ring
    _ ≤ (n : ℝ)⁻¹ * Real.log (microPartitionFn n (m * n) (ρ * n)) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hn_pos.le)

/-- Uniform-in-`n` pointwise lower bound on `s_n(m, ρ)` for `2 ≤ n` and `(m, ρ) ∈ domainA`. -/
theorem microEntropy_ge_const_of_ge_two {n : ℕ} (hn : 2 ≤ n) {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    min 0 (Real.log ((ρ + m) / 2)) ≤ microEntropy n m ρ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hratio_nn : 0 ≤ ((n - 2 : ℕ) : ℝ) / n := by positivity
  have hratio_le : ((n - 2 : ℕ) : ℝ) / n ≤ 1 :=
    (div_le_one hn_pos).mpr (by exact_mod_cast Nat.sub_le n 2)
  refine le_trans ?_ (microEntropy_ge_of_ge_two hn h)
  by_cases hlog : 0 ≤ Real.log ((ρ + m) / 2)
  · exact (min_le_left _ _).trans (mul_nonneg hratio_nn hlog)
  · have hlog_neg := le_of_not_ge hlog
    exact (min_le_right _ _).trans (by nlinarith)

/-- Pointwise uniform bound `∃ C, ∀ n ≥ 2, |s_n(m, ρ)| ≤ C` for `(m, ρ) ∈ domainA`. -/
theorem exists_abs_microEntropy_le_of_ge_two {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → |microEntropy n m ρ| ≤ C := by
  let U : ℝ := limitEntropy m ρ + max (Real.log (1 / (2 * (ρ ^ 2 - m ^ 2)))) 0 / 2
  let L : ℝ := min 0 (Real.log ((ρ + m) / 2))
  refine ⟨max |U| |L|, fun n hn ↦ ?_⟩
  rw [abs_le]
  have h1 : L ≤ microEntropy n m ρ := microEntropy_ge_const_of_ge_two hn h
  have h2 : microEntropy n m ρ ≤ U := microEntropy_le_of_ge_two hn h
  constructor
  · exact le_trans (neg_le.mpr ((le_abs_self (-L)).trans
      (by rw [abs_neg]; exact le_max_right _ _))) h1
  · exact h2.trans ((le_abs_self U).trans (le_max_left _ _))

/-- Pointwise uniform bound `∃ C, ∀ n, |s_n(m, ρ)| ≤ C` for `(m, ρ) ∈ domainA`. -/
theorem exists_abs_microEntropy_le {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    ∃ C : ℝ, ∀ n : ℕ, |microEntropy n m ρ| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_microEntropy_le_of_ge_two h
  have hC_nn : 0 ≤ C := (abs_nonneg (microEntropy 2 m ρ)).trans (hC 2 le_rfl)
  refine ⟨C, fun n ↦ ?_⟩
  rcases n with _ | _ | k
  · simp [hC_nn]
  · simp [hC_nn]
  · exact hC (k + 2) (by omega)

/-- Pointwise uniform boundedness (`BddAbove`) of `{|s_n(m, ρ)| : n ∈ ℕ}` for `(m, ρ) ∈ domainA`
(`thm:microcanonical entropy regularity`, `main.tex:337-338`). -/
theorem bddAbove_range_abs_microEntropy {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    BddAbove (Set.range fun n : ℕ ↦ |microEntropy n m ρ|) := by
  obtain ⟨C, hC⟩ := exists_abs_microEntropy_le h
  exact ⟨C, Set.forall_mem_range.mpr hC⟩

/-- Compact-set uniform bound `∃ C, ∀ p ∈ K, ∀ n, |s_n(p)| ≤ C` for any compact `K ⊆ domainA`. -/
theorem exists_bound_microEntropy_on_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKA : K ⊆ domainA) :
    ∃ C : ℝ, ∀ p ∈ K, ∀ n : ℕ, |microEntropy n p.1 p.2| ≤ C := by
  let U : ℝ × ℝ → ℝ := fun p ↦
    limitEntropy p.1 p.2 + max (Real.log (1 / (2 * (p.2 ^ 2 - p.1 ^ 2)))) 0 / 2
  let L : ℝ × ℝ → ℝ := fun p ↦ min 0 (Real.log ((p.2 + p.1) / 2))
  let B : ℝ × ℝ → ℝ := fun p ↦ max |U p| |L p|
  have hsub : domainA ⊆ domainAClosureNZ := fun p hp ↦
    mem_domainAClosureNZ_iff.mpr ⟨(mem_domainA_iff.mp hp).1, (mem_domainA_iff.mp hp).2.le⟩
  have hU_cont : ContinuousOn U domainA := by
    refine (continuousOn_limitEntropy.mono hsub).add ?_
    refine ((ContinuousOn.log ?_ fun p hp ↦ ?_).sup continuousOn_const).div_const 2
    · exact continuousOn_const.div (continuousOn_const.mul
        ((continuous_snd.pow 2).sub (continuous_fst.pow 2)).continuousOn) fun p hp ↦ by
        have h1 := pos_add_div_two_of_mem_domainA hp
        have h2 := pos_sub_div_two_of_mem_domainA hp
        nlinarith
    · have h1 := pos_add_div_two_of_mem_domainA hp
      have h2 := pos_sub_div_two_of_mem_domainA hp
      have hdiff : 0 < p.2 ^ 2 - p.1 ^ 2 := by nlinarith
      positivity
  have hL_cont : ContinuousOn L domainA := by
    refine continuousOn_const.inf (ContinuousOn.log
      ((continuous_snd.add continuous_fst).div_const 2).continuousOn fun p hp ↦
      (pos_add_div_two_of_mem_domainA hp).ne')
  have hB_cont : ContinuousOn B K :=
    ((hU_cont.abs.sup hL_cont.abs).mono hKA)
  obtain ⟨C, hC⟩ := hK.bddAbove_image hB_cont
  refine ⟨max C 0, fun p hp n ↦ ?_⟩
  have hBp : B p ≤ max C 0 := (hC (Set.mem_image_of_mem B hp)).trans (le_max_left C 0)
  rcases n with _ | _ | k
  · simp [le_max_right C 0]
  · simp [le_max_right C 0]
  · have hk : 2 ≤ k + 2 := by omega
    have hlow : L p ≤ microEntropy (k + 2) p.1 p.2 :=
      microEntropy_ge_const_of_ge_two hk (hKA hp)
    have hup : microEntropy (k + 2) p.1 p.2 ≤ U p :=
      microEntropy_le_of_ge_two hk (hKA hp)
    have habs : |microEntropy (k + 2) p.1 p.2| ≤ B p := by
      rw [abs_le]
      constructor
      · exact le_trans (neg_le.mpr ((le_abs_self (-L p)).trans
          (by rw [abs_neg]; exact le_max_right _ _))) hlow
      · exact hup.trans ((le_abs_self (U p)).trans (le_max_left _ _))
    exact habs.trans hBp

/-- Asymptotic `liminf` lower bound via Stirling's approximation (`main.tex:1186`):
`1 + log ((ρ + m) / 2) ≤ liminf_{n → ∞} s_n(m, ρ)` for `(m, ρ) ∈ domainA`. -/
theorem liminf_microEntropy_ge {m ρ : ℝ} (h : (m, ρ) ∈ domainA) :
    1 + Real.log ((ρ + m) / 2) ≤ Filter.liminf (fun n ↦ microEntropy n m ρ) atTop := by
  let a : ℝ := (ρ + m) / 2
  have ha : 0 < a := pos_add_div_two_of_mem_domainA h
  let lb : ℕ → ℝ := fun n ↦
    (n : ℝ)⁻¹ * Real.log (1 / 2) + ((n - 2 : ℕ) : ℝ) / n * Real.log a +
      (1 - Real.log (Stirling.stirlingSeq n) / n - Real.log (2 * n) / (2 * n) +
        Real.log ((n - 1 : ℕ) : ℝ) / n)
  have hle_ev : ∀ᶠ n : ℕ in atTop, lb n ≤ microEntropy n m ρ := by
    refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfact_eq : (n.factorial : ℝ) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
      have hNat : n.factorial = n * (n - 1) * (n - 2).factorial := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega,
          Nat.factorial_succ (k + 1), Nat.factorial_succ k]; ring
      exact_mod_cast hNat
    have hZ_rw : (1 / 2 : ℝ) * (n : ℝ) * (((ρ * n + m * n) / 2) ^ (n - 2) /
        ((n - 2).factorial : ℝ)) =
        (1 / 2 : ℝ) * a ^ (n - 2) *
          ((n : ℝ) ^ n * ((n - 1 : ℕ) : ℝ) / (n.factorial : ℝ)) := by
      rw [show (ρ * n + m * n) / 2 = (n : ℝ) * a by dsimp [a]; ring, mul_pow, hfact_eq]
      have hpow : (n : ℝ) * (n : ℝ) ^ (n - 2) = (n : ℝ) ^ (n - 1) := by
        rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
      have hpow2 : (n : ℝ) ^ n = (n : ℝ) * (n : ℝ) ^ (n - 1) := by
        rw [← pow_succ', show n - 1 + 1 = n by omega]
      rw [hpow2]
      field_simp [hn_pos.ne', hn1_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))]
      rw [hpow]
    have hlhs_pos : 0 < (1 / 2 : ℝ) * a ^ (n - 2) *
        ((n : ℝ) ^ n * ((n - 1 : ℕ) : ℝ) / (n.factorial : ℝ)) := by positivity
    have hZ_ge := (hZ_rw ▸ microPartitionFn_ge_single_term hn h)
    have hlog_ge := Real.log_le_log hlhs_pos hZ_ge
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (pow_pos ha _).ne', Real.log_pow,
      Real.log_div (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
      Real.log_mul (pow_pos hn_pos n).ne' hn1_pos.ne', Real.log_pow] at hlog_ge
    have hstirl := Stirling.log_stirlingSeq_formula n
    have hlog_div_e : Real.log ((n : ℝ) / Real.exp 1) = Real.log n - 1 := by
      rw [Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    rw [hlog_div_e] at hstirl
    have hstirl_eq :
        (n : ℝ) * Real.log n + Real.log ((n - 1 : ℕ) : ℝ) - Real.log (n.factorial : ℝ) =
        (n : ℝ) - Real.log (Stirling.stirlingSeq n) - 1 / 2 * Real.log (2 * n) +
          Real.log ((n - 1 : ℕ) : ℝ) := by linarith
    rw [hstirl_eq] at hlog_ge
    have hscaled := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hn_pos.le)
    rw [← microEntropy_apply] at hscaled
    refine le_of_eq_of_le ?_ hscaled
    dsimp [lb]
    field_simp [hn_pos.ne']
  have hlog_div_atTop : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hnat_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnat_atTop
  have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (1 / 2)) atTop (𝓝 0) := by
    simpa using hinv_atTop.mul_const (Real.log (1 / 2))
  have hratio_tend : Tendsto (fun n : ℕ ↦ ((n - 2 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 2 * (n : ℝ)⁻¹) atTop (𝓝 (1 - 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_atTop)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    dsimp only
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hn]; push_cast; field_simp [hn_ne]
  have ht2 : Tendsto (fun n : ℕ ↦ ((n - 2 : ℕ) : ℝ) / n * Real.log a) atTop (𝓝 (Real.log a)) := by
    simpa using hratio_tend.mul_const (Real.log a)
  have ht_stirl : Tendsto (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq n) / n) atTop (𝓝 0) := by
    have hlog_s : Tendsto (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq n)) atTop
        (𝓝 (Real.log √Real.pi)) :=
      (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
        Stirling.tendsto_stirlingSeq_sqrt_pi
    simpa [div_eq_mul_inv] using hlog_s.mul hinv_atTop
  have ht_2n : Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ)) / (2 * (n : ℝ))) atTop (𝓝 0) :=
    hlog_div_atTop.comp (tendsto_const_nhds.pos_mul_atTop (by norm_num) hnat_atTop)
  have ht_n1 : Tendsto (fun n : ℕ ↦ Real.log ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    have hsub1 : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ)) atTop atTop :=
      hnat_atTop.comp (tendsto_sub_atTop_nat 1)
    have hdiv1 : Tendsto (fun n : ℕ ↦ Real.log ((n - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))
        atTop (𝓝 0) := hlog_div_atTop.comp hsub1
    have hrat1 : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv_atTop
      rw [sub_zero] at h1
      refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp only
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hn]; push_cast; field_simp [hn_ne]
    have hmul : Tendsto (fun n : ℕ ↦
        (Real.log ((n - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (((n - 1 : ℕ) : ℝ) / n))
        atTop (𝓝 (0 * 1)) := hdiv1.mul hrat1
    rw [zero_mul] at hmul
    refine hmul.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn1_ne]
  have hlb_tend : Tendsto lb atTop (𝓝 (1 + Real.log a)) := by
    have h3 : Tendsto (fun n : ℕ ↦
        1 - Real.log (Stirling.stirlingSeq n) / n - Real.log (2 * n) / (2 * n) +
          Real.log ((n - 1 : ℕ) : ℝ) / n) atTop (𝓝 (1 - 0 - 0 + 0)) :=
      ((tendsto_const_nhds.sub ht_stirl).sub ht_2n).add ht_n1
    have hlim : (0 : ℝ) + Real.log a + (1 - 0 - 0 + 0) = 1 + Real.log a := by ring
    rw [← hlim]
    exact (ht1.add ht2).add h3
  have hbdd_lb : IsBoundedUnder (· ≥ ·) atTop lb := hlb_tend.isBoundedUnder_ge
  obtain ⟨C, hC⟩ := exists_abs_microEntropy_le h
  have hbdd_u : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ microEntropy n m ρ) :=
    (Filter.isBoundedUnder_of ⟨C, fun n ↦ (abs_le.mp (hC n)).2⟩).isCoboundedUnder_ge
  calc 1 + Real.log ((ρ + m) / 2)
      = Filter.liminf lb atTop := hlb_tend.liminf_eq.symm
    _ ≤ Filter.liminf (fun n ↦ microEntropy n m ρ) atTop :=
        Filter.liminf_le_liminf hle_ev hbdd_lb hbdd_u

end EntropyBounds

end Papers.arxiv_2310_02899
