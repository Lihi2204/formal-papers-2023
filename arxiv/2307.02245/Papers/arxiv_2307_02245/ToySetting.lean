module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Muttenthaler, Robert A. Vandermeulen,
   Qiuyi Zhang, Thomas Unterthiner, Klaus-Robert Müller, "Set Learning for Accurate and
   Calibrated Models", arXiv:2307.02245 (v1), https://arxiv.org/abs/2307.02245v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02245.OkoLoss

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Toy Low-Entropy Region Setting, Shift Equivalence, and 16-Term Risk Table

Formalizes the setup and table decomposition from Section 4 and Appendix D of Muttenthaler et al.,
*Set Learning for Accurate and Calibrated Models* (`arXiv:2307.02245v1`):

1. Logit-shift gauge equivalence: shifting the first coordinate of each
   vector to `0` preserves softmaxes of all real linear combinations and all OKO risks.
2. Binary 3-point toy distribution and exact 16-term OKO risk decomposition derived directly from
   `okoPopSamplePMF`.

## Main declarations

- `Papers.arxiv_2307_02245.exists_zero_first_coord_softmax_sum_eq`: Lemma 4.
- `Papers.arxiv_2307_02245.zeroFirstLogits`,
  `Papers.arxiv_2307_02245.okoExpectedHardRisk_zeroFirstLogits_eq`.
- `Papers.arxiv_2307_02245.toyJointPMF`, `Papers.arxiv_2307_02245.toyClassCondPMF`,
  `Papers.arxiv_2307_02245.toyOkoSamplePMF`, `Papers.arxiv_2307_02245.toyRiskPoly`,
  `Papers.arxiv_2307_02245.okoExpectedHardRisk_toyOkoSamplePMF_eq_toyRiskPoly`: Tables 1 and 2.

## Source correspondence

- Section 4, Table 1, Appendix D, Lemma 4, and Table 2 of `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2307_02245

section ShiftEquivalence

/-- Lemma 4: for any `M` vectors `v_i ∈ ℝ^d` (`d ≥ 1`), shifting each
vector by `-v_{i,0} · 1` makes the first coordinate zero while preserving `softmax (∑ i, w_i v_i)`
for all real weights `w : Fin M → ℝ`. -/
theorem exists_zero_first_coord_softmax_sum_eq {M d : ℕ} [NeZero d]
    (v : Fin M → Fin d → ℝ) :
    ∃ v' : Fin M → Fin d → ℝ,
      (∀ i : Fin M, v' i 0 = 0) ∧
      ∀ w : Fin M → ℝ,
        Finset.univ.softmax (fun j ↦ ∑ i : Fin M, w i * v i j) =
          Finset.univ.softmax (fun j ↦ ∑ i : Fin M, w i * v' i j) := by
  let v' : Fin M → Fin d → ℝ := fun i j ↦ v i j - v i 0
  refine ⟨v', fun i ↦ sub_self (v i 0), fun w ↦ ?_⟩
  have heq : (fun j : Fin d ↦ ∑ i : Fin M, w i * v i j) =
      fun j : Fin d ↦ (∑ i : Fin M, w i * v' i j) + ∑ i : Fin M, w i * v i 0 := by
    ext j
    simp_rw [v', mul_sub, Finset.sum_sub_distrib, sub_add_cancel]
  rw [heq, Finset.softmax_add_const]

/-- Gauge-normalized classifier logits `f'(x)_j = f(x)_j - f(x)_0`. -/
def zeroFirstLogits {X : Type*} {d : ℕ} [NeZero d] (f : X → Fin d → ℝ) : X → Fin d → ℝ :=
  fun x j ↦ f x j - f x 0

/-- Definitional unfolding of `zeroFirstLogits`. -/
lemma zeroFirstLogits_def {X : Type*} {d : ℕ} [NeZero d] (f : X → Fin d → ℝ) :
    zeroFirstLogits f = fun x j ↦ f x j - f x 0 := rfl

@[simp, grind =]
lemma zeroFirstLogits_zero {X : Type*} {d : ℕ} [NeZero d] (f : X → Fin d → ℝ) (x : X) :
    zeroFirstLogits f x 0 = 0 :=
  sub_self (f x 0)

@[simp]
lemma softmax_zeroFirstLogits {X : Type*} {d : ℕ} [NeZero d] (f : X → Fin d → ℝ) (x : X) :
    Finset.univ.softmax (zeroFirstLogits f x) = Finset.univ.softmax (f x) := by
  rw [← Finset.softmax_add_const Finset.univ (zeroFirstLogits f x) (f x 0)]
  congr 1
  ext j
  simp [zeroFirstLogits_def]

/-- Shifting logits per input by `-f(x)_0 · 1` preserves `okoSetLogits` softmax and
`okoHardLoss`. -/
theorem okoHardLoss_zeroFirstLogits_eq {X : Type*} {C k : ℕ} [NeZero C]
    (f : X → Fin C → ℝ) (y' : Fin C) (sx : Fin (k + 2) → X) :
    okoHardLoss (zeroFirstLogits f) y' sx = okoHardLoss f y' sx := by
  rw [okoHardLoss_def, okoHardLoss_def]
  congr 2
  have heq : okoSetLogits f sx =
      fun c : Fin C ↦ okoSetLogits (zeroFirstLogits f) sx c + ∑ i : Fin (k + 2), f (sx i) 0 := by
    ext c
    simp only [okoSetLogits_apply, zeroFirstLogits_def, Finset.sum_sub_distrib, sub_add_cancel]
  rw [heq, Finset.softmax_add_const]

/-- Gauge normalization `zeroFirstLogits` preserves `okoExpectedHardRisk` on any distribution
`p`. -/
theorem okoExpectedHardRisk_zeroFirstLogits_eq {X : Type*} {C k : ℕ} [NeZero C]
    (p : PMF ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C)) (f : X → Fin C → ℝ) :
    okoExpectedHardRisk p (zeroFirstLogits f) = okoExpectedHardRisk p f := by
  rw [okoExpectedHardRisk_def, okoExpectedHardRisk_def]
  simp_rw [okoHardLoss_zeroFirstLogits_eq]

end ShiftEquivalence

section ToySettingAndTables

/-- Table 1 joint distribution over `(x, y) ∈ Fin 3 × Fin 2` parameterized by
`ε ∈ [0, 1]` (using 0-indexed `y = 0, 1` for classes `1, 2`). -/
def toyJointPMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : PMF (Fin 3 × Fin 2) :=
  PMF.ofFintype
    (fun z : Fin 3 × Fin 2 ↦
      if z.1 = 0 then ENNReal.ofReal ((1 - ε) / 2)
      else if (z.1 = 1 ∧ z.2 = 0) ∨ (z.1 = 2 ∧ z.2 = 1) then ENNReal.ofReal (ε / 2)
      else 0)
    (by
      rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, and_false, or_self, and_self, or_false,
        or_true, false_and, add_zero, zero_add]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      have h1 : (1 - ε) / 2 + (1 - ε) / 2 + ε / 2 + ε / 2 = 1 := by ring
      rw [h1, ENNReal.ofReal_one])

/-- Class-conditional feature distribution `P(x | y)` of Table 1:
`x = 0` with probability `1 - ε`, and `x = y + 1` with probability `ε`. -/
def toyClassCondPMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (y : Fin 2) : PMF (Fin 3) :=
  PMF.ofFintype
    (fun x : Fin 3 ↦
      if x = 0 then ENNReal.ofReal (1 - ε)
      else if (y = 0 ∧ x = 1) ∨ (y = 1 ∧ x = 2) then ENNReal.ofReal ε
      else 0)
    (by
      rw [Fin.sum_univ_three]
      rcases (by omega : y.1 = 0 ∨ y.1 = 1) with h0 | h1
      · have hy : y = 0 := Fin.ext h0
        subst hy
        simp only [Fin.isValue]
        simp [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0]
      · have hy : y = 1 := Fin.ext h1
        subst hy
        simp only [Fin.isValue]
        simp [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0])

/-- Relation between Table 1 joint distribution `toyJointPMF` and `toyClassCondPMF`:
`P(x, y) = (1/2) P(x | y)`. -/
theorem toyJointPMF_eq_half_mul_toyClassCondPMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (z : Fin 3 × Fin 2) :
    toyJointPMF ε hε0 hε1 z = (2 : ℝ≥0∞)⁻¹ * toyClassCondPMF ε hε0 hε1 z.2 z.1 := by
  have h1 : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 - ε) = ENNReal.ofReal ((1 - ε) / 2) := by
    rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by simp [ENNReal.ofReal_inv_of_pos],
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have h2 : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) := by
    rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by simp [ENNReal.ofReal_inv_of_pos],
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rcases z with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;>
    simp [toyJointPMF, toyClassCondPMF, h1, h2]

/-- OKO sampling distribution `𝒜_ε` on the Table 1 setting (`C = 2`, `k = 1`). -/
def toyOkoSamplePMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    PMF ((Fin 3 → Fin 3) × (Fin 3 → Fin 2) × Fin 2) :=
  okoPopSamplePMF (C := 2) (k := 1) (by decide) (toyClassCondPMF ε hε0 hε1)

/-- Gauge-normalized binary logit map on `Fin 3` parameterized by `a = (a₀, a₁, a₂)`:
`f(0) = ![0, a₀]`, `f(1) = ![0, a₁]`, `f(2) = ![0, a₂]`. -/
def toyLogits (a : ℝ × ℝ × ℝ) : Fin 3 → Fin 2 → ℝ :=
  fun x ↦ if x = 0 then ![0, a.1] else if x = 1 then ![0, a.2.1] else ![0, a.2.2]

/-- Definitional unfolding of `toyLogits`. -/
lemma toyLogits_def (a : ℝ × ℝ × ℝ) :
    toyLogits a =
      fun x ↦ if x = 0 then ![0, a.1] else if x = 1 then ![0, a.2.1] else ![0, a.2.2] := rfl

/-- Softmax loss helper `φ₀(t) = log(1 + exp t) = -log(exp 0 / (exp 0 + exp t))`. -/
def phi0 (t : ℝ) : ℝ := Real.log (1 + Real.exp t)

/-- Softmax loss helper `φ₁(t) = log(1 + exp t) - t = -log(exp t / (exp 0 + exp t))`. -/
def phi1 (t : ℝ) : ℝ := Real.log (1 + Real.exp t) - t

/-- Combined `Q₂` loss block `g(t) = 2 φ₀(t) + φ₁(t) = 3 log(1 + exp t) - t`. -/
def gQ2 (t : ℝ) : ℝ := 2 * phi0 t + phi1 t

lemma phi0_def (t : ℝ) : phi0 t = Real.log (1 + Real.exp t) := rfl

lemma phi1_def (t : ℝ) : phi1 t = Real.log (1 + Real.exp t) - t := rfl

lemma gQ2_def (t : ℝ) : gQ2 t = 2 * phi0 t + phi1 t := rfl

lemma phi0_nonneg (t : ℝ) : 0 ≤ phi0 t :=
  Real.log_nonneg (by linarith [Real.exp_pos t])

lemma le_phi0 (t : ℝ) : t ≤ phi0 t := by
  calc
    t = Real.log (Real.exp t) := (Real.log_exp t).symm
    _ ≤ Real.log (1 + Real.exp t) := Real.log_le_log (Real.exp_pos t) (by linarith)

lemma phi1_eq_phi0_neg (t : ℝ) : phi1 t = phi0 (-t) := by
  rw [phi1_def, phi0_def, Real.exp_neg]
  have hpos : 0 < Real.exp t := Real.exp_pos t
  have heq : 1 + (Real.exp t)⁻¹ = (1 + Real.exp t) / Real.exp t := by field_simp [hpos.ne']; ring
  rw [heq, Real.log_div (by positivity) hpos.ne', Real.log_exp]

lemma phi1_nonneg (t : ℝ) : 0 ≤ phi1 t := by
  rw [phi1_eq_phi0_neg]; exact phi0_nonneg (-t)

lemma neg_le_phi1 (t : ℝ) : -t ≤ phi1 t := by
  rw [phi1_eq_phi0_neg]; exact le_phi0 (-t)

lemma abs_le_phi0_add_phi1 (t : ℝ) : |t| ≤ phi0 t + phi1 t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; linarith [le_phi0 t, phi1_nonneg t]
  · rw [abs_of_nonpos ht]; linarith [phi0_nonneg t, neg_le_phi1 t]

lemma abs_le_gQ2 (t : ℝ) : |t| ≤ gQ2 t := by
  rw [gQ2_def]; linarith [abs_le_phi0_add_phi1 t, phi0_nonneg t]

lemma gQ2_eq (t : ℝ) : gQ2 t = 3 * Real.log (1 + Real.exp t) - t := by
  rw [gQ2_def, phi0_def, phi1_def]; ring

/-- Order-1 (`(1 - ε)^3 / 2`) block `Q₁(ε, a₀)` of Table 2. -/
def toyQ1 (ε a₀ : ℝ) : ℝ :=
  ((1 - ε) ^ 3 / 2) * (phi0 (3 * a₀) + phi1 (3 * a₀))

/-- Order-2 (`ε (1 - ε)^2 / 2`) block `Q₂(ε, a)` of Table 2 (rows 3–8). -/
def toyQ2 (ε : ℝ) (a : ℝ × ℝ × ℝ) : ℝ :=
  (ε * (1 - ε) ^ 2 / 2) * (gQ2 (2 * a.1 + a.2.1) + gQ2 (-(2 * a.1 + a.2.2)))

/-- Order-3 (`ε²(1 - ε)/2` and `ε³/2`) block `Q₃(ε, a)` of Table 2 (rows 9–16). -/
def toyQ3 (ε : ℝ) (a : ℝ × ℝ × ℝ) : ℝ :=
  (ε ^ 2 * (1 - ε) / 2) *
      (phi0 (a.1 + 2 * a.2.1) + 2 * phi0 (a.1 + a.2.1 + a.2.2) +
        phi1 (a.1 + 2 * a.2.2) + 2 * phi1 (a.1 + a.2.1 + a.2.2)) +
    (ε ^ 3 / 2) * (phi0 (2 * a.2.1 + a.2.2) + phi1 (a.2.1 + 2 * a.2.2))

/-- Exact 16-term objective `Q_ε(a)` from Table 2. -/
def toyRiskPoly (ε : ℝ) (a : ℝ × ℝ × ℝ) : ℝ :=
  toyQ1 ε a.1 + toyQ2 ε a + toyQ3 ε a

/-- Definitional unfolding of `toyQ1`. -/
lemma toyQ1_def (ε a₀ : ℝ) :
    toyQ1 ε a₀ = ((1 - ε) ^ 3 / 2) * (phi0 (3 * a₀) + phi1 (3 * a₀)) := rfl

/-- Definitional unfolding of `toyQ2`. -/
lemma toyQ2_def (ε : ℝ) (a : ℝ × ℝ × ℝ) :
    toyQ2 ε a = (ε * (1 - ε) ^ 2 / 2) * (gQ2 (2 * a.1 + a.2.1) + gQ2 (-(2 * a.1 + a.2.2))) := rfl

/-- Definitional unfolding of `toyQ3`. -/
lemma toyQ3_def (ε : ℝ) (a : ℝ × ℝ × ℝ) :
    toyQ3 ε a =
      (ε ^ 2 * (1 - ε) / 2) *
          (phi0 (a.1 + 2 * a.2.1) + 2 * phi0 (a.1 + a.2.1 + a.2.2) +
            phi1 (a.1 + 2 * a.2.2) + 2 * phi1 (a.1 + a.2.1 + a.2.2)) +
        (ε ^ 3 / 2) * (phi0 (2 * a.2.1 + a.2.2) + phi1 (a.2.1 + 2 * a.2.2)) := rfl

/-- Definitional unfolding of `toyRiskPoly`. -/
lemma toyRiskPoly_def (ε : ℝ) (a : ℝ × ℝ × ℝ) :
    toyRiskPoly ε a = toyQ1 ε a.1 + toyQ2 ε a + toyQ3 ε a := rfl

private lemma okoHardLoss_toyLogits (a : ℝ × ℝ × ℝ) (y' : Fin 2) (sx : Fin 3 → Fin 3) :
    okoHardLoss (toyLogits a) y' sx =
      let L := (if sx 0 = 0 then a.1 else if sx 0 = 1 then a.2.1 else a.2.2) +
               (if sx 1 = 0 then a.1 else if sx 1 = 1 then a.2.1 else a.2.2) +
               (if sx 2 = 0 then a.1 else if sx 2 = 1 then a.2.1 else a.2.2)
      if y' = 0 then phi0 L else phi1 L := by
  dsimp only
  set L : ℝ :=
    (if sx 0 = 0 then a.1 else if sx 0 = 1 then a.2.1 else a.2.2) +
    (if sx 1 = 0 then a.1 else if sx 1 = 1 then a.2.1 else a.2.2) +
    (if sx 2 = 0 then a.1 else if sx 2 = 1 then a.2.1 else a.2.2)
  have hlog0 : okoSetLogits (toyLogits a) sx 0 = 0 := by
    rw [okoSetLogits_apply, Fin.sum_univ_three]
    have hx : ∀ m : Fin 3, toyLogits a (sx m) 0 = 0 := fun m ↦ by
      by_cases h0 : sx m = 0
      · simp [toyLogits, h0]
      · by_cases h1 : sx m = 1
        · simp [toyLogits, h1]
        · have h2 : sx m = 2 := Fin.ext (by omega)
          simp [toyLogits, h2]
    simp [hx]
  have hlog1 : okoSetLogits (toyLogits a) sx 1 = L := by
    rw [okoSetLogits_apply, Fin.sum_univ_three]
    have hx : ∀ m : Fin 3, toyLogits a (sx m) 1 =
        (if sx m = 0 then a.1 else if sx m = 1 then a.2.1 else a.2.2) := fun m ↦ by
      by_cases h0 : sx m = 0
      · simp [toyLogits, h0]
      · by_cases h1 : sx m = 1
        · simp [toyLogits, h1]
        · have h2 : sx m = 2 := Fin.ext (by omega)
          simp [toyLogits, h2]
    simp [hx, L, add_assoc]
  have hden : ∑ j : Fin 2, Real.exp (okoSetLogits (toyLogits a) sx j) = 1 + Real.exp L := by
    rw [Fin.sum_univ_two, hlog0, hlog1, Real.exp_zero]
  rw [okoHardLoss_def, Finset.softmax_apply, hden]
  have hpos : 0 < 1 + Real.exp L := add_pos zero_lt_one (Real.exp_pos L)
  rcases (by omega : y'.1 = 0 ∨ y'.1 = 1) with h0 | h1
  · have hy : y' = 0 := Fin.ext h0
    subst hy
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hlog0, Real.exp_zero,
      Real.log_div one_ne_zero hpos.ne', Real.log_one, zero_sub, neg_neg, phi0_def]
  · have hy : y' = 1 := Fin.ext h1
    subst hy
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero), hlog1,
      Real.log_div (Real.exp_ne_zero L) hpos.ne', Real.log_exp, phi1_def]
    ring

/-- Unique odd-class tuple in `OddClassTuple 2 1 y'`. -/
private def oddTupleUnique (y' : Fin 2) : OddClassTuple 2 1 y' :=
  ⟨fun _ ↦ 1 - y', fun a b _ ↦ Subsingleton.elim a b, fun _ h ↦ by
    fin_cases y' <;> simp at h⟩

private lemma oddTuple_eq_unique (y' : Fin 2) (odd : OddClassTuple 2 1 y') :
    odd = oddTupleUnique y' := by
  ext j
  have hj : odd.1 j ≠ y' := odd.2.2 j
  have hz : j = 0 := Subsingleton.elim j 0
  subst hz
  change (odd.1 0).1 = (1 - y').1
  rcases (by omega : y'.1 = 0 ∨ y'.1 = 1) with h0 | h1
  · have hy : y' = 0 := Fin.ext h0; subst hy
    have h10 : ((1 - (0 : Fin 2)) : Fin 2).1 = 1 := rfl
    have h0ne : (odd.1 0).1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    rw [h10]
    omega
  · have hy : y' = 1 := Fin.ext h1; subst hy
    have h11 : ((1 - (1 : Fin 2)) : Fin 2).1 = 0 := rfl
    have h1ne : (odd.1 0).1 ≠ 1 := fun h ↦ hj (Fin.ext h)
    rw [h11]
    omega

private lemma card_oddClassTuple_two_one (y' : Fin 2) :
    Fintype.card (OddClassTuple 2 1 y') = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨oddTupleUnique y', fun odd ↦ oddTuple_eq_unique y' odd⟩

private lemma toyClassCondPMF_apply_toReal (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (y : Fin 2) (x : Fin 3) :
    (toyClassCondPMF ε hε0 hε1 y x).toReal =
      if x = 0 then 1 - ε
      else if (y = 0 ∧ x = 1) ∨ (y = 1 ∧ x = 2) then ε
      else 0 := by
  rw [toyClassCondPMF, PMF.ofFintype_apply]
  fin_cases y <;> fin_cases x <;> simp [ENNReal.toReal_ofReal, hε0, sub_nonneg.mpr hε1]

private lemma toReal_toyOkoSamplePMF_apply (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (sx : Fin 3 → Fin 3) (sy : Fin 3 → Fin 2) (y' : Fin 2) :
    (toyOkoSamplePMF ε hε0 hε1 (sx, sy, y')).toReal =
      if sy = assembleOkoTuple y' y' (oddTupleUnique y').1 then
        (2 : ℝ)⁻¹ * ∏ m : Fin 3, (toyClassCondPMF ε hε0 hε1 (sy m) (sx m)).toReal
      else 0 := by
  have henn :
      toyOkoSamplePMF ε hε0 hε1 (sx, sy, y') =
        if sy = assembleOkoTuple y' y' (oddTupleUnique y').1 then
          (2 : ℝ≥0∞)⁻¹ * ∏ m : Fin 3, toyClassCondPMF ε hε0 hε1 (sy m) (sx m)
        else 0 := by
    rw [toyOkoSamplePMF, okoPopSamplePMF_def, PMF.bind_apply, tsum_fintype,
      Finset.sum_eq_single y' (fun z _ hzy ↦ by
        have h0 : (@PMF.uniformFintype (OddClassTuple 2 1 z) _
            (oddClassTuple_nonempty (by decide) z) |>.bind fun odd ↦
            (PMF.pi fun m : Fin 3 ↦ toyClassCondPMF ε hε0 hε1
              (assembleOkoTuple z z odd.1 m)).map fun s ↦ (s, assembleOkoTuple z z odd.1, z))
            (sx, sy, y') = 0 := by
          rw [PMF.bind_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun odd _ ↦ ?_
          have hmap : ((PMF.pi fun m : Fin 3 ↦ toyClassCondPMF ε hε0 hε1
              (assembleOkoTuple z z odd.1 m)).map fun s ↦ (s, assembleOkoTuple z z odd.1, z))
              (sx, sy, y') = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            split_ifs with heq
            · exact absurd (congrArg (fun t ↦ t.2.2) heq).symm hzy
            · rfl
          rw [hmap, mul_zero]
        rw [h0, mul_zero]) (fun h ↦ absurd (Finset.mem_univ y') h)]
    let _ : Nonempty (OddClassTuple 2 1 y') := oddClassTuple_nonempty (by decide) y'
    rw [PMF.bind_apply, tsum_fintype,
      Finset.sum_eq_single (oddTupleUnique y')
        (fun odd _ hne ↦ absurd (oddTuple_eq_unique y' odd) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_fin,
      card_oddClassTuple_two_one, Nat.cast_one, inv_one, one_mul, PMF.map_apply, tsum_fintype]
    by_cases hsy : sy = assembleOkoTuple y' y' (oddTupleUnique y').1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsy h)]
      subst hsy
      congr 1
      rw [Finset.sum_eq_single sx]
      · simp [PMF.pi_apply]
      · intro a _ ha
        split_ifs with heq
        · exact absurd (congrArg Prod.fst heq).symm ha
        · rfl
      · intro h; exact absurd (Finset.mem_univ sx) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsy)]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_)
      split_ifs with heq
      · exact absurd (congrArg (fun t ↦ t.2.1) heq) hsy
      · rfl
  rw [henn]
  by_cases hsy : sy = assembleOkoTuple y' y' (oddTupleUnique y').1
  · simp [hsy, ENNReal.toReal_mul, ENNReal.toReal_prod]
  · simp [hsy]

/-- Equivalence between `okoExpectedHardRisk` under `toyOkoSamplePMF` and the 16-term polynomial
`toyRiskPoly ε a` of Table 2. -/
theorem okoExpectedHardRisk_toyOkoSamplePMF_eq_toyRiskPoly (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (a : ℝ × ℝ × ℝ) :
    okoExpectedHardRisk (toyOkoSamplePMF ε hε0 hε1) (toyLogits a) = toyRiskPoly ε a := by
  rw [okoExpectedHardRisk_eq_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ (sx : Fin 3 → Fin 3),
      (∑ sy : Fin 3 → Fin 2, ∑ y' : Fin 2,
        (toyOkoSamplePMF ε hε0 hε1 (sx, sy, y')).toReal * okoHardLoss (toyLogits a) y' sx) =
      ∑ y' : Fin 2,
        (2 : ℝ)⁻¹ * (∏ m : Fin 3,
          (toyClassCondPMF ε hε0 hε1
            (assembleOkoTuple y' y' (oddTupleUnique y').1 m) (sx m)).toReal) *
          okoHardLoss (toyLogits a) y' sx := fun sx ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [Finset.sum_eq_single (assembleOkoTuple y' y' (oddTupleUnique y').1)]
    · simp [toReal_toyOkoSamplePMF_apply]
    · intro sy _ hne
      simp [toReal_toyOkoSamplePMF_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_comm, Fin.sum_univ_two]
  have hsplit : ∀ g : (Fin 3 → Fin 3) → ℝ,
      (∑ sx : Fin 3 → Fin 3, g sx) =
        ∑ x₀ : Fin 3, ∑ x₁ : Fin 3, ∑ x₂ : Fin 3, g ![x₀, x₁, x₂] := fun g ↦ by
    let e : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 → Fin 3) :=
      { toFun := fun t ↦ ![t.1, t.2.1, t.2.2]
        invFun := fun sx ↦ (sx 0, sx 1, sx 2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun sx ↦ by ext m; fin_cases m <;> rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    rfl
  simp_rw [hsplit]
  have hterm0 : ∀ x₀ x₁ x₂ : Fin 3,
      (2 : ℝ)⁻¹ * (∏ m : Fin 3,
        (toyClassCondPMF ε hε0 hε1
          (assembleOkoTuple (0 : Fin 2) 0 (oddTupleUnique 0).1 m) (![x₀, x₁, x₂] m)).toReal) *
        okoHardLoss (toyLogits a) 0 ![x₀, x₁, x₂] =
      (2 : ℝ)⁻¹ *
        ((toyClassCondPMF ε hε0 hε1 0 x₀).toReal * (toyClassCondPMF ε hε0 hε1 0 x₁).toReal *
          (toyClassCondPMF ε hε0 hε1 1 x₂).toReal) *
        okoHardLoss (toyLogits a) 0 ![x₀, x₁, x₂] := fun x₀ x₁ x₂ ↦ by
    have h0 : assembleOkoTuple (0 : Fin 2) 0 (oddTupleUnique 0).1 0 = 0 := rfl
    have h1 : assembleOkoTuple (0 : Fin 2) 0 (oddTupleUnique 0).1 1 = 0 := rfl
    have h2 : assembleOkoTuple (0 : Fin 2) 0 (oddTupleUnique 0).1 2 = 1 := rfl
    have hx0 : ![x₀, x₁, x₂] 0 = x₀ := rfl
    have hx1 : ![x₀, x₁, x₂] 1 = x₁ := rfl
    have hx2 : ![x₀, x₁, x₂] 2 = x₂ := rfl
    rw [Fin.prod_univ_three, h0, h1, h2, hx0, hx1, hx2, mul_assoc]
  have hterm1 : ∀ x₀ x₁ x₂ : Fin 3,
      (2 : ℝ)⁻¹ * (∏ m : Fin 3,
        (toyClassCondPMF ε hε0 hε1
          (assembleOkoTuple (1 : Fin 2) 1 (oddTupleUnique 1).1 m) (![x₀, x₁, x₂] m)).toReal) *
        okoHardLoss (toyLogits a) 1 ![x₀, x₁, x₂] =
      (2 : ℝ)⁻¹ *
        ((toyClassCondPMF ε hε0 hε1 1 x₀).toReal * (toyClassCondPMF ε hε0 hε1 1 x₁).toReal *
          (toyClassCondPMF ε hε0 hε1 0 x₂).toReal) *
        okoHardLoss (toyLogits a) 1 ![x₀, x₁, x₂] := fun x₀ x₁ x₂ ↦ by
    have h0 : assembleOkoTuple (1 : Fin 2) 1 (oddTupleUnique 1).1 0 = 1 := rfl
    have h1 : assembleOkoTuple (1 : Fin 2) 1 (oddTupleUnique 1).1 1 = 1 := rfl
    have h2 : assembleOkoTuple (1 : Fin 2) 1 (oddTupleUnique 1).1 2 = 0 := rfl
    have hx0 : ![x₀, x₁, x₂] 0 = x₀ := rfl
    have hx1 : ![x₀, x₁, x₂] 1 = x₁ := rfl
    have hx2 : ![x₀, x₁, x₂] 2 = x₂ := rfl
    rw [Fin.prod_univ_three, h0, h1, h2, hx0, hx1, hx2, mul_assoc]
  have hsum3 : ∀ g : Fin 3 → Fin 3 → Fin 3 → ℝ,
      (∑ x₀ : Fin 3, ∑ x₁ : Fin 3, ∑ x₂ : Fin 3, g x₀ x₁ x₂) =
        ((g 0 0 0 + g 0 0 1 + g 0 0 2) + (g 0 1 0 + g 0 1 1 + g 0 1 2) +
          (g 0 2 0 + g 0 2 1 + g 0 2 2)) +
        ((g 1 0 0 + g 1 0 1 + g 1 0 2) + (g 1 1 0 + g 1 1 1 + g 1 1 2) +
          (g 1 2 0 + g 1 2 1 + g 1 2 2)) +
        ((g 2 0 0 + g 2 0 1 + g 2 0 2) + (g 2 1 0 + g 2 1 1 + g 2 1 2) +
          (g 2 2 0 + g 2 2 1 + g 2 2 2)) := fun g ↦ by
    simp only [Fin.sum_univ_three]
  rw [hsum3, hsum3]
  simp_rw [hterm0, hterm1, okoHardLoss_toyLogits, toyClassCondPMF_apply_toReal]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [toyRiskPoly, toyQ1, toyQ2, toyQ3, gQ2_def]
  have h3a0 : a.1 + a.1 + a.1 = 3 * a.1 := by ring
  have h2a01 : a.1 + a.1 + a.2.1 = 2 * a.1 + a.2.1 := by ring
  have h2a01' : a.1 + a.2.1 + a.1 = 2 * a.1 + a.2.1 := by ring
  have h2a01'' : a.2.1 + a.1 + a.1 = 2 * a.1 + a.2.1 := by ring
  have h2a02 : a.1 + a.1 + a.2.2 = 2 * a.1 + a.2.2 := by ring
  have h2a02' : a.1 + a.2.2 + a.1 = 2 * a.1 + a.2.2 := by ring
  have h2a02'' : a.2.2 + a.1 + a.1 = 2 * a.1 + a.2.2 := by ring
  have ha021 : a.2.1 + a.2.1 + a.1 = a.1 + 2 * a.2.1 := by ring
  have ha022 : a.2.2 + a.2.2 + a.1 = a.1 + 2 * a.2.2 := by ring
  have ha012 : a.2.1 + a.1 + a.2.2 = a.1 + a.2.1 + a.2.2 := by ring
  have ha012' : a.2.2 + a.1 + a.2.1 = a.1 + a.2.1 + a.2.2 := by ring
  have ha012'' : a.1 + a.2.2 + a.2.1 = a.1 + a.2.1 + a.2.2 := by ring
  have ha122 : a.2.2 + a.2.2 + a.2.1 = a.2.1 + 2 * a.2.2 := by ring
  have ha212 : a.2.1 + a.2.1 + a.2.2 = 2 * a.2.1 + a.2.2 := by ring
  have hneg2 :
      2 * phi0 (-(2 * a.1 + a.2.2)) + phi1 (-(2 * a.1 + a.2.2)) =
        phi0 (2 * a.1 + a.2.2) + 2 * phi1 (2 * a.1 + a.2.2) := by
    rw [phi1_eq_phi0_neg (-(2 * a.1 + a.2.2)), neg_neg, ← phi1_eq_phi0_neg (2 * a.1 + a.2.2)]
    ring
  rw [hneg2]
  simp_rw [h3a0, h2a01, h2a01', h2a01'', h2a02, h2a02', h2a02'', ha021, ha022, ha012, ha012',
    ha012'', ha122, ha212]
  ring

end ToySettingAndTables

end Papers.arxiv_2307_02245
