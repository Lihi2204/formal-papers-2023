module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski,
   "Agnostic PAC Learning of k-juntas Using L2-Polynomial Regression", arXiv:2303.04859 (v1),
   https://arxiv.org/abs/2303.04859v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04859.MMSEAndSign

import PaperLib.Probability.EmpiricalProcess.Generalization
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Agnostic PAC Learning of k-Juntas via L2-Polynomial Regression (Theorem 1)

Formalization of Algorithm 1 (`alg:L2`) and the repaired Theorem 1 (`thm:L2 PAC`) of
`arXiv:2303.04859v1`:
1. **Subset Polynomial Regression**: existence of empirical squared-loss minimizers on
   `polySupportedOn d k J` (`exists_empSqMinimizerOnJ`), fiber-mean characterization
   (`fiberMean`), and empirical 0-1 optimality on each coordinate subset `J`.
2. **Algorithm 1 (0-1 Subset Selection)**: specification `IsAlgL2Output`, existence
   (`exists_algL2Output`), canonical output `algL2Output`, and empirical `k`-junta optimality
   (`empiricalZeroOneLoss_algL2Output_eq_kJuntaOpt`).
3. **Repaired Theorem 1**: cardinality bound on `kJuntaSet d k`, sharp finite-sample PAC bound
   (`thm_l2_pac_sharp`), and repaired asymptotic PAC bound (`thm_l2_pac`).

The two counterexamples (`algL2SquareSelect_not_pac` and `kJunta_vc_delta_literal_false`)
are formalized in `Papers.arxiv_2303_04859.L2JuntaCounterexamples`.

## Main declarations

- `Papers.arxiv_2303_04859.polySupportedOn`, `Papers.arxiv_2303_04859.IsEmpSqMinimizerOnJ`,
  `Papers.arxiv_2303_04859.exists_empSqMinimizerOnJ`,
  `Papers.arxiv_2303_04859.empiricalZeroOneLoss_signPred_empSqMinimizerOnJ_eq`
- `Papers.arxiv_2303_04859.IsAlgL2Output`, `Papers.arxiv_2303_04859.exists_algL2Output`,
  `Papers.arxiv_2303_04859.algL2Output`,
  `Papers.arxiv_2303_04859.empiricalZeroOneLoss_algL2Output_eq_kJuntaOpt`
- `Papers.arxiv_2303_04859.choose_le_pow_nat`,
  `Papers.arxiv_2303_04859.exists_finset_eq_kJuntaSet`,
  `Papers.arxiv_2303_04859.thm_l2_pac_sharp`, `Papers.arxiv_2303_04859.thm_l2_pac`

## Source correspondence & formalization notes

`main.tex:181-198`, `main.tex:247-254`,
`analysis.tex:82-100`. See `Papers/arxiv_2303_04859/README.md` (`## Formalization Notes`) for
the local discrepancies in `main.tex:193` and `main.tex:251`.
All proofs use only standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2303_04859

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2303_04859

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 1. Subset Polynomial Regression Specification and Existence -/

section SubsetRegression

/-- Real polynomials in `d` variables of total degree at most `k` whose monomials only involve
variables from `J : Finset (Fin d)`. -/
def polySupportedOn (d k : ℕ) (J : Finset (Fin d)) : Set (MvPolynomial (Fin d) ℝ) :=
  {p ∈ polyDegLE d k | ∀ m ∈ p.support, ∀ i ∈ m.support, i ∈ J}

/-- Definitional expansion of `polySupportedOn`. -/
lemma polySupportedOn_def (d k : ℕ) (J : Finset (Fin d)) : polySupportedOn d k J =
    {p ∈ polyDegLE d k | ∀ m ∈ p.support, ∀ i ∈ m.support, i ∈ J} := by rfl

/-- Membership characterization for `polySupportedOn`. -/
@[simp, grind =] lemma mem_polySupportedOn_iff {d k : ℕ} {J : Finset (Fin d)}
    {p : MvPolynomial (Fin d) ℝ} : p ∈ polySupportedOn d k J ↔
      p ∈ polyDegLE d k ∧ ∀ m ∈ p.support, ∀ i ∈ m.support, i ∈ J := by
  rw [polySupportedOn_def]; rfl

/-- Predicate asserting that `p ∈ polySupportedOn d k J` minimizes the empirical squared loss
on `S` among all polynomials in `polySupportedOn d k J`. -/
def IsEmpSqMinimizerOnJ {d n : ℕ} (k : ℕ) (S : Fin n → Ω[Fin d] × ℝ)
    (J : Finset (Fin d)) (p : MvPolynomial (Fin d) ℝ) : Prop :=
  p ∈ polySupportedOn d k J ∧
    ∀ q ∈ polySupportedOn d k J,
      empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) p) ≤
        empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) q)

/-- Definitional expansion of `IsEmpSqMinimizerOnJ`. -/
lemma isEmpSqMinimizerOnJ_def {d n : ℕ} (k : ℕ) (S : Fin n → Ω[Fin d] × ℝ)
    (J : Finset (Fin d)) (p : MvPolynomial (Fin d) ℝ) :
    IsEmpSqMinimizerOnJ k S J p = (p ∈ polySupportedOn d k J ∧
      ∀ q ∈ polySupportedOn d k J,
        empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) p) ≤
          empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) q)) := by rfl

/-- Characterization of `IsEmpSqMinimizerOnJ`. -/
@[simp, grind =] lemma isEmpSqMinimizerOnJ_iff {d n : ℕ} {k : ℕ}
    {S : Fin n → Ω[Fin d] × ℝ} {J : Finset (Fin d)} {p : MvPolynomial (Fin d) ℝ} :
    IsEmpSqMinimizerOnJ k S J p ↔ p ∈ polySupportedOn d k J ∧
      ∀ q ∈ polySupportedOn d k J,
        empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) p) ≤
          empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) q) := by
  rw [isEmpSqMinimizerOnJ_def]

/-- Empirical conditional mean of the labels in sample `S` on each fiber of the coordinate
restriction `restrictJ J`. -/
def fiberMean {d n : ℕ} (J : Finset (Fin d)) (S : Fin n → Ω[Fin d] × ℝ)
    (x : Ω[Fin d]) : ℝ :=
  (∑ i : Fin n, if restrictJ J (S i).1 = restrictJ J x then (S i).2 else 0) /
    (∑ i : Fin n, if restrictJ J (S i).1 = restrictJ J x then (1 : ℝ) else 0)

/-- Definitional expansion of `fiberMean`. -/
lemma fiberMean_def {d n : ℕ} (J : Finset (Fin d)) (S : Fin n → Ω[Fin d] × ℝ) :
    fiberMean J S = fun x ↦
      (∑ i : Fin n, if restrictJ J (S i).1 = restrictJ J x then (S i).2 else 0) /
        (∑ i : Fin n, if restrictJ J (S i).1 = restrictJ J x then (1 : ℝ) else 0) := by
  rfl

/-- Pointwise evaluation of `fiberMean`. -/
@[simp, grind =] lemma fiberMean_apply {d n : ℕ} (J : Finset (Fin d))
    (S : Fin n → Ω[Fin d] × ℝ) (x : Ω[Fin d]) :
    fiberMean J S x =
      (∑ i : Fin n, if restrictJ J (S i).1 = restrictJ J x then (S i).2 else 0) /
        (∑ i : Fin n, if restrictJ J (S i).1 = restrictJ J x then (1 : ℝ) else 0) := by
  rfl

private lemma restrictJ_eq_of_eqOn {d : ℕ} {J : Finset (Fin d)} {x y : Ω[Fin d]}
    (hxy : ∀ i ∈ J, x i = y i) : restrictJ J x = restrictJ J y := by
  ext j; rw [restrictJ_apply, restrictJ_apply]; exact hxy j.1 j.2

/-- The empirical fiber mean `fiberMean J S` depends only on the coordinates in `J`. -/
lemma dependsOnlyOn_fiberMean {d n : ℕ} (J : Finset (Fin d))
    (S : Fin n → Ω[Fin d] × ℝ) : BooleanFunction.DependsOnlyOn J (fiberMean J S) := by
  intro x y hxy; rw [fiberMean_apply, fiberMean_apply, restrictJ_eq_of_eqOn hxy]

private lemma fiberMean_eq_div {d n : ℕ} (J : Finset (Fin d)) (S : Fin n → Ω[Fin d] × ℝ)
    (u : J → Bool) (x : Ω[Fin d]) (hx : restrictJ J x = u) :
    let idx := Finset.univ.filter (fun j : Fin n ↦ restrictJ J (S j).1 = u)
    fiberMean J S x = (∑ j ∈ idx, (S j).2) / (idx.card : ℝ) := by
  classical
  intro idx; rw [fiberMean_apply]
  rw [hx, ← Finset.sum_filter (fun j : Fin n ↦ restrictJ J (S j).1 = u) (fun j ↦ (S j).2),
    ← Finset.sum_filter (fun j : Fin n ↦ restrictJ J (S j).1 = u) (fun _ ↦ (1 : ℝ)),
    Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma fiberMean_eq_empiricalMMSE {d n : ℕ} (J : Finset (Fin d))
    (S : Fin n → Ω[Fin d] × ℝ) (x : Ω[Fin d]) :
    fiberMean J S x =
      empiricalMMSE (fun i : Fin n ↦ (restrictJ J (S i).1, (S i).2)) (restrictJ J x) := by
  classical
  rw [fiberMean_apply, empiricalMMSE_def]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    rw [Set.indicator_apply] <;> simp [eq_comm]

/-- Pythagorean decomposition of empirical squared loss for any predictor depending only on `J`
around the empirical fiber mean `fiberMean J S`. -/
lemma pythagorean_empiricalSqLoss_fiberMean {d n : ℕ} (J : Finset (Fin d))
    (S : Fin n → Ω[Fin d] × ℝ) {h : Ω[Fin d] → ℝ} (hh : BooleanFunction.DependsOnlyOn J h) :
    empiricalSqLoss S h = empiricalSqLoss S (fiberMean J S) +
      ((n : ℝ)⁻¹) * ∑ i : Fin n, (fiberMean J S (S i).1 - h (S i).1) ^ 2 := by
  classical
  let us := Finset.univ.image (fun i : Fin n ↦ restrictJ J (S i).1)
  have hfib : ∀ φ : Fin n → ℝ, ∑ i : Fin n, φ i = ∑ u ∈ us,
      ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ restrictJ J (S j).1 = u), φ i := fun φ ↦
    (Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      φ).symm
  have hsum : ∑ i : Fin n, ((S i).2 - h (S i).1) ^ 2 =
      ∑ i : Fin n, ((S i).2 - fiberMean J S (S i).1) ^ 2 +
        ∑ i : Fin n, (fiberMean J S (S i).1 - h (S i).1) ^ 2 := by
    rw [hfib (fun i ↦ ((S i).2 - h (S i).1) ^ 2),
      hfib (fun i ↦ ((S i).2 - fiberMean J S (S i).1) ^ 2),
      hfib (fun i ↦ (fiberMean J S (S i).1 - h (S i).1) ^ 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hu
    let idx := Finset.univ.filter (fun j : Fin n ↦ restrictJ J (S j).1 = restrictJ J (S i₀).1)
    have hcard : (idx.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Finset.Nonempty.card_pos (s := idx)
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩).ne'
    let μ := fiberMean J S (S i₀).1; let c := h (S i₀).1
    have hμ_eq : μ = (∑ j ∈ idx, (S j).2) / (idx.card : ℝ) :=
      fiberMean_eq_div J S (restrictJ J (S i₀).1) (S i₀).1 rfl
    have hconst_μ : ∀ i ∈ idx, fiberMean J S (S i).1 = μ := fun i hi ↦ by
      dsimp only [μ]; rw [fiberMean_apply, fiberMean_apply, (Finset.mem_filter.mp hi).2]
    have hconst_c : ∀ i ∈ idx, h (S i).1 = c := fun i hi ↦ hh fun j hj ↦ by
      have h1 := congrFun (Finset.mem_filter.mp hi).2 ⟨j, hj⟩
      rwa [restrictJ_apply, restrictJ_apply] at h1
    have horth : ∑ i ∈ idx, ((S i).2 - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hμ_eq]; field_simp [hcard]; ring
    calc ∑ i ∈ idx, ((S i).2 - h (S i).1) ^ 2
        = ∑ i ∈ idx, (((S i).2 - μ) ^ 2 + 2 * (μ - c) * ((S i).2 - μ) + (μ - c) ^ 2) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hconst_c i hi]; ring
      _ = (∑ i ∈ idx, ((S i).2 - μ) ^ 2) + 2 * (μ - c) * (∑ i ∈ idx, ((S i).2 - μ)) +
            ∑ _i ∈ idx, (μ - c) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ i ∈ idx, ((S i).2 - fiberMean J S (S i).1) ^ 2) +
            ∑ i ∈ idx, (fiberMean J S (S i).1 - h (S i).1) ^ 2 := by
            rw [horth, mul_zero, add_zero]
            congr 1 <;> refine Finset.sum_congr rfl fun i hi ↦ ?_
            · rw [hconst_μ i hi]
            · rw [hconst_μ i hi, hconst_c i hi]
  rw [empiricalSqLoss_def, empiricalSqLoss_def, hsum, mul_add]

/-- Existence of an empirical squared-loss minimizer in `polySupportedOn d k J` that evaluates
pointwise to `fiberMean J S` on the entire Boolean cube whenever `J.card ≤ k`. -/
lemma exists_empSqMinimizerOnJ_eq_fiberMean (d k n : ℕ) (S : Fin n → Ω[Fin d] × ℝ)
    (J : Finset (Fin d)) (hJk : J.card ≤ k) :
    ∃ p, IsEmpSqMinimizerOnJ k S J p ∧
      ∀ x : Ω[Fin d], MvPolynomial.eval (boolToReal x) p = fiberMean J S x := by
  obtain ⟨p, hp_deg, hp_supp, hp_eval⟩ :=
    exists_mvPolynomial_eval_eq_of_dependsOnlyOn hJk (dependsOnlyOn_fiberMean J S)
  refine ⟨p, isEmpSqMinimizerOnJ_iff.mpr ⟨mem_polySupportedOn_iff.mpr ⟨hp_deg, hp_supp⟩, ?_⟩,
    hp_eval⟩
  intro q hq
  have hpy := pythagorean_empiricalSqLoss_fiberMean J S
    (dependsOnlyOn_mvPolynomial_eval_J (mem_polySupportedOn_iff.mp hq).2)
  have hnn : 0 ≤ ((n : ℝ)⁻¹) *
      ∑ i : Fin n, (fiberMean J S (S i).1 - MvPolynomial.eval (boolToReal (S i).1) q) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have heq : empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) p) =
      empiricalSqLoss S (fiberMean J S) := by
    rw [empiricalSqLoss_def, empiricalSqLoss_def]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hp_eval]
  linarith

/-- Existence of an empirical squared-loss minimizer in `polySupportedOn d k J` whenever
`J.card ≤ k`. -/
theorem exists_empSqMinimizerOnJ (d k n : ℕ) (S : Fin n → Ω[Fin d] × ℝ)
    (J : Finset (Fin d)) (hJk : J.card ≤ k) : ∃ p, IsEmpSqMinimizerOnJ k S J p :=
  let ⟨p, hp, _⟩ := exists_empSqMinimizerOnJ_eq_fiberMean d k n S J hJk; ⟨p, hp⟩

/-- Every empirical squared-loss minimizer on `J` (`J.card ≤ k`) achieves the same empirical
squared loss as `fiberMean J S` and has zero excess squared deviation on the sample. -/
lemma empiricalSqLoss_empSqMinimizerOnJ_decomp {d k n : ℕ}
    {S : Fin n → Ω[Fin d] × ℝ} {J : Finset (Fin d)} (hJk : J.card ≤ k)
    {p : MvPolynomial (Fin d) ℝ} (hp : IsEmpSqMinimizerOnJ k S J p) :
    empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) p) =
      empiricalSqLoss S (fiberMean J S) ∧ ((n : ℝ)⁻¹) *
        ∑ j : Fin n, (fiberMean J S (S j).1 - MvPolynomial.eval (boolToReal (S j).1) p) ^ 2 =
        0 := by
  obtain ⟨hp_mem, hp_min⟩ := isEmpSqMinimizerOnJ_iff.mp hp
  obtain ⟨p₀, hp₀_deg, hp₀_supp, hp₀_eval⟩ :=
    exists_mvPolynomial_eval_eq_of_dependsOnlyOn hJk (dependsOnlyOn_fiberMean J S)
  have hle := hp_min p₀ (mem_polySupportedOn_iff.mpr ⟨hp₀_deg, hp₀_supp⟩)
  have heq0 : empiricalSqLoss S (fun x ↦ MvPolynomial.eval (boolToReal x) p₀) =
      empiricalSqLoss S (fiberMean J S) := by
    rw [empiricalSqLoss_def, empiricalSqLoss_def]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hp₀_eval]
  have hpy := pythagorean_empiricalSqLoss_fiberMean J S
    (dependsOnlyOn_mvPolynomial_eval_J (mem_polySupportedOn_iff.mp hp_mem).2)
  have hnn : 0 ≤ ((n : ℝ)⁻¹) *
      ∑ j : Fin n, (fiberMean J S (S j).1 - MvPolynomial.eval (boolToReal (S j).1) p) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- Every empirical squared-loss minimizer on `J` (`J.card ≤ k`) agrees with `fiberMean J S`
at every sample point when `0 < n`. -/
lemma empSqMinimizerOnJ_eq_fiberMean_on_sample {d k n : ℕ} (hn : 0 < n)
    {S : Fin n → Ω[Fin d] × ℝ} {J : Finset (Fin d)} (hJk : J.card ≤ k)
    {p : MvPolynomial (Fin d) ℝ} (hp : IsEmpSqMinimizerOnJ k S J p) (i : Fin n) :
    MvPolynomial.eval (boolToReal (S i).1) p = fiberMean J S (S i).1 := by
  have hsum0 : ∑ j : Fin n,
      (fiberMean J S (S j).1 - MvPolynomial.eval (boolToReal (S j).1) p) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (empiricalSqLoss_empSqMinimizerOnJ_decomp hJk hp).2.le
      (inv_pos.mpr (Nat.cast_pos.mpr hn))
  have hterm : (fiberMean J S (S i).1 - MvPolynomial.eval (boolToReal (S i).1) p) ^ 2 ≤
      ∑ j : Fin n, (fiberMean J S (S j).1 - MvPolynomial.eval (boolToReal (S j).1) p) ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin n ↦
        (fiberMean J S (S j).1 - MvPolynomial.eval (boolToReal (S j).1) p) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  linarith [sq_eq_zero_iff.mp (le_antisymm (hterm.trans hsum0) (sq_nonneg _))]

private lemma zeroOneLoss_projMeasure {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (J : Finset (Fin d))
    (gb : (J → Bool) → ℝ) :
    zeroOneLoss (projMeasure D J) gb = zeroOneLoss D (fun x ↦ gb (restrictJ J x)) := by
  have hm : Measurable (fun p : Ω[Fin d] × ℝ ↦ (restrictJ J p.1, p.2)) :=
    ((measurable_restrictJ J).comp measurable_fst).prodMk measurable_snd
  rw [zeroOneLoss_def, zeroOneLoss_def, projMeasure_def, measureReal_def, measureReal_def,
    Measure.map_apply hm (measurableSet_ne_pred Measurable.of_discrete)]
  rfl

/-- Projection equivalence relating `optZ (projMeasure D J)` to the infimum of 0-1 losses
among `J`-juntas on `Ω[Fin d]`. -/
lemma optZ_projMeasure_eq_sInf_junta {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (J : Finset (Fin d)) :
    optZ (projMeasure D J) = sInf (zeroOneLoss D ''
      {g : Ω[Fin d] → ℝ | BooleanFunction.IsBoolValued g ∧ BooleanFunction.DependsOnlyOn J g}) := by
  rw [optZ_def]; congr 1; ext r; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨gb, ⟨hgb_b, _⟩, rfl⟩
    exact ⟨fun x ↦ gb (restrictJ J x),
      ⟨BooleanFunction.isBoolValued_iff.mpr fun x ↦ isBoolFunc_iff.mp hgb_b _,
       BooleanFunction.dependsOnlyOn_iff.mpr fun x y hxy ↦
         congrArg gb (restrictJ_eq_of_eqOn hxy)⟩, (zeroOneLoss_projMeasure D J gb).symm⟩
  · rintro ⟨g, ⟨hg_b, hg_d⟩, rfl⟩
    let extJ : (J → Bool) → Ω[Fin d] := fun u i ↦ if hi : i ∈ J then u ⟨i, hi⟩ else false
    let gb : (J → Bool) → ℝ := fun u ↦ g (extJ u)
    have hcomp : (fun x ↦ gb (restrictJ J x)) = g := funext fun x ↦ hg_d fun i hi ↦ by
      dsimp [extJ]; split_ifs; rw [restrictJ_apply]
    refine ⟨gb, ⟨isBoolFunc_iff.mpr fun u ↦ hg_b (extJ u), Measurable.of_discrete⟩, ?_⟩
    rw [zeroOneLoss_projMeasure D J gb, hcomp]

/-- Any empirical squared-loss minimizer `p` on `J` (`J.card ≤ k`) thresholded via `signPred`
achieves `optZ (projMeasure (empiricalMeasurePair S) J)`. -/
lemma empiricalZeroOneLoss_signPred_empSqMinimizerOnJ_eq {d k n : ℕ} (hn : 0 < n)
    {S : Fin n → Ω[Fin d] × ℝ} (hS : ∀ i, (S i).2 = 1 ∨ (S i).2 = -1)
    {J : Finset (Fin d)} (hJk : J.card ≤ k) {p : MvPolynomial (Fin d) ℝ}
    (hp : IsEmpSqMinimizerOnJ k S J p) :
    empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval (boolToReal x) p)) =
      optZ (projMeasure (empiricalMeasurePair S) J) := by
  let SJ : Fin n → (J → Bool) × ℝ := fun i ↦ (restrictJ J (S i).1, (S i).2)
  let gb₀ : (J → Bool) → ℝ := fun u ↦ signPred (empiricalMMSE SJ u)
  have hgp : empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval (boolToReal x) p)) =
      empiricalZeroOneLoss SJ gb₀ := by
    rw [empiricalZeroOneLoss_def, empiricalZeroOneLoss_def]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [empSqMinimizerOnJ_eq_fiberMean_on_sample hn hJk hp i, fiberMean_eq_empiricalMMSE J S]
  let Dhat := empiricalMeasurePair S
  have hloss_eq : ∀ gb : (J → Bool) → ℝ,
      zeroOneLoss (projMeasure Dhat J) gb = empiricalZeroOneLoss SJ gb := fun gb ↦ by
    rw [zeroOneLoss_projMeasure, ← empiricalZeroOneLoss_eq_zeroOneLoss S Measurable.of_discrete,
      empiricalZeroOneLoss_def, empiricalZeroOneLoss_def]
  rw [hgp, ← hloss_eq gb₀]; refine le_antisymm ?_ ?_
  · rw [optZ_def]
    refine le_csInf ⟨_, fun _ ↦ (1 : ℝ),
      ⟨isBoolFunc_iff.mpr fun _ ↦ Or.inl rfl, measurable_const⟩, rfl⟩ ?_
    rintro _ ⟨gb, ⟨hgb_b, _⟩, rfl⟩
    rw [hloss_eq gb₀, hloss_eq gb]
    exact empiricalZeroOneLoss_signPred_empiricalMMSE_le hn (S := SJ) hS gb hgb_b
  · rw [optZ_def]
    exact csInf_le ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ zeroOneLoss_nonneg _ _⟩
      ⟨gb₀, ⟨isBoolFunc_signPred _, Measurable.of_discrete⟩, rfl⟩

/-- `sInf` form of `empiricalZeroOneLoss_signPred_empSqMinimizerOnJ_eq` over `J`-juntas. -/
lemma empiricalZeroOneLoss_signPred_empSqMinimizerOnJ_eq_sInf {d k n : ℕ} (hn : 0 < n)
    {S : Fin n → Ω[Fin d] × ℝ} (hS : ∀ i, (S i).2 = 1 ∨ (S i).2 = -1)
    {J : Finset (Fin d)} (hJk : J.card ≤ k) {p : MvPolynomial (Fin d) ℝ}
    (hp : IsEmpSqMinimizerOnJ k S J p) :
    empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval (boolToReal x) p)) =
      sInf (zeroOneLoss (empiricalMeasurePair S) ''
        {g : Ω[Fin d] → ℝ |
          BooleanFunction.IsBoolValued g ∧ BooleanFunction.DependsOnlyOn J g}) :=
  (empiricalZeroOneLoss_signPred_empSqMinimizerOnJ_eq hn hS hJk hp).trans
    (optZ_projMeasure_eq_sInf_junta (empiricalMeasurePair S) J)

/-- Intersecting a set with an almost-everywhere event does not decrease its real measure. -/
lemma measureReal_inter_ae_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B : Set Ω} (hB : ∀ᵐ ω ∂μ, ω ∈ B) : μ.real A ≤ μ.real (A ∩ B) := by
  classical
  have hsub : A ⊆ (A ∩ B) ∪ Bᶜ := fun ω hω ↦
    if hωB : ω ∈ B then Or.inl ⟨hω, hωB⟩ else Or.inr hωB
  have hB0 : μ.real Bᶜ = 0 := by
    rw [measureReal_def, show Bᶜ = {ω | ¬ω ∈ B} from rfl, ae_iff.mp hB, ENNReal.toReal_zero]
  calc μ.real A ≤ μ.real ((A ∩ B) ∪ Bᶜ) := measureReal_mono hsub
    _ ≤ μ.real (A ∩ B) + μ.real Bᶜ := measureReal_union_le _ _
    _ = μ.real (A ∩ B) := by rw [hB0, add_zero]

end SubsetRegression

/-! ### 2. Algorithm 1: Proof-Matching 0-1 Subset Selection -/

section AlgorithmOne

/-- Proof-matching Algorithm 1 output: for each `k`-element subset `J'`, compute an empirical
squared-loss minimizer `pChoice J'` in `polySupportedOn d k J'`, then select `J` of size `k`
minimizing the empirical 0-1 loss of `signPred (pChoice J')` and output
`signPred (pChoice J)`. -/
def IsAlgL2Output {d n : ℕ} (k : ℕ) (S : Fin n → Ω[Fin d] × ℝ)
    (g : Ω[Fin d] → ℝ) : Prop :=
  ∃ (pChoice : Finset (Fin d) → MvPolynomial (Fin d) ℝ) (J : Finset (Fin d)), J.card = k ∧
    (∀ J', J'.card = k → IsEmpSqMinimizerOnJ k S J' (pChoice J')) ∧
    (∀ J', J'.card = k →
      empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J))) ≤
        empiricalZeroOneLoss S
          (fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J')))) ∧
    g = fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J))

/-- Definitional expansion of `IsAlgL2Output`. -/
lemma isAlgL2Output_def {d n : ℕ} (k : ℕ) (S : Fin n → Ω[Fin d] × ℝ) (g : Ω[Fin d] → ℝ) :
    IsAlgL2Output k S g =
      (∃ (pChoice : Finset (Fin d) → MvPolynomial (Fin d) ℝ) (J : Finset (Fin d)), J.card = k ∧
        (∀ J', J'.card = k → IsEmpSqMinimizerOnJ k S J' (pChoice J')) ∧
        (∀ J', J'.card = k →
          empiricalZeroOneLoss S
            (fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J))) ≤
            empiricalZeroOneLoss S
              (fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J')))) ∧
        g = fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J))) := by rfl

/-- Characterization of `IsAlgL2Output`. -/
@[simp, grind =] lemma isAlgL2Output_iff {d n : ℕ} {k : ℕ}
    {S : Fin n → Ω[Fin d] × ℝ} {g : Ω[Fin d] → ℝ} : IsAlgL2Output k S g ↔
      ∃ (pChoice : Finset (Fin d) → MvPolynomial (Fin d) ℝ) (J : Finset (Fin d)), J.card = k ∧
        (∀ J', J'.card = k → IsEmpSqMinimizerOnJ k S J' (pChoice J')) ∧
        (∀ J', J'.card = k →
          empiricalZeroOneLoss S
            (fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J))) ≤
            empiricalZeroOneLoss S
              (fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J')))) ∧
        g = fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J)) := by
  rw [isAlgL2Output_def]

/-- Existence of a valid `IsAlgL2Output` predictor whenever `k ≤ d`. -/
theorem exists_algL2Output {d k n : ℕ} (hk : k ≤ d) (S : Fin n → Ω[Fin d] × ℝ) :
    ∃ g : Ω[Fin d] → ℝ, IsAlgL2Output k S g := by
  classical
  let pChoice : Finset (Fin d) → MvPolynomial (Fin d) ℝ := fun J' ↦
    if hJ' : J'.card = k then (exists_empSqMinimizerOnJ d k n S J' hJ'.le).choose else 0
  have hpChoice : ∀ J', J'.card = k → IsEmpSqMinimizerOnJ k S J' (pChoice J') := fun J' hJ' ↦ by
    dsimp [pChoice]; split_ifs; exact (exists_empSqMinimizerOnJ d k n S J' hJ'.le).choose_spec
  obtain ⟨J, hJ_mem, hJ_min⟩ := Finset.exists_mem_eq_inf' (kSubsets_nonempty hk)
    (fun J' ↦ empiricalZeroOneLoss S
      (fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J'))))
  refine ⟨fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J)),
    isAlgL2Output_iff.mpr ⟨pChoice, J, (Finset.mem_filter.mp hJ_mem).2, hpChoice,
      fun J' hJ' ↦ ?_, rfl⟩⟩
  rw [← hJ_min]; exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ J', hJ'⟩)

/-- Canonical `IsAlgL2Output` predictor for `k ≤ d`. -/
def algL2Output {d k n : ℕ} (hk : k ≤ d) (S : Fin n → Ω[Fin d] × ℝ) : Ω[Fin d] → ℝ :=
  (exists_algL2Output hk S).choose

/-- `algL2Output hk S` satisfies `IsAlgL2Output k S`. -/
lemma isAlgL2Output_algL2Output {d k n : ℕ} (hk : k ≤ d) (S : Fin n → Ω[Fin d] × ℝ) :
    IsAlgL2Output k S (algL2Output hk S) := (exists_algL2Output hk S).choose_spec

private lemma mem_kJuntaSet_of_isAlgL2Output {d k n : ℕ} {S : Fin n → Ω[Fin d] × ℝ}
    {g : Ω[Fin d] → ℝ} (hg : IsAlgL2Output k S g) : g ∈ kJuntaSet d k := by
  obtain ⟨pChoice, J, hJ_card, hpChoice, _, rfl⟩ := isAlgL2Output_iff.mp hg
  refine mem_kJuntaSet_iff.mpr ⟨fun x ↦ signPred_eq_one_or_neg_one _, J, hJ_card.le, ?_⟩
  rw [signPred_comp_eq_boolRound]
  have hp_mem := (isEmpSqMinimizerOnJ_iff.mp (hpChoice J hJ_card)).1
  exact (dependsOnlyOn_mvPolynomial_eval_J (mem_polySupportedOn_iff.mp hp_mem).2).boolRound

/-- Empirical `k`-junta optimality of `IsAlgL2Output`. -/
theorem empiricalZeroOneLoss_algL2Output_eq_kJuntaOpt {d k n : ℕ} (hn : 0 < n) (hk : k ≤ d)
    {S : Fin n → Ω[Fin d] × ℝ} (hS : ∀ i, (S i).2 = 1 ∨ (S i).2 = -1)
    {g : Ω[Fin d] → ℝ} (hg : IsAlgL2Output k S g) :
    empiricalZeroOneLoss S g = kJuntaOpt (empiricalMeasurePair S) k := by
  let Dhat := empiricalMeasurePair S
  have hprobD := isProbabilityMeasure_empiricalMeasurePair hn S
  have hboolD := isBoolLabel_empiricalMeasurePair hS
  refine le_antisymm ?_ ?_
  · obtain ⟨pChoice, J, hJ_card, hpChoice, hJ_min, rfl⟩ := isAlgL2Output_iff.mp hg
    obtain ⟨Jstar, hJstar_mem, _, hopt_eq, _⟩ := kJuntaOpt_eq_inf_optZ_projMeasure hk Dhat hboolD
    have hJstar_card : Jstar.card = k := (Finset.mem_filter.mp hJstar_mem).2
    calc empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice J)))
        ≤ empiricalZeroOneLoss S
            (fun x ↦ signPred (MvPolynomial.eval (boolToReal x) (pChoice Jstar))) :=
          hJ_min Jstar hJstar_card
      _ = optZ (projMeasure Dhat Jstar) :=
          empiricalZeroOneLoss_signPred_empSqMinimizerOnJ_eq hn hS hJstar_card.le
            (hpChoice Jstar hJstar_card)
      _ = kJuntaOpt Dhat k := hopt_eq.symm
  · rw [empiricalZeroOneLoss_eq_zeroOneLoss S Measurable.of_discrete]
    exact kJuntaOpt_le Dhat (mem_kJuntaSet_of_isAlgL2Output hg)

/-- Empirical 0-1 loss of any `IsAlgL2Output` predictor is at most that of every `k`-junta. -/
lemma empiricalZeroOneLoss_algL2Output_le {d k n : ℕ} (hn : 0 < n) (hk : k ≤ d)
    {S : Fin n → Ω[Fin d] × ℝ} (hS : ∀ i, (S i).2 = 1 ∨ (S i).2 = -1)
    {g : Ω[Fin d] → ℝ} (hg : IsAlgL2Output k S g) {h : Ω[Fin d] → ℝ} (hh : h ∈ kJuntaSet d k) :
    empiricalZeroOneLoss S g ≤ empiricalZeroOneLoss S h := by
  rw [empiricalZeroOneLoss_algL2Output_eq_kJuntaOpt hn hk hS hg,
    empiricalZeroOneLoss_eq_zeroOneLoss S Measurable.of_discrete]
  exact kJuntaOpt_le (empiricalMeasurePair S) hh

end AlgorithmOne

/-! ### 3. Repaired Theorem 1: Non-Asymptotic and Asymptotic PAC Bounds -/

section RepairedTheoremOne

/-- Combinatorial bound `d.choose k ≤ d ^ k`. -/
lemma choose_le_pow_nat (d k : ℕ) : d.choose k ≤ d ^ k := by
  have h1 := Nat.descFactorial_le_pow d k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)) h1

/-- Finite representation and cardinality bound `|kJuntaSet d k| ≤ (d.choose k) * 2 ^ (2 ^ k)`
for `k ≤ d`. -/
lemma exists_finset_eq_kJuntaSet {d k : ℕ} (hk : k ≤ d) :
    ∃ ℋ : Finset (Ω[Fin d] → ℝ), (ℋ : Set (Ω[Fin d] → ℝ)) = kJuntaSet d k ∧
      ℋ.card ≤ d.choose k * 2 ^ (2 ^ k) := by
  classical
  let Jk := Finset.powersetCard k (Finset.univ : Finset (Fin d))
  let liftJ : (J : Finset (Fin d)) → ((J → Bool) → Bool) → (Ω[Fin d] → ℝ) :=
    fun J b x ↦ if b (restrictJ J x) then 1 else -1
  let ℋ := Jk.biUnion fun J ↦ (Finset.univ : Finset ((J → Bool) → Bool)).image (liftJ J)
  refine ⟨ℋ, Set.ext fun g ↦ ?_, ?_⟩
  · simp only [Finset.mem_coe, ℋ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, Jk, Finset.mem_powersetCard, Finset.subset_univ, mem_kJuntaSet_iff]
    constructor
    · rintro ⟨J, hJk, b, rfl⟩
      refine ⟨fun x ↦ by dsimp [liftJ]; split_ifs <;> simp, J, hJk.le,
        fun x y hxy ↦ by dsimp [liftJ]; rw [restrictJ_eq_of_eqOn hxy]⟩
    · rintro ⟨hg_b, J₀, hJ₀_c, hJ₀_d⟩
      have hrem : k - J₀.card ≤ (Finset.univ \ J₀).card := by
        have hdisj := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin d)) J₀
        simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hdisj; omega
      obtain ⟨J₁, hJ₁_sub, hJ₁_c⟩ := Finset.exists_subset_card_eq hrem
      have hdisj : Disjoint J₀ J₁ :=
        Finset.disjoint_left.mpr fun i hi₀ hi₁ ↦ (Finset.mem_sdiff.mp (hJ₁_sub hi₁)).2 hi₀
      let J := J₀ ∪ J₁
      have hJ_c : J.card = k := by rw [Finset.card_union_of_disjoint hdisj, hJ₁_c]; omega
      let extJ : (J → Bool) → Ω[Fin d] := fun u i ↦ if hi : i ∈ J then u ⟨i, hi⟩ else false
      refine ⟨J, hJ_c, fun u ↦ decide (g (extJ u) = 1), funext fun x ↦ ?_⟩
      have hx_eq : g (extJ (restrictJ J x)) = g x := hJ₀_d fun i hi ↦ by
        dsimp [extJ]; split_ifs with h
        · rw [restrictJ_apply]
        · exact absurd (Finset.mem_union_left J₁ hi) h
      dsimp [liftJ]; simp only [hx_eq]
      rcases BooleanFunction.isBoolValued_iff.mp hg_b x with h1 | hm1
      · simp [h1]
      · simp [hm1]; norm_num
  · calc ℋ.card
        ≤ ∑ J ∈ Jk, ((Finset.univ : Finset ((J → Bool) → Bool)).image (liftJ J)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ J ∈ Jk, (Finset.univ : Finset ((J → Bool) → Bool)).card :=
          Finset.sum_le_sum fun J _ ↦ Finset.card_image_le
      _ = ∑ J ∈ Jk, 2 ^ (2 ^ k) := Finset.sum_congr rfl fun J hJ ↦ by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_coe, (Finset.mem_powersetCard.mp hJ).2]
      _ = d.choose k * 2 ^ (2 ^ k) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin]

/-- Sharp finite-sample agnostic PAC generalization bound for Algorithm 1 (`IsAlgL2Output`). -/
theorem thm_l2_pac_sharp {d k n : ℕ} (hk : k ≤ d) (hn : 0 < n)
    (D : Measure (Ω[Fin d] × ℝ)) [IsProbabilityMeasure D] (hD : IsBoolLabel D)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (gSel : (Fin n → Ω[Fin d] × ℝ) → Ω[Fin d] → ℝ)
    (hg : ∀ S, (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) → IsAlgL2Output k S (gSel S)) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ D).real {S |
      zeroOneLoss D (gSel S) ≤ kJuntaOpt D k +
        2 * √(Real.log (2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n))} := by
  classical
  obtain ⟨ℋ, hℋ_eq, hℋ_card⟩ := exists_finset_eq_kJuntaSet hk
  have hℋ_ne : ℋ.Nonempty := by
    obtain ⟨g₀, hg₀⟩ := kJuntaSet_nonempty d k; rw [← hℋ_eq, Finset.mem_coe] at hg₀; exact ⟨g₀, hg₀⟩
  have hcard_pos : (0 : ℝ) < (ℋ.card : ℝ) := Nat.cast_pos.mpr hℋ_ne.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ (ℋ.card : ℝ) := by exact_mod_cast hℋ_ne.card_pos
  let Pn : Measure (Fin n → Ω[Fin d] × ℝ) := Measure.pi fun _ : Fin n ↦ D
  let t : ℝ := √(Real.log (2 * (ℋ.card : ℝ) / δ) / (2 * n))
  let lossInd : (Ω[Fin d] → ℝ) → (Ω[Fin d] × ℝ → ℝ) := fun h p ↦ if p.2 ≠ h p.1 then 1 else 0
  let Bad : (Ω[Fin d] → ℝ) → Set (Fin n → Ω[Fin d] × ℝ) :=
    fun h ↦ {S | t < |empiricalZeroOneLoss S h - zeroOneLoss D h|}
  have hBad_meas : ∀ h : Ω[Fin d] → ℝ, MeasurableSet (Bad h) := fun h ↦ by
    have hm : Measurable (lossInd h) :=
      Measurable.ite (measurableSet_ne_pred Measurable.of_discrete) measurable_const
        measurable_const
    rw [show Bad h = {S | t < |empiricalExpectation S (lossInd h) - zeroOneLoss D h|} by
      ext S; simp only [Bad, Set.mem_ofPred_eq, empiricalExpectation_def, Fintype.card_fin,
        empiricalZeroOneLoss_def, lossInd]]
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((measurable_empiricalExpectation hm).sub measurable_const))
  have hBad_le : ∀ h ∈ ℋ, Pn.real (Bad h) ≤ δ / (ℋ.card : ℝ) := fun h _ ↦ by
    have hm : Measurable (lossInd h) :=
      Measurable.ite (measurableSet_ne_pred Measurable.of_discrete) measurable_const
        measurable_const
    have hint : ∫ p, lossInd h p ∂D = zeroOneLoss D h := by
      have heq : lossInd h = ({p : Ω[Fin d] × ℝ | p.2 ≠ h p.1}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext p; simp [lossInd, Set.indicator_apply]
      rw [heq, integral_indicator (measurableSet_ne_pred Measurable.of_discrete),
        setIntegral_const, smul_eq_mul, mul_one, ← zeroOneLoss_def]
    have hhoef := measureReal_abs_empiricalExpectation_sub_integral_le_ge_hoeffding (P := D) hn hm
      (a := (0 : ℝ)) (b := (1 : ℝ)) zero_le_one
      (ae_of_all D fun p ↦ by dsimp [lossInd]; split_ifs <;> norm_num)
      (δ := δ / (ℋ.card : ℝ)) (div_pos hδ hcard_pos)
      (div_le_one_of_le₀ (hδ1.trans hcard_ge1) hcard_pos.le)
    have hlog_eq : 2 / (δ / (ℋ.card : ℝ)) = 2 * (ℋ.card : ℝ) / δ := by
      field_simp [hδ.ne', hcard_pos.ne']
    have heq_set : {S : Fin n → Ω[Fin d] × ℝ |
        |empiricalExpectation S (lossInd h) - ∫ z, lossInd h z ∂D| ≤
          (1 - 0) * √(Real.log (2 / (δ / (ℋ.card : ℝ))) / (2 * (n : ℝ)))} = (Bad h)ᶜ := by
      ext S; simp only [Bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, sub_zero, one_mul,
        hlog_eq, hint, empiricalExpectation_def, Fintype.card_fin, empiricalZeroOneLoss_def,
        lossInd, t]
    rw [heq_set, measureReal_compl (hBad_meas h), probReal_univ] at hhoef; linarith
  have hUnion_le : Pn.real (⋃ h ∈ ℋ, Bad h) ≤ δ :=
    (measureReal_biUnion_finset_le ℋ Bad).trans ((Finset.sum_le_sum hBad_le).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']))
  have hBool_ae : ∀ᵐ S ∂Pn, ∀ i : Fin n, (S i).2 = 1 ∨ (S i).2 = -1 := ae_all_iff.mpr fun i ↦ by
    have hmap : Pn.map (fun S : Fin n → Ω[Fin d] × ℝ ↦ S i) = D :=
      (measurePreserving_eval (fun _ : Fin n ↦ D) i).map_eq
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (hmap.symm ▸ isBoolLabel_iff.mp hD)
  let Good : Set (Fin n → Ω[Fin d] × ℝ) :=
    (⋃ h ∈ ℋ, Bad h)ᶜ ∩ {S | ∀ i : Fin n, (S i).2 = 1 ∨ (S i).2 = -1}
  have hGood_ge : 1 - δ ≤ Pn.real Good := by
    have h1 : 1 - δ ≤ Pn.real (⋃ h ∈ ℋ, Bad h)ᶜ := by
      rw [measureReal_compl (Finset.measurableSet_biUnion ℋ fun h _ ↦ hBad_meas h), probReal_univ]
      linarith
    exact h1.trans (measureReal_inter_ae_ge hBool_ae)
  have ht_le : t ≤ √(Real.log (2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n)) := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_)
      (by positivity))
    have hcard_r : (ℋ.card : ℝ) ≤ (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) := by exact_mod_cast hℋ_card
    calc 2 * (ℋ.card : ℝ) / δ
        ≤ 2 * ((d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k)) / δ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_r zero_le_two) hδ.le
      _ = 2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ := by ring
  refine hGood_ge.trans (measureReal_mono ?_)
  rintro S ⟨hS_good, hS_bool⟩
  have hg_alg := hg S hS_bool
  have hg_mem : gSel S ∈ ℋ := by
    rw [← Finset.mem_coe, hℋ_eq]; exact mem_kJuntaSet_of_isAlgL2Output hg_alg
  obtain ⟨Jstar, _, hJstar_kj, _, hopt_eq⟩ := kJuntaOpt_eq_inf_optZ_projMeasure hk D hD
  let hstar : Ω[Fin d] → ℝ := fun x ↦ signPred (projMMSE D Jstar x)
  have hhstar_mem : hstar ∈ ℋ := by rw [← Finset.mem_coe, hℋ_eq]; exact hJstar_kj
  have hg_close : zeroOneLoss D (gSel S) ≤ empiricalZeroOneLoss S (gSel S) + t := by
    have hnot : ¬ t < |empiricalZeroOneLoss S (gSel S) - zeroOneLoss D (gSel S)| := fun h ↦
      hS_good (Set.mem_iUnion₂.mpr ⟨gSel S, hg_mem, h⟩)
    linarith [(neg_le_abs _).trans (not_lt.mp hnot)]
  have hhstar_close : empiricalZeroOneLoss S hstar ≤ zeroOneLoss D hstar + t := by
    have hnot : ¬ t < |empiricalZeroOneLoss S hstar - zeroOneLoss D hstar| := fun h ↦
      hS_good (Set.mem_iUnion₂.mpr ⟨hstar, hhstar_mem, h⟩)
    linarith [(le_abs_self _).trans (not_lt.mp hnot)]
  have hemp_le := empiricalZeroOneLoss_algL2Output_le hn hk hS_bool hg_alg hJstar_kj
  change zeroOneLoss D (gSel S) ≤ kJuntaOpt D k +
    2 * √(Real.log (2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n))
  linarith [hopt_eq]

/-- Repaired asymptotic agnostic PAC bound: there exists an absolute constant `C > 0` such that
Algorithm 1 (`IsAlgL2Output`) agnostically PAC learns `k`-juntas with the sharp confidence term
`√(2 * log(1/δ) / n)`. -/
theorem thm_l2_pac :
    ∃ C : ℝ, 0 < C ∧ ∀ {d k n : ℕ}, 2 ≤ d → 1 ≤ k → k ≤ d →
      2 * ((2 : ℝ) ^ k + k * Real.log d) ≤ n →
      ∀ (D : Measure (Ω[Fin d] × ℝ)) [IsProbabilityMeasure D], IsBoolLabel D →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      ∀ gSel : (Fin n → Ω[Fin d] × ℝ) → Ω[Fin d] → ℝ,
        (∀ S, (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) → IsAlgL2Output k S (gSel S)) →
        1 - δ ≤ (Measure.pi fun _ : Fin n ↦ D).real {S | zeroOneLoss D (gSel S) ≤ kJuntaOpt D k +
          C * √(((2 : ℝ) ^ k + k * Real.log d) / n *
            Real.log (n / ((2 : ℝ) ^ k + k * Real.log d))) + √(2 * Real.log (1 / δ) / n)} := by
  refine ⟨3, by norm_num, ?_⟩
  intro d k n hd2 hk1 hkd hn_cond D _ hD δ hδ hδ12 gSel hg
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlogd_pos : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  let A : ℝ := (2 : ℝ) ^ k + k * Real.log d
  have h2k_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk1
  have hA_ge2 : 2 ≤ A := by dsimp [A]; linarith [mul_nonneg (Nat.cast_nonneg k) hlogd_pos.le]
  have hn_pos : 0 < n := by
    have : (4 : ℝ) ≤ n := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) < n)
  have hn_r_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hsharp := thm_l2_pac_sharp hkd hn_pos D hD hδ (hδ12.trans (by norm_num)) gSel hg
  refine hsharp.trans (measureReal_mono fun S hS ↦ ?_)
  have hlog2_lt : Real.log 2 < 1 := by
    have h1 := Real.log_lt_log zero_lt_two
      (lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
    rwa [Real.log_exp] at h1
  have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
    have h1 := Real.log_lt_log (Real.exp_pos 1)
      (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4))
    rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
    push_cast at h1; linarith
  have hlog_choose_le : Real.log (d.choose k : ℝ) ≤ k * Real.log d := by
    have hcp : (0 : ℝ) < d.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkd)
    have hle : (d.choose k : ℝ) ≤ (d : ℝ) ^ k := by exact_mod_cast choose_le_pow_nat d k
    exact (Real.log_le_log hcp hle).trans_eq (by rw [Real.log_pow])
  have hlog_arg_le : Real.log (2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) ≤
      (A + Real.log 2) + Real.log (1 / δ) := by
    have hcp : (0 : ℝ) < d.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkd)
    rw [mul_div_assoc, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hcp.ne', Real.log_div (by positivity) hδ.ne', Real.log_pow]
    have hpow_le : ((2 ^ k : ℕ) : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ k := by
      push_cast; exact mul_le_of_le_one_right (by positivity) hlog2_lt.le
    have hlog_inv : -Real.log δ = Real.log (1 / δ) := by rw [one_div, Real.log_inv]
    dsimp [A]; linarith
  have h2sq : (2 : ℝ) = √4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2_sqrt_eq : 2 * √(Real.log (2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n)) =
      √(2 * Real.log (2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / n) := by
    calc 2 * √(Real.log (2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n))
        = √4 * √(Real.log (2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n)) :=
          congrArg (· * _) h2sq
      _ = √(4 * (Real.log (2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n))) :=
          (Real.sqrt_mul (by norm_num) _).symm
      _ = √(2 * Real.log (2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / n) := by congr 1; ring
  have hsqrt_add : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → √(x + y) ≤ √x + √y := fun x y hx hy ↦ by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))]
    refine Real.sqrt_le_sqrt ?_; rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    linarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  have hsplit_sqrt : √(2 * Real.log (2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / n) ≤
      √(2 * (A + Real.log 2) / n) + √(2 * Real.log (1 / δ) / n) := by
    have hdiv : 2 * Real.log (2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / n ≤
        2 * (A + Real.log 2) / n + 2 * Real.log (1 / δ) / n := by
      calc 2 * Real.log (2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / n
          ≤ 2 * (A + Real.log 2 + Real.log (1 / δ)) / n :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_arg_le zero_le_two)
              hn_r_pos.le
        _ = 2 * (A + Real.log 2) / n + 2 * Real.log (1 / δ) / n := by ring
    have hlog_delta_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    have hA_nn : 0 ≤ 2 * (A + Real.log 2) / n :=
      div_nonneg (mul_nonneg zero_le_two (by linarith [hlog2_ge])) hn_r_pos.le
    exact (Real.sqrt_le_sqrt hdiv).trans (hsqrt_add _ _ hA_nn (by positivity))
  have hA_bound : √(2 * (A + Real.log 2) / n) ≤ 3 * √(A / n * Real.log (n / A)) := by
    have hlog_nA : Real.log 2 ≤ Real.log (n / A) :=
      Real.log_le_log zero_lt_two ((le_div_iff₀ (by linarith)).mpr hn_cond)
    have hA_le : 2 * (A + Real.log 2) / n ≤ 3 * A / n :=
      div_le_div_of_nonneg_right (by linarith) hn_r_pos.le
    have hlog_nA_nn : 0 ≤ Real.log (n / A) := by linarith [hlog2_ge]
    have h3A_le : 3 * A / n ≤ 9 * (A / n * Real.log (n / A)) := by
      calc 3 * A / n = 3 * (A / n) * 1 := by ring
        _ ≤ 3 * (A / n) * (2 * Real.log (n / A)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 6 * (A / n * Real.log (n / A)) := by ring
        _ ≤ 9 * (A / n * Real.log (n / A)) := by
            nlinarith [mul_nonneg (div_nonneg (by linarith : 0 ≤ A) hn_r_pos.le) hlog_nA_nn]
    calc √(2 * (A + Real.log 2) / n)
        ≤ √(9 * (A / n * Real.log (n / A))) := Real.sqrt_le_sqrt (hA_le.trans h3A_le)
      _ = 3 * √(A / n * Real.log (n / A)) := by
          rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  change zeroOneLoss D (gSel S) ≤ kJuntaOpt D k +
    2 * √(Real.log (2 * (d.choose k : ℝ) * (2 : ℝ) ^ (2 ^ k) / δ) / (2 * n)) at hS
  change zeroOneLoss D (gSel S) ≤ kJuntaOpt D k +
    3 * √(A / n * Real.log (n / A)) + √(2 * Real.log (1 / δ) / n)
  linarith

end RepairedTheoremOne

end Papers.arxiv_2303_04859
