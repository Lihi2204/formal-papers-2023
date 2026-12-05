module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiushi Bu, Hua Liang, Xinyu Zhang, Jiahui
   Zou, "Improving tensor regression by optimal model averaging", arXiv:2311.13412 (v1),
   https://arxiv.org/abs/2311.13412v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13412.ConsistencyAndWeights
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Concrete Gaussian CP Tensor Regression Witnesses

Instantiates the canonical exponential family, the $J$-fold cross-validated CP tensor regression
framework, and Regularity Conditions 1–7 on concrete, non-degenerate $2 \times 2$ Gaussian CP
tensor regression models, demonstrating joint satisfiability of Theorems 1, 2, and 3 alongside
negative rank-separation checks.

## Main declarations

* `gaussianCanonicalExpFamily`: unit-variance normal canonical exponential family
  $\mathcal{N}(\theta, 1)$ with $b(\theta) = \theta^2 / 2$, $b'(\theta) = \theta$, and
  $b''(\theta) = 1$.
* `exampleB0`, `exampleB0_not_rank_one`: the $2 \times 2$ identity tensor
  $\mathcal{B}_0 = e_0 \otimes e_0 + e_1 \otimes e_1$, verified to have genuine CP rank $2$ (not
  expressible by any rank-$1$ CP factor tuple).
* `exampleTRMASetup`, `example_condition1`–`example_condition5`, `example_condition7`,
  `example_consistency_trma`, `example_underfitted_weights_tendsto_zero`: joint inhabitation of
  Conditions 1–5 and Condition 7 on a candidate set $\{R_1 = 1, R_2 = 2\}$ with true rank $2$,
  instantiating Theorems 2 and 3.
* `exampleMisspecifiedSetup`, `example_condition6_misspecified`,
  `example_asymptoticOptimality_trma`: joint inhabitation of Conditions 1–6 on a misspecified
  rank-$1$ candidate set $\{R_1 = 1\}$ for the rank-$2$ truth $\mathcal{B}_0$, instantiating
  Theorem 1.

## Source correspondence

* Section 2.2, Section 3.1, and Section 3.2 of `arXiv:2311.13412v1` (non-vacuity and joint
  satisfiability of Conditions 1–7 and Theorems 1–3 on Gaussian CP tensor regression).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2311_13412

/-! ### 1. Unit-Variance Gaussian Canonical Exponential Family -/

section GaussianFamily

/-- Unit-variance Gaussian canonical exponential family $\mathcal{N}(\theta, 1)$ realized via
exponential tilting of `gaussianReal 0 1` on `paramSet = Set.univ` with dispersion $\phi = 1$. -/
noncomputable def gaussianCanonicalExpFamily : CanonicalExpFamily where
  baseMeasure := gaussianReal 0 1
  hbase := IsProbabilityMeasure.ne_zero _
  phi := 1
  hphi := Real.zero_lt_one
  paramSet := Set.univ
  hopen := isOpen_univ
  hconv := convex_univ
  hsubset := by
    intro θ _
    simp

/-- Cumulant function $b(\theta) = \theta^2 / 2$ of `gaussianCanonicalExpFamily`. -/
theorem cumulantFn_gaussianCanonicalExpFamily (θ : ℝ) :
    gaussianCanonicalExpFamily.cumulantFn θ = θ ^ 2 / 2 := by
  rw [CanonicalExpFamily.cumulantFn_def]
  dsimp only [gaussianCanonicalExpFamily]
  rw [cgf_gaussianReal (μ := 0) (v := 1) (by simp)]
  simp

/-- Canonical mean $b'(\theta) = \theta$ of `gaussianCanonicalExpFamily`. -/
theorem canonicalMean_gaussianCanonicalExpFamily (θ : ℝ) :
    gaussianCanonicalExpFamily.canonicalMean θ = θ := by
  rw [gaussianCanonicalExpFamily.canonicalMean_eq_deriv_cgf (Set.mem_univ θ)]
  have hbase : gaussianCanonicalExpFamily.baseMeasure = gaussianReal 0 1 := rfl
  have hphi : gaussianCanonicalExpFamily.phi = 1 := rfl
  have hfn :
      cgf id (gaussianReal 0 1) = fun x : ℝ ↦ x ^ 2 / 2 := by
    ext x
    have h1 := cumulantFn_gaussianCanonicalExpFamily x
    rw [CanonicalExpFamily.cumulantFn_def] at h1
    dsimp only [gaussianCanonicalExpFamily] at h1
    simpa using h1
  rw [hbase, hphi, hfn]
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) θ θ := by
    simpa using ((hasDerivAt_pow 2 θ).div_const 2)
  simp only [div_one]
  exact hd.deriv

/-- Second cumulant derivative $b''(\theta) = 1$ of `gaussianCanonicalExpFamily`. -/
theorem iteratedDeriv_two_gaussianCanonicalExpFamily (θ : ℝ) :
    iteratedDeriv 2 gaussianCanonicalExpFamily.cumulantFn θ = 1 := by
  have hfn : gaussianCanonicalExpFamily.cumulantFn = fun x : ℝ ↦ x ^ 2 / 2 :=
    funext cumulantFn_gaussianCanonicalExpFamily
  rw [hfn, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2 / 2) = fun x : ℝ ↦ x := by
    ext x
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2)
    exact hd.deriv
  rw [hd1]
  exact (hasDerivAt_id θ).deriv

end GaussianFamily

/-! ### 2. Non-Degenerate Rank-2 $2 \times 2$ Tensor and Design Setup -/

section ConcreteTensorWitness

/-- Concrete $2 \times 2$ identity tensor $\mathcal{B}_0 = e_0 \otimes e_0 + e_1 \otimes e_1$ of
genuine CP rank $2$. -/
def exampleB0 : (Fin 2 → Fin 2) → ℝ :=
  fun idx ↦ if idx 0 = idx 1 then 1 else 0

/-- Negative rank-separation check: no rank-$1$ CP factor tuple can represent `exampleB0`. -/
theorem exampleB0_not_rank_one :
    ∀ B₁ : (d : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ, kruskalTensor B₁ ≠ exampleB0 := by
  intro B₁ heq
  have h00 : kruskalTensor B₁ ![0, 0] = exampleB0 ![0, 0] := congr_fun heq ![0, 0]
  have h11 : kruskalTensor B₁ ![1, 1] = exampleB0 ![1, 1] := congr_fun heq ![1, 1]
  have h01 : kruskalTensor B₁ ![0, 1] = exampleB0 ![0, 1] := congr_fun heq ![0, 1]
  have h10 : kruskalTensor B₁ ![1, 0] = exampleB0 ![1, 0] := congr_fun heq ![1, 0]
  simp only [kruskalTensor_apply, Fin.sum_univ_one, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, exampleB0, ↓reduceIte, zero_ne_one, one_ne_zero] at h00 h11 h01 h10
  have hprod :
      (B₁ 0 0 0 * B₁ 1 0 0) * (B₁ 0 1 0 * B₁ 1 1 0) =
      (B₁ 0 0 0 * B₁ 1 1 0) * (B₁ 0 1 0 * B₁ 1 0 0) := by ring
  rw [h00, h11, h01, h10] at hprod
  norm_num at hprod

/-- Candidate CP ranks $R_1 = 1$ (underfitted) and $R_2 = 2$ (just-fitted). -/
def exampleR : Fin 2 → ℕ := ![1, 2]

/-- Quasi-true CP factor matrices $\mathbf{B}^*_{(0)}$ (rank $1$, giving $e_0 \otimes e_0$) and
$\mathbf{B}^*_{(1)}$ (rank $2$, giving $\mathcal{B}_0 = e_0 \otimes e_0 + e_1 \otimes e_1$). -/
def exampleBStarFac :
    ∀ s : Fin 2, (d : Fin 2) → Matrix (Fin 2) (Fin (exampleR s)) ℝ
  | ⟨0, _⟩ => fun _ ↦ Matrix.of fun i _ ↦ if i.val = 0 then 1 else 0
  | ⟨1, _⟩ => fun _ ↦ Matrix.of fun i r ↦ if i.val = r.val then 1 else 0

/-- Evaluation of `kruskalTensor (exampleBStarFac 0)` as $e_0 \otimes e_0$. -/
theorem kruskalTensor_exampleBStarFac_zero (idx : Fin 2 → Fin 2) :
    kruskalTensor (exampleBStarFac ⟨0, by norm_num⟩) idx =
      if idx 0 = 0 ∧ idx 1 = 0 then 1 else 0 := by
  simp only [kruskalTensor_apply, Fin.prod_univ_two, exampleBStarFac]
  simp only [Matrix.of_apply]
  have hsum :
      (∑ r : Fin (exampleR ⟨0, by norm_num⟩),
        (if (idx 0).val = 0 then (1 : ℝ) else 0) *
        (if (idx 1).val = 0 then (1 : ℝ) else 0)) =
      (if (idx 0).val = 0 then (1 : ℝ) else 0) *
        (if (idx 1).val = 0 then (1 : ℝ) else 0) := by
    have hr : exampleR ⟨0, by norm_num⟩ = 1 := rfl
    have hcard : (Finset.univ : Finset (Fin (exampleR ⟨0, by norm_num⟩))).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fin, hr]
    rw [Finset.sum_const, hcard, one_smul]
  rw [hsum]
  obtain ⟨i₀, hi₀⟩ := idx 0
  obtain ⟨i₁, hi₁⟩ := idx 1
  interval_cases i₀ <;> interval_cases i₁ <;> norm_num

/-- Exact recovery `kruskalTensor (exampleBStarFac 1) = exampleB0`. -/
theorem kruskalTensor_exampleBStarFac_one :
    kruskalTensor (exampleBStarFac ⟨1, by norm_num⟩) = exampleB0 := by
  ext idx
  simp only [kruskalTensor_apply, Fin.prod_univ_two, exampleBStarFac, exampleB0]
  simp only [Matrix.of_apply]
  have hsum :
      (∑ r : Fin (exampleR ⟨1, by norm_num⟩),
        (if (idx 0).val = r.val then (1 : ℝ) else 0) *
        (if (idx 1).val = r.val then (1 : ℝ) else 0)) =
      (if (idx 0).val = 0 then (1 : ℝ) else 0) * (if (idx 1).val = 0 then (1 : ℝ) else 0) +
      (if (idx 0).val = 1 then (1 : ℝ) else 0) * (if (idx 1).val = 1 then (1 : ℝ) else 0) := by
    change (∑ r : Fin 2, _) = _
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  rw [hsum]
  obtain ⟨i₀, hi₀⟩ := idx 0
  obtain ⟨i₁, hi₁⟩ := idx 1
  interval_cases i₀ <;> interval_cases i₁ <;> norm_num

/-- Cyclic standard-basis covariate tensors $\mathcal{X}_{k, i}$ cycling through the $4$ entries of
$\mathbb{R}^{2 \times 2}$ so that $\Sigma_k = \frac{1}{4} I_4$ for every $k$. -/
def exampleX (k : ℕ) (i : Fin (2 * (4 * (k + 1)))) : (Fin 2 → Fin 2) → ℝ :=
  fun idx ↦ if 2 * (idx 0).val + (idx 1).val = i.val % 4 then 1 else 0

/-- Compact convex parameter space $\mathbb{B} = \overline{B}(0, 2)$ in
$\mathbb{R}^{\mathrm{Fin}\,2 \to \mathrm{Fin}\,2}$. -/
def exampleBSpace : Set ((Fin 2 → Fin 2) → ℝ) :=
  Metric.closedBall 0 2

/-- Computable constructor for the $2$-fold cross-validated CP tensor regression setup with
$D = 2$, $p = (2, 2)$, $S = 2$, $R = (1, 2)$, $J = 2$, and $n_0(k) = 4(k + 1)$. -/
@[reducible] def mkExampleTRMASetup (fam : CanonicalExpFamily) : AsymptoticTRMASetup where
  fam := fam
  D := 2
  p := fun _ ↦ 2
  hp := fun _ ↦ by norm_num
  S := 2
  hS := by norm_num
  R := exampleR
  J := 2
  hJ := by norm_num
  n0 := fun k ↦ 4 * (k + 1)
  hn0 := fun _ ↦ by positivity
  hn0_tendsto := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun k hk ↦ ?_⟩
    omega
  B0 := exampleB0
  BSpace := exampleBSpace
  hBSpace_compact := isCompact_closedBall 0 2
  hBSpace_convex := convex_closedBall 0 2
  X := exampleX

private def fin2PairEquiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun idx := (idx 0, idx 1)
  invFun p := ![p.1, p.2]
  left_inv idx := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

/-- Explicit expansion of a sum over `Fin 2 → Fin 2` into its four entries. -/
lemma sum_fin2_fin2 (f : (Fin 2 → Fin 2) → ℝ) :
    (∑ idx : Fin 2 → Fin 2, f idx) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [Fintype.sum_equiv fin2PairEquiv f (fun p ↦ f ![p.1, p.2]) (fun idx ↦ by
    congr 1; ext i; fin_cases i <;> rfl)]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]

/-- Each cyclic standard-basis covariate tensor $\mathcal{X}_{k, i}$ has unit Frobenius norm. -/
lemma exampleX_norm_one (k : ℕ)
    (i : Fin ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k)) :
    ‖vecEuclideanEquiv (mkExampleTRMASetup gaussianCanonicalExpFamily).p (exampleX k i)‖ = 1 := by
  have hsq :
      ‖vecEuclideanEquiv (mkExampleTRMASetup gaussianCanonicalExpFamily).p
        (exampleX k i)‖ ^ 2 = 1 := by
    rw [norm_vecEuclideanEquiv_eq_frobeniusNorm, Matrix.sq_frobeniusNorm,
      Matrix.frobeniusInner_def]
    have hidx : ∀ idx : Fin 2 → Fin 2,
        exampleX k i idx * exampleX k i idx =
        if 2 * (idx 0).val + (idx 1).val = i.val % 4 then 1 else 0 := by
      intro idx
      dsimp [exampleX]
      split_ifs <;> norm_num
    simp_rw [hidx]
    have hsum :
        (∑ idx : Fin 2 → Fin 2,
          if 2 * (idx 0).val + (idx 1).val = i.val % 4 then (1 : ℝ) else 0) = 1 := by
      have hmod : i.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
      rw [sum_fin2_fin2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
      interval_cases (i.val % 4) <;> norm_num
    exact hsum
  nlinarith [norm_nonneg
    (vecEuclideanEquiv (mkExampleTRMASetup gaussianCanonicalExpFamily).p (exampleX k i))]

private lemma sampleGramMatrix_exampleTRMASetup (k : ℕ) :
    sampleGramMatrix (mkExampleTRMASetup gaussianCanonicalExpFamily) k = (1 / 4 : ℝ) • 1 := by
  ext idx₁ idx₂
  rw [sampleGramMatrix_def]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Matrix.one_apply, smul_eq_mul]
  have hn :
      ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k : ℝ) = 8 * ((k : ℝ) + 1) := by
    change ((2 * (4 * (k + 1)) : ℕ) : ℝ) = 8 * ((k : ℝ) + 1)
    push_cast
    ring
  rw [hn]
  by_cases heq : idx₁ = idx₂
  · subst heq
    simp only [↓reduceIte, mul_one]
    have hterm : ∀ i : Fin ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k),
        exampleX k i idx₁ * exampleX k i idx₁ =
        if i.val % 4 = 2 * (idx₁ 0).val + (idx₁ 1).val then 1 else 0 := by
      intro i
      dsimp [exampleX]
      split_ifs with h1 h2 h3
      · norm_num
      · exact absurd h1.symm h2
      · exact absurd h3.symm h1
      · norm_num
    simp_rw [hterm]
    have hcount :
        (∑ i ∈ (Finset.univ : Finset (Fin ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k))),
          if i.val % 4 = 2 * (idx₁ 0).val + (idx₁ 1).val then (1 : ℝ) else 0) =
        2 * ((k : ℝ) + 1) := by
      rw [Finset.sum_boole]
      have hcard :
          (Finset.univ.filter (fun i : Fin ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k) ↦
            i.val % 4 = 2 * (idx₁ 0).val + (idx₁ 1).val)).card = 2 * (k + 1) := by
        have h0 : (idx₁ 0).val < 2 := (idx₁ 0).isLt
        have h1 : (idx₁ 1).val < 2 := (idx₁ 1).isLt
        have hlt : 2 * (idx₁ 0).val + (idx₁ 1).val < 4 := by omega
        have hbij :
            (Finset.univ.filter (fun i : Fin ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k) ↦
              i.val % 4 = 2 * (idx₁ 0).val + (idx₁ 1).val)).card =
            (Finset.range (2 * (k + 1))).card := by
          refine Finset.card_bij
            (fun (i : Fin ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k)) _ ↦ i.val / 4)
            (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ hdiv ↦ ?_) (fun q hq ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_range]
            have hi_lt : i.val < 2 * (4 * (k + 1)) := i.isLt
            omega
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
            ext
            omega
          · simp only [Finset.mem_range] at hq
            refine ⟨⟨4 * q + (2 * (idx₁ 0).val + (idx₁ 1).val), by
              change 4 * q + (2 * (idx₁ 0).val + (idx₁ 1).val) < 2 * (4 * (k + 1))
              omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            · dsimp only
              omega
        rw [hbij, Finset.card_range]
      rw [hcard]
      push_cast
      ring
    rw [hcount]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp [hk_pos.ne']
    ring
  · simp only [heq, ↓reduceIte, mul_zero]
    have hzero : ∀ i : Fin ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k),
        exampleX k i idx₁ * exampleX k i idx₂ = 0 := by
      intro i
      dsimp [exampleX]
      split_ifs with h1 h2
      · exfalso
        have hcode : 2 * (idx₁ 0).val + (idx₁ 1).val = 2 * (idx₂ 0).val + (idx₂ 1).val := by
          omega
        apply heq
        ext d
        fin_cases d
        · change (idx₁ 0).val = (idx₂ 0).val
          omega
        · change (idx₁ 1).val = (idx₂ 1).val
          omega
      · simp
      · simp
      · simp
    simp_rw [hzero]
    simp

/-- Verification of Condition 3 on `mkExampleTRMASetup gaussianCanonicalExpFamily` with $c_1 = 2$
and $c_2 = 1$. -/
noncomputable def example_condition3 :
    Condition3 (mkExampleTRMASetup gaussianCanonicalExpFamily) where
  c1 := 2
  hc1 := by norm_num
  c2 := 1
  hc2 := by norm_num
  hmu_bound := by
    intro k
    have hterm : ∀ i : Fin ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k),
        ((mkExampleTRMASetup gaussianCanonicalExpFamily).fam.canonicalMean
          (Matrix.frobeniusInner (mkExampleTRMASetup gaussianCanonicalExpFamily).B0
            ((mkExampleTRMASetup gaussianCanonicalExpFamily).X k i))) ^ 2 ≤ 1 := by
      intro i
      change (gaussianCanonicalExpFamily.canonicalMean
        (Matrix.frobeniusInner exampleB0 (exampleX k i))) ^ 2 ≤ 1
      rw [canonicalMean_gaussianCanonicalExpFamily]
      have hinner : |Matrix.frobeniusInner exampleB0 (exampleX k i)| ≤ 1 := by
        rw [Matrix.frobeniusInner_def]
        have hsum : ∑ idx : Fin 2 → Fin 2, exampleB0 idx * exampleX k i idx =
            if (i.val % 4 = 0 ∨ i.val % 4 = 3) then 1 else 0 := by
          have hmod : i.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
          rw [sum_fin2_fin2]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
            exampleB0, exampleX]
          interval_cases (i.val % 4) <;> norm_num
        rw [hsum]
        split_ifs <;> norm_num
      nlinarith [abs_le.mp hinner]
    have hsum_le :
        (∑ i : Fin ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k),
          ((mkExampleTRMASetup gaussianCanonicalExpFamily).fam.canonicalMean
            (Matrix.frobeniusInner (mkExampleTRMASetup gaussianCanonicalExpFamily).B0
              ((mkExampleTRMASetup gaussianCanonicalExpFamily).X k i))) ^ 2) ≤
        ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k : ℝ) := by
      calc (∑ i : Fin ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k), _)
          ≤ ∑ _ : Fin ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k : ℝ) := by simp
    have hn_pos : (0 : ℝ) < (mkExampleTRMASetup gaussianCanonicalExpFamily).n k :=
      Nat.cast_pos.mpr ((mkExampleTRMASetup gaussianCanonicalExpFamily).n_pos k)
    calc (((mkExampleTRMASetup gaussianCanonicalExpFamily).n k : ℝ))⁻¹ * _
        ≤ (((mkExampleTRMASetup gaussianCanonicalExpFamily).n k : ℝ))⁻¹ *
            ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'
      _ ≤ 2 := by norm_num
  hX_bound := fun k i ↦ (exampleX_norm_one k i).le

/-- Verification of Condition 4 on `mkExampleTRMASetup gaussianCanonicalExpFamily` with
$c_{\min} = c_{\max} = 1 / 4$ and $K_4 = 0$. -/
noncomputable def example_condition4 :
    Condition4 (mkExampleTRMASetup gaussianCanonicalExpFamily) where
  c_min := 1 / 4
  hc_min := by norm_num
  c_max := 1 / 4
  hc_max := by norm_num
  K4 := 0
  heig_min := by
    intro k _
    have hdiag :
        sampleGramMatrix (mkExampleTRMASetup gaussianCanonicalExpFamily) k =
        Matrix.diagonal (fun _ ↦ (1 / 4 : ℝ)) := by
      rw [sampleGramMatrix_exampleTRMASetup]
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    simp_rw [hdiag]
    exact Matrix.le_eigenvalues₀_last_diagonal fun _ ↦ le_rfl
  heig_max := by
    intro k _
    have hdiag :
        sampleGramMatrix (mkExampleTRMASetup gaussianCanonicalExpFamily) k =
        Matrix.diagonal (fun _ ↦ (1 / 4 : ℝ)) := by
      rw [sampleGramMatrix_exampleTRMASetup]
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    simp_rw [hdiag]
    exact Matrix.eigenvalues₀_zero_diagonal_le fun _ ↦ le_rfl

/-- Verification of Condition 5 on `mkExampleTRMASetup gaussianCanonicalExpFamily` with $c_3 = 2$
and $c_4 = 1$. -/
noncomputable def example_condition5 :
    Condition5 (mkExampleTRMASetup gaussianCanonicalExpFamily) where
  c3 := 2
  hc3 := by norm_num
  c4 := 1
  hc4 := by norm_num
  hparam := fun _ _ _ _ ↦ Set.mem_univ _
  hb1_le := by
    intro B hB k i
    change |gaussianCanonicalExpFamily.canonicalMean
      (Matrix.frobeniusInner B (exampleX k i))| ≤ 2
    rw [canonicalMean_gaussianCanonicalExpFamily]
    have hmem : dist B 0 ≤ 2 := Metric.mem_closedBall.mp hB
    rw [dist_zero_right] at hmem
    have hsup : ∀ idx : Fin 2 → Fin 2, |B idx| ≤ 2 := fun idx ↦ by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm B idx).trans hmem
    rw [Matrix.frobeniusInner_def]
    have hmod : i.val % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [sum_fin2_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, exampleX]
    interval_cases (i.val % 4)
    · simpa using hsup ![0, 0]
    · simpa using hsup ![0, 1]
    · simpa using hsup ![1, 0]
    · simpa using hsup ![1, 1]
  hb2_le := by
    intro B _ k i
    change iteratedDeriv 2 gaussianCanonicalExpFamily.cumulantFn
      (Matrix.frobeniusInner B (exampleX k i)) ≤ 2
    rw [iteratedDeriv_two_gaussianCanonicalExpFamily]
    norm_num
  hb2_ge := by
    intro B _ k i
    change 1 ≤ iteratedDeriv 2 gaussianCanonicalExpFamily.cumulantFn
      (Matrix.frobeniusInner B (exampleX k i))
    rw [iteratedDeriv_two_gaussianCanonicalExpFamily]

/-- Verification of Condition 2 on `mkExampleTRMASetup gaussianCanonicalExpFamily` via
`condition2_of_bounded_factors_covariates`. -/
theorem example_condition2 : Condition2 (mkExampleTRMASetup gaussianCanonicalExpFamily) :=
  condition2_of_bounded_factors_covariates (mkExampleTRMASetup gaussianCanonicalExpFamily)
    example_condition3

private lemma mem_interior_exampleBSpace {B : (Fin 2 → Fin 2) → ℝ}
    (hB : ∀ idx : Fin 2 → Fin 2, |B idx| ≤ 1) :
    B ∈ interior exampleBSpace := by
  have hsub : Metric.ball (0 : (Fin 2 → Fin 2) → ℝ) 2 ⊆ exampleBSpace :=
    Metric.ball_subset_closedBall
  refine interior_mono hsub ?_
  rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right,
    pi_norm_lt_iff (by norm_num)]
  intro idx
  rw [Real.norm_eq_abs]
  linarith [hB idx]

/-- Verification of Condition 1 on `mkExampleTRMASetup gaussianCanonicalExpFamily` under
`P = Measure.dirac ()` with estimators equal to the quasi-true factors `exampleBStarFac`. -/
theorem example_condition1 :
    Condition1 (Measure.dirac ()) (mkExampleTRMASetup gaussianCanonicalExpFamily) exampleBStarFac
      (fun _ s _ ↦ exampleBStarFac s) (fun _ _ s _ ↦ exampleBStarFac s) where
  hB0_int := by
    refine mem_interior_exampleBSpace fun idx ↦ ?_
    dsimp [exampleB0]
    split_ifs <;> norm_num
  hBstar_int := by
    intro s
    rcases s with ⟨_ | _ | s, hs⟩
    · refine mem_interior_exampleBSpace fun idx ↦ ?_
      rw [kruskalTensor_exampleBStarFac_zero]
      split_ifs <;> norm_num
    · rw [kruskalTensor_exampleBStarFac_one]
      refine mem_interior_exampleBSpace fun idx ↦ ?_
      dsimp [exampleB0]
      split_ifs <;> norm_num
    · dsimp only [mkExampleTRMASetup] at hs; omega
  hfull_op := fun _ ↦
    isBigOInProbability_of_le_const (C := 1) fun _ _ ↦ by simp
  hcv_op := fun _ _ ↦
    isBigOInProbability_of_le_const (C := 1) fun _ _ ↦ by simp

/-- Verification of Condition 7 on `mkExampleTRMASetup gaussianCanonicalExpFamily` with $s_0 = 1$,
$c_0 = 1$, and $K_7 = 0$: the $1 \times 1$ underfitted Gram matrix $\Delta_j \Delta_j^\top$ equals
$[[1]]$ with eigenvalue $1 \ge 1$. -/
noncomputable def example_condition7 :
    Condition7 (Measure.dirac ()) (mkExampleTRMASetup gaussianCanonicalExpFamily) 1
      (by norm_num) (by norm_num)
      (fun _ _ s _ ↦ kruskalTensor (exampleBStarFac s)) := by
  refine ⟨1, by norm_num, 0, fun k _ j ↦ Filter.Eventually.of_forall fun _ ↦ ?_⟩
  have hgram :
      underfittedContrastMatrix 1 (by norm_num) (fun s ↦ kruskalTensor (exampleBStarFac s)) *
      (underfittedContrastMatrix 1 (by norm_num)
        (fun s ↦ kruskalTensor (exampleBStarFac s)))ᵀ =
      Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
    ext r₁ r₂
    fin_cases r₁; fin_cases r₂
    rw [underfittedContrastMatrix_def]
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte]
    rw [sum_fin2_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      kruskalTensor_exampleBStarFac_zero, kruskalTensor_exampleBStarFac_one, exampleB0]
    norm_num
  simp_rw [hgram]
  exact Matrix.le_eigenvalues₀_last_diagonal fun _ ↦ le_rfl

/-- Oracle-free observations $y_{k, i} = \langle \mathcal{B}_0, \mathcal{X}_{k, i} \rangle$ on
`Ω = Unit`. -/
def exampleY (k : ℕ) (i : Fin ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k)) (_ : Unit) :
    ℝ :=
  Matrix.frobeniusInner exampleB0 (exampleX k i)

/-- Optimal simplex weight vector $\widehat{\mathbf{w}}_k = (0, 1)^\top$ placing full weight on
the correctly specified rank-$2$ model $s = 1$. -/
noncomputable def exampleWHat (_ : ℕ) (_ : Unit) : WeightSimplex 2 :=
  Convexity.StdSimplex.single ⟨1, by norm_num⟩

private lemma exampleWHat_isMin (k : ℕ) (w : WeightSimplex 2) :
    cvCriterion (mkExampleTRMASetup gaussianCanonicalExpFamily).fam 2
      ((mkExampleTRMASetup gaussianCanonicalExpFamily).n0 k)
      ((mkExampleTRMASetup gaussianCanonicalExpFamily).X k)
      (fun i ↦ exampleY k i ()) (fun _ s ↦ kruskalTensor (exampleBStarFac s))
      (exampleWHat k ()) ≤
    cvCriterion (mkExampleTRMASetup gaussianCanonicalExpFamily).fam 2
      ((mkExampleTRMASetup gaussianCanonicalExpFamily).n0 k)
      ((mkExampleTRMASetup gaussianCanonicalExpFamily).X k)
      (fun i ↦ exampleY k i ()) (fun _ s ↦ kruskalTensor (exampleBStarFac s)) w := by
  rw [← sub_nonneg]
  rw [cvCriterion_def, cvCriterion_def]
  dsimp only [exampleWHat]
  have hdiff :
      (2 * (1 : ℝ)⁻¹ * (∑ j : Fin 2, ∑ i : Fin (4 * (k + 1)),
        gaussianCanonicalExpFamily.cumulantFn
          (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ kruskalTensor (exampleBStarFac s)) w)
            (exampleX k (foldIdx 2 (4 * (k + 1)) j i)))) -
       2 * (1 : ℝ)⁻¹ * (∑ j : Fin 2, ∑ i : Fin (4 * (k + 1)),
        exampleY k (foldIdx 2 (4 * (k + 1)) j i) () *
          Matrix.frobeniusInner (modelAvgTensor (fun s ↦ kruskalTensor (exampleBStarFac s)) w)
            (exampleX k (foldIdx 2 (4 * (k + 1)) j i)))) -
      (2 * (1 : ℝ)⁻¹ * (∑ j : Fin 2, ∑ i : Fin (4 * (k + 1)),
        gaussianCanonicalExpFamily.cumulantFn
          (Matrix.frobeniusInner
            (modelAvgTensor (fun s ↦ kruskalTensor (exampleBStarFac s))
              (Convexity.StdSimplex.single ⟨1, by norm_num⟩))
            (exampleX k (foldIdx 2 (4 * (k + 1)) j i)))) -
       2 * (1 : ℝ)⁻¹ * (∑ j : Fin 2, ∑ i : Fin (4 * (k + 1)),
        exampleY k (foldIdx 2 (4 * (k + 1)) j i) () *
          Matrix.frobeniusInner
            (modelAvgTensor (fun s ↦ kruskalTensor (exampleBStarFac s))
              (Convexity.StdSimplex.single ⟨1, by norm_num⟩))
            (exampleX k (foldIdx 2 (4 * (k + 1)) j i)))) =
      ∑ j : Fin 2, ∑ i : Fin (4 * (k + 1)),
        (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ kruskalTensor (exampleBStarFac s)) w)
          (exampleX k (foldIdx 2 (4 * (k + 1)) j i)) -
         exampleY k (foldIdx 2 (4 * (k + 1)) j i) ()) ^ 2 := by
    simp only [modelAvgTensor_single, kruskalTensor_exampleBStarFac_one,
      cumulantFn_gaussianCanonicalExpFamily, inv_one, mul_one]
    have hsplit :
        ∀ (A B C D : Fin 2 → Fin (4 * (k + 1)) → ℝ),
          (2 * (∑ j, ∑ i, A j i) - 2 * (∑ j, ∑ i, B j i)) -
          (2 * (∑ j, ∑ i, C j i) - 2 * (∑ j, ∑ i, D j i)) =
          ∑ j, ∑ i, (2 * A j i - 2 * B j i - (2 * C j i - 2 * D j i)) := by
      intro A B C D
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hsplit]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [exampleY]
    ring
  change 0 ≤
    (2 * (1 : ℝ)⁻¹ * (∑ j : Fin 2, ∑ i : Fin (4 * (k + 1)),
      gaussianCanonicalExpFamily.cumulantFn
        (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ kruskalTensor (exampleBStarFac s)) w)
          (exampleX k (foldIdx 2 (4 * (k + 1)) j i)))) -
     2 * (1 : ℝ)⁻¹ * (∑ j : Fin 2, ∑ i : Fin (4 * (k + 1)),
      exampleY k (foldIdx 2 (4 * (k + 1)) j i) () *
        Matrix.frobeniusInner (modelAvgTensor (fun s ↦ kruskalTensor (exampleBStarFac s)) w)
          (exampleX k (foldIdx 2 (4 * (k + 1)) j i)))) -
    (2 * (1 : ℝ)⁻¹ * (∑ j : Fin 2, ∑ i : Fin (4 * (k + 1)),
      gaussianCanonicalExpFamily.cumulantFn
        (Matrix.frobeniusInner
          (modelAvgTensor (fun s ↦ kruskalTensor (exampleBStarFac s))
            (Convexity.StdSimplex.single ⟨1, by norm_num⟩))
          (exampleX k (foldIdx 2 (4 * (k + 1)) j i)))) -
     2 * (1 : ℝ)⁻¹ * (∑ j : Fin 2, ∑ i : Fin (4 * (k + 1)),
      exampleY k (foldIdx 2 (4 * (k + 1)) j i) () *
        Matrix.frobeniusInner
          (modelAvgTensor (fun s ↦ kruskalTensor (exampleBStarFac s))
            (Convexity.StdSimplex.single ⟨1, by norm_num⟩))
          (exampleX k (foldIdx 2 (4 * (k + 1)) j i))))
  rw [hdiff]
  exact Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Joint inhabitation of Theorem 2 (`consistency_trma`)**: on
`mkExampleTRMASetup gaussianCanonicalExpFamily`, the cross-validated CP model-averaging estimator
achieves
$\|\mathrm{vec}(\widehat{\mathcal{B}}(\widehat{\mathbf{w}})) - \mathrm{vec}(\mathcal{B}_0)\|
= O_p(n_k^{-1/2})$. -/
theorem example_consistency_trma :
    IsBigOInProbability (fun _ : ℕ ↦ (Measure.dirac () : Measure Unit))
      (fun k ω ↦ ‖vecEuclideanEquiv (mkExampleTRMASetup gaussianCanonicalExpFamily).p
        (modelAvgTensor (fun s ↦ kruskalTensor (exampleBStarFac s)) (exampleWHat k ω)) -
        vecEuclideanEquiv (mkExampleTRMASetup gaussianCanonicalExpFamily).p
          (mkExampleTRMASetup gaussianCanonicalExpFamily).B0‖)
      (fun k ↦ ((mkExampleTRMASetup gaussianCanonicalExpFamily).n k : ℝ) ^ (-(1 / 2 : ℝ))) :=
  consistency_trma exampleY exampleWHat example_condition1 example_condition2 example_condition3
    example_condition4 example_condition5
    ⟨1, kruskalTensor_exampleBStarFac_one⟩
    (fun _ _ _ ↦ Integrable.of_finite)
    (fun k i j _ ↦ by
      simp [exampleY, canonicalMean_gaussianCanonicalExpFamily])
    (fun k i ↦ by
      have hc3 : example_condition5.c3 = 2 := by unfold example_condition5; rfl
      simp only [integral_dirac, exampleY]
      rw [hc3]
      change (Matrix.frobeniusInner exampleB0 (exampleX k i) -
        gaussianCanonicalExpFamily.canonicalMean
          (Matrix.frobeniusInner exampleB0 (exampleX k i))) ^ 2 ≤ 1 * 2
      rw [canonicalMean_gaussianCanonicalExpFamily, sub_self]
      norm_num)
    (fun k _ w ↦ exampleWHat_isMin k w)

/-- **Joint inhabitation of Theorem 3 (`underfitted_weights_tendsto_zero`)**: on
`mkExampleTRMASetup gaussianCanonicalExpFamily`, the weight assigned to the underfitted rank-$1$
model $s = 0$ converges to $0$ in probability as $k \to \infty$. -/
theorem example_underfitted_weights_tendsto_zero :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
      ∀ᶠ k : ℕ in atTop,
        (Measure.dirac () : Measure Unit).real
          {ω | η < |underfittedWeightSum 1
            (by norm_num : 1 ≤ (mkExampleTRMASetup gaussianCanonicalExpFamily).S)
            (exampleWHat k ω)|} ≤ ε :=
  underfitted_weights_tendsto_zero exampleY exampleWHat example_condition1 example_condition2
    example_condition3 example_condition4 example_condition5 1 (by norm_num) (by norm_num)
    (fun s hs ↦ by
      rcases s with ⟨_ | _ | s, hs'⟩
      · simp at hs
      · exact kruskalTensor_exampleBStarFac_one
      · dsimp only [mkExampleTRMASetup] at hs'; omega)
    example_condition7
    (fun _ _ _ ↦ Integrable.of_finite)
    (fun k i j _ ↦ by
      simp [exampleY, canonicalMean_gaussianCanonicalExpFamily])
    (fun k i ↦ by
      have hc3 : example_condition5.c3 = 2 := by unfold example_condition5; rfl
      simp only [integral_dirac, exampleY]
      rw [hc3]
      change (Matrix.frobeniusInner exampleB0 (exampleX k i) -
        gaussianCanonicalExpFamily.canonicalMean
          (Matrix.frobeniusInner exampleB0 (exampleX k i))) ^ 2 ≤ 1 * 2
      rw [canonicalMean_gaussianCanonicalExpFamily, sub_self]
      norm_num)
    (fun k _ w ↦ exampleWHat_isMin k w)

/-- Computable constructor for the misspecified rank-$1$ candidate setup ($S = 1$, $R_1 = 1$)
with the same rank-$2$ true tensor `exampleB0`. -/
@[reducible] def mkExampleMisspecifiedSetup (fam : CanonicalExpFamily) : AsymptoticTRMASetup where
  fam := fam
  D := 2
  p := fun _ ↦ 2
  hp := fun _ ↦ by norm_num
  S := 1
  hS := by norm_num
  R := fun _ ↦ 1
  J := 2
  hJ := by norm_num
  n0 := fun k ↦ 4 * (k + 1)
  hn0 := fun _ ↦ by positivity
  hn0_tendsto := (mkExampleTRMASetup fam).hn0_tendsto
  B0 := exampleB0
  BSpace := exampleBSpace
  hBSpace_compact := isCompact_closedBall 0 2
  hBSpace_convex := convex_closedBall 0 2
  X := exampleX

private noncomputable def example_condition3_misspecified :
    Condition3 (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily) where
  c1 := example_condition3.c1
  hc1 := example_condition3.hc1
  c2 := example_condition3.c2
  hc2 := example_condition3.hc2
  hmu_bound := example_condition3.hmu_bound
  hX_bound := example_condition3.hX_bound

private noncomputable def example_condition4_misspecified :
    Condition4 (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily) where
  c_min := example_condition4.c_min
  hc_min := example_condition4.hc_min
  c_max := example_condition4.c_max
  hc_max := example_condition4.hc_max
  K4 := example_condition4.K4
  heig_min := example_condition4.heig_min
  heig_max := example_condition4.heig_max

private noncomputable def example_condition5_misspecified :
    Condition5 (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily) where
  c3 := example_condition5.c3
  hc3 := example_condition5.hc3
  c4 := example_condition5.c4
  hc4 := example_condition5.hc4
  hparam := example_condition5.hparam
  hb1_le := example_condition5.hb1_le
  hb2_le := example_condition5.hb2_le
  hb2_ge := example_condition5.hb2_ge

/-- Quasi-true rank-$1$ CP factor tuple $\mathbf{B}^*_{(0)}$ for
`mkExampleMisspecifiedSetup gaussianCanonicalExpFamily`. -/
def exampleMisspecifiedBStarFac :
    ∀ s : Fin (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).S,
      (d : Fin (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).D) →
        Matrix (Fin ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).p d))
          (Fin ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).R s)) ℝ :=
  fun _ _ ↦ Matrix.of fun i _ ↦ if i.val = 0 then 1 else 0

private lemma kruskalTensor_exampleMisspecifiedBStarFac
    (s : Fin (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).S)
    (idx : Fin 2 → Fin 2) :
    kruskalTensor (exampleMisspecifiedBStarFac s) idx =
      kruskalTensor (exampleBStarFac ⟨0, by norm_num⟩) idx := by
  simp only [kruskalTensor_apply, Fin.prod_univ_two,
    exampleMisspecifiedBStarFac, exampleBStarFac]
  simp only [Matrix.of_apply, Fin.sum_univ_one]
  have hr : exampleR ⟨0, by norm_num⟩ = 1 := rfl
  have hcard : (Finset.univ : Finset (Fin (exampleR ⟨0, by norm_num⟩))).card = 1 := by
    rw [Finset.card_univ, Fintype.card_fin, hr]
  simp only [Finset.sum_const, hcard, one_smul]

private lemma weightSimplex_one_eq_single
    (w : WeightSimplex (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).S) :
    w = Convexity.StdSimplex.single
      (⟨0, by dsimp [mkExampleMisspecifiedSetup]; norm_num⟩ :
        Fin (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).S) := by
  have h0S : 0 < (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).S := by
    dsimp [mkExampleMisspecifiedSetup]; norm_num
  have htot := w.total
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at htot
  apply Convexity.StdSimplex.ext
  refine Finsupp.ext fun s ↦ ?_
  rcases s with ⟨_ | s, hs⟩
  · have h0 :
        (∑ i : Fin (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).S, w.weights i) =
        w.weights ⟨0, h0S⟩ := by
      refine Finset.sum_eq_single
        (⟨0, h0S⟩ : Fin (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).S)
        (fun b _ hb ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)
      rcases b with ⟨_ | b, hb'⟩
      · exact absurd rfl hb
      · dsimp only [mkExampleMisspecifiedSetup] at hb'; omega
    rw [h0] at htot
    simp [Convexity.StdSimplex.single]
  · dsimp only [mkExampleMisspecifiedSetup] at hs; omega

/-- Verification of Condition 6 on `mkExampleMisspecifiedSetup gaussianCanonicalExpFamily`: since
$\mathcal{B}_0$ has CP rank $2$ while the sole candidate model has rank $1$ with
$\mathcal{B}^*_{(0)} = e_0 \otimes e_0$, $\xi_{n_k} \ge n_k / 8$ and
$n_k \xi_{n_k}^{-2} \le 64 / n_k \to 0$. -/
theorem example_condition6_misspecified :
    Condition6 (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily)
      (fun s ↦ kruskalTensor (exampleMisspecifiedBStarFac s)) := by
  have h0S : 0 < (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).S := by
    dsimp [mkExampleMisspecifiedSetup]; norm_num
  have hxi_ge : ∀ k : ℕ,
      ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).n k : ℝ) / 8 ≤
        xiInf (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).fam
          ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).X k)
          (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).B0
          (fun s ↦ kruskalTensor (exampleMisspecifiedBStarFac s)) := by
    intro k
    rw [xiInf_def]
    have hne :
        (Set.range (klLossStar (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).fam
          ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).X k)
          (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).B0
          (fun s ↦ kruskalTensor (exampleMisspecifiedBStarFac s)))).Nonempty :=
      ⟨_, ⟨Convexity.StdSimplex.single ⟨0, h0S⟩, rfl⟩⟩
    refine le_csInf hne fun val ⟨w, hw⟩ ↦ ?_
    rw [← hw, klLossStar_def, weightSimplex_one_eq_single w, modelAvgTensor_single]
    have hB0_mem :
        (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).B0 ∈
        (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).BSpace :=
      interior_subset (mem_interior_exampleBSpace fun idx ↦ by
        dsimp [exampleB0]; split_ifs <;> norm_num)
    have hBs_mem :
        kruskalTensor (exampleMisspecifiedBStarFac ⟨0, h0S⟩) ∈
        (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).BSpace :=
      interior_subset (mem_interior_exampleBSpace fun idx ↦ by
        rw [kruskalTensor_exampleMisspecifiedBStarFac, kruskalTensor_exampleBStarFac_zero]
        split_ifs <;> norm_num)
    have hK4 : example_condition4_misspecified.K4 ≤ k := by
      have h0 : example_condition4_misspecified.K4 = 0 := by
        unfold example_condition4_misspecified example_condition4; rfl
      rw [h0]
      exact Nat.zero_le k
    have hsand := (klLossTensor_sandwich example_condition4_misspecified
      example_condition5_misspecified hB0_mem hBs_mem hK4).1
    have hdist_sq :
        ‖vecEuclideanEquiv (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).p
          (kruskalTensor (exampleMisspecifiedBStarFac ⟨0, h0S⟩)) -
        vecEuclideanEquiv (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).p
          (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).B0‖ ^ 2 = 1 := by
      rw [← map_sub, norm_vecEuclideanEquiv_eq_frobeniusNorm, Matrix.sq_frobeniusNorm,
        Matrix.frobeniusInner_def, sum_fin2_fin2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply,
        kruskalTensor_exampleMisspecifiedBStarFac, kruskalTensor_exampleBStarFac_zero, exampleB0]
      norm_num
    have hc4 : example_condition5_misspecified.c4 = 1 := by
      unfold example_condition5_misspecified example_condition5; rfl
    have hcmin : example_condition4_misspecified.c_min = 1 / 4 := by
      unfold example_condition4_misspecified example_condition4; rfl
    rw [hdist_sq, hc4, hcmin] at hsand
    change (1 : ℝ)⁻¹ * 1 * (1 / 4) *
        ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).n k : ℝ) * 1 ≤ _ at hsand
    linarith [hsand]
  have hpos_ev : ∀ᶠ k : ℕ in atTop,
      0 < xiInf (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).fam
        ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).X k)
        (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).B0
        (fun s ↦ kruskalTensor (exampleMisspecifiedBStarFac s)) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hn_pos : (0 : ℝ) < (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).n k :=
      Nat.cast_pos.mpr ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).n_pos k)
    linarith [hxi_ge k]
  refine ⟨hpos_ev, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (64 / ε)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).n k :=
    Nat.cast_pos.mpr ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).n_pos k)
  have hxi_pos :
      0 < xiInf (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).fam
        ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).X k)
        (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).B0
        (fun s ↦ kruskalTensor (exampleMisspecifiedBStarFac s)) := by
    linarith [hxi_ge k]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hxi_sq :
      (((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).n k : ℝ) / 8) ^ 2 ≤
      (xiInf (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).fam
        ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).X k)
        (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).B0
        (fun s ↦ kruskalTensor (exampleMisspecifiedBStarFac s))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hxi_ge k) 2
  have hquot :
      ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).n k : ℝ) *
        (xiInf (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).fam
          ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).X k)
          (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).B0
          (fun s ↦ kruskalTensor (exampleMisspecifiedBStarFac s)))⁻¹ ^ 2 ≤
      64 / ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).n k : ℝ) := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith [hxi_sq]
  have hn_ge :
      (64 / ε) < ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).n k : ℝ) := by
    have hk_cast : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hn_val :
        ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).n k : ℝ) =
        8 * ((k : ℝ) + 1) := by
      change ((2 * (4 * (k + 1)) : ℕ) : ℝ) = 8 * ((k : ℝ) + 1)
      push_cast; ring
    linarith [hK, hk_cast, hn_val]
  have h64 : 64 / ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).n k : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    rw [div_lt_iff₀ hε] at hn_ge
    linarith
  linarith [hquot, h64]

/-- **Joint inhabitation of Theorem 1 (`asymptoticOptimality_trma`)**: on the misspecified
rank-$1$ tensor regression setup `mkExampleMisspecifiedSetup gaussianCanonicalExpFamily`, the
cross-validated CP model-averaging estimator achieves asymptotic optimality
$\mathrm{KL}(\widehat{\mathbf{w}}) / \inf_{\mathbf{w} \in \mathcal{W}} \mathrm{KL}(\mathbf{w})
\xrightarrow{p} 1$. -/
theorem example_asymptoticOptimality_trma :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
      ∀ᶠ k : ℕ in atTop,
        (Measure.dirac () : Measure Unit).real
          {_ω | η < |klLoss (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).fam
              ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).X k)
              (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).B0
              (fun s ↦ kruskalTensor (exampleMisspecifiedBStarFac s))
              (Convexity.StdSimplex.single
                ⟨0, by dsimp [mkExampleMisspecifiedSetup]; norm_num⟩) /
            sInf (Set.range (klLoss (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).fam
              ((mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).X k)
              (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).B0
              (fun s ↦ kruskalTensor (exampleMisspecifiedBStarFac s)))) - 1|} ≤ ε := by
  have h0S : 0 < (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily).S := by
    dsimp [mkExampleMisspecifiedSetup]; norm_num
  have hc1_mis : Condition1 (Measure.dirac ())
      (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily)
      exampleMisspecifiedBStarFac (fun _ s _ ↦ exampleMisspecifiedBStarFac s)
      (fun _ _ s _ ↦ exampleMisspecifiedBStarFac s) :=
    { hB0_int := mem_interior_exampleBSpace fun idx ↦ by dsimp [exampleB0]; split_ifs <;> norm_num
      hBstar_int := fun _ ↦ mem_interior_exampleBSpace fun idx ↦ by
        rw [kruskalTensor_exampleMisspecifiedBStarFac, kruskalTensor_exampleBStarFac_zero]
        split_ifs <;> norm_num
      hfull_op := fun _ ↦ isBigOInProbability_of_le_const (C := 1) fun _ _ ↦ by simp
      hcv_op := fun _ _ ↦ isBigOInProbability_of_le_const (C := 1) fun _ _ ↦ by simp }
  exact asymptoticOptimality_trma
    (fun k i _ ↦ Matrix.frobeniusInner exampleB0 (exampleX k i))
    (fun _ _ ↦ Convexity.StdSimplex.single ⟨0, h0S⟩)
    hc1_mis
    (condition2_of_bounded_factors_covariates
      (mkExampleMisspecifiedSetup gaussianCanonicalExpFamily)
      example_condition3_misspecified)
    example_condition3_misspecified example_condition4_misspecified
    example_condition5_misspecified example_condition6_misspecified
    (fun _ _ _ ↦ Integrable.of_finite)
    (fun k i j _ ↦ by
      simp only [integral_dirac]
      change (Matrix.frobeniusInner exampleB0 (exampleX k i) -
        gaussianCanonicalExpFamily.canonicalMean
          (Matrix.frobeniusInner exampleB0 (exampleX k i))) * _ = 0
      rw [canonicalMean_gaussianCanonicalExpFamily, sub_self, zero_mul])
    (fun k i ↦ by
      have hc3 : example_condition5_misspecified.c3 = 2 := by
        unfold example_condition5_misspecified example_condition5; rfl
      simp only [integral_dirac]
      rw [hc3]
      change (Matrix.frobeniusInner exampleB0 (exampleX k i) -
        gaussianCanonicalExpFamily.canonicalMean
          (Matrix.frobeniusInner exampleB0 (exampleX k i))) ^ 2 ≤ 1 * 2
      rw [canonicalMean_gaussianCanonicalExpFamily, sub_self]
      norm_num)
    (fun k _ w ↦ by rw [weightSimplex_one_eq_single w])

end ConcreteTensorWitness

end Papers.arxiv_2311_13412
