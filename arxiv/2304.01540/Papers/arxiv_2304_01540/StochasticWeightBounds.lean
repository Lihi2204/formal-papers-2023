module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, S. K. Shoyimardonov, R.
   Varro, "Gonosomal algebras and associated discrete-time dynamical systems", arXiv:2304.01540,
   https://arxiv.org/abs/2304.01540v1, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_01540.EvolutionOperator

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stochastic Gonosomal Weight Monotonicity, Extinction Limits, and Marginal Bounds

Formalization of Proposition 10 (Section 4, lines 695–793) of U. A. Rozikov,
S. K. Shoyimardonov, and R. Varro, *Gonosomal algebras and associated discrete-time dynamical
systems* (`arXiv:2304.01540v1`).

For any gonosomal stochastic algebra `A` of type `(n, ν)` and `z ∈ ℝ₊^{n+ν}`, we prove:
- `ϖ(W^[t](z)) / 4 ≤ (ϖ(z) / 4)^(2^t)` for all `t : ℕ`, monotonicity (`Antitone`) of
  `t ↦ ϖ(W^[t](z))` whenever `ϖ(z) ≤ 4`, and convergence `W^[t](z) → 0` whenever `ϖ(z) < 4`
  (in particular for every `z ∈ S^{n+ν-1}`);
- the fundamental two-step marginal recurrence
  `m^2 ϖ(W(u))^2 ≤ ϖ(W(W(u))) ≤ M ϖ(W(u))^2` via the sex-sum marginals `γ_{ij}` and `γ̃_{ij}`;
- the sharp two-sided bounds on `ϖ(W^[t](z))` starting from `t = 1`, together with the even-`t`
  and odd-`t` fourth-power upper bounds.

## Main declarations

- `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic.antitone_weight_iterate`:
  monotonicity of `t ↦ ϖ(W^[t](z))` when `ϖ(z) ≤ 4` (Proposition 10(b)).
- `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic.tendsto_gonosomalOp_zero_of_weight_lt_four`
  (`lim_{t → ∞} W^[t](z) = 0` when `ϖ(z) < 4`, Proposition 10(b)).
- `Papers.arxiv_2304_01540.GonosomalBasis.femaleMarginal`,
  `Papers.arxiv_2304_01540.GonosomalBasis.maleMarginal`,
  `Papers.arxiv_2304_01540.GonosomalBasis.minGeomMarginal`,
  `Papers.arxiv_2304_01540.GonosomalBasis.maxProdMarginal`: sex-sum marginals and extremal
  marginal constants.
- `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic.weight_gonosomalOp_gonosomalOp_bounds`,
  `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic.weight_iterate_bounds_from_step_one`,
  `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic.weight_iterate_le_of_even`,
  `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic.weight_iterate_le_of_odd`,
  `Papers.arxiv_2304_01540.GonosomalBasis.IsStochastic.weight_iterate_le_of_odd_of_mem_simplex`:
  Proposition 10(c).

## Source correspondence

- `main.tex` (`arXiv:2304.01540v1`):
  - Proposition 10 (lines 695–793): `GonosomalBasis.IsStochastic.antitone_weight_iterate`,
    `GonosomalBasis.IsStochastic.tendsto_gonosomalOp_zero_of_weight_lt_four`,
    `GonosomalBasis.IsStochastic.weight_gonosomalOp_gonosomalOp_bounds`,
    `GonosomalBasis.IsStochastic.weight_iterate_bounds_from_step_one`,
    `GonosomalBasis.IsStochastic.weight_iterate_le_of_even`,
    `GonosomalBasis.IsStochastic.weight_iterate_le_of_odd`,
    `GonosomalBasis.IsStochastic.weight_iterate_le_of_odd_of_mem_simplex`

## Formalization Notes

In Proposition 10(c) (`main.tex` lines 709 and 716):
1. The recurrence `m^2 ϖ(z^{(t-1)})^2 ≤ ϖ(z^{(t)}) ≤ M ϖ(z^{(t-1)})^2` established in lines
   747–780 holds for `t ≥ 2` (using `z^{(t-2)}`), so induction starts at `t = 1` (`ϖ(W(z))`), giving
   exponents `2^{t-1} - 1` and `2^{t-1}` on `ϖ(W(z))` for `t ≥ 1` rather than `2^t - 1` and `2^t`
   on `ϖ(z)`. Counterexamples on interior stochastic type-`(1, 1)` algebras on `S^{1, 1}` are
   proved in `Papers/arxiv_2304_01540/Counterexamples.lean` and documented in
   `README.md#formalization-notes`.
2. For odd `t`, substituting `ϖ(z^{(1)}) ≤ (1/4) ϖ(z)^2` (line 792) into line 789 gives the factor
   `((1/4) ϖ(z)^2)^{4^{⌊t/2⌋}}` rather than `((1/4) ϖ(z))^{4^{⌊t/2⌋}}`; the two agree on the
   simplex `S^{n+ν-1}` where `ϖ(z) = 1`. Both the general `ℝ₊^{n+ν}` form and the simplex form are
   proved below.
-/

@[expose] public section

namespace Papers.arxiv_2304_01540

namespace GonosomalBasis

section Marginals

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A] {n ν : ℕ}
  (B : GonosomalBasis ℝ A n ν)

/-- Female marginal inheritance sum `γ_{ij} = ∑ k, γ_{ijk}`. -/
noncomputable def femaleMarginal (i : Fin n) (j : Fin ν) : ℝ :=
  ∑ k : Fin n, B.femaleConst i j k

theorem femaleMarginal_def (i : Fin n) (j : Fin ν) :
    B.femaleMarginal i j = ∑ k : Fin n, B.femaleConst i j k := rfl

/-- Male marginal inheritance sum `γ̃_{pq} = ∑ r, γ̃_{pqr}`. -/
noncomputable def maleMarginal (p : Fin n) (q : Fin ν) : ℝ :=
  ∑ r : Fin ν, B.maleConst p q r

theorem maleMarginal_def (p : Fin n) (q : Fin ν) :
    B.maleMarginal p q = ∑ r : Fin ν, B.maleConst p q r := rfl

theorem femaleMarginal_add_maleMarginal (i : Fin n) (j : Fin ν) :
    B.femaleMarginal i j + B.maleMarginal i j = 1 :=
  B.sum_femaleConst_add_sum_maleConst i j

/-- Minimum geometric mean `min_{i, j} √(γ_{ij} γ̃_{ij})` over all parental type pairs `(i, j)`. -/
noncomputable def minGeomMarginal : ℝ :=
  Finset.univ.inf' B.prodUnivNonempty fun ij ↦
    Real.sqrt (B.femaleMarginal ij.1 ij.2 * B.maleMarginal ij.1 ij.2)

theorem minGeomMarginal_def :
    B.minGeomMarginal = Finset.univ.inf' B.prodUnivNonempty fun ij ↦
      Real.sqrt (B.femaleMarginal ij.1 ij.2 * B.maleMarginal ij.1 ij.2) := rfl

/-- Maximum cross-sex marginal product `max_{i, j, p, q} (γ_{ij} γ̃_{pq})`. -/
noncomputable def maxProdMarginal : ℝ :=
  Finset.univ.sup' B.prod4UnivNonempty fun ijpq ↦
    B.femaleMarginal ijpq.1.1 ijpq.1.2 * B.maleMarginal ijpq.2.1 ijpq.2.2

theorem maxProdMarginal_def :
    B.maxProdMarginal = Finset.univ.sup' B.prod4UnivNonempty fun ijpq ↦
      B.femaleMarginal ijpq.1.1 ijpq.1.2 * B.maleMarginal ijpq.2.1 ijpq.2.2 := rfl

theorem minGeomMarginal_nonneg : 0 ≤ B.minGeomMarginal := by
  rw [minGeomMarginal]
  exact (Finset.le_inf'_iff _ _).mpr fun _ _ ↦ Real.sqrt_nonneg _

theorem minGeomMarginal_le (i : Fin n) (j : Fin ν) :
    B.minGeomMarginal ≤ Real.sqrt (B.femaleMarginal i j * B.maleMarginal i j) := by
  rw [minGeomMarginal]
  exact Finset.inf'_le (f := fun ij : Fin n × Fin ν ↦
    Real.sqrt (B.femaleMarginal ij.1 ij.2 * B.maleMarginal ij.1 ij.2)) (Finset.mem_univ (i, j))

theorem le_maxProdMarginal (i : Fin n) (j : Fin ν) (p : Fin n) (q : Fin ν) :
    B.femaleMarginal i j * B.maleMarginal p q ≤ B.maxProdMarginal := by
  rw [maxProdMarginal]
  exact Finset.le_sup' (f := fun ijpq : (Fin n × Fin ν) × (Fin n × Fin ν) ↦
    B.femaleMarginal ijpq.1.1 ijpq.1.2 * B.maleMarginal ijpq.2.1 ijpq.2.2)
    (Finset.mem_univ ((i, j), (p, q)))

theorem IsStochastic.maxProdMarginal_nonneg {B : GonosomalBasis ℝ A n ν} (hB : B.IsStochastic) :
    0 ≤ B.maxProdMarginal := by
  let i₀ : Fin n := ⟨0, B.hn⟩
  let p₀ : Fin ν := ⟨0, B.hν⟩
  exact le_trans
    (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hB.1 i₀ p₀ k)
      (Finset.sum_nonneg fun r _ ↦ hB.2 i₀ p₀ r))
    (B.le_maxProdMarginal i₀ p₀ i₀ p₀)

end Marginals

section IteratedBounds

variable {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] {n ν : ℕ} {B : GonosomalBasis ℝ A n ν}

theorem IsStochastic.iterate_mem_nonnegCone (hB : B.IsStochastic) {z : A} (hz : z ∈ B.nonnegCone)
    (t : ℕ) : (gonosomalOp (K := ℝ))^[t] z ∈ B.nonnegCone :=
  ((B.mapsTo_nonnegCone_gonosomalOp_iff.mpr hB).iterate t) hz

/-- For any `z ∈ ℝ₊^{n+ν}` and `t : ℕ`, `ϖ(W^[t](z)) / 4 ≤ (ϖ(z) / 4)^(2^t)`. -/
theorem IsStochastic.weight_iterate_div_four_le (hB : B.IsStochastic) {z : A}
    (hz : z ∈ B.nonnegCone) (t : ℕ) :
    B.weight ((gonosomalOp (K := ℝ))^[t] z) / 4 ≤ (B.weight z / 4) ^ (2 ^ t) := by
  induction t generalizing z with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have hstep := ih (B.mapsTo_nonnegCone_gonosomalOp_iff.mpr hB hz)
    have h1 : B.weight (gonosomalOp (K := ℝ) z) / 4 ≤ (B.weight z / 4) ^ 2 := by
      have := B.four_mul_weight_gonosomalOp_le_sq z
      linarith
    have hnn : 0 ≤ B.weight (gonosomalOp (K := ℝ) z) / 4 :=
      div_nonneg (B.weight_nonneg (B.mapsTo_nonnegCone_gonosomalOp_iff.mpr hB hz)) (by norm_num)
    calc B.weight ((gonosomalOp (K := ℝ))^[t] (gonosomalOp (K := ℝ) z)) / 4
        ≤ (B.weight (gonosomalOp (K := ℝ) z) / 4) ^ (2 ^ t) := hstep
      _ ≤ ((B.weight z / 4) ^ 2) ^ (2 ^ t) := pow_le_pow_left₀ hnn h1 _
      _ = (B.weight z / 4) ^ (2 ^ (t + 1)) := by rw [← pow_mul, pow_succ']

/-- If `z ∈ ℝ₊^{n+ν}` satisfies `ϖ(z) ≤ 4`, the sequence `t ↦ ϖ(W^[t](z))` is decreasing
(`Antitone`). -/
theorem IsStochastic.antitone_weight_iterate (hB : B.IsStochastic) {z : A}
    (hz : z ∈ B.nonnegCone) (hw : B.weight z ≤ 4) :
    Antitone (fun t : ℕ ↦ B.weight ((gonosomalOp (K := ℝ))^[t] z)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have hle4 : B.weight ((gonosomalOp (K := ℝ))^[t] z) ≤ 4 := by
    have hdiv := hB.weight_iterate_div_four_le hz t
    have hpow : (B.weight z / 4) ^ (2 ^ t) ≤ 1 :=
      pow_le_one₀ (div_nonneg (B.weight_nonneg hz) (by norm_num)) (by linarith)
    linarith
  have hnn : 0 ≤ B.weight ((gonosomalOp (K := ℝ))^[t] z) :=
    B.weight_nonneg (hB.iterate_mem_nonnegCone hz t)
  rw [Function.iterate_succ_apply']
  have hsq := B.four_mul_weight_gonosomalOp_le_sq ((gonosomalOp (K := ℝ))^[t] z)
  nlinarith

private lemma tendsto_finset_sum_zero {M ι : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℕ → M}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Whenever `z ∈ ℝ₊^{n+ν}` satisfies `ϖ(z) < 4` (in particular for every `z ∈ S^{n+ν-1}`),
`lim_{t → ∞} W^[t](z) = 0` in any topological vector space structure on `A`. -/
theorem IsStochastic.tendsto_gonosomalOp_zero_of_weight_lt_four
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A]
    (hB : B.IsStochastic) {z : A} (hz : z ∈ B.nonnegCone) (hw : B.weight z < 4) :
    Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] z) Filter.atTop (nhds 0) := by
  have hwt : Filter.Tendsto (fun t ↦ B.weight ((gonosomalOp (K := ℝ))^[t] z))
      Filter.atTop (nhds 0) := by
    have hbound : ∀ t : ℕ,
        B.weight ((gonosomalOp (K := ℝ))^[t] z) ≤ 4 * (B.weight z / 4) ^ (2 ^ t) := fun t ↦ by
      linarith [hB.weight_iterate_div_four_le hz t]
    refine squeeze_zero (fun t ↦ B.weight_nonneg (hB.iterate_mem_nonnegCone hz t)) hbound ?_
    have hr : B.weight z / 4 < 1 := by linarith
    have hr0 : 0 ≤ B.weight z / 4 := div_nonneg (B.weight_nonneg hz) (by norm_num)
    have hpow : Filter.Tendsto (fun t : ℕ ↦ (B.weight z / 4) ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr
    have h2t : Filter.Tendsto (fun t : ℕ ↦ 2 ^ t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id
    simpa using (hpow.comp h2t).const_mul 4
  have hfc : ∀ i : Fin n, Filter.Tendsto
      (fun t ↦ B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z) i) Filter.atTop (nhds 0) := fun i ↦ by
    refine squeeze_zero (fun t ↦ (hB.iterate_mem_nonnegCone hz t).1 i) (fun t ↦ ?_) hwt
    have hzt := hB.iterate_mem_nonnegCone hz t
    calc B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z) i
        ≤ ∑ j : Fin n, B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z) j :=
          Finset.single_le_sum (fun j _ ↦ hzt.1 j) (Finset.mem_univ i)
      _ = B.femaleWeight ((gonosomalOp (K := ℝ))^[t] z) := (B.femaleWeight_apply _).symm
      _ ≤ B.weight ((gonosomalOp (K := ℝ))^[t] z) := by
          rw [B.weight_eq_add]
          linarith [B.maleWeight_nonneg hzt]
  have hmc : ∀ p : Fin ν, Filter.Tendsto
      (fun t ↦ B.maleCoord ((gonosomalOp (K := ℝ))^[t] z) p) Filter.atTop (nhds 0) := fun p ↦ by
    refine squeeze_zero (fun t ↦ (hB.iterate_mem_nonnegCone hz t).2 p) (fun t ↦ ?_) hwt
    have hzt := hB.iterate_mem_nonnegCone hz t
    calc B.maleCoord ((gonosomalOp (K := ℝ))^[t] z) p
        ≤ ∑ q : Fin ν, B.maleCoord ((gonosomalOp (K := ℝ))^[t] z) q :=
          Finset.single_le_sum (fun q _ ↦ hzt.2 q) (Finset.mem_univ p)
      _ = B.maleWeight ((gonosomalOp (K := ℝ))^[t] z) := (B.maleWeight_apply _).symm
      _ ≤ B.weight ((gonosomalOp (K := ℝ))^[t] z) := by
          rw [B.weight_eq_add]
          linarith [B.femaleWeight_nonneg hzt]
  have heq : (fun t ↦ (gonosomalOp (K := ℝ))^[t] z) = fun t ↦
      (∑ i : Fin n, B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z) i • B.female i) +
        (∑ p : Fin ν, B.maleCoord ((gonosomalOp (K := ℝ))^[t] z) p • B.male p) :=
    funext fun t ↦ B.eq_sum_female_add_sum_male _
  rw [heq, ← add_zero (0 : A)]
  exact Filter.Tendsto.add
    (tendsto_finset_sum_zero _ fun i _ ↦ by simpa using (hfc i).smul_const (B.female i))
    (tendsto_finset_sum_zero _ fun p _ ↦ by simpa using (hmc p).smul_const (B.male p))

theorem femaleWeight_gonosomalOp (B : GonosomalBasis ℝ A n ν) (z : A) :
    B.femaleWeight (gonosomalOp (K := ℝ) z) =
      ∑ i : Fin n, ∑ j : Fin ν, B.femaleMarginal i j * (B.femaleCoord z i * B.maleCoord z j) := by
  simp only [femaleWeight_apply, B.femaleCoord_gonosomalOp, femaleMarginal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]

theorem maleWeight_gonosomalOp (B : GonosomalBasis ℝ A n ν) (z : A) :
    B.maleWeight (gonosomalOp (K := ℝ) z) =
      ∑ p : Fin n, ∑ q : Fin ν, B.maleMarginal p q * (B.femaleCoord z p * B.maleCoord z q) := by
  simp only [maleWeight_apply, B.maleCoord_gonosomalOp, maleMarginal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_mul]

/-- Fundamental two-step recurrence inequality
`m^2 ϖ(W(u))^2 ≤ ϖ(W(W(u))) ≤ M ϖ(W(u))^2` for any `u ∈ ℝ₊^{n+ν}` on a stochastic gonosomal
basis. -/
theorem IsStochastic.weight_gonosomalOp_gonosomalOp_bounds (hB : B.IsStochastic) {u : A}
    (hu : u ∈ B.nonnegCone) :
    B.minGeomMarginal ^ 2 * (B.weight (gonosomalOp (K := ℝ) u)) ^ 2 ≤
        B.weight (gonosomalOp (K := ℝ) (gonosomalOp (K := ℝ) u)) ∧
      B.weight (gonosomalOp (K := ℝ) (gonosomalOp (K := ℝ) u)) ≤
        B.maxProdMarginal * (B.weight (gonosomalOp (K := ℝ) u)) ^ 2 := by
  have hfm_nn : ∀ x : Fin n × Fin ν, 0 ≤ B.femaleMarginal x.1 x.2 := fun x ↦
    Finset.sum_nonneg fun k _ ↦ hB.1 x.1 x.2 k
  have hmm_nn : ∀ x : Fin n × Fin ν, 0 ≤ B.maleMarginal x.1 x.2 := fun x ↦
    Finset.sum_nonneg fun r _ ↦ hB.2 x.1 x.2 r
  let w : Fin n × Fin ν → ℝ := fun x ↦ B.femaleCoord u x.1 * B.maleCoord u x.2
  have hw_nn : ∀ x : Fin n × Fin ν, 0 ≤ w x := fun x ↦ mul_nonneg (hu.1 x.1) (hu.2 x.2)
  have hsum_w : (∑ x : Fin n × Fin ν, w x) = B.weight (gonosomalOp (K := ℝ) u) := by
    rw [Fintype.sum_prod_type, B.weight_gonosomalOp, femaleWeight_apply, maleWeight_apply,
      Finset.sum_mul]
    dsimp only [w]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have hS1 : B.femaleWeight (gonosomalOp (K := ℝ) u) =
      ∑ x : Fin n × Fin ν, B.femaleMarginal x.1 x.2 * w x := by
    rw [B.femaleWeight_gonosomalOp, Fintype.sum_prod_type]
  have hS2 : B.maleWeight (gonosomalOp (K := ℝ) u) =
      ∑ y : Fin n × Fin ν, B.maleMarginal y.1 y.2 * w y := by
    rw [B.maleWeight_gonosomalOp, Fintype.sum_prod_type]
  rw [B.weight_gonosomalOp (gonosomalOp (K := ℝ) u), hS1, hS2]
  refine ⟨?_, ?_⟩
  · -- Lower bound via AM-GM on pairs `x, y : Fin n × Fin ν` (lines 761–779 of `main.tex`).
    let G :=
      ∑ x : Fin n × Fin ν, Real.sqrt (B.femaleMarginal x.1 x.2 * B.maleMarginal x.1 x.2) * w x
    have hG_ge : B.minGeomMarginal * B.weight (gonosomalOp (K := ℝ) u) ≤ G := by
      rw [← hsum_w, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_right (B.minGeomMarginal_le x.1 x.2) (hw_nn x)
    have h2G : 2 * G ^ 2 ≤
        2 * ((∑ x : Fin n × Fin ν, B.femaleMarginal x.1 x.2 * w x) *
          (∑ y : Fin n × Fin ν, B.maleMarginal y.1 y.2 * w y)) := by
      have hG2 : 2 * G ^ 2 = ∑ x : Fin n × Fin ν, ∑ y : Fin n × Fin ν,
          2 * (Real.sqrt (B.femaleMarginal x.1 x.2 * B.maleMarginal x.1 x.2) *
            Real.sqrt (B.femaleMarginal y.1 y.2 * B.maleMarginal y.1 y.2)) * (w x * w y) := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      have hS12_a : (∑ x : Fin n × Fin ν, B.femaleMarginal x.1 x.2 * w x) *
            (∑ y : Fin n × Fin ν, B.maleMarginal y.1 y.2 * w y) =
          ∑ x : Fin n × Fin ν, ∑ y : Fin n × Fin ν,
            (B.femaleMarginal x.1 x.2 * B.maleMarginal y.1 y.2) * (w x * w y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      have hS12_b : (∑ x : Fin n × Fin ν, B.femaleMarginal x.1 x.2 * w x) *
            (∑ y : Fin n × Fin ν, B.maleMarginal y.1 y.2 * w y) =
          ∑ x : Fin n × Fin ν, ∑ y : Fin n × Fin ν,
            (B.femaleMarginal y.1 y.2 * B.maleMarginal x.1 x.2) * (w x * w y) := by
        rw [hS12_a, Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      have h2S : 2 * ((∑ x : Fin n × Fin ν, B.femaleMarginal x.1 x.2 * w x) *
            (∑ y : Fin n × Fin ν, B.maleMarginal y.1 y.2 * w y)) =
          ∑ x : Fin n × Fin ν, ∑ y : Fin n × Fin ν,
            (B.femaleMarginal x.1 x.2 * B.maleMarginal y.1 y.2 +
              B.femaleMarginal y.1 y.2 * B.maleMarginal x.1 x.2) * (w x * w y) := by
        calc 2 * ((∑ x, B.femaleMarginal x.1 x.2 * w x) * (∑ y, B.maleMarginal y.1 y.2 * w y))
            = (∑ x, B.femaleMarginal x.1 x.2 * w x) * (∑ y, B.maleMarginal y.1 y.2 * w y) +
                (∑ x, B.femaleMarginal x.1 x.2 * w x) * (∑ y, B.maleMarginal y.1 y.2 * w y) :=
              two_mul _
          _ = (∑ x, ∑ y, (B.femaleMarginal x.1 x.2 * B.maleMarginal y.1 y.2) * (w x * w y)) +
                (∑ x, ∑ y, (B.femaleMarginal y.1 y.2 * B.maleMarginal x.1 x.2) * (w x * w y)) :=
              congrArg₂ (· + ·) hS12_a hS12_b
          _ = _ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun y _ ↦ (add_mul _ _ _).symm
      rw [hG2, h2S]
      refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hw_nn x) (hw_nn y))
      let A₁ := B.femaleMarginal x.1 x.2 * B.maleMarginal y.1 y.2
      let A₂ := B.femaleMarginal y.1 y.2 * B.maleMarginal x.1 x.2
      have hA1_nn : 0 ≤ A₁ := mul_nonneg (hfm_nn x) (hmm_nn y)
      have hA2_nn : 0 ≤ A₂ := mul_nonneg (hfm_nn y) (hmm_nn x)
      have hsqrt_eq :
          Real.sqrt (B.femaleMarginal x.1 x.2 * B.maleMarginal x.1 x.2) *
            Real.sqrt (B.femaleMarginal y.1 y.2 * B.maleMarginal y.1 y.2) =
          Real.sqrt A₁ * Real.sqrt A₂ := by
        rw [← Real.sqrt_mul (mul_nonneg (hfm_nn x) (hmm_nn x)), ← Real.sqrt_mul hA1_nn]
        congr 1
        dsimp [A₁, A₂]
        ring
      rw [hsqrt_eq]
      have hsq_sub : 0 ≤ (Real.sqrt A₁ - Real.sqrt A₂) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt A₁ - Real.sqrt A₂) ^ 2 =
          Real.sqrt A₁ ^ 2 - 2 * (Real.sqrt A₁ * Real.sqrt A₂) + Real.sqrt A₂ ^ 2 := by ring
      rw [Real.sq_sqrt hA1_nn, Real.sq_sqrt hA2_nn] at hexp
      linarith
    have h0 : 0 ≤ B.minGeomMarginal * B.weight (gonosomalOp (K := ℝ) u) :=
      mul_nonneg B.minGeomMarginal_nonneg
        (B.weight_nonneg (B.mapsTo_nonnegCone_gonosomalOp_iff.mpr hB hu))
    have hG_sq : G ^ 2 ≤ (∑ x, B.femaleMarginal x.1 x.2 * w x) *
        (∑ y, B.maleMarginal y.1 y.2 * w y) := by linarith
    calc B.minGeomMarginal ^ 2 * (B.weight (gonosomalOp (K := ℝ) u)) ^ 2
        = (B.minGeomMarginal * B.weight (gonosomalOp (K := ℝ) u)) ^ 2 := by ring
      _ ≤ G ^ 2 := pow_le_pow_left₀ h0 hG_ge 2
      _ ≤ _ := hG_sq
  · -- Upper bound via `γ_{ij} γ̃_{pq} ≤ maxProdMarginal` (lines 751–758 of `main.tex`).
    calc (∑ x : Fin n × Fin ν, B.femaleMarginal x.1 x.2 * w x) *
          (∑ y : Fin n × Fin ν, B.maleMarginal y.1 y.2 * w y)
        = ∑ x : Fin n × Fin ν, ∑ y : Fin n × Fin ν,
            (B.femaleMarginal x.1 x.2 * B.maleMarginal y.1 y.2) * (w x * w y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ ≤ ∑ x : Fin n × Fin ν, ∑ y : Fin n × Fin ν, B.maxProdMarginal * (w x * w y) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_right (B.le_maxProdMarginal x.1 x.2 y.1 y.2)
              (mul_nonneg (hw_nn x) (hw_nn y))
      _ = B.maxProdMarginal * (B.weight (gonosomalOp (K := ℝ) u)) ^ 2 := by
          rw [← hsum_w, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]

/-- Sharp repaired two-sided marginal bounds on `ϖ(W^[t](z))` for all `t ≥ 1` starting from
`ϖ(W(z))` (`z ∈ ℝ₊^{n+ν}`). -/
theorem IsStochastic.weight_iterate_bounds_from_step_one (hB : B.IsStochastic) {z : A}
    (hz : z ∈ B.nonnegCone) {t : ℕ} (ht : 1 ≤ t) :
    B.minGeomMarginal ^ (2 * (2 ^ (t - 1) - 1)) *
        (B.weight (gonosomalOp (K := ℝ) z)) ^ (2 ^ (t - 1)) ≤
          B.weight ((gonosomalOp (K := ℝ))^[t] z) ∧
      B.weight ((gonosomalOp (K := ℝ))^[t] z) ≤
        B.maxProdMarginal ^ (2 ^ (t - 1) - 1) *
          (B.weight (gonosomalOp (K := ℝ) z)) ^ (2 ^ (t - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  simp only [Nat.add_sub_cancel]
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hstep := hB.weight_gonosomalOp_gonosomalOp_bounds hz
    have hnext := ih (B.mapsTo_nonnegCone_gonosomalOp_iff.mpr hB hz)
    have hmin_nn : 0 ≤ B.minGeomMarginal := B.minGeomMarginal_nonneg
    have hmax_nn : 0 ≤ B.maxProdMarginal := hB.maxProdMarginal_nonneg
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, Function.iterate_succ_apply]
    refine ⟨?_, ?_⟩
    · have h0 : 0 ≤ B.minGeomMarginal ^ 2 * (B.weight (gonosomalOp (K := ℝ) z)) ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      calc B.minGeomMarginal ^ (2 * (2 ^ (k + 1) - 1)) *
            (B.weight (gonosomalOp (K := ℝ) z)) ^ (2 ^ (k + 1))
          = B.minGeomMarginal ^ (2 * (2 ^ k - 1)) *
              (B.minGeomMarginal ^ 2 * (B.weight (gonosomalOp (K := ℝ) z)) ^ 2) ^ (2 ^ k) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add, pow_succ']
            congr 2
            omega
        _ ≤ B.minGeomMarginal ^ (2 * (2 ^ k - 1)) *
              (B.weight (gonosomalOp (K := ℝ) (gonosomalOp (K := ℝ) z))) ^ (2 ^ k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hstep.1 _) (pow_nonneg hmin_nn _)
        _ ≤ B.weight ((gonosomalOp (K := ℝ))^[k + 1] (gonosomalOp (K := ℝ) z)) := hnext.1
    · have h0 : 0 ≤ B.weight (gonosomalOp (K := ℝ) (gonosomalOp (K := ℝ) z)) :=
        B.weight_nonneg (hB.iterate_mem_nonnegCone hz 2)
      calc B.weight ((gonosomalOp (K := ℝ))^[k + 1] (gonosomalOp (K := ℝ) z))
          ≤ B.maxProdMarginal ^ (2 ^ k - 1) *
              (B.weight (gonosomalOp (K := ℝ) (gonosomalOp (K := ℝ) z))) ^ (2 ^ k) := hnext.2
        _ ≤ B.maxProdMarginal ^ (2 ^ k - 1) *
              (B.maxProdMarginal * (B.weight (gonosomalOp (K := ℝ) z)) ^ 2) ^ (2 ^ k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hstep.2 _) (pow_nonneg hmax_nn _)
        _ = B.maxProdMarginal ^ (2 ^ (k + 1) - 1) *
              (B.weight (gonosomalOp (K := ℝ) z)) ^ (2 ^ (k + 1)) := by
          rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, pow_succ']
          congr 2
          omega

private lemma dvd_three_four_pow_sub_one (k : ℕ) : 3 ∣ 4 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨4 * m + 1, ?_⟩
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    omega

/-- Two-step fourth-power bound `ϖ(W^[2k](u)) ≤ (M / 16)^((4^k - 1)/3) * ϖ(u)^(4^k)` on `ℝ₊^{n+ν}`
(equation at line 789 of `main.tex`). -/
theorem IsStochastic.weight_iterate_two_mul_le (hB : B.IsStochastic) {u : A}
    (hu : u ∈ B.nonnegCone) (k : ℕ) :
    B.weight ((gonosomalOp (K := ℝ))^[2 * k] u) ≤
      (B.maxProdMarginal / 16) ^ (((4 ^ k - 1 : ℕ) : ℝ) / 3) *
        (B.weight u) ^ (4 ^ k) := by
  have hmax_nn : 0 ≤ B.maxProdMarginal := hB.maxProdMarginal_nonneg
  have hnat : ∀ (j : ℕ) {v : A}, v ∈ B.nonnegCone → ∀ m : ℕ, 4 ^ j - 1 = 3 * m →
      B.weight ((gonosomalOp (K := ℝ))^[2 * j] v) ≤
        (B.maxProdMarginal / 16) ^ m * (B.weight v) ^ (4 ^ j) := by
    intro j
    induction j with
    | zero =>
      intro v _ m hm
      obtain rfl : m = 0 := by omega
      simp
    | succ j ih =>
      intro v hv m hm
      obtain ⟨m₀, hm₀⟩ := dvd_three_four_pow_sub_one j
      have hm_eq : m = 4 * m₀ + 1 := by
        have h1 : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
        omega
      subst hm_eq
      have hstep2 : B.weight ((gonosomalOp (K := ℝ))^[2] v) ≤
          (B.maxProdMarginal / 16) * (B.weight v) ^ 4 := by
        have hb := (hB.weight_gonosomalOp_gonosomalOp_bounds hv).2
        have hq : B.weight (gonosomalOp (K := ℝ) v) ≤ (B.weight v) ^ 2 / 4 := by
          linarith [B.four_mul_weight_gonosomalOp_le_sq v]
        have hnn : 0 ≤ B.weight (gonosomalOp (K := ℝ) v) :=
          B.weight_nonneg (hB.iterate_mem_nonnegCone hv 1)
        calc B.weight ((gonosomalOp (K := ℝ))^[2] v)
            ≤ B.maxProdMarginal * (B.weight (gonosomalOp (K := ℝ) v)) ^ 2 := hb
          _ ≤ B.maxProdMarginal * ((B.weight v) ^ 2 / 4) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hq 2) hmax_nn
          _ = (B.maxProdMarginal / 16) * (B.weight v) ^ 4 := by ring
      rw [Nat.mul_succ, Function.iterate_add_apply]
      have hrec := ih (hB.iterate_mem_nonnegCone hv 2) m₀ hm₀
      have hnn2 : 0 ≤ B.weight ((gonosomalOp (K := ℝ))^[2] v) :=
        B.weight_nonneg (hB.iterate_mem_nonnegCone hv 2)
      calc B.weight ((gonosomalOp (K := ℝ))^[2 * j] ((gonosomalOp (K := ℝ))^[2] v))
          ≤ (B.maxProdMarginal / 16) ^ m₀ *
              (B.weight ((gonosomalOp (K := ℝ))^[2] v)) ^ (4 ^ j) := hrec
        _ ≤ (B.maxProdMarginal / 16) ^ m₀ *
              ((B.maxProdMarginal / 16) * (B.weight v) ^ 4) ^ (4 ^ j) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn2 hstep2 _)
              (pow_nonneg (div_nonneg hmax_nn (by norm_num)) _)
        _ = (B.maxProdMarginal / 16) ^ (4 * m₀ + 1) * (B.weight v) ^ (4 ^ (j + 1)) := by
            rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
            have hidx : m₀ + 4 ^ j = 4 * m₀ + 1 := by
              have h1 : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
              omega
            rw [hidx, ← pow_succ']
  obtain ⟨m, hm⟩ := dvd_three_four_pow_sub_one k
  have hrpow : (B.maxProdMarginal / 16) ^ (((4 ^ k - 1 : ℕ) : ℝ) / 3) =
      (B.maxProdMarginal / 16) ^ m := by
    rw [hm, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num), Real.rpow_natCast]
  rw [hrpow]
  exact hnat k hu m hm

/-- Unconditional even-`t` upper bound from Proposition 10(c) (line 715 of `main.tex`). -/
theorem IsStochastic.weight_iterate_le_of_even (hB : B.IsStochastic) {z : A}
    (hz : z ∈ B.nonnegCone) {t : ℕ} (ht : Even t) :
    B.weight ((gonosomalOp (K := ℝ))^[t] z) ≤
      (B.maxProdMarginal / 16) ^ (((4 ^ (t / 2) - 1 : ℕ) : ℝ) / 3) *
        (B.weight z) ^ (4 ^ (t / 2)) := by
  obtain ⟨k, rfl⟩ := ht.two_dvd
  simpa [Nat.mul_div_right k two_pos] using hB.weight_iterate_two_mul_le hz k

/-- Repaired odd-`t` upper bound for Proposition 10(c) on `ℝ₊^{n+ν}` (substituting
`ϖ(W(z)) ≤ (1/4) ϖ(z)^2` into line 789 of `main.tex`). -/
theorem IsStochastic.weight_iterate_le_of_odd (hB : B.IsStochastic) {z : A}
    (hz : z ∈ B.nonnegCone) {t : ℕ} (ht : Odd t) :
    B.weight ((gonosomalOp (K := ℝ))^[t] z) ≤
      (B.maxProdMarginal / 16) ^ (((4 ^ (t / 2) - 1 : ℕ) : ℝ) / 3) *
        ((1 / 4 : ℝ) * (B.weight z) ^ 2) ^ (4 ^ (t / 2)) := by
  obtain ⟨k, rfl⟩ := ht
  have hk : (2 * k + 1) / 2 = k := by omega
  rw [hk, Function.iterate_add_apply, Function.iterate_one]
  have hrec := hB.weight_iterate_two_mul_le (B.mapsTo_nonnegCone_gonosomalOp_iff.mpr hB hz) k
  have hq : B.weight (gonosomalOp (K := ℝ) z) ≤ (1 / 4 : ℝ) * (B.weight z) ^ 2 := by
    linarith [B.four_mul_weight_gonosomalOp_le_sq z]
  have hnn : 0 ≤ B.weight (gonosomalOp (K := ℝ) z) :=
    B.weight_nonneg (B.mapsTo_nonnegCone_gonosomalOp_iff.mpr hB hz)
  have hmax_nn : 0 ≤ B.maxProdMarginal / 16 := div_nonneg hB.maxProdMarginal_nonneg (by norm_num)
  exact le_trans hrec (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hq _)
    (Real.rpow_nonneg hmax_nn _))

/-- On the simplex `S^{n+ν-1}` (`ϖ(z) = 1`), the odd-`t` upper bound matches the display at line
716 of `main.tex` verbatim. -/
theorem IsStochastic.weight_iterate_le_of_odd_of_mem_simplex (hB : B.IsStochastic) {z : A}
    (hz : z ∈ B.simplex) {t : ℕ} (ht : Odd t) :
    B.weight ((gonosomalOp (K := ℝ))^[t] z) ≤
      (B.maxProdMarginal / 16) ^ (((4 ^ (t / 2) - 1 : ℕ) : ℝ) / 3) *
        ((1 / 4 : ℝ) * B.weight z) ^ (4 ^ (t / 2)) := by
  simpa [hz.2] using hB.weight_iterate_le_of_odd hz.1 ht

end IteratedBounds

end GonosomalBasis

end Papers.arxiv_2304_01540

end
