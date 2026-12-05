module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12687.IdentityBased.Algorithm
public import Papers.arxiv_2309_12687.Identityless.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Counterexample Setup and Probability Bound for Unshifted `IB-CME`

This module defines the `ℕ_+`-supported counterexample prior `thetaAlg` (`thetaAlg 0 = 0`,
`∀ i ≥ 1, 0 < thetaAlg i`), ordered community partition `algPartition` with sizes
`[3, 2, 1, ..., 1]` (`totalSize = 93`), the general NI-ME upper bound `nimeZ ≤ N_{â_t}(t) * log 2`,
and the trajectory event `goodTraj` together with its exact product-independence and exponential
Markov probability lower bound
`ENNReal.ofReal (1 / 10 ^ 19) < idFullMeasure algPartition.sizes goodTraj` (`arXiv:2309.12687v1`).

## Main declarations

- `thetaAlgNN`, `thetaAlg`, `algSizes`, `algPartition`.
- `nimeZ_le_countAt_mul_log_two`, `seventy_mul_log_two_lt_nimeBeta`.
- `goodTraj`, `measurableSet_goodTraj`, `idFullMeasure_goodTraj_gt`.

## Source correspondence

From `revised_identity.tex` (`arXiv:2309.12687v1`):
`\label{alg:identitybased}` and `\label{thm:correctness_identitybased}`.
-/

public section

open Convexity Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_12687

/-! ### `ℕ_+`-supported prior `thetaAlg` and ordered partition `algPartition` -/

section Setup

/-- Weight sequence for `thetaAlg`: `θ(0) = 0`, `θ(1) = 99 / 100`, and geometric tail
`(99 / 100) * (1 / 100) ^ (k + 1)` for `k + 2` (`Geometric(99/100)` on `ℕ_+`). -/
noncomputable def thetaAlgNN (n : ℕ) : ℝ≥0 :=
  match n with
  | 0 => 0
  | 1 => 99 / 100
  | k + 2 => (99 / 100 : ℝ≥0) * (1 / 100 : ℝ≥0) ^ (k + 1)

/-- `Geometric(99 / 100)` prior `θ : PMF ℕ` supported strictly on `ℕ_+` (`θ(0) = 0`,
`∀ i ≥ 1, 0 < θ i`). -/
noncomputable def thetaAlg : PMF ℕ :=
  ⟨fun n ↦ (thetaAlgNN n : ℝ≥0∞), by
    have hgeom : HasSum (fun k : ℕ ↦ (thetaAlgNN (k + 2) : ℝ)) (1 / 100) := by
      have h1 : HasSum (fun k : ℕ ↦ (1 / 100 : ℝ) ^ k) (1 - 1 / 100)⁻¹ :=
        hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2 := h1.mul_left ((99 / 100 : ℝ) * (1 / 100 : ℝ))
      have hval : (99 / 100 : ℝ) * (1 / 100 : ℝ) * (1 - 1 / 100)⁻¹ = 1 / 100 := by norm_num
      have hfn : (fun k : ℕ ↦ (99 / 100 : ℝ) * (1 / 100 : ℝ) * (1 / 100 : ℝ) ^ k) =
          fun k : ℕ ↦ (thetaAlgNN (k + 2) : ℝ) := by
        ext k
        dsimp only [thetaAlgNN]
        rw [NNReal.coe_mul, NNReal.coe_pow, pow_succ']
        simp only [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
        ring
      rwa [hval, hfn] at h2
    have hreal : HasSum (fun n : ℕ ↦ (thetaAlgNN n : ℝ)) ((1 : ℝ≥0) : ℝ) := by
      have hsum2 : (∑ i ∈ Finset.range 2, (thetaAlgNN i : ℝ)) = 99 / 100 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        dsimp only [thetaAlgNN]
        norm_num
      have h1 : (1 / 100 : ℝ) + ∑ i ∈ Finset.range 2, (thetaAlgNN i : ℝ) =
          ((1 : ℝ≥0) : ℝ) := by
        rw [hsum2, NNReal.coe_one]
        norm_num
      rw [← h1]
      exact (hasSum_nat_add_iff 2).mp hgeom
    rw [← ENNReal.coe_one]
    exact ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp hreal)⟩

theorem thetaAlg_apply (n : ℕ) : thetaAlg n = (thetaAlgNN n : ℝ≥0∞) := by rfl

theorem thetaAlg_zero : thetaAlg 0 = 0 := by
  rw [thetaAlg_apply]; rfl

theorem thetaAlg_pos {n : ℕ} (hn : 1 ≤ n) : 0 < thetaAlg n := by
  rw [thetaAlg_apply, ENNReal.coe_pos]
  rcases n with _ | _ | k
  · omega
  · dsimp only [thetaAlgNN]; positivity
  · dsimp only [thetaAlgNN]; positivity

theorem thetaAlg_one_toReal : (thetaAlg 1).toReal = 99 / 100 := by
  rw [thetaAlg_apply, ENNReal.coe_toReal]
  dsimp only [thetaAlgNN]
  norm_num

theorem thetaAlg_two_toReal : (thetaAlg 2).toReal = 99 / 10000 := by
  rw [thetaAlg_apply, ENNReal.coe_toReal]
  dsimp only [thetaAlgNN]
  norm_num

/-- Community sizes `[3, 2, 1, ..., 1]` on `Fin 90`. -/
def algSizes (j : Fin 90) : ℕ :=
  if j.1 = 0 then 3 else if j.1 = 1 then 2 else 1

theorem algSizes_def (j : Fin 90) :
    algSizes j = if j.1 = 0 then 3 else if j.1 = 1 then 2 else 1 := by rfl

@[simp] theorem algSizes_zero : algSizes 0 = 3 := by rfl
@[simp] theorem algSizes_one : algSizes 1 = 2 := by rfl
@[simp] theorem algSizes_89 : algSizes 89 = 1 := by rfl

theorem algSizes_eq_one {j : Fin 90} (hj0 : j ≠ 0) (hj1 : j ≠ 1) : algSizes j = 1 := by
  have hj0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
  have hj1' : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
  rw [algSizes_def, ite_eq_right hj0', ite_eq_right hj1']

/-- Non-degenerate ordered partition `[3, 2, 1, ..., 1]` on `90` communities (`totalSize = 93`). -/
def algPartition : CommunityPartition 90 where
  sizes := algSizes
  pos j := by rw [algSizes_def]; split_ifs <;> omega
  mode := 0
  mode_strict j hj := by
    have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    rw [algSizes_def, algSizes_zero]
    split_ifs <;> omega

@[simp] theorem algPartition_sizes : algPartition.sizes = algSizes := by rfl
@[simp] theorem algPartition_mode : algPartition.mode = 0 := by rfl

theorem algPartition_ordered : IsOrdered algPartition := by
  refine ⟨fun i j hij ↦ ?_, by rfl⟩
  change algSizes j ≤ algSizes i
  simp only [algSizes_def]
  have hijv : i.1 ≤ j.1 := hij
  split_ifs <;> omega

theorem algPartition_totalSize : algPartition.totalSize = 93 := by
  rw [CommunityPartition.totalSize_def, algPartition_sizes]
  have h1mem : (1 : Fin 90) ∈ Finset.univ.erase (0 : Fin 90) :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ algSizes (Finset.mem_univ (0 : Fin 90)),
    ← Finset.add_sum_erase (Finset.univ.erase (0 : Fin 90)) algSizes h1mem]
  have hrest : ∑ j ∈ (Finset.univ.erase (0 : Fin 90)).erase (1 : Fin 90), algSizes j = 88 := by
    have hcongr : ∑ j ∈ (Finset.univ.erase (0 : Fin 90)).erase (1 : Fin 90), algSizes j =
        ∑ _j ∈ (Finset.univ.erase (0 : Fin 90)).erase (1 : Fin 90), (1 : ℕ) :=
      Finset.sum_congr rfl fun j hj ↦
        algSizes_eq_one (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          (Finset.mem_erase.mp hj).1
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  rw [algSizes_zero, algSizes_one, hrest]
  norm_num

end Setup

/-! ### General NI-ME upper bound `Z(t) ≤ N_{â_t}(t) * log 2` -/

section NimeBound

private lemma continuous_prod_eval_pow {K : ℕ} (c : Fin K → ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin K) ↦ ∏ i : Fin K, p i ^ c i) := by
  have haux : ∀ s : Finset (Fin K),
      Continuous (fun p : EuclideanSpace ℝ (Fin K) ↦ ∏ i ∈ s, p i ^ c i) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact ((PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) a).pow (c a)).mul ih
  exact haux Finset.univ

/-- For any `2 ≤ K` and `1 ≤ t`, `nimeZ hK t x ≤ N_{â_t}(t) * log 2`. -/
theorem nimeZ_le_countAt_mul_log_two {K : ℕ} [NeZero K] (hK : 2 ≤ K) {t : ℕ}
    (ht : 1 ≤ t) (x : ℕ → Fin K) :
    nimeZ hK t x ≤ (countAt (empMode t x) t x : ℝ) * Real.log 2 := by
  set a := empMode t x
  set b := empRunnerUp hK t x
  have hZ : nimeZ hK t x = nimeZab a b t x := (lemma_Z hK ht x).2
  have hM_pos : 0 < nimeMaxAltLikelihood a b t x := nimeMaxAltLikelihood_pos a b t x
  have hae : ∀ᵐ (p : EuclideanSpace ℝ (Fin K)) ∂dirichletUniformPrior K,
      nimeLikelihood p t x ≤ (2 : ℝ) ^ countAt a t x * nimeMaxAltLikelihood a b t x := by
    rw [dirichletUniformPrior_def]
    filter_upwards [TauCeti.Probability.ae_mem_stdSimplex_dirichletMeasure (a := fun _ : Fin K ↦ 1)]
      with p ⟨s, hs⟩
    have hsp : ∀ i : Fin K, p i = s.weights i := fun i ↦ (congrFun hs i).symm
    have hlik_eq : nimeLikelihood p t x = nimeLikelihood s.weights t x := by
      simp only [nimeLikelihood_def]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hsp i]
    rw [hlik_eq]
    by_cases hsab : s.weights a ≤ s.weights b
    · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ countAt a t x := one_le_pow₀ (by norm_num)
      calc nimeLikelihood s.weights t x
          ≤ 1 * nimeMaxAltLikelihood a b t x := by
            rw [one_mul]; exact nimeLikelihood_le_nimeMaxAltLikelihood a b t x hsab
        _ ≤ (2 : ℝ) ^ countAt a t x * nimeMaxAltLikelihood a b t x :=
            mul_le_mul_of_nonneg_right h1 hM_pos.le
    · let q : StdSimplex ℝ (Fin K) :=
        { weights := Finsupp.equivFunOnFinite.symm fun i ↦
            if i = a ∨ i = b then (s.weights a + s.weights b) / 2 else s.weights i
          nonneg i := by
            dsimp only [Finsupp.coe_equivFunOnFinite_symm]
            split_ifs
            · exact div_nonneg (add_nonneg (s.weights_nonneg a) (s.weights_nonneg b)) zero_le_two
            · exact s.weights_nonneg i
          total := by
            rw [Finsupp.sum_fintype _ _ (by simp)]
            simp only [Finsupp.coe_equivFunOnFinite_symm]
            have hab : a ≠ b := (empRunnerUp_ne hK t x).symm
            have hsum_s := s.total_of_fintype
            have hsplit : ∀ f : Fin K → ℝ,
                ∑ i : Fin K, f i = f a + f b + ∑ i ∈ (Finset.univ.erase a).erase b, f i :=
              fun f ↦ by
                have hb : b ∈ Finset.univ.erase a :=
                  Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
                rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
                  ← Finset.add_sum_erase (Finset.univ.erase a) f hb]
                ring
            rw [hsplit]
            have hrest : ∑ i ∈ (Finset.univ.erase a).erase b,
                (if i = a ∨ i = b then (s.weights a + s.weights b) / 2 else s.weights i) =
                ∑ i ∈ (Finset.univ.erase a).erase b, s.weights i := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi_b : i ≠ b := (Finset.mem_erase.mp hi).1
              have hi_a : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              rw [ite_eq_right (by tauto)]
            rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl), hrest, ← hsum_s,
              hsplit s.weights]
            ring }
      have hqab : q.weights a ≤ q.weights b := by
        change (if a = a ∨ a = b then _ else _) ≤ if b = a ∨ b = b then _ else _
        rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
      have hterm_le : nimeLikelihood s.weights t x ≤
          (2 : ℝ) ^ countAt a t x * nimeLikelihood q.weights t x := by
        rw [nimeLikelihood_def, nimeLikelihood_def]
        have h2a : s.weights a ^ countAt a t x ≤ (2 * q.weights a) ^ countAt a t x := by
          refine pow_le_pow_left₀ (s.weights_nonneg a) ?_ _
          change s.weights a ≤ 2 * if a = a ∨ a = b then (s.weights a + s.weights b) / 2 else _
          rw [ite_eq_left (Or.inl rfl)]
          linarith [s.weights_nonneg b]
        rw [mul_pow] at h2a
        have hqb : s.weights b ^ countAt b t x ≤ q.weights b ^ countAt b t x := by
          refine pow_le_pow_left₀ (s.weights_nonneg b) ?_ _
          change s.weights b ≤ if b = a ∨ b = b then (s.weights a + s.weights b) / 2 else _
          rw [ite_eq_left (Or.inr rfl)]
          linarith [lt_of_not_ge hsab]
        have hprod_le : ∀ i ∈ (Finset.univ : Finset (Fin K)),
            s.weights i ^ countAt i t x ≤
              (if i = a then (2 : ℝ) ^ countAt a t x else 1) * q.weights i ^ countAt i t x :=
          fun i _ ↦ by
            by_cases hia : i = a
            · subst hia; simpa using h2a
            · rw [ite_eq_right hia, one_mul]
              by_cases hib : i = b
              · subst hib; exact hqb
              · have hqi : q.weights i = s.weights i := by
                  change (if i = a ∨ i = b then _ else s.weights i) = s.weights i
                  rw [ite_eq_right (by tauto)]
                rw [hqi]
        calc ∏ i : Fin K, s.weights i ^ countAt i t x
            ≤ ∏ i : Fin K,
                ((if i = a then (2 : ℝ) ^ countAt a t x else 1) *
                  q.weights i ^ countAt i t x) :=
              Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (s.weights_nonneg i) _)
                fun i hi ↦ hprod_le i hi
          _ = (∏ i : Fin K, if i = a then (2 : ℝ) ^ countAt a t x else 1) *
                ∏ i : Fin K, q.weights i ^ countAt i t x :=
              Finset.prod_mul_distrib
          _ = (2 : ℝ) ^ countAt a t x * ∏ i : Fin K, q.weights i ^ countAt i t x := by
              rw [Finset.prod_ite_eq']; simp
      exact hterm_le.trans (mul_le_mul_of_nonneg_left
        (nimeLikelihood_le_nimeMaxAltLikelihood a b t x hqab) (by positivity))
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin K) ↦ nimeLikelihood p t x)
      (dirichletUniformPrior K) := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (continuous_prod_eval_pow fun i ↦ countAt i t x).aestronglyMeasurable
    · rw [dirichletUniformPrior_def]
      filter_upwards [TauCeti.Probability.ae_mem_stdSimplex_dirichletMeasure
        (a := fun _ : Fin K ↦ 1)] with p ⟨s, hs⟩
      have hsp : ∀ i : Fin K, p i = s.weights i := fun i ↦ (congrFun hs i).symm
      have hlik_eq : nimeLikelihood p t x = nimeLikelihood s.weights t x := by
        simp only [nimeLikelihood_def]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [hsp i]
      rw [Real.norm_of_nonneg (hlik_eq ▸ Finset.prod_nonneg fun i _ ↦
        pow_nonneg (s.weights_nonneg i) _), hlik_eq]
      exact nimeLikelihood_le_one s.weights_nonneg s.weights_apply_le_one t x
  have hint_le : ∫ p, nimeLikelihood p t x ∂dirichletUniformPrior K ≤
      (2 : ℝ) ^ countAt a t x * nimeMaxAltLikelihood a b t x := by
    simpa using integral_mono_ae hint (integrable_const _) hae
  have hE_pos : 0 < ∫ p, nimeLikelihood p t x ∂dirichletUniformPrior K := by
    rw [expected_nimeLikelihood_dirichletUniform t x]
    exact div_pos (multinomialBeta_pos fun i ↦ add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
      zero_lt_one) (multinomialBeta_pos fun _ ↦ zero_lt_one)
  rw [hZ, nimeZab_def]
  have hdiv_le : (∫ p, nimeLikelihood p t x ∂dirichletUniformPrior K) /
      nimeMaxAltLikelihood a b t x ≤ (2 : ℝ) ^ countAt a t x :=
    (div_le_iff₀ hM_pos).mpr hint_le
  calc Real.log ((∫ p, nimeLikelihood p t x ∂dirichletUniformPrior K) /
        nimeMaxAltLikelihood a b t x)
      ≤ Real.log ((2 : ℝ) ^ countAt a t x) :=
        Real.log_le_log (div_pos hE_pos hM_pos) hdiv_le
    _ = (countAt a t x : ℝ) * Real.log 2 := by rw [Real.log_pow]

theorem seventy_mul_log_two_lt_nimeBeta :
    (70 : ℝ) * Real.log 2 < nimeBeta 90 ((1 / 10 ^ 19 : ℝ) / 2) := by
  have heq : (70 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 70) := by
    rw [Real.log_pow]; norm_num
  have hbeta : nimeBeta 90 ((1 / 10 ^ 19 : ℝ) / 2) = Real.log (178 * 10 ^ 19) := by
    rw [nimeBeta_def]; congr 1; norm_num
  rw [heq, hbeta]
  exact Real.log_lt_log (by positivity) (by norm_num)

theorem nimeBeta_pos : 0 < nimeBeta 90 ((1 / 10 ^ 19 : ℝ) / 2) := by
  rw [nimeBeta_def]
  exact Real.log_pos (by norm_num)

end NimeBound

/-! ### Good failure trajectory event `goodTraj` and probability lower bound -/

section GoodTrajectory

/-- First member of community `0` in `algSizes`. -/
def m00 : PopMember algSizes := ⟨0, ⟨0, by rw [algSizes_zero]; omega⟩⟩
/-- Second member of community `0` in `algSizes`. -/
def m01 : PopMember algSizes := ⟨0, ⟨1, by rw [algSizes_zero]; omega⟩⟩
/-- Third member of community `0` in `algSizes`. -/
def m02 : PopMember algSizes := ⟨0, ⟨2, by rw [algSizes_zero]; omega⟩⟩
/-- First member of community `1` in `algSizes`. -/
def m10 : PopMember algSizes := ⟨1, ⟨0, by rw [algSizes_one]; omega⟩⟩
/-- Second member of community `1` in `algSizes`. -/
def m11 : PopMember algSizes := ⟨1, ⟨1, by rw [algSizes_one]; omega⟩⟩
/-- Sole member of community `89` in `algSizes`. -/
def m89 : PopMember algSizes := ⟨89, ⟨0, by rw [algSizes_89]; omega⟩⟩

@[simp] theorem m00_comm : m00.comm = 0 := by rfl
@[simp] theorem m01_comm : m01.comm = 0 := by rfl
@[simp] theorem m02_comm : m02.comm = 0 := by rfl
@[simp] theorem m10_comm : m10.comm = 1 := by rfl
@[simp] theorem m11_comm : m11.comm = 1 := by rfl
@[simp] theorem m89_comm : m89.comm = 89 := by rfl

@[simp] theorem m00_idx_val : m00.idx.1 = 0 := by rfl
@[simp] theorem m01_idx_val : m01.idx.1 = 1 := by rfl
@[simp] theorem m02_idx_val : m02.idx.1 = 2 := by rfl
@[simp] theorem m10_idx_val : m10.idx.1 = 0 := by rfl
@[simp] theorem m11_idx_val : m11.idx.1 = 1 := by rfl
@[simp] theorem m89_idx_val : m89.idx.1 = 0 := by rfl

private lemma popMember_ne_of_comm_ne {m₁ m₂ : PopMember algSizes} (h : m₁.comm ≠ m₂.comm) :
    m₁ ≠ m₂ := fun heq ↦ h (congrArg PopMember.comm heq)

private lemma popMember_ne_of_idx_ne {m₁ m₂ : PopMember algSizes} (h : m₁.idx.1 ≠ m₂.idx.1) :
    m₁ ≠ m₂ := fun heq ↦ h (by rw [heq])

theorem m01_ne_m02 : m01 ≠ m02 := popMember_ne_of_idx_ne (by simp)
theorem m01_ne_m89 : m01 ≠ m89 := popMember_ne_of_comm_ne (by decide)
theorem m02_ne_m89 : m02 ≠ m89 := popMember_ne_of_comm_ne (by decide)
theorem m00_ne_m10 : m00 ≠ m10 := popMember_ne_of_comm_ne (by decide)
theorem m00_ne_m01 : m00 ≠ m01 := popMember_ne_of_idx_ne (by simp)
theorem m00_ne_m02 : m00 ≠ m02 := popMember_ne_of_idx_ne (by simp)
theorem m00_ne_m89 : m00 ≠ m89 := popMember_ne_of_comm_ne (by decide)
theorem m10_ne_m01 : m10 ≠ m01 := popMember_ne_of_comm_ne (by decide)
theorem m10_ne_m02 : m10 ≠ m02 := popMember_ne_of_comm_ne (by decide)
theorem m10_ne_m89 : m10 ≠ m89 := popMember_ne_of_comm_ne (by decide)
theorem m11_ne_m01 : m11 ≠ m01 := popMember_ne_of_comm_ne (by decide)
theorem m11_ne_m02 : m11 ≠ m02 := popMember_ne_of_comm_ne (by decide)
theorem m11_ne_m89 : m11 ≠ m89 := popMember_ne_of_comm_ne (by decide)
theorem m11_ne_m00 : m11 ≠ m00 := popMember_ne_of_comm_ne (by decide)
theorem m11_ne_m10 : m11 ≠ m10 := popMember_ne_of_idx_ne (by simp)

/-- Middle time indices `Ico 2 639`. -/
def I_mid : Finset ℕ := Finset.Ico 2 639

theorem I_mid_def : I_mid = Finset.Ico 2 639 := by rfl

/-- Allowed middle-draw population members `univ \ {m01, m02, m89}` as a `Set`. -/
def badASet : Set (PopMember algSizes) := {m | m ≠ m01 ∧ m ≠ m02 ∧ m ≠ m89}

/-- Population members that must be hit during `I_mid`: `badASet \ {m00, m10}` as a `Set`. -/
def mustHitSet : Set (PopMember algSizes) := {m | m ∈ badASet ∧ m ≠ m00 ∧ m ≠ m10}

@[simp] theorem mem_badASet {m : PopMember algSizes} :
    m ∈ badASet ↔ m ≠ m01 ∧ m ≠ m02 ∧ m ≠ m89 := Iff.rfl

@[simp] theorem mem_mustHitSet {m : PopMember algSizes} :
    m ∈ mustHitSet ↔ m ∈ badASet ∧ m ≠ m00 ∧ m ≠ m10 := Iff.rfl

theorem m11_mem_mustHitSet : m11 ∈ mustHitSet :=
  ⟨⟨m11_ne_m01, m11_ne_m02, m11_ne_m89⟩, m11_ne_m00, m11_ne_m10⟩

theorem card_popMember_algSizes : Fintype.card (PopMember algSizes) = 93 := by
  rw [card_popMember]
  exact algPartition_totalSize

theorem card_I_mid : I_mid.card = 637 := by
  rw [I_mid_def, Nat.card_Ico]

/-- Trajectory event in which `ibcmeAlg` with `θ = thetaAlg` fails to trigger before `t = 640`,
then misidentifies community `1` at `t = 640`. -/
def goodTraj : Set (ℕ → PopMember algSizes) :=
  {ω | ω 0 = m00 ∧ ω 1 = m10 ∧ ω 639 = m89 ∧
    (∀ r ∈ I_mid, ω r ∈ badASet) ∧
    (∀ m ∈ mustHitSet, ∃ r ∈ I_mid, ω r = m) ∧
    (∀ j : Fin 90, j ≠ 89 → (I_mid.filter fun r ↦ (ω r).comm = j).card ≤ 69)}

theorem mem_goodTraj {ω : ℕ → PopMember algSizes} :
    ω ∈ goodTraj ↔ ω 0 = m00 ∧ ω 1 = m10 ∧ ω 639 = m89 ∧
      (∀ r ∈ I_mid, ω r ∈ badASet) ∧
      (∀ m ∈ mustHitSet, ∃ r ∈ I_mid, ω r = m) ∧
      (∀ j : Fin 90, j ≠ 89 → (I_mid.filter fun r ↦ (ω r).comm = j).card ≤ 69) := Iff.rfl

theorem mem_badASet_comm_ne_89 {m : PopMember algSizes} (hm : m ∈ badASet) : m.comm ≠ 89 := by
  intro hc
  have hne89 : m ≠ m89 := hm.2.2
  rcases m with ⟨c, idx⟩
  dsimp only at hc
  subst hc
  have hlt : idx.1 < 1 := idx.2
  have h0 : idx.1 = 0 := by omega
  exact hne89 (PopMember.ext rfl (heq_of_eq (Fin.ext h0)))

theorem mem_badASet_comm_zero_eq {m : PopMember algSizes} (hm : m ∈ badASet) (hc : m.comm = 0) :
    m = m00 := by
  rcases hm with ⟨hne1, hne2, _⟩
  rcases m with ⟨c, idx⟩
  dsimp only at hc
  subst hc
  have hlt : idx.1 < 3 := idx.2
  have h0 : idx.1 = 0 := by
    by_contra hne0
    by_cases h1 : idx.1 = 1
    · exact hne1 (PopMember.ext rfl (heq_of_eq (Fin.ext h1)))
    · have h2 : idx.1 = 2 := by omega
      exact hne2 (PopMember.ext rfl (heq_of_eq (Fin.ext h2)))
  exact PopMember.ext rfl (heq_of_eq (Fin.ext h0))

theorem countAt_le_70_of_goodTraj {ω : ℕ → PopMember algSizes} (hω : ω ∈ goodTraj)
    {s : ℕ} (hs : s ≤ 640) (j : Fin 90) :
    countAt j s (fun r ↦ (obsFromMember algSizes ω r).1) ≤ 70 := by
  rcases mem_goodTraj.mp hω with ⟨h0, h1, h639, hbad, _, hhit⟩
  have hx : (fun r ↦ (obsFromMember algSizes ω r).1) = fun r ↦ (ω r).comm := rfl
  rw [hx, countAt_def]
  by_cases hj89 : j = 89
  · subst hj89
    have hsub : (Finset.range s).filter (fun r ↦ (ω r).comm = 89) ⊆ {639} := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrs, hcomm⟩
      have hr640 : r < 640 := lt_of_lt_of_le (Finset.mem_range.mp hrs) hs
      by_cases hr0 : r = 0
      · subst hr0; rw [h0] at hcomm; revert hcomm; decide
      · by_cases hr1 : r = 1
        · subst hr1; rw [h1] at hcomm; revert hcomm; decide
        · by_cases hr639 : r = 639
          · simp [hr639]
          · exact absurd hcomm (mem_badASet_comm_ne_89
              (hbad r (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)))
    exact (Finset.card_le_card hsub).trans (by decide)
  · have hsub : (Finset.range s).filter (fun r ↦ (ω r).comm = j) ⊆
        insert (if j = 0 then 0 else 1) (I_mid.filter fun r ↦ (ω r).comm = j) := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrs, hcomm⟩
      have hr640 : r < 640 := lt_of_lt_of_le (Finset.mem_range.mp hrs) hs
      by_cases hr0 : r = 0
      · subst hr0; rw [h0] at hcomm; simp [hcomm.symm]
      · by_cases hr1 : r = 1
        · subst hr1; rw [h1] at hcomm
          have hj1 : j = 1 := hcomm.symm
          simp [show j ≠ 0 by rw [hj1]; decide]
        · by_cases hr639 : r = 639
          · subst hr639; rw [h639] at hcomm; exact absurd hcomm.symm hj89
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hcomm⟩)
    have hmid := hhit j hj89
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))

private lemma prob_arith_ineq :
    (1 / 10 ^ 19 : ℝ) <
      (1 / 93 : ℝ) ^ 3 *
        ((90 / 93 : ℝ) ^ 637 - 88 * (89 / 93 : ℝ) ^ 637 -
          89 * (98 / 93 : ℝ) ^ 637 / 5 ^ 70) := by
  have h1 : (1 / 2 : ℝ) < (30 / 31 : ℝ) ^ 20 := by norm_num
  have h90 : (1 / 2 : ℝ) ^ 32 < (90 / 93 : ℝ) ^ 637 := by
    have hpow : (1 / 2 : ℝ) ^ 32 < (30 / 31 : ℝ) ^ 640 := by
      rw [show (640 : ℕ) = 20 * 32 by norm_num, pow_mul]
      exact pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    have hle : (30 / 31 : ℝ) ^ 640 ≤ (30 / 31 : ℝ) ^ 637 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num)
    have heq : (90 / 93 : ℝ) = 30 / 31 := by norm_num
    rw [heq]
    exact hpow.trans_le hle
  have h89_div : 88 * (89 / 90 : ℝ) ^ 637 < 1 / 2 := by
    have h20 : (89 / 90 : ℝ) ^ 20 < 4 / 5 := by norm_num
    have h500 : (89 / 90 : ℝ) ^ 500 < (4 / 5 : ℝ) ^ 25 := by
      rw [show (500 : ℕ) = 20 * 25 by norm_num, pow_mul]
      exact pow_lt_pow_left₀ h20 (by positivity) (by norm_num)
    have h25 : (4 / 5 : ℝ) ^ 25 < 1 / 200 := by norm_num
    have h637 : (89 / 90 : ℝ) ^ 637 ≤ (89 / 90 : ℝ) ^ 500 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num)
    have hlt : (89 / 90 : ℝ) ^ 637 < 1 / 200 := (h637.trans_lt h500).trans h25
    calc 88 * (89 / 90 : ℝ) ^ 637 < 88 * (1 / 200) := by gcongr
      _ < 1 / 2 := by norm_num
  have h89 : 88 * (89 / 93 : ℝ) ^ 637 < (1 / 2 : ℝ) * (90 / 93 : ℝ) ^ 637 := by
    have hmul := mul_lt_mul_of_pos_right h89_div (by positivity : (0 : ℝ) < (90 / 93 : ℝ) ^ 637)
    have heq : 88 * (89 / 90 : ℝ) ^ 637 * (90 / 93 : ℝ) ^ 637 = 88 * (89 / 93 : ℝ) ^ 637 := by
      rw [mul_assoc, ← mul_pow]
      congr 2
      norm_num
    rwa [heq] at hmul
  have h98_div : 89 * (98 / 90 : ℝ) ^ 637 / 5 ^ 70 < 1 / 4 := by
    have h10 : (11 / 10 : ℝ) ^ 10 < 5 := by norm_num
    have hle1 : (98 / 90 : ℝ) ≤ 11 / 10 := by norm_num
    have h640 : (98 / 90 : ℝ) ^ 637 ≤ (11 / 10 : ℝ) ^ 640 :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 98 / 90) (by norm_num : 637 ≤ 640)).trans
        (pow_le_pow_left₀ (by positivity) hle1 640)
    have h5_64 : (11 / 10 : ℝ) ^ 640 < 5 ^ 64 := by
      rw [show (640 : ℕ) = 10 * 64 by norm_num, pow_mul]
      exact pow_lt_pow_left₀ h10 (by positivity) (by norm_num)
    have hlt : (98 / 90 : ℝ) ^ 637 < 5 ^ 64 := h640.trans_lt h5_64
    have hdiv : 89 * (98 / 90 : ℝ) ^ 637 / 5 ^ 70 < 89 * (5 : ℝ) ^ 64 / 5 ^ 70 := by
      gcongr
    have hnum : 89 * (5 : ℝ) ^ 64 / 5 ^ 70 < 1 / 4 := by norm_num
    exact hdiv.trans hnum
  have h98 : 89 * (98 / 93 : ℝ) ^ 637 / 5 ^ 70 < (1 / 4 : ℝ) * (90 / 93 : ℝ) ^ 637 := by
    have hmul := mul_lt_mul_of_pos_right h98_div (by positivity : (0 : ℝ) < (90 / 93 : ℝ) ^ 637)
    have heq : 89 * (98 / 90 : ℝ) ^ 637 / 5 ^ 70 * (90 / 93 : ℝ) ^ 637 =
        89 * (98 / 93 : ℝ) ^ 637 / 5 ^ 70 := by
      rw [div_mul_eq_mul_div, mul_assoc, ← mul_pow]
      congr 3
      norm_num
    rwa [heq] at hmul
  have hdiff : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ 32 <
      (90 / 93 : ℝ) ^ 637 - 88 * (89 / 93 : ℝ) ^ 637 - 89 * (98 / 93 : ℝ) ^ 637 / 5 ^ 70 := by
    have hlin : ∀ a b c d : ℝ, d < a → b < (1 / 2 : ℝ) * a → c < (1 / 4 : ℝ) * a →
        (1 / 4 : ℝ) * d < a - b - c := fun _ _ _ _ _ _ _ ↦ by linarith
    exact hlin _ _ _ _ h90 h89 h98
  have hfinal : (1 / 10 ^ 19 : ℝ) < (1 / 93 : ℝ) ^ 3 * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ 32) := by
    norm_num
  exact hfinal.trans (mul_lt_mul_of_pos_left hdiff (by positivity))

private lemma card_badA_finset :
    (Set.toFinite badASet).toFinset.card = 90 := by
  classical
  let s := (Set.toFinite badASet).toFinset
  let excl : Finset (PopMember algSizes) := {m01, m02, m89}
  have hdisj : Disjoint s excl := Finset.disjoint_left.mpr fun m hms hme ↦ by
    have hmb : m ∈ badASet := (Set.Finite.mem_toFinset _).mp hms
    simp only [excl, Finset.mem_insert, Finset.mem_singleton] at hme
    rcases hme with rfl | rfl | rfl
    · exact hmb.1 rfl
    · exact hmb.2.1 rfl
    · exact hmb.2.2 rfl
  have hunion : s ∪ excl = Finset.univ := by
    ext m
    simp only [s, excl, Finset.mem_union, Set.Finite.mem_toFinset, mem_badASet, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_univ, iff_true]
    tauto
  have hcard_excl : excl.card = 3 := by
    dsimp only [excl]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [m02_ne_m89]
    · simp [m01_ne_m02, m01_ne_m89]
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, card_popMember_algSizes, hcard_excl] at htot
  change s.card = 90
  omega

private lemma card_mustHit_finset :
    (Set.toFinite mustHitSet).toFinset.card = 88 := by
  classical
  let s := (Set.toFinite mustHitSet).toFinset
  let b := (Set.toFinite badASet).toFinset
  let pair : Finset (PopMember algSizes) := {m00, m10}
  have hdisj : Disjoint s pair := Finset.disjoint_left.mpr fun m hms hmp ↦ by
    have hmm : m ∈ mustHitSet := (Set.Finite.mem_toFinset _).mp hms
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hmp
    rcases hmp with rfl | rfl
    · exact hmm.2.1 rfl
    · exact hmm.2.2 rfl
  have hunion : s ∪ pair = b := by
    ext m
    simp only [s, b, pair, Finset.mem_union, Set.Finite.mem_toFinset, mem_mustHitSet,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨hmb, _, _⟩ | rfl | rfl)
      · exact hmb
      · exact ⟨m00_ne_m01, m00_ne_m02, m00_ne_m89⟩
      · exact ⟨m10_ne_m01, m10_ne_m02, m10_ne_m89⟩
    · intro hmb
      by_cases h0 : m = m00
      · exact Or.inr (Or.inl h0)
      · by_cases h1 : m = m10
        · exact Or.inr (Or.inr h1)
        · exact Or.inl ⟨hmb, h0, h1⟩
  have hcard_pair : pair.card = 2 := Finset.card_pair m00_ne_m10
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_badA_finset, hcard_pair] at htot
  change s.card = 88
  omega

private lemma card_badA_filter_comm_le (j : Fin 90) :
    ((Set.toFinite badASet).toFinset.filter fun m : PopMember algSizes ↦ m.comm = j).card ≤ 2 := by
  classical
  let b := (Set.toFinite badASet).toFinset
  by_cases hj0 : j = 0
  · subst hj0
    have hsub : (b.filter fun m : PopMember algSizes ↦ m.comm = 0) ⊆ {m00} := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hb, hcomm⟩
      exact Finset.mem_singleton.mpr
        (mem_badASet_comm_zero_eq ((Set.Finite.mem_toFinset _).mp hb) hcomm)
    exact (Finset.card_le_card hsub).trans (by simp)
  · by_cases hj1 : j = 1
    · subst hj1
      have hsub : (b.filter fun m : PopMember algSizes ↦ m.comm = 1) ⊆ {m10, m11} := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨_, hcomm⟩
        rcases m with ⟨c, idx⟩
        dsimp only at hcomm
        subst hcomm
        have hlt : idx.1 < 2 := idx.2
        by_cases h0 : idx.1 = 0
        · exact Finset.mem_insert.mpr (Or.inl (PopMember.ext rfl (heq_of_eq (Fin.ext h0))))
        · have h1 : idx.1 = 1 := by omega
          exact Finset.mem_insert_of_mem
            (Finset.mem_singleton.mpr (PopMember.ext rfl (heq_of_eq (Fin.ext h1))))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hj_size : algSizes j = 1 := algSizes_eq_one hj0 hj1
      have hsub : (b.filter fun m : PopMember algSizes ↦ m.comm = j) ⊆
          {⟨j, ⟨0, by omega⟩⟩} := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨_, hcomm⟩
        rcases m with ⟨c, idx⟩
        dsimp only at hcomm
        subst hcomm
        have hlt : idx.1 < 1 := hj_size ▸ idx.2
        have hidx0 : idx.1 = 0 := by omega
        exact Finset.mem_singleton.mpr (PopMember.ext rfl (heq_of_eq (Fin.ext hidx0)))
      exact (Finset.card_le_card hsub).trans (by simp)

/-- Exact probability lower bound
`ENNReal.ofReal (1 / 10 ^ 19) < idFullMeasure algSizes goodTraj`. -/
theorem idFullMeasure_goodTraj_gt :
    ENNReal.ofReal (1 / 10 ^ 19 : ℝ) < idFullMeasure algSizes goodTraj := by
  classical
  let ν : Measure (PopMember algSizes) := uniformOn (Set.univ : Set (PopMember algSizes))
  have : Nonempty (PopMember algSizes) := ⟨m00⟩
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hν_finset : ∀ A : Finset (PopMember algSizes),
      ν (A : Set (PopMember algSizes)) = (A.card : ℝ≥0∞) / 93 := fun A ↦ by
    dsimp only [ν]
    rw [← Finset.coe_univ, uniformOn_apply_finset]
    simp [Finset.card_univ, card_popMember_algSizes]
  let badAF := (Set.toFinite badASet).toFinset
  let mustHitF := (Set.toFinite mustHitSet).toFinset
  have hbadAF_coe : (badAF : Set (PopMember algSizes)) = badASet := Set.Finite.coe_toFinset _
  let S_end : Set ℕ := ({0, 1, 639} : Finset ℕ)
  let T_mid : Set ℕ := (I_mid : Finset ℕ)
  have hdisj : Disjoint S_end T_mid := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    simp only [S_end, T_mid, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, I_mid_def,
      Finset.mem_Ico] at hx1 hx2
    omega
  let μ_end : Measure (S_end → PopMember algSizes) := Measure.infinitePi fun _ ↦ ν
  let μ_mid : Measure (T_mid → PopMember algSizes) := Measure.infinitePi fun _ ↦ ν
  have : IsProbabilityMeasure μ_end := by dsimp only [μ_end]; infer_instance
  have : IsProbabilityMeasure μ_mid := by dsimp only [μ_mid]; infer_instance
  have hmap_eq : (idFullMeasure algSizes).map (fun ω ↦ (S_end.domRestrict ω, T_mid.domRestrict ω)) =
      μ_end.prod μ_mid := by
    rw [idFullMeasure_def]
    exact TauCeti.Probability.infinitePi_map_pair_domRestrict (fun _ ↦ ν) hdisj
  have hm_pair : Measurable (fun ω : ℕ → PopMember algSizes ↦
      (S_end.domRestrict ω, T_mid.domRestrict ω)) :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.1).prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
  let A_end : Set (S_end → PopMember algSizes) :=
    Set.univ.pi fun i : S_end ↦ {if i.1 = 0 then m00 else if i.1 = 1 then m10 else m89}
  let A_bad : Set (T_mid → PopMember algSizes) :=
    Set.univ.pi fun _ : T_mid ↦ badASet
  let A_miss : PopMember algSizes → Set (T_mid → PopMember algSizes) := fun m ↦
    Set.univ.pi fun _ : T_mid ↦ ((badAF.erase m : Finset (PopMember algSizes)) : Set _)
  let A_over : Fin 90 → Set (T_mid → PopMember algSizes) := fun j ↦
    {f | (∀ r : T_mid, f r ∈ badASet) ∧
      70 ≤ (Finset.univ.filter fun r : T_mid ↦ (f r).comm = j).card}
  let B_bad : Set (T_mid → PopMember algSizes) :=
    (⋃ m ∈ mustHitF, A_miss m) ∪ (⋃ j ∈ Finset.univ.erase (89 : Fin 90), A_over j)
  let A_mid : Set (T_mid → PopMember algSizes) := A_bad \ B_bad
  have hsub_traj : (fun ω : ℕ → PopMember algSizes ↦ (S_end.domRestrict ω, T_mid.domRestrict ω)) ⁻¹'
      (A_end ×ˢ A_mid) ⊆ goodTraj := by
    intro ω ⟨hω_end, hω_mid⟩
    rcases hω_mid with ⟨hbad_f, hnotB⟩
    have h0 : ω 0 = m00 := by
      simpa using hω_end ⟨0, by simp [S_end]⟩ (Set.mem_univ _)
    have h1 : ω 1 = m10 := by
      simpa using hω_end ⟨1, by simp [S_end]⟩ (Set.mem_univ _)
    have h639 : ω 639 = m89 := by
      simpa using hω_end ⟨639, by simp [S_end]⟩ (Set.mem_univ _)
    have hbad : ∀ r ∈ I_mid, ω r ∈ badASet := fun r hr ↦
      hbad_f ⟨r, hr⟩ (Set.mem_univ _)
    have hmust : ∀ m ∈ mustHitSet, ∃ r ∈ I_mid, ω r = m := fun m hm ↦ by
      have hmF : m ∈ mustHitF := (Set.Finite.mem_toFinset _).mpr hm
      have hnot_miss : T_mid.domRestrict ω ∉ A_miss m := fun hmem ↦
        hnotB (Or.inl (Set.mem_biUnion hmF hmem))
      by_contra hnone
      push Not at hnone
      refine hnot_miss fun r _ ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hnone r.1 r.2, ?_⟩)
      exact (Set.Finite.mem_toFinset _).mpr (hbad r.1 r.2)
    have hhit : ∀ j : Fin 90, j ≠ 89 → (I_mid.filter fun r ↦ (ω r).comm = j).card ≤ 69 :=
      fun j hj ↦ by
        have hnot_over : T_mid.domRestrict ω ∉ A_over j := fun hmem ↦
          hnotB (Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) hmem))
        have hcard_eq : (Finset.univ.filter fun r : T_mid ↦ (T_mid.domRestrict ω r).comm = j).card =
            (I_mid.filter fun r ↦ (ω r).comm = j).card :=
          Finset.card_bij (fun r _ ↦ r.1) (fun r hr ↦
            Finset.mem_filter.mpr ⟨r.2, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h) fun r hr ↦ by
            rcases Finset.mem_filter.mp hr with ⟨hrI, hc⟩
            exact ⟨⟨r, hrI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
        by_contra hlt
        have hge : 70 ≤ (Finset.univ.filter fun r : T_mid ↦
            (T_mid.domRestrict ω r).comm = j).card := by
          rw [hcard_eq]; omega
        exact hnot_over ⟨fun r ↦ hbad r.1 r.2, hge⟩
    exact ⟨h0, h1, h639, hbad, hmust, hhit⟩
  have hS_card : Fintype.card S_end = 3 := by
    have h1 : Fintype.card S_end = ({0, 1, 639} : Finset ℕ).card := by
      simp [S_end]
    rw [h1]; decide
  have hT_card : Fintype.card T_mid = 637 := by
    have h1 : Fintype.card T_mid = I_mid.card := by
      simp [T_mid]
    rw [h1, card_I_mid]
  have hμ_end : μ_end A_end = (1 / 93 : ℝ≥0∞) ^ 3 := by
    rw [show μ_end = Measure.pi fun _ : S_end ↦ ν from Measure.infinitePi_eq_pi _]
    rw [Measure.pi_pi]
    have hfac : ∀ i : S_end,
        ν {if i.1 = 0 then m00 else if i.1 = 1 then m10 else m89} = (1 / 93 : ℝ≥0∞) := fun i ↦ by
      rw [← Finset.coe_singleton, hν_finset]
      simp
    simp only [hfac, Finset.prod_const, Finset.card_univ, hS_card]
  have hμ_bad : μ_mid A_bad = (90 / 93 : ℝ≥0∞) ^ 637 := by
    rw [show μ_mid = Measure.pi fun _ : T_mid ↦ ν from Measure.infinitePi_eq_pi _]
    rw [Measure.pi_pi, ← hbadAF_coe, hν_finset badAF, card_badA_finset]
    simp [hT_card]
  have hμ_miss : ∀ m ∈ mustHitF, μ_mid (A_miss m) = (89 / 93 : ℝ≥0∞) ^ 637 := fun m hm ↦ by
    have hm_bad : m ∈ badAF :=
      (Set.Finite.mem_toFinset _).mpr ((Set.Finite.mem_toFinset _).mp hm).1
    rw [show μ_mid = Measure.pi fun _ : T_mid ↦ ν from Measure.infinitePi_eq_pi _]
    rw [Measure.pi_pi, hν_finset (badAF.erase m), Finset.card_erase_of_mem hm_bad, card_badA_finset]
    simp [hT_card]
  have hμ_over : ∀ j : Fin 90, μ_mid (A_over j) ≤ (98 / 93 : ℝ≥0∞) ^ 637 / 5 ^ 70 := fun j ↦ by
    let w : PopMember algSizes → ℝ≥0∞ :=
      fun m ↦ if m ∈ badASet then (if m.comm = j then 5 else 1) else 0
    have hsub : A_over j ⊆
        {f : T_mid → PopMember algSizes | (5 : ℝ≥0∞) ^ 70 ≤ ∏ r : T_mid, w (f r)} := by
      intro f ⟨hfb, hfc⟩
      let H := Finset.univ.filter fun r : T_mid ↦ (f r).comm = j
      have hprod_ge : ∏ r : T_mid, w (f r) = (5 : ℝ≥0∞) ^ H.card := by
        calc ∏ r : T_mid, w (f r)
            = (∏ r ∈ H, w (f r)) * ∏ r ∈ Finset.univ \ H, w (f r) := by
              rw [← Finset.prod_sdiff (Finset.subset_univ H), mul_comm]
          _ = (∏ _r ∈ H, (5 : ℝ≥0∞)) * ∏ _r ∈ Finset.univ \ H, (1 : ℝ≥0∞) := by
              congr 1
              · refine Finset.prod_congr rfl fun r hr ↦ ?_
                have hc : (f r).comm = j := (Finset.mem_filter.mp hr).2
                simp only [w, ite_eq_left (hfb r), ite_eq_left hc]
              · refine Finset.prod_congr rfl fun r hr ↦ ?_
                have hnc : (f r).comm ≠ j := by
                  intro hc
                  exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
                simp only [w, ite_eq_left (hfb r), ite_eq_right hnc]
          _ = (5 : ℝ≥0∞) ^ H.card := by simp
      rw [Set.mem_ofPred_eq, hprod_ge]
      exact pow_le_pow_right' (by norm_num : (1 : ℝ≥0∞) ≤ 5) hfc
    have hmarkov : (5 : ℝ≥0∞) ^ 70 * μ_mid (A_over j) ≤
        ∫⁻ f : T_mid → PopMember algSizes, ∏ r : T_mid, w (f r) ∂μ_mid := by
      refine (mul_le_mul_right (measure_mono hsub) _).trans ?_
      exact mul_meas_ge_le_lintegral₀ (measurable_of_countable _).aemeasurable _
    have hint_eq : ∫⁻ f : T_mid → PopMember algSizes, ∏ r : T_mid, w (f r) ∂μ_mid =
        (∫⁻ y : PopMember algSizes, w y ∂ν) ^ 637 := by
      rw [show μ_mid = Measure.pi fun _ : T_mid ↦ ν from Measure.infinitePi_eq_pi _]
      rw [TauCeti.lintegral_fintype_prod_eq_prod _ (fun _ ↦ measurable_of_countable _)]
      simp [hT_card]
    have h1d : ∫⁻ y : PopMember algSizes, w y ∂ν ≤ 98 / 93 := by
      rw [lintegral_fintype]
      have hν_pt : ∀ y : PopMember algSizes, ν {y} = (1 : ℝ≥0∞) / 93 := fun y ↦ by
        rw [← Finset.coe_singleton, hν_finset]; simp
      have hsum_div : ∑ y : PopMember algSizes, w y * ν {y} =
          (∑ y : PopMember algSizes, w y) / 93 := by
        simp_rw [hν_pt, div_eq_mul_inv, one_mul, ← Finset.sum_mul]
      rw [hsum_div]
      refine ENNReal.div_le_div_right ?_ 93
      have hsum_bad : ∑ y : PopMember algSizes, w y =
          ((4 : ℝ≥0∞) * ((badAF.filter fun m ↦ m.comm = j).card : ℝ≥0∞) + 90) := by
        have hzero : ∀ y ∉ badAF, w y = 0 := fun y hy ↦ by
          have hy' : y ∉ badASet := fun h ↦ hy ((Set.Finite.mem_toFinset _).mpr h)
          simp only [w, ite_eq_right hy']
        rw [← Finset.sum_subset (Finset.subset_univ badAF) fun y _ hy ↦ hzero y hy]
        let F := badAF.filter fun m : PopMember algSizes ↦ m.comm = j
        have hF_sub : F ⊆ badAF := Finset.filter_subset _ _
        rw [← Finset.sum_sdiff hF_sub]
        have h1 : ∑ y ∈ badAF \ F, w y = ((badAF \ F).card : ℝ≥0∞) := by
          calc ∑ y ∈ badAF \ F, w y
              = ∑ _y ∈ badAF \ F, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun y hy ↦ by
                have hybF : y ∈ badAF := (Finset.mem_sdiff.mp hy).1
                have hyb : y ∈ badASet := (Set.Finite.mem_toFinset _).mp hybF
                have hync : y.comm ≠ j := fun hc ↦
                  (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hybF, hc⟩)
                simp only [w, ite_eq_left hyb, ite_eq_right hync]
            _ = ((badAF \ F).card : ℝ≥0∞) := by simp
        have h5 : ∑ y ∈ F, w y = (5 : ℝ≥0∞) * (F.card : ℝ≥0∞) := by
          calc ∑ y ∈ F, w y
              = ∑ _y ∈ F, (5 : ℝ≥0∞) := Finset.sum_congr rfl fun y hy ↦ by
                have hy' := Finset.mem_filter.mp hy
                have hyb : y ∈ badASet := (Set.Finite.mem_toFinset _).mp hy'.1
                simp only [w, ite_eq_left hyb, ite_eq_left hy'.2]
            _ = (5 : ℝ≥0∞) * (F.card : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hcard_sdiff : (badAF \ F).card + F.card = 90 := by
          rw [Finset.card_sdiff_of_subset hF_sub]
          have hle : F.card ≤ badAF.card := Finset.card_le_card hF_sub
          rw [card_badA_finset] at hle ⊢
          omega
        have hcast : ((badAF \ F).card : ℝ≥0∞) + (F.card : ℝ≥0∞) = 90 := by
          exact_mod_cast hcard_sdiff
        rw [h1, h5]
        calc ((badAF \ F).card : ℝ≥0∞) + (5 : ℝ≥0∞) * (F.card : ℝ≥0∞)
            = ((badAF \ F).card : ℝ≥0∞) + (1 + 4 : ℝ≥0∞) * (F.card : ℝ≥0∞) := by norm_num
          _ = ((badAF \ F).card : ℝ≥0∞) + (F.card : ℝ≥0∞) + 4 * (F.card : ℝ≥0∞) := by ring
          _ = 90 + 4 * (F.card : ℝ≥0∞) := by rw [hcast]
          _ = 4 * (F.card : ℝ≥0∞) + 90 := add_comm _ _
      rw [hsum_bad]
      have hcard_le : ((badAF.filter fun m ↦ m.comm = j).card : ℝ≥0∞) ≤ 2 := by
        exact_mod_cast card_badA_filter_comm_le j
      calc (4 : ℝ≥0∞) * ((badAF.filter fun m ↦ m.comm = j).card : ℝ≥0∞) + 90
          ≤ (4 : ℝ≥0∞) * 2 + 90 := add_le_add (mul_le_mul_right hcard_le 4) le_rfl
        _ = 98 := by norm_num
    have hmul_le : (5 : ℝ≥0∞) ^ 70 * μ_mid (A_over j) ≤ (98 / 93 : ℝ≥0∞) ^ 637 :=
      hmarkov.trans (hint_eq ▸ pow_le_pow_left' h1d 637)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp)), mul_comm]
    exact hmul_le
  have hmid_ineq : μ_mid A_bad ≤
      μ_mid A_mid + ∑ m ∈ mustHitF, μ_mid (A_miss m) +
        ∑ j ∈ Finset.univ.erase (89 : Fin 90), μ_mid (A_over j) := by
    have hcov : A_bad ⊆ A_mid ∪ B_bad := Set.subset_sdiff_union A_bad B_bad
    have h1 : μ_mid A_bad ≤ μ_mid (A_mid ∪ B_bad) := measure_mono hcov
    have h2 : μ_mid (A_mid ∪ B_bad) ≤ μ_mid A_mid + μ_mid B_bad := measure_union_le _ _
    have h3 : μ_mid B_bad ≤ (∑ m ∈ mustHitF, μ_mid (A_miss m)) +
        ∑ j ∈ Finset.univ.erase (89 : Fin 90), μ_mid (A_over j) := by
      refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
      · exact measure_biUnion_finset_le _ _
      · exact measure_biUnion_finset_le _ _
    exact (h1.trans h2).trans (by
      calc μ_mid A_mid + μ_mid B_bad
          ≤ μ_mid A_mid + ((∑ m ∈ mustHitF, μ_mid (A_miss m)) +
              ∑ j ∈ Finset.univ.erase (89 : Fin 90), μ_mid (A_over j)) :=
            add_le_add_right h3 _
        _ = _ := (add_assoc _ _ _).symm)
  have hreal_mid : (90 / 93 : ℝ) ^ 637 - 88 * (89 / 93 : ℝ) ^ 637 -
      89 * (98 / 93 : ℝ) ^ 637 / 5 ^ 70 ≤ (μ_mid A_mid).toReal := by
    have htoReal : (μ_mid A_bad).toReal ≤ (μ_mid A_mid).toReal +
        (∑ m ∈ mustHitF, μ_mid (A_miss m)).toReal +
        (∑ j ∈ Finset.univ.erase (89 : Fin 90), μ_mid (A_over j)).toReal := by
      have hle := ENNReal.toReal_mono (by
        refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ?_⟩, ?_⟩
        · exact ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
        · exact ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hmid_ineq
      rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
          ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _⟩)
          (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _),
        ENNReal.toReal_add (measure_ne_top _ _)
          (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)] at hle
    have hbad_r : (μ_mid A_bad).toReal = (90 / 93 : ℝ) ^ 637 := by
      rw [hμ_bad]; simp [ENNReal.toReal_pow, ENNReal.toReal_div]
    have hmiss_r : (∑ m ∈ mustHitF, μ_mid (A_miss m)).toReal = 88 * (89 / 93 : ℝ) ^ 637 := by
      rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
      calc ∑ m ∈ mustHitF, (μ_mid (A_miss m)).toReal
          = ∑ _m ∈ mustHitF, ((89 / 93 : ℝ≥0∞) ^ 637).toReal :=
            Finset.sum_congr rfl fun m hm ↦ by rw [hμ_miss m hm]
        _ = 88 * (89 / 93 : ℝ) ^ 637 := by
            rw [Finset.sum_const, card_mustHit_finset, nsmul_eq_mul, ENNReal.toReal_pow,
              ENNReal.toReal_div]
            norm_num
    have hover_r : (∑ j ∈ Finset.univ.erase (89 : Fin 90), μ_mid (A_over j)).toReal ≤
        89 * (98 / 93 : ℝ) ^ 637 / 5 ^ 70 := by
      rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
      have hcard89 : (Finset.univ.erase (89 : Fin 90)).card = 89 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      have hne_top_bound : (98 / 93 : ℝ≥0∞) ^ 637 / 5 ^ 70 ≠ ⊤ :=
        ENNReal.div_ne_top (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by simp))) (by simp)
      calc ∑ j ∈ Finset.univ.erase (89 : Fin 90), (μ_mid (A_over j)).toReal
          ≤ ∑ _j ∈ Finset.univ.erase (89 : Fin 90), ((98 / 93 : ℝ) ^ 637 / 5 ^ 70) :=
            Finset.sum_le_sum fun j _ ↦ by
              have hle := ENNReal.toReal_mono hne_top_bound (hμ_over j)
              simpa [ENNReal.toReal_div, ENNReal.toReal_pow] using hle
        _ = 89 * (98 / 93 : ℝ) ^ 637 / 5 ^ 70 := by
            rw [Finset.sum_const, hcard89, nsmul_eq_mul, mul_div_assoc]; push_cast; rfl
    rw [hbad_r, hmiss_r] at htoReal
    have hlin : ∀ a b c d e : ℝ, a ≤ d + b + c → c ≤ e → a - b - e ≤ d :=
      fun _ _ _ _ _ _ _ ↦ by linarith
    exact hlin _ _ _ _ _ htoReal hover_r
  have hprod_meas : (1 / 93 : ℝ) ^ 3 * ((90 / 93 : ℝ) ^ 637 - 88 * (89 / 93 : ℝ) ^ 637 -
      89 * (98 / 93 : ℝ) ^ 637 / 5 ^ 70) ≤ (idFullMeasure algSizes goodTraj).toReal := by
    have h1 : μ_end A_end * μ_mid A_mid ≤ idFullMeasure algSizes goodTraj := by
      calc μ_end A_end * μ_mid A_mid
          = (μ_end.prod μ_mid) (A_end ×ˢ A_mid) := (Measure.prod_prod A_end A_mid).symm
        _ = ((idFullMeasure algSizes).map
              (fun ω ↦ (S_end.domRestrict ω, T_mid.domRestrict ω))) (A_end ×ˢ A_mid) := by
            rw [hmap_eq]
        _ = idFullMeasure algSizes
              ((fun ω ↦ (S_end.domRestrict ω, T_mid.domRestrict ω)) ⁻¹' (A_end ×ˢ A_mid)) :=
            Measure.map_apply hm_pair (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete)
        _ ≤ idFullMeasure algSizes goodTraj := measure_mono hsub_traj
    have : IsProbabilityMeasure (idFullMeasure algSizes) :=
      isProbabilityMeasure_idFullMeasure algSizes ⟨0, by rw [algSizes_zero]; omega⟩
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rw [ENNReal.toReal_mul, hμ_end] at h2
    have hμ_end_r : ((1 / 93 : ℝ≥0∞) ^ 3).toReal = (1 / 93 : ℝ) ^ 3 := by
      simp [ENNReal.toReal_pow]
    rw [hμ_end_r] at h2
    exact (mul_le_mul_of_nonneg_left hreal_mid (by positivity)).trans h2
  have hfin : idFullMeasure algSizes goodTraj ≠ ⊤ := by
    have : IsProbabilityMeasure (idFullMeasure algSizes) :=
      isProbabilityMeasure_idFullMeasure algSizes ⟨0, by rw [algSizes_zero]; omega⟩
    exact measure_ne_top _ _
  have hlt_real : (1 / 10 ^ 19 : ℝ) < (idFullMeasure algSizes goodTraj).toReal :=
    lt_of_lt_of_le prob_arith_ineq hprod_meas
  rw [← ENNReal.ofReal_toReal hfin]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) hlt_real)).mpr hlt_real

end GoodTrajectory

end Papers.arxiv_2309_12687
