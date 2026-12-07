module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuling Yan, Yuxin Chen, Jianqing
   Fan, "Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning",
   arXiv:2304.07278v2, https://arxiv.org/abs/2304.07278v2, DOI:
   https://doi.org/10.1287/moor.2024.0538. Original paper copyright (c) 2023–2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07278.FiniteHorizonMDP
public import Papers.arxiv_2304_07278.EmpiricalOccupancy
public import Papers.arxiv_2304_07278.AugmentedMDP

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stage 1.1 Empirical Occupancy Estimation and Lemma 4

Formalization of Stage 1.1 of the reward-agnostic exploration algorithm and Lemma 4
(`lemma:occupancy`, `eq:d-error`, `eq:e-sum-zeta`) from `arXiv:2304.07278` under
standard Lean axioms:

1. **Initial empirical distribution and mixture-of-policies episodes**:
   `initEmpStateDist`, `mixEpisodePMF`, `mixStepStateActionPMF`, `mixStepTriplePMF`, and
   `stageOneRoundTriplePMF_eq_iid_episodePMF`.
2. **Stage 1.1 sequential data model and error decomposition**:
   `stageOneOnePMF` (`stageOneOnePrefixPMF`), `stageOneOnePKernel`, `stageOneOneEmpOcc`,
   `stageOneOneEmpMeanOcc`, `stageOneOneExplorePolicy`, `StageOneOneEnv`, `stageOneOneEnv`, and
   `stageOneOneLowVisitErr`.
3. **High-probability occupancy guarantee (`lemma_occupancy_explicit` and `lemma_occupancy`)**:
   sequential prefix union-bound induction combining Bernstein concentration for `initEmpStateDist`,
   visit counts `N_j(s, a)`, and post-threshold transition deviations `β`.

## Source correspondence

- `algorithm.tex`: Stage 1.1.
- `analysis.tex`: Lemma 4, Section 6.3 (ll. 446–949).

## Formalization Notes

None (the inductive telescoping identity retains the initial-state error omitted in
`analysis.tex` l. 559 and bounds it within the `(1 / 2) * d` and `ξ / (8 * N)` budget).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2304_07278

/-! ### 1. Initial empirical distribution and mixture-of-policies episodes -/

section InitAndMixture

/-- Initial empirical state distribution `d̂_0(s) = (1 / N) * ∑ n, 𝟙{s₀ n = s}`. -/
def initEmpStateDist {N : ℕ} {S : Type*} [DecidableEq S] (s₀ : Fin N → S) (s : S) : ℝ :=
  ((Finset.univ.filter fun n : Fin N ↦ s₀ n = s).card : ℝ) / (N : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.initEmpStateDist`. -/
theorem initEmpStateDist_def {N : ℕ} {S : Type*} [DecidableEq S] (s₀ : Fin N → S) :
    initEmpStateDist s₀ = fun s ↦
      ((Finset.univ.filter fun n : Fin N ↦ s₀ n = s).card : ℝ) / (N : ℝ) := by rfl

/-- Evaluation formula for `Papers.arxiv_2304_07278.initEmpStateDist`. -/
@[simp, grind =]
theorem initEmpStateDist_apply {N : ℕ} {S : Type*} [DecidableEq S] (s₀ : Fin N → S) (s : S) :
    initEmpStateDist s₀ s =
      ((Finset.univ.filter fun n : Fin N ↦ s₀ n = s).card : ℝ) / (N : ℝ) := by rfl

/-- Nonnegativity of `initEmpStateDist`. -/
theorem initEmpStateDist_nonneg {N : ℕ} {S : Type*} [DecidableEq S] (s₀ : Fin N → S) (s : S) :
    0 ≤ initEmpStateDist s₀ s := by
  rw [initEmpStateDist_apply]; positivity

/-- Indicator-sum representation of `initEmpStateDist`. -/
theorem initEmpStateDist_eq_sum_ite {N : ℕ} {S : Type*} [DecidableEq S] (s₀ : Fin N → S)
    (s : S) :
    initEmpStateDist s₀ s = (∑ n : Fin N, if s₀ n = s then (1 : ℝ) else 0) / (N : ℝ) := by
  rw [initEmpStateDist_apply, Finset.card_filter, Nat.cast_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- `initEmpStateDist` sums to `1` whenever `1 ≤ N`. -/
theorem sum_initEmpStateDist_eq_one {N : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hN : 1 ≤ N) (s₀ : Fin N → S) : ∑ s : S, initEmpStateDist s₀ s = 1 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [initEmpStateDist_eq_sum_ite]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [hNr]

/-- Episode distribution induced by sampling a deterministic policy `π ~ μ` once per episode and
executing `π` throughout the horizon. -/
def mixEpisodePMF {H : ℕ} {S A : Type*} (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (μ : PMF (Fin H → S → A)) : PMF ((Fin (H + 1) → S) × (Fin H → A)) :=
  μ.bind fun π ↦ episodePMF P ρ (detToMarkovPolicy π)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.mixEpisodePMF`. -/
theorem mixEpisodePMF_def {H : ℕ} {S A : Type*} (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (μ : PMF (Fin H → S → A)) :
    mixEpisodePMF P ρ μ = μ.bind fun π ↦ episodePMF P ρ (detToMarkovPolicy π) := by rfl

/-- Marginal step-`h` state-action `PMF` under `mixEpisodePMF`. -/
def mixStepStateActionPMF {H : ℕ} {S A : Type*} (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (μ : PMF (Fin H → S → A)) (h : Fin H) : PMF (S × A) :=
  (mixEpisodePMF P ρ μ).map fun τ ↦ (τ.1 h.castSucc, τ.2 h)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.mixStepStateActionPMF`. -/
theorem mixStepStateActionPMF_def {H : ℕ} {S A : Type*} (P : Fin H → S → A → PMF S)
    (ρ : PMF S) (μ : PMF (Fin H → S → A)) (h : Fin H) :
    mixStepStateActionPMF P ρ μ h =
      (mixEpisodePMF P ρ μ).map fun τ ↦ (τ.1 h.castSucc, τ.2 h) := by rfl

/-- Marginal step-`h` `(s_h, a_h, s_{h+1})` transition triple `PMF` under `mixEpisodePMF`. -/
def mixStepTriplePMF {H : ℕ} {S A : Type*} (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (μ : PMF (Fin H → S → A)) (h : Fin H) : PMF (S × A × S) :=
  (mixEpisodePMF P ρ μ).map fun τ ↦ (τ.1 h.castSucc, τ.2 h, τ.1 h.succ)

/-- Definitional unfolding of `Papers.arxiv_2304_07278.mixStepTriplePMF`. -/
theorem mixStepTriplePMF_def {H : ℕ} {S A : Type*} (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (μ : PMF (Fin H → S → A)) (h : Fin H) :
    mixStepTriplePMF P ρ μ h =
      (mixEpisodePMF P ρ μ).map fun τ ↦ (τ.1 h.castSucc, τ.2 h, τ.1 h.succ) := by rfl

private lemma pmf_bind_toReal_fin {α β : Type*} [Fintype α] (p : PMF α) (f : α → PMF β)
    (b : β) : ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (f a) b)]
  simp [ENNReal.toReal_mul]

/-- Exact marginal occupancy formula: under `mixEpisodePMF P ρ μ`, the probability of `(s, a)` at
step `h` equals `∑ π, (μ π).toReal * detOcc P ρ π h s a`. -/
theorem mixStepStateActionPMF_apply_toReal {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] (P : Fin H → S → A → PMF S) (ρ : PMF S) (μ : PMF (Fin H → S → A))
    (h : Fin H) (s : S) (a : A) :
    (mixStepStateActionPMF P ρ μ h (s, a)).toReal =
      ∑ π : Fin H → S → A, (μ π).toReal * detOcc P ρ π h s a := by
  rw [mixStepStateActionPMF_def, mixEpisodePMF_def, PMF.map_bind, pmf_bind_toReal_fin]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [detOcc_def, occ_eq_map_episodePMF]

private lemma pmfPi_bind_pmfPi {ι : Type*} [Fintype ι] [DecidableEq ι] {α β : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] (p : ∀ i, PMF (α i))
    (k : ∀ i, α i → PMF (β i)) :
    (pmfPi p).bind (fun a ↦ pmfPi fun i ↦ k i (a i)) = pmfPi fun i ↦ (p i).bind (k i) := by
  ext1 b
  rw [PMF.bind_apply, tsum_fintype, pmfPi_apply]
  simp_rw [pmfPi_apply, PMF.bind_apply, tsum_fintype, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i a_i ↦ p i a_i * k i a_i (b i)).symm

/-- Selecting `(saVec n).1, (saVec n).2` from an independent transition-table sample `Z`
distributed as `pmfPi` across `(s, a, n)` yields independent draws `q (saVec n).1 (saVec n).2`. -/
theorem pmfPi_map_eval_pair {N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (q : S → A → PMF S) (saVec : Fin N → S × A) :
    ((pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin N ↦ q s a).map
        fun Z n ↦ Z (saVec n).1 (saVec n).2 n) =
      pmfPi fun n : Fin N ↦ q (saVec n).1 (saVec n).2 := by
  classical
  ext1 y
  rw [PMF.map_apply, tsum_fintype, pmfPi_apply]
  let φ : (S → A → Fin N → S) ≃ (S × A × Fin N → S) :=
    ⟨fun Z x ↦ Z x.1 x.2.1 x.2.2, fun W s a n ↦ W (s, a, n), fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine (Fintype.sum_equiv φ _
    (fun W ↦ ∏ x : S × A × Fin N,
      if x.1 = (saVec x.2.2).1 ∧ x.2.1 = (saVec x.2.2).2 then
        (if y x.2.2 = W x then q x.1 x.2.1 (W x) else 0)
      else q x.1 x.2.1 (W x)) fun Z ↦ ?_).trans ?_
  · have hprod : (pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin N ↦ q s a) Z =
        ∏ x : S × A × Fin N, q x.1 x.2.1 (Z x.1 x.2.1 x.2.2) := by
      simp_rw [pmfPi_apply, Fintype.prod_prod_type]
    by_cases hy : y = fun n ↦ Z (saVec n).1 (saVec n).2 n
    · simp only [hy, ↓reduceIte, hprod]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      split_ifs with h1 h2
      · rfl
      · exact absurd (by dsimp [φ]; rw [h1.1, h1.2]) h2
      · rfl
    · simp only [hy, ↓reduceIte]
      obtain ⟨n₀, hn₀⟩ : ∃ n : Fin N, y n ≠ Z (saVec n).1 (saVec n).2 n := by
        by_contra! hall; exact hy (funext hall)
      let x₀ : S × A × Fin N := ((saVec n₀).1, (saVec n₀).2, n₀)
      exact (Finset.prod_eq_zero (Finset.mem_univ x₀) (by
        simp only [x₀, φ, Equiv.coe_fn_mk, true_and, hn₀, ↓reduceIte])).symm
  · rw [← Fintype.prod_sum fun (x : S × A × Fin N) (w : S) ↦
      if x.1 = (saVec x.2.2).1 ∧ x.2.1 = (saVec x.2.2).2 then
        (if y x.2.2 = w then q x.1 x.2.1 w else 0)
      else q x.1 x.2.1 w]
    have hfac (x : S × A × Fin N) :
        (∑ w : S, if x.1 = (saVec x.2.2).1 ∧ x.2.1 = (saVec x.2.2).2 then
          (if y x.2.2 = w then q x.1 x.2.1 w else 0) else q x.1 x.2.1 w) =
        if x.1 = (saVec x.2.2).1 ∧ x.2.1 = (saVec x.2.2).2 then
          q (saVec x.2.2).1 (saVec x.2.2).2 (y x.2.2) else 1 := by
      by_cases hx : x.1 = (saVec x.2.2).1 ∧ x.2.1 = (saVec x.2.2).2
      · simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, eq_comm (a := y x.2.2)]
        simp [hx.1, hx.2]
      · simp only [hx, ↓reduceIte]; exact (tsum_fintype _).symm.trans (q x.1 x.2.1).tsum_coe
    simp_rw [hfac, Fintype.prod_prod_type]
    rw [Finset.prod_comm]
    refine (Finset.prod_congr rfl fun _ _ ↦ Finset.prod_comm).trans ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [Finset.prod_eq_single (saVec n).2]
    · rw [Finset.prod_eq_single (saVec n).1] <;> simp +contextual [eq_comm]
    · intro a _ ha; exact Finset.prod_eq_one fun s _ ↦ by simp [ha]
    · simp

private lemma episodePMF_map_triple_eq_bind {H : ℕ} {S A : Type*} (P : Fin H → S → A → PMF S)
    (ρ : PMF S) (π : Fin H → S → PMF A) (j : Fin H) :
    ((episodePMF P ρ π).map fun τ ↦ (τ.1 j.castSucc, τ.2 j, τ.1 j.succ)) =
      ((episodePMF P ρ π).map fun τ ↦ (τ.1 j.castSucc, τ.2 j)).bind fun sa ↦
        (P j sa.1 sa.2).map fun s' ↦ (sa.1, sa.2, s') := by
  have hk : j.val + 1 ≤ H := j.isLt
  let proj : ∀ {m : ℕ}, j.val + 1 ≤ m →
      (Fin (m + 1) → S) × (Fin m → A) → (Fin (j.val + 2) → S) × (Fin (j.val + 1) → A) :=
    fun h τ ↦ (fun i ↦ τ.1 (Fin.castLE (Nat.succ_le_succ h) i), fun i ↦ τ.2 (Fin.castLE h i))
  have hproj : ∀ (m : ℕ) (hm : m ≤ H) (h : j.val + 1 ≤ m),
      (episodePrefixPMF P ρ π m hm).map (proj h) = episodePrefixPMF P ρ π (j.val + 1) hk := by
    intro m hm h
    induction m, h using Nat.le_induction with
    | base => exact PMF.map_id _
    | succ m hle ih =>
      rw [episodePrefixPMF_succ, PMF.map_bind]
      have hsub : ∀ τ : (Fin (m + 1) → S) × (Fin m → A),
          ((π ⟨m, hm⟩ (τ.1 (Fin.last m))).bind fun a ↦
            (P ⟨m, hm⟩ (τ.1 (Fin.last m)) a).map fun sNext ↦
              (Fin.snoc τ.1 sNext, Fin.snoc τ.2 a)).map (proj (Nat.le_succ_of_le hle)) =
            PMF.pure (proj hle τ) := fun τ ↦ by
        rw [PMF.map_bind]
        have hconst : ∀ a : A, ((P ⟨m, hm⟩ (τ.1 (Fin.last m)) a).map fun sNext ↦
            (Fin.snoc τ.1 sNext, Fin.snoc τ.2 a)).map (proj (Nat.le_succ_of_le hle)) =
            PMF.pure (proj hle τ) := fun a ↦ by
          rw [PMF.map_comp]
          have hfn : (proj (Nat.le_succ_of_le hle) ∘
              fun sNext ↦ (Fin.snoc τ.1 sNext, Fin.snoc τ.2 a)) =
              Function.const S (proj hle τ) := funext fun sNext ↦
            Prod.ext (funext fun i ↦ by
              dsimp [proj]
              rw [show Fin.castLE (Nat.succ_le_succ (Nat.le_succ_of_le hle)) i =
                  (Fin.castLE (Nat.succ_le_succ hle) i).castSucc from Fin.ext rfl,
                Fin.snoc_castSucc])
              (funext fun i ↦ by
                dsimp [proj]
                rw [show Fin.castLE (Nat.le_succ_of_le hle) i =
                    (Fin.castLE hle i).castSucc from Fin.ext rfl, Fin.snoc_castSucc])
          rw [hfn, PMF.map_const]
        simp_rw [hconst, PMF.bind_const]
      simp_rw [hsub]
      exact (PMF.bind_pure_comp _ _).trans (ih (Nat.le_of_succ_le hm))
  have hL : (fun τ : (Fin (H + 1) → S) × (Fin H → A) ↦ (τ.1 j.castSucc, τ.2 j, τ.1 j.succ)) =
      (fun τ' : (Fin (j.val + 2) → S) × (Fin (j.val + 1) → A) ↦
        (τ'.1 (Fin.last j.val).castSucc, τ'.2 (Fin.last j.val), τ'.1 (Fin.last (j.val + 1)))) ∘
        proj hk :=
    funext fun τ ↦ Prod.ext (congr_arg τ.1 (Fin.ext rfl))
      (Prod.ext (congr_arg τ.2 (Fin.ext rfl)) (congr_arg τ.1 (Fin.ext rfl)))
  have hR : (fun τ : (Fin (H + 1) → S) × (Fin H → A) ↦ (τ.1 j.castSucc, τ.2 j)) =
      (fun τ' : (Fin (j.val + 2) → S) × (Fin (j.val + 1) → A) ↦
        (τ'.1 (Fin.last j.val).castSucc, τ'.2 (Fin.last j.val))) ∘ proj hk :=
    funext fun τ ↦ Prod.ext (congr_arg τ.1 (Fin.ext rfl)) (congr_arg τ.2 (Fin.ext rfl))
  rw [hL, hR, ← PMF.map_comp, ← PMF.map_comp, episodePMF_def, hproj H le_rfl hk,
    episodePrefixPMF_succ, PMF.map_bind, PMF.map_bind, PMF.bind_bind]
  refine congr_arg _ (funext fun τ' ↦ ?_)
  rw [PMF.map_bind, PMF.map_bind, PMF.bind_bind]
  refine congr_arg _ (funext fun a' ↦ ?_)
  rw [PMF.map_comp, PMF.map_comp]
  have h1 : (fun τ₁ : (Fin (j.val + 2) → S) × (Fin (j.val + 1) → A) ↦
      (τ₁.1 (Fin.last j.val).castSucc, τ₁.2 (Fin.last j.val), τ₁.1 (Fin.last (j.val + 1)))) ∘
      (fun sNext ↦ (Fin.snoc τ'.1 sNext, Fin.snoc τ'.2 a')) =
      fun sNext ↦ (τ'.1 (Fin.last j.val), a', sNext) :=
    funext fun sNext ↦ by simp
  have h3 : (fun τ₁ : (Fin (j.val + 2) → S) × (Fin (j.val + 1) → A) ↦
      (τ₁.1 (Fin.last j.val).castSucc, τ₁.2 (Fin.last j.val))) ∘
      (fun sNext ↦ (Fin.snoc τ'.1 sNext, Fin.snoc τ'.2 a')) =
      Function.const S (τ'.1 (Fin.last j.val), a') :=
    funext fun sNext ↦ by simp
  rw [h1, h3, PMF.map_const, PMF.pure_bind]

/-- Exact i.i.d. episode equivalence for Stage 1.1 round `j`: sampling `(sVec, aVec)` i.i.d. from
`mixStepStateActionPMF` and independently `Z : S → A → Fin N → S` from `P j`, and forming
`(sVec n, aVec n, Z (sVec n) (aVec n) n)`, produces `N` i.i.d. marginal transition triples
`mixStepTriplePMF P ρ μ j`. -/
theorem stageOneRoundTriplePMF_eq_iid_episodePMF {H N : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (μ : PMF (Fin H → S → A)) (j : Fin H) :
    (pmfPi fun _ : Fin N ↦ mixStepStateActionPMF P ρ μ j).bind (fun saVec ↦
      (pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin N ↦ P j s a).map fun Z n ↦
        ((saVec n).1, (saVec n).2, Z (saVec n).1 (saVec n).2 n)) =
    pmfPi fun _ : Fin N ↦ mixStepTriplePMF P ρ μ j := by
  have hinner : (fun saVec : Fin N → S × A ↦
      ((pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin N ↦ P j s a).map
        fun Z n ↦ ((saVec n).1, (saVec n).2, Z (saVec n).1 (saVec n).2 n))) =
      fun saVec ↦ pmfPi fun n : Fin N ↦ (P j (saVec n).1 (saVec n).2).map fun s' ↦
        ((saVec n).1, (saVec n).2, s') := funext fun saVec ↦ by
    have hcomp : (fun (Z : S → A → Fin N → S) (n : Fin N) ↦
          ((saVec n).1, (saVec n).2, Z (saVec n).1 (saVec n).2 n)) =
        (fun sNext n ↦ ((saVec n).1, (saVec n).2, sNext n)) ∘
          fun Z n ↦ Z (saVec n).1 (saVec n).2 n := rfl
    rw [hcomp, ← PMF.map_comp, pmfPi_map_eval_pair]
    ext1 y
    rw [PMF.map_apply, tsum_fintype, pmfPi_apply]
    simp_rw [PMF.map_apply, tsum_fintype]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun sNext _ ↦ ?_
    by_cases h : y = fun n ↦ ((saVec n).1, (saVec n).2, sNext n)
    · simp [h, pmfPi_apply]
    · simp only [h, ↓reduceIte]
      obtain ⟨n₀, hn₀⟩ : ∃ n, y n ≠ ((saVec n).1, (saVec n).2, sNext n) := by
        by_contra! hall; exact h (funext hall)
      exact (Finset.prod_eq_zero (Finset.mem_univ n₀) (by simp [hn₀])).symm
  rw [hinner, pmfPi_bind_pmfPi (p := fun _ : Fin N ↦ mixStepStateActionPMF P ρ μ j)
    (k := fun _ sa ↦ (P j sa.1 sa.2).map fun s' ↦ (sa.1, sa.2, s'))]
  refine congr_arg _ (funext fun _ ↦ ?_)
  rw [mixStepStateActionPMF_def, mixStepTriplePMF_def, mixEpisodePMF_def, PMF.map_bind,
    PMF.map_bind, PMF.bind_bind]
  refine congr_arg _ (funext fun π ↦ ?_)
  exact (episodePMF_map_triple_eq_bind P ρ (detToMarkovPolicy π) j).symm

end InitAndMixture

/-! ### 2. Stage 1.1 sequential data model and error decomposition -/

section StageOneOneModel

/-- Data sampled in a single Stage 1.1 round: `(sVec, aVec, Z)` where `Z s a n` is a draw from
`P j s a`. -/
abbrev StageOneRound (S A : Type*) (N : ℕ) :=
  (Fin N → S) × (Fin N → A) × (S → A → Fin N → S)

/-- Sequential Stage 1.1 prefix state after initialization `s₀` and `k` exploration rounds. -/
abbrev StageOneOnePrefix (N : ℕ) (S A : Type*) (k : ℕ) :=
  (Fin N → S) × (Fin k → StageOneRound S A N)

/-- Complete Stage 1.1 data `(s₀, rounds)` across `H - 1` exploration rounds. -/
abbrev StageOneOneData (H N : ℕ) (S A : Type*) :=
  StageOneOnePrefix N S A (H - 1)

/-- Thresholded empirical transition kernel induced by a `k`-round prefix, zero-padded beyond
step `k`. -/
def prefixPKernel {H N k : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (rounds : Fin k → StageOneRound S A N) : Fin H → S → A → S → ℝ :=
  fun j ↦ if hj : j.val < k then
    let r := rounds ⟨j.val, hj⟩
    threshEmpiricalKernel ξ r.1 r.2.1 (fun n ↦ r.2.2 (r.1 n) (r.2.1 n) n)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2304_07278.prefixPKernel`. -/
theorem prefixPKernel_def {H N k : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (rounds : Fin k → StageOneRound S A N) :
    prefixPKernel (H := H) ξ rounds =
      fun j ↦ if hj : j.val < k then
        let r := rounds ⟨j.val, hj⟩
        threshEmpiricalKernel ξ r.1 r.2.1 (fun n ↦ r.2.2 (r.1 n) (r.2.1 n) n)
      else 0 := by rfl

/-- Evaluation of `Papers.arxiv_2304_07278.prefixPKernel` for `j.val < k`. -/
theorem prefixPKernel_lt {H N k : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (rounds : Fin k → StageOneRound S A N) {j : Fin H} (hj : j.val < k) :
    prefixPKernel ξ rounds j =
      let r := rounds ⟨j.val, hj⟩
      threshEmpiricalKernel ξ r.1 r.2.1 (fun n ↦ r.2.2 (r.1 n) (r.2.1 n) n) := by
  simp only [prefixPKernel, hj, ↓reduceDIte]

/-- Evaluation of `Papers.arxiv_2304_07278.prefixPKernel` for `k ≤ j.val`. -/
theorem prefixPKernel_ge {H N k : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (rounds : Fin k → StageOneRound S A N) {j : Fin H} (hj : k ≤ j.val) :
    prefixPKernel ξ rounds j = 0 := by
  simp only [prefixPKernel, not_lt.mpr hj, ↓reduceDIte]

/-- Nonnegativity of `prefixPKernel`. -/
theorem prefixPKernel_nonneg {H N k : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (rounds : Fin k → StageOneRound S A N) (j : Fin H) (s : S) (a : A) (s' : S) :
    0 ≤ prefixPKernel ξ rounds j s a s' := by
  dsimp only [prefixPKernel]; split_ifs
  · exact threshEmpiricalKernel_nonneg _ _ _ _ _ _ _
  · exact le_rfl

private lemma sum_prefixPKernel_le_one {H N k : ℕ} {S A : Type*} [Fintype S]
    [DecidableEq S] [DecidableEq A] {ξ : ℝ} (hξ : 0 ≤ ξ)
    (rounds : Fin k → StageOneRound S A N) (j : Fin H) (s : S) (a : A) :
    ∑ s' : S, prefixPKernel ξ rounds j s a s' ≤ 1 := by
  dsimp only [prefixPKernel]; split_ifs
  · exact sum_threshEmpiricalKernel_le_one hξ _ _ _ _ _
  · simp

/-- Unconditional substochasticity of `prefixPKernel` for any `ξ : ℝ`. -/
theorem sum_prefixPKernel_le_one_all {H N k : ℕ} {S A : Type*} [Fintype S]
    [DecidableEq S] [DecidableEq A] (ξ : ℝ)
    (rounds : Fin k → StageOneRound S A N) (j : Fin H) (s : S) (a : A) :
    ∑ s' : S, prefixPKernel ξ rounds j s a s' ≤ 1 := by
  dsimp only [prefixPKernel]; split_ifs
  · exact sum_threshEmpiricalKernel_le_one_all ξ _ _ _ _ _
  · simp

private lemma prefixPKernel_snoc_lt {H N k : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (rounds : Fin k → StageOneRound S A N) (r : StageOneRound S A N)
    {j : Fin H} (hj : j.val < k) :
    prefixPKernel (H := H) ξ (Fin.snoc rounds r) j = prefixPKernel ξ rounds j := by
  have hj1 : j.val < k + 1 := Nat.lt_succ_of_lt hj
  simp only [prefixPKernel, hj, hj1, ↓reduceDIte]
  rw [show (⟨j.val, hj1⟩ : Fin (k + 1)) = (⟨j.val, hj⟩ : Fin k).castSucc from Fin.ext rfl,
    Fin.snoc_castSucc]

/-- Stage 1.1 empirical transition kernel `P̂_h(s' | s, a)`. -/
def stageOneOnePKernel {H N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (data : StageOneOneData H N S A) : Fin H → S → A → S → ℝ :=
  prefixPKernel ξ data.2

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneOnePKernel`. -/
theorem stageOneOnePKernel_def {H N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (data : StageOneOneData H N S A) :
    stageOneOnePKernel ξ data = prefixPKernel ξ data.2 := by rfl

/-- Evaluation of `Papers.arxiv_2304_07278.stageOneOnePKernel` for `j.val < H - 1`. -/
theorem stageOneOnePKernel_lt {H N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (data : StageOneOneData H N S A) {j : Fin H} (hj : j.val < H - 1) :
    stageOneOnePKernel ξ data j =
      let r := data.2 ⟨j.val, hj⟩
      threshEmpiricalKernel ξ r.1 r.2.1 (fun n ↦ r.2.2 (r.1 n) (r.2.1 n) n) :=
  prefixPKernel_lt ξ data.2 hj

/-- Evaluation of `Papers.arxiv_2304_07278.stageOneOnePKernel` for `H - 1 ≤ j.val`. -/
theorem stageOneOnePKernel_ge {H N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (data : StageOneOneData H N S A) {j : Fin H} (hj : H - 1 ≤ j.val) :
    stageOneOnePKernel ξ data j = 0 :=
  prefixPKernel_ge ξ data.2 hj

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.stageOneOnePKernel`. -/
@[simp, grind =]
theorem stageOneOnePKernel_apply {H N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (data : StageOneOneData H N S A) (j : Fin H) (s : S) (a : A) (s' : S) :
    stageOneOnePKernel ξ data j s a s' =
      if hj : j.val < H - 1 then
        let r := data.2 ⟨j.val, hj⟩
        threshEmpiricalKernel ξ r.1 r.2.1 (fun n ↦ r.2.2 (r.1 n) (r.2.1 n) n) s a s'
      else 0 := by
  dsimp only [stageOneOnePKernel, prefixPKernel]; split_ifs <;> rfl

/-- Nonnegativity of `stageOneOnePKernel`. -/
theorem stageOneOnePKernel_nonneg {H N : ℕ} {S A : Type*} [DecidableEq S] [DecidableEq A]
    (ξ : ℝ) (data : StageOneOneData H N S A) (j : Fin H) (s : S) (a : A) (s' : S) :
    0 ≤ stageOneOnePKernel ξ data j s a s' :=
  prefixPKernel_nonneg ξ data.2 j s a s'

/-- Substochasticity of `stageOneOnePKernel` for `0 ≤ ξ`. -/
theorem sum_stageOneOnePKernel_le_one {H N : ℕ} {S A : Type*} [Fintype S]
    [DecidableEq S] [DecidableEq A] {ξ : ℝ} (hξ : 0 ≤ ξ) (data : StageOneOneData H N S A)
    (j : Fin H) (s : S) (a : A) :
    ∑ s' : S, stageOneOnePKernel ξ data j s a s' ≤ 1 :=
  sum_prefixPKernel_le_one hξ data.2 j s a

/-- Unconditional substochasticity of `stageOneOnePKernel` for any `ξ : ℝ`. -/
theorem sum_stageOneOnePKernel_le_one_all {H N : ℕ} {S A : Type*} [Fintype S]
    [DecidableEq S] [DecidableEq A] (ξ : ℝ) (data : StageOneOneData H N S A)
    (j : Fin H) (s : S) (a : A) :
    ∑ s' : S, stageOneOnePKernel ξ data j s a s' ≤ 1 :=
  sum_prefixPKernel_le_one_all ξ data.2 j s a

/-- Stage 1.1 empirical occupancy `d̂_h^π(s, a)` via `initEmpStateDist` and
`stageOneOnePKernel`. -/
def stageOneOneEmpOcc {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (ξ : ℝ) (data : StageOneOneData H N S A)
    (π : Fin H → S → A) (h : Fin H) (s : S) (a : A) : ℝ :=
  empOcc (initEmpStateDist data.1) (stageOneOnePKernel ξ data) π h s a

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneOneEmpOcc`. -/
theorem stageOneOneEmpOcc_def {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (ξ : ℝ) (data : StageOneOneData H N S A) :
    stageOneOneEmpOcc ξ data =
      empOcc (initEmpStateDist data.1) (stageOneOnePKernel ξ data) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.stageOneOneEmpOcc`. -/
@[simp, grind =]
theorem stageOneOneEmpOcc_apply {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (ξ : ℝ) (data : StageOneOneData H N S A)
    (π : Fin H → S → A) (h : Fin H) (s : S) (a : A) :
    stageOneOneEmpOcc ξ data π h s a =
      empOcc (initEmpStateDist data.1) (stageOneOnePKernel ξ data) π h s a := by rfl

/-- Nonnegativity of `stageOneOneEmpOcc`. -/
theorem stageOneOneEmpOcc_nonneg {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (ξ : ℝ) (data : StageOneOneData H N S A)
    (π : Fin H → S → A) (h : Fin H) (s : S) (a : A) :
    0 ≤ stageOneOneEmpOcc ξ data π h s a :=
  empOcc_nonneg π (initEmpStateDist_nonneg data.1) (stageOneOnePKernel_nonneg ξ data) h s a

/-- Total Stage 1.1 empirical occupancy at step `h` is at most `1` for `1 ≤ N` and `0 ≤ ξ`. -/
theorem sum_stageOneOneEmpOcc_le_one {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (hN : 1 ≤ N) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) (h : Fin H) :
    ∑ s : S, ∑ a : A, stageOneOneEmpOcc ξ data π h s a ≤ 1 :=
  sum_empOcc_le_one π (initEmpStateDist_nonneg data.1) (sum_initEmpStateDist_eq_one hN data.1).le
    (stageOneOnePKernel_nonneg ξ data) (sum_stageOneOnePKernel_le_one hξ data) h

/-- Step-`h` exploration policy distribution `μ̂^h` returned by `algSubroutineStepDP`. -/
def stageOneOneExplorePolicy {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) (h : Fin H) : PMF (Fin H → S → A) :=
  algSubroutineStepDP K (initEmpStateDist data.1) (stageOneOnePKernel ξ data)
    (stageOneOnePKernel_nonneg ξ data) (sum_stageOneOnePKernel_le_one_all ξ data) h

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneOneExplorePolicy`. -/
theorem stageOneOneExplorePolicy_def {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) (h : Fin H) :
    stageOneOneExplorePolicy K ξ data h =
      algSubroutineStepDP K (initEmpStateDist data.1) (stageOneOnePKernel ξ data)
        (stageOneOnePKernel_nonneg ξ data) (sum_stageOneOnePKernel_le_one_all ξ data) h := by
  rfl

/-- Expected empirical occupancy `E_{π ~ μ̂^h}[d̂_h^π(s, a)]` under the step-`h` exploration
mixture. -/
def stageOneOneEmpMeanOcc {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) (h : Fin H) (s : S) (a : A) : ℝ :=
  ∑ π : Fin H → S → A,
    (stageOneOneExplorePolicy K ξ data h π).toReal * stageOneOneEmpOcc ξ data π h s a

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneOneEmpMeanOcc`. -/
theorem stageOneOneEmpMeanOcc_def {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) :
    stageOneOneEmpMeanOcc K ξ data = fun h s a ↦
      ∑ π : Fin H → S → A,
        (stageOneOneExplorePolicy K ξ data h π).toReal * stageOneOneEmpOcc ξ data π h s a := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2304_07278.stageOneOneEmpMeanOcc`. -/
@[simp, grind =]
theorem stageOneOneEmpMeanOcc_apply {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) (h : Fin H) (s : S) (a : A) :
    stageOneOneEmpMeanOcc K ξ data h s a =
      ∑ π : Fin H → S → A,
        (stageOneOneExplorePolicy K ξ data h π).toReal * stageOneOneEmpOcc ξ data π h s a := by
  rfl

/-- Nonnegativity of `stageOneOneEmpMeanOcc`. -/
theorem stageOneOneEmpMeanOcc_nonneg {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) (h : Fin H) (s : S) (a : A) :
    0 ≤ stageOneOneEmpMeanOcc K ξ data h s a :=
  Finset.sum_nonneg fun π _ ↦
    mul_nonneg ENNReal.toReal_nonneg (stageOneOneEmpOcc_nonneg ξ data π h s a)

/-- Total expected Stage 1.1 empirical occupancy at step `h` is at most `1`. -/
theorem sum_stageOneOneEmpMeanOcc_le_one {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (hN : 1 ≤ N) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (data : StageOneOneData H N S A) (h : Fin H) :
    ∑ s : S, ∑ a : A, stageOneOneEmpMeanOcc K ξ data h s a ≤ 1 := by
  simp_rw [stageOneOneEmpMeanOcc_apply]
  calc ∑ s : S, ∑ a : A, ∑ π : Fin H → S → A,
          (stageOneOneExplorePolicy K ξ data h π).toReal * stageOneOneEmpOcc ξ data π h s a
      = ∑ π : Fin H → S → A, (stageOneOneExplorePolicy K ξ data h π).toReal *
          ∑ s : S, ∑ a : A, stageOneOneEmpOcc ξ data π h s a := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)), Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ π : Fin H → S → A, (stageOneOneExplorePolicy K ξ data h π).toReal * 1 :=
        Finset.sum_le_sum fun π _ ↦ mul_le_mul_of_nonneg_left
          (sum_stageOneOneEmpOcc_le_one hN hξ data π h) ENNReal.toReal_nonneg
    _ = 1 := by simp [PMF.sum_toReal_eq_one]

/-- Packaged Stage 1.1 environment estimates passed to Stage 1.2. -/
structure StageOneOneEnv (H : ℕ) (S A : Type*) where
  /-- Initial empirical state distribution `d̂_0`. -/
  d0 : S → ℝ
  /-- Thresholded empirical transition kernel `P̂`. -/
  Phat : Fin H → S → A → S → ℝ
  /-- Empirical occupancy `d̂_h^π(s, a)`. -/
  dHat : (Fin H → S → A) → Fin H → S → A → ℝ
  /-- Step-wise exploration mean empirical occupancy `E_{π ~ μ̂^h}[d̂_h^π(s, a)]`. -/
  meanDHat : Fin H → S → A → ℝ

/-- Construct the Stage 1.1 environment estimates from sampled Stage 1.1 data. -/
def stageOneOneEnv {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) : StageOneOneEnv H S A where
  d0 := initEmpStateDist data.1
  Phat := stageOneOnePKernel ξ data
  dHat := stageOneOneEmpOcc ξ data
  meanDHat := stageOneOneEmpMeanOcc K ξ data

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneOneEnv`. -/
theorem stageOneOneEnv_def {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A] (K : ℕ) (ξ : ℝ)
    (data : StageOneOneData H N S A) :
    stageOneOneEnv K ξ data =
      { d0 := initEmpStateDist data.1
        Phat := stageOneOnePKernel ξ data
        dHat := stageOneOneEmpOcc ξ data
        meanDHat := stageOneOneEmpMeanOcc K ξ data } := by rfl

/-- Sequential Stage 1.1 prefix `PMF` over `(s₀, round 0, ..., round (k - 1))` for
`k ≤ H - 1`. -/
def stageOneOnePrefixPMF {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (K N : ℕ) (ξ : ℝ) :
    ∀ k : ℕ, k ≤ H - 1 → PMF (StageOneOnePrefix N S A k)
  | 0, _ => (pmfPi fun _ : Fin N ↦ ρ).map fun s₀ ↦ (s₀, Fin.elim0)
  | k + 1, hk =>
    have hkH : k < H := Nat.lt_of_lt_of_le hk (Nat.sub_le H 1)
    (stageOneOnePrefixPMF P ρ K N ξ k (Nat.le_of_succ_le hk)).bind fun τ ↦
      let μ := algSubroutineStepDP K (initEmpStateDist τ.1) (prefixPKernel ξ τ.2)
        (prefixPKernel_nonneg ξ τ.2) (sum_prefixPKernel_le_one_all ξ τ.2) ⟨k, hkH⟩
      ((pmfPi fun _ : Fin N ↦ mixStepStateActionPMF P ρ μ ⟨k, hkH⟩).bind fun saVec ↦
        (pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin N ↦ P ⟨k, hkH⟩ s a).map fun Z ↦
          (fun n ↦ (saVec n).1, fun n ↦ (saVec n).2, Z)).map fun r ↦
        (τ.1, Fin.snoc τ.2 r)

/-- Base case evaluation of `stageOneOnePrefixPMF`. -/
@[simp]
theorem stageOneOnePrefixPMF_zero {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (K N : ℕ) (ξ : ℝ) (h0 : 0 ≤ H - 1) :
    stageOneOnePrefixPMF P ρ K N ξ 0 h0 =
      (pmfPi fun _ : Fin N ↦ ρ).map fun s₀ ↦ (s₀, Fin.elim0) := by rfl

/-- Inductive step evaluation of `stageOneOnePrefixPMF`. -/
@[simp]
theorem stageOneOnePrefixPMF_succ {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (K N : ℕ) (ξ : ℝ)
    {k : ℕ} (hk : k + 1 ≤ H - 1) :
    stageOneOnePrefixPMF P ρ K N ξ (k + 1) hk =
      (stageOneOnePrefixPMF P ρ K N ξ k (Nat.le_of_succ_le hk)).bind fun τ ↦
        let hkH : k < H := Nat.lt_of_lt_of_le hk (Nat.sub_le H 1)
        let μ := algSubroutineStepDP K (initEmpStateDist τ.1) (prefixPKernel ξ τ.2)
          (prefixPKernel_nonneg ξ τ.2) (sum_prefixPKernel_le_one_all ξ τ.2) ⟨k, hkH⟩
        ((pmfPi fun _ : Fin N ↦ mixStepStateActionPMF P ρ μ ⟨k, hkH⟩).bind fun saVec ↦
          (pmfPi fun s ↦ pmfPi fun a ↦ pmfPi fun _ : Fin N ↦ P ⟨k, hkH⟩ s a).map fun Z ↦
            (fun n ↦ (saVec n).1, fun n ↦ (saVec n).2, Z)).map fun r ↦
          (τ.1, Fin.snoc τ.2 r) := by rfl

/-- Full Stage 1.1 data-generation `PMF` over `StageOneOneData H N S A`. -/
def stageOneOnePMF {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (K N : ℕ) (ξ : ℝ) :
    PMF (StageOneOneData H N S A) :=
  stageOneOnePrefixPMF P ρ K N ξ (H - 1) le_rfl

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneOnePMF`. -/
theorem stageOneOnePMF_def {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (K N : ℕ) (ξ : ℝ) :
    stageOneOnePMF P ρ K N ξ = stageOneOnePrefixPMF P ρ K N ξ (H - 1) le_rfl := by rfl

/-- Low-visit error term `e_h^π(s, a)` from Stage 1.1 thresholded pairs (`N_j(s_j, a_j) ≤ ξ`). -/
def stageOneOneLowVisitErr {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) (h : Fin H) (s : S) (a : A) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ j.val < h.val),
    if hj : j.val < h.val then
      let r := data.2 ⟨j.val, Nat.lt_of_lt_of_le hj (Nat.le_sub_one_of_lt h.isLt)⟩
      ∑ s_j : S, ∑ a_j : A,
        if (visitCount r.1 r.2.1 s_j a_j : ℝ) ≤ ξ then
          stageOneOneEmpOcc ξ data π j s_j a_j *
            stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a
        else 0
    else 0

/-- Definitional unfolding of `Papers.arxiv_2304_07278.stageOneOneLowVisitErr`. -/
theorem stageOneOneLowVisitErr_def {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) (h : Fin H) (s : S) (a : A) :
    stageOneOneLowVisitErr P ξ data π h s a =
      ∑ j ∈ Finset.univ.filter (fun j : Fin H ↦ j.val < h.val),
        if hj : j.val < h.val then
          let r := data.2 ⟨j.val, Nat.lt_of_lt_of_le hj (Nat.le_sub_one_of_lt h.isLt)⟩
          ∑ s_j : S, ∑ a_j : A,
            if (visitCount r.1 r.2.1 s_j a_j : ℝ) ≤ ξ then
              stageOneOneEmpOcc ξ data π j s_j a_j *
                stateActionTrans P (detToMarkovPolicy π) j s_j a_j h s a
            else 0
        else 0 := by rfl

/-- Nonnegativity of `stageOneOneLowVisitErr`. -/
theorem stageOneOneLowVisitErr_nonneg {H N : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (P : Fin H → S → A → PMF S) (ξ : ℝ)
    (data : StageOneOneData H N S A) (π : Fin H → S → A) (h : Fin H) (s : S) (a : A) :
    0 ≤ stageOneOneLowVisitErr P ξ data π h s a := by
  rw [stageOneOneLowVisitErr_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs with hj
  · refine Finset.sum_nonneg fun s_j _ ↦ Finset.sum_nonneg fun a_j _ ↦ ?_
    split_ifs
    · exact mul_nonneg (stageOneOneEmpOcc_nonneg ξ data π j s_j a_j)
        (stateActionTrans_nonneg P _ j s_j a_j h s a)
    · exact le_rfl
  · exact le_rfl

end StageOneOneModel

end Papers.arxiv_2304_07278
