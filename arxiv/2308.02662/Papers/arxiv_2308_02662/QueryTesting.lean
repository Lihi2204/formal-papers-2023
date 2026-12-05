module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swarnalipa Datta, Arijit Ghosh, Chandrima
   Kayal, Manaswi Paraashar, Manmatha Roy, "Spectral Norm, Economical Sieve, and Linear
   Invariance Testing of Boolean Functions", arXiv:2308.02662, https://arxiv.org/abs/2308.02662.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_2308_02662.ImplicitSieve
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_02662.BruckSmolensky

/-!
# Query Algorithm for Linear and Affine Isomorphism Testing

This module formalizes Section 4 (`lem: affine testing`, Algorithm 2 `algo 1 testing`, and
Theorem `theorem: testing algorithm`) and the affine-isomorphism query testing extension noted in
Section 6 (`main.tex:843`) of `arXiv:2308.02662`, unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2308_02662.TestOutcome`: the three outcomes (`accept`, `reject`, `fail`) of
  Algorithm 2 (`algo 1 testing`).
- `Papers.arxiv_2308_02662.queryLinearTestTree`: non-adaptive randomized decision tree
  implementing Algorithm 2 (`algo 1 testing`) via `implicitSieveTree` and deterministic
  `𝔽₂`-relabeling post-processing.
- `Papers.arxiv_2308_02662.QueryLinearIsoRel`: promise relation for tolerant linear isomorphism
  testing (`δ_L(f, g) ≤ ε` vs `δ_L(f, g) ≥ ε + ω`) with known `g`.
- `Papers.arxiv_2308_02662.queryAffineTestTree`: affine isomorphism testing extension from
  Section 6 (`main.tex:843`).

## Main results

- `Papers.arxiv_2308_02662.affine_testing_corr_ge`, `affine_testing_dist_le`: Lemma
  `lem: affine testing`.
- `Papers.arxiv_2308_02662.query_linear_isomorphism_testing`: Theorem
  `theorem: testing algorithm` with explicit query bound `O((t/ω)⁶ log²(2t/ω)) ≤ C · (t/ω)²⁴`
  (strictly improving `Õ((t/ω)²⁴)`) and error probability at most `5/100 ≤ 1/3`.
- `Papers.arxiv_2308_02662.ecomplexity_query_linear_isomorphism_testing_le`: `RandomizedCost`
  query complexity upper bound.
- `Papers.arxiv_2308_02662.query_affine_isomorphism_testing`: affine isomorphism testing
  extension from Section 6 (`main.tex:843`).
-/

public section

namespace Papers.arxiv_2308_02662

open Cslib Cslib.BitString Cslib.Probability Finset Matrix
open scoped BigOperators ENNReal

/-! ### Lemma `lem: affine testing`: correlation under `α`-approximation -/

/-- Two-sided correlation stability: replacing a Boolean function `g` by an `α`-approximating real
function `G` changes the Plancherel inner product with any Boolean function `f` by at most `α`. -/
theorem abs_corr_sub_corr_le {n : ℕ} (f g : BooleanFunction n) (G : BitString n → ℝ)
    {α : ℝ} (hG : IsApprox α (fun x ↦ signVal (g x)) G) :
    |∑ S : Finset (Fin n),
        fourierCoeff (fun x ↦ signVal (f x)) S * fourierCoeff G S -
      ∑ S : Finset (Fin n),
        fourierCoeff (fun x ↦ signVal (f x)) S *
          fourierCoeff (fun x ↦ signVal (g x)) S| ≤ α := by
  rw [← expect_mul_eq_sum_fourierCoeff_mul, ← expect_mul_eq_sum_fourierCoeff_mul,
    ← expect_sub_distrib, expect_eq_sum_div_card, card_univ, abs_div,
    abs_of_pos (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card (BitString n))]
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  calc |∑ x : BitString n, (signVal (f x) * G x - signVal (f x) * signVal (g x))|
      ≤ ∑ x : BitString n, |signVal (f x) * G x - signVal (f x) * signVal (g x)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : BitString n, α := by
        refine sum_le_sum fun x _ ↦ ?_
        have hfact : signVal (f x) * G x - signVal (f x) * signVal (g x) =
            -(signVal (f x) * (signVal (g x) - G x)) := by ring
        rw [hfact, abs_neg, abs_mul, abs_signVal, one_mul]
        exact hG.apply x
    _ = α * (Fintype.card (BitString n) : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- Lemma `lem: affine testing`, Part 1 (`main.tex:602-608`): if `G` `α`-approximates `g` and
`δ(f ∘ A, g) ≤ ε`, then `∑_S (f ∘ A)^∧(S) Ĝ(S) ≥ 1 - 2ε - α`. -/
theorem affine_testing_corr_ge {n : ℕ} (f g : BooleanFunction n) (G : BitString n → ℝ)
    {α ε : ℝ} (hG : IsApprox α (fun x ↦ signVal (g x)) G) (A : GL (Fin n) (ZMod 2))
    (hdist : fracHammingDist (linearTransform f A) g ≤ ε) :
    1 - 2 * ε - α ≤
      ∑ S : Finset (Fin n),
        fourierCoeff (fun x ↦ signVal (linearTransform f A x)) S * fourierCoeff G S := by
  have h1 := (distance_le_iff_fourier_corr (linearTransform f A) g ε).mp hdist
  have h2 := (abs_le.mp (abs_corr_sub_corr_le (linearTransform f A) g G hG)).1
  linarith

/-- Lemma `lem: affine testing`, Part 2 (`main.tex:609-610`): if `G` `α`-approximates `g` and
`∑_S (f ∘ A)^∧(S) Ĝ(S) ≥ 1 - 2ε - α`, then `δ(f ∘ A, g) ≤ ε + α`. -/
theorem affine_testing_dist_le {n : ℕ} (f g : BooleanFunction n) (G : BitString n → ℝ)
    {α ε : ℝ} (hG : IsApprox α (fun x ↦ signVal (g x)) G) (A : GL (Fin n) (ZMod 2))
    (hcorr : 1 - 2 * ε - α ≤
      ∑ S : Finset (Fin n),
        fourierCoeff (fun x ↦ signVal (linearTransform f A x)) S * fourierCoeff G S) :
    fracHammingDist (linearTransform f A) g ≤ ε + α := by
  rw [distance_le_iff_fourier_corr]
  have h2 := (abs_le.mp (abs_corr_sub_corr_le (linearTransform f A) g G hG)).2
  linarith

/-- Upper-bound companion to Lemma `lem: affine testing` used in Case 2 of Theorem
`theorem: testing algorithm`: if `δ(f ∘ A, g) ≥ ε + ω` and `G` `α`-approximates `g`, then
`∑_S (f ∘ A)^∧(S) Ĝ(S) ≤ 1 - 2(ε + ω) + α`. -/
theorem affine_testing_corr_le_of_dist_ge {n : ℕ} (f g : BooleanFunction n) (G : BitString n → ℝ)
    {α ε ω : ℝ} (hG : IsApprox α (fun x ↦ signVal (g x)) G) (A : GL (Fin n) (ZMod 2))
    (hfar : ε + ω ≤ fracHammingDist (linearTransform f A) g) :
    ∑ S : Finset (Fin n),
        fourierCoeff (fun x ↦ signVal (linearTransform f A x)) S * fourierCoeff G S ≤
      1 - 2 * (ε + ω) + α := by
  have heq := sum_fourierCoeff_mul_eq_one_sub_two_mul_fracHammingDist (linearTransform f A) g
  have h2 := (abs_le.mp (abs_corr_sub_corr_le (linearTransform f A) g G hG)).2
  linarith

/-! ### `𝔽₂`-linear evaluation map, kernel preservation, and deterministic relabeling -/

/-- Evaluation linear map `v ↦ (⟨v, x^{(i)}⟩)_{i=1}^m` from `𝔽₂ⁿ` to `𝔽₂ᵐ`. -/
def evalLin {n m : ℕ} (xs : Fin m → BitString n) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun v i := v ⬝ᵥ toZModSpace (Fin n) (xs i)
  map_add' u v := by funext i; exact add_dotProduct u v _
  map_smul' c v := by funext i; exact smul_dotProduct c v _

/-- Column vector in `𝔽₂ᵐ` corresponding to column `α` of the `m × ℬ` sign matrix `Q`. -/
def colVec {d m : ℕ} (Q : Fin m → Finset (Fin d) → Bool) (α : Finset (Fin d)) :
    Fin m → ZMod 2 :=
  fun i ↦ bitEquiv.symm (Q i α)

/-- Helper: `signVal b = (-1) ^ z.val ↔ bitEquiv.symm b = z`. -/
private theorem signVal_eq_neg_one_pow_iff (b : Bool) (z : ZMod 2) :
    signVal b = (-1 : ℝ) ^ z.val ↔ bitEquiv.symm b = z := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hdec : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  cases b <;> rcases hdec z with rfl | rfl <;>
    simp [hv0, hv1, bitEquiv] <;> norm_num

/-- When `signVal (Q i α) = χ_S(xs i)` for all `i`, the `𝔽₂ᵐ` column vector `colVec Q α` equals
`evalLin xs (setToVec n S)`. -/
theorem colVec_eq_evalLin {n d m : ℕ} {Q : Fin m → Finset (Fin d) → Bool}
    {xs : Fin m → BitString n} {α : Finset (Fin d)} {S : Finset (Fin n)}
    (h : ∀ i : Fin m, signVal (Q i α) = chi ℝ S (xs i)) :
    colVec Q α = evalLin xs (setToVec n S) := by
  funext i
  have hi := h i
  rw [chi_eq_neg_one_pow_dotProduct] at hi
  exact (signVal_eq_neg_one_pow_iff (Q i α) _).mp hi

/-- Kernel-preservation event on a subspace `V ≤ 𝔽₂ⁿ`: `evalLin xs` is injective on `V`. -/
def KernelPreserved {n m : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (xs : Fin m → BitString n) : Prop :=
  ∀ v ∈ V, evalLin xs v = 0 → v = 0

/-- For any fixed nonzero `v ∈ 𝔽₂ⁿ`, `Pr_{xs}[evalLin xs v = 0] = (1/2)^m`. -/
theorem prob_evalLin_eq_zero {n m : ℕ} {v : Fin n → ZMod 2} (hv : v ≠ 0) :
    ((PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
      {xs | evalLin xs v = 0}).toReal = (1 / 2 : ℝ) ^ m := by
  classical
  set S : Finset (Fin n) := (setToVec n).symm v
  have hS_ne : S ≠ ∅ := by
    intro h0
    apply hv
    have : setToVec n S = setToVec n ∅ := congrArg (setToVec n) h0
    simpa [S] using this
  have heq_set : ∀ xs : Fin m → BitString n,
      evalLin xs v = 0 ↔ bucketHash xs S = bucketHash xs ∅ := by
    intro xs
    have hdot (i : Fin m) : evalLin xs v i = 0 ↔ parityOn S (xs i) = false := by
      have hv_eq : setToVec n S = v := (setToVec n).apply_symm_apply v
      have h1 : signVal (parityOn S (xs i)) = (-1 : ℝ) ^ (evalLin xs v i).val := by
        rw [← chi_eq_signVal_parityOn, chi_eq_neg_one_pow_dotProduct, hv_eq]
        rfl
      have h2 := (signVal_eq_neg_one_pow_iff (parityOn S (xs i)) (evalLin xs v i)).mp h1
      rw [← h2]
      cases parityOn S (xs i) <;> decide
    have hempty : bucketHash xs ∅ = ∅ := by
      ext i; simp
    rw [hempty, funext_iff]
    simp only [Pi.zero_apply, hdot, Finset.eq_empty_iff_forall_notMem, mem_bucketHash,
      Bool.not_eq_true]
  have hexp := expect_bucketHash_eq_indicator (d := m) hS_ne
  rw [PMF.toOuterMeasure_apply_toReal]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Set.mem_ofPred_eq, heq_set]
  rw [← hexp, expect_eq_sum_div_card, card_univ, div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun xs _ ↦ ?_
  split_ifs <;> ring

/-- Probability bound for kernel preservation on `V = span (setToVec ∘ rep '' ℬ)`:
`Pr_{xs}[¬ KernelPreserved V xs] ≤ 2^{#ℬ} · (1/2)^m`. -/
theorem prob_not_kernelPreserved_le {n d m : ℕ} (ℬ : Finset (Finset (Fin d)))
    (rep : Finset (Fin d) → Finset (Fin n)) :
    let V : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      Submodule.span (ZMod 2) ((fun α ↦ setToVec n (rep α)) '' (ℬ : Set (Finset (Fin d))))
    ((PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
      {xs | ¬ KernelPreserved V xs}).toReal ≤ (2 : ℝ) ^ (#ℬ) * (1 / 2 : ℝ) ^ m := by
  classical
  dsimp only
  set V : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) ((fun α ↦ setToVec n (rep α)) '' (ℬ : Set (Finset (Fin d))))
  set μ := PMF.uniformOfFintype (Fin m → BitString n)
  set Vnz : Finset V := univ.filter fun v : V ↦ v.1 ≠ 0
  have hcov : {xs : Fin m → BitString n | ¬ KernelPreserved V xs} ⊆
      ⋃ v ∈ Vnz, {xs | evalLin xs v.1 = 0} := by
    intro xs hxs
    simp only [Set.mem_ofPred_eq, KernelPreserved, not_forall] at hxs
    obtain ⟨v, hvV, hzero, hne⟩ := hxs
    exact Set.mem_biUnion (mem_filter.mpr ⟨mem_univ ⟨v, hvV⟩, hne⟩) hzero
  have hcard_V : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    have h1 := Fintype.card_congr (Module.finBasis (ZMod 2) V).equivFun.toEquiv
    simpa [Fintype.card_fun, ZMod.card] using h1
  have hrank_le : Module.finrank (ZMod 2) V ≤ #ℬ := by
    have h1 := finrank_span_le_card (R := ZMod 2)
      ((fun α ↦ setToVec n (rep α)) '' (ℬ : Set (Finset (Fin d))))
    have hto : (((fun α ↦ setToVec n (rep α)) '' (ℬ : Set (Finset (Fin d)))).toFinset) =
        ℬ.image (fun α ↦ setToVec n (rep α)) := by
      ext v; simp
    rw [hto] at h1
    exact h1.trans Finset.card_image_le
  have hVnz_le : (#Vnz : ℝ) ≤ (2 : ℝ) ^ (#ℬ) := by
    have h1 : #Vnz ≤ Fintype.card V := card_filter_le _ _
    have h2 : Fintype.card V ≤ 2 ^ (#ℬ) := by
      rw [hcard_V]
      exact Nat.pow_le_pow_right (by norm_num) hrank_le
    exact_mod_cast h1.trans h2
  have hle : μ.toOuterMeasure {xs | ¬ KernelPreserved V xs} ≤
      ENNReal.ofReal ((#Vnz : ℝ) * (1 / 2 : ℝ) ^ m) := by
    calc μ.toOuterMeasure {xs | ¬ KernelPreserved V xs}
        ≤ μ.toOuterMeasure (⋃ v ∈ Vnz, {xs | evalLin xs v.1 = 0}) :=
          MeasureTheory.measure_mono hcov
      _ ≤ ∑ v ∈ Vnz, μ.toOuterMeasure {xs | evalLin xs v.1 = 0} :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ _v ∈ Vnz, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
          refine sum_congr rfl fun v hv ↦ ?_
          have hne := (mem_filter.mp hv).2
          rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _),
            prob_evalLin_eq_zero hne]
      _ = ENNReal.ofReal ((#Vnz : ℝ) * (1 / 2 : ℝ) ^ m) := by
          rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hne := PMF.toOuterMeasure_ne_top μ {xs | ¬ KernelPreserved V xs}
  have hreal : (μ.toOuterMeasure {xs | ¬ KernelPreserved V xs}).toReal ≤
      (#Vnz : ℝ) * (1 / 2 : ℝ) ^ m :=
    (ENNReal.le_ofReal_iff_toReal_le hne (by positivity)).mp hle
  exact hreal.trans (mul_le_mul_of_nonneg_right hVnz_le (by positivity))

/-- Embedding `(Fin r → ZMod 2)` into the first `r` coordinates of `Fin n → ZMod 2`. -/
def embedFirstCoords (n r : ℕ) : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun u i := if h : i.val < r then u ⟨i.val, h⟩ else 0
  map_add' u v := by funext i; by_cases h : i.val < r <;> simp [h]
  map_smul' c u := by funext i; by_cases h : i.val < r <;> simp [h]

/-- `embedFirstCoords` is injective whenever `r ≤ n`. -/
theorem embedFirstCoords_injective {n r : ℕ} (hr : r ≤ n) :
    Function.Injective (embedFirstCoords n r) := by
  intro u v huv
  funext j
  have h := congrFun huv ⟨j.val, lt_of_lt_of_le j.isLt hr⟩
  simpa [embedFirstCoords, j.isLt] using h

/-- The column span `W_Q ≤ 𝔽₂ᵐ` generated by the selected columns `{colVec Q α | α ∈ ℬ}`. -/
def colSubmodule {d m : ℕ} (ℬ : Finset (Finset (Fin d)))
    (Q : Fin m → Finset (Fin d) → Bool) : Submodule (ZMod 2) (Fin m → ZMod 2) :=
  Submodule.span (ZMod 2) ((colVec Q) '' (ℬ : Set (Finset (Fin d))))

/-- Deterministic relabeling map `relabelBucket`: given `(ℬ, Q)` whose column span has dimension
`r = dim W_Q`, maps each `α ∈ ℬ` to a character in `Finset (Fin n)` via `Module.finBasis` followed
by `embedFirstCoords`. -/
noncomputable def relabelBucket (n : ℕ) {d m : ℕ} (ℬ : Finset (Finset (Fin d)))
    (Q : Fin m → Finset (Fin d) → Bool) (α : Finset (Fin d)) : Finset (Fin n) :=
  let W := colSubmodule ℬ Q
  let bQ := Module.finBasis (ZMod 2) W
  if hα : α ∈ ℬ then
    (setToVec n).symm (embedFirstCoords n (Module.finrank (ZMod 2) W)
      (bQ.equivFun ⟨colVec Q α, Submodule.subset_span ⟨α, hα, rfl⟩⟩))
  else ∅

/-- Real function reconstructed from Fourier coefficients `coeff` on characters `label '' ℬ`. -/
noncomputable def approxFourierFunc {n d : ℕ} (ℬ : Finset (Finset (Fin d)))
    (label : Finset (Fin d) → Finset (Fin n)) (coeff : Finset (Fin d) → ℝ) :
    BitString n → ℝ :=
  fun x ↦ ∑ α ∈ ℬ, coeff α * chi ℝ (label α) x

/-- Fourier coefficients of `approxFourierFunc`. -/
theorem fourierCoeff_approxFourierFunc {n d : ℕ} {ℬ : Finset (Finset (Fin d))}
    (label : Finset (Fin d) → Finset (Fin n)) (coeff : Finset (Fin d) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (approxFourierFunc ℬ label coeff) S =
      ∑ α ∈ ℬ, if label α = S then coeff α else 0 := by
  unfold approxFourierFunc fourierCoeff
  simp_rw [sum_mul]
  rw [expect_sum_comm]
  refine sum_congr rfl fun α _ ↦ ?_
  simp only [mul_assoc, ← mul_expect, expect_chi_mul_chi, mul_ite, mul_one, mul_zero]

/-- Deterministic relabeling theorem (Steps 3–4 of Algorithm 2): if `Q` matches `rep` on `ℬ`,
`rep` is injective on `ℬ`, and `KernelPreserved V xs` holds, then `dim W_Q ≤ n`, `relabelBucket`
is injective on `ℬ`, and there exists `U ∈ GL_n(𝔽₂)` such that `dualAct U⁻¹ (rep α) =
relabelBucket n ℬ Q α` for all `α ∈ ℬ`. -/
theorem exists_gl_relabel_of_kernelPreserved {n d m : ℕ} (ℬ : Finset (Finset (Fin d)))
    (Q : Fin m → Finset (Fin d) → Bool) (xs : Fin m → BitString n)
    {rep : Finset (Fin d) → Finset (Fin n)} (hinj : Set.InjOn rep (ℬ : Set (Finset (Fin d))))
    (hQ : ∀ (i : Fin m) (α : Finset (Fin d)), α ∈ ℬ → signVal (Q i α) = chi ℝ (rep α) (xs i))
    (hker : KernelPreserved
      (Submodule.span (ZMod 2) ((fun α ↦ setToVec n (rep α)) '' (ℬ : Set (Finset (Fin d)))))
      xs) :
    Module.finrank (ZMod 2) (colSubmodule ℬ Q) ≤ n ∧
      Set.InjOn (relabelBucket n ℬ Q) (ℬ : Set (Finset (Fin d))) ∧
      ∃ U : GL (Fin n) (ZMod 2),
        ∀ α ∈ ℬ, dualAct U⁻¹ (rep α) = relabelBucket n ℬ Q α := by
  set V : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) ((fun α ↦ setToVec n (rep α)) '' (ℬ : Set (Finset (Fin d))))
  set W : Submodule (ZMod 2) (Fin m → ZMod 2) := colSubmodule ℬ Q
  have hcol (α : Finset (Fin d)) (hα : α ∈ ℬ) : colVec Q α = evalLin xs (setToVec n (rep α)) :=
    colVec_eq_evalLin fun i ↦ hQ i α hα
  have hrange : LinearMap.range ((evalLin xs).comp V.subtype) = W := by
    have h1 : LinearMap.range ((evalLin xs).comp V.subtype) = Submodule.map (evalLin xs) V := by
      ext y
      simp [Submodule.mem_map, LinearMap.mem_range]
    rw [h1, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      exact ⟨α, hα, hcol α hα⟩
    · rintro ⟨α, hα, rfl⟩
      exact ⟨setToVec n (rep α), ⟨α, hα, rfl⟩, (hcol α hα).symm⟩
  have h_inj : Function.Injective ((evalLin xs).comp V.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro ⟨v, hv⟩ hzero
    exact Subtype.ext (hker v hv hzero)
  let eVW : V ≃ₗ[ZMod 2] W :=
    (LinearEquiv.ofInjective ((evalLin xs).comp V.subtype) h_inj).trans
      (LinearEquiv.ofEq _ _ hrange)
  have hfin_eq_VW : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) V :=
    eVW.symm.finrank_eq
  have hr : Module.finrank (ZMod 2) W ≤ n := by
    rw [hfin_eq_VW]
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le V
  refine ⟨hr, ?_, ?_⟩
  · -- Injectivity of `relabelBucket` on `ℬ`.
    intro α₁ hα₁ α₂ hα₂ heq
    rw [Finset.mem_coe] at hα₁ hα₂
    unfold relabelBucket at heq
    simp only [hα₁, hα₂, ↓reduceDIte] at heq
    have h1 := (setToVec n).symm.injective heq
    have h2 := embedFirstCoords_injective hr h1
    have h3 := (Module.finBasis (ZMod 2) W).equivFun.injective h2
    have h4 : colVec Q α₁ = colVec Q α₂ := congrArg Subtype.val h3
    rw [hcol α₁ hα₁, hcol α₂ hα₂] at h4
    have hsub : evalLin xs (setToVec n (rep α₁) - setToVec n (rep α₂)) = 0 := by
      rw [map_sub, h4, sub_self]
    have hmem_sub : setToVec n (rep α₁) - setToVec n (rep α₂) ∈ V :=
      V.sub_mem (Submodule.subset_span ⟨α₁, hα₁, rfl⟩) (Submodule.subset_span ⟨α₂, hα₂, rfl⟩)
    have hzero := hker _ hmem_sub hsub
    exact hinj hα₁ hα₂ ((setToVec n).injective (sub_eq_zero.mp hzero))
  · -- Construct `U ∈ GL_n(𝔽₂)` extending `φ : V ↪ 𝔽₂ⁿ`.
    let bQ := Module.finBasis (ZMod 2) W
    let ι : W →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      (embedFirstCoords n (Module.finrank (ZMod 2) W)).comp bQ.equivFun.toLinearMap
    have hι_inj : Function.Injective ι :=
      (embedFirstCoords_injective hr).comp bQ.equivFun.injective
    let φ : V →ₗ[ZMod 2] (Fin n → ZMod 2) := ι.comp eVW.toLinearMap
    have hφ_inj : Function.Injective φ := hι_inj.comp eVW.injective
    let V' : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.range φ
    let eVV' : V ≃ₗ[ZMod 2] V' := LinearEquiv.ofInjective φ hφ_inj
    obtain ⟨Vc, hVc⟩ := Submodule.exists_isCompl V
    obtain ⟨V'c, hV'c⟩ := Submodule.exists_isCompl V'
    have hfin_c : Module.finrank (ZMod 2) Vc = Module.finrank (ZMod 2) V'c := by
      have h1 : Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) Vc = n := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hVc
      have h2 : Module.finrank (ZMod 2) V' + Module.finrank (ZMod 2) V'c = n := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hV'c
      have h3 : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) V' := eVV'.finrank_eq
      omega
    let ψ : Vc ≃ₗ[ZMod 2] V'c :=
      (Module.finBasis (ZMod 2) Vc).equivFun.trans
        ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hfin_c.symm)).trans
          (Module.finBasis (ZMod 2) V'c).equivFun.symm)
    let L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
      (Submodule.prodEquivOfIsCompl V Vc hVc).symm.trans
        ((eVV'.prodCongr ψ).trans (Submodule.prodEquivOfIsCompl V' V'c hV'c))
    have hL_on_V (v : V) : L v.1 = φ v := by
      change Submodule.prodEquivOfIsCompl V' V'c hV'c
        ((eVV'.prodCongr ψ) ((Submodule.prodEquivOfIsCompl V Vc hVc).symm v.1)) = φ v
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left V Vc hVc v]
      simp [Submodule.coe_prodEquivOfIsCompl', eVV']
      rfl
    let ML : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' L.toLinearMap
    let MLinv : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' L.symm.toLinearMap
    have hML : ML * MLinv = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have hc : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by ext v; simp
      rw [hc, LinearMap.toMatrix'_id]
    have hMLinv : MLinv * ML = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have hc : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by ext v; simp
      rw [hc, LinearMap.toMatrix'_id]
    let U : GL (Fin n) (ZMod 2) :=
      ⟨MLinv.transpose, ML.transpose,
        by rw [← transpose_mul, hML, transpose_one],
        by rw [← transpose_mul, hMLinv, transpose_one]⟩
    refine ⟨U, fun α hα ↦ ?_⟩
    apply (setToVec n).injective
    rw [setToVec_dualAct]
    have hUinv : (U⁻¹).val.transpose = ML := by
      change ML.transpose.transpose = ML
      exact transpose_transpose ML
    rw [hUinv, LinearMap.toMatrix'_mulVec]
    have hv : setToVec n (rep α) ∈ V := Submodule.subset_span ⟨α, hα, rfl⟩
    rw [show L.toLinearMap (setToVec n (rep α)) = L (⟨setToVec n (rep α), hv⟩ : V).1 from rfl,
      hL_on_V]
    unfold relabelBucket
    simp only [hα, ↓reduceDIte, Equiv.apply_symm_apply]
    change embedFirstCoords n (Module.finrank (ZMod 2) W)
      (bQ.equivFun (eVW ⟨setToVec n (rep α), hv⟩)) = _
    congr 2
    apply Subtype.ext
    change evalLin xs (setToVec n (rep α)) = colVec Q α
    exact (hcol α hα).symm

/-! ### Step 5 Fourier estimation concentration bound -/

/-- Empirical Fourier coefficient estimator `r_α = (1/m) ∑_i f(xs i) Q[i, α]`. -/
noncomputable def empiricalFourierCoeff {d m : ℕ} (Q : Fin m → Finset (Fin d) → Bool)
    (vals : Fin m → Bool) (α : Finset (Fin d)) : ℝ :=
  (∑ i : Fin m, signVal (vals i) * signVal (Q i α)) / (m : ℝ)

/-- Good event for Step 5 Fourier coefficient estimation on a fixed collection `ℬ` and
representatives `rep`: for every `α ∈ ℬ`, the `m`-sample average of `f(x) χ_{rep α}(x)` is
within `θ` of `f̂(rep α)`. -/
def FourierEstGood {n d m : ℕ} (f : BooleanFunction n) (ℬ : Finset (Finset (Fin d)))
    (rep : Finset (Fin d) → Finset (Fin n)) (θ : ℝ) (xs : Fin m → BitString n) : Prop :=
  ∀ α ∈ ℬ,
    |(∑ i : Fin m, signVal (f (xs i)) * chi ℝ (rep α) (xs i)) / (m : ℝ) -
      fourierCoeff (fun x ↦ signVal (f x)) (rep α)| ≤ θ

/-- Hoeffding + union bound for Step 5: if `#ℬ ≤ 4 / θ²` and `m ≥ (2 / θ²) log(800 / θ²)`, then
`Pr_{xs}[¬ FourierEstGood f ℬ rep θ xs] ≤ 1 / 100`. -/
theorem prob_not_fourierEstGood_le {n d m : ℕ} (f : BooleanFunction n)
    (ℬ : Finset (Finset (Fin d))) (rep : Finset (Fin d) → Finset (Fin n)) {θ : ℝ} (hθ : 0 < θ)
    (hcard : (#ℬ : ℝ) ≤ 4 / θ ^ 2)
    (hm : 2 / θ ^ 2 * Real.log (800 / θ ^ 2) ≤ (m : ℝ)) :
    ((PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
      {xs | ¬ FourierEstGood f ℬ rep θ xs}).toReal ≤ 1 / 100 := by
  classical
  set F : BitString n → ℝ := fun x ↦ signVal (f x)
  set μ := PMF.uniformOfFintype (Fin m → BitString n)
  have hsingle (α : Finset (Fin d)) :
      μ.toOuterMeasure {xs | θ ≤ |(∑ i : Fin m, F (xs i) * chi ℝ (rep α) (xs i)) / (m : ℝ) -
        fourierCoeff F (rep α)|} ≤ ENNReal.ofReal (2 * Real.exp (-((m : ℝ) * θ ^ 2) / 2)) := by
    have h := PMF.uniform_abs_sum_div_sub_expect_ge_le (m := m)
      (fun x : BitString n ↦ F x * chi ℝ (rep α) x)
      (fun x ↦ by simp [F]) hθ.le
    simpa [fourierCoeff] using h
  have hcov : {xs : Fin m → BitString n | ¬ FourierEstGood f ℬ rep θ xs} ⊆
      ⋃ α ∈ ℬ, {xs | θ ≤ |(∑ i : Fin m, F (xs i) * chi ℝ (rep α) (xs i)) / (m : ℝ) -
        fourierCoeff F (rep α)|} := by
    intro xs hxs
    simp only [Set.mem_ofPred_eq, FourierEstGood, not_forall, not_le] at hxs
    obtain ⟨α, hα, hgt⟩ := hxs
    exact Set.mem_biUnion hα hgt.le
  have hunion : μ.toOuterMeasure {xs | ¬ FourierEstGood f ℬ rep θ xs} ≤
      ENNReal.ofReal ((8 / θ ^ 2) * Real.exp (-((m : ℝ) * θ ^ 2) / 2)) := by
    calc μ.toOuterMeasure {xs | ¬ FourierEstGood f ℬ rep θ xs}
        ≤ μ.toOuterMeasure (⋃ α ∈ ℬ,
            {xs | θ ≤ |(∑ i : Fin m, F (xs i) * chi ℝ (rep α) (xs i)) / (m : ℝ) -
              fourierCoeff F (rep α)|}) := MeasureTheory.measure_mono hcov
      _ ≤ ∑ α ∈ ℬ, μ.toOuterMeasure
            {xs | θ ≤ |(∑ i : Fin m, F (xs i) * chi ℝ (rep α) (xs i)) / (m : ℝ) -
              fourierCoeff F (rep α)|} := MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ _α ∈ ℬ, ENNReal.ofReal (2 * Real.exp (-((m : ℝ) * θ ^ 2) / 2)) :=
          sum_le_sum fun α _ ↦ hsingle α
      _ = ENNReal.ofReal ((#ℬ : ℝ) * (2 * Real.exp (-((m : ℝ) * θ ^ 2) / 2))) := by
          rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((8 / θ ^ 2) * Real.exp (-((m : ℝ) * θ ^ 2) / 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (#ℬ : ℝ) * (2 * Real.exp (-((m : ℝ) * θ ^ 2) / 2)) ≤
              (4 / θ ^ 2) * (2 * Real.exp (-((m : ℝ) * θ ^ 2) / 2)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          have h2 : (4 / θ ^ 2) * (2 * Real.exp (-((m : ℝ) * θ ^ 2) / 2)) =
              (8 / θ ^ 2) * Real.exp (-((m : ℝ) * θ ^ 2) / 2) := by ring
          linarith
  have hbound : (8 / θ ^ 2) * Real.exp (-((m : ℝ) * θ ^ 2) / 2) ≤ 1 / 100 := by
    rw [show -((m : ℝ) * θ ^ 2) / 2 = -((θ ^ 2 / 2) * (m : ℝ)) by ring]
    have hm_ge : Real.log ((8 / θ ^ 2) / (1 / 100)) / (θ ^ 2 / 2) ≤ (m : ℝ) := by
      have heq : Real.log ((8 / θ ^ 2) / (1 / 100)) / (θ ^ 2 / 2) =
          2 / θ ^ 2 * Real.log (800 / θ ^ 2) := by
        rw [show (8 / θ ^ 2) / (1 / 100 : ℝ) = 800 / θ ^ 2 by ring]
        field_simp [hθ.ne']
      rwa [heq]
    exact Real.mul_exp_neg_le_of_log le_rfl (by positivity) (by positivity) (by norm_num) hm_ge
  have hne := PMF.toOuterMeasure_ne_top μ {xs | ¬ FourierEstGood f ℬ rep θ xs}
  exact (ENNReal.le_ofReal_iff_toReal_le hne (by norm_num)).mp
    (hunion.trans (ENNReal.ofReal_le_ofReal hbound))

/-! ### Shared Algorithm 2 infrastructure: coin space, probability, and query bounds -/

/-- The three outputs of Algorithm 2 (`algo 1 testing`): `accept`, `reject`, or `fail`. -/
inductive TestOutcome : Type
  | accept
  | reject
  | fail
  deriving DecidableEq

/-- Sample count `m` for Algorithm 2: large enough for both kernel preservation (`#ℬ + 7`) and
Fourier coefficient concentration (`(2 / θ²) log(800 / θ²)`). -/
noncomputable def querySampleCount (θ : ℝ) : ℕ :=
  max (Nat.ceil (4 / θ ^ 2) + 7) (Nat.ceil (2 / θ ^ 2 * Real.log (800 / θ ^ 2)) + 1)

/-- Coin space of Algorithm 2: Stage-1 sieve coins, `m` random evaluation points `xs`, and
Stage-2 sieve coins. -/
abbrev QueryTestCoins (n d N₁ m N₂ : ℕ) : Type :=
  SieveStage1Coins n d N₁ × (Fin m → BitString n) × SieveStage2Coins n d N₂

/-- Joint good event for Algorithm 2: Stage-1 isolation, kernel preservation, Step-5 Fourier
estimation accuracy, and Stage-2 matrix accuracy. -/
private def QueryGoodAll {n d N₁ m N₂ : ℕ} (f : BooleanFunction n) (θ : ℝ) (hθ : 0 < θ)
    (c : QueryTestCoins n d N₁ m N₂) : Prop :=
  ∃ hg1 : SieveStage1Good f θ c.1,
    let rep := (stage1Good_implies_isolated f hθ hg1).choose
    let ℬ := sieveSelectedBuckets f θ c.1
    KernelPreserved
      (Submodule.span (ZMod 2) ((fun α ↦ setToVec n (rep α)) '' (ℬ : Set (Finset (Fin d)))))
      c.2.1 ∧
    FourierEstGood f ℬ rep θ c.2.1 ∧
    SieveStage2Good f c.1.1 c.2.1 θ c.2.2

/-- Shared 4-event probability bound: `Pr[QueryGoodAll] ≥ 95 / 100`. -/
private theorem prob_queryGoodAll_ge {n : ℕ} (f : BooleanFunction n) {θ : ℝ} (hθ : 0 < θ) :
    let d := sieveHashDim θ
    let N₁ := sieveWeightSamples d θ
    let m := querySampleCount θ
    let N₂ := sieveEvalSamples d m θ
    (95 / 100 : ℝ) ≤
      ((PMF.uniformOfFintype (QueryTestCoins n d N₁ m N₂)).toOuterMeasure
        {c | QueryGoodAll f θ hθ c}).toReal := by
  classical
  dsimp only
  set d := sieveHashDim θ
  set N₁ := sieveWeightSamples d θ
  set m := querySampleCount θ
  set N₂ := sieveEvalSamples d m θ
  set μ := PMF.uniformOfFintype (QueryTestCoins n d N₁ m N₂)
  let repOf (c₁ : SieveStage1Coins n d N₁) : Finset (Fin d) → Finset (Fin n) :=
    if h : SieveStage1Good f θ c₁ then (stage1Good_implies_isolated f hθ h).choose
    else fun _ ↦ ∅
  have hfail1 : (μ.toOuterMeasure {c | ¬ SieveStage1Good f θ c.1}).toReal ≤ 2 / 100 := by
    have heq := toOuterMeasure_uniform_prod_fst
      (α := SieveStage1Coins n d N₁)
      (β := (Fin m → BitString n) × SieveStage2Coins n d N₂)
      {c₁ | ¬ SieveStage1Good f θ c₁}
    exact (le_of_eq heq).trans (prob_not_stage1Good_le f hθ)
  have hfailKer : (μ.toOuterMeasure {c | SieveStage1Good f θ c.1 ∧
      ¬ KernelPreserved
        (Submodule.span (ZMod 2) ((fun α ↦ setToVec n (repOf c.1 α)) ''
          (sieveSelectedBuckets f θ c.1 : Set (Finset (Fin d))))) c.2.1}).toReal ≤ 1 / 100 := by
    refine toOuterMeasure_uniform_prod_avg_le
      (α := SieveStage1Coins n d N₁)
      (β := (Fin m → BitString n) × SieveStage2Coins n d N₂)
      (fun c₁ p ↦ SieveStage1Good f θ c₁ ∧
        ¬ KernelPreserved
          (Submodule.span (ZMod 2) ((fun α ↦ setToVec n (repOf c₁ α)) ''
            (sieveSelectedBuckets f θ c₁ : Set (Finset (Fin d))))) p.1)
      fun c₁ ↦ ?_
    by_cases hg1 : SieveStage1Good f θ c₁
    · have hcard := (stage1Good_implies_isolated f hθ hg1).choose_spec.2.2.2
      have hB_le : #(sieveSelectedBuckets f θ c₁) + 7 ≤ m := by
        have hceil : #(sieveSelectedBuckets f θ c₁) ≤ Nat.ceil (4 / θ ^ 2) := by
          exact_mod_cast hcard.trans (Nat.le_ceil _)
        exact (Nat.add_le_add_right hceil 7).trans (le_max_left _ _)
      have hmarg := toOuterMeasure_uniform_prod_fst
        (α := Fin m → BitString n) (β := SieveStage2Coins n d N₂)
        {xs | ¬ KernelPreserved
          (Submodule.span (ZMod 2) ((fun α ↦ setToVec n (repOf c₁ α)) ''
            (sieveSelectedBuckets f θ c₁ : Set (Finset (Fin d))))) xs}
      have hset : {p : (Fin m → BitString n) × SieveStage2Coins n d N₂ |
          SieveStage1Good f θ c₁ ∧
          ¬ KernelPreserved
            (Submodule.span (ZMod 2) ((fun α ↦ setToVec n (repOf c₁ α)) ''
              (sieveSelectedBuckets f θ c₁ : Set (Finset (Fin d))))) p.1} =
          {p | p.1 ∈ {xs | ¬ KernelPreserved
            (Submodule.span (ZMod 2) ((fun α ↦ setToVec n (repOf c₁ α)) ''
              (sieveSelectedBuckets f θ c₁ : Set (Finset (Fin d))))) xs}} := by
        ext p; simp [hg1]
      rw [hset, hmarg]
      refine (prob_not_kernelPreserved_le (sieveSelectedBuckets f θ c₁) (repOf c₁)).trans ?_
      have hpow : (2 : ℝ) ^ #(sieveSelectedBuckets f θ c₁) * (1 / 2 : ℝ) ^ m ≤
          (1 / 2 : ℝ) ^ 7 := by
        have h1 : (2 : ℝ) ^ #(sieveSelectedBuckets f θ c₁) * (1 / 2 : ℝ) ^ m =
            (1 / 2 : ℝ) ^ (m - #(sieveSelectedBuckets f θ c₁)) := by
          simp only [one_div, inv_pow]
          have hm_ge : #(sieveSelectedBuckets f θ c₁) ≤ m := by omega
          have hmul : (2 : ℝ) ^ m =
              (2 : ℝ) ^ #(sieveSelectedBuckets f θ c₁) *
                (2 : ℝ) ^ (m - #(sieveSelectedBuckets f θ c₁)) := by
            rw [← pow_add, Nat.add_sub_of_le hm_ge]
          rw [hmul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        rw [h1]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith [show ((1 / 2 : ℝ) ^ 7) = 1 / 128 by norm_num]
    · have hemp : {p : (Fin m → BitString n) × SieveStage2Coins n d N₂ |
          SieveStage1Good f θ c₁ ∧
          ¬ KernelPreserved
            (Submodule.span (ZMod 2) ((fun α ↦ setToVec n (repOf c₁ α)) ''
              (sieveSelectedBuckets f θ c₁ : Set (Finset (Fin d))))) p.1} = ∅ := by
        ext p; simp [hg1]
      rw [hemp]; simp
  have hfailEst : (μ.toOuterMeasure {c | SieveStage1Good f θ c.1 ∧
      ¬ FourierEstGood f (sieveSelectedBuckets f θ c.1) (repOf c.1) θ c.2.1}).toReal ≤
        1 / 100 := by
    refine toOuterMeasure_uniform_prod_avg_le
      (α := SieveStage1Coins n d N₁)
      (β := (Fin m → BitString n) × SieveStage2Coins n d N₂)
      (fun c₁ p ↦ SieveStage1Good f θ c₁ ∧
        ¬ FourierEstGood f (sieveSelectedBuckets f θ c₁) (repOf c₁) θ p.1)
      fun c₁ ↦ ?_
    by_cases hg1 : SieveStage1Good f θ c₁
    · have hcard := (stage1Good_implies_isolated f hθ hg1).choose_spec.2.2.2
      have hm_ge : 2 / θ ^ 2 * Real.log (800 / θ ^ 2) ≤ (m : ℝ) := by
        have h1 : 2 / θ ^ 2 * Real.log (800 / θ ^ 2) ≤
            (Nat.ceil (2 / θ ^ 2 * Real.log (800 / θ ^ 2)) : ℝ) := Nat.le_ceil _
        have h2 : Nat.ceil (2 / θ ^ 2 * Real.log (800 / θ ^ 2)) ≤ m :=
          (Nat.le_succ _).trans (le_max_right _ _)
        exact h1.trans (Nat.cast_le.mpr h2)
      have hmarg := toOuterMeasure_uniform_prod_fst
        (α := Fin m → BitString n) (β := SieveStage2Coins n d N₂)
        {xs | ¬ FourierEstGood f (sieveSelectedBuckets f θ c₁) (repOf c₁) θ xs}
      have hset : {p : (Fin m → BitString n) × SieveStage2Coins n d N₂ |
          SieveStage1Good f θ c₁ ∧
          ¬ FourierEstGood f (sieveSelectedBuckets f θ c₁) (repOf c₁) θ p.1} =
          {p | p.1 ∈ {xs | ¬ FourierEstGood f (sieveSelectedBuckets f θ c₁)
            (repOf c₁) θ xs}} := by
        ext p; simp [hg1]
      rw [hset, hmarg]
      exact prob_not_fourierEstGood_le f (sieveSelectedBuckets f θ c₁) (repOf c₁) hθ hcard hm_ge
    · have hemp : {p : (Fin m → BitString n) × SieveStage2Coins n d N₂ |
          SieveStage1Good f θ c₁ ∧
          ¬ FourierEstGood f (sieveSelectedBuckets f θ c₁) (repOf c₁) θ p.1} = ∅ := by
        ext p; simp [hg1]
      rw [hemp]; simp
  have hfail2 : (μ.toOuterMeasure {c | ¬ SieveStage2Good f c.1.1 c.2.1 θ c.2.2}).toReal ≤
      1 / 100 := by
    refine toOuterMeasure_uniform_prod_avg_le
      (α := SieveStage1Coins n d N₁)
      (β := (Fin m → BitString n) × SieveStage2Coins n d N₂)
      (fun c₁ p ↦ ¬ SieveStage2Good f c₁.1 p.1 θ p.2) fun c₁ ↦ ?_
    exact toOuterMeasure_uniform_prod_avg_le
      (α := Fin m → BitString n) (β := SieveStage2Coins n d N₂)
      (fun xs c₂ ↦ ¬ SieveStage2Good f c₁.1 xs θ c₂)
      (fun xs ↦ prob_not_stage2Good_le f c₁.1 xs hθ)
  have hcov_bad : {c : QueryTestCoins n d N₁ m N₂ | QueryGoodAll f θ hθ c}ᶜ ⊆
      ({c : QueryTestCoins n d N₁ m N₂ | ¬ SieveStage1Good f θ c.1} ∪
        {c | SieveStage1Good f θ c.1 ∧
          ¬ KernelPreserved
            (Submodule.span (ZMod 2) ((fun α ↦ setToVec n (repOf c.1 α)) ''
              (sieveSelectedBuckets f θ c.1 : Set (Finset (Fin d))))) c.2.1}) ∪
      ({c | SieveStage1Good f θ c.1 ∧
          ¬ FourierEstGood f (sieveSelectedBuckets f θ c.1) (repOf c.1) θ c.2.1} ∪
        {c | ¬ SieveStage2Good f c.1.1 c.2.1 θ c.2.2}) := by
    intro c hc
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hnot
    obtain ⟨⟨hg1, hker⟩, ⟨hest, hg2⟩⟩ := hnot
    have hrep_eq : repOf c.1 = (stage1Good_implies_isolated f hθ hg1).choose := by
      simp [repOf, hg1]
    have hker' := hker hg1
    have hest' := hest hg1
    rw [hrep_eq] at hker' hest'
    exact hc ⟨hg1, hker', hest', hg2⟩
  have hm1 := MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hcov_bad
  have hm2 := hm1.trans (MeasureTheory.measure_union_le _ _)
  have hle1 := ENNReal.toReal_le_add hm2
    (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
  have hle2 := ENNReal.toReal_le_add
    (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure)
      {c | ¬ SieveStage1Good f θ c.1}
      {c | SieveStage1Good f θ c.1 ∧
        ¬ KernelPreserved
          (Submodule.span (ZMod 2) ((fun α ↦ setToVec n (repOf c.1 α)) ''
            (sieveSelectedBuckets f θ c.1 : Set (Finset (Fin d))))) c.2.1})
    (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
  have hle3 := ENNReal.toReal_le_add
    (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure)
      {c | SieveStage1Good f θ c.1 ∧
        ¬ FourierEstGood f (sieveSelectedBuckets f θ c.1) (repOf c.1) θ c.2.1}
      {c | ¬ SieveStage2Good f c.1.1 c.2.1 θ c.2.2})
    (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
  have hcompl := PMF.toOuterMeasure_toReal_add_compl μ {c | QueryGoodAll f θ hθ c}
  linarith

/-- Shared Fourier reconstruction lemma: on `QueryGoodAll f θ hθ c`, `dim W_Q ≤ n` and there
exists `U ∈ GL_n(𝔽₂)` such that the reconstructed function `fTilde` satisfies
`|(fTilde ∘ U)^∧(S) - f̂(S)| ≤ θ` for every `S : Finset (Fin n)`. -/
private theorem exists_gl_fourier_approx_of_goodAll {n d N₁ m N₂ : ℕ}
    {f : BooleanFunction n} {θ : ℝ} (hθ : 0 < θ) {c : QueryTestCoins n d N₁ m N₂}
    (hgood : QueryGoodAll f θ hθ c) :
    let out := sieveEval θ c.2.1 c.1 c.2.2 f
    let fTilde := approxFourierFunc out.1 (relabelBucket n out.1 out.2.1)
      (empiricalFourierCoeff out.2.1 out.2.2)
    Module.finrank (ZMod 2) (colSubmodule out.1 out.2.1) ≤ n ∧
    ∃ U : GL (Fin n) (ZMod 2),
      ∀ S : Finset (Fin n),
        |fourierCoeff (linearTransform fTilde U) S -
          fourierCoeff (fun x ↦ signVal (f x)) S| ≤ θ := by
  classical
  dsimp only
  obtain ⟨hg1, hker, hest, hg2⟩ := hgood
  have hspec := (stage1Good_implies_isolated f hθ hg1).choose_spec
  set rep := (stage1Good_implies_isolated f hθ hg1).choose
  set ℬ := sieveSelectedBuckets f θ c.1
  set Q := fun i α ↦ sieveMatrixEntry f c.1.1 c.2.2 α (c.2.1 i)
  set vals := fun i ↦ f (c.2.1 i)
  have hout : sieveEval θ c.2.1 c.1 c.2.2 f = (ℬ, Q, vals) := sieveEval_eq θ c.2.1 c.1 c.2.2 f
  rw [hout]
  dsimp only
  have hQ : ∀ (i : Fin m) (α : Finset (Fin d)), α ∈ ℬ →
      signVal (Q i α) = chi ℝ (rep α) (c.2.1 i) :=
    fun i α hα ↦ sieveMatrixEntry_eq_chi f c.2.1 hg2 (fun β hβ ↦ (hspec.1 β hβ).2.2) hα i
  obtain ⟨hr, hrel_inj, U, hU⟩ :=
    exists_gl_relabel_of_kernelPreserved ℬ Q c.2.1 hspec.2.2.1 hQ hker
  refine ⟨hr, U, fun S ↦ ?_⟩
  rw [fourierCoeff_linearTransform, fourierCoeff_approxFourierFunc]
  by_cases hmem : ∃ α ∈ ℬ, rep α = S
  · obtain ⟨α₀, hα₀, rfl⟩ := hmem
    have hsum_eq : ∑ α ∈ ℬ,
        (if relabelBucket n ℬ Q α = dualAct U⁻¹ (rep α₀)
          then empiricalFourierCoeff Q vals α else 0) = empiricalFourierCoeff Q vals α₀ := by
      rw [hU α₀ hα₀]
      have hpt (α : Finset (Fin d)) (hα : α ∈ ℬ) :
          (if relabelBucket n ℬ Q α = relabelBucket n ℬ Q α₀
            then empiricalFourierCoeff Q vals α else 0) =
          if α = α₀ then empiricalFourierCoeff Q vals α₀ else 0 := by
        by_cases h : α = α₀
        · subst h; simp
        · have hne : relabelBucket n ℬ Q α ≠ relabelBucket n ℬ Q α₀ :=
            fun heq ↦ h (hrel_inj hα hα₀ heq)
          simp [h, hne]
      rw [sum_congr rfl hpt, sum_ite_eq' ℬ α₀]
      simp [hα₀]
    rw [hsum_eq]
    have hemp_eq : empiricalFourierCoeff Q vals α₀ =
        (∑ i : Fin m, signVal (f (c.2.1 i)) * chi ℝ (rep α₀) (c.2.1 i)) / (m : ℝ) := by
      unfold empiricalFourierCoeff
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [hQ i α₀ hα₀]
    rw [hemp_eq]
    exact hest α₀ hα₀
  · push Not at hmem
    have hsum_zero : ∑ α ∈ ℬ,
        (if relabelBucket n ℬ Q α = dualAct U⁻¹ S
          then empiricalFourierCoeff Q vals α else 0) = 0 := by
      refine sum_eq_zero fun α hα ↦ ?_
      have hne : relabelBucket n ℬ Q α ≠ dualAct U⁻¹ S := by
        intro heq
        rw [← hU α hα] at heq
        have heq' : (dualActEquiv U⁻¹) (rep α) = (dualActEquiv U⁻¹) S := by
          simpa only [coe_dualActEquiv] using heq
        exact hmem α hα ((dualActEquiv U⁻¹).injective heq')
      simp [hne]
    rw [hsum_zero, zero_sub, abs_neg]
    by_contra hgt
    push Not at hgt
    have h2 := hspec.2.1 S hgt.le
    exact hmem (bucketHash c.1.1 S) h2.1 h2.2

/-- Elementary query complexity upper bounds in terms of `u = t / ω ≥ 1`:
`2 N₁ + (m + 1) N₂ + m ≤ 10¹⁴ · (t/ω)⁶ · log²(2t/ω) ≤ 4 · 10¹⁴ · (t/ω)²⁴`. -/
private theorem query_budget_bounds_le {t ω : ℝ} (ht_ge : 1 / 2 ≤ t)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2) :
    let θ := ω / (12 * t)
    let d := sieveHashDim θ
    let N₁ := sieveWeightSamples d θ
    let m := querySampleCount θ
    let N₂ := sieveEvalSamples d m θ
    ((2 * N₁ + (m + 1) * N₂ + m : ℕ) : ℝ) ≤
      (10 ^ 14 : ℝ) * (t / ω) ^ 6 * (Real.log (2 * t / ω)) ^ 2 ∧
    ((2 * N₁ + (m + 1) * N₂ + m : ℕ) : ℝ) ≤ (4 * 10 ^ 14 : ℝ) * (t / ω) ^ 24 := by
  dsimp only
  set θ : ℝ := ω / (12 * t)
  set d := sieveHashDim θ
  set N₁ := sieveWeightSamples d θ
  set m := querySampleCount θ
  set N₂ := sieveEvalSamples d m θ
  set u : ℝ := t / ω
  have h2u_eq : 2 * u = 2 * t / ω := by simp only [u]; ring
  have hu_ge : (1 : ℝ) ≤ u := by
    rw [show u = t / ω from rfl, one_le_div hω0]; linarith
  have hθ_pos : 0 < θ := by positivity
  have hinvθ : 1 / θ = 12 * u := by simp only [θ, u]; field_simp [hω0.ne']
  have hθ_le1 : θ ≤ 1 := by
    have h12 : (12 : ℝ) ≤ 1 / θ := by rw [hinvθ]; linarith
    rw [le_div_iff₀ hθ_pos] at h12
    linarith
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * u) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith))
  have h2u_pos : 0 < 2 * u := by linarith
  have hpowd_le : (2 : ℝ) ^ d ≤ 20002 / θ ^ 4 := by
    have h1_le : (1 : ℝ) ≤ 1 / θ ^ 4 := by
      rw [one_le_div (by positivity)]
      exact pow_le_one₀ hθ_pos.le hθ_le1
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · rw [hd0, pow_zero]
      have h20002 : 20002 / θ ^ 4 = 20002 * (1 / θ ^ 4) := by ring
      linarith
    · have h1 : d - 1 < Nat.clog 2 (Nat.ceil (10000 / θ ^ 4)) := by
        rw [← sieveHashDim_eq θ]; omega
      have hlt : 2 ^ (d - 1) < Nat.ceil (10000 / θ ^ 4) :=
        (Nat.lt_clog_iff_pow_lt (by norm_num)).mp h1
      have hltR : (2 : ℝ) ^ (d - 1) < (Nat.ceil (10000 / θ ^ 4) : ℝ) := by exact_mod_cast hlt
      have hceil : (Nat.ceil (10000 / θ ^ 4) : ℝ) < 10000 / θ ^ 4 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hdpos]
      have hsplit : 20002 / θ ^ 4 = 2 * (10000 / θ ^ 4) + 2 * (1 / θ ^ 4) := by ring
      linarith
  have hinvθ2 : 1 / θ ^ 2 = 144 * u ^ 2 := by
    have : 1 / θ ^ 2 = (1 / θ) ^ 2 := by ring
    rw [this, hinvθ]; ring
  have hinvθ4 : 1 / θ ^ 4 = 20736 * u ^ 4 := by
    have : 1 / θ ^ 4 = (1 / θ) ^ 4 := by ring
    rw [this, hinvθ]; ring
  have hlog_800 : Real.log (800 / θ ^ 2) ≤ 20 * Real.log (2 * u) := by
    have hle : 800 / θ ^ 2 ≤ (2 * u) ^ 20 := by
      have h1 : 800 / θ ^ 2 = 115200 * u ^ 2 := by
        rw [show 800 / θ ^ 2 = 800 * (1 / θ ^ 2) by ring, hinvθ2]; ring
      rw [h1]
      have h20 : (2 * u) ^ 20 = 1048576 * u ^ 20 := by ring
      rw [h20]
      have hu20 : u ^ 2 ≤ u ^ 20 := pow_le_pow_right₀ hu_ge (by norm_num)
      nlinarith [sq_nonneg u]
    calc Real.log (800 / θ ^ 2)
        ≤ Real.log ((2 * u) ^ 20) := Real.log_le_log (by positivity) hle
      _ = 20 * Real.log (2 * u) := by rw [Real.log_pow]; norm_num
  have hm_le : (m : ℝ) ≤ 6000 * u ^ 2 * Real.log (2 * u) := by
    have hA : ((Nat.ceil (4 / θ ^ 2) + 7 : ℕ) : ℝ) ≤ 6000 * u ^ 2 * Real.log (2 * u) := by
      have hceil : (Nat.ceil (4 / θ ^ 2) : ℝ) < 4 / θ ^ 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h4 : 4 / θ ^ 2 = 576 * u ^ 2 := by
        rw [show 4 / θ ^ 2 = 4 * (1 / θ ^ 2) by ring, hinvθ2]; ring
      push_cast
      nlinarith [sq_nonneg u, hu_ge]
    have hB : ((Nat.ceil (2 / θ ^ 2 * Real.log (800 / θ ^ 2)) + 1 : ℕ) : ℝ) ≤
        6000 * u ^ 2 * Real.log (2 * u) := by
      have hlog_nn : 0 ≤ Real.log (800 / θ ^ 2) :=
        Real.log_nonneg (by
          rw [show 800 / θ ^ 2 = 800 * (1 / θ ^ 2) by ring, hinvθ2]; nlinarith)
      have hceil : (Nat.ceil (2 / θ ^ 2 * Real.log (800 / θ ^ 2)) : ℝ) <
          2 / θ ^ 2 * Real.log (800 / θ ^ 2) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 / θ ^ 2 = 288 * u ^ 2 := by
        rw [show 2 / θ ^ 2 = 2 * (1 / θ ^ 2) by ring, hinvθ2]; ring
      have hmul : 2 / θ ^ 2 * Real.log (800 / θ ^ 2) ≤ 288 * u ^ 2 * (20 * Real.log (2 * u)) := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left hlog_800 (by positivity)
      push_cast
      nlinarith [sq_nonneg u, hu_ge]
    have hmax : (m : ℝ) = max ((Nat.ceil (4 / θ ^ 2) + 7 : ℕ) : ℝ)
        ((Nat.ceil (2 / θ ^ 2 * Real.log (800 / θ ^ 2)) + 1 : ℕ) : ℝ) := by
      simp [m, querySampleCount]
    rw [hmax]
    exact max_le hA hB
  have hlog_N1 : Real.log (200 * (2 : ℝ) ^ d) ≤ 40 * Real.log (2 * u) := by
    have hle : 200 * (2 : ℝ) ^ d ≤ (2 * u) ^ 40 := by
      have h1 : 200 * (2 : ℝ) ^ d ≤ 200 * (20002 / θ ^ 4) := by linarith
      have h2 : 200 * (20002 / θ ^ 4) = 82952294400 * u ^ 4 := by
        rw [show 20002 / θ ^ 4 = 20002 * (1 / θ ^ 4) by ring, hinvθ4]; ring
      have h2_20 : (1000000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
      have h2_40 : (82952294400 : ℝ) ≤ (2 : ℝ) ^ 40 := by
        have : (2 : ℝ) ^ 40 = ((2 : ℝ) ^ 20) ^ 2 := by ring
        nlinarith
      rw [mul_pow]
      exact (h1.trans_eq h2).trans
        (mul_le_mul h2_40 (pow_le_pow_right₀ hu_ge (by norm_num)) (by positivity) (by positivity))
    exact (Real.log_le_log (by positivity) hle).trans_eq (by rw [Real.log_pow]; norm_num)
  have hN1_le : (N₁ : ℝ) ≤ (3 * 10 ^ 7 : ℝ) * u ^ 4 * Real.log (2 * u) := by
    have hlog_nn : 0 ≤ Real.log (200 * (2 : ℝ) ^ d) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num); linarith)
    have hceil := Nat.ceil_lt_add_one
      (a := 32 / θ ^ 4 * Real.log (200 * (2 : ℝ) ^ d)) (by positivity)
    have h32 : 32 / θ ^ 4 = 663552 * u ^ 4 := by
      rw [show 32 / θ ^ 4 = 32 * (1 / θ ^ 4) by ring, hinvθ4]; ring
    have hmul : 32 / θ ^ 4 * Real.log (200 * (2 : ℝ) ^ d) ≤
        663552 * u ^ 4 * (40 * Real.log (2 * u)) :=
      h32 ▸ mul_le_mul_of_nonneg_left hlog_N1 (by positivity)
    have hu4 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ hu_ge
    rw [show N₁ = Nat.ceil (32 / θ ^ 4 * Real.log (200 * (2 : ℝ) ^ d)) + 1 from
      sieveWeightSamples_eq d θ]
    push_cast
    nlinarith only [hceil, hmul, hu4, hlog_ge]
  have hlog_N2 : Real.log (200 * (max m 1 : ℝ) * (2 : ℝ) ^ d) ≤ 55 * Real.log (2 * u) := by
    have hlog_le_2u : Real.log (2 * u) ≤ 2 * u := by linarith [Real.log_le_sub_one_of_pos h2u_pos]
    have hmax_le : (max m 1 : ℝ) ≤ 12000 * u ^ 3 :=
      max_le (by
        have := mul_le_mul_of_nonneg_left hlog_le_2u (by positivity : (0 : ℝ) ≤ 6000 * u ^ 2)
        linarith only [hm_le, this]) (by have : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ hu_ge; linarith)
    have hle : 200 * (max m 1 : ℝ) * (2 : ℝ) ^ d ≤ (2 * u) ^ 55 := by
      have hprod : 200 * (max m 1 : ℝ) * (2 : ℝ) ^ d ≤
          200 * (12000 * u ^ 3) * (20002 / θ ^ 4) :=
        mul_le_mul (by linarith only [hmax_le]) hpowd_le (by positivity) (by positivity)
      have h2 : 200 * (12000 * u ^ 3) * (20002 / θ ^ 4) = 995427532800000 * u ^ 7 := by
        rw [show 20002 / θ ^ 4 = 20002 * (1 / θ ^ 4) by ring, hinvθ4]; ring
      have h2_20 : (1000000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
      have h2_15 : (30000 : ℝ) ≤ (2 : ℝ) ^ 15 := by norm_num
      have h2_55 : (995427532800000 : ℝ) ≤ (2 : ℝ) ^ 55 := by
        have h40 : (1000000000000 : ℝ) ≤ ((2 : ℝ) ^ 20) ^ 2 := by nlinarith only [h2_20]
        have hpow55 : (2 : ℝ) ^ 55 = ((2 : ℝ) ^ 20) ^ 2 * (2 : ℝ) ^ 15 := by ring
        nlinarith only [h40, h2_15, hpow55]
      rw [mul_pow]
      exact (hprod.trans_eq h2).trans
        (mul_le_mul h2_55 (pow_le_pow_right₀ hu_ge (by norm_num)) (by positivity) (by positivity))
    have hmax_pos : (0 : ℝ) < (max m 1 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact (Real.log_le_log (by positivity) hle).trans_eq (by rw [Real.log_pow]; norm_num)
  have hN2_le : (N₂ : ℝ) ≤ (4 * 10 ^ 7 : ℝ) * u ^ 4 * Real.log (2 * u) := by
    have hmax1 : (1 : ℝ) ≤ (max m 1 : ℝ) := le_max_right _ _
    have hlog_nn : 0 ≤ Real.log (200 * (max m 1 : ℝ) * (2 : ℝ) ^ d) :=
      Real.log_nonneg (by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num); nlinarith only [hmax1, this])
    have hceil := Nat.ceil_lt_add_one
      (a := 32 / θ ^ 4 * Real.log (200 * (max m 1 : ℝ) * (2 : ℝ) ^ d)) (by positivity)
    have h32 : 32 / θ ^ 4 = 663552 * u ^ 4 := by
      rw [show 32 / θ ^ 4 = 32 * (1 / θ ^ 4) by ring, hinvθ4]; ring
    have hmul : 32 / θ ^ 4 * Real.log (200 * (max m 1 : ℝ) * (2 : ℝ) ^ d) ≤
        663552 * u ^ 4 * (55 * Real.log (2 * u)) :=
      h32 ▸ mul_le_mul_of_nonneg_left hlog_N2 (by positivity)
    have hu4 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ hu_ge
    rw [show N₂ = Nat.ceil (32 / θ ^ 4 * Real.log (200 * (max m 1 : ℝ) * (2 : ℝ) ^ d)) + 1 from
      sieveEvalSamples_eq d m θ]
    push_cast
    nlinarith only [hceil, hmul, hu4, hlog_ge]
  have hm1_le : (m : ℝ) + 1 ≤ 6002 * u ^ 2 * Real.log (2 * u) := by
    have hu2 : (1 : ℝ) ≤ u ^ 2 := one_le_pow₀ hu_ge
    nlinarith only [hm_le, hu2, hlog_ge]
  have hmN2 : ((m : ℝ) + 1) * (N₂ : ℝ) ≤
      (6002 * (4 * 10 ^ 7) : ℝ) * u ^ 6 * (Real.log (2 * u)) ^ 2 := by
    have h1 := mul_le_mul hm1_le hN2_le (Nat.cast_nonneg N₂) (by positivity)
    have h2 : 6002 * u ^ 2 * Real.log (2 * u) * ((4 * 10 ^ 7 : ℝ) * u ^ 4 * Real.log (2 * u)) =
        (6002 * (4 * 10 ^ 7) : ℝ) * u ^ 6 * (Real.log (2 * u)) ^ 2 := by ring
    linarith only [h1, h2]
  have hu6 : u ^ 4 ≤ u ^ 6 := pow_le_pow_right₀ hu_ge (by norm_num)
  have hu26 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ hu_ge (by norm_num)
  have hL2 : Real.log (2 * u) ≤ 2 * (Real.log (2 * u)) ^ 2 := by nlinarith only [hlog_ge]
  have hN1_6 : (N₁ : ℝ) ≤ (6 * 10 ^ 7 : ℝ) * u ^ 6 * (Real.log (2 * u)) ^ 2 :=
    hN1_le.trans (by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hu6 (by positivity : (0 : ℝ) ≤ 3 * 10 ^ 7))
        hL2 (by linarith only [hlog_ge]) (by positivity)
      linarith only [this])
  have hm_6 : (m : ℝ) ≤ 12000 * u ^ 6 * (Real.log (2 * u)) ^ 2 :=
    hm_le.trans (by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hu26 (by positivity : (0 : ℝ) ≤ 6000))
        hL2 (by linarith only [hlog_ge]) (by positivity)
      linarith only [this])
  have hcast : ((2 * N₁ + (m + 1) * N₂ + m : ℕ) : ℝ) =
      2 * (N₁ : ℝ) + ((m : ℝ) + 1) * (N₂ : ℝ) + (m : ℝ) := by push_cast; ring
  have hbound1 : ((2 * N₁ + (m + 1) * N₂ + m : ℕ) : ℝ) ≤
      (10 ^ 14 : ℝ) * u ^ 6 * (Real.log (2 * u)) ^ 2 := by
    rw [hcast]
    have hpos : 0 ≤ u ^ 6 * (Real.log (2 * u)) ^ 2 := by positivity
    linarith only [hN1_6, hmN2, hm_6, hpos]
  refine ⟨by rwa [← h2u_eq], hbound1.trans ?_⟩
  have hlog_le : Real.log (2 * u) ≤ 2 * u := by linarith [Real.log_le_sub_one_of_pos h2u_pos]
  have hlog2 : (Real.log (2 * u)) ^ 2 ≤ 4 * u ^ 2 := by
    have := mul_le_mul hlog_le hlog_le (by linarith) (by positivity)
    linarith
  have hu8 : u ^ 8 ≤ u ^ 24 := pow_le_pow_right₀ hu_ge (by norm_num)
  have hstep1 : (10 ^ 14 : ℝ) * u ^ 6 * (Real.log (2 * u)) ^ 2 ≤
      (4 * 10 ^ 14 : ℝ) * u ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ (10 ^ 14 : ℝ) * u ^ 6)
    linarith
  exact hstep1.trans (mul_le_mul_of_nonneg_left hu8 (by positivity))

/-! ### Algorithm 2 (`algo 1 testing`) and Theorem `theorem: testing algorithm` -/

/-- Deterministic post-processing of the Implicit Sieve output in Algorithm 2 (Steps 3–8):
computes the column relabeling, constructs `f̃`, and tests the correlation against `G` over all
`A ∈ GL_n(𝔽₂)`. -/
noncomputable def postProcessLinear {n d m : ℕ} (G : BitString n → ℝ) (ε ω : ℝ)
    (out : SieveOutput d m) : TestOutcome := by
  classical
  let ℬ := out.1
  let Q := out.2.1
  let vals := out.2.2
  exact if Module.finrank (ZMod 2) (colSubmodule ℬ Q) ≤ n then
    let fTilde : BitString n → ℝ :=
      approxFourierFunc ℬ (relabelBucket n ℬ Q) (empiricalFourierCoeff Q vals)
    if ∃ A : GL (Fin n) (ZMod 2),
        1 - 2 * ε - ω / 2 ≤
          ∑ S : Finset (Fin n), fourierCoeff (linearTransform fTilde A) S * fourierCoeff G S then
      TestOutcome.accept
    else if ∀ A : GL (Fin n) (ZMod 2),
        ∑ S : Finset (Fin n), fourierCoeff (linearTransform fTilde A) S * fourierCoeff G S ≤
          1 - 2 * ε - 3 * ω / 2 then
      TestOutcome.reject
    else
      TestOutcome.fail
  else
    TestOutcome.fail

/-- Non-adaptive decision tree for Algorithm 2 (`algo 1 testing`) on random coins `(c₁, xs, c₂)`.
-/
noncomputable def queryLinearTestTree {n d N₁ m N₂ : ℕ} (θ : ℝ) (G : BitString n → ℝ) (ε ω : ℝ)
    (coins : QueryTestCoins n d N₁ m N₂) : DecisionTree (BitString n) TestOutcome :=
  (implicitSieveTree θ coins.2.1 coins.1 coins.2.2).map (postProcessLinear G ε ω)

/-- Worst-case query depth of `queryLinearTestTree`. -/
theorem depth_queryLinearTestTree_le {n d N₁ m N₂ : ℕ} (θ : ℝ) (G : BitString n → ℝ) (ε ω : ℝ)
    (coins : QueryTestCoins n d N₁ m N₂) :
    (queryLinearTestTree θ G ε ω coins).depth ≤ 2 * N₁ + (m + 1) * N₂ + m := by
  rw [queryLinearTestTree, DecisionTree.depth_map]
  exact depth_implicitSieveTree_le θ coins.2.1 coins.1 coins.2.2

/-- Monotonicity helper lifting soundness on `QueryGoodAll` to `≥ 2/3` probability. -/
private theorem prob_outcome_ge_of_goodAll {n : ℕ} {θ : ℝ} (hθ_pos : 0 < θ)
    (f : BooleanFunction n)
    (P : QueryTestCoins n (sieveHashDim θ) (sieveWeightSamples (sieveHashDim θ) θ)
      (querySampleCount θ) (sieveEvalSamples (sieveHashDim θ) (querySampleCount θ) θ) → Prop)
    (hsub : ∀ c, QueryGoodAll f θ hθ_pos c → P c) :
    (2 / 3 : ℝ) ≤ ((PMF.uniformOfFintype _).toOuterMeasure {c | P c}).toReal := by
  have hss : {c | QueryGoodAll f θ hθ_pos c} ⊆ {c | P c} := fun c hc ↦ hsub c hc
  have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono (μ := (PMF.uniformOfFintype _).toOuterMeasure) hss)
  linarith [prob_queryGoodAll_ge f hθ_pos]

/-- Theorem `theorem: testing algorithm` (`main.tex:233-237`): for any `α, ε, ω ∈ (0, 1/2]` with
`α ≤ ω / 4` and any known Boolean function `g : 𝔽₂ⁿ → {-1, 1}` with `t = ‖g‖_{1, α}`, Algorithm 2
is a non-adaptive randomized query algorithm whose worst-case query complexity is at most
`10¹⁴ · (t/ω)⁶ · log²(2t/ω) ≤ 4 · 10¹⁴ · (t/ω)²⁴` (strictly stronger than `Õ((t/ω)²⁴)`) and
which, for every unknown `f : 𝔽₂ⁿ → {-1, 1}`:
- outputs `TestOutcome.accept` with probability at least `2/3` (in fact `≥ 95/100`) if
  `δ_L(f, g) ≤ ε`, and
- outputs `TestOutcome.reject` with probability at least `2/3` (in fact `≥ 95/100`) if
  `δ_L(f, g) ≥ ε + ω`. -/
theorem query_linear_isomorphism_testing {n : ℕ} (g : BooleanFunction n) {α ε ω : ℝ}
    (hα0 : 0 < α) (_hα1 : α ≤ 1 / 2) (_hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 2)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2) (hα_le : α ≤ ω / 4) :
    let t := approxSpectralNorm α (fun x ↦ signVal (g x))
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (T : Ω → DecisionTree (BitString n) TestOutcome),
      (∀ coin : Ω, ((T coin).depth : ℝ) ≤
        (10 ^ 14 : ℝ) * (t / ω) ^ 6 * (Real.log (2 * t / ω)) ^ 2 ∧
        ((T coin).depth : ℝ) ≤ (4 * 10 ^ 14 : ℝ) * (t / ω) ^ 24) ∧
      (∀ f : BooleanFunction n,
        (linearDist f g ≤ ε →
          (2 / 3 : ℝ) ≤ ((PMF.uniformOfFintype Ω).toOuterMeasure
            {coin | (T coin).eval f = TestOutcome.accept}).toReal) ∧
        (ε + ω ≤ linearDist f g →
          (2 / 3 : ℝ) ≤ ((PMF.uniformOfFintype Ω).toOuterMeasure
            {coin | (T coin).eval f = TestOutcome.reject}).toReal)) := by
  classical
  dsimp only
  set t := approxSpectralNorm α (fun x ↦ signVal (g x))
  have ht_ge : (1 / 2 : ℝ) ≤ t := by
    linarith [one_sub_le_approxSpectralNorm_bool hα0.le g]
  have ht_pos : 0 < t := by linarith
  obtain ⟨G, hG_approx, hG_norm⟩ := exists_isApprox_spectralNorm_eq hα0.le (fun x ↦ signVal (g x))
  set θ : ℝ := ω / (12 * t)
  have hθ_pos : 0 < θ := by positivity
  set d := sieveHashDim θ
  set N₁ := sieveWeightSamples d θ
  set m := querySampleCount θ
  set N₂ := sieveEvalSamples d m θ
  refine ⟨QueryTestCoins n d N₁ m N₂, inferInstance, inferInstance,
    queryLinearTestTree θ G ε ω, ?_, ?_⟩
  · intro coin
    have hdepth := depth_queryLinearTestTree_le θ G ε ω coin
    have ⟨hb1, hb2⟩ := query_budget_bounds_le ht_ge hω0 hω1
    exact ⟨(Nat.cast_le.mpr hdepth).trans hb1, (Nat.cast_le.mpr hdepth).trans hb2⟩
  · intro f
    have hsound (c : QueryTestCoins n d N₁ m N₂) (hc : QueryGoodAll f θ hθ_pos c) :
        (linearDist f g ≤ ε → (queryLinearTestTree θ G ε ω c).eval f = TestOutcome.accept) ∧
        (ε + ω ≤ linearDist f g → (queryLinearTestTree θ G ε ω c).eval f = TestOutcome.reject) := by
      set out := sieveEval θ c.2.1 c.1 c.2.2 f
      set fTilde := approxFourierFunc out.1 (relabelBucket n out.1 out.2.1)
        (empiricalFourierCoeff out.2.1 out.2.2)
      obtain ⟨hr, U, hfourier_err⟩ := exists_gl_fourier_approx_of_goodAll hθ_pos hc
      have hcorr_err (A : GL (Fin n) (ZMod 2)) :
          |∑ S : Finset (Fin n),
              fourierCoeff (linearTransform fTilde (U * A)) S * fourierCoeff G S -
            ∑ S : Finset (Fin n),
              fourierCoeff (fun x ↦ signVal (linearTransform f A x)) S * fourierCoeff G S| ≤
            ω / 12 := by
        rw [← sum_sub_distrib]
        calc |∑ S : Finset (Fin n),
                (fourierCoeff (linearTransform fTilde (U * A)) S * fourierCoeff G S -
                  fourierCoeff (fun x ↦ signVal (linearTransform f A x)) S * fourierCoeff G S)|
            ≤ ∑ S : Finset (Fin n),
                |fourierCoeff (linearTransform fTilde (U * A)) S * fourierCoeff G S -
                  fourierCoeff (fun x ↦ signVal (linearTransform f A x)) S * fourierCoeff G S| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ S : Finset (Fin n), θ * |fourierCoeff G S| := by
              refine sum_le_sum fun S _ ↦ ?_
              rw [← sub_mul, abs_mul, ← linearTransform_linearTransform]
              rw [fourierCoeff_linearTransform (linearTransform fTilde U) A S]
              have hfun : (fun x ↦ signVal (linearTransform f A x)) =
                  linearTransform (fun x ↦ signVal (f x)) A := by
                funext x; simp [linearTransform_apply]
              rw [hfun, fourierCoeff_linearTransform (fun x ↦ signVal (f x)) A S]
              exact mul_le_mul_of_nonneg_right (hfourier_err (dualAct A⁻¹ S)) (abs_nonneg _)
          _ = θ * spectralNorm G := by rw [← mul_sum, spectralNorm_eq_sum]
          _ ≤ θ * t := mul_le_mul_of_nonneg_left hG_norm.le (by positivity)
          _ = ω / 12 := by simp only [θ]; field_simp [ht_pos.ne']
      have heval : (queryLinearTestTree θ G ε ω c).eval f = postProcessLinear G ε ω out := by
        rw [queryLinearTestTree, DecisionTree.eval_map, eval_implicitSieveTree]
      rw [heval]
      unfold postProcessLinear
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hr hnot]
      constructor
      · intro hclose
        obtain ⟨A, hA⟩ := (linearDist_le_iff f g ε).mp hclose
        have h1 := affine_testing_corr_ge f g G hG_approx A hA
        have h2 := (abs_le.mp (hcorr_err A)).1
        have hex : ∃ B : GL (Fin n) (ZMod 2),
            1 - 2 * ε - ω / 2 ≤
              ∑ S : Finset (Fin n), fourierCoeff (linearTransform fTilde B) S * fourierCoeff G S :=
          ⟨U * A, by linarith⟩
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd hex hnot
      · intro hfar
        have hall : ∀ B : GL (Fin n) (ZMod 2),
            ∑ S : Finset (Fin n), fourierCoeff (linearTransform fTilde B) S * fourierCoeff G S ≤
              1 - 2 * ε - 3 * ω / 2 := by
          intro B
          have hA_far := (le_linearDist_iff f g (ε + ω)).mp hfar (U⁻¹ * B)
          have h1 := affine_testing_corr_le_of_dist_ge f g G hG_approx (U⁻¹ * B) hA_far
          have h2 := (abs_le.mp (hcorr_err (U⁻¹ * B))).2
          rw [← mul_assoc, mul_inv_cancel, one_mul] at h2
          linarith
        have hnot : ¬ ∃ B : GL (Fin n) (ZMod 2),
            1 - 2 * ε - ω / 2 ≤
              ∑ S : Finset (Fin n),
                fourierCoeff (linearTransform fTilde B) S * fourierCoeff G S := by
          rintro ⟨B, hB⟩; linarith [hall B]
        rw [ite_eq_right_iff.mpr fun hex ↦ absurd hex hnot]
        exact ite_eq_left_iff.mpr fun hna ↦ absurd hall hna
    exact ⟨fun hclose ↦ prob_outcome_ge_of_goodAll hθ_pos f _ fun c hc ↦ (hsound c hc).1 hclose,
      fun hfar ↦ prob_outcome_ge_of_goodAll hθ_pos f _ fun c hc ↦ (hsound c hc).2 hfar⟩

/-- Promise relation for tolerant linear isomorphism testing in the query model (known `g`). -/
def QueryLinearIsoRel {n : ℕ} (g : BooleanFunction n) (ε ω : ℝ)
    (f : BooleanFunction n) (b : Bool) : Prop :=
  (linearDist f g ≤ ε → b = true) ∧ (ε + ω ≤ linearDist f g → b = false)

/-- `Cslib.RandomizedCost.ecomplexity` corollary of Theorem `theorem: testing algorithm` in the
canonical `DecisionTree.randomizedCost` model. -/
theorem ecomplexity_query_linear_isomorphism_testing_le {n : ℕ} (g : BooleanFunction n)
    {α ε ω : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2) (hα_le : α ≤ ω / 4) :
    let t := approxSpectralNorm α (fun x ↦ signVal (g x))
    ∃ q : ℕ,
      (q : ℝ) ≤ (10 ^ 14 : ℝ) * (t / ω) ^ 6 * (Real.log (2 * t / ω)) ^ 2 ∧
      (q : ℝ) ≤ (4 * 10 ^ 14 : ℝ) * (t / ω) ^ 24 ∧
      (DecisionTree.randomizedCost (BitString n) Bool).ecomplexity (1 / 3)
        (QueryLinearIsoRel g ε ω) Set.univ ≤ q := by
  classical
  dsimp only
  obtain ⟨Ω, _, _, T, hdepth, hcorr⟩ :=
    query_linear_isomorphism_testing g hα0 hα1 hε0 hε1 hω0 hω1 hα_le
  let Tbool : Ω → DecisionTree (BitString n) Bool :=
    fun coin ↦ (T coin).map fun o ↦ decide (o = TestOutcome.accept)
  let q : ℕ := Finset.univ.sup fun coin : Ω ↦ (Tbool coin).depth
  obtain ⟨coin₀, -, hcoin₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun coin : Ω ↦ (Tbool coin).depth)
  have hq_eq : (T coin₀).depth = q := (DecisionTree.depth_map _ _).symm.trans hcoin₀.symm
  refine ⟨q, hq_eq ▸ (hdepth coin₀).1, hq_eq ▸ (hdepth coin₀).2, ?_⟩
  let μ := (PMF.uniformOfFintype Ω).map Tbool
  have hsol : (DecisionTree.randomizedCost (BitString n) Bool).Solves μ (1 / 3)
      (QueryLinearIsoRel g ε ω) Set.univ := by
    intro f _
    rw [RandomizedCost.errorProb, PMF.errorProb, PMF.toOuterMeasure_map_apply]
    dsimp only [DecisionTree.randomizedCost]
    change ((PMF.uniformOfFintype Ω).toOuterMeasure
      {coin : Ω | ¬ QueryLinearIsoRel g ε ω f ((Tbool coin).eval f)}).toReal ≤ 1 / 3
    have herr (o : TestOutcome) (hgood : (2 / 3 : ℝ) ≤ ((PMF.uniformOfFintype Ω).toOuterMeasure
        {coin | (T coin).eval f = o}).toReal)
        (himp : ∀ coin, (T coin).eval f = o → QueryLinearIsoRel g ε ω f ((Tbool coin).eval f)) :
        ((PMF.uniformOfFintype Ω).toOuterMeasure
          {coin | ¬ QueryLinearIsoRel g ε ω f ((Tbool coin).eval f)}).toReal ≤ 1 / 3 := by
      have hsub : {coin | ¬ QueryLinearIsoRel g ε ω f ((Tbool coin).eval f)} ⊆
          {coin | (T coin).eval f = o}ᶜ := fun coin hnot ho ↦ hnot (himp coin ho)
      have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono (μ := (PMF.uniformOfFintype Ω).toOuterMeasure) hsub)
      linarith [PMF.toOuterMeasure_toReal_add_compl (PMF.uniformOfFintype Ω)
        {coin | (T coin).eval f = o}]
    by_cases hclose : linearDist f g ≤ ε
    · exact herr TestOutcome.accept ((hcorr f).1 hclose) fun coin hacc ↦
        ⟨fun _ ↦ by simp [Tbool, hacc], fun hfar ↦ absurd hfar (by linarith)⟩
    · by_cases hfar : ε + ω ≤ linearDist f g
      · exact herr TestOutcome.reject ((hcorr f).2 hfar) fun coin hrej ↦
          ⟨fun hc ↦ absurd hc hclose, fun _ ↦ by simp [Tbool, hrej]⟩
      · have hemp : {coin : Ω | ¬ QueryLinearIsoRel g ε ω f ((Tbool coin).eval f)} = ∅ := by
          ext coin; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
          exact ⟨fun hc ↦ absurd hc hclose, fun hf ↦ absurd hf hfar⟩
        rw [hemp]; simp
  exact (RandomizedCost.ecomplexity_le_maxCost hsol).trans
    (PMF.maxCost_map_le_of_le (DecisionTree.randomizedCost (BitString n) Bool).cost Tbool
      (PMF.uniformOfFintype Ω) fun coin _ ↦
        Finset.le_sup (f := fun c : Ω ↦ (Tbool c).depth) (mem_univ coin))

/-! ### Section 6 Conclusion remark: affine isomorphism query testing extension -/

/-- Fourier coefficients of an affine transformation `x ↦ f(Ax + a)`:
`(f ∘ (A, a))^∧(T) = χ_{(A⁻¹)ᵀ T}(a) · f̂((A⁻¹)ᵀ T)`. -/
theorem fourierCoeff_affineTransform {n : ℕ} (f : BitString n → ℝ)
    (A : GL (Fin n) (ZMod 2)) (a : BitString n) (T : Finset (Fin n)) :
    fourierCoeff (affineTransform f A a) T =
      chi ℝ (dualAct A⁻¹ T) a * fourierCoeff f (dualAct A⁻¹ T) := by
  have heq : affineTransform f A a = linearTransform (fun x ↦ f (x + a)) A := by
    funext x
    rw [affineTransform_apply, linearTransform_apply]
  rw [heq, fourierCoeff_linearTransform]
  exact fourierCoeff_comp_add f a (dualAct A⁻¹ T)

/-- Composition of a linear map `U` with an affine map `(A, a)`. -/
theorem affineTransform_linearTransform {n : ℕ} {α : Type*} (f : BitString n → α)
    (U A : GL (Fin n) (ZMod 2)) (a : BitString n) :
    affineTransform (linearTransform f U) A a = affineTransform f (U * A) (linearAct U a) := by
  funext x
  simp [affineTransform_apply, linearTransform_apply, linearAct_add, linearAct_mul]

/-- Deterministic post-processing for affine isomorphism testing (Section 6 Conclusion,
`main.tex:843`): tests correlation against `G` over all `(A, a) ∈ GL_n(𝔽₂) × 𝔽₂ⁿ`. -/
noncomputable def postProcessAffine {n d m : ℕ} (G : BitString n → ℝ) (ε ω : ℝ)
    (out : SieveOutput d m) : TestOutcome := by
  classical
  let ℬ := out.1
  let Q := out.2.1
  let vals := out.2.2
  exact if Module.finrank (ZMod 2) (colSubmodule ℬ Q) ≤ n then
    let fTilde : BitString n → ℝ :=
      approxFourierFunc ℬ (relabelBucket n ℬ Q) (empiricalFourierCoeff Q vals)
    if ∃ (A : GL (Fin n) (ZMod 2)) (a : BitString n),
        1 - 2 * ε - ω / 2 ≤
          ∑ S : Finset (Fin n), fourierCoeff (affineTransform fTilde A a) S * fourierCoeff G S then
      TestOutcome.accept
    else if ∀ (A : GL (Fin n) (ZMod 2)) (a : BitString n),
        ∑ S : Finset (Fin n), fourierCoeff (affineTransform fTilde A a) S * fourierCoeff G S ≤
          1 - 2 * ε - 3 * ω / 2 then
      TestOutcome.reject
    else
      TestOutcome.fail
  else
    TestOutcome.fail

/-- Non-adaptive decision tree for affine isomorphism query testing (Section 6, `main.tex:843`).
-/
noncomputable def queryAffineTestTree {n d N₁ m N₂ : ℕ} (θ : ℝ) (G : BitString n → ℝ) (ε ω : ℝ)
    (coins : QueryTestCoins n d N₁ m N₂) : DecisionTree (BitString n) TestOutcome :=
  (implicitSieveTree θ coins.2.1 coins.1 coins.2.2).map (postProcessAffine G ε ω)

/-- Section 6 Conclusion remark (`main.tex:843`): Theorem `theorem: testing algorithm` extends to
tolerant affine isomorphism testing (`δ_affine(f, g) ≤ ε` vs `δ_affine(f, g) ≥ ε + ω`) with the
exact same query complexity `O((t/ω)⁶ log²(2t/ω)) ≤ 4 · 10¹⁴ · (t/ω)²⁴` and error probability at
most `1/3`. -/
theorem query_affine_isomorphism_testing {n : ℕ} (g : BooleanFunction n) {α ε ω : ℝ}
    (hα0 : 0 < α) (_hα1 : α ≤ 1 / 2) (_hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 2)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2) (hα_le : α ≤ ω / 4) :
    let t := approxSpectralNorm α (fun x ↦ signVal (g x))
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (T : Ω → DecisionTree (BitString n) TestOutcome),
      (∀ coin : Ω, ((T coin).depth : ℝ) ≤
        (10 ^ 14 : ℝ) * (t / ω) ^ 6 * (Real.log (2 * t / ω)) ^ 2 ∧
        ((T coin).depth : ℝ) ≤ (4 * 10 ^ 14 : ℝ) * (t / ω) ^ 24) ∧
      (∀ f : BooleanFunction n,
        (affineDist f g ≤ ε →
          (2 / 3 : ℝ) ≤ ((PMF.uniformOfFintype Ω).toOuterMeasure
            {coin | (T coin).eval f = TestOutcome.accept}).toReal) ∧
        (ε + ω ≤ affineDist f g →
          (2 / 3 : ℝ) ≤ ((PMF.uniformOfFintype Ω).toOuterMeasure
            {coin | (T coin).eval f = TestOutcome.reject}).toReal)) := by
  classical
  dsimp only
  set t := approxSpectralNorm α (fun x ↦ signVal (g x))
  have ht_ge : (1 / 2 : ℝ) ≤ t := by
    linarith [one_sub_le_approxSpectralNorm_bool hα0.le g]
  have ht_pos : 0 < t := by linarith
  obtain ⟨G, hG_approx, hG_norm⟩ := exists_isApprox_spectralNorm_eq hα0.le (fun x ↦ signVal (g x))
  set θ : ℝ := ω / (12 * t)
  have hθ_pos : 0 < θ := by positivity
  set d := sieveHashDim θ
  set N₁ := sieveWeightSamples d θ
  set m := querySampleCount θ
  set N₂ := sieveEvalSamples d m θ
  refine ⟨QueryTestCoins n d N₁ m N₂, inferInstance, inferInstance,
    queryAffineTestTree θ G ε ω, ?_, ?_⟩
  · intro coin
    have hdepth : (queryAffineTestTree θ G ε ω coin).depth ≤ 2 * N₁ + (m + 1) * N₂ + m := by
      rw [queryAffineTestTree, DecisionTree.depth_map]
      exact depth_implicitSieveTree_le θ coin.2.1 coin.1 coin.2.2
    have ⟨hb1, hb2⟩ := query_budget_bounds_le ht_ge hω0 hω1
    exact ⟨(Nat.cast_le.mpr hdepth).trans hb1, (Nat.cast_le.mpr hdepth).trans hb2⟩
  · intro f
    have hsound (c : QueryTestCoins n d N₁ m N₂) (hc : QueryGoodAll f θ hθ_pos c) :
        (affineDist f g ≤ ε → (queryAffineTestTree θ G ε ω c).eval f = TestOutcome.accept) ∧
        (ε + ω ≤ affineDist f g → (queryAffineTestTree θ G ε ω c).eval f = TestOutcome.reject) := by
      set out := sieveEval θ c.2.1 c.1 c.2.2 f
      set fTilde := approxFourierFunc out.1 (relabelBucket n out.1 out.2.1)
        (empiricalFourierCoeff out.2.1 out.2.2)
      obtain ⟨hr, U, hfourier_err⟩ := exists_gl_fourier_approx_of_goodAll hθ_pos hc
      have hcorr_err (A : GL (Fin n) (ZMod 2)) (a : BitString n) :
          |∑ S : Finset (Fin n),
              fourierCoeff (affineTransform fTilde (U * A) (linearAct U a)) S * fourierCoeff G S -
            ∑ S : Finset (Fin n),
              fourierCoeff (fun x ↦ signVal (affineTransform f A a x)) S * fourierCoeff G S| ≤
            ω / 12 := by
        rw [← sum_sub_distrib]
        calc |∑ S : Finset (Fin n),
                (fourierCoeff (affineTransform fTilde (U * A) (linearAct U a)) S *
                    fourierCoeff G S -
                  fourierCoeff (fun x ↦ signVal (affineTransform f A a x)) S * fourierCoeff G S)|
            ≤ ∑ S : Finset (Fin n),
                |fourierCoeff (affineTransform fTilde (U * A) (linearAct U a)) S *
                    fourierCoeff G S -
                  fourierCoeff (fun x ↦ signVal (affineTransform f A a x)) S * fourierCoeff G S| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ S : Finset (Fin n), θ * |fourierCoeff G S| := by
              refine sum_le_sum fun S _ ↦ ?_
              rw [← sub_mul, abs_mul, ← affineTransform_linearTransform,
                fourierCoeff_affineTransform]
              have hfun : (fun x ↦ signVal (affineTransform f A a x)) =
                  affineTransform (fun x ↦ signVal (f x)) A a := by
                funext x; simp [affineTransform_apply]
              rw [hfun, fourierCoeff_affineTransform, ← mul_sub, abs_mul, abs_chi, one_mul]
              exact mul_le_mul_of_nonneg_right (hfourier_err (dualAct A⁻¹ S)) (abs_nonneg _)
          _ = θ * spectralNorm G := by rw [← mul_sum, spectralNorm_eq_sum]
          _ ≤ θ * t := mul_le_mul_of_nonneg_left hG_norm.le (by positivity)
          _ = ω / 12 := by simp only [θ]; field_simp [ht_pos.ne']
      have heval : (queryAffineTestTree θ G ε ω c).eval f = postProcessAffine G ε ω out := by
        rw [queryAffineTestTree, DecisionTree.eval_map, eval_implicitSieveTree]
      rw [heval]
      unfold postProcessAffine
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hr hnot]
      constructor
      · intro hclose
        obtain ⟨A, a, hAa_eq⟩ := exists_affineDist_eq f g
        have hAa : fracHammingDist (affineTransform f A a) g ≤ ε := hAa_eq ▸ hclose
        have h1 := (distance_le_iff_fourier_corr (affineTransform f A a) g ε).mp hAa
        have h2 := (abs_le.mp (abs_corr_sub_corr_le (affineTransform f A a) g G hG_approx)).1
        have h3 := (abs_le.mp (hcorr_err A a)).1
        have hex : ∃ (B : GL (Fin n) (ZMod 2)) (b : BitString n),
            1 - 2 * ε - ω / 2 ≤
              ∑ S : Finset (Fin n),
                fourierCoeff (affineTransform fTilde B b) S * fourierCoeff G S :=
          ⟨U * A, linearAct U a, by linarith⟩
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd hex hnot
      · intro hfar
        have hall : ∀ (B : GL (Fin n) (ZMod 2)) (b : BitString n),
            ∑ S : Finset (Fin n),
              fourierCoeff (affineTransform fTilde B b) S * fourierCoeff G S ≤
              1 - 2 * ε - 3 * ω / 2 := by
          intro B b
          set A := U⁻¹ * B
          set a := linearAct U⁻¹ b
          have hAa_far : ε + ω ≤ fracHammingDist (affineTransform f A a) g :=
            hfar.trans (affineDist_le f g A a)
          have h1 := sum_fourierCoeff_mul_eq_one_sub_two_mul_fracHammingDist
            (affineTransform f A a) g
          have h2 := (abs_le.mp (abs_corr_sub_corr_le (affineTransform f A a) g G hG_approx)).2
          have h3 := (abs_le.mp (hcorr_err A a)).2
          have hUA : U * A = B := by simp [A, ← mul_assoc]
          have hUa : linearAct U a = b := by simp [a, ← linearAct_mul]
          rw [hUA, hUa] at h3
          linarith
        have hnot : ¬ ∃ (B : GL (Fin n) (ZMod 2)) (b : BitString n),
            1 - 2 * ε - ω / 2 ≤
              ∑ S : Finset (Fin n),
                fourierCoeff (affineTransform fTilde B b) S * fourierCoeff G S := by
          rintro ⟨B, b, hBb⟩
          linarith [hall B b]
        rw [ite_eq_right_iff.mpr fun hex ↦ absurd hex hnot]
        exact ite_eq_left_iff.mpr fun hna ↦ absurd hall hna
    exact ⟨fun hclose ↦ prob_outcome_ge_of_goodAll hθ_pos f _ fun c hc ↦ (hsound c hc).1 hclose,
      fun hfar ↦ prob_outcome_ge_of_goodAll hθ_pos f _ fun c hc ↦ (hsound c hc).2 hfar⟩

/-! ### Non-degenerate joint-hypothesis non-vacuity witness -/

/-- Non-degenerate joint-hypothesis witness confirming that the hypotheses of Theorem
`theorem: testing algorithm` (and `lem: affine testing`, `theorem: communication protocol`) are
simultaneously satisfied by non-constant Boolean functions on `n = 2` variables (`g(x) = x₀ ⊕ x₁`,
`f(x) = x₀ ∧ x₁`, `α = 1/16`, `ε = 1/4`, `ω = 1/4`, `δ_L(f, g) = 1/4`). -/
theorem nonvacuity_testing_hypotheses :
    ∃ (f g : BooleanFunction 2) (α ε ω : ℝ),
      (∃ x y : BitString 2, f x ≠ f y) ∧
      (∃ x y : BitString 2, g x ≠ g y) ∧
      0 < α ∧ α ≤ 1 / 2 ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < ω ∧ ω ≤ 1 / 2 ∧ α ≤ ω / 4 ∧
      linearDist f g = 1 / 4 := by
  let f : BooleanFunction 2 := fun x ↦ x 0 && x 1
  let g : BooleanFunction 2 := fun x ↦ xor (x 0) (x 1)
  refine ⟨f, g, 1 / 16, 1 / 4, 1 / 4, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · refine ⟨fun _ ↦ false, fun _ ↦ true, by decide⟩
  · refine ⟨fun _ ↦ false, fun i ↦ decide (i = 0), by decide⟩
  · have hge : ∀ M : GL (Fin 2) (ZMod 2),
        (1 / 4 : ℝ) ≤ fracHammingDist (linearTransform f M) g := by
      intro M
      rw [fracHammingDist_eq]
      have hne : linearTransform f M ≠ g := by
        intro heq
        have hcard_f : #(univ.filter fun x : BitString 2 ↦ linearTransform f M x = true) = 1 := by
          have hbij : #(univ.filter fun x : BitString 2 ↦ linearTransform f M x = true) =
              #(univ.filter fun x : BitString 2 ↦ f x = true) :=
            Finset.card_bij (fun x _ ↦ linearAct M x)
              (fun x hx ↦ by simpa [linearTransform_apply] using hx)
              (fun x₁ _ x₂ _ h ↦ (linearActEquiv M).injective
                (by simpa only [coe_linearActEquiv] using h))
              (fun y hy ↦ ⟨linearAct M⁻¹ y,
                by simpa [linearTransform_apply, ← linearAct_mul] using hy,
                by simp [← linearAct_mul]⟩)
          rw [hbij]
          decide
        have hcard_g : #(univ.filter fun x : BitString 2 ↦ g x = true) = 2 := by decide
        rw [heq] at hcard_f
        omega
      have hpos : 1 ≤ hammingDist (linearTransform f M) g := by
        unfold hammingDist
        refine Finset.one_le_card.mpr ?_
        obtain ⟨x, hx⟩ : ∃ x, linearTransform f M x ≠ g x := Function.ne_iff.mp hne
        exact ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩
      have hcast : (1 : ℝ) ≤ (hammingDist (linearTransform f M) g : ℝ) := by exact_mod_cast hpos
      norm_num
      linarith
    have hle : linearDist f g ≤ 1 / 4 := by
      let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 1]
      have hA2 : A * A = 1 := by decide
      let M : GL (Fin 2) (ZMod 2) := ⟨A, A, hA2, hA2⟩
      refine (linearDist_le f g M).trans ?_
      rw [fracHammingDist_eq]
      have hhd : hammingDist (linearTransform f M) g = 1 := by
        unfold hammingDist
        refine Finset.card_eq_one.mpr ⟨fun i ↦ decide (i = 0), ?_⟩
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_singleton, linearTransform_apply]
        have hact : linearAct M x 0 = xor (x 0) (x 1) ∧ linearAct M x 1 = x 1 := by
          have hz := toZModSpace_linearAct M x
          have h00 : M.val 0 0 = 1 := rfl
          have h01 : M.val 0 1 = 1 := rfl
          have h10 : M.val 1 0 = 0 := rfl
          have h11 : M.val 1 1 = 1 := rfl
          have h0 : bitEquiv.symm (linearAct M x 0) =
              bitEquiv.symm (x 0) + bitEquiv.symm (x 1) := by
            have hz0 := congrFun hz 0
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01, one_mul, one_mul,
              toZModSpace_apply, toZModSpace_apply, toZModSpace_apply] at hz0
            exact hz0
          have h1 : bitEquiv.symm (linearAct M x 1) = bitEquiv.symm (x 1) := by
            have hz1 := congrFun hz 1
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11, zero_mul, one_mul, zero_add,
              toZModSpace_apply, toZModSpace_apply] at hz1
            exact hz1
          have hxor : bitEquiv.symm (x 0) + bitEquiv.symm (x 1) =
              bitEquiv.symm (xor (x 0) (x 1)) := by
            cases x 0 <;> cases x 1 <;> decide
          exact ⟨bitEquiv.symm.injective (h0.trans hxor), bitEquiv.symm.injective h1⟩
        have hfx : f (linearAct M x) = (xor (x 0) (x 1) && x 1) := by
          simp only [f, hact.1, hact.2]
        rw [hfx]
        cases h0 : x 0 <;> cases h1 : x 1 <;> simp [g, h0, h1, funext_iff, Fin.forall_fin_two]
      rw [hhd]
      norm_num
    exact le_antisymm hle ((le_linearDist_iff f g (1 / 4)).mpr hge)

end Papers.arxiv_2308_02662
