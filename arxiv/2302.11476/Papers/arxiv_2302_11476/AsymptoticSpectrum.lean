module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Jarosław Błasiok, "Matrix
   Multiplication and Number On the Forehead Communication", arXiv:2302.11476,
   https://arxiv.org/abs/2302.11476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2302_11476.ColoringAndHypergraph
public import Papers.arxiv_2302_11476.Communication
public import Papers.arxiv_2302_11476.Defs
public import Papers.arxiv_2302_11476.SliceRankAndCapSet

import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Rank Methods and the Asymptotic Spectrum

This module formalizes Section 2.9 of `arXiv:2302.11476` (`math.tex:478-555`) unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `commComplexity_ge_logb_of_subadditive` (`thm:subadditive`, `math.tex:485-500`): any nonneg,
  sub-additive, zeroing-out-monotone tensor measure `r` gives `CC(I, P) ≥ log₂(r(I) / r(P))`,
  instantiated for both `tensorRank` and `sliceRank`.
- `tensorRank_allOnes`, `commComplexity_nih_ge_logb_tensorRank` (`math.tex:515`): Number In Hand
  log-rank lower bound `CC(I, P_NIH) ≥ log₂ R(I)`.
- `sq_le_tensorRank_mm`, `rpow_omega_le_tensorRank_mm`, `tensorRank_mm_le_rpow_of_gt_omega`, and
  `commComplexity_nof_ge_of_tensorRank` (`math.tex:11, 520`): bridge between `tensorRank` and
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega`, yielding the NOF lower bound
  `CC(I, P_NOF) ≥ (c - ω - ε) log₂ N` whenever `R(I) ≥ N^c`.
- `IsIdentification`, `dsum2`, `commComplexity_ge_logb_of_asymptoticSpectrum` (`thm:asymptspectrum`,
  `math.tex:529-546`) with sharp sub-additivity for direct sums (`≤`), plus the compiling Case-1
  counterexample `thm_asymptspectrum_literal_superadd_counterexample` to the literal `≥` typo at
  `math.tex:536`.
- `zeroOutSubrank_dsum2`, `zeroOutSubrank_le_of_isIdentification` (`math.tex:548-554`): `Q_zo`
  is additive for direct sums and monotone under combinatorial identifications.
-/

public section

namespace Papers.arxiv_2302_11476

open Finset Filter Matrix
open Cslib (Tensor)
open Cslib.Circuits.Arithmetic.MatrixMultiplication

/-! ### Sub-Additive & Zeroing-Out-Monotone Measures (`thm:subadditive`, `math.tex:485-523`) -/

section SubadditiveLowerBound

/-- Every accepting tensor `T.acceptTensor K` decomposes as a sum over leaves of a solving protocol
`p` of zeroing-outs of `T.commTensor K` (`math.tex:481-499`). -/
theorem acceptTensor_eq_sum_leaf_zeroOut {K A B C : Type*} [CommSemiring K]
    {T : PromiseProblem A B C} {p : BlackboardProtocol A B C} (hsol : p.Solves T) :
    T.acceptTensor K =
      ∑ l : Fin p.leafCount,
        tensorZeroOut (T.commTensor K) (p.leafAcceptSet l).1 (p.leafAcceptSet l).2.1
          (p.leafAcceptSet l).2.2 := by
  classical
  funext a b c
  simp only [PromiseProblem.acceptTensor_apply_eq_ite, PromiseProblem.commTensor_apply_eq_ite,
    Finset.sum_apply, tensorZeroOut_apply_eq_ite]
  by_cases hA : (a, b, c) ∈ T.accept
  · have hP : (a, b, c) ∈ T.promise := T.accept_subset hA
    have hacc : p.accepts (a, b, c) = true := (hsol (a, b, c) hP).mpr hA
    simp only [hA, ↓reduceIte]
    symm
    rw [Finset.sum_eq_single (p.leafIdx (a, b, c))]
    · have hmem := (p.mem_leafAcceptSet_iff (p.leafIdx (a, b, c)) (a, b, c)).mpr ⟨rfl, hacc⟩
      simp [hmem, hP]
    · intro l _ hl
      have hnot : ¬ (a ∈ (p.leafAcceptSet l).1 ∧ b ∈ (p.leafAcceptSet l).2.1 ∧
          c ∈ (p.leafAcceptSet l).2.2) := by
        rw [p.mem_leafAcceptSet_iff l (a, b, c)]
        rintro ⟨hIdx, _⟩
        exact hl hIdx.symm
      simp only [hnot, ↓reduceIte]
    · intro h; exact absurd (mem_univ _) h
  · simp only [hA, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hP : (a, b, c) ∈ T.promise
    · have hrej : p.accepts (a, b, c) ≠ true := fun h => hA ((hsol (a, b, c) hP).mp h)
      have hnot : ¬ (a ∈ (p.leafAcceptSet l).1 ∧ b ∈ (p.leafAcceptSet l).2.1 ∧
          c ∈ (p.leafAcceptSet l).2.2) := by
        rw [p.mem_leafAcceptSet_iff l (a, b, c)]
        rintro ⟨_, hacc⟩
        exact hrej hacc
      simp only [hnot, ↓reduceIte]
    · simp [hP]

/-- **Theorem (`thm:subadditive`, `math.tex:485-500`)**:
For any sub-additive, zeroing-out-monotone function `r : Tensor K A B C → ℝ`, every promise
problem `T = (I, P)` with `r(P) > 0` and `r(I) > 0` satisfies
`log₂(r(I) / r(P)) ≤ CC(I, P)`. -/
theorem commComplexity_ge_logb_of_subadditive {K A B C : Type*} [CommSemiring K]
    [Finite A] [Finite B]
    (r : Tensor K A B C → ℝ)
    (hr_add : ∀ X Y, r (X + Y) ≤ r X + r Y)
    (hr_zo : ∀ X Y, IsTensorZeroingOut X Y → r X ≤ r Y)
    (T : PromiseProblem A B C)
    (hP_pos : 0 < r (T.commTensor K)) (hI_pos : 0 < r (T.acceptTensor K)) :
    Real.logb 2 (r (T.acceptTensor K) / r (T.commTensor K)) ≤ (commComplexity T : ℝ) := by
  obtain ⟨p, hsol, hdepth⟩ := exists_protocol_depth_le_commComplexity T
  have hsum_le : ∀ (s : Finset (Fin p.leafCount)), s.Nonempty →
      ∀ (f : Fin p.leafCount → Tensor K A B C),
      (∀ l ∈ s, r (f l) ≤ r (T.commTensor K)) →
      r (∑ l ∈ s, f l) ≤ (s.card : ℝ) * r (T.commTensor K) := by
    intro s hs f hf
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simpa using hf a (mem_singleton_self a)
    | cons a s ha hs ih =>
      rw [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hr_add (f a) (∑ l ∈ s, f l)
      have h2 := hf a (mem_cons_self a s)
      have h3 := ih fun l hl => hf l (mem_cons_of_mem hl)
      linarith
  let f : Fin p.leafCount → Tensor K A B C := fun l =>
    tensorZeroOut (T.commTensor K) (p.leafAcceptSet l).1 (p.leafAcceptSet l).2.1
      (p.leafAcceptSet l).2.2
  have huniv_ne : (Finset.univ : Finset (Fin p.leafCount)).Nonempty :=
    ⟨⟨0, p.leafCount_pos⟩, mem_univ _⟩
  have hI_le : r (T.acceptTensor K) ≤ (2 : ℝ) ^ (commComplexity T) * r (T.commTensor K) := by
    calc r (T.acceptTensor K)
        = r (∑ l : Fin p.leafCount, f l) := by rw [acceptTensor_eq_sum_leaf_zeroOut hsol]
      _ ≤ ((Finset.univ : Finset (Fin p.leafCount)).card : ℝ) * r (T.commTensor K) :=
          hsum_le _ huniv_ne f fun l _ => hr_zo _ _ ⟨_, _, _, rfl⟩
      _ = (p.leafCount : ℝ) * r (T.commTensor K) := by simp
      _ ≤ (2 : ℝ) ^ p.depth * r (T.commTensor K) := by
          gcongr
          exact_mod_cast p.leafCount_le_two_pow_depth
      _ ≤ (2 : ℝ) ^ (commComplexity T) * r (T.commTensor K) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hdepth) hP_pos.le
  have hdiv : r (T.acceptTensor K) / r (T.commTensor K) ≤ (2 : ℝ) ^ (commComplexity T) :=
    (div_le_iff₀ hP_pos).mpr hI_le
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hI_pos hP_pos) hdiv
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog

/-- Instantiation of `thm:subadditive` for tensor rank `R` (`math.tex:512`). -/
theorem commComplexity_ge_logb_tensorRank {K A B C : Type*} [CommSemiring K]
    [Finite A] [Finite B] [Finite C] (T : PromiseProblem A B C)
    (hP_pos : 0 < tensorRank (T.commTensor K)) (hI_pos : 0 < tensorRank (T.acceptTensor K)) :
    Real.logb 2 ((tensorRank (T.acceptTensor K) : ℝ) / (tensorRank (T.commTensor K) : ℝ)) ≤
      (commComplexity T : ℝ) :=
  commComplexity_ge_logb_of_subadditive (fun X : Tensor K A B C => (tensorRank X : ℝ))
    (fun X Y => by exact_mod_cast tensorRank_add_le X Y)
    (fun X Y ⟨A', B', C', hEq⟩ => by
      subst hEq; exact_mod_cast tensorRank_zeroOut_le Y A' B' C')
    T (by exact_mod_cast hP_pos) (by exact_mod_cast hI_pos)

/-- Instantiation of `thm:subadditive` for slice rank (`math.tex:512`). -/
theorem commComplexity_ge_logb_sliceRank {K A B C : Type*} [CommSemiring K]
    [Finite A] [Finite B] (T : PromiseProblem A B C)
    (hP_pos : 0 < sliceRank (T.commTensor K)) (hI_pos : 0 < sliceRank (T.acceptTensor K)) :
    Real.logb 2 ((sliceRank (T.acceptTensor K) : ℝ) / (sliceRank (T.commTensor K) : ℝ)) ≤
      (commComplexity T : ℝ) :=
  commComplexity_ge_logb_of_subadditive (fun X : Tensor K A B C => (sliceRank X : ℝ))
    (fun X Y => by exact_mod_cast sliceRank_add_le X Y)
    (fun X Y ⟨A', B', C', hEq⟩ => by
      subst hEq; exact_mod_cast sliceRank_zeroOut_le Y A' B' C')
    T (by exact_mod_cast hP_pos) (by exact_mod_cast hI_pos)

/-- The all-ones tensor `P_NIH` over nonempty finite sets has tensor rank `1` (`math.tex:515`). -/
theorem tensorRank_allOnes (K A B C : Type*) [CommSemiring K] [Nontrivial K]
    [Finite A] [Finite B] [Nonempty A] [Nonempty B] [Nonempty C] :
    tensorRank (Tensor.indicatorThreeTensor K (Set.univ : Set (A × B × C))) = 1 := by
  apply le_antisymm
  · refine tensorRank_le_of_rank ⟨Matrix.of fun _ _ => 1, Matrix.of fun _ _ => 1,
        Matrix.of fun _ _ => 1, ?_⟩
    funext a b c
    rw [Tensor.restrict_unit]
    simp [Tensor.indicatorThreeTensor_apply]
  · by_contra hlt
    have h0 : tensorRank (Tensor.indicatorThreeTensor K (Set.univ : Set (A × B × C))) = 0 := by
      omega
    have hspec : Tensor.Rank 0 (Tensor.indicatorThreeTensor K (Set.univ : Set (A × B × C))) :=
      h0 ▸ tensorRank_spec (Tensor.indicatorThreeTensor K (Set.univ : Set (A × B × C)))
    obtain ⟨α, β, γ, hEq⟩ := hspec
    obtain ⟨a⟩ := ‹Nonempty A›; obtain ⟨b⟩ := ‹Nonempty B›; obtain ⟨c⟩ := ‹Nonempty C›
    have h := congrFun (congrFun (congrFun hEq a) b) c
    rw [Tensor.restrict_unit] at h
    simp [Tensor.indicatorThreeTensor_apply] at h

/-- **Number In Hand log-rank lower bound (`math.tex:515`)**:
For any NIH promise problem `T = (I, P_NIH)` (where `T.promise = Finset.univ`),
`log₂ R(I) ≤ CC(I, P_NIH)`. -/
theorem commComplexity_nih_ge_logb_tensorRank {K A B C : Type*} [CommSemiring K] [Nontrivial K]
    [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C]
    (T : PromiseProblem A B C) (hNIH : T.promise = Finset.univ)
    (hI_pos : 0 < tensorRank (T.acceptTensor K)) :
    Real.logb 2 (tensorRank (T.acceptTensor K) : ℝ) ≤ (commComplexity T : ℝ) := by
  have hP1 : tensorRank (T.commTensor K) = 1 := by
    rw [PromiseProblem.commTensor_eq_indicatorThreeTensor_of_eq K hNIH, Finset.coe_univ]
    exact tensorRank_allOnes K A B C
  have h := commComplexity_ge_logb_tensorRank (K := K) T (by rw [hP1]; exact Nat.one_pos) hI_pos
  simpa [hP1] using h

end SubadditiveLowerBound

/-! ### Matrix Multiplication Rank and `omega` (`math.tex:11, 520, 606`) -/

section OmegaBridge

/-- Every field `K` satisfies `n² ≤ R_K(⟨n, n, n⟩)` (the bilinear map evaluated at `B = I_n`
is the identity on `K^{n × n}`). -/
theorem sq_le_tensorRank_mm (K : Type*) [Field K] (n : ℕ) :
    n ^ 2 ≤ tensorRank (mmTensor K n n n) := by
  have hre : tensorRank (mmTensor K n n n) = tensorRank (Tensor.mm n n n : Tensor K _ _ _) := by
    rw [mmTensor_eq_reindex_mm]
    exact tensorRank_reindex _ _ _ _
  rw [hre]
  set r := tensorRank (Tensor.mm n n n : Tensor K _ _ _)
  obtain ⟨α, β, γ, hEq⟩ := tensorRank_spec (Tensor.mm n n n : Tensor K _ _ _)
  let idMat : Fin n × Fin n → K := fun p => if p.1 = p.2 then 1 else 0
  let enc : (Fin n × Fin n → K) →ₗ[K] (Fin r → K) :=
    { toFun := fun A ν => (α *ᵥ A) ν * (β *ᵥ idMat) ν
      map_add' := fun A₁ A₂ => funext fun ν => by
        simp [Matrix.mulVec_add, add_mul]
      map_smul' := fun c A => funext fun ν => by
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hinj : Function.Injective enc := by
    intro A₁ A₂ hA
    funext ⟨i, k⟩
    have hbil : ∀ A : Fin n × Fin n → K,
        (Tensor.mm n n n : Tensor K _ _ _).bil A idMat (i, k) = A (i, k) := fun A => by
      simp only [Tensor.bil_mm, idMat, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ,
        ite_true]
    have h1 := congrFun (congrArg (fun T : Tensor K _ _ _ => T.bil A₁ idMat) hEq) (i, k)
    have h2 := congrFun (congrArg (fun T : Tensor K _ _ _ => T.bil A₂ idMat) hEq) (i, k)
    rw [hbil A₁, Tensor.bil_restrict] at h1
    rw [hbil A₂, Tensor.bil_restrict] at h2
    have hunit : ∀ A : Fin n × Fin n → K,
        (Tensor.unit r : Tensor K _ _ _).bil (α *ᵥ A) (β *ᵥ idMat) = enc A := fun A => by
      funext ν
      simp [Tensor.bil, Tensor.unit_apply, ite_and, ite_mul, Finset.sum_ite_eq', enc]
    rw [hunit A₁] at h1
    rw [hunit A₂] at h2
    rw [← h1, ← h2, hA]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq] using hle

/-- **Rank lower bound from `omega` (`math.tex:11, 606`)**:
For every field `K` and `n ≥ 2`, `n ^ omega K ≤ R_K(⟨n, n, n⟩)`. -/
theorem rpow_omega_le_tensorRank_mm (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (omega K) ≤ (tensorRank (mmTensor K n n n) : ℝ) := by
  have hre : tensorRank (mmTensor K n n n) = tensorRank (Tensor.mm n n n : Tensor K _ _ _) := by
    rw [mmTensor_eq_reindex_mm]
    exact tensorRank_reindex _ _ _ _
  rw [hre]
  set r := tensorRank (Tensor.mm n n n : Tensor K _ _ _)
  have hr_spec : Tensor.Rank r (Tensor.mm n n n : Tensor K _ _ _) :=
    tensorRank_spec (Tensor.mm n n n : Tensor K _ _ _)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hsq : n ^ 2 ≤ r := by
    rw [← hre]; exact sq_le_tensorRank_mm K n
  have hr_pos : (0 : ℝ) < r := by
    have : 4 ≤ r := le_trans (by nlinarith) hsq
    exact_mod_cast (by omega : 0 < r)
  have hlog_ge2 : (2 : ℝ) ≤ Real.logb n r := by
    rw [Real.le_logb_iff_rpow_le hn1 hr_pos]
    have hcast : ((n ^ 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsq
    simpa [Real.rpow_two] using hcast
  have homega_le : omega K ≤ Real.logb n r := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hτ_gt2 : 2 < Real.logb n r + ε := by linarith
    have hr_le : (r : ℝ) ≤ (n : ℝ) ^ (Real.logb n r + ε) := by
      calc (r : ℝ)
          = (n : ℝ) ^ (Real.logb n r) := (Real.rpow_logb (by positivity) hn1.ne' hr_pos).symm
        _ ≤ (n : ℝ) ^ (Real.logb n r + ε) :=
            Real.rpow_le_rpow_of_exponent_le hn1.le (by linarith)
    exact omega_le_of_admissibleExponent (admissibleExponent_of_rank hn hr_spec hr_le hτ_gt2)
  calc (n : ℝ) ^ (omega K)
      ≤ (n : ℝ) ^ (Real.logb n r) := Real.rpow_le_rpow_of_exponent_le hn1.le homega_le
    _ = (r : ℝ) := Real.rpow_logb (by positivity) hn1.ne' hr_pos

/-- **Rank upper bound from `omega` (`math.tex:11, 520`)**:
Over any characteristic-zero field `K` and any `τ > omega K`, there exists `C > 0` such that
`R_K(⟨n, n, n⟩) ≤ C · n ^ τ` for all `n ≥ 1` (via `StrassenRank.exists_rank_mm_le_rpow`). -/
theorem tensorRank_mm_le_rpow_of_gt_omega (K : Type*) [Field K] [CharZero K]
    {τ : ℝ} (hτ : omega K < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (tensorRank (mmTensor K n n n) : ℝ) ≤ C * (n : ℝ) ^ τ := by
  obtain ⟨C, hC, hbound⟩ := exists_rank_mm_le_rpow (K := K) hτ
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨r, hrle, hr⟩ := hbound n hn
  have hre : tensorRank (mmTensor K n n n) = tensorRank (Tensor.mm n n n : Tensor K _ _ _) := by
    rw [mmTensor_eq_reindex_mm]
    exact tensorRank_reindex _ _ _ _
  rw [hre]
  exact (show (tensorRank (Tensor.mm n n n : Tensor K _ _ _) : ℝ) ≤ r from
    by exact_mod_cast tensorRank_le_of_rank hr).trans hrle

/-- **Number On Forehead `ω` lower bound (`math.tex:520`)**:
Over any characteristic-zero field `K`, for any `c` and `ε > 0`, for all sufficiently large `N`
and every NOF promise problem `T` with `T.promise = mmPromise N` and `N^c ≤ R_K(T.acceptTensor K)`,
`(c - omega K - ε) · log₂ N ≤ CC(T)`. -/
theorem commComplexity_nof_ge_of_tensorRank (K : Type*) [Field K] [CharZero K]
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (T : PromiseProblem (Fin N × Fin N) (Fin N × Fin N) (Fin N × Fin N)),
        T.promise = mmPromise N →
        (N : ℝ) ^ c ≤ (tensorRank (T.acceptTensor K) : ℝ) →
        (c - omega K - ε) * Real.logb 2 N ≤ (commComplexity T : ℝ) := by
  obtain ⟨C, hC, hrank⟩ := tensorRank_mm_le_rpow_of_gt_omega K (τ := omega K + ε / 2) (by linarith)
  have hlarge : ∀ᶠ N : ℕ in atTop, Real.logb 2 C ≤ (ε / 2) * Real.logb 2 N := by
    have hlim : Tendsto (fun N : ℕ => (ε / 2) * Real.logb 2 N) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith)
        ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
    exact hlim.eventually (eventually_ge_atTop (Real.logb 2 C))
  filter_upwards [hlarge, eventually_ge_atTop 2] with N hlargeN hN2 T hTprom hI_ge
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hI_pos : 0 < tensorRank (T.acceptTensor K) := by
    have hposR : (0 : ℝ) < tensorRank (T.acceptTensor K) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos c) hI_ge
    exact_mod_cast hposR
  have hP_eq : T.commTensor K = mmTensor K N N N :=
    commTensor_eq_mmTensor_of_promise_eq K hTprom
  have hP_pos : 0 < tensorRank (T.commTensor K) := by
    rw [hP_eq]
    have := sq_le_tensorRank_mm K N
    nlinarith
  have hP_ub : (tensorRank (T.commTensor K) : ℝ) ≤ C * (N : ℝ) ^ (omega K + ε / 2) := by
    rw [hP_eq]; exact hrank N (by omega)
  have hsub := commComplexity_ge_logb_tensorRank (K := K) T hP_pos hI_pos
  have hratio : (N : ℝ) ^ c / (C * (N : ℝ) ^ (omega K + ε / 2)) ≤
      (tensorRank (T.acceptTensor K) : ℝ) / (tensorRank (T.commTensor K) : ℝ) :=
    div_le_div₀ (by positivity) hI_ge (by exact_mod_cast hP_pos) hP_ub
  have hlog_mono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity) hratio
  have hlog_lhs : Real.logb 2 ((N : ℝ) ^ c / (C * (N : ℝ) ^ (omega K + ε / 2))) =
      (c - omega K - ε / 2) * Real.logb 2 N - Real.logb 2 C := by
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_mul hC.ne' (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos hNpos,
      Real.logb_rpow_eq_mul_logb_of_pos hNpos]
    ring
  rw [hlog_lhs] at hlog_mono
  linarith

end OmegaBridge

/-! ### Identifications and the Asymptotic Spectrum (`thm:asymptspectrum`, `math.tex:529-554`) -/

section AsymptoticSpectrum

/-- **Definition (`math.tex:529-531`)**:
Tensor `B : Tensor K A' B' C'` is an *identification* of `A : Tensor K A₀ B₀ C₀` if `B` is
obtained from `A` by first performing a zeroing out to `S₁ × S₂ × S₃` and then setting variables
equal to each other along coordinate maps `f₁ : A₀ → A'`, `f₂ : B₀ → B'`, `f₃ : C₀ → C'`. -/
@[expose] def IsIdentification {K A₀ B₀ C₀ A' B' C' : Type*} [CommSemiring K]
    [Fintype A₀] [Fintype B₀] [Fintype C₀]
    (B : Tensor K A' B' C') (A : Tensor K A₀ B₀ C₀) : Prop :=
  ∃ (S₁ : Set A₀) (S₂ : Set B₀) (S₃ : Set C₀)
    (f₁ : A₀ → A') (f₂ : B₀ → B') (f₃ : C₀ → C'),
    ∀ a' b' c',
      B a' b' c' =
        ∑ a : A₀, ∑ b : B₀, ∑ c : C₀,
          @ite K (f₁ a = a' ∧ f₂ b = b' ∧ f₃ c = c') (Classical.propDecidable _)
            (tensorZeroOut A S₁ S₂ S₃ a b c) 0

/-- Binary direct sum of two tensors `A` and `B` on disjoint-union axes `A₁ ⊕ A₂`, `B₁ ⊕ B₂`,
`C₁ ⊕ C₂` (`math.tex:536`). -/
@[expose] def dsum2 {K A₁ B₁ C₁ A₂ B₂ C₂ : Type*} [Zero K]
    (T₁ : Tensor K A₁ B₁ C₁) (T₂ : Tensor K A₂ B₂ C₂) :
    Tensor K (A₁ ⊕ A₂) (B₁ ⊕ B₂) (C₁ ⊕ C₂)
  | Sum.inl a, Sum.inl b, Sum.inl c => T₁ a b c
  | Sum.inr a, Sum.inr b, Sum.inr c => T₂ a b c
  | _, _, _ => 0

/-- Every zeroing out is an identification (taking identity coordinate maps). -/
theorem isIdentification_of_isTensorZeroingOut {K A B C : Type*} [CommSemiring K]
    [Fintype A] [Fintype B] [Fintype C] {T' T : Tensor K A B C}
    (h : IsTensorZeroingOut T' T) : IsIdentification T' T := by
  classical
  obtain ⟨S₁, S₂, S₃, rfl⟩ := h
  refine ⟨S₁, S₂, S₃, id, id, id, fun a' b' c' => ?_⟩
  rw [Finset.sum_eq_single a']
  · rw [Finset.sum_eq_single b']
    · rw [Finset.sum_eq_single c']
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (mem_univ c') h
    · intro b _ hb
      exact Finset.sum_eq_zero fun c _ => by simp [hb]
    · intro h; exact absurd (mem_univ b') h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [ha]
  · intro h; exact absurd (mem_univ a') h

/-- Reindexing along equivalences is an identification. -/
theorem isIdentification_reindex {K A B C A' B' C' : Type*} [CommSemiring K]
    [Fintype A] [Fintype B] [Fintype C]
    (eA : A ≃ A') (eB : B ≃ B') (eC : C ≃ C') (T : Tensor K A B C) :
    IsIdentification (Tensor.reindex eA eB eC T) T := by
  classical
  refine ⟨Set.univ, Set.univ, Set.univ, eA, eB, eC, fun a' b' c' => ?_⟩
  rw [Finset.sum_eq_single (eA.symm a')]
  · rw [Finset.sum_eq_single (eB.symm b')]
    · rw [Finset.sum_eq_single (eC.symm c')]
      · simp [Tensor.reindex_apply, tensorZeroOut_apply_eq_ite]
      · intro c _ hc
        simp [show eC c ≠ c' from fun h => hc ((Equiv.eq_symm_apply eC).mpr h)]
      · intro h; exact absurd (mem_univ _) h
    · intro b _ hb
      exact Finset.sum_eq_zero fun c _ => by
        simp [show eB b ≠ b' from fun h => hb ((Equiv.eq_symm_apply eB).mpr h)]
    · intro h; exact absurd (mem_univ _) h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by
      simp [show eA a ≠ a' from fun h => ha ((Equiv.eq_symm_apply eA).mpr h)]
  · intro h; exact absurd (mem_univ _) h

/-- Identifying variables across the `k` blocks of `Tensor.dsum (fun _ => T)` after per-block
zeroing-outs produces the sum `∑ l, tensorZeroOut T (A_l) (B_l) (C_l)` (`math.tex:544`). -/
theorem isIdentification_sum_zeroOut_of_dsum {K A B C : Type*} [CommSemiring K]
    [Fintype A] [Fintype B] [Fintype C] {k : ℕ}
    (T : Tensor K A B C) (A' : Fin k → Set A) (B' : Fin k → Set B) (C' : Fin k → Set C) :
    IsIdentification (∑ l : Fin k, tensorZeroOut T (A' l) (B' l) (C' l))
      (Tensor.dsum (fun _ : Fin k => T)) := by
  classical
  refine ⟨{p : Fin k × A | p.2 ∈ A' p.1}, {p : Fin k × B | p.2 ∈ B' p.1},
    {p : Fin k × C | p.2 ∈ C' p.1}, Prod.snd, Prod.snd, Prod.snd, fun a' b' c' => ?_⟩
  simp only [Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single a']
  · rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single b']
      · rw [Finset.sum_eq_single l]
        · rw [Finset.sum_eq_single c']
          · simp [tensorZeroOut_apply_eq_ite, Tensor.dsum_apply]
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (mem_univ c') h
        · intro l₃ _ hl₃
          exact Finset.sum_eq_zero fun _ _ => by
            simp [tensorZeroOut_apply_eq_ite, Tensor.dsum_apply, Ne.symm hl₃]
        · intro h; exact absurd (mem_univ l) h
      · intro b _ hb
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb]
      · intro h; exact absurd (mem_univ b') h
    · intro l₂ _ hl₂
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by
          simp [tensorZeroOut_apply_eq_ite, Tensor.dsum_apply, Ne.symm hl₂]
    · intro h; exact absurd (mem_univ l) h
  · intro a _ ha
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha]
  · intro h; exact absurd (mem_univ a') h

/-- **Theorem (`thm:asymptspectrum`, sharp sub-additive form, `math.tex:533-546`)**:
Let `r` be a tensor parameter across finite index types in `Type u` that is sub-additive for
direct sums (`r(A ⊕ B) ≤ r(A) + r(B)`) and monotone under identifications (`IsIdentification B A
→ r(B) ≤ r(A)`). Then for every promise problem `T = (I, P)` with `r(P) > 0` and `r(I) > 0`,
`log₂(r(I) / r(P)) ≤ CC(I, P)`. -/
theorem commComplexity_ge_logb_of_asymptoticSpectrum.{u} {K : Type*} [CommSemiring K]
    (r : ∀ {A B C : Type u} [Fintype A] [Fintype B] [Fintype C], Tensor K A B C → ℝ)
    (hr_dsum : ∀ {A₁ B₁ C₁ A₂ B₂ C₂ : Type u} [Fintype A₁] [Fintype B₁] [Fintype C₁]
      [Fintype A₂] [Fintype B₂] [Fintype C₂]
      (T₁ : Tensor K A₁ B₁ C₁) (T₂ : Tensor K A₂ B₂ C₂),
      r (dsum2 T₁ T₂) ≤ r T₁ + r T₂)
    (hr_ident : ∀ {A₀ B₀ C₀ A' B' C' : Type u} [Fintype A₀] [Fintype B₀] [Fintype C₀]
      [Fintype A'] [Fintype B'] [Fintype C']
      (B : Tensor K A' B' C') (A : Tensor K A₀ B₀ C₀),
      IsIdentification B A → r B ≤ r A)
    {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    (T : PromiseProblem A B C)
    (hP_pos : 0 < r (T.commTensor K)) (hI_pos : 0 < r (T.acceptTensor K)) :
    Real.logb 2 (r (T.acceptTensor K) / r (T.commTensor K)) ≤ (commComplexity T : ℝ) := by
  obtain ⟨p, hsol, hdepth⟩ := exists_protocol_depth_le_commComplexity T
  -- Step 1: By induction on `k ≥ 1`, `r (Tensor.dsum (fun _ : ULift (Fin k) => P)) ≤ k * r P`.
  have hdsum_le : ∀ (k : ℕ), 1 ≤ k →
      r (Tensor.dsum (fun _ : ULift.{u} (Fin k) => T.commTensor K)) ≤
        (k : ℝ) * r (T.commTensor K) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [Nat.zero_add, Nat.cast_one, one_mul]
        let e1 (X : Type u) : X ≃ ULift.{u} (Fin 1) × X :=
          { toFun := fun x => (ULift.up 0, x)
            invFun := Prod.snd
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨i⟩, x⟩ => by
              have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
              subst hi; rfl }
        have hEq : Tensor.dsum (fun _ : ULift.{u} (Fin 1) => T.commTensor K) =
            Tensor.reindex (e1 A) (e1 B) (e1 C) (T.commTensor K) := by
          funext ⟨⟨i⟩, a⟩ ⟨⟨j⟩, b⟩ ⟨⟨l⟩, c⟩
          have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
          have hl : l = 0 := Fin.ext (Nat.lt_one_iff.mp l.isLt)
          subst hi; subst hj; subst hl
          simp [Tensor.dsum_apply, Tensor.reindex_apply, e1]
        rw [hEq]
        exact hr_ident _ _ (isIdentification_reindex (e1 A) (e1 B) (e1 C) (T.commTensor K))
      · let eSucc (X : Type u) : X ⊕ (ULift.{u} (Fin k) × X) ≃ ULift.{u} (Fin (k + 1)) × X :=
          { toFun := fun
              | Sum.inl x => (ULift.up 0, x)
              | Sum.inr (ULift.up i, x) => (ULift.up i.succ, x)
            invFun := fun ⟨ULift.up i, x⟩ =>
              Fin.cases (Sum.inl x) (fun j => Sum.inr (ULift.up j, x)) i
            left_inv := fun s => by
              rcases s with x | ⟨⟨i⟩, x⟩ <;> simp
            right_inv := fun ⟨⟨i⟩, x⟩ => by
              refine Fin.cases ?_ ?_ i <;> simp }
        have hEq : Tensor.dsum (fun _ : ULift.{u} (Fin (k + 1)) => T.commTensor K) =
            Tensor.reindex (eSucc A) (eSucc B) (eSucc C)
              (dsum2 (T.commTensor K)
                (Tensor.dsum (fun _ : ULift.{u} (Fin k) => T.commTensor K))) := by
          funext ⟨⟨i⟩, a⟩ ⟨⟨j⟩, b⟩ ⟨⟨l⟩, c⟩
          refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;> refine Fin.cases ?_ ?_ l <;>
            simp [Tensor.dsum_apply, Tensor.reindex_apply, dsum2, eSucc, Fin.succ_ne_zero,
              (Fin.succ_ne_zero _).symm]
        have h1 : r (Tensor.dsum (fun _ : ULift.{u} (Fin (k + 1)) => T.commTensor K)) ≤
            r (dsum2 (T.commTensor K)
              (Tensor.dsum (fun _ : ULift.{u} (Fin k) => T.commTensor K))) := by
          rw [hEq]
          exact hr_ident _ _ (isIdentification_reindex (eSucc A) (eSucc B) (eSucc C) _)
        have h2 := hr_dsum (T.commTensor K)
          (Tensor.dsum (fun _ : ULift.{u} (Fin k) => T.commTensor K))
        have h3 := ih hkpos
        push_cast
        linarith
  -- Step 2: `T.acceptTensor K` is an identification of the `leafCount`-fold direct sum of `P`.
  have hident : IsIdentification (T.acceptTensor K)
      (Tensor.dsum (fun _ : ULift.{u} (Fin p.leafCount) => T.commTensor K)) := by
    rw [acceptTensor_eq_sum_leaf_zeroOut hsol]
    classical
    refine ⟨{q : ULift.{u} (Fin p.leafCount) × A | q.2 ∈ (p.leafAcceptSet q.1.down).1},
      {q : ULift.{u} (Fin p.leafCount) × B | q.2 ∈ (p.leafAcceptSet q.1.down).2.1},
      {q : ULift.{u} (Fin p.leafCount) × C | q.2 ∈ (p.leafAcceptSet q.1.down).2.2},
      Prod.snd, Prod.snd, Prod.snd, fun a' b' c' => ?_⟩
    simp only [Finset.sum_apply, Fintype.sum_prod_type]
    rw [← Equiv.ulift.symm.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single a']
    · rw [Finset.sum_eq_single (ULift.up l)]
      · rw [Finset.sum_eq_single b']
        · rw [Finset.sum_eq_single (ULift.up l)]
          · rw [Finset.sum_eq_single c']
            · simp [tensorZeroOut_apply_eq_ite, Tensor.dsum_apply]
            · intro c _ hc; simp [hc]
            · intro h; exact absurd (mem_univ c') h
          · intro l₃ _ hl₃
            exact Finset.sum_eq_zero fun _ _ => by
              simp [tensorZeroOut_apply_eq_ite, Tensor.dsum_apply, Ne.symm hl₃]
          · intro h; exact absurd (mem_univ _) h
        · intro b _ hb
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb]
        · intro h; exact absurd (mem_univ b') h
      · intro l₂ _ hl₂
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by
            simp [tensorZeroOut_apply_eq_ite, Tensor.dsum_apply, Ne.symm hl₂]
      · intro h; exact absurd (mem_univ _) h
    · intro a _ ha
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha]
    · intro h; exact absurd (mem_univ a') h
  have hI_le : r (T.acceptTensor K) ≤ (2 : ℝ) ^ (commComplexity T) * r (T.commTensor K) := by
    calc r (T.acceptTensor K)
        ≤ r (Tensor.dsum (fun _ : ULift.{u} (Fin p.leafCount) => T.commTensor K)) :=
          hr_ident _ _ hident
      _ ≤ (p.leafCount : ℝ) * r (T.commTensor K) := hdsum_le p.leafCount p.leafCount_pos
      _ ≤ (2 : ℝ) ^ p.depth * r (T.commTensor K) := by
          gcongr; exact_mod_cast p.leafCount_le_two_pow_depth
      _ ≤ (2 : ℝ) ^ (commComplexity T) * r (T.commTensor K) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hdepth) hP_pos.le
  have hdiv : r (T.acceptTensor K) / r (T.commTensor K) ≤ (2 : ℝ) ^ (commComplexity T) :=
    (div_le_iff₀ hP_pos).mpr hI_le
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hI_pos hP_pos) hdiv
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog

/-- The support of a `Tensor K A B C` as a `Finset (A × B × C)`. -/
@[expose] noncomputable def tensorSupport {K A B C : Type*} [Zero K]
    [Fintype A] [Fintype B] [Fintype C] (T : Tensor K A B C) : Finset (A × B × C) := by
  classical
  exact Finset.univ.filter fun t => T t.1 t.2.1 t.2.2 ≠ 0

theorem mem_tensorSupport {K A B C : Type*} [Zero K]
    [Fintype A] [Fintype B] [Fintype C] {T : Tensor K A B C} {t : A × B × C} :
    t ∈ tensorSupport T ↔ T t.1 t.2.1 t.2.2 ≠ 0 := by
  classical
  simp [tensorSupport]

/-- **Fact (`math.tex:548-554`, part 1)**:
The zeroing-out subrank `Q_zo` is additive (hence sub-additive) on direct sums `dsum2`. -/
theorem zeroOutSubrank_dsum2 {K A₁ B₁ C₁ A₂ B₂ C₂ : Type*} [Zero K]
    [Fintype A₁] [Fintype B₁] [Fintype C₁] [Fintype A₂] [Fintype B₂] [Fintype C₂]
    (T₁ : Tensor K A₁ B₁ C₁) (T₂ : Tensor K A₂ B₂ C₂) :
    zeroOutSubrank (tensorSupport (dsum2 T₁ T₂)) =
      zeroOutSubrank (tensorSupport T₁) + zeroOutSubrank (tensorSupport T₂) := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ :=
      exists_isIndependentSet_card_eq_indepNum
        (PromiseProblem.ofPromise (tensorSupport (dsum2 T₁ T₂)))
    let S₁ : Finset (A₁ × B₁ × C₁) :=
      Finset.univ.filter fun t => (Sum.inl t.1, Sum.inl t.2.1, Sum.inl t.2.2) ∈ S
    let S₂ : Finset (A₂ × B₂ × C₂) :=
      Finset.univ.filter fun t => (Sum.inr t.1, Sum.inr t.2.1, Sum.inr t.2.2) ∈ S
    have hS₁ : IsIndependentSet (PromiseProblem.ofPromise (tensorSupport T₁)) S₁ := by
      refine ⟨fun t ht => ?_, ⟨?_, ?_, ?_⟩, ?_⟩
      · have hmem := hS.1 (mem_filter.mp ht).2
        simp only [PromiseProblem.ofPromise_accept, mem_tensorSupport, dsum2] at hmem ⊢
        exact hmem
      · intro x hx y hy h1
        have h := hS.2.1.1 _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (congrArg Sum.inl h1)
        simp only [Prod.mk.injEq, Sum.inl.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
      · intro x hx y hy h2
        have h := hS.2.1.2.1 _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (congrArg Sum.inl h2)
        simp only [Prod.mk.injEq, Sum.inl.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
      · intro x hx y hy h3
        have h := hS.2.1.2.2 _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (congrArg Sum.inl h3)
        simp only [Prod.mk.injEq, Sum.inl.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
      · rintro ⟨a, b, c⟩ htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
        have hP : (Sum.inl a, Sum.inl b, Sum.inl c) ∈
            (PromiseProblem.ofPromise (tensorSupport (dsum2 T₁ T₂))).promise := by
          simp only [PromiseProblem.ofPromise_promise, mem_tensorSupport, dsum2] at htP ⊢
          exact htP
        have hmem := hS.2.2 _ hP
          ⟨_, (mem_filter.mp hu).2, congrArg Sum.inl hu1⟩
          ⟨_, (mem_filter.mp hv).2, congrArg Sum.inl hv2⟩
          ⟨_, (mem_filter.mp hw).2, congrArg Sum.inl hw3⟩
        exact mem_filter.mpr ⟨mem_univ _, hmem⟩
    have hS₂ : IsIndependentSet (PromiseProblem.ofPromise (tensorSupport T₂)) S₂ := by
      refine ⟨fun t ht => ?_, ⟨?_, ?_, ?_⟩, ?_⟩
      · have hmem := hS.1 (mem_filter.mp ht).2
        simp only [PromiseProblem.ofPromise_accept, mem_tensorSupport, dsum2] at hmem ⊢
        exact hmem
      · intro x hx y hy h1
        have h := hS.2.1.1 _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (congrArg Sum.inr h1)
        simp only [Prod.mk.injEq, Sum.inr.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
      · intro x hx y hy h2
        have h := hS.2.1.2.1 _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (congrArg Sum.inr h2)
        simp only [Prod.mk.injEq, Sum.inr.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
      · intro x hx y hy h3
        have h := hS.2.1.2.2 _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (congrArg Sum.inr h3)
        simp only [Prod.mk.injEq, Sum.inr.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
      · rintro ⟨a, b, c⟩ htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
        have hP : (Sum.inr a, Sum.inr b, Sum.inr c) ∈
            (PromiseProblem.ofPromise (tensorSupport (dsum2 T₁ T₂))).promise := by
          simp only [PromiseProblem.ofPromise_promise, mem_tensorSupport, dsum2] at htP ⊢
          exact htP
        have hmem := hS.2.2 _ hP
          ⟨_, (mem_filter.mp hu).2, congrArg Sum.inr hu1⟩
          ⟨_, (mem_filter.mp hv).2, congrArg Sum.inr hv2⟩
          ⟨_, (mem_filter.mp hw).2, congrArg Sum.inr hw3⟩
        exact mem_filter.mpr ⟨mem_univ _, hmem⟩
    let emb₁ : A₁ × B₁ × C₁ ↪ (A₁ ⊕ A₂) × (B₁ ⊕ B₂) × (C₁ ⊕ C₂) :=
      ⟨fun t => (Sum.inl t.1, Sum.inl t.2.1, Sum.inl t.2.2), by
        rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp only [Prod.mk.injEq, Sum.inl.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)⟩
    let emb₂ : A₂ × B₂ × C₂ ↪ (A₁ ⊕ A₂) × (B₁ ⊕ B₂) × (C₁ ⊕ C₂) :=
      ⟨fun t => (Sum.inr t.1, Sum.inr t.2.1, Sum.inr t.2.2), by
        rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp only [Prod.mk.injEq, Sum.inr.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)⟩
    have hS_eq : S = S₁.map emb₁ ∪ S₂.map emb₂ := by
      ext ⟨a, b, c⟩
      simp only [mem_union, Finset.mem_map, S₁, S₂, mem_filter, mem_univ, true_and, emb₁, emb₂]
      constructor
      · intro hmem
        have hsup := hS.1 hmem
        simp only [PromiseProblem.ofPromise_accept, mem_tensorSupport] at hsup
        rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
        · exact Or.inl ⟨(a, b, c), hmem, rfl⟩
        · simp [dsum2] at hsup
        · simp [dsum2] at hsup
        · simp [dsum2] at hsup
        · simp [dsum2] at hsup
        · simp [dsum2] at hsup
        · simp [dsum2] at hsup
        · exact Or.inr ⟨(a, b, c), hmem, rfl⟩
      · rintro (⟨t, ht, hEq⟩ | ⟨t, ht, hEq⟩)
        · rw [← hEq]; exact ht
        · rw [← hEq]; exact ht
    have hdisj : Disjoint (S₁.map emb₁) (S₂.map emb₂) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_map] at hx₁ hx₂
      obtain ⟨t₁, _, rfl⟩ := hx₁; obtain ⟨t₂, _, hEq⟩ := hx₂
      have h1 := congrArg Prod.fst hEq
      simp [emb₁, emb₂] at h1
    have hScard : S.card = S₁.card + S₂.card := by
      rw [hS_eq, Finset.card_union_of_disjoint hdisj, card_map, card_map]
    calc zeroOutSubrank (tensorSupport (dsum2 T₁ T₂))
        = S.card := hcard.symm
      _ = S₁.card + S₂.card := hScard
      _ ≤ zeroOutSubrank (tensorSupport T₁) + zeroOutSubrank (tensorSupport T₂) :=
          Nat.add_le_add (card_le_indepNum hS₁) (card_le_indepNum hS₂)
  · obtain ⟨S₁, hS₁, hcard₁⟩ :=
      exists_isIndependentSet_card_eq_indepNum (PromiseProblem.ofPromise (tensorSupport T₁))
    obtain ⟨S₂, hS₂, hcard₂⟩ :=
      exists_isIndependentSet_card_eq_indepNum (PromiseProblem.ofPromise (tensorSupport T₂))
    let emb₁ : A₁ × B₁ × C₁ ↪ (A₁ ⊕ A₂) × (B₁ ⊕ B₂) × (C₁ ⊕ C₂) :=
      ⟨fun t => (Sum.inl t.1, Sum.inl t.2.1, Sum.inl t.2.2), by
        rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp only [Prod.mk.injEq, Sum.inl.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)⟩
    let emb₂ : A₂ × B₂ × C₂ ↪ (A₁ ⊕ A₂) × (B₁ ⊕ B₂) × (C₁ ⊕ C₂) :=
      ⟨fun t => (Sum.inr t.1, Sum.inr t.2.1, Sum.inr t.2.2), by
        rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp only [Prod.mk.injEq, Sum.inr.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)⟩
    have hdisj : Disjoint (S₁.map emb₁) (S₂.map emb₂) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_map] at hx₁ hx₂
      obtain ⟨t₁, _, rfl⟩ := hx₁; obtain ⟨t₂, _, hEq⟩ := hx₂
      have h1 := congrArg Prod.fst hEq
      simp [emb₁, emb₂] at h1
    have hind : IsIndependentSet (PromiseProblem.ofPromise (tensorSupport (dsum2 T₁ T₂)))
        (S₁.map emb₁ ∪ S₂.map emb₂) := by
      refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro t ht
        rw [mem_union, Finset.mem_map, Finset.mem_map] at ht
        rcases ht with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · have h1 := hS₁.1 hx
          simp only [PromiseProblem.ofPromise_accept, mem_tensorSupport, emb₁, dsum2] at h1 ⊢
          exact h1
        · have h2 := hS₂.1 hx
          simp only [PromiseProblem.ofPromise_accept, mem_tensorSupport, emb₂, dsum2] at h2 ⊢
          exact h2
      · intro x hx y hy h1
        rw [mem_union, Finset.mem_map, Finset.mem_map] at hx hy
        rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
        · exact congrArg emb₁ (hS₁.2.1.1 u hu v hv (Sum.inl.inj h1))
        · simp [emb₁, emb₂] at h1
        · simp [emb₁, emb₂] at h1
        · exact congrArg emb₂ (hS₂.2.1.1 u hu v hv (Sum.inr.inj h1))
      · intro x hx y hy h2
        rw [mem_union, Finset.mem_map, Finset.mem_map] at hx hy
        rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
        · exact congrArg emb₁ (hS₁.2.1.2.1 u hu v hv (Sum.inl.inj h2))
        · simp [emb₁, emb₂] at h2
        · simp [emb₁, emb₂] at h2
        · exact congrArg emb₂ (hS₂.2.1.2.1 u hu v hv (Sum.inr.inj h2))
      · intro x hx y hy h3
        rw [mem_union, Finset.mem_map, Finset.mem_map] at hx hy
        rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
        · exact congrArg emb₁ (hS₁.2.1.2.2 u hu v hv (Sum.inl.inj h3))
        · simp [emb₁, emb₂] at h3
        · simp [emb₁, emb₂] at h3
        · exact congrArg emb₂ (hS₂.2.1.2.2 u hu v hv (Sum.inr.inj h3))
      · rintro ⟨a, b, c⟩ htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
        simp only [PromiseProblem.ofPromise_promise, tensorSupport, mem_filter, mem_univ,
          true_and] at htP
        rw [mem_union, Finset.mem_map, Finset.mem_map] at hu hv hw
        rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
        · rcases hu with ⟨u', hu', rfl⟩ | ⟨u', _, rfl⟩; swap; · simp [emb₂] at hu1
          rcases hv with ⟨v', hv', rfl⟩ | ⟨v', _, rfl⟩; swap; · simp [emb₂] at hv2
          rcases hw with ⟨w', hw', rfl⟩ | ⟨w', _, rfl⟩; swap; · simp [emb₂] at hw3
          have hmem := hS₁.2.2 (a, b, c) (by simpa [tensorSupport, dsum2] using htP)
            ⟨u', hu', Sum.inl.inj hu1⟩ ⟨v', hv', Sum.inl.inj hv2⟩ ⟨w', hw', Sum.inl.inj hw3⟩
          exact mem_union_left _ (Finset.mem_map.mpr ⟨(a, b, c), hmem, rfl⟩)
        · simp [dsum2] at htP
        · simp [dsum2] at htP
        · simp [dsum2] at htP
        · simp [dsum2] at htP
        · simp [dsum2] at htP
        · simp [dsum2] at htP
        · rcases hu with ⟨u', _, rfl⟩ | ⟨u', hu', rfl⟩; · simp [emb₁] at hu1
          rcases hv with ⟨v', _, rfl⟩ | ⟨v', hv', rfl⟩; · simp [emb₁] at hv2
          rcases hw with ⟨w', _, rfl⟩ | ⟨w', hw', rfl⟩; · simp [emb₁] at hw3
          have hmem := hS₂.2.2 (a, b, c) (by simpa [tensorSupport, dsum2] using htP)
            ⟨u', hu', Sum.inr.inj hu1⟩ ⟨v', hv', Sum.inr.inj hv2⟩ ⟨w', hw', Sum.inr.inj hw3⟩
          exact mem_union_right _ (Finset.mem_map.mpr ⟨(a, b, c), hmem, rfl⟩)
    have hle := card_le_indepNum hind
    rw [Finset.card_union_of_disjoint hdisj, card_map, card_map, hcard₁, hcard₂] at hle
    exact hle

/-- **Fact (`math.tex:548-554`, part 2)**:
For nonnegative (`ℕ`-valued, e.g. `{0, 1}`-valued) tensors, `Q_zo` is monotone under
identifications (`IsIdentification B A → Q_zo(B) ≤ Q_zo(A)`). -/
theorem zeroOutSubrank_le_of_isIdentification {A₀ B₀ C₀ A' B' C' : Type*}
    [Fintype A₀] [Fintype B₀] [Fintype C₀] [Fintype A'] [Fintype B'] [Fintype C']
    {B : Tensor ℕ A' B' C'} {A : Tensor ℕ A₀ B₀ C₀}
    (hid : IsIdentification B A) :
    zeroOutSubrank (tensorSupport B) ≤ zeroOutSubrank (tensorSupport A) := by
  classical
  obtain ⟨S₁, S₂, S₃, f₁, f₂, f₃, hEq⟩ := hid
  obtain ⟨I', hI', hcard'⟩ :=
    exists_isIndependentSet_card_eq_indepNum (PromiseProblem.ofPromise (tensorSupport B))
  -- Lift each `(a', b', c') ∈ I'` to a nonzero preimage `(a, b, c) ∈ (S₁ × S₂ × S₃) ∩ supp(A)`.
  have hpre : ∀ t : {t // t ∈ I'},
      ∃ u : A₀ × B₀ × C₀,
        u.1 ∈ S₁ ∧ u.2.1 ∈ S₂ ∧ u.2.2 ∈ S₃ ∧
        f₁ u.1 = t.1.1 ∧ f₂ u.2.1 = t.1.2.1 ∧ f₃ u.2.2 = t.1.2.2 ∧
        A u.1 u.2.1 u.2.2 ≠ 0 := by
    intro ⟨⟨a', b', c'⟩, ht⟩
    have hnz : B a' b' c' ≠ 0 := mem_tensorSupport.mp (hI'.1 ht)
    rw [hEq a' b' c'] at hnz
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    split_ifs at hc with hf
    · simp only [tensorZeroOut_apply_eq_ite] at hc
      split_ifs at hc with hS
      · exact ⟨(a, b, c), hS.1, hS.2.1, hS.2.2, hf.1, hf.2.1, hf.2.2, hc⟩
      · exact absurd rfl hc
    · exact absurd rfl hc
  choose lift hlift using hpre
  have hlift_inj : Function.Injective lift := by
    intro t₁ t₂ h
    apply Subtype.ext
    have h1 := hlift t₁
    have h2 := hlift t₂
    rw [h] at h1
    exact Prod.ext (h1.2.2.2.1.symm.trans h2.2.2.2.1)
      (Prod.ext (h1.2.2.2.2.1.symm.trans h2.2.2.2.2.1) (h1.2.2.2.2.2.1.symm.trans h2.2.2.2.2.2.1))
  let I : Finset (A₀ × B₀ × C₀) := Finset.univ.image lift
  have hI_ind : IsIndependentSet (PromiseProblem.ofPromise (tensorSupport A)) I := by
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u hu
      rw [mem_image] at hu; obtain ⟨t, -, rfl⟩ := hu
      exact mem_tensorSupport.mpr (hlift t).2.2.2.2.2.2
    · intro u hu v hv h1
      rw [mem_image] at hu hv
      obtain ⟨t₁, -, rfl⟩ := hu; obtain ⟨t₂, -, rfl⟩ := hv
      have hf1 : t₁.1.1 = t₂.1.1 :=
        (hlift t₁).2.2.2.1.symm.trans ((congrArg f₁ h1).trans (hlift t₂).2.2.2.1)
      have ht : t₁ = t₂ := Subtype.ext (hI'.2.1.1 t₁.1 t₁.2 t₂.1 t₂.2 hf1)
      rw [ht]
    · intro u hu v hv h2
      rw [mem_image] at hu hv
      obtain ⟨t₁, -, rfl⟩ := hu; obtain ⟨t₂, -, rfl⟩ := hv
      have hf2 : t₁.1.2.1 = t₂.1.2.1 :=
        (hlift t₁).2.2.2.2.1.symm.trans ((congrArg f₂ h2).trans (hlift t₂).2.2.2.2.1)
      have ht : t₁ = t₂ := Subtype.ext (hI'.2.1.2.1 t₁.1 t₁.2 t₂.1 t₂.2 hf2)
      rw [ht]
    · intro u hu v hv h3
      rw [mem_image] at hu hv
      obtain ⟨t₁, -, rfl⟩ := hu; obtain ⟨t₂, -, rfl⟩ := hv
      have hf3 : t₁.1.2.2 = t₂.1.2.2 :=
        (hlift t₁).2.2.2.2.2.1.symm.trans ((congrArg f₃ h3).trans (hlift t₂).2.2.2.2.2.1)
      have ht : t₁ = t₂ := Subtype.ext (hI'.2.1.2.2 t₁.1 t₁.2 t₂.1 t₂.2 hf3)
      rw [ht]
    · rintro ⟨a, b, c⟩ htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
      rw [mem_image] at hu hv hw
      obtain ⟨t₁, -, rfl⟩ := hu; obtain ⟨t₂, -, rfl⟩ := hv; obtain ⟨t₃, -, rfl⟩ := hw
      have ha : (lift t₁).1 = a := hu1
      have hb : (lift t₂).2.1 = b := hv2
      have hc : (lift t₃).2.2 = c := hw3
      have hAnz : A a b c ≠ 0 := mem_tensorSupport.mp htP
      -- `(a, b, c) ∈ S₁ × S₂ × S₃` contributes positively (over `ℕ`) to `B (f₁ a) (f₂ b) (f₃ c)`.
      have hBnz : B (f₁ a) (f₂ b) (f₃ c) ≠ 0 := by
        rw [hEq (f₁ a) (f₂ b) (f₃ c)]
        intro h0
        have h1 := (Finset.sum_eq_zero_iff.mp h0) a (mem_univ a)
        have h2 := (Finset.sum_eq_zero_iff.mp h1) b (mem_univ b)
        have h3 := (Finset.sum_eq_zero_iff.mp h2) c (mem_univ c)
        have haS : a ∈ S₁ := ha ▸ (hlift t₁).1
        have hbS : b ∈ S₂ := hb ▸ (hlift t₂).2.1
        have hcS : c ∈ S₃ := hc ▸ (hlift t₃).2.2.1
        simp only [and_self, ↓reduceIte, tensorZeroOut_apply_eq_ite, haS, hbS, hcS] at h3
        exact hAnz h3
      have hBmem : (t₁.1.1, t₂.1.2.1, t₃.1.2.2) ∈ tensorSupport B := by
        have h1 : f₁ a = t₁.1.1 := by rw [← ha]; exact (hlift t₁).2.2.2.1
        have h2 : f₂ b = t₂.1.2.1 := by rw [← hb]; exact (hlift t₂).2.2.2.2.1
        have h3 : f₃ c = t₃.1.2.2 := by rw [← hc]; exact (hlift t₃).2.2.2.2.2.1
        rw [← h1, ← h2, ← h3]
        exact mem_tensorSupport.mpr hBnz
      have hmemI' : (t₁.1.1, t₂.1.2.1, t₃.1.2.2) ∈ I' :=
        hI'.2.2 _ hBmem ⟨t₁.1, t₁.2, rfl⟩ ⟨t₂.1, t₂.2, rfl⟩ ⟨t₃.1, t₃.2, rfl⟩
      have ht12 : t₁ = t₂ := Subtype.ext
        ((hI'.2.1.1 _ hmemI' _ t₁.2 rfl).symm.trans (hI'.2.1.2.1 _ hmemI' _ t₂.2 rfl))
      have ht23 : t₂ = t₃ := Subtype.ext
        ((hI'.2.1.2.1 _ hmemI' _ t₂.2 rfl).symm.trans (hI'.2.1.2.2 _ hmemI' _ t₃.2 rfl))
      subst ht12; subst ht23
      have habc : (a, b, c) = lift t₁ := Prod.ext ha.symm (Prod.ext hb.symm hc.symm)
      rw [habc]
      exact mem_image.mpr ⟨t₁, mem_univ _, rfl⟩
  have hle := card_le_indepNum hI_ind
  rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, Fintype.card_coe, hcard'] at hle
  exact hle

/-- **Case-1 counterexample (`math.tex:536`, `arXiv:2302.11476`)**:
The literal inequality direction `r(A + B) ≥ r(A) + r(B)` written in `thm:asymptspectrum`
(`math.tex:536`) is false: taking `r(T) = Q_zo(T)^2` on `ℕ`-valued tensors satisfies
super-additivity `r(dsum2 A B) ≥ r(A) + r(B)` and monotonicity under `IsIdentification`, yet on
the promise problem `T = (unit 2, allOnes 2)` over `Fin 2`, `CC(T) = 1 < 2 = log₂(r(I) / r(P))`.
The sharp repair (`≤`) is proved in `commComplexity_ge_logb_of_asymptoticSpectrum`. -/
theorem thm_asymptspectrum_literal_superadd_counterexample :
    let r : ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C], Tensor ℕ A B C → ℝ :=
      fun T => (zeroOutSubrank (tensorSupport T) : ℝ) ^ 2
    let T : PromiseProblem (Fin 2) (Fin 2) (Fin 2) :=
      { accept := Finset.univ.filter fun t => t.1 = t.2.1 ∧ t.2.1 = t.2.2
        promise := Finset.univ
        accept_subset := fun _ _ => mem_univ _ }
    (∀ {A₁ B₁ C₁ A₂ B₂ C₂ : Type} [Fintype A₁] [Fintype B₁] [Fintype C₁]
        [Fintype A₂] [Fintype B₂] [Fintype C₂]
        (X : Tensor ℕ A₁ B₁ C₁) (Y : Tensor ℕ A₂ B₂ C₂),
        r (dsum2 X Y) ≥ r X + r Y) ∧
    (∀ {A₀ B₀ C₀ A' B' C' : Type} [Fintype A₀] [Fintype B₀] [Fintype C₀]
        [Fintype A'] [Fintype B'] [Fintype C']
        (B : Tensor ℕ A' B' C') (A : Tensor ℕ A₀ B₀ C₀),
        IsIdentification B A → r B ≤ r A) ∧
    (commComplexity T : ℝ) < Real.logb 2 (r (T.acceptTensor ℕ) / r (T.commTensor ℕ)) := by
  intro r T
  refine ⟨?_, ?_, ?_⟩
  · intro A₁ B₁ C₁ A₂ B₂ C₂ _ _ _ _ _ _ X Y
    simp only [r, zeroOutSubrank_dsum2, Nat.cast_add]
    nlinarith [Nat.cast_nonneg (α := ℝ) (zeroOutSubrank (tensorSupport X)),
      Nat.cast_nonneg (α := ℝ) (zeroOutSubrank (tensorSupport Y))]
  · intro A₀ B₀ C₀ A' B' C' _ _ _ _ _ _ B A hid
    simp only [r]
    have hle : (zeroOutSubrank (tensorSupport B) : ℝ) ≤ zeroOutSubrank (tensorSupport A) := by
      exact_mod_cast zeroOutSubrank_le_of_isIdentification hid
    nlinarith [Nat.cast_nonneg (α := ℝ) (zeroOutSubrank (tensorSupport B))]
  · -- `CC(T) ≤ 1`: Player 1 sends `a : Fin 2` in 1 bit, Players 2 and 3 check `b = a` and `c = a`.
    have hcc : commComplexity T ≤ 1 := by
      let p : BlackboardProtocol (Fin 2) (Fin 2) (Fin 2) :=
        BlackboardProtocol.speakA (fun a => decide (a = 1))
          (BlackboardProtocol.leaf (fun _ => true) (fun b => decide (b = 0))
            (fun c => decide (c = 0)))
          (BlackboardProtocol.leaf (fun _ => true) (fun b => decide (b = 1))
            (fun c => decide (c = 1)))
      have hsol : p.Solves T := by
        rintro ⟨a, b, c⟩ _
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          simp [p, BlackboardProtocol.accepts_speakA, BlackboardProtocol.accepts_leaf, T]
      exact commComplexity_le_of_solves hsol
    -- `Q_zo(supp (T.acceptTensor ℕ)) = 2`, while `Q_zo(supp (T.commTensor ℕ)) = 1`.
    have hsupI : tensorSupport (T.acceptTensor ℕ) = T.accept := by
      classical
      ext ⟨a, b, c⟩
      simp [tensorSupport, PromiseProblem.acceptTensor_apply_eq_ite]
    have hsupP : tensorSupport (T.commTensor ℕ) = Finset.univ := by
      classical
      ext ⟨a, b, c⟩
      simp [tensorSupport, PromiseProblem.commTensor_apply_eq_ite, T]
    have hQI : zeroOutSubrank (tensorSupport (T.acceptTensor ℕ)) = 2 := by
      rw [hsupI]
      apply le_antisymm
      · obtain ⟨S, hS, hcard⟩ := exists_isIndependentSet_card_eq_zeroOutSubrank T.accept
        calc zeroOutSubrank T.accept = S.card := hcard.symm
          _ ≤ T.accept.card := Finset.card_le_card hS.1
          _ = 2 := by decide
      · have hind : IsIndependentSet (PromiseProblem.ofPromise T.accept) T.accept := by
          refine ⟨Subset.rfl, ⟨?_, ?_, ?_⟩, ?_⟩
          · intro x hx y hy h1; simp only [T, mem_filter, mem_univ, true_and] at hx hy
            exact Prod.ext h1 (Prod.ext (hx.1.symm.trans (h1.trans hy.1))
              (hx.2.symm.trans (hx.1.symm.trans (h1.trans (hy.1.trans hy.2)))))
          · intro x hx y hy h2; simp only [T, mem_filter, mem_univ, true_and] at hx hy
            exact Prod.ext (hx.1.trans (h2.trans hy.1.symm))
              (Prod.ext h2 (hx.2.symm.trans (h2.trans hy.2)))
          · intro x hx y hy h3; simp only [T, mem_filter, mem_univ, true_and] at hx hy
            exact Prod.ext (hx.1.trans (hx.2.trans (h3.trans (hy.2.symm.trans hy.1.symm))))
              (Prod.ext (hx.2.trans (h3.trans hy.2.symm)) h3)
          · intro t ht _ _ _; exact ht
        have hle := card_le_zeroOutSubrank hind
        have hc : T.accept.card = 2 := by decide
        omega
    have hQP : zeroOutSubrank (tensorSupport (T.commTensor ℕ)) = 1 := by
      rw [hsupP]
      apply le_antisymm
      · obtain ⟨S, hS, hcard⟩ :=
          exists_isIndependentSet_card_eq_zeroOutSubrank
            (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2))
        rw [← hcard]
        by_contra hgt
        have htwo : 1 < S.card := by omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp htwo
        -- `(u.1, v.2.1, v.2.2) ∈ univ` must lie in `S`, contradicting `IsPermIdentity S`!
        have hmem := hS.2.2 (u.1, v.2.1, v.2.2) (mem_univ _) ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨v, hv, rfl⟩
        have heq1 : (u.1, v.2.1, v.2.2) = u := hS.2.1.1 _ hmem u hu rfl
        have heq2 : (u.1, v.2.1, v.2.2) = v := hS.2.1.2.1 _ hmem v hv rfl
        exact huv (heq1.symm.trans heq2)
      · have h1 := card_le_zeroOutSubrank (isIndependentSet_singleton
          (T := PromiseProblem.ofPromise (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)))
          (mem_univ ((0 : Fin 2), (0 : Fin 2), (0 : Fin 2))))
        simpa using h1
    have hlog2 : Real.logb 2 (r (T.acceptTensor ℕ) / r (T.commTensor ℕ)) = 2 := by
      simp only [r, hQI, hQP, Nat.cast_ofNat, Nat.cast_one, one_pow, div_one]
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    have hccR : (commComplexity T : ℝ) ≤ 1 := by exact_mod_cast hcc
    linarith

end AsymptoticSpectrum


end Papers.arxiv_2302_11476
