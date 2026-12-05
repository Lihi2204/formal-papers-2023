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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2302_11476.ColoringAndHypergraph
public import Papers.arxiv_2302_11476.Communication
public import Papers.arxiv_2302_11476.Defs

import CslibFrontier.Foundations.Combinatorics.Bregman
import CslibFrontier.Foundations.Data.Matrix.Permanent.ZeroOne
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_11476.EgorychevFalikman

/-!
# Random NOF Permutation Problems and Latin Square Counting

This module formalizes Section 2.3 of `arXiv:2302.11476` (`math.tex:170-196`) unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `card_nofPermutationProblems_le`, `card_nofPermutationProblems_ge_factorial`, and
  `card_nofPermutationProblems_ge_exp` (`thm:nof-number`, `math.tex:177-183`): `#P ≤ N^{N²}` and
  the sharp lower bound `(N!)^{2N} / N^{N²} ≥ N^{N²} exp(-2 N²) ≤ #P` (van Lint–Wilson Theorem
  17.2), proved via `permanent_ge_factorial_div_pow` (`EgorychevFalikman.lean`).
- `card_nofPermutationProblems_le_bregman` and `thm_nof_number_literal_counterexample_five`:
  compiling disproof of the literal `e^{-N²}` constant at `math.tex:181` for `N = 5` via Brégman's
  theorem (`CslibFrontier.Foundations.Combinatorics.Bregman`).
- `card_nofPermutationProblems_commComplexity_le`, `random_nof_commComplexity_fraction_le`, and
  `tendsto_random_nof_commComplexity_fraction` (`math.tex:186-195`): for almost all NOF permutation
  problems over `[2^n]`, `CC(nofLift I) ≥ n / 3 - O(1)`.
-/

public section

namespace Papers.arxiv_2302_11476

open Finset Filter Matrix
open scoped BigOperators

/-! ### Counting NOF Permutation Problems / Latin Squares (`thm:nof-number`, `math.tex:177-183`) -/

section LatinSquareCounting

/-- The set of all NOF permutation problems (Latin squares) over `Fin N`. -/
noncomputable def nofPermutationProblems (N : ℕ) : Finset (Finset (Fin N × Fin N × Fin N)) := by
  classical
  exact Finset.univ.filter IsNOFPermutationProblem

private theorem mem_nofPermutationProblems {N : ℕ} {I : Finset (Fin N × Fin N × Fin N)} :
    I ∈ nofPermutationProblems N ↔ IsNOFPermutationProblem I := by
  classical
  simp [nofPermutationProblems]

/-- A `k × N` Latin rectangle over `Fin N`: `k` rows of entries in `Fin N` with all rows and
columns injection-distinct. -/
private def IsLatinRect {N k : ℕ} (L : Fin k → Fin N → Fin N) : Prop :=
  (∀ r, Function.Injective (L r)) ∧ (∀ c, Function.Injective fun r => L r c)

private instance instDecidablePredIsLatinRect {N k : ℕ} :
    DecidablePred (IsLatinRect (N := N) (k := k)) :=
  fun L => inferInstanceAs (Decidable ((∀ r c₁ c₂, L r c₁ = L r c₂ → c₁ = c₂) ∧
    (∀ c r₁ r₂, L r₁ c = L r₂ c → r₁ = r₂)))

/-- Bijection between NOF permutation problems over `Fin N` and `N × N` Latin squares
`Fin N → Fin N → Fin N`. -/
private theorem card_nofPermutationProblems_eq_latinSquares (N : ℕ) :
    (nofPermutationProblems N).card =
      (Finset.univ.filter (IsLatinRect (N := N) (k := N))).card := by
  classical
  refine Finset.card_bij
    (fun (I : Finset (Fin N × Fin N × Fin N)) hI =>
      let hP := mem_nofPermutationProblems.mp hI
      fun x y => Classical.choose (hP.1 x y).exists)
    (fun I hI => ?_) ?_ ?_
  · have hP := mem_nofPermutationProblems.mp hI
    have hmem : ∀ x y, (x, y, Classical.choose (hP.1 x y).exists) ∈ I :=
      fun x y => Classical.choose_spec (hP.1 x y).exists
    rw [mem_filter]
    refine ⟨mem_univ _, ⟨fun x y₁ y₂ hEq => ?_, fun y x₁ x₂ hEq => ?_⟩⟩
    · dsimp only at hEq
      have hm2 := hmem x y₂
      rw [← hEq] at hm2
      exact (hP.2.2 _ x).unique (hmem x y₁) hm2
    · dsimp only at hEq
      have hm2 := hmem x₂ y
      rw [← hEq] at hm2
      exact (hP.2.1 y _).unique (hmem x₁ y) hm2
  · intro I₁ hI₁ I₂ hI₂ hEq
    have hP₁ := mem_nofPermutationProblems.mp hI₁
    have hP₂ := mem_nofPermutationProblems.mp hI₂
    ext ⟨x, y, z⟩
    have hf : Classical.choose (hP₁.1 x y).exists = Classical.choose (hP₂.1 x y).exists :=
      congrFun (congrFun hEq x) y
    have hm₁ := Classical.choose_spec (hP₁.1 x y).exists
    have hm₂ := Classical.choose_spec (hP₂.1 x y).exists
    constructor
    · intro h1
      have hz : z = Classical.choose (hP₁.1 x y).exists := (hP₁.1 x y).unique h1 hm₁
      rw [hz, hf]; exact hm₂
    · intro h2
      have hz : z = Classical.choose (hP₂.1 x y).exists := (hP₂.1 x y).unique h2 hm₂
      rw [hz, ← hf]; exact hm₁
  · intro L hL
    have hLR := (mem_filter.mp hL).2
    let I : Finset (Fin N × Fin N × Fin N) :=
      Finset.univ.image fun p : Fin N × Fin N => (p.1, p.2, L p.1 p.2)
    have hI_mem : ∀ x y z, (x, y, z) ∈ I ↔ L x y = z := fun x y z => by
      simp only [I, mem_image, mem_univ, true_and, Prod.exists, Prod.mk.injEq]
      exact ⟨fun ⟨a, b, h1, h2, h3⟩ => by subst h1; subst h2; exact h3,
        fun h => ⟨x, y, rfl, rfl, h⟩⟩
    have hIP : IsNOFPermutationProblem I := by
      refine ⟨fun x y => ⟨L x y, (hI_mem x y _).mpr rfl, fun z hz => ((hI_mem x y z).mp hz).symm⟩,
        fun y z => ?_, fun z x => ?_⟩
      · have hbij : Function.Bijective fun x => L x y :=
          Finite.injective_iff_bijective.mp (hLR.2 y)
        obtain ⟨x, hx⟩ := hbij.2 z
        exact ⟨x, (hI_mem x y z).mpr hx,
          fun x' hx' => hLR.2 y (((hI_mem x' y z).mp hx').trans hx.symm)⟩
      · have hbij : Function.Bijective fun y => L x y :=
          Finite.injective_iff_bijective.mp (hLR.1 x)
        obtain ⟨y, hy⟩ := hbij.2 z
        exact ⟨y, (hI_mem x y z).mpr hy,
          fun y' hy' => hLR.1 x (((hI_mem x y' z).mp hy').trans hy.symm)⟩
    refine ⟨I, mem_nofPermutationProblems.mpr hIP, ?_⟩
    funext x y
    exact ((hI_mem x y _).mp (Classical.choose_spec (hIP.1 x y).exists)).symm

/-- Availability matrix for extending a `k × N` Latin rectangle `L` by one row:
`A c z = 1` iff symbol `z` has not yet appeared in column `c`. -/
private def availMatrix {N k : ℕ} (L : Fin k → Fin N → Fin N) : Matrix (Fin N) (Fin N) ℕ :=
  Matrix.of fun c z => if ∀ r : Fin k, L r c ≠ z then 1 else 0

private theorem availMatrix_le_one {N k : ℕ} (L : Fin k → Fin N → Fin N) (c z : Fin N) :
    availMatrix L c z ≤ 1 := by
  simp only [availMatrix, Matrix.of_apply]; split_ifs <;> omega

private theorem availMatrix_row_col_sum {N k : ℕ} {L : Fin k → Fin N → Fin N} (hL : IsLatinRect L) :
    (∀ c : Fin N, ∑ z : Fin N, availMatrix L c z = N - k) ∧
    (∀ z : Fin N, ∑ c : Fin N, availMatrix L c z = N - k) := by
  classical
  refine ⟨fun c => ?_, fun z => ?_⟩
  · simp only [availMatrix, Matrix.of_apply, Finset.sum_boole, Nat.cast_id]
    have hused : (Finset.univ.image fun r : Fin k => L r c).card = k := by
      rw [Finset.card_image_of_injective _ (hL.2 c), Finset.card_univ, Fintype.card_fin]
    have hfilt : (Finset.univ.filter fun z : Fin N => ∀ r : Fin k, L r c ≠ z) =
        (Finset.univ.image fun r : Fin k => L r c)ᶜ := by
      ext z; simp [eq_comm]
    rw [hfilt, Finset.card_compl, Fintype.card_fin, hused]
  · simp only [availMatrix, Matrix.of_apply, Finset.sum_boole, Nat.cast_id]
    -- For fixed `z`, each row `r` places `z` in a unique column `c_r`, and all `c_r` are distinct.
    have hex : ∀ r : Fin k, ∃ c : Fin N, L r c = z := fun r =>
      (Finite.injective_iff_bijective.mp (hL.1 r)).2 z
    choose colOf hcolOf using hex
    have hcol_inj : Function.Injective colOf := fun r₁ r₂ hEq => by
      have h1 : L r₁ (colOf r₁) = L r₂ (colOf r₁) := by rw [hcolOf r₁, hEq, hcolOf r₂]
      exact hL.2 (colOf r₁) h1
    have hfilt : (Finset.univ.filter fun c : Fin N => ∀ r : Fin k, L r c ≠ z) =
        (Finset.univ.image colOf)ᶜ := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_compl, mem_image, not_exists]
      constructor
      · intro h r hr; subst hr; exact h r (hcolOf r)
      · intro h r hEq; exact h r (hL.1 r (hcolOf r |>.trans hEq.symm))
    rw [hfilt, Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ hcol_inj,
      Finset.card_univ, Fintype.card_fin]

/-- Exact fiberwise count of extensions of a `k × N` Latin rectangle `L` to a `(k + 1) × N`
Latin rectangle equals `(availMatrix L).permanent`. -/
private theorem card_latinRect_succ (N k : ℕ) :
    (Finset.univ.filter (IsLatinRect (N := N) (k := k + 1))).card =
      ∑ L ∈ Finset.univ.filter (IsLatinRect (N := N) (k := k)),
        (availMatrix L).permanent := by
  classical
  let proj : (Fin (k + 1) → Fin N → Fin N) → (Fin k → Fin N → Fin N) :=
    fun L' r => L' r.castSucc
  have hmaps : ∀ L' ∈ Finset.univ.filter (IsLatinRect (N := N) (k := k + 1)),
      proj L' ∈ Finset.univ.filter (IsLatinRect (N := N) (k := k)) := by
    intro L' hL'
    have h := (mem_filter.mp hL').2
    exact mem_filter.mpr ⟨mem_univ _, fun r => h.1 r.castSucc,
      fun c r₁ r₂ hEq => Fin.castSucc_injective k (h.2 c hEq)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hLR := (mem_filter.mp hL).2
  rw [Matrix.permanent_eq_card_filter_of_le_one (availMatrix_le_one L)]
  refine Finset.card_bij
    (fun L' hL' =>
      Equiv.ofBijective (L' (Fin.last k))
        (Finite.injective_iff_bijective.mp
          ((mem_filter.mp (mem_filter.mp hL').1).2.1 (Fin.last k))))
    (fun L' hL' => ?_) ?_ ?_
  · rw [mem_filter] at hL'
    have hLR' := (mem_filter.mp hL'.1).2
    simp only [Finset.mem_filter, mem_univ, true_and]
    intro c
    simp only [availMatrix, Matrix.of_apply, Equiv.ofBijective_apply, ite_eq_left_iff,
      zero_ne_one, imp_false, not_not]
    intro r hEq
    have hne : r.castSucc ≠ Fin.last k := Fin.castSucc_ne_last r
    have hL'r : L' r.castSucc c = L r c := congrFun (congrFun hL'.2 r) c
    exact hne (hLR'.2 c (hL'r.trans hEq))
  · intro L₁ hL₁ L₂ hL₂ hEq
    rw [mem_filter] at hL₁ hL₂
    funext r c
    refine Fin.lastCases ?_ ?_ r
    · exact congrArg (fun σ : Equiv.Perm (Fin N) => σ c) hEq
    · intro r'
      exact (congrFun (congrFun hL₁.2 r') c).trans (congrFun (congrFun hL₂.2 r') c).symm
  · intro σ hσ
    simp only [Finset.mem_filter, mem_univ, true_and] at hσ
    let L' : Fin (k + 1) → Fin N → Fin N := Fin.snoc L σ
    have hL'_LR : IsLatinRect L' := by
      refine ⟨fun r => ?_, fun c r₁ r₂ hEq => ?_⟩
      · refine Fin.lastCases ?_ (fun r' => ?_) r
        · simpa [L'] using σ.injective
        · simpa [L'] using hLR.1 r'
      · refine Fin.lastCases (motive := fun r₁ => L' r₁ c = L' r₂ c → r₁ = r₂)
          (fun hEq => Fin.lastCases
            (motive := fun r₂ => L' (Fin.last k) c = L' r₂ c → Fin.last k = r₂)
            (fun _ => rfl) (fun r₂' hEq => ?_) r₂ hEq)
          (fun r₁' hEq => Fin.lastCases
            (motive := fun r₂ => L' r₁'.castSucc c = L' r₂ c → r₁'.castSucc = r₂)
            (fun hEq => ?_) (fun r₂' hEq => ?_) r₂ hEq) r₁ hEq
        · simp only [L', Fin.snoc_last, Fin.snoc_castSucc] at hEq
          have h1 := hσ c
          simp only [availMatrix, Matrix.of_apply, ite_eq_left_iff, zero_ne_one, imp_false,
            not_not] at h1
          exact absurd hEq.symm (h1 r₂')
        · simp only [L', Fin.snoc_last, Fin.snoc_castSucc] at hEq
          have h1 := hσ c
          simp only [availMatrix, Matrix.of_apply, ite_eq_left_iff, zero_ne_one, imp_false,
            not_not] at h1
          exact absurd hEq (h1 r₁')
        · simp only [L', Fin.snoc_castSucc] at hEq
          exact congrArg Fin.castSucc (hLR.2 c hEq)
    refine ⟨L', mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hL'_LR⟩, funext fun r => by
      simp [proj, L']⟩, ?_⟩
    ext c; simp [L']

/-- **Upper bound of `thm:nof-number` (`math.tex:181`)**: `#P ≤ N^{N²}`. -/
theorem card_nofPermutationProblems_le (N : ℕ) :
    (nofPermutationProblems N).card ≤ N ^ (N ^ 2) := by
  rw [card_nofPermutationProblems_eq_latinSquares]
  calc (Finset.univ.filter (IsLatinRect (N := N) (k := N))).card
      ≤ (Finset.univ : Finset (Fin N → Fin N → Fin N)).card := Finset.card_filter_le _ _
    _ = N ^ (N ^ 2) := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← pow_mul, sq]

/-- **Sharp lower bound of `thm:nof-number` (van Lint–Wilson Theorem 17.2, `math.tex:177-183`)**:
`(N!)^{2N} / N^{N²} ≤ #P`, proved unconditionally via Egorychev–Falikman. -/
theorem card_nofPermutationProblems_ge_factorial (N : ℕ) :
    ((N.factorial : ℝ) ^ (2 * N)) / (N : ℝ) ^ (N ^ 2) ≤ (nofPermutationProblems N).card := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hcard : (nofPermutationProblems 0).card = 1 := by
      rw [card_nofPermutationProblems_eq_latinSquares]
      have hEq : Finset.univ.filter (IsLatinRect (N := 0) (k := 0)) = Finset.univ := by
        ext L; simp [IsLatinRect, Function.Injective]
      rw [hEq, Finset.card_univ]; simp
    simp [hcard]
  rw [card_nofPermutationProblems_eq_latinSquares]
  -- Prove by induction on `k ≤ N` that `#LatinRect(k, N) ≥ ∏_{j=0}^{k-1} (N - j)^N * (N! / N^N)`.
  have hstep : ∀ k ≤ N,
      (∏ j ∈ Finset.range k, ((N - j : ℕ) : ℝ) ^ N * ((N.factorial : ℝ) / (N : ℝ) ^ N)) ≤
        ((Finset.univ.filter (IsLatinRect (N := N) (k := k))).card : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.prod_empty]
      have h1 : (Finset.univ.filter (IsLatinRect (N := N) (k := 0))).card = 1 := by
        have hEq : Finset.univ.filter (IsLatinRect (N := N) (k := 0)) = Finset.univ := by
          ext L
          simp only [mem_filter, mem_univ, true_and, iff_true, IsLatinRect]
          exact ⟨fun r => r.elim0, fun _ r₁ => r₁.elim0⟩
        rw [hEq, Finset.card_univ]
        simp
      rw [h1]; norm_num
    | succ k ih =>
      intro hk
      rw [card_latinRect_succ, Nat.cast_sum, Finset.prod_range_succ]
      have hNsub : 1 ≤ N - k := by omega
      have hNsub_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by exact_mod_cast hNsub
      have hper_lb : ∀ L ∈ Finset.univ.filter (IsLatinRect (N := N) (k := k)),
          ((N - k : ℕ) : ℝ) ^ N * ((N.factorial : ℝ) / (N : ℝ) ^ N) ≤
            ((availMatrix L).permanent : ℝ) := by
        intro L hL
        have hLR := (mem_filter.mp hL).2
        have hsums := availMatrix_row_col_sum hLR
        let A : Matrix (Fin N) (Fin N) ℝ :=
          (((N - k : ℕ) : ℝ)⁻¹) • (availMatrix L).map Nat.cast
        have hA_DS : A ∈ doublyStochastic ℝ (Fin N) := by
          rw [mem_doublyStochastic_iff_sum]
          refine ⟨fun c z => mul_nonneg (inv_nonneg.mpr hNsub_pos.le) (Nat.cast_nonneg _),
            fun c => ?_, fun z => ?_⟩
          · simp only [A, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum]
            have hcs : (∑ z : Fin N, (availMatrix L c z : ℝ)) = ((N - k : ℕ) : ℝ) := by
              exact_mod_cast hsums.1 c
            rw [hcs, inv_mul_cancel₀ hNsub_pos.ne']
          · simp only [A, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum]
            have hzs : (∑ c : Fin N, (availMatrix L c z : ℝ)) = ((N - k : ℕ) : ℝ) := by
              exact_mod_cast hsums.2 z
            rw [hzs, inv_mul_cancel₀ hNsub_pos.ne']
        have hef := permanent_ge_factorial_div_pow N hA_DS
        have hper_eq : A.permanent =
            (((N - k : ℕ) : ℝ)⁻¹) ^ N * ((availMatrix L).permanent : ℝ) := by
          simp only [A, Matrix.permanent_smul, Fintype.card_fin]
          congr 1
          simp [Matrix.permanent]
        rw [hper_eq, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hNsub_pos N)] at hef
        linarith
      calc (∏ j ∈ Finset.range k, ((N - j : ℕ) : ℝ) ^ N * ((N.factorial : ℝ) / (N : ℝ) ^ N)) *
              (((N - k : ℕ) : ℝ) ^ N * ((N.factorial : ℝ) / (N : ℝ) ^ N))
          ≤ ((Finset.univ.filter (IsLatinRect (N := N) (k := k))).card : ℝ) *
              (((N - k : ℕ) : ℝ) ^ N * ((N.factorial : ℝ) / (N : ℝ) ^ N)) :=
            mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
        _ = ∑ _L ∈ Finset.univ.filter (IsLatinRect (N := N) (k := k)),
              ((N - k : ℕ) : ℝ) ^ N * ((N.factorial : ℝ) / (N : ℝ) ^ N) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ L ∈ Finset.univ.filter (IsLatinRect (N := N) (k := k)),
              ((availMatrix L).permanent : ℝ) := Finset.sum_le_sum hper_lb
  have hN := hstep N le_rfl
  refine (le_of_eq ?_).trans hN
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, div_pow, ← pow_mul,
    Finset.prod_pow]
  have hprod_fac : (∏ j ∈ Finset.range N, ((N - j : ℕ) : ℝ)) = (N.factorial : ℝ) := by
    have hnat : ∀ n : ℕ, ∏ j ∈ Finset.range n, (n - j) = n.factorial := by
      intro n
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm]
        congr 1
        rw [← ihm]
        refine Finset.prod_congr rfl fun j _ => Nat.succ_sub_succ m j
    exact_mod_cast hnat N
  rw [hprod_fac]
  have hN0 : (N : ℝ) ^ (N ^ 2) ≠ 0 := by positivity
  rw [show N ^ 2 = N * N by ring, show 2 * N = N + N by ring, pow_add]
  field_simp [hN0]

/-- Elementary Stirling lower bound `n^n * exp(-n) ≤ n!` (equivalently `(n / e)^n ≤ n!`). -/
private theorem pow_mul_exp_neg_le_factorial (n : ℕ) :
    (n : ℝ) ^ n * Real.exp (-(n : ℝ)) ≤ (n.factorial : ℝ) := by
  have hsum : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  rw [div_le_iff₀ hfac_pos] at hsum
  calc (n : ℝ) ^ n * Real.exp (-(n : ℝ))
      ≤ (Real.exp (n : ℝ) * (n.factorial : ℝ)) * Real.exp (-(n : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
    _ = (Real.exp (n : ℝ) * Real.exp (-(n : ℝ))) * (n.factorial : ℝ) := by ring
    _ = (n.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **Sharp exponential lower bound of `thm:nof-number` (`math.tex:177-183`)**:
`N^{N²} exp(-2 N²) ≤ #P ≤ N^{N²}` for all `N`. -/
theorem card_nofPermutationProblems_ge_exp (N : ℕ) :
    (N : ℝ) ^ (N ^ 2) * Real.exp (-(2 * (N : ℝ) ^ 2)) ≤ (nofPermutationProblems N).card := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simpa using card_nofPermutationProblems_ge_factorial 0
  have hfac := pow_mul_exp_neg_le_factorial N
  have hpow : ((N : ℝ) ^ N * Real.exp (-(N : ℝ))) ^ (2 * N) ≤ (N.factorial : ℝ) ^ (2 * N) :=
    pow_le_pow_left₀ (by positivity) hfac (2 * N)
  have hNposR : (0 : ℝ) < (N : ℝ) ^ (N ^ 2) := by positivity
  refine (le_trans ?_ (card_nofPermutationProblems_ge_factorial N))
  rw [le_div_iff₀ hNposR]
  refine (le_of_eq ?_).trans hpow
  rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
  have h1 : N ^ 2 + N ^ 2 = N * (2 * N) := by ring
  rw [mul_right_comm, ← pow_add, h1]
  congr 1
  congr 1
  push_cast
  ring

/-- **Brégman upper bound on Latin squares**: `#P(N) ≤ ∏_{k=1}^N (k!)^{N / k}` (used to exhibit
a compiling counterexample to the literal `e^{-N²}` constant in `math.tex:181`). -/
theorem card_nofPermutationProblems_le_bregman (N : ℕ) :
    ((nofPermutationProblems N).card : ℝ) ≤
      ∏ j ∈ Finset.range N, (((N - j).factorial : ℝ)) ^ ((N : ℝ) / ((N - j : ℕ) : ℝ)) := by
  rw [card_nofPermutationProblems_eq_latinSquares]
  have hstep : ∀ k ≤ N,
      ((Finset.univ.filter (IsLatinRect (N := N) (k := k))).card : ℝ) ≤
        ∏ j ∈ Finset.range k, (((N - j).factorial : ℝ)) ^ ((N : ℝ) / ((N - j : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.prod_empty]
      have h1 : (Finset.univ.filter (IsLatinRect (N := N) (k := 0))).card = 1 := by
        have hEq : Finset.univ.filter (IsLatinRect (N := N) (k := 0)) = Finset.univ := by
          ext L
          simp only [mem_filter, mem_univ, true_and, iff_true, IsLatinRect]
          exact ⟨fun r => r.elim0, fun _ r₁ => r₁.elim0⟩
        rw [hEq, Finset.card_univ]; simp
      rw [h1]; norm_num
    | succ k ih =>
      intro hk
      rw [card_latinRect_succ, Nat.cast_sum, Finset.prod_range_succ]
      have hper_ub : ∀ L ∈ Finset.univ.filter (IsLatinRect (N := N) (k := k)),
          ((availMatrix L).permanent : ℝ) ≤
            (((N - k).factorial : ℝ)) ^ ((N : ℝ) / ((N - k : ℕ) : ℝ)) := by
        intro L hL
        have hLR := (mem_filter.mp hL).2
        have hsums := availMatrix_row_col_sum hLR
        simpa [Fintype.card_fin] using
          Matrix.permanent_le_factorial_rpow_card_div (availMatrix_le_one L) hsums.1
      calc ∑ L ∈ Finset.univ.filter (IsLatinRect (N := N) (k := k)),
              ((availMatrix L).permanent : ℝ)
          ≤ ∑ _L ∈ Finset.univ.filter (IsLatinRect (N := N) (k := k)),
              (((N - k).factorial : ℝ)) ^ ((N : ℝ) / ((N - k : ℕ) : ℝ)) :=
            Finset.sum_le_sum hper_ub
        _ = ((Finset.univ.filter (IsLatinRect (N := N) (k := k))).card : ℝ) *
              (((N - k).factorial : ℝ)) ^ ((N : ℝ) / ((N - k : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (ih (by omega)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact hstep N le_rfl

/-- **Case-1 counterexample (`math.tex:181`, `arXiv:2302.11476`)**: The literal lower bound
`N^{N²} e^{-N²} ≤ #P` stated in `thm:nof-number` (`math.tex:181`) is false at `N = 5` (since
`#P(5) = 161280 ≤ ∏_{k=1}^5 (k!)^{5/k} < 720000 < 4000000 < (5 / e)^{25}`). The sharp repair
`N^{N²} e^{-2N²} ≤ #P` is proved in `card_nofPermutationProblems_ge_exp`. -/
theorem thm_nof_number_literal_counterexample_five :
    ((nofPermutationProblems 5).card : ℝ) <
      (5 : ℝ) ^ (5 ^ 2) * Real.exp (-((5 : ℝ) ^ 2)) := by
  have hbreg := card_nofPermutationProblems_le_bregman 5
  have hprod_expand :
      (∏ j ∈ Finset.range 5, (((5 - j).factorial : ℝ)) ^ ((5 : ℝ) / ((5 - j : ℕ) : ℝ))) =
        120 * (24 : ℝ) ^ (5 / 4 : ℝ) * (6 : ℝ) ^ (5 / 3 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) := by
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one]
    norm_num [Nat.factorial]
  -- Elementary rational upper bounds on each rpow factor:
  -- `24^(5/4) < 54` (`24^5 = 7962624 < 8503056 = 54^4`),
  -- `6^(5/3) < 20` (`6^5 = 7776 < 8000 = 20^3`),
  -- `2^(5/2) < 6` (`2^5 = 32 < 36 = 6^2`).
  have h24 : (24 : ℝ) ^ (5 / 4 : ℝ) < 54 := by
    have hpow : ((24 : ℝ) ^ (5 / 4 : ℝ)) ^ (4 : ℕ) < (54 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((24 : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow
  have h6 : (6 : ℝ) ^ (5 / 3 : ℝ) < 20 := by
    have hpow : ((6 : ℝ) ^ (5 / 3 : ℝ)) ^ (3 : ℕ) < (20 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((6 : ℝ) ^ (5 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hpow
  have h2 : (2 : ℝ) ^ (5 / 2 : ℝ) < 6 := by
    have hpow : ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) < (6 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hpow
  have hbreg_lt : ((nofPermutationProblems 5).card : ℝ) < 777600 := by
    simp only [Nat.cast_ofNat] at hbreg
    rw [hprod_expand] at hbreg
    have h1 : (24 : ℝ) ^ (5 / 4 : ℝ) * (6 : ℝ) ^ (5 / 3 : ℝ) < 54 * 20 :=
      mul_lt_mul'' h24 h6 (by positivity) (by positivity)
    have h2' : (24 : ℝ) ^ (5 / 4 : ℝ) * (6 : ℝ) ^ (5 / 3 : ℝ) * (2 : ℝ) ^ (5 / 2 : ℝ) <
        54 * 20 * 6 :=
      mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    linarith
  -- Lower bound `(5 / e)^25 > (5 / 2.72)^25 > 4000000 > 777600`.
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hdiv_gt : (5 / 2.72 : ℝ) < 5 * Real.exp (-1) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_lt_div_of_pos_left (by norm_num) (Real.exp_pos 1) he_lt
  have hpow_gt : (5 / 2.72 : ℝ) ^ (25 : ℕ) < (5 : ℝ) ^ (5 ^ 2) * Real.exp (-((5 : ℝ) ^ 2)) := by
    have h1 : (5 / 2.72 : ℝ) ^ (25 : ℕ) < (5 * Real.exp (-1)) ^ (25 : ℕ) :=
      pow_lt_pow_left₀ hdiv_gt (by norm_num) (by norm_num)
    refine h1.trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
  have hnum : (777600 : ℝ) < (5 / 2.72 : ℝ) ^ (25 : ℕ) := by norm_num
  exact hbreg_lt.trans (hnum.trans hpow_gt)

end LatinSquareCounting

/-! ### Random NOF Communication Complexity Lower Bound (`math.tex:186-195`) -/

section RandomNOFLowerBound

/-- **Counting upper bound (`math.tex:190-192`)**: The number of NOF permutation problems `I` on
`Fin N` with `CC(nofLift I) ≤ d` is at most `2^(3 * d * N²)`. -/
theorem card_nofPermutationProblems_commComplexity_le (N d : ℕ) :
    ((nofPermutationProblems N).filter fun I => commComplexity (nofLift I) ≤ d).card ≤
      2 ^ (3 * d * N ^ 2) := by
  classical
  let Target := (Fin N × Fin N → Fin (2 ^ d)) × (Fin N × Fin N → Fin (2 ^ d)) ×
    (Fin N × Fin N → Fin (2 ^ d))
  -- For each `I` with `IsNOFPermutationProblem I` and `CC(nofLift I) ≤ d`, pick a `2^d`-coloring
  -- and record its values `(κ₁, κ₂, κ₃)` on the three projections.
  have hex : ∀ I ∈ (nofPermutationProblems N).filter fun I => commComplexity (nofLift I) ≤ d,
      ∃ (κ : {t // t ∈ (nofLift I).accept} → Fin (2 ^ d)), IsProperColoring (nofLift I) κ := by
    intro I hI
    rw [mem_filter] at hI
    have hperm := (isNOFPermutationProblem_iff_isPermutationProblem_nofLift I).mp
      (mem_nofPermutationProblems.mp hI.1)
    have hchi : chromaticNum (nofLift I) ≤ 2 ^ d := by
      have h1 := chromaticNum_le_two_pow_commComplexity hperm.1
      exact h1.trans (Nat.pow_le_pow_right Nat.two_pos hI.2)
    exact chromaticNum_le_iff.mp hchi
  let encode (I : Finset (Fin N × Fin N × Fin N))
      (hI : I ∈ (nofPermutationProblems N).filter fun I => commComplexity (nofLift I) ≤ d) :
      Target :=
    let hP : IsNOFPermutationProblem I := mem_nofPermutationProblems.mp (mem_filter.mp hI).1
    let κ := Classical.choose (hex I hI)
    let κ₁ : Fin N × Fin N → Fin (2 ^ d) := fun xy =>
      let z := Classical.choose (hP.1 xy.1 xy.2).exists
      have hz : (xy.1, xy.2, z) ∈ I := Classical.choose_spec (hP.1 xy.1 xy.2).exists
      κ ⟨((xy.1, xy.2), (xy.2, z), (z, xy.1)),
        mem_nofLift_accept.mpr ⟨rfl, rfl, rfl, hz⟩⟩
    let κ₂ : Fin N × Fin N → Fin (2 ^ d) := fun yz =>
      let x := Classical.choose (hP.2.1 yz.1 yz.2).exists
      have hx : (x, yz.1, yz.2) ∈ I := Classical.choose_spec (hP.2.1 yz.1 yz.2).exists
      κ ⟨((x, yz.1), (yz.1, yz.2), (yz.2, x)),
        mem_nofLift_accept.mpr ⟨rfl, rfl, rfl, hx⟩⟩
    let κ₃ : Fin N × Fin N → Fin (2 ^ d) := fun zx =>
      let y := Classical.choose (hP.2.2 zx.1 zx.2).exists
      have hy : (zx.2, y, zx.1) ∈ I := Classical.choose_spec (hP.2.2 zx.1 zx.2).exists
      κ ⟨((zx.2, y), (y, zx.1), (zx.1, zx.2)),
        mem_nofLift_accept.mpr ⟨rfl, rfl, rfl, hy⟩⟩
    (κ₁, κ₂, κ₃)
  -- `encode` determines `I`: `(x, y, z) ∈ I ↔ κ₁ (x, y) = κ₂ (y, z) ∧ κ₂ (y, z) = κ₃ (z, x)`.
  have hchar : ∀ I hI (x y z : Fin N),
      (x, y, z) ∈ I ↔
        (encode I hI).1 (x, y) = (encode I hI).2.1 (y, z) ∧
        (encode I hI).2.1 (y, z) = (encode I hI).2.2 (z, x) := by
    intro I hI x y z
    have hP : IsNOFPermutationProblem I := mem_nofPermutationProblems.mp (mem_filter.mp hI).1
    have hκ : IsProperColoring (nofLift I) (Classical.choose (hex I hI)) :=
      Classical.choose_spec (hex I hI)
    let z₁ := Classical.choose (hP.1 x y).exists
    have hz₁ : (x, y, z₁) ∈ I := Classical.choose_spec (hP.1 x y).exists
    let x₂ := Classical.choose (hP.2.1 y z).exists
    have hx₂ : (x₂, y, z) ∈ I := Classical.choose_spec (hP.2.1 y z).exists
    let y₃ := Classical.choose (hP.2.2 z x).exists
    have hy₃ : (x, y₃, z) ∈ I := Classical.choose_spec (hP.2.2 z x).exists
    constructor
    · intro hxyz
      have ez : z₁ = z := (hP.1 x y).unique hz₁ hxyz
      have ex : x₂ = x := (hP.2.1 y z).unique hx₂ hxyz
      have ey : y₃ = y := (hP.2.2 z x).unique hy₃ hxyz
      constructor
      · refine congrArg (Classical.choose (hex I hI)) (Subtype.ext ?_)
        change ((x, y), (y, z₁), (z₁, x)) = ((x₂, y), (y, z), (z, x₂))
        rw [ez, ex]
      · refine congrArg (Classical.choose (hex I hI)) (Subtype.ext ?_)
        change ((x₂, y), (y, z), (z, x₂)) = ((x, y₃), (y₃, z), (z, x))
        rw [ex, ey]
    · rintro ⟨h12, h23⟩
      set c := (encode I hI).1 (x, y)
      have hmemP : ((x, y), (y, z), (z, x)) ∈ (nofLift I).promise := by
        rw [nofLift_promise, mem_nofPromise]; exact ⟨rfl, rfl, rfl⟩
      have hu : ∃ u : {t // t ∈ (nofLift I).accept},
          Classical.choose (hex I hI) u = c ∧ u.1.1 = (x, y) :=
        ⟨⟨((x, y), (y, z₁), (z₁, x)), mem_nofLift_accept.mpr ⟨rfl, rfl, rfl, hz₁⟩⟩, rfl, rfl⟩
      have hv : ∃ v : {t // t ∈ (nofLift I).accept},
          Classical.choose (hex I hI) v = c ∧ v.1.2.1 = (y, z) :=
        ⟨⟨((x₂, y), (y, z), (z, x₂)), mem_nofLift_accept.mpr ⟨rfl, rfl, rfl, hx₂⟩⟩, h12.symm, rfl⟩
      have hw : ∃ w : {t // t ∈ (nofLift I).accept},
          Classical.choose (hex I hI) w = c ∧ w.1.2.2 = (z, x) :=
        ⟨⟨((x, y₃), (y₃, z), (z, x)), mem_nofLift_accept.mpr ⟨rfl, rfl, rfl, hy₃⟩⟩,
          h23.symm.trans h12.symm, rfl⟩
      have hacc := ((hκ c).2 _ hmemP hu hv hw).1
      exact (mem_nofLift_accept.mp hacc).2.2.2
  have hinj : ∀ I₁ hI₁ I₂ hI₂, encode I₁ hI₁ = encode I₂ hI₂ → I₁ = I₂ := by
    intro I₁ hI₁ I₂ hI₂ hEq
    ext ⟨x, y, z⟩
    rw [hchar I₁ hI₁, hchar I₂ hI₂, hEq]
  have hle : ((nofPermutationProblems N).filter fun I => commComplexity (nofLift I) ≤ d).card ≤
      Fintype.card Target :=
    Finset.card_le_card_of_injOn (fun I => if h : _ then encode I h else
      (fun _ => ⟨0, Nat.pow_pos Nat.two_pos⟩, fun _ => ⟨0, Nat.pow_pos Nat.two_pos⟩,
        fun _ => ⟨0, Nat.pow_pos Nat.two_pos⟩))
      (fun _ _ => mem_univ _)
      (fun I₁ hI₁ I₂ hI₂ hEq => by
        simp only [Finset.mem_coe] at hI₁ hI₂
        simp only [hI₁, hI₂, ↓reduceDIte] at hEq
        exact hinj I₁ hI₁ I₂ hI₂ hEq)
  refine hle.trans_eq ?_
  simp only [Target, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- **Theorem (`math.tex:186-195`)**: For almost all NOF permutation problems `I` over `[2^n]`,
`CC(nofLift I) ≥ n / 3 - O(1)`. Explicitly, for every `n` and `d` with `3 * d + 4 ≤ n` (so
`d ≤ n / 3 - 4/3`), the fraction of NOF permutation problems over `Fin (2^n)` with
`CC(nofLift I) ≤ d` is at most `(1 / 2) ^ (2 ^ (2 * n))`, which tends to `0` doubly exponentially
as `n → ∞`. -/
theorem random_nof_commComplexity_fraction_le {n d : ℕ} (hd : 3 * d + 4 ≤ n) :
    (((nofPermutationProblems (2 ^ n)).filter fun I => commComplexity (nofLift I) ≤ d).card : ℝ) /
        ((nofPermutationProblems (2 ^ n)).card : ℝ) ≤
      (1 / 2 : ℝ) ^ ((2 ^ n) ^ 2) := by
  set N := 2 ^ n
  have hNpos : 1 ≤ N := Nat.one_le_pow n 2 Nat.two_pos
  have hlb := card_nofPermutationProblems_ge_exp N
  have hub : (((nofPermutationProblems N).filter fun I =>
      commComplexity (nofLift I) ≤ d).card : ℝ) ≤ (2 : ℝ) ^ (3 * d * N ^ 2) := by
    exact_mod_cast card_nofPermutationProblems_commComplexity_le N d
  have hcard_pos : (0 : ℝ) < (nofPermutationProblems N).card :=
    lt_of_lt_of_le (by positivity) hlb
  -- Compare `2^(3 d N^2) / (N^(N^2) * exp(-2 N^2))` with `(1/2)^(N^2)`.
  -- Since `N = 2^n`, `N^(N^2) = 2^(n N^2)` and `exp(2) < 8 = 2^3`, so
  -- `2^(3 d N^2) * exp(2 N^2) ≤ 2^((3 d + 3) N^2) ≤ 2^((n - 1) N^2) = 2^(n N^2) * (1/2)^(N^2)`.
  have hexp2 : Real.exp 2 ≤ (2 : ℝ) ^ (3 : ℕ) := by
    have h1 : Real.exp 1 ≤ 2.72 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith only [h1, Real.exp_pos 1]
  have hden : (2 : ℝ) ^ (3 * d * N ^ 2) ≤
      (1 / 2 : ℝ) ^ (N ^ 2) * ((N : ℝ) ^ (N ^ 2) * Real.exp (-(2 * (N : ℝ) ^ 2))) := by
    have hexp_pos : 0 < Real.exp (2 * (N : ℝ) ^ 2) := Real.exp_pos _
    have hmul : (2 : ℝ) ^ (3 * d * N ^ 2) * Real.exp (2 * (N : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) ^ (N ^ 2) * (N : ℝ) ^ (N ^ 2) := by
      have hexpN : Real.exp (2 * (N : ℝ) ^ 2) ≤ ((2 : ℝ) ^ (3 : ℕ)) ^ (N ^ 2) := by
        have hrew : Real.exp (2 * (N : ℝ) ^ 2) = (Real.exp 2) ^ (N ^ 2) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [hrew]
        exact pow_le_pow_left₀ (Real.exp_pos 2).le hexp2 (N ^ 2)
      have hpow_le : (2 : ℝ) ^ (3 * d * N ^ 2) * ((2 : ℝ) ^ (3 : ℕ)) ^ (N ^ 2) ≤
          (1 / 2 : ℝ) ^ (N ^ 2) * (N : ℝ) ^ (N ^ 2) := by
        have hN2 : (N : ℝ) ^ (N ^ 2) = (2 : ℝ) ^ (n * N ^ 2) := by
          simp only [N, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
        rw [hN2, ← pow_mul (2 : ℝ) 3 (N ^ 2), ← pow_add, one_div, inv_pow, ← div_eq_inv_mul,
          le_div_iff₀ (by positivity)]
        rw [← pow_add]
        refine pow_le_pow_right₀ (by norm_num) ?_
        have : (3 * d + 3 + 1) * N ^ 2 ≤ n * N ^ 2 :=
          Nat.mul_le_mul_right (N ^ 2) (by omega)
        linarith
      exact (mul_le_mul_of_nonneg_left hexpN (by positivity)).trans hpow_le
    calc (2 : ℝ) ^ (3 * d * N ^ 2)
        = ((2 : ℝ) ^ (3 * d * N ^ 2) * Real.exp (2 * (N : ℝ) ^ 2)) *
            Real.exp (-(2 * (N : ℝ) ^ 2)) := by
            conv_rhs =>
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ ((1 / 2 : ℝ) ^ (N ^ 2) * (N : ℝ) ^ (N ^ 2)) * Real.exp (-(2 * (N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) ^ (N ^ 2) * ((N : ℝ) ^ (N ^ 2) * Real.exp (-(2 * (N : ℝ) ^ 2))) := by ring
  rw [div_le_iff₀ hcard_pos]
  exact hub.trans (hden.trans (mul_le_mul_of_nonneg_left hlb (by positivity)))

/-- Asymptotic form of `math.tex:186-195`: the fraction of NOF permutation problems over `[2^n]`
with `CC(nofLift I) ≤ (n - 4) / 3` tends to `0` as `n → ∞`. -/
theorem tendsto_random_nof_commComplexity_fraction :
    Tendsto (fun n : ℕ =>
        (((nofPermutationProblems (2 ^ n)).filter fun I =>
            commComplexity (nofLift I) ≤ (n - 4) / 3).card : ℝ) /
          ((nofPermutationProblems (2 ^ n)).card : ℝ))
      atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) |>.comp
      ((tendsto_atTop_atTop (f := fun n : ℕ => (2 ^ n) ^ 2)).mpr fun b => ⟨b, fun n hn => by
        have h1 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
        have h2 : 2 ^ n ≤ (2 ^ n) ^ 2 := by rw [sq]; exact Nat.le_mul_self (2 ^ n)
        omega⟩))
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact random_nof_commComplexity_fraction_le (n := n) (d := (n - 4) / 3) (by omega)

end RandomNOFLowerBound

end Papers.arxiv_2302_11476
