module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Christian Weiß, "Weak
   Poissonian box correlations of higher order", arXiv:2312.11105 (v2),
   https://arxiv.org/abs/2312.11105. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.Basic
public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import PaperLib.NumberTheory.Equidistribution.Discrepancy

/-!
# Core Definitions for Higher-Order Weak Poissonian Box Correlations

Foundational definitions, canonical notation, basic monotonicity/nonnegativity APIs, open
conjectures, $\delta$-covers, and circular gap structures from Fiedler and Weiß, *"Weak
Poissonian box correlations of higher order"* (`arXiv:2312.11105v2`), formalized under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.11105».signedDistInt`: signed distance `((x))` to the nearest integer.
* `Papers.«arxiv-2312.11105».circleBall`: closed nearest-integer ball `B(x, r)` in `[0, 1)`.
* `Papers.«arxiv-2312.11105».distinctTupleFinset`: `k`-tuples of distinct indices in `{1, …, N}`.
* `Papers.«arxiv-2312.11105».boxCorr`, `Papers.«arxiv-2312.11105».HasPoissonianBoxCorr`,
  `Papers.«arxiv-2312.11105».HasPoissonianPairCorr`: the $(k, \beta)$-box correlation statistic
  $R_{k,\beta}(s_1, \dots, s_{k-1}, N)$ and $(k, \beta)$-Poissonian box correlations.
* `Papers.«arxiv-2312.11105».corrAvg`, `Papers.«arxiv-2312.11105».corrAdjAvg`,
  `Papers.«arxiv-2312.11105».HasPoissonianCorr`: functional correlation averages $R_{k,\beta}(f, N)$
  and $R'_{k,\beta}(f, N)$ and $(k, \beta)$-Poissonian correlations.
* `Papers.«arxiv-2312.11105».boxDensityG`, `Papers.«arxiv-2312.11105».boxDensityH`,
  `Papers.«arxiv-2312.11105».boxCenterCount`: auxiliary densities $G_\beta$, $H_\beta$ and
  neighborhood count $F_{\beta,k}$.
* `Papers.«arxiv-2312.11105».phiRec`, `Papers.«arxiv-2312.11105».phiTrue`: the recursive target
  $\varphi$ from the paper's integral characterization and the corrected $\beta = 1$ limit.
* `Papers.«arxiv-2312.11105».MonotoneBoxCorrConjecture`,
  `Papers.«arxiv-2312.11105».BoxVsFunctionalCorrQuestion`: open monotonicity conjecture and
  box-vs-functional equivalence question.
* `Papers.«arxiv-2312.11105».IsDeltaCover`, `Papers.«arxiv-2312.11105».cornerFamily`,
  `Papers.«arxiv-2312.11105».sortedPoints`, `Papers.«arxiv-2312.11105».sortedCircleGaps`,
  `Papers.«arxiv-2312.11105».sortedDistIntGaps`, `Papers.«arxiv-2312.11105».HasAtMostCircleGaps`,
  `Papers.«arxiv-2312.11105».HasAtMostDistIntGaps`: $\delta$-covers and finite-set circular gap
  structures on `[0, 1)`.

## Source correspondence

* `main.tex` (`arXiv:2312.11105v2`, Sections 1–3):
  - Eq. `(1)` (`\label{eq:def:poissonian}`): `HasPoissonianPairCorr`,
    `hasPoissonianPairCorr_iff`.
  - Eq. `(2)` (`\label{eq:poissonian:functional}`), Eq. `(3)` (`\label{eq:def_poiss_k_corr}`):
    `corrAvg`, `HasPoissonianCorr`.
  - Eq. `(4)` (`\label{eq:def_k_beta_poiss_box_corr}`), lines 116–131: `boxCorr`,
    `HasPoissonianBoxCorr`.
  - Eq. `(5)` (`\label{eq:def_G_beta}`), Eq. `(6)` (`\label{eq:def_H_beta}`): `boxDensityG`,
    `boxDensityH`.
  - `\label{thm:poiss_corr_eq_def_fun_G_H}`: `phiRec`, `phiTrue`.
  - `\label{conj:poiss_k_stronger_impl_weaker}`: `MonotoneBoxCorrConjecture`.
  - Eq. `(13)` (`\label{eq:def_F_t_s_N}`): `boxCenterCount`.
  - Lines 187–204: `signedDistInt`, `circleBall`.
  - `\label{prop:equiv_def_poiss_corr}`: `corrAdjAvg`.
  - Section 3 definitions (lines 474–484) and gap definitions (lines 167–168, 449):
    `IsDeltaCover`, `cornerFamily`, `sortedCircleGaps`, `sortedDistIntGaps`.

## Formalization Notes

See `README.md#formalization-notes`. Note that `phiRec` uses index `j` matching the omitted
coordinate $\hat{s}_j$ in line 158 of `main.tex`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators CompactlySupported Topology

namespace Papers.arxiv_2312_11105

/-! ### 1. Signed Nearest-Integer Distance and Circle Balls -/

/-- Signed distance `((x))` from `x : ℝ` to the nearest integer, equal to `{x}` when
`0 ≤ {x} ≤ 1 / 2` and `{x} - 1` when `{x} > 1 / 2`. -/
noncomputable def signedDistInt (x : ℝ) : ℝ :=
  if Int.fract x ≤ 1 / 2 then Int.fract x else Int.fract x - 1

/-- Definitional unfolding of `signedDistInt`. -/
theorem signedDistInt_def (x : ℝ) :
    signedDistInt x = if Int.fract x ≤ 1 / 2 then Int.fract x else Int.fract x - 1 := rfl

/-- The absolute value of `signedDistInt x` equals `Real.distInt x` for every `x : ℝ`. -/
@[simp, grind =]
theorem abs_signedDistInt (x : ℝ) : |signedDistInt x| = Real.distInt x := by
  rw [signedDistInt_def, Real.distInt_eq_min_fract]
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  split_ifs with h
  · rw [abs_of_nonneg h0, min_eq_left (by linarith)]
  · rw [abs_of_neg (by linarith), neg_sub, min_eq_right (by linarith)]

/-- Bounds `-1 / 2 < signedDistInt x ≤ 1 / 2` for every `x : ℝ`. -/
theorem signedDistInt_bounds (x : ℝ) : -1 / 2 < signedDistInt x ∧ signedDistInt x ≤ 1 / 2 := by
  rw [signedDistInt_def]
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  split_ifs with h <;> constructor <;> linarith

/-- `signedDistInt` is invariant under adding integers. -/
@[simp, grind =]
theorem signedDistInt_add_intCast (x : ℝ) (m : ℤ) : signedDistInt (x + m) = signedDistInt x := by
  simp [signedDistInt_def]

/-- `signedDistInt` is invariant under subtracting integers. -/
@[simp, grind =]
theorem signedDistInt_sub_intCast (x : ℝ) (m : ℤ) :
    signedDistInt (x - m) = signedDistInt x := by
  simp [signedDistInt_def]

/-- `signedDistInt` vanishes at `0`. -/
@[simp, grind =]
theorem signedDistInt_zero : signedDistInt 0 = 0 := by
  simp [signedDistInt_def]

/-- When `Real.distInt x < 1 / 2`, `signedDistInt` is odd:
`signedDistInt (-x) = -signedDistInt x`. -/
theorem signedDistInt_neg_of_distInt_lt_half {x : ℝ} (hx : Real.distInt x < 1 / 2) :
    signedDistInt (-x) = -signedDistInt x := by
  rw [Real.distInt_eq_min_fract] at hx
  rcases eq_or_ne (Int.fract x) 0 with h0 | hne0
  · have hneg : Int.fract (-x) = 0 := (Int.fract_neg_eq_zero).mpr h0
    simp [signedDistInt_def, h0, hneg]
  · have hneg_fr : Int.fract (-x) = 1 - Int.fract x := Int.fract_neg hne0
    rw [signedDistInt_def, signedDistInt_def, hneg_fr]
    split_ifs with h1 h2
    · exfalso
      have heq : Int.fract x = 1 / 2 := by linarith
      rw [heq] at hx; norm_num at hx
    · ring
    · ring
    · exfalso; linarith [Int.fract_lt_one x]

/-- Closed nearest-integer ball `B(x, r) = {y ∈ [0, 1) | ‖x - y‖ ≤ r}` on `[0, 1)`. -/
def circleBall (x r : ℝ) : Set ℝ :=
  {y ∈ Set.Ico (0 : ℝ) 1 | Real.distInt (x - y) ≤ r}

/-- Definitional unfolding of `circleBall`. -/
theorem circleBall_def (x r : ℝ) :
    circleBall x r = {y ∈ Set.Ico (0 : ℝ) 1 | Real.distInt (x - y) ≤ r} := rfl

/-- Membership characterization for `circleBall`. -/
@[simp, grind =]
theorem mem_circleBall_iff {x r y : ℝ} :
    y ∈ circleBall x r ↔ 0 ≤ y ∧ y < 1 ∧ Real.distInt (x - y) ≤ r := by
  simp [circleBall_def, Set.mem_Ico, and_assoc]

/-- Every `circleBall x r` is a subset of `[0, 1)`. -/
theorem circleBall_subset_Ico (x r : ℝ) : circleBall x r ⊆ Set.Ico (0 : ℝ) 1 :=
  fun _ hy ↦ hy.1

/-- `circleBall x r` is measurable for all `x, r : ℝ`. -/
@[measurability]
theorem measurableSet_circleBall (x r : ℝ) : MeasurableSet (circleBall x r) := by
  rw [circleBall_def]
  exact measurableSet_Ico.inter
    (measurableSet_le (Real.continuous_distInt.comp (continuous_const.sub continuous_id)).measurable
      measurable_const)

/-- Monotonicity of `circleBall` in the radius. -/
theorem circleBall_mono {x r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : circleBall x r₁ ⊆ circleBall x r₂ :=
  fun _ hy ↦ ⟨hy.1, hy.2.trans hr⟩

/-- Real Lebesgue volume of `circleBall x r` is finite (`≤ 1`). -/
theorem volume_real_circleBall_le_one (x r : ℝ) : volume.real (circleBall x r) ≤ 1 := by
  have h1 : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ico]; simp
  exact (measureReal_mono (circleBall_subset_Ico x r) h1).trans_eq
    (by rw [measureReal_def, Real.volume_Ico]; norm_num)

/-! ### 2. Distinct Index Tuples -/

/-- The finset of injective maps `i : Fin k → ℕ` taking values in `{1, …, N}`. -/
noncomputable def distinctTupleFinset (k N : ℕ) : Finset (Fin k → ℕ) :=
  @Finset.filter (Fin k → ℕ) Function.Injective (fun _ ↦ Classical.propDecidable _)
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N)

/-- Definitional unfolding of `distinctTupleFinset`. -/
theorem distinctTupleFinset_def (k N : ℕ) :
    distinctTupleFinset k N =
      @Finset.filter (Fin k → ℕ) Function.Injective (fun _ ↦ Classical.propDecidable _)
        (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 N) := rfl

/-- Membership characterization for `distinctTupleFinset`. -/
@[simp, grind =]
theorem mem_distinctTupleFinset {k N : ℕ} {i : Fin k → ℕ} :
    i ∈ distinctTupleFinset k N ↔ (∀ r : Fin k, 1 ≤ i r ∧ i r ≤ N) ∧ Function.Injective i := by
  classical
  simp [distinctTupleFinset_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- At `N = 0`, `distinctTupleFinset k 0` is empty whenever `0 < k`. -/
@[simp, grind =]
theorem distinctTupleFinset_zero_of_pos {k : ℕ} (hk : 0 < k) :
    distinctTupleFinset k 0 = ∅ := by
  ext i
  simp only [mem_distinctTupleFinset, Finset.notMem_empty, iff_false, not_and]
  intro h _
  have h0 := h ⟨0, hk⟩
  omega

/-- The cardinality of `distinctTupleFinset k N` is the falling factorial `N.descFactorial k`. -/
@[simp, grind =]
theorem card_distinctTupleFinset (k N : ℕ) :
    (distinctTupleFinset k N).card = N.descFactorial k := by
  classical
  have hcard : N.descFactorial k = (Finset.univ : Finset (Fin k ↪ Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [hcard]
  refine Finset.card_bij
    (fun i hi ↦ ⟨fun r ↦ ⟨i r - 1, by
        have := (mem_distinctTupleFinset.mp hi).1 r; omega⟩,
      fun r₁ r₂ h ↦ (mem_distinctTupleFinset.mp hi).2 (by
        have h1 := (mem_distinctTupleFinset.mp hi).1 r₁
        have h2 := (mem_distinctTupleFinset.mp hi).1 r₂
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega)⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      ext r
      have hv := congrArg (fun e : Fin k ↪ Fin N ↦ (e r).val) h
      change i₁ r - 1 = i₂ r - 1 at hv
      have h1 := (mem_distinctTupleFinset.mp hi₁).1 r
      have h2 := (mem_distinctTupleFinset.mp hi₂).1 r
      omega)
    (fun e _ ↦ ⟨fun r ↦ (e r).val + 1,
      mem_distinctTupleFinset.mpr ⟨fun r ↦ ⟨by omega, (e r).isLt⟩,
        fun r₁ r₂ h ↦ e.injective (Fin.ext (Nat.succ_injective h))⟩,
      by ext r; simp⟩)

/-- Rewriting a sum over `distinctTupleFinset 2 N` as a double sum over `i ≠ j` in `{1, …, N}`. -/
theorem sum_distinctTupleFinset_two {M : Type*} [AddCommMonoid M]
    (N : ℕ) (g : ℕ → ℕ → M) :
    ∑ t ∈ distinctTupleFinset 2 N, g (t 0) (t 1) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ (Finset.Icc 1 N).erase a, g a b := by
  classical
  rw [← Finset.sum_sigma (s := Finset.Icc 1 N) (t := fun a ↦ (Finset.Icc 1 N).erase a)
    (f := fun p ↦ g p.1 p.2)]
  refine Finset.sum_bij (fun t _ ↦ ⟨t 0, t 1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t ht
    rw [mem_distinctTupleFinset] at ht
    rw [Finset.mem_sigma, Finset.mem_erase, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨ht.1 0, fun h ↦ ?_, ht.1 1⟩
    exact Fin.zero_ne_one (ht.2 h.symm)
  · intro t₁ _ t₂ _ h
    ext r
    fin_cases r
    · exact congrArg Sigma.fst h
    · exact eq_of_heq (Sigma.ext_iff.mp h).2
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_sigma, Finset.mem_erase, Finset.mem_Icc, Finset.mem_Icc] at hab
    refine ⟨![a, b], mem_distinctTupleFinset.mpr ⟨fun r ↦ by fin_cases r <;> simp [hab],
      fun r₁ r₂ h ↦ by fin_cases r₁ <;> fin_cases r₂ <;> simp_all [Ne.symm]⟩, rfl⟩

/-- Splitting `distinctTupleFinset (m + 1) N` by its last coordinate `i (Fin.last m)`. -/
theorem sum_distinctTupleFinset_succ {M : Type*} [AddCommMonoid M]
    (m N : ℕ) (g : (Fin m → ℕ) → ℕ → M) :
    ∑ t ∈ distinctTupleFinset (m + 1) N, g (fun l ↦ t (Fin.castSucc l)) (t (Fin.last m)) =
      ∑ i ∈ distinctTupleFinset m N,
        ∑ a ∈ Finset.Icc 1 N with ∀ l : Fin m, i l ≠ a, g i a := by
  classical
  rw [← Finset.sum_sigma (s := distinctTupleFinset m N)
    (t := fun i ↦ (Finset.Icc 1 N).filter fun a ↦ ∀ l : Fin m, i l ≠ a)
    (f := fun p ↦ g p.1 p.2)]
  refine Finset.sum_bij (fun t _ ↦ ⟨fun l ↦ t (Fin.castSucc l), t (Fin.last m)⟩)
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t ht
    rw [mem_distinctTupleFinset] at ht
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, mem_distinctTupleFinset]
    refine ⟨⟨fun l ↦ ht.1 (Fin.castSucc l), fun l₁ l₂ h ↦
        Fin.castSucc_injective m (ht.2 h)⟩,
      ht.1 (Fin.last m), fun l h ↦ (Fin.castSucc_lt_last l).ne (ht.2 h)⟩
  · intro t₁ _ t₂ _ h
    obtain ⟨hfst, hsnd⟩ := Sigma.ext_iff.mp h
    ext r
    induction r using Fin.lastCases with
    | cast l => exact congrFun hfst l
    | last => exact eq_of_heq hsnd
  · rintro ⟨i, a⟩ hia
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, mem_distinctTupleFinset] at hia
    refine ⟨Fin.snoc i a, mem_distinctTupleFinset.mpr ⟨?_, ?_⟩, ?_⟩
    · intro r
      induction r using Fin.lastCases with
      | cast l => simpa [Fin.snoc_castSucc] using hia.1.1 l
      | last => simpa [Fin.snoc_last] using hia.2.1
    · intro r₁ r₂ h
      induction r₁ using Fin.lastCases with
      | cast l₁ =>
        induction r₂ using Fin.lastCases with
        | cast l₂ =>
          simp only [Fin.snoc_castSucc] at h
          rw [hia.1.2 h]
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact absurd h (hia.2.2 l₁)
      | last =>
        induction r₂ using Fin.lastCases with
        | cast l₂ =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact absurd h.symm (hia.2.2 l₂)
        | last => rfl
    · ext l
      · simp [Fin.snoc_castSucc]
      · simp [Fin.snoc_last]

/-! ### 3. Correlation Statistics and Definitions of Poissonian Correlations -/

/-- The $(k, \beta)$-box correlation statistic $R_{k,\beta}(s_1, \dots, s_{k-1}, N)$.
Returns `0` when `k = 0` or `N = 0`. -/
noncomputable def boxCorr (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (s : Fin (k - 1) → ℝ) (N : ℕ) : ℝ :=
  if hk : k = 0 then 0
  else
    ((@Finset.filter (Fin k → ℕ)
      (fun i ↦ ∀ l : Fin (k - 1),
        Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)) ≤
          s l / (N : ℝ) ^ β)
      (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset k N)).card : ℝ) /
      (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β)

/-- Definitional unfolding of `boxCorr`. -/
theorem boxCorr_def (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (s : Fin (k - 1) → ℝ) (N : ℕ) :
    boxCorr x k β s N =
      if hk : k = 0 then 0
      else
        ((@Finset.filter (Fin k → ℕ)
          (fun i ↦ ∀ l : Fin (k - 1),
            Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)) ≤
              s l / (N : ℝ) ^ β)
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset k N)).card : ℝ) /
          (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := rfl

/-- Evaluating `boxCorr` at `k = 0` gives `0`. -/
@[simp, grind =]
theorem boxCorr_zero_order (x : ℕ → ℝ) (β : ℝ) (s : Fin (0 - 1) → ℝ) (N : ℕ) :
    boxCorr x 0 β s N = 0 := by
  simp [boxCorr_def]

/-- Evaluating `boxCorr` at `N = 0` gives `0` when `1 ≤ k`. -/
@[simp, grind =]
theorem boxCorr_zero (x : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (s : Fin (k - 1) → ℝ) :
    boxCorr x k β s 0 = 0 := by
  rw [boxCorr_def, dite_eq_right (by omega), distinctTupleFinset_zero_of_pos hk]
  simp

/-- Unfolding `boxCorr` for `1 ≤ k` as a filtered cardinality divided by `N^{k - (k-1)β}`. -/
theorem boxCorr_of_pos (x : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (s : Fin (k - 1) → ℝ) (N : ℕ) :
    boxCorr x k β s N =
      ((@Finset.filter (Fin k → ℕ)
        (fun i ↦ ∀ l : Fin (k - 1),
          Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)) ≤
            s l / (N : ℝ) ^ β)
        (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset k N)).card : ℝ) /
        (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := by
  rw [boxCorr_def, dite_eq_right (by omega)]

/-- `boxCorr` is always nonnegative. -/
theorem boxCorr_nonneg (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (s : Fin (k - 1) → ℝ) (N : ℕ) :
    0 ≤ boxCorr x k β s N := by
  rw [boxCorr_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Monotonicity of `boxCorr` in the radius tuple `s`. -/
theorem boxCorr_mono (x : ℕ → ℝ) (k : ℕ) (β : ℝ) {s₁ s₂ : Fin (k - 1) → ℝ}
    (hs : ∀ l, s₁ l ≤ s₂ l) (N : ℕ) :
    boxCorr x k β s₁ N ≤ boxCorr x k β s₂ N := by
  classical
  rw [boxCorr_def, boxCorr_def]
  split_ifs with hk
  · exact le_rfl
  · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    refine Finset.card_le_card_of_injOn id (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ h)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, id_eq] at hi ⊢
    exact ⟨hi.1, fun l ↦ (hi.2 l).trans (div_le_div_of_nonneg_right (hs l) (by positivity))⟩

private lemma mem_cfilter {α : Type*} {p : α → Prop} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p (fun _ ↦ Classical.propDecidable _) s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p (fun _ ↦ Classical.propDecidable _) s a

/-- Closed-form expression for `boxCorr` when `k = 2` and `β = 1`. -/
theorem boxCorr_two_one (x : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    boxCorr x 2 1 (fun _ ↦ s) N =
      ((@Finset.filter (Fin 2 → ℕ)
        (fun t ↦ Real.distInt (x (t 0) - x (t 1)) ≤ s / (N : ℝ))
        (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset 2 N)).card : ℝ) /
          (N : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [boxCorr_zero x (by omega : 1 ≤ 2)]
  · rw [boxCorr_of_pos x (by omega : 1 ≤ 2)]
    have hexp : ((2 : ℕ) : ℝ) - ((2 - 1 : ℕ) : ℝ) * (1 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    congr 2
    refine Finset.card_bij (fun t _ ↦ t) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ h) (fun t ht ↦ ?_)
    · rw [mem_cfilter] at ht
      rw [mem_cfilter]
      exact ⟨ht.1, by simpa [Fin.ext_iff] using ht.2 ⟨0, by omega⟩⟩
    · rw [mem_cfilter] at ht
      refine ⟨t, mem_cfilter.mpr ⟨ht.1, fun l ↦ ?_⟩, rfl⟩
      have hl : l = ⟨0, by omega⟩ := by ext; omega
      subst hl
      simpa [Fin.ext_iff] using ht.2

/-- A sequence `x : ℕ → ℝ` has `(k, β)`-Poissonian box correlations if
`R_{k,\beta}(s_1, ..., s_{k-1}, N) → \prod_l 2 s_l` as `N → ∞` for all positive
`s_1, ..., s_{k-1}`. -/
def HasPoissonianBoxCorr (x : ℕ → ℝ) (k : ℕ) (β : ℝ) : Prop :=
  ∀ s : Fin (k - 1) → ℝ, (∀ l, 0 < s l) →
    Filter.Tendsto (fun N : ℕ ↦ boxCorr x k β s N) Filter.atTop
      (nhds (∏ l : Fin (k - 1), 2 * s l))

/-- Definitional unfolding of `HasPoissonianBoxCorr`. -/
theorem hasPoissonianBoxCorr_def (x : ℕ → ℝ) (k : ℕ) (β : ℝ) :
    HasPoissonianBoxCorr x k β =
      (∀ s : Fin (k - 1) → ℝ, (∀ l, 0 < s l) →
        Filter.Tendsto (fun N : ℕ ↦ boxCorr x k β s N) Filter.atTop
          (nhds (∏ l : Fin (k - 1), 2 * s l))) := rfl

/-- Classical Poissonian pair correlations: `(2, 1)`-Poissonian box correlations. -/
def HasPoissonianPairCorr (x : ℕ → ℝ) : Prop :=
  HasPoissonianBoxCorr x 2 1

/-- Definitional unfolding of `HasPoissonianPairCorr`. -/
theorem hasPoissonianPairCorr_def (x : ℕ → ℝ) :
    HasPoissonianPairCorr x = HasPoissonianBoxCorr x 2 1 := rfl

/-- Equivalent characterization of `HasPoissonianPairCorr` in terms of `1 / N` times the count
of pairs `1 ≤ i, j ≤ N`, `i ≠ j` with `‖x_i - x_j‖ ≤ s / N`. -/
theorem hasPoissonianPairCorr_iff (x : ℕ → ℝ) :
    HasPoissonianPairCorr x ↔
      ∀ s : ℝ, 0 < s →
        Filter.Tendsto
          (fun N : ℕ ↦
            (((@Finset.filter (ℕ × ℕ)
              (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2) ≤ s / (N : ℝ))
              (fun _ ↦ Classical.propDecidable _)
              (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).card : ℝ)) / (N : ℝ))
          Filter.atTop (nhds (2 * s)) := by
  have hcard (s : ℝ) (N : ℕ) :
      (@Finset.filter (Fin 2 → ℕ) (fun t ↦ Real.distInt (x (t 0) - x (t 1)) ≤ s / (N : ℝ))
        (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset 2 N)).card =
      (@Finset.filter (ℕ × ℕ)
        (fun p ↦ p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2) ≤ s / (N : ℝ))
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).card := by
    refine Finset.card_bij (fun t _ ↦ (t 0, t 1)) ?_ ?_ ?_
    · intro t ht
      rw [mem_cfilter, mem_distinctTupleFinset] at ht
      rw [mem_cfilter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨ht.1.1 0, ht.1.1 1⟩, fun h ↦ Fin.zero_ne_one (ht.1.2 h), ht.2⟩
    · intro t₁ _ t₂ _ h
      ext r
      fin_cases r
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · rintro ⟨a, b⟩ hab
      rw [mem_cfilter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
      refine ⟨![a, b], mem_cfilter.mpr ⟨mem_distinctTupleFinset.mpr
        ⟨fun r ↦ by fin_cases r <;> simp [hab],
         fun r₁ r₂ h ↦ by fin_cases r₁ <;> fin_cases r₂ <;> simp_all [Ne.symm]⟩,
        hab.2.2⟩, rfl⟩
  rw [hasPoissonianPairCorr_def, hasPoissonianBoxCorr_def]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · have h' := h (fun _ ↦ s) (fun _ ↦ hs)
    have hprod : (∏ _ : Fin (2 - 1), 2 * s) = 2 * s := by simp
    rw [hprod] at h'
    exact h'.congr fun N ↦ by rw [boxCorr_two_one, hcard]
  · have heq : s = fun _ : Fin (2 - 1) ↦ s 0 := by ext l; fin_cases l; rfl
    rw [heq]
    have hprod : (∏ _ : Fin (2 - 1), 2 * s 0) = 2 * s 0 := by simp
    rw [hprod]
    exact (h (s 0) (hs 0)).congr fun N ↦ by rw [boxCorr_two_one, hcard]

/-- Functional `(k, β)`-correlation average
`R_{k,\beta}(f, N) = N^{-(k - (k-1)β)} ∑_{(i_1,…,i_k)} f(N^β ((x_{i_1} - x_{i_k})), …)`.
Returns `0` when `k = 0` or `N = 0`. -/
noncomputable def corrAvg (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (f : (Fin (k - 1) → ℝ) → ℝ) (N : ℕ) : ℝ :=
  if hk : k = 0 then 0
  else
    (∑ i ∈ distinctTupleFinset k N,
      f fun l : Fin (k - 1) ↦
        (N : ℝ) ^ β *
          signedDistInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩))) /
      (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β)

/-- Definitional unfolding of `corrAvg`. -/
theorem corrAvg_def (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (f : (Fin (k - 1) → ℝ) → ℝ) (N : ℕ) :
    corrAvg x k β f N =
      if hk : k = 0 then 0
      else
        (∑ i ∈ distinctTupleFinset k N,
          f fun l : Fin (k - 1) ↦
            (N : ℝ) ^ β *
              signedDistInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩))) /
          (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := rfl

/-- Evaluating `corrAvg` at `N = 0` gives `0` when `1 ≤ k`. -/
@[simp, grind =]
theorem corrAvg_zero (x : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (β : ℝ) (f : (Fin (k - 1) → ℝ) → ℝ) :
    corrAvg x k β f 0 = 0 := by
  rw [corrAvg_def, dite_eq_right (by omega), distinctTupleFinset_zero_of_pos hk]
  simp

/-- Monotonicity of `corrAvg` under pointwise `f ≤ g`. -/
theorem corrAvg_le_corrAvg (x : ℕ → ℝ) (k : ℕ) (β : ℝ) {f g : (Fin (k - 1) → ℝ) → ℝ}
    (hfg : ∀ u, f u ≤ g u) (N : ℕ) :
    corrAvg x k β f N ≤ corrAvg x k β g N := by
  rw [corrAvg_def, corrAvg_def]
  split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun _ _ ↦ hfg _) (by positivity)

/-- Adjacent-difference functional `(k, β)`-correlation average
`R'_{k,\beta}(f, N) = N^{-(k - (k-1)β)} ∑_{(i_1,…,i_k)} f(N^β ((x_{i_1} - x_{i_2})), …)`. -/
noncomputable def corrAdjAvg (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (f : (Fin (k - 1) → ℝ) → ℝ) (N : ℕ) : ℝ :=
  if hk : k = 0 then 0
  else
    (∑ i ∈ distinctTupleFinset k N,
      f fun l : Fin (k - 1) ↦
        (N : ℝ) ^ β *
          signedDistInt (x (i ⟨l.val, by omega⟩) - x (i ⟨l.val + 1, by omega⟩))) /
      (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β)

/-- Definitional unfolding of `corrAdjAvg`. -/
theorem corrAdjAvg_def (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (f : (Fin (k - 1) → ℝ) → ℝ) (N : ℕ) :
    corrAdjAvg x k β f N =
      if hk : k = 0 then 0
      else
        (∑ i ∈ distinctTupleFinset k N,
          f fun l : Fin (k - 1) ↦
            (N : ℝ) ^ β *
              signedDistInt (x (i ⟨l.val, by omega⟩) - x (i ⟨l.val + 1, by omega⟩))) /
          (N : ℝ) ^ ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := rfl

/-- A sequence `x : ℕ → ℝ` has `(k, β)`-Poissonian correlations if
`R_{k,\beta}(f, N) → ∫ u, f u` for every compactly supported continuous function
`f : C_c(Fin (k - 1) → ℝ, ℝ)`. -/
def HasPoissonianCorr (x : ℕ → ℝ) (k : ℕ) (β : ℝ) : Prop :=
  ∀ f : C_c(Fin (k - 1) → ℝ, ℝ),
    Filter.Tendsto (fun N : ℕ ↦ corrAvg x k β f N) Filter.atTop
      (nhds (∫ u : Fin (k - 1) → ℝ, f u))

/-- Definitional unfolding of `HasPoissonianCorr`. -/
theorem hasPoissonianCorr_def (x : ℕ → ℝ) (k : ℕ) (β : ℝ) :
    HasPoissonianCorr x k β =
      (∀ f : C_c(Fin (k - 1) → ℝ, ℝ),
        Filter.Tendsto (fun N : ℕ ↦ corrAvg x k β f N) Filter.atTop
          (nhds (∫ u : Fin (k - 1) → ℝ, f u))) := rfl

/-! ### 4. Auxiliary Functions `G_β`, `H_β`, `F_{β,k}`, `φ`, and Open Conjectures -/

/-- Auxiliary density function `G_β(s_1, ..., s_{k-1}, t_1, ..., t_{k-1}, N)`. -/
noncomputable def boxDensityG (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (s t : Fin (k - 1) → ℝ) (N : ℕ) : ℝ :=
  ((@Finset.filter (Fin (k - 1) → ℕ)
    (fun i ↦ ∀ l : Fin (k - 1),
      Real.distInt (x (i l) - t l) ≤ s l / (2 * (N : ℝ) ^ β))
    (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (k - 1) N)).card : ℝ) /
    (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) * β)

/-- Definitional unfolding of `boxDensityG`. -/
theorem boxDensityG_def (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (s t : Fin (k - 1) → ℝ) (N : ℕ) :
    boxDensityG x k β s t N =
      ((@Finset.filter (Fin (k - 1) → ℕ)
        (fun i ↦ ∀ l : Fin (k - 1),
          Real.distInt (x (i l) - t l) ≤ s l / (2 * (N : ℝ) ^ β))
        (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (k - 1) N)).card : ℝ) /
        (N : ℝ) ^ (((k - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := rfl

/-- `boxDensityG` is always nonnegative. -/
theorem boxDensityG_nonneg (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (s t : Fin (k - 1) → ℝ) (N : ℕ) :
    0 ≤ boxDensityG x k β s t N := by
  rw [boxDensityG_def]; positivity

/-- Auxiliary density function `H_β(s_1, ..., s_{k-1}, t_1, ..., t_{k-1}, N)`. -/
noncomputable def boxDensityH (x : ℕ → ℝ) (k : ℕ) (β : ℝ)
    (s t : Fin (k - 1) → ℝ) (N : ℕ) : ℝ :=
  ((@Finset.filter ℕ
    (fun i ↦ ∀ l : Fin (k - 1),
      Real.distInt (x i - t l) ≤ s l / (2 * (N : ℝ) ^ β))
    (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)).card : ℝ) /
    (N : ℝ) ^ ((1 : ℝ) - ((k - 1 : ℕ) : ℝ) * β)

/-- Definitional unfolding of `boxDensityH`. -/
theorem boxDensityH_def (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (s t : Fin (k - 1) → ℝ) (N : ℕ) :
    boxDensityH x k β s t N =
      ((@Finset.filter ℕ
        (fun i ↦ ∀ l : Fin (k - 1),
          Real.distInt (x i - t l) ≤ s l / (2 * (N : ℝ) ^ β))
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)).card : ℝ) /
        (N : ℝ) ^ ((1 : ℝ) - ((k - 1 : ℕ) : ℝ) * β) := rfl

/-- `boxDensityH` is always nonnegative. -/
theorem boxDensityH_nonneg (x : ℕ → ℝ) (k : ℕ) (β : ℝ) (s t : Fin (k - 1) → ℝ) (N : ℕ) :
    0 ≤ boxDensityH x k β s t N := by
  rw [boxDensityH_def]; positivity

/-- Neighborhood tuple count `F_{β,k}(t, s_1, ..., s_{k-1}, N)` from Eq. `(13)`. -/
noncomputable def boxCenterCount (x : ℕ → ℝ) (β : ℝ) (k : ℕ) (t : ℝ)
    (s : Fin (k - 1) → ℝ) (N : ℕ) : ℕ :=
  (@Finset.filter (Fin (k - 1) → ℕ)
    (fun i ↦ ∀ l : Fin (k - 1), Real.distInt (t - x (i l)) ≤ s l / (N : ℝ) ^ β)
    (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (k - 1) N)).card

/-- Definitional unfolding of `boxCenterCount`. -/
theorem boxCenterCount_def (x : ℕ → ℝ) (β : ℝ) (k : ℕ) (t : ℝ)
    (s : Fin (k - 1) → ℝ) (N : ℕ) :
    boxCenterCount x β k t s N =
      (@Finset.filter (Fin (k - 1) → ℕ)
        (fun i ↦ ∀ l : Fin (k - 1), Real.distInt (t - x (i l)) ≤ s l / (N : ℝ) ^ β)
        (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset (k - 1) N)).card := rfl

/-- The recursive function `φ(s_1, ..., s_m)` appearing in Theorem `thm:poiss_corr_eq_def_fun_G_H`,
indexed by `m = k - 1`. -/
noncomputable def phiRec : (m : ℕ) → (Fin m → ℝ) → ℝ
  | 0, _ => 1
  | m + 1, s => (∏ l : Fin (m + 1), s l ^ 2) + ∑ j : Fin (m + 1), s j * phiRec m (s ∘ j.succAbove)

/-- Base value `phiRec 0 s = 1`. -/
@[simp, grind =]
theorem phiRec_zero (s : Fin 0 → ℝ) : phiRec 0 s = 1 := rfl

/-- Evaluation `phiRec 1 s = (s 0)^2 + s 0`. -/
@[simp, grind =]
theorem phiRec_one (s : Fin 1 → ℝ) : phiRec 1 s = s 0 ^ 2 + s 0 := by
  simp [phiRec]

/-- Evaluation `phiRec 2 (fun _ ↦ 1) = 5`. -/
theorem phiRec_two_ones : phiRec 2 (fun _ ↦ 1) = 5 := by
  simp [phiRec]
  norm_num

/-- The true `β = 1` integral limit `φ_true(s_1, ..., s_m)` when `(k - 1, 1)`-box correlations
hold: `∏ s_l^2 + ∑_j s_j ∏_{l ≠ j} s_l^2`. -/
noncomputable def phiTrue (m : ℕ) (s : Fin m → ℝ) : ℝ :=
  (∏ l : Fin m, s l ^ 2) + ∑ j : Fin m, s j * ∏ l ∈ Finset.univ.erase j, s l ^ 2

/-- Definitional unfolding of `phiTrue`. -/
theorem phiTrue_def (m : ℕ) (s : Fin m → ℝ) :
    phiTrue m s =
      (∏ l : Fin m, s l ^ 2) + ∑ j : Fin m, s j * ∏ l ∈ Finset.univ.erase j, s l ^ 2 := rfl

/-- At `m = 1` (`k = 2`), `phiTrue 1 s` agrees with `phiRec 1 s`. -/
@[simp, grind =]
theorem phiTrue_one (s : Fin 1 → ℝ) : phiTrue 1 s = phiRec 1 s := by
  simp [phiTrue_def]

/-- Evaluation `phiTrue m (fun _ ↦ 1) = (m : ℝ) + 1`. -/
theorem phiTrue_ones (m : ℕ) : phiTrue m (fun _ ↦ 1) = (m : ℝ) + 1 := by
  simp [phiTrue_def, add_comm]

/-- Open monotonicity conjecture (Conjecture `conj:poiss_k_stronger_impl_weaker`): for
`0 < β₁ < β₂ ≤ 1` and `k ≥ 2`, `(k, β₂)`-Poissonian box correlations imply
`(k, β₁)`-Poissonian box correlations. -/
def MonotoneBoxCorrConjecture : Prop :=
  ∀ {β₁ β₂ : ℝ} {k : ℕ} {x : ℕ → ℝ},
    0 < β₁ → β₁ < β₂ → β₂ ≤ 1 → 2 ≤ k →
      HasPoissonianBoxCorr x k β₂ → HasPoissonianBoxCorr x k β₁

/-- Definitional unfolding of `MonotoneBoxCorrConjecture`. -/
theorem monotoneBoxCorrConjecture_def :
    MonotoneBoxCorrConjecture =
      (∀ {β₁ β₂ : ℝ} {k : ℕ} {x : ℕ → ℝ},
        0 < β₁ → β₁ < β₂ → β₂ ≤ 1 → 2 ≤ k →
          HasPoissonianBoxCorr x k β₂ → HasPoissonianBoxCorr x k β₁) := rfl

/-- Open question from Sections 1 and 4: whether `(k, 1)`-Poissonian box correlations imply
`(k, 1)`-Poissonian correlations for all `k ≥ 2`. -/
def BoxVsFunctionalCorrQuestion : Prop :=
  ∀ {k : ℕ} {x : ℕ → ℝ}, 2 ≤ k → HasPoissonianBoxCorr x k 1 → HasPoissonianCorr x k 1

/-- Definitional unfolding of `BoxVsFunctionalCorrQuestion`. -/
theorem boxVsFunctionalCorrQuestion_def :
    BoxVsFunctionalCorrQuestion =
      (∀ {k : ℕ} {x : ℕ → ℝ}, 2 ≤ k →
        HasPoissonianBoxCorr x k 1 → HasPoissonianCorr x k 1) := rfl

/-! ### 5. δ-Covers and Finite-Set Circular Gap Structures -/

/-- A set `Γ ⊆ 𝒜` is a `δ`-cover (`δ > 0`) for `𝒜` (Section 3) if every `A ∈ 𝒜` admits
`U, V ∈ Γ ∪ {∅}` with `U ⊆ A ⊆ V`, finite measure difference `volume (V \ U) ≠ ⊤`, and
`volume.real (V \ U) ≤ δ`. -/
def IsDeltaCover {d : ℕ} (δ : ℝ) (𝒜 Γ : Set (Set (Fin d → ℝ))) : Prop :=
  0 < δ ∧ Γ ⊆ 𝒜 ∧
    ∀ A ∈ 𝒜, ∃ U ∈ insert (∅ : Set (Fin d → ℝ)) Γ, ∃ V ∈ insert (∅ : Set (Fin d → ℝ)) Γ,
      U ⊆ A ∧ A ⊆ V ∧ volume (V \ U) ≠ ⊤ ∧ volume.real (V \ U) ≤ δ

/-- Definitional unfolding of `IsDeltaCover`. -/
theorem isDeltaCover_def {d : ℕ} (δ : ℝ) (𝒜 Γ : Set (Set (Fin d → ℝ))) :
    IsDeltaCover δ 𝒜 Γ =
      (0 < δ ∧ Γ ⊆ 𝒜 ∧
        ∀ A ∈ 𝒜, ∃ U ∈ insert (∅ : Set (Fin d → ℝ)) Γ, ∃ V ∈ insert (∅ : Set (Fin d → ℝ)) Γ,
          U ⊆ A ∧ A ⊆ V ∧ volume (V \ U) ≠ ⊤ ∧ volume.real (V \ U) ≤ δ) := rfl

/-- The anchored half-open box family `𝒞(X) = { [0, x) | x ∈ X }` in `ℝ^d`. -/
def cornerFamily {d : ℕ} (X : Set (Fin d → ℝ)) : Set (Set (Fin d → ℝ)) :=
  {A | ∃ x ∈ X, A = NumberTheory.Discrepancy.axisBox 0 x}

/-- Definitional unfolding of `cornerFamily`. -/
theorem cornerFamily_def {d : ℕ} (X : Set (Fin d → ℝ)) :
    cornerFamily X = {A | ∃ x ∈ X, A = NumberTheory.Discrepancy.axisBox 0 x} := rfl

/-- Membership characterization for `cornerFamily`. -/
@[simp, grind =]
theorem mem_cornerFamily_iff {d : ℕ} {X : Set (Fin d → ℝ)} {A : Set (Fin d → ℝ)} :
    A ∈ cornerFamily X ↔ ∃ x ∈ X, A = NumberTheory.Discrepancy.axisBox 0 x := Iff.rfl

private lemma length_mergeSort_map_sort (x : ℕ → ℝ) (S : Finset ℕ) :
    (((S.sort (· ≤ ·)).map x).mergeSort (· ≤ ·)).length = S.card := by
  rw [List.length_mergeSort, List.length_map, S.length_sort]

/-- The nondecreasing enumeration `y_0 ≤ y_1 ≤ ... ≤ y_{M-1}` of the multiset `{x n | n ∈ S}` for
any finite index set `S : Finset ℕ` (`M = S.card`). -/
noncomputable def sortedPoints (x : ℕ → ℝ) (S : Finset ℕ) : Fin S.card → ℝ :=
  fun j ↦ (((S.sort (· ≤ ·)).map x).mergeSort (· ≤ ·))[j.val]'(by
    rw [length_mergeSort_map_sort]; exact j.isLt)

/-- Definitional unfolding of `sortedPoints`. -/
theorem sortedPoints_def (x : ℕ → ℝ) (S : Finset ℕ) (j : Fin S.card) :
    sortedPoints x S j = (((S.sort (· ≤ ·)).map x).mergeSort (· ≤ ·))[j.val]'(by
      rw [length_mergeSort_map_sort]; exact j.isLt) := rfl

/-- `sortedPoints x S` is nondecreasing. -/
theorem monotone_sortedPoints (x : ℕ → ℝ) (S : Finset ℕ) : Monotone (sortedPoints x S) := by
  intro j₁ j₂ hj
  rcases eq_or_lt_of_le (Fin.le_def.mp hj) with hEq | hLt
  · rw [Fin.ext hEq]
  · have hsorted : (((S.sort (· ≤ ·)).map x).mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
      simpa using List.pairwise_mergeSort (α := ℝ) (le := fun a b ↦ decide (a ≤ b))
        (fun a b c h1 h2 ↦ decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
        (fun a b ↦ by simp [le_total])
        ((S.sort (· ≤ ·)).map x)
    exact (List.pairwise_iff_getElem.mp hsorted) j₁.val j₂.val
      (by rw [length_mergeSort_map_sort]; exact j₁.isLt)
      (by rw [length_mergeSort_map_sort]; exact j₂.isLt)
      hLt

/-- Every value of `sortedPoints x S` equals `x n` for some `n ∈ S`. -/
theorem sortedPoints_mem_image (x : ℕ → ℝ) {S : Finset ℕ} (j : Fin S.card) :
    ∃ n ∈ S, sortedPoints x S j = x n := by
  have hmem : sortedPoints x S j ∈ ((S.sort (· ≤ ·)).map x).mergeSort (· ≤ ·) :=
    List.getElem_mem _
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map] at hmem
  obtain ⟨n, hn, hxn⟩ := hmem
  exact ⟨n, (S.mem_sort _).mp hn, hxn.symm⟩

/-- `sortedPoints x S` preserves exact element multiplicities of `{x n | n ∈ S}`. -/
theorem count_sortedPoints_eq (x : ℕ → ℝ) (S : Finset ℕ) (r : ℝ) :
    (Finset.univ.filter fun j : Fin S.card ↦ sortedPoints x S j = r).card =
      (S.filter fun n ↦ x n = r).card := by
  classical
  let L := ((S.sort (· ≤ ·)).map x).mergeSort (· ≤ ·)
  have hlen : L.length = S.card := length_mergeSort_map_sort x S
  have hL : (Finset.univ.filter fun j : Fin S.card ↦ sortedPoints x S j = r).card =
      L.count r := by
    rw [Finset.card_filter, ← List.sum_ofFn]
    have hlist : List.ofFn (fun j : Fin S.card ↦ if sortedPoints x S j = r then (1 : ℕ) else 0) =
        L.map (fun y ↦ if y = r then (1 : ℕ) else 0) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 _
        rw [List.getElem_ofFn, List.getElem_map]
        rfl
    rw [hlist]
    clear hlist hlen
    induction L with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a = r <;> simp [ha, ih, Nat.add_comm]
  have hperm : L.Perm ((S.sort (· ≤ ·)).map x) := List.mergeSort_perm _ _
  rw [hL, hperm.count_eq]
  have hS : (S.sort (· ≤ ·)).Perm S.toList := S.sort_perm_toList _
  rw [(hS.map x).count_eq r]
  have hcount : ∀ l : List ℕ, (l.map x).count r = l.countP (fun n ↦ decide (x n = r)) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      by_cases ha : x a = r <;> simp [ha, ih, Nat.add_comm]
  rw [hcount, ← Multiset.coe_countP, S.coe_toList, Multiset.countP_eq_card_filter]
  rfl

/-- The set of circular arc gap lengths `y_{j+1} - y_j` (and `1 + y_0 - y_{M-1}` at wrap-around)
of the sorted multiset `{x n | n ∈ S}` in `[0, 1)`. -/
noncomputable def sortedCircleGaps (x : ℕ → ℝ) (S : Finset ℕ) : Finset ℝ :=
  if hM : S.card = 0 then ∅
  else
    Finset.univ.image fun j : Fin S.card ↦
      if hj : j.val + 1 < S.card then
        sortedPoints x S ⟨j.val + 1, hj⟩ - sortedPoints x S j
      else
        1 + sortedPoints x S ⟨0, Nat.pos_of_ne_zero hM⟩ - sortedPoints x S j

/-- Definitional unfolding of `sortedCircleGaps`. -/
theorem sortedCircleGaps_def (x : ℕ → ℝ) (S : Finset ℕ) :
    sortedCircleGaps x S =
      if hM : S.card = 0 then ∅
      else
        Finset.univ.image fun j : Fin S.card ↦
          if hj : j.val + 1 < S.card then
            sortedPoints x S ⟨j.val + 1, hj⟩ - sortedPoints x S j
          else
            1 + sortedPoints x S ⟨0, Nat.pos_of_ne_zero hM⟩ - sortedPoints x S j := rfl

/-- The set of nearest-integer circular gap lengths `‖y_{j+1} - y_j‖` (with `y_M = y_0`) of the
sorted multiset `{x n | n ∈ S}` in `[0, 1)`. -/
noncomputable def sortedDistIntGaps (x : ℕ → ℝ) (S : Finset ℕ) : Finset ℝ :=
  if hM : S.card = 0 then ∅
  else
    Finset.univ.image fun j : Fin S.card ↦
      if hj : j.val + 1 < S.card then
        Real.distInt (sortedPoints x S ⟨j.val + 1, hj⟩ - sortedPoints x S j)
      else
        Real.distInt (sortedPoints x S ⟨0, Nat.pos_of_ne_zero hM⟩ - sortedPoints x S j)

/-- Definitional unfolding of `sortedDistIntGaps`. -/
theorem sortedDistIntGaps_def (x : ℕ → ℝ) (S : Finset ℕ) :
    sortedDistIntGaps x S =
      if hM : S.card = 0 then ∅
      else
        Finset.univ.image fun j : Fin S.card ↦
          if hj : j.val + 1 < S.card then
            Real.distInt (sortedPoints x S ⟨j.val + 1, hj⟩ - sortedPoints x S j)
          else
            Real.distInt
              (sortedPoints x S ⟨0, Nat.pos_of_ne_zero hM⟩ - sortedPoints x S j) := rfl

/-- `sortedDistIntGaps x S` equals `(sortedCircleGaps x S).image Real.distInt`. -/
theorem sortedDistIntGaps_eq_image_distInt (x : ℕ → ℝ) (S : Finset ℕ) :
    sortedDistIntGaps x S = (sortedCircleGaps x S).image Real.distInt := by
  rw [sortedDistIntGaps_def, sortedCircleGaps_def]
  split_ifs with hM
  · simp
  · rw [Finset.image_image]
    refine Finset.image_congr ?_
    intro j _
    dsimp only [Function.comp_apply]
    split_ifs
    · rfl
    · rw [← Real.distInt_add_one]; congr 1; ring

/-- Nearest-integer gap count never exceeds circular arc gap count. -/
theorem card_sortedDistIntGaps_le_card_sortedCircleGaps (x : ℕ → ℝ) (S : Finset ℕ) :
    (sortedDistIntGaps x S).card ≤ (sortedCircleGaps x S).card := by
  rw [sortedDistIntGaps_eq_image_distInt]
  exact Finset.card_image_le

/-- Conversely, for points in `[0, 1)`, circular arc gap count is at most twice the nearest-integer
gap count. -/
theorem card_sortedCircleGaps_le_two_mul_card_sortedDistIntGaps (x : ℕ → ℝ) (S : Finset ℕ)
    (hx : ∀ n ∈ S, x n ∈ Set.Ico (0 : ℝ) 1) :
    (sortedCircleGaps x S).card ≤ 2 * (sortedDistIntGaps x S).card := by
  classical
  rcases eq_or_ne S.card 0 with hM | hM
  · simp [sortedCircleGaps_def, sortedDistIntGaps_def, hM]
  · have hsub : sortedCircleGaps x S ⊆
        (sortedDistIntGaps x S).biUnion fun d ↦ {d, 1 - d} := by
      intro g hg
      rw [Finset.mem_biUnion]
      refine ⟨Real.distInt g, ?_, ?_⟩
      · rw [sortedDistIntGaps_eq_image_distInt]
        exact Finset.mem_image_of_mem _ hg
      · rw [sortedCircleGaps_def, dite_eq_right hM, Finset.mem_image] at hg
        obtain ⟨j, _, rfl⟩ := hg
        set g₀ : ℝ :=
          if hj : j.val + 1 < S.card then
            sortedPoints x S ⟨j.val + 1, hj⟩ - sortedPoints x S j
          else
            1 + sortedPoints x S ⟨0, Nat.pos_of_ne_zero hM⟩ - sortedPoints x S j
        have hg01 : 0 ≤ g₀ ∧ g₀ ≤ 1 := by
          dsimp only [g₀]
          split_ifs with hj
          · have h1 : sortedPoints x S j ≤ sortedPoints x S ⟨j.val + 1, hj⟩ :=
              monotone_sortedPoints x S (Fin.le_def.mpr (Nat.le_succ j.val))
            obtain ⟨n₁, hn₁, hxn₁⟩ := sortedPoints_mem_image x j
            obtain ⟨n₂, hn₂, hxn₂⟩ := sortedPoints_mem_image x ⟨j.val + 1, hj⟩
            have hx₁ := hx n₁ hn₁
            have hx₂ := hx n₂ hn₂
            rw [hxn₁, hxn₂]
            exact ⟨by linarith [h1, hxn₁, hxn₂], by linarith [hx₁.1, hx₂.2]⟩
          · have h1 : sortedPoints x S ⟨0, Nat.pos_of_ne_zero hM⟩ ≤ sortedPoints x S j :=
              monotone_sortedPoints x S (Fin.le_def.mpr (Nat.zero_le j.val))
            obtain ⟨n₀, hn₀, hxn₀⟩ := sortedPoints_mem_image x ⟨0, Nat.pos_of_ne_zero hM⟩
            obtain ⟨n₁, hn₁, hxn₁⟩ := sortedPoints_mem_image x j
            have hx₀ := hx n₀ hn₀
            have hx₁ := hx n₁ hn₁
            rw [hxn₀, hxn₁]
            exact ⟨by linarith [hx₀.1, hx₁.2], by linarith [h1, hxn₀, hxn₁]⟩
        rcases eq_or_lt_of_le hg01.2 with hge1 | hlt1
        · have hdist0 : Real.distInt 1 = 0 := Real.distInt_one
          simp [hge1, hdist0]
        · rw [Real.distInt_eq_min_fract, Int.fract_eq_self.mpr ⟨hg01.1, hlt1⟩]
          rcases min_cases g₀ (1 - g₀) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · simp [hmin]
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            right
            rw [hmin]
            ring
    refine (Finset.card_le_card hsub).trans ?_
    calc ((sortedDistIntGaps x S).biUnion fun d ↦ {d, 1 - d}).card
        ≤ ∑ _ ∈ sortedDistIntGaps x S, ({(0 : ℝ), 1} : Finset ℝ).card := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ ↦ ?_)
          exact (Finset.card_insert_le _ _).trans (by simp)
      _ ≤ 2 * (sortedDistIntGaps x S).card := by
          simp [mul_comm]

/-- Predicate that the circular arc gap lengths of `{x n | n ∈ S}` take at most `Z` values. -/
def HasAtMostCircleGaps (x : ℕ → ℝ) (S : Finset ℕ) (Z : ℕ) : Prop :=
  (sortedCircleGaps x S).card ≤ Z

/-- Definitional unfolding of `HasAtMostCircleGaps`. -/
theorem hasAtMostCircleGaps_def (x : ℕ → ℝ) (S : Finset ℕ) (Z : ℕ) :
    HasAtMostCircleGaps x S Z = ((sortedCircleGaps x S).card ≤ Z) := rfl

/-- Predicate that the nearest-integer gap lengths of `{x n | n ∈ S}` take at most `Z` values. -/
def HasAtMostDistIntGaps (x : ℕ → ℝ) (S : Finset ℕ) (Z : ℕ) : Prop :=
  (sortedDistIntGaps x S).card ≤ Z

/-- Definitional unfolding of `HasAtMostDistIntGaps`. -/
theorem hasAtMostDistIntGaps_def (x : ℕ → ℝ) (S : Finset ℕ) (Z : ℕ) :
    HasAtMostDistIntGaps x S Z = ((sortedDistIntGaps x S).card ≤ Z) := rfl

end Papers.arxiv_2312_11105
