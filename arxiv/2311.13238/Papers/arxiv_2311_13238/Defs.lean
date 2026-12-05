module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Hegselmann-Krause and Cucker-Smale type models with attractive-repulsive interaction",
   arXiv:2311.13238, https://arxiv.org/abs/2311.13238, DOI:
   https://doi.org/10.4310/CMS.250607103236. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hegselmann--Krause and Cucker--Smale Models with Attractive--Repulsive Interaction: Definitions

Foundational definitions, constants, Carathéodory integral characterization, and series
equivalences for Hegselmann--Krause opinion-formation systems and Cucker--Smale flocking systems
with time-switching attractive--repulsive interaction on $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`).

## Main declarations

* **Influence supremum norm**:
  `influenceSupNorm`, `influenceSupNorm_def`, `abs_le_influenceSupNorm`,
  `le_influenceSupNorm`, `influenceSupNorm_nonneg`, `influenceSupNorm_pos`,
  `influenceSupNorm_const`, `isBounded_range_comp_norm_sub`,
  `influenceSupNorm_comp_norm_sub_le`.
* **Switching sequences & attractive--repulsive weight**:
  `IsSwitchingSeq`, `isSwitchingSeq_def`, `isSwitchingSeq_iff`,
  `IsSwitchingSeq.zero`, `IsSwitchingSeq.strictMono`, `IsSwitchingSeq.tendsto_atTop`,
  `IsSwitchingSeq.nonneg`, `IsSwitchingSeq.good_pos`, `IsSwitchingSeq.bad_pos`,
  `IsSwitchingSeq.exists_mem_Ico_step`, `IsSwitchingSeq.exists_mem_Ico_even`,
  `switchingWeight`, `switchingWeight_def`, `switchingWeight_zero`,
  `switchingWeight_of_mem_good`, `switchingWeight_of_mem_bad`, `abs_switchingWeight`.
* **Ensemble maximum norm & diameter**:
  `ensembleMaxNorm`, `ensembleMaxNorm_def`, `ensembleMaxNorm_nonneg`,
  `norm_le_ensembleMaxNorm`, `ensembleMaxNorm_le_iff`,
  `exists_norm_eq_ensembleMaxNorm`, `continuousOn_ensembleMaxNorm`,
  `ensembleDiam`, `ensembleDiam_def`, `ensembleDiam_nonneg`,
  `norm_sub_le_ensembleDiam`, `ensembleDiam_le_iff`,
  `exists_norm_sub_eq_ensembleDiam`, `continuousOn_ensembleDiam`,
  `ensembleDiam_le_two_mul_ensembleMaxNorm`.
* **General Hegselmann--Krause model & Carathéodory integral equivalence**:
  `hkRate`, `hkRate_def`, `hkRate_apply`, `hkRHS`, `hkRHS_def`,
  `hkRHS_apply`, `IsHKSolution`, `isHKSolution_def`, `isHKSolution_iff`,
  `isHKSolution_iff_integral`, `ConvergesToConsensus`, `convergesToConsensus_def`,
  `convergesToConsensus_iff`.
* **Model constants, distance-HK specialization & Cucker--Smale flocking**:
  `hkStepMaxNorm`, `badGrowthFactor`, `one_lt_badGrowthFactor`,
  `badGrowthFactor_pos`, `hkRadiusBound`, `hkRadiusBound_nonneg`, `hkPsiMin`,
  `hkPsiMin_pos`, `hkPsiMin_le`, `hkPsiMin_le_influenceSupNorm`,
  `hkContractionFactor`, `hkContractionFactor_pos`, `hkContractionFactor_lt_one`,
  `distRate`, `distHKRHS`, `IsDistHKSolution`, `isDistHKSolution_iff_isHKSolution`,
  `distDiamBound`, `distPsiMin`, `distPsiMin_pos`, `distPsiMin_le`,
  `distPsiMin_le_influenceSupNorm`, `csVelRHS`, `IsCSSolution`,
  `IsLiteralTypoCSSolution`, `ExhibitsAsymptoticFlocking`, `csRunningMaxDiam`,
  `csMinPsi`, `csPhi`.
* **Remarks & series equivalences**:
  `summable_bad_of_summable_log_badGrowthFactor`,
  `summable_log_badGrowthFactor_of_summable_bad`, `tendsto_bad_sub_zero`,
  `tendsto_badGrowthFactor_one`, `tendsto_sum_log_hkContractionFactor_iff`,
  `log_two_lt_log_one_add_div`, `log_two_le_log_one_add_div`,
  `hkContractionFactor_eq_of_gt_log`, `tendsto_sum_log_one_sub_exp_atBot`,
  `tendsto_sum_log_hkContractionFactor_of_lub_lt_one`.

## Source correspondence

* `main.tex` (`arXiv:2311.13238v1`):
  - Section 2.
  - Section 3.
  - Section 4.
  - Section 5.
  - Sections 6--7.

## Formalization Notes

* In Section 6, display `\eqref{onoffcs}` (line 720 of `main.tex`), the velocity equation is
  printed with position differences $(x_j(t) - x_i(t))$ instead of the Cucker--Smale velocity
  alignment differences $(v_j(t) - v_i(t))$ used throughout Section 7 (e.g. line 910). Both the
  intended Cucker--Smale system (`IsCSSolution`) and the literal printed equation
  (`IsLiteralTypoCSSolution`) are formalized here for comparison and counterexample verification.
* In Section 2 (`\label{boundpsi}`, lines 149 and 155 of `main.tex`), $\ln(1 + K/\psi_0) > \ln 2$
  requires $\psi_0 < K$ (equality holds for constant $\psi$, where $\psi_0 = K$), and the uniform
  length bound after splitting positive-interaction intervals is $t_{2n+1} - t_{2n} \le T$ rather
  than $t_{2n+2} - t_{2n+1} \le T$.
-/

public section

namespace Papers.arxiv_2311_13238

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

/-! ### Supremum norm of an influence function -/

section SupNorm

/-- The supremum norm $\sup_{x} |f(x)|$ of a real-valued influence function `f : α → ℝ`. -/
noncomputable def influenceSupNorm {α : Type*} (f : α → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ |f x|)

/-- Defining equality for `influenceSupNorm`. -/
theorem influenceSupNorm_def {α : Type*} (f : α → ℝ) :
    influenceSupNorm f = sSup (Set.range fun x ↦ |f x|) := by rfl

private lemma bddAbove_range_abs_of_isBounded {α : Type*} {f : α → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) : BddAbove (Set.range fun x ↦ |f x|) := by
  obtain ⟨R, hR⟩ := hf.subset_closedBall (0 : ℝ)
  refine ⟨R, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa [Real.dist_eq] using hR ⟨x, rfl⟩

/-- Pointwise absolute-value bound `|f x| ≤ influenceSupNorm f` for a bounded function `f`. -/
theorem abs_le_influenceSupNorm {α : Type*} {f : α → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (x : α) : |f x| ≤ influenceSupNorm f :=
  le_csSup (bddAbove_range_abs_of_isBounded hf) ⟨x, rfl⟩

/-- Pointwise upper bound `f x ≤ influenceSupNorm f` for a bounded function `f`. -/
theorem le_influenceSupNorm {α : Type*} {f : α → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) (x : α) : f x ≤ influenceSupNorm f :=
  (le_abs_self (f x)).trans (abs_le_influenceSupNorm hf x)

/-- Nonnegativity of `influenceSupNorm f` on a nonempty domain when `Set.range f` is bounded. -/
theorem influenceSupNorm_nonneg {α : Type*} [Nonempty α] {f : α → ℝ}
    (hf : Bornology.IsBounded (Set.range f)) : 0 ≤ influenceSupNorm f :=
  let ⟨x⟩ := ‹Nonempty α›
  (abs_nonneg (f x)).trans (abs_le_influenceSupNorm hf x)

/-- Positivity of `influenceSupNorm f` on a nonempty domain for a positive bounded function. -/
theorem influenceSupNorm_pos {α : Type*} [Nonempty α] {f : α → ℝ}
    (hpos : ∀ x, 0 < f x) (hf : Bornology.IsBounded (Set.range f)) : 0 < influenceSupNorm f :=
  let ⟨x⟩ := ‹Nonempty α›
  (hpos x).trans_le (le_influenceSupNorm hf x)

/-- The supremum norm of a constant function on a nonempty type equals `|c|`. -/
@[simp]
theorem influenceSupNorm_const {α : Type*} [Nonempty α] (c : ℝ) :
    influenceSupNorm (fun _ : α ↦ c) = |c| := by
  rw [influenceSupNorm_def, Set.range_const, csSup_singleton]

/-- Composing a bounded scalar function `ψ : ℝ → ℝ` with pairwise Euclidean distance preserves
boundedness of the range. -/
theorem isBounded_range_comp_norm_sub {d : ℕ} {ψ : ℝ → ℝ}
    (h : Bornology.IsBounded (Set.range ψ)) :
    Bornology.IsBounded
      (Set.range fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ψ ‖p.1 - p.2‖) :=
  h.subset (Set.range_comp_subset_range
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - p.2‖) ψ)

/-- Composing a bounded scalar function `ψ : ℝ → ℝ` with pairwise Euclidean distance does not
increase `influenceSupNorm`. -/
theorem influenceSupNorm_comp_norm_sub_le {d : ℕ} {ψ : ℝ → ℝ}
    (h : Bornology.IsBounded (Set.range ψ)) :
    influenceSupNorm
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ψ ‖p.1 - p.2‖) ≤
      influenceSupNorm ψ := by
  rw [influenceSupNorm_def]
  refine csSup_le ⟨|ψ ‖(0 : EuclideanSpace ℝ (Fin d)) - 0‖|, ⟨(0, 0), rfl⟩⟩ ?_
  rintro _ ⟨p, rfl⟩
  exact abs_le_influenceSupNorm h ‖p.1 - p.2‖

end SupNorm

/-! ### Switching sequences and attractive--repulsive interaction weight -/

section Switching

/-- A sequence `t : ℕ → ℝ` is an admissible **switching sequence** if `t 0 = 0`, `t` is strictly
increasing, and `t n → +∞` as `n → ∞`. -/
def IsSwitchingSeq (t : ℕ → ℝ) : Prop :=
  t 0 = 0 ∧ StrictMono t ∧ Filter.Tendsto t Filter.atTop Filter.atTop

/-- Defining equality for `IsSwitchingSeq`. -/
theorem isSwitchingSeq_def (t : ℕ → ℝ) :
    IsSwitchingSeq t = (t 0 = 0 ∧ StrictMono t ∧ Filter.Tendsto t Filter.atTop Filter.atTop) := by
  rfl

/-- Equivalence characterization of `IsSwitchingSeq`. -/
@[simp, grind =]
theorem isSwitchingSeq_iff {t : ℕ → ℝ} :
    IsSwitchingSeq t ↔ t 0 = 0 ∧ StrictMono t ∧ Filter.Tendsto t Filter.atTop Filter.atTop := by
  rfl

/-- Initial time `t 0 = 0` of a switching sequence. -/
theorem IsSwitchingSeq.zero {t : ℕ → ℝ} (ht : IsSwitchingSeq t) : t 0 = 0 := ht.1

/-- Strict monotonicity of a switching sequence. -/
theorem IsSwitchingSeq.strictMono {t : ℕ → ℝ} (ht : IsSwitchingSeq t) : StrictMono t := ht.2.1

/-- Unbounded divergence `t n → +∞` of a switching sequence. -/
theorem IsSwitchingSeq.tendsto_atTop {t : ℕ → ℝ} (ht : IsSwitchingSeq t) :
    Filter.Tendsto t Filter.atTop Filter.atTop := ht.2.2

/-- Every switching time `t n` is nonnegative. -/
theorem IsSwitchingSeq.nonneg {t : ℕ → ℝ} (ht : IsSwitchingSeq t) (n : ℕ) : 0 ≤ t n := by
  rw [← ht.zero]
  exact ht.strictMono.monotone (Nat.zero_le n)

/-- Every positive-interaction ("good") interval `(t (2 * n), t (2 * n + 1))` has strictly
positive length. -/
theorem IsSwitchingSeq.good_pos {t : ℕ → ℝ} (ht : IsSwitchingSeq t) (n : ℕ) :
    0 < t (2 * n + 1) - t (2 * n) :=
  sub_pos.mpr (ht.strictMono (by omega))

/-- Every negative-interaction ("bad") interval `[t (2 * n + 1), t (2 * n + 2)]` has strictly
positive length. -/
theorem IsSwitchingSeq.bad_pos {t : ℕ → ℝ} (ht : IsSwitchingSeq t) (n : ℕ) :
    0 < t (2 * n + 2) - t (2 * n + 1) :=
  sub_pos.mpr (ht.strictMono (by omega))

/-- Every nonnegative time `s ≥ 0` belongs to a half-open step `[t n, t (n + 1))` of a switching
sequence. -/
theorem IsSwitchingSeq.exists_mem_Ico_step {t : ℕ → ℝ} (ht : IsSwitchingSeq t) {s : ℝ}
    (hs : 0 ≤ s) : ∃ n : ℕ, s ∈ Set.Ico (t n) (t (n + 1)) := by
  classical
  have hex : ∃ m : ℕ, s < t m := by
    obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp ht.tendsto_atTop (s + 1)).exists
    exact ⟨m, by linarith⟩
  let k := Nat.find hex
  have hk_lt : s < t k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    refine Nat.pos_of_ne_zero fun hk0 ↦ ?_
    rw [hk0, ht.zero] at hk_lt
    linarith
  refine ⟨k - 1, not_lt.mp (Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos)), ?_⟩
  simpa [Nat.sub_add_cancel hk_pos] using hk_lt

/-- Every nonnegative time `s ≥ 0` belongs to an even-indexed two-step cycle
`[t (2 * n), t (2 * n + 2))` of a switching sequence. -/
theorem IsSwitchingSeq.exists_mem_Ico_even {t : ℕ → ℝ} (ht : IsSwitchingSeq t) {s : ℝ}
    (hs : 0 ≤ s) : ∃ n : ℕ, s ∈ Set.Ico (t (2 * n)) (t (2 * n + 2)) := by
  obtain ⟨m, hm⟩ := ht.exists_mem_Ico_step hs
  exact ⟨m / 2, (ht.strictMono.monotone (by omega : 2 * (m / 2) ≤ m)).trans hm.1,
    hm.2.trans_le (ht.strictMono.monotone (by omega : m + 1 ≤ 2 * (m / 2) + 2))⟩

/-- The attractive--repulsive switching weight $\alpha(s) \in \{-1, 1\}$, equal to `-1` on the
repulsive intervals `[t (2 * n + 1), t (2 * n + 2)]` and `1` elsewhere. -/
noncomputable def switchingWeight (t : ℕ → ℝ) (s : ℝ) : ℝ := by
  classical
  exact if ∃ n : ℕ, s ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2)) then -1 else 1

/-- Defining equality for `switchingWeight`. -/
theorem switchingWeight_def (t : ℕ → ℝ) (s : ℝ) :
    switchingWeight t s =
      by
        classical
        exact if ∃ n : ℕ, s ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2)) then -1 else 1 := by
  rfl

/-- At `s = 0`, the switching weight of an admissible switching sequence equals `1`. -/
theorem switchingWeight_zero {t : ℕ → ℝ} (ht : IsSwitchingSeq t) : switchingWeight t 0 = 1 := by
  rw [switchingWeight_def]
  classical
  split_ifs with h
  · rcases h with ⟨n, hn, -⟩
    have hpos : 0 < t (2 * n + 1) := by
      rw [← ht.zero]
      exact ht.strictMono (Nat.zero_lt_succ (2 * n))
    linarith
  · rfl

/-- On every open positive-interaction interval `(t (2 * n), t (2 * n + 1))`, the switching weight
equals `1`. -/
theorem switchingWeight_of_mem_good {t : ℕ → ℝ} (ht : IsSwitchingSeq t) {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ioo (t (2 * n)) (t (2 * n + 1))) : switchingWeight t s = 1 := by
  rw [switchingWeight_def]
  classical
  split_ifs with h
  · rcases h with ⟨m, hm1, hm2⟩
    rcases lt_or_ge m n with hmn | hnm
    · linarith [hs.1, ht.strictMono.monotone (by omega : 2 * m + 2 ≤ 2 * n)]
    · linarith [hs.2, ht.strictMono.monotone (by omega : 2 * n + 1 ≤ 2 * m + 1)]
  · rfl

/-- On every closed negative-interaction interval `[t (2 * n + 1), t (2 * n + 2)]`, the switching
weight equals `-1`. -/
theorem switchingWeight_of_mem_bad {t : ℕ → ℝ} {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2))) : switchingWeight t s = -1 := by
  rw [switchingWeight_def]
  classical
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨n, hs⟩)

/-- The switching weight always has unit absolute value `|switchingWeight t s| = 1`. -/
@[simp, grind =]
theorem abs_switchingWeight (t : ℕ → ℝ) (s : ℝ) : |switchingWeight t s| = 1 := by
  rw [switchingWeight_def]
  classical
  split_ifs <;> simp

end Switching

/-! ### Ensemble maximum norm and ensemble diameter -/

section EnsembleGeometry

private lemma continuousOn_coe_finset_sup {ι : Type*} (F : Finset ι) {f : ι → ℝ → ℝ≥0} {S : Set ℝ}
    (hf : ∀ i ∈ F, ContinuousOn (fun s ↦ ((f i s : ℝ≥0) : ℝ)) S) :
    ContinuousOn (fun s ↦ (((F.sup fun i ↦ f i s) : ℝ≥0) : ℝ)) S := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a B haB ih =>
    have ha : ContinuousOn (fun s ↦ ((f a s : ℝ≥0) : ℝ)) S := hf a (Finset.mem_insert_self a B)
    have hB : ContinuousOn (fun s ↦ (((B.sup fun i ↦ f i s) : ℝ≥0) : ℝ)) S :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun s ↦ ((((insert a B).sup fun i ↦ f i s) : ℝ≥0) : ℝ)) =
        fun s ↦ max ((f a s : ℝ≥0) : ℝ) (((B.sup fun i ↦ f i s) : ℝ≥0) : ℝ) := by
      ext s
      rw [Finset.sup_insert]
      exact NNReal.coe_max (f a s) (B.sup fun i ↦ f i s)
    rw [heq]
    exact ha.sup hB

private lemma le_coe_finset_sup {ι : Type*} (F : Finset ι) (f : ι → ℝ≥0) {i : ι} (hi : i ∈ F) :
    (f i : ℝ) ≤ ((F.sup f : ℝ≥0) : ℝ) :=
  NNReal.coe_le_coe.mpr (Finset.le_sup hi)

private lemma coe_finset_sup_le_iff {ι : Type*} (F : Finset ι) (f : ι → ℝ≥0) {C : ℝ}
    (hC : 0 ≤ C) : ((F.sup f : ℝ≥0) : ℝ) ≤ C ↔ ∀ i ∈ F, (f i : ℝ) ≤ C := by
  let c : ℝ≥0 := ⟨C, hC⟩
  have hC_eq : C = (c : ℝ) := by rfl
  rw [hC_eq, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact ⟨fun h i hi ↦ NNReal.coe_le_coe.mpr (h i hi),
    fun h i hi ↦ NNReal.coe_le_coe.mp (h i hi)⟩

variable {N d : ℕ}

/-- Maximum Euclidean norm $\max_{i} \|x_i(s)\|$ of an $N$-agent ensemble at time `s` (taking the
value `0` when `N = 0`). -/
noncomputable def ensembleMaxNorm (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  ((Finset.univ.sup fun i : Fin N ↦ ‖x i s‖₊) : ℝ≥0)

/-- Defining equality for `ensembleMaxNorm`. -/
theorem ensembleMaxNorm_def (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ensembleMaxNorm x s = ((Finset.univ.sup fun i : Fin N ↦ ‖x i s‖₊) : ℝ≥0) := by rfl

/-- Nonnegativity of `ensembleMaxNorm`. -/
@[simp]
theorem ensembleMaxNorm_nonneg (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    0 ≤ ensembleMaxNorm x s :=
  NNReal.coe_nonneg _

/-- Each agent's state norm is bounded above by `ensembleMaxNorm`. -/
theorem norm_le_ensembleMaxNorm (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (s : ℝ) :
    ‖x i s‖ ≤ ensembleMaxNorm x s := by
  rw [ensembleMaxNorm_def, ← coe_nnNorm]
  exact le_coe_finset_sup Finset.univ (fun j : Fin N ↦ ‖x j s‖₊) (Finset.mem_univ i)

/-- Upper-bound characterization of `ensembleMaxNorm` against a nonnegative threshold `C`. -/
@[simp]
theorem ensembleMaxNorm_le_iff {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {s C : ℝ}
    (hC : 0 ≤ C) : ensembleMaxNorm x s ≤ C ↔ ∀ i : Fin N, ‖x i s‖ ≤ C := by
  rw [ensembleMaxNorm_def, coe_finset_sup_le_iff Finset.univ _ hC]
  simp only [Finset.mem_univ, forall_true_left, coe_nnNorm]

/-- When `1 ≤ N`, some agent attains `ensembleMaxNorm x s`. -/
theorem exists_norm_eq_ensembleMaxNorm (hN : 1 ≤ N)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ∃ i : Fin N, ‖x i s‖ = ensembleMaxNorm x s := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin N ↦ ‖x j s‖₊)
  exact ⟨i, by rw [ensembleMaxNorm_def, hi, coe_nnNorm]⟩

/-- Continuity of `ensembleMaxNorm x` on any set `S` on which every trajectory `x i` is
continuous. -/
theorem continuousOn_ensembleMaxNorm {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {S : Set ℝ} (hx : ∀ i : Fin N, ContinuousOn (x i) S) :
    ContinuousOn (ensembleMaxNorm x) S :=
  continuousOn_coe_finset_sup (f := fun i s ↦ ‖x i s‖₊) Finset.univ fun i _ ↦ by
    simpa only [coe_nnNorm] using (hx i).norm

/-- Pairwise Euclidean diameter $\max_{i, j} \|x_i(s) - x_j(s)\|$ of an $N$-agent ensemble at
time `s` (taking the value `0` when `N = 0`). -/
noncomputable def ensembleDiam (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  (((Finset.univ ×ˢ Finset.univ).sup fun p : Fin N × Fin N ↦ ‖x p.1 s - x p.2 s‖₊) : ℝ≥0)

/-- Defining equality for `ensembleDiam`. -/
theorem ensembleDiam_def (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ensembleDiam x s =
      (((Finset.univ ×ˢ Finset.univ).sup fun p : Fin N × Fin N ↦ ‖x p.1 s - x p.2 s‖₊) : ℝ≥0) := by
  rfl

/-- Nonnegativity of `ensembleDiam`. -/
@[simp]
theorem ensembleDiam_nonneg (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    0 ≤ ensembleDiam x s :=
  NNReal.coe_nonneg _

/-- Upper-bound characterization of `ensembleDiam` against a nonnegative threshold `C`. -/
@[simp]
theorem ensembleDiam_le_iff {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {s C : ℝ}
    (hC : 0 ≤ C) : ensembleDiam x s ≤ C ↔ ∀ i j : Fin N, ‖x i s - x j s‖ ≤ C := by
  rw [ensembleDiam_def, coe_finset_sup_le_iff (Finset.univ ×ˢ Finset.univ) _ hC]
  refine ⟨fun h i j ↦ ?_, fun h p _ ↦ ?_⟩
  · simpa only [coe_nnNorm] using
      h (i, j) (Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩)
  · simpa only [coe_nnNorm] using h p.1 p.2

/-- Every pairwise distance `‖x i s - x j s‖` is bounded above by `ensembleDiam x s`. -/
theorem norm_sub_le_ensembleDiam (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) (s : ℝ) : ‖x i s - x j s‖ ≤ ensembleDiam x s :=
  ((ensembleDiam_le_iff (ensembleDiam_nonneg x s)).mp le_rfl) i j

/-- When `1 ≤ N`, some pair of agents `(i, j)` attains `ensembleDiam x s`. -/
theorem exists_norm_sub_eq_ensembleDiam (hN : 1 ≤ N)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ∃ i j : Fin N, ‖x i s - x j s‖ = ensembleDiam x s := by
  have i₀ : Fin N := ⟨0, hN⟩
  have hne : (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(i₀, i₀), Finset.mem_product.mpr ⟨Finset.mem_univ i₀, Finset.mem_univ i₀⟩⟩
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_eq_sup (Finset.univ ×ˢ Finset.univ) hne
    (fun p : Fin N × Fin N ↦ ‖x p.1 s - x p.2 s‖₊)
  exact ⟨i, j, by rw [ensembleDiam_def, hij, coe_nnNorm]⟩

/-- Continuity of `ensembleDiam x` on any set `S` on which every trajectory `x i` is
continuous. -/
theorem continuousOn_ensembleDiam {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {S : Set ℝ} (hx : ∀ i : Fin N, ContinuousOn (x i) S) :
    ContinuousOn (ensembleDiam x) S :=
  continuousOn_coe_finset_sup (f := fun (p : Fin N × Fin N) s ↦ ‖x p.1 s - x p.2 s‖₊)
    (Finset.univ ×ˢ Finset.univ) fun p _ ↦ by
      have hsub : ContinuousOn (fun s ↦ x p.1 s - x p.2 s) S := (hx p.1).sub (hx p.2)
      simpa only [coe_nnNorm] using hsub.norm

/-- Triangle-inequality bound `ensembleDiam x s ≤ 2 * ensembleMaxNorm x s`. -/
theorem ensembleDiam_le_two_mul_ensembleMaxNorm
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    ensembleDiam x s ≤ 2 * ensembleMaxNorm x s := by
  rw [ensembleDiam_le_iff (mul_nonneg zero_le_two (ensembleMaxNorm_nonneg x s))]
  intro i j
  calc ‖x i s - x j s‖
    _ ≤ ‖x i s‖ + ‖x j s‖ := norm_sub_le _ _
    _ ≤ ensembleMaxNorm x s + ensembleMaxNorm x s :=
        add_le_add (norm_le_ensembleMaxNorm x i s) (norm_le_ensembleMaxNorm x j s)
    _ = 2 * ensembleMaxNorm x s := by ring

end EnsembleGeometry

/-! ### General Hegselmann--Krause model and Carathéodory integral equivalence -/

section GeneralHK

variable {N d : ℕ}

/-- Communication rate $a_{ij}(s) = \frac{1}{N - 1} \psi(x_i(s), x_j(s))$ in the general
Hegselmann--Krause model. -/
noncomputable def hkRate (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (s : ℝ) : ℝ :=
  (1 / ((N : ℝ) - 1)) * ψ (x i s, x j s)

/-- Defining equality for `hkRate`. -/
theorem hkRate_def (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (s : ℝ) :
    hkRate ψ x i j s = (1 / ((N : ℝ) - 1)) * ψ (x i s, x j s) := by rfl

/-- Pointwise evaluation of `hkRate`. -/
@[simp, grind =]
theorem hkRate_apply (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (s : ℝ) :
    hkRate ψ x i j s = (1 / ((N : ℝ) - 1)) * ψ (x i s, x j s) := by rfl

/-- Right-hand side $\sum_{j \ne i} \alpha(s) a_{ij}(s) (x_j(s) - x_i(s))$ of the attractive--
repulsive Hegselmann--Krause system for agent `i` at time `s`. -/
noncomputable def hkRHS (t : ℕ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.univ.erase i, (switchingWeight t s * hkRate ψ x i j s) • (x j s - x i s)

/-- Defining equality for `hkRHS`. -/
theorem hkRHS_def (t : ℕ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (s : ℝ) :
    hkRHS t ψ x i s =
      ∑ j ∈ Finset.univ.erase i, (switchingWeight t s * hkRate ψ x i j s) • (x j s - x i s) := by
  rfl

/-- Pointwise evaluation of `hkRHS`. -/
@[simp, grind =]
theorem hkRHS_apply (t : ℕ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (s : ℝ) :
    hkRHS t ψ x i s =
      ∑ j ∈ Finset.univ.erase i, (switchingWeight t s * hkRate ψ x i j s) • (x j s - x i s) := by
  rfl

/-- Solution predicate for the attractive--repulsive Hegselmann--Krause system: each trajectory
`x i` is continuous on `[0, ∞)`, satisfies `x i 0 = x₀ i`, and has derivative `hkRHS t ψ x i s`
on every open switching interval `(t n, t (n + 1))`. -/
def IsHKSolution (t : ℕ → ℝ) (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) ∧ x i 0 = x₀ i ∧
    ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt (x i) (hkRHS t ψ x i s) s

/-- Defining equality for `IsHKSolution`. -/
theorem isHKSolution_def (t : ℕ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsHKSolution t ψ x₀ x =
      (∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) ∧ x i 0 = x₀ i ∧
        ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt (x i) (hkRHS t ψ x i s) s) := by rfl

/-- Equivalence characterization of `IsHKSolution`. -/
@[simp, grind =]
theorem isHKSolution_iff {t : ℕ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsHKSolution t ψ x₀ x ↔
      ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) ∧ x i 0 = x₀ i ∧
        ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt (x i) (hkRHS t ψ x i s) s := by
  rfl

private noncomputable def hkStepRHS (n : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.univ.erase i, (((-1 : ℝ) ^ n) * hkRate ψ x i j s) • (x j s - x i s)

private lemma switchingWeight_eq_neg_one_pow_of_mem_Ioo {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {n : ℕ} {s : ℝ} (hs : s ∈ Set.Ioo (t n) (t (n + 1))) :
    switchingWeight t s = (-1 : ℝ) ^ n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [pow_mul, neg_one_sq, one_pow]
    exact switchingWeight_of_mem_good ht hs
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    exact switchingWeight_of_mem_bad ⟨hs.1.le, hs.2.le⟩

private lemma hkRHS_eq_hkStepRHS_of_mem_Ioo {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {i : Fin N} {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ioo (t n) (t (n + 1))) :
    hkRHS t ψ x i s = hkStepRHS n ψ x i s := by
  simp only [hkRHS_def, hkStepRHS, switchingWeight_eq_neg_one_pow_of_mem_Ioo ht hs]

private lemma continuousOn_sum_finset {ι E : Type*} [NormedAddCommGroup E] (F : Finset ι)
    {g : ι → ℝ → E} {S : Set ℝ} (hg : ∀ j ∈ F, ContinuousOn (g j) S) :
    ContinuousOn (fun s ↦ ∑ j ∈ F, g j s) S := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a B haB ih =>
    have h1 := hg a (Finset.mem_insert_self a B)
    have h2 := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr fun s _ ↦ Finset.sum_insert haB

private lemma continuousOn_hkStepRHS (n : ℕ)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ j : Fin N, ContinuousOn (x j) (Set.Ici 0))
    (i : Fin N) : ContinuousOn (hkStepRHS n ψ x i) (Set.Ici 0) := by
  refine continuousOn_sum_finset (Finset.univ.erase i) fun j _ ↦ ?_
  have hrate : ContinuousOn (hkRate ψ x i j) (Set.Ici 0) :=
    continuousOn_const.mul (hψ_cont.comp_continuousOn ((hx i).prodMk (hx j)))
  exact (continuousOn_const.mul hrate).smul ((hx j).sub (hx i))

private lemma hkRHS_ae_eq_hkStepRHS_uIoc {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (i : Fin N) {n : ℕ} {a b : ℝ}
    (ha : t n ≤ a) (hab : a ≤ b) (hb : b ≤ t (n + 1)) :
    ∀ᵐ u ∂volume, u ∈ Set.uIoc a b → hkRHS t ψ x i u = hkStepRHS n ψ x i u := by
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ b := by simp [ae_iff]
  filter_upwards [hne] with u hub hu
  rw [Set.uIoc_of_le hab] at hu
  exact hkRHS_eq_hkStepRHS_of_mem_Ioo ht ⟨ha.trans_lt hu.1, (hu.2.lt_of_ne hub).trans_le hb⟩

private lemma intervalIntegrable_hkRHS_subinterval {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ j : Fin N, ContinuousOn (x j) (Set.Ici 0))
    (i : Fin N) {n : ℕ} {a b : ℝ} (ha : t n ≤ a) (hab : a ≤ b) (hb : b ≤ t (n + 1)) :
    IntervalIntegrable (hkRHS t ψ x i) volume a b := by
  have hsub : Set.uIcc a b ⊆ Set.Ici 0 := by
    rw [Set.uIcc_of_le hab]
    exact fun u hu ↦ (ht.nonneg n).trans (ha.trans hu.1)
  have hstep : IntervalIntegrable (hkStepRHS n ψ x i) volume a b :=
    ((continuousOn_hkStepRHS n hψ_cont hx i).mono hsub).intervalIntegrable
  refine hstep.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hkRHS_ae_eq_hkStepRHS_uIoc ht i ha hab hb] with u hu hmem
  exact (hu hmem).symm

private lemma intervalIntegrable_hkRHS_zero_to_step {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hx : ∀ j : Fin N, ContinuousOn (x j) (Set.Ici 0))
    (i : Fin N) : ∀ n : ℕ, IntervalIntegrable (hkRHS t ψ x i) volume 0 (t n)
  | 0 => by simp [ht.zero]
  | n + 1 =>
    (intervalIntegrable_hkRHS_zero_to_step ht hψ_cont hx i n).trans
      (intervalIntegrable_hkRHS_subinterval ht hψ_cont hx i le_rfl
        (ht.strictMono (Nat.lt_succ_self n)).le le_rfl)

/-- **Carathéodory integral characterization of `IsHKSolution`**: for a switching sequence `t`
and continuous influence function `ψ`, `x` is a solution to the attractive--repulsive
Hegselmann--Krause system with initial data `x₀` if and only if each `x i` is continuous on
`[0, ∞)` and satisfies the Volterra integral equation
$x_i(s) = x_{i,0} + \int_0^s \mathrm{hkRHS}(t, \psi, x, i, u)\,du$ for all $s \ge 0$. -/
theorem isHKSolution_iff_integral {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsHKSolution t ψ x₀ x ↔
      ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) ∧
        ∀ s ≥ 0, x i s = x₀ i + ∫ u in (0 : ℝ)..s, hkRHS t ψ x i u := by
  constructor
  · intro hsol i
    have hx_all : ∀ j : Fin N, ContinuousOn (x j) (Set.Ici 0) := fun j ↦ (hsol j).1
    obtain ⟨hxi_cont, hxi_zero, hxi_deriv⟩ := hsol i
    refine ⟨hxi_cont, ?_⟩
    have hpiece : ∀ (n : ℕ) {a b : ℝ}, t n ≤ a → a ≤ b → b ≤ t (n + 1) →
        ∫ u in a..b, hkRHS t ψ x i u = x i b - x i a := by
      intro n a b ha hab hb
      have hsub_uIcc : Set.uIcc a b ⊆ Set.Ici 0 := by
        rw [Set.uIcc_of_le hab]
        exact fun u hu ↦ (ht.nonneg n).trans (ha.trans hu.1)
      have hstep_int : IntervalIntegrable (hkStepRHS n ψ x i) volume a b :=
        ((continuousOn_hkStepRHS n hψ_cont hx_all i).mono hsub_uIcc).intervalIntegrable
      rw [intervalIntegral.integral_congr_ae (hkRHS_ae_eq_hkStepRHS_uIoc ht i ha hab hb)]
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (hxi_cont.mono hsub_uIcc) (fun u hu ↦ ?_) hstep_int
      rw [min_eq_left hab, max_eq_right hab] at hu
      have hu_Ioo : u ∈ Set.Ioo (t n) (t (n + 1)) := ⟨ha.trans_lt hu.1, hu.2.trans_le hb⟩
      rw [← hkRHS_eq_hkStepRHS_of_mem_Ioo ht hu_Ioo]
      exact (hxi_deriv n u hu_Ioo).hasDerivWithinAt
    have hgrid : ∀ n : ℕ, ∫ u in (0 : ℝ)..(t n), hkRHS t ψ x i u = x i (t n) - x₀ i := by
      intro n
      induction n with
      | zero => simp [ht.zero, hxi_zero]
      | succ n ih =>
        have h1 := intervalIntegrable_hkRHS_zero_to_step ht hψ_cont hx_all i n
        have h2 := intervalIntegrable_hkRHS_subinterval ht hψ_cont hx_all i le_rfl
          (ht.strictMono (Nat.lt_succ_self n)).le le_rfl
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ih,
          hpiece n le_rfl (ht.strictMono (Nat.lt_succ_self n)).le le_rfl]
        abel
    intro s hs
    obtain ⟨n, htn_le, hs_lt⟩ := ht.exists_mem_Ico_step hs
    have h1 := intervalIntegrable_hkRHS_zero_to_step ht hψ_cont hx_all i n
    have h2 := intervalIntegrable_hkRHS_subinterval ht hψ_cont hx_all i le_rfl htn_le hs_lt.le
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hgrid n,
      hpiece n le_rfl htn_le hs_lt.le]
    abel
  · intro hint
    have hx_all : ∀ j : Fin N, ContinuousOn (x j) (Set.Ici 0) := fun j ↦ (hint j).1
    intro i
    obtain ⟨hxi_cont, hxi_eq⟩ := hint i
    refine ⟨hxi_cont, by simpa using hxi_eq 0 le_rfl, ?_⟩
    intro n s hs
    have hstep_cont : ContinuousOn (hkStepRHS n ψ x i) (Set.Ici 0) :=
      continuousOn_hkStepRHS n hψ_cont hx_all i
    have hs_pos : 0 < s := (ht.nonneg n).trans_lt hs.1
    have htn_nonneg : 0 ≤ t n := ht.nonneg n
    have hsub_ts : Set.uIcc (t n) s ⊆ Set.Ici 0 := by
      rw [Set.uIcc_of_le hs.1.le]
      exact fun u hu ↦ htn_nonneg.trans hu.1
    have hstep_int : IntervalIntegrable (hkStepRHS n ψ x i) volume (t n) s :=
      (hstep_cont.mono hsub_ts).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (hkStepRHS n ψ x i) (𝓝 s) volume :=
      (hstep_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs_pos
    have hcont_at : ContinuousAt (hkStepRHS n ψ x i) s :=
      hstep_cont.continuousAt (Ici_mem_nhds hs_pos)
    have hftc : HasDerivAt (fun r ↦ ∫ u in (t n)..r, hkStepRHS n ψ x i u)
        (hkStepRHS n ψ x i s) s :=
      intervalIntegral.integral_hasDerivAt_right hstep_int hmeas hcont_at
    let c : EuclideanSpace ℝ (Fin d) := x₀ i + ∫ u in (0 : ℝ)..(t n), hkRHS t ψ x i u
    have hderiv_c : HasDerivAt (fun r ↦ c + ∫ u in (t n)..r, hkStepRHS n ψ x i u)
        (hkRHS t ψ x i s) s := by
      rw [hkRHS_eq_hkStepRHS_of_mem_Ioo ht hs]
      exact hftc.const_add c
    refine hderiv_c.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    have h1 := intervalIntegrable_hkRHS_zero_to_step ht hψ_cont hx_all i n
    have h2 := intervalIntegrable_hkRHS_subinterval ht hψ_cont hx_all i le_rfl hr.1.le hr.2.le
    have hcongr : ∫ u in (t n)..r, hkRHS t ψ x i u = ∫ u in (t n)..r, hkStepRHS n ψ x i u :=
      intervalIntegral.integral_congr_ae (hkRHS_ae_eq_hkStepRHS_uIoc ht i le_rfl hr.1.le hr.2.le)
    rw [hxi_eq r (htn_nonneg.trans hr.1.le),
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2, hcongr, add_assoc]

/-- An ensemble trajectory `x` **converges to consensus** if its diameter tends to `0` as
`s → +∞`. -/
def ConvergesToConsensus (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Filter.Tendsto (ensembleDiam x) Filter.atTop (nhds 0)

/-- Defining equality for `ConvergesToConsensus`. -/
theorem convergesToConsensus_def (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    ConvergesToConsensus x = Filter.Tendsto (ensembleDiam x) Filter.atTop (nhds 0) := by rfl

/-- Equivalence characterization of `ConvergesToConsensus`. -/
@[simp, grind =]
theorem convergesToConsensus_iff {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} :
    ConvergesToConsensus x ↔ Filter.Tendsto (ensembleDiam x) Filter.atTop (nhds 0) := by rfl

end GeneralHK

/-! ### Model constants, distance-HK specialization, and Cucker--Smale flocking -/

section ConstantsAndModels

variable {N d : ℕ}

/-- Maximum ensemble norm $M_n^0 := \max_i \|x_i(t_n)\|$ evaluated at the $n$-th switching time. -/
noncomputable def hkStepMaxNorm (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  ensembleMaxNorm x (t n)

/-- Defining equality for `hkStepMaxNorm`. -/
theorem hkStepMaxNorm_def (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (n : ℕ) :
    hkStepMaxNorm x t n = ensembleMaxNorm x (t n) := by rfl

/-- Pointwise evaluation of `hkStepMaxNorm`. -/
@[simp, grind =]
theorem hkStepMaxNorm_apply (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (n : ℕ) :
    hkStepMaxNorm x t n = ensembleMaxNorm x (t n) := by rfl

/-- Repulsive-interval diameter amplification factor
$\frac{e^{K (t_{2p+2} - t_{2p+1})}}{2 - e^{K (t_{2p+2} - t_{2p+1})}}$. -/
noncomputable def badGrowthFactor (K : ℝ) (t : ℕ → ℝ) (p : ℕ) : ℝ :=
  Real.exp (K * (t (2 * p + 2) - t (2 * p + 1))) /
    (2 - Real.exp (K * (t (2 * p + 2) - t (2 * p + 1))))

/-- Defining equality for `badGrowthFactor`. -/
theorem badGrowthFactor_def (K : ℝ) (t : ℕ → ℝ) (p : ℕ) :
    badGrowthFactor K t p =
      Real.exp (K * (t (2 * p + 2) - t (2 * p + 1))) /
        (2 - Real.exp (K * (t (2 * p + 2) - t (2 * p + 1)))) := by rfl

/-- When $K > 0$ and $t_{2p+2} - t_{2p+1} < (\ln 2) / K$ for a switching sequence `t`, the
repulsive amplification factor `badGrowthFactor K t p` strictly exceeds `1`. -/
theorem one_lt_badGrowthFactor {K : ℝ} (hK : 0 < K) {t : ℕ → ℝ} (ht : IsSwitchingSeq t) {p : ℕ}
    (htp : t (2 * p + 2) - t (2 * p + 1) < Real.log 2 / K) :
    1 < badGrowthFactor K t p := by
  rw [badGrowthFactor_def]
  have hprod_pos : 0 < K * (t (2 * p + 2) - t (2 * p + 1)) := mul_pos hK (ht.bad_pos p)
  have hprod_lt : K * (t (2 * p + 2) - t (2 * p + 1)) < Real.log 2 := (lt_div_iff₀' hK).mp htp
  have hexp_gt : 1 < Real.exp (K * (t (2 * p + 2) - t (2 * p + 1))) :=
    Real.one_lt_exp_iff.mpr hprod_pos
  have hexp_lt : Real.exp (K * (t (2 * p + 2) - t (2 * p + 1))) < 2 := by
    simpa [Real.exp_log zero_lt_two] using Real.exp_lt_exp.mpr hprod_lt
  exact (one_lt_div (by linarith)).mpr (by linarith)

/-- Strict positivity of `badGrowthFactor K t p` when $K > 0$ and
$t_{2p+2} - t_{2p+1} < (\ln 2) / K$. -/
theorem badGrowthFactor_pos {K : ℝ} (hK : 0 < K) {t : ℕ → ℝ} (ht : IsSwitchingSeq t) {p : ℕ}
    (htp : t (2 * p + 2) - t (2 * p + 1) < Real.log 2 / K) :
    0 < badGrowthFactor K t p :=
  zero_lt_one.trans (one_lt_badGrowthFactor hK ht htp)

/-- Uniform trajectory norm bound
$M^0 := e^{K \sum_{p=0}^\infty (t_{2p+2} - t_{2p+1})} \max_i \|x_{i,0}\|$ for the general
Hegselmann--Krause model. -/
noncomputable def hkRadiusBound (K : ℝ) (t : ℕ → ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (K * ∑' p : ℕ, (t (2 * p + 2) - t (2 * p + 1))) *
    ((Finset.univ.sup fun i : Fin N ↦ ‖x₀ i‖₊) : ℝ≥0)

/-- Defining equality for `hkRadiusBound`. -/
theorem hkRadiusBound_def (K : ℝ) (t : ℕ → ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    hkRadiusBound K t x₀ =
      Real.exp (K * ∑' p : ℕ, (t (2 * p + 2) - t (2 * p + 1))) *
        ((Finset.univ.sup fun i : Fin N ↦ ‖x₀ i‖₊) : ℝ≥0) := by rfl

/-- Nonnegativity of `hkRadiusBound`. -/
@[simp]
theorem hkRadiusBound_nonneg (K : ℝ) (t : ℕ → ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ hkRadiusBound K t x₀ :=
  mul_nonneg (Real.exp_pos _).le (NNReal.coe_nonneg _)

/-- Minimum value $\psi_0 := \inf_{\|y\|, \|z\| \le M_0} \psi(y, z)$ of the general influence
function on the product of closed balls of radius `M₀`. -/
noncomputable def hkPsiMin
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (M₀ : ℝ) : ℝ :=
  sInf (ψ '' {p | ‖p.1‖ ≤ M₀ ∧ ‖p.2‖ ≤ M₀})

/-- Defining equality for `hkPsiMin`. -/
theorem hkPsiMin_def
    (ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (M₀ : ℝ) :
    hkPsiMin ψ M₀ = sInf (ψ '' {p | ‖p.1‖ ≤ M₀ ∧ ‖p.2‖ ≤ M₀}) := by rfl

private lemma isCompact_hkBallProd (M₀ : ℝ) :
    IsCompact {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ‖p.1‖ ≤ M₀ ∧ ‖p.2‖ ≤ M₀} := by
  have heq : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ‖p.1‖ ≤ M₀ ∧ ‖p.2‖ ≤ M₀} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M₀ ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M₀ := by
    ext p
    simp
  rw [heq]
  exact (isCompact_closedBall 0 M₀).prod (isCompact_closedBall 0 M₀)

/-- Strict positivity of `hkPsiMin ψ M₀` for a continuous positive function `ψ` and
`0 ≤ M₀`. -/
theorem hkPsiMin_pos {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {M₀ : ℝ} (hM : 0 ≤ M₀) (hpos : ∀ p, 0 < ψ p) (hcont : Continuous ψ) :
    0 < hkPsiMin ψ M₀ := by
  have hne : ({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ‖p.1‖ ≤ M₀ ∧ ‖p.2‖ ≤ M₀}).Nonempty := ⟨(0, 0), by simp [hM]⟩
  obtain ⟨p, -, hp⟩ := ((isCompact_hkBallProd M₀).image hcont).sInf_mem (hne.image ψ)
  rw [hkPsiMin_def, ← hp]
  exact hpos p

/-- Lower-bound property `hkPsiMin ψ M₀ ≤ ψ (y, z)` whenever `‖y‖ ≤ M₀` and `‖z‖ ≤ M₀` for a
continuous influence function `ψ`. -/
theorem hkPsiMin_le {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {M₀ : ℝ} {y z : EuclideanSpace ℝ (Fin d)} (hcont : Continuous ψ)
    (hy : ‖y‖ ≤ M₀) (hz : ‖z‖ ≤ M₀) :
    hkPsiMin ψ M₀ ≤ ψ (y, z) :=
  csInf_le ((isCompact_hkBallProd M₀).image hcont).bddBelow ⟨(y, z), ⟨hy, hz⟩, rfl⟩

/-- The compact-ball minimum `hkPsiMin ψ M₀` does not exceed `influenceSupNorm ψ`. -/
theorem hkPsiMin_le_influenceSupNorm
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {M₀ : ℝ}
    (hM : 0 ≤ M₀) (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    (hcont : Continuous ψ) :
    hkPsiMin ψ M₀ ≤ influenceSupNorm ψ := by
  have hne : ({p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ‖p.1‖ ≤ M₀ ∧ ‖p.2‖ ≤ M₀}).Nonempty := ⟨(0, 0), by simp [hM]⟩
  obtain ⟨p, -, hp⟩ := ((isCompact_hkBallProd M₀).image hcont).sInf_mem (hne.image ψ)
  rw [hkPsiMin_def, ← hp, ← abs_of_pos (hpos p)]
  exact abs_le_influenceSupNorm hbdd p

/-- Good-interval diameter contraction factor
$C_{2n} := \max\{1 - e^{-K(t_{2n+1}-t_{2n})},\;
1 - \frac{\psi_0}{K}(1 - e^{-K(t_{2n+1}-t_{2n})})\}$. -/
noncomputable def hkContractionFactor (K ψ₀ : ℝ) (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  max (1 - Real.exp (-K * (t (2 * n + 1) - t (2 * n))))
    (1 - (ψ₀ / K) * (1 - Real.exp (-K * (t (2 * n + 1) - t (2 * n)))))

/-- Defining equality for `hkContractionFactor`. -/
theorem hkContractionFactor_def (K ψ₀ : ℝ) (t : ℕ → ℝ) (n : ℕ) :
    hkContractionFactor K ψ₀ t n =
      max (1 - Real.exp (-K * (t (2 * n + 1) - t (2 * n))))
        (1 - (ψ₀ / K) * (1 - Real.exp (-K * (t (2 * n + 1) - t (2 * n))))) := by rfl

/-- Strict positivity `0 < hkContractionFactor K ψ₀ t n` when `0 < ψ₀ ≤ K` and the good interval
has positive length. -/
theorem hkContractionFactor_pos {K ψ₀ : ℝ} {t : ℕ → ℝ} {n : ℕ}
    (hψ₀ : 0 < ψ₀) (hψK : ψ₀ ≤ K) (hstep : 0 < t (2 * n + 1) - t (2 * n)) :
    0 < hkContractionFactor K ψ₀ t n := by
  have hK : 0 < K := hψ₀.trans_le hψK
  have hexp : Real.exp (-K * (t (2 * n + 1) - t (2 * n))) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [hkContractionFactor_def]
  exact lt_max_of_lt_left (sub_pos.mpr hexp)

/-- Strict contraction bound `hkContractionFactor K ψ₀ t n < 1` when `0 < ψ₀ ≤ K` and the good
interval has positive length. -/
theorem hkContractionFactor_lt_one {K ψ₀ : ℝ} {t : ℕ → ℝ} {n : ℕ}
    (hψ₀ : 0 < ψ₀) (hψK : ψ₀ ≤ K) (hstep : 0 < t (2 * n + 1) - t (2 * n)) :
    hkContractionFactor K ψ₀ t n < 1 := by
  have hK : 0 < K := hψ₀.trans_le hψK
  have hexp_pos : 0 < Real.exp (-K * (t (2 * n + 1) - t (2 * n))) := Real.exp_pos _
  have hexp_lt : Real.exp (-K * (t (2 * n + 1) - t (2 * n))) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hterm_pos : 0 < (ψ₀ / K) * (1 - Real.exp (-K * (t (2 * n + 1) - t (2 * n)))) :=
    mul_pos (div_pos hψ₀ hK) (sub_pos.mpr hexp_lt)
  rw [hkContractionFactor_def]
  exact max_lt (by linarith) (by linarith)

/-- Distance-dependent communication rate
$a_{ij}(s) = \frac{1}{N - 1} \tilde\psi(\|x_i(s) - x_j(s)\|)$. -/
noncomputable def distRate (ψ : ℝ → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (s : ℝ) : ℝ :=
  (1 / ((N : ℝ) - 1)) * ψ ‖x i s - x j s‖

/-- Defining equality for `distRate`. -/
theorem distRate_def (ψ : ℝ → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (s : ℝ) :
    distRate ψ x i j s = (1 / ((N : ℝ) - 1)) * ψ ‖x i s - x j s‖ := by rfl

/-- Pointwise evaluation of `distRate`. -/
@[simp, grind =]
theorem distRate_apply (ψ : ℝ → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (s : ℝ) :
    distRate ψ x i j s = (1 / ((N : ℝ) - 1)) * ψ ‖x i s - x j s‖ := by rfl

/-- Right-hand side of the distance-based attractive--repulsive Hegselmann--Krause model. -/
noncomputable def distHKRHS (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.univ.erase i, (switchingWeight t s * distRate ψ x i j s) • (x j s - x i s)

/-- Defining equality for `distHKRHS`. -/
theorem distHKRHS_def (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (s : ℝ) :
    distHKRHS t ψ x i s =
      ∑ j ∈ Finset.univ.erase i, (switchingWeight t s * distRate ψ x i j s) • (x j s - x i s) := by
  rfl

/-- Pointwise evaluation of `distHKRHS`. -/
@[simp, grind =]
theorem distHKRHS_apply (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (s : ℝ) :
    distHKRHS t ψ x i s =
      ∑ j ∈ Finset.univ.erase i, (switchingWeight t s * distRate ψ x i j s) • (x j s - x i s) := by
  rfl

/-- Solution predicate for the distance-based Hegselmann--Krause system. -/
def IsDistHKSolution (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) ∧ x i 0 = x₀ i ∧
    ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt (x i) (distHKRHS t ψ x i s) s

/-- Defining equality for `IsDistHKSolution`. -/
theorem isDistHKSolution_def (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDistHKSolution t ψ x₀ x =
      (∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) ∧ x i 0 = x₀ i ∧
        ∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt (x i) (distHKRHS t ψ x i s) s) := by
  rfl

/-- A distance-HK solution is equivalently a general HK solution for the radial influence kernel
`p ↦ ψ ‖p.1 - p.2‖`. -/
@[simp, grind =]
theorem isDistHKSolution_iff_isHKSolution {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsDistHKSolution t ψ x₀ x ↔ IsHKSolution t (fun p ↦ ψ ‖p.1 - p.2‖) x₀ x := by rfl

/-- Uniform diameter upper bound
$\tilde M^0 := \exp\left(\sum_{p=0}^\infty \ln(\mathrm{badGrowthFactor}(K, t, p))\right) d(0)$ for
distance-HK and Cucker--Smale velocity diameters. -/
noncomputable def distDiamBound (K : ℝ) (t : ℕ → ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (∑' p : ℕ, Real.log (badGrowthFactor K t p)) *
    (((Finset.univ ×ˢ Finset.univ).sup fun p : Fin N × Fin N ↦ ‖x₀ p.1 - x₀ p.2‖₊) : ℝ≥0)

/-- Defining equality for `distDiamBound`. -/
theorem distDiamBound_def (K : ℝ) (t : ℕ → ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    distDiamBound K t x₀ =
      Real.exp (∑' p : ℕ, Real.log (badGrowthFactor K t p)) *
        (((Finset.univ ×ˢ Finset.univ).sup fun p : Fin N × Fin N ↦ ‖x₀ p.1 - x₀ p.2‖₊) : ℝ≥0) := by
  rfl

/-- Nonnegativity of `distDiamBound`. -/
@[simp]
theorem distDiamBound_nonneg (K : ℝ) (t : ℕ → ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ distDiamBound K t x₀ :=
  mul_nonneg (Real.exp_pos _).le (NNReal.coe_nonneg _)

/-- Minimum value $\tilde\psi_0 := \inf_{|y| \le M} \psi(y)$ of a scalar distance-influence
function on `[-M, M]`. -/
noncomputable def distPsiMin (ψ : ℝ → ℝ) (M : ℝ) : ℝ :=
  sInf (ψ '' {y : ℝ | |y| ≤ M})

/-- Defining equality for `distPsiMin`. -/
theorem distPsiMin_def (ψ : ℝ → ℝ) (M : ℝ) : distPsiMin ψ M = sInf (ψ '' {y : ℝ | |y| ≤ M}) := by
  rfl

private lemma abs_le_eq_Icc (M : ℝ) : {y : ℝ | |y| ≤ M} = Set.Icc (-M) M :=
  Set.ext fun y ↦ abs_le (a := y) (b := M)

/-- Strict positivity of `distPsiMin ψ M` for a continuous positive function `ψ` and
`0 ≤ M`. -/
theorem distPsiMin_pos {ψ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hpos : ∀ y, 0 < ψ y)
    (hcont : Continuous ψ) : 0 < distPsiMin ψ M := by
  have hne : ({y : ℝ | |y| ≤ M}).Nonempty := ⟨0, by simp [hM]⟩
  have hcomp : IsCompact {y : ℝ | |y| ≤ M} := by rw [abs_le_eq_Icc]; exact isCompact_Icc
  obtain ⟨y, -, hy⟩ := (hcomp.image hcont).sInf_mem (hne.image ψ)
  rw [distPsiMin_def, ← hy]
  exact hpos y

/-- Lower-bound property `distPsiMin ψ M ≤ ψ y` whenever `|y| ≤ M` for continuous `ψ`. -/
theorem distPsiMin_le {ψ : ℝ → ℝ} {M y : ℝ} (hcont : Continuous ψ) (hy : |y| ≤ M) :
    distPsiMin ψ M ≤ ψ y := by
  have hcomp : IsCompact {z : ℝ | |z| ≤ M} := by rw [abs_le_eq_Icc]; exact isCompact_Icc
  exact csInf_le (hcomp.image hcont).bddBelow ⟨y, hy, rfl⟩

/-- The interval minimum `distPsiMin ψ M` does not exceed `influenceSupNorm ψ`. -/
theorem distPsiMin_le_influenceSupNorm {ψ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hpos : ∀ y, 0 < ψ y) (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ) :
    distPsiMin ψ M ≤ influenceSupNorm ψ := by
  have hne : ({y : ℝ | |y| ≤ M}).Nonempty := ⟨0, by simp [hM]⟩
  have hcomp : IsCompact {y : ℝ | |y| ≤ M} := by rw [abs_le_eq_Icc]; exact isCompact_Icc
  obtain ⟨y, -, hy⟩ := (hcomp.image hcont).sInf_mem (hne.image ψ)
  rw [distPsiMin_def, ← hy, ← abs_of_pos (hpos y)]
  exact abs_le_influenceSupNorm hbdd y

/-- Velocity alignment right-hand side
$\sum_{j \ne i} \alpha(s) a_{ij}(s) (v_j(s) - v_i(s))$ of the attractive--repulsive Cucker--Smale
system. -/
noncomputable def csVelRHS (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.univ.erase i, (switchingWeight t s * distRate ψ x i j s) • (v j s - v i s)

/-- Defining equality for `csVelRHS`. -/
theorem csVelRHS_def (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (s : ℝ) :
    csVelRHS t ψ x v i s =
      ∑ j ∈ Finset.univ.erase i, (switchingWeight t s * distRate ψ x i j s) • (v j s - v i s) := by
  rfl

/-- Pointwise evaluation of `csVelRHS`. -/
@[simp, grind =]
theorem csVelRHS_apply (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (s : ℝ) :
    csVelRHS t ψ x v i s =
      ∑ j ∈ Finset.univ.erase i, (switchingWeight t s * distRate ψ x i j s) • (v j s - v i s) := by
  rfl

/-- Solution predicate for the attractive--repulsive Cucker--Smale flocking model: for each agent
`i`, position `x i` and velocity `v i` are continuous on `[0, ∞)` with initial values `x₀ i` and
`v₀ i`, `x i` has derivative `v i s` for all `s > 0`, and `v i` has derivative
`csVelRHS t ψ x v i s` on every open switching interval `(t n, t (n + 1))`. -/
def IsCSSolution (t : ℕ → ℝ) (ψ : ℝ → ℝ) (x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) ∧ ContinuousOn (v i) (Set.Ici 0) ∧
    x i 0 = x₀ i ∧ v i 0 = v₀ i ∧
    (∀ s > 0, HasDerivAt (x i) (v i s) s) ∧
    (∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt (v i) (csVelRHS t ψ x v i s) s)

/-- Defining equality for `IsCSSolution`. -/
theorem isCSSolution_def (t : ℕ → ℝ) (ψ : ℝ → ℝ) (x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsCSSolution t ψ x₀ v₀ x v =
      (∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) ∧ ContinuousOn (v i) (Set.Ici 0) ∧
        x i 0 = x₀ i ∧ v i 0 = v₀ i ∧
        (∀ s > 0, HasDerivAt (x i) (v i s) s) ∧
        (∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt (v i) (csVelRHS t ψ x v i s) s)) := by
  rfl

/-- Equivalence characterization of `IsCSSolution`. -/
@[simp, grind =]
theorem isCSSolution_iff {t : ℕ → ℝ} {ψ : ℝ → ℝ} {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsCSSolution t ψ x₀ v₀ x v ↔
      ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) ∧ ContinuousOn (v i) (Set.Ici 0) ∧
        x i 0 = x₀ i ∧ v i 0 = v₀ i ∧
        (∀ s > 0, HasDerivAt (x i) (v i s) s) ∧
        (∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt (v i) (csVelRHS t ψ x v i s) s) := by
  rfl

/-- Solution predicate for the second-order system in which the velocity derivative uses position
differences `x j s - x i s` (`distHKRHS t ψ x i s`) in place of velocity differences
`v j s - v i s`. -/
def IsLiteralTypoCSSolution (t : ℕ → ℝ) (ψ : ℝ → ℝ) (x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) ∧ ContinuousOn (v i) (Set.Ici 0) ∧
    x i 0 = x₀ i ∧ v i 0 = v₀ i ∧
    (∀ s > 0, HasDerivAt (x i) (v i s) s) ∧
    (∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt (v i)
      (∑ j ∈ Finset.univ.erase i, (switchingWeight t s * distRate ψ x i j s) • (x j s - x i s)) s)

/-- Defining equality for `IsLiteralTypoCSSolution`. -/
theorem isLiteralTypoCSSolution_def (t : ℕ → ℝ) (ψ : ℝ → ℝ)
    (x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)) (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsLiteralTypoCSSolution t ψ x₀ v₀ x v =
      (∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) ∧ ContinuousOn (v i) (Set.Ici 0) ∧
        x i 0 = x₀ i ∧ v i 0 = v₀ i ∧
        (∀ s > 0, HasDerivAt (x i) (v i s) s) ∧
        (∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt (v i)
          (∑ j ∈ Finset.univ.erase i,
            (switchingWeight t s * distRate ψ x i j s) • (x j s - x i s)) s)) := by rfl

/-- Equivalence characterization of `IsLiteralTypoCSSolution`. -/
@[simp, grind =]
theorem isLiteralTypoCSSolution_iff {t : ℕ → ℝ} {ψ : ℝ → ℝ}
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} :
    IsLiteralTypoCSSolution t ψ x₀ v₀ x v ↔
      ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) ∧ ContinuousOn (v i) (Set.Ici 0) ∧
        x i 0 = x₀ i ∧ v i 0 = v₀ i ∧
        (∀ s > 0, HasDerivAt (x i) (v i s) s) ∧
        (∀ n : ℕ, ∀ s ∈ Set.Ioo (t n) (t (n + 1)), HasDerivAt (v i)
          (∑ j ∈ Finset.univ.erase i,
            (switchingWeight t s * distRate ψ x i j s) • (x j s - x i s)) s) := by rfl

/-- A phase-space trajectory `(x, v)` **exhibits asymptotic flocking** if the position diameter is
uniformly bounded on `[0, ∞)` by some positive constant `dStar > 0` and the velocity diameter
converges to `0` as `s → +∞`. -/
def ExhibitsAsymptoticFlocking (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ dStar > 0, ∀ s ≥ 0, ensembleDiam x s ≤ dStar) ∧
    Filter.Tendsto (ensembleDiam v) Filter.atTop (nhds 0)

/-- Defining equality for `ExhibitsAsymptoticFlocking`. -/
theorem exhibitsAsymptoticFlocking_def (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    ExhibitsAsymptoticFlocking x v =
      ((∃ dStar > 0, ∀ s ≥ 0, ensembleDiam x s ≤ dStar) ∧
        Filter.Tendsto (ensembleDiam v) Filter.atTop (nhds 0)) := by rfl

/-- Equivalence characterization of `ExhibitsAsymptoticFlocking`. -/
@[simp, grind =]
theorem exhibitsAsymptoticFlocking_iff {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} :
    ExhibitsAsymptoticFlocking x v ↔
      (∃ dStar > 0, ∀ s ≥ 0, ensembleDiam x s ≤ dStar) ∧
        Filter.Tendsto (ensembleDiam v) Filter.atTop (nhds 0) := by rfl

/-- Running maximum position diameter $\max_{r \in [0, s]} d_X(r)$ up to time `s`. -/
noncomputable def csRunningMaxDiam (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  sSup (ensembleDiam x '' Set.Icc 0 s)

/-- Defining equality for `csRunningMaxDiam`. -/
theorem csRunningMaxDiam_def (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    csRunningMaxDiam x s = sSup (ensembleDiam x '' Set.Icc 0 s) := by rfl

/-- Running minimum influence
$\tilde\psi_s := \inf\{\psi(r) : r \in [0, \max_{u \in [0, s]} d_X(u)]\}$ along a Cucker--Smale
trajectory. -/
noncomputable def csMinPsi (ψ : ℝ → ℝ) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  sInf (ψ '' Set.Icc 0 (csRunningMaxDiam x s))

/-- Defining equality for `csMinPsi`. -/
theorem csMinPsi_def (ψ : ℝ → ℝ) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    csMinPsi ψ x s = sInf (ψ '' Set.Icc 0 (csRunningMaxDiam x s)) := by rfl

/-- Auxiliary Lyapunov damping weight $\phi(s) := \min\{e^{-K T} \tilde\psi_s,\; e^{-K T} / T\}$
in the Cucker--Smale flocking analysis. -/
noncomputable def csPhi (K T : ℝ) (ψ : ℝ → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  min (Real.exp (-K * T) * csMinPsi ψ x s) (Real.exp (-K * T) / T)

/-- Defining equality for `csPhi`. -/
theorem csPhi_def (K T : ℝ) (ψ : ℝ → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    csPhi K T ψ x s = min (Real.exp (-K * T) * csMinPsi ψ x s) (Real.exp (-K * T) / T) := by rfl

end ConstantsAndModels

/-! ### Mathematical remarks and series equivalences -/

section SeriesEquivalences

/-- Summability of $\ln(\mathrm{badGrowthFactor}(K, t, p))$ implies summability of the repulsive
interval lengths $t_{2p+2} - t_{2p+1}$ whenever $K > 0$ and $t_{2n+2} - t_{2n+1} < (\ln 2) / K$. -/
theorem summable_bad_of_summable_log_badGrowthFactor {K : ℝ} (hK : 0 < K)
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / K)
    (hsum : Summable fun p : ℕ ↦ Real.log (badGrowthFactor K t p)) :
    Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1) := by
  refine Summable.of_nonneg_of_le (fun p ↦ (ht.bad_pos p).le) (fun p ↦ ?_) (hsum.mul_left (1 / K))
  have hprod_lt : K * (t (2 * p + 2) - t (2 * p + 1)) < Real.log 2 := (lt_div_iff₀' hK).mp (htn p)
  have hexp_lt : Real.exp (K * (t (2 * p + 2) - t (2 * p + 1))) < 2 := by
    simpa [Real.exp_log zero_lt_two] using Real.exp_lt_exp.mpr hprod_lt
  have hexp_pos : 0 < Real.exp (K * (t (2 * p + 2) - t (2 * p + 1))) := Real.exp_pos _
  have hdenom_pos : 0 < 2 - Real.exp (K * (t (2 * p + 2) - t (2 * p + 1))) := by linarith
  have hdenom_le : 2 - Real.exp (K * (t (2 * p + 2) - t (2 * p + 1))) ≤ 1 := by
    linarith [Real.one_lt_exp_iff.mpr (mul_pos hK (ht.bad_pos p))]
  have hle_bgf : Real.exp (K * (t (2 * p + 2) - t (2 * p + 1))) ≤ badGrowthFactor K t p := by
    rw [badGrowthFactor_def, le_div_iff₀ hdenom_pos]
    nlinarith
  have hlog : K * (t (2 * p + 2) - t (2 * p + 1)) ≤ Real.log (badGrowthFactor K t p) := by
    simpa [Real.log_exp] using Real.log_le_log hexp_pos hle_bgf
  calc t (2 * p + 2) - t (2 * p + 1)
    _ = (1 / K) * (K * (t (2 * p + 2) - t (2 * p + 1))) := by field_simp
    _ ≤ (1 / K) * Real.log (badGrowthFactor K t p) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)

/-- Converse summability: if the repulsive interval lengths $t_{2p+2} - t_{2p+1}$ of a switching
sequence are summable and $K > 0$, then $\ln(\mathrm{badGrowthFactor}(K, t, p))$ is summable. -/
theorem summable_log_badGrowthFactor_of_summable_bad {K : ℝ} (hK : 0 < K)
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (hbad : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1)) :
    Summable fun p : ℕ ↦ Real.log (badGrowthFactor K t p) := by
  have htend : Filter.Tendsto (fun p : ℕ ↦ K * (t (2 * p + 2) - t (2 * p + 1)))
      Filter.atTop (nhds 0) := by
    simpa using hbad.tendsto_atTop_zero.const_mul K
  have hev : ∀ᶠ p : ℕ in Filter.atTop,
      ‖Real.log (badGrowthFactor K t p)‖ ≤ (6 * K) * (t (2 * p + 2) - t (2 * p + 1)) := by
    filter_upwards [htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with p hp
    set u := K * (t (2 * p + 2) - t (2 * p + 1))
    have hu_pos : 0 < u := mul_pos hK (ht.bad_pos p)
    have hu_le : u ≤ 1 / 3 := hp.le
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h2 : (1 - u) * Real.exp u ≤ 1 := by
      calc (1 - u) * Real.exp u
        _ ≤ Real.exp (-u) * Real.exp u := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu_pos
    have hexp_le : Real.exp u ≤ 3 / 2 := by nlinarith
    have hexp_sub : Real.exp u - 1 ≤ (3 / 2) * u := by nlinarith
    have hB_gt : 1 < badGrowthFactor K t p := by
      rw [badGrowthFactor_def, one_lt_div (by linarith)]
      linarith
    have hB_le : badGrowthFactor K t p - 1 ≤ 6 * u := by
      rw [badGrowthFactor_def, sub_le_iff_le_add, div_le_iff₀ (by linarith)]
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hB_gt.le)]
    calc Real.log (badGrowthFactor K t p)
      _ ≤ badGrowthFactor K t p - 1 := Real.log_le_sub_one_of_pos (zero_lt_one.trans hB_gt)
      _ ≤ 6 * u := hB_le
      _ = (6 * K) * (t (2 * p + 2) - t (2 * p + 1)) := by ring
  exact Summable.of_norm_bounded_eventually_nat (hbad.mul_left (6 * K)) hev

/-- Under summability of $\ln(\mathrm{badGrowthFactor}(K, t, p))$, the repulsive interval lengths
converge to `0`. -/
theorem tendsto_bad_sub_zero {K : ℝ} (hK : 0 < K) {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / K)
    (hsum : Summable fun p : ℕ ↦ Real.log (badGrowthFactor K t p)) :
    Filter.Tendsto (fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1)) Filter.atTop (nhds 0) :=
  (summable_bad_of_summable_log_badGrowthFactor hK ht htn hsum).tendsto_atTop_zero

/-- Whenever the repulsive interval lengths $t_{2p+2} - t_{2p+1}$ are summable,
`badGrowthFactor K t p` converges to `1` as `p → ∞`. -/
theorem tendsto_badGrowthFactor_one (K : ℝ) {t : ℕ → ℝ}
    (hbad : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1)) :
    Filter.Tendsto (badGrowthFactor K t) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun p : ℕ ↦ K * (t (2 * p + 2) - t (2 * p + 1)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hbad.tendsto_atTop_zero.const_mul K
  have hexp : Filter.Tendsto (fun p : ℕ ↦ Real.exp (K * (t (2 * p + 2) - t (2 * p + 1))))
      Filter.atTop (nhds 1) := by
    simpa only [Real.exp_zero] using h0.rexp
  have hden : Filter.Tendsto (fun p : ℕ ↦ 2 - Real.exp (K * (t (2 * p + 2) - t (2 * p + 1))))
      Filter.atTop (nhds 1) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      (tendsto_const_nhds (x := (2 : ℝ))).sub hexp
  have hdiv := hexp.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun _ ↦ rfl

private lemma one_sub_max_eq_min (a b : ℝ) : 1 - max a b = min (1 - a) (1 - b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, min_eq_right (by linarith)]
  · rw [max_eq_left hba, min_eq_left (by linarith)]

private lemma tendsto_sum_log_hkContractionFactor_atBot_iff_not_summable {K ψ₀ : ℝ}
    (hK : 0 < K) (h₀ : 0 < ψ₀) (h₀K : ψ₀ ≤ K) {t : ℕ → ℝ} (ht : IsSwitchingSeq t) :
    Filter.Tendsto (fun n ↦ ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ₀ t p))
      Filter.atTop Filter.atBot ↔
    ¬ Summable (fun p : ℕ ↦
        min (Real.exp (-K * (t (2 * p + 1) - t (2 * p))))
          (1 - Real.exp (-K * (t (2 * p + 1) - t (2 * p))))) := by
  let u : ℕ → ℝ := fun p ↦ 1 - Real.exp (-K * (t (2 * p + 1) - t (2 * p)))
  let m : ℕ → ℝ := fun p ↦ min (1 - u p) (u p)
  let f : ℕ → ℝ := fun p ↦ -Real.log (hkContractionFactor K ψ₀ t p)
  have hα_pos : 0 < ψ₀ / K := div_pos h₀ hK
  have hα_le : ψ₀ / K ≤ 1 := (div_le_one hK).mpr h₀K
  have hf_nonneg : ∀ p : ℕ, 0 ≤ f p := fun p ↦
    neg_nonneg.mpr (Real.log_nonpos (hkContractionFactor_pos h₀ h₀K (ht.good_pos p)).le
      (hkContractionFactor_lt_one h₀ h₀K (ht.good_pos p)).le)
  have hm_nonneg : ∀ p : ℕ, 0 ≤ m p := fun p ↦ by
    have hexp_lt : Real.exp (-K * (t (2 * p + 1) - t (2 * p))) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [ht.good_pos p])
    refine le_min ?_ (sub_nonneg.mpr hexp_lt.le)
    simpa [u] using (Real.exp_pos (-K * (t (2 * p + 1) - t (2 * p)))).le
  have hbounds : ∀ p : ℕ, (ψ₀ / K) * m p ≤ f p ∧ f p ≤ 2 * m p := fun p ↦ by
    set w := 1 - hkContractionFactor K ψ₀ t p
    have hu_pos : 0 < u p :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [ht.good_pos p]))
    have h1u_pos : 0 < 1 - u p := by
      simpa [u] using Real.exp_pos (-K * (t (2 * p + 1) - t (2 * p)))
    have hw_eq : w = min (1 - u p) ((ψ₀ / K) * u p) := by
      change 1 - max (u p) (1 - (ψ₀ / K) * u p) = min (1 - u p) ((ψ₀ / K) * u p)
      have hsub : 1 - (1 - (ψ₀ / K) * u p) = (ψ₀ / K) * u p := sub_sub_cancel 1 _
      rw [one_sub_max_eq_min (u p) (1 - (ψ₀ / K) * u p), hsub]
    have hm_le_half : m p ≤ 1 / 2 := by
      linarith [min_le_left (1 - u p) (u p), min_le_right (1 - u p) (u p)]
    have hw_le_m : w ≤ m p := by
      rw [hw_eq]
      exact min_le_min_left (1 - u p) (mul_le_of_le_one_left hu_pos.le hα_le)
    have hm_le_w : (ψ₀ / K) * m p ≤ w := by
      rw [hw_eq]
      refine le_min ?_ (mul_le_mul_of_nonneg_left (min_le_right _ _) hα_pos.le)
      calc (ψ₀ / K) * m p
        _ ≤ (ψ₀ / K) * (1 - u p) := mul_le_mul_of_nonneg_left (min_le_left _ _) hα_pos.le
        _ ≤ 1 - u p := mul_le_of_le_one_left h1u_pos.le hα_le
    have h1w_pos : 0 < 1 - w := by linarith [hw_le_m.trans hm_le_half]
    have hf_eq : f p = -Real.log (1 - w) := by
      have hcw : hkContractionFactor K ψ₀ t p = 1 - w := by ring
      simp [f, hcw]
    refine ⟨?_, ?_⟩
    · linarith [Real.log_le_sub_one_of_pos h1w_pos]
    · have hinv_le : 1 / (1 - w) - 1 ≤ 2 * w := by
        have hw_nn : 0 ≤ w := (mul_nonneg hα_pos.le (hm_nonneg p)).trans hm_le_w
        rw [sub_le_iff_le_add, div_le_iff₀ h1w_pos]
        nlinarith
      calc f p
        _ = Real.log (1 / (1 - w)) := by rw [hf_eq, one_div, Real.log_inv]
        _ ≤ 1 / (1 - w) - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1w_pos)
        _ ≤ 2 * w := hinv_le
        _ ≤ 2 * m p := by linarith
  have hsum_iff : Summable f ↔ Summable m := by
    refine ⟨fun hf_sum ↦ ?_, fun hm_sum ↦ ?_⟩
    · refine Summable.of_nonneg_of_le hm_nonneg (fun p ↦ ?_) (hf_sum.mul_left (K / ψ₀))
      calc m p
        _ = (K / ψ₀) * ((ψ₀ / K) * m p) := by field_simp [h₀.ne', hK.ne']
        _ ≤ (K / ψ₀) * f p := mul_le_mul_of_nonneg_left (hbounds p).1 (div_pos hK h₀).le
    · exact Summable.of_nonneg_of_le hf_nonneg (fun p ↦ (hbounds p).2) (hm_sum.mul_left 2)
  have htend_iff :
      Filter.Tendsto (fun n ↦ ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ₀ t p))
        Filter.atTop Filter.atBot ↔ ¬ Summable f := by
    rw [not_summable_iff_tendsto_nat_atTop_of_nonneg hf_nonneg, ← Filter.tendsto_neg_atBot_iff]
    simp [f, Finset.sum_neg_distrib]
  have hm_eq : m = fun p : ℕ ↦
      min (Real.exp (-K * (t (2 * p + 1) - t (2 * p))))
        (1 - Real.exp (-K * (t (2 * p + 1) - t (2 * p)))) := by
    ext p
    simp [m, u]
  rw [htend_iff, hsum_iff, hm_eq]

/-- **Lower-bound invariance of the good-interval divergence condition**: for any switching
sequence `t`, $K > 0$, and any two positive lower bounds $\psi_0, \psi_1 \in (0, K]$, the partial
sums $\sum_{p=0}^{n-1} \ln(\mathrm{hkContractionFactor}(K, \psi_i, t, p))$ diverge to $-\infty$ for
$\psi_0$ if and only if they diverge to $-\infty$ for $\psi_1$. -/
theorem tendsto_sum_log_hkContractionFactor_iff {K ψ₀ ψ₁ : ℝ} (hK : 0 < K)
    (h₀ : 0 < ψ₀) (h₀K : ψ₀ ≤ K) (h₁ : 0 < ψ₁) (h₁K : ψ₁ ≤ K)
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t) :
    Filter.Tendsto (fun n ↦ ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ₀ t p))
      Filter.atTop Filter.atBot ↔
    Filter.Tendsto (fun n ↦ ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ₁ t p))
      Filter.atTop Filter.atBot :=
  (tendsto_sum_log_hkContractionFactor_atBot_iff_not_summable hK h₀ h₀K ht).trans
    (tendsto_sum_log_hkContractionFactor_atBot_iff_not_summable hK h₁ h₁K ht).symm

/-- Strict logarithmic comparison $\ln 2 < \ln(1 + K / \psi_0)$ whenever $0 < \psi_0 < K$. -/
theorem log_two_lt_log_one_add_div {K ψ₀ : ℝ} (hψ₀ : 0 < ψ₀) (hψK : ψ₀ < K) :
    Real.log 2 < Real.log (1 + K / ψ₀) := by
  have hdiv : 1 < K / ψ₀ := (one_lt_div hψ₀).mpr hψK
  exact Real.log_lt_log zero_lt_two (by linarith)

/-- Non-strict logarithmic comparison $\ln 2 \le \ln(1 + K / \psi_0)$ whenever
$0 < \psi_0 \le K$. -/
theorem log_two_le_log_one_add_div {K ψ₀ : ℝ} (hψ₀ : 0 < ψ₀) (hψK : ψ₀ ≤ K) :
    Real.log 2 ≤ Real.log (1 + K / ψ₀) := by
  have hdiv : 1 ≤ K / ψ₀ := (one_le_div hψ₀).mpr hψK
  exact Real.log_le_log zero_lt_two (by linarith)

/-- When a good interval has length $t_{2n+1} - t_{2n} > \frac{1}{K} \ln(1 + K / \psi_0)$ for
$K, \psi_0 > 0$, `hkContractionFactor K ψ₀ t n` simplifies to
$1 - e^{-K (t_{2n+1} - t_{2n})}$. -/
theorem hkContractionFactor_eq_of_gt_log {K ψ₀ : ℝ} (hK : 0 < K) (hψ₀ : 0 < ψ₀)
    {t : ℕ → ℝ} {n : ℕ} (hgt : Real.log (1 + K / ψ₀) / K < t (2 * n + 1) - t (2 * n)) :
    hkContractionFactor K ψ₀ t n = 1 - Real.exp (-K * (t (2 * n + 1) - t (2 * n))) := by
  rw [hkContractionFactor_def, max_eq_left_iff]
  have h1pos : 0 < 1 + K / ψ₀ := by positivity
  have hKΔ : Real.log (1 + K / ψ₀) < K * (t (2 * n + 1) - t (2 * n)) := by
    linarith [(div_lt_iff₀ hK).mp hgt]
  have hexp : 1 + K / ψ₀ < Real.exp (K * (t (2 * n + 1) - t (2 * n))) := by
    simpa [Real.exp_log h1pos] using Real.exp_lt_exp.mpr hKΔ
  have hexp_neg : Real.exp (-K * (t (2 * n + 1) - t (2 * n))) < (1 + K / ψ₀)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos _) h1pos).mpr hexp
  have hfrac : (1 + K / ψ₀)⁻¹ = ψ₀ / (K + ψ₀) := by
    field_simp [hψ₀.ne', (add_pos hK hψ₀).ne']
    ring
  rw [hfrac] at hexp_neg
  have hmul : (K + ψ₀) * Real.exp (-K * (t (2 * n + 1) - t (2 * n))) < ψ₀ :=
    (lt_div_iff₀' (add_pos hK hψ₀)).mp hexp_neg
  rw [sub_le_sub_iff_left, div_mul_eq_mul_div, le_div_iff₀ hK]
  linarith

private lemma tendsto_sum_range_atBot_of_le_neg {g : ℕ → ℝ} {r : ℝ} (hr : r < 0)
    (hle : ∀ p : ℕ, g p ≤ r) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ p ∈ Finset.range n, g p) Filter.atTop Filter.atBot := by
  refine Filter.tendsto_atBot_mono (fun n ↦ ?_)
    (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hr)
  calc ∑ p ∈ Finset.range n, g p
    _ ≤ ∑ _ ∈ Finset.range n, r := Finset.sum_le_sum fun p _ ↦ hle p
    _ = (n : ℝ) * r := by simp

/-- If the positive-interaction interval lengths of a switching sequence `t` are uniformly bounded
above by `T` and `K > 0`, then $\sum_{p=0}^{n-1} \ln(1 - e^{-K (t_{2p+1} - t_{2p})}) \to -\infty$
as $n \to \infty$. -/
theorem tendsto_sum_log_one_sub_exp_atBot {K T : ℝ} (hK : 0 < K) {t : ℕ → ℝ}
    (ht : IsSwitchingSeq t) (hT : ∀ n : ℕ, t (2 * n + 1) - t (2 * n) ≤ T) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ p ∈ Finset.range n, Real.log (1 - Real.exp (-K * (t (2 * p + 1) - t (2 * p)))))
      Filter.atTop Filter.atBot := by
  have hT_pos : 0 < T := (ht.good_pos 0).trans_le (hT 0)
  have hr_pos : 0 < 1 - Real.exp (-K * T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hr_lt_one : 1 - Real.exp (-K * T) < 1 := by linarith [Real.exp_pos (-K * T)]
  refine tendsto_sum_range_atBot_of_le_neg (Real.log_neg hr_pos hr_lt_one) fun p ↦ ?_
  have hp_pos : 0 < 1 - Real.exp (-K * (t (2 * p + 1) - t (2 * p))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [ht.good_pos p]))
  have hp_le : 1 - Real.exp (-K * (t (2 * p + 1) - t (2 * p))) ≤ 1 - Real.exp (-K * T) := by
    have hexp_ge : Real.exp (-K * T) ≤ Real.exp (-K * (t (2 * p + 1) - t (2 * p))) :=
      Real.exp_le_exp.mpr (by nlinarith [hT p])
    linarith
  exact Real.log_le_log hp_pos hp_le

/-- If the supremum $c$ of `badGrowthFactor K t n * hkContractionFactor K ψ₀ t n` satisfies
$c < 1$ (under $K > 0$ and $t_{2n+2} - t_{2n+1} < (\ln 2) / K$), then the partial sums
$\sum_{p=0}^{n-1} \ln(\mathrm{hkContractionFactor}(K, \psi_0, t, p))$ diverge to $-\infty$. -/
theorem tendsto_sum_log_hkContractionFactor_of_lub_lt_one {K ψ₀ c : ℝ} (hK : 0 < K)
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / K)
    (hlub : IsLUB (Set.range fun n : ℕ ↦ badGrowthFactor K t n * hkContractionFactor K ψ₀ t n) c)
    (hc : c < 1) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ p ∈ Finset.range n, Real.log (hkContractionFactor K ψ₀ t p))
      Filter.atTop Filter.atBot := by
  have hcf_pos : ∀ p : ℕ, 0 < hkContractionFactor K ψ₀ t p := fun p ↦ by
    rw [hkContractionFactor_def]
    exact lt_max_of_lt_left
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [ht.good_pos p])))
  have hcf_le_c : ∀ p : ℕ, hkContractionFactor K ψ₀ t p ≤ c := fun p ↦ by
    have h1 : 1 < badGrowthFactor K t p := one_lt_badGrowthFactor hK ht (htn p)
    have h2 : badGrowthFactor K t p * hkContractionFactor K ψ₀ t p ≤ c := hlub.1 ⟨p, rfl⟩
    nlinarith [hcf_pos p]
  have hc_pos : 0 < c := (hcf_pos 0).trans_le (hcf_le_c 0)
  exact tendsto_sum_range_atBot_of_le_neg (Real.log_neg hc_pos hc) fun p ↦
    Real.log_le_log (hcf_pos p) (hcf_le_c p)

end SeriesEquivalences

end Papers.arxiv_2311_13238
