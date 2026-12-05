module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyra Gan, Esmaeil Keyvanshokooh, Xueqing
   Liu, Susan Murphy, "Contextual Bandits with Budgeted Information Reveal", arXiv:2305.18511
   (v1), https://arxiv.org/abs/2305.18511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Contextual Bandits with Budgeted Information Reveal: Problem Setup

This module formalizes the linear contextual bandit environment, expected reward benchmarks,
minimum positive suboptimality gap, weighted feature discrepancy, and the offline Clairvoyant
and Modified Clairvoyant linear programs for budgeted information reveal.

## Main declarations
- `LinearContextualBandit`: finite-context, finite-action `d`-dimensional linear contextual
  bandit instance with known context distribution `pStar`.
- `LinearContextualBandit.barPhi`, `LinearContextualBandit.uStar`,
  `LinearContextualBandit.vStar`, `LinearContextualBandit.etaMin`,
  `LinearContextualBandit.etaMinPos`, `LinearContextualBandit.learnDiff`: weighted feature map,
  context-aware and context-unaware optimal expected rewards, minimum positive gap, and
  action-disagreement feature distance.
- `IsClairvoyantFeasible`, `IsModifiedClairvoyantFeasible`: feasibility predicates for the
  offline Clairvoyant and Modified Clairvoyant linear programs.
- `clairvoyantGapObj`, `clairvoyantRewardObj`, `literalGlobalMaxObj`: gap, per-round reward,
  and single-action global-max objectives, with `literalGlobalMaxObj_le_clairvoyantRewardObj`.
- `exists_clairvoyantOpt`, `clairvoyantOptVal`, `exists_modifiedClairvoyantOpt`,
  `modifiedClairvoyantOptVal`: compactness-based attainment and optimal value APIs.
- `nondegenerateBandit`, `exists_nondegenerate_bandit`: non-degenerate witness on `(3, 3, 2)`.

## Source correspondence
- Compiled source `arXiv:2305.18511v1`:
- Section 2 (`sec:setup`): `LinearContextualBandit`.
- Section 3 (`sec:auxiliary`), Clairvoyant Problem (`pblm: clairvoyant`):
  `barPhi`, `uStar`, `vStar`, `IsClairvoyantFeasible`, `clairvoyantGapObj`,
  `clairvoyantRewardObj`, `literalGlobalMaxObj`, `exists_clairvoyantOpt`, `clairvoyantOptVal`.
- Section 3 (`sec:auxiliary`), Learning Constraint (`eq:learning-constraint`) and
  Appendix C.1 (`app:learning_primal`, `Eq: clairvoyant-Learning`):
  `learnDiff`, `IsModifiedClairvoyantFeasible`, `exists_modifiedClairvoyantOpt`,
  `modifiedClairvoyantOptVal`, `etaMin`, `etaMinPos`.

## Formalization Notes
- Erratum 1 (`auxiliary.tex:351`, `vanilla_primal_dual.tex:62`, `arXiv:2305.18511v1`; see
  `README.md#formalization-notes` §1): the displayed formula
  `η_{min} = min_{s ∈ S} max(u^*_s - v^*, 0)` (`etaMin`) collapses to `0` whenever any context
  has `u^*_s ≤ v^*`, contradicting the prose definition as the smallest positive gap. The
  repaired definition `etaMinPos` takes the minimum over `{s : u^*_s - v^* > 0}`.
-/

@[expose] public section

namespace Papers.arxiv_2305_18511

open scoped BigOperators RealInnerProductSpace

/-- A `d`-dimensional linear contextual bandit with `K` contexts, `A` actions, known feature
mapping `phi`, unknown reward parameter `thetaStar`, and known context distribution `pStar`. -/
@[ext]
structure LinearContextualBandit (K A d : ℕ) where
  /-- Feature map `φ(k, a) ∈ ℝ^d` for context `k` and action `a`. -/
  phi : Fin K → Fin A → EuclideanSpace ℝ (Fin d)
  /-- True reward vector `θ_* ∈ ℝ^d`. -/
  thetaStar : EuclideanSpace ℝ (Fin d)
  /-- Context arrival probability vector `p^*` on `Fin K`. -/
  pStar : Fin K → ℝ
  /-- Nonnegativity of context probabilities. -/
  pStar_nonneg : ∀ k, 0 ≤ pStar k
  /-- Normalization of context probabilities to sum to `1`. -/
  pStar_sum_one : ∑ k, pStar k = 1

namespace LinearContextualBandit

variable {K A d : ℕ} (M : LinearContextualBandit K A d)

/-- Context-averaged feature vector `φ̄(a) = ∑ k, p^*_k • φ(k, a)`. -/
def barPhi (a : Fin A) : EuclideanSpace ℝ (Fin d) :=
  ∑ k : Fin K, M.pStar k • M.phi k a

theorem barPhi_def (a : Fin A) :
    M.barPhi a = ∑ k : Fin K, M.pStar k • M.phi k a :=
  rfl

theorem inner_thetaStar_barPhi (a : Fin A) :
    inner ℝ M.thetaStar (M.barPhi a) =
      ∑ k : Fin K, M.pStar k * inner ℝ M.thetaStar (M.phi k a) := by
  rw [barPhi_def, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right]

/-- Optimal expected reward `u^*_s = max_{a} ⟨θ_*, φ(s, a)⟩` when context `s` is revealed. -/
noncomputable def uStar (s : Fin K) : ℝ :=
  ⨆ a : Fin A, inner ℝ M.thetaStar (M.phi s a)

theorem uStar_def (s : Fin K) :
    M.uStar s = ⨆ a : Fin A, inner ℝ M.thetaStar (M.phi s a) :=
  rfl

theorem uStar_eq_sup' [NeZero A] (s : Fin K) :
    M.uStar s =
      Finset.univ.sup' Finset.univ_nonempty (fun a : Fin A ↦ inner ℝ M.thetaStar (M.phi s a)) := by
  rw [uStar_def]
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun a ↦ Finset.le_sup' (fun x ↦ inner ℝ M.thetaStar (M.phi s x))
      (Finset.mem_univ a)
  · exact Finset.sup'_le Finset.univ_nonempty (fun a : Fin A ↦ inner ℝ M.thetaStar (M.phi s a))
      fun a _ ↦ le_ciSup
        (Finite.bddAbove_range (fun x : Fin A ↦ inner ℝ M.thetaStar (M.phi s x))) a

theorem inner_phi_le_uStar (s : Fin K) (a : Fin A) :
    inner ℝ M.thetaStar (M.phi s a) ≤ M.uStar s :=
  le_ciSup (Finite.bddAbove_range (fun x : Fin A ↦ inner ℝ M.thetaStar (M.phi s x))) a

theorem exists_action_eq_uStar [NeZero A] (s : Fin K) :
    ∃ a : Fin A, inner ℝ M.thetaStar (M.phi s a) = M.uStar s := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a : Fin A ↦ inner ℝ M.thetaStar (M.phi s a))
  exact ⟨a, by rw [uStar_eq_sup', ha]⟩

/-- Optimal expected reward `v^* = max_{a} ⟨θ_*, φ̄(a)⟩` without current context reveal. -/
noncomputable def vStar : ℝ :=
  ⨆ a : Fin A, inner ℝ M.thetaStar (M.barPhi a)

theorem vStar_def :
    M.vStar = ⨆ a : Fin A, inner ℝ M.thetaStar (M.barPhi a) :=
  rfl

theorem vStar_eq_sup' [NeZero A] :
    M.vStar =
      Finset.univ.sup' Finset.univ_nonempty (fun a : Fin A ↦ inner ℝ M.thetaStar (M.barPhi a)) := by
  rw [vStar_def]
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun a ↦ Finset.le_sup' (fun x ↦ inner ℝ M.thetaStar (M.barPhi x))
      (Finset.mem_univ a)
  · exact Finset.sup'_le Finset.univ_nonempty (fun a : Fin A ↦ inner ℝ M.thetaStar (M.barPhi a))
      fun a _ ↦ le_ciSup
        (Finite.bddAbove_range (fun x : Fin A ↦ inner ℝ M.thetaStar (M.barPhi x))) a

theorem inner_barPhi_le_vStar (a : Fin A) :
    inner ℝ M.thetaStar (M.barPhi a) ≤ M.vStar :=
  le_ciSup (Finite.bddAbove_range (fun x : Fin A ↦ inner ℝ M.thetaStar (M.barPhi x))) a

theorem exists_action_eq_vStar [NeZero A] :
    ∃ a : Fin A, inner ℝ M.thetaStar (M.barPhi a) = M.vStar := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a : Fin A ↦ inner ℝ M.thetaStar (M.barPhi a))
  exact ⟨a, by rw [vStar_eq_sup', ha]⟩

/-- Literal minimum nonnegative suboptimality gap `⨅ s, max (u^*_s - v^*) 0`. -/
noncomputable def etaMin : ℝ :=
  ⨅ s : Fin K, max (M.uStar s - M.vStar) 0

theorem etaMin_def :
    M.etaMin = ⨅ s : Fin K, max (M.uStar s - M.vStar) 0 :=
  rfl

theorem etaMin_nonneg : 0 ≤ M.etaMin := by
  rw [etaMin_def]
  rcases isEmpty_or_nonempty (Fin K) with hK | hK
  · simp
  · exact le_ciInf fun s ↦ le_max_right _ _

/-- Smallest positive reward gap `u^*_s - v^*` across contexts `s : Fin K`, totalized to `0`
when no context has a strictly positive gap. -/
noncomputable def etaMinPos : ℝ :=
  let := Classical.propDecidable
  let posGaps : Finset ℝ :=
    (Finset.univ.image (fun s : Fin K ↦ M.uStar s - M.vStar)).filter (fun x ↦ 0 < x)
  if h : posGaps.Nonempty then posGaps.min' h else 0

theorem etaMinPos_def :
    M.etaMinPos =
      let := Classical.propDecidable
      let posGaps : Finset ℝ :=
        (Finset.univ.image (fun s : Fin K ↦ M.uStar s - M.vStar)).filter (fun x ↦ 0 < x)
      if h : posGaps.Nonempty then posGaps.min' h else 0 :=
  rfl

/-- `M.etaMinPos` is always nonnegative. -/
theorem etaMinPos_nonneg : 0 ≤ M.etaMinPos := by
  classical
  rw [etaMinPos_def]
  dsimp only
  split_ifs with h
  · exact le_of_lt (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact le_rfl

/-- `M.etaMinPos` lower-bounds every strictly positive reward gap `u^*_s - v^*`. -/
theorem etaMinPos_le (s : Fin K) (hs : 0 < M.uStar s - M.vStar) :
    M.etaMinPos ≤ M.uStar s - M.vStar := by
  classical
  rw [etaMinPos_def]
  dsimp only
  have hmem : M.uStar s - M.vStar ∈
      (Finset.univ.image (fun k : Fin K ↦ M.uStar k - M.vStar)).filter (fun x ↦ 0 < x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ s), hs⟩
  split_ifs with hne
  · exact Finset.min'_le _ _ hmem
  · exact absurd ⟨_, hmem⟩ hne

/-- `M.etaMinPos` is strictly positive whenever at least one context has `0 < u^*_s - v^*`. -/
theorem etaMinPos_pos (h : ∃ s : Fin K, 0 < M.uStar s - M.vStar) : 0 < M.etaMinPos := by
  classical
  obtain ⟨s, hs⟩ := h
  rw [etaMinPos_def]
  dsimp only
  have hmem : M.uStar s - M.vStar ∈
      (Finset.univ.image (fun k : Fin K ↦ M.uStar k - M.vStar)).filter (fun x ↦ 0 < x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ s), hs⟩
  split_ifs with hne
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  · exact absurd ⟨_, hmem⟩ hne

theorem etaMinPos_eq_zero_of_forall_nonpos (h : ∀ s : Fin K, M.uStar s - M.vStar ≤ 0) :
    M.etaMinPos = 0 := by
  classical
  rw [etaMinPos_def]
  dsimp only
  have hempty : (Finset.univ.image (fun k : Fin K ↦ M.uStar k - M.vStar)).filter
      (fun x ↦ 0 < x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    exact not_lt_of_ge (h s)
  split_ifs with hne
  · exfalso
    rw [hempty] at hne
    exact Finset.not_nonempty_empty hne
  · rfl

theorem etaMin_le_etaMinPos [NeZero K] : M.etaMin ≤ M.etaMinPos := by
  classical
  rw [etaMinPos_def]
  dsimp only
  split_ifs with hne
  · have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem.1
    rw [← hs]
    calc
      M.etaMin ≤ max (M.uStar s - M.vStar) 0 := ciInf_le (Finite.bddBelow_range _) s
      _ = M.uStar s - M.vStar := max_eq_left (le_of_lt (hs ▸ hmem.2))
  · have h0 : M.uStar 0 - M.vStar ≤ 0 := by
      by_contra! hpos
      exact hne ⟨_, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ 0), hpos⟩⟩
    calc
      M.etaMin ≤ max (M.uStar 0 - M.vStar) 0 := ciInf_le (Finite.bddBelow_range _) 0
      _ = 0 := max_eq_right h0

theorem etaMin_eq_etaMinPos [NeZero K] (h : ∀ s : Fin K, 0 < M.uStar s - M.vStar) :
    M.etaMin = M.etaMinPos := by
  refine le_antisymm M.etaMin_le_etaMinPos ?_
  rw [etaMin_def]
  exact le_ciInf fun s ↦ by
    rw [max_eq_left (le_of_lt (h s))]
    exact M.etaMinPos_le s (h s)

/-- Under unit-interval rewards `⟨θ_*, φ(s, a)⟩ ∈ [0, 1]`, the expected action reward
`⟨θ_*, φ̄(a)⟩` also lies in `[0, 1]`. -/
theorem inner_thetaStar_barPhi_mem_Icc
    (hReward : ∀ s a, inner ℝ M.thetaStar (M.phi s a) ∈ Set.Icc (0 : ℝ) 1) (a : Fin A) :
    inner ℝ M.thetaStar (M.barPhi a) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [M.inner_thetaStar_barPhi]
  refine ⟨Finset.sum_nonneg fun s _ ↦ mul_nonneg (M.pStar_nonneg s) (hReward s a).1, ?_⟩
  calc
    ∑ s : Fin K, M.pStar s * inner ℝ M.thetaStar (M.phi s a)
      ≤ ∑ s : Fin K, M.pStar s * 1 :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (hReward s a).2 (M.pStar_nonneg s)
    _ = 1 := by simp [M.pStar_sum_one]

/-- Under unit-interval rewards `⟨θ_*, φ(s, a)⟩ ∈ [0, 1]` and `[NeZero A]`, `v^* ∈ [0, 1]`. -/
theorem vStar_mem_Icc_of_unit_rewards [NeZero A]
    (hReward : ∀ s a, inner ℝ M.thetaStar (M.phi s a) ∈ Set.Icc (0 : ℝ) 1) :
    M.vStar ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(inner_thetaStar_barPhi_mem_Icc M hReward 0).1.trans (M.inner_barPhi_le_vStar 0), ?_⟩
  rw [M.vStar_eq_sup']
  exact Finset.sup'_le Finset.univ_nonempty (fun a : Fin A ↦ inner ℝ M.thetaStar (M.barPhi a))
    fun a _ ↦ (inner_thetaStar_barPhi_mem_Icc M hReward a).2

/-- Under unit-interval rewards `⟨θ_*, φ(s, a)⟩ ∈ [0, 1]` and `[NeZero A]`,
`u^*_s ∈ [0, 1]`. -/
theorem uStar_mem_Icc_of_unit_rewards [NeZero A]
    (hReward : ∀ s a, inner ℝ M.thetaStar (M.phi s a) ∈ Set.Icc (0 : ℝ) 1) (s : Fin K) :
    M.uStar s ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(hReward s 0).1.trans (M.inner_phi_le_uStar s 0), ?_⟩
  rw [M.uStar_eq_sup']
  exact Finset.sup'_le Finset.univ_nonempty (fun a : Fin A ↦ inner ℝ M.thetaStar (M.phi s a))
    fun a _ ↦ (hReward s a).2

/-- Under unit-interval rewards `⟨θ_*, φ(s, a)⟩ ∈ [0, 1]` and `[NeZero A]`,
`u^*_s - v^* ≤ 1` for every context `s`. -/
theorem gap_le_one_of_unit_rewards [NeZero A]
    (hReward : ∀ s a, inner ℝ M.thetaStar (M.phi s a) ∈ Set.Icc (0 : ℝ) 1) (s : Fin K) :
    M.uStar s - M.vStar ≤ 1 := by
  have hu := (uStar_mem_Icc_of_unit_rewards M hReward s).2
  have hv := (vStar_mem_Icc_of_unit_rewards M hReward).1
  linarith

/-- Under unit-interval rewards `⟨θ_*, φ(s, a)⟩ ∈ [0, 1]` and `[NeZero A]`,
`η_{min}^+ ≤ 1`. -/
theorem etaMinPos_le_one_of_unit_rewards [NeZero A]
    (hReward : ∀ s a, inner ℝ M.thetaStar (M.phi s a) ∈ Set.Icc (0 : ℝ) 1) :
    M.etaMinPos ≤ 1 := by
  by_cases h : ∃ s : Fin K, 0 < M.uStar s - M.vStar
  · obtain ⟨s, hs⟩ := h
    exact (M.etaMinPos_le s hs).trans (gap_le_one_of_unit_rewards M hReward s)
  · push Not at h
    rw [M.etaMinPos_eq_zero_of_forall_nonpos h]
    exact zero_le_one

/-- Weighted feature discrepancy `‖φ̄(ã) - φ̄(â)‖₂` when `â ≠ ã`, and `0` otherwise. -/
noncomputable def learnDiff (tildeA hatA : Fin A) : ℝ :=
  if hatA ≠ tildeA then ‖M.barPhi tildeA - M.barPhi hatA‖ else 0

theorem learnDiff_def (tildeA hatA : Fin A) :
    M.learnDiff tildeA hatA = if hatA ≠ tildeA then ‖M.barPhi tildeA - M.barPhi hatA‖ else 0 :=
  rfl

@[simp]
theorem learnDiff_self (a : Fin A) : M.learnDiff a a = 0 := by
  simp [learnDiff_def]

theorem learnDiff_of_ne {tildeA hatA : Fin A} (h : hatA ≠ tildeA) :
    M.learnDiff tildeA hatA = ‖M.barPhi tildeA - M.barPhi hatA‖ := by
  rw [learnDiff_def]
  split_ifs
  rfl

theorem learnDiff_eq_norm (tildeA hatA : Fin A) :
    M.learnDiff tildeA hatA = ‖M.barPhi tildeA - M.barPhi hatA‖ := by
  rw [learnDiff_def]
  split_ifs with h
  · rfl
  · rw [not_ne_iff.mp h, sub_self, norm_zero]

theorem learnDiff_nonneg (tildeA hatA : Fin A) : 0 ≤ M.learnDiff tildeA hatA := by
  rw [M.learnDiff_eq_norm]
  exact norm_nonneg _

theorem learnDiff_symm (tildeA hatA : Fin A) :
    M.learnDiff tildeA hatA = M.learnDiff hatA tildeA := by
  rw [M.learnDiff_eq_norm, M.learnDiff_eq_norm, norm_sub_rev]

end LinearContextualBandit

section ClairvoyantFormulation

variable {K A d : ℕ} (M : LinearContextualBandit K A d)

/-- Feasibility predicate for the offline Clairvoyant problem over horizon `T` and budget `B`:
each reveal probability `o t` lies in `[0, 1]` and `∑ t, o t ≤ B`. -/
def IsClairvoyantFeasible (T : ℕ) (B : ℝ) (o : Fin T → ℝ) : Prop :=
  (∀ t, o t ∈ Set.Icc 0 1) ∧ ∑ t, o t ≤ B

theorem isClairvoyantFeasible_def (T : ℕ) (B : ℝ) (o : Fin T → ℝ) :
    IsClairvoyantFeasible T B o ↔ (∀ t, o t ∈ Set.Icc 0 1) ∧ ∑ t, o t ≤ B :=
  Iff.rfl

@[simp, grind =]
theorem isClairvoyantFeasible_iff (T : ℕ) (B : ℝ) (o : Fin T → ℝ) :
    IsClairvoyantFeasible T B o ↔ (∀ t, o t ∈ Set.Icc 0 1) ∧ ∑ t, o t ≤ B :=
  Iff.rfl

theorem isClairvoyantFeasible_zero_of_nonneg {T : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    IsClairvoyantFeasible T B (fun _ ↦ 0) :=
  ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp [hB]⟩

/-- Feasibility predicate for the Modified Clairvoyant problem with per-step learning
constraints `learnDiff (tildeA t) (hatA t) * (1 - o t) ≤ beta t`. -/
def IsModifiedClairvoyantFeasible (T : ℕ) (B : ℝ) (tildeA hatA : Fin T → Fin A)
    (beta : Fin T → ℝ) (o : Fin T → ℝ) : Prop :=
  IsClairvoyantFeasible T B o ∧ ∀ t, M.learnDiff (tildeA t) (hatA t) * (1 - o t) ≤ beta t

theorem isModifiedClairvoyantFeasible_def (T : ℕ) (B : ℝ) (tildeA hatA : Fin T → Fin A)
    (beta : Fin T → ℝ) (o : Fin T → ℝ) :
    IsModifiedClairvoyantFeasible M T B tildeA hatA beta o ↔
      IsClairvoyantFeasible T B o ∧ ∀ t, M.learnDiff (tildeA t) (hatA t) * (1 - o t) ≤ beta t :=
  Iff.rfl

@[simp]
theorem isModifiedClairvoyantFeasible_iff (T : ℕ) (B : ℝ) (tildeA hatA : Fin T → Fin A)
    (beta : Fin T → ℝ) (o : Fin T → ℝ) :
    IsModifiedClairvoyantFeasible M T B tildeA hatA beta o ↔
      IsClairvoyantFeasible T B o ∧ ∀ t, M.learnDiff (tildeA t) (hatA t) * (1 - o t) ≤ beta t :=
  Iff.rfl

theorem IsModifiedClairvoyantFeasible.toClairvoyant {T : ℕ} {B : ℝ}
    {tildeA hatA : Fin T → Fin A} {beta : Fin T → ℝ} {o : Fin T → ℝ}
    (h : IsModifiedClairvoyantFeasible M T B tildeA hatA beta o) :
    IsClairvoyantFeasible T B o :=
  h.1

/-- Net reward-gap objective `∑ t, o t * (u^*_{s_t} - v^*)` of the Clairvoyant LP. -/
noncomputable def clairvoyantGapObj (T : ℕ) (s : Fin T → Fin K) (o : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, o t * (M.uStar (s t) - M.vStar)

theorem clairvoyantGapObj_def (T : ℕ) (s : Fin T → Fin K) (o : Fin T → ℝ) :
    clairvoyantGapObj M T s o = ∑ t : Fin T, o t * (M.uStar (s t) - M.vStar) :=
  rfl

@[simp]
theorem clairvoyantGapObj_zero (T : ℕ) (s : Fin T → Fin K) :
    clairvoyantGapObj M T s (fun _ ↦ 0) = 0 := by
  simp [clairvoyantGapObj_def]

theorem clairvoyantGapObj_nonneg {T : ℕ} {s : Fin T → Fin K} {o : Fin T → ℝ}
    (ho : ∀ t, 0 ≤ o t) (hgap : ∀ t, 0 ≤ M.uStar (s t) - M.vStar) :
    0 ≤ clairvoyantGapObj M T s o :=
  Finset.sum_nonneg fun t _ ↦ mul_nonneg (ho t) (hgap t)

/-- Total expected reward objective `T * v^* + ∑ t, o t * (u^*_{s_t} - v^*)` using the
context-optimal action when revealed and `v^*`-optimal action when unrevealed. -/
noncomputable def clairvoyantRewardObj (T : ℕ) (s : Fin T → Fin K) (o : Fin T → ℝ) : ℝ :=
  (T : ℝ) * M.vStar + clairvoyantGapObj M T s o

theorem clairvoyantRewardObj_def (T : ℕ) (s : Fin T → Fin K) (o : Fin T → ℝ) :
    clairvoyantRewardObj M T s o = (T : ℝ) * M.vStar + clairvoyantGapObj M T s o :=
  rfl

@[simp]
theorem clairvoyantRewardObj_zero (T : ℕ) (s : Fin T → Fin K) :
    clairvoyantRewardObj M T s (fun _ ↦ 0) = (T : ℝ) * M.vStar := by
  simp [clairvoyantRewardObj_def]

/-- Equivalence between `clairvoyantRewardObj` and `∑ t, (o t * u^*_{s_t} + (1 - o t) * v^*)`. -/
theorem clairvoyantRewardObj_eq_sum (T : ℕ) (s : Fin T → Fin K) (o : Fin T → ℝ) :
    clairvoyantRewardObj M T s o =
      ∑ t : Fin T, (o t * M.uStar (s t) + (1 - o t) * M.vStar) := by
  rw [clairvoyantRewardObj_def, clairvoyantGapObj_def]
  have hterm : ∀ t : Fin T,
      o t * M.uStar (s t) + (1 - o t) * M.vStar =
        M.vStar + o t * (M.uStar (s t) - M.vStar) := fun t ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Literal single-action global-max objective
`⨆ a, ∑ t, (o t * ⟨θ_*, φ(s_t, a)⟩ + (1 - o t) * ⟨θ_*, φ̄(a)⟩)`. -/
noncomputable def literalGlobalMaxObj (T : ℕ) (s : Fin T → Fin K) (o : Fin T → ℝ) : ℝ :=
  ⨆ a : Fin A, ∑ t : Fin T,
    (o t * inner ℝ M.thetaStar (M.phi (s t) a) + (1 - o t) * inner ℝ M.thetaStar (M.barPhi a))

theorem literalGlobalMaxObj_def (T : ℕ) (s : Fin T → Fin K) (o : Fin T → ℝ) :
    literalGlobalMaxObj M T s o =
      ⨆ a : Fin A, ∑ t : Fin T,
        (o t * inner ℝ M.thetaStar (M.phi (s t) a) +
          (1 - o t) * inner ℝ M.thetaStar (M.barPhi a)) :=
  rfl

theorem literalGlobalMaxObj_eq_sup' [NeZero A] (T : ℕ) (s : Fin T → Fin K) (o : Fin T → ℝ) :
    literalGlobalMaxObj M T s o =
      Finset.univ.sup' Finset.univ_nonempty (fun a : Fin A ↦ ∑ t : Fin T,
        (o t * inner ℝ M.thetaStar (M.phi (s t) a) +
          (1 - o t) * inner ℝ M.thetaStar (M.barPhi a))) := by
  rw [literalGlobalMaxObj_def]
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun a ↦ Finset.le_sup' (fun x : Fin A ↦ ∑ t : Fin T,
      (o t * inner ℝ M.thetaStar (M.phi (s t) x) +
        (1 - o t) * inner ℝ M.thetaStar (M.barPhi x))) (Finset.mem_univ a)
  · exact Finset.sup'_le Finset.univ_nonempty (fun a : Fin A ↦ ∑ t : Fin T,
      (o t * inner ℝ M.thetaStar (M.phi (s t) a) +
        (1 - o t) * inner ℝ M.thetaStar (M.barPhi a)))
      fun a _ ↦ le_ciSup (Finite.bddAbove_range (fun x : Fin A ↦ ∑ t : Fin T,
        (o t * inner ℝ M.thetaStar (M.phi (s t) x) +
          (1 - o t) * inner ℝ M.thetaStar (M.barPhi x)))) a

/-- The single-action global-max value is always bounded above by `clairvoyantRewardObj`
whenever `o t ∈ [0, 1]` for all `t`. -/
theorem literalGlobalMaxObj_le_clairvoyantRewardObj (T : ℕ) (s : Fin T → Fin K) (o : Fin T → ℝ)
    (ho : ∀ t, o t ∈ Set.Icc 0 1) :
    literalGlobalMaxObj M T s o ≤ clairvoyantRewardObj M T s o := by
  rw [literalGlobalMaxObj_def, clairvoyantRewardObj_eq_sum]
  rcases isEmpty_or_nonempty (Fin A) with hA | hA
  · simp [LinearContextualBandit.uStar_def, LinearContextualBandit.vStar_def]
  · refine ciSup_le fun a ↦ Finset.sum_le_sum fun t _ ↦ ?_
    obtain ⟨ho0, ho1⟩ := ho t
    have h1 : o t * inner ℝ M.thetaStar (M.phi (s t) a) ≤ o t * M.uStar (s t) :=
      mul_le_mul_of_nonneg_left (M.inner_phi_le_uStar (s t) a) ho0
    have h2 : (1 - o t) * inner ℝ M.thetaStar (M.barPhi a) ≤ (1 - o t) * M.vStar :=
      mul_le_mul_of_nonneg_left (M.inner_barPhi_le_vStar a) (sub_nonneg.mpr ho1)
    exact add_le_add h1 h2

/-- Feasible polytope `{o : Fin T → ℝ | IsClairvoyantFeasible T B o}`. -/
def clairvoyantFeasibleSet (T : ℕ) (B : ℝ) : Set (Fin T → ℝ) :=
  {o | IsClairvoyantFeasible T B o}

theorem clairvoyantFeasibleSet_eq (T : ℕ) (B : ℝ) :
    clairvoyantFeasibleSet T B =
      (Set.pi Set.univ fun _ : Fin T ↦ Set.Icc (0 : ℝ) 1) ∩
        (fun o : Fin T → ℝ ↦ ∑ t, o t) ⁻¹' Set.Iic B := by
  ext o
  simp only [clairvoyantFeasibleSet, IsClairvoyantFeasible, Set.mem_inter_iff, Set.mem_univ_pi,
    Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Set.mem_Icc, forall_and]

/-- Compactness of `{o : Fin T → ℝ | IsClairvoyantFeasible T B o}` in the product topology. -/
theorem isCompact_clairvoyantFeasibleSet (T : ℕ) (B : ℝ) :
    IsCompact (clairvoyantFeasibleSet T B) := by
  rw [clairvoyantFeasibleSet_eq]
  refine IsCompact.inter_right (isCompact_univ_pi fun _ ↦ isCompact_Icc) ?_
  have hcont : Continuous (fun o : Fin T → ℝ ↦ ∑ t, o t) := by fun_prop
  exact isClosed_Iic.preimage hcont

/-- Attainment of the Clairvoyant LP maximum when `0 ≤ B`. -/
theorem exists_clairvoyantOpt (T : ℕ) (B : ℝ) (hB : 0 ≤ B) (s : Fin T → Fin K) :
    ∃ oOpt, IsClairvoyantFeasible T B oOpt ∧
      ∀ o, IsClairvoyantFeasible T B o →
        clairvoyantGapObj M T s o ≤ clairvoyantGapObj M T s oOpt := by
  have hcont : Continuous (clairvoyantGapObj M T s) := by
    change Continuous
      (fun o : Fin T → ℝ ↦ ∑ t : Fin T, o t * (M.uStar (s t) - M.vStar))
    fun_prop
  obtain ⟨oOpt, hoOpt, hmax⟩ := (isCompact_clairvoyantFeasibleSet T B).exists_isMaxOn
    ⟨fun _ ↦ 0, isClairvoyantFeasible_zero_of_nonneg hB⟩ hcont.continuousOn
  exact ⟨oOpt, hoOpt, fun o ho ↦ hmax ho⟩

/-- Optimal gap value of the offline Clairvoyant problem. -/
noncomputable def clairvoyantOptVal (T : ℕ) (B : ℝ) (s : Fin T → Fin K) : ℝ :=
  sSup ((clairvoyantGapObj M T s) '' clairvoyantFeasibleSet T B)

theorem clairvoyantOptVal_def (T : ℕ) (B : ℝ) (s : Fin T → Fin K) :
    clairvoyantOptVal M T B s = sSup ((clairvoyantGapObj M T s) '' clairvoyantFeasibleSet T B) :=
  rfl

theorem bddAbove_clairvoyantGapObj_image (T : ℕ) (B : ℝ) (s : Fin T → Fin K) :
    BddAbove ((clairvoyantGapObj M T s) '' clairvoyantFeasibleSet T B) := by
  refine ⟨∑ t : Fin T, max (M.uStar (s t) - M.vStar) 0, ?_⟩
  rintro _ ⟨o, ⟨ho, _⟩, rfl⟩
  refine Finset.sum_le_sum fun t _ ↦ ?_
  obtain ⟨ho0, ho1⟩ := ho t
  calc
    o t * (M.uStar (s t) - M.vStar) ≤ o t * max (M.uStar (s t) - M.vStar) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ho0
    _ ≤ 1 * max (M.uStar (s t) - M.vStar) 0 :=
      mul_le_mul_of_nonneg_right ho1 (le_max_right _ _)
    _ = max (M.uStar (s t) - M.vStar) 0 := one_mul _

theorem clairvoyantGapObj_le_clairvoyantOptVal {T : ℕ} {B : ℝ} {s : Fin T → Fin K}
    {o : Fin T → ℝ} (ho : IsClairvoyantFeasible T B o) :
    clairvoyantGapObj M T s o ≤ clairvoyantOptVal M T B s :=
  le_csSup (bddAbove_clairvoyantGapObj_image M T B s) ⟨o, ho, rfl⟩

theorem clairvoyantOptVal_le {T : ℕ} {B : ℝ} {s : Fin T → Fin K} {b : ℝ} (hB : 0 ≤ B)
    (hb : ∀ o, IsClairvoyantFeasible T B o → clairvoyantGapObj M T s o ≤ b) :
    clairvoyantOptVal M T B s ≤ b := by
  refine csSup_le ⟨_, ⟨fun _ ↦ 0, isClairvoyantFeasible_zero_of_nonneg hB, rfl⟩⟩ ?_
  rintro _ ⟨o, ho, rfl⟩
  exact hb o ho

theorem clairvoyantOptVal_nonneg {T : ℕ} {B : ℝ} (hB : 0 ≤ B) (s : Fin T → Fin K) :
    0 ≤ clairvoyantOptVal M T B s := by
  simpa using clairvoyantGapObj_le_clairvoyantOptVal M (isClairvoyantFeasible_zero_of_nonneg hB)

theorem clairvoyantOptVal_le_budget {T : ℕ} {B : ℝ} (hB : 0 ≤ B) (s : Fin T → Fin K)
    (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    clairvoyantOptVal M T B s ≤ B := by
  refine clairvoyantOptVal_le M hB fun o ⟨hoIcc, hoSum⟩ ↦ ?_
  calc
    clairvoyantGapObj M T s o ≤ ∑ t : Fin T, o t * 1 :=
      Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hDelta (s t)) (hoIcc t).1
    _ = ∑ t : Fin T, o t := by simp
    _ ≤ B := hoSum

theorem exists_clairvoyantOpt_eq (T : ℕ) (B : ℝ) (hB : 0 ≤ B) (s : Fin T → Fin K) :
    ∃ oOpt, IsClairvoyantFeasible T B oOpt ∧
      clairvoyantGapObj M T s oOpt = clairvoyantOptVal M T B s := by
  obtain ⟨oOpt, hoOpt, hmax⟩ := exists_clairvoyantOpt M T B hB s
  exact ⟨oOpt, hoOpt,
    le_antisymm (clairvoyantGapObj_le_clairvoyantOptVal M hoOpt) (clairvoyantOptVal_le M hB hmax)⟩

/-- Feasible set `{o : Fin T → ℝ | IsModifiedClairvoyantFeasible M T B tildeA hatA beta o}`. -/
def modifiedClairvoyantFeasibleSet (T : ℕ) (B : ℝ) (tildeA hatA : Fin T → Fin A)
    (beta : Fin T → ℝ) : Set (Fin T → ℝ) :=
  {o | IsModifiedClairvoyantFeasible M T B tildeA hatA beta o}

theorem modifiedClairvoyantFeasibleSet_eq (T : ℕ) (B : ℝ) (tildeA hatA : Fin T → Fin A)
    (beta : Fin T → ℝ) :
    modifiedClairvoyantFeasibleSet M T B tildeA hatA beta =
      clairvoyantFeasibleSet T B ∩
        ⋂ t : Fin T, {o : Fin T → ℝ | M.learnDiff (tildeA t) (hatA t) * (1 - o t) ≤ beta t} := by
  ext o
  simp [modifiedClairvoyantFeasibleSet, clairvoyantFeasibleSet, IsModifiedClairvoyantFeasible]

/-- Compactness of the Modified Clairvoyant feasible set. -/
theorem isCompact_modifiedClairvoyantFeasibleSet (T : ℕ) (B : ℝ) (tildeA hatA : Fin T → Fin A)
    (beta : Fin T → ℝ) :
    IsCompact (modifiedClairvoyantFeasibleSet M T B tildeA hatA beta) := by
  rw [modifiedClairvoyantFeasibleSet_eq]
  refine (isCompact_clairvoyantFeasibleSet T B).inter_right (isClosed_iInter fun t ↦ ?_)
  have hcont : Continuous (fun o : Fin T → ℝ ↦ M.learnDiff (tildeA t) (hatA t) * (1 - o t)) :=
    continuous_const.mul (continuous_const.sub (continuous_apply t))
  exact isClosed_Iic.preimage hcont

/-- Attainment of the Modified Clairvoyant LP maximum whenever the feasible set is nonempty. -/
theorem exists_modifiedClairvoyantOpt (T : ℕ) (B : ℝ) (tildeA hatA : Fin T → Fin A)
    (beta : Fin T → ℝ) (s : Fin T → Fin K)
    (hne : ∃ o0, IsModifiedClairvoyantFeasible M T B tildeA hatA beta o0) :
    ∃ oOpt, IsModifiedClairvoyantFeasible M T B tildeA hatA beta oOpt ∧
      ∀ o, IsModifiedClairvoyantFeasible M T B tildeA hatA beta o →
        clairvoyantGapObj M T s o ≤ clairvoyantGapObj M T s oOpt := by
  have hcont : Continuous (clairvoyantGapObj M T s) := by
    change Continuous
      (fun o : Fin T → ℝ ↦ ∑ t : Fin T, o t * (M.uStar (s t) - M.vStar))
    fun_prop
  obtain ⟨oOpt, hoOpt, hmax⟩ := (isCompact_modifiedClairvoyantFeasibleSet M T B tildeA hatA
    beta).exists_isMaxOn hne hcont.continuousOn
  exact ⟨oOpt, hoOpt, fun o ho ↦ hmax ho⟩

/-- Optimal gap value of the Modified Clairvoyant problem. -/
noncomputable def modifiedClairvoyantOptVal (T : ℕ) (B : ℝ) (tildeA hatA : Fin T → Fin A)
    (beta : Fin T → ℝ) (s : Fin T → Fin K) : ℝ :=
  sSup ((clairvoyantGapObj M T s) '' modifiedClairvoyantFeasibleSet M T B tildeA hatA beta)

theorem modifiedClairvoyantOptVal_def (T : ℕ) (B : ℝ) (tildeA hatA : Fin T → Fin A)
    (beta : Fin T → ℝ) (s : Fin T → Fin K) :
    modifiedClairvoyantOptVal M T B tildeA hatA beta s =
      sSup ((clairvoyantGapObj M T s) '' modifiedClairvoyantFeasibleSet M T B tildeA hatA beta) :=
  rfl

theorem bddAbove_modifiedClairvoyantGapObj_image (T : ℕ) (B : ℝ) (tildeA hatA : Fin T → Fin A)
    (beta : Fin T → ℝ) (s : Fin T → Fin K) :
    BddAbove ((clairvoyantGapObj M T s) ''
      modifiedClairvoyantFeasibleSet M T B tildeA hatA beta) := by
  obtain ⟨b, hb⟩ := bddAbove_clairvoyantGapObj_image M T B s
  exact ⟨b, fun y ⟨o, ho, hy⟩ ↦ hb ⟨o, ho.1, hy⟩⟩

theorem clairvoyantGapObj_le_modifiedClairvoyantOptVal {T : ℕ} {B : ℝ}
    {tildeA hatA : Fin T → Fin A} {beta : Fin T → ℝ} {s : Fin T → Fin K} {o : Fin T → ℝ}
    (ho : IsModifiedClairvoyantFeasible M T B tildeA hatA beta o) :
    clairvoyantGapObj M T s o ≤ modifiedClairvoyantOptVal M T B tildeA hatA beta s :=
  le_csSup (bddAbove_modifiedClairvoyantGapObj_image M T B tildeA hatA beta s) ⟨o, ho, rfl⟩

theorem modifiedClairvoyantOptVal_le {T : ℕ} {B : ℝ} {tildeA hatA : Fin T → Fin A}
    {beta : Fin T → ℝ} {s : Fin T → Fin K} {b : ℝ}
    (hne : ∃ o0, IsModifiedClairvoyantFeasible M T B tildeA hatA beta o0)
    (hb : ∀ o, IsModifiedClairvoyantFeasible M T B tildeA hatA beta o →
      clairvoyantGapObj M T s o ≤ b) :
    modifiedClairvoyantOptVal M T B tildeA hatA beta s ≤ b := by
  obtain ⟨o0, ho0⟩ := hne
  refine csSup_le ⟨_, ⟨o0, ho0, rfl⟩⟩ ?_
  rintro _ ⟨o, ho, rfl⟩
  exact hb o ho

theorem modifiedClairvoyantOptVal_le_clairvoyantOptVal {T : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (tildeA hatA : Fin T → Fin A) (beta : Fin T → ℝ) (s : Fin T → Fin K) :
    modifiedClairvoyantOptVal M T B tildeA hatA beta s ≤ clairvoyantOptVal M T B s := by
  rw [modifiedClairvoyantOptVal_def]
  rcases Set.eq_empty_or_nonempty
      ((clairvoyantGapObj M T s) '' modifiedClairvoyantFeasibleSet M T B tildeA hatA beta) with
    hempty | hne
  · rw [hempty, Real.sSup_empty]
    exact clairvoyantOptVal_nonneg M hB s
  · refine csSup_le hne ?_
    rintro _ ⟨o, ho, rfl⟩
    exact clairvoyantGapObj_le_clairvoyantOptVal M ho.1

theorem modifiedClairvoyantOptVal_le_budget {T : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (tildeA hatA : Fin T → Fin A) (beta : Fin T → ℝ) (s : Fin T → Fin K)
    (hDelta : ∀ k, M.uStar k - M.vStar ≤ 1) :
    modifiedClairvoyantOptVal M T B tildeA hatA beta s ≤ B :=
  (modifiedClairvoyantOptVal_le_clairvoyantOptVal M hB tildeA hatA beta s).trans
    (clairvoyantOptVal_le_budget M hB s hDelta)

theorem exists_modifiedClairvoyantOpt_eq (T : ℕ) (B : ℝ) (tildeA hatA : Fin T → Fin A)
    (beta : Fin T → ℝ) (s : Fin T → Fin K)
    (hne : ∃ o0, IsModifiedClairvoyantFeasible M T B tildeA hatA beta o0) :
    ∃ oOpt, IsModifiedClairvoyantFeasible M T B tildeA hatA beta oOpt ∧
      clairvoyantGapObj M T s oOpt = modifiedClairvoyantOptVal M T B tildeA hatA beta s := by
  obtain ⟨oOpt, hoOpt, hmax⟩ := exists_modifiedClairvoyantOpt M T B tildeA hatA beta s hne
  exact ⟨oOpt, hoOpt, le_antisymm
    (clairvoyantGapObj_le_modifiedClairvoyantOptVal M hoOpt)
    (modifiedClairvoyantOptVal_le M hne hmax)⟩

/-- Optimal total reward value of the Clairvoyant problem. -/
noncomputable def clairvoyantRewardOptVal (T : ℕ) (B : ℝ) (s : Fin T → Fin K) : ℝ :=
  (T : ℝ) * M.vStar + clairvoyantOptVal M T B s

theorem clairvoyantRewardOptVal_def (T : ℕ) (B : ℝ) (s : Fin T → Fin K) :
    clairvoyantRewardOptVal M T B s = (T : ℝ) * M.vStar + clairvoyantOptVal M T B s :=
  rfl

theorem clairvoyantRewardObj_le_clairvoyantRewardOptVal {T : ℕ} {B : ℝ} {s : Fin T → Fin K}
    {o : Fin T → ℝ} (ho : IsClairvoyantFeasible T B o) :
    clairvoyantRewardObj M T s o ≤ clairvoyantRewardOptVal M T B s :=
  add_le_add_right (clairvoyantGapObj_le_clairvoyantOptVal M ho) _

theorem clairvoyantRewardOptVal_le {T : ℕ} {B : ℝ} {s : Fin T → Fin K} {b : ℝ} (hB : 0 ≤ B)
    (hb : ∀ o, IsClairvoyantFeasible T B o → clairvoyantRewardObj M T s o ≤ b) :
    clairvoyantRewardOptVal M T B s ≤ b := by
  rw [clairvoyantRewardOptVal_def, ← le_sub_iff_add_le']
  exact clairvoyantOptVal_le M hB fun o ho ↦ le_sub_iff_add_le'.mpr (hb o ho)

theorem clairvoyantRewardOptVal_eq_sSup (T : ℕ) (B : ℝ) (hB : 0 ≤ B) (s : Fin T → Fin K) :
    clairvoyantRewardOptVal M T B s =
      sSup ((clairvoyantRewardObj M T s) '' clairvoyantFeasibleSet T B) := by
  refine le_antisymm ?_ ?_
  · refine clairvoyantRewardOptVal_le M hB fun o ho ↦ le_csSup ?_ ⟨o, ho, rfl⟩
    obtain ⟨b, hb⟩ := bddAbove_clairvoyantGapObj_image M T B s
    exact ⟨(T : ℝ) * M.vStar + b, fun y ⟨o', ho', hy⟩ ↦
      hy ▸ add_le_add_right (hb ⟨o', ho', rfl⟩) _⟩
  · refine csSup_le ⟨_, ⟨fun _ ↦ 0, isClairvoyantFeasible_zero_of_nonneg hB, rfl⟩⟩ ?_
    rintro _ ⟨o, ho, rfl⟩
    exact clairvoyantRewardObj_le_clairvoyantRewardOptVal M ho

/-- Optimal total reward value of the Modified Clairvoyant problem. -/
noncomputable def modifiedClairvoyantRewardOptVal (T : ℕ) (B : ℝ) (tildeA hatA : Fin T → Fin A)
    (beta : Fin T → ℝ) (s : Fin T → Fin K) : ℝ :=
  (T : ℝ) * M.vStar + modifiedClairvoyantOptVal M T B tildeA hatA beta s

theorem modifiedClairvoyantRewardOptVal_def (T : ℕ) (B : ℝ) (tildeA hatA : Fin T → Fin A)
    (beta : Fin T → ℝ) (s : Fin T → Fin K) :
    modifiedClairvoyantRewardOptVal M T B tildeA hatA beta s =
      (T : ℝ) * M.vStar + modifiedClairvoyantOptVal M T B tildeA hatA beta s :=
  rfl

theorem clairvoyantRewardObj_le_modifiedClairvoyantRewardOptVal {T : ℕ} {B : ℝ}
    {tildeA hatA : Fin T → Fin A} {beta : Fin T → ℝ} {s : Fin T → Fin K} {o : Fin T → ℝ}
    (ho : IsModifiedClairvoyantFeasible M T B tildeA hatA beta o) :
    clairvoyantRewardObj M T s o ≤ modifiedClairvoyantRewardOptVal M T B tildeA hatA beta s :=
  add_le_add_right (clairvoyantGapObj_le_modifiedClairvoyantOptVal M ho) _

theorem modifiedClairvoyantRewardOptVal_le_clairvoyantRewardOptVal {T : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (tildeA hatA : Fin T → Fin A) (beta : Fin T → ℝ) (s : Fin T → Fin K) :
    modifiedClairvoyantRewardOptVal M T B tildeA hatA beta s ≤ clairvoyantRewardOptVal M T B s :=
  add_le_add_right (modifiedClairvoyantOptVal_le_clairvoyantOptVal M hB tildeA hatA beta s) _

end ClairvoyantFormulation

end Papers.arxiv_2305_18511

end

public section

namespace Papers.arxiv_2305_18511

open scoped BigOperators RealInnerProductSpace

private noncomputable def witnessPhiFn : Fin 3 → Fin 3 → Fin 2 → ℝ
  | 0, 0 => ![1, 0]
  | 0, 1 => ![0, 1 / 4]
  | 0, 2 => ![0, 1 / 2]
  | 1, 0 => ![0, 0]
  | 1, 1 => ![1, 1 / 4]
  | 1, 2 => ![0, 1 / 2]
  | 2, 0 => ![0, 0]
  | 2, 1 => ![0, 1 / 4]
  | 2, 2 => ![3 / 4, 1 / 2]

private noncomputable def witnessPStar : Fin 3 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 4
  | 2 => 1 / 4

/-- Concrete non-degenerate `3`-context, `3`-action, `2`-dimensional linear contextual bandit
witness with distinct strict optimal actions across contexts and positive suboptimality gaps in
`(0, 1]`. -/
noncomputable def nondegenerateBandit : LinearContextualBandit 3 3 2 where
  phi k a := WithLp.toLp 2 (witnessPhiFn k a)
  thetaStar := WithLp.toLp 2 ![1, 0]
  pStar := witnessPStar
  pStar_nonneg k := by fin_cases k <;> norm_num [witnessPStar]
  pStar_sum_one := by simp [Fin.sum_univ_three, witnessPStar]; norm_num

private theorem inner_witness_phi (k a : Fin 3) :
    inner ℝ nondegenerateBandit.thetaStar (nondegenerateBandit.phi k a) = witnessPhiFn k a 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [nondegenerateBandit, RCLike.inner_apply]

private theorem uStar_witness (k : Fin 3) :
    nondegenerateBandit.uStar k = witnessPhiFn k k 0 := by
  rw [LinearContextualBandit.uStar_eq_sup']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    rw [inner_witness_phi]
    fin_cases k <;> fin_cases a <;> norm_num [witnessPhiFn]
  · rw [← inner_witness_phi k k]
    exact Finset.le_sup' (fun a : Fin 3 ↦
      inner ℝ nondegenerateBandit.thetaStar (nondegenerateBandit.phi k a)) (Finset.mem_univ k)

private theorem inner_witness_barPhi (a : Fin 3) :
    inner ℝ nondegenerateBandit.thetaStar (nondegenerateBandit.barPhi a) =
      witnessPStar a * witnessPhiFn a a 0 := by
  rw [LinearContextualBandit.inner_thetaStar_barPhi, Fin.sum_univ_three]
  simp_rw [inner_witness_phi]
  fin_cases a <;> simp [nondegenerateBandit, witnessPhiFn, witnessPStar]

private theorem vStar_witness : nondegenerateBandit.vStar = 1 / 2 := by
  rw [LinearContextualBandit.vStar_eq_sup']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun a _ ↦ ?_
    rw [inner_witness_barPhi]
    fin_cases a <;> norm_num [witnessPhiFn, witnessPStar]
  · have h0 := Finset.le_sup' (fun a : Fin 3 ↦
      inner ℝ nondegenerateBandit.thetaStar (nondegenerateBandit.barPhi a)) (Finset.mem_univ 0)
    rw [inner_witness_barPhi] at h0
    norm_num [witnessPhiFn, witnessPStar] at h0
    exact h0

/-- Specification of `nondegenerateBandit`: positive `etaMinPos ≤ 1`, nonnegative `vStar`,
reward gaps in `[0, 1]`, distinct strict optimal actions across contexts, and positive action
feature discrepancies. -/
theorem nondegenerateBandit_spec :
    0 < nondegenerateBandit.etaMinPos ∧
      nondegenerateBandit.etaMinPos ≤ 1 ∧
      0 ≤ nondegenerateBandit.vStar ∧
      (∀ k, 0 ≤ nondegenerateBandit.uStar k - nondegenerateBandit.vStar ∧
        nondegenerateBandit.uStar k - nondegenerateBandit.vStar ≤ 1) ∧
      (∀ k a, a ≠ k →
        inner ℝ nondegenerateBandit.thetaStar (nondegenerateBandit.phi k a) <
          inner ℝ nondegenerateBandit.thetaStar (nondegenerateBandit.phi k k)) ∧
      (∀ a₁ a₂, a₁ ≠ a₂ → 0 < nondegenerateBandit.learnDiff a₁ a₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine nondegenerateBandit.etaMinPos_pos ⟨0, ?_⟩
    rw [uStar_witness, vStar_witness]
    norm_num [witnessPhiFn]
  · calc
      nondegenerateBandit.etaMinPos ≤ nondegenerateBandit.uStar 0 - nondegenerateBandit.vStar := by
        refine nondegenerateBandit.etaMinPos_le 0 ?_
        rw [uStar_witness, vStar_witness]
        norm_num [witnessPhiFn]
      _ ≤ 1 := by
        rw [uStar_witness, vStar_witness]
        norm_num [witnessPhiFn]
  · rw [vStar_witness]
    norm_num
  · intro k
    rw [uStar_witness, vStar_witness]
    fin_cases k <;> norm_num [witnessPhiFn]
  · intro k a hne
    rw [inner_witness_phi, inner_witness_phi]
    fin_cases k <;> fin_cases a <;> simp_all [witnessPhiFn]
  · intro a₁ a₂ hne
    rw [nondegenerateBandit.learnDiff_of_ne hne.symm, norm_pos_iff, sub_ne_zero]
    intro heq
    have hcoord : (nondegenerateBandit.barPhi a₁) 1 = (nondegenerateBandit.barPhi a₂) 1 := by
      rw [heq]
    simp only [LinearContextualBandit.barPhi_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.sum_univ_three] at hcoord
    fin_cases a₁ <;> fin_cases a₂ <;> simp_all [nondegenerateBandit, witnessPhiFn, witnessPStar] <;>
      norm_num at hcoord

/-- Feature norm bound `‖nondegenerateBandit.phi k a‖ ≤ 2`. -/
theorem nondegenerateBandit_norm_phi_le (k a : Fin 3) :
    ‖nondegenerateBandit.phi k a‖ ≤ 2 := by
  have hsq : ‖nondegenerateBandit.phi k a‖ ^ 2 ≤ 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    fin_cases k <;> fin_cases a <;>
      simp [nondegenerateBandit, witnessPhiFn, Fin.sum_univ_two] <;> norm_num
  nlinarith [norm_nonneg (nondegenerateBandit.phi k a)]

/-- Parameter norm bound `‖nondegenerateBandit.thetaStar‖ ≤ 1`. -/
theorem nondegenerateBandit_norm_theta_le :
    ‖nondegenerateBandit.thetaStar‖ ≤ 1 := by
  have hsq : ‖nondegenerateBandit.thetaStar‖ ^ 2 ≤ 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [nondegenerateBandit, Fin.sum_univ_two]
  nlinarith [norm_nonneg nondegenerateBandit.thetaStar]

/-- Expected rewards of `nondegenerateBandit` lie in `[0, 1]`. -/
theorem nondegenerateBandit_reward_mem_Icc (k a : Fin 3) :
    inner ℝ nondegenerateBandit.thetaStar (nondegenerateBandit.phi k a) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [inner_witness_phi]
  fin_cases k <;> fin_cases a <;> norm_num [witnessPhiFn]

/-- Existence of a non-degenerate `3`-context, `3`-action, `2`-dimensional linear contextual
bandit instance satisfying all normalized gap assumptions, nonnegativity of `vStar`, distinct
strictly optimal actions across contexts, and positive action feature discrepancies. -/
theorem exists_nondegenerate_bandit :
    ∃ M : LinearContextualBandit 3 3 2,
      0 < M.etaMinPos ∧
      M.etaMinPos ≤ 1 ∧
      0 ≤ M.vStar ∧
      (∀ k, 0 ≤ M.uStar k - M.vStar ∧ M.uStar k - M.vStar ≤ 1) ∧
      (∀ k a, a ≠ k →
        inner ℝ M.thetaStar (M.phi k a) < inner ℝ M.thetaStar (M.phi k k)) ∧
      (∀ a₁ a₂, a₁ ≠ a₂ → 0 < M.learnDiff a₁ a₂) :=
  ⟨nondegenerateBandit, nondegenerateBandit_spec⟩

end Papers.arxiv_2305_18511

end
