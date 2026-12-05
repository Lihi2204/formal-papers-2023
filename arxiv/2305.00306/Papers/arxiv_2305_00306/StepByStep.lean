module

/- Source paper attribution (adapted work):
   Adapted from: Dmitrii A. Serkov, "On a construction of a partially
   non-anticipative multiselector and its applications to dynamic optimization
   problems", arXiv:2305.00306 (v1), https://arxiv.org/abs/2305.00306.
   Copyright (c) 2023 Dmitrii A. Serkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2305_00306.Basic

/-!
# Feasibility of Step-by-Step Procedures on Finite Time Partitions

Formalization of finite partitions of a compact real time interval $[t_0, \vartheta]$,
discrete prefix filtrations $\mathcal{H}_\Delta$, step-by-step compatible disturbance and
trajectory-set tuple spaces $\Omega_\Delta$ and $\mathrm{Z}_\Delta$, feasibility of step-by-step
control procedures, inductive step-by-step trajectory selection, and the equivalence between
feasibility of $(\alpha, \Delta)$ and existence of a nonempty-valued
$\mathcal{H}_\Delta$-non-anticipative multiselector of $\alpha$, following Section 2, Section 3
(Theorem 1), and the partition-refinement consequences in Section 4 of Dmitrii A. Serkov, *On a
construction of a partially non-anticipative multiselector and its applications to dynamic
optimization problems* (`arXiv:2305.00306v1`).

## Main declarations

All declarations reside in the `Papers.arxiv_2305_00306` namespace:

- **Finite partitions of $[t_0, \vartheta]$ and concrete constructions**:
  - `TimePartition`, `TimePartition.ext_pts`, `TimePartition.lt_endpoints`,
    `TimePartition.le_endpoints`, `TimePartition.t₀_le_pts`, `TimePartition.pts_le_ϑ`,
    `TimePartition.pts_mem_Icc`, `TimePartition.twoPoint`, `TimePartition.uniform`,
    `nonempty_timePartition_iff`.
  - `TimePartition.ptsFinset`, `TimePartition.ptsFinset_def`, `TimePartition.mem_ptsFinset`,
    `TimePartition.pts_mem_ptsFinset`, `TimePartition.t₀_mem_ptsFinset`,
    `TimePartition.ϑ_mem_ptsFinset`, `TimePartition.ptsFinset_subset_Icc`,
    `TimePartition.card_ptsFinset`, `TimePartition.ofFinset`, `TimePartition.ptsFinset_ofFinset`,
    `TimePartition.ofFinset_ptsFinset`, `TimePartition.ptsFinset_injective`,
    `TimePartition.finsetEquiv`.
- **Prefix step intervals $H_i = [\tau_0, \tau_i]$ and discrete filtration $\mathcal{H}_\Delta$**:
  - `TimePartition.stepInterval`, `TimePartition.stepInterval_def`,
    `TimePartition.mem_stepInterval`, `TimePartition.stepInterval_mono`,
    `TimePartition.stepInterval_subset_iff`, `TimePartition.stepInterval_eq_iff`,
    `TimePartition.stepInterval_strictMono`, `TimePartition.stepInterval_nonempty`,
    `TimePartition.stepInterval_mem_intervalFiltration`, `TimePartition.stepInterval_last`.
  - `TimePartition.filtration`, `TimePartition.filtration_def`, `TimePartition.mem_filtration`,
    `TimePartition.stepInterval_mem_filtration`, `TimePartition.univ_mem_filtration`,
    `TimePartition.filtration_nonempty`, `TimePartition.filtration_finite`,
    `TimePartition.filtration_subset_intervalFiltration`,
    `TimePartition.nonempty_of_mem_filtration`, `TimePartition.isChain_filtration`,
    `TimePartition.isNonAnticipativeOn_filtration_iff`,
    `TimePartition.filtration_mono_of_ptsFinset_subset`.
- **Step-by-step compatible disturbance and trajectory-set tuple spaces**:
  - `disturbanceTuples`, `disturbanceTuples_def`, `mem_disturbanceTuples`,
    `const_mem_disturbanceTuples`, `reconstruct_mem_disturbanceTuples`, `extendPrefixTuple`,
    `extendPrefixTuple_mem_disturbanceTuples`, `spliceDisturbanceTuple`,
    `spliceDisturbanceTuple_mem_disturbanceTuples`, `mem_disturbanceTuples_of_le`,
    `mem_disturbanceTuples_iff_min`.
  - `trajectorySetTuples`, `trajectorySetTuples_def`, `mem_trajectorySetTuples`,
    `const_mem_trajectorySetTuples`, `mem_trajectorySetTuples_of_le`,
    `mem_trajectorySetTuples_iff_min`.
- **Step-by-step feasibility, inductive response construction, and characterization**:
  - `IsStepByStepWitness`, `isStepByStepWitness_def`, `IsStepByStepWitness.nonempty_apply`,
    `IsStepByStepWitness.effectiveDom_eq_univ`, `IsStepByStepWitness.next_step_nonempty`,
    `IsStepByStepWitness.next_step_nonempty_of_prefix`,
    `IsStepByStepWitness.exists_compatible_trajectories_of_mem_disturbanceTuples`,
    `IsStepByStepWitness.exists_compatible_trajectories`.
  - `IsStepByStepFeasible`, `isStepByStepFeasible_def`,
    `IsStepByStepFeasible.exists_compatible_trajectories`,
    `IsStepByStepWitness.const_of_mem_nonemptyMultiselectors`,
    `IsStepByStepWitness.last_mem_nonemptyMultiselectors`,
    `isStepByStepFeasible_iff_nonemptyMultiselectors`,
    `IsStepByStepFeasible.of_nonemptyMultiselectors_intervalFiltration`,
    `IsStepByStepFeasible.of_mem_nonemptyNonAnticipativeSet`,
    `isStepByStepFeasible_iff_effectiveDom_sSup_multiselectors`,
    `IsStepByStepFeasible.of_filtration_subset`, `IsStepByStepFeasible.of_ptsFinset_subset`,
    `not_isStepByStepFeasible_of_ptsFinset_subset`, `singleton_isStepByStepFeasible`,
    `not_isStepByStepFeasible_bot`.

## Source correspondence

Anchored to `SerkovDA-DGA-2023.tex` (`arXiv:2305.00306v1`):

- Section 2 (`\label{Sbs-cont}`, lines 493–547):
  - Partition $\Delta = \{t_0 = \tau_0 < \tau_1 < \dots < \tau_{n_\Delta} = \vartheta\}$ and
    discrete filtration $\mathcal{H}_\Delta = \{H_i = [\tau_0, \tau_i] : i \in 1..n_\Delta\}$:
    `TimePartition`, `TimePartition.twoPoint`, `TimePartition.uniform`, `TimePartition.ptsFinset`,
    `TimePartition.ofFinset`, `TimePartition.finsetEquiv`, `TimePartition.stepInterval`,
    `TimePartition.filtration`.
  - Eqs. `\label{OD-def-2}`, `\label{ZD-def-2}`: `disturbanceTuples`, `trajectorySetTuples`.
  - Eqs. `\label{def-sbs-p1}`, `\label{def-sbs-p2}`: `IsStepByStepWitness`, `IsStepByStepFeasible`.
  - Inductive step-by-step trajectory selection, Eqs. `\label{bomip1}`,
    `\label{hiin}` (lines 519–542): `extendPrefixTuple`,
    `extendPrefixTuple_mem_disturbanceTuples`, `IsStepByStepWitness.nonempty_apply`,
    `IsStepByStepWitness.next_step_nonempty`, `IsStepByStepWitness.next_step_nonempty_of_prefix`,
    `IsStepByStepWitness.exists_compatible_trajectories`,
    `IsStepByStepFeasible.exists_compatible_trajectories`.
  - Sufficiency of classical non-anticipative multiselectors (lines 543–545):
    `IsStepByStepFeasible.of_nonemptyMultiselectors_intervalFiltration`,
    `IsStepByStepFeasible.of_mem_nonemptyNonAnticipativeSet`.
- Section 3 (`\label{Ana}`, lines 640–743):
  - Eqs. `\label{OD-def}`, `\label{ZD-def}`: `mem_disturbanceTuples_iff_min`,
    `mem_trajectorySetTuples_iff_min`.
  - Theorem 1, Eq. `\label{aHfiz-eq-aHdOm}`, and proof equations
    `\label{fia-in-ZD}`, `\label{pmom-eq-pmopm}`:
    `spliceDisturbanceTuple`, `spliceDisturbanceTuple_mem_disturbanceTuples`,
    `IsStepByStepWitness.const_of_mem_nonemptyMultiselectors`,
    `IsStepByStepWitness.last_mem_nonemptyMultiselectors`,
    `isStepByStepFeasible_iff_nonemptyMultiselectors`.
- Section 4 (lines 1131–1137):
  - Greatest-multiselector criterion and partition refinement $\Delta \subseteq \Delta'$:
    `TimePartition.filtration_mono_of_ptsFinset_subset`,
    `isStepByStepFeasible_iff_effectiveDom_sSup_multiselectors`,
    `IsStepByStepFeasible.of_ptsFinset_subset`, `not_isStepByStepFeasible_of_ptsFinset_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_00306

/-! ### 1. Finite partitions of a compact real time interval -/

section TimePartition

/-- Finite partition $\Delta = \{t_0 = \tau_0 < \tau_1 < \dots < \tau_{n_\Delta} = \vartheta\}$ of
$[t_0, \vartheta]$ into $n_\Delta \ge 1$ control steps. -/
@[ext] structure TimePartition (t₀ ϑ : ℝ) where
  /-- The positive number $n_\Delta \ge 1$ of control steps. -/
  steps : ℕ
  /-- Positivity $0 < n_\Delta$ corresponding to $n_\Delta \in \mathbb{N}_{> 0}$. -/
  steps_pos : 0 < steps
  /-- The strictly increasing tuple $(\tau_0, \dots, \tau_{n_\Delta})$ of partition instants. -/
  pts : Fin (steps + 1) → ℝ
  /-- The initial partition instant equals $t_0$. -/
  pts_zero : pts 0 = t₀
  /-- The terminal partition instant equals $\vartheta$. -/
  pts_last : pts (Fin.last steps) = ϑ
  /-- Strict monotonicity $\tau_0 < \tau_1 < \dots < \tau_{n_\Delta}$ of the partition instants. -/
  strictMono : StrictMono pts

namespace TimePartition

variable {t₀ ϑ : ℝ}

attribute [scoped simp] pts_zero pts_last

/-- Equality criterion for `TimePartition` in terms of `steps` and cast-aligned `pts` values. -/
theorem ext_pts {Δ₁ Δ₂ : TimePartition t₀ ϑ} (hsteps : Δ₁.steps = Δ₂.steps)
    (hpts : ∀ k : Fin (Δ₁.steps + 1),
      Δ₁.pts k = Δ₂.pts (Fin.cast (congrArg (· + 1) hsteps) k)) : Δ₁ = Δ₂ := by
  cases Δ₁ with | mk s₁ hs₁ p₁ hz₁ hl₁ hm₁ =>
  cases Δ₂ with | mk s₂ hs₂ p₂ hz₂ hl₂ hm₂ =>
  dsimp only at hsteps hpts; subst hsteps; congr; funext k; exact hpts k

/-- Every `TimePartition t₀ ϑ` witnesses the strict endpoint inequality $t_0 < \vartheta$. -/
theorem lt_endpoints (Δ : TimePartition t₀ ϑ) : t₀ < ϑ := by
  have hlt : (0 : Fin (Δ.steps + 1)) < Fin.last Δ.steps := Δ.steps_pos
  simpa only [pts_zero, pts_last] using Δ.strictMono hlt

/-- Every `TimePartition t₀ ϑ` witnesses $t_0 \le \vartheta$. -/
theorem le_endpoints (Δ : TimePartition t₀ ϑ) : t₀ ≤ ϑ := Δ.lt_endpoints.le

/-- Every partition instant satisfies $t_0 \le \tau_k$. -/
theorem t₀_le_pts (Δ : TimePartition t₀ ϑ) (k : Fin (Δ.steps + 1)) : t₀ ≤ Δ.pts k := by
  simpa only [pts_zero] using Δ.strictMono.monotone (Fin.zero_le k)

/-- Every partition instant satisfies $\tau_k \le \vartheta$. -/
theorem pts_le_ϑ (Δ : TimePartition t₀ ϑ) (k : Fin (Δ.steps + 1)) : Δ.pts k ≤ ϑ := by
  simpa only [pts_last] using Δ.strictMono.monotone (Fin.le_last k)

/-- Every partition instant belongs to the compact interval $[t_0, \vartheta]$. -/
theorem pts_mem_Icc (Δ : TimePartition t₀ ϑ) (k : Fin (Δ.steps + 1)) : Δ.pts k ∈ Set.Icc t₀ ϑ :=
  ⟨Δ.t₀_le_pts k, Δ.pts_le_ϑ k⟩

/-- The single-step partition $\{t_0 < \vartheta\}$ of $[t_0, \vartheta]$ when $t_0 < \vartheta$. -/
def twoPoint (h : t₀ < ϑ) : TimePartition t₀ ϑ where
  steps := 1
  steps_pos := Nat.one_pos
  pts := ![t₀, ϑ]
  pts_zero := rfl
  pts_last := rfl
  strictMono := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    have hi_eq : i = 0 := by omega
    have hj_eq : j = 1 := by omega
    subst hi_eq hj_eq; exact h

@[simp] theorem twoPoint_steps (h : t₀ < ϑ) : (twoPoint h).steps = 1 := by
  unfold twoPoint; rfl

@[simp] theorem twoPoint_pts (h : t₀ < ϑ) (k : Fin 2) :
    (twoPoint h).pts (k.cast (by simp)) = ![t₀, ϑ] k := by
  unfold twoPoint; rfl

/-- Uniform $n$-step partition $\tau_k = t_0 + \frac{k}{n}(\vartheta - t_0)$ for $t_0 < \vartheta$
and $n \ge 1$. -/
noncomputable def uniform (h : t₀ < ϑ) (n : ℕ) (hn : 0 < n) : TimePartition t₀ ϑ where
  steps := n
  steps_pos := hn
  pts k := t₀ + (k : ℝ) / (n : ℝ) * (ϑ - t₀)
  pts_zero := by simp
  pts_last := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [Fin.val_last, div_self hn0, one_mul, add_sub_cancel]
  strictMono := fun i j hij ↦ add_lt_add_right
    (mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hn)) (sub_pos.mpr h)) t₀

@[simp] theorem uniform_steps (h : t₀ < ϑ) (n : ℕ) (hn : 0 < n) : (uniform h n hn).steps = n := by
  unfold uniform; rfl

@[simp] theorem uniform_pts_apply (h : t₀ < ϑ) (n : ℕ) (hn : 0 < n) (k : Fin (n + 1)) :
    (uniform h n hn).pts (k.cast (by simp)) = t₀ + (k : ℝ) / (n : ℝ) * (ϑ - t₀) := by
  unfold uniform; rfl

/-- Finite set $\Delta = \{\tau_0, \dots, \tau_{n_\Delta}\} \subseteq [t_0, \vartheta]$ of
partition instants. -/
noncomputable def ptsFinset (Δ : TimePartition t₀ ϑ) : Finset ℝ := by
  classical exact Finset.univ.image Δ.pts

/-- Definitional characterization of `ptsFinset` as the image of `Finset.univ` under `Δ.pts`. -/
theorem ptsFinset_def (Δ : TimePartition t₀ ϑ) :
    Δ.ptsFinset = @Finset.image _ _ (Classical.decEq ℝ) Δ.pts Finset.univ := by
  unfold ptsFinset; rfl

@[simp, grind =] theorem mem_ptsFinset {Δ : TimePartition t₀ ϑ} {t : ℝ} :
    t ∈ Δ.ptsFinset ↔ ∃ k : Fin (Δ.steps + 1), Δ.pts k = t := by
  classical simp only [ptsFinset_def, Finset.mem_image, Finset.mem_univ, true_and]

/-- Every indexed partition instant `Δ.pts k` belongs to `Δ.ptsFinset`. -/
theorem pts_mem_ptsFinset (Δ : TimePartition t₀ ϑ) (k : Fin (Δ.steps + 1)) :
    Δ.pts k ∈ Δ.ptsFinset := mem_ptsFinset.mpr ⟨k, rfl⟩

/-- The left endpoint $t_0$ belongs to `Δ.ptsFinset`. -/
theorem t₀_mem_ptsFinset (Δ : TimePartition t₀ ϑ) : t₀ ∈ Δ.ptsFinset := by
  simpa only [pts_zero] using Δ.pts_mem_ptsFinset 0

/-- The right endpoint $\vartheta$ belongs to `Δ.ptsFinset`. -/
theorem ϑ_mem_ptsFinset (Δ : TimePartition t₀ ϑ) : ϑ ∈ Δ.ptsFinset := by
  simpa only [pts_last] using Δ.pts_mem_ptsFinset (Fin.last Δ.steps)

/-- The finite set of partition instants is contained in $[t_0, \vartheta]$. -/
theorem ptsFinset_subset_Icc (Δ : TimePartition t₀ ϑ) :
    (Δ.ptsFinset : Set ℝ) ⊆ Set.Icc t₀ ϑ := by
  intro t ht; obtain ⟨k, rfl⟩ := mem_ptsFinset.mp ht; exact Δ.pts_mem_Icc k

@[simp] theorem coe_ptsFinset (Δ : TimePartition t₀ ϑ) :
    (Δ.ptsFinset : Set ℝ) = Set.range Δ.pts := by
  ext t; simp only [Finset.mem_coe, mem_ptsFinset, Set.mem_range]

@[simp] theorem card_ptsFinset (Δ : TimePartition t₀ ϑ) : Δ.ptsFinset.card = Δ.steps + 1 := by
  classical
  rw [ptsFinset_def, Finset.card_image_of_injective _ Δ.strictMono.injective, Finset.card_fin]

/-- Constructs a `TimePartition t₀ ϑ` from any finite subset $S \subseteq [t_0, \vartheta]$
containing both endpoints $t_0 < \vartheta$, sorting $S$ in strictly increasing order via
`Finset.orderEmbOfFin`. -/
noncomputable def ofFinset (h : t₀ < ϑ) (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Set.Icc t₀ ϑ)
    (ht₀ : t₀ ∈ S) (hϑ : ϑ ∈ S) : TimePartition t₀ ϑ where
  steps := S.card - 1
  steps_pos := Nat.sub_pos_of_lt (Finset.one_lt_card_iff.mpr ⟨t₀, ϑ, ht₀, hϑ, h.ne⟩)
  pts := S.orderEmbOfFin
    (Nat.sub_add_cancel (Finset.one_lt_card_iff.mpr ⟨t₀, ϑ, ht₀, hϑ, h.ne⟩).le).symm
  pts_zero := by
    have hcard := (Nat.sub_add_cancel (Finset.one_lt_card_iff.mpr ⟨t₀, ϑ, ht₀, hϑ, h.ne⟩).le).symm
    have hz : (0 : Fin (S.card - 1 + 1)) = ⟨0, Nat.succ_pos _⟩ := rfl
    rw [hz, Finset.orderEmbOfFin_zero hcard (Nat.succ_pos _)]
    exact le_antisymm (Finset.min'_le S t₀ ht₀) (hS (Finset.min'_mem S ⟨t₀, ht₀⟩)).1
  pts_last := by
    have hcard := (Nat.sub_add_cancel (Finset.one_lt_card_iff.mpr ⟨t₀, ϑ, ht₀, hϑ, h.ne⟩).le).symm
    have hl : Fin.last (S.card - 1) =
        ⟨S.card - 1 + 1 - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ := rfl
    rw [hl, Finset.orderEmbOfFin_last hcard (Nat.succ_pos _)]
    exact le_antisymm (hS (Finset.max'_mem S ⟨ϑ, hϑ⟩)).2 (Finset.le_max' S ϑ hϑ)
  strictMono := (S.orderEmbOfFin _).strictMono

@[simp] theorem ofFinset_steps (h : t₀ < ϑ) (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Set.Icc t₀ ϑ)
    (ht₀ : t₀ ∈ S) (hϑ : ϑ ∈ S) : (ofFinset h S hS ht₀ hϑ).steps = S.card - 1 := by
  unfold ofFinset; rfl

/-- Evaluation of the sorted point tuple of `ofFinset`. -/
theorem ofFinset_pts (h : t₀ < ϑ) (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Set.Icc t₀ ϑ)
    (ht₀ : t₀ ∈ S) (hϑ : ϑ ∈ S) (hcard : S.card = (ofFinset h S hS ht₀ hϑ).steps + 1) :
    (ofFinset h S hS ht₀ hϑ).pts = S.orderEmbOfFin hcard := by
  unfold ofFinset; rfl

@[simp] theorem ptsFinset_ofFinset (h : t₀ < ϑ) (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Set.Icc t₀ ϑ)
    (ht₀ : t₀ ∈ S) (hϑ : ϑ ∈ S) : (ofFinset h S hS ht₀ hϑ).ptsFinset = S := by
  classical
  have hcard : S.card = (ofFinset h S hS ht₀ hϑ).steps + 1 := by
    rw [ofFinset_steps]
    exact (Nat.sub_add_cancel (Finset.one_lt_card_iff.mpr ⟨t₀, ϑ, ht₀, hϑ, h.ne⟩).le).symm
  rw [ptsFinset_def, ofFinset_pts h S hS ht₀ hϑ hcard]
  exact S.image_orderEmbOfFin_univ hcard

@[simp] theorem ofFinset_ptsFinset (Δ : TimePartition t₀ ϑ) (h : t₀ < ϑ)
    (hS : (Δ.ptsFinset : Set ℝ) ⊆ Set.Icc t₀ ϑ) (ht₀ : t₀ ∈ Δ.ptsFinset)
    (hϑ : ϑ ∈ Δ.ptsFinset) : ofFinset h Δ.ptsFinset hS ht₀ hϑ = Δ := by
  have hsteps : (ofFinset h Δ.ptsFinset hS ht₀ hϑ).steps = Δ.steps := by
    simp only [ofFinset_steps, card_ptsFinset, Nat.add_sub_cancel]
  have hcard : Δ.ptsFinset.card = Δ.steps + 1 := Δ.card_ptsFinset
  have hcard' : Δ.ptsFinset.card = (ofFinset h Δ.ptsFinset hS ht₀ hϑ).steps + 1 := by
    rw [hsteps, hcard]
  have huniq : Δ.pts = ⇑(Δ.ptsFinset.orderEmbOfFin hcard) :=
    Finset.orderEmbOfFin_unique hcard Δ.pts_mem_ptsFinset Δ.strictMono
  refine ext_pts hsteps fun k ↦ ?_
  rw [ofFinset_pts h Δ.ptsFinset hS ht₀ hϑ hcard', huniq]
  exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl

/-- Two partitions of $[t_0, \vartheta]$ are equal whenever their finite point sets coincide. -/
theorem ptsFinset_injective : Function.Injective (ptsFinset (t₀ := t₀) (ϑ := ϑ)) := by
  intro Δ₁ Δ₂ h
  have h₁ := ofFinset_ptsFinset Δ₁ Δ₁.lt_endpoints Δ₁.ptsFinset_subset_Icc
    Δ₁.t₀_mem_ptsFinset Δ₁.ϑ_mem_ptsFinset
  have h₂ := ofFinset_ptsFinset Δ₂ Δ₁.lt_endpoints
    (h ▸ Δ₁.ptsFinset_subset_Icc) (h ▸ Δ₁.t₀_mem_ptsFinset) (h ▸ Δ₁.ϑ_mem_ptsFinset)
  rw [← h₁, ← h₂]; simp only [h]

@[simp] theorem ptsFinset_inj {Δ₁ Δ₂ : TimePartition t₀ ϑ} :
    Δ₁.ptsFinset = Δ₂.ptsFinset ↔ Δ₁ = Δ₂ := ptsFinset_injective.eq_iff

/-- Canonical equivalence between finite subsets $S \subseteq [t_0, \vartheta]$ containing both
endpoints $t_0 < \vartheta$ and `TimePartition t₀ ϑ`. -/
noncomputable def finsetEquiv (h : t₀ < ϑ) :
    {S : Finset ℝ // (S : Set ℝ) ⊆ Set.Icc t₀ ϑ ∧ t₀ ∈ S ∧ ϑ ∈ S} ≃ TimePartition t₀ ϑ where
  toFun S := ofFinset h S.1 S.2.1 S.2.2.1 S.2.2.2
  invFun Δ := ⟨Δ.ptsFinset, Δ.ptsFinset_subset_Icc, Δ.t₀_mem_ptsFinset, Δ.ϑ_mem_ptsFinset⟩
  left_inv S := Subtype.ext (ptsFinset_ofFinset h S.1 S.2.1 S.2.2.1 S.2.2.2)
  right_inv Δ :=
    ofFinset_ptsFinset Δ h Δ.ptsFinset_subset_Icc Δ.t₀_mem_ptsFinset Δ.ϑ_mem_ptsFinset

@[simp] theorem finsetEquiv_apply (h : t₀ < ϑ)
    (S : {S : Finset ℝ // (S : Set ℝ) ⊆ Set.Icc t₀ ϑ ∧ t₀ ∈ S ∧ ϑ ∈ S}) :
    finsetEquiv h S = ofFinset h S.1 S.2.1 S.2.2.1 S.2.2.2 := by
  unfold finsetEquiv; rfl

@[simp] theorem finsetEquiv_symm_apply (h : t₀ < ϑ) (Δ : TimePartition t₀ ϑ) :
    ((finsetEquiv h).symm Δ).1 = Δ.ptsFinset := by
  unfold finsetEquiv; rfl

/-! ### 2. Prefix step intervals and discrete filtration $\mathcal{H}_\Delta$ -/

/-- The $i$-th prefix step subinterval $H_{i+1} = [\tau_0, \tau_{i+1}] \subseteq [t_0, \vartheta]$
indexed by $i \in \mathrm{Fin}\, n_\Delta$. -/
def stepInterval (Δ : TimePartition t₀ ϑ) (i : Fin Δ.steps) : Set (Set.Icc t₀ ϑ) :=
  prefixInterval t₀ ϑ (Δ.pts i.succ)

/-- Definitional unfolding of `stepInterval`. -/
theorem stepInterval_def (Δ : TimePartition t₀ ϑ) (i : Fin Δ.steps) :
    Δ.stepInterval i = prefixInterval t₀ ϑ (Δ.pts i.succ) := by
  unfold stepInterval; rfl

@[simp, grind =] theorem mem_stepInterval {Δ : TimePartition t₀ ϑ} {i : Fin Δ.steps}
    {t : Set.Icc t₀ ϑ} : t ∈ Δ.stepInterval i ↔ t.1 ≤ Δ.pts i.succ := mem_prefixInterval

/-- Monotonicity $i \le j \Rightarrow H_i \subseteq H_j$ of the prefix step intervals. -/
theorem stepInterval_mono (Δ : TimePartition t₀ ϑ) : Monotone Δ.stepInterval :=
  fun _ _ hij ↦ prefixInterval_mono (Δ.strictMono.monotone (Fin.succ_le_succ_iff.mpr hij))

@[simp] theorem stepInterval_subset_iff (Δ : TimePartition t₀ ϑ) {i j : Fin Δ.steps} :
    Δ.stepInterval i ⊆ Δ.stepInterval j ↔ i ≤ j := by
  rw [stepInterval_def, stepInterval_def, prefixInterval_subset_iff (Δ.pts_mem_Icc i.succ),
    Δ.strictMono.le_iff_le, Fin.succ_le_succ_iff]

@[simp] theorem stepInterval_eq_iff (Δ : TimePartition t₀ ϑ) {i j : Fin Δ.steps} :
    Δ.stepInterval i = Δ.stepInterval j ↔ i = j := by
  rw [stepInterval_def, stepInterval_def,
    prefixInterval_eq_iff (Δ.pts_mem_Icc i.succ) (Δ.pts_mem_Icc j.succ),
    Δ.strictMono.injective.eq_iff, Fin.succ_inj]

/-- Strict monotonicity $i < j \Rightarrow H_i \subsetneq H_j$ of the prefix step intervals. -/
theorem stepInterval_strictMono (Δ : TimePartition t₀ ϑ) : StrictMono Δ.stepInterval :=
  Δ.stepInterval_mono.strictMono_of_injective fun _ _ h ↦ Δ.stepInterval_eq_iff.mp h

/-- Every prefix step interval $H_i$ is nonempty. -/
theorem stepInterval_nonempty (Δ : TimePartition t₀ ϑ) (i : Fin Δ.steps) :
    (Δ.stepInterval i).Nonempty := prefixInterval_nonempty Δ.le_endpoints (Δ.t₀_le_pts i.succ)

/-- Every prefix step interval $H_i$ belongs to $\mathcal{T} = \{[t_0, \tau] : \tau \in T\}$. -/
theorem stepInterval_mem_intervalFiltration (Δ : TimePartition t₀ ϑ) (i : Fin Δ.steps) :
    Δ.stepInterval i ∈ intervalFiltration t₀ ϑ :=
  prefixInterval_mem_intervalFiltration (Δ.pts_mem_Icc i.succ)

/-- Terminal step interval $H_{n_\Delta} = [\tau_0, \vartheta]$ equals `Set.univ`. -/
@[simp] theorem stepInterval_last (Δ : TimePartition t₀ ϑ) :
    Δ.stepInterval ⟨Δ.steps - 1, Nat.sub_lt Δ.steps_pos Nat.one_pos⟩ = Set.univ := by
  have hlast : (⟨Δ.steps - 1, Nat.sub_lt Δ.steps_pos Nat.one_pos⟩ : Fin Δ.steps).succ =
      Fin.last Δ.steps := Fin.ext (Nat.sub_add_cancel Δ.steps_pos)
  rw [stepInterval_def, hlast, Δ.pts_last, prefixInterval_right]

/-- Discrete filtration $\mathcal{H}_\Delta = \{H_i = [\tau_0, \tau_i] : i \in 1..n_\Delta\}$. -/
def filtration (Δ : TimePartition t₀ ϑ) : Set (Set (Set.Icc t₀ ϑ)) := Set.range Δ.stepInterval

/-- Definitional unfolding of `filtration`. -/
theorem filtration_def (Δ : TimePartition t₀ ϑ) : Δ.filtration = Set.range Δ.stepInterval := by
  unfold filtration; rfl

@[simp, grind =] theorem mem_filtration {Δ : TimePartition t₀ ϑ} {A : Set (Set.Icc t₀ ϑ)} :
    A ∈ Δ.filtration ↔ ∃ i : Fin Δ.steps, Δ.stepInterval i = A := Iff.rfl

/-- Every prefix step interval $H_i$ belongs to `Δ.filtration`. -/
theorem stepInterval_mem_filtration (Δ : TimePartition t₀ ϑ) (i : Fin Δ.steps) :
    Δ.stepInterval i ∈ Δ.filtration := ⟨i, rfl⟩

/-- The full interval `Set.univ` belongs to `Δ.filtration`. -/
theorem univ_mem_filtration (Δ : TimePartition t₀ ϑ) :
    (Set.univ : Set (Set.Icc t₀ ϑ)) ∈ Δ.filtration :=
  Δ.stepInterval_last ▸
    Δ.stepInterval_mem_filtration ⟨Δ.steps - 1, Nat.sub_lt Δ.steps_pos Nat.one_pos⟩

/-- The discrete filtration $\mathcal{H}_\Delta$ is nonempty. -/
theorem filtration_nonempty (Δ : TimePartition t₀ ϑ) : Δ.filtration.Nonempty :=
  ⟨Set.univ, Δ.univ_mem_filtration⟩

/-- The discrete filtration $\mathcal{H}_\Delta$ is finite. -/
theorem filtration_finite (Δ : TimePartition t₀ ϑ) : Δ.filtration.Finite :=
  Finite.of_surjective (fun i : Fin Δ.steps ↦ (⟨Δ.stepInterval i, i, rfl⟩ : Δ.filtration))
    fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩

/-- Inclusion $\mathcal{H}_\Delta \subseteq \mathcal{T}$ of the discrete partition filtration into
the full interval filtration. -/
theorem filtration_subset_intervalFiltration (Δ : TimePartition t₀ ϑ) :
    Δ.filtration ⊆ intervalFiltration t₀ ϑ := by
  rintro _ ⟨i, rfl⟩; exact Δ.stepInterval_mem_intervalFiltration i

/-- Every observation set in $\mathcal{H}_\Delta$ is nonempty. -/
theorem nonempty_of_mem_filtration {Δ : TimePartition t₀ ϑ} {A : Set (Set.Icc t₀ ϑ)}
    (hA : A ∈ Δ.filtration) : A.Nonempty :=
  nonempty_of_mem_intervalFiltration (Δ.filtration_subset_intervalFiltration hA)

/-- The discrete filtration $\mathcal{H}_\Delta$ is a chain under set inclusion. -/
theorem isChain_filtration (Δ : TimePartition t₀ ϑ) : IsChain (· ⊆ ·) Δ.filtration :=
  (isChain_intervalFiltration t₀ ϑ).mono Δ.filtration_subset_intervalFiltration

/-- Non-anticipativity on $\mathcal{H}_\Delta$ is equivalent to non-anticipativity at each step
interval $H_i$. -/
theorem isNonAnticipativeOn_filtration_iff {X Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)}
    {Z : Set (Set.Icc t₀ ϑ → X)} (Δ : TimePartition t₀ ϑ) (z : ↥Ω → Set ↥Z) :
    IsNonAnticipativeOn Δ.filtration z ↔
      ∀ i : Fin Δ.steps, IsSingleNonAnticipative (Δ.stepInterval i) z :=
  isNonAnticipativeOn_range Δ.stepInterval z

/-- Partition refinement $\Delta_1 \subseteq \Delta_2$ implies inclusion of discrete filtrations
$\mathcal{H}_{\Delta_1} \subseteq \mathcal{H}_{\Delta_2}$. -/
theorem filtration_mono_of_ptsFinset_subset {Δ₁ Δ₂ : TimePartition t₀ ϑ}
    (h : Δ₁.ptsFinset ⊆ Δ₂.ptsFinset) : Δ₁.filtration ⊆ Δ₂.filtration := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨k, hk⟩ := mem_ptsFinset.mp (h (Δ₁.pts_mem_ptsFinset i.succ))
  have hk_ne : k ≠ 0 := by
    intro hk0; subst hk0
    have hlt : t₀ < Δ₁.pts i.succ := by
      simpa only [pts_zero] using Δ₁.strictMono (Fin.succ_pos i)
    rw [← hk, Δ₂.pts_zero] at hlt
    exact lt_irrefl t₀ hlt
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk_ne
  exact ⟨j, by rw [stepInterval_def, stepInterval_def, hk]⟩

end TimePartition

/-- A `TimePartition t₀ ϑ` exists if and only if $t_0 < \vartheta$. -/
theorem nonempty_timePartition_iff {t₀ ϑ : ℝ} : Nonempty (TimePartition t₀ ϑ) ↔ t₀ < ϑ :=
  ⟨fun ⟨Δ⟩ ↦ Δ.lt_endpoints, fun h ↦ ⟨TimePartition.twoPoint h⟩⟩

end TimePartition

/-! ### 3. Step-by-step compatible disturbance and trajectory-set tuple spaces -/

section StepSpaces

variable {t₀ ϑ : ℝ}

/-- The set $\Omega_\Delta \subseteq \Omega^{n_\Delta}$ of step-by-step compatible disturbance
tuples $(\omega_i)_{i=1}^{n_\Delta}$ satisfying $\omega_i|_{H_i} = \omega_{i+1}|_{H_i}$ for each
$1 \le i < n_\Delta$. -/
def disturbanceTuples {Y : Type*} (Ω : Set (Set.Icc t₀ ϑ → Y)) (Δ : TimePartition t₀ ϑ) :
    Set (Fin Δ.steps → ↥Ω) :=
  {ωs | ∀ (i : ℕ) (hi : i + 1 < Δ.steps),
    (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩).domRestrict (ωs ⟨i, Nat.lt_of_succ_lt hi⟩).1 =
      (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩).domRestrict (ωs ⟨i + 1, hi⟩).1}

/-- Definitional unfolding of `disturbanceTuples`. -/
theorem disturbanceTuples_def {Y : Type*} (Ω : Set (Set.Icc t₀ ϑ → Y)) (Δ : TimePartition t₀ ϑ) :
    disturbanceTuples Ω Δ =
      {ωs | ∀ (i : ℕ) (hi : i + 1 < Δ.steps),
        (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩).domRestrict (ωs ⟨i, Nat.lt_of_succ_lt hi⟩).1 =
          (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩).domRestrict (ωs ⟨i + 1, hi⟩).1} := by
  unfold disturbanceTuples; rfl

@[simp, grind =] theorem mem_disturbanceTuples {Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)}
    {Δ : TimePartition t₀ ϑ} {ωs : Fin Δ.steps → ↥Ω} :
    ωs ∈ disturbanceTuples Ω Δ ↔
      ∀ (i : ℕ) (hi : i + 1 < Δ.steps),
        (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩).domRestrict (ωs ⟨i, Nat.lt_of_succ_lt hi⟩).1 =
          (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩).domRestrict (ωs ⟨i + 1, hi⟩).1 := Iff.rfl

@[simp high] theorem const_mem_disturbanceTuples {Y : Type*} (Ω : Set (Set.Icc t₀ ϑ → Y))
    (Δ : TimePartition t₀ ϑ) (ω : ↥Ω) :
    (fun _ : Fin Δ.steps ↦ ω) ∈ disturbanceTuples Ω Δ := fun _ _ ↦ rfl

/-- Any tuple reconstructing $\bar\omega \in \Omega$ via $\omega_i|_{H_i} = \bar\omega|_{H_i}$
belongs to `disturbanceTuples Ω Δ`. -/
theorem reconstruct_mem_disturbanceTuples {Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)}
    {Δ : TimePartition t₀ ϑ} {ω_bar : ↥Ω} {ωs : Fin Δ.steps → ↥Ω}
    (hrec : ∀ i : Fin Δ.steps,
      (Δ.stepInterval i).domRestrict (ωs i).1 = (Δ.stepInterval i).domRestrict ω_bar.1) :
    ωs ∈ disturbanceTuples Ω Δ := fun i hi ↦
  (hrec ⟨i, Nat.lt_of_succ_lt hi⟩).trans
    (restrict_eq_of_subset (Δ.stepInterval_mono (Nat.le_succ i)) (hrec ⟨i + 1, hi⟩)).symm

/-- Extends a partial $(k + 1)$-tuple $(\omega_0, \dots, \omega_k) \in \Omega^{k+1}$ to all
$n_\Delta$ steps of $\Delta$ by repeating $\omega_k$ for all steps $j > k$. -/
def extendPrefixTuple {Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)} (Δ : TimePartition t₀ ϑ) {k : ℕ}
    (ωs : Fin (k + 1) → ↥Ω) : Fin Δ.steps → ↥Ω :=
  fun j ↦ if hj : j.1 ≤ k then ωs ⟨j.1, Nat.lt_succ_of_le hj⟩ else ωs ⟨k, Nat.lt_succ_self k⟩

/-- Definitional unfolding of `extendPrefixTuple`. -/
theorem extendPrefixTuple_def {Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)} (Δ : TimePartition t₀ ϑ)
    {k : ℕ} (ωs : Fin (k + 1) → ↥Ω) :
    extendPrefixTuple Δ ωs = fun j ↦
      if hj : j.1 ≤ k then ωs ⟨j.1, Nat.lt_succ_of_le hj⟩
      else ωs ⟨k, Nat.lt_succ_self k⟩ := by
  unfold extendPrefixTuple; rfl

@[simp] theorem extendPrefixTuple_apply_le {Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)}
    (Δ : TimePartition t₀ ϑ) {k : ℕ} (ωs : Fin (k + 1) → ↥Ω) {j : Fin Δ.steps} (hj : j.1 ≤ k) :
    extendPrefixTuple Δ ωs j = ωs ⟨j.1, Nat.lt_succ_of_le hj⟩ := by
  simp only [extendPrefixTuple_def, hj, ↓reduceDIte]

@[simp] theorem extendPrefixTuple_apply_gt {Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)}
    (Δ : TimePartition t₀ ϑ) {k : ℕ} (ωs : Fin (k + 1) → ↥Ω) {j : Fin Δ.steps} (hj : k < j.1) :
    extendPrefixTuple Δ ωs j = ωs ⟨k, Nat.lt_succ_self k⟩ := by
  have hnot : ¬ j.1 ≤ k := not_le.mpr hj
  simp only [extendPrefixTuple_def, hnot, ↓reduceDIte]

/-- Repeating $\omega_k$ extends an adjacently compatible $(k+1)$-tuple into `disturbanceTuples`. -/
theorem extendPrefixTuple_mem_disturbanceTuples {Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)}
    {Δ : TimePartition t₀ ϑ} {k : ℕ} (hk : k < Δ.steps) {ωs : Fin (k + 1) → ↥Ω}
    (hcompat : ∀ (i : ℕ) (hi : i < k),
      (Δ.stepInterval ⟨i, hi.trans hk⟩).domRestrict (ωs ⟨i, Nat.lt_succ_of_lt hi⟩).1 =
        (Δ.stepInterval ⟨i, hi.trans hk⟩).domRestrict (ωs ⟨i + 1, Nat.succ_lt_succ hi⟩).1) :
    extendPrefixTuple Δ ωs ∈ disturbanceTuples Ω Δ := by
  intro i hi
  by_cases hik : i < k
  · rw [extendPrefixTuple_apply_le Δ ωs (j := ⟨i, Nat.lt_of_succ_lt hi⟩) hik.le,
      extendPrefixTuple_apply_le Δ ωs (j := ⟨i + 1, hi⟩) hik]
    exact hcompat i hik
  · have hki : k ≤ i := not_lt.mp hik
    have h1 : extendPrefixTuple Δ ωs ⟨i, Nat.lt_of_succ_lt hi⟩ = ωs ⟨k, Nat.lt_succ_self k⟩ := by
      rcases eq_or_lt_of_le hki with rfl | hlt
      · exact extendPrefixTuple_apply_le Δ ωs le_rfl
      · exact extendPrefixTuple_apply_gt Δ ωs hlt
    rw [h1, extendPrefixTuple_apply_gt Δ ωs (Nat.lt_succ_of_le hki)]

/-- Two-piece disturbance tuple equal to $\omega$ on $i \le m$ and $\omega'$ on $i > m$. -/
def spliceDisturbanceTuple {Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)} (Δ : TimePartition t₀ ϑ)
    (m : Fin Δ.steps) (ω ω' : ↥Ω) : Fin Δ.steps → ↥Ω := fun i ↦ if i ≤ m then ω else ω'

/-- Definitional unfolding of `spliceDisturbanceTuple`. -/
theorem spliceDisturbanceTuple_def {Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)}
    (Δ : TimePartition t₀ ϑ) (m : Fin Δ.steps) (ω ω' : ↥Ω) :
    spliceDisturbanceTuple Δ m ω ω' = fun i ↦ if i ≤ m then ω else ω' := by
  unfold spliceDisturbanceTuple; rfl

@[simp] theorem spliceDisturbanceTuple_of_le {Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)}
    {Δ : TimePartition t₀ ϑ} {m i : Fin Δ.steps} (h : i ≤ m) (ω ω' : ↥Ω) :
    spliceDisturbanceTuple Δ m ω ω' i = ω := by
  simp only [spliceDisturbanceTuple_def, h, ↓reduceIte]

@[simp] theorem spliceDisturbanceTuple_of_lt {Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)}
    {Δ : TimePartition t₀ ϑ} {m i : Fin Δ.steps} (h : m < i) (ω ω' : ↥Ω) :
    spliceDisturbanceTuple Δ m ω ω' i = ω' := by
  have hnot : ¬ i ≤ m := not_le.mpr h
  simp only [spliceDisturbanceTuple_def, hnot, ↓reduceIte]

/-- Whenever $\omega|_{H_m} = \omega'|_{H_m}$, `spliceDisturbanceTuple Δ m ω ω'` belongs to
`disturbanceTuples Ω Δ`. -/
theorem spliceDisturbanceTuple_mem_disturbanceTuples {Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)}
    {Δ : TimePartition t₀ ϑ} {m : Fin Δ.steps} {ω ω' : ↥Ω}
    (h : (Δ.stepInterval m).domRestrict ω.1 = (Δ.stepInterval m).domRestrict ω'.1) :
    spliceDisturbanceTuple Δ m ω ω' ∈ disturbanceTuples Ω Δ := by
  intro i hi
  let i₀ : Fin Δ.steps := ⟨i, Nat.lt_of_succ_lt hi⟩
  let i₁ : Fin Δ.steps := ⟨i + 1, hi⟩
  by_cases h₁ : i₁ ≤ m
  · rw [spliceDisturbanceTuple_of_le (le_trans (Nat.le_succ i) h₁),
      spliceDisturbanceTuple_of_le h₁]
  · have hm_lt_i₁ : m < i₁ := not_le.mp h₁
    by_cases h₀ : i₀ ≤ m
    · have hi₀_eq : i₀ = m := Fin.ext (Nat.le_antisymm h₀ (Nat.le_of_lt_succ hm_lt_i₁))
      subst hi₀_eq
      rw [spliceDisturbanceTuple_of_le le_rfl, spliceDisturbanceTuple_of_lt hm_lt_i₁]; exact h
    · rw [spliceDisturbanceTuple_of_lt (not_le.mp h₀), spliceDisturbanceTuple_of_lt hm_lt_i₁]

/-- For `ωs ∈ disturbanceTuples Ω Δ` and $i \le j$, $\omega_i$ and $\omega_j$ agree on $H_i$. -/
theorem mem_disturbanceTuples_of_le {Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)}
    {Δ : TimePartition t₀ ϑ} {ωs : Fin Δ.steps → ↥Ω} (h : ωs ∈ disturbanceTuples Ω Δ)
    {i j : Fin Δ.steps} (hij : i ≤ j) :
    (Δ.stepInterval i).domRestrict (ωs i).1 = (Δ.stepInterval i).domRestrict (ωs j).1 := by
  have hstep : ∀ (d : ℕ) (had : i.1 + d < Δ.steps),
      (Δ.stepInterval i).domRestrict (ωs i).1 =
        (Δ.stepInterval i).domRestrict (ωs ⟨i.1 + d, had⟩).1 := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro had
      have had₀ : i.1 + d < Δ.steps := Nat.lt_of_succ_lt had
      exact (ih had₀).trans (restrict_eq_of_subset
        (Δ.stepInterval_mono (Nat.le_add_right i.1 d)) (h (i.1 + d) had))
  have hadd : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le hij
  have had : i.1 + (j.1 - i.1) < Δ.steps := hadd.symm ▸ j.2
  have hj_eq : (⟨i.1 + (j.1 - i.1), had⟩ : Fin Δ.steps) = j := Fin.ext hadd
  simpa only [hj_eq] using hstep (j.1 - i.1) had

/-- Pairwise minimum characterization of $\Omega_\Delta$ via agreement on $H_{\min(i,j)}$. -/
theorem mem_disturbanceTuples_iff_min {Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)}
    {Δ : TimePartition t₀ ϑ} {ωs : Fin Δ.steps → ↥Ω} :
    ωs ∈ disturbanceTuples Ω Δ ↔
      ∀ i j : Fin Δ.steps,
        (Δ.stepInterval (min i j)).domRestrict (ωs i).1 =
          (Δ.stepInterval (min i j)).domRestrict (ωs j).1 := by
  refine ⟨fun h i j ↦ ?_, fun h i hi ↦ ?_⟩
  · rcases le_total i j with hij | hji
    · rw [min_eq_left hij]; exact mem_disturbanceTuples_of_le h hij
    · rw [min_eq_right hji]; exact (mem_disturbanceTuples_of_le h hji).symm
  · let i₀ : Fin Δ.steps := ⟨i, Nat.lt_of_succ_lt hi⟩
    let i₁ : Fin Δ.steps := ⟨i + 1, hi⟩
    have hmin : min i₀ i₁ = i₀ := min_eq_left (Nat.le_succ i)
    have h' := h i₀ i₁; revert h'; rw [hmin]; exact id

/-- The set $\mathrm{Z}_\Delta \subseteq \mathcal{P}'(Z)^{n_\Delta}$ of step-by-step compatible
nonempty trajectory-set tuples $(\beta_i)_{i=1}^{n_\Delta}$. -/
def trajectorySetTuples {X : Type*} (Z : Set (Set.Icc t₀ ϑ → X)) (Δ : TimePartition t₀ ϑ) :
    Set (Fin Δ.steps → Set ↥Z) :=
  {βs | (∀ i : Fin Δ.steps, (βs i).Nonempty) ∧
    ∀ (i : ℕ) (hi : i + 1 < Δ.steps),
      restrictFunctions (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩)
          (βs ⟨i, Nat.lt_of_succ_lt hi⟩) =
        restrictFunctions (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩) (βs ⟨i + 1, hi⟩)}

/-- Definitional unfolding of `trajectorySetTuples`. -/
theorem trajectorySetTuples_def {X : Type*} (Z : Set (Set.Icc t₀ ϑ → X))
    (Δ : TimePartition t₀ ϑ) :
    trajectorySetTuples Z Δ =
      {βs | (∀ i : Fin Δ.steps, (βs i).Nonempty) ∧
        ∀ (i : ℕ) (hi : i + 1 < Δ.steps),
          restrictFunctions (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩)
              (βs ⟨i, Nat.lt_of_succ_lt hi⟩) =
            restrictFunctions (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩) (βs ⟨i + 1, hi⟩)} := by
  unfold trajectorySetTuples; rfl

@[simp, grind =] theorem mem_trajectorySetTuples {X : Type*} {Z : Set (Set.Icc t₀ ϑ → X)}
    {Δ : TimePartition t₀ ϑ} {βs : Fin Δ.steps → Set ↥Z} :
    βs ∈ trajectorySetTuples Z Δ ↔
      (∀ i : Fin Δ.steps, (βs i).Nonempty) ∧
        ∀ (i : ℕ) (hi : i + 1 < Δ.steps),
          restrictFunctions (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩)
              (βs ⟨i, Nat.lt_of_succ_lt hi⟩) =
            restrictFunctions (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩) (βs ⟨i + 1, hi⟩) :=
  Iff.rfl

/-- Every constant tuple with nonempty value belongs to `trajectorySetTuples Z Δ`. -/
theorem const_mem_trajectorySetTuples {X : Type*} (Z : Set (Set.Icc t₀ ϑ → X))
    (Δ : TimePartition t₀ ϑ) {S : Set ↥Z} (hS : S.Nonempty) :
    (fun _ : Fin Δ.steps ↦ S) ∈ trajectorySetTuples Z Δ := ⟨fun _ ↦ hS, fun _ _ ↦ rfl⟩

/-- For `βs ∈ trajectorySetTuples Z Δ` and $i \le j$, $\beta_i$ and $\beta_j$ have identical
restrictions to $H_i$. -/
theorem mem_trajectorySetTuples_of_le {X : Type*} {Z : Set (Set.Icc t₀ ϑ → X)}
    {Δ : TimePartition t₀ ϑ} {βs : Fin Δ.steps → Set ↥Z} (h : βs ∈ trajectorySetTuples Z Δ)
    {i j : Fin Δ.steps} (hij : i ≤ j) :
    restrictFunctions (Δ.stepInterval i) (βs i) = restrictFunctions (Δ.stepInterval i) (βs j) := by
  have hstep : ∀ (d : ℕ) (had : i.1 + d < Δ.steps),
      restrictFunctions (Δ.stepInterval i) (βs i) =
        restrictFunctions (Δ.stepInterval i) (βs ⟨i.1 + d, had⟩) := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro had
      have had₀ : i.1 + d < Δ.steps := Nat.lt_of_succ_lt had
      exact (ih had₀).trans (restrictFunctions_eq_of_subset
        (Δ.stepInterval_mono (Nat.le_add_right i.1 d)) (h.2 (i.1 + d) had))
  have hadd : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le hij
  have had : i.1 + (j.1 - i.1) < Δ.steps := hadd.symm ▸ j.2
  have hj_eq : (⟨i.1 + (j.1 - i.1), had⟩ : Fin Δ.steps) = j := Fin.ext hadd
  simpa only [hj_eq] using hstep (j.1 - i.1) had

/-- Pairwise minimum characterization of $\mathrm{Z}_\Delta$: a tuple of trajectory sets belongs
to `trajectorySetTuples Z Δ` if and only if each component is nonempty and
$\llparenthesis \beta_i \mid H_{\min(i,j)} \rrparenthesis =
\llparenthesis \beta_j \mid H_{\min(i,j)} \rrparenthesis$ for all $i, j \in 1..n_\Delta$. -/
theorem mem_trajectorySetTuples_iff_min {X : Type*} {Z : Set (Set.Icc t₀ ϑ → X)}
    {Δ : TimePartition t₀ ϑ} {βs : Fin Δ.steps → Set ↥Z} :
    βs ∈ trajectorySetTuples Z Δ ↔
      (∀ i : Fin Δ.steps, (βs i).Nonempty) ∧
        ∀ i j : Fin Δ.steps,
          restrictFunctions (Δ.stepInterval (min i j)) (βs i) =
            restrictFunctions (Δ.stepInterval (min i j)) (βs j) := by
  refine ⟨fun h ↦ ⟨h.1, fun i j ↦ ?_⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun i hi ↦ ?_⟩⟩
  · rcases le_total i j with hij | hji
    · rw [min_eq_left hij]; exact mem_trajectorySetTuples_of_le h hij
    · rw [min_eq_right hji]; exact (mem_trajectorySetTuples_of_le h hji).symm
  · let i₀ : Fin Δ.steps := ⟨i, Nat.lt_of_succ_lt hi⟩
    let i₁ : Fin Δ.steps := ⟨i + 1, hi⟩
    have hmin : min i₀ i₁ = i₀ := min_eq_left (Nat.le_succ i)
    have h' := h i₀ i₁; revert h'; rw [hmin]; exact id

end StepSpaces

/-! ### 4. Step-by-step feasibility, inductive selection, and multiselector equivalence -/

section Feasibility

variable {t₀ ϑ : ℝ} {X Y : Type*} {Ω : Set (Set.Icc t₀ ϑ → Y)} {Z : Set (Set.Icc t₀ ϑ → X)}

/-- A tuple $\phi = (\phi_i)_{i=1}^{n_\Delta}$ witnesses feasibility of $(\alpha, \Delta)$ if
$\phi_i \sqsubseteq \alpha$ and $(\phi_i(\omega_i))_{i=1}^{n_\Delta} \in \mathrm{Z}_\Delta$ for all
$(\omega_i)_{i=1}^{n_\Delta} \in \Omega_\Delta$. -/
def IsStepByStepWitness (α : ↥Ω → Set ↥Z) (Δ : TimePartition t₀ ϑ)
    (φ : Fin Δ.steps → ↥Ω → Set ↥Z) : Prop :=
  (∀ i : Fin Δ.steps, φ i ≤ α) ∧
    ∀ ωs ∈ disturbanceTuples Ω Δ, (fun i ↦ φ i (ωs i)) ∈ trajectorySetTuples Z Δ

/-- Definitional characterization of `IsStepByStepWitness`. -/
theorem isStepByStepWitness_def (α : ↥Ω → Set ↥Z) (Δ : TimePartition t₀ ϑ)
    (φ : Fin Δ.steps → ↥Ω → Set ↥Z) :
    IsStepByStepWitness α Δ φ ↔
      (∀ i : Fin Δ.steps, φ i ≤ α) ∧
        ∀ ωs ∈ disturbanceTuples Ω Δ, (fun i ↦ φ i (ωs i)) ∈ trajectorySetTuples Z Δ := Iff.rfl

/-- Conditions $(\alpha, \Delta)$ are feasible if some tuple of multiselectors of $\alpha$ maps
$\Omega_\Delta$ into $\mathrm{Z}_\Delta$. -/
def IsStepByStepFeasible (α : ↥Ω → Set ↥Z) (Δ : TimePartition t₀ ϑ) : Prop :=
  ∃ φ : Fin Δ.steps → ↥Ω → Set ↥Z, IsStepByStepWitness α Δ φ

/-- Definitional characterization of `IsStepByStepFeasible`. -/
theorem isStepByStepFeasible_def (α : ↥Ω → Set ↥Z) (Δ : TimePartition t₀ ϑ) :
    IsStepByStepFeasible α Δ ↔ ∃ φ : Fin Δ.steps → ↥Ω → Set ↥Z, IsStepByStepWitness α Δ φ :=
  Iff.rfl

/-- Any witness `φ` certifies `IsStepByStepFeasible α Δ`. -/
theorem IsStepByStepWitness.isStepByStepFeasible {α : ↥Ω → Set ↥Z} {Δ : TimePartition t₀ ϑ}
    {φ : Fin Δ.steps → ↥Ω → Set ↥Z} (hφ : IsStepByStepWitness α Δ φ) :
    IsStepByStepFeasible α Δ := ⟨φ, hφ⟩

/-- Monotonicity of `IsStepByStepWitness` in the target multifunction $\alpha$. -/
theorem IsStepByStepWitness.mono_left {α β : ↥Ω → Set ↥Z} {Δ : TimePartition t₀ ϑ}
    {φ : Fin Δ.steps → ↥Ω → Set ↥Z} (hαβ : α ≤ β) (hφ : IsStepByStepWitness α Δ φ) :
    IsStepByStepWitness β Δ φ := ⟨fun i ↦ (hφ.1 i).trans hαβ, hφ.2⟩

/-- Monotonicity of `IsStepByStepFeasible` in the target multifunction $\alpha$. -/
theorem IsStepByStepFeasible.mono_left {α β : ↥Ω → Set ↥Z} {Δ : TimePartition t₀ ϑ}
    (hαβ : α ≤ β) (h : IsStepByStepFeasible α Δ) : IsStepByStepFeasible β Δ :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ.mono_left hαβ⟩

/-- Every component $\phi_i$ of a step-by-step witness takes nonempty values on $\Omega$. -/
theorem IsStepByStepWitness.nonempty_apply {α : ↥Ω → Set ↥Z} {Δ : TimePartition t₀ ϑ}
    {φ : Fin Δ.steps → ↥Ω → Set ↥Z} (hφ : IsStepByStepWitness α Δ φ) (i : Fin Δ.steps) (ω : ↥Ω) :
    (φ i ω).Nonempty := (hφ.2 (fun _ ↦ ω) (const_mem_disturbanceTuples Ω Δ ω)).1 i

/-- Every component multifunction $\phi_i$ of a step-by-step witness has full effective domain. -/
theorem IsStepByStepWitness.effectiveDom_eq_univ {α : ↥Ω → Set ↥Z} {Δ : TimePartition t₀ ϑ}
    {φ : Fin Δ.steps → ↥Ω → Set ↥Z} (hφ : IsStepByStepWitness α Δ φ) (i : Fin Δ.steps) :
    effectiveDom (φ i) = Set.univ := effectiveDom_eq_univ_iff.mpr (hφ.nonempty_apply i)

/-- Single inductive step: given $h_k \in \phi_k(\omega_k)$ and $\omega'|_{H_k} = \omega_k|_{H_k}$,
there exists $h_{k+1} \in \phi_{k+1}(\omega') \cap Z(h_k \mid H_k)$. -/
theorem IsStepByStepWitness.next_step_nonempty {α : ↥Ω → Set ↥Z} {Δ : TimePartition t₀ ϑ}
    {φ : Fin Δ.steps → ↥Ω → Set ↥Z} (hφ : IsStepByStepWitness α Δ φ) {k : ℕ} (hk : k + 1 < Δ.steps)
    {ω_k ω' : ↥Ω} {h_k : ↥Z} (hh_k : h_k ∈ φ ⟨k, Nat.lt_of_succ_lt hk⟩ ω_k)
    (hω : (Δ.stepInterval ⟨k, Nat.lt_of_succ_lt hk⟩).domRestrict ω'.1 =
      (Δ.stepInterval ⟨k, Nat.lt_of_succ_lt hk⟩).domRestrict ω_k.1) :
    (φ ⟨k + 1, hk⟩ ω' ∩
      trajectoryGerm (Δ.stepInterval ⟨k, Nat.lt_of_succ_lt hk⟩) h_k).Nonempty := by
  let k₀ : Fin Δ.steps := ⟨k, Nat.lt_of_succ_lt hk⟩
  let k₁ : Fin Δ.steps := ⟨k + 1, hk⟩
  let ωs : Fin Δ.steps → ↥Ω := spliceDisturbanceTuple Δ k₀ ω_k ω'
  have hZ : restrictFunctions (Δ.stepInterval k₀) (φ k₀ (ωs k₀)) =
      restrictFunctions (Δ.stepInterval k₀) (φ k₁ (ωs k₁)) :=
    (hφ.2 ωs (spliceDisturbanceTuple_mem_disturbanceTuples hω.symm)).2 k hk
  have hk₀_lt : k₀ < k₁ := Nat.lt_succ_self k
  rw [show ωs k₀ = ω_k from spliceDisturbanceTuple_of_le le_rfl ω_k ω',
    show ωs k₁ = ω' from spliceDisturbanceTuple_of_lt hk₀_lt ω_k ω'] at hZ
  exact inter_trajectoryGerm_nonempty_iff.mpr (hZ ▸ restrict_mem_restrictFunctions hh_k)

/-- Single inductive step for a compatible $(k + 2)$-prefix disturbance tuple via
`extendPrefixTuple`. -/
theorem IsStepByStepWitness.next_step_nonempty_of_prefix {α : ↥Ω → Set ↥Z}
    {Δ : TimePartition t₀ ϑ} {φ : Fin Δ.steps → ↥Ω → Set ↥Z}
    (hφ : IsStepByStepWitness α Δ φ) {k : ℕ} (hk : k + 1 < Δ.steps) {ωs : Fin (k + 2) → ↥Ω}
    {h_k : ↥Z} (hcompat : ∀ (i : ℕ) (hi : i < k + 1),
      (Δ.stepInterval ⟨i, hi.trans hk⟩).domRestrict (ωs ⟨i, Nat.lt_succ_of_lt hi⟩).1 =
        (Δ.stepInterval ⟨i, hi.trans hk⟩).domRestrict (ωs ⟨i + 1, Nat.succ_lt_succ hi⟩).1)
    (hh_k : h_k ∈ φ ⟨k, Nat.lt_of_succ_lt hk⟩
      (ωs ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩)) :
    (φ ⟨k + 1, hk⟩ (ωs ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) ∩
      trajectoryGerm (Δ.stepInterval ⟨k, Nat.lt_of_succ_lt hk⟩) h_k).Nonempty := by
  let k₀ : Fin Δ.steps := ⟨k, Nat.lt_of_succ_lt hk⟩
  let k₁ : Fin Δ.steps := ⟨k + 1, hk⟩
  have hZ : restrictFunctions (Δ.stepInterval k₀) (φ k₀ (extendPrefixTuple Δ ωs k₀)) =
      restrictFunctions (Δ.stepInterval k₀) (φ k₁ (extendPrefixTuple Δ ωs k₁)) :=
    (hφ.2 (extendPrefixTuple Δ ωs) (extendPrefixTuple_mem_disturbanceTuples hk hcompat)).2 k hk
  rw [extendPrefixTuple_apply_le Δ ωs (j := k₀) (Nat.le_succ k),
    extendPrefixTuple_apply_le Δ ωs (j := k₁) le_rfl] at hZ
  exact inter_trajectoryGerm_nonempty_iff.mpr (hZ ▸ restrict_mem_restrictFunctions hh_k)

/-- Full $n_\Delta$-step inductive selection: for every `ωs ∈ disturbanceTuples Ω Δ`, a witness `φ`
admits trajectories `hs i ∈ φ i (ωs i)` satisfying `hs (i+1)|_{H_i} = hs i|_{H_i}`. -/
theorem IsStepByStepWitness.exists_compatible_trajectories_of_mem_disturbanceTuples
    {α : ↥Ω → Set ↥Z} {Δ : TimePartition t₀ ϑ} {φ : Fin Δ.steps → ↥Ω → Set ↥Z}
    (hφ : IsStepByStepWitness α Δ φ) {ωs : Fin Δ.steps → ↥Ω} (hωs : ωs ∈ disturbanceTuples Ω Δ) :
    ∃ hs : Fin Δ.steps → ↥Z, (∀ i : Fin Δ.steps, hs i ∈ φ i (ωs i)) ∧
      ∀ (i : ℕ) (hi : i + 1 < Δ.steps),
        (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩).domRestrict (hs ⟨i + 1, hi⟩).1 =
          (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩).domRestrict
            (hs ⟨i, Nat.lt_of_succ_lt hi⟩).1 := by
  have hind : ∀ (k : ℕ) (hk : k < Δ.steps), ∃ hs : Fin (k + 1) → ↥Z,
      (∀ j : Fin (k + 1), hs j ∈ φ ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) hk⟩
          (ωs ⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) hk⟩)) ∧
      ∀ (i : ℕ) (hi : i < k),
        (Δ.stepInterval ⟨i, hi.trans hk⟩).domRestrict (hs ⟨i + 1, Nat.succ_lt_succ hi⟩).1 =
          (Δ.stepInterval ⟨i, hi.trans hk⟩).domRestrict (hs ⟨i, Nat.lt_succ_of_lt hi⟩).1 := by
    intro k; induction k with
    | zero =>
      intro hk; obtain ⟨h₀, hh₀⟩ := hφ.nonempty_apply ⟨0, hk⟩ (ωs ⟨0, hk⟩)
      refine ⟨fun _ ↦ h₀, fun j ↦ ?_, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
      have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
      simpa only [hj0] using hh₀
    | succ k ih =>
      intro hk
      obtain ⟨hs_prev, hmem_prev, hcompat_prev⟩ := ih (Nat.lt_of_succ_lt hk)
      obtain ⟨h_next, hh_next, hgerm⟩ :=
        hφ.next_step_nonempty hk (hmem_prev ⟨k, Nat.lt_succ_self k⟩) (hωs k hk).symm
      refine ⟨fun j ↦ if hj : j.1 < k + 1 then hs_prev ⟨j.1, hj⟩ else h_next, ?_, ?_⟩
      · intro j; by_cases hj : j.1 < k + 1
        · simp only [hj, ↓reduceDIte]; exact hmem_prev ⟨j.1, hj⟩
        · simp only [hj, ↓reduceDIte]
          have hjeq : j.1 = k + 1 := by omega
          have hfin : (⟨j.1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.2) hk⟩ : Fin Δ.steps) =
              ⟨k + 1, hk⟩ := Fin.ext hjeq
          simpa only [hfin] using hh_next
      · intro i hi; by_cases hik : i < k
        · have hi1 : i + 1 < k + 1 := Nat.succ_lt_succ hik
          have hi0 : i < k + 1 := Nat.lt_succ_of_lt hik
          simp only [hi1, hi0, ↓reduceDIte]; exact hcompat_prev i hik
        · have hieq : i = k := by omega
          subst i
          have hi1 : ¬ (k + 1 < k + 1) := lt_irrefl (k + 1)
          have hi0 : k < k + 1 := Nat.lt_succ_self k
          simp only [hi1, hi0, ↓reduceDIte]; exact mem_trajectoryGerm.mp hgerm
  obtain ⟨hs₀, hmem₀, hcompat₀⟩ := hind (Δ.steps - 1) (Nat.sub_lt Δ.steps_pos Nat.one_pos)
  have hlen : Δ.steps - 1 + 1 = Δ.steps := Nat.sub_add_cancel Δ.steps_pos
  exact ⟨fun i ↦ hs₀ (Fin.cast hlen.symm i), fun i ↦ hmem₀ (Fin.cast hlen.symm i),
    fun i hi ↦ hcompat₀ i (by omega)⟩

/-- Step-by-step response against $\bar\omega \in \Omega$: for any `ωs` reconstructing $\bar\omega$
via $\omega_i|_{H_i} = \bar\omega|_{H_i}$, a witness `φ` yields compatible trajectories
$h_i \in \phi_i(\omega_i) \subseteq \alpha(\omega_i)$ with $h_{n_\Delta} \in \alpha(\bar\omega)$. -/
theorem IsStepByStepWitness.exists_compatible_trajectories {α : ↥Ω → Set ↥Z}
    {Δ : TimePartition t₀ ϑ} {φ : Fin Δ.steps → ↥Ω → Set ↥Z}
    (hφ : IsStepByStepWitness α Δ φ) (ω_bar : ↥Ω) (ωs : Fin Δ.steps → ↥Ω)
    (hrec : ∀ i : Fin Δ.steps,
      (Δ.stepInterval i).domRestrict (ωs i).1 = (Δ.stepInterval i).domRestrict ω_bar.1) :
    ∃ hs : Fin Δ.steps → ↥Z,
      (∀ i : Fin Δ.steps, hs i ∈ φ i (ωs i)) ∧ (∀ i : Fin Δ.steps, hs i ∈ α (ωs i)) ∧
        (∀ (i : ℕ) (hi : i + 1 < Δ.steps),
          (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩).domRestrict (hs ⟨i + 1, hi⟩).1 =
            (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩).domRestrict
              (hs ⟨i, Nat.lt_of_succ_lt hi⟩).1) ∧
        hs ⟨Δ.steps - 1, Nat.sub_lt Δ.steps_pos Nat.one_pos⟩ ∈ α ω_bar := by
  obtain ⟨hs, hmem, hcompat⟩ := hφ.exists_compatible_trajectories_of_mem_disturbanceTuples
    (reconstruct_mem_disturbanceTuples hrec)
  let lastIdx : Fin Δ.steps := ⟨Δ.steps - 1, Nat.sub_lt Δ.steps_pos Nat.one_pos⟩
  have huniv := hrec lastIdx; rw [Δ.stepInterval_last] at huniv
  exact ⟨hs, hmem, fun i ↦ hφ.1 i (ωs i) (hmem i), hcompat,
    eq_of_univ_restrict_eq huniv ▸ hφ.1 lastIdx (ωs lastIdx) (hmem lastIdx)⟩

/-- If $(\alpha, \Delta)$ is feasible, some uniform witness `φ` realizes coherent step-by-step
trajectory selection against every $\bar\omega \in \Omega$ and reconstructing tuple `ωs`. -/
theorem IsStepByStepFeasible.exists_compatible_trajectories {α : ↥Ω → Set ↥Z}
    {Δ : TimePartition t₀ ϑ} (h : IsStepByStepFeasible α Δ) :
    ∃ φ : Fin Δ.steps → ↥Ω → Set ↥Z, IsStepByStepWitness α Δ φ ∧
      ∀ (ω_bar : ↥Ω) (ωs : Fin Δ.steps → ↥Ω),
        (∀ i : Fin Δ.steps,
          (Δ.stepInterval i).domRestrict (ωs i).1 = (Δ.stepInterval i).domRestrict ω_bar.1) →
        ∃ hs : Fin Δ.steps → ↥Z,
          (∀ i : Fin Δ.steps, hs i ∈ φ i (ωs i)) ∧ (∀ i : Fin Δ.steps, hs i ∈ α (ωs i)) ∧
            (∀ (i : ℕ) (hi : i + 1 < Δ.steps),
              (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩).domRestrict (hs ⟨i + 1, hi⟩).1 =
                (Δ.stepInterval ⟨i, Nat.lt_of_succ_lt hi⟩).domRestrict
                  (hs ⟨i, Nat.lt_of_succ_lt hi⟩).1) ∧
            hs ⟨Δ.steps - 1, Nat.sub_lt Δ.steps_pos Nat.one_pos⟩ ∈ α ω_bar :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ, fun ω_bar ωs hrec ↦ hφ.exists_compatible_trajectories ω_bar ωs hrec⟩

/-- Repeating $\beta \in \mathbf{N}^0_{(\mathcal{H}_\Delta)}[\alpha]$ across all steps produces a
step-by-step witness $\phi_i = \beta$. -/
theorem IsStepByStepWitness.const_of_mem_nonemptyMultiselectors {α β : ↥Ω → Set ↥Z}
    {Δ : TimePartition t₀ ϑ} (hβ : β ∈ nonemptyMultiselectors Δ.filtration α) :
    IsStepByStepWitness α Δ (fun _ : Fin Δ.steps ↦ β) := by
  obtain ⟨hβ_na, hβ_dom, hβ_le⟩ := mem_nonemptyMultiselectors.mp hβ
  refine ⟨fun _ ↦ hβ_le, fun ωs hωs ↦ ⟨fun i ↦ effectiveDom_eq_univ_iff.mp hβ_dom (ωs i), ?_⟩⟩
  exact fun i hi ↦ (hβ_na.isSingleNonAnticipative
    (Δ.stepInterval_mem_filtration ⟨i, Nat.lt_of_succ_lt hi⟩)).restrictFunctions_eq (hωs i hi)

/-- The terminal component $\phi_{n_\Delta}$ of any step-by-step witness for $(\alpha, \Delta)$ is
a nonempty-valued $\mathcal{H}_\Delta$-non-anticipative multiselector of $\alpha$. -/
theorem IsStepByStepWitness.last_mem_nonemptyMultiselectors {α : ↥Ω → Set ↥Z}
    {Δ : TimePartition t₀ ϑ} {φ : Fin Δ.steps → ↥Ω → Set ↥Z} (hφ : IsStepByStepWitness α Δ φ) :
    φ ⟨Δ.steps - 1, Nat.sub_lt Δ.steps_pos Nat.one_pos⟩ ∈
      nonemptyMultiselectors Δ.filtration α := by
  let lastIdx : Fin Δ.steps := ⟨Δ.steps - 1, Nat.sub_lt Δ.steps_pos Nat.one_pos⟩
  refine mem_nonemptyMultiselectors.mpr ⟨?_, hφ.effectiveDom_eq_univ lastIdx, hφ.1 lastIdx⟩
  rw [Δ.isNonAnticipativeOn_filtration_iff]
  intro m
  rw [isSingleNonAnticipative_def]
  intro ω ω' hω
  by_cases hm : m = lastIdx
  · subst hm; rw [Δ.stepInterval_last] at hω; rw [eq_of_univ_restrict_eq hω]
  · have hm_le : m ≤ lastIdx := Fin.le_def.mpr (Nat.le_sub_one_of_lt m.2)
    have hm_lt : m < lastIdx := lt_of_le_of_ne hm_le hm
    have hZ₁ := mem_trajectorySetTuples_of_le
      (hφ.2 (fun _ ↦ ω) (const_mem_disturbanceTuples Ω Δ ω)) hm_le
    let ωs' : Fin Δ.steps → ↥Ω := spliceDisturbanceTuple Δ m ω ω'
    have hZ₂ : restrictFunctions (Δ.stepInterval m) (φ m (ωs' m)) =
        restrictFunctions (Δ.stepInterval m) (φ lastIdx (ωs' lastIdx)) :=
      mem_trajectorySetTuples_of_le (hφ.2 ωs' (spliceDisturbanceTuple_mem_disturbanceTuples hω))
        hm_le
    rw [show ωs' m = ω from spliceDisturbanceTuple_of_le le_rfl ω ω',
      show ωs' lastIdx = ω' from spliceDisturbanceTuple_of_lt hm_lt ω ω'] at hZ₂
    exact hZ₁.symm.trans hZ₂

/-- Feasibility criterion: $(\alpha, \Delta)$ is feasible if and only if
$\mathbf{N}^0_{(\mathcal{H}_\Delta)}[\alpha] \neq \varnothing$. -/
theorem isStepByStepFeasible_iff_nonemptyMultiselectors (α : ↥Ω → Set ↥Z)
    (Δ : TimePartition t₀ ϑ) :
    IsStepByStepFeasible α Δ ↔ (nonemptyMultiselectors Δ.filtration α).Nonempty :=
  ⟨fun ⟨_, hφ⟩ ↦ ⟨_, hφ.last_mem_nonemptyMultiselectors⟩,
    fun ⟨_, hβ⟩ ↦ ⟨_, IsStepByStepWitness.const_of_mem_nonemptyMultiselectors hβ⟩⟩

/-- Existence of a nonempty-valued $\mathcal{T}$-non-anticipative multiselector of $\alpha$ implies
feasibility of $(\alpha, \Delta)$ for every partition $\Delta$. -/
theorem IsStepByStepFeasible.of_nonemptyMultiselectors_intervalFiltration {α : ↥Ω → Set ↥Z}
    (Δ : TimePartition t₀ ϑ) (h : (nonemptyMultiselectors (intervalFiltration t₀ ϑ) α).Nonempty) :
    IsStepByStepFeasible α Δ :=
  (isStepByStepFeasible_iff_nonemptyMultiselectors α Δ).mpr
    (h.mono (nonemptyMultiselectors_anti_left Δ.filtration_subset_intervalFiltration α))

/-- Any $\alpha \in \mathbf{N}^0_{(\mathcal{T})}$ satisfies `IsStepByStepFeasible α Δ` for every
partition $\Delta$. -/
theorem IsStepByStepFeasible.of_mem_nonemptyNonAnticipativeSet {α : ↥Ω → Set ↥Z}
    (Δ : TimePartition t₀ ϑ)
    (hα : α ∈ nonemptyNonAnticipativeSet Ω Z (intervalFiltration t₀ ϑ)) :
    IsStepByStepFeasible α Δ :=
  IsStepByStepFeasible.of_nonemptyMultiselectors_intervalFiltration Δ
    ⟨α, mem_nonemptyMultiselectors.mpr
      ⟨(mem_nonemptyNonAnticipativeSet.mp hα).1, (mem_nonemptyNonAnticipativeSet.mp hα).2, le_rfl⟩⟩

/-- Feasibility holds if and only if $\bigvee \mathbf{N}_{(\mathcal{H}_\Delta)}[\alpha]$ has full
effective domain. -/
theorem isStepByStepFeasible_iff_effectiveDom_sSup_multiselectors (α : ↥Ω → Set ↥Z)
    (Δ : TimePartition t₀ ϑ) :
    IsStepByStepFeasible α Δ ↔ effectiveDom (sSup (multiselectors Δ.filtration α)) = Set.univ := by
  rw [isStepByStepFeasible_iff_nonemptyMultiselectors]
  have hgreat := isGreatest_multiselectors_sSup Δ.filtration α
  refine ⟨fun ⟨β, hβ⟩ ↦ ?_, fun hdom ↦ ?_⟩
  · have hβ_mem := nonemptyMultiselectors_subset_multiselectors Δ.filtration α hβ
    have hdom_β : effectiveDom β = Set.univ := (mem_nonemptyMultiselectors.mp hβ).2.1
    exact Set.eq_univ_of_univ_subset (hdom_β ▸ effectiveDom_mono (hgreat.2 hβ_mem))
  · obtain ⟨hna, hle⟩ := mem_multiselectors.mp hgreat.1
    exact ⟨sSup (multiselectors Δ.filtration α), mem_nonemptyMultiselectors.mpr ⟨hna, hdom, hle⟩⟩

/-- Antitonicity of step-by-step feasibility under $\mathcal{H}_{\Delta_1} \subseteq
\mathcal{H}_{\Delta_2}$. -/
theorem IsStepByStepFeasible.of_filtration_subset {α : ↥Ω → Set ↥Z}
    {Δ₁ Δ₂ : TimePartition t₀ ϑ} (hℋ : Δ₁.filtration ⊆ Δ₂.filtration)
    (h : IsStepByStepFeasible α Δ₂) : IsStepByStepFeasible α Δ₁ :=
  (isStepByStepFeasible_iff_nonemptyMultiselectors α Δ₁).mpr <|
    ((isStepByStepFeasible_iff_nonemptyMultiselectors α Δ₂).mp h).mono
      (nonemptyMultiselectors_anti_left hℋ α)

/-- Partition refinement monotonicity: if $\Delta_1 \subseteq \Delta_2$ and $(\alpha, \Delta_2)$ is
feasible, then $(\alpha, \Delta_1)$ is feasible. -/
theorem IsStepByStepFeasible.of_ptsFinset_subset {α : ↥Ω → Set ↥Z}
    {Δ₁ Δ₂ : TimePartition t₀ ϑ} (hΔ : Δ₁.ptsFinset ⊆ Δ₂.ptsFinset)
    (h : IsStepByStepFeasible α Δ₂) : IsStepByStepFeasible α Δ₁ :=
  h.of_filtration_subset (TimePartition.filtration_mono_of_ptsFinset_subset hΔ)

/-- If $(\alpha, \Delta_1)$ is infeasible, then $(\alpha, \Delta_2)$ remains infeasible for every
finer partition $\Delta_2 \supseteq \Delta_1$. -/
theorem not_isStepByStepFeasible_of_ptsFinset_subset {α : ↥Ω → Set ↥Z}
    {Δ₁ Δ₂ : TimePartition t₀ ϑ} (hΔ : Δ₁.ptsFinset ⊆ Δ₂.ptsFinset)
    (h : ¬ IsStepByStepFeasible α Δ₁) : ¬ IsStepByStepFeasible α Δ₂ :=
  fun h₂ ↦ h (h₂.of_ptsFinset_subset hΔ)

/-- The diagonal singleton multifunction $\omega \mapsto \{\omega\}$ is step-by-step feasible for
every partition $\Delta$. -/
theorem singleton_isStepByStepFeasible (Ω : Set (Set.Icc t₀ ϑ → Y)) (Δ : TimePartition t₀ ϑ) :
    IsStepByStepFeasible (fun ω : ↥Ω ↦ ({ω} : Set ↥Ω)) Δ :=
  IsStepByStepFeasible.of_mem_nonemptyNonAnticipativeSet Δ
    (singleton_mem_nonemptyNonAnticipativeSet Ω (intervalFiltration t₀ ϑ))

/-- Over any nonempty $\Omega$, $\bot$ is infeasible for every partition $\Delta$. -/
theorem not_isStepByStepFeasible_bot [Nonempty ↥Ω] (Δ : TimePartition t₀ ϑ) :
    ¬ IsStepByStepFeasible (⊥ : ↥Ω → Set ↥Z) Δ := by
  intro ⟨φ, hφ⟩; obtain ⟨ω⟩ := ‹Nonempty ↥Ω›
  obtain ⟨z, hz⟩ := hφ.nonempty_apply ⟨0, Δ.steps_pos⟩ ω
  exact hφ.1 ⟨0, Δ.steps_pos⟩ ω hz

end Feasibility

end Papers.arxiv_2305_00306

end
