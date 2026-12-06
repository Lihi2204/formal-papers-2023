module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Borodin, Christodoulos Karavasilis,
   "Any-Order Online Interval Selection", arXiv:2303.06127, https://arxiv.org/abs/2303.06127.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06127.Defs
public import Papers.arxiv_2303_06127.RandDefs
public import Papers.arxiv_2303_06127.RandomOrderBase
public import Cslib.Probability.PMF
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Any-Order Online Interval Selection: Random-Order One-Directional Theorem

Formalization of Sections 5.1–5.2 and Theorem 5.5 of Allan Borodin and Christodoulos Karavasilis,
*Any-Order Online Interval Selection* (`arXiv:2303.06127`, `main.tex:695-767`):

- Section 5.1 (`section5_1_small_overlap_one_directional`, `main.tex:695-698`): overlaps `≤ L/2`
  must be one-directional to beat competitive ratio `2`.
- Lemmas 5.3 & 5.4 (`lemma_large_overlap_fl_zero`, `lemma_large_overlap_fr_one`,
  `main.tex:703-714`): overlaps `> L/2` must match the same direction.
- 2-conflict replacement (`lemma_two_conflict_forces_cr_2`, `main.tex:761-762`): accepting any
  interval conflicting with `2` disjoint accepted intervals forces CR `≥ 2` for any `DetMemAlg`.
- Theorem 5.5 (`theorem_random_order_one_directional`, `main.tex:764-766`): every non-one-
  directional overlap-based deterministic memoryless algorithm is forced to competitive ratio
  at least `2` (both in expectation and w.h.p.).
- Endpoint-dependent local lower bound (`lemma_endpoint_dependent_local_cr_2`) and the
  outward-diverging 3-interval bound (`outwardAlg`, `outwardAlg_three_interval_bound`,
  clarifying `main.tex:629`), plus unconditional non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2303_06127

open scoped ENNReal

/-! ### Overlap-Based Deterministic Memoryless Model (`main.tex:628, 695-766`) -/

/-- Overlap-determined deterministic memoryless algorithm on length-`L` intervals (`main.tex:628`):
on a single-interval partial conflict decides by `Fl (overlap)` on the left and `Fr (overlap)`
on the right. -/
public def IsOverlapBased (A : DetMemAlg) (L : ℝ) (Fl Fr : ℝ → Bool) : Prop :=
  (∀ Iold Inew : HalfOpenInterval, Iold.length = L → Inew.length = L →
    Iold.LeftConflict Inew → A.accept Inew {Iold} = Fl (Iold.overlap Inew)) ∧
  (∀ Iold Inew : HalfOpenInterval, Iold.length = L → Inew.length = L →
    Iold.RightConflict Inew → A.accept Inew {Iold} = Fr (Iold.overlap Inew))

/-- Characterization of `IsOverlapBased`. -/
public theorem isOverlapBased_iff (A : DetMemAlg) (L : ℝ) (Fl Fr : ℝ → Bool) :
    IsOverlapBased A L Fl Fr ↔
      (∀ Iold Inew : HalfOpenInterval, Iold.length = L → Inew.length = L →
        Iold.LeftConflict Inew → A.accept Inew {Iold} = Fl (Iold.overlap Inew)) ∧
      (∀ Iold Inew : HalfOpenInterval, Iold.length = L → Inew.length = L →
        Iold.RightConflict Inew → A.accept Inew {Iold} = Fr (Iold.overlap Inew)) :=
  Iff.rfl

/-- One-directional behavior on overlaps `(0, L)` (`main.tex:626`): replaces strictly on the left
for every overlap `v ∈ (0, L)` (and never on the right), or strictly on the right for every
overlap `v ∈ (0, L)` (and never on the left). -/
public def IsOneDirectional (Fl Fr : ℝ → Bool) (L : ℝ) : Prop :=
  (∀ v : ℝ, 0 < v → v < L → Fl v = true ∧ Fr v = false) ∨
  (∀ v : ℝ, 0 < v → v < L → Fl v = false ∧ Fr v = true)

/-- Characterization of `IsOneDirectional`. -/
public theorem isOneDirectional_iff (Fl Fr : ℝ → Bool) (L : ℝ) :
    IsOneDirectional Fl Fr L ↔
      (∀ v : ℝ, 0 < v → v < L → Fl v = true ∧ Fr v = false) ∨
      (∀ v : ℝ, 0 < v → v < L → Fl v = false ∧ Fr v = true) :=
  Iff.rfl

/-! ### Endpoint-Dependent Local Lower Bound (`main.tex:629`) & Overlap Reduction -/

/-- Endpoint-dependent local lower bound (`main.tex:629`): for ANY deterministic memoryless
algorithm `A` (possibly depending on absolute interval endpoints), if there exist length-`L`
intervals `I₁, I₂, I₃` with `I₂, I₃` disjoint and `I₁` conflicting with both such that `A`
accepts `I₁` into `∅` and on `{I₁}` either rejects both `I₂, I₃` or cycles back to `{I₁}` on
every accepted neighbor, then `A` is forced to random-order competitive ratio `≥ 2`. -/
public theorem lemma_endpoint_dependent_local_cr_2 {A : DetMemAlg} {L : ℝ}
    {I₁ I₂ I₃ : HalfOpenInterval} (hl1 : I₁.length = L) (hl2 : I₂.length = L)
    (hl3 : I₃.length = L) (h12 : I₁.Conflicts I₂) (h13 : I₁.Conflicts I₃)
    (h23 : ¬ I₂.Conflicts I₃) (hacc0 : A.accept I₁ ∅ = true)
    (hret2 : A.accept I₂ {I₁} = false ∨ (A.accept I₂ {I₁} = true ∧ A.accept I₁ {I₂} = true))
    (hret3 : A.accept I₃ {I₁} = false ∨ (A.accept I₃ {I₁} = true ∧ A.accept I₁ {I₃} = true)) :
    (∀ c : ℝ, c < 2 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      c * randomOrderExpectedSize A inst < (optSize inst : ℝ)) ∧
    (∀ p : ℝ, p < 1 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      optSize inst = 2 ∧
      ENNReal.ofReal p ≤ (randomOrderPMF A inst).toOuterMeasure {S | S.card ≤ 1}) := by
  have hstep0 : A.step ∅ I₁ = {I₁} := by
    rw [A.step_of_accept_true hacc0]
    ext J; simp only [mem_takeInterval_iff, Finset.mem_singleton]; simp
  have hcycle : ∀ {X : HalfOpenInterval}, I₁.Conflicts X →
      (A.accept X {I₁} = false ∨ (A.accept X {I₁} = true ∧ A.accept I₁ {X} = true)) →
      ∀ m : ℕ, 1 ≤ m → A.runFrom {I₁} ([X] ++ List.replicate m I₁) = {I₁} := by
    intro X h1X hret m hm
    rcases hret with hrej | ⟨hacc1, hacc2⟩
    · rw [DetMemAlg.runFrom_append, DetMemAlg.runFrom_cons, A.step_of_accept_false hrej,
        DetMemAlg.runFrom_nil, runFrom_replicate_singleton]
    · have hst1 : A.step {I₁} X = {X} := by
        rw [A.step_of_accept_true hacc1]
        ext J; simp only [mem_takeInterval_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim id (fun h2 ↦ absurd (h2.1 ▸ h1X) h2.2), Or.inl⟩
      have hst2 : A.step {X} I₁ = {I₁} := by
        rw [A.step_of_accept_true hacc2]
        ext J; simp only [mem_takeInterval_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim id (fun h2 ↦ absurd (h2.1 ▸ h1X.symm) h2.2), Or.inl⟩
      have hrep : List.replicate m I₁ = I₁ :: List.replicate (m - 1) I₁ := by
        cases m with | zero => omega | succ k => simp [List.replicate_succ]
      rw [DetMemAlg.runFrom_append, DetMemAlg.runFrom_cons, hst1, DetMemAlg.runFrom_nil,
        hrep, DetMemAlg.runFrom_cons, hst2, runFrom_replicate_singleton]
  have hrun_pair : ∀ {X Y : HalfOpenInterval},
      (∀ m : ℕ, 1 ≤ m → A.runFrom {I₁} ([X] ++ List.replicate m I₁) = {I₁}) →
      (∀ m : ℕ, 1 ≤ m → A.runFrom {I₁} ([Y] ++ List.replicate m I₁) = {I₁}) →
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
      (A.run (List.replicate a I₁ ++ [X] ++ List.replicate b I₁ ++ [Y] ++
        List.replicate c I₁)).card ≤ 1 := by
    intro X Y hX hY a b c ha hb hc
    have hrep : List.replicate a I₁ = I₁ :: List.replicate (a - 1) I₁ := by
      cases a with | zero => omega | succ k => simp [List.replicate_succ]
    have hA : A.runFrom ∅ (List.replicate a I₁) = {I₁} := by
      rw [hrep, DetMemAlg.runFrom_cons, hstep0, runFrom_replicate_singleton]
    have hAB : A.runFrom ∅ (List.replicate a I₁ ++ ([X] ++ List.replicate b I₁)) = {I₁} := by
      rw [DetMemAlg.runFrom_append, hA, hX b hb]
    have hassoc : List.replicate a I₁ ++ [X] ++ List.replicate b I₁ ++ [Y] ++
        List.replicate c I₁ =
        (List.replicate a I₁ ++ ([X] ++ List.replicate b I₁)) ++
          ([Y] ++ List.replicate c I₁) := by
      simp [List.append_assoc]
    rw [hassoc, DetMemAlg.run_eq, DetMemAlg.runFrom_append, hAB, hY c hc, Finset.card_singleton]
  exact rom_force_cr_2_of_sep hl1 hl2 hl3 h12 h13 h23
    (hrun_pair (hcycle h12 hret2) (hcycle h13 hret3))
    (hrun_pair (hcycle h13 hret3) (hcycle h12 hret2))

private theorem lift_rom_cr_2_whp {A : DetMemAlg} {L : ℝ}
    (h : (∀ c : ℝ, c < 2 → ∃ inst : List HalfOpenInterval,
        numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
        c * randomOrderExpectedSize A inst < (optSize inst : ℝ)) ∧
      (∀ p : ℝ, p < 1 → ∃ inst : List HalfOpenInterval,
        numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
        optSize inst = 2 ∧
        ENNReal.ofReal p ≤ (randomOrderPMF A inst).toOuterMeasure {S | S.card ≤ 1})) :
    (∀ c : ℝ, c < 2 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      c * randomOrderExpectedSize A inst < (optSize inst : ℝ)) ∧
    (∀ p : ℝ, p < 1 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      1 ≤ optSize inst ∧
      ENNReal.ofReal p ≤
        (randomOrderPMF A inst).toOuterMeasure {S | 2 * S.card ≤ optSize inst}) := by
  refine ⟨h.1, fun p hp ↦ ?_⟩
  obtain ⟨inst, hnd, hlen, hopt2, hprob⟩ := h.2 p hp
  refine ⟨inst, hnd, hlen, by omega, ?_⟩
  refine le_trans hprob ((randomOrderPMF A inst).toOuterMeasure.mono ?_)
  intro S hS
  change 2 * S.card ≤ optSize inst
  change S.card ≤ 1 at hS
  omega

/-- Helper: specialize `lemma_endpoint_dependent_local_cr_2` to an overlap-based algorithm on the
3-interval configuration `(cfgI1 L, cfgI2 L α, cfgI3 L β)`, dispatching `accept (cfgI1 L) ∅ = false`
via `rom_reject_empty_cr_2`. -/
private theorem overlapBased_cr_2_of_cfg {A : DetMemAlg} {L α β : ℝ}
    {Fl Fr : ℝ → Bool} (hL : 0 < L) (hOB : IsOverlapBased A L Fl Fr)
    (hα0 : 0 < α) (hαL : α < L) (hβ0 : 0 < β) (hβL : β < L) (hsum : α + β ≤ L)
    (hleft : Fl α = false ∨ (Fl α = true ∧ Fr α = true))
    (hright : Fr β = false ∨ (Fl β = true ∧ Fr β = true)) :
    (∀ c : ℝ, c < 2 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      c * randomOrderExpectedSize A inst < (optSize inst : ℝ)) ∧
    (∀ p : ℝ, p < 1 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      1 ≤ optSize inst ∧
      ENNReal.ofReal p ≤
        (randomOrderPMF A inst).toOuterMeasure {S | 2 * S.card ≤ optSize inst}) := by
  let I₁ := cfgI1 L hL
  let I₂ := cfgI2 L α hL
  let I₃ := cfgI3 L β hL
  obtain ⟨hl1, hl2, hl3, hlc, hov2, hrc, hov3, h12, h13, h23⟩ :=
    cfg_props hL hα0 hαL hβ0 hβL hsum
  by_cases hacc0 : A.accept I₁ ∅ = true
  · have hrc21 : I₂.RightConflict I₁ :=
      (HalfOpenInterval.leftConflict_iff_rightConflict I₁ I₂).mp hlc
    have hlc31 : I₃.LeftConflict I₁ :=
      (HalfOpenInterval.leftConflict_iff_rightConflict I₃ I₁).mpr hrc
    have hret2 :
        A.accept I₂ {I₁} = false ∨ (A.accept I₂ {I₁} = true ∧ A.accept I₁ {I₂} = true) :=
      hleft.imp (fun h ↦ by rw [hOB.1 I₁ I₂ hl1 hl2 hlc, hov2, h])
        (fun ⟨h1, h2⟩ ↦ ⟨by rw [hOB.1 I₁ I₂ hl1 hl2 hlc, hov2, h1],
          by rw [hOB.2 I₂ I₁ hl2 hl1 hrc21, HalfOpenInterval.overlap_comm, hov2, h2]⟩)
    have hret3 :
        A.accept I₃ {I₁} = false ∨ (A.accept I₃ {I₁} = true ∧ A.accept I₁ {I₃} = true) :=
      hright.imp (fun h ↦ by rw [hOB.2 I₁ I₃ hl1 hl3 hrc, hov3, h])
        (fun ⟨h1, h2⟩ ↦ ⟨by rw [hOB.2 I₁ I₃ hl1 hl3 hrc, hov3, h2],
          by rw [hOB.1 I₃ I₁ hl3 hl1 hlc31, HalfOpenInterval.overlap_comm, hov3, h1]⟩)
    exact lift_rom_cr_2_whp
      (lemma_endpoint_dependent_local_cr_2 hl1 hl2 hl3 h12 h13 h23 hacc0 hret2 hret3)
  · exact rom_reject_empty_cr_2 hl1 (Bool.eq_false_iff.mpr hacc0)

/-! ### Section 5.1 & 5.2 Lemmas (`main.tex:695-714`) -/

/-- Section 5.1 (`main.tex:695-698`): if an overlap-based algorithm is not one-directional on
overlaps `v ∈ (0, L/2]`, the adversary can force random-order competitive ratio at least `2`. -/
public theorem section5_1_small_overlap_one_directional {A : DetMemAlg} {L : ℝ}
    {Fl Fr : ℝ → Bool} (hL : 0 < L) (hOB : IsOverlapBased A L Fl Fr)
    (hnot : ¬ ((∀ v, 0 < v → v ≤ L / 2 → Fl v = true ∧ Fr v = false) ∨
      (∀ v, 0 < v → v ≤ L / 2 → Fl v = false ∧ Fr v = true))) :
    (∀ c : ℝ, c < 2 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      c * randomOrderExpectedSize A inst < (optSize inst : ℝ)) ∧
    (∀ p : ℝ, p < 1 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      1 ≤ optSize inst ∧
      ENNReal.ofReal p ≤
        (randomOrderPMF A inst).toOuterMeasure {S | 2 * S.card ≤ optSize inst}) := by
  by_cases hsame : ∃ v, 0 < v ∧ v ≤ L / 2 ∧ Fl v = Fr v
  · obtain ⟨v, hv0, hv2, heq⟩ := hsame
    have hvL : v < L := by linarith
    cases hfl : Fl v with
    | false =>
      have hfr : Fr v = false := heq.symm.trans hfl
      exact overlapBased_cr_2_of_cfg hL hOB hv0 hvL hv0 hvL (by linarith)
        (Or.inl hfl) (Or.inl hfr)
    | true =>
      have hfr : Fr v = true := heq.symm.trans hfl
      exact overlapBased_cr_2_of_cfg hL hOB hv0 hvL hv0 hvL (by linarith)
        (Or.inr ⟨hfl, hfr⟩) (Or.inr ⟨hfl, hfr⟩)
  · push Not at hsame
    push Not at hnot
    obtain ⟨⟨α, hα0, hα2, hα_bad⟩, ⟨β, hβ0, hβ2, hβ_bad⟩⟩ := hnot
    have hα_ne : Fl α ≠ Fr α := hsame α hα0 hα2
    have hβ_ne : Fl β ≠ Fr β := hsame β hβ0 hβ2
    have hFlα : Fl α = false := by
      cases h1 : Fl α <;> cases h2 : Fr α <;> simp_all
    have hFrβ : Fr β = false := by
      cases h1 : Fl β <;> cases h2 : Fr β <;> simp_all
    exact overlapBased_cr_2_of_cfg hL hOB hα0 (by linarith) hβ0 (by linarith)
      (by linarith) (Or.inl hFlα) (Or.inl hFrβ)

/-- Lemma 5.3 (`main.tex:703-708`): assuming `Fl v = true` and `Fr v = false` for `v ≤ L/2`, if
there exists `γ ∈ (L/2, L)` with `Fl γ = false`, the adversary forces competitive ratio `≥ 2`. -/
public theorem lemma_large_overlap_fl_zero {A : DetMemAlg} {L : ℝ} {Fl Fr : ℝ → Bool}
    (hL : 0 < L) (hOB : IsOverlapBased A L Fl Fr)
    (hsmall : ∀ v, 0 < v → v ≤ L / 2 → Fl v = true ∧ Fr v = false)
    {γ : ℝ} (hγ1 : L / 2 < γ) (hγ2 : γ < L) (hFlγ : Fl γ = false) :
    (∀ c : ℝ, c < 2 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      c * randomOrderExpectedSize A inst < (optSize inst : ℝ)) ∧
    (∀ p : ℝ, p < 1 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      1 ≤ optSize inst ∧
      ENNReal.ofReal p ≤
        (randomOrderPMF A inst).toOuterMeasure {S | 2 * S.card ≤ optSize inst}) := by
  let α := (L - γ) / 2
  have hα0 : 0 < α := by unfold α; linarith
  have hα2 : α ≤ L / 2 := by unfold α; linarith
  have hFrα : Fr α = false := (hsmall α hα0 hα2).2
  exact overlapBased_cr_2_of_cfg hL hOB (by linarith) hγ2 hα0 (by linarith)
    (by unfold α; linarith) (Or.inl hFlγ) (Or.inl hFrα)

/-- Lemma 5.4 (`main.tex:709-714`): assuming `Fl v = true` and `Fr v = false` for `v ≤ L/2`, if
there exists `γ ∈ (L/2, L)` with `Fr γ = true`, the adversary forces competitive ratio `≥ 2`
(reducing `Fl γ = false` to Lemma 5.3). -/
public theorem lemma_large_overlap_fr_one {A : DetMemAlg} {L : ℝ} {Fl Fr : ℝ → Bool}
    (hL : 0 < L) (hOB : IsOverlapBased A L Fl Fr)
    (hsmall : ∀ v, 0 < v → v ≤ L / 2 → Fl v = true ∧ Fr v = false)
    {γ : ℝ} (hγ1 : L / 2 < γ) (hγ2 : γ < L) (hFrγ : Fr γ = true) :
    (∀ c : ℝ, c < 2 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      c * randomOrderExpectedSize A inst < (optSize inst : ℝ)) ∧
    (∀ p : ℝ, p < 1 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      1 ≤ optSize inst ∧
      ENNReal.ofReal p ≤
        (randomOrderPMF A inst).toOuterMeasure {S | 2 * S.card ≤ optSize inst}) := by
  cases hFlγ : Fl γ with
  | false => exact lemma_large_overlap_fl_zero hL hOB hsmall hγ1 hγ2 hFlγ
  | true =>
    let α := (L - γ) / 2
    have hα0 : 0 < α := by unfold α; linarith
    have hα2 : α ≤ L / 2 := by unfold α; linarith
    have hFrα : Fr α = false := (hsmall α hα0 hα2).2
    exact overlapBased_cr_2_of_cfg hL hOB (by linarith) hγ2 hα0 (by linarith)
      (by unfold α; linarith) (Or.inr ⟨hFlγ, hFrγ⟩) (Or.inl hFrα)

/-! ### 2-Conflict Replacement (`main.tex:761-762`) -/

/-- Property that `A` never accepts a length-`L` interval conflicting with `2` disjoint length-`L`
intervals already in the solution (`main.tex:628, 761-762`). -/
public def RejectsTwoConflicts (A : DetMemAlg) (L : ℝ) : Prop :=
  ∀ I₁ I₂ I₃ : HalfOpenInterval,
    I₁.length = L → I₂.length = L → I₃.length = L →
    ¬ I₂.Conflicts I₃ → I₁.Conflicts I₂ → I₁.Conflicts I₃ →
    ∀ S : Finset HalfOpenInterval, (∀ J, J ∈ S ↔ J = I₂ ∨ J = I₃) →
    A.accept I₁ S = false

/-- Characterization of `RejectsTwoConflicts`. -/
public theorem rejectsTwoConflicts_iff (A : DetMemAlg) (L : ℝ) :
    RejectsTwoConflicts A L ↔
      ∀ I₁ I₂ I₃ : HalfOpenInterval,
        I₁.length = L → I₂.length = L → I₃.length = L →
        ¬ I₂.Conflicts I₃ → I₁.Conflicts I₂ → I₁.Conflicts I₃ →
        ∀ S : Finset HalfOpenInterval, (∀ J, J ∈ S ↔ J = I₂ ∨ J = I₃) →
        A.accept I₁ S = false :=
  Iff.rfl

/-- 2-conflict replacement lemma (`main.tex:761-762`, holds for ANY `DetMemAlg`, even
endpoint-dependent): if `A` ever accepts a length-`L` interval conflicting with two disjoint
length-`L` intervals `{I₂, I₃}`, then `A` is forced to random-order competitive ratio `≥ 2`. -/
public theorem lemma_two_conflict_forces_cr_2 {A : DetMemAlg} {L : ℝ}
    (hnot : ¬ RejectsTwoConflicts A L) :
    (∀ c : ℝ, c < 2 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      c * randomOrderExpectedSize A inst < (optSize inst : ℝ)) ∧
    (∀ p : ℝ, p < 1 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      optSize inst = 2 ∧
      ENNReal.ofReal p ≤ (randomOrderPMF A inst).toOuterMeasure {S | S.card ≤ 1}) := by
  classical
  unfold RejectsTwoConflicts at hnot
  push Not at hnot
  obtain ⟨I₁, I₂, I₃, hl1, hl2, hl3, h23, h12, h13, S23, hS23_mem, hne_false⟩ := hnot
  have hS23_eq : S23 = {I₂, I₃} := by
    ext J; simp [hS23_mem]
  rw [hS23_eq] at hne_false
  have hacc : A.accept I₁ {I₂, I₃} = true := by
    cases h : A.accept I₁ {I₂, I₃}
    · exact absurd h hne_false
    · rfl
  have hlast : ∀ (xs : List HalfOpenInterval), (∀ I ∈ xs, I = I₁ ∨ I = I₂ ∨ I = I₃) →
      ∀ c : ℕ, 1 ≤ c → (A.run (xs ++ List.replicate c I₁)).card ≤ 1 := by
    intro xs hxs c hc
    have hrep : List.replicate c I₁ = I₁ :: List.replicate (c - 1) I₁ := by
      cases c with | zero => omega | succ k => simp [List.replicate_succ]
    rw [hrep, DetMemAlg.run_append, DetMemAlg.runFrom_cons]
    set S := A.run xs
    have hfe := A.run_isFeasibleFor xs
    have hstep_card : (A.step S I₁).card ≤ 1 ∧
        (A.step S I₁ = {I₁} ∨ ∀ J ∈ A.step S I₁, J ∈ S) := by
      by_cases hS23 : S = {I₂, I₃}
      · have hst : A.step S I₁ = {I₁} := by
          rw [hS23, A.step_of_accept_true hacc]
          ext J; simp only [mem_takeInterval_iff, Finset.mem_singleton]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨rfl | rfl, hnc⟩)
            · rfl
            · exact absurd h12.symm hnc
            · exact absurd h13.symm hnc
          · rintro rfl; exact Or.inl rfl
        rw [hst]
        exact ⟨by simp, Or.inl rfl⟩
      · have hScard : S.card ≤ 1 := by
          have hne12 : I₁ ≠ I₂ := fun h ↦ h23 (h ▸ h13)
          have hne13 : I₁ ≠ I₃ := fun h ↦ h23 (h ▸ h12.symm)
          by_cases h1 : I₁ ∈ S
          · have hsub : S ⊆ {I₁} := by
              intro J hJ; rw [Finset.mem_singleton]
              rcases hxs J (hfe.mem hJ) with rfl | rfl | rfl
              · rfl
              · exact absurd h12.symm (hfe.feasible.not_conflicts hJ h1 (Ne.symm hne12))
              · exact absurd h13.symm (hfe.feasible.not_conflicts hJ h1 (Ne.symm hne13))
            exact le_trans (Finset.card_le_card hsub) (by simp)
          · by_cases h2 : I₂ ∈ S
            · by_cases h3 : I₃ ∈ S
              · exfalso; apply hS23; ext J
                simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hJ
                  rcases hxs J (hfe.mem hJ) with rfl | rfl | rfl
                  · exact absurd hJ h1
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl) <;> assumption
              · have hsub : S ⊆ {I₂} := by
                  intro J hJ; rw [Finset.mem_singleton]
                  rcases hxs J (hfe.mem hJ) with rfl | rfl | rfl
                  · exact absurd hJ h1
                  · rfl
                  · exact absurd hJ h3
                exact le_trans (Finset.card_le_card hsub) (by simp)
            · have hsub : S ⊆ {I₃} := by
                intro J hJ; rw [Finset.mem_singleton]
                rcases hxs J (hfe.mem hJ) with rfl | rfl | rfl
                · exact absurd hJ h1
                · exact absurd hJ h2
                · rfl
              exact le_trans (Finset.card_le_card hsub) (by simp)
        by_cases haccS : A.accept I₁ S = true
        · have hst : A.step S I₁ = {I₁} := by
            rw [A.step_of_accept_true haccS]
            ext J; simp only [mem_takeInterval_iff, Finset.mem_singleton]
            constructor
            · rintro (rfl | ⟨hJS, hnc⟩)
              · rfl
              · rcases hxs J (hfe.mem hJS) with rfl | rfl | rfl
                · exact absurd (HalfOpenInterval.conflicts_self _) hnc
                · exact absurd h12.symm hnc
                · exact absurd h13.symm hnc
            · rintro rfl; exact Or.inl rfl
          rw [hst]; exact ⟨by simp, Or.inl rfl⟩
        · have hst : A.step S I₁ = S := A.step_of_accept_false (Bool.eq_false_iff.mpr haccS)
          rw [hst]; exact ⟨hScard, Or.inr fun _ h ↦ h⟩
    -- Notice any further copies of `I₁` keep `card ≤ 1`!
    have hrep_le : ∀ (T : Finset HalfOpenInterval), T.card ≤ 1 →
        (∀ J ∈ T, J = I₁ ∨ J = I₂ ∨ J = I₃) →
        ∀ k : ℕ, (A.runFrom T (List.replicate k I₁)).card ≤ 1 := by
      intro T hTcard hTmem k
      induction k generalizing T with
      | zero => simpa [DetMemAlg.runFrom_nil] using hTcard
      | succ m ih =>
        rw [List.replicate_succ, DetMemAlg.runFrom_cons]
        by_cases haccT : A.accept I₁ T = true
        · have hst : A.step T I₁ = {I₁} := by
            rw [A.step_of_accept_true haccT]
            ext J; simp only [mem_takeInterval_iff, Finset.mem_singleton]
            constructor
            · rintro (rfl | ⟨hJT, hnc⟩)
              · rfl
              · rcases hTmem J hJT with rfl | rfl | rfl
                · exact absurd (HalfOpenInterval.conflicts_self _) hnc
                · exact absurd h12.symm hnc
                · exact absurd h13.symm hnc
            · rintro rfl; exact Or.inl rfl
          rw [hst, runFrom_replicate_singleton, Finset.card_singleton]
        · rw [A.step_of_accept_false (Bool.eq_false_iff.mpr haccT)]
          exact ih T hTcard hTmem
    apply hrep_le (A.step S I₁) hstep_card.1
    intro J hJ
    rcases hstep_card.2 with hEq | hsub
    · rw [hEq, Finset.mem_singleton] at hJ; exact Or.inl hJ
    · exact hxs J (hfe.mem (hsub J hJ))
  apply rom_force_cr_2_of_sep hl1 hl2 hl3 h12 h13 h23
  · intro a b c _ _ hc
    exact hlast (List.replicate a I₁ ++ [I₂] ++ List.replicate b I₁ ++ [I₃]) (by
      intro I hI
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hI
      rcases hI with (((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) <;> tauto) c hc
  · intro a b c _ _ hc
    exact hlast (List.replicate a I₁ ++ [I₃] ++ List.replicate b I₁ ++ [I₂]) (by
      intro I hI
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hI
      rcases hI with (((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) <;> tauto) c hc

/-! ### Theorem 5.5: Main Random-Order Characterization (`main.tex:764-766`) -/

/-- Theorem 5.5 (`main.tex:764-766`): every overlap-based deterministic memoryless algorithm on
length-`L` intervals that is not one-directional is forced to random-order competitive ratio at
least `2` (both in expectation for every `c < 2` and with probability `≥ p` for every `p < 1`). -/
public theorem theorem_random_order_one_directional {A : DetMemAlg} {L : ℝ}
    {Fl Fr : ℝ → Bool} (hL : 0 < L) (hOB : IsOverlapBased A L Fl Fr)
    (hnot : ¬ IsOneDirectional Fl Fr L) :
    (∀ c : ℝ, c < 2 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      c * randomOrderExpectedSize A inst < (optSize inst : ℝ)) ∧
    (∀ p : ℝ, p < 1 → ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
      1 ≤ optSize inst ∧
      ENNReal.ofReal p ≤
        (randomOrderPMF A inst).toOuterMeasure {S | 2 * S.card ≤ optSize inst}) := by
  by_cases hsmall : (∀ v, 0 < v → v ≤ L / 2 → Fl v = true ∧ Fr v = false) ∨
      (∀ v, 0 < v → v ≤ L / 2 → Fl v = false ∧ Fr v = true)
  · rcases hsmall with hLdir | hRdir
    · -- Small overlaps replace left only; since `¬ IsOneDirectional`, some `γ ∈ (L/2, L)` violates.
      have hbad : ∃ γ, L / 2 < γ ∧ γ < L ∧ (Fl γ = false ∨ Fr γ = true) := by
        by_contra hall
        push Not at hall
        apply hnot
        left
        intro v hv0 hvL
        by_cases hv2 : v ≤ L / 2
        · exact hLdir v hv0 hv2
        · push Not at hv2
          obtain ⟨h1, h2⟩ := hall v hv2 hvL
          exact ⟨by cases h : Fl v <;> simp_all, by cases h : Fr v <;> simp_all⟩
      obtain ⟨γ, hγ1, hγ2, hviol⟩ := hbad
      rcases hviol with hFlγ | hFrγ
      · exact lemma_large_overlap_fl_zero hL hOB hLdir hγ1 hγ2 hFlγ
      · exact lemma_large_overlap_fr_one hL hOB hLdir hγ1 hγ2 hFrγ
    · -- Mirror: small overlaps replace right; some `γ ∈ (L/2, L)` violates right-only.
      have hbad : ∃ γ, L / 2 < γ ∧ γ < L ∧ (Fr γ = false ∨ Fl γ = true) := by
        by_contra hall
        push Not at hall
        apply hnot
        right
        intro v hv0 hvL
        by_cases hv2 : v ≤ L / 2
        · exact hRdir v hv0 hv2
        · push Not at hv2
          obtain ⟨h1, h2⟩ := hall v hv2 hvL
          exact ⟨by cases h : Fl v <;> simp_all, by cases h : Fr v <;> simp_all⟩
      obtain ⟨γ, hγ1, hγ2, hviol⟩ := hbad
      let α := (L - γ) / 2
      have hα0 : 0 < α := by unfold α; linarith
      have hα2 : α ≤ L / 2 := by unfold α; linarith
      have hFlα : Fl α = false := (hRdir α hα0 hα2).1
      by_cases hFrγ : Fr γ = false
      · exact overlapBased_cr_2_of_cfg hL hOB hα0 (by linarith) (by linarith) hγ2
          (by unfold α; linarith) (Or.inl hFlα) (Or.inl hFrγ)
      · have hFrT : Fr γ = true := by cases h : Fr γ <;> simp_all
        have hFlT : Fl γ = true := hviol.elim (fun h ↦ absurd h hFrγ) id
        exact overlapBased_cr_2_of_cfg hL hOB hα0 (by linarith) (by linarith) hγ2
          (by unfold α; linarith) (Or.inl hFlα) (Or.inr ⟨hFlT, hFrT⟩)
  · exact section5_1_small_overlap_one_directional hL hOB hsmall

/-! ### Outward-Diverging 3-Interval Bound (`main.tex:629`) -/

/-- Outward-diverging endpoint-dependent memoryless algorithm (`main.tex:629` remark): accepts
disjoint intervals; on a single conflicting interval `J`, replaces left if `J.start < 0` and
replaces right if `0 ≤ J.start`; rejects intervals conflicting with `≥ 2` accepted intervals. -/
public noncomputable def outwardAlg : DetMemAlg where
  accept I S :=
    @decide ((∀ J ∈ S, ¬ J.Conflicts I) ∨
      ∃ J ∈ S, (∀ K ∈ S, K.Conflicts I → K = J) ∧
        ((J.start < 0 ∧ J.LeftConflict I) ∨ (0 ≤ J.start ∧ J.RightConflict I)))
      (Classical.propDecidable _)

/-- On every 3-interval gadget `romBadInst I₁ I₂ I₃ M` (regardless of placement on the line or
multiplicity `M`), `outwardAlg` achieves expected cardinality at least `3 / 2` (CR `≤ 4 / 3`),
showing that endpoint-dependent algorithms outside the `(F_l, F_r)` model cannot be refuted by
3-interval gadgets alone (`main.tex:629`). -/
public theorem outwardAlg_three_interval_bound {I₁ I₂ I₃ : HalfOpenInterval}
    (hlc : I₁.LeftConflict I₂) (hrc : I₁.RightConflict I₃) (h23 : ¬ I₂.Conflicts I₃) (M : ℕ) :
    (3 / 2 : ℝ) ≤ randomOrderExpectedSize outwardAlg (romBadInst I₁ I₂ I₃ M) := by
  classical
  let inst := romBadInst I₁ I₂ I₃ M
  have h12 : I₁.Conflicts I₂ :=
    ((HalfOpenInterval.partialConflict_iff _ _).mpr (Or.inl hlc)).conflicts
  have h13 : I₁.Conflicts I₃ :=
    ((HalfOpenInterval.partialConflict_iff _ _).mpr (Or.inr hrc)).conflicts
  have hne23 : I₂ ≠ I₃ := fun h ↦ h23 (h ▸ HalfOpenInterval.conflicts_self I₂)
  have hstep_empty : ∀ I : HalfOpenInterval, outwardAlg.step ∅ I = {I} := by
    intro I
    rw [outwardAlg.step_of_accept_true (by unfold outwardAlg; simp)]
    ext J; simp only [mem_takeInterval_iff, Finset.mem_singleton]; simp
  have hnonempty : ∀ (S : Finset HalfOpenInterval) (xs : List HalfOpenInterval),
      S.Nonempty → (outwardAlg.runFrom S xs).Nonempty := by
    intro S xs hS
    induction xs generalizing S with
    | nil => simpa [DetMemAlg.runFrom_nil] using hS
    | cons x rest ih =>
      rw [DetMemAlg.runFrom_cons]
      apply ih
      by_cases hacc : outwardAlg.accept x S = true
      · rw [outwardAlg.step_of_accept_true hacc]
        exact ⟨x, (mem_takeInterval_iff S x x).mpr (Or.inl rfl)⟩
      · rw [outwardAlg.step_of_accept_false (Bool.eq_false_iff.mpr hacc)]
        exact hS
  have hall_ge_one : ∀ σ : Equiv.Perm (Fin inst.length),
      1 ≤ (outwardAlg.run (permuteList inst σ)).card := by
    intro σ
    have hlen_pos : 0 < (permuteList inst σ).length := by simp [inst]
    obtain ⟨x, xs, heq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen_pos)
    rw [heq, DetMemAlg.run_eq, DetMemAlg.runFrom_cons, hstep_empty]
    exact Finset.card_pos.mpr (hnonempty {x} xs (Finset.singleton_nonempty x))
  have hN : inst.length = M + 2 := length_romBadInst I₁ I₂ I₃ M
  let z0 : Fin inst.length := ⟨0, by omega⟩
  let z1 : Fin inst.length := ⟨1, by omega⟩
  let sSwap : Equiv.Perm (Fin inst.length) := Equiv.swap z0 z1
  have hpair_ge_three : ∀ σ : Equiv.Perm (Fin inst.length),
      3 ≤ (outwardAlg.run (permuteList inst σ)).card +
        (outwardAlg.run (permuteList inst (sSwap * σ))).card := by
    -- Helper: under `I₁.start < 0`, `p₂ < p₃` yields `{I₂, I₃}` (card 2); under `0 ≤ I₁.start`,
    -- `p₃ < p₂` yields `{I₂, I₃}` (card 2).
    have hcase_lt : I₁.start < 0 → ∀ ρ : Equiv.Perm (Fin inst.length),
        (ρ.symm z0).1 < (ρ.symm z1).1 → (outwardAlg.run (permuteList inst ρ)).card = 2 := by
      intro hneg ρ hlt
      have hlc1 : I₂.start < I₁.start := ((HalfOpenInterval.leftConflict_iff _ _).mp hlc).1
      have hI2_neg : I₂.start < 0 := lt_trans hlc1 hneg
      have h12_acc : outwardAlg.step {I₁} I₂ = {I₂} := by
        rw [outwardAlg.step_of_accept_true (by
          unfold outwardAlg; simp only [decide_eq_true_eq]
          right; refine ⟨I₁, Finset.mem_singleton_self _, fun K hK _ ↦ Finset.mem_singleton.mp hK,
            Or.inl ⟨hneg, hlc⟩⟩)]
        ext J; simp only [mem_takeInterval_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim id (fun h2 ↦ absurd (h2.1 ▸ h12) h2.2), Or.inl⟩
      have h21_rej : outwardAlg.step {I₂} I₁ = {I₂} := by
        apply outwardAlg.step_of_accept_false
        unfold outwardAlg; simp only [decide_eq_false_iff_not]
        rintro (hno | ⟨J, hJ, _, ⟨_, hlc21⟩ | ⟨hge, _⟩⟩)
        · exact hno I₂ (Finset.mem_singleton_self _) h12.symm
        · rw [Finset.mem_singleton.mp hJ] at hlc21
          have hlc21' := ((HalfOpenInterval.leftConflict_iff _ _).mp hlc21).1
          linarith
        · rw [Finset.mem_singleton.mp hJ] at hge; linarith
      have h23_acc : outwardAlg.step {I₂} I₃ = {I₂, I₃} := by
        rw [outwardAlg.step_of_accept_true (by
          unfold outwardAlg; simp only [decide_eq_true_eq]
          left; intro J hJ; rw [Finset.mem_singleton.mp hJ]; exact h23)]
        ext J; simp only [mem_takeInterval_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim Or.inr (fun h2 ↦ Or.inl h2.1),
          fun h ↦ h.elim (fun h2 ↦ Or.inr ⟨h2, h2 ▸ h23⟩) Or.inl⟩
      have h231_rej : outwardAlg.step {I₂, I₃} I₁ = {I₂, I₃} := by
        apply outwardAlg.step_of_accept_false
        unfold outwardAlg; simp only [decide_eq_false_iff_not]
        rintro (hno | ⟨J, hJ, huniq, _⟩)
        · exact hno I₂ (Finset.mem_insert_self _ _) h12.symm
        · have h2 : I₂ = J := huniq I₂ (Finset.mem_insert_self _ _) h12.symm
          have h3 : I₃ = J := huniq I₃ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            h13.symm
          exact hne23 (h2.trans h3.symm)
      have hstay2 : ∀ k : ℕ, outwardAlg.runFrom {I₂} (List.replicate k I₁) = {I₂} := by
        intro k; induction k with
        | zero => simp [DetMemAlg.runFrom_nil]
        | succ m ih => rw [List.replicate_succ, DetMemAlg.runFrom_cons, h21_rej, ih]
      have hstay23 : ∀ k : ℕ, outwardAlg.runFrom {I₂, I₃} (List.replicate k I₁) = {I₂, I₃} := by
        intro k; induction k with
        | zero => simp [DetMemAlg.runFrom_nil]
        | succ m ih => rw [List.replicate_succ, DetMemAlg.runFrom_cons, h231_rej, ih]
      have hsp := (permuteList_romBadInst_split I₁ I₂ I₃ M ρ).1 hlt
      rw [hsp]
      have hpre : outwardAlg.run (List.replicate (ρ.symm z0).1 I₁ ++ [I₂]) = {I₂} := by
        cases h0 : (ρ.symm z0).1 with
        | zero => simp [DetMemAlg.run_eq, hstep_empty]
        | succ k =>
          rw [List.replicate_succ, DetMemAlg.run_eq, List.cons_append, DetMemAlg.runFrom_cons,
            hstep_empty, DetMemAlg.runFrom_append, runFrom_replicate_singleton,
            DetMemAlg.runFrom_cons, h12_acc, DetMemAlg.runFrom_nil]
      have hfull : outwardAlg.run (List.replicate (ρ.symm z0).1 I₁ ++ [I₂] ++
          List.replicate ((ρ.symm z1).1 - (ρ.symm z0).1 - 1) I₁ ++ [I₃] ++
          List.replicate (M + 1 - (ρ.symm z1).1) I₁) = {I₂, I₃} := by
        rw [DetMemAlg.run_append, DetMemAlg.run_append, DetMemAlg.run_append, hpre,
          hstay2, DetMemAlg.runFrom_cons, h23_acc, DetMemAlg.runFrom_nil, hstay23]
      rw [hfull, Finset.card_pair hne23]
    have hcase_ge : 0 ≤ I₁.start → ∀ ρ : Equiv.Perm (Fin inst.length),
        (ρ.symm z1).1 < (ρ.symm z0).1 → (outwardAlg.run (permuteList inst ρ)).card = 2 := by
      intro hpos ρ hlt
      have hrc1 : I₁.start < I₃.start := ((HalfOpenInterval.rightConflict_iff _ _).mp hrc).1
      have hI3_pos : 0 ≤ I₃.start := le_of_lt (lt_of_le_of_lt hpos hrc1)
      have h13_acc : outwardAlg.step {I₁} I₃ = {I₃} := by
        rw [outwardAlg.step_of_accept_true (by
          unfold outwardAlg; simp only [decide_eq_true_eq]
          right; refine ⟨I₁, Finset.mem_singleton_self _, fun K hK _ ↦ Finset.mem_singleton.mp hK,
            Or.inr ⟨hpos, hrc⟩⟩)]
        ext J; simp only [mem_takeInterval_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim id (fun h2 ↦ absurd (h2.1 ▸ h13) h2.2), Or.inl⟩
      have h31_rej : outwardAlg.step {I₃} I₁ = {I₃} := by
        apply outwardAlg.step_of_accept_false
        unfold outwardAlg; simp only [decide_eq_false_iff_not]
        rintro (hno | ⟨J, hJ, _, ⟨hlt0, _⟩ | ⟨_, hrc31⟩⟩)
        · exact hno I₃ (Finset.mem_singleton_self _) h13.symm
        · rw [Finset.mem_singleton.mp hJ] at hlt0; linarith
        · rw [Finset.mem_singleton.mp hJ] at hrc31
          have hrc31' := ((HalfOpenInterval.rightConflict_iff _ _).mp hrc31).1
          linarith
      have h32_acc : outwardAlg.step {I₃} I₂ = {I₂, I₃} := by
        rw [outwardAlg.step_of_accept_true (by
          unfold outwardAlg; simp only [decide_eq_true_eq]
          left; intro J hJ; rw [Finset.mem_singleton.mp hJ]; exact fun hc ↦ h23 hc.symm)]
        ext J; simp only [mem_takeInterval_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr h2.1),
          fun h ↦ h.elim Or.inl (fun h3 ↦ Or.inr ⟨h3, fun hc ↦ h23 (h3 ▸ hc).symm⟩)⟩
      have h231_rej : outwardAlg.step {I₂, I₃} I₁ = {I₂, I₃} := by
        apply outwardAlg.step_of_accept_false
        unfold outwardAlg; simp only [decide_eq_false_iff_not]
        rintro (hno | ⟨J, hJ, huniq, _⟩)
        · exact hno I₂ (Finset.mem_insert_self _ _) h12.symm
        · have h2 : I₂ = J := huniq I₂ (Finset.mem_insert_self _ _) h12.symm
          have h3 : I₃ = J := huniq I₃ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            h13.symm
          exact hne23 (h2.trans h3.symm)
      have hstay3 : ∀ k : ℕ, outwardAlg.runFrom {I₃} (List.replicate k I₁) = {I₃} := by
        intro k; induction k with
        | zero => simp [DetMemAlg.runFrom_nil]
        | succ m ih => rw [List.replicate_succ, DetMemAlg.runFrom_cons, h31_rej, ih]
      have hstay23 : ∀ k : ℕ, outwardAlg.runFrom {I₂, I₃} (List.replicate k I₁) = {I₂, I₃} := by
        intro k; induction k with
        | zero => simp [DetMemAlg.runFrom_nil]
        | succ m ih => rw [List.replicate_succ, DetMemAlg.runFrom_cons, h231_rej, ih]
      have hsp := (permuteList_romBadInst_split I₁ I₂ I₃ M ρ).2 hlt
      rw [hsp]
      have hpre : outwardAlg.run (List.replicate (ρ.symm z1).1 I₁ ++ [I₃]) = {I₃} := by
        cases h0 : (ρ.symm z1).1 with
        | zero => simp [DetMemAlg.run_eq, hstep_empty]
        | succ k =>
          rw [List.replicate_succ, DetMemAlg.run_eq, List.cons_append, DetMemAlg.runFrom_cons,
            hstep_empty, DetMemAlg.runFrom_append, runFrom_replicate_singleton,
            DetMemAlg.runFrom_cons, h13_acc, DetMemAlg.runFrom_nil]
      have hfull : outwardAlg.run (List.replicate (ρ.symm z1).1 I₁ ++ [I₃] ++
          List.replicate ((ρ.symm z0).1 - (ρ.symm z1).1 - 1) I₁ ++ [I₂] ++
          List.replicate (M + 1 - (ρ.symm z0).1) I₁) = {I₂, I₃} := by
        rw [DetMemAlg.run_append, DetMemAlg.run_append, DetMemAlg.run_append, hpre,
          hstay3, DetMemAlg.runFrom_cons, h32_acc, DetMemAlg.runFrom_nil, hstay23]
      rw [hfull, Finset.card_pair hne23]
    intro σ
    have hsw0 : ((sSwap * σ).symm z0) = σ.symm z1 := by
      rw [Equiv.symm_apply_eq]
      change z0 = sSwap (σ (σ.symm z1))
      simp [sSwap]
    have hsw1 : ((sSwap * σ).symm z1) = σ.symm z0 := by
      rw [Equiv.symm_apply_eq]
      change z1 = sSwap (σ (σ.symm z0))
      simp [sSwap]
    have hne : (σ.symm z0).1 ≠ (σ.symm z1).1 := by
      intro heq
      have h01 : z0 = z1 := σ.symm.injective (Fin.ext heq)
      have := congrArg Fin.val h01
      simp [z0, z1] at this
    rcases lt_or_ge I₁.start 0 with hneg | hpos
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hcase_lt hneg σ hlt
        have h2 := hall_ge_one (sSwap * σ)
        omega
      · have h1 := hall_ge_one σ
        have h2 := hcase_lt hneg (sSwap * σ) (by rw [hsw0, hsw1]; exact hgt)
        omega
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hall_ge_one σ
        have h2 := hcase_ge hpos (sSwap * σ) (by rw [hsw0, hsw1]; exact hlt)
        omega
      · have h1 := hcase_ge hpos σ hgt
        have h2 := hall_ge_one (sSwap * σ)
        omega
  -- Average over `σ` and `sSwap * σ`
  rw [randomOrderExpectedSize_eq_avg]
  let N := Fintype.card (Equiv.Perm (Fin inst.length))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_swap : ∑ σ : Equiv.Perm (Fin inst.length),
      ((outwardAlg.run (permuteList inst (sSwap * σ))).card : ℝ) =
      ∑ σ : Equiv.Perm (Fin inst.length),
      ((outwardAlg.run (permuteList inst σ)).card : ℝ) := by
    refine Fintype.sum_equiv (Equiv.mulLeft sSwap) _ _ (fun _ ↦ rfl)
  have h2sum : (3 : ℝ) * (N : ℝ) ≤
      2 * ∑ σ : Equiv.Perm (Fin inst.length),
        ((outwardAlg.run (permuteList inst σ)).card : ℝ) := by
    have hadd : 2 * ∑ σ : Equiv.Perm (Fin inst.length),
        ((outwardAlg.run (permuteList inst σ)).card : ℝ) =
        ∑ σ : Equiv.Perm (Fin inst.length),
          (((outwardAlg.run (permuteList inst σ)).card : ℝ) +
            ((outwardAlg.run (permuteList inst (sSwap * σ))).card : ℝ)) := by
      rw [Finset.sum_add_distrib, hsum_swap]; ring
    rw [hadd]
    calc
      (3 : ℝ) * (N : ℝ) = ∑ _σ : Equiv.Perm (Fin inst.length), (3 : ℝ) := by
        simp [N, mul_comm]
      _ ≤ ∑ σ : Equiv.Perm (Fin inst.length),
          (((outwardAlg.run (permuteList inst σ)).card : ℝ) +
            ((outwardAlg.run (permuteList inst (sSwap * σ))).card : ℝ)) := by
        apply Finset.sum_le_sum; intro σ _
        exact_mod_cast hpair_ge_three σ
  rw [le_div_iff₀ hNpos]
  linarith

/-- General endpoint-dependent dichotomy (`main.tex:629`): for ANY deterministic memoryless
algorithm `A` (without assuming `IsOverlapBased`), if `A` is not forced to random-order competitive
ratio `≥ 2` on single-length instances of length `L`, then `A` accepts every length-`L`
interval into `∅`, satisfies `RejectsTwoConflicts A L`, and around every length-`L` interval `I₁`
no disjoint left/right neighbor pair `(I₂, I₃)` (`I₁.overlap I₂ + I₁.overlap I₃ ≤ L`) can both
fail strict replacement of `I₁`. -/
public theorem theorem_endpoint_dependent_local_dichotomy {A : DetMemAlg} {L : ℝ}
    (hbeat : ¬ ((∀ c : ℝ, c < 2 → ∃ inst : List HalfOpenInterval,
        numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
        c * randomOrderExpectedSize A inst < (optSize inst : ℝ)) ∧
      (∀ p : ℝ, p < 1 → ∃ inst : List HalfOpenInterval,
        numDistinctLengths inst = 1 ∧ (∀ I ∈ inst, I.length = L) ∧
        1 ≤ optSize inst ∧
        ENNReal.ofReal p ≤
          (randomOrderPMF A inst).toOuterMeasure {S | 2 * S.card ≤ optSize inst}))) :
    (∀ I : HalfOpenInterval, I.length = L → A.accept I ∅ = true) ∧
    RejectsTwoConflicts A L ∧
    (∀ I₁ I₂ I₃ : HalfOpenInterval,
      I₁.length = L → I₂.length = L → I₃.length = L →
      I₁.LeftConflict I₂ → I₁.RightConflict I₃ →
      I₁.overlap I₂ + I₁.overlap I₃ ≤ L →
      (A.accept I₂ {I₁} = true ∧ A.accept I₁ {I₂} = false) ∨
      (A.accept I₃ {I₁} = true ∧ A.accept I₁ {I₃} = false)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hlI
    by_contra hne
    exact hbeat (rom_reject_empty_cr_2 hlI (Bool.eq_false_iff.mpr hne))
  · by_contra hnot
    exact hbeat (lift_rom_cr_2_whp (lemma_two_conflict_forces_cr_2 hnot))
  · intro I₁ I₂ I₃ hl1 hl2 hl3 hlc hrc hsum
    have hacc0 : A.accept I₁ ∅ = true := by
      by_contra hne
      exact hbeat (rom_reject_empty_cr_2 hl1 (Bool.eq_false_iff.mpr hne))
    have h12 : I₁.Conflicts I₂ :=
      ((HalfOpenInterval.partialConflict_iff _ _).mpr (Or.inl hlc)).conflicts
    have h13 : I₁.Conflicts I₃ :=
      ((HalfOpenInterval.partialConflict_iff _ _).mpr (Or.inr hrc)).conflicts
    have h23 : ¬ I₂.Conflicts I₃ := by
      have hov2 : I₁.overlap I₂ = I₂.finish - I₁.start :=
        HalfOpenInterval.overlap_of_leftConflict hlc
      have hov3 : I₁.overlap I₃ = I₁.finish - I₃.start :=
        HalfOpenInterval.overlap_of_rightConflict hrc
      have hl1' : I₁.finish - I₁.start = L := by rw [← HalfOpenInterval.length_eq, hl1]
      exact HalfOpenInterval.not_conflicts_of_finish_le_start (by linarith)
    by_contra hneither
    push Not at hneither
    obtain ⟨hbad2, hbad3⟩ := hneither
    have hret2 :
        A.accept I₂ {I₁} = false ∨ (A.accept I₂ {I₁} = true ∧ A.accept I₁ {I₂} = true) := by
      cases h21 : A.accept I₂ {I₁}
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, by cases h12' : A.accept I₁ {I₂} <;> simp_all⟩
    have hret3 :
        A.accept I₃ {I₁} = false ∨ (A.accept I₃ {I₁} = true ∧ A.accept I₁ {I₃} = true) := by
      cases h31 : A.accept I₃ {I₁}
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, by cases h13' : A.accept I₁ {I₃} <;> simp_all⟩
    exact hbeat (lift_rom_cr_2_whp
      (lemma_endpoint_dependent_local_cr_2 hl1 hl2 hl3 h12 h13 h23 hacc0 hret2 hret3))

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate witness (`L = 2`) for `IsAlwaysReplace`. -/
public theorem witness_alwaysReplace :
    ∃ A : DetMemAlg, IsAlwaysReplace A 2 :=
  ⟨⟨fun _ _ ↦ true⟩, (isAlwaysReplace_iff _ _).mpr fun _ _ _ _ _ _ ↦ rfl⟩

/-- Non-degenerate witness (`L = 2`) for `IsNeverReplace`. -/
public theorem witness_neverReplace :
    ∃ A : DetMemAlg, IsNeverReplace A 2 := by
  refine ⟨⟨fun I S ↦ @decide (∀ J ∈ S, ¬ J.Conflicts I) (Classical.propDecidable _)⟩, ?_⟩
  rw [isNeverReplace_iff]
  intro S I _ _ _ ⟨J, hJS, hc⟩
  simp only [decide_eq_false_iff_not, not_forall, not_not]
  exact ⟨J, hJS, hc⟩

/-- Non-degenerate witness (`L = 2`) showing `IsOverlapBased` and `¬ IsOneDirectional` are jointly
satisfiable (applying `theorem_random_order_one_directional` non-vacuously). -/
public theorem witness_nonOneDirectional_overlapBased :
    ∃ (A : DetMemAlg) (Fl Fr : ℝ → Bool),
      IsOverlapBased A 2 Fl Fr ∧ ¬ IsOneDirectional Fl Fr 2 := by
  refine ⟨⟨fun _ _ ↦ true⟩, fun _ ↦ true, fun _ ↦ true,
    ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩, ?_⟩
  rintro (h1 | h2)
  · have := (h1 1 (by norm_num) (by norm_num)).2; simp at this
  · have := (h2 1 (by norm_num) (by norm_num)).1; simp at this

end Papers.arxiv_2303_06127

end
