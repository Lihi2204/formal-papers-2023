module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouman Khan, Kangle Mu, Mehrdad Moharrami,
   Vijay Subramanian, "Backward and Forward Inference in Interacting Independent-Cascade
   Processes: A Scalable and Convergent Message-Passing Approach", arXiv:2310.19138 (v1),
   https://arxiv.org/abs/2310.19138v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2310_19138.Convergence
public import Papers.arxiv_2310_19138.ExactMarginalization

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-!
# Section VII (VII-C–VII-G): Model Specializations and Boundary Witnesses

Formalizes Subsections VII-C through VII-G (`Sections/discussion.tex:37-91`) of Khan, Mu,
Moharrami, and Subramanian (`arXiv:2310.19138v1`) together with intended-domain joint non-vacuity
witnesses under standard Lean axioms: anti-contagion dynamics (`eq:fh`, `eq:xit`), `T_max` choice
and `cycleGraph 5` counterexample, unique-source priors (`eq:fxi0-uniquesources`), single-IC
collapse and `l`-process variable-node cardinality, and `pathGraph 3` / `triangleClusterFG`
intended-domain joint witnesses.
-/

namespace Papers.arxiv_2310_19138

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal

public section

theorem card_inv_sum_eq_one {α : Type*} [Fintype α] [Nonempty α] :
    ∑ _ : α, (Fintype.card α : ℝ≥0∞)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

/-! ### 1. Contagion and Anti-Contagion Processes (Section VII-C) -/
section AntiContagion

/-- Start time `T_delay^B ∧ 0` of the anti-contagion dynamics for onset delay `hDelay`. -/
def antiContagionTStart (hDelay : WithTop ℤ) : ℤ :=
  match hDelay with | ⊤ => 0 | (h : ℤ) => min h 0

@[simp] theorem antiContagionTStart_top : antiContagionTStart ⊤ = 0 := by rfl
@[simp] theorem antiContagionTStart_coe (h : ℤ) :
    antiContagionTStart (h : WithTop ℤ) = min h 0 := by rfl
theorem antiContagionTStart_le_zero (hDelay : WithTop ℤ) : antiContagionTStart hDelay ≤ 0 := by
  cases hDelay <;> simp

/-- Support predicate (`eq:fh`) for the onset-delay kernel on `{hMin, ..., hMax, ∞}`. -/
def onsetDelayKernel (p : WithTop ℤ → ℝ) (hMin : ℤ) (hMax : WithTop ℤ) : Prop :=
  ∀ h : WithTop ℤ, 0 < p h ↔ ((hMin : WithTop ℤ) ≤ h ∧ h ≤ hMax) ∨ h = ⊤

/-- Finite onset-delay support `{hMin, ..., m, ∞}` in `WithTop ℤ`. -/
def onsetDelaySupport (hMin m : ℤ) : Finset (WithTop ℤ) :=
  insert ⊤ ((Finset.Icc hMin m).image WithTop.some)

@[simp] theorem mem_onsetDelaySupport_iff (hMin m : ℤ) (h : WithTop ℤ) :
    h ∈ onsetDelaySupport hMin m ↔ ((hMin : WithTop ℤ) ≤ h ∧ h ≤ (m : WithTop ℤ)) ∨ h = ⊤ := by
  cases h with
  | top => simp [onsetDelaySupport]
  | coe a =>
    simp only [onsetDelaySupport, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc,
      WithTop.coe_ne_top, WithTop.coe_le_coe, WithTop.coe_eq_coe, or_false, false_or]
    exact ⟨fun ⟨x, hx, hxa⟩ ↦ hxa ▸ hx, fun ha ↦ ⟨a, ha, rfl⟩⟩

/-- Uniform normalized witness for `onsetDelayKernel` on `{hMin, ..., m, ∞}`. -/
noncomputable def onsetDelayUniform (hMin m : ℤ) (h : WithTop ℤ) : ℝ :=
  if h ∈ onsetDelaySupport hMin m then 1 / ((onsetDelaySupport hMin m).card : ℝ) else 0

@[simp] theorem onsetDelayUniform_apply (hMin m : ℤ) (h : WithTop ℤ) : onsetDelayUniform hMin m h =
    if h ∈ onsetDelaySupport hMin m then 1 / ((onsetDelaySupport hMin m).card : ℝ) else 0 := by rfl

/-- `onsetDelayUniform hMin m` satisfies `onsetDelayKernel` with upper bound `m`. -/
theorem onsetDelayKernel_onsetDelayUniform (hMin m : ℤ) :
    onsetDelayKernel (onsetDelayUniform hMin m) hMin (m : WithTop ℤ) := fun h ↦ by
  have hpos : (0 : ℝ) < 1 / ((onsetDelaySupport hMin m).card : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨⊤, by simp⟩))
  by_cases hm : h ∈ onsetDelaySupport hMin m
  · exact iff_of_true (by simpa [hm] using hpos) ((mem_onsetDelaySupport_iff hMin m h).mp hm)
  · exact iff_of_false (by simp [hm]) (by simpa [mem_onsetDelaySupport_iff] using hm)

/-- `onsetDelayUniform hMin m` restricts to a probability distribution on its support. -/
theorem isProbDist_onsetDelayUniform (hMin m : ℤ) :
    IsProbDist (fun h : onsetDelaySupport hMin m ↦ onsetDelayUniform hMin m h.1) := by
  have hc : ((onsetDelaySupport hMin m).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨⊤, by simp⟩).ne'
  rw [isProbDist_iff]; refine ⟨fun h ↦ by simp [h.2], ?_⟩; simp only [onsetDelayUniform_apply]
  rw [Finset.sum_coe_sort (onsetDelaySupport hMin m) fun h ↦ if h ∈ onsetDelaySupport hMin m
      then 1 / ((onsetDelaySupport hMin m).card : ℝ) else 0,
    Finset.sum_congr rfl fun h hh ↦ ite_eq_left_iff.mpr fun hne ↦ absurd hh hne]; simp [hc]

/-- Instantaneous protector-node closure propagating `B` along walks with tail in `Vp`. -/
noncomputable def protectorClosure {V : Type*} (G : SimpleGraph V) (Vp : Finset V)
    (S : V → Finset CascadeProcess) (j : V) : Finset CascadeProcess := by
  classical
  exact Finset.univ.filter fun I ↦ match I with | .procA => .procA ∈ S j | .procB => .procB ∈ S j ∨
    (j ∈ Vp ∧ ∃ u : V, (S u).Nonempty ∧ ∃ p : G.Walk u j, ∀ w ∈ p.support.tail, w ∈ Vp)

@[simp] theorem mem_protectorClosure_procA {V : Type*} {G : SimpleGraph V} {Vp : Finset V}
    {S : V → Finset CascadeProcess} {j : V} :
    .procA ∈ protectorClosure G Vp S j ↔ .procA ∈ S j := by dsimp only [protectorClosure]; simp
@[simp] theorem mem_protectorClosure_procB {V : Type*} {G : SimpleGraph V} {Vp : Finset V}
    {S : V → Finset CascadeProcess} {j : V} : .procB ∈ protectorClosure G Vp S j ↔ .procB ∈ S j ∨
    (j ∈ Vp ∧ ∃ u : V, (S u).Nonempty ∧ ∃ p : G.Walk u j, ∀ w ∈ p.support.tail, w ∈ Vp) := by
  dsimp only [protectorClosure]; simp
/-- `protectorClosure` contains the input state `S` pointwise. -/
theorem subset_protectorClosure {V : Type*} (G : SimpleGraph V) (Vp : Finset V)
    (S : V → Finset CascadeProcess) (j : V) : S j ⊆ protectorClosure G Vp S j := fun I hI ↦ by
  cases I <;> simp [hI]
@[simp] theorem protectorClosure_empty {V : Type*} (G : SimpleGraph V)
    (S : V → Finset CascadeProcess) : protectorClosure G ∅ S = S := by ext j I; cases I <;> simp

section PrivateAntiContagion
variable {V : Type*} {G : SimpleGraph V} {Vp : Finset V} {x0 : V → Finset CascadeProcess}
  {d : G.Dart → CascadeProcess → Bool → TransferDuration} {hDelay : WithTop ℤ}

private lemma protectorClosure_idem (G : SimpleGraph V) (Vp : Finset V)
    (S : V → Finset CascadeProcess) :
    protectorClosure G Vp (protectorClosure G Vp S) = protectorClosure G Vp S := by
  ext j I; cases I; · simp
  refine ⟨fun h ↦ ?_, fun h ↦ subset_protectorClosure _ _ _ _ h⟩
  rw [mem_protectorClosure_procB] at h; rcases h with h | ⟨hj, u, ⟨J, hJu⟩, p, hp⟩; · exact h
  cases J
  · exact mem_protectorClosure_procB.mpr
      (Or.inr ⟨hj, u, ⟨.procA, mem_protectorClosure_procA.mp hJu⟩, p, hp⟩)
  · rw [mem_protectorClosure_procB] at hJu ⊢; rcases hJu with hB | ⟨_, u₀, hu₀, q, hq⟩
    · exact Or.inr ⟨hj, u, ⟨.procB, hB⟩, p, hp⟩
    · refine Or.inr ⟨hj, u₀, hu₀, q.append p, fun w hw ↦ ?_⟩
      rw [Walk.support_append, List.tail_append_of_ne_nil (Walk.support_ne_nil q),
        List.mem_append] at hw; exact hw.elim (hq w) (hp w)

private lemma mem_protectorClosure_of_adj {S : V → Finset CascadeProcess} {i k : V} (hi : i ∈ Vp)
    (hki : G.Adj k i) (hk : (protectorClosure G Vp S k).Nonempty) :
    .procB ∈ protectorClosure G Vp S i := by
  rw [← protectorClosure_idem G Vp S, mem_protectorClosure_procB]
  exact Or.inr ⟨hi, k, hk, Walk.cons hki .nil, by simp [hi]⟩

private lemma exists_adj_nonempty_of_walk {S : V → Finset CascadeProcess} {u i : V}
    (p : G.Walk u i) (hp_ne : ¬p.Nil) (hu : (protectorClosure G Vp S u).Nonempty)
    (hp : ∀ w ∈ p.support.tail, w ∈ Vp) :
    ∃ k : V, G.Adj k i ∧ (protectorClosure G Vp S k).Nonempty := by
  induction p with | nil => exact absurd Walk.Nil.nil hp_ne | @cons u v i huv q ih => cases q with
  | nil => exact ⟨u, huv, hu⟩ | @cons _ w _ _ _ =>
    refine ih (by simp) ⟨.procB, mem_protectorClosure_of_adj (hp v (by simp)) huv hu⟩
      fun z hz ↦ hp z (by simp only [Walk.support_cons, List.tail_cons] at hz ⊢; simp [hz])

private noncomputable def acRaw0 (Vp : Finset V) (x0 : V → Finset CascadeProcess)
    (hDelay : WithTop ℤ) (j : V) : Finset CascadeProcess := by
  classical
  exact Finset.univ.filter fun I ↦ (antiContagionTStart hDelay = 0 ∧ I ∈ x0 j) ∨
    (j ∈ Vp ∧ (antiContagionTStart hDelay : WithTop ℤ) = hDelay ∧ I = .procB)

private lemma mem_acRaw0_iff {j : V} {I : CascadeProcess} : I ∈ acRaw0 Vp x0 hDelay j ↔
    (antiContagionTStart hDelay = 0 ∧ I ∈ x0 j) ∨
      (j ∈ Vp ∧ (antiContagionTStart hDelay : WithTop ℤ) = hDelay ∧ I = .procB) := by
  classical
  dsimp only [acRaw0]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def acRawSucc (G : SimpleGraph V) (Vp : Finset V)
    (x0 : V → Finset CascadeProcess) (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (hDelay : WithTop ℤ) (n : ℕ) (prev : ℕ → V → Finset CascadeProcess) (j : V) :
    Finset CascadeProcess := by
  classical
  let t : ℤ := antiContagionTStart hDelay + ((n + 1 : ℕ) : ℤ)
  exact Finset.univ.filter fun I ↦ I ∈ prev n j ∨ (t = 0 ∧ I ∈ x0 j) ∨
    (j ∈ Vp ∧ I = .procB ∧ (t : WithTop ℤ) = hDelay) ∨ ∃ (k : V) (h : G.Adj k j),
      (I ∈ prev n k ∧ ∀ s < n, I ∉ prev s k) ∧
        d ⟨(k, j), h⟩ I (decide (I.other ∈ prev n j)) = .one

private lemma mem_acRawSucc_iff {n : ℕ} {prev : ℕ → V → Finset CascadeProcess} {j : V}
    {I : CascadeProcess} : I ∈ acRawSucc G Vp x0 d hDelay n prev j ↔ I ∈ prev n j ∨
      (antiContagionTStart hDelay + ((n + 1 : ℕ) : ℤ) = 0 ∧ I ∈ x0 j) ∨ (j ∈ Vp ∧ I = .procB ∧
        ((antiContagionTStart hDelay + ((n + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) = hDelay) ∨
      ∃ (k : V) (h : G.Adj k j), (I ∈ prev n k ∧ ∀ s < n, I ∉ prev s k) ∧
        d ⟨(k, j), h⟩ I (decide (I.other ∈ prev n j)) = .one := by
  classical
  dsimp only [acRawSucc]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def antiContagionNat (G : SimpleGraph V) (Vp : Finset V)
    (x0 : V → Finset CascadeProcess) (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (hDelay : WithTop ℤ) : ℕ → V → Finset CascadeProcess
  | 0 => protectorClosure G Vp (acRaw0 Vp x0 hDelay)
  | n + 1 => protectorClosure G Vp (acRawSucc G Vp x0 d hDelay n fun s ↦
      if _ : s ≤ n then antiContagionNat G Vp x0 d hDelay s else fun _ ↦ ∅)
termination_by n => n

private lemma antiContagionNat_zero :
    antiContagionNat G Vp x0 d hDelay 0 = protectorClosure G Vp (acRaw0 Vp x0 hDelay) := by
  rw [antiContagionNat]
private lemma antiContagionNat_succ (n : ℕ) : antiContagionNat G Vp x0 d hDelay (n + 1) =
    protectorClosure G Vp (acRawSucc G Vp x0 d hDelay n (antiContagionNat G Vp x0 d hDelay)) := by
  conv_lhs => rw [antiContagionNat]
  congr 1; ext j I; simp only [mem_acRawSucc_iff, le_rfl, ↓reduceDIte]
  refine or_congr_right (or_congr_right (or_congr_right (exists_congr fun _ ↦ exists_congr
    fun _ ↦ and_congr_left fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦
      forall_congr' fun hs ↦ by simp [hs.le])))
private lemma antiContagionNat_mono {m n : ℕ} (hmn : m ≤ n) (j : V) :
    antiContagionNat G Vp x0 d hDelay m j ⊆ antiContagionNat G Vp x0 d hDelay n j := by
  induction hmn with | refl => exact Finset.Subset.refl _ | step _ ih =>
    intro I hI; rw [antiContagionNat_succ]
    exact subset_protectorClosure G Vp _ j (mem_acRawSucc_iff.mpr (Or.inl (ih hI)))
private lemma protectorClosure_antiContagionNat (n : ℕ) :
    protectorClosure G Vp (antiContagionNat G Vp x0 d hDelay n) =
      antiContagionNat G Vp x0 d hDelay n := by
  cases n <;> [rw [antiContagionNat_zero]; rw [antiContagionNat_succ]] <;>
    exact protectorClosure_idem ..
end PrivateAntiContagion

section AntiContagionExplicit
variable {V : Type*} (G : SimpleGraph V) (Vp : Finset V) (x0 : V → Finset CascadeProcess)
  (d : G.Dart → CascadeProcess → Bool → TransferDuration) (hDelay : WithTop ℤ)

/-- Discrete-time network state `X_j^(t)` (`t : ℤ`) of the contagion/anti-contagion process. -/
noncomputable def antiContagionState (t : ℤ) (j : V) : Finset CascadeProcess :=
  if antiContagionTStart hDelay ≤ t then
    antiContagionNat G Vp x0 d hDelay (t - antiContagionTStart hDelay).toNat j else ∅

@[simp] theorem antiContagionState_of_lt {t : ℤ} (ht : t < antiContagionTStart hDelay) (j : V) :
    antiContagionState G Vp x0 d hDelay t j = ∅ := by
  dsimp only [antiContagionState]; exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr ht)

/-- Initial-step characterization of `antiContagionState` at `t = antiContagionTStart hDelay`. -/
theorem antiContagionState_tStart : antiContagionState G Vp x0 d hDelay
    (antiContagionTStart hDelay) = protectorClosure G Vp fun j ↦ by
      classical
      exact (if antiContagionTStart hDelay = 0 then x0 j else ∅) ∪
        (if j ∈ Vp ∧ (antiContagionTStart hDelay : WithTop ℤ) = hDelay then {.procB} else ∅) := by
  have hraw : acRaw0 Vp x0 hDelay = fun j ↦ by
      classical
      exact (if antiContagionTStart hDelay = 0 then x0 j else ∅) ∪
        (if j ∈ Vp ∧ (antiContagionTStart hDelay : WithTop ℤ) = hDelay then {.procB} else ∅) := by
    ext j I; rw [mem_acRaw0_iff, Finset.mem_union]; constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, rfl⟩) <;> [left; right] <;> simp [h1, h2]
    · rintro (h | h) <;> split_ifs at h with c
      · exact Or.inl ⟨c, h⟩
      · exact absurd h (Finset.notMem_empty _)
      · exact Or.inr ⟨c.1, c.2, Finset.mem_singleton.mp h⟩
      · exact absurd h (Finset.notMem_empty _)
  ext j I; dsimp only [antiContagionState]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, sub_self, Int.toNat_zero, antiContagionNat_zero,
    hraw]

private lemma antiContagionState_add_nat (n : ℕ) : antiContagionState G Vp x0 d hDelay
    (antiContagionTStart hDelay + n) = antiContagionNat G Vp x0 d hDelay n := by
  ext j I; dsimp only [antiContagionState]
  simp [show antiContagionTStart hDelay ≤ antiContagionTStart hDelay + (n : ℤ) by omega]

/-- First-infection time `T_i^I ∈ ℤ ∪ {∞}` for the contagion/anti-contagion dynamics. -/
noncomputable def antiContagionTime (i : V) (I : CascadeProcess) : WithTop ℤ := by
  classical
  exact if h : ∃ n : ℕ, I ∈ antiContagionState G Vp x0 d hDelay
      (antiContagionTStart hDelay + n) i then
    ((antiContagionTStart hDelay + (Nat.find h : ℤ)) : ℤ) else ⊤
end AntiContagionExplicit

section AntiContagionImplicit
variable {V : Type*} {G : SimpleGraph V} {Vp : Finset V} {x0 : V → Finset CascadeProcess}
  {d : G.Dart → CascadeProcess → Bool → TransferDuration} {hDelay : WithTop ℤ}

/-- Monotonicity of `antiContagionState` in time `t : ℤ`. -/
theorem antiContagionState_mono {s t : ℤ} (hst : s ≤ t) (j : V) :
    antiContagionState G Vp x0 d hDelay s j ⊆ antiContagionState G Vp x0 d hDelay t j := by
  by_cases hs : antiContagionTStart hDelay ≤ s
  · dsimp only [antiContagionState]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hs hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd (hs.trans hst) hc]
    exact antiContagionNat_mono (Int.toNat_le_toNat (sub_le_sub_right hst _)) j
  · rw [antiContagionState_of_lt G Vp x0 d hDelay (not_le.mp hs) j]; exact Finset.empty_subset _

@[simp] theorem antiContagionTime_le_coe_iff {i : V} {I : CascadeProcess} {t : ℤ} :
    antiContagionTime G Vp x0 d hDelay i I ≤ (t : WithTop ℤ) ↔
      I ∈ antiContagionState G Vp x0 d hDelay t i := by
  classical
  dsimp only [antiContagionTime]
  have hnat : I ∈ antiContagionState G Vp x0 d hDelay t i →
      antiContagionTStart hDelay + ((t - antiContagionTStart hDelay).toNat : ℤ) = t ∧
      I ∈ antiContagionState G Vp x0 d hDelay
        (antiContagionTStart hDelay + ((t - antiContagionTStart hDelay).toNat : ℤ)) i := by
    intro hm; have hle : antiContagionTStart hDelay ≤ t := by
      by_contra hlt; rw [antiContagionState_of_lt G Vp x0 d hDelay (not_le.mp hlt) i] at hm
      exact Finset.notMem_empty _ hm
    have heq : antiContagionTStart hDelay + ((t - antiContagionTStart hDelay).toNat : ℤ) = t := by
      omega
    exact ⟨heq, heq.symm ▸ hm⟩
  split_ifs with hex
  · rw [WithTop.coe_le_coe]
    refine ⟨fun hle ↦ antiContagionState_mono hle i (Nat.find_spec hex), fun hm ↦ ?_⟩
    obtain ⟨heq, hm'⟩ := hnat hm; have := Nat.find_min' hex hm'; omega
  · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
    exact fun hm ↦ hex ⟨_, (hnat hm).2⟩

@[simp] theorem antiContagionTime_eq_top_iff {i : V} {I : CascadeProcess} :
    antiContagionTime G Vp x0 d hDelay i I = ⊤ ↔
      ∀ t : ℤ, I ∉ antiContagionState G Vp x0 d hDelay t i := by
  refine ⟨fun htop t hm ↦ WithTop.coe_ne_top (top_le_iff.mp (htop ▸
      antiContagionTime_le_coe_iff.mpr hm)), fun hnot ↦ ?_⟩
  by_contra hne; obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
  exact hnot t (antiContagionTime_le_coe_iff.mp ht.symm.le)
end AntiContagionImplicit

/-- Reconstructed single-node state `X_i^(t)` from `WithTop ℤ` infection times (`eq:xit`). -/
noncomputable def stateFromTimesZ (ti : CascadeProcess → WithTop ℤ) (t : ℤ) :
    Finset CascadeProcess :=
  if (t : WithTop ℤ) < min (ti .procA) (ti .procB) then ∅ else if (t : WithTop ℤ) <
    max (ti .procA) (ti .procB) then (if ti .procA ≤ ti .procB then {.procA} else {.procB})
  else Finset.univ

@[simp] theorem mem_stateFromTimesZ_iff {ti : CascadeProcess → WithTop ℤ} {t : ℤ}
    {I : CascadeProcess} : I ∈ stateFromTimesZ ti t ↔ ti I ≤ (t : WithTop ℤ) := by
  dsimp only [stateFromTimesZ]; split_ifs with hmin hmax hab
  · simp only [Finset.notMem_empty, false_iff, not_le]; cases I <;>
      [exact lt_of_lt_of_le hmin (min_le_left _ _); exact lt_of_lt_of_le hmin (min_le_right _ _)]
  · rw [not_lt, min_eq_left hab] at hmin; rw [max_eq_right hab] at hmax
    cases I <;> simp [hmin, not_le.mpr hmax]
  · have hba := le_of_not_ge hab; rw [not_lt, min_eq_right hba] at hmin
    rw [max_eq_left hba] at hmax; cases I <;> simp [hmin, not_le.mpr hmax]
  · rw [not_lt] at hmax; simp only [Finset.mem_univ, true_iff]
    cases I <;> [exact (le_max_left _ _).trans hmax; exact (le_max_right _ _).trans hmax]

section AntiContagionTimeProps
variable {V : Type*} (G : SimpleGraph V) (Vp : Finset V) (x0 : V → Finset CascadeProcess)
  (d : G.Dart → CascadeProcess → Bool → TransferDuration) (hDelay : WithTop ℤ)

/-- Every infection time in the anti-contagion dynamics is at least `antiContagionTStart`. -/
theorem antiContagionTStart_le_antiContagionTime (i : V) (I : CascadeProcess) :
    (antiContagionTStart hDelay : WithTop ℤ) ≤ antiContagionTime G Vp x0 d hDelay i I := by
  rcases eq_top_or_lt_top (antiContagionTime G Vp x0 d hDelay i I) with htop | hlt
  · simp [htop]
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hlt.ne; rw [← ht, WithTop.coe_le_coe]
    by_contra hlt_t; have hm := antiContagionTime_le_coe_iff.mp ht.symm.le
    rw [antiContagionState_of_lt G Vp x0 d hDelay (not_le.mp hlt_t) i] at hm
    exact Finset.notMem_empty I hm

/-- Equation `eq:xit` remains valid for the anti-contagion dynamics at all `t : ℤ`. -/
@[simp] theorem stateFromTimesZ_antiContagionTime (i : V) (t : ℤ) :
    stateFromTimesZ (antiContagionTime G Vp x0 d hDelay i) t =
      antiContagionState G Vp x0 d hDelay t i := by ext I; simp

/-- **No-preemptive-spread specialization (`discussion.tex:52`)**: when `T_delay^B = ∞`, the
anti-contagion dynamics starts at `t = 0` (`antiContagionTStart ⊤ = 0`), vanishes for `t < 0`,
and has non-negative infection times `T_i^I ≥ 0`. -/
theorem antiContagion_noPreemptive_top {t : ℤ} (ht : t < 0) (j : V) :
    antiContagionTStart ⊤ = 0 ∧
      antiContagionState G Vp x0 d ⊤ t j = ∅ ∧
      ∀ i I, (0 : WithTop ℤ) ≤ antiContagionTime G Vp x0 d ⊤ i I :=
  ⟨rfl, antiContagionState_of_lt G Vp x0 d ⊤ ht j, fun i I ↦ by
    simpa only [antiContagionTStart_top, WithTop.coe_zero] using
      antiContagionTStart_le_antiContagionTime G Vp x0 d ⊤ i I⟩
end AntiContagionTimeProps

section AntiContagionProtector
variable {V : Type*} {G : SimpleGraph V} {Vp : Finset V} {x0 : V → Finset CascadeProcess}
  {d : G.Dart → CascadeProcess → Bool → TransferDuration} {hDelay : WithTop ℤ} {i : V}

/-- **Protector immunity to contagion `A`**: `.procA ∉ x0 i` and `.top` incoming `A`-transfers
imply `T_i^A = ∞`. -/
theorem antiContagionTime_procA_eq_top (hA : .procA ∉ x0 i)
    (hdA : ∀ (k : V) (hki : G.Adj k i) (b : Bool), d ⟨(k, i), hki⟩ .procA b = .top) :
    antiContagionTime G Vp x0 d hDelay i .procA = ⊤ := by
  rw [antiContagionTime_eq_top_iff]; intro t; by_cases ht : antiContagionTStart hDelay ≤ t
  · rw [show t = antiContagionTStart hDelay + ((t - antiContagionTStart hDelay).toNat : ℤ) by
      omega, antiContagionState_add_nat]
    generalize (t - antiContagionTStart hDelay).toNat = n; induction n with
    | zero => rw [antiContagionNat_zero, mem_protectorClosure_procA, mem_acRaw0_iff]
              rintro (⟨_, h⟩ | ⟨_, _, h⟩) <;> [exact hA h; exact absurd h (by decide)]
    | succ n ih =>
      rw [antiContagionNat_succ, mem_protectorClosure_procA, mem_acRawSucc_iff]
      rintro (h | ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨k, hki, _, hd⟩)
      · exact ih h
      · exact hA h
      · exact absurd h (by decide)
      · rw [hdA k hki _] at hd; exact absurd hd (by decide)
  · rw [antiContagionState_of_lt G Vp x0 d hDelay (not_le.mp ht) i]; exact Finset.notMem_empty _

private lemma mem_antiContagionNat_procB_step_cases (hB : .procB ∉ x0 i) (hA : .procA ∉ x0 i)
    (hdA : ∀ (k : V) (hki : G.Adj k i) (b : Bool), d ⟨(k, i), hki⟩ .procA b = .top) {n : ℕ}
    (hn : .procB ∈ antiContagionNat G Vp x0 d hDelay n i)
    (hmin : ∀ s < n, .procB ∉ antiContagionNat G Vp x0 d hDelay s i) :
    ((antiContagionTStart hDelay + (n : ℤ) : ℤ) : WithTop ℤ) = hDelay ∨
      ∃ k : V, G.Adj k i ∧ (antiContagionNat G Vp x0 d hDelay n k).Nonempty := by
  have fromRaw : ∀ S, antiContagionNat G Vp x0 d hDelay n = protectorClosure G Vp S →
      .procB ∈ protectorClosure G Vp S i → .procB ∈ S i ∨
        ∃ k : V, G.Adj k i ∧ (antiContagionNat G Vp x0 d hDelay n k).Nonempty := by
    intro S hS hBc
    have hSA : .procA ∉ S i := fun hm ↦ by
      have hle := antiContagionTime_le_coe_iff.mpr (show .procA ∈ antiContagionState G Vp x0 d
        hDelay (antiContagionTStart hDelay + n) i by
          rw [antiContagionState_add_nat, hS]; exact mem_protectorClosure_procA.mpr hm)
      rw [antiContagionTime_procA_eq_top hA hdA] at hle
      exact WithTop.coe_ne_top (top_le_iff.mp hle)
    rw [mem_protectorClosure_procB] at hBc; rcases hBc with h | ⟨_, u, hu, p, hp⟩; · exact Or.inl h
    by_cases hnil : p.Nil
    · cases hnil; obtain ⟨J, hJ⟩ := hu; cases J <;> [exact absurd hJ hSA; exact Or.inl hJ]
    · obtain ⟨k, hki, hk⟩ := exists_adj_nonempty_of_walk p hnil
        (hu.mono (subset_protectorClosure G Vp S u)) hp; exact Or.inr ⟨k, hki, hS ▸ hk⟩
  cases n with
  | zero =>
    rcases fromRaw _ antiContagionNat_zero (antiContagionNat_zero ▸ hn) with h | hnb
    · rw [mem_acRaw0_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, hd, _⟩ <;>
        [exact absurd h hB; exact Or.inl (by simpa using hd)]
    · exact Or.inr hnb
  | succ m =>
    rcases fromRaw _ (antiContagionNat_succ m) (antiContagionNat_succ m ▸ hn) with h | hnb
    · rw [mem_acRawSucc_iff] at h; rcases h with hp | ⟨_, hx⟩ | ⟨_, _, hd⟩ | ⟨k, hki, hkm, _⟩
      · exact absurd hp (hmin m (Nat.lt_succ_self m))
      · exact absurd hx hB
      · exact Or.inl hd
      · exact Or.inr ⟨k, hki, ⟨.procB, antiContagionNat_mono (Nat.le_succ m) k hkm.1⟩⟩
    · exact Or.inr hnb

/-- **Protector-node fixed-point identity (`discussion.tex:43`)**. -/
theorem antiContagionTime_procB_eq_min_inf [Fintype V] [DecidableRel G.Adj]
    (hi : i ∈ Vp) (hB : .procB ∉ x0 i) (hA : .procA ∉ x0 i)
    (hdA : ∀ (k : V) (hki : G.Adj k i) (b : Bool), d ⟨(k, i), hki⟩ .procA b = .top) :
    antiContagionTime G Vp x0 d hDelay i .procB = min hDelay ((G.neighborFinset i).inf fun k ↦
      min (antiContagionTime G Vp x0 d hDelay k .procA)
          (antiContagionTime G Vp x0 d hDelay k .procB)) := by
  refine le_antisymm (le_min ?_ (Finset.le_inf fun k hk ↦ ?_)) ?_
  · cases hDelay with | top => exact le_top | coe h =>
      refine antiContagionTime_le_coe_iff.mpr ?_
      have hle : antiContagionTStart (h : WithTop ℤ) ≤ h := by simp
      dsimp only [antiContagionState]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hle hc]
      have ht_eq : antiContagionTStart (h : WithTop ℤ) +
          ((h - antiContagionTStart (h : WithTop ℤ)).toNat : ℤ) = h := by omega
      cases hn : (h - antiContagionTStart (h : WithTop ℤ)).toNat with
      | zero => rw [hn] at ht_eq; rw [antiContagionNat_zero, mem_protectorClosure_procB]
                exact Or.inl (mem_acRaw0_iff.mpr (Or.inr ⟨hi, by
                  rw [antiContagionTStart_coe] at ht_eq ⊢; simp [show min h 0 = h by omega], rfl⟩))
      | succ m => rw [hn] at ht_eq; rw [antiContagionNat_succ, mem_protectorClosure_procB]
                  exact Or.inl (mem_acRawSucc_iff.mpr (Or.inr (Or.inr (Or.inl ⟨hi, rfl,
                    congrArg WithTop.some (by exact_mod_cast ht_eq)⟩))))
  · have hki := (G.mem_neighborFinset i k).mp hk |>.symm
    have hstep : ∀ I, antiContagionTime G Vp x0 d hDelay i .procB ≤
        antiContagionTime G Vp x0 d hDelay k I := fun I ↦ by
      rcases eq_top_or_lt_top (antiContagionTime G Vp x0 d hDelay k I) with htop | hlt
      · simp [htop]
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hlt.ne; rw [← ht]
        have hk_mem := antiContagionTime_le_coe_iff.mp ht.symm.le
        have hstart : antiContagionTStart hDelay ≤ t := by
          rw [← WithTop.coe_le_coe, ht]; exact antiContagionTStart_le_antiContagionTime ..
        let n := (t - antiContagionTStart hDelay).toNat
        have ht_eq : antiContagionTStart hDelay + (n : ℤ) = t := by omega
        refine antiContagionTime_le_coe_iff.mpr ?_
        rw [← ht_eq, antiContagionState_add_nat, ← protectorClosure_antiContagionNat] at hk_mem ⊢
        exact mem_protectorClosure_of_adj hi hki ⟨I, hk_mem⟩
    exact le_min (hstep .procA) (hstep .procB)
  · rcases eq_top_or_lt_top (antiContagionTime G Vp x0 d hDelay i .procB) with htop | hlt
    · simp [htop]
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hlt.ne; rw [← ht]
      have hstart : antiContagionTStart hDelay ≤ t := by
        rw [← WithTop.coe_le_coe, ht]; exact antiContagionTStart_le_antiContagionTime ..
      let n : ℕ := (t - antiContagionTStart hDelay).toNat
      have ht_eq : antiContagionTStart hDelay + (n : ℤ) = t := by omega
      have hn_mem : .procB ∈ antiContagionNat G Vp x0 d hDelay n i := by
        have := antiContagionTime_le_coe_iff.mp ht.symm.le
        rwa [← ht_eq, antiContagionState_add_nat] at this
      have hn_min : ∀ s < n, .procB ∉ antiContagionNat G Vp x0 d hDelay s i := fun s hs hm ↦ by
        have hle := antiContagionTime_le_coe_iff.mpr (by rwa [antiContagionState_add_nat] :
          .procB ∈ antiContagionState G Vp x0 d hDelay (antiContagionTStart hDelay + s) i)
        rw [← ht, WithTop.coe_le_coe] at hle; omega
      rcases mem_antiContagionNat_procB_step_cases hB hA hdA hn_mem hn_min with
        hd_eq | ⟨k, hki, I, hIk⟩
      · exact (min_le_left _ _).trans (by rw [← ht_eq, hd_eq])
      · refine (min_le_right _ _).trans
          ((Finset.inf_le ((G.mem_neighborFinset i k).mpr hki.symm)).trans ?_)
        have hle := antiContagionTime_le_coe_iff.mpr (by rwa [← ht_eq, antiContagionState_add_nat] :
          I ∈ antiContagionState G Vp x0 d hDelay t k)
        cases I <;> [exact (min_le_left _ _).trans hle; exact (min_le_right _ _).trans hle]
end AntiContagionProtector

section AntiContagionEmpty
variable {V : Type*} (G : SimpleGraph V) (x0 : V → Finset CascadeProcess)
  (d : G.Dart → CascadeProcess → Bool → TransferDuration) (hDelay : WithTop ℤ)

private lemma antiContagionNat_empty_lt {m : ℕ} (hm : antiContagionTStart hDelay + (m : ℤ) < 0)
    (j : V) : antiContagionNat G ∅ x0 d hDelay m j = ∅ := by
  induction m generalizing j with
  | zero => rw [antiContagionNat_zero, protectorClosure_empty]; ext I; simp only [mem_acRaw0_iff,
      Finset.notMem_empty, false_and, or_false, iff_false, not_and]; intro h0; omega
  | succ m ih =>
    rw [antiContagionNat_succ, protectorClosure_empty]; ext I
    have hm_em : ∀ v, antiContagionNat G ∅ x0 d hDelay m v = ∅ := fun v ↦ ih (by omega) v
    simp only [mem_acRawSucc_iff, Finset.notMem_empty, false_and, exists_false, false_or, or_false,
      hm_em, iff_false]; intro ⟨h0, _⟩; omega

private lemma antiContagionNat_empty_add {k : ℕ} (hk : antiContagionTStart hDelay + (k : ℤ) = 0)
    (r : ℕ) : antiContagionNat G ∅ x0 d hDelay (k + r) = icState G x0 d r := by
  induction r using Nat.strong_induction_on with | _ r ih => cases r with
  | zero => rw [add_zero]; cases k with
    | zero => ext j I; rw [antiContagionNat_zero, protectorClosure_empty, mem_acRaw0_iff,
        icState_zero]; simp [show antiContagionTStart hDelay = 0 by omega]
    | succ m =>
      ext j I; rw [antiContagionNat_succ, protectorClosure_empty, mem_acRawSucc_iff, icState_zero]
      have hm_em := antiContagionNat_empty_lt G x0 d hDelay (m := m) (by omega)
      have ht0 : antiContagionTStart hDelay + (↑m + 1) = 0 := by exact_mod_cast hk
      simp [hm_em, ht0]
  | succ r =>
    rw [show k + (r + 1) = (k + r) + 1 by omega]; ext j I
    rw [antiContagionNat_succ, protectorClosure_empty, mem_acRawSucc_iff, mem_icState_succ_iff,
      ih r (Nat.lt_succ_self r)]
    simp only [Finset.notMem_empty, false_and, false_or,
      show antiContagionTStart hDelay + ((k + r + 1 : ℕ) : ℤ) ≠ 0 by omega]
    refine or_congr_right (exists_congr fun u ↦ exists_congr fun _ ↦ and_congr_left fun _ ↦
      and_congr_right fun _ ↦ ⟨fun hprev r' hr' ↦ ?_, fun hprev s hs ↦ ?_⟩)
    · have := hprev (k + r') (by omega); rwa [ih r' (Nat.lt_succ_of_lt hr')] at this
    · by_cases hsk : s < k
      · rw [antiContagionNat_empty_lt G x0 d hDelay (by omega) u]; exact Finset.notMem_empty _
      · have := hprev (s - k) (by omega)
        rwa [← ih (s - k) (Nat.lt_succ_of_lt (by omega)), show k + (s - k) = s by omega] at this

/-- For `Vp = ∅` and `t < 0`, `antiContagionState` is identically empty. -/
theorem antiContagionState_empty_neg {t : ℤ} (ht : t < 0) (j : V) :
    antiContagionState G ∅ x0 d hDelay t j = ∅ := by
  by_cases hs : antiContagionTStart hDelay ≤ t
  · dsimp only [antiContagionState]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hs hc]
    exact antiContagionNat_empty_lt G x0 d hDelay (by omega) j
  · exact antiContagionState_of_lt G ∅ x0 d hDelay (not_le.mp hs) j

/-- **Exact `Vp = ∅` recovery (`discussion.tex:52`)**: `antiContagionState G ∅ = icState G`. -/
theorem antiContagionState_empty_nat (n : ℕ) :
    antiContagionState G ∅ x0 d hDelay (n : ℤ) = icState G x0 d n := by
  funext j; have h0 := (antiContagionTStart_le_zero hDelay).trans (Nat.cast_nonneg n)
  have hst0 := antiContagionTStart_le_zero hDelay; dsimp only [antiContagionState]
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd h0 hc, show (n - antiContagionTStart hDelay).toNat =
    (-antiContagionTStart hDelay).toNat + n by omega, antiContagionNat_empty_add G x0 d hDelay
      (k := (-antiContagionTStart hDelay).toNat) (by omega) n]

/-- **Exact `Vp = ∅` infection-time recovery**. -/
theorem antiContagionTime_empty (i : V) (I : CascadeProcess) :
    antiContagionTime G ∅ x0 d hDelay i I = (infectionTime G x0 d i I).map Nat.cast := by
  rcases eq_top_or_lt_top (infectionTime G x0 d i I) with htop | hlt
  · rw [htop, ENat.map_top, antiContagionTime_eq_top_iff]; intro t; by_cases ht0 : t < 0
    · rw [antiContagionState_empty_neg G x0 d hDelay ht0 i]; exact Finset.notMem_empty I
    · rw [show t = ((t.toNat : ℕ) : ℤ) by omega, antiContagionState_empty_nat]
      exact (infectionTime_eq_top_iff.mp htop) t.toNat
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne; rw [← hn, ENat.map_natCast]
    refine le_antisymm (antiContagionTime_le_coe_iff.mpr (by
      rw [antiContagionState_empty_nat]; exact infectionTime_le_coe_iff.mp hn.symm.le)) ?_
    by_contra hlt_a; rw [not_le] at hlt_a
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hlt_a.ne_top
    rw [← ht, WithTop.coe_lt_coe] at hlt_a; have hmem := antiContagionTime_le_coe_iff.mp ht.symm.le
    have ht_nn : 0 ≤ t := by by_contra hneg; exact Finset.notMem_empty I (by
      rwa [antiContagionState_empty_neg G x0 d hDelay (not_le.mp hneg) i] at hmem)
    rw [show t = ((t.toNat : ℕ) : ℤ) by omega, antiContagionState_empty_nat] at hmem
    have : n ≤ t.toNat := Nat.cast_le.mp (hn ▸ infectionTime_le_coe_iff.mpr hmem); omega
end AntiContagionEmpty
end AntiContagion

/-! ### 2. Choice of `T_max` and `cycleGraph 5` Counterexample (Section VII-D) -/
section TMaxChoice

/-- Under `G.IsAcyclic`, choosing `T_max ≥ max_C d_C` forces `tmaxEvent G T_max = Set.univ`. -/
theorem tmaxEvent_eq_univ_of_diam_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hAcyc : G.IsAcyclic) {T_max : ℕ}
    (hDiam : ∀ C : G.ConnectedComponent, C.toSimpleGraph.diam ≤ T_max) :
    tmaxEvent G T_max = Set.univ := by
  ext ω; simp only [mem_tmaxEvent_iff, Set.mem_univ, iff_true]; intro i I
  exact (infectionTime_le_component_diam_of_isAcyclic hAcyc ω.init ω.delays i I).imp
    (fun hle ↦ hle.trans (Nat.cast_le.mpr (hDiam (G.connectedComponentMk i)))) id

/-- Choosing `T_max ≥ max_C (|V_C| - 1)` always forces `tmaxEvent G T_max = Set.univ`. -/
theorem tmaxEvent_eq_univ_of_card_sub_one_le {V : Type*} [Finite V] (G : SimpleGraph V)
    {T_max : ℕ} (hCard : ∀ C : G.ConnectedComponent, Nat.card C.supp - 1 ≤ T_max) :
    tmaxEvent G T_max = Set.univ := by
  ext ω; simp only [mem_tmaxEvent_iff, Set.mem_univ, iff_true]; intro i I
  exact (infectionTime_le_component_card_sub_one G ω.init ω.delays i I).imp
    (fun hle ↦ hle.trans (Nat.cast_le.mpr (hCard (G.connectedComponentMk i)))) id

/-- Under `G.IsAcyclic` and `T_max ≥ max_C d_C`, `resampledMeasure` equals `diffusionMeasure`. -/
theorem resampledMeasure_eq_diffusionMeasure_of_diam_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hAcyc : G.IsAcyclic) (P_X0 : PMF (V → Finset CascadeProcess))
    (P_W : PMF ℕ) (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess)) {T_max : ℕ}
    (hDiam : ∀ C : G.ConnectedComponent, C.toSimpleGraph.diam ≤ T_max) :
    resampledMeasure G P_X0 P_W lam hlam P_obs T_max =
      diffusionMeasure G P_X0 P_W lam hlam P_obs := by
  rw [resampledMeasure_def, tmaxEvent_eq_univ_of_diam_le hAcyc hDiam, cond_univ]

/-- Choosing `T_max ≥ max_C (|V_C| - 1)` preserves `diffusionMeasure` under resampling. -/
theorem resampledMeasure_eq_diffusionMeasure_of_card_sub_one_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess)) {T_max : ℕ}
    (hCard : ∀ C : G.ConnectedComponent, Nat.card C.supp - 1 ≤ T_max) :
    resampledMeasure G P_X0 P_W lam hlam P_obs T_max =
      diffusionMeasure G P_X0 P_W lam hlam P_obs := by
  rw [resampledMeasure_def, tmaxEvent_eq_univ_of_card_sub_one_le G hCard, cond_univ]

/-- `cycleGraph 5` has no isolated vertices. -/
theorem hasNontrivialComponents_cycle5 : HasNontrivialComponents (SimpleGraph.cycleGraph 5) := by
  rw [hasNontrivialComponents_iff_forall_exists_adj]
  exact fun i ↦ ⟨i + 1, by rw [SimpleGraph.cycleGraph_adj]; right; simp⟩

/-- The diameter of `cycleGraph 5` is `2`. -/
theorem diam_cycle5 : (SimpleGraph.cycleGraph 5).diam = 2 := by
  have h1 (x : Fin 5) : (SimpleGraph.cycleGraph 5).Adj x (x + 1) := by
    rw [SimpleGraph.cycleGraph_adj]; right; simp
  have h_1 (x : Fin 5) : (SimpleGraph.cycleGraph 5).Adj x (x - 1) := by
    rw [SimpleGraph.cycleGraph_adj]; left; simp
  have hc : (SimpleGraph.cycleGraph 5).Connected := @SimpleGraph.connected_cycleGraph_add_one 4
  have hne := SimpleGraph.connected_iff_ediam_ne_top.mp hc
  have hle : (SimpleGraph.cycleGraph 5).ediam ≤ 2 := SimpleGraph.ediam_le_of_edist_le fun u v ↦ by
    obtain ⟨d, hd⟩ : ∃ d : Fin 5, v = u + d := ⟨v - u, by abel⟩; subst hd; fin_cases d
    · simp
    · exact (SimpleGraph.edist_le (Walk.cons (h1 u) .nil)).trans (by simp)
    · exact (SimpleGraph.edist_le (Walk.cons (h1 u) (Walk.cons
        (by simpa [add_assoc] using h1 (u + 1)) .nil))).trans (by simp)
    · exact (SimpleGraph.edist_le (Walk.cons (h_1 u) (Walk.cons (by
        have : (u - 1 : Fin 5) - 1 = u + 3 := by fin_cases u <;> decide
        simpa [this] using h_1 (u - 1)) .nil))).trans (by simp)
    · exact (SimpleGraph.edist_le (Walk.cons (by
        have : (u - 1 : Fin 5) = u + 4 := by fin_cases u <;> decide
        simpa [this] using h_1 u) .nil)).trans (by simp)
  refine le_antisymm ?_ ((hc.one_lt_dist_of_ne_of_not_adj (u := (0 : Fin 5)) (v := 2)
    (by decide) (by decide)).trans_le (SimpleGraph.dist_le_diam hne))
  rw [← Nat.cast_le (α := ℕ∞), SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne]; exact hle

/-- Initial source `{.procA}` at vertex `0` of `cycleGraph 5`. -/
def cycle5Init : Fin 5 → Finset CascadeProcess := fun k ↦ if k = 0 then {.procA} else ∅
/-- Observed snapshot on `cycleGraph 5` with `{0, 1, 2, 3}` infected with `A` and `4` clean. -/
def cycle5Obs : Fin 5 → Finset CascadeProcess := fun k ↦ if k = 4 then ∅ else {.procA}
private def cycle5Delays :
    (SimpleGraph.cycleGraph 5).Dart → CascadeProcess → Bool → TransferDuration := fun e _ _ ↦
  if (e.fst = 0 ∧ e.snd = 1) ∨ (e.fst = 1 ∧ e.snd = 2) ∨ (e.fst = 2 ∧ e.snd = 3)
    then .one else .top

private lemma cycle5_icState_three :
    icState (SimpleGraph.cycleGraph 5) cycle5Init cycle5Delays 3 = cycle5Obs := by
  have hd1 : ∀ u k h I b, cycle5Delays ⟨(u, k), h⟩ I b = .one →
      (u = 0 ∧ k = 1) ∨ (u = 1 ∧ k = 2) ∨ (u = 2 ∧ k = 3) := fun u k h I b hd ↦ by
    dsimp only [cycle5Delays] at hd; split_ifs at hd with hc; exact hc
  have hnoB : ∀ t k, .procB ∉ icState (SimpleGraph.cycleGraph 5) cycle5Init cycle5Delays t k := by
    intro t k; induction t generalizing k with
    | zero => rw [icState_zero]; dsimp only [cycle5Init]; split_ifs <;> decide
    | succ t ih =>
      rw [mem_icState_succ_iff]; rintro (h | ⟨u, _, ⟨hu, _⟩, _⟩) <;> [exact ih k h; exact ih u hu]
  have hA : ∀ t ≤ 3, ∀ k : Fin 5,
      .procA ∈ icState (SimpleGraph.cycleGraph 5) cycle5Init cycle5Delays t k ↔ k.val ≤ t := by
    intro t; induction t using Nat.strong_induction_on with | ind t ih => cases t with
    | zero => intro _ k; rw [icState_zero]; fin_cases k <;> simp [cycle5Init]
    | succ t =>
      intro ht k; rw [mem_icState_succ_iff, ih t (Nat.lt_succ_self t) (by omega) k]; constructor
      · rintro (h | ⟨u, h, ⟨hu, _⟩, hd⟩)
        · omega
        · have hu' := (ih t (Nat.lt_succ_self t) (by omega) u).mp hu
          rcases hd1 _ _ h _ _ hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
      · intro hk; by_cases hlt : k.val ≤ t
        · exact Or.inl hlt
        · have htk : (t = 0 ∧ k = 1) ∨ (t = 1 ∧ k = 2) ∨ (t = 2 ∧ k = 3) := by
            fin_cases k <;> omega
          rcases htk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨0, by decide, ⟨(ih 0 (by omega) (by omega) 0).mpr (by decide),
              fun s hs ↦ by omega⟩, by simp [cycle5Delays]⟩
          · exact Or.inr ⟨1, by decide, ⟨(ih 1 (by omega) (by omega) 1).mpr (by decide),
              fun s hs h ↦ by have := (ih s (by omega) (by omega) 1).mp h; simp at this; omega⟩,
              by simp [cycle5Delays]⟩
          · exact Or.inr ⟨2, by decide, ⟨(ih 2 (by omega) (by omega) 2).mpr (by decide),
              fun s hs h ↦ by have := (ih s (by omega) (by omega) 2).mp h; simp at this; omega⟩,
              by simp [cycle5Delays]⟩
  ext k I; cases I
  · rw [hA 3 le_rfl k]; fin_cases k <;> simp [cycle5Obs]
  · rw [iff_false_intro (hnoB 3 k), false_iff]; fin_cases k <;> simp [cycle5Obs]

/-- **Cyclic counterexample to `T_max = diam` (`discussion.tex:58-61`)**. -/
theorem cycle5_obsEvent_pos_inter_tmaxEvent_zero :
    let G := SimpleGraph.cycleGraph 5
    let lam : G.Dart → CascadeProcess → Bool → ℝ := fun _ _ _ ↦ 1 / 2
    let hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1 := fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩
    let P_X0 : PMF (Fin 5 → Finset CascadeProcess) := PMF.pure cycle5Init
    let P_W : PMF ℕ := truncGeomPMF (1 / 2) 0 ⊤ (by norm_num) (by norm_num) (by simp)
    let P_obs : Fin 5 → Finset CascadeProcess → PMF (Finset CascadeProcess) := fun _ x ↦ PMF.pure x
    0 < diffusionMeasure G P_X0 P_W lam hlam P_obs (obsEvent cycle5Obs) ∧
      diffusionMeasure G P_X0 P_W lam hlam P_obs (obsEvent cycle5Obs ∩ tmaxEvent G 2) = 0 := by
  intro G lam hlam P_X0 P_W P_obs; refine ⟨?_, ?_⟩
  · let ω₀ : DiffusionSample (Fin 5) G := ⟨cycle5Init, 3, cycle5Delays, cycle5Obs⟩
    have hpos : 0 < diffusionPMF G P_X0 P_W lam hlam P_obs ω₀ := by
      rw [diffusionPMF_apply]
      refine ENNReal.mul_pos (mul_ne_zero (mul_ne_zero (by simp [P_X0, ω₀]) ?_) ?_) ?_
      · rw [truncGeomPMF_apply]; exact (ENNReal.ofReal_pos.mpr ((truncGeomDist_pos_iff (by norm_num)
          (by norm_num) (by simp)).mpr ⟨Nat.zero_le 3, le_top⟩)).ne'
      · rw [activationPMF_apply, fullActivationKernel_apply]; simp_rw [edgeActivationKernel_apply]
        exact (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun e _ ↦ Finset.prod_pos fun I _ ↦
          Finset.prod_pos fun b _ ↦ by simp only [ω₀, lam]; cases cycle5Delays e I b <;>
            [rw [activationProb_one]; rw [activationProb_top]] <;> norm_num)).ne'
      · rw [obsSnapshotPMF_apply]; simp [P_obs, ω₀, G, cycle5_icState_three]
    exact hpos.trans_le (by
      rw [← diffusionMeasure_singleton]
      exact measure_mono (Set.singleton_subset_iff.mpr (mem_obsEvent_iff.mpr rfl)))
  · rw [diffusionMeasure_apply]; refine tsum_eq_zero_iff.mpr fun ω ↦ ?_
    by_cases hmem : ω ∈ obsEvent cycle5Obs ∩ tmaxEvent G 2
    · rw [Set.indicator_of_mem hmem]; by_contra hne; rw [diffusionPMF_apply] at hne
      have hinit : ω.init = cycle5Init := by by_contra h; exact hne (by simp [P_X0, h])
      have hobs : icState G cycle5Init ω.delays ω.obsTime = cycle5Obs := by
        ext i I; by_contra hne_i
        have hp0 : P_obs i (icState G ω.init ω.delays ω.obsTime i) (ω.snapshot i) = 0 := by
          rw [mem_obsEvent_iff.mp hmem.1, hinit]; simp only [P_obs, PMF.pure_apply]
          split_ifs with heq <;> [exact False.elim (hne_i (by rw [heq])); rfl]
        exact hne (by rw [obsSnapshotPMF_apply, Finset.prod_eq_zero (Finset.mem_univ i) hp0]; simp)
      have h3_le : infectionTime G cycle5Init ω.delays 3 .procA ≤ (ω.obsTime : ℕ∞) :=
        infectionTime_le_coe_iff.mpr (by rw [hobs]; simp [cycle5Obs])
      have h3_tmax : infectionTime G cycle5Init ω.delays 3 .procA ≤ 2 := by
        rcases (mem_tmaxEvent_iff.mp hmem.2) 3 .procA with hle | htop
        · exact hinit ▸ hle
        · exact absurd (hinit ▸ htop) (lt_of_le_of_lt h3_le (ENat.natCast_lt_top _)).ne
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
        (lt_of_le_of_lt h3_tmax (ENat.natCast_lt_top 2)).ne
      have hn_le : n ≤ 2 := Nat.cast_le.mp (hn ▸ h3_tmax)
      obtain ⟨u, p, _, hp_len, hu_x0, hp_le⟩ := exists_isPath_of_infectionTime_eq_coe hn.symm
      have hu0 : u = 0 := by by_contra h; simp [cycle5Init, h] at hu_x0
      subst hu0
      have hp4 : (4 : Fin 5) ∈ p.support := by
        cases p with | @cons _ a _ h0a p1 => cases p1 with
        | nil => exact absurd h0a (by decide)
        | @cons _ b _ hab p2 => cases p2 with
          | nil =>
            have ha4 : a = 4 := by fin_cases a <;>
              first | exact absurd h0a (by decide) | exact absurd hab (by decide) | rfl
            subst ha4; simp
          | cons _ _ => simp only [Walk.length_cons] at hp_len; omega
      have h4_mem : .procA ∈ icState G cycle5Init ω.delays ω.obsTime 4 :=
        infectionTime_le_coe_iff.mp ((hp_le 4 hp4).trans (hn ▸ h3_le))
      rw [hobs] at h4_mem; simp [cycle5Obs] at h4_mem
    · simp [Set.indicator_of_notMem hmem]
end TMaxChoice

/-! ### 3. Unique Sources with Uniform Prior Probabilities (Section VII-E) -/
section UniqueSources

/-- Factorized approximation `f_{X_i^(0)}` (`eq:fxi0-uniquesources`) for unique sources. -/
noncomputable def uniqueSourceNodePrior (n : ℕ) (x0i : Finset CascadeProcess) : ℝ :=
  if x0i = ∅ then (1 - 1 / (n : ℝ)) ^ 2
  else if x0i = {.procA} ∨ x0i = {.procB} then (1 / (n : ℝ)) * (1 - 1 / (n : ℝ))
  else 1 / (n : ℝ) ^ 2

@[simp] theorem uniqueSourceNodePrior_apply (n : ℕ) (x0i : Finset CascadeProcess) :
    uniqueSourceNodePrior n x0i = if x0i = ∅ then (1 - 1 / (n : ℝ)) ^ 2
      else if x0i = {.procA} ∨ x0i = {.procB} then (1 / (n : ℝ)) * (1 - 1 / (n : ℝ))
      else 1 / (n : ℝ) ^ 2 := by rfl

/-- Non-negativity of `uniqueSourceNodePrior n` whenever `n ≥ 1`. -/
theorem uniqueSourceNodePrior_nonneg {n : ℕ} (hn : 1 ≤ n) (x0i : Finset CascadeProcess) :
    0 ≤ uniqueSourceNodePrior n x0i := by
  have hle : (1 : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hn) (by positivity)
  rw [uniqueSourceNodePrior_apply]; split_ifs <;> first | exact sq_nonneg _ |
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hle) | positivity

/-- Normalization sum `∑ x0i, uniqueSourceNodePrior n x0i = 1`. -/
theorem sum_uniqueSourceNodePrior (n : ℕ) :
    ∑ x0i : Finset CascadeProcess, uniqueSourceNodePrior n x0i = 1 := by
  have huniv : (Finset.univ : Finset (Finset CascadeProcess)) =
      {∅, {.procA}, {.procB}, {.procA, .procB}} := by decide
  have hAB : uniqueSourceNodePrior n {.procA, .procB} = 1 / (n : ℝ) ^ 2 := by
    rw [uniqueSourceNodePrior_apply]; split_ifs <;> first | exact absurd ‹_› (by decide) | rfl
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hAB]
  simp only [uniqueSourceNodePrior_apply, ↓reduceIte, or_true, true_or,
    show ({.procA} : Finset CascadeProcess) ≠ ∅ by decide,
    show ({.procB} : Finset CascadeProcess) ≠ ∅ by decide]; ring

/-- `uniqueSourceNodePrior n` is a valid probability distribution on `Finset CascadeProcess` for
`n ≥ 1`. -/
theorem isProbDist_uniqueSourceNodePrior {n : ℕ} (hn : 1 ≤ n) :
    IsProbDist (uniqueSourceNodePrior n) :=
  isProbDist_iff.mpr ⟨uniqueSourceNodePrior_nonneg hn, sum_uniqueSourceNodePrior n⟩

section UniqueSourceJoint
variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- Uniform joint prior `PMF` over all pairs `(sA, sB) ∈ V × V` of unique initial sources. -/
noncomputable def uniqueSourceJointPMF : PMF (V → Finset CascadeProcess) :=
  (PMF.ofFintype (fun _ : V × V ↦ (Fintype.card (V × V) : ℝ≥0∞)⁻¹) card_inv_sum_eq_one).map
    fun s i ↦ (if i = s.1 then {.procA} else ∅) ∪ (if i = s.2 then {.procB} else ∅)

/-- Unapplied definitional equality for `uniqueSourceJointPMF`. -/
theorem uniqueSourceJointPMF_def : uniqueSourceJointPMF (V := V) = (PMF.ofFintype
      (fun _ : V × V ↦ (Fintype.card (V × V) : ℝ≥0∞)⁻¹) card_inv_sum_eq_one).map
    fun s i ↦ (if i = s.1 then {.procA} else ∅) ∪ (if i = s.2 then {.procB} else ∅) := by rfl

/-- Single-node marginal of `uniqueSourceJointPMF` equals `uniqueSourceNodePrior (Fintype.card V)`
(`eq:fxi0-uniquesources`). -/
theorem uniqueSourceJointPMF_node_eq (i : V) (x0i : Finset CascadeProcess) :
    ((uniqueSourceJointPMF (V := V)).map (· i) x0i).toReal =
      uniqueSourceNodePrior (Fintype.card V) x0i := by
  let g : V × V → V → Finset CascadeProcess := fun s j ↦
    (if j = s.1 then {.procA} else ∅) ∪ (if j = s.2 then {.procB} else ∅)
  rw [uniqueSourceJointPMF_def, PMF.map_comp, PMF.map_apply, tsum_fintype (L := .unconditional _)]
  simp only [Function.comp_apply, PMF.ofFintype_apply]
  rw [show (∑ b : V × V, @ite ℝ≥0∞ (x0i = g b i) (Classical.propDecidable _)
      (Fintype.card (V × V) : ℝ≥0∞)⁻¹ 0) = ((Finset.univ.filter fun s : V × V ↦
        g s i = x0i).card : ℝ≥0∞) * (Fintype.card (V × V) : ℝ≥0∞)⁻¹ from by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp_all [eq_comm]]
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_prod, Nat.cast_mul, ← div_eq_mul_inv]
  have hfilt : (Finset.univ.filter fun s : V × V ↦ g s i = x0i) =
      (Finset.univ.filter fun sA : V ↦ i = sA ↔ .procA ∈ x0i) ×ˢ
      (Finset.univ.filter fun sB : V ↦ i = sB ↔ .procB ∈ x0i) := by
    ext ⟨sA, sB⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, g, Finset.ext_iff]
    have hA : .procA ∈ (if i = sA then ({.procA} : Finset CascadeProcess) else ∅) ∪
        (if i = sB then ({.procB} : Finset CascadeProcess) else ∅) ↔ i = sA := by
      simp only [Finset.mem_union]; constructor
      · rintro (h | h) <;> split_ifs at h with hc <;> simp_all
      · intro h; left; simp [h]
    have hB : .procB ∈ (if i = sA then ({.procA} : Finset CascadeProcess) else ∅) ∪
        (if i = sB then ({.procB} : Finset CascadeProcess) else ∅) ↔ i = sB := by
      simp only [Finset.mem_union]; constructor
      · rintro (h | h) <;> split_ifs at h with hc <;> simp_all
      · intro h; right; simp [h]
    exact ⟨fun h ↦ ⟨hA.symm.trans (h .procA), hB.symm.trans (h .procB)⟩,
      fun ⟨ha, hb⟩ I ↦ by cases I <;> [exact hA.trans ha; exact hB.trans hb]⟩
  rw [hfilt, Finset.card_product, Nat.cast_mul]
  have hceq : (Finset.univ.filter fun s : V ↦ i = s).card = 1 := by
    rw [show (Finset.univ.filter fun s : V ↦ i = s) = {i} by ext s; simp [eq_comm]]; simp
  have hcne : (Finset.univ.filter fun s : V ↦ i ≠ s).card = Fintype.card V - 1 := by
    rw [show (Finset.univ.filter fun s : V ↦ i ≠ s) = Finset.univ.erase i by
      ext s; simp [Finset.mem_erase, ne_comm]]; simp
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsub : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hx : x0i = ∅ ∨ x0i = {.procA} ∨ x0i = {.procB} ∨ x0i = {.procA, .procB} :=
    (by decide : ∀ x : Finset CascadeProcess,
      x = ∅ ∨ x = {.procA} ∨ x = {.procB} ∨ x = {.procA, .procB}) x0i
  rcases hx with rfl | rfl | rfl | rfl
  · simp [hcne, hsub]; field_simp
  · simp [hceq, hcne, hsub, show ({.procA} : Finset CascadeProcess) ≠ ∅ by decide]; field_simp
  · simp [hceq, hcne, hsub, show ({.procB} : Finset CascadeProcess) ≠ ∅ by decide]; field_simp
  · have hAB : uniqueSourceNodePrior (Fintype.card V) {.procA, .procB} =
        1 / (Fintype.card V : ℝ) ^ 2 := by
      rw [uniqueSourceNodePrior_apply]; split_ifs <;> first | exact absurd ‹_› (by decide) | rfl
    rw [hAB]; simp [hceq]; field_simp

/-- When `2 ≤ Fintype.card V`, `uniqueSourceJointPMF` is not representable as any
`factorizedInitPrior` (`discussion.tex:71`). -/
theorem uniqueSourceJointPMF_ne_factorizedInitPrior (hV : 2 ≤ Fintype.card V)
    (fX0_node : V → Finset CascadeProcess → ℝ) :
    (fun x0 ↦ (uniqueSourceJointPMF (V := V) x0).toReal) ≠ factorizedInitPrior fX0_node := by
  intro heq; have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : ∀ s : V × V, 0 < (uniqueSourceJointPMF (V := V) fun i ↦
      (if i = s.1 then {.procA} else ∅) ∪ (if i = s.2 then {.procB} else ∅)).toReal := fun s ↦ by
    refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
    rw [uniqueSourceJointPMF_def, PMF.map_apply, ne_eq, tsum_eq_zero_iff]; intro h0
    have hs := h0 s; split_ifs at hs with hc
    · rw [PMF.ofFintype_apply, ENNReal.inv_eq_zero] at hs; exact ENNReal.natCast_ne_top _ hs
    · exact absurd rfl hc
  have hne : ∀ i : V, fX0_node i ∅ ≠ 0 := fun i hz ↦ by
    obtain ⟨w, hwi⟩ := exists_ne i
    have hx : 0 < factorizedInitPrior fX0_node (fun j ↦
        (if j = w then {.procA} else ∅) ∪ (if j = w then {.procB} else ∅)) := heq ▸ hpos (w, w)
    exact hx.ne' (by
      rw [factorizedInitPrior_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hwi.symm, hz]))
  have hts : uniqueSourceJointPMF (V := V) (fun _ ↦ ∅) = 0 := by
    rw [uniqueSourceJointPMF_def, PMF.map_apply, tsum_eq_zero_iff]; intro s; split_ifs with h
    · have hs1 := congrFun h s.1; simp only [ite_true] at hs1
      exact absurd hs1.symm (Finset.insert_ne_empty _ _)
    · rfl
  exact (factorizedInitPrior_apply fX0_node (fun _ ↦ ∅) ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦
    hne i) (by rw [← congrFun heq (fun _ ↦ ∅), hts, ENNReal.toReal_zero])
end UniqueSourceJoint
end UniqueSources

/-! ### 4. Single IC Process and Multi-Process Complexity (Sections VII-F and VII-G) -/
section SingleAndMultiProcess

section SingleICExplicit
variable {V : Type*} (G : SimpleGraph V) (x0A : V → Bool) (dA : G.Dart → TransferDuration)

/-- Discrete-time state `X_j^(t) ∈ {false, true}` of the classical single-process IC model. -/
noncomputable def singleICState : ℕ → V → Bool
  | 0 => x0A
  | t + 1 => fun j ↦ by
      classical
      exact singleICState t j || decide (∃ (i : V) (h : G.Adj i j),
        (singleICState t i = true ∧ ∀ s < t, singleICState s i = false) ∧ dA ⟨(i, j), h⟩ = .one)
termination_by t => t

@[simp] theorem singleICState_zero : singleICState G x0A dA 0 = x0A := by rw [singleICState]

/-- First-infection time `T_i^A ∈ ℕ∞` in the classical single-process IC model. -/
noncomputable def singleInfectionTime (i : V) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : singleICState G x0A dA t i = true), (t : ℕ∞)

/-- Unapplied definitional equality for `singleInfectionTime`. -/
theorem singleInfectionTime_def : singleInfectionTime G x0A dA = fun i ↦
    ⨅ (t : ℕ) (_ : singleICState G x0A dA t i = true), (t : ℕ∞) := by rfl
end SingleICExplicit

section SingleICImplicit
variable {V : Type*} {G : SimpleGraph V} {x0A : V → Bool} {dA : G.Dart → TransferDuration}

@[simp] theorem singleICState_succ_eq_true_iff {t : ℕ} {j : V} :
    singleICState G x0A dA (t + 1) j = true ↔ singleICState G x0A dA t j = true ∨
      ∃ (i : V) (h : G.Adj i j), (singleICState G x0A dA t i = true ∧
        ∀ s < t, singleICState G x0A dA s i = false) ∧ dA ⟨(i, j), h⟩ = .one := by
  conv_lhs => rw [singleICState]; simp only [Bool.or_eq_true, decide_eq_true_eq]

/-- Monotonicity of `singleICState` in time `t`. -/
theorem singleICState_mono {s t : ℕ} (hst : s ≤ t) (j : V)
    (hs : singleICState G x0A dA s j = true) : singleICState G x0A dA t j = true := by
  induction hst with | refl => exact hs | step _ ih =>
    exact singleICState_succ_eq_true_iff.mpr (Or.inl ih)

@[simp] theorem singleInfectionTime_le_coe_iff {i : V} {n : ℕ} :
    singleInfectionTime G x0A dA i ≤ (n : ℕ∞) ↔ singleICState G x0A dA n i = true := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ iInf₂_le n hmem⟩; by_contra hnot
  have hgt : ((n + 1 : ℕ) : ℕ∞) ≤ singleInfectionTime G x0A dA i := le_iInf₂ fun _ ht ↦
    Nat.cast_le.mpr <| Nat.lt_iff_add_one_le.mp <| Nat.lt_of_not_ge fun hle_t ↦
      hnot (singleICState_mono hle_t i ht)
  exact absurd (hgt.trans hle) (by norm_cast; omega)

@[simp] theorem singleInfectionTime_eq_top_iff {i : V} :
    singleInfectionTime G x0A dA i = ⊤ ↔ ∀ t : ℕ, singleICState G x0A dA t i = false := by
  simp [singleInfectionTime]
end SingleICImplicit

section SingleICReduction
variable {V : Type*} (G : SimpleGraph V) {x0 : V → Finset CascadeProcess}

/-- When `.procB` is absent initially everywhere, `.procB` never appears in `icState`. -/
theorem icState_procB_notMem_of_forall_notMem (hx0 : ∀ i, .procB ∉ x0 i)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (t : ℕ) (j : V) :
    .procB ∉ icState G x0 d t j := by
  induction t generalizing j with | zero => simp [hx0 j] | succ t ih =>
    rw [mem_icState_succ_iff]; rintro (h | ⟨k, _, ⟨hk, _⟩, _⟩) <;> [exact ih j h; exact ih k hk]

/-- When `.procB` is absent initially everywhere, `T_i^B = ∞` at every node `i`. -/
theorem infectionTime_procB_eq_top_of_forall_notMem (hx0 : ∀ i, .procB ∉ x0 i)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (i : V) :
    infectionTime G x0 d i .procB = ⊤ :=
  infectionTime_eq_top_iff.mpr fun t ↦ icState_procB_notMem_of_forall_notMem G hx0 d t i

/-- Exact reduction of `icState` to `singleICState` when `.procB` is absent initially. -/
theorem icState_eq_singleICState (hx0 : ∀ i, .procB ∉ x0 i)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (t : ℕ) (j : V) :
    icState G x0 d t j =
      if singleICState G (fun k ↦ decide (.procA ∈ x0 k)) (fun e ↦ d e .procA false) t j
        then {.procA} else ∅ := by
  let x0A : V → Bool := fun k ↦ decide (.procA ∈ x0 k)
  let dA : G.Dart → TransferDuration := fun e ↦ d e .procA false
  have hmemA : ∀ m v, .procA ∈ icState G x0 d m v ↔ singleICState G x0A dA m v = true := by
    intro m; induction m using Nat.strong_induction_on with | ind m ih => cases m with
      | zero => intro v; simp [x0A]
      | succ m =>
        intro v; rw [mem_icState_succ_iff, singleICState_succ_eq_true_iff,
          ih m (Nat.lt_succ_self m) v]
        refine or_congr_right (exists_congr fun u ↦ exists_congr fun _ ↦ ?_)
        have hB : decide (CascadeProcess.procA.other ∈ icState G x0 d m v) = false := by
          simp [icState_procB_notMem_of_forall_notMem G hx0 d m v]
        rw [hB]; simp only [dA, ih m (Nat.lt_succ_self m)]
        refine and_congr_left fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun s ↦
          forall_congr' fun hs ↦ ?_
        cases hsu : singleICState G x0A dA s u <;> simp [ih s (Nat.lt_succ_of_lt hs) u, hsu]
  ext I; cases I
  · split_ifs with h <;> simp [hmemA t j, x0A, dA, h]
  · split_ifs <;> simp [icState_procB_notMem_of_forall_notMem G hx0 d t j]

/-- Exact reduction of `infectionTime` for `.procA` to `singleInfectionTime`. -/
theorem infectionTime_eq_singleInfectionTime (hx0 : ∀ i, .procB ∉ x0 i)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (i : V) :
    infectionTime G x0 d i .procA =
      singleInfectionTime G (fun k ↦ decide (.procA ∈ x0 k)) (fun e ↦ d e .procA false) i := by
  have hiff : ∀ t : ℕ, .procA ∈ icState G x0 d t i ↔
      singleICState G (fun k ↦ decide (.procA ∈ x0 k)) (fun e ↦ d e .procA false) t i = true := by
    intro t; rw [icState_eq_singleICState G hx0 d t i]; split_ifs <;> simp_all
  simp only [infectionTime_apply, singleInfectionTime_def, hiff]

/-- Invariance of `infectionTime` when `.procB` is absent initially under changing unused
`B`- and `false→true`-conditioned transfer durations (`discussion.tex:84`). -/
theorem infectionTime_congr_procA_false (hx0 : ∀ i, .procB ∉ x0 i)
    {d₁ d₂ : G.Dart → CascadeProcess → Bool → TransferDuration}
    (hd : ∀ e, d₁ e .procA false = d₂ e .procA false) :
    infectionTime G x0 d₁ = infectionTime G x0 d₂ := by
  ext i I; cases I
  · rw [infectionTime_eq_singleInfectionTime G hx0 d₁ i,
      infectionTime_eq_singleInfectionTime G hx0 d₂ i]; congr 1; funext e; exact hd e
  · rw [infectionTime_procB_eq_top_of_forall_notMem G hx0 d₁ i,
      infectionTime_procB_eq_top_of_forall_notMem G hx0 d₂ i]
end SingleICReduction

/-- Variable-node domain `v'_{j → i}` for `l` independent-cascade processes
(`discussion.tex:91`). -/
abbrev MultiProcessDartVar (wMin : ℕ) (wMax : ℕ∞) (T_max l : ℕ) : Type :=
  TruncObsTime wMin wMax T_max × (Fin l → TruncTime T_max) × (Fin l → Fin 2)

/-- Exact cardinality of the `l`-process infection-time and relative-sign tuple. -/
theorem card_multiProcess_timeSign (T_max l : ℕ) :
    Fintype.card ((Fin l → TruncTime T_max) × (Fin l → Fin 2)) = (T_max + 2) ^ l * 2 ^ l := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    card_boundedTime, Fintype.card_fin]
/-- Exact cardinality of `MultiProcessDartVar` for `l` processes. -/
theorem card_multiProcess_varNode (wMin : ℕ) (wMax : ℕ∞) (T_max l : ℕ) :
    Fintype.card (MultiProcessDartVar wMin wMax T_max l) =
      Fintype.card (TruncObsTime wMin wMax T_max) * (T_max + 2) ^ l * 2 ^ l := by
  dsimp only [MultiProcessDartVar]; rw [Fintype.card_prod, card_multiProcess_timeSign, mul_assoc]
/-- Asymptotic cardinality bound `(T_max + 2) ^ (l + 1) * 2 ^ l` for `MultiProcessDartVar`. -/
theorem card_multiProcess_varNode_le (wMin : ℕ) (wMax : ℕ∞) (T_max l : ℕ) :
    Fintype.card (MultiProcessDartVar wMin wMax T_max l) ≤ (T_max + 2) ^ (l + 1) * 2 ^ l := by
  rw [card_multiProcess_varNode, pow_succ']
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  rw [Fintype.card_option, Fintype.card_coe]
  have hle : ((Finset.Ico wMin (T_max + 1)).filter fun w : ℕ ↦ (w : ℕ∞) ≤ wMax).card ≤
      T_max + 1 := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
  omega
end SingleAndMultiProcess

/-! ### 5. Intended-Domain Joint Non-Vacuity Witnesses -/
section NonVacuityWitnesses

/-- `pathGraph 3` has no isolated vertices. -/
theorem hasNontrivialComponents_path3 : HasNontrivialComponents (SimpleGraph.pathGraph 3) := by
  rw [hasNontrivialComponents_iff_forall_exists_adj]; intro i
  fin_cases i <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩]

/-- `pathGraph 3` is a tree. -/
theorem isTree_path3 : (SimpleGraph.pathGraph 3).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.connected_pathGraph_add_one 2, ?_⟩
  have hcard : Nat.card (SimpleGraph.pathGraph 3).edgeSet = 2 := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, show (Finset.univ :
        Finset (SimpleGraph.pathGraph 3).edgeSet) = {⟨s(0, 1), by decide⟩, ⟨s(1, 2), by decide⟩} by
      ext ⟨q, hq⟩; induction q using Sym2.ind with
      | _ a b => fin_cases a <;> fin_cases b <;> revert hq <;> simp [SimpleGraph.pathGraph_adj],
      Finset.card_pair (by decide)]
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `pathGraph 3` is acyclic. -/
theorem isAcyclic_path3 : (SimpleGraph.pathGraph 3).IsAcyclic := isTree_path3.isAcyclic

/-- Joint intended-domain diffusion witness on `pathGraph 3`. -/
theorem path3_resampledMeasure_obsEvent_pos :
    let G := SimpleGraph.pathGraph 3
    let fX0_node : Fin 3 → Finset CascadeProcess → ℝ := fun _ _ ↦ 1 / 4
    let P_X0 : PMF (Fin 3 → Finset CascadeProcess) :=
      PMF.ofFintype (fun _ ↦ (Fintype.card (Fin 3 → Finset CascadeProcess) : ℝ≥0∞)⁻¹)
        card_inv_sum_eq_one
    let P_W : PMF ℕ := truncGeomPMF (1 / 2) 0 ⊤ (by norm_num) (by norm_num) (by simp)
    let lam : G.Dart → CascadeProcess → Bool → ℝ := fun _ _ _ ↦ 1 / 2
    let hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1 := fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩
    let P_obs : Fin 3 → Finset CascadeProcess → PMF (Finset CascadeProcess) := fun _ _ ↦
      PMF.ofFintype (fun _ ↦ (Fintype.card (Finset CascadeProcess) : ℝ≥0∞)⁻¹)
        card_inv_sum_eq_one
    let xTilde : Fin 3 → Finset CascadeProcess := fun i ↦ if i = 2 then ∅ else {.procA}
    HasNontrivialComponents G ∧ G.IsAcyclic ∧
      (∀ x0, (P_X0 x0).toReal = factorizedInitPrior fX0_node x0) ∧
      (∀ x0, 0 < P_X0 x0) ∧ (∀ w, 0 < P_W w) ∧ (∀ i x y, 0 < P_obs i x y) ∧
      tmaxEvent G 2 = Set.univ ∧
      0 < resampledMeasure G P_X0 P_W lam hlam P_obs 2 (obsEvent xTilde) := by
  intro G fX0_node P_X0 P_W lam hlam P_obs xTilde
  have hcard3 : ∀ C : G.ConnectedComponent, Nat.card C.supp - 1 ≤ 2 := fun C ↦ by
    have hle := Nat.card_le_card_of_injective (α := C.supp) (β := Fin 3)
      Subtype.val Subtype.coe_injective
    rw [Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at hle; omega
  have hX0_pos : ∀ x0, 0 < P_X0 x0 := fun _ ↦ by simp [P_X0, ENNReal.inv_pos]
  have hW_pos : ∀ w, 0 < P_W w := fun w ↦ by
    rw [truncGeomPMF_apply, ENNReal.ofReal_pos]
    exact (truncGeomDist_pos_iff (by norm_num) (by norm_num) (by simp)).mpr ⟨Nat.zero_le w, le_top⟩
  have hobs_pos : ∀ i x y, 0 < P_obs i x y := fun _ _ _ ↦ by simp [P_obs, ENNReal.inv_pos]
  refine ⟨hasNontrivialComponents_path3, isAcyclic_path3, fun x0 ↦ by
      simp only [P_X0, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        factorizedInitPrior_apply, fX0_node, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_pi, card_finset_cascadeProcess]; norm_num,
    hX0_pos, hW_pos, hobs_pos, tmaxEvent_eq_univ_of_card_sub_one_le G hcard3, ?_⟩
  rw [resampledMeasure_eq_diffusionMeasure_of_card_sub_one_le G P_X0 P_W lam hlam P_obs hcard3]
  let ω₀ : DiffusionSample (Fin 3) G := ⟨fun _ ↦ ∅, 0, fun _ _ _ ↦ .top, xTilde⟩
  have hpos : 0 < diffusionPMF G P_X0 P_W lam hlam P_obs ω₀ := by
    rw [diffusionPMF_apply]
    refine ENNReal.mul_pos (mul_ne_zero (mul_ne_zero (hX0_pos _).ne' (hW_pos _).ne') ?_) ?_
    · rw [activationPMF_apply, fullActivationKernel_apply]; simp_rw [edgeActivationKernel_apply]
      exact (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun e _ ↦ Finset.prod_pos fun I _ ↦
        Finset.prod_pos fun b _ ↦ by simp [ω₀, lam]; norm_num)).ne'
    · rw [obsSnapshotPMF_apply]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        (hobs_pos i (icState G ω₀.init ω₀.delays ω₀.obsTime i) (ω₀.snapshot i)).ne'
  exact hpos.trans_le (by
    rw [← diffusionMeasure_singleton]
    exact measure_mono (Set.singleton_subset_iff.mpr (mem_obsEvent_iff.mpr rfl)))

/-- Cyclic 3-cluster pairwise `ClusterFactorGraph` on `Fin 3` with disjoint singleton scopes. -/
def triangleClusterFG : ClusterFactorGraph (Fin 3) (Fin 3) (Fin 3) where
  adj f v := v = f ∨ v = f + 1
  varScope v := {v}

@[simp] theorem triangleClusterFG_adj (f v : Fin 3) :
    triangleClusterFG.adj f v ↔ v = f ∨ v = f + 1 := by rfl
@[simp] theorem triangleClusterFG_varScope (v : Fin 3) :
    triangleClusterFG.varScope v = {v} := by rfl
private lemma mem_triangleClusterFG_factorScope (f : Fin 3) :
    f ∈ triangleClusterFG.factorScope f ∧ f + 1 ∈ triangleClusterFG.factorScope f :=
  ⟨ClusterFactorGraph.mem_factorScope_iff.mpr ⟨f, Or.inl rfl, by simp⟩,
   ClusterFactorGraph.mem_factorScope_iff.mpr ⟨f + 1, Or.inr rfl, by simp⟩⟩
/-- `triangleClusterFG` has disjoint neighbor scopes around every factor node. -/
theorem hasDisjointFactorNeighbors_triangleClusterFG :
    triangleClusterFG.HasDisjointFactorNeighbors := by
  rw [ClusterFactorGraph.hasDisjointFactorNeighbors_iff]
  exact fun _ _ _ _ _ huv ↦ Set.disjoint_singleton.mpr huv

/-- Ferromagnetic pairwise factor potential on `triangleClusterFG`. -/
noncomputable def trianglePotential : FactorPotential triangleClusterFG (fun _ : Fin 3 ↦ Bool) :=
  fun f z ↦ if z ⟨f, (mem_triangleClusterFG_factorScope f).1⟩ =
      z ⟨f + 1, (mem_triangleClusterFG_factorScope f).2⟩ then 2 else 1

/-- `trianglePotential` is everywhere nonnegative. -/
theorem trianglePotential_nonneg (f : Fin 3)
    (z : ScopedCfg (fun _ : Fin 3 ↦ Bool) (triangleClusterFG.factorScope f)) :
    0 ≤ trianglePotential f z := by dsimp only [trianglePotential]; split_ifs <;> norm_num
/-- Every slice sum of `trianglePotential` is strictly positive. -/
theorem hasPosFactorSlices_triangleClusterFG :
    HasPosFactorSlices triangleClusterFG trianglePotential :=
  hasPosFactorSlices_of_pos fun f z ↦ by dsimp only [trianglePotential]; split_ifs <;> norm_num

private lemma trianglePotential_tripleCfg {f v u : Fin 3} (hfv : triangleClusterFG.adj f v)
    (hfu : triangleClusterFG.adj f u) (huv : u ≠ v)
    (a : ScopedCfg (fun _ : Fin 3 ↦ Bool) (triangleClusterFG.varScope v))
    (b : ScopedCfg (fun _ : Fin 3 ↦ Bool)
      (triangleClusterFG.varScope u \ triangleClusterFG.varScope v))
    (c : ScopedCfg (fun _ : Fin 3 ↦ Bool) (triangleClusterFG.factorScope f \
      (triangleClusterFG.varScope u ∪ triangleClusterFG.varScope v))) :
    trianglePotential f (tripleCfg a b c) =
      if a ⟨v, by simp⟩ = b ⟨u, by simp [huv]⟩ then 2 else 1 := by
  dsimp only [trianglePotential]; rw [triangleClusterFG_adj] at hfv hfu
  rcases hfv with rfl | rfl <;> rcases hfu with hu0 | hu1
  · exact absurd hu0 huv
  · have hm : v + 1 ∈ triangleClusterFG.varScope u := by simp [hu1]
    have hb : b ⟨v + 1, hm, by simp⟩ = b ⟨u, by simp [huv]⟩ := congrArg b (Subtype.ext hu1.symm)
    rw [tripleCfg_mem_left a b c (by simp), tripleCfg_mem_mid a b c hm (by simp), hb]
  · have hm : f ∈ triangleClusterFG.varScope u := by simp [hu0]
    have hb : b ⟨f, hm, by simp⟩ = b ⟨u, by simp [huv]⟩ := congrArg b (Subtype.ext hu0.symm)
    rw [tripleCfg_mem_mid a b c hm (by simp), tripleCfg_mem_left a b c (by simp), hb]
    dsimp only; by_cases h1 : a ⟨f + 1, by simp⟩ = b ⟨u, by simp [huv]⟩ <;>
      [simp [h1]; simp [h1, Ne.symm]]
  · exact absurd hu1 huv

private lemma factorStrength_triangleClusterFG_eq_one_third {f v u : Fin 3}
    (hfv : triangleClusterFG.adj f v) (hfu : triangleClusterFG.adj f u) (huv : u ≠ v) :
    factorStrength triangleClusterFG trianglePotential f v u = 1 / 3 := by
  refine le_antisymm ?_ ?_
  · rw [factorStrength_le_iff _ _ _ _ _ (by norm_num)]
    intro hfv' hfu' zv zv' _ zu zu' _ zw zw'
    simp only [trianglePotential_tripleCfg hfv' hfu' huv]
    cases zv ⟨v, by simp⟩ <;> cases zv' ⟨v, by simp⟩ <;>
      cases zu ⟨u, by simp [huv]⟩ <;> cases zu' ⟨u, by simp [huv]⟩ <;>
      simp [factorCrossRatio_apply] <;> norm_num
  · have hzv : (fun _ : triangleClusterFG.varScope v ↦ false) ≠ (fun _ ↦ true) := fun h ↦ by
      have := congrFun h ⟨v, by simp⟩; simp at this
    have hzu : (fun _ : ↥(triangleClusterFG.varScope u \ triangleClusterFG.varScope v) ↦ false) ≠
        (fun _ ↦ true) := fun h ↦ by have := congrFun h ⟨u, by simp [huv]⟩; simp at this
    have hle := le_factorStrength triangleClusterFG trianglePotential hfv hfu hzv hzu
      (fun _ ↦ false) (fun _ ↦ false)
    dsimp only at hle; simp only [trianglePotential_tripleCfg hfv hfu huv,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at hle
    rw [Real.sqrt_mul_self (by norm_num), mul_one, Real.sqrt_one, factorCrossRatio_apply] at hle
    norm_num at hle; exact hle

private lemma tri_edge_char (f v : Fin 3) (hfv : v = f ∨ v = f + 1) :
    ∃ u g : Fin 3, (u = f ∨ u = f + 1) ∧ u ≠ v ∧ (u = g ∨ u = g + 1) ∧ g ≠ f ∧
      ∀ u' g' : Fin 3, (u' = f ∨ u' = f + 1) → u' ≠ v → (u' = g' ∨ u' = g' + 1) →
        g' ≠ f → u' = u ∧ g' = g := by revert f v; decide

/-- Spectral bounds `1 / 3 ≤ perronRoot < 1 / 2` for `factorStrengthMatrix` on
`triangleClusterFG`. -/
theorem perronRoot_triangleClusterFG_bounds :
    ∀ (instF : Fintype (FactorEdge triangleClusterFG)),
      1 / 3 ≤ @Matrix.perronRoot _ instF
        (factorStrengthMatrix triangleClusterFG trianglePotential) ∧
      @Matrix.perronRoot _ instF
        (factorStrengthMatrix triangleClusterFG trianglePotential) < 1 / 2 := by
  classical
  intro instF
  let M := factorStrengthMatrix triangleClusterFG trianglePotential
  have hM_nn := factorStrengthMatrix_nonneg triangleClusterFG trianglePotential
  have hrow_eq : ∀ e₁ : FactorEdge triangleClusterFG,
      ∑ e₂ : FactorEdge triangleClusterFG, M e₁ e₂ = 1 / 3 := fun ⟨⟨f, v⟩, hfv⟩ ↦ by
    dsimp only at hfv
    obtain ⟨u, g, hfu', huv, hgu', hgf, huniq⟩ :=
      tri_edge_char f v ((triangleClusterFG_adj f v).mp hfv)
    have hfu : triangleClusterFG.adj f u := (triangleClusterFG_adj f u).mpr hfu'
    let e₂₀ : FactorEdge triangleClusterFG := ⟨(g, u), (triangleClusterFG_adj g u).mpr hgu'⟩
    rw [Finset.sum_eq_single e₂₀]
    · dsimp only [M]; rw [factorStrengthMatrix_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hfu, huv, hgf⟩ h]
      exact factorStrength_triangleClusterFG_eq_one_third hfv hfu huv
    · intro ⟨⟨g', u'⟩, hg'u'⟩ _ hne; dsimp only at hg'u'; dsimp only [M]
      rw [factorStrengthMatrix_apply]; refine ite_eq_right_iff.mpr fun ⟨h1, h2, h3⟩ ↦ ?_
      obtain ⟨rfl, rfl⟩ := huniq u' g' ((triangleClusterFG_adj f u').mp h1) h2
        ((triangleClusterFG_adj g' u').mp hg'u') h3
      exact False.elim (hne rfl)
    · intro h; exact absurd (Finset.mem_univ e₂₀) h
  have hne : Nonempty (FactorEdge triangleClusterFG) := ⟨⟨(0, 0), Or.inl rfl⟩⟩
  refine ⟨Matrix.le_perronRoot_of_le_rowSum hM_nn (by norm_num) fun e₁ ↦ (hrow_eq e₁).ge, ?_⟩
  simpa using Matrix.perronRoot_lt_of_pow_rowSum_lt hM_nn one_pos fun e₁ ↦ by
    rw [pow_one, hrow_eq e₁]; norm_num

/-- **Joint factor-graph convergence witness** on `triangleClusterFG`. -/
theorem triangleClusterFG_joint_convergence_witness :
    triangleClusterFG.HasDisjointFactorNeighbors ∧
      HasPosFactorSlices triangleClusterFG trianglePotential ∧
      (∀ [Fintype (FactorEdge triangleClusterFG)],
        0 < Matrix.perronRoot (factorStrengthMatrix triangleClusterFG trianglePotential) ∧
        Matrix.perronRoot (factorStrengthMatrix triangleClusterFG trianglePotential) * 1 < 1) ∧
      (∃ mStar : FactorMessage triangleClusterFG (fun _ : Fin 3 ↦ Bool),
        (∀ f v [Fintype (ScopedCfg (fun _ : Fin 3 ↦ Bool) (triangleClusterFG.varScope v))],
          triangleClusterFG.adj f v → IsPosProbDist (mStar f v)) ∧
        discountedBPStep triangleClusterFG trianglePotential 1 mStar = mStar) ∧
      ∃ ηStar ∈ Set.Ioc (0 : ℝ) 1, ∀ η ∈ Set.Ico (0 : ℝ) ηStar,
        ∃ mStar : FactorMessage triangleClusterFG (fun _ : Fin 3 ↦ Bool),
          discountedBPStep triangleClusterFG trianglePotential η mStar = mStar := by
  have hbnd := perronRoot_triangleClusterFG_bounds
  obtain ⟨mStar, hmStar_pos, hmStar_fix, _, _⟩ :=
    existsUnique_fixedPoint_and_tendsto_of_perronRoot_lt_inv triangleClusterFG trianglePotential
      hasDisjointFactorNeighbors_triangleClusterFG trianglePotential_nonneg
      hasPosFactorSlices_triangleClusterFG (η := 1) one_pos fun [_] ↦ by
        rw [div_one]; exact (hbnd _).2.trans (by norm_num)
  obtain ⟨ηStar, hηStar_mem, hthresh⟩ :=
    exists_pos_discount_threshold triangleClusterFG trianglePotential
      trianglePotential_nonneg hasPosFactorSlices_triangleClusterFG
  refine ⟨hasDisjointFactorNeighbors_triangleClusterFG, hasPosFactorSlices_triangleClusterFG,
    fun [_] ↦ ⟨lt_of_lt_of_le (by norm_num) (hbnd _).1,
      by rw [mul_one]; exact (hbnd _).2.trans (by norm_num)⟩,
    ⟨mStar, hmStar_pos, hmStar_fix⟩, ηStar, hηStar_mem, fun η hη ↦ ?_⟩
  obtain ⟨m, _, hm_fix, _, _⟩ := hthresh η hη; exact ⟨m, hm_fix⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2310_19138
