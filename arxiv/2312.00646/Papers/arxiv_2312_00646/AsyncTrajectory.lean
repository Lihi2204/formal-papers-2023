module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Behrendt, Matthew Longmire, Zachary
   I. Bell, Matthew Hale, "Distributed Asynchronous Discrete-Time Feedback Optimization",
   arXiv:2312.00646, https://arxiv.org/abs/2312.00646. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_00646/README.md.
-/

public import Papers.arxiv_2312_00646.Algorithm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Epoch Counters, Concrete Schedules, and Algorithm 1 Trajectory Invariants

Epoch-tick monotonicity, packet-passing and synchronous schedules, Algorithm 1 feasibility
invariants, and step decompositions (`arXiv:2312.00646v1`, Sections 4--5 and Appendices B--C).
-/

public section

open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

/-! ### Epoch Counters, Active Epoch, and Concrete Schedules -/

section EpochAndSchedules

theorem kappa_pos {r : ℕ → ℕ} {B ℓ : ℕ} (hB : 0 < B) (hr : 1 ≤ r ℓ) : 0 < kappa r B ℓ := by
  rw [kappa_def]; exact Nat.mul_pos hr hB

theorem etaBefore_mono (r : ℕ → ℕ) (B : ℕ) : Monotone (etaBefore r B) := fun _ _ hj ↦ by
  rw [etaBefore_def, etaBefore_def]; exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)

theorem eta_mono (r : ℕ → ℕ) (B : ℕ) : Monotone (eta r B) := fun _ _ hj ↦ by
  rw [eta_def, eta_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hj 1))

theorem etaBefore_le_eta (r : ℕ → ℕ) (B ℓ : ℕ) : etaBefore r B ℓ ≤ eta r B ℓ := by
  rw [eta_eq_etaBefore_add]; exact Nat.le_add_right _ _

theorem etaBefore_lt_eta {r : ℕ → ℕ} {B ℓ : ℕ} (hB : 0 < B) (hr : 1 ≤ r ℓ) :
    etaBefore r B ℓ < eta r B ℓ := by
  rw [eta_eq_etaBefore_add]; exact Nat.lt_add_of_pos_right (Nat.mul_pos hr hB)

theorem etaBefore_add_le_eta {r : ℕ → ℕ} {B ℓ : ℕ} (hr : 1 ≤ r ℓ) :
    etaBefore r B ℓ + B ≤ eta r B ℓ := by
  rw [eta_eq_etaBefore_add]
  exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right B hr) _

theorem eta_le_etaBefore_of_lt {r : ℕ → ℕ} {B j ℓ : ℕ} (hj : j < ℓ) :
    eta r B j ≤ etaBefore r B ℓ := by
  rw [← etaBefore_succ]; exact etaBefore_mono r B hj

theorem eta_lt_eta_of_lt {r : ℕ → ℕ} {B j ℓ : ℕ} (hB : 0 < B) (hj : j < ℓ) (hr : 1 ≤ r ℓ) :
    eta r B j < eta r B ℓ :=
  (eta_le_etaBefore_of_lt hj).trans_lt (etaBefore_lt_eta hB hr)

theorem eta_strictMono {r : ℕ → ℕ} {B : ℕ} (hB : 0 < B) (hr : ∀ ℓ, 1 ≤ r ℓ) :
    StrictMono (eta r B) :=
  fun _ _ hj ↦ eta_lt_eta_of_lt hB hj (hr _)

theorem activeEpoch_eq_of_mem_Ico {r : ℕ → ℕ} {B ℓ k : ℕ}
    (hk₁ : etaBefore r B ℓ ≤ k) (hk₂ : k < eta r B ℓ) : activeEpoch r B k = ℓ := by
  have hex : ∃ m : ℕ, k < eta r B m := ⟨ℓ, hk₂⟩
  rw [activeEpoch_def, dite_eq_left hex]
  refine le_antisymm (Nat.find_min' hex hk₂) ?_
  by_contra hlt
  exact (Nat.find_spec hex).not_ge ((eta_le_etaBefore_of_lt (Nat.lt_of_not_ge hlt)).trans hk₁)

theorem activeEpoch_spec_of_lt_eta {r : ℕ → ℕ} {B T k : ℕ} (hk : k < eta r B T) :
    activeEpoch r B k ≤ T ∧ etaBefore r B (activeEpoch r B k) ≤ k ∧
      k < eta r B (activeEpoch r B k) := by
  have hex : ∃ m : ℕ, k < eta r B m := ⟨T, hk⟩
  have heq : activeEpoch r B k = Nat.find hex := by rw [activeEpoch_def, dite_eq_left hex]
  refine ⟨heq ▸ Nat.find_min' hex hk, ?_, heq ▸ Nat.find_spec hex⟩
  rw [heq]
  rcases eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, etaBefore_zero]; exact Nat.zero_le k
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hm, etaBefore_succ]; exact le_of_not_gt (Nat.find_min hex (hm ▸ Nat.lt_succ_self m))

theorem etaBefore_activeEpoch_le_and_lt_eta {r : ℕ → ℕ} {B : ℕ}
    (hTS : HasTimescaleSeparationInf r B) (k : ℕ) :
    etaBefore r B (activeEpoch r B k) ≤ k ∧ k < eta r B (activeEpoch r B k) := by
  rw [hasTimescaleSeparationInf_def] at hTS
  have hk : k < eta r B k := by
    induction k with
    | zero => simpa using etaBefore_lt_eta hTS.1 (hTS.2 0)
    | succ m ih =>
      exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ih)
        (eta_lt_eta_of_lt hTS.1 (Nat.lt_succ_self m) (hTS.2 (m + 1)))
  exact (activeEpoch_spec_of_lt_eta hk).2

private noncomputable def packetMuSelf {N : ℕ} (measSet : Fin N → Set ℕ) (i : Fin N) : ℕ → ℕ
  | 0 => 0
  | k + 1 => @ite ℕ (k ∈ measSet i) (Classical.propDecidable _) k (packetMuSelf measSet i k)

private noncomputable def packetTauOff {N : ℕ} (commSet : Fin N → Fin N → Set ℕ)
    (i j : Fin N) : ℕ → ℕ
  | 0 => 0
  | k + 1 => @ite ℕ (k ∈ commSet i j) (Classical.propDecidable _) k (packetTauOff commSet i j k)

private noncomputable def packetMuOff {N : ℕ} (measSet : Fin N → Set ℕ)
    (commSet : Fin N → Fin N → Set ℕ) (i j : Fin N) : ℕ → ℕ
  | 0 => 0
  | k + 1 => @ite ℕ (k ∈ commSet i j) (Classical.propDecidable _)
      (packetMuSelf measSet j k) (packetMuOff measSet commSet i j k)

/-- Packet-passing asynchronous schedule implementing lines 202--222 of Algorithm 1
(`4-Update.tex:153-178, 200-222`), where `commSet i j` represents $\mathcal{C}^j_i$. -/
noncomputable def packetAsyncSchedule {N : ℕ} (compSet measSet : Fin N → Set ℕ)
    (commSet : Fin N → Fin N → Set ℕ) : AsyncSchedule N where
  compSet := compSet
  measSet := measSet
  tau i j k := if i = j then k else packetTauOff commSet i j k
  mu i j k := if i = j then packetMuSelf measSet i k else packetMuOff measSet commSet i j k
  tau_self _ _ := by simp
  mu_self_zero _ := by simp [packetMuSelf]
  mu_self_succ _ _ := by simp [packetMuSelf]

@[simp]
theorem packetAsyncSchedule_compSet {N : ℕ} (compSet measSet : Fin N → Set ℕ)
    (commSet : Fin N → Fin N → Set ℕ) :
    (packetAsyncSchedule compSet measSet commSet).compSet = compSet := by rfl

@[simp]
theorem packetAsyncSchedule_measSet {N : ℕ} (compSet measSet : Fin N → Set ℕ)
    (commSet : Fin N → Fin N → Set ℕ) :
    (packetAsyncSchedule compSet measSet commSet).measSet = measSet := by rfl

theorem packetAsyncSchedule_tau_zero_of_ne {N : ℕ} (compSet measSet : Fin N → Set ℕ)
    (commSet : Fin N → Fin N → Set ℕ) {i j : Fin N} (hij : i ≠ j) :
    (packetAsyncSchedule compSet measSet commSet).tau i j 0 = 0 := by
  simp [packetAsyncSchedule, hij, packetTauOff]

theorem packetAsyncSchedule_tau_succ_of_ne {N : ℕ} (compSet measSet : Fin N → Set ℕ)
    (commSet : Fin N → Fin N → Set ℕ) {i j : Fin N} (hij : i ≠ j) (k : ℕ) :
    (packetAsyncSchedule compSet measSet commSet).tau i j (k + 1) =
      @ite ℕ (k ∈ commSet i j) (Classical.propDecidable _) k
        ((packetAsyncSchedule compSet measSet commSet).tau i j k) := by
  simp [packetAsyncSchedule, hij, packetTauOff]

theorem packetAsyncSchedule_mu_zero_of_ne {N : ℕ} (compSet measSet : Fin N → Set ℕ)
    (commSet : Fin N → Fin N → Set ℕ) {i j : Fin N} (hij : i ≠ j) :
    (packetAsyncSchedule compSet measSet commSet).mu i j 0 = 0 := by
  simp [packetAsyncSchedule, hij, packetMuOff]

theorem packetAsyncSchedule_mu_succ_of_ne {N : ℕ} (compSet measSet : Fin N → Set ℕ)
    (commSet : Fin N → Fin N → Set ℕ) {i j : Fin N} (hij : i ≠ j) (k : ℕ) :
    (packetAsyncSchedule compSet measSet commSet).mu i j (k + 1) =
      @ite ℕ (k ∈ commSet i j) (Classical.propDecidable _)
        ((packetAsyncSchedule compSet measSet commSet).mu j j k)
        ((packetAsyncSchedule compSet measSet commSet).mu i j k) := by
  simp [packetAsyncSchedule, hij, packetMuOff]

theorem isPartiallyAsynchronous_packetAsyncSchedule_univ (N : ℕ) :
    IsPartiallyAsynchronous
      (packetAsyncSchedule (N := N) (fun _ ↦ Set.univ) (fun _ ↦ Set.univ) (fun _ _ ↦ Set.univ))
      2 := by
  rw [isPartiallyAsynchronous_def]
  refine ⟨by decide, fun _ k ↦ ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, trivial⟩,
    fun _ k ↦ ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, trivial⟩, fun i j k ↦ ?_, fun i j k ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; simp [(packetAsyncSchedule _ _ _).tau_self]
    · cases k <;> simp [packetAsyncSchedule_tau_zero_of_ne, packetAsyncSchedule_tau_succ_of_ne, hij]
  · have hself : ∀ m, (packetAsyncSchedule (N := N) (fun _ ↦ Set.univ) (fun _ ↦ Set.univ)
        (fun _ _ ↦ Set.univ)).mu j j m = m - 1 := fun m ↦ by
      cases m <;> simp [(packetAsyncSchedule _ _ _).mu_self_zero,
        (packetAsyncSchedule _ _ _).mu_self_succ]
    by_cases hij : i = j
    · subst hij; rw [hself k]; omega
    · cases k with
      | zero => simp [packetAsyncSchedule_mu_zero_of_ne _ _ _ hij]
      | succ m =>
        rw [packetAsyncSchedule_mu_succ_of_ne _ _ _ hij m]
        simp only [Set.mem_univ, ↓reduceIte, hself m]; omega

/-- Zero-delay synchronous execution schedule (`B = 1`), in which every agent updates, measures,
and shares up-to-date inputs and plant measurements at every tick $k \ge 0$. -/
noncomputable def synchronousSchedule (N : ℕ) : AsyncSchedule N where
  compSet _ := Set.univ
  measSet _ := Set.univ
  tau _ _ k := k
  mu _ _ k := k - 1
  tau_self _ _ := rfl
  mu_self_zero _ := rfl
  mu_self_succ _ _ := by simp

theorem synchronousSchedule_def (N : ℕ) :
    (synchronousSchedule N).compSet = (fun _ ↦ Set.univ) ∧
      (synchronousSchedule N).measSet = (fun _ ↦ Set.univ) ∧
      (synchronousSchedule N).tau = (fun _ _ k ↦ k) ∧
      (synchronousSchedule N).mu = (fun _ _ k ↦ k - 1) := ⟨rfl, rfl, rfl, rfl⟩

theorem isPartiallyAsynchronous_synchronous_of_pos {N B : ℕ} (hB : 0 < B) :
    IsPartiallyAsynchronous (synchronousSchedule N) B := by
  rw [isPartiallyAsynchronous_def]
  obtain ⟨hc, hm, htau, hmu⟩ := synchronousSchedule_def N
  rw [hc, hm, htau, hmu]
  refine ⟨hB, fun _ k ↦ ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hB⟩, trivial⟩,
    fun _ k ↦ ⟨k, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hB⟩, trivial⟩,
    fun _ _ k ↦ ?_, fun _ _ k ↦ ?_⟩ <;> (dsimp only; omega)

theorem isPartiallyAsynchronous_synchronous (N : ℕ) :
    IsPartiallyAsynchronous (synchronousSchedule N) 1 :=
  isPartiallyAsynchronous_synchronous_of_pos Nat.zero_lt_one

end EpochAndSchedules

/-! ### Algorithm 1 Trajectory Invariants and Step Decompositions -/

section TrajectoryInvariants

theorem AsyncSchedule.mu_self_le {N : ℕ} (sched : AsyncSchedule N) (i : Fin N) (k : ℕ) :
    sched.mu i i k ≤ k := by
  induction k with
  | zero => simp [sched.mu_self_zero]
  | succ _ ih => rw [sched.mu_self_succ]; split_ifs <;> omega

theorem AsyncSchedule.le_mu_self_of_lt_of_mem {N : ℕ} (sched : AsyncSchedule N) {j : Fin N}
    {a b : ℕ} (hab : a < b) (ha : a ∈ sched.measSet j) : a ≤ sched.mu j j b := by
  have hle : a + 1 ≤ b := hab; clear hab
  induction b, hle using Nat.le_induction with
  | base => simp [sched.mu_self_succ, ha]
  | succ _ _ ih =>
    rw [sched.mu_self_succ]; split_ifs
    · omega
    · exact ih

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ}

theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hdiff : 0 ≤ ∑ i ∈ s, (f a - f i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i ∈ s, (f a - f i) ^ 2 =
        (s.card : ℝ) * f a ^ 2 - 2 * f a * (∑ i ∈ s, f i) + ∑ i ∈ s, f i ^ 2 := by
      calc ∑ i ∈ s, (f a - f i) ^ 2
          = ∑ i ∈ s, (f a ^ 2 - 2 * f a * f i + f i ^ 2) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ _ ∈ s, f a ^ 2) - (∑ i ∈ s, 2 * f a * f i) + ∑ i ∈ s, f i ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * f a ^ 2 - 2 * f a * (∑ i ∈ s, f i) + ∑ i ∈ s, f i ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
    linarith

private lemma isBounded_xSet_of_polyhedral {P : FeedbackProblem N nBlock mBlock}
    (hC : P.HasPolyhedralConstraints) : Bornology.IsBounded P.xSet := by
  rw [P.hasPolyhedralConstraints_def] at hC
  choose R hR using fun i : Fin N ↦ isBounded_iff_forall_norm_le.mp (hC.2.2.2.1 i).2.1.isBounded
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (∑ i : Fin N, max 0 (R i) ^ 2), fun x hx ↦ ?_⟩
  rw [P.mem_xSet_iff] at hx
  refine Real.le_sqrt_of_sq_le ?_
  rw [PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock) x]
  exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    ((hR i (x i) (hx i)).trans (le_max_right 0 (R i))) 2

theorem trueX_mem_xSet {P : FeedbackProblem N nBlock mBlock} (hC : P.HasPolyhedralConstraints)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N} {x₀ : InputSpace nBlock}
    (hx₀ : x₀ ∈ P.xSet) (k : ℕ) : trueX P epochOf γ sched x₀ k ∈ P.xSet := by
  rw [P.hasPolyhedralConstraints_def] at hC
  induction k with
  | zero => simpa using hx₀
  | succ _ ih =>
    rw [P.mem_xSet_iff] at ih ⊢; intro i; rw [trueX_succ_apply]; split_ifs
    · rw [P.localUpdateMap_def]
      exact Optimization.metricProj_mem (hC.2.2.2.1 i).1 (hC.2.2.2.1 i).2.2.isClosed
        (hC.2.2.2.1 i).2.2.convex _
    · exact ih i

theorem trueY_mem_ySet {P : FeedbackProblem N nBlock mBlock} (hC : P.HasPolyhedralConstraints)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N} {x₀ : InputSpace nBlock}
    (hx₀ : x₀ ∈ P.xSet) (k : ℕ) : trueY P epochOf γ sched x₀ k ∈ P.ySet := by
  rw [trueY_def, P.mem_ySet_iff]; exact ⟨trueX P epochOf γ sched x₀ k, trueX_mem_xSet hC hx₀ k, rfl⟩

theorem trueY_mem_yBox {P : FeedbackProblem N nBlock mBlock} (hC : P.HasPolyhedralConstraints)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N} {x₀ : InputSpace nBlock}
    (hx₀ : x₀ ∈ P.xSet) (k : ℕ) : trueY P epochOf γ sched x₀ k ∈ P.yBox :=
  P.ySet_subset_yBox (trueY_mem_ySet hC hx₀ k)

theorem onboardX_mem_xSet {P : FeedbackProblem N nBlock mBlock} (hC : P.HasPolyhedralConstraints)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N} {x₀ : InputSpace nBlock}
    (hx₀ : x₀ ∈ P.xSet) (i : Fin N) (k : ℕ) : onboardX P epochOf γ sched x₀ i k ∈ P.xSet := by
  rw [P.mem_xSet_iff]; intro j; rw [onboardX_def]
  exact (P.mem_xSet_iff.mp (trueX_mem_xSet hC hx₀ (min (sched.tau i j k) k))) j

theorem onboardY_mem_yBox {P : FeedbackProblem N nBlock mBlock} (hC : P.HasPolyhedralConstraints)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N} {x₀ : InputSpace nBlock}
    (hx₀ : x₀ ∈ P.xSet) (i : Fin N) (k : ℕ) : onboardY P epochOf γ sched x₀ i k ∈ P.yBox := by
  rw [P.mem_yBox_iff]; intro j
  exact ⟨trueX P epochOf γ sched x₀ (min (sched.mu i j k) k),
    trueX_mem_xSet hC hx₀ (min (sched.mu i j k) k), by simp [onboardY_def]⟩

section StepEquations

variable (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
  (sched : AsyncSchedule N) (x₀ : InputSpace nBlock)

theorem stepX_apply_of_mem {k : ℕ} {i : Fin N} (hk : k ∈ sched.compSet i) :
    stepX P epochOf γ sched x₀ k i =
      P.localUpdateMap (epochOf k) (γ (epochOf k)) i
        (onboardX P epochOf γ sched x₀ i k) (onboardY P epochOf γ sched x₀ i k) -
        trueX P epochOf γ sched x₀ k i := by
  rw [stepX_def, PiLp.sub_apply, trueX_succ_apply, ite_eq_left hk]

theorem stepX_apply_of_notMem {k : ℕ} {i : Fin N} (hk : k ∉ sched.compSet i) :
    stepX P epochOf γ sched x₀ k i = 0 := by
  rw [stepX_def, PiLp.sub_apply, trueX_succ_apply, ite_eq_right hk, sub_self]

theorem norm_stepX_sq_eq_sum (k : ℕ) :
    ‖stepX P epochOf γ sched x₀ k‖ ^ 2 = ∑ i : Fin N, ‖stepX P epochOf γ sched x₀ k i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock) _

theorem stepY_apply_of_mem {k : ℕ} {i : Fin N} (hk : k ∈ sched.measSet i) :
    stepY P epochOf γ sched x₀ k i =
      trueY P epochOf γ sched x₀ k i - trueY P epochOf γ sched x₀ (sched.mu i i k) i := by
  have h1 : sched.mu i i (k + 1) = k := by rw [sched.mu_self_succ, ite_eq_left hk]
  rw [stepY_def, WithLp.ofLp_toLp, onboardY_apply_of_le P epochOf γ sched x₀ (by omega),
    onboardY_apply_of_le P epochOf γ sched x₀ (sched.mu_self_le i k), h1]

theorem stepY_apply_of_notMem {k : ℕ} {i : Fin N} (hk : k ∉ sched.measSet i) :
    stepY P epochOf γ sched x₀ k i = 0 := by
  have h1 : sched.mu i i (k + 1) = sched.mu i i k := by rw [sched.mu_self_succ, ite_eq_right hk]
  have hle0 : sched.mu i i k ≤ k := sched.mu_self_le i k
  rw [stepY_def, WithLp.ofLp_toLp, onboardY_apply_of_le P epochOf γ sched x₀ (by omega),
    onboardY_apply_of_le P epochOf γ sched x₀ hle0, h1, sub_self]

theorem norm_stepY_sq_eq_sum (k : ℕ) :
    ‖stepY P epochOf γ sched x₀ k‖ ^ 2 = ∑ i : Fin N, ‖stepY P epochOf γ sched x₀ k i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (β := AgentOutputSpace mBlock) _

theorem betaMetric_nonneg (B k : ℕ) : 0 ≤ betaMetric P epochOf γ sched x₀ B k := by
  rw [betaMetric_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem deltaMetric_nonneg (B k : ℕ) : 0 ≤ deltaMetric P epochOf γ sched x₀ B k := by
  rw [deltaMetric_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem betaMetric_zero (B : ℕ) : betaMetric P epochOf γ sched x₀ B 0 = 0 := by
  rw [betaMetric_def]; refine Finset.sum_eq_zero fun τ hτ ↦ ?_
  simp [stepXInt_of_neg P epochOf γ sched x₀ (by simpa using (Finset.mem_Ico.mp hτ).2)]

@[simp]
theorem deltaMetric_zero (B : ℕ) : deltaMetric P epochOf γ sched x₀ B 0 = 0 := by
  rw [deltaMetric_def]; refine Finset.sum_eq_zero fun τ hτ ↦ ?_
  simp [stepYInt_of_neg P epochOf γ sched x₀ (by simpa using (Finset.mem_Ico.mp hτ).2)]

theorem trueX_sub_eq_sum_stepX {a b : ℕ} (hab : a ≤ b) :
    trueX P epochOf γ sched x₀ b - trueX P epochOf γ sched x₀ a =
      ∑ t ∈ Finset.Ico a b, stepX P epochOf γ sched x₀ t := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ _ ham ih =>
    rw [Nat.Ico_succ_right_eq_insert_Ico ham, Finset.sum_insert Finset.right_notMem_Ico,
      ← ih, stepX_def]; abel

theorem trueX_sub_eq_sum_stepXInt {a b : ℕ} (hab : a ≤ b) :
    trueX P epochOf γ sched x₀ b - trueX P epochOf γ sched x₀ a =
      ∑ τ ∈ Finset.Ico (a : ℤ) (b : ℤ), stepXInt P epochOf γ sched x₀ τ := by
  rw [trueX_sub_eq_sum_stepX P epochOf γ sched x₀ hab]
  refine Finset.sum_bij (fun (t : ℕ) _ ↦ (t : ℤ)) ?_ ?_ ?_ fun _ _ ↦ by simp
  · intro t ht; rw [Finset.mem_Ico] at ht ⊢; exact ⟨Int.ofNat_le.mpr ht.1, Int.ofNat_lt.mpr ht.2⟩
  · intro _ _ _ _ h; exact Int.ofNat.inj h
  · intro τ hτ; rw [Finset.mem_Ico] at hτ
    exact ⟨τ.toNat, Finset.mem_Ico.mpr (by omega), Int.toNat_of_nonneg (by omega)⟩

theorem trueX_sub_apply_eq_sum_stepX {a b : ℕ} (hab : a ≤ b) (j : Fin N) :
    trueX P epochOf γ sched x₀ b j - trueX P epochOf γ sched x₀ a j =
      ∑ t ∈ Finset.Ico a b, stepX P epochOf γ sched x₀ t j := by
  simpa [Finset.sum_apply] using
    congr_arg (fun v : InputSpace nBlock ↦ v j) (trueX_sub_eq_sum_stepX P epochOf γ sched x₀ hab)

theorem trueX_sub_apply_eq_sum_stepXInt {a b : ℕ} (hab : a ≤ b) (j : Fin N) :
    trueX P epochOf γ sched x₀ b j - trueX P epochOf γ sched x₀ a j =
      ∑ τ ∈ Finset.Ico (a : ℤ) (b : ℤ), stepXInt P epochOf γ sched x₀ τ j := by
  simpa [Finset.sum_apply] using congr_arg (fun v : InputSpace nBlock ↦ v j)
    (trueX_sub_eq_sum_stepXInt P epochOf γ sched x₀ hab)

end StepEquations

theorem norm_stepX_le_diam {P : FeedbackProblem N nBlock mBlock} (hC : P.HasPolyhedralConstraints)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N} {x₀ : InputSpace nBlock}
    (hx₀ : x₀ ∈ P.xSet) (k : ℕ) : ‖stepX P epochOf γ sched x₀ k‖ ≤ Metric.diam P.xSet := by
  rw [stepX_def, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (isBounded_xSet_of_polyhedral hC)
    (trueX_mem_xSet hC hx₀ (k + 1)) (trueX_mem_xSet hC hx₀ k)

theorem norm_stepXInt_le_diam {P : FeedbackProblem N nBlock mBlock}
    (hC : P.HasPolyhedralConstraints) {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N}
    {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet) (τ : ℤ) :
    ‖stepXInt P epochOf γ sched x₀ τ‖ ≤ Metric.diam P.xSet := by
  rw [stepXInt_def]; split_ifs
  · exact norm_stepX_le_diam hC hx₀ τ.toNat
  · simpa using Metric.diam_nonneg

theorem exists_first_comp_tick (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    {sched : AsyncSchedule N} {B : ℕ} (hPA : IsPartiallyAsynchronous sched B)
    (x₀ : InputSpace nBlock) (i : Fin N) (k : ℕ) :
    ∃ ki ∈ Finset.Ico k (k + B), ki ∈ sched.compSet i ∧
      (∀ t, k ≤ t → t ≤ ki →
        trueX P epochOf γ sched x₀ t i = trueX P epochOf γ sched x₀ k i) ∧
      trueX P epochOf γ sched x₀ (ki + 1) i =
        P.localUpdateMap (epochOf ki) (γ (epochOf ki)) i
          (onboardX P epochOf γ sched x₀ i ki) (onboardY P epochOf γ sched x₀ i ki) := by
  classical
  obtain ⟨τ, hτ_mem, hτ_comp⟩ := ((isPartiallyAsynchronous_def _ _).mp hPA).2.1 i k
  rw [Finset.mem_Ico] at hτ_mem
  have hex : ∃ s : ℕ, k ≤ s ∧ s ∈ sched.compSet i := ⟨τ, hτ_mem.1, hτ_comp⟩
  have hspec := Nat.find_spec hex
  refine ⟨Nat.find hex, Finset.mem_Ico.mpr ⟨hspec.1,
    (Nat.find_min' hex ⟨hτ_mem.1, hτ_comp⟩).trans_lt hτ_mem.2⟩, hspec.2, ?_, ?_⟩
  · intro t hkt htki
    induction t, hkt using Nat.le_induction with
    | base => rfl
    | succ m hkm ih =>
      have hm_lt : m < Nat.find hex := Nat.lt_of_succ_le htki
      rw [trueX_succ_apply, ite_eq_right (fun hm_in ↦ Nat.find_min hex hm_lt ⟨hkm, hm_in⟩),
        ih hm_lt.le]
  · rw [trueX_succ_apply, ite_eq_left hspec.2]

theorem norm_sum_Ico_sq_le {E : Type*} [SeminormedAddCommGroup E] (f : ℤ → E)
    {a b B : ℕ} {L R : ℤ} (hlen : b - a ≤ B) (hL : L ≤ (a : ℤ)) (hR : (b : ℤ) ≤ R) :
    ‖∑ τ ∈ Finset.Ico (a : ℤ) (b : ℤ), f τ‖ ^ 2 ≤
      (B : ℝ) * ∑ τ ∈ Finset.Ico L R, ‖f τ‖ ^ 2 := by
  set S := Finset.Ico (a : ℤ) (b : ℤ)
  have hcard : S.card ≤ B := by rw [Int.card_Ico]; omega
  have hsub : S ⊆ Finset.Ico L R := fun τ hτ ↦ by
    rw [Finset.mem_Ico] at hτ ⊢; exact ⟨hL.trans hτ.1, hτ.2.trans_le hR⟩
  calc ‖∑ τ ∈ S, f τ‖ ^ 2
      ≤ (∑ τ ∈ S, ‖f τ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2
    _ ≤ (S.card : ℝ) * ∑ τ ∈ S, ‖f τ‖ ^ 2 := sq_sum_le_card_mul_sum_sq S (fun τ ↦ ‖f τ‖)
    _ ≤ (B : ℝ) * ∑ τ ∈ S, ‖f τ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ (B : ℝ) * ∑ τ ∈ Finset.Ico L R, ‖f τ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _) (Nat.cast_nonneg B)

theorem norm_trueX_sub_sq_le_sum_stepXInt (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ)
    (γ : ℕ → ℝ) (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) {k m B : ℕ}
    (hk : k ≤ m + B) (hm : m ≤ k + B) :
    ‖trueX P epochOf γ sched x₀ k - trueX P epochOf γ sched x₀ m‖ ^ 2 ≤
      (B : ℝ) * ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) ((k : ℤ) + (B : ℤ)),
        ‖stepXInt P epochOf γ sched x₀ τ‖ ^ 2 := by
  rcases le_total m k with hmk | hkm
  · rw [trueX_sub_eq_sum_stepXInt P epochOf γ sched x₀ hmk]
    exact norm_sum_Ico_sq_le _ (by omega) (by omega) (by omega)
  · rw [norm_sub_rev, trueX_sub_eq_sum_stepXInt P epochOf γ sched x₀ hkm]
    exact norm_sum_Ico_sq_le _ (by omega) (by omega) (by omega)

theorem norm_trueX_sub_apply_sq_le_sum_stepXInt (P : FeedbackProblem N nBlock mBlock)
    (epochOf : ℕ → ℕ) (γ : ℕ → ℝ) (sched : AsyncSchedule N) (x₀ : InputSpace nBlock)
    {k m B : ℕ} (hk : k ≤ m + B) (hm : m ≤ k + B) (j : Fin N) :
    ‖trueX P epochOf γ sched x₀ k j - trueX P epochOf γ sched x₀ m j‖ ^ 2 ≤
      (B : ℝ) * ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) ((k : ℤ) + (B : ℤ)),
        ‖stepXInt P epochOf γ sched x₀ τ j‖ ^ 2 := by
  rcases le_total m k with hmk | hkm
  · rw [trueX_sub_apply_eq_sum_stepXInt P epochOf γ sched x₀ hmk j]
    exact norm_sum_Ico_sq_le _ (by omega) (by omega) (by omega)
  · rw [norm_sub_rev, trueX_sub_apply_eq_sum_stepXInt P epochOf γ sched x₀ hkm j]
    exact norm_sum_Ico_sq_le _ (by omega) (by omega) (by omega)

end TrajectoryInvariants

end Papers.arxiv_2312_00646
