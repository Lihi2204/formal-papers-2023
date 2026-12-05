module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica Morales Herrera, Raúl
   Salgado-García, "Trend patterns statistics for assessing irreversibility in cryptocurrencies:
   time-asymmetry versus inefficiency", arXiv:2307.08612 (v1), https://arxiv.org/abs/2307.08612.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Trend Pattern Distributions and Time-Reversibility of Stochastic Processes

Formalization of finite trajectories, time-reversal symmetry, finite-horizon reverse
Kullback-Leibler divergence, uptrend and downtrend runs, trend duration distributions, and the
trend irreversibility index $I_{\mathrm{T}}$ from Section 2 of Morales Herrera and Salgado-García
(`arXiv:2307.08612v1`).

## Main declarations
- `traj`, `revTraj`, `IsReversibleProcess`, `pathReverseKLDiv`: finite trajectories, trajectory
  reversal, time-reversibility of a discrete-time stochastic process, and reverse path KL
  divergence.
- `IsUptrend`, `IsDowntrend`, `IsConstantTrend`, `uptrendDuration`, `downtrendDuration`:
  strictly increasing and decreasing trend subsequences and their run durations starting at $t$.
- `uptrendDist`, `downtrendDist`, `trendIrreversibilityIndex`, `trendIrreversibilityIndexReal`:
  uptrend and downtrend duration distributions $P_{\uparrow}, P_{\downarrow}$ and the trend
  irreversibility index $I_{\mathrm{T}} = D_{\mathrm{KL}}(P_{\uparrow} \parallel P_{\downarrow})$.
- `isReversibleProcess_of_iIndepFun_identDistrib`, `uptrendDist_eq_downtrendDist_of_isReversible`,
  `trendIrreversibilityIndex_eq_zero_of_isReversible`: reversibility of i.i.d. sequences and
  equality of uptrend and downtrend distributions (hence $I_{\mathrm{T}} = 0$) for reversible
  stochastic processes.

## Source correspondence
In `CryptoIrreversibility.tex` (`arXiv:2307.08612v1`):
- Section 2.1, Eq. (3): `traj`, `revTraj`, `IsReversibleProcess`.
- Section 2.1, Eq. (5): `pathReverseKLDiv`, `pathReverseKLDiv_eq_zero_of_isReversible`.
- Section 2.2, Eqs. (6)–(9) (uptrends, downtrends, constant trends, and run durations): `IsUptrend`,
  `IsDowntrend`, `IsConstantTrend`, `uptrendDuration`, `downtrendDuration`,
  `isUptrend_rev_iff_isDowntrend`, `uptrendDist_eq_downtrendDist_of_isReversible`,
  `trendIrreversibilityIndex_eq_zero_of_isReversible`.
- Definition 2.1 (Section 2.2, Eqs. (10)–(11)): `uptrendDist`, `downtrendDist`.
- Definition 2.2 (Section 2.2, Eq. (12)): `trendIrreversibilityIndex`,
  `trendIrreversibilityIndexReal`.
- Sections 3.1, 4.1, and 4.2 (reversibility of i.i.d. sequences and surrogate shuffles):
  `isReversibleProcess_of_iIndepFun_identDistrib`.
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2307_08612

section Trajectories

variable {Ω S : Type*}

/-- Finite trajectory $\mathbf{X}_t^{t+n} = (X_t, X_{t+1}, \dots, X_{t+n})$ of length $n + 1$. -/
@[expose] def traj (X : ℕ → Ω → S) (t n : ℕ) (ω : Ω) : Fin (n + 1) → S :=
  fun k ↦ X (t + k.val) ω

/-- Definitional unfolding of `traj`. -/
lemma traj_def (X : ℕ → Ω → S) (t n : ℕ) (ω : Ω) :
    traj X t n ω = fun k : Fin (n + 1) ↦ X (t + k.val) ω := rfl

/-- Pointwise evaluation of `traj`. -/
@[simp]
lemma traj_apply (X : ℕ → Ω → S) (t n : ℕ) (ω : Ω) (k : Fin (n + 1)) :
    traj X t n ω k = X (t + k.val) ω := rfl

/-- Time-reversed finite trajectory $\overline{\mathbf{a}} = (a_{n}, a_{n-1}, \dots, a_0)$. -/
@[expose] def revTraj {n : ℕ} (a : Fin (n + 1) → S) : Fin (n + 1) → S :=
  fun k ↦ a k.rev

/-- Definitional unfolding of `revTraj`. -/
lemma revTraj_def {n : ℕ} (a : Fin (n + 1) → S) :
    revTraj a = fun k : Fin (n + 1) ↦ a k.rev := rfl

/-- Pointwise evaluation of `revTraj`. -/
@[simp]
lemma revTraj_apply {n : ℕ} (a : Fin (n + 1) → S) (k : Fin (n + 1)) :
    revTraj a k = a k.rev := rfl

/-- Reversing a finite trajectory twice recovers the original trajectory. -/
@[simp]
lemma revTraj_revTraj {n : ℕ} (a : Fin (n + 1) → S) :
    revTraj (revTraj a) = a := by
  ext k
  simp

/-- `revTraj` is an involution on finite trajectories. -/
lemma revTraj_involutive (n : ℕ) : Function.Involutive (@revTraj S n) :=
  fun a ↦ revTraj_revTraj a

/-- `revTraj` is measurable for any measurable space structure on `S`. -/
lemma measurable_revTraj [MeasurableSpace S] (n : ℕ) : Measurable (@revTraj S n) :=
  Measurable.of_eval fun k : Fin (n + 1) ↦ measurable_pi_apply k.rev

/-- Measurability of `traj X t n` when each coordinate `X k` is measurable. -/
lemma measurable_traj [MeasurableSpace Ω] [MeasurableSpace S] {X : ℕ → Ω → S}
    (hX : ∀ k, Measurable (X k)) (t n : ℕ) : Measurable (traj X t n) :=
  Measurable.of_eval fun k : Fin (n + 1) ↦ hX (t + k.val)

/-- A discrete-time stochastic process $\{X_t : t \in \mathbb{N}_0\}$ is time-reversible if
every finite trajectory $\mathbf{a} \in \mathcal{S}^{n+1}$ has the same probability as its
time-reversal $\overline{\mathbf{a}}$ at all starting times $t \in \mathbb{N}_0$. -/
@[expose] def IsReversibleProcess [MeasurableSpace Ω] (X : ℕ → Ω → S) (P : Measure Ω) : Prop :=
  ∀ (t n : ℕ) (a : Fin (n + 1) → S),
    P {ω | traj X t n ω = a} = P {ω | traj X t n ω = revTraj a}

/-- Definitional unfolding of `IsReversibleProcess`. -/
lemma isReversibleProcess_def [MeasurableSpace Ω] (X : ℕ → Ω → S) (P : Measure Ω) :
    IsReversibleProcess X P ↔
      ∀ (t n : ℕ) (a : Fin (n + 1) → S),
        P {ω | traj X t n ω = a} = P {ω | traj X t n ω = revTraj a} := Iff.rfl

/-- For a reversible process on a countable discrete state space, the law of any finite
trajectory is invariant under pushforward by `revTraj`. -/
theorem IsReversibleProcess.map_revTraj [MeasurableSpace Ω] [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] {X : ℕ → Ω → S}
    (hX : ∀ k, Measurable (X k)) {P : Measure Ω} (hrev : IsReversibleProcess X P) (t n : ℕ) :
    (P.map (traj X t n)).map revTraj = P.map (traj X t n) := by
  refine Measure.ext_of_singleton fun a ↦ ?_
  have hpre : revTraj ⁻¹' ({a} : Set (Fin (n + 1) → S)) = {revTraj a} := by
    ext b
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, revTraj_revTraj], fun h ↦ by rw [h, revTraj_revTraj]⟩
  rw [Measure.map_apply (measurable_revTraj n) (measurableSet_singleton a), hpre,
    Measure.map_apply (measurable_traj hX t n) (measurableSet_singleton (revTraj a)),
    Measure.map_apply (measurable_traj hX t n) (measurableSet_singleton a)]
  exact (hrev t n a).symm

/-- Finite-horizon reverse Kullback-Leibler divergence
$D_{\mathrm{KL}}(\mathbb{P}(\mathbf{X}_0^n = \mathbf{a}) \parallel
\mathbb{P}(\mathbf{X}_0^n = \overline{\mathbf{a}}))$ entering the entropy production rate. -/
@[expose] noncomputable def pathReverseKLDiv [MeasurableSpace Ω] [MeasurableSpace S]
    (X : ℕ → Ω → S) (P : Measure Ω) (n : ℕ) : ℝ≥0∞ :=
  InformationTheory.klDiv (P.map (traj X 0 n)) ((P.map (traj X 0 n)).map revTraj)

/-- Definitional unfolding of `pathReverseKLDiv`. -/
lemma pathReverseKLDiv_def [MeasurableSpace Ω] [MeasurableSpace S]
    (X : ℕ → Ω → S) (P : Measure Ω) (n : ℕ) :
    pathReverseKLDiv X P n =
      InformationTheory.klDiv (P.map (traj X 0 n)) ((P.map (traj X 0 n)).map revTraj) := rfl

/-- For a reversible process on a countable discrete state space, the finite-horizon reverse
Kullback-Leibler divergence vanishes at every horizon $n$. -/
theorem pathReverseKLDiv_eq_zero_of_isReversible [MeasurableSpace Ω] [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] {X : ℕ → Ω → S}
    (hX : ∀ k, Measurable (X k)) {P : Measure Ω} [IsProbabilityMeasure P]
    (hrev : IsReversibleProcess X P) (n : ℕ) :
    pathReverseKLDiv X P n = 0 := by
  rw [pathReverseKLDiv_def, hrev.map_revTraj hX 0 n, InformationTheory.klDiv_self]

/-- Any sequence of independent and identically distributed random variables is time-reversible. -/
theorem isReversibleProcess_of_iIndepFun_identDistrib [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] {X : ℕ → Ω → S} {P : Measure Ω}
    (hind : iIndepFun X P) (hident : ∀ i j, IdentDistrib (X i) (X j) P P) :
    IsReversibleProcess X P := by
  intro t n a
  have hset (b : Fin (n + 1) → S) :
      {ω | traj X t n ω = b} = ⋂ k : Fin (n + 1), X (t + k.val) ⁻¹' {b k} := by
    ext ω
    simp [traj_apply, funext_iff]
  have hinj : Function.Injective (fun k : Fin (n + 1) ↦ t + k.val) :=
    fun i j hij ↦ Fin.ext (Nat.add_left_cancel hij)
  have hind' : iIndepFun (fun k : Fin (n + 1) ↦ X (t + k.val)) P :=
    hind.precomp hinj
  have hprod (b : Fin (n + 1) → S) :
      P {ω | traj X t n ω = b} = ∏ k : Fin (n + 1), P (X 0 ⁻¹' {b k}) := by
    rw [hset b, hind'.meas_iInter fun k ↦ ⟨{b k}, measurableSet_singleton (b k), rfl⟩]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact (hident (t + k.val) 0).measure_mem_eq (measurableSet_singleton (b k))
  rw [hprod a, hprod (revTraj a)]
  exact (Equiv.prod_comp Fin.revPerm fun k ↦ P (X 0 ⁻¹' {a k})).symm

end Trajectories

section Trends

variable {α : Type*}

/-- An uptrend of duration $n$ starting at time $t$:
$x_t < x_{t+1} < \cdots < x_{t+n}$. -/
@[expose] def IsUptrend [Preorder α] (x : ℕ → α) (t n : ℕ) : Prop :=
  ∀ k : Fin n, x (t + k.val) < x (t + k.val + 1)

/-- A downtrend of duration $n$ starting at time $t$:
$x_t > x_{t+1} > \cdots > x_{t+n}$. -/
@[expose] def IsDowntrend [Preorder α] (x : ℕ → α) (t n : ℕ) : Prop :=
  ∀ k : Fin n, x (t + k.val + 1) < x (t + k.val)

/-- A constant (non-strictly-monotonic) trend subsequence of duration $n$ starting at time $t$,
which is neither an uptrend nor a downtrend. -/
@[expose] def IsConstantTrend [Preorder α] (x : ℕ → α) (t n : ℕ) : Prop :=
  ¬ IsUptrend x t n ∧ ¬ IsDowntrend x t n

/-- Every subsequence of duration $0$ is vacuously an uptrend. -/
@[simp]
lemma isUptrend_zero [Preorder α] (x : ℕ → α) (t : ℕ) : IsUptrend x t 0 :=
  fun k ↦ Fin.elim0 k

/-- Every subsequence of duration $0$ is vacuously a downtrend. -/
@[simp]
lemma isDowntrend_zero [Preorder α] (x : ℕ → α) (t : ℕ) : IsDowntrend x t 0 :=
  fun k ↦ Fin.elim0 k

/-- Extending an uptrend from duration $n$ to $n + 1$ adds the step $x_{t+n} < x_{t+n+1}$. -/
lemma isUptrend_succ_iff [Preorder α] (x : ℕ → α) (t n : ℕ) :
    IsUptrend x t (n + 1) ↔ IsUptrend x t n ∧ x (t + n) < x (t + n + 1) := by
  refine ⟨fun h ↦ ⟨fun k ↦ h k.castSucc, h (Fin.last n)⟩, fun ⟨h1, h2⟩ k ↦ ?_⟩
  refine Fin.lastCases ?_ ?_ k
  · exact h2
  · intro j
    exact h1 j

/-- Extending a downtrend from duration $n$ to $n + 1$ adds the step $x_{t+n+1} < x_{t+n}$. -/
lemma isDowntrend_succ_iff [Preorder α] (x : ℕ → α) (t n : ℕ) :
    IsDowntrend x t (n + 1) ↔ IsDowntrend x t n ∧ x (t + n + 1) < x (t + n) := by
  refine ⟨fun h ↦ ⟨fun k ↦ h k.castSucc, h (Fin.last n)⟩, fun ⟨h1, h2⟩ k ↦ ?_⟩
  refine Fin.lastCases ?_ ?_ k
  · exact h2
  · intro j
    exact h1 j

/-- Any prefix of an uptrend is an uptrend. -/
lemma isUptrend_mono [Preorder α] {x : ℕ → α} {t m n : ℕ} (hmn : m ≤ n)
    (h : IsUptrend x t n) : IsUptrend x t m :=
  fun k ↦ h ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩

/-- Any prefix of a downtrend is a downtrend. -/
lemma isDowntrend_mono [Preorder α] {x : ℕ → α} {t m n : ℕ} (hmn : m ≤ n)
    (h : IsDowntrend x t n) : IsDowntrend x t m :=
  fun k ↦ h ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩

/-- Reversing a finite trajectory of length $n + 1$ turns uptrends of duration $n$ into downtrends
of duration $n$. -/
lemma isUptrend_rev_iff_isDowntrend [Preorder α] {n : ℕ} (a : Fin (n + 1) → α) :
    (∀ k : Fin n, revTraj a k.castSucc < revTraj a k.succ) ↔
      (∀ k : Fin n, a k.succ < a k.castSucc) := by
  constructor
  · intro h k
    let j : Fin n := ⟨n - 1 - k.val, by omega⟩
    have hj := h j
    simp only [revTraj_apply] at hj
    have e1 : j.castSucc.rev = k.succ := by
      ext; simp [Fin.rev, j]; omega
    have e2 : j.succ.rev = k.castSucc := by
      ext; simp [Fin.rev, j]; omega
    rwa [e1, e2] at hj
  · intro h k
    let j : Fin n := ⟨n - 1 - k.val, by omega⟩
    have hj := h j
    simp only [revTraj_apply]
    have e1 : k.castSucc.rev = j.succ := by
      ext; simp [Fin.rev, j]; omega
    have e2 : k.succ.rev = j.castSucc := by
      ext; simp [Fin.rev, j]; omega
    rw [e1, e2]
    exact hj

/-- Duration $T_{\uparrow}(t)$ of the uptrend starting at time $t$, defined as the supremum of
all durations $n \in \mathbb{N}_0$ for which $x_t < x_{t+1} < \cdots < x_{t+n}$. -/
@[expose] noncomputable def uptrendDuration [Preorder α] (x : ℕ → α) (t : ℕ) : ℕ :=
  sSup {n : ℕ | IsUptrend x t n}

/-- Duration $T_{\downarrow}(t)$ of the downtrend starting at time $t$, defined as the supremum
of all durations $n \in \mathbb{N}_0$ for which $x_t > x_{t+1} > \cdots > x_{t+n}$. -/
@[expose] noncomputable def downtrendDuration [Preorder α] (x : ℕ → α) (t : ℕ) : ℕ :=
  sSup {n : ℕ | IsDowntrend x t n}

/-- Definitional unfolding of `uptrendDuration`. -/
lemma uptrendDuration_def [Preorder α] (x : ℕ → α) (t : ℕ) :
    uptrendDuration x t = sSup {n : ℕ | IsUptrend x t n} := rfl

/-- Definitional unfolding of `downtrendDuration`. -/
lemma downtrendDuration_def [Preorder α] (x : ℕ → α) (t : ℕ) :
    downtrendDuration x t = sSup {n : ℕ | IsDowntrend x t n} := rfl

/-- If an uptrend from $t$ lasts $n$ steps and fails at step $n + 1$, then
`uptrendDuration x t = n`. -/
lemma uptrendDuration_eq_of_isUptrend_of_not [Preorder α] {x : ℕ → α} {t n : ℕ}
    (h1 : IsUptrend x t n) (h2 : ¬ IsUptrend x t (n + 1)) :
    uptrendDuration x t = n := by
  have hbdd : BddAbove {m : ℕ | IsUptrend x t m} :=
    ⟨n, fun m hm ↦ not_lt.mp fun hlt ↦ h2 (isUptrend_mono hlt hm)⟩
  exact le_antisymm (csSup_le ⟨0, isUptrend_zero x t⟩ fun m hm ↦
    not_lt.mp fun hlt ↦ h2 (isUptrend_mono hlt hm)) (le_csSup hbdd h1)

/-- If a downtrend from $t$ lasts $n$ steps and fails at step $n + 1$, then
`downtrendDuration x t = n`. -/
lemma downtrendDuration_eq_of_isDowntrend_of_not [Preorder α] {x : ℕ → α} {t n : ℕ}
    (h1 : IsDowntrend x t n) (h2 : ¬ IsDowntrend x t (n + 1)) :
    downtrendDuration x t = n := by
  have hbdd : BddAbove {m : ℕ | IsDowntrend x t m} :=
    ⟨n, fun m hm ↦ not_lt.mp fun hlt ↦ h2 (isDowntrend_mono hlt hm)⟩
  exact le_antisymm (csSup_le ⟨0, isDowntrend_zero x t⟩ fun m hm ↦
    not_lt.mp fun hlt ↦ h2 (isDowntrend_mono hlt hm)) (le_csSup hbdd h1)

/-- When the uptrend starting at $t$ terminates, `n ≤ uptrendDuration x t` holds if and only
if `IsUptrend x t n`. -/
lemma le_uptrendDuration_iff_of_bddAbove [Preorder α] {x : ℕ → α} {t : ℕ}
    (hbdd : BddAbove {m : ℕ | IsUptrend x t m}) (n : ℕ) :
    n ≤ uptrendDuration x t ↔ IsUptrend x t n :=
  ⟨fun h ↦ isUptrend_mono h (Nat.sSup_mem ⟨0, isUptrend_zero x t⟩ hbdd),
   fun h ↦ le_csSup hbdd h⟩

/-- When the downtrend starting at $t$ terminates, `n ≤ downtrendDuration x t` holds if and
only if `IsDowntrend x t n`. -/
lemma le_downtrendDuration_iff_of_bddAbove [Preorder α] {x : ℕ → α} {t : ℕ}
    (hbdd : BddAbove {m : ℕ | IsDowntrend x t m}) (n : ℕ) :
    n ≤ downtrendDuration x t ↔ IsDowntrend x t n :=
  ⟨fun h ↦ isDowntrend_mono h (Nat.sSup_mem ⟨0, isDowntrend_zero x t⟩ hbdd),
   fun h ↦ le_csSup hbdd h⟩

/-- Exact characterization of `uptrendDuration x t = n` when the uptrend terminates. -/
lemma uptrendDuration_eq_iff_of_bddAbove [LinearOrder α] {x : ℕ → α} {t : ℕ}
    (hbdd : BddAbove {m : ℕ | IsUptrend x t m}) (n : ℕ) :
    uptrendDuration x t = n ↔ IsUptrend x t n ∧ x (t + n + 1) ≤ x (t + n) := by
  constructor
  · intro h
    have hn : IsUptrend x t n := (le_uptrendDuration_iff_of_bddAbove hbdd n).mp h.ge
    have hnot : ¬ IsUptrend x t (n + 1) := fun hsucc ↦ by
      have := (le_uptrendDuration_iff_of_bddAbove hbdd (n + 1)).mpr hsucc
      omega
    refine ⟨hn, not_lt.mp fun hlt ↦ hnot ((isUptrend_succ_iff x t n).mpr ⟨hn, hlt⟩)⟩
  · intro ⟨h1, h2⟩
    refine uptrendDuration_eq_of_isUptrend_of_not h1 fun hsucc ↦ ?_
    exact not_lt.mpr h2 ((isUptrend_succ_iff x t n).mp hsucc).2

/-- Exact characterization of `downtrendDuration x t = n` when the downtrend terminates. -/
lemma downtrendDuration_eq_iff_of_bddAbove [LinearOrder α] {x : ℕ → α} {t : ℕ}
    (hbdd : BddAbove {m : ℕ | IsDowntrend x t m}) (n : ℕ) :
    downtrendDuration x t = n ↔ IsDowntrend x t n ∧ x (t + n) ≤ x (t + n + 1) := by
  constructor
  · intro h
    have hn : IsDowntrend x t n := (le_downtrendDuration_iff_of_bddAbove hbdd n).mp h.ge
    have hnot : ¬ IsDowntrend x t (n + 1) := fun hsucc ↦ by
      have := (le_downtrendDuration_iff_of_bddAbove hbdd (n + 1)).mpr hsucc
      omega
    refine ⟨hn, not_lt.mp fun hlt ↦ hnot ((isDowntrend_succ_iff x t n).mpr ⟨hn, hlt⟩)⟩
  · intro ⟨h1, h2⟩
    refine downtrendDuration_eq_of_isDowntrend_of_not h1 fun hsucc ↦ ?_
    exact not_lt.mpr h2 ((isDowntrend_succ_iff x t n).mp hsucc).2

end Trends

section TrendDistributions

variable {Ω α : Type*}

/-- Uptrend duration distribution $P_{\uparrow}(n) = \mathbb{P}(T_{\uparrow}(0) = n)$ of a
stochastic process $\mathcal{X} = \{X_t : t \in \mathbb{N}_0\}$ (Definition 2.1). -/
@[expose] noncomputable def uptrendDist [MeasurableSpace Ω] [Preorder α]
    (X : ℕ → Ω → α) (P : Measure Ω) : Measure ℕ :=
  P.map (fun ω ↦ uptrendDuration (fun t ↦ X t ω) 0)

/-- Downtrend duration distribution $P_{\downarrow}(n) = \mathbb{P}(T_{\downarrow}(0) = n)$ of
a stochastic process $\mathcal{X} = \{X_t : t \in \mathbb{N}_0\}$ (Definition 2.1). -/
@[expose] noncomputable def downtrendDist [MeasurableSpace Ω] [Preorder α]
    (X : ℕ → Ω → α) (P : Measure Ω) : Measure ℕ :=
  P.map (fun ω ↦ downtrendDuration (fun t ↦ X t ω) 0)

/-- Definitional unfolding of `uptrendDist`. -/
lemma uptrendDist_def [MeasurableSpace Ω] [Preorder α]
    (X : ℕ → Ω → α) (P : Measure Ω) :
    uptrendDist X P = P.map (fun ω ↦ uptrendDuration (fun t ↦ X t ω) 0) := rfl

/-- Definitional unfolding of `downtrendDist`. -/
lemma downtrendDist_def [MeasurableSpace Ω] [Preorder α]
    (X : ℕ → Ω → α) (P : Measure Ω) :
    downtrendDist X P = P.map (fun ω ↦ downtrendDuration (fun t ↦ X t ω) 0) := rfl

/-- Trend irreversibility index $I_{\mathrm{T}} := D_{\mathrm{KL}}(P_{\uparrow} \parallel
P_{\downarrow})$ in $\mathbb{R}_{\ge 0}^\infty$ (Definition 2.2, Eq. (12)). -/
@[expose] noncomputable def trendIrreversibilityIndex (P_up P_down : Measure ℕ) : ℝ≥0∞ :=
  InformationTheory.klDiv P_up P_down

/-- Real-valued trend irreversibility index $(I_{\mathrm{T}})_{\mathbb{R}} \in \mathbb{R}$. -/
@[expose] noncomputable def trendIrreversibilityIndexReal (P_up P_down : Measure ℕ) : ℝ :=
  (trendIrreversibilityIndex P_up P_down).toReal

/-- Definitional unfolding of `trendIrreversibilityIndex`. -/
lemma trendIrreversibilityIndex_def (P_up P_down : Measure ℕ) :
    trendIrreversibilityIndex P_up P_down = InformationTheory.klDiv P_up P_down := rfl

/-- Definitional unfolding of `trendIrreversibilityIndexReal`. -/
lemma trendIrreversibilityIndexReal_def (P_up P_down : Measure ℕ) :
    trendIrreversibilityIndexReal P_up P_down =
      (trendIrreversibilityIndex P_up P_down).toReal := rfl

/-- Measurability of the uptrend duration map $\omega \mapsto T_{\uparrow}(0)(\omega)$ on a
second-countable order topology. -/
lemma measurable_uptrendDuration [MeasurableSpace Ω] [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {X : ℕ → Ω → α} (hX : ∀ t, Measurable (X t)) (t : ℕ) :
    Measurable (fun ω ↦ uptrendDuration (fun s ↦ X s ω) t) := by
  refine measurable_to_countable' fun n ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0
    have hpre : (fun ω ↦ uptrendDuration (fun s ↦ X s ω) t) ⁻¹' {0} =
        {ω | ¬ IsUptrend (fun s ↦ X s ω) t 1} ∪
          ⋂ m : ℕ, {ω | IsUptrend (fun s ↦ X s ω) t m} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq, mem_iInter]
      by_cases hbdd : BddAbove {m : ℕ | IsUptrend (fun s ↦ X s ω) t m}
      · constructor
        · intro h0
          left
          intro h1
          have := (le_uptrendDuration_iff_of_bddAbove hbdd 1).mpr h1
          omega
        · rintro (hnot1 | hall)
          · exact uptrendDuration_eq_of_isUptrend_of_not (isUptrend_zero _ _) hnot1
          · obtain ⟨B, hB⟩ := hbdd
            have := hB (hall (B + 1))
            omega
      · constructor
        · intro _
          right
          intro m
          by_contra hm
          exact hbdd ⟨m, fun k hk ↦ not_lt.mp fun hlt ↦ hm (isUptrend_mono (Nat.le_of_lt hlt) hk)⟩
        · intro _
          rw [uptrendDuration_def, Nat.sSup_of_not_bddAbove hbdd]
    have hmeas_up (m : ℕ) : MeasurableSet {ω | IsUptrend (fun s ↦ X s ω) t m} := by
      have : {ω | IsUptrend (fun s ↦ X s ω) t m} =
          ⋂ k : Fin m, {ω | X (t + k.val) ω < X (t + k.val + 1) ω} := by
        ext ω; simp [IsUptrend]
      rw [this]
      exact MeasurableSet.iInter fun k ↦ measurableSet_lt (hX _) (hX _)
    rw [hpre]
    exact (hmeas_up 1).compl.union (MeasurableSet.iInter hmeas_up)
  · have hpre : (fun ω ↦ uptrendDuration (fun s ↦ X s ω) t) ⁻¹' {n} =
        {ω | IsUptrend (fun s ↦ X s ω) t n} \ {ω | IsUptrend (fun s ↦ X s ω) t (n + 1)} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_sdiff, mem_ofPred_eq]
      constructor
      · intro h
        have hbdd : BddAbove {m : ℕ | IsUptrend (fun s ↦ X s ω) t m} := by
          by_contra hnb
          rw [uptrendDuration_def, Nat.sSup_of_not_bddAbove hnb] at h
          exact hn0 h.symm
        refine ⟨(le_uptrendDuration_iff_of_bddAbove hbdd n).mp h.ge, fun hsucc ↦ ?_⟩
        have := (le_uptrendDuration_iff_of_bddAbove hbdd (n + 1)).mpr hsucc
        omega
      · rintro ⟨h1, h2⟩
        exact uptrendDuration_eq_of_isUptrend_of_not h1 h2
    have hmeas_up (m : ℕ) : MeasurableSet {ω | IsUptrend (fun s ↦ X s ω) t m} := by
      have : {ω | IsUptrend (fun s ↦ X s ω) t m} =
          ⋂ k : Fin m, {ω | X (t + k.val) ω < X (t + k.val + 1) ω} := by
        ext ω; simp [IsUptrend]
      rw [this]
      exact MeasurableSet.iInter fun k ↦ measurableSet_lt (hX _) (hX _)
    rw [hpre]
    exact (hmeas_up n).diff (hmeas_up (n + 1))

/-- Measurability of the downtrend duration map $\omega \mapsto T_{\downarrow}(0)(\omega)$ on a
second-countable order topology. -/
lemma measurable_downtrendDuration [MeasurableSpace Ω] [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {X : ℕ → Ω → α} (hX : ∀ t, Measurable (X t)) (t : ℕ) :
    Measurable (fun ω ↦ downtrendDuration (fun s ↦ X s ω) t) := by
  refine measurable_to_countable' fun n ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0
    have hpre : (fun ω ↦ downtrendDuration (fun s ↦ X s ω) t) ⁻¹' {0} =
        {ω | ¬ IsDowntrend (fun s ↦ X s ω) t 1} ∪
          ⋂ m : ℕ, {ω | IsDowntrend (fun s ↦ X s ω) t m} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq, mem_iInter]
      by_cases hbdd : BddAbove {m : ℕ | IsDowntrend (fun s ↦ X s ω) t m}
      · constructor
        · intro h0
          left
          intro h1
          have := (le_downtrendDuration_iff_of_bddAbove hbdd 1).mpr h1
          omega
        · rintro (hnot1 | hall)
          · exact downtrendDuration_eq_of_isDowntrend_of_not (isDowntrend_zero _ _) hnot1
          · obtain ⟨B, hB⟩ := hbdd
            have := hB (hall (B + 1))
            omega
      · constructor
        · intro _
          right
          intro m
          by_contra hm
          exact hbdd ⟨m, fun k hk ↦ not_lt.mp fun hlt ↦ hm (isDowntrend_mono (Nat.le_of_lt hlt) hk)⟩
        · intro _
          rw [downtrendDuration_def, Nat.sSup_of_not_bddAbove hbdd]
    have hmeas_down (m : ℕ) : MeasurableSet {ω | IsDowntrend (fun s ↦ X s ω) t m} := by
      have : {ω | IsDowntrend (fun s ↦ X s ω) t m} =
          ⋂ k : Fin m, {ω | X (t + k.val + 1) ω < X (t + k.val) ω} := by
        ext ω; simp [IsDowntrend]
      rw [this]
      exact MeasurableSet.iInter fun k ↦ measurableSet_lt (hX _) (hX _)
    rw [hpre]
    exact (hmeas_down 1).compl.union (MeasurableSet.iInter hmeas_down)
  · have hpre : (fun ω ↦ downtrendDuration (fun s ↦ X s ω) t) ⁻¹' {n} =
        {ω | IsDowntrend (fun s ↦ X s ω) t n} \ {ω | IsDowntrend (fun s ↦ X s ω) t (n + 1)} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_sdiff, mem_ofPred_eq]
      constructor
      · intro h
        have hbdd : BddAbove {m : ℕ | IsDowntrend (fun s ↦ X s ω) t m} := by
          by_contra hnb
          rw [downtrendDuration_def, Nat.sSup_of_not_bddAbove hnb] at h
          exact hn0 h.symm
        refine ⟨(le_downtrendDuration_iff_of_bddAbove hbdd n).mp h.ge, fun hsucc ↦ ?_⟩
        have := (le_downtrendDuration_iff_of_bddAbove hbdd (n + 1)).mpr hsucc
        omega
      · rintro ⟨h1, h2⟩
        exact downtrendDuration_eq_of_isDowntrend_of_not h1 h2
    have hmeas_down (m : ℕ) : MeasurableSet {ω | IsDowntrend (fun s ↦ X s ω) t m} := by
      have : {ω | IsDowntrend (fun s ↦ X s ω) t m} =
          ⋂ k : Fin m, {ω | X (t + k.val + 1) ω < X (t + k.val) ω} := by
        ext ω; simp [IsDowntrend]
      rw [this]
      exact MeasurableSet.iInter fun k ↦ measurableSet_lt (hX _) (hX _)
    rw [hpre]
    exact (hmeas_down n).diff (hmeas_down (n + 1))

/-- If a discrete-time stochastic process on a countable linearly ordered state space is
time-reversible and its uptrends and downtrends terminate almost surely, then its uptrend
and downtrend duration distributions coincide: $P_{\uparrow} = P_{\downarrow}$. -/
theorem uptrendDist_eq_downtrendDist_of_isReversible [MeasurableSpace Ω]
    [LinearOrder α] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [TopologicalSpace α] [OrderTopology α] [SecondCountableTopology α] [OpensMeasurableSpace α]
    {X : ℕ → Ω → α} (hX : ∀ t, Measurable (X t)) {P : Measure Ω} [IsProbabilityMeasure P]
    (hrev : IsReversibleProcess X P)
    (hbdd_up : ∀ᵐ ω ∂P, BddAbove {n : ℕ | IsUptrend (fun t ↦ X t ω) 0 n})
    (hbdd_down : ∀ᵐ ω ∂P, BddAbove {n : ℕ | IsDowntrend (fun t ↦ X t ω) 0 n}) :
    uptrendDist X P = downtrendDist X P := by
  have htail (n : ℕ) :
      P {ω | IsUptrend (fun t ↦ X t ω) 0 n} = P {ω | IsDowntrend (fun t ↦ X t ω) 0 n} := by
    let S : Set (Fin (n + 1) → α) := {a | ∀ k : Fin n, a k.castSucc < a k.succ}
    have hS_cnt : S.Countable := Set.to_countable S
    have hup_eq : {ω | IsUptrend (fun t ↦ X t ω) 0 n} =
        ⋃ a ∈ S, {ω | traj X 0 n ω = a} := by
      ext ω
      simp only [S, IsUptrend, zero_add, mem_ofPred_eq, mem_iUnion, exists_prop]
      constructor
      · intro h
        exact ⟨traj X 0 n ω, fun k ↦ by simpa [traj_apply] using h k, rfl⟩
      · rintro ⟨a, ha, rfl⟩ k
        simpa [traj_apply] using ha k
    have hdown_eq : {ω | IsDowntrend (fun t ↦ X t ω) 0 n} =
        ⋃ a ∈ S, {ω | traj X 0 n ω = revTraj a} := by
      ext ω
      simp only [S, IsDowntrend, zero_add, mem_ofPred_eq, mem_iUnion, exists_prop]
      constructor
      · intro h
        refine ⟨revTraj (traj X 0 n ω), ?_, (revTraj_revTraj (traj X 0 n ω)).symm⟩
        exact (isUptrend_rev_iff_isDowntrend (traj X 0 n ω)).mpr fun k ↦ by
          simpa [traj_apply] using h k
      · rintro ⟨a, ha, htraj⟩ k
        have hrev_traj : revTraj (traj X 0 n ω) = a := by rw [htraj, revTraj_revTraj]
        have h' : ∀ j : Fin n, revTraj (traj X 0 n ω) j.castSucc < revTraj (traj X 0 n ω) j.succ :=
          by simpa only [hrev_traj] using ha
        simpa [traj_apply] using (isUptrend_rev_iff_isDowntrend (traj X 0 n ω)).mp h' k
    have hdisj1 : S.PairwiseDisjoint fun a ↦ {ω | traj X 0 n ω = a} :=
      fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hab (h1.symm.trans h2)
    have hdisj2 : S.PairwiseDisjoint fun a ↦ {ω | traj X 0 n ω = revTraj a} :=
      fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
        hab (by have := h1.symm.trans h2; exact (revTraj_involutive n).injective this)
    have hmeas1 (a : Fin (n + 1) → α) : MeasurableSet {ω | traj X 0 n ω = a} :=
      measurable_traj hX 0 n (measurableSet_singleton a)
    rw [hup_eq, hdown_eq, measure_biUnion hS_cnt hdisj1 fun a _ ↦ hmeas1 a,
      measure_biUnion hS_cnt hdisj2 fun a _ ↦ hmeas1 (revTraj a)]
    exact tsum_congr fun a ↦ hrev 0 n a
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [uptrendDist_def, downtrendDist_def,
    Measure.map_apply (measurable_uptrendDuration hX 0) (measurableSet_singleton n),
    Measure.map_apply (measurable_downtrendDuration hX 0) (measurableSet_singleton n)]
  have hup_ae : {ω | uptrendDuration (fun t ↦ X t ω) 0 = n} =ᵐ[P]
      {ω | IsUptrend (fun t ↦ X t ω) 0 n} \ {ω | IsUptrend (fun t ↦ X t ω) 0 (n + 1)} := by
    filter_upwards [hbdd_up] with ω hbdd
    simp only [mem_sdiff, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨(le_uptrendDuration_iff_of_bddAbove hbdd n).mp h.ge, fun hsucc ↦ ?_⟩
      have := (le_uptrendDuration_iff_of_bddAbove hbdd (n + 1)).mpr hsucc
      omega
    · rintro ⟨h1, h2⟩
      exact uptrendDuration_eq_of_isUptrend_of_not h1 h2
  have hdown_ae : {ω | downtrendDuration (fun t ↦ X t ω) 0 = n} =ᵐ[P]
      {ω | IsDowntrend (fun t ↦ X t ω) 0 n} \ {ω | IsDowntrend (fun t ↦ X t ω) 0 (n + 1)} := by
    filter_upwards [hbdd_down] with ω hbdd
    simp only [mem_sdiff, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨(le_downtrendDuration_iff_of_bddAbove hbdd n).mp h.ge, fun hsucc ↦ ?_⟩
      have := (le_downtrendDuration_iff_of_bddAbove hbdd (n + 1)).mpr hsucc
      omega
    · rintro ⟨h1, h2⟩
      exact downtrendDuration_eq_of_isDowntrend_of_not h1 h2
  have hmeas_up (m : ℕ) : MeasurableSet {ω | IsUptrend (fun t ↦ X t ω) 0 m} := by
    have : {ω | IsUptrend (fun t ↦ X t ω) 0 m} =
        ⋂ k : Fin m, {ω | X (0 + k.val) ω < X (0 + k.val + 1) ω} := by
      ext ω; simp [IsUptrend]
    rw [this]
    exact MeasurableSet.iInter fun k ↦ measurableSet_lt (hX _) (hX _)
  have hmeas_down (m : ℕ) : MeasurableSet {ω | IsDowntrend (fun t ↦ X t ω) 0 m} := by
    have : {ω | IsDowntrend (fun t ↦ X t ω) 0 m} =
        ⋂ k : Fin m, {ω | X (0 + k.val + 1) ω < X (0 + k.val) ω} := by
      ext ω; simp [IsDowntrend]
    rw [this]
    exact MeasurableSet.iInter fun k ↦ measurableSet_lt (hX _) (hX _)
  have hsub_up : {ω | IsUptrend (fun t ↦ X t ω) 0 (n + 1)} ⊆
      {ω | IsUptrend (fun t ↦ X t ω) 0 n} :=
    fun ω (h : IsUptrend (fun t ↦ X t ω) 0 (n + 1)) ↦
      (isUptrend_mono (Nat.le_succ n) h : IsUptrend (fun t ↦ X t ω) 0 n)
  have hsub_down : {ω | IsDowntrend (fun t ↦ X t ω) 0 (n + 1)} ⊆
      {ω | IsDowntrend (fun t ↦ X t ω) 0 n} :=
    fun ω (h : IsDowntrend (fun t ↦ X t ω) 0 (n + 1)) ↦
      (isDowntrend_mono (Nat.le_succ n) h : IsDowntrend (fun t ↦ X t ω) 0 n)
  change P {ω | uptrendDuration (fun t ↦ X t ω) 0 = n} =
    P {ω | downtrendDuration (fun t ↦ X t ω) 0 = n}
  rw [measure_congr hup_ae, measure_congr hdown_ae,
    measure_sdiff hsub_up (hmeas_up (n + 1)).nullMeasurableSet (measure_ne_top P _),
    measure_sdiff hsub_down (hmeas_down (n + 1)).nullMeasurableSet (measure_ne_top P _),
    htail n, htail (n + 1)]

/-- For a time-reversible stochastic process with almost-surely finite uptrend and downtrend
durations, the trend irreversibility index vanishes: $I_{\mathrm{T}} = 0$. -/
theorem trendIrreversibilityIndex_eq_zero_of_isReversible [MeasurableSpace Ω]
    [LinearOrder α] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [TopologicalSpace α] [OrderTopology α] [SecondCountableTopology α] [OpensMeasurableSpace α]
    {X : ℕ → Ω → α} (hX : ∀ t, Measurable (X t)) {P : Measure Ω} [IsProbabilityMeasure P]
    (hrev : IsReversibleProcess X P)
    (hbdd_up : ∀ᵐ ω ∂P, BddAbove {n : ℕ | IsUptrend (fun t ↦ X t ω) 0 n})
    (hbdd_down : ∀ᵐ ω ∂P, BddAbove {n : ℕ | IsDowntrend (fun t ↦ X t ω) 0 n}) :
    trendIrreversibilityIndex (uptrendDist X P) (downtrendDist X P) = 0 := by
  have : AEMeasurable (fun ω ↦ downtrendDuration (fun t ↦ X t ω) 0) P :=
    (measurable_downtrendDuration hX 0).aemeasurable
  rw [trendIrreversibilityIndex_def,
    uptrendDist_eq_downtrendDist_of_isReversible hX hrev hbdd_up hbdd_down,
    downtrendDist_def, InformationTheory.klDiv_self]

end TrendDistributions

end Papers.arxiv_2307_08612
