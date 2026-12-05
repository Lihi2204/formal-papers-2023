module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang, Wang Chi Cheung, "Online
   Stochastic Allocation of Reusable Resources", arXiv:2308.00281,
   https://arxiv.org/abs/2308.00281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00281.SteadyStateLP

/-!
# Geometric Stage Partition & Sample-Average LP `(LP-RSS)`

Formalizes the geometric stage partition (`t^{(-1)}, t^{(r)}`) of Section 3,
the stagewise empirical customer distribution `\hat{p}^{(r)}`, the sample-average linear program
`(LP-RSS)^{(r)}`, the concentration radii `\epsilon_x^{(r)}`, the conservative LP value estimate
`\lambda^{(r)} = \mu^{(r)*} / (1 + \epsilon_x^{(r-1)})`, and primal attainment for `(LP-RSS)`.

## Main declarations

- `StageSchedule`: geometric stage partition `t^{(-1)} = \epsilon T` and `t^{(r)} = \epsilon T 2^r`
  with offset `t^{(r)} = t^{(-1)} + \sum_{q < r} t^{(q)}`, satisfying `\epsilon 2^l = 1`.
- `stageEmpiricalProb`, `IsLPRSSFeasible`, `lprssOptVal`, `epsX`, `stageLambda`,
  `exists_lprssOptimal`: empirical customer distribution `\hat{p}^{(r)}`, sample-average LP
  `(LP-RSS)^{(r)}`, optimal primal attainment, and conservative estimate `\lambda^{(r)}`.

## Source correspondence

- `ieee_revision.tex`:
  - Section 3 (`\label{sec:alg}`, lines 218–238): `StageSchedule`, `stageEmpiricalProb`,
    `IsLPRSSFeasible`, `lprssOptVal`, `epsX`, `stageLambda`.
-/

public section

namespace Papers.arxiv_2308_00281

open LinearProgramming MeasureTheory ProbabilityTheory

section StageScheduleAndSAA

variable {Ir Ic J K : Type*} [Fintype Ir] [Fintype Ic] [Fintype J] [Fintype K]

/-- Geometric stage partition (`\label{sec:alg}`, lines 218–219) dividing horizon `T = tBase * 2^l`
into an exploration stage `-1` of length `t^{(-1)} = tBase` and `l \ge 1` active stages `r < l`
of lengths `t^{(r)} = tBase * 2^r`, with `\epsilon = 2^{-l} \in [\bar{d}/T, 1/2]`. -/
structure StageSchedule (T : ℕ) where
  /-- Number of active stages `l \ge 1`. -/
  l : ℕ
  hl : 1 ≤ l
  /-- Base exploration stage length `t^{(-1)} = \epsilon T \ge 1`. -/
  tBase : ℕ
  htBase : 1 ≤ tBase
  /-- Horizon identity `T = \epsilon^{-1} t^{(-1)} = tBase * 2^l`. -/
  hT_eq : T = tBase * 2 ^ l

/-- Tuning parameter `\epsilon = 2^{-l} \in (0, 1/2]`. -/
noncomputable def StageSchedule.eps {T : ℕ} (S : StageSchedule T) : ℝ :=
  (1 : ℝ) / (2 ^ S.l : ℝ)

theorem StageSchedule.eps_def {T : ℕ} (S : StageSchedule T) :
    S.eps = (1 : ℝ) / (2 ^ S.l : ℝ) := by rfl

lemma StageSchedule.eps_pos {T : ℕ} (S : StageSchedule T) : 0 < S.eps := by
  rw [StageSchedule.eps_def]; positivity

lemma StageSchedule.eps_le_half {T : ℕ} (S : StageSchedule T) : S.eps ≤ 1 / 2 := by
  rw [StageSchedule.eps_def, one_div]
  have h2 : (2 : ℝ) ≤ (2 ^ S.l : ℝ) := by
    have : (2 : ℕ) ≤ 2 ^ S.l := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) S.hl
    exact_mod_cast this
  simpa using one_div_le_one_div_of_le (by norm_num) h2

lemma StageSchedule.eps_mul_pow {T : ℕ} (S : StageSchedule T) : S.eps * (2 ^ S.l : ℝ) = 1 := by
  rw [StageSchedule.eps_def, one_div_mul_cancel (by positivity)]

/-- Length `t^{(r)} = tBase * 2^r` of active stage `r < S.l` (equal to the starting offset
`t^{(-1)} + \sum_{q < r} t^{(q)}` of stage `r`). -/
def StageSchedule.stageLen {T : ℕ} (S : StageSchedule T) (r : ℕ) : ℕ :=
  S.tBase * 2 ^ r

@[simp]
theorem StageSchedule.stageLen_def {T : ℕ} (S : StageSchedule T) (r : ℕ) :
    S.stageLen r = S.tBase * 2 ^ r := by rfl

/-- Length of the preceding stage `r - 1`: `t^{(-1)} = tBase` when `r = 0`, and
`t^{(r - 1)} = tBase * 2^{r - 1}` when `r \ge 1`. -/
def StageSchedule.prevLen {T : ℕ} (S : StageSchedule T) : ℕ → ℕ
  | 0 => S.tBase
  | r + 1 => S.stageLen r

/-- Starting index in `Fin T` of stage `r`'s sample window: `0` for `r = 0` (stage `-1`),
and `tBase * 2^{r - 1}` for `r \ge 1` (stage `r - 1`). -/
def StageSchedule.prevOffset {T : ℕ} (S : StageSchedule T) : ℕ → ℕ
  | 0 => 0
  | r + 1 => S.tBase * 2 ^ r

lemma StageSchedule.stageLen_pos {T : ℕ} (S : StageSchedule T) (r : ℕ) :
    0 < S.stageLen r :=
  Nat.mul_pos S.htBase (Nat.pow_pos (by omega))

lemma StageSchedule.prevLen_pos {T : ℕ} (S : StageSchedule T) (r : ℕ) :
    0 < S.prevLen r := by
  cases r with
  | zero => exact S.htBase
  | succ r => exact S.stageLen_pos r

lemma StageSchedule.stageLen_eq_eps_mul {T : ℕ} (S : StageSchedule T) (r : ℕ) :
    (S.stageLen r : ℝ) = S.eps * (T : ℝ) * (2 ^ r : ℝ) := by
  rw [StageSchedule.stageLen, StageSchedule.eps_def]
  have hT : (T : ℝ) = (S.tBase : ℝ) * (2 ^ S.l : ℝ) := by exact_mod_cast S.hT_eq
  rw [hT]
  push_cast
  field_simp

lemma StageSchedule.prevLen_ge_tBase {T : ℕ} (S : StageSchedule T) (r : ℕ) :
    S.tBase ≤ S.prevLen r := by
  cases r with
  | zero => exact le_rfl
  | succ r =>
    dsimp [StageSchedule.prevLen, StageSchedule.stageLen]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

lemma StageSchedule.prevLen_real_ge_eps_T {T : ℕ} (S : StageSchedule T) (r : ℕ) :
    S.eps * (T : ℝ) ≤ (S.prevLen r : ℝ) := by
  have h1 : S.eps * (T : ℝ) = (S.tBase : ℝ) := by
    rw [StageSchedule.eps_def]
    have hT : (T : ℝ) = (S.tBase : ℝ) * (2 ^ S.l : ℝ) := by exact_mod_cast S.hT_eq
    rw [hT]
    field_simp
  rw [h1]
  exact Nat.cast_le.mpr (S.prevLen_ge_tBase r)

lemma StageSchedule.stageLen_le_two_mul_prevLen {T : ℕ} (S : StageSchedule T) (r : ℕ) :
    S.stageLen r ≤ 2 * S.prevLen r := by
  cases r with
  | zero =>
    dsimp [StageSchedule.stageLen, StageSchedule.prevLen]
    omega
  | succ r =>
    dsimp [StageSchedule.stageLen, StageSchedule.prevLen]
    rw [pow_succ']
    linarith

lemma StageSchedule.prevLen_le_T {T : ℕ} (S : StageSchedule T) {r : ℕ} (hr : r < S.l) :
    S.prevLen r ≤ T := by
  refine le_trans ?_ S.hT_eq.ge
  cases r with
  | zero =>
    dsimp [StageSchedule.prevLen]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  | succ r =>
    dsimp [StageSchedule.prevLen, StageSchedule.stageLen]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

lemma StageSchedule.prevOffset_add_prevLen_le {T : ℕ} (S : StageSchedule T) {r : ℕ}
    (hr : r < S.l) : S.prevOffset r + S.prevLen r ≤ T := by
  refine le_trans ?_ S.hT_eq.ge
  cases r with
  | zero =>
    dsimp [StageSchedule.prevOffset, StageSchedule.prevLen]
    rw [zero_add]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  | succ r =>
    dsimp [StageSchedule.prevOffset, StageSchedule.prevLen, StageSchedule.stageLen]
    rw [← two_mul, mul_left_comm, ← pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

@[simp]
theorem StageSchedule.prevOffset_add_prevLen {T : ℕ} (S : StageSchedule T) (r : ℕ) :
    S.prevOffset r + S.prevLen r = S.stageLen r := by
  cases r with
  | zero =>
    dsimp [StageSchedule.prevOffset, StageSchedule.prevLen, StageSchedule.stageLen]
    omega
  | succ r =>
    dsimp [StageSchedule.prevOffset, StageSchedule.prevLen, StageSchedule.stageLen]
    rw [pow_succ']
    ring

lemma StageSchedule.stageLen_add_self_le {T : ℕ} (S : StageSchedule T) {r : ℕ}
    (hr : r < S.l) : S.stageLen r + S.stageLen r ≤ T := by
  refine le_trans ?_ S.hT_eq.ge
  dsimp [StageSchedule.stageLen]
  rw [← two_mul, mul_left_comm, ← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hr)

lemma StageSchedule.sum_stageLen {T : ℕ} (S : StageSchedule T) :
    S.tBase + ∑ r ∈ Finset.range S.l, S.stageLen r = T := by
  have hgeom : ∀ n : ℕ, S.tBase + ∑ r ∈ Finset.range n, S.stageLen r = S.tBase * 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, StageSchedule.stageLen, pow_succ']
      ring
  rw [hgeom S.l, ← S.hT_eq]

/-- Clean indexing helper for stage `r`'s previous-stage window time step `t < S.prevLen r`. -/
def StageSchedule.prevTime {T : ℕ} (S : StageSchedule T) {r : ℕ} (hr : r < S.l)
    (t : Fin (S.prevLen r)) : Fin T :=
  ⟨S.prevOffset r + t.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 _) (S.prevOffset_add_prevLen_le hr)⟩

@[simp]
theorem StageSchedule.prevTime_val {T : ℕ} (S : StageSchedule T) {r : ℕ} (hr : r < S.l)
    (t : Fin (S.prevLen r)) :
    (S.prevTime hr t).val = S.prevOffset r + t.val := by rfl

/-- Clean indexing helper for active stage `r`'s own time step `t < S.stageLen r`. -/
def StageSchedule.stageTime {T : ℕ} (S : StageSchedule T) {r : ℕ} (hr : r < S.l)
    (t : Fin (S.stageLen r)) : Fin T :=
  ⟨S.stageLen r + t.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.2 _) (S.stageLen_add_self_le hr)⟩

@[simp]
theorem StageSchedule.stageTime_val {T : ℕ} (S : StageSchedule T) {r : ℕ} (hr : r < S.l)
    (t : Fin (S.stageLen r)) :
    (S.stageTime hr t).val = S.stageLen r + t.val := by rfl

lemma StageSchedule.prevTime_injective {T : ℕ} (S : StageSchedule T) {r : ℕ} (hr : r < S.l) :
    Function.Injective (S.prevTime hr) := by
  intro t₁ t₂ heq
  ext
  have := congrArg Fin.val heq
  dsimp [StageSchedule.prevTime] at this
  omega

lemma StageSchedule.stageTime_injective {T : ℕ} (S : StageSchedule T) {r : ℕ} (hr : r < S.l) :
    Function.Injective (S.stageTime hr) := by
  intro t₁ t₂ heq
  ext
  have := congrArg Fin.val heq
  dsimp [StageSchedule.stageTime] at this
  omega

/-- Empirical customer arrival distribution `\hat{p}^{(r)}_j` from the `S.prevLen r` arrivals in
stage `r - 1`. -/
noncomputable def stageEmpiricalProb {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} [DecidableEq J] (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l) (ω : Ω) (j : J) : ℝ :=
  (∑ t : Fin (S.prevLen r),
    if inst.arrival (S.prevTime hr t) ω = j then (1 : ℝ) else 0) / (S.prevLen r : ℝ)

lemma stageEmpiricalProb_def {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} [DecidableEq J] (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l) (ω : Ω) (j : J) :
    stageEmpiricalProb inst S hr ω j =
      (∑ t : Fin (S.prevLen r),
        if inst.arrival (S.prevTime hr t) ω = j then (1 : ℝ) else 0) / (S.prevLen r : ℝ) := by rfl

lemma stageEmpiricalProb_isProbDist {M : ReusableResourceModel Ir Ic J K}
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSingletonClass J]
    {P : Measure Ω} [DecidableEq J] (inst : StochasticInstance M Ω P)
    (S : StageSchedule M.T) {r : ℕ} (hr : r < S.l) (ω : Ω) :
    IsProbDist (stageEmpiricalProb inst S hr ω) := by
  rw [isProbDist_iff]
  have hlen_pos : (0 : ℝ) < S.prevLen r := Nat.cast_pos.mpr (S.prevLen_pos r)
  refine ⟨fun j ↦ div_nonneg (Finset.sum_nonneg fun t _ ↦ by split_ifs <;> norm_num) hlen_pos.le,
    ?_⟩
  simp_rw [stageEmpiricalProb_def]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hrow : ∀ t : Fin (S.prevLen r),
      ∑ j : J, (if inst.arrival (S.prevTime hr t) ω = j then (1 : ℝ) else 0) = 1 := by
    intro t
    rw [Finset.sum_eq_single (inst.arrival (S.prevTime hr t) ω)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self hlen_pos.ne'

/-- Sample-average linear program `(LP-RSS)^{(r)}` with empirical arrival probabilities `q`. -/
def IsLPRSSFeasible (M : ReusableResourceModel Ir Ic J K) (q : J → ℝ)
    (x : J → K → ℝ) (mu : ℝ) : Prop :=
  (∀ i : Ir, mu ≤ ∑ j : J, ∑ k : K, q j * M.w i j k * x j k) ∧
  (∀ i : Ic, ∑ j : J, ∑ k : K, q j * M.a i j k * M.d i * x j k ≤ M.c i) ∧
  (∀ j : J, ∑ k : K, x j k ≤ 1) ∧
  (∀ j k, 0 ≤ x j k)

theorem isLPRSSFeasible_iff {M : ReusableResourceModel Ir Ic J K} {q : J → ℝ}
    {x : J → K → ℝ} {mu : ℝ} :
    IsLPRSSFeasible M q x mu ↔
      (∀ i : Ir, mu ≤ ∑ j : J, ∑ k : K, q j * M.w i j k * x j k) ∧
      (∀ i : Ic, ∑ j : J, ∑ k : K, q j * M.a i j k * M.d i * x j k ≤ M.c i) ∧
      (∀ j : J, ∑ k : K, x j k ≤ 1) ∧
      (∀ j k, 0 ≤ x j k) := by exact Iff.rfl

/-- Optimal objective value `\mu^{(r)*}` of the sample-average LP `(LP-RSS)^{(r)}`. -/
noncomputable def lprssOptVal (M : ReusableResourceModel Ir Ic J K) (q : J → ℝ) : ℝ :=
  sSup {mu : ℝ | ∃ x, IsLPRSSFeasible M q x mu}

theorem lprssOptVal_def (M : ReusableResourceModel Ir Ic J K) (q : J → ℝ) :
    lprssOptVal M q = sSup {mu : ℝ | ∃ x, IsLPRSSFeasible M q x mu} := by rfl

lemma zero_isLPRSSFeasible (M : ReusableResourceModel Ir Ic J K) (q : J → ℝ) :
    IsLPRSSFeasible M q (fun _ _ ↦ 0) 0 := by
  refine ⟨fun _ ↦ by simp, fun i ↦ ?_, fun _ ↦ by simp, fun _ _ ↦ le_rfl⟩
  simp only [mul_zero, Finset.sum_const_zero]
  exact (M.hc_pos i).le

lemma isLPRSSFeasible_le_wMax [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K)
    {q : J → ℝ} (hq : IsProbDist q) {x : J → K → ℝ} {mu : ℝ} (h : IsLPRSSFeasible M q x mu) :
    mu ≤ M.wMax := by
  obtain ⟨i₀⟩ := ‹Nonempty Ir›
  calc mu ≤ ∑ j : J, ∑ k : K, q j * M.w i₀ j k * x j k := h.1 i₀
    _ ≤ ∑ j : J, q j * M.wMax := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc ∑ k : K, q j * M.w i₀ j k * x j k
            ≤ ∑ k : K, (q j * M.wMax) * x j k := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (M.hw_le i₀ j k) (hq.nonneg j)) (h.2.2.2 j k)
          _ = (q j * M.wMax) * ∑ k : K, x j k := by rw [← Finset.mul_sum]
          _ ≤ (q j * M.wMax) * 1 := by
              gcongr
              · exact mul_nonneg (hq.nonneg j) M.hwMax.le
              · exact h.2.2.1 j
          _ = q j * M.wMax := mul_one _
    _ = M.wMax := by simp [← Finset.sum_mul, hq.sum_eq_one]

lemma lprssOptVal_bddAbove [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K)
    {q : J → ℝ} (hq : IsProbDist q) :
    BddAbove {mu : ℝ | ∃ x, IsLPRSSFeasible M q x mu} :=
  ⟨M.wMax, fun _ ⟨_, hx⟩ ↦ isLPRSSFeasible_le_wMax M hq hx⟩

lemma lprssOptVal_nonneg [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K)
    {q : J → ℝ} (hq : IsProbDist q) :
    0 ≤ lprssOptVal M q :=
  le_csSup (lprssOptVal_bddAbove M hq) ⟨_, zero_isLPRSSFeasible M q⟩

lemma le_lprssOptVal_of_isLPRSSFeasible [Nonempty Ir] (M : ReusableResourceModel Ir Ic J K)
    {q : J → ℝ} (hq : IsProbDist q) {x : J → K → ℝ} {mu : ℝ} (h : IsLPRSSFeasible M q x mu) :
    mu ≤ lprssOptVal M q :=
  le_csSup (lprssOptVal_bddAbove M hq) ⟨x, h⟩

/-- Concentration radius `\epsilon_x^{(r-1)} =
\sqrt{4 T \log(2 |\mathcal{I}| / \eta) / (t^{(r-1)} \gamma)}` used in Step 1,
where `|\mathcal{I}| = \mathrm{card}(\mathcal{I}_r) + \mathrm{card}(\mathcal{I}_c)`. -/
noncomputable def epsX [Nonempty Ic] (M : ReusableResourceModel Ir Ic J K)
    (S : StageSchedule M.T) (η : ℝ) (r : ℕ) : ℝ :=
  Real.sqrt (4 * (M.T : ℝ) *
    Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) / η) /
    ((S.prevLen r : ℝ) * gammaParam M))

theorem epsX_def [Nonempty Ic] (M : ReusableResourceModel Ir Ic J K)
    (S : StageSchedule M.T) (η : ℝ) (r : ℕ) :
    epsX M S η r =
      Real.sqrt (4 * (M.T : ℝ) *
        Real.log (2 * ((Fintype.card Ir + Fintype.card Ic : ℕ) : ℝ) / η) /
        ((S.prevLen r : ℝ) * gammaParam M)) := by rfl

lemma epsX_nonneg [Nonempty Ic] (M : ReusableResourceModel Ir Ic J K)
    (S : StageSchedule M.T) (η : ℝ) (r : ℕ) : 0 ≤ epsX M S η r :=
  Real.sqrt_nonneg _

/-- Conservative stage LP estimate `\lambda^{(r)} = \mu^{(r)*} / (1 + \epsilon_x^{(r-1)})`. -/
noncomputable def stageLambda [Nonempty Ic] (M : ReusableResourceModel Ir Ic J K)
    (S : StageSchedule M.T) (η : ℝ) (r : ℕ) (q : J → ℝ) : ℝ :=
  lprssOptVal M q / (1 + epsX M S η r)

theorem stageLambda_def [Nonempty Ic] (M : ReusableResourceModel Ir Ic J K)
    (S : StageSchedule M.T) (η : ℝ) (r : ℕ) (q : J → ℝ) :
    stageLambda M S η r q = lprssOptVal M q / (1 + epsX M S η r) := by rfl

lemma stageLambda_nonneg [Nonempty Ir] [Nonempty Ic] (M : ReusableResourceModel Ir Ic J K)
    (S : StageSchedule M.T) (η : ℝ) (r : ℕ) {q : J → ℝ} (hq : IsProbDist q) :
    0 ≤ stageLambda M S η r q :=
  div_nonneg (lprssOptVal_nonneg M hq) (by linarith [epsX_nonneg M S η r])

private noncomputable def ssMatrix [DecidableEq J]
    (M : ReusableResourceModel Ir Ic J K) (q : J → ℝ) :
    Matrix ((Ir ⊕ Ic) ⊕ J) ((J × K) ⊕ Unit) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | Sum.inl (Sum.inl i), Sum.inl (j, k) => q j * M.w i j k
    | Sum.inl (Sum.inl _), Sum.inr () => -1
    | Sum.inl (Sum.inr i), Sum.inl (j, k) => -(q j * M.a i j k * M.d i)
    | Sum.inl (Sum.inr _), Sum.inr () => 0
    | Sum.inr j, Sum.inl (j', _) => if j = j' then -1 else 0
    | Sum.inr _, Sum.inr () => 0

private def ssRhs (M : ReusableResourceModel Ir Ic J K) : (Ir ⊕ Ic) ⊕ J → ℝ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr i) => -M.c i
  | Sum.inr _ => -1

private def ssCost : (J × K) ⊕ Unit → ℝ
  | Sum.inl _ => 0
  | Sum.inr () => -1

private lemma isIneqPrimalFeasible_ss_iff [DecidableEq J]
    (M : ReusableResourceModel Ir Ic J K) (q : J → ℝ) (z : (J × K) ⊕ Unit → ℝ) :
    IsIneqPrimalFeasible (ssMatrix M q) (ssRhs M) z ↔
      IsLPRSSFeasible M q (fun j k ↦ z (Sum.inl (j, k))) (z (Sum.inr ())) ∧
        0 ≤ z (Sum.inr ()) := by
  classical
  rw [isIneqPrimalFeasible_iff]
  constructor
  · rintro ⟨hrow, hnonneg⟩
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j k ↦ hnonneg (Sum.inl (j, k))⟩,
      hnonneg (Sum.inr ())⟩
    · have h := hrow (Sum.inl (Sum.inl i))
      simp only [ssRhs, Matrix.mulVec, dotProduct, ssMatrix, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton] at h
      linarith
    · have h := hrow (Sum.inl (Sum.inr i))
      simp only [ssRhs, Matrix.mulVec, dotProduct, ssMatrix, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
        zero_mul, add_zero] at h
      have hsum : ∑ x : J, ∑ y : K, -(q x * M.a i x y * M.d i) * z (Sum.inl (x, y)) =
          -(∑ x : J, ∑ y : K, q x * M.a i x y * M.d i * z (Sum.inl (x, y))) := by
        simp only [neg_mul, Finset.sum_neg_distrib]
      linarith
    · have h := hrow (Sum.inr j)
      simp only [ssRhs, Matrix.mulVec, dotProduct, ssMatrix, Matrix.of_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
        zero_mul, add_zero] at h
      have hsum : ∑ x : J, ∑ y : K, (if j = x then (-1 : ℝ) else 0) * z (Sum.inl (x, y)) =
          -(∑ y : K, z (Sum.inl (j, y))) := by
        rw [Finset.sum_eq_single j]
        · simp [Finset.sum_neg_distrib]
        · intro x _ hxj; simp [Ne.symm hxj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      linarith
  · rintro ⟨hfeas, hlam0⟩
    refine ⟨?_, ?_⟩
    · rintro ((i | i) | j)
      · simp only [ssRhs, Matrix.mulVec, dotProduct, ssMatrix, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
        linarith [hfeas.1 i]
      · simp only [ssRhs, Matrix.mulVec, dotProduct, ssMatrix, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
          zero_mul, add_zero]
        have h := hfeas.2.1 i
        have hsum : ∑ x : J, ∑ y : K, -(q x * M.a i x y * M.d i) * z (Sum.inl (x, y)) =
            -(∑ x : J, ∑ y : K, q x * M.a i x y * M.d i * z (Sum.inl (x, y))) := by
          simp only [neg_mul, Finset.sum_neg_distrib]
        linarith
      · simp only [ssRhs, Matrix.mulVec, dotProduct, ssMatrix, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
          zero_mul, add_zero]
        have h := hfeas.2.2.1 j
        have hsum : ∑ x : J, ∑ y : K, (if j = x then (-1 : ℝ) else 0) * z (Sum.inl (x, y)) =
            -(∑ y : K, z (Sum.inl (j, y))) := by
          rw [Finset.sum_eq_single j]
          · simp [Finset.sum_neg_distrib]
          · intro x _ hxj; simp [Ne.symm hxj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        linarith
    · rintro (⟨j, k⟩ | ⟨⟩)
      · exact hfeas.2.2.2 j k
      · exact hlam0

private lemma exists_ss_dualFeasible [Nonempty Ir] [DecidableEq J]
    (M : ReusableResourceModel Ir Ic J K) {q : J → ℝ} (hq : IsProbDist q) :
    ∃ u, IsIneqDualFeasible (ssMatrix M q) ssCost u := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty Ir›
  let u₀ : (Ir ⊕ Ic) ⊕ J → ℝ := fun
    | Sum.inl (Sum.inl i) => if i = i₀ then 1 else 0
    | Sum.inl (Sum.inr _) => 0
    | Sum.inr j => q j * M.wMax
  refine ⟨u₀, isIneqDualFeasible_iff.mpr ⟨?_, ?_⟩⟩
  · rintro (⟨j, k⟩ | ⟨⟩)
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ssMatrix, Matrix.of_apply,
        ssCost, u₀, Fintype.sum_sum_type]
      have h1 : ∑ i : Ir, (q j * M.w i j k) * (if i = i₀ then (1 : ℝ) else 0) =
          q j * M.w i₀ j k := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      have h2 : ∑ x : J, (if x = j then (-1 : ℝ) else 0) * (q x * M.wMax) = -(q j * M.wMax) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [h1, h2]
      simp only [mul_zero, Finset.sum_const_zero]
      have hle : q j * M.w i₀ j k ≤ q j * M.wMax :=
        mul_le_mul_of_nonneg_left (M.hw_le i₀ j k) (hq.nonneg j)
      linarith
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ssMatrix, Matrix.of_apply,
        ssCost, u₀, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero]
      have h1 : ∑ i : Ir, (-1 : ℝ) * (if i = i₀ then (1 : ℝ) else 0) = -1 := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      linarith
  · rintro ((i | i) | j)
    · dsimp only [u₀]; split_ifs <;> norm_num
    · exact le_rfl
    · exact mul_nonneg (hq.nonneg j) M.hwMax.le

/-- Optimal primal attainment for `(LP-RSS)`: there exists `x` achieving `lprssOptVal M q`. -/
theorem exists_lprssOptimal [Nonempty Ir]
    (M : ReusableResourceModel Ir Ic J K) {q : J → ℝ} (hq : IsProbDist q) :
    ∃ x : J → K → ℝ, IsLPRSSFeasible M q x (lprssOptVal M q) := by
  classical
  have hP : ∃ z, IsIneqPrimalFeasible (ssMatrix M q) (ssRhs M) z :=
    ⟨0, (isIneqPrimalFeasible_ss_iff M q 0).mpr ⟨zero_isLPRSSFeasible M q, le_rfl⟩⟩
  obtain ⟨zStar, _, hzOpt, _, _⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP (exists_ss_dualFeasible M hq)
  obtain ⟨hzFeas, hzLam0⟩ :=
    (isIneqPrimalFeasible_ss_iff M q zStar).mp hzOpt.isIneqPrimalFeasible
  have hlam_eq : zStar (Sum.inr ()) = lprssOptVal M q := by
    refine le_antisymm (le_csSup (lprssOptVal_bddAbove M hq) ⟨_, hzFeas⟩) ?_
    refine csSup_le ⟨0, _, zero_isLPRSSFeasible M q⟩ fun mu ⟨x, hx⟩ ↦ ?_
    by_cases hmu0 : mu ≤ 0
    · exact hmu0.trans hzLam0
    · push Not at hmu0
      let z' : (J × K) ⊕ Unit → ℝ := fun
        | Sum.inl (j, k) => x j k
        | Sum.inr () => mu
      have hcost := hzOpt.le_dotProduct
        ((isIneqPrimalFeasible_ss_iff M q z').mpr ⟨hx, hmu0.le⟩)
      simp only [dotProduct, ssCost, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
        zero_add, Finset.univ_unique, Finset.sum_singleton, neg_mul, one_mul, z'] at hcost
      linarith
  refine ⟨fun j k ↦ zStar (Sum.inl (j, k)), ?_⟩
  rwa [← hlam_eq]

/-- Strong LP duality for `(LP-SS)` / `(LP-RSS)`: produces an optimal normalized dual solution
`(α*, β*, ρ*)` with `∑ ρ* = 1`, `β*_j ≤ wMax`, `∑ w_{ijk} ρ*_i ≤ β*_j + ∑ a_{ijk} d_i α*_i`
for all `j, k`, and `∑ q_j β*_j + ∑ c_i α*_i = lprssOptVal M q`. -/
theorem exists_ss_dualOptimal [Nonempty Ir]
    (M : ReusableResourceModel Ir Ic J K) {q : J → ℝ} (hq : IsProbDist q) :
    ∃ (α : Ic → ℝ) (β : J → ℝ) (ρ : Ir → ℝ),
      (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧ (∀ i, 0 ≤ ρ i) ∧
      (∑ i, ρ i = 1) ∧
      (∀ j, β j ≤ M.wMax) ∧
      (∀ j k, ∑ i : Ir, M.w i j k * ρ i ≤
        β j + ∑ i : Ic, M.a i j k * M.d i * α i) ∧
      (∑ j : J, q j * β j + ∑ i : Ic, M.c i * α i = lprssOptVal M q) := by
  classical
  have hP : ∃ z, IsIneqPrimalFeasible (ssMatrix M q) (ssRhs M) z :=
    ⟨0, (isIneqPrimalFeasible_ss_iff M q 0).mpr ⟨zero_isLPRSSFeasible M q, le_rfl⟩⟩
  obtain ⟨zStar, uStar, hzOpt, huOpt, hstrong⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP (exists_ss_dualFeasible M hq)
  let ρ0 : Ir → ℝ := fun i ↦ uStar (Sum.inl (Sum.inl i))
  let α : Ic → ℝ := fun i ↦ uStar (Sum.inl (Sum.inr i))
  let β0 : J → ℝ := fun j ↦ uStar (Sum.inr j)
  have hu_feas := huOpt.isIneqDualFeasible
  have hρ0_nonneg : ∀ i, 0 ≤ ρ0 i := fun i ↦ hu_feas.nonneg (Sum.inl (Sum.inl i))
  have hα_nonneg : ∀ i, 0 ≤ α i := fun i ↦ hu_feas.nonneg (Sum.inl (Sum.inr i))
  have hβ0_nonneg : ∀ j, 0 ≤ β0 j := fun j ↦ hu_feas.nonneg (Sum.inr j)
  have hρ0_sum : 1 ≤ ∑ i : Ir, ρ0 i := by
    have h := hu_feas.le (Sum.inr ())
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ssMatrix, Matrix.of_apply,
      ssCost, Fintype.sum_sum_type, neg_mul, one_mul, zero_mul, Finset.sum_const_zero,
      add_zero] at h
    have hneg : ∑ x : Ir, -uStar (Sum.inl (Sum.inl x)) = -(∑ i : Ir, ρ0 i) := by
      simp only [Finset.sum_neg_distrib, ρ0]
    linarith
  have hS_pos : 0 < ∑ i : Ir, ρ0 i := lt_of_lt_of_le zero_lt_one hρ0_sum
  let ρ : Ir → ℝ := fun i ↦ ρ0 i / ∑ r : Ir, ρ0 r
  have hρ_sum : ∑ i : Ir, ρ i = 1 := by
    simp only [ρ, ← Finset.sum_div, div_self hS_pos.ne']
  have hρ_nonneg : ∀ i, 0 ≤ ρ i := fun i ↦ div_nonneg (hρ0_nonneg i) hS_pos.le
  have hrow0 : ∀ j k, ∑ i : Ir, q j * M.w i j k * ρ i ≤
      β0 j + ∑ i : Ic, q j * M.a i j k * M.d i * α i := by
    intro j k
    have h := hu_feas.le (Sum.inl (j, k))
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ssMatrix, Matrix.of_apply,
      ssCost, Fintype.sum_sum_type] at h
    have hβsum : ∑ x : J, (if x = j then (-1 : ℝ) else 0) * β0 x = -β0 j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    change ∑ i : Ir, q j * M.w i j k * ρ0 i +
        ∑ i : Ic, -(q j * M.a i j k * M.d i) * α i +
        ∑ x : J, (if x = j then (-1 : ℝ) else 0) * β0 x ≤ 0 at h
    rw [hβsum] at h
    have hle0 : ∑ i : Ir, q j * M.w i j k * ρ0 i ≤
        β0 j + ∑ i : Ic, q j * M.a i j k * M.d i * α i := by
      have hneg : ∑ i : Ic, -(q j * M.a i j k * M.d i) * α i =
          -(∑ i : Ic, q j * M.a i j k * M.d i * α i) := by
        simp only [neg_mul, Finset.sum_neg_distrib]
      linarith
    calc ∑ i : Ir, q j * M.w i j k * ρ i
        = (∑ i : Ir, q j * M.w i j k * ρ0 i) / ∑ r : Ir, ρ0 r := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [ρ]; ring
      _ ≤ ∑ i : Ir, q j * M.w i j k * ρ0 i :=
          div_le_self (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (mul_nonneg (hq.nonneg j) (M.hw_nonneg i j k)) (hρ0_nonneg i)) hρ0_sum
      _ ≤ β0 j + ∑ i : Ic, q j * M.a i j k * M.d i * α i := hle0
  have hobj0 : ∑ j : J, β0 j + ∑ i : Ic, M.c i * α i = lprssOptVal M q := by
    obtain ⟨hzFeas, hzLam0⟩ :=
      (isIneqPrimalFeasible_ss_iff M q zStar).mp hzOpt.isIneqPrimalFeasible
    have h1 : -(ssCost ⬝ᵥ zStar) = lprssOptVal M q := by
      rw [lprssOptVal_def]
      simp only [dotProduct, ssCost, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
        zero_add, Finset.univ_unique, Finset.sum_singleton, neg_mul, one_mul, neg_neg]
      refine le_antisymm (le_csSup (lprssOptVal_bddAbove M hq) ⟨_, hzFeas⟩) ?_
      refine csSup_le ⟨0, _, zero_isLPRSSFeasible M q⟩ fun mu ⟨x, hx⟩ ↦ ?_
      by_cases hmu0 : mu ≤ 0
      · exact hmu0.trans hzLam0
      · push Not at hmu0
        let z' : (J × K) ⊕ Unit → ℝ := fun | Sum.inl (j, k) => x j k | Sum.inr () => mu
        have hc := hzOpt.le_dotProduct
          ((isIneqPrimalFeasible_ss_iff M q z').mpr ⟨hx, hmu0.le⟩)
        simp only [dotProduct, ssCost, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
          zero_add, Finset.univ_unique, Finset.sum_singleton, neg_mul, one_mul, z'] at hc
        linarith
    rw [← h1, hstrong]
    simp only [dotProduct, ssRhs, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero,
      zero_add, neg_mul, one_mul, Finset.sum_neg_distrib, α, β0]
    ring
  let β : J → ℝ := fun j ↦ if q j = 0 then M.wMax else min M.wMax (β0 j / q j)
  have hβ_nonneg : ∀ j, 0 ≤ β j := fun j ↦ by
    dsimp only [β]
    split_ifs with hqj
    · exact M.hwMax.le
    · exact le_min M.hwMax.le (div_nonneg (hβ0_nonneg j) (hq.nonneg j))
  have hβ_le_wMax : ∀ j, β j ≤ M.wMax := fun j ↦ by
    dsimp only [β]
    split_ifs with hqj
    · exact le_rfl
    · exact min_le_left _ _
  have hqβ_le : ∀ j, q j * β j ≤ β0 j := fun j ↦ by
    dsimp only [β]
    split_ifs with hqj
    · simp [hqj, hβ0_nonneg j]
    · have hqj_pos : 0 < q j := lt_of_le_of_ne (hq.nonneg j) (Ne.symm hqj)
      calc q j * min M.wMax (β0 j / q j)
          ≤ q j * (β0 j / q j) := mul_le_mul_of_nonneg_left (min_le_right _ _) hqj_pos.le
        _ = β0 j := mul_div_cancel₀ _ hqj
  have hrow_unscaled : ∀ j k, ∑ i : Ir, M.w i j k * ρ i ≤
      β j + ∑ i : Ic, M.a i j k * M.d i * α i := by
    intro j k
    have hα_term : 0 ≤ ∑ i : Ic, M.a i j k * M.d i * α i :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (M.ha_nonneg i j k) (M.hd_pos i).le) (hα_nonneg i)
    have hw_bound : ∑ i : Ir, M.w i j k * ρ i ≤ M.wMax := by
      calc ∑ i : Ir, M.w i j k * ρ i
          ≤ ∑ i : Ir, M.wMax * ρ i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (M.hw_le i j k) (hρ_nonneg i)
        _ = M.wMax * ∑ i : Ir, ρ i := by rw [← Finset.mul_sum]
        _ = M.wMax := by rw [hρ_sum, mul_one]
    dsimp only [β]
    split_ifs with hqj
    · linarith
    · have hqj_pos : 0 < q j := lt_of_le_of_ne (hq.nonneg j) (Ne.symm hqj)
      by_cases hcap : M.wMax ≤ β0 j / q j
      · rw [min_eq_left hcap]
        linarith
      · push Not at hcap
        rw [min_eq_right hcap.le]
        have hscaled := hrow0 j k
        have h1 : q j * (∑ i : Ir, M.w i j k * ρ i) = ∑ i : Ir, q j * M.w i j k * ρ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have h2 : q j * (β0 j / q j + ∑ i : Ic, M.a i j k * M.d i * α i) =
            β0 j + ∑ i : Ic, q j * M.a i j k * M.d i * α i := by
          rw [mul_add, mul_div_cancel₀ _ hqj, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        exact le_of_mul_le_mul_left (by rw [h1, h2]; exact hscaled) hqj_pos
  have hrow : ∀ j k, ∑ i : Ir, q j * M.w i j k * ρ i ≤
      q j * β j + ∑ i : Ic, q j * M.a i j k * M.d i * α i := by
    intro j k
    have h := mul_le_mul_of_nonneg_left (hrow_unscaled j k) (hq.nonneg j)
    have h1 : q j * ∑ i : Ir, M.w i j k * ρ i = ∑ i : Ir, q j * M.w i j k * ρ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : q j * (β j + ∑ i : Ic, M.a i j k * M.d i * α i) =
        q j * β j + ∑ i : Ic, q j * M.a i j k * M.d i * α i := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rwa [h1, h2] at h
  have hdual_ge : lprssOptVal M q ≤ ∑ j : J, q j * β j + ∑ i : Ic, M.c i * α i := by
    rw [lprssOptVal_def]
    refine csSup_le ⟨0, _, zero_isLPRSSFeasible M q⟩ fun mu ⟨x, hx⟩ ↦ ?_
    calc mu = mu * ∑ i : Ir, ρ i := by rw [hρ_sum, mul_one]
      _ = ∑ i : Ir, ρ i * mu := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i : Ir, ρ i * ∑ j : J, ∑ k : K, q j * M.w i j k * x j k := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx.1 i) (hρ_nonneg i)
      _ = ∑ j : J, ∑ k : K, (∑ i : Ir, q j * M.w i j k * ρ i) * x j k := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ j : J, ∑ k : K, (q j * β j + ∑ i : Ic, q j * M.a i j k * M.d i * α i) * x j k := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (hrow j k) (hx.2.2.2 j k)
      _ = ∑ j : J, β j * (q j * ∑ k : K, x j k) +
            ∑ i : Ic, α i * ∑ j : J, ∑ k : K, q j * M.a i j k * M.d i * x j k := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          · simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            have hswap1 :
                ∑ y : K, ∑ x_1 : J, ∑ i : Ic, q x_1 * M.a i x_1 y * M.d i * α i * x x_1 y =
                ∑ y : K, ∑ i : Ic, ∑ x_1 : J, q x_1 * M.a i x_1 y * M.d i * α i * x x_1 y :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            have hswap2 :
                ∑ y : K, ∑ i : Ic, ∑ x_1 : J, q x_1 * M.a i x_1 y * M.d i * α i * x x_1 y =
                ∑ i : Ic, ∑ y : K, ∑ x_1 : J, q x_1 * M.a i x_1 y * M.d i * α i * x x_1 y :=
              Finset.sum_comm
            have hswap3 :
                ∑ i : Ic, ∑ y : K, ∑ x_1 : J, q x_1 * M.a i x_1 y * M.d i * α i * x x_1 y =
                ∑ i : Ic, ∑ x_1 : J, ∑ y : K, q x_1 * M.a i x_1 y * M.d i * α i * x x_1 y :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            rw [hswap1, hswap2, hswap3]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ j : J, β j * (q j * 1) + ∑ i : Ic, α i * M.c i := by
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hx.2.2.1 j) (hq.nonneg j)) (hβ_nonneg j)
          · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx.2.1 i) (hα_nonneg i)
      _ = ∑ j : J, q j * β j + ∑ i : Ic, M.c i * α i := by
          congr 1
          · refine Finset.sum_congr rfl fun _ _ ↦ by ring
          · refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdual_le : ∑ j : J, q j * β j + ∑ i : Ic, M.c i * α i ≤ lprssOptVal M q := by
    calc ∑ j : J, q j * β j + ∑ i : Ic, M.c i * α i
        ≤ ∑ j : J, β0 j + ∑ i : Ic, M.c i * α i :=
          add_le_add (Finset.sum_le_sum fun j _ ↦ hqβ_le j) le_rfl
      _ = lprssOptVal M q := hobj0
  exact ⟨α, β, ρ, hα_nonneg, hβ_nonneg, hρ_nonneg, hρ_sum, hβ_le_wMax, hrow_unscaled,
    le_antisymm hdual_le hdual_ge⟩

end StageScheduleAndSAA

end Papers.arxiv_2308_00281
