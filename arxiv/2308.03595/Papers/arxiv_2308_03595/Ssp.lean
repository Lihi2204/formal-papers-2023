module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Rafael C. S.
   Schouery, "Solving Cutting Stock Problems via an Extended Ryan-Foster Branching Scheme and
   Fast Column Generation", arXiv:2308.03595, https://arxiv.org/abs/2308.03595. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03595.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Application: Skiving Stock Problem (SSP)
Section 8.1 (`article.tex:535-548`) of `arXiv:2308.03595` under standard Lean axioms.

## Main declarations
- `SspInstance`, `IsValidSspPattern`, `IsBoundedSspPattern`, `IsSpfIntFeasible`,
  `IsSpfBoundedIntFeasible`.
- `ssp_solution_trim_to_bounded` (`W_max = 2 * (W - 1)` reduction),
  `spf_le_volume_bound`, `spf_le_volume_floor_bound` (`⌊∑ f_i w_i / W⌋` dual volume bound).
- `peetersDegraevePack`, `peetersDegraevePack_valid`,
  `peetersDegraevePack_isSpfBoundedIntFeasible` (Peeters-Degraeve 2006 greedy heuristic).
-/

public section
namespace Papers.arxiv_2308_03595

/-! ### Skiving Stock Problem (`article.tex:535-548`) -/
section SSP

/-- Skiving Stock Problem instance: capacity `W > 0`, sizes `0 < w_i < W`, frequencies `f_i > 0`. -/
@[ext] structure SspInstance (ι : Type*) where
  /-- Target roll size `W > 0`. -/ capacity : ℕ
  /-- Item sizes `w_i`. -/ size : ι → ℕ
  /-- Available item frequencies `f_i`. -/ freq : ι → ℕ
  /-- Positivity of `W`. -/ cap_pos : 0 < capacity
  /-- Positivity of `w_i`. -/ size_pos : ∀ i, 0 < size i
  /-- Strict bound `w_i < W`. -/ size_lt : ∀ i, size i < capacity
  /-- Positivity of `f_i`. -/ freq_pos : ∀ i, 0 < freq i

variable {ι : Type*}

/-- Total size `∑ i, P.count i * inst.size i` of an SSP pattern `P`. -/
def sspPatternWeight [Fintype ι] (inst : SspInstance ι) (P : CspPattern ι) : ℕ :=
  ∑ i : ι, P.count i * inst.size i
@[simp] lemma sspPatternWeight_apply [Fintype ι] (inst : SspInstance ι) (P : CspPattern ι) :
    sspPatternWeight inst P = ∑ i : ι, P.count i * inst.size i := by rfl
/-- Total item volume `∑ i, f_i * w_i` of an SSP instance. -/
def sspTotalSize [Fintype ι] (inst : SspInstance ι) : ℕ := ∑ i : ι, inst.freq i * inst.size i
/-- Valid SSP pattern: total size at least `W` and multiplicities bounded by `f_i`. -/
def IsValidSspPattern [Fintype ι] (inst : SspInstance ι) (P : CspPattern ι) : Prop :=
  inst.capacity ≤ sspPatternWeight inst P ∧ ∀ i, P.count i ≤ inst.freq i
@[simp] lemma isValidSspPattern_iff [Fintype ι] {inst : SspInstance ι} {P : CspPattern ι} :
    IsValidSspPattern inst P ↔
      inst.capacity ≤ sspPatternWeight inst P ∧ ∀ i, P.count i ≤ inst.freq i := Iff.rfl
/-- Bounded SSP pattern: valid and with weight at most `W_max = 2 * (W - 1)`. -/
def IsBoundedSspPattern [Fintype ι] (inst : SspInstance ι) (P : CspPattern ι) : Prop :=
  IsValidSspPattern inst P ∧ sspPatternWeight inst P ≤ 2 * (inst.capacity - 1)
@[simp] lemma isBoundedSspPattern_iff [Fintype ι] {inst : SspInstance ι} {P : CspPattern ι} :
    IsBoundedSspPattern inst P ↔
      IsValidSspPattern inst P ∧ sspPatternWeight inst P ≤ 2 * (inst.capacity - 1) := Iff.rfl
/-- Subtype of valid SSP patterns. -/
@[expose] def ValidSspPattern [Fintype ι] (inst : SspInstance ι) : Type _ :=
  {P : CspPattern ι // IsValidSspPattern inst P}
/-- Subtype of bounded SSP patterns (`W ≤ weight ≤ 2 * (W - 1)`). -/
@[expose] def BoundedSspPattern [Fintype ι] (inst : SspInstance ι) : Type _ :=
  {P : CspPattern ι // IsBoundedSspPattern inst P}
@[ext] theorem ValidSspPattern.ext [Fintype ι] {inst : SspInstance ι}
    {P Q : ValidSspPattern inst} (h : P.1 = Q.1) : P = Q := Subtype.ext h
@[ext] theorem BoundedSspPattern.ext [Fintype ι] {inst : SspInstance ι}
    {P Q : BoundedSspPattern inst} (h : P.1 = Q.1) : P = Q := Subtype.ext h
noncomputable scoped instance instFiniteValidSspPattern [Fintype ι] (inst : SspInstance ι) :
    Finite (ValidSspPattern inst) :=
  Finite.of_injective (fun P i ↦ (⟨P.1.count i, Nat.lt_succ_of_le (P.2.2 i)⟩ : Fin _))
    fun _ _ h ↦ ValidSspPattern.ext (CspPattern.ext (funext fun i ↦
      congrArg Fin.val (congr_fun h i)))
/-- Scoped `Fintype` instance on `ValidSspPattern inst`. -/
noncomputable scoped instance instFintypeValidSspPattern [Fintype ι] (inst : SspInstance ι) :
    Fintype (ValidSspPattern inst) := Fintype.ofFinite _
noncomputable scoped instance instFiniteBoundedSspPattern [Fintype ι] (inst : SspInstance ι) :
    Finite (BoundedSspPattern inst) :=
  Finite.of_injective (fun P i ↦ (⟨P.1.count i, Nat.lt_succ_of_le (P.2.1.2 i)⟩ : Fin _))
    fun _ _ h ↦ BoundedSspPattern.ext (CspPattern.ext (funext fun i ↦
      congrArg Fin.val (congr_fun h i)))
/-- Scoped `Fintype` instance on `BoundedSspPattern inst`. -/
noncomputable scoped instance instFintypeBoundedSspPattern [Fintype ι] (inst : SspInstance ι) :
    Fintype (BoundedSspPattern inst) := Fintype.ofFinite _
/-- SPF integer packing feasibility: item usage `∑ a_i^P x_P ≤ f_i`. -/
def IsSpfIntFeasible [Fintype ι] (inst : SspInstance ι) (x : ValidSspPattern inst → ℕ) : Prop :=
  ∀ i, ∑ P : ValidSspPattern inst, P.1.count i * x P ≤ inst.freq i
/-- Objective value `∑ P, x_P` of an SPF integer solution. -/
noncomputable def spfObj [Fintype ι] {inst : SspInstance ι} (x : ValidSspPattern inst → ℕ) : ℕ :=
  ∑ P : ValidSspPattern inst, x P
/-- Bounded-pattern SPF integer feasibility using only patterns in `[W, 2 * (W - 1)]`. -/
def IsSpfBoundedIntFeasible [Fintype ι] (inst : SspInstance ι)
    (y : BoundedSspPattern inst → ℕ) : Prop :=
  ∀ i, ∑ P : BoundedSspPattern inst, P.1.count i * y P ≤ inst.freq i
/-- Objective value `∑ P, y_P` of a bounded-pattern SPF solution. -/
noncomputable def spfBoundedObj [Fintype ι] {inst : SspInstance ι}
    (y : BoundedSspPattern inst → ℕ) : ℕ := ∑ P : BoundedSspPattern inst, y P

/-- Single-item removal step for SSP (`W_max = 2 * (W - 1)`). -/
theorem ssp_trim_step [Fintype ι] {inst : SspInstance ι} {P : CspPattern ι}
    (hP : IsValidSspPattern inst P) (hgt : 2 * (inst.capacity - 1) < sspPatternWeight inst P) :
    ∃ Q : CspPattern ι, IsValidSspPattern inst Q ∧ (∀ i, Q.count i ≤ P.count i) ∧
      sspPatternWeight inst Q < sspPatternWeight inst P := by
  classical
  have hpos : 0 < ∑ i : ι, P.count i * inst.size i := by
    have := inst.cap_pos; rw [sspPatternWeight_apply] at hgt; omega
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hc0 : 0 < P.count i₀ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi₀
  let Q : CspPattern ι := ⟨fun i ↦ if i = i₀ then P.count i₀ - 1 else P.count i⟩
  have hle : ∀ i, Q.count i ≤ P.count i := fun i ↦ by dsimp [Q]; by_cases h : i = i₀ <;> simp [h]
  have hwQ : sspPatternWeight inst Q + inst.size i₀ = sspPatternWeight inst P := by
    rw [sspPatternWeight_apply, sspPatternWeight_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ (fun i ↦ P.count i * inst.size i) (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, Q.count i * inst.size i =
        ∑ i ∈ Finset.univ.erase i₀, P.count i * inst.size i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Q, (Finset.mem_erase.mp hi).1]
    rw [hrest]; simp only [Q, ↓reduceIte]
    cases h : P.count i₀ with | zero => omega | succ k => simp [Nat.succ_mul]; omega
  have := inst.size_lt i₀; have := inst.size_pos i₀; have := hP.1
  exact ⟨Q, ⟨by omega, fun i ↦ (hle i).trans (hP.2 i)⟩, hle, by omega⟩

/-- Every valid SSP pattern trims to a bounded SSP pattern (`W ≤ weight ≤ 2 * (W - 1)`). -/
theorem ssp_exists_bounded_le [Fintype ι] {inst : SspInstance ι}
    {P : CspPattern ι} (hP : IsValidSspPattern inst P) :
    ∃ Q : CspPattern ι, IsBoundedSspPattern inst Q ∧ ∀ i, Q.count i ≤ P.count i := by
  induction hw : sspPatternWeight inst P using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases hbd : sspPatternWeight inst P ≤ 2 * (inst.capacity - 1)
    · exact ⟨P, ⟨hP, hbd⟩, fun _ ↦ le_rfl⟩
    · obtain ⟨Q, hQ, hle, hlt⟩ := ssp_trim_step hP (lt_of_not_ge hbd)
      obtain ⟨R, hR, hRle⟩ := ih (sspPatternWeight inst Q) (hw ▸ hlt) hQ rfl
      exact ⟨R, hR, fun i ↦ (hRle i).trans (hle i)⟩

/-- **SSP Upper Occupancy Bound (`W_max = 2 * (W - 1)`, `article.tex:536`)**: every valid SPF
solution trims to patterns with weight in `[W, 2 * (W - 1)]` without reducing bin count. -/
theorem ssp_solution_trim_to_bounded [Fintype ι] {inst : SspInstance ι}
    {x : ValidSspPattern inst → ℕ} (hx : IsSpfIntFeasible inst x) :
    ∃ y : BoundedSspPattern inst → ℕ, IsSpfBoundedIntFeasible inst y ∧
      spfBoundedObj y = spfObj x := by
  classical
  have htr : ∀ P : ValidSspPattern inst,
      ∃ Q : BoundedSspPattern inst, ∀ i, Q.1.count i ≤ P.1.count i := fun P ↦
    let ⟨Q, hQ, hle⟩ := ssp_exists_bounded_le P.2; ⟨⟨Q, hQ⟩, hle⟩
  choose trim htrim_le using htr
  let y : BoundedSspPattern inst → ℕ := fun Q ↦ ∑ P ∈ Finset.univ.filter (trim · = Q), x P
  refine ⟨y, fun i ↦ ?_, Finset.sum_fiberwise Finset.univ trim x⟩
  have hswap : ∀ Q : BoundedSspPattern inst,
      (∑ P ∈ Finset.univ.filter (trim · = Q), Q.1.count i * x P) =
        ∑ P ∈ Finset.univ.filter (trim · = Q), (trim P).1.count i * x P :=
    fun Q ↦ Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
  have hsum : ∑ Q : BoundedSspPattern inst, Q.1.count i * y Q =
      ∑ P : ValidSspPattern inst, (trim P).1.count i * x P := by
    simp_rw [y, Finset.mul_sum, hswap]
    exact Finset.sum_fiberwise Finset.univ trim (fun P ↦ (trim P).1.count i * x P)
  exact hsum ▸ (Finset.sum_le_sum fun P _ ↦ Nat.mul_le_mul_right (x P) (htrim_le P i)).trans (hx i)

/-- Dual volume upper bound for SSP in `ℕ`: `z_SPF ≤ ⌊(∑ f_i w_i) / W⌋`. -/
theorem spf_le_volume_bound [Fintype ι] {inst : SspInstance ι}
    {x : ValidSspPattern inst → ℕ} (hx : IsSpfIntFeasible inst x) :
    spfObj x ≤ sspTotalSize inst / inst.capacity := by
  refine (Nat.le_div_iff_mul_le inst.cap_pos).mpr ?_
  calc spfObj x * inst.capacity
      = ∑ P : ValidSspPattern inst, inst.capacity * x P := by
        rw [spfObj, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ∑ P : ValidSspPattern inst, sspPatternWeight inst P.1 * x P :=
        Finset.sum_le_sum fun P _ ↦ Nat.mul_le_mul_right (x P) P.2.1
    _ = ∑ i : ι, (∑ P : ValidSspPattern inst, P.1.count i * x P) * inst.size i := by
        simp_rw [sspPatternWeight_apply, Finset.sum_mul, mul_right_comm _ (inst.size _) _]
        rw [Finset.sum_comm]
    _ ≤ sspTotalSize inst := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hx i)

/-- Dual volume upper bound for SSP over `ℝ`: `(z_SPF : ℤ) ≤ ⌊(∑ f_i w_i) / W⌋`. -/
theorem spf_le_volume_floor_bound [Fintype ι] {inst : SspInstance ι}
    {x : ValidSspPattern inst → ℕ} (hx : IsSpfIntFeasible inst x) : (spfObj x : ℤ) ≤
      ⌊(∑ i : ι, (inst.freq i : ℝ) * (inst.size i : ℝ)) / (inst.capacity : ℝ)⌋ := by
  refine Int.le_floor.mpr ((le_div_iff₀ (Nat.cast_pos.mpr inst.cap_pos)).mpr ?_)
  simpa [sspTotalSize] using (Nat.cast_le (α := ℝ)).mpr
    ((Nat.le_div_iff_mul_le inst.cap_pos).mp (spf_le_volume_bound hx))

private def pickOptSub {α : Type*} (score : α → ℕ) (cmp : ℕ → ℕ → Bool) :
    (xs : List α) → Option {a : α // a ∈ xs}
  | [] => none | a :: as => some (as.attach.foldl (fun acc y ↦
    if cmp (score y.1) (score acc.1) then ⟨y.1, List.mem_cons_of_mem a y.2⟩ else acc)
    ⟨a, List.mem_cons_self⟩)
private lemma pickOptSub_eq_none {α : Type*} (score : α → ℕ) (cmp : ℕ → ℕ → Bool) :
    ∀ {xs : List α}, pickOptSub score cmp xs = none → xs = []
  | [], _ => rfl | _ :: _, h => by simp [pickOptSub] at h
private def pdAdd [DecidableEq ι] (cur : CspPattern ι) (i : ι) : CspPattern ι :=
  ⟨fun j ↦ cur.count j + if j = i then 1 else 0⟩
private def pdDec [DecidableEq ι] (rem : ι → ℕ) (i : ι) : ι → ℕ :=
  fun j ↦ if j = i then rem j - 1 else rem j
private lemma pdDec_sum_lt [Fintype ι] [DecidableEq ι] (rem : ι → ℕ) {i : ι} (hi : 0 < rem i) :
    ∑ j : ι, pdDec rem i j < ∑ j : ι, rem j :=
  Finset.sum_lt_sum (fun j _ ↦ by dsimp [pdDec]; split_ifs <;> omega)
    ⟨i, Finset.mem_univ i, by simp only [pdDec, ↓reduceIte]; omega⟩

private noncomputable def peetersDegraeveAux [Fintype ι] [DecidableEq ι]
    (inst : SspInstance ι) (rem : ι → ℕ) (cur : CspPattern ι) : List (CspPattern ι) :=
  let items := (Finset.univ : Finset ι).toList
  let cands := items.filter fun i ↦
    decide (0 < rem i ∧ inst.capacity ≤ sspPatternWeight inst cur + inst.size i)
  match pickOptSub inst.size (· < ·) cands with
  | some ⟨i, _⟩ => pdAdd cur i :: peetersDegraeveAux inst (pdDec rem i) ⟨fun _ ↦ 0⟩
  | none => match pickOptSub inst.size (· > ·) (items.filter fun i ↦ decide (0 < rem i)) with
    | some ⟨i, _⟩ => peetersDegraeveAux inst (pdDec rem i) (pdAdd cur i) | none => []
termination_by ∑ i : ι, rem i
decreasing_by
  all_goals rename_i hi; have hi' := (List.mem_filter.mp hi).2
  all_goals simp only [decide_eq_true_eq] at hi'
  all_goals first | exact pdDec_sum_lt rem hi'.1 | exact pdDec_sum_lt rem hi'

private lemma peetersDegraeveAux_spec [Fintype ι] [DecidableEq ι] (inst : SspInstance ι) :
    ∀ n (rem : ι → ℕ) (cur : CspPattern ι), ∑ i : ι, rem i = n →
      sspPatternWeight inst cur < inst.capacity → (∀ j, cur.count j + rem j ≤ inst.freq j) →
      (∀ P ∈ peetersDegraeveAux inst rem cur, IsBoundedSspPattern inst P) ∧
        (∀ j, ((peetersDegraeveAux inst rem cur).map (·.count j)).sum ≤ cur.count j + rem j) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro rem cur hn hcur hfreq; rw [peetersDegraeveAux]
    let items := (Finset.univ : Finset ι).toList
    let cands := items.filter fun i ↦
      decide (0 < rem i ∧ inst.capacity ≤ sspPatternWeight inst cur + inst.size i)
    have hpd_w : ∀ i, sspPatternWeight inst (pdAdd cur i) =
        sspPatternWeight inst cur + inst.size i := fun i ↦ by
      simp [sspPatternWeight_apply, pdAdd, add_mul, Finset.sum_add_distrib]
    have hpd_f : ∀ i, 0 < rem i → ∀ j, (pdAdd cur i).count j + pdDec rem i j ≤ inst.freq j :=
      fun i hip j ↦ by
        have := hfreq j; dsimp only [pdAdd, pdDec]
        by_cases hj : j = i
        · subst hj; simp only [↓reduceIte]; omega
        · simp only [hj, ↓reduceIte]; omega
    rcases hc : pickOptSub inst.size (· < ·) cands with _ | ⟨i, hi⟩
    · rcases hr : pickOptSub inst.size (· > ·) (items.filter fun i ↦ decide (0 < rem i))
          with _ | ⟨i, hi⟩
      · simp
      · have him := List.mem_filter.mp hi; have hip : 0 < rem i := by simpa using him.2
        have hlt_c : sspPatternWeight inst (pdAdd cur i) < inst.capacity := by
          rw [hpd_w]; by_contra hge
          have hmem : i ∈ cands := List.mem_filter.mpr
            ⟨him.1, by simpa [hip, sspPatternWeight_apply] using not_lt.mp hge⟩
          rw [pickOptSub_eq_none _ _ hc] at hmem; simp at hmem
        have hrec := ih _ (hn ▸ pdDec_sum_lt rem hip) _ _ rfl hlt_c (hpd_f i hip)
        refine ⟨hrec.1, fun j ↦ (hrec.2 j).trans ?_⟩
        dsimp only [pdAdd, pdDec]; by_cases hj : j = i
        · subst hj; simp only [↓reduceIte]; omega
        · simp only [hj, ↓reduceIte]; omega
    · have hi' : 0 < rem i ∧ inst.capacity ≤ sspPatternWeight inst cur + inst.size i := by
        simpa using (List.mem_filter.mp hi).2
      have hbd : IsBoundedSspPattern inst (pdAdd cur i) := by
        have := inst.size_lt i; have := hpd_w i
        exact ⟨⟨by omega, fun j ↦ (Nat.le_add_right _ _).trans (hpd_f i hi'.1 j)⟩, by omega⟩
      have hrec := ih _ (hn ▸ pdDec_sum_lt rem hi'.1) (pdDec rem i) ⟨fun _ ↦ 0⟩ rfl
        (by simpa [sspPatternWeight_apply] using inst.cap_pos)
        fun j ↦ by have := hfreq j; dsimp [pdDec]; split_ifs <;> omega
      refine ⟨fun P hP ↦ (List.mem_cons.mp hP).elim (· ▸ hbd) (hrec.1 P), fun j ↦ ?_⟩
      have hrc := hrec.2 j; simp only [List.map_cons, List.sum_cons]
      dsimp only [pdAdd, pdDec] at hrc ⊢; have hip := hi'.1; by_cases hj : j = i
      · subst hj; simp only [↓reduceIte] at hrc ⊢; omega
      · simp only [hj, ↓reduceIte] at hrc ⊢; omega

/-- Peeters-Degraeve (2006) greedy SSP heuristic (`article.tex:541`). -/
noncomputable def peetersDegraevePack [Fintype ι] [DecidableEq ι]
    (inst : SspInstance ι) : List (CspPattern ι) := peetersDegraeveAux inst inst.freq ⟨fun _ ↦ 0⟩

/-- **Peeters-Degraeve Greedy Packing Validity (`article.tex:541`)**: every pattern generated lies
in `[W, 2 * (W - 1)]` and total item consumption respects `inst.freq`. -/
theorem peetersDegraevePack_valid [Fintype ι] [DecidableEq ι] (inst : SspInstance ι) :
    (∀ P ∈ peetersDegraevePack inst, IsBoundedSspPattern inst P) ∧
      (∀ j, ((peetersDegraevePack inst).map (·.count j)).sum ≤ inst.freq j) := by
  simpa [peetersDegraevePack] using peetersDegraeveAux_spec inst _ inst.freq ⟨fun _ ↦ 0⟩ rfl
    (by simpa [sspPatternWeight_apply] using inst.cap_pos) (fun j ↦ by simp)

private lemma sum_count_eq_length {α : Type*} [Fintype α] [DecidableEq α] (M : List α) :
    ∑ a : α, M.count a = M.length := by
  induction M with
  | nil => simp
  | cons x xs ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

private lemma sum_mul_count_eq_map_sum {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (M : List α) : ∑ a : α, f a * M.count a = (M.map f).sum := by
  induction M with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    simp [mul_ite]; omega

private lemma length_map_attach {α β : Type*} (l : List α) (f : {a // a ∈ l} → β) :
    (l.attach.map f).length = l.length := by
  rw [List.length_map, List.length_attach]

private lemma map_attach_subtype {α β : Type*} {p : α → Prop} (l : List α) (hp : ∀ a ∈ l, p a)
    (f : {a // p a} → β) (g : α → β) (hfg : ∀ a (h : p a), f ⟨a, h⟩ = g a) :
    (l.attach.map fun x ↦ (⟨x.1, hp x.1 x.2⟩ : {a // p a})).map f = l.map g := by
  refine List.ext_getElem ?_ fun i hi _ ↦ ?_
  · rw [List.length_map, List.length_map, List.length_attach, List.length_map]
  · simp only [List.getElem_map, List.getElem_attach]
    exact hfg _ _

/-- `peetersDegraevePack` yields an `IsSpfBoundedIntFeasible` integer SPF solution matching its
pattern count. -/
theorem peetersDegraevePack_isSpfBoundedIntFeasible [Fintype ι] [DecidableEq ι]
    (inst : SspInstance ι) :
    ∃ y : BoundedSspPattern inst → ℕ, IsSpfBoundedIntFeasible inst y ∧
      spfBoundedObj y = (peetersDegraevePack inst).length := by
  classical
  have hval := peetersDegraevePack_valid inst
  let L' : List (BoundedSspPattern inst) :=
    (peetersDegraevePack inst).attach.map fun P ↦ ⟨P.1, hval.1 P.1 P.2⟩
  let y : BoundedSspPattern inst → ℕ := fun Q ↦ L'.count Q
  have hlen : L'.length = (peetersDegraevePack inst).length := length_map_attach _ _
  refine ⟨y, fun j ↦ ?_, ?_⟩
  · have hsum := sum_mul_count_eq_map_sum (fun Q : BoundedSspPattern inst ↦ Q.1.count j) L'
    have hmap : L'.map (fun Q : BoundedSspPattern inst ↦ Q.1.count j) =
        (peetersDegraevePack inst).map (·.count j) :=
      map_attach_subtype _ hval.1 (fun Q ↦ Q.1.count j) (·.count j) (fun _ _ ↦ rfl)
    exact (hsum.trans (congrArg List.sum hmap)).trans_le (hval.2 j)
  · rw [spfBoundedObj]; exact (sum_count_eq_length L').trans hlen

end SSP
end Papers.arxiv_2308_03595
