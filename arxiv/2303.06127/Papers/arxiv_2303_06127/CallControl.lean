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
public import Papers.arxiv_2303_06127.AlgSub
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Any-Order Online Interval Selection: Connection to Call Control

Formalization of Section 3.2 of Allan Borodin and Christodoulos Karavasilis,
*Any-Order Online Interval Selection* (`arXiv:2303.06127`, `main.tex:437-607`):

- Call control on a line graph (`CallControlRequest`, edge-disjointness, unit-length reduction
  `CallControlRequest.toInterval`, and rational-endpoint grid embedding
  `exists_rational_callControl_embedding`, `main.tex:438-444`).
- The Garay et al. (1997) memoryless deterministic algorithm (`algGaray`, `main.tex:439`).
- Observation 1 (`observation_garay_2k_minus_2`, `main.tex:446-557`, Figures `fig:garay-2k` and
  `fig:garay-2k-helper`): for every `k ≥ 2`, an instance with `k` distinct lengths and
  `OPT = 2k - 2` where `algSub` achieves `2k - 2` (CR `1`) while `algGaray` gets `1` (CR `2k - 2`).
- Observation 2 (`observation_sub_2k_garay_1`, `main.tex:558-607`, Figure `fig:azar-fig`): for
  every `k ≥ 1`, an instance with `OPT = 2k` where `algSub` achieves `1` (CR `2k`) while
  `algGaray` achieves `2k` (CR `1`).
-/

public section

namespace Papers.arxiv_2303_06127

/-! ### Call Control on the Line (`main.tex:438-444`) -/

/-- A call-control request on a line graph with integer vertices, representing the path between
`startVertex` and `endVertex` (`main.tex:439`). -/
@[ext]
public structure CallControlRequest where
  /-- Left endpoint vertex index. -/
  startVertex : ℕ
  /-- Right endpoint vertex index. -/
  endVertex : ℕ
  /-- Every path traverses at least one edge. -/
  start_lt_end : startVertex < endVertex
  deriving DecidableEq

/-- Path length (number of edges) of a call-control request (`main.tex:439`). -/
public def CallControlRequest.pathLength (r : CallControlRequest) : ℕ :=
  r.endVertex - r.startVertex

/-- Two call-control requests conflict iff their paths share at least one edge (`main.tex:439`). -/
public def CallControlRequest.SharesEdge (r₁ r₂ : CallControlRequest) : Prop :=
  ∃ e : ℕ, r₁.startVertex ≤ e ∧ e < r₁.endVertex ∧ r₂.startVertex ≤ e ∧ e < r₂.endVertex

/-- Unit-edge-length embedding of a call-control request as a real half-open interval
(`main.tex:443`). -/
public def CallControlRequest.toInterval (r : CallControlRequest) : HalfOpenInterval where
  start := (r.startVertex : ℝ)
  finish := (r.endVertex : ℝ)
  start_lt_finish := by exact_mod_cast r.start_lt_end

/-- `CallControlRequest.toInterval` preserves path length as Euclidean interval length. -/
public theorem CallControlRequest.toInterval_length (r : CallControlRequest) :
    r.toInterval.length = (r.pathLength : ℝ) := by
  rw [HalfOpenInterval.length_eq, CallControlRequest.pathLength,
    Nat.cast_sub (le_of_lt r.start_lt_end)]
  rfl

/-- Two call-control requests share an edge iff their unit-length half-open intervals conflict
(`main.tex:439, 443`). -/
public theorem CallControlRequest.toInterval_conflicts_iff (r₁ r₂ : CallControlRequest) :
    r₁.toInterval.Conflicts r₂.toInterval ↔ r₁.SharesEdge r₂ := by
  rw [HalfOpenInterval.conflicts_iff, CallControlRequest.SharesEdge]
  change (r₁.startVertex : ℝ) < (r₂.endVertex : ℝ) ∧ (r₂.startVertex : ℝ) < (r₁.endVertex : ℝ) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    have h1n : r₁.startVertex < r₂.endVertex := by exact_mod_cast h1
    have h2n : r₂.startVertex < r₁.endVertex := by exact_mod_cast h2
    refine ⟨max r₁.startVertex r₂.startVertex, le_max_left _ _, ?_, le_max_right _ _, ?_⟩
    · exact max_lt r₁.start_lt_end h2n
    · exact max_lt h1n r₂.start_lt_end
  · rintro ⟨e, h1, h2, h3, h4⟩
    have h1n : r₁.startVertex < r₂.endVertex := lt_of_le_of_lt h1 h4
    have h2n : r₂.startVertex < r₁.endVertex := lt_of_le_of_lt h3 h2
    exact ⟨by exact_mod_cast h1n, by exact_mod_cast h2n⟩

private theorem dvd_finset_prod_of_mem {α : Type*} (s : Finset α) (f : α → ℕ)
    {a : α} (ha : a ∈ s) : f a ∣ ∏ x ∈ s, f x := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  exact dvd_mul_right _ _

private theorem finset_prod_pos {α : Type*} (s : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ s, 0 < f x) : 0 < ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (h a (Finset.mem_insert_self a t))
      (ih (fun x hx ↦ h x (Finset.mem_insert_of_mem hx)))

/-- Rational-endpoint AOIS-to-call-control grid embedding (`main.tex:441`): any finite list of
half-open intervals with rational endpoints can be affinely scaled to call-control requests on a
line graph preserving conflicts, subsumption, and exact length ratios. -/
public theorem exists_rational_callControl_embedding (inst : List HalfOpenInterval)
    (hrat : ∀ I ∈ inst, ∃ a b : ℚ, I.start = (a : ℝ) ∧ I.finish = (b : ℝ)) :
    ∃ (D : ℕ) (shift : ℝ) (f : HalfOpenInterval → CallControlRequest),
      0 < D ∧
      (∀ I ∈ inst,
        ((f I).startVertex : ℝ) = (D : ℝ) * I.start + shift ∧
        ((f I).endVertex : ℝ) = (D : ℝ) * I.finish + shift) ∧
      (∀ I ∈ inst, ∀ J ∈ inst, (I.Conflicts J ↔ (f I).SharesEdge (f J))) ∧
      (∀ I ∈ inst, ∀ J ∈ inst, ((f I).pathLength : ℝ) * J.length =
        ((f J).pathLength : ℝ) * I.length) := by
  classical
  have hex : ∀ I : HalfOpenInterval,
      ∃ ab : ℚ × ℚ, I ∈ inst → I.start = (ab.1 : ℝ) ∧ I.finish = (ab.2 : ℝ) := by
    intro I
    by_cases hI : I ∈ inst
    · obtain ⟨a, b, ha, hb⟩ := hrat I hI
      exact ⟨(a, b), fun _ ↦ ⟨ha, hb⟩⟩
    · exact ⟨(0, 1), fun h ↦ absurd h hI⟩
  choose ab hab using hex
  let S : Finset HalfOpenInterval := inst.toFinset
  let D : ℕ := ∏ I ∈ S, ((ab I).1.den * (ab I).2.den)
  have hDpos : 0 < D :=
    finset_prod_pos S (fun I ↦ (ab I).1.den * (ab I).2.den)
      (fun I _ ↦ Nat.mul_pos (ab I).1.den_pos (ab I).2.den_pos)
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hInt : ∀ I : HalfOpenInterval, ∃ st : ℤ × ℤ,
      I ∈ S → ((st.1 : ℚ) = (D : ℚ) * (ab I).1) ∧ ((st.2 : ℚ) = (D : ℚ) * (ab I).2) := by
    intro I
    by_cases hI : I ∈ S
    · obtain ⟨m, hm⟩ := dvd_finset_prod_of_mem S (fun J ↦ (ab J).1.den * (ab J).2.den) hI
      refine ⟨((ab I).1.num * ((ab I).2.den : ℤ) * (m : ℤ),
        (ab I).2.num * ((ab I).1.den : ℤ) * (m : ℤ)), fun _ ↦ ⟨?_, ?_⟩⟩
      · have hmul1 : (ab I).1 * ((ab I).1.den : ℚ) = ((ab I).1.num : ℚ) := Rat.mul_den_eq_num _
        have hD : (D : ℚ) = ((ab I).1.den : ℚ) * ((ab I).2.den : ℚ) * (m : ℚ) := by
          exact_mod_cast hm
        rw [hD]
        push_cast
        calc
          ((ab I).1.num : ℚ) * ((ab I).2.den : ℚ) * (m : ℚ)
              = ((ab I).1 * ((ab I).1.den : ℚ)) * ((ab I).2.den : ℚ) * (m : ℚ) := by rw [hmul1]
          _ = ((ab I).1.den : ℚ) * ((ab I).2.den : ℚ) * (m : ℚ) * (ab I).1 := by ring
      · have hmul2 : (ab I).2 * ((ab I).2.den : ℚ) = ((ab I).2.num : ℚ) := Rat.mul_den_eq_num _
        have hD : (D : ℚ) = ((ab I).1.den : ℚ) * ((ab I).2.den : ℚ) * (m : ℚ) := by
          exact_mod_cast hm
        rw [hD]
        push_cast
        calc
          ((ab I).2.num : ℚ) * ((ab I).1.den : ℚ) * (m : ℚ)
              = ((ab I).2 * ((ab I).2.den : ℚ)) * ((ab I).1.den : ℚ) * (m : ℚ) := by rw [hmul2]
          _ = ((ab I).1.den : ℚ) * ((ab I).2.den : ℚ) * (m : ℚ) * (ab I).2 := by ring
    · exact ⟨(0, 1), fun h ↦ absurd h hI⟩
  choose stZ hstZ using hInt
  have hst : ∀ I ∈ inst,
      (((stZ I).1 : ℝ) = (D : ℝ) * I.start) ∧ (((stZ I).2 : ℝ) = (D : ℝ) * I.finish) := by
    intro I hI
    have hIS : I ∈ S := List.mem_toFinset.mpr hI
    obtain ⟨h1, h2⟩ := hstZ I hIS
    obtain ⟨ha, hb⟩ := hab I hI
    constructor
    · rw [ha]
      simpa using congrArg (fun q : ℚ ↦ (q : ℝ)) h1
    · rw [hb]
      simpa using congrArg (fun q : ℚ ↦ (q : ℝ)) h2
  let M : ℤ := S.fold min 0 (fun I ↦ (stZ I).1)
  have hMle : ∀ I ∈ inst, M ≤ (stZ I).1 := by
    intro I hI
    have hIS : I ∈ S := List.mem_toFinset.mpr hI
    exact (Finset.fold_min_le ((stZ I).1)).mpr (Or.inr ⟨I, hIS, le_rfl⟩)
  let dummy : CallControlRequest := ⟨0, 1, by omega⟩
  let f : HalfOpenInterval → CallControlRequest := fun I ↦
    if hI : I ∈ inst then
      { startVertex := ((stZ I).1 - M).toNat
        endVertex := ((stZ I).2 - M).toNat
        start_lt_end := by
          have h1 := hst I hI
          have hltR : ((stZ I).1 : ℝ) < ((stZ I).2 : ℝ) := by
            rw [h1.1, h1.2]
            exact mul_lt_mul_of_pos_left I.start_lt_finish hDposR
          have hltZ : (stZ I).1 < (stZ I).2 := by exact_mod_cast hltR
          have hleM : M ≤ (stZ I).1 := hMle I hI
          omega }
    else dummy
  have hf_eq : ∀ I ∈ inst,
      ((f I).startVertex : ℝ) = (D : ℝ) * I.start + (-M : ℝ) ∧
      ((f I).endVertex : ℝ) = (D : ℝ) * I.finish + (-M : ℝ) := by
    intro I hI
    have h1 := hst I hI
    have hltR : ((stZ I).1 : ℝ) < ((stZ I).2 : ℝ) := by
      rw [h1.1, h1.2]
      exact mul_lt_mul_of_pos_left I.start_lt_finish hDposR
    have hltZ : (stZ I).1 < (stZ I).2 := by exact_mod_cast hltR
    have hleM : M ≤ (stZ I).1 := hMle I hI
    have hstart : ((f I).startVertex : ℤ) = (stZ I).1 - M := by
      simp only [f, hI, ↓reduceDIte]
      exact Int.toNat_of_nonneg (by omega)
    have hend : ((f I).endVertex : ℤ) = (stZ I).2 - M := by
      simp only [f, hI, ↓reduceDIte]
      exact Int.toNat_of_nonneg (by omega)
    constructor
    · have hsr : ((f I).startVertex : ℝ) = ((stZ I).1 : ℝ) - (M : ℝ) := by exact_mod_cast hstart
      linarith
    · have her : ((f I).endVertex : ℝ) = ((stZ I).2 : ℝ) - (M : ℝ) := by exact_mod_cast hend
      linarith
  refine ⟨D, (-M : ℝ), f, hDpos, hf_eq, ?_, ?_⟩
  · intro I hI J hJ
    rw [← CallControlRequest.toInterval_conflicts_iff, HalfOpenInterval.conflicts_iff,
      HalfOpenInterval.conflicts_iff]
    obtain ⟨hIs, hIf⟩ := hf_eq I hI
    obtain ⟨hJs, hJf⟩ := hf_eq J hJ
    change I.start < J.finish ∧ J.start < I.finish ↔
      ((f I).startVertex : ℝ) < ((f J).endVertex : ℝ) ∧
      ((f J).startVertex : ℝ) < ((f I).endVertex : ℝ)
    rw [hIs, hIf, hJs, hJf]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  · intro I hI J hJ
    have hlen : ∀ K ∈ inst, ((f K).pathLength : ℝ) = (D : ℝ) * K.length := by
      intro K hK
      rw [← CallControlRequest.toInterval_length, HalfOpenInterval.length_eq,
        HalfOpenInterval.length_eq]
      obtain ⟨hKs, hKf⟩ := hf_eq K hK
      change ((f K).endVertex : ℝ) - ((f K).startVertex : ℝ) = (D : ℝ) * (K.finish - K.start)
      linarith
    rw [hlen I hI, hlen J hJ]
    ring

/-! ### Algorithm of Garay et al. (1997) (`main.tex:439`) -/

/-- The memoryless deterministic algorithm of Garay et al. (1997) (`main.tex:439`): accepts an
incoming interval `I` if either `I` is strictly shorter than half of every conflicting interval in
`S` (which holds vacuously when `I` conflicts with no interval in `S`), or `I` is properly subsumed
by some interval in `S`. -/
public noncomputable def algGaray : DetMemAlg where
  accept I S :=
    @decide ((∀ J ∈ S, J.Conflicts I → 2 * I.length < J.length) ∨
      ∃ J ∈ S, J.ProperSubsumes I) (Classical.propDecidable _)

/-- Acceptance characterization of `algGaray`. -/
public theorem algGaray_accept_iff (I : HalfOpenInterval) (S : Finset HalfOpenInterval) :
    algGaray.accept I S = true ↔
      (∀ J ∈ S, J.Conflicts I → 2 * I.length < J.length) ∨
      ∃ J ∈ S, J.ProperSubsumes I := by
  unfold algGaray
  by_cases h : (∀ J ∈ S, J.Conflicts I → 2 * I.length < J.length) ∨
      ∃ J ∈ S, J.ProperSubsumes I <;>
    simp [h]

/-- `algGaray` accepts any interval conflicting with no interval in `S`. -/
public theorem algGaray_step_of_no_conflict {S : Finset HalfOpenInterval} {I : HalfOpenInterval}
    (h : ∀ J ∈ S, ¬ J.Conflicts I) :
    algGaray.step S I = takeInterval S I := by
  apply DetMemAlg.step_of_accept_true
  exact (algGaray_accept_iff I S).mpr (Or.inl fun J hJ hc ↦ absurd hc (h J hJ))

/-- `algGaray` accepts `I` when `2 * I.length < J.length` for every conflicting `J ∈ S`. -/
public theorem algGaray_step_of_lt_half {S : Finset HalfOpenInterval} {I : HalfOpenInterval}
    (h : ∀ J ∈ S, J.Conflicts I → 2 * I.length < J.length) :
    algGaray.step S I = takeInterval S I := by
  apply DetMemAlg.step_of_accept_true
  exact (algGaray_accept_iff I S).mpr (Or.inl h)

/-- `algGaray` rejects `I` when some conflicting `J ∈ S` satisfies `J.length ≤ 2 * I.length` and
no interval in `S` properly subsumes `I`. -/
public theorem algGaray_step_of_reject {S : Finset HalfOpenInterval} {I : HalfOpenInterval}
    (hconf : ∃ J ∈ S, J.Conflicts I ∧ J.length ≤ 2 * I.length)
    (hnosub : ∀ J ∈ S, ¬ J.ProperSubsumes I) :
    algGaray.step S I = S := by
  apply DetMemAlg.step_of_accept_false
  rw [Bool.eq_false_iff, ne_eq, algGaray_accept_iff]
  push Not
  exact ⟨by rcases hconf with ⟨J, hJ, hc, hlen⟩; exact ⟨J, hJ, hc, hlen⟩, hnosub⟩

/-! ### Observation 1: `algGaray` gets CR `2k - 2` vs `algSub` CR `1` (`main.tex:446-557`) -/

private noncomputable def obs1Len (j : ℕ) : ℝ := (3 : ℝ) ^ (j + 1)

private noncomputable def obs1Pos : ℕ → ℝ
  | 0 => -(1 / 10 : ℝ)
  | j + 1 => obs1Pos j - obs1Len j

private theorem obs1Pos_zero : obs1Pos 0 = -(1 / 10 : ℝ) := rfl

private theorem obs1Pos_succ (j : ℕ) : obs1Pos (j + 1) = obs1Pos j - obs1Len j := rfl

private noncomputable def obs1Delta (j : ℕ) : ℝ := (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ j

private theorem obs1Len_ge_three (j : ℕ) : (3 : ℝ) ≤ obs1Len j := by
  unfold obs1Len
  rw [pow_succ']
  have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  linarith

private theorem obs1Len_pos (j : ℕ) : 0 < obs1Len j := by linarith [obs1Len_ge_three j]

private theorem obs1Len_succ (j : ℕ) : obs1Len (j + 1) = 3 * obs1Len j := by
  unfold obs1Len
  rw [pow_succ']

private theorem obs1Delta_pos (j : ℕ) : 0 < obs1Delta j := by
  unfold obs1Delta
  positivity

private theorem obs1Delta_le (j : ℕ) : obs1Delta j ≤ (1 / 10 : ℝ) := by
  unfold obs1Delta
  have h1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private theorem obs1Delta_succ_lt (j : ℕ) : obs1Delta (j + 1) < obs1Delta j := by
  unfold obs1Delta
  rw [pow_succ']
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  linarith

private theorem obs1Pos_antitone {i j : ℕ} (h : i ≤ j) : obs1Pos j ≤ obs1Pos i := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hstep : obs1Pos (m + 1) < obs1Pos m := by
      rw [obs1Pos_succ]
      linarith [obs1Len_pos m]
    linarith

private theorem obs1Pos_le_neg_tenth (j : ℕ) : obs1Pos j ≤ -(1 / 10 : ℝ) :=
  obs1Pos_antitone (Nat.zero_le j)

/-- Mirror of a half-open interval across `0`: `[a, b) ↦ [-b, -a)`. -/
private def mirrorInterval (I : HalfOpenInterval) : HalfOpenInterval where
  start := -I.finish
  finish := -I.start
  start_lt_finish := by linarith [I.start_lt_finish]

private theorem mirrorInterval_length (I : HalfOpenInterval) :
    (mirrorInterval I).length = I.length := by
  rw [HalfOpenInterval.length_eq, HalfOpenInterval.length_eq]
  unfold mirrorInterval
  ring

private theorem mirrorInterval_conflicts_iff (I J : HalfOpenInterval) :
    (mirrorInterval I).Conflicts (mirrorInterval J) ↔ I.Conflicts J := by
  rw [HalfOpenInterval.conflicts_iff, HalfOpenInterval.conflicts_iff]
  unfold mirrorInterval
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)

private theorem mirrorInterval_properSubsumes_iff (I J : HalfOpenInterval) :
    (mirrorInterval I).ProperSubsumes (mirrorInterval J) ↔ I.ProperSubsumes J := by
  rw [HalfOpenInterval.properSubsumes_iff, HalfOpenInterval.properSubsumes_iff,
    mirrorInterval_length, mirrorInterval_length]
  unfold mirrorInterval
  constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩)

private theorem mirrorInterval_injective : Function.Injective mirrorInterval := by
  intro I J h
  have hs := congrArg HalfOpenInterval.start h
  have hf := congrArg HalfOpenInterval.finish h
  unfold mirrorInterval at hs hf
  ext <;> linarith

private noncomputable def obs1L' (j : ℕ) : HalfOpenInterval where
  start := obs1Pos (j + 1)
  finish := obs1Pos j
  start_lt_finish := by rw [obs1Pos_succ]; linarith [obs1Len_pos j]

private noncomputable def obs1L (n j : ℕ) : HalfOpenInterval :=
  if j + 1 = n then obs1L' j
  else
    { start := obs1Pos (j + 1) - obs1Delta j
      finish := obs1Pos j - obs1Delta j
      start_lt_finish := by rw [obs1Pos_succ]; linarith [obs1Len_pos j] }

private noncomputable def obs1R' (j : ℕ) : HalfOpenInterval := mirrorInterval (obs1L' j)

private noncomputable def obs1R (n j : ℕ) : HalfOpenInterval := mirrorInterval (obs1L n j)

private noncomputable def obs1M : HalfOpenInterval := ⟨-(1 / 2 : ℝ), 1 / 2, by norm_num⟩

private theorem mirror_obs1M : mirrorInterval obs1M = obs1M := by
  ext <;> simp [mirrorInterval, obs1M]

private theorem obs1L'_length (j : ℕ) : (obs1L' j).length = obs1Len j := by
  rw [HalfOpenInterval.length_eq]
  change obs1Pos j - obs1Pos (j + 1) = obs1Len j
  rw [obs1Pos_succ]
  ring

private theorem obs1L_length (n j : ℕ) : (obs1L n j).length = obs1Len j := by
  unfold obs1L
  split_ifs
  · exact obs1L'_length j
  · rw [HalfOpenInterval.length_eq]
    change (obs1Pos j - obs1Delta j) - (obs1Pos (j + 1) - obs1Delta j) = obs1Len j
    rw [obs1Pos_succ]
    ring

private theorem obs1R'_length (j : ℕ) : (obs1R' j).length = obs1Len j := by
  rw [obs1R', mirrorInterval_length, obs1L'_length]

private theorem obs1R_length (n j : ℕ) : (obs1R n j).length = obs1Len j := by
  rw [obs1R, mirrorInterval_length, obs1L_length]

private theorem obs1M_length : obs1M.length = 1 := by
  rw [HalfOpenInterval.length_eq]; norm_num [obs1M]

private theorem obs1L'_finish_le (j : ℕ) : (obs1L' j).finish ≤ -(1 / 10 : ℝ) :=
  obs1Pos_le_neg_tenth j

private theorem obs1L_finish_le (n j : ℕ) : (obs1L n j).finish ≤ -(1 / 10 : ℝ) := by
  unfold obs1L
  split_ifs
  · exact obs1L'_finish_le j
  · dsimp only; linarith [obs1Pos_le_neg_tenth j, obs1Delta_pos j]

private theorem obs1R'_start_ge (j : ℕ) : (1 / 10 : ℝ) ≤ (obs1R' j).start := by
  unfold obs1R' mirrorInterval
  dsimp only
  linarith [obs1L'_finish_le j]

private theorem obs1R_start_ge (n j : ℕ) : (1 / 10 : ℝ) ≤ (obs1R n j).start := by
  unfold obs1R mirrorInterval
  dsimp only
  linarith [obs1L_finish_le n j]

private theorem obs1_left_right_disjoint {I J : HalfOpenInterval}
    (hI : I.finish ≤ -(1 / 10 : ℝ)) (hJ : (1 / 10 : ℝ) ≤ J.start) : ¬ I.Conflicts J :=
  HalfOpenInterval.not_conflicts_of_finish_le_start (by linarith)

private theorem obs1L'_disjoint_of_ne {i j : ℕ} (hne : i ≠ j) :
    ¬ (obs1L' i).Conflicts (obs1L' j) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (obs1L' j).finish ≤ (obs1L' i).start := obs1Pos_antitone hlt
    exact fun hc ↦ HalfOpenInterval.not_conflicts_of_finish_le_start hle hc.symm
  · have hle : (obs1L' i).finish ≤ (obs1L' j).start := obs1Pos_antitone hgt
    exact HalfOpenInterval.not_conflicts_of_finish_le_start hle

private theorem obs1L_conflicts_L' (n j : ℕ) : (obs1L n j).Conflicts (obs1L' j) := by
  unfold obs1L
  split_ifs
  · exact HalfOpenInterval.conflicts_self _
  · rw [HalfOpenInterval.conflicts_iff]
    dsimp only [obs1L']
    have hδ := obs1Delta_pos j
    have hδle := obs1Delta_le j
    have hlen := obs1Len_ge_three j
    have hpos := obs1Pos_succ j
    constructor <;> linarith

private theorem obs1L_conflicts_L_succ {n j : ℕ} (hj : j + 1 < n) :
    (obs1L n (j + 1)).Conflicts (obs1L n j) := by
  have hne : j + 1 ≠ n := by omega
  unfold obs1L
  simp only [hne, ↓reduceIte]
  split_ifs
  · rw [HalfOpenInterval.conflicts_iff]
    dsimp only [obs1L']
    have hδ := obs1Delta_pos j
    have hδle := obs1Delta_le j
    have hlen1 := obs1Len_ge_three (j + 1)
    have hpos1 := obs1Pos_succ (j + 1)
    have hpos0 := obs1Pos_succ j
    have hlen0 := obs1Len_ge_three j
    constructor <;> linarith
  · rw [HalfOpenInterval.conflicts_iff]
    dsimp only
    have hδ0 := obs1Delta_pos j
    have hδ1 := obs1Delta_pos (j + 1)
    have hδlt := obs1Delta_succ_lt j
    have hδle0 := obs1Delta_le j
    have hlen0 := obs1Len_ge_three j
    have hlen1 := obs1Len_ge_three (j + 1)
    have hpos1 := obs1Pos_succ (j + 1)
    have hpos0 := obs1Pos_succ j
    constructor <;> linarith

private theorem obs1L_conflicts_L'_succ {n j : ℕ} (hj : j + 1 < n) :
    (obs1L' (j + 1)).Conflicts (obs1L n j) := by
  have hne : j + 1 ≠ n := by omega
  unfold obs1L
  simp only [hne, ↓reduceIte]
  rw [HalfOpenInterval.conflicts_iff]
  dsimp only [obs1L']
  have hδ := obs1Delta_pos j
  have hδle := obs1Delta_le j
  have hlen0 := obs1Len_ge_three j
  have hlen1 := obs1Len_ge_three (j + 1)
  have hpos1 := obs1Pos_succ (j + 1)
  have hpos0 := obs1Pos_succ j
  constructor <;> linarith

private theorem obs1L'_not_properSubsumes_L {n j m : ℕ} (hj : j + 1 < n) (hm : j + 1 ≤ m) :
    ¬ (obs1L' m).ProperSubsumes (obs1L n j) := by
  have hne : j + 1 ≠ n := by omega
  unfold obs1L
  simp only [hne, ↓reduceIte]
  rw [HalfOpenInterval.properSubsumes_iff]
  rintro ⟨_, hfin, _⟩
  dsimp only [obs1L'] at hfin
  have hposm : obs1Pos m ≤ obs1Pos (j + 1) := obs1Pos_antitone hm
  have hpos0 := obs1Pos_succ j
  have hlen0 := obs1Len_ge_three j
  have hδle := obs1Delta_le j
  linarith

private theorem obs1M_conflicts_L0 (n : ℕ) : (obs1L n 0).Conflicts obs1M := by
  unfold obs1L
  split_ifs
  · rw [HalfOpenInterval.conflicts_iff]
    dsimp only [obs1L', obs1M]
    have h0 := obs1Pos_zero
    have h1 := obs1Pos_succ 0
    have hlen0 : obs1Len 0 = 3 := by unfold obs1Len; norm_num
    constructor <;> linarith
  · rw [HalfOpenInterval.conflicts_iff]
    dsimp only [obs1M]
    have h0 := obs1Pos_zero
    have h1 := obs1Pos_succ 0
    have hlen0 : obs1Len 0 = 3 := by unfold obs1Len; norm_num
    have hδ0 : obs1Delta 0 = 1 / 10 := by unfold obs1Delta; norm_num
    constructor <;> linarith

private theorem obs1M_conflicts_L'0 : (obs1L' 0).Conflicts obs1M := by
  rw [HalfOpenInterval.conflicts_iff]
  dsimp only [obs1L', obs1M]
  have h0 := obs1Pos_zero
  have h1 := obs1Pos_succ 0
  have hlen0 : obs1Len 0 = 3 := by unfold obs1Len; norm_num
  constructor <;> linarith

private theorem obs1M_not_properSubsumed_left {I : HalfOpenInterval}
    (hI : I.finish ≤ -(1 / 10 : ℝ)) : ¬ I.ProperSubsumes obs1M := by
  rw [HalfOpenInterval.properSubsumes_iff]
  rintro ⟨_, hfin, _⟩
  have : obs1M.finish = 1 / 2 := rfl
  linarith

private theorem obs1M_not_properSubsumed_right {I : HalfOpenInterval}
    (hI : (1 / 10 : ℝ) ≤ I.start) : ¬ I.ProperSubsumes obs1M := by
  rw [HalfOpenInterval.properSubsumes_iff]
  rintro ⟨hstart, _, _⟩
  have : obs1M.start = -(1 / 2 : ℝ) := rfl
  linarith

/-- Tail stages of Observation 1 (`main.tex:449`): `obs1Stages n t` produces the stages for
indices `j = t - 1, t - 2, ..., 0`, each emitting `[L j, R j, L' j, R' j]`. -/
private noncomputable def obs1Stages (n : ℕ) : ℕ → List HalfOpenInterval
  | 0 => []
  | t + 1 => [obs1L n t, obs1R n t, obs1L' t, obs1R' t] ++ obs1Stages n t

/-- Full Observation 1 arrival instance for `n = k - 1 ≥ 1` (`main.tex:449`):
`[L (n-1), R (n-1)] ++ obs1Stages n (n-1) ++ [M]`. -/
private noncomputable def obs1Inst (n : ℕ) : List HalfOpenInterval :=
  [obs1L n (n - 1), obs1R n (n - 1)] ++ obs1Stages n (n - 1) ++ [obs1M]

private noncomputable def obs1SubState (n t : ℕ) : Finset HalfOpenInterval := by
  classical
  exact ((Finset.Ico t n).image obs1L') ∪ ((Finset.Ico t n).image obs1R')

private theorem obs1SubState_mem_iff (n t : ℕ) (J : HalfOpenInterval) :
    J ∈ obs1SubState n t ↔
      (∃ m, t ≤ m ∧ m < n ∧ J = obs1L' m) ∨ (∃ m, t ≤ m ∧ m < n ∧ J = obs1R' m) := by
  classical
  unfold obs1SubState
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro (⟨m, ⟨h1, h2⟩, rfl⟩ | ⟨m, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl ⟨m, h1, h2, rfl⟩
    · exact Or.inr ⟨m, h1, h2, rfl⟩
  · rintro (⟨m, h1, h2, rfl⟩ | ⟨m, h1, h2, rfl⟩)
    · exact Or.inl ⟨m, ⟨h1, h2⟩, rfl⟩
    · exact Or.inr ⟨m, ⟨h1, h2⟩, rfl⟩

private theorem obs1SubState_run (n t : ℕ) (ht : t < n) :
    algSub.runFrom (obs1SubState n t) (obs1Stages n t) = obs1SubState n 0 := by
  classical
  induction t with
  | zero =>
    simp [obs1Stages, DetMemAlg.runFrom_nil]
  | succ m ih =>
    have hm : m < n := by omega
    have hStepL : algSub.step (obs1SubState n (m + 1)) (obs1L n m) = obs1SubState n (m + 1) := by
      apply algSub_step_of_reject
      · refine ⟨obs1L' (m + 1), ?_, obs1L_conflicts_L'_succ ht⟩
        exact (obs1SubState_mem_iff n (m + 1) _).mpr (Or.inl ⟨m + 1, le_rfl, ht, rfl⟩)
      · intro J hJ
        rcases (obs1SubState_mem_iff n (m + 1) J).mp hJ with ⟨r, hr1, _, rfl⟩ | ⟨r, _, _, rfl⟩
        · exact obs1L'_not_properSubsumes_L ht hr1
        · intro hps
          exact obs1_left_right_disjoint (obs1L_finish_le n m) (obs1R'_start_ge r)
            hps.conflicts.symm
    have hStepR : algSub.step (obs1SubState n (m + 1)) (obs1R n m) = obs1SubState n (m + 1) := by
      apply algSub_step_of_reject
      · refine ⟨obs1R' (m + 1), ?_,
          (mirrorInterval_conflicts_iff _ _).mpr (obs1L_conflicts_L'_succ ht)⟩
        exact (obs1SubState_mem_iff n (m + 1) _).mpr (Or.inr ⟨m + 1, le_rfl, ht, rfl⟩)
      · intro J hJ
        rcases (obs1SubState_mem_iff n (m + 1) J).mp hJ with ⟨r, _, _, rfl⟩ | ⟨r, hr1, _, rfl⟩
        · intro hps
          exact obs1_left_right_disjoint (obs1L'_finish_le r) (obs1R_start_ge n m) hps.conflicts
        · rw [obs1R', obs1R, mirrorInterval_properSubsumes_iff]
          exact obs1L'_not_properSubsumes_L ht hr1
    have hnoL' : ∀ J ∈ obs1SubState n (m + 1), ¬ J.Conflicts (obs1L' m) := by
      intro J hJ
      rcases (obs1SubState_mem_iff n (m + 1) J).mp hJ with ⟨r, hr1, _, rfl⟩ | ⟨r, _, _, rfl⟩
      · exact obs1L'_disjoint_of_ne (by omega)
      · exact fun hc ↦ obs1_left_right_disjoint (obs1L'_finish_le m) (obs1R'_start_ge r) hc.symm
    have hStepL' : algSub.step (obs1SubState n (m + 1)) (obs1L' m) =
        insert (obs1L' m) (obs1SubState n (m + 1)) := by
      rw [algSub_step_of_no_conflict hnoL']
      ext J
      rw [mem_takeInterval_iff, Finset.mem_insert]
      exact ⟨fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr h2.1),
        fun h ↦ h.elim Or.inl (fun hJ ↦ Or.inr ⟨hJ, hnoL' J hJ⟩)⟩
    have hStepR' : algSub.step (insert (obs1L' m) (obs1SubState n (m + 1))) (obs1R' m) =
        obs1SubState n m := by
      have hno : ∀ J ∈ insert (obs1L' m) (obs1SubState n (m + 1)), ¬ J.Conflicts (obs1R' m) := by
        intro J hJ
        rw [Finset.mem_insert] at hJ
        rcases hJ with rfl | hJ
        · exact obs1_left_right_disjoint (obs1L'_finish_le m) (obs1R'_start_ge m)
        · rcases (obs1SubState_mem_iff n (m + 1) J).mp hJ with ⟨r, _, _, rfl⟩ | ⟨r, hr1, _, rfl⟩
          · exact obs1_left_right_disjoint (obs1L'_finish_le r) (obs1R'_start_ge m)
          · rw [obs1R', obs1R', mirrorInterval_conflicts_iff]
            exact obs1L'_disjoint_of_ne (by omega)
      rw [algSub_step_of_no_conflict hno]
      ext J
      rw [mem_takeInterval_iff, Finset.mem_insert, obs1SubState_mem_iff, obs1SubState_mem_iff]
      constructor
      · rintro (rfl | ⟨rfl | ⟨r, hr1, hr2, rfl⟩ | ⟨r, hr1, hr2, rfl⟩, _⟩)
        · exact Or.inr ⟨m, le_rfl, hm, rfl⟩
        · exact Or.inl ⟨m, le_rfl, hm, rfl⟩
        · exact Or.inl ⟨r, by omega, hr2, rfl⟩
        · exact Or.inr ⟨r, by omega, hr2, rfl⟩
      · rintro (⟨r, hr1, hr2, rfl⟩ | ⟨r, hr1, hr2, rfl⟩)
        · by_cases hrm : r = m
          · subst hrm
            exact Or.inr ⟨Or.inl rfl, hno _ (Finset.mem_insert_self _ _)⟩
          · have hmem : obs1L' r ∈ obs1SubState n (m + 1) :=
              (obs1SubState_mem_iff n (m + 1) _).mpr (Or.inl ⟨r, by omega, hr2, rfl⟩)
            exact Or.inr ⟨Or.inr (Or.inl ⟨r, by omega, hr2, rfl⟩),
              hno _ (Finset.mem_insert_of_mem hmem)⟩
        · by_cases hrm : r = m
          · subst hrm; exact Or.inl rfl
          · have hmem : obs1R' r ∈ obs1SubState n (m + 1) :=
              (obs1SubState_mem_iff n (m + 1) _).mpr (Or.inr ⟨r, by omega, hr2, rfl⟩)
            exact Or.inr ⟨Or.inr (Or.inr ⟨r, by omega, hr2, rfl⟩),
              hno _ (Finset.mem_insert_of_mem hmem)⟩
    unfold obs1Stages
    rw [DetMemAlg.runFrom_append, DetMemAlg.runFrom_cons, hStepL, DetMemAlg.runFrom_cons, hStepR,
      DetMemAlg.runFrom_cons, hStepL', DetMemAlg.runFrom_cons, hStepR', DetMemAlg.runFrom_nil]
    exact ih hm

private theorem obs1Garay_run [DecidableEq HalfOpenInterval] (n t : ℕ) (ht : t < n) :
    algGaray.runFrom {obs1L n t, obs1R n t} (obs1Stages n t) = {obs1L n 0, obs1R n 0} := by
  induction t with
  | zero =>
    simp [obs1Stages, DetMemAlg.runFrom_nil]
  | succ m ih =>
    have hm : m < n := by omega
    have hdisj_Lm_Rmp1 : ¬ (obs1R n (m + 1)).Conflicts (obs1L n m) :=
      fun hc ↦ obs1_left_right_disjoint (obs1L_finish_le n m) (obs1R_start_ge n (m + 1)) hc.symm
    have hdisj_Rm_Lm : ¬ (obs1L n m).Conflicts (obs1R n m) :=
      obs1_left_right_disjoint (obs1L_finish_le n m) (obs1R_start_ge n m)
    have hStepL : algGaray.step {obs1L n (m + 1), obs1R n (m + 1)} (obs1L n m) =
        {obs1L n m, obs1R n (m + 1)} := by
      rw [algGaray_step_of_lt_half]
      · ext J
        rw [mem_takeInterval_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨rfl | rfl, hnc⟩)
          · exact Or.inl rfl
          · exact absurd (obs1L_conflicts_L_succ ht) hnc
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨Or.inr rfl, hdisj_Lm_Rmp1⟩
      · intro J hJ hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
        rcases hJ with rfl | rfl
        · rw [obs1L_length, obs1L_length, obs1Len_succ]
          linarith [obs1Len_pos m]
        · exact absurd hc hdisj_Lm_Rmp1
    have hStepR : algGaray.step {obs1L n m, obs1R n (m + 1)} (obs1R n m) =
        {obs1L n m, obs1R n m} := by
      rw [algGaray_step_of_lt_half]
      · ext J
        rw [mem_takeInterval_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨rfl | rfl, hnc⟩)
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact absurd ((mirrorInterval_conflicts_iff _ _).mpr (obs1L_conflicts_L_succ ht)) hnc
        · rintro (rfl | rfl)
          · exact Or.inr ⟨Or.inl rfl, hdisj_Rm_Lm⟩
          · exact Or.inl rfl
      · intro J hJ hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
        rcases hJ with rfl | rfl
        · exact absurd hc hdisj_Rm_Lm
        · rw [obs1R_length, obs1R_length, obs1Len_succ]
          linarith [obs1Len_pos m]
    have hStepL' : algGaray.step {obs1L n m, obs1R n m} (obs1L' m) = {obs1L n m, obs1R n m} := by
      apply algGaray_step_of_reject
      · refine ⟨obs1L n m, Finset.mem_insert_self _ _, obs1L_conflicts_L' n m, ?_⟩
        rw [obs1L_length, obs1L'_length]
        linarith [obs1Len_pos m]
      · intro J hJ hps
        simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
        rcases hJ with rfl | rfl
        · have hlt := hps.length_lt
          rw [obs1L_length, obs1L'_length] at hlt
          linarith
        · exact obs1_left_right_disjoint (obs1L'_finish_le m) (obs1R_start_ge n m)
            hps.conflicts.symm
    have hStepR' : algGaray.step {obs1L n m, obs1R n m} (obs1R' m) = {obs1L n m, obs1R n m} := by
      apply algGaray_step_of_reject
      · refine ⟨obs1R n m, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          (mirrorInterval_conflicts_iff _ _).mpr (obs1L_conflicts_L' n m), ?_⟩
        rw [obs1R_length, obs1R'_length]
        linarith [obs1Len_pos m]
      · intro J hJ hps
        simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
        rcases hJ with rfl | rfl
        · exact obs1_left_right_disjoint (obs1L_finish_le n m) (obs1R'_start_ge m) hps.conflicts
        · have hlt := hps.length_lt
          rw [obs1R_length, obs1R'_length] at hlt
          linarith
    unfold obs1Stages
    rw [DetMemAlg.runFrom_append, DetMemAlg.runFrom_cons, hStepL, DetMemAlg.runFrom_cons, hStepR,
      DetMemAlg.runFrom_cons, hStepL', DetMemAlg.runFrom_cons, hStepR', DetMemAlg.runFrom_nil]
    exact ih hm

/-- Observation 1 (`main.tex:446-557`, Figures `fig:garay-2k` and `fig:garay-2k-helper`): for every
`k ≥ 2`, there exists an instance with `k` distinct lengths and `OPT = 2k - 2` on which `algSub`
obtains `2k - 2` (competitive ratio `1`) while `algGaray` obtains `1` (competitive ratio
`2k - 2`). -/
public theorem observation_garay_2k_minus_2 {k : ℕ} (hk : 2 ≤ k) :
    ∃ inst : List HalfOpenInterval,
      numDistinctLengths inst = k ∧
      optSize inst = 2 * k - 2 ∧
      (algSub.run inst).card = 2 * k - 2 ∧
      (algGaray.run inst).card = 1 := by
  classical
  let n := k - 1
  have hn : 1 ≤ n := by omega
  have h2n : 2 * n = 2 * k - 2 := by omega
  let inst := obs1Inst n
  have hLtop : obs1L n (n - 1) = obs1L' (n - 1) := by
    unfold obs1L
    have heq : n - 1 + 1 = n := by omega
    simp only [heq, ↓reduceIte]
  have hRtop : obs1R n (n - 1) = obs1R' (n - 1) := by
    unfold obs1R obs1R'; rw [hLtop]
  have hmem_stages : ∀ (t : ℕ) (I : HalfOpenInterval),
      I ∈ obs1Stages n t ↔
        ∃ j < t, I = obs1L n j ∨ I = obs1R n j ∨ I = obs1L' j ∨ I = obs1R' j := by
    intro t I
    induction t with
    | zero => simp [obs1Stages]
    | succ m ih =>
      unfold obs1Stages
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
      constructor
      · rintro ((rfl | rfl | rfl | rfl) | ⟨j, hj, h⟩)
        · exact ⟨m, Nat.lt_succ_self m, Or.inl rfl⟩
        · exact ⟨m, Nat.lt_succ_self m, Or.inr (Or.inl rfl)⟩
        · exact ⟨m, Nat.lt_succ_self m, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨m, Nat.lt_succ_self m, Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, h⟩
      · rintro ⟨j, hj, h⟩
        by_cases hjm : j = m
        · subst hjm; exact Or.inl h
        · exact Or.inr ⟨j, by omega, h⟩
  have hmem_inst : ∀ I : HalfOpenInterval, I ∈ inst ↔
      I = obs1M ∨ ∃ j < n, I = obs1L n j ∨ I = obs1R n j ∨ I = obs1L' j ∨ I = obs1R' j := by
    intro I
    unfold inst obs1Inst
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hmem_stages]
    constructor
    · rintro (((rfl | rfl) | ⟨j, hj, h⟩) | rfl)
      · exact Or.inr ⟨n - 1, by omega, Or.inl rfl⟩
      · exact Or.inr ⟨n - 1, by omega, Or.inr (Or.inl rfl)⟩
      · exact Or.inr ⟨j, by omega, h⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, hj, h⟩)
      · exact Or.inr rfl
      · by_cases htop : j = n - 1
        · subst htop
          rcases h with rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inl (Or.inl hLtop.symm))
          · exact Or.inl (Or.inl (Or.inr hRtop.symm))
        · exact Or.inl (Or.inr ⟨j, by omega, h⟩)
  -- Step 1: distinct lengths = `{1} ∪ {3^(j+1) | j < n}` of cardinality `n + 1 = k`.
  have hlen : numDistinctLengths inst = k := by
    have hset : distinctLengths inst = insert (1 : ℝ) ((Finset.range n).image obs1Len) := by
      ext L
      rw [mem_distinctLengths_iff, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨I, hI, rfl⟩
        rcases (hmem_inst I).mp hI with rfl | ⟨j, hj, rfl | rfl | rfl | rfl⟩
        · exact Or.inl obs1M_length
        · exact Or.inr ⟨j, Finset.mem_range.mpr hj, (obs1L_length n j).symm⟩
        · exact Or.inr ⟨j, Finset.mem_range.mpr hj, (obs1R_length n j).symm⟩
        · exact Or.inr ⟨j, Finset.mem_range.mpr hj, (obs1L'_length j).symm⟩
        · exact Or.inr ⟨j, Finset.mem_range.mpr hj, (obs1R'_length j).symm⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨obs1M, (hmem_inst _).mpr (Or.inl rfl), obs1M_length⟩
        · exact ⟨obs1L n j, (hmem_inst _).mpr (Or.inr ⟨j, Finset.mem_range.mp hj, Or.inl rfl⟩),
            obs1L_length n j⟩
    rw [numDistinctLengths_eq, hset]
    have h1not : (1 : ℝ) ∉ (Finset.range n).image obs1Len := by
      rw [Finset.mem_image]
      rintro ⟨j, _, hj⟩
      linarith [obs1Len_ge_three j]
    rw [Finset.card_insert_of_notMem h1not, Finset.card_image_of_injective, Finset.card_range]
    · omega
    · intro a b hab
      unfold obs1Len at hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd hab (ne_of_lt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) (by omega)))
      · exact absurd hab (ne_of_gt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) (by omega)))
  -- Step 2: `algSub.run inst = obs1SubState n 0`, cardinality `2 * n`.
  have hSub_run : algSub.run inst = obs1SubState n 0 := by
    have hdisj_top : ¬ (obs1L n (n - 1)).Conflicts (obs1R n (n - 1)) :=
      obs1_left_right_disjoint (obs1L_finish_le n (n - 1)) (obs1R_start_ge n (n - 1))
    have hinit : algSub.run [obs1L n (n - 1), obs1R n (n - 1)] = obs1SubState n (n - 1) := by
      rw [DetMemAlg.run_eq, DetMemAlg.runFrom_cons, algSub_step_of_no_conflict (by simp),
        DetMemAlg.runFrom_cons, algSub_step_of_no_conflict, DetMemAlg.runFrom_nil]
      · ext J
        rw [mem_takeInterval_iff, mem_takeInterval_iff, obs1SubState_mem_iff]
        simp only [Finset.notMem_empty, false_and, or_false]
        rw [hLtop, hRtop]
        constructor
        · rintro (rfl | ⟨rfl, _⟩)
          · exact Or.inr ⟨n - 1, le_rfl, by omega, rfl⟩
          · exact Or.inl ⟨n - 1, le_rfl, by omega, rfl⟩
        · rintro (⟨m, h1, h2, rfl⟩ | ⟨m, h1, h2, rfl⟩)
          · have : m = n - 1 := by omega
            subst this; exact Or.inr ⟨rfl, by rwa [← hLtop, ← hRtop]⟩
          · have : m = n - 1 := by omega
            subst this; exact Or.inl rfl
      · intro J hJ
        rw [mem_takeInterval_iff] at hJ
        rcases hJ with rfl | ⟨hE, _⟩
        · exact hdisj_top
        · exact absurd hE (Finset.notMem_empty _)
    have hstepM : algSub.step (obs1SubState n 0) obs1M = obs1SubState n 0 := by
      apply algSub_step_of_reject
      · refine ⟨obs1L' 0, (obs1SubState_mem_iff n 0 _).mpr (Or.inl ⟨0, le_rfl, hn, rfl⟩),
          obs1M_conflicts_L'0⟩
      · intro J hJ
        rcases (obs1SubState_mem_iff n 0 J).mp hJ with ⟨m, _, _, rfl⟩ | ⟨m, _, _, rfl⟩
        · exact obs1M_not_properSubsumed_left (obs1L'_finish_le m)
        · exact obs1M_not_properSubsumed_right (obs1R'_start_ge m)
    unfold inst obs1Inst
    rw [DetMemAlg.run_append, DetMemAlg.run_append, hinit, obs1SubState_run n (n - 1) (by omega),
      DetMemAlg.runFrom_cons, hstepM, DetMemAlg.runFrom_nil]
  have hSub_card : (obs1SubState n 0).card = 2 * n := by
    have hdisj : Disjoint ((Finset.Ico 0 n).image obs1L') ((Finset.Ico 0 n).image obs1R') := by
      rw [Finset.disjoint_left]
      intro J hL hR
      rw [Finset.mem_image] at hL hR
      rcases hL with ⟨i, _, rfl⟩
      rcases hR with ⟨j, _, heq⟩
      have h1 := obs1L'_finish_le i
      have h2 := obs1R'_start_ge j
      rw [← heq] at h1
      linarith [(obs1R' j).start_lt_finish]
    have hinjL' : Function.Injective obs1L' := by
      intro i j heq
      by_contra hne
      exact obs1L'_disjoint_of_ne hne (heq ▸ HalfOpenInterval.conflicts_self _)
    have hinjR' : Function.Injective obs1R' := mirrorInterval_injective.comp hinjL'
    have hdef : obs1SubState n 0 =
        ((Finset.Ico 0 n).image obs1L') ∪ ((Finset.Ico 0 n).image obs1R') := by
      ext J; rw [obs1SubState_mem_iff, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      simp [eq_comm]
    rw [hdef, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinjL', Finset.card_image_of_injective _ hinjR',
      Nat.card_Ico, Nat.sub_zero]
    omega
  -- Step 3: `algGaray.run inst = {obs1M}`, cardinality `1`.
  have hGaray_run : algGaray.run inst = {obs1M} := by
    have hdisj_top : ¬ (obs1L n (n - 1)).Conflicts (obs1R n (n - 1)) :=
      obs1_left_right_disjoint (obs1L_finish_le n (n - 1)) (obs1R_start_ge n (n - 1))
    have hinit : algGaray.run [obs1L n (n - 1), obs1R n (n - 1)] =
        {obs1L n (n - 1), obs1R n (n - 1)} := by
      rw [DetMemAlg.run_eq, DetMemAlg.runFrom_cons, algGaray_step_of_no_conflict (by simp),
        DetMemAlg.runFrom_cons, algGaray_step_of_no_conflict, DetMemAlg.runFrom_nil]
      · ext J
        rw [mem_takeInterval_iff, mem_takeInterval_iff]
        simp only [Finset.notMem_empty, false_and, or_false, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨rfl, _⟩)
          · exact Or.inr rfl
          · exact Or.inl rfl
        · rintro (rfl | rfl)
          · exact Or.inr ⟨rfl, hdisj_top⟩
          · exact Or.inl rfl
      · intro J hJ
        rw [mem_takeInterval_iff] at hJ
        rcases hJ with rfl | ⟨hE, _⟩
        · exact hdisj_top
        · exact absurd hE (Finset.notMem_empty _)
    have hstepM : algGaray.step {obs1L n 0, obs1R n 0} obs1M = {obs1M} := by
      rw [algGaray_step_of_lt_half]
      · ext J
        rw [mem_takeInterval_iff, Finset.mem_singleton]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨rfl | rfl, hnc⟩)
          · rfl
          · exact absurd (obs1M_conflicts_L0 n) hnc
          · have hcR : (obs1R n 0).Conflicts obs1M := by
              rw [← mirror_obs1M, obs1R, mirrorInterval_conflicts_iff]
              exact obs1M_conflicts_L0 n
            exact absurd hcR hnc
        · rintro rfl; exact Or.inl rfl
      · intro J hJ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
        rcases hJ with rfl | rfl
        · rw [obs1M_length, obs1L_length]; linarith [obs1Len_ge_three 0]
        · rw [obs1M_length, obs1R_length]; linarith [obs1Len_ge_three 0]
    unfold inst obs1Inst
    rw [DetMemAlg.run_append, DetMemAlg.run_append, hinit, obs1Garay_run n (n - 1) (by omega),
      DetMemAlg.runFrom_cons, hstepM, DetMemAlg.runFrom_nil]
  -- Step 4: `optSize inst = 2 * n`.
  have hOpt : optSize inst = 2 * n := by
    apply le_antisymm
    · obtain ⟨S, hS, hScard⟩ := exists_opt_isFeasibleFor inst
      rw [← hScard]
      let bL : ℕ → Finset HalfOpenInterval := fun j ↦
        S.filter (fun I ↦ I = obs1L n j ∨ I = obs1L' j)
      let bR : ℕ → Finset HalfOpenInterval := fun j ↦
        S.filter (fun I ↦ I = obs1R n j ∨ I = obs1R' j)
      have hbL_le : ∀ j, (bL j).card ≤ 1 := by
        intro j
        rw [Finset.card_le_one]
        intro A hA B hB
        rw [Finset.mem_filter] at hA hB
        by_contra hne
        rcases hA.2 with rfl | rfl <;> rcases hB.2 with rfl | rfl
        · exact hne rfl
        · exact hS.feasible.not_conflicts hA.1 hB.1 hne (obs1L_conflicts_L' n j)
        · exact hS.feasible.not_conflicts hA.1 hB.1 hne (obs1L_conflicts_L' n j).symm
        · exact hne rfl
      have hbR_le : ∀ j, (bR j).card ≤ 1 := by
        intro j
        rw [Finset.card_le_one]
        intro A hA B hB
        rw [Finset.mem_filter] at hA hB
        by_contra hne
        have hc : (obs1R n j).Conflicts (obs1R' j) :=
          (mirrorInterval_conflicts_iff _ _).mpr (obs1L_conflicts_L' n j)
        rcases hA.2 with rfl | rfl <;> rcases hB.2 with rfl | rfl
        · exact hne rfl
        · exact hS.feasible.not_conflicts hA.1 hB.1 hne hc
        · exact hS.feasible.not_conflicts hA.1 hB.1 hne hc.symm
        · exact hne rfl
      by_cases hM : obs1M ∈ S
      · have hbL0 : bL 0 = ∅ := by
          ext I; simp only [bL, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hIS hI
          rcases hI with rfl | rfl
          · exact hS.feasible.not_conflicts hIS hM
              (fun h ↦ by
                have := congrArg HalfOpenInterval.length h
                rw [obs1L_length, obs1M_length] at this; linarith [obs1Len_ge_three 0])
              (obs1M_conflicts_L0 n)
          · exact hS.feasible.not_conflicts hIS hM
              (fun h ↦ by
                have := congrArg HalfOpenInterval.length h
                rw [obs1L'_length, obs1M_length] at this; linarith [obs1Len_ge_three 0])
              obs1M_conflicts_L'0
        have hbR0 : bR 0 = ∅ := by
          ext I; simp only [bR, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hIS hI
          rcases hI with rfl | rfl
          · have hc : (obs1R n 0).Conflicts obs1M := by
              rw [← mirror_obs1M, obs1R, mirrorInterval_conflicts_iff]; exact obs1M_conflicts_L0 n
            exact hS.feasible.not_conflicts hIS hM
              (fun h ↦ by
                have := congrArg HalfOpenInterval.length h
                rw [obs1R_length, obs1M_length] at this; linarith [obs1Len_ge_three 0])
              hc
          · have hc : (obs1R' 0).Conflicts obs1M := by
              rw [← mirror_obs1M, obs1R', mirrorInterval_conflicts_iff]; exact obs1M_conflicts_L'0
            exact hS.feasible.not_conflicts hIS hM
              (fun h ↦ by
                have := congrArg HalfOpenInterval.length h
                rw [obs1R'_length, obs1M_length] at this; linarith [obs1Len_ge_three 0])
              hc
        have hcov : S ⊆ insert obs1M
            (((Finset.Ico 1 n).biUnion bL) ∪ ((Finset.Ico 1 n).biUnion bR)) := by
          intro I hIS
          rw [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
          rcases (hmem_inst I).mp (hS.mem hIS) with rfl | ⟨j, hj, hI⟩
          · exact Or.inl rfl
          · by_cases hj0 : j = 0
            · subst hj0
              rcases hI with rfl | rfl | rfl | rfl
              · have hm : obs1L n 0 ∈ bL 0 := Finset.mem_filter.mpr ⟨hIS, Or.inl rfl⟩
                rw [hbL0] at hm; exact absurd hm (Finset.notMem_empty _)
              · have hm : obs1R n 0 ∈ bR 0 := Finset.mem_filter.mpr ⟨hIS, Or.inl rfl⟩
                rw [hbR0] at hm; exact absurd hm (Finset.notMem_empty _)
              · have hm : obs1L' 0 ∈ bL 0 := Finset.mem_filter.mpr ⟨hIS, Or.inr rfl⟩
                rw [hbL0] at hm; exact absurd hm (Finset.notMem_empty _)
              · have hm : obs1R' 0 ∈ bR 0 := Finset.mem_filter.mpr ⟨hIS, Or.inr rfl⟩
                rw [hbR0] at hm; exact absurd hm (Finset.notMem_empty _)
            · rcases hI with rfl | rfl | rfl | rfl
              · exact Or.inr (Or.inl ⟨j, Finset.mem_Ico.mpr ⟨by omega, hj⟩,
                  Finset.mem_filter.mpr ⟨hIS, Or.inl rfl⟩⟩)
              · exact Or.inr (Or.inr ⟨j, Finset.mem_Ico.mpr ⟨by omega, hj⟩,
                  Finset.mem_filter.mpr ⟨hIS, Or.inl rfl⟩⟩)
              · exact Or.inr (Or.inl ⟨j, Finset.mem_Ico.mpr ⟨by omega, hj⟩,
                  Finset.mem_filter.mpr ⟨hIS, Or.inr rfl⟩⟩)
              · exact Or.inr (Or.inr ⟨j, Finset.mem_Ico.mpr ⟨by omega, hj⟩,
                  Finset.mem_filter.mpr ⟨hIS, Or.inr rfl⟩⟩)
        have hcardL : ((Finset.Ico 1 n).biUnion bL).card ≤ n - 1 := by
          refine le_trans Finset.card_biUnion_le ?_
          calc
            ∑ j ∈ Finset.Ico 1 n, (bL j).card ≤ ∑ _j ∈ Finset.Ico 1 n, 1 :=
              Finset.sum_le_sum (fun j _ ↦ hbL_le j)
            _ = n - 1 := by simp [Nat.card_Ico]
        have hcardR : ((Finset.Ico 1 n).biUnion bR).card ≤ n - 1 := by
          refine le_trans Finset.card_biUnion_le ?_
          calc
            ∑ j ∈ Finset.Ico 1 n, (bR j).card ≤ ∑ _j ∈ Finset.Ico 1 n, 1 :=
              Finset.sum_le_sum (fun j _ ↦ hbR_le j)
            _ = n - 1 := by simp [Nat.card_Ico]
        have hle := le_trans (Finset.card_le_card hcov)
          (le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right
              (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hcardL hcardR)) 1))
        omega
      · have hcov : S ⊆ ((Finset.range n).biUnion bL) ∪ ((Finset.range n).biUnion bR) := by
          intro I hIS
          rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
          rcases (hmem_inst I).mp (hS.mem hIS) with rfl | ⟨j, hj, hI⟩
          · exact absurd hIS hM
          · rcases hI with rfl | rfl | rfl | rfl
            · exact Or.inl ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hIS, Or.inl rfl⟩⟩
            · exact Or.inr ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hIS, Or.inl rfl⟩⟩
            · exact Or.inl ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hIS, Or.inr rfl⟩⟩
            · exact Or.inr ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hIS, Or.inr rfl⟩⟩
        have hcardL : ((Finset.range n).biUnion bL).card ≤ n := by
          refine le_trans Finset.card_biUnion_le ?_
          calc
            ∑ j ∈ Finset.range n, (bL j).card ≤ ∑ _j ∈ Finset.range n, 1 :=
              Finset.sum_le_sum (fun j _ ↦ hbL_le j)
            _ = n := by simp
        have hcardR : ((Finset.range n).biUnion bR).card ≤ n := by
          refine le_trans Finset.card_biUnion_le ?_
          calc
            ∑ j ∈ Finset.range n, (bR j).card ≤ ∑ _j ∈ Finset.range n, 1 :=
              Finset.sum_le_sum (fun j _ ↦ hbR_le j)
            _ = n := by simp
        have hle := le_trans (Finset.card_le_card hcov)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hcardL hcardR))
        omega
    · have hfe := algSub.run_isFeasibleFor inst
      have hcard := card_le_optSize_of_isFeasibleFor hfe
      rwa [hSub_run, hSub_card] at hcard
  refine ⟨inst, hlen, by omega, ?_, ?_⟩
  · rw [hSub_run, hSub_card]; omega
  · rw [hGaray_run, Finset.card_singleton]

/-! ### Observation 2: `algSub` gets CR `2k` while `algGaray` gets CR `1` (`main.tex:558-607`) -/

private noncomputable def obs2W (k j : ℕ) : ℝ := (4 : ℝ) ^ (k - j)

private theorem obs2W_ge_four {k j : ℕ} (hj : j < k) : (4 : ℝ) ≤ obs2W k j := by
  unfold obs2W
  have h1 : 1 ≤ k - j := by omega
  have hpow : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (k - j) := pow_le_pow_right₀ (by norm_num) h1
  simpa using hpow

private theorem obs2W_step {k i j : ℕ} (hij : i < j) (hj : j < k) :
    4 * obs2W k j ≤ obs2W k i := by
  unfold obs2W
  have hle : k - j + 1 ≤ k - i := by omega
  have hpow : (4 : ℝ) ^ (k - j + 1) ≤ (4 : ℝ) ^ (k - i) := pow_le_pow_right₀ (by norm_num) hle
  rw [pow_succ'] at hpow
  exact hpow

private noncomputable def obs2L (k j : ℕ) : HalfOpenInterval where
  start := -obs2W k j
  finish := obs2W k j
  start_lt_finish := by
    unfold obs2W
    have hpos : (0 : ℝ) < (4 : ℝ) ^ (k - j) := by positivity
    linarith

private noncomputable def obs2Rleft (k j : ℕ) : HalfOpenInterval where
  start := -obs2W k j - 1 / 2
  finish := -obs2W k j + 1 / 2
  start_lt_finish := by linarith

private noncomputable def obs2Rright (k j : ℕ) : HalfOpenInterval where
  start := obs2W k j - 1 / 2
  finish := obs2W k j + 1 / 2
  start_lt_finish := by linarith

private theorem obs2L_length (k j : ℕ) : (obs2L k j).length = 2 * obs2W k j := by
  rw [HalfOpenInterval.length_eq]; unfold obs2L; ring

private theorem obs2Rleft_length (k j : ℕ) : (obs2Rleft k j).length = 1 := by
  rw [HalfOpenInterval.length_eq]; unfold obs2Rleft; ring

private theorem obs2Rright_length (k j : ℕ) : (obs2Rright k j).length = 1 := by
  rw [HalfOpenInterval.length_eq]; unfold obs2Rright; ring

private theorem obs2L_properSubsumes {k i j : ℕ} (hij : i < j) (hj : j < k) :
    (obs2L k i).ProperSubsumes (obs2L k j) := by
  rw [HalfOpenInterval.properSubsumes_iff, obs2L_length, obs2L_length]
  unfold obs2L
  have h4 := obs2W_step hij hj
  have hpos := obs2W_ge_four hj
  refine ⟨by linarith, by linarith, by linarith⟩

private theorem obs2L_conflicts_Rleft {k j : ℕ} (hj : j < k) :
    (obs2L k j).Conflicts (obs2Rleft k j) := by
  rw [HalfOpenInterval.conflicts_iff]
  unfold obs2L obs2Rleft
  have h4 := obs2W_ge_four hj
  constructor <;> linarith

private theorem obs2L_conflicts_Rright {k j : ℕ} (hj : j < k) :
    (obs2L k j).Conflicts (obs2Rright k j) := by
  rw [HalfOpenInterval.conflicts_iff]
  unfold obs2L obs2Rright
  have h4 := obs2W_ge_four hj
  constructor <;> linarith

private theorem obs2L_not_properSubsumes_Rleft (k j : ℕ) :
    ¬ (obs2L k j).ProperSubsumes (obs2Rleft k j) := by
  rw [HalfOpenInterval.properSubsumes_iff]
  rintro ⟨h1, _, _⟩
  unfold obs2L obs2Rleft at h1
  linarith

private theorem obs2L_not_properSubsumes_Rright (k j : ℕ) :
    ¬ (obs2L k j).ProperSubsumes (obs2Rright k j) := by
  rw [HalfOpenInterval.properSubsumes_iff]
  rintro ⟨_, h2, _⟩
  unfold obs2L obs2Rright at h2
  linarith

private theorem obs2_Rleft_Rright_disjoint {k i j : ℕ} (hi : i < k) (hj : j < k) :
    ¬ (obs2Rleft k i).Conflicts (obs2Rright k j) := by
  apply HalfOpenInterval.not_conflicts_of_finish_le_start
  unfold obs2Rleft obs2Rright
  linarith [obs2W_ge_four hi, obs2W_ge_four hj]

private theorem obs2_Rleft_disjoint_of_lt {k i j : ℕ} (hij : i < j) (hj : j < k) :
    ¬ (obs2Rleft k i).Conflicts (obs2Rleft k j) := by
  apply HalfOpenInterval.not_conflicts_of_finish_le_start
  unfold obs2Rleft
  linarith [obs2W_step hij hj, obs2W_ge_four hj]

private theorem obs2_Rright_disjoint_of_lt {k i j : ℕ} (hij : i < j) (hj : j < k) :
    ¬ (obs2Rright k j).Conflicts (obs2Rright k i) := by
  apply HalfOpenInterval.not_conflicts_of_finish_le_start
  unfold obs2Rright
  linarith [obs2W_step hij hj, obs2W_ge_four hj]

private theorem obs2_Rleft_disjoint_L_of_lt {k i j : ℕ} (hij : i < j) (hj : j < k) :
    ¬ (obs2Rleft k i).Conflicts (obs2L k j) := by
  apply HalfOpenInterval.not_conflicts_of_finish_le_start
  unfold obs2Rleft obs2L
  linarith [obs2W_step hij hj, obs2W_ge_four hj]

private theorem obs2_Rright_disjoint_L_of_lt {k i j : ℕ} (hij : i < j) (hj : j < k) :
    ¬ (obs2L k j).Conflicts (obs2Rright k i) := by
  apply HalfOpenInterval.not_conflicts_of_finish_le_start
  unfold obs2Rright obs2L
  linarith [obs2W_step hij hj, obs2W_ge_four hj]

/-- First `t` stages `[L 0, Rleft 0, Rright 0, ..., L (t-1), Rleft (t-1), Rright (t-1)]` of
Observation 2 (`main.tex:558-607`, Figure `fig:azar-fig`). -/
private noncomputable def obs2Prefix (k : ℕ) : ℕ → List HalfOpenInterval
  | 0 => []
  | t + 1 => obs2Prefix k t ++ [obs2L k t, obs2Rleft k t, obs2Rright k t]

private theorem obs2Prefix_zero (k : ℕ) : obs2Prefix k 0 = [] := rfl

private theorem obs2Prefix_succ (k t : ℕ) :
    obs2Prefix k (t + 1) = obs2Prefix k t ++ [obs2L k t, obs2Rleft k t, obs2Rright k t] := rfl

private noncomputable def obs2GarayState (k t : ℕ) : Finset HalfOpenInterval := by
  classical
  exact ((Finset.range t).image (obs2Rleft k)) ∪ ((Finset.range t).image (obs2Rright k))

private theorem obs2GarayState_mem_iff (k t : ℕ) (J : HalfOpenInterval) :
    J ∈ obs2GarayState k t ↔
      (∃ i < t, J = obs2Rleft k i) ∨ (∃ i < t, J = obs2Rright k i) := by
  classical
  unfold obs2GarayState
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

/-- Observation 2 (`main.tex:558-607`, Figure `fig:azar-fig`): for every `k ≥ 1`, there exists an
instance with `OPT = 2k` (and `k + 1` distinct lengths) on which `algSub` outputs `1` interval
(competitive ratio `2k`) while `algGaray` outputs `2k` intervals (competitive ratio `1`). -/
public theorem observation_sub_2k_garay_1 {k : ℕ} (hk : 1 ≤ k) :
    ∃ inst : List HalfOpenInterval,
      optSize inst = 2 * k ∧
      (algSub.run inst).card = 1 ∧
      (algGaray.run inst).card = 2 * k := by
  classical
  let inst := obs2Prefix k k
  -- Step 1: `algSub.run (obs2Prefix k (t + 1)) = {obs2L k t}` for all `t < k`.
  have hSub_run : ∀ t < k, algSub.run (obs2Prefix k (t + 1)) = {obs2L k t} := by
    intro t ht
    induction t with
    | zero =>
      rw [obs2Prefix_succ, obs2Prefix_zero, List.nil_append]
      have h1 : algSub.step ∅ (obs2L k 0) = {obs2L k 0} := by
        rw [algSub_step_of_no_conflict (by simp)]
        ext J; rw [mem_takeInterval_iff, Finset.mem_singleton]
        simp only [Finset.notMem_empty, false_and, or_false]
      have h2 : algSub.step {obs2L k 0} (obs2Rleft k 0) = {obs2L k 0} := by
        apply algSub_step_of_reject
        · exact ⟨obs2L k 0, Finset.mem_singleton_self _, obs2L_conflicts_Rleft ht⟩
        · intro J hJ; rw [Finset.mem_singleton.mp hJ]; exact obs2L_not_properSubsumes_Rleft k 0
      have h3 : algSub.step {obs2L k 0} (obs2Rright k 0) = {obs2L k 0} := by
        apply algSub_step_of_reject
        · exact ⟨obs2L k 0, Finset.mem_singleton_self _, obs2L_conflicts_Rright ht⟩
        · intro J hJ; rw [Finset.mem_singleton.mp hJ]; exact obs2L_not_properSubsumes_Rright k 0
      rw [DetMemAlg.run_eq, DetMemAlg.runFrom_cons, h1, DetMemAlg.runFrom_cons, h2,
        DetMemAlg.runFrom_cons, h3, DetMemAlg.runFrom_nil]
    | succ m ih =>
      have hm : m < k := by omega
      have hprev := ih hm
      have h1 : algSub.step {obs2L k m} (obs2L k (m + 1)) = {obs2L k (m + 1)} := by
        ext J
        rw [algSub_step_of_properSubsumes (isFeasible_singleton _) (Finset.mem_singleton_self _)
          (obs2L_properSubsumes (Nat.lt_succ_self m) ht), Finset.mem_singleton]
        simp only [Finset.mem_singleton, and_not_self, or_false]
      have h2 : algSub.step {obs2L k (m + 1)} (obs2Rleft k (m + 1)) = {obs2L k (m + 1)} := by
        apply algSub_step_of_reject
        · exact ⟨obs2L k (m + 1), Finset.mem_singleton_self _, obs2L_conflicts_Rleft ht⟩
        · intro J hJ; rw [Finset.mem_singleton.mp hJ]
          exact obs2L_not_properSubsumes_Rleft k (m + 1)
      have h3 : algSub.step {obs2L k (m + 1)} (obs2Rright k (m + 1)) = {obs2L k (m + 1)} := by
        apply algSub_step_of_reject
        · exact ⟨obs2L k (m + 1), Finset.mem_singleton_self _, obs2L_conflicts_Rright ht⟩
        · intro J hJ; rw [Finset.mem_singleton.mp hJ]
          exact obs2L_not_properSubsumes_Rright k (m + 1)
      rw [obs2Prefix_succ, DetMemAlg.run_append, hprev, DetMemAlg.runFrom_cons, h1,
        DetMemAlg.runFrom_cons, h2, DetMemAlg.runFrom_cons, h3, DetMemAlg.runFrom_nil]
  -- Step 2: `algGaray.run (obs2Prefix k t) = obs2GarayState k t` for all `t ≤ k`.
  have hGaray_run : ∀ t ≤ k, algGaray.run (obs2Prefix k t) = obs2GarayState k t := by
    intro t ht
    induction t with
    | zero =>
      rw [obs2Prefix_zero, DetMemAlg.run_nil]
      ext J; rw [obs2GarayState_mem_iff]; simp
    | succ m ih =>
      have hm : m < k := by omega
      have hprev := ih (by omega)
      have hno1 : ∀ J ∈ obs2GarayState k m, ¬ J.Conflicts (obs2L k m) := by
        intro J hJ
        rcases (obs2GarayState_mem_iff k m J).mp hJ with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · exact obs2_Rleft_disjoint_L_of_lt hi hm
        · exact fun hc ↦ obs2_Rright_disjoint_L_of_lt hi hm hc.symm
      have h1 : algGaray.step (obs2GarayState k m) (obs2L k m) =
          insert (obs2L k m) (obs2GarayState k m) := by
        rw [algGaray_step_of_no_conflict hno1]
        ext J
        rw [mem_takeInterval_iff, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr h2.1),
          fun h ↦ h.elim Or.inl (fun hJ ↦ Or.inr ⟨hJ, hno1 J hJ⟩)⟩
      have h2 : algGaray.step (insert (obs2L k m) (obs2GarayState k m)) (obs2Rleft k m) =
          insert (obs2Rleft k m) (obs2GarayState k m) := by
        have hdisj_prev : ∀ J ∈ obs2GarayState k m, ¬ J.Conflicts (obs2Rleft k m) := by
          intro J hJ
          rcases (obs2GarayState_mem_iff k m J).mp hJ with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
          · exact obs2_Rleft_disjoint_of_lt hi hm
          · exact fun hc ↦ obs2_Rleft_Rright_disjoint hm (by omega) hc.symm
        rw [algGaray_step_of_lt_half]
        · ext J
          rw [mem_takeInterval_iff, Finset.mem_insert, Finset.mem_insert]
          constructor
          · rintro (rfl | ⟨rfl | hJ, hnc⟩)
            · exact Or.inl rfl
            · exact absurd (obs2L_conflicts_Rleft hm) hnc
            · exact Or.inr hJ
          · rintro (rfl | hJ)
            · exact Or.inl rfl
            · exact Or.inr ⟨Or.inr hJ, hdisj_prev J hJ⟩
        · intro J hJ hc
          rw [Finset.mem_insert] at hJ
          rcases hJ with rfl | hJ
          · rw [obs2Rleft_length, obs2L_length]; linarith [obs2W_ge_four hm]
          · exact absurd hc (hdisj_prev J hJ)
      have h3 : algGaray.step (insert (obs2Rleft k m) (obs2GarayState k m)) (obs2Rright k m) =
          obs2GarayState k (m + 1) := by
        have hno : ∀ J ∈ insert (obs2Rleft k m) (obs2GarayState k m),
            ¬ J.Conflicts (obs2Rright k m) := by
          intro J hJ
          rw [Finset.mem_insert] at hJ
          rcases hJ with rfl | hJ
          · exact obs2_Rleft_Rright_disjoint hm hm
          · rcases (obs2GarayState_mem_iff k m J).mp hJ with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
            · exact obs2_Rleft_Rright_disjoint (by omega) hm
            · exact fun hc ↦ obs2_Rright_disjoint_of_lt hi hm hc.symm
        rw [algGaray_step_of_no_conflict hno]
        ext J
        rw [mem_takeInterval_iff, Finset.mem_insert, obs2GarayState_mem_iff, obs2GarayState_mem_iff]
        constructor
        · rintro (rfl | ⟨rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, _⟩)
          · exact Or.inr ⟨m, Nat.lt_succ_self m, rfl⟩
          · exact Or.inl ⟨m, Nat.lt_succ_self m, rfl⟩
          · exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
        · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
          · by_cases him : i = m
            · subst him; exact Or.inr ⟨Or.inl rfl, hno _ (Finset.mem_insert_self _ _)⟩
            · have hmem : obs2Rleft k i ∈ obs2GarayState k m :=
                (obs2GarayState_mem_iff k m _).mpr (Or.inl ⟨i, by omega, rfl⟩)
              exact Or.inr ⟨Or.inr (Or.inl ⟨i, by omega, rfl⟩),
                hno _ (Finset.mem_insert_of_mem hmem)⟩
          · by_cases him : i = m
            · subst him; exact Or.inl rfl
            · have hmem : obs2Rright k i ∈ obs2GarayState k m :=
                (obs2GarayState_mem_iff k m _).mpr (Or.inr ⟨i, by omega, rfl⟩)
              exact Or.inr ⟨Or.inr (Or.inr ⟨i, by omega, rfl⟩),
                hno _ (Finset.mem_insert_of_mem hmem)⟩
      rw [obs2Prefix_succ, DetMemAlg.run_append, hprev, DetMemAlg.runFrom_cons, h1,
        DetMemAlg.runFrom_cons, h2, DetMemAlg.runFrom_cons, h3, DetMemAlg.runFrom_nil]
  have hGaray_card : (obs2GarayState k k).card = 2 * k := by
    have hdisj : Disjoint ((Finset.range k).image (obs2Rleft k))
        ((Finset.range k).image (obs2Rright k)) := by
      rw [Finset.disjoint_left]
      intro J hL hR
      rw [Finset.mem_image] at hL hR
      rcases hL with ⟨i, hi, rfl⟩
      rcases hR with ⟨j, hj, heq⟩
      exact obs2_Rleft_Rright_disjoint (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
        (heq ▸ HalfOpenInterval.conflicts_self _)
    have hinjL : Set.InjOn (obs2Rleft k) (Finset.range k : Set ℕ) := by
      intro i hi j hj heq
      by_contra hne
      have hi' : i < k := Finset.mem_range.mp hi
      have hj' : j < k := Finset.mem_range.mp hj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact obs2_Rleft_disjoint_of_lt hlt hj' (heq ▸ HalfOpenInterval.conflicts_self _)
      · exact obs2_Rleft_disjoint_of_lt hgt hi' (heq.symm ▸ HalfOpenInterval.conflicts_self _)
    have hinjR : Set.InjOn (obs2Rright k) (Finset.range k : Set ℕ) := by
      intro i hi j hj heq
      by_contra hne
      have hi' : i < k := Finset.mem_range.mp hi
      have hj' : j < k := Finset.mem_range.mp hj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact obs2_Rright_disjoint_of_lt hlt hj' (heq.symm ▸ HalfOpenInterval.conflicts_self _)
      · exact obs2_Rright_disjoint_of_lt hgt hi' (heq ▸ HalfOpenInterval.conflicts_self _)
    have hdef : obs2GarayState k k =
        ((Finset.range k).image (obs2Rleft k)) ∪ ((Finset.range k).image (obs2Rright k)) := by
      ext J; rw [obs2GarayState_mem_iff, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      simp [Finset.mem_range, eq_comm]
    rw [hdef, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinjL,
      Finset.card_image_of_injOn hinjR, Finset.card_range]
    omega
  -- Step 3: `optSize inst = 2 * k`.
  have hmem_prefix : ∀ (t : ℕ) (I : HalfOpenInterval),
      I ∈ obs2Prefix k t ↔ ∃ j < t, I = obs2L k j ∨ I = obs2Rleft k j ∨ I = obs2Rright k j := by
    intro t I
    induction t with
    | zero => simp [obs2Prefix_zero]
    | succ m ih =>
      rw [obs2Prefix_succ]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
      constructor
      · rintro (⟨j, hj, h⟩ | (rfl | rfl | rfl))
        · exact ⟨j, Nat.lt_succ_of_lt hj, h⟩
        · exact ⟨m, Nat.lt_succ_self m, Or.inl rfl⟩
        · exact ⟨m, Nat.lt_succ_self m, Or.inr (Or.inl rfl)⟩
        · exact ⟨m, Nat.lt_succ_self m, Or.inr (Or.inr rfl)⟩
      · rintro ⟨j, hj, h⟩
        by_cases hjm : j = m
        · subst hjm; exact Or.inr h
        · exact Or.inl ⟨j, by omega, h⟩
  have hOpt : optSize inst = 2 * k := by
    apply le_antisymm
    · obtain ⟨S, hS, hScard⟩ := exists_opt_isFeasibleFor inst
      rw [← hScard]
      let stage : ℕ → Finset HalfOpenInterval := fun j ↦
        S.filter (fun I ↦ I = obs2L k j ∨ I = obs2Rleft k j ∨ I = obs2Rright k j)
      have hstage_le : ∀ j < k, (stage j).card ≤ 2 := by
        intro j hj
        by_cases hLj : obs2L k j ∈ S
        · have hsub : stage j ⊆ {obs2L k j} := by
            intro I hI
            rw [Finset.mem_singleton]
            rw [Finset.mem_filter] at hI
            rcases hI.2 with rfl | rfl | rfl
            · rfl
            · exact absurd (obs2L_conflicts_Rleft hj).symm
                (hS.feasible.not_conflicts hI.1 hLj
                  (fun h ↦ by
                    have := congrArg HalfOpenInterval.length h
                    rw [obs2Rleft_length, obs2L_length] at this
                    linarith [obs2W_ge_four hj]))
            · exact absurd (obs2L_conflicts_Rright hj).symm
                (hS.feasible.not_conflicts hI.1 hLj
                  (fun h ↦ by
                    have := congrArg HalfOpenInterval.length h
                    rw [obs2Rright_length, obs2L_length] at this
                    linarith [obs2W_ge_four hj]))
          exact le_trans (Finset.card_le_card hsub) (by simp)
        · have hsub : stage j ⊆ {obs2Rleft k j, obs2Rright k j} := by
            intro I hI
            rw [Finset.mem_filter] at hI
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hI.2 with rfl | rfl | rfl
            · exact absurd hI.1 hLj
            · exact Or.inl rfl
            · exact Or.inr rfl
          exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
      have hcov : S ⊆ (Finset.range k).biUnion stage := by
        intro I hIS
        rw [Finset.mem_biUnion]
        obtain ⟨j, hj, hI⟩ := (hmem_prefix k I).mp (hS.mem hIS)
        exact ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hIS, hI⟩⟩
      refine le_trans (Finset.card_le_card hcov) (le_trans Finset.card_biUnion_le ?_)
      calc
        ∑ j ∈ Finset.range k, (stage j).card ≤ ∑ _j ∈ Finset.range k, 2 :=
          Finset.sum_le_sum (fun j hj ↦ hstage_le j (Finset.mem_range.mp hj))
        _ = 2 * k := by simp [mul_comm]
    · have hfe := algGaray.run_isFeasibleFor inst
      have hcard := card_le_optSize_of_isFeasibleFor hfe
      rwa [hGaray_run k le_rfl, hGaray_card] at hcard
  refine ⟨inst, hOpt, ?_, ?_⟩
  · have hkeq : k = (k - 1) + 1 := by omega
    have hrun := hSub_run (k - 1) (by omega)
    rw [← hkeq] at hrun
    rw [hrun, Finset.card_singleton]
  · rw [hGaray_run k le_rfl, hGaray_card]

end Papers.arxiv_2303_06127

end
