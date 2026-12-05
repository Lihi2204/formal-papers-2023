module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kin Cheong Sou, Henrik Sandberg, "Resilient
   Scheduling of Control Software Updates in Radial Power Distribution Systems",
   arXiv:2307.12277 (v1), https://arxiv.org/abs/2307.12277v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2307_12277.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal DistFlow Bounds, Algorithm 1 Fixed-Point Iteration, and Monotone Convergence

Formalizes Section III-B, Appendix B, and Section V-B of Kin Cheong Sou and Henrik Sandberg,
*Resilient Scheduling of Control Software Updates in Radial Power Distribution Systems*
(`arXiv:2307.12277v1`), under standard Lean axioms.

## Source correspondence

- `\label{subsec:vlb_iub}`, `\label{opt:vi_bounds_I}`
  (`main.tex` L262–270, L714–723): operating-regime voltage and current sets `slotVoltageSetOn`
  and `slotCurrentSetOn`, bounds `slotNuLowerOn`, `slotNuUpperOn`, `slotEllUpperOn`, `nuLowerOn`,
  `ellUpperOn`, boundedness, and Kirchhoff's Current Law explicit upper bound
  `ellUpperOn_le_of_pos_floor`.
- `\label{eqn:FP_vi}`, `\label{eqn:FP_vi1}` (`main.tex` L301–316): `isLeast_fpRadicand`,
  `isFixedPointVI_isGreatest_upper`, and `isFixedPointVI_ge_distflow_rhs`.
- `\label{alg:fixed_point}`, Appendix B (`main.tex` L271–321,
  L907–947): `fpStepV_le_sqrt_nuLowerOn`, `sqrt_ellUpperOn_le_fpStepI`, `fpIter_bounds_on`, and
  squared corollaries.
- Post-fixed initialization and monotone convergence: `IsPostFixedVI`, `fpIter_fst_monotone`,
  `fpIter_snd_antitone`, and
  `exists_tendsto_isFixedPointVI_of_isPostFixedVI`.
- `\label{subsec:bound_quality}` (`main.tex` L664–671): `worstLosslessInjection`,
  `worstLosslessInjection_mem_failureInjectionSet`, and `online_bound_error_sandwich_on`.

## Formalization Notes

- Proposition 1 (`\label{thm:fixed_point}`, `main.tex` L317–319, L935–946) tacitly requires
  positive voltage iterates `0 < v^k` (and a normal-operation voltage floor when bounding the
  radicand of `v^1` across unconstrained low-voltage DistFlow branches): backed by the rational
  2-bus counterexamples `fpIter_neg_vInit_counterexample_on` and
  `unconstrained_voltage_collapse_radicand_neg_on`.
-/

public section

namespace Papers.arxiv_2307_12277

open Matrix Optimization

/-! ### 1. Operating-Regime Slot and Universal DistFlow Bounds -/

/-- Positive-voltage DistFlow squared nodal voltages `ν n` achievable under `S(I)` in the
operating regime `∀ m, 0 < ν m ∧ νFloor m ≤ ν m`. Setting `νFloor = 0` recovers the unconstrained
positive-voltage set. -/
def slotVoltageSetOn {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : Set ℝ :=
  {νn : ℝ | ∃ p q P Q ν l : Fin N → ℝ,
    (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I ∧
      (∀ m : Fin N, 0 < ν m ∧ νFloor m ≤ ν m) ∧
      IsRadialDistFlow T v₀ r x p q P Q ν l ∧ ν n = νn}

/-- Unapplied definition of `slotVoltageSetOn`. -/
theorem slotVoltageSetOn_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n =
      {νn : ℝ | ∃ p q P Q ν l : Fin N → ℝ,
        (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I ∧
          (∀ m : Fin N, 0 < ν m ∧ νFloor m ≤ ν m) ∧
          IsRadialDistFlow T v₀ r x p q P Q ν l ∧ ν n = νn} := by rfl

/-- Membership characterization for `slotVoltageSetOn`. -/
@[simp, grind =]
theorem mem_slotVoltageSetOn_iff {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x pL qL pGNom qGNom C νFloor : Fin N → ℝ} {I : Finset (Fin N)} {n : Fin N} {νn : ℝ} :
    νn ∈ slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n ↔
      ∃ p q P Q ν l : Fin N → ℝ,
        (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I ∧
          (∀ m : Fin N, 0 < ν m ∧ νFloor m ≤ ν m) ∧
          IsRadialDistFlow T v₀ r x p q P Q ν l ∧ ν n = νn := by rfl

/-- Positive-voltage DistFlow squared branch currents `l n` achievable under `S(I)` in the
operating regime `∀ m, 0 < ν m ∧ νFloor m ≤ ν m`. -/
def slotCurrentSetOn {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : Set ℝ :=
  {ln : ℝ | ∃ p q P Q ν l : Fin N → ℝ,
    (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I ∧
      (∀ m : Fin N, 0 < ν m ∧ νFloor m ≤ ν m) ∧
      IsRadialDistFlow T v₀ r x p q P Q ν l ∧ l n = ln}

/-- Unapplied definition of `slotCurrentSetOn`. -/
theorem slotCurrentSetOn_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotCurrentSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n =
      {ln : ℝ | ∃ p q P Q ν l : Fin N → ℝ,
        (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I ∧
          (∀ m : Fin N, 0 < ν m ∧ νFloor m ≤ ν m) ∧
          IsRadialDistFlow T v₀ r x p q P Q ν l ∧ l n = ln} := by rfl

/-- Membership characterization for `slotCurrentSetOn`. -/
@[simp, grind =]
theorem mem_slotCurrentSetOn_iff {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x pL qL pGNom qGNom C νFloor : Fin N → ℝ} {I : Finset (Fin N)} {n : Fin N} {ln : ℝ} :
    ln ∈ slotCurrentSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n ↔
      ∃ p q P Q ν l : Fin N → ℝ,
        (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I ∧
          (∀ m : Fin N, 0 < ν m ∧ νFloor m ≤ ν m) ∧
          IsRadialDistFlow T v₀ r x p q P Q ν l ∧ l n = ln := by rfl

/-- Operating-regime slot squared voltage lower bound. -/
noncomputable def slotNuLowerOn {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  sInf (slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n)

/-- Unapplied definition of `slotNuLowerOn`. -/
theorem slotNuLowerOn_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) :
    slotNuLowerOn T v₀ r x pL qL pGNom qGNom C νFloor I =
      fun n ↦ sInf (slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n) := by rfl

/-- Coordinate evaluation of `slotNuLowerOn`. -/
@[simp]
theorem slotNuLowerOn_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotNuLowerOn T v₀ r x pL qL pGNom qGNom C νFloor I n =
      sInf (slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n) := by rfl

/-- Operating-regime slot squared voltage upper bound. -/
noncomputable def slotNuUpperOn {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  sSup (slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n)

/-- Unapplied definition of `slotNuUpperOn`. -/
theorem slotNuUpperOn_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) :
    slotNuUpperOn T v₀ r x pL qL pGNom qGNom C νFloor I =
      fun n ↦ sSup (slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n) := by rfl

/-- Coordinate evaluation of `slotNuUpperOn`. -/
@[simp]
theorem slotNuUpperOn_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotNuUpperOn T v₀ r x pL qL pGNom qGNom C νFloor I n =
      sSup (slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n) := by rfl

/-- Operating-regime slot squared branch current upper bound. -/
noncomputable def slotEllUpperOn {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  sSup (slotCurrentSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n)

/-- Unapplied definition of `slotEllUpperOn`. -/
theorem slotEllUpperOn_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) :
    slotEllUpperOn T v₀ r x pL qL pGNom qGNom C νFloor I =
      fun n ↦ sSup (slotCurrentSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n) := by rfl

/-- Coordinate evaluation of `slotEllUpperOn`. -/
@[simp]
theorem slotEllUpperOn_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotEllUpperOn T v₀ r x pL qL pGNom qGNom C νFloor I n =
      sSup (slotCurrentSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n) := by rfl

/-- Universal operating-regime squared voltage lower bound across all inverter-feasible
injections. -/
noncomputable def nuLowerOn {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C νFloor : Fin N → ℝ) (n : Fin N) : ℝ :=
  slotNuLowerOn T v₀ r x pL qL 0 0 C νFloor Finset.univ n

/-- Unapplied definition of `nuLowerOn`. -/
theorem nuLowerOn_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C νFloor : Fin N → ℝ) :
    nuLowerOn T v₀ r x pL qL C νFloor =
      slotNuLowerOn T v₀ r x pL qL 0 0 C νFloor Finset.univ := by rfl

/-- Coordinate evaluation of `nuLowerOn`. -/
@[simp]
theorem nuLowerOn_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C νFloor : Fin N → ℝ) (n : Fin N) :
    nuLowerOn T v₀ r x pL qL C νFloor n =
      slotNuLowerOn T v₀ r x pL qL 0 0 C νFloor Finset.univ n := by rfl

/-- Universal operating-regime squared branch current upper bound across all inverter-feasible
injections. -/
noncomputable def ellUpperOn {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C νFloor : Fin N → ℝ) (n : Fin N) : ℝ :=
  slotEllUpperOn T v₀ r x pL qL 0 0 C νFloor Finset.univ n

/-- Unapplied definition of `ellUpperOn`. -/
theorem ellUpperOn_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C νFloor : Fin N → ℝ) :
    ellUpperOn T v₀ r x pL qL C νFloor =
      slotEllUpperOn T v₀ r x pL qL 0 0 C νFloor Finset.univ := by rfl

/-- Coordinate evaluation of `ellUpperOn`. -/
@[simp]
theorem ellUpperOn_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C νFloor : Fin N → ℝ) (n : Fin N) :
    ellUpperOn T v₀ r x pL qL C νFloor n =
      slotEllUpperOn T v₀ r x pL qL 0 0 C νFloor Finset.univ n := by rfl

/-- Every `slotVoltageSetOn` is bounded below by `0`. -/
theorem bddBelow_slotVoltageSetOn {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    BddBelow (slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, _, _, _, _, _, hν, _, rfl⟩
  exact (hν n).1.le

/-- Automatic `BddAbove` for `slotVoltageSetOn` and `slotCurrentSetOn` on any radial network with
`0 < v₀`, `0 < r`, and `0 < x`. -/
theorem bddAbove_slotVoltageSetOn_and_slotCurrentSetOn {N : ℕ} (T : RadialTreeTopology N)
    {v₀ : ℝ} (hv₀ : 0 < v₀) {r x : Fin N → ℝ} (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k)
    (pL qL pGNom qGNom C νFloor : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    BddAbove (slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n) ∧
      BddAbove (slotCurrentSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n) := by
  let pCap : Fin N → ℝ := fun m ↦ max (|C m|) (|pGNom m|) + |pL m|
  let qCap : Fin N → ℝ := fun m ↦ max (|C m|) (|qGNom m|) + |qL m|
  let Vcap : ℝ := v₀ + 2 * (T.resistanceMatrix r *ᵥ pCap) n +
    2 * (T.reactanceMatrix x *ᵥ qCap) n
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ (hr k).le
  have hx0 : ∀ k, 0 ≤ x k := fun k ↦ (hx k).le
  have hrn : 0 < r n := hr n
  have hrx_pos : 0 < (r n) ^ 2 + (x n) ^ 2 := by positivity
  have hcore : ∀ p q P Q v l : Fin N → ℝ,
      (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I →
      (∀ m, 0 < v m) → IsRadialDistFlow T v₀ r x p q P Q v l →
      v n ≤ Vcap ∧ ((r n) ^ 2 + (x n) ^ 2) * l n ≤ Vcap := by
    intro p q P Q v l hpq hv hrad
    rw [mem_failureInjectionSet_iff] at hpq
    rcases hpq with ⟨pG, qG, rfl, rfl, hin, hout⟩
    have helim := isRadialDistFlow_elim hv₀.ne' (fun m ↦ (hv m).ne') hrad
    have hl_nn : ∀ m, 0 ≤ l m := hrad.nonneg_current hv₀ hv
    have hp_le : ∀ m, (pG - pL) m ≤ pCap m := fun m ↦ by
      simp only [Pi.sub_apply, pCap]
      by_cases hm : m ∈ I
      · have hre :=
          (Complex.abs_re_le_norm ((pG m : ℂ) + Complex.I * (qG m : ℂ))).trans (hin m hm).2
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero] at hre
        linarith [le_abs_self (pG m), le_abs_self (C m), le_max_left (|C m|) (|pGNom m|),
          neg_le_abs (pL m)]
      · rw [(hout m hm).1]
        linarith [le_abs_self (pGNom m), le_max_right (|C m|) (|pGNom m|), neg_le_abs (pL m)]
    have hq_le : ∀ m, (qG - qL) m ≤ qCap m := fun m ↦ by
      simp only [Pi.sub_apply, qCap]
      by_cases hm : m ∈ I
      · have him :=
          (Complex.abs_im_le_norm ((pG m : ℂ) + Complex.I * (qG m : ℂ))).trans (hin m hm).2
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_re, one_mul, zero_add] at him
        linarith [le_abs_self (qG m), le_abs_self (C m), le_max_left (|C m|) (|qGNom m|),
          neg_le_abs (qL m)]
      · rw [(hout m hm).2]
        linarith [le_abs_self (qGNom m), le_max_right (|C m|) (|qGNom m|), neg_le_abs (qL m)]
    have hR_le : (T.resistanceMatrix r *ᵥ (pG - pL)) n ≤ (T.resistanceMatrix r *ᵥ pCap) n := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (hp_le m) (T.resistanceMatrix_nonneg hr0 n m)
    have hX_le : (T.reactanceMatrix x *ᵥ (qG - qL)) n ≤ (T.reactanceMatrix x *ᵥ qCap) n := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (hq_le m) (T.reactanceMatrix_nonneg hx0 n m)
    have hM_le : (T.lossVoltageMatrix r x *ᵥ l) n ≤ -((r n) ^ 2 + (x n) ^ 2) * l n := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
      have hself : T.lossVoltageMatrix r x n n * l n ≤ -((r n) ^ 2 + (x n) ^ 2) * l n :=
        mul_le_mul_of_nonneg_right (lossVoltageMatrix_diag_le T hr0 hx0 n) (hl_nn n)
      have hrest : ∑ m ∈ Finset.univ.erase n, T.lossVoltageMatrix r x n m * l m ≤ 0 :=
        Finset.sum_nonpos fun m _ ↦
          mul_nonpos_of_nonpos_of_nonneg (T.lossVoltageMatrix_nonpos hr0 hx0 n m) (hl_nn m)
      linarith
    have hvn := congrFun helim.v_eq n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hvn
    have hpos_ln : 0 ≤ ((r n) ^ 2 + (x n) ^ 2) * l n := mul_nonneg hrx_pos.le (hl_nn n)
    have hvpos := hv n
    exact ⟨by dsimp [Vcap]; linarith, by dsimp [Vcap]; linarith⟩
  refine ⟨⟨Vcap, ?_⟩, ⟨Vcap / ((r n) ^ 2 + (x n) ^ 2), ?_⟩⟩
  · rintro _ ⟨p, q, P, Q, v, l, hpq, hv, hrad, rfl⟩
    exact (hcore p q P Q v l hpq (fun m ↦ (hv m).1) hrad).1
  · rintro _ ⟨p, q, P, Q, v, l, hpq, hv, hrad, rfl⟩
    rw [le_div_iff₀ hrx_pos, mul_comm]
    exact (hcore p q P Q v l hpq (fun m ↦ (hv m).1) hrad).2

/-- Pointwise lower bound `slotNuLowerOn ≤ ν n` for any operating-regime DistFlow solution. -/
theorem slotNuLowerOn_le_of_isRadialDistFlow {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x pL qL pGNom qGNom C νFloor p q P Q ν l : Fin N → ℝ} {I : Finset (Fin N)}
    (hpq : (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I)
    (hν : ∀ m, 0 < ν m ∧ νFloor m ≤ ν m)
    (hrad : IsRadialDistFlow T v₀ r x p q P Q ν l) (n : Fin N) :
    slotNuLowerOn T v₀ r x pL qL pGNom qGNom C νFloor I n ≤ ν n :=
  csInf_le (bddBelow_slotVoltageSetOn T v₀ r x pL qL pGNom qGNom C νFloor I n)
    ⟨p, q, P, Q, ν, l, hpq, hν, hrad, rfl⟩

/-- Pointwise upper bound `ν n ≤ slotNuUpperOn` for any operating-regime DistFlow solution. -/
theorem le_slotNuUpperOn_of_isRadialDistFlow {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    (hv₀ : 0 < v₀) {r x : Fin N → ℝ} (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k)
    {pL qL pGNom qGNom C νFloor p q P Q ν l : Fin N → ℝ} {I : Finset (Fin N)}
    (hpq : (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I)
    (hν : ∀ m, 0 < ν m ∧ νFloor m ≤ ν m)
    (hrad : IsRadialDistFlow T v₀ r x p q P Q ν l) (n : Fin N) :
    ν n ≤ slotNuUpperOn T v₀ r x pL qL pGNom qGNom C νFloor I n :=
  le_csSup (bddAbove_slotVoltageSetOn_and_slotCurrentSetOn T hv₀ hr hx
      pL qL pGNom qGNom C νFloor I n).1
    ⟨p, q, P, Q, ν, l, hpq, hν, hrad, rfl⟩

/-- Pointwise upper bound `l n ≤ slotEllUpperOn` for any operating-regime DistFlow solution. -/
theorem le_slotEllUpperOn_of_isRadialDistFlow {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    (hv₀ : 0 < v₀) {r x : Fin N → ℝ} (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k)
    {pL qL pGNom qGNom C νFloor p q P Q ν l : Fin N → ℝ} {I : Finset (Fin N)}
    (hpq : (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I)
    (hν : ∀ m, 0 < ν m ∧ νFloor m ≤ ν m)
    (hrad : IsRadialDistFlow T v₀ r x p q P Q ν l) (n : Fin N) :
    l n ≤ slotEllUpperOn T v₀ r x pL qL pGNom qGNom C νFloor I n :=
  le_csSup (bddAbove_slotVoltageSetOn_and_slotCurrentSetOn T hv₀ hr hx
      pL qL pGNom qGNom C νFloor I n).2
    ⟨p, q, P, Q, ν, l, hpq, hν, hrad, rfl⟩

/-- Universal operating-regime lower bound `nuLowerOn ≤ ν n` for any inverter-feasible DistFlow
solution. -/
theorem nuLowerOn_le_of_isRadialDistFlow {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x pL qL C νFloor pG qG P Q ν l : Fin N → ℝ}
    (hinv : IsInverterFeasible C pG qG)
    (hν : ∀ m, 0 < ν m ∧ νFloor m ≤ ν m)
    (hrad : IsRadialDistFlow T v₀ r x (pG - pL) (qG - qL) P Q ν l) (n : Fin N) :
    nuLowerOn T v₀ r x pL qL C νFloor n ≤ ν n :=
  slotNuLowerOn_le_of_isRadialDistFlow
    (mem_failureInjectionSet_univ_iff.mpr ⟨pG, qG, rfl, rfl, hinv⟩) hν hrad n

/-- Universal operating-regime upper bound `l n ≤ ellUpperOn` for any inverter-feasible DistFlow
solution. -/
theorem le_ellUpperOn_of_isRadialDistFlow {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    (hv₀ : 0 < v₀) {r x : Fin N → ℝ} (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k)
    {pL qL C νFloor pG qG P Q ν l : Fin N → ℝ}
    (hinv : IsInverterFeasible C pG qG)
    (hν : ∀ m, 0 < ν m ∧ νFloor m ≤ ν m)
    (hrad : IsRadialDistFlow T v₀ r x (pG - pL) (qG - qL) P Q ν l) (n : Fin N) :
    l n ≤ ellUpperOn T v₀ r x pL qL C νFloor n :=
  le_slotEllUpperOn_of_isRadialDistFlow hv₀ hr hx
    (mem_failureInjectionSet_univ_iff.mpr ⟨pG, qG, rfl, rfl, hinv⟩) hν hrad n

/-- Unconditional nonnegativity of `nuLowerOn`. -/
theorem nuLowerOn_nonneg {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C νFloor : Fin N → ℝ) (n : Fin N) :
    0 ≤ nuLowerOn T v₀ r x pL qL C νFloor n := by
  rw [nuLowerOn_apply, slotNuLowerOn_apply]
  exact Real.sInf_nonneg fun _ ⟨_, _, _, _, ν, _, _, hν, _, h⟩ ↦ h ▸ (hν n).1.le

/-- Nonnegativity of `ellUpperOn` when `0 < v₀`. -/
theorem ellUpperOn_nonneg {N : ℕ} (T : RadialTreeTopology N) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (r x pL qL C νFloor : Fin N → ℝ) (n : Fin N) :
    0 ≤ ellUpperOn T v₀ r x pL qL C νFloor n := by
  rw [ellUpperOn_apply, slotEllUpperOn_apply]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, l, _, hν, hrad, h⟩ ↦
    h ▸ hrad.nonneg_current hv₀ (fun m ↦ (hν m).1) n

/-- Explicit Kirchhoff's Current Law upper bound on `√(ellUpperOn)` under a strictly positive
operating-regime voltage floor `0 < νFloor`. -/
theorem ellUpperOn_le_of_pos_floor {N : ℕ} (T : RadialTreeTopology N) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (r x pL qL C νFloor : Fin N → ℝ) (hfloor : ∀ m, 0 < νFloor m) (n : Fin N)
    (hne : (slotCurrentSetOn T v₀ r x pL qL 0 0 C νFloor Finset.univ n).Nonempty) :
    Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor n) ≤
      ∑ m ∈ T.descendantSet n, halfDiskMaxVal (pL m) (qL m) (C m) / Real.sqrt (νFloor m) := by
  let B : ℝ := ∑ m ∈ T.descendantSet n,
    halfDiskMaxVal (pL m) (qL m) (C m) / Real.sqrt (νFloor m)
  obtain ⟨_, p0, q0, _, _, _, _, hpq0, _⟩ := id hne
  have hC : ∀ m, 0 ≤ C m := fun m ↦
    (failureInjectionSet_nonempty_iff.mp ⟨(p0, q0), hpq0⟩) m (Finset.mem_univ m)
  have hs_nn : ∀ m, 0 ≤ halfDiskMaxVal (pL m) (qL m) (C m) := fun m ↦
    (norm_nonneg _).trans (le_halfDiskMaxVal (zero_mem_halfDisk (hC m)))
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun m _ ↦
    div_nonneg (hs_nn m) (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨hB_nn, ?_⟩
  rw [ellUpperOn_apply, slotEllUpperOn_apply]
  refine csSup_le hne ?_
  rintro _ ⟨p, q, P, Q, ν, l, hpq, hν, hrad, rfl⟩
  obtain ⟨pG, qG, rfl, rfl, hinv⟩ := mem_failureInjectionSet_univ_iff.mp hpq
  have hl_nn : 0 ≤ l n := hrad.nonneg_current hv₀ (fun m ↦ (hν m).1) n
  have hkcl := isRadialDistFlow_sqrt_current_le_sum_descendants hv₀ (fun m ↦ (hν m).1) hrad n
  have hsum_le :
      (∑ m ∈ T.descendantSet n,
        ‖(((pG - pL) m : ℝ) : ℂ) + Complex.I * (((qG - qL) m : ℝ) : ℂ)‖ / Real.sqrt (ν m)) ≤ B := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hnum : ‖(((pG - pL) m : ℝ) : ℂ) + Complex.I * (((qG - qL) m : ℝ) : ℂ)‖ ≤
        halfDiskMaxVal (pL m) (qL m) (C m) := by
      have hneg : ‖(((pG - pL) m : ℝ) : ℂ) + Complex.I * (((qG - qL) m : ℝ) : ℂ)‖ =
          ‖((pL m : ℂ) + Complex.I * (qL m : ℂ)) - ((pG m : ℂ) + Complex.I * (qG m : ℂ))‖ := by
        rw [← norm_neg]; simp only [Pi.sub_apply]; congr 1; push_cast; ring
      rw [hneg]
      exact le_halfDiskMaxVal (hinv.mem_halfDisk m)
    have hden_pos : 0 < Real.sqrt (νFloor m) := Real.sqrt_pos.mpr (hfloor m)
    have hden_le : Real.sqrt (νFloor m) ≤ Real.sqrt (ν m) := Real.sqrt_le_sqrt (hν m).2
    exact (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (hs_nn m) hden_pos hden_le)
  have hsqrt_le : Real.sqrt (l n) ≤ B := hkcl.trans hsum_le
  calc
    l n = (Real.sqrt (l n)) ^ 2 := (Real.sq_sqrt hl_nn).symm
    _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2

/-! ### 2. Variational Characterization (`\eqref{eqn:FP_vi}`, `\eqref{eqn:FP_vi1}`) -/

private lemma zero_neg_capacity_inverterFeasible {N : ℕ} {C : Fin N → ℝ}
    (hC : ∀ m, 0 ≤ C m) : IsInverterFeasible C 0 (-C) := by
  rw [isInverterFeasible_iff]
  intro m
  refine ⟨le_rfl, ?_⟩
  simp [abs_of_nonneg (hC m)]

/-- `\eqref{eqn:FP_vi1}` line 1: `fpRadicand` is the exact minimum of the eliminated DistFlow
squared-voltage expression over all inverter-feasible injections `(p, q)`, attained at
`pG = 0, qG = -C`. -/
theorem isLeast_fpRadicand {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    {r x : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (pL qL : Fin N → ℝ) {C : Fin N → ℝ} (hC : ∀ m, 0 ≤ C m) (ellStar : Fin N → ℝ) (n : Fin N) :
    IsLeast ((fun pq : (Fin N → ℝ) × (Fin N → ℝ) ↦
        v₀ + 2 * (T.resistanceMatrix r *ᵥ pq.1) n +
          2 * (T.reactanceMatrix x *ᵥ pq.2) n +
          (T.lossVoltageMatrix r x *ᵥ ellStar) n) ''
      failureInjectionSet pL qL 0 0 C Finset.univ)
      (fpRadicand T v₀ r x pL qL C ellStar n) := by
  refine ⟨⟨(0 - pL, -C - qL),
    mem_failureInjectionSet_univ_iff.mpr ⟨0, -C, rfl, rfl, zero_neg_capacity_inverterFeasible hC⟩,
    ?_⟩, ?_⟩
  · dsimp only
    have hp : (0 : Fin N → ℝ) - pL = -pL := zero_sub pL
    have hq : -C - qL = -(qL + C) := by ext m; simp; ring
    rw [hp, hq, Matrix.mulVec_neg, Matrix.mulVec_neg, Pi.neg_apply, Pi.neg_apply,
      fpRadicand_apply]
    ring
  · rintro _ ⟨⟨p, q⟩, hpq, rfl⟩
    dsimp only
    obtain ⟨pG, qG, rfl, rfl, hinv⟩ := mem_failureInjectionSet_univ_iff.mp hpq
    rw [isInverterFeasible_iff] at hinv
    have hR : -(T.resistanceMatrix r *ᵥ pL) n ≤ (T.resistanceMatrix r *ᵥ (pG - pL)) n := by
      rw [← Pi.neg_apply, ← Matrix.mulVec_neg]
      simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, Pi.sub_apply]
      refine Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (by linarith [(hinv m).1]) (T.resistanceMatrix_nonneg hr n m)
    have hX : -(T.reactanceMatrix x *ᵥ (qL + C)) n ≤ (T.reactanceMatrix x *ᵥ (qG - qL)) n := by
      rw [← Pi.neg_apply, ← Matrix.mulVec_neg]
      simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_
        (T.reactanceMatrix_nonneg hx n m)
      have him := (Complex.abs_im_le_norm ((pG m : ℂ) + Complex.I * (qG m : ℂ))).trans (hinv m).2
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add] at him
      linarith [(abs_le.mp him).1]
    rw [fpRadicand_apply]
    linarith

/-- `\eqref{eqn:FP_vi1}` line 2: at any fixed point `(νStar, ellStar)` with `0 ≤ νStar n`,
`ellStar n` is the exact maximum of `(νStar n)⁻¹ * (|(D(p + I * q))_n| + fpLossTerm_n)²` over all
inverter-feasible injections. -/
theorem isFixedPointVI_isGreatest_upper {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x pL qL C νStar ellStar : Fin N → ℝ}
    (hfp : IsFixedPointVI T v₀ r x pL qL C νStar ellStar)
    {n : Fin N} (hν : 0 ≤ νStar n) (hC : ∀ m, 0 ≤ C m) :
    IsGreatest ((fun pq : (Fin N → ℝ) × (Fin N → ℝ) ↦
        (νStar n)⁻¹ * (descendantApparentPower T pq.1 pq.2 n +
          fpLossTerm T r x ellStar n) ^ 2) ''
      failureInjectionSet pL qL 0 0 C Finset.univ)
      (ellStar n) := by
  obtain ⟨⟨pqStar, hpqStar, hvalStar⟩, hubStar⟩ :=
    isGreatest_descendant_apparentPower T pL qL 0 0 C Finset.univ n (fun m _ ↦ hC m)
  rw [← fpBarS_eq_dsMaxVal_univ] at hvalStar hubStar
  have hell := (isFixedPointVI_iff.mp hfp).2 n
  refine ⟨⟨pqStar, hpqStar, ?_⟩, ?_⟩
  · dsimp only at hvalStar ⊢
    rw [hvalStar, hell]
  · rintro _ ⟨pq, hpq, rfl⟩
    dsimp only
    rw [hell]
    have hd_le : descendantApparentPower T pq.1 pq.2 n ≤ fpBarS T pL qL C n :=
      hubStar ⟨pq, hpq, rfl⟩
    have hd_nn : 0 ≤ descendantApparentPower T pq.1 pq.2 n := by
      rw [descendantApparentPower_apply]; exact norm_nonneg _
    have hl_nn : 0 ≤ fpLossTerm T r x ellStar n := by
      rw [fpLossTerm_apply]; exact norm_nonneg _
    have hinv_nn : 0 ≤ (νStar n)⁻¹ := inv_nonneg.mpr hν
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg hd_nn hl_nn) (add_le_add hd_le le_rfl) 2) hinv_nn

/-- `\eqref{eqn:FP_vi1}` line 3: at any fixed point `(νStar, ellStar)` with `0 ≤ νStar n`,
`ellStar n` dominates the eliminated DistFlow squared-current right-hand side across all
inverter-feasible injections. -/
theorem isFixedPointVI_ge_distflow_rhs {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x pL qL C νStar ellStar : Fin N → ℝ}
    (hfp : IsFixedPointVI T v₀ r x pL qL C νStar ellStar)
    {n : Fin N} (hν : 0 ≤ νStar n) (hC : ∀ m, 0 ≤ C m)
    {pq : (Fin N → ℝ) × (Fin N → ℝ)}
    (hpq : pq ∈ failureInjectionSet pL qL 0 0 C Finset.univ) :
    (νStar n)⁻¹ *
      ‖((T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) *ᵥ
            (fun m ↦ (pq.1 m : ℂ) + Complex.I * (pq.2 m : ℂ)) -
          (T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) -
            (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
            (fun m ↦ ((r m : ℂ) + Complex.I * (x m : ℂ)) * (ellStar m : ℂ))) :
          Fin N → ℂ) n‖ ^ 2 ≤
      ellStar n := by
  have htri :
      ‖((T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) *ᵥ
            (fun m ↦ (pq.1 m : ℂ) + Complex.I * (pq.2 m : ℂ)) -
          (T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) -
            (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
            (fun m ↦ ((r m : ℂ) + Complex.I * (x m : ℂ)) * (ellStar m : ℂ))) :
          Fin N → ℂ) n‖ ≤
        descendantApparentPower T pq.1 pq.2 n + fpLossTerm T r x ellStar n := by
    rw [Pi.sub_apply, descendantApparentPower_apply, fpLossTerm_apply]
    exact norm_sub_le _ _
  have hstep :
      (νStar n)⁻¹ *
        ‖((T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) *ᵥ
              (fun m ↦ (pq.1 m : ℂ) + Complex.I * (pq.2 m : ℂ)) -
            (T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) -
              (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
              (fun m ↦ ((r m : ℂ) + Complex.I * (x m : ℂ)) * (ellStar m : ℂ))) :
            Fin N → ℂ) n‖ ^ 2 ≤
      (νStar n)⁻¹ * (descendantApparentPower T pq.1 pq.2 n + fpLossTerm T r x ellStar n) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri 2) (inv_nonneg.mpr hν)
  exact hstep.trans ((isFixedPointVI_isGreatest_upper hfp hν hC).2 ⟨pq, hpq, rfl⟩)

/-! ### 3. Algorithm 1 & Proposition 1 (`\label{thm:fixed_point}`, Appendix B) -/

/-- Entrywise monotonicity of `fpLossTerm` in nonnegative squared branch currents `ell`. -/
theorem fpLossTerm_mono {N : ℕ} (T : RadialTreeTopology N)
    {r x : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    {ell₁ ell₂ : Fin N → ℝ} (hnn : ∀ m, 0 ≤ ell₁ m) (hle : ∀ m, ell₁ m ≤ ell₂ m) (n : Fin N) :
    fpLossTerm T r x ell₁ n ≤ fpLossTerm T r x ell₂ n := by
  rw [fpLossTerm_eq_norm_real_im, fpLossTerm_eq_norm_real_im]
  have hnorm_sq : ∀ a b : ℝ, ‖(a : ℂ) + Complex.I * (b : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    intro a b
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  rw [hnorm_sq, hnorm_sq]
  have hmat_nn : ∀ (d : Fin N → ℝ), (∀ k, 0 ≤ d k) →
      0 ≤ (((T.descendantMatrix - 1) * Matrix.diagonal d) *ᵥ ell₁) n ∧
        (((T.descendantMatrix - 1) * Matrix.diagonal d) *ᵥ ell₁) n ≤
          (((T.descendantMatrix - 1) * Matrix.diagonal d) *ᵥ ell₂) n := by
    intro d hd
    simp only [Matrix.mulVec, dotProduct]
    exact ⟨Finset.sum_nonneg fun m _ ↦
        mul_nonneg (T.descendantMatrix_sub_one_mul_diagonal_nonneg hd n m) (hnn m),
      Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_left (hle m) (T.descendantMatrix_sub_one_mul_diagonal_nonneg hd n m)⟩
  rcases hmat_nn r hr with ⟨hr1, hr2⟩
  rcases hmat_nn x hx with ⟨hx1, hx2⟩
  exact Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ hr1 hr2 2) (pow_le_pow_left₀ hx1 hx2 2))

/-- Antitonicity of `fpRadicand` with respect to squared branch currents `ell` when `0 ≤ r, x`. -/
theorem fpRadicand_anti {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    {r x : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (pL qL C : Fin N → ℝ) {ell₁ ell₂ : Fin N → ℝ} (hle : ∀ m, ell₁ m ≤ ell₂ m) (n : Fin N) :
    fpRadicand T v₀ r x pL qL C ell₂ n ≤ fpRadicand T v₀ r x pL qL C ell₁ n := by
  rw [fpRadicand_apply, fpRadicand_apply]
  have hM : (T.lossVoltageMatrix r x *ᵥ ell₂) n ≤ (T.lossVoltageMatrix r x *ᵥ ell₁) n := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonpos_left (hle m) (T.lossVoltageMatrix_nonpos hr hx n m)
  linarith

/-- Nonnegativity of `fpBarS` when inverter capacities `C` are nonnegative. -/
theorem fpBarS_nonneg {N : ℕ} (T : RadialTreeTopology N) (pL qL : Fin N → ℝ)
    {C : Fin N → ℝ} (hC : ∀ m, 0 ≤ C m) (n : Fin N) :
    0 ≤ fpBarS T pL qL C n := by
  rw [fpBarS_apply]
  have hr_nn : 0 ≤ (T.descendantMatrix *ᵥ C) n := by
    rw [T.descendantMatrix_mulVec_apply]
    exact Finset.sum_nonneg fun m _ ↦ hC m
  exact (norm_nonneg _).trans (le_halfDiskMaxVal (zero_mem_halfDisk hr_nn))

/-- Nonnegativity of `fpStepI` when `0 ≤ C` and `0 ≤ vVec n`. -/
theorem fpStepI_nonneg {N : ℕ} (T : RadialTreeTopology N) (r x pL qL : Fin N → ℝ)
    {C : Fin N → ℝ} (hC : ∀ m, 0 ≤ C m) {vVec : Fin N → ℝ} (iVec : Fin N → ℝ)
    {n : Fin N} (hv : 0 ≤ vVec n) :
    0 ≤ fpStepI T r x pL qL C vVec iVec n := by
  rw [fpStepI_apply]
  have hl_nn : 0 ≤ fpLossTerm T r x (fun m ↦ (iVec m) ^ 2) n := by
    rw [fpLossTerm_apply]; exact norm_nonneg _
  exact mul_nonneg (inv_nonneg.mpr hv) (add_nonneg (fpBarS_nonneg T pL qL hC n) hl_nn)

/-- Appendix B single-step voltage bound: if `√(ellUpperOn) ≤ iVec`, then
`fpStepV ... iVec n ≤ √(nuLowerOn ... n)`. -/
theorem fpStepV_le_sqrt_nuLowerOn {N : ℕ} (T : RadialTreeTopology N)
    {v₀ : ℝ} (hv₀ : 0 < v₀) {r x : Fin N → ℝ} (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k)
    (pL qL C νFloor iVec : Fin N → ℝ) (n : Fin N)
    (hne : (slotVoltageSetOn T v₀ r x pL qL 0 0 C νFloor Finset.univ n).Nonempty)
    (hi : ∀ m, Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor m) ≤ iVec m) :
    fpStepV T v₀ r x pL qL C iVec n ≤ Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor n) := by
  rw [fpStepV_apply]
  refine Real.sqrt_le_sqrt ?_
  rw [nuLowerOn_apply, slotNuLowerOn_apply]
  obtain ⟨_, p0, q0, _, _, _, _, hpq0, _⟩ := id hne
  have hC : ∀ m, 0 ≤ C m := fun m ↦
    (failureInjectionSet_nonempty_iff.mp ⟨(p0, q0), hpq0⟩) m (Finset.mem_univ m)
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ (hr k).le
  have hx0 : ∀ k, 0 ≤ x k := fun k ↦ (hx k).le
  refine le_csInf hne ?_
  rintro _ ⟨p, q, P, Q, ν, l, hpq, hν, hrad, rfl⟩
  have helim := isRadialDistFlow_elim hv₀.ne' (fun m ↦ (hν m).1.ne') hrad
  have hl_sq : ∀ m, l m ≤ (iVec m) ^ 2 := fun m ↦ by
    have hl_nn : 0 ≤ l m := hrad.nonneg_current hv₀ (fun k ↦ (hν k).1) m
    have hl_le : l m ≤ ellUpperOn T v₀ r x pL qL C νFloor m := by
      rw [ellUpperOn_apply]
      exact le_slotEllUpperOn_of_isRadialDistFlow hv₀ hr hx hpq hν hrad m
    have hsqrt_le : Real.sqrt (l m) ≤ iVec m := (Real.sqrt_le_sqrt hl_le).trans (hi m)
    calc
      l m = (Real.sqrt (l m)) ^ 2 := (Real.sq_sqrt hl_nn).symm
      _ ≤ (iVec m) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hrad_anti := fpRadicand_anti T v₀ hr0 hx0 pL qL C hl_sq n
  have hleast := (isLeast_fpRadicand T v₀ hr0 hx0 pL qL hC l n).2 ⟨(p, q), hpq, rfl⟩
  dsimp only at hleast
  have hvn := congrFun helim.v_eq n
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hvn
  linarith

/-- Appendix B single-step current bound: if `0 < vVec n ≤ √(nuLowerOn ... n)` and
`√(ellUpperOn) ≤ iVec`, then `√(ellUpperOn ... n) ≤ fpStepI ... vVec iVec n`. -/
theorem sqrt_ellUpperOn_le_fpStepI {N : ℕ} (T : RadialTreeTopology N)
    {v₀ : ℝ} (hv₀ : 0 < v₀) {r x : Fin N → ℝ} (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k)
    (pL qL C νFloor vVec iVec : Fin N → ℝ) (n : Fin N)
    (hne : (slotCurrentSetOn T v₀ r x pL qL 0 0 C νFloor Finset.univ n).Nonempty)
    (hv_pos : 0 < vVec n)
    (hv_le : vVec n ≤ Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor n))
    (hi : ∀ m, Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor m) ≤ iVec m) :
    Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor n) ≤
      fpStepI T r x pL qL C vVec iVec n := by
  obtain ⟨_, p0, q0, _, _, _, _, hpq0, _⟩ := id hne
  have hC : ∀ m, 0 ≤ C m := fun m ↦
    (failureInjectionSet_nonempty_iff.mp ⟨(p0, q0), hpq0⟩) m (Finset.mem_univ m)
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ (hr k).le
  have hx0 : ∀ k, 0 ≤ x k := fun k ↦ (hx k).le
  have hstep_nn : 0 ≤ fpStepI T r x pL qL C vVec iVec n :=
    fpStepI_nonneg T r x pL qL hC iVec hv_pos.le
  rw [Real.sqrt_le_iff]
  refine ⟨hstep_nn, ?_⟩
  rw [ellUpperOn_apply, slotEllUpperOn_apply]
  refine csSup_le hne ?_
  rintro _ ⟨p, q, P, Q, ν, l, hpq, hν, hrad, rfl⟩
  have helim := isRadialDistFlow_elim hv₀.ne' (fun m ↦ (hν m).1.ne') hrad
  have hl_nn : ∀ m, 0 ≤ l m := hrad.nonneg_current hv₀ (fun k ↦ (hν k).1)
  have hl_sq : ∀ m, l m ≤ (iVec m) ^ 2 := fun m ↦ by
    have hl_le : l m ≤ ellUpperOn T v₀ r x pL qL C νFloor m := by
      rw [ellUpperOn_apply]
      exact le_slotEllUpperOn_of_isRadialDistFlow hv₀ hr hx hpq hν hrad m
    have hsqrt_le : Real.sqrt (l m) ≤ iVec m := (Real.sqrt_le_sqrt hl_le).trans (hi m)
    calc
      l m = (Real.sqrt (l m)) ^ 2 := (Real.sq_sqrt (hl_nn m)).symm
      _ ≤ (iVec m) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hν_ge : vVec n ≤ Real.sqrt (ν n) := by
    refine hv_le.trans (Real.sqrt_le_sqrt ?_)
    rw [nuLowerOn_apply]
    exact slotNuLowerOn_le_of_isRadialDistFlow hpq hν hrad n
  have hinv_le : (Real.sqrt (ν n))⁻¹ ≤ (vVec n)⁻¹ := inv_anti₀ hv_pos hν_ge
  have htri :
      ‖((T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) *ᵥ
            (fun m ↦ (p m : ℂ) + Complex.I * (q m : ℂ)) -
          (T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) -
            (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
            (fun m ↦ ((r m : ℂ) + Complex.I * (x m : ℂ)) * (l m : ℂ))) : Fin N → ℂ) n‖ ≤
        fpBarS T pL qL C n + fpLossTerm T r x (fun m ↦ (iVec m) ^ 2) n := by
    have h1 :
        ‖((T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) *ᵥ
              (fun m ↦ (p m : ℂ) + Complex.I * (q m : ℂ)) -
            (T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) -
              (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
              (fun m ↦ ((r m : ℂ) + Complex.I * (x m : ℂ)) * (l m : ℂ))) : Fin N → ℂ) n‖ ≤
          descendantApparentPower T p q n + fpLossTerm T r x l n := by
      rw [Pi.sub_apply, descendantApparentPower_apply, fpLossTerm_apply]
      exact norm_sub_le _ _
    have h2 : descendantApparentPower T p q n ≤ fpBarS T pL qL C n := by
      rw [fpBarS_eq_dsMaxVal_univ T pL qL 0 0 C n]
      exact (isGreatest_descendant_apparentPower T pL qL 0 0 C Finset.univ n
        (fun m _ ↦ hC m)).2 ⟨(p, q), hpq, rfl⟩
    have h3 : fpLossTerm T r x l n ≤ fpLossTerm T r x (fun m ↦ (iVec m) ^ 2) n :=
      fpLossTerm_mono T hr0 hx0 hl_nn hl_sq n
    linarith
  have hsqrt_ln : Real.sqrt (l n) ≤ fpStepI T r x pL qL C vVec iVec n := by
    rw [helim.l_eq n, Real.sqrt_mul (inv_nonneg.mpr (hν n).1.le), Real.sqrt_inv,
      Real.sqrt_sq (norm_nonneg _), fpStepI_apply]
    exact mul_le_mul hinv_le htri (norm_nonneg _) (inv_nonneg.mpr hv_pos.le)
  calc
    l n = (Real.sqrt (l n)) ^ 2 := (Real.sq_sqrt (hl_nn n)).symm
    _ ≤ (fpStepI T r x pL qL C vVec iVec n) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_ln 2

/-- **Proposition 1** in the operating regime `νFloor`: for every
iteration `k ≥ 0` whose preceding voltage iterates are strictly positive, Algorithm 1 maintains
`v^k ≤ √(nuLowerOn)` and `√(ellUpperOn) ≤ i^k`. -/
theorem fpIter_bounds_on {N : ℕ} (T : RadialTreeTopology N)
    {v₀ : ℝ} (hv₀ : 0 < v₀) {r x : Fin N → ℝ} (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k)
    {pL qL C νFloor vInit iInit : Fin N → ℝ}
    (hne : ∃ p q P Q ν l : Fin N → ℝ,
      (p, q) ∈ failureInjectionSet pL qL 0 0 C Finset.univ ∧
        (∀ m, 0 < ν m ∧ νFloor m ≤ ν m) ∧ IsRadialDistFlow T v₀ r x p q P Q ν l)
    (hvInit : ∀ n, vInit n ≤ Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor n))
    (hiInit : ∀ n, Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor n) ≤ iInit n)
    (k : ℕ) (hv_pos : ∀ j < k, ∀ n, 0 < (fpIter T v₀ r x pL qL C vInit iInit j).1 n) :
    (∀ n, (fpIter T v₀ r x pL qL C vInit iInit k).1 n ≤
        Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor n)) ∧
      (∀ n, Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor n) ≤
        (fpIter T v₀ r x pL qL C vInit iInit k).2 n) := by
  induction k with
  | zero =>
      simp only [fpIter_zero]
      exact ⟨hvInit, hiInit⟩
  | succ k ih =>
      rcases ih (fun j hj ↦ hv_pos j (Nat.lt_succ_of_lt hj)) with ⟨ihv, ihi⟩
      rcases hne with ⟨p, q, P, Q, ν, l, hpq, hν, hrad⟩
      simp only [fpIter_succ]
      refine ⟨fun n ↦ fpStepV_le_sqrt_nuLowerOn T hv₀ hr hx pL qL C νFloor _ n
          ⟨ν n, p, q, P, Q, ν, l, hpq, hν, hrad, rfl⟩ ihi,
        fun n ↦ sqrt_ellUpperOn_le_fpStepI T hv₀ hr hx pL qL C νFloor _ _ n
          ⟨l n, p, q, P, Q, ν, l, hpq, hν, hrad, rfl⟩
          (hv_pos k (Nat.lt_succ_self k) n) (ihv n) ihi⟩

/-- Squared-quantity corollary `(v^k)^2 ≤ nuLowerOn` and `ellUpperOn ≤ (i^k)^2` of Proposition 1. -/
theorem fpIter_sq_bounds_on {N : ℕ} (T : RadialTreeTopology N)
    {v₀ : ℝ} (hv₀ : 0 < v₀) {r x : Fin N → ℝ} (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k)
    {pL qL C νFloor vInit iInit : Fin N → ℝ}
    (hne : ∃ p q P Q ν l : Fin N → ℝ,
      (p, q) ∈ failureInjectionSet pL qL 0 0 C Finset.univ ∧
        (∀ m, 0 < ν m ∧ νFloor m ≤ ν m) ∧ IsRadialDistFlow T v₀ r x p q P Q ν l)
    (hvInit : ∀ n, vInit n ≤ Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor n))
    (hiInit : ∀ n, Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor n) ≤ iInit n)
    (k : ℕ) (hv_pos : ∀ j < k, ∀ n, 0 < (fpIter T v₀ r x pL qL C vInit iInit j).1 n)
    {n : Fin N} (hvk_nn : 0 ≤ (fpIter T v₀ r x pL qL C vInit iInit k).1 n) :
    ((fpIter T v₀ r x pL qL C vInit iInit k).1 n) ^ 2 ≤ nuLowerOn T v₀ r x pL qL C νFloor n ∧
      ellUpperOn T v₀ r x pL qL C νFloor n ≤ ((fpIter T v₀ r x pL qL C vInit iInit k).2 n) ^ 2 := by
  rcases fpIter_bounds_on T hv₀ hr hx hne hvInit hiInit k hv_pos with ⟨hv_le, hi_ge⟩
  refine ⟨?_, ?_⟩
  · calc
      ((fpIter T v₀ r x pL qL C vInit iInit k).1 n) ^ 2
          ≤ (Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor n)) ^ 2 :=
        pow_le_pow_left₀ hvk_nn (hv_le n) 2
      _ = nuLowerOn T v₀ r x pL qL C νFloor n :=
        Real.sq_sqrt (nuLowerOn_nonneg T v₀ r x pL qL C νFloor n)
  · calc
      ellUpperOn T v₀ r x pL qL C νFloor n
          = (Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor n)) ^ 2 :=
        (Real.sq_sqrt (ellUpperOn_nonneg T hv₀ r x pL qL C νFloor n)).symm
      _ ≤ ((fpIter T v₀ r x pL qL C vInit iInit k).2 n) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (hi_ge n) 2

/-! ### 4. Post-Fixed Initialization (`IsPostFixedVI`), Automatic Positivity, & Convergence -/

/-- Post-fixed initialization condition `(vInit > 0, iInit ≥ 0, vInit ≤ fpStepV(iInit),
fpStepI(vInit, iInit) ≤ iInit)` guaranteeing monotone iterates and automatic strict positivity of
`v^k` for all `k : ℕ`. -/
def IsPostFixedVI {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C vInit iInit : Fin N → ℝ) : Prop :=
  ∀ n : Fin N,
    0 < vInit n ∧ 0 ≤ iInit n ∧
      vInit n ≤ fpStepV T v₀ r x pL qL C iInit n ∧
      fpStepI T r x pL qL C vInit iInit n ≤ iInit n

/-- Unapplied definition of `IsPostFixedVI`. -/
theorem isPostFixedVI_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C vInit iInit : Fin N → ℝ) :
    IsPostFixedVI T v₀ r x pL qL C vInit iInit =
      ∀ n : Fin N,
        0 < vInit n ∧ 0 ≤ iInit n ∧
          vInit n ≤ fpStepV T v₀ r x pL qL C iInit n ∧
          fpStepI T r x pL qL C vInit iInit n ≤ iInit n := by rfl

/-- Characterization of `IsPostFixedVI`. -/
@[simp, grind =]
theorem isPostFixedVI_iff {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x pL qL C vInit iInit : Fin N → ℝ} :
    IsPostFixedVI T v₀ r x pL qL C vInit iInit ↔
      ∀ n : Fin N,
        0 < vInit n ∧ 0 ≤ iInit n ∧
          vInit n ≤ fpStepV T v₀ r x pL qL C iInit n ∧
          fpStepI T r x pL qL C vInit iInit n ≤ iInit n := by rfl

/-- Cone antitonicity of `fpStepV` in nonnegative current upper bounds `0 ≤ i₂ ≤ i₁`. -/
theorem fpStepV_anti {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    {r x : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (pL qL C : Fin N → ℝ) {i₁ i₂ : Fin N → ℝ}
    (hi_nn : ∀ m, 0 ≤ i₂ m) (hi_le : ∀ m, i₂ m ≤ i₁ m) (n : Fin N) :
    fpStepV T v₀ r x pL qL C i₁ n ≤ fpStepV T v₀ r x pL qL C i₂ n := by
  rw [fpStepV_apply, fpStepV_apply]
  exact Real.sqrt_le_sqrt
    (fpRadicand_anti T v₀ hr hx pL qL C (fun m ↦ pow_le_pow_left₀ (hi_nn m) (hi_le m) 2) n)

/-- Cone monotonicity of `fpStepI`: when `0 < v₁ ≤ v₂` and `0 ≤ i₂ ≤ i₁`,
`fpStepI ... v₂ i₂ n ≤ fpStepI ... v₁ i₁ n`. -/
theorem fpStepI_anti {N : ℕ} (T : RadialTreeTopology N)
    {r x : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (pL qL : Fin N → ℝ) {C : Fin N → ℝ} (hC : ∀ m, 0 ≤ C m)
    {v₁ v₂ i₁ i₂ : Fin N → ℝ} {n : Fin N}
    (hv_pos : 0 < v₁ n) (hv_le : v₁ n ≤ v₂ n)
    (hi_nn : ∀ m, 0 ≤ i₂ m) (hi_le : ∀ m, i₂ m ≤ i₁ m) :
    fpStepI T r x pL qL C v₂ i₂ n ≤ fpStepI T r x pL qL C v₁ i₁ n := by
  rw [fpStepI_apply, fpStepI_apply]
  have hinv : (v₂ n)⁻¹ ≤ (v₁ n)⁻¹ := inv_anti₀ hv_pos hv_le
  have hloss : fpLossTerm T r x (fun m ↦ (i₂ m) ^ 2) n ≤
      fpLossTerm T r x (fun m ↦ (i₁ m) ^ 2) n :=
    fpLossTerm_mono T hr hx (fun m ↦ sq_nonneg _)
      (fun m ↦ pow_le_pow_left₀ (hi_nn m) (hi_le m) 2) n
  have hsum_nn : 0 ≤ fpBarS T pL qL C n + fpLossTerm T r x (fun m ↦ (i₂ m) ^ 2) n :=
    add_nonneg (fpBarS_nonneg T pL qL hC n) (by rw [fpLossTerm_apply]; exact norm_nonneg _)
  exact mul_le_mul hinv (add_le_add le_rfl hloss) hsum_nn (inv_nonneg.mpr hv_pos.le)

private lemma fpIter_postFixed_step {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    {pL qL C vInit iInit : Fin N → ℝ} (hC : ∀ m, 0 ≤ C m)
    (hpost : IsPostFixedVI T v₀ r x pL qL C vInit iInit) (k : ℕ) :
    (∀ n, 0 < (fpIter T v₀ r x pL qL C vInit iInit k).1 n) ∧
      (∀ n, 0 ≤ (fpIter T v₀ r x pL qL C vInit iInit k).2 n) ∧
      (∀ n, (fpIter T v₀ r x pL qL C vInit iInit k).1 n ≤
        (fpIter T v₀ r x pL qL C vInit iInit (k + 1)).1 n) ∧
      (∀ n, (fpIter T v₀ r x pL qL C vInit iInit (k + 1)).2 n ≤
        (fpIter T v₀ r x pL qL C vInit iInit k).2 n) := by
  rw [isPostFixedVI_iff] at hpost
  induction k with
  | zero =>
      simp only [fpIter_zero, fpIter_succ]
      exact ⟨fun n ↦ (hpost n).1, fun n ↦ (hpost n).2.1,
        fun n ↦ (hpost n).2.2.1, fun n ↦ (hpost n).2.2.2⟩
  | succ k ih =>
      rcases ih with ⟨hv_pos, _, hv_le, hi_le⟩
      have hv_pos' : ∀ n, 0 < (fpIter T v₀ r x pL qL C vInit iInit (k + 1)).1 n :=
        fun n ↦ (hv_pos n).trans_le (hv_le n)
      have hi_nn' : ∀ n, 0 ≤ (fpIter T v₀ r x pL qL C vInit iInit (k + 1)).2 n := fun n ↦ by
        simp only [fpIter_succ]
        exact fpStepI_nonneg T r x pL qL hC _ (hv_pos n).le
      refine ⟨hv_pos', hi_nn', ?_, ?_⟩
      · intro n
        conv_lhs => rw [fpIter_succ (k := k)]
        conv_rhs => rw [fpIter_succ (k := k + 1)]
        dsimp only
        exact fpStepV_anti T v₀ hr hx pL qL C hi_nn' hi_le n
      · intro n
        conv_lhs => rw [fpIter_succ (k := k + 1)]
        conv_rhs => rw [fpIter_succ (k := k)]
        dsimp only
        exact fpStepI_anti T hr hx pL qL hC (hv_pos n) (hv_le n) hi_nn' hi_le

/-- Under `IsPostFixedVI`, `k ↦ (fpIter ... k).1 n` is monotone increasing. -/
theorem fpIter_fst_monotone {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    {pL qL C vInit iInit : Fin N → ℝ} (hC : ∀ m, 0 ≤ C m)
    (hpost : IsPostFixedVI T v₀ r x pL qL C vInit iInit) (n : Fin N) :
    Monotone (fun k ↦ (fpIter T v₀ r x pL qL C vInit iInit k).1 n) :=
  monotone_nat_of_le_succ fun k ↦ (fpIter_postFixed_step hr hx hC hpost k).2.2.1 n

/-- Under `IsPostFixedVI`, `k ↦ (fpIter ... k).2 n` is antitone decreasing. -/
theorem fpIter_snd_antitone {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    {pL qL C vInit iInit : Fin N → ℝ} (hC : ∀ m, 0 ≤ C m)
    (hpost : IsPostFixedVI T v₀ r x pL qL C vInit iInit) (n : Fin N) :
    Antitone (fun k ↦ (fpIter T v₀ r x pL qL C vInit iInit k).2 n) :=
  antitone_nat_of_succ_le fun k ↦ (fpIter_postFixed_step hr hx hC hpost k).2.2.2 n

/-- Under `IsPostFixedVI`, every voltage iterate `v^k n` is automatically strictly positive and at
most the lossless ceiling `√(fpRadicand T v₀ r x pL qL C 0 n)`. -/
theorem fpIter_fst_pos_and_le_lossless {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    {pL qL C vInit iInit : Fin N → ℝ} (hC : ∀ m, 0 ≤ C m)
    (hpost : IsPostFixedVI T v₀ r x pL qL C vInit iInit) (k : ℕ) (n : Fin N) :
    0 < (fpIter T v₀ r x pL qL C vInit iInit k).1 n ∧
      (fpIter T v₀ r x pL qL C vInit iInit k).1 n ≤
        Real.sqrt (fpRadicand T v₀ r x pL qL C 0 n) := by
  have hpos := (fpIter_postFixed_step hr hx hC hpost k).1 n
  have hceil : ∀ j : ℕ, (fpIter T v₀ r x pL qL C vInit iInit (j + 1)).1 n ≤
      Real.sqrt (fpRadicand T v₀ r x pL qL C 0 n) := by
    intro j
    simp only [fpIter_succ]
    rw [fpStepV_apply]
    exact Real.sqrt_le_sqrt (fpRadicand_anti T v₀ hr hx pL qL C (fun _ ↦ sq_nonneg _) n)
  rcases k with _ | k
  · exact ⟨hpos, ((fpIter_postFixed_step hr hx hC hpost 0).2.2.1 n).trans (hceil 0)⟩
  · exact ⟨hpos, hceil k⟩

/-- **Characterization of convergent Algorithm 1 limits** (`\label{eqn:FP_vi}`, `main.tex`
L301–307): whenever the Algorithm 1 iterates converge to `(vStar, iStar)` with `0 < vStar`, the
squared limits `((vStar)^2, (iStar)^2)` satisfy the fixed-point system `IsFixedPointVI`. -/
theorem isFixedPointVI_of_tendsto {N : ℕ} {T : RadialTreeTopology N}
    {v₀ : ℝ} {r x pL qL C vInit iInit vStar iStar : Fin N → ℝ}
    (hv_lim : ∀ n, Filter.Tendsto (fun k ↦ (fpIter T v₀ r x pL qL C vInit iInit k).1 n)
      Filter.atTop (nhds (vStar n)))
    (hi_lim : ∀ n, Filter.Tendsto (fun k ↦ (fpIter T v₀ r x pL qL C vInit iInit k).2 n)
      Filter.atTop (nhds (iStar n)))
    (hvStar_pos : ∀ n, 0 < vStar n) :
    IsFixedPointVI T v₀ r x pL qL C (fun n ↦ (vStar n) ^ 2) (fun n ↦ (iStar n) ^ 2) := by
  let vSeq : ℕ → Fin N → ℝ := fun k ↦ (fpIter T v₀ r x pL qL C vInit iInit k).1
  let iSeq : ℕ → Fin N → ℝ := fun k ↦ (fpIter T v₀ r x pL qL C vInit iInit k).2
  have hi_pi : Filter.Tendsto iSeq Filter.atTop (nhds iStar) := tendsto_pi_nhds.mpr hi_lim
  rw [isFixedPointVI_iff]
  refine ⟨?_, ?_⟩
  · ext n
    have hv_succ : Filter.Tendsto (fun k ↦ (vSeq (k + 1) n) ^ 2)
        Filter.atTop (nhds ((vStar n) ^ 2)) :=
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr (hv_lim n)).pow 2
    have hpos_ev : ∀ᶠ k in Filter.atTop, 0 < vSeq (k + 1) n :=
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr (hv_lim n)).eventually
        (Ioi_mem_nhds (hvStar_pos n))
    have hsq_ev : ∀ᶠ k in Filter.atTop, (vSeq (k + 1) n) ^ 2 =
        fpRadicand T v₀ r x pL qL C (fun m ↦ (iSeq k m) ^ 2) n := by
      filter_upwards [hpos_ev] with k hpos1
      have hv_eq : vSeq (k + 1) n = fpStepV T v₀ r x pL qL C (iSeq k) n := by
        dsimp [vSeq, iSeq]; simp only [fpIter_succ]
      rw [hv_eq, fpStepV_apply] at hpos1
      have hrad_nn : 0 ≤ fpRadicand T v₀ r x pL qL C (fun m ↦ (iSeq k m) ^ 2) n := by
        by_contra hneg
        push Not at hneg
        linarith [Real.sqrt_eq_zero_of_nonpos hneg.le]
      rw [hv_eq, fpStepV_apply, Real.sq_sqrt hrad_nn]
    have hcont_rad : Continuous (fun i : Fin N → ℝ ↦
        fpRadicand T v₀ r x pL qL C (fun m ↦ (i m) ^ 2) n) := by
      simp only [fpRadicand_apply, Matrix.mulVec, dotProduct]
      fun_prop
    have hrad_lim : Filter.Tendsto (fun k ↦
        fpRadicand T v₀ r x pL qL C (fun m ↦ (iSeq k m) ^ 2) n) Filter.atTop
        (nhds (fpRadicand T v₀ r x pL qL C (fun m ↦ (iStar m) ^ 2) n)) :=
      (hcont_rad.tendsto iStar).comp hi_pi
    exact tendsto_nhds_unique (hv_succ.congr' hsq_ev) hrad_lim
  · intro n
    have hi_succ : Filter.Tendsto (fun k ↦ iSeq (k + 1) n) Filter.atTop (nhds (iStar n)) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr (hi_lim n)
    have hi_succ_eq : ∀ k, iSeq (k + 1) n = fpStepI T r x pL qL C (vSeq k) (iSeq k) n := by
      intro k; dsimp [vSeq, iSeq]; simp only [fpIter_succ]
    simp_rw [hi_succ_eq] at hi_succ
    have hcont_loss : Continuous (fun i : Fin N → ℝ ↦
        fpLossTerm T r x (fun m ↦ (i m) ^ 2) n) := by
      simp only [fpLossTerm_apply, Matrix.mulVec, dotProduct]
      fun_prop
    have hloss_lim : Filter.Tendsto (fun k ↦
        fpLossTerm T r x (fun m ↦ (iSeq k m) ^ 2) n) Filter.atTop
        (nhds (fpLossTerm T r x (fun m ↦ (iStar m) ^ 2) n)) :=
      (hcont_loss.tendsto iStar).comp hi_pi
    have hrhs_lim : Filter.Tendsto (fun k ↦ fpStepI T r x pL qL C (vSeq k) (iSeq k) n)
        Filter.atTop
        (nhds ((vStar n)⁻¹ *
          (fpBarS T pL qL C n + fpLossTerm T r x (fun m ↦ (iStar m) ^ 2) n))) := by
      simp only [fpStepI_apply]
      exact ((hv_lim n).inv₀ (hvStar_pos n).ne').mul (tendsto_const_nhds.add hloss_lim)
    have hi_eq : iStar n =
        (vStar n)⁻¹ * (fpBarS T pL qL C n + fpLossTerm T r x (fun m ↦ (iStar m) ^ 2) n) :=
      tendsto_nhds_unique hi_succ hrhs_lim
    rw [hi_eq, mul_pow, inv_pow]

/-- **Monotone convergence of Algorithm 1**: under `IsPostFixedVI`, the simultaneous iterates
`(v^k, i^k)` converge monotonically to limits `(vStar, iStar)` with `0 < vStar` and `0 ≤ iStar`
whose squares `((vStar)^2, (iStar)^2)` solve the fixed-point system `IsFixedPointVI`. -/
theorem exists_tendsto_isFixedPointVI_of_isPostFixedVI {N : ℕ} {T : RadialTreeTopology N}
    {v₀ : ℝ} {r x : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    {pL qL C vInit iInit : Fin N → ℝ} (hC : ∀ m, 0 ≤ C m)
    (hpost : IsPostFixedVI T v₀ r x pL qL C vInit iInit) :
    ∃ vStar iStar : Fin N → ℝ,
      (∀ n, Filter.Tendsto (fun k ↦ (fpIter T v₀ r x pL qL C vInit iInit k).1 n)
        Filter.atTop (nhds (vStar n))) ∧
      (∀ n, Filter.Tendsto (fun k ↦ (fpIter T v₀ r x pL qL C vInit iInit k).2 n)
        Filter.atTop (nhds (iStar n))) ∧
      (∀ n, 0 < vStar n) ∧
      (∀ n, 0 ≤ iStar n) ∧
      IsFixedPointVI T v₀ r x pL qL C (fun n ↦ (vStar n) ^ 2) (fun n ↦ (iStar n) ^ 2) := by
  let vSeq : ℕ → Fin N → ℝ := fun k ↦ (fpIter T v₀ r x pL qL C vInit iInit k).1
  let iSeq : ℕ → Fin N → ℝ := fun k ↦ (fpIter T v₀ r x pL qL C vInit iInit k).2
  let vStar : Fin N → ℝ := fun n ↦ ⨆ k, vSeq k n
  let iStar : Fin N → ℝ := fun n ↦ ⨅ k, iSeq k n
  have hv_bdd : ∀ n, BddAbove (Set.range fun k ↦ vSeq k n) := fun n ↦
    ⟨Real.sqrt (fpRadicand T v₀ r x pL qL C 0 n), by
      rintro _ ⟨k, rfl⟩
      exact (fpIter_fst_pos_and_le_lossless hr hx hC hpost k n).2⟩
  have hi_bdd : ∀ n, BddBelow (Set.range fun k ↦ iSeq k n) := fun n ↦
    ⟨0, by
      rintro _ ⟨k, rfl⟩
      exact (fpIter_postFixed_step hr hx hC hpost k).2.1 n⟩
  have hv_lim : ∀ n, Filter.Tendsto (fun k ↦ vSeq k n) Filter.atTop (nhds (vStar n)) :=
    fun n ↦ tendsto_atTop_ciSup (fpIter_fst_monotone hr hx hC hpost n) (hv_bdd n)
  have hi_lim : ∀ n, Filter.Tendsto (fun k ↦ iSeq k n) Filter.atTop (nhds (iStar n)) :=
    fun n ↦ tendsto_atTop_ciInf (fpIter_snd_antitone hr hx hC hpost n) (hi_bdd n)
  have hvStar_pos : ∀ n, 0 < vStar n := fun n ↦
    ((fpIter_postFixed_step hr hx hC hpost 0).1 n).trans_le (le_ciSup (hv_bdd n) 0)
  have hiStar_nn : ∀ n, 0 ≤ iStar n := fun n ↦
    le_ciInf fun k ↦ (fpIter_postFixed_step hr hx hC hpost k).2.1 n
  exact ⟨vStar, iStar, hv_lim, hi_lim, hvStar_pos, hiStar_nn,
    isFixedPointVI_of_tendsto hv_lim hi_lim hvStar_pos⟩

/-- Limit bounding corollary: when `IsPostFixedVI` holds together with `vInit ≤ √(nuLowerOn)` and
`√(ellUpperOn) ≤ iInit`, the converged limits satisfy `(vStar n)^2 ≤ nuLowerOn ... n` and
`ellUpperOn ... n ≤ (iStar n)^2` with zero external positivity assumptions on intermediate
iterates. -/
theorem converged_limit_bounds_on_of_isPostFixedVI {N : ℕ} {T : RadialTreeTopology N}
    {v₀ : ℝ} (hv₀ : 0 < v₀) {r x : Fin N → ℝ} (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k)
    {pL qL C νFloor vInit iInit vStar iStar : Fin N → ℝ}
    (hne : ∃ p q P Q ν l : Fin N → ℝ,
      (p, q) ∈ failureInjectionSet pL qL 0 0 C Finset.univ ∧
        (∀ m, 0 < ν m ∧ νFloor m ≤ ν m) ∧ IsRadialDistFlow T v₀ r x p q P Q ν l)
    (hpost : IsPostFixedVI T v₀ r x pL qL C vInit iInit)
    (hvInit : ∀ n, vInit n ≤ Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor n))
    (hiInit : ∀ n, Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor n) ≤ iInit n)
    (hv_lim : ∀ n, Filter.Tendsto (fun k ↦ (fpIter T v₀ r x pL qL C vInit iInit k).1 n)
      Filter.atTop (nhds (vStar n)))
    (hi_lim : ∀ n, Filter.Tendsto (fun k ↦ (fpIter T v₀ r x pL qL C vInit iInit k).2 n)
      Filter.atTop (nhds (iStar n))) (n : Fin N) :
    (vStar n) ^ 2 ≤ nuLowerOn T v₀ r x pL qL C νFloor n ∧
      ellUpperOn T v₀ r x pL qL C νFloor n ≤ (iStar n) ^ 2 := by
  rcases hne with ⟨p0, q0, P0, Q0, ν0, l0, hpq0, hν0, hrad0⟩
  have hC : ∀ m, 0 ≤ C m := fun m ↦
    (failureInjectionSet_nonempty_iff.mp ⟨(p0, q0), hpq0⟩) m (Finset.mem_univ m)
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ (hr k).le
  have hx0 : ∀ k, 0 ≤ x k := fun k ↦ (hx k).le
  have hsq : ∀ k,
      ((fpIter T v₀ r x pL qL C vInit iInit k).1 n) ^ 2 ≤
        nuLowerOn T v₀ r x pL qL C νFloor n ∧
      ellUpperOn T v₀ r x pL qL C νFloor n ≤
        ((fpIter T v₀ r x pL qL C vInit iInit k).2 n) ^ 2 := fun k ↦
    fpIter_sq_bounds_on T hv₀ hr hx ⟨p0, q0, P0, Q0, ν0, l0, hpq0, hν0, hrad0⟩ hvInit hiInit k
      (fun j _ m ↦ (fpIter_postFixed_step hr0 hx0 hC hpost j).1 m)
      ((fpIter_postFixed_step hr0 hx0 hC hpost k).1 n).le
  exact ⟨le_of_tendsto ((hv_lim n).pow 2) (Filter.Eventually.of_forall fun k ↦ (hsq k).1),
    ge_of_tendsto ((hi_lim n).pow 2) (Filter.Eventually.of_forall fun k ↦ (hsq k).2)⟩

private def yTree3 : RadialTreeTopology 3 :=
  ⟨![0, 1, 1], fun n ↦ by fin_cases n <;> decide⟩

private lemma yTree3_isAncestor (i j : Fin 3) :
    yTree3.IsAncestor i j ↔ i = j ∨ i = 0 := by
  refine ⟨fun hij ↦ ?_, fun h ↦ ?_⟩
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact Or.inl (Fin.ext (by have := yTree3.isAncestor_le hij; omega))
    · rw [yTree3.isAncestor_iff] at hij
      rcases hij with rfl | ⟨p, hp, hpi⟩
      · exact Or.inl rfl
      · have hp0 : p = 0 := Fin.succ_inj.mp hp.symm; subst p
        exact Or.inr (Fin.ext (by have := yTree3.isAncestor_le hpi; omega))
    · rw [yTree3.isAncestor_iff] at hij
      rcases hij with rfl | ⟨p, hp, hpi⟩
      · exact Or.inl rfl
      · have hp0 : p = 0 := Fin.succ_inj.mp hp.symm; subst p
        exact Or.inr (Fin.ext (by have := yTree3.isAncestor_le hpi; omega))
  · rcases h with rfl | rfl
    · exact yTree3.isAncestor_self _
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact yTree3.isAncestor_self 0
      · exact (yTree3.isAncestor_iff _ _).mpr (Or.inr ⟨0, rfl, yTree3.isAncestor_self 0⟩)
      · exact (yTree3.isAncestor_iff _ _).mpr (Or.inr ⟨0, rfl, yTree3.isAncestor_self 0⟩)

private lemma yTree3_descendantMatrix (i j : Fin 3) :
    yTree3.descendantMatrix i j = if i = j ∨ i = 0 then 1 else 0 := by
  rw [yTree3.descendantMatrix_apply, if_congr (yTree3_isAncestor i j) rfl rfl]

private lemma norm_ofReal_add_I_le_abs_fp (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ≤ |a| + |b| := by
  calc ‖(a : ℂ) + Complex.I * (b : ℂ)‖
      ≤ ‖(a : ℂ)‖ + ‖Complex.I * (b : ℂ)‖ := norm_add_le _ _
    _ = |a| + |b| := by simp [Complex.norm_real, Real.norm_eq_abs]

private lemma halfDiskMaxVal_le_abs_add_fp (a b r : ℝ) (hr : 0 ≤ r) :
    halfDiskMaxVal a b r ≤ |a| + |b| + r := by
  obtain ⟨⟨w, hw, heq⟩, _⟩ := isGreatest_halfDisk_dist_complex a b hr
  rw [← heq]
  linarith [norm_sub_le ((a : ℂ) + Complex.I * (b : ℂ)) w, norm_ofReal_add_I_le_abs_fp a b,
    (mem_halfDisk_iff.mp hw).2]

private lemma fpLossTerm_le_add_fp {N : ℕ} (T : RadialTreeTopology N)
    {r x ell : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k)
    (hell : ∀ k, 0 ≤ ell k) (n : Fin N) :
    fpLossTerm T r x ell n ≤
      (((T.descendantMatrix - 1) * Matrix.diagonal r) *ᵥ ell) n +
        (((T.descendantMatrix - 1) * Matrix.diagonal x) *ᵥ ell) n := by
  rw [fpLossTerm_eq_norm_real_im]
  have h1 := norm_ofReal_add_I_le_abs_fp
    ((((T.descendantMatrix - 1) * Matrix.diagonal r) *ᵥ ell) n)
    ((((T.descendantMatrix - 1) * Matrix.diagonal x) *ᵥ ell) n)
  have hnn_r : 0 ≤ (((T.descendantMatrix - 1) * Matrix.diagonal r) *ᵥ ell) n := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (T.descendantMatrix_sub_one_mul_diagonal_nonneg hr n m) (hell m)
  have hnn_x : 0 ≤ (((T.descendantMatrix - 1) * Matrix.diagonal x) *ᵥ ell) n := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (T.descendantMatrix_sub_one_mul_diagonal_nonneg hx n m) (hell m)
  linarith [h1, abs_of_nonneg hnn_r, abs_of_nonneg hnn_x]

/-- Unconditional non-degenerate `IsPostFixedVI` producer on a 4-bus branching Y-tree (`N = 3`,
`D - I ≠ 0`) with strictly positive line impedances, loads, inverter capacities, and voltage
initialization. -/
theorem fourBusYTree_isPostFixedVI :
    IsPostFixedVI ⟨![0, 1, 1], fun n ↦ by fin_cases n <;> decide⟩ 1
      ![1 / 20, 1 / 20, 1 / 20] ![1 / 20, 1 / 20, 1 / 20]
      ![1 / 80, 437 / 2980, 437 / 2980] ![1 / 80, 293 / 1490, 293 / 1490]
      ![1 / 20, 1 / 20, 1 / 20] ![3 / 4, 3 / 4, 3 / 4] ![2, 1, 1] := by
  change IsPostFixedVI yTree3 1
      ![1 / 20, 1 / 20, 1 / 20] ![1 / 20, 1 / 20, 1 / 20]
      ![1 / 80, 437 / 2980, 437 / 2980] ![1 / 80, 293 / 1490, 293 / 1490]
      ![1 / 20, 1 / 20, 1 / 20] ![3 / 4, 3 / 4, 3 / 4] ![2, 1, 1]
  let T := yTree3
  let r : Fin 3 → ℝ := ![1 / 20, 1 / 20, 1 / 20]
  let x : Fin 3 → ℝ := ![1 / 20, 1 / 20, 1 / 20]
  let pL : Fin 3 → ℝ := ![1 / 80, 437 / 2980, 437 / 2980]
  let qL : Fin 3 → ℝ := ![1 / 80, 293 / 1490, 293 / 1490]
  let C : Fin 3 → ℝ := ![1 / 20, 1 / 20, 1 / 20]
  let vInit : Fin 3 → ℝ := ![3 / 4, 3 / 4, 3 / 4]
  let iInit : Fin 3 → ℝ := ![2, 1, 1]
  have hTd : ∀ i j : Fin 3, T.descendantMatrix i j = if i = j ∨ i = 0 then 1 else 0 :=
    yTree3_descendantMatrix
  have hr0 : ∀ k : Fin 3, 0 ≤ r k := fun k ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [r]
  have hx0 : ∀ k : Fin 3, 0 ≤ x k := fun k ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [x]
  have hC0 : ∀ k : Fin 3, 0 ≤ C k := fun k ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [C]
  rw [isPostFixedVI_iff]
  intro n
  have hv_pos : 0 < vInit n := by
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> norm_num [vInit]
  have hi_nn : 0 ≤ iInit n := by
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> norm_num [iInit]
  have hv_le : vInit n ≤ fpStepV T 1 r x pL qL C iInit n := by
    rw [fpStepV_apply, ← Real.sqrt_sq hv_pos.le]
    apply Real.sqrt_le_sqrt
    rw [fpRadicand_apply]
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
      · simp only [T.resistanceMatrix_apply, T.reactanceMatrix_apply, T.lossVoltageMatrix_def,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, smul_eq_mul, hTd]
        norm_num [r, x, pL, qL, C, vInit, iInit]
  have hi_le : fpStepI T r x pL qL C vInit iInit n ≤ iInit n := by
    rw [fpStepI_apply]
    have hbarS_le : fpBarS T pL qL C n ≤
        |(T.descendantMatrix *ᵥ pL) n| + |(T.descendantMatrix *ᵥ qL) n| +
          (T.descendantMatrix *ᵥ C) n := by
      rw [fpBarS_apply]
      exact halfDiskMaxVal_le_abs_add_fp _ _ _ (by
        rw [T.descendantMatrix_mulVec_apply]; exact Finset.sum_nonneg fun m _ ↦ hC0 m)
    have hloss_le := fpLossTerm_le_add_fp T hr0 hx0 (fun m ↦ sq_nonneg (iInit m)) n
    have hmul_ub := mul_le_mul_of_nonneg_left (add_le_add hbarS_le hloss_le)
      (inv_nonneg.mpr hv_pos.le)
    refine hmul_ub.trans ?_
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
          Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, hTd]
        norm_num [r, x, pL, qL, C, vInit, iInit]
  exact ⟨hv_pos, hi_nn, hv_le, hi_le⟩

/-- Unconditional joint-hypothesis witness for `exists_tendsto_isFixedPointVI_of_isPostFixedVI` and
`converged_limit_bounds_on_of_isPostFixedVI` on a 4-bus branching Y-tree (`D - I ≠ 0`), certifying
nonemptiness `hne`, `IsPostFixedVI`, and initial universal bounds `vInit ≤ √(nuLowerOn)` and
`√(ellUpperOn) ≤ iInit` simultaneously. -/
theorem fourBusYTree_postFixed_joint_witness :
    let T : RadialTreeTopology 3 := ⟨![0, 1, 1], fun n ↦ by fin_cases n <;> decide⟩
    let v₀ : ℝ := 1
    let r : Fin 3 → ℝ := ![1 / 20, 1 / 20, 1 / 20]
    let x : Fin 3 → ℝ := ![1 / 20, 1 / 20, 1 / 20]
    let pL : Fin 3 → ℝ := ![1 / 80, 437 / 2980, 437 / 2980]
    let qL : Fin 3 → ℝ := ![1 / 80, 293 / 1490, 293 / 1490]
    let C : Fin 3 → ℝ := ![1 / 20, 1 / 20, 1 / 20]
    let νFloor : Fin 3 → ℝ := ![9 / 16, 9 / 16, 9 / 16]
    let vInit : Fin 3 → ℝ := ![3 / 4, 3 / 4, 3 / 4]
    let iInit : Fin 3 → ℝ := ![2, 1, 1]
    T.descendantMatrix - 1 ≠ 0 ∧
      (∃ p q P Q ν l : Fin 3 → ℝ,
        (p, q) ∈ failureInjectionSet pL qL 0 0 C Finset.univ ∧
          (∀ m, 0 < ν m ∧ νFloor m ≤ ν m) ∧ IsRadialDistFlow T v₀ r x p q P Q ν l) ∧
      IsPostFixedVI T v₀ r x pL qL C vInit iInit ∧
      (∀ n, vInit n ≤ Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor n)) ∧
      (∀ n, Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor n) ≤ iInit n) := by
  intro T v₀ r x pL qL C νFloor vInit iInit
  have hDI_ne : T.descendantMatrix - 1 ≠ 0 := by
    intro h0
    have h01 := congr_fun (congr_fun h0 0) 1
    rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1), Matrix.zero_apply,
      show T = yTree3 from rfl, yTree3_descendantMatrix] at h01
    norm_num at h01
  let pG : Fin 3 → ℝ := ![1 / 40, 0, 0]
  let qG : Fin 3 → ℝ := ![1 / 40, 0, 0]
  let PNom : Fin 3 → ℝ := ![3 / 10, 3 / 20, 3 / 20]
  let QNom : Fin 3 → ℝ := ![4 / 10, 1 / 5, 1 / 5]
  let νNom : Fin 3 → ℝ := ![149 / 160, 106873 / 119200, 106873 / 119200]
  let lNom : Fin 3 → ℝ := ![1 / 4, 10 / 149, 10 / 149]
  have hTp : ∀ k : Fin 3, T.parent k = if k = 0 then 0 else 1 := fun k ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> rfl
  have hnom : IsInverterFeasible C pG qG := by
    rw [isInverterFeasible_iff]; intro n
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
      refine ⟨by norm_num [pG], ?_⟩
    · simp only [pG, qG, C, Matrix.cons_val_zero]
      rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_le_iff]
      exact ⟨by norm_num, by norm_num⟩
    · simp [pG, qG, C]
    · simp [pG, qG, C]
  have hrad : IsRadialDistFlow T v₀ r x (pG - pL) (qG - qL) PNom QNom νNom lNom := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext n
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        · simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            T.incidenceSubmatrix_apply, Matrix.transpose_apply, pG, pL, PNom, r, lNom, hTp]
          norm_num
    · ext n
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        · simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            T.incidenceSubmatrix_apply, Matrix.transpose_apply, qG, qL, QNom, x, lNom, hTp]
          norm_num
    · ext n
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three, T.incidenceSubmatrix_apply, T.referenceIncidenceCol_apply,
            v₀, νNom, r, x, PNom, QNom, lNom, hTp]
          norm_num
    · intro m
      have hb0 : T.busVoltage 1 νNom 0 = 1 := T.busVoltage_zero 1 νNom
      have hb1 : T.busVoltage 1 νNom 1 = 149 / 160 := by
        rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, T.busVoltage_succ]; norm_num [νNom]
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
        · rw [hTp]; norm_num [v₀, hb0, hb1, lNom, PNom, QNom]
  have hν_floor : ∀ m : Fin 3, 0 < νNom m ∧ νFloor m ≤ νNom m := fun m ↦ by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
      constructor <;> norm_num [νNom, νFloor]
  have hpq : (pG - pL, qG - qL) ∈ failureInjectionSet pL qL 0 0 C Finset.univ :=
    mem_failureInjectionSet_univ_iff.mpr ⟨pG, qG, rfl, rfl, hnom⟩
  have hpost : IsPostFixedVI T v₀ r x pL qL C vInit iInit := fourBusYTree_isPostFixedVI
  have hr_pos : ∀ k : Fin 3, 0 < r k := fun k ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [r]
  have hx_pos : ∀ k : Fin 3, 0 < x k := fun k ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [x]
  have hC0 : ∀ k : Fin 3, 0 ≤ C k := fun k ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [C]
  have hfloor_pos : ∀ m : Fin 3, 0 < νFloor m := fun m ↦ by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> norm_num [νFloor]
  have hds0 : T.descendantSet 0 = {0, 1, 2} := by
    ext m; rw [T.mem_descendantSet_iff, show T = yTree3 from rfl, yTree3_isAncestor]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> simp
  have hds1 : T.descendantSet 1 = {1} := by
    ext m; rw [T.mem_descendantSet_iff, show T = yTree3 from rfl, yTree3_isAncestor]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> simp
  have hds2 : T.descendantSet 2 = {2} := by
    ext m; rw [T.mem_descendantSet_iff, show T = yTree3 from rfl, yTree3_isAncestor]
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> simp
  have hi_cert : ∀ n : Fin 3, Real.sqrt (ellUpperOn T v₀ r x pL qL C νFloor n) ≤ iInit n := by
    intro n
    have hne_n : (slotCurrentSetOn T v₀ r x pL qL 0 0 C νFloor Finset.univ n).Nonempty :=
      ⟨lNom n, mem_slotCurrentSetOn_iff.mpr
        ⟨pG - pL, qG - qL, PNom, QNom, νNom, lNom, hpq, hν_floor, hrad, rfl⟩⟩
    refine (ellUpperOn_le_of_pos_floor T zero_lt_one r x pL qL C νFloor hfloor_pos n
      hne_n).trans ?_
    have hk_ub : ∀ k : Fin 3, halfDiskMaxVal (pL k) (qL k) (C k) / Real.sqrt (νFloor k) ≤
        (|pL k| + |qL k| + C k) / (3 / 4) := fun k ↦ by
      have hsq34 : Real.sqrt (νFloor k) = 3 / 4 := by
        have hv : νFloor k = (3 / 4 : ℝ) ^ 2 := by
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num [νFloor]
        rw [hv, Real.sqrt_sq (by norm_num)]
      rw [hsq34]
      exact div_le_div_of_nonneg_right (halfDiskMaxVal_le_abs_add_fp _ _ _ (hC0 k)) (by norm_num)
    refine (Finset.sum_le_sum fun k _ ↦ hk_ub k).trans ?_
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · rw [hds0]; norm_num [pL, qL, C, iInit]
    · rw [hds1]; norm_num [pL, qL, C, iInit]
    · rw [hds2]; norm_num [pL, qL, C, iInit]
  have hv_cert : ∀ n : Fin 3, vInit n ≤ Real.sqrt (nuLowerOn T v₀ r x pL qL C νFloor n) := by
    intro n
    refine (isPostFixedVI_iff.mp hpost n).2.2.1.trans ?_
    exact fpStepV_le_sqrt_nuLowerOn T zero_lt_one hr_pos hx_pos pL qL C νFloor iInit n
      ⟨νNom n, mem_slotVoltageSetOn_iff.mpr
        ⟨pG - pL, qG - qL, PNom, QNom, νNom, lNom, hpq, hν_floor, hrad, rfl⟩⟩ hi_cert
  exact ⟨hDI_ne, ⟨pG - pL, qG - qL, PNom, QNom, νNom, lNom, hpq, hν_floor, hrad⟩,
    hpost, hv_cert, hi_cert⟩

/-! ### 5. Section V-B Online Bound-Quality Sandwich -/

/-- Worst-case lossless power injection `(p̃, q̃) := (-pL, -qL - C)` used in Section V-B to
certify the approximation quality of `(ν̂^L, ℓ̂^U)` online. -/
def worstLosslessInjection {N : ℕ} (pL qL C : Fin N → ℝ) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (-pL, -qL - C)

/-- Unapplied definition of `worstLosslessInjection`. -/
theorem worstLosslessInjection_def {N : ℕ} (pL qL C : Fin N → ℝ) :
    worstLosslessInjection pL qL C = (-pL, -qL - C) := by rfl

/-- Active-power component of `worstLosslessInjection`. -/
@[simp]
theorem worstLosslessInjection_fst {N : ℕ} (pL qL C : Fin N → ℝ) :
    (worstLosslessInjection pL qL C).1 = -pL := by rfl

/-- Reactive-power component of `worstLosslessInjection`. -/
@[simp]
theorem worstLosslessInjection_snd {N : ℕ} (pL qL C : Fin N → ℝ) :
    (worstLosslessInjection pL qL C).2 = -qL - C := by rfl

/-- `worstLosslessInjection pL qL C` is inverter-feasible whenever `0 ≤ C`. -/
theorem worstLosslessInjection_mem_failureInjectionSet {N : ℕ} {pL qL C : Fin N → ℝ}
    (hC : ∀ m, 0 ≤ C m) :
    worstLosslessInjection pL qL C ∈ failureInjectionSet pL qL 0 0 C Finset.univ := by
  rw [worstLosslessInjection_def, mem_failureInjectionSet_univ_iff]
  exact ⟨0, -C, (zero_sub pL).symm, by ext m; simp; ring, zero_neg_capacity_inverterFeasible hC⟩

/-- Section V-B online error sandwich: for any operating-regime DistFlow solution `(P, Q, ν, l)`
under an inverter-feasible injection `(p, q)` and any certified bounds `(vHatL)^2 ≤ nuLowerOn` and
`ellUpperOn ≤ (iHatU)^2`, the unknown bound gaps are sandwiched by the observable gaps
`ν n - (vHatL n)^2` and `(iHatU n)^2 - l n`. -/
theorem online_bound_error_sandwich_on {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    (hv₀ : 0 < v₀) {r x : Fin N → ℝ} (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k)
    {pL qL C νFloor p q P Q ν l vHatL iHatU : Fin N → ℝ}
    (hpq : (p, q) ∈ failureInjectionSet pL qL 0 0 C Finset.univ)
    (hν : ∀ m, 0 < ν m ∧ νFloor m ≤ ν m)
    (hrad : IsRadialDistFlow T v₀ r x p q P Q ν l)
    {n : Fin N}
    (hvHat : (vHatL n) ^ 2 ≤ nuLowerOn T v₀ r x pL qL C νFloor n)
    (hiHat : ellUpperOn T v₀ r x pL qL C νFloor n ≤ (iHatU n) ^ 2) :
    (0 ≤ nuLowerOn T v₀ r x pL qL C νFloor n - (vHatL n) ^ 2 ∧
        nuLowerOn T v₀ r x pL qL C νFloor n - (vHatL n) ^ 2 ≤ ν n - (vHatL n) ^ 2) ∧
      (0 ≤ (iHatU n) ^ 2 - ellUpperOn T v₀ r x pL qL C νFloor n ∧
        (iHatU n) ^ 2 - ellUpperOn T v₀ r x pL qL C νFloor n ≤ (iHatU n) ^ 2 - l n) := by
  have hν_lo : nuLowerOn T v₀ r x pL qL C νFloor n ≤ ν n := by
    rw [nuLowerOn_apply]
    exact slotNuLowerOn_le_of_isRadialDistFlow hpq hν hrad n
  have hl_hi : l n ≤ ellUpperOn T v₀ r x pL qL C νFloor n := by
    rw [ellUpperOn_apply]
    exact le_slotEllUpperOn_of_isRadialDistFlow hv₀ hr hx hpq hν hrad n
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### 6. Genuine-Carrier Proposition 1 Errata Counterexamples (`README.md#formalization-notes`
backing) -/

/-- **Errata counterexample 1**: on a concrete 2-bus (`N = 1`) radial distribution line with
`v₀ = 1`, `r = x = C = ![1/20]`, and `pL = qL = 0`, initializing Algorithm 1 with nonzero negative
`vInit = ![-1]` (`vInit 0 ≤ √(nuLowerOn)`) and valid `iInit = ![15]` (`√(ellUpperOn) ≤ iInit 0`)
yields `(fpIter ... 1).2 0 < 0 ≤ √(ellUpperOn)`, refuting `√(ℓ^U) ≤ i^1` without `0 < v^k`. -/
theorem fpIter_neg_vInit_counterexample_on :
    let T : RadialTreeTopology 1 := ⟨![0], fun n ↦ by fin_cases n; decide⟩
    let r : Fin 1 → ℝ := ![1 / 20]
    let x : Fin 1 → ℝ := ![1 / 20]
    let C : Fin 1 → ℝ := ![1 / 20]
    let vInit : Fin 1 → ℝ := ![-1]
    let iInit : Fin 1 → ℝ := ![15]
    (slotVoltageSetOn T 1 r x 0 0 0 0 C 0 Finset.univ 0).Nonempty ∧
      (slotCurrentSetOn T 1 r x 0 0 0 0 C 0 Finset.univ 0).Nonempty ∧
      vInit 0 ≠ 0 ∧
      vInit 0 ≤ Real.sqrt (nuLowerOn T 1 r x 0 0 C 0 0) ∧
      Real.sqrt (ellUpperOn T 1 r x 0 0 C 0 0) ≤ iInit 0 ∧
      (fpIter T 1 r x 0 0 C vInit iInit 1).2 0 < 0 ∧
      (fpIter T 1 r x 0 0 C vInit iInit 1).2 0 < Real.sqrt (ellUpperOn T 1 r x 0 0 C 0 0) := by
  intro T r x C vInit iInit
  have hp0 : (0, 0) ∈ failureInjectionSet (0 : Fin 1 → ℝ) 0 0 0 C Finset.univ := by
    rw [mem_failureInjectionSet_univ_iff]
    exact ⟨0, 0, by simp, by simp,
      isInverterFeasible_iff.mpr fun n ↦ by fin_cases n; norm_num [C]⟩
  have hrad0 : IsRadialDistFlow T 1 r x 0 0 0 0 ![1] ![0] := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext n; fin_cases n; norm_num [T, r, Matrix.mulVec, dotProduct]
    · ext n; fin_cases n; norm_num [T, x, Matrix.mulVec, dotProduct]
    · ext n; fin_cases n; norm_num [T, r, x, Matrix.mulVec, dotProduct]
    · intro m; obtain rfl : m = 0 := Subsingleton.elim m 0
      have hp : T.parent 0 = 0 := rfl
      rw [hp, T.busVoltage_zero]; norm_num
  have hν0 : ∀ m : Fin 1, 0 < (![1] : Fin 1 → ℝ) m ∧ (0 : Fin 1 → ℝ) m ≤ (![1] : Fin 1 → ℝ) m :=
    fun m ↦ by fin_cases m; norm_num
  have hne_v : (slotVoltageSetOn T 1 r x 0 0 0 0 C 0 Finset.univ 0).Nonempty :=
    ⟨1, 0, 0, 0, 0, ![1], ![0], hp0, hν0, hrad0, rfl⟩
  have hne_l : (slotCurrentSetOn T 1 r x 0 0 0 0 C 0 Finset.univ 0).Nonempty :=
    ⟨0, 0, 0, 0, 0, ![1], ![0], hp0, hν0, hrad0, rfl⟩
  have hell_le : ellUpperOn T 1 r x 0 0 C 0 0 ≤ 225 := by
    rw [ellUpperOn_apply, slotEllUpperOn_apply]
    refine csSup_le hne_l ?_
    rintro _ ⟨p, q, P, Q, ν, l, hpq, hν, hrad, rfl⟩
    obtain ⟨pG, qG, rfl, rfl, hinv⟩ := mem_failureInjectionSet_univ_iff.mp hpq
    rw [isInverterFeasible_iff] at hinv
    have helim := isRadialDistFlow_elim one_ne_zero (fun m ↦ (hν m).1.ne') hrad
    have hvn := congrFun helim.v_eq 0
    have hre := (Complex.abs_re_le_norm ((pG 0 : ℂ) + Complex.I * (qG 0 : ℂ))).trans (hinv 0).2
    have him := (Complex.abs_im_le_norm ((pG 0 : ℂ) + Complex.I * (qG 0 : ℂ))).trans (hinv 0).2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero] at hre
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add] at him
    have hp_le : pG 0 ≤ 1 / 20 := (le_abs_self _).trans (by simpa [C] using hre)
    have hq_le : qG 0 ≤ 1 / 20 := (le_abs_self _).trans (by simpa [C] using him)
    have hanc : T.IsAncestor 0 0 := T.isAncestor_self 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, T.resistanceMatrix_apply, T.reactanceMatrix_apply,
      T.lossVoltageMatrix_def, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      T.descendantMatrix_apply, hanc, ↓reduceIte, r, x, Matrix.cons_val_zero] at hvn
    have hv_pos : 0 < ν 0 := (hν 0).1
    linarith
  have hi_ge : Real.sqrt (ellUpperOn T 1 r x 0 0 C 0 0) ≤ iInit 0 := by
    have h15 : Real.sqrt 225 = 15 := by
      rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa [iInit, h15] using Real.sqrt_le_sqrt hell_le
  have hi1_neg : (fpIter T 1 r x 0 0 C vInit iInit 1).2 0 < 0 := by
    simp only [fpIter_succ, fpIter_zero, fpStepI_apply, fpBarS_apply]
    have hD0 : (T.descendantMatrix *ᵥ (0 : Fin 1 → ℝ)) 0 = 0 := by simp
    have hDC : (T.descendantMatrix *ᵥ C) 0 = 1 / 20 := by
      rw [T.descendantMatrix_mulVec_apply]
      have hds : T.descendantSet 0 = {0} := by ext m; fin_cases m; simp
      rw [hds]; norm_num [C]
    rw [hD0, hDC, halfDiskMaxVal_zero_left (by norm_num)]
    have hl_nn : 0 ≤ fpLossTerm T r x (fun m ↦ (iInit m) ^ 2) 0 := by
      rw [fpLossTerm_apply]; exact norm_nonneg _
    have hv0_val : vInit 0 = -1 := rfl
    rw [hv0_val]
    linarith
  exact ⟨hne_v, hne_l, by norm_num [vInit],
    by linarith [Real.sqrt_nonneg (nuLowerOn T 1 r x 0 0 C 0 0), show vInit 0 = -1 from rfl],
    hi_ge, hi1_neg, hi1_neg.trans_le (Real.sqrt_nonneg _)⟩

/-- **Errata counterexample 2**: on a concrete 2-bus (`N = 1`) radial line with `v₀ = 1`,
`r = ![3/100]`, `x = ![4/100]`, `pL = qL = 0`, and `C = ![1/20]`, an explicit rational
inverter-feasible injection admits a positive-voltage DistFlow solution (`ν = ![10⁻⁶]`) with
`l 0 = 1002001 / 2500 > 400`, forcing `fpRadicand ... (iInit^2) 0 < 0` for every `iInit`
satisfying `√(ellUpperOn ... 0 0) ≤ iInit 0`. -/
theorem unconstrained_voltage_collapse_radicand_neg_on :
    let T : RadialTreeTopology 1 := ⟨![0], fun n ↦ by fin_cases n; decide⟩
    let r : Fin 1 → ℝ := ![3 / 100]
    let x : Fin 1 → ℝ := ![4 / 100]
    let C : Fin 1 → ℝ := ![1 / 20]
    ∃ p q P Q ν l : Fin 1 → ℝ,
      (p, q) ∈ failureInjectionSet 0 0 0 0 C Finset.univ ∧
      (∀ m, 0 < ν m) ∧
      IsRadialDistFlow T 1 r x p q P Q ν l ∧
      ∀ iInit : Fin 1 → ℝ,
        Real.sqrt (ellUpperOn T 1 r x 0 0 C 0 0) ≤ iInit 0 →
        fpRadicand T 1 r x 0 0 C (fun m ↦ (iInit m) ^ 2) 0 < 0 := by
  intro T r x C
  let p : Fin 1 → ℝ := ![3003 / 250000]
  let q : Fin 1 → ℝ := ![4004 / 250000]
  let P : Fin 1 → ℝ := ![3003 / 250]
  let Q : Fin 1 → ℝ := ![2002 / 125]
  let ν : Fin 1 → ℝ := ![1 / 1000000]
  let l : Fin 1 → ℝ := ![1002001 / 2500]
  have hpq : (p, q) ∈ failureInjectionSet 0 0 0 0 C Finset.univ := by
    rw [mem_failureInjectionSet_univ_iff]
    refine ⟨p, q, by simp, by simp, isInverterFeasible_iff.mpr fun n ↦ ?_⟩
    fin_cases n
    refine ⟨by norm_num [p], ?_⟩
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add, p, q, C]
    rw [Real.sqrt_le_iff]
    norm_num
  have hν_pos : ∀ m : Fin 1, 0 < ν m := fun m ↦ by fin_cases m; norm_num [ν]
  have hrad : IsRadialDistFlow T 1 r x p q P Q ν l := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext n; fin_cases n; norm_num [T, p, P, r, l, Matrix.mulVec, dotProduct]
    · ext n; fin_cases n; norm_num [T, q, Q, x, l, Matrix.mulVec, dotProduct]
    · ext n; fin_cases n; norm_num [T, ν, r, x, P, Q, l, Matrix.mulVec, dotProduct]
    · intro m; obtain rfl : m = 0 := Subsingleton.elim m 0
      have hp0 : T.parent 0 = 0 := rfl
      rw [hp0, T.busVoltage_zero]; norm_num [l, P, Q]
  refine ⟨p, q, P, Q, ν, l, hpq, hν_pos, hrad, fun iInit hi ↦ ?_⟩
  have hr_pos : ∀ k : Fin 1, 0 < r k := fun k ↦ by fin_cases k; norm_num [r]
  have hx_pos : ∀ k : Fin 1, 0 < x k := fun k ↦ by fin_cases k; norm_num [x]
  have hl_le : l 0 ≤ ellUpperOn T 1 r x 0 0 C 0 0 := by
    rw [ellUpperOn_apply]
    exact le_slotEllUpperOn_of_isRadialDistFlow zero_lt_one hr_pos hx_pos hpq
      (fun m ↦ ⟨hν_pos m, (hν_pos m).le⟩) hrad 0
  have hl_nn : 0 ≤ l 0 := by norm_num [l]
  have hsqrt_l : Real.sqrt (l 0) ≤ iInit 0 := (Real.sqrt_le_sqrt hl_le).trans hi
  have hi_sq : 1002001 / 2500 ≤ (iInit 0) ^ 2 := by
    have h1 : l 0 = (Real.sqrt (l 0)) ^ 2 := (Real.sq_sqrt hl_nn).symm
    have h2 : (Real.sqrt (l 0)) ^ 2 ≤ (iInit 0) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_l 2
    simpa [l] using h1.trans_le h2
  have hanc : T.IsAncestor 0 0 := T.isAncestor_self 0
  rw [fpRadicand_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.zero_apply, Pi.add_apply,
    mul_zero, zero_add, T.reactanceMatrix_apply, T.lossVoltageMatrix_def, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, T.descendantMatrix_apply, hanc, ↓reduceIte,
    r, x, C, Matrix.cons_val_zero]
  linarith

end Papers.arxiv_2307_12277
