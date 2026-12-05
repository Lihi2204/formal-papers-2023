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

public import PaperLib.Optimization.BranchFlow.EliminatedDistFlow
public import Papers.arxiv_2307_12277.PlanarHalfDisk
public import Papers.arxiv_2307_12277.RolloutFormulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distribution System Settings, Failure Injection Sets, and Fixed-Point Operators

Shared definitions, canonical-carrier bridges, Appendix A Lemma 2, universal/slot DistFlow bounds,
and Algorithm 1 fixed-point operators for Kin Cheong Sou and Henrik Sandberg, *Resilient Scheduling
of Control Software Updates in Radial Power Distribution Systems* (`arXiv:2307.12277v1`), built on
`Optimization.RadialTreeTopology`, `Optimization.IsRadialDistFlow`,
`Optimization.IsEliminatedDistFlow`, and `Optimization.IsVoltageBounded` under standard Lean axioms.

## Source correspondence

- `\label{subsec:DSS_grid_code}`, `\label{eqn:lv_bounds}`
  (`main.tex` L201–219): `IsInverterFeasible` and `IsGridCodeSafe`.
- `\label{sec:problem_statement}`, `\label{eqn:SI}` (`main.tex` L246–257): `failureInjectionSet`,
  `mem_failureInjectionSet_iff`, `nominal_mem_failureInjectionSet`, and
  `failureInjectionSet_nonempty_iff`.
- `\label{thm:Ds_max}`,
  `\label{eqn:DS_max_parameters}` (`main.tex` L864–905): `dsMaxParamA`, `dsMaxParamB`,
  `dsMaxParamR`, `dsMaxAngle`, `dsMaxVal`, `descendantApparentPower`,
  `isGreatest_descendant_apparentPower`, and `sSup_descendant_apparentPower_eq`.
- `\label{subsec:vlb_iub}`, `\label{opt:vi_bounds_I}` (`main.tex` L262–321, L714–723):
  `slotVoltageSet`, `slotCurrentSet`, `slotNuLower`, `slotNuUpper`, `slotEllUpper`, `nuLower`,
  `ellUpper`, `fpBarS`, `fpLossTerm`, `fpRadicand`, `fpStepV`, `fpStepI`, `fpIter`, and
  `IsFixedPointVI`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_12277

open Matrix Optimization

/-! ### 1. Inverter Feasibility, Grid-Code Safety, and Failure Injection Sets -/

/-- Smart-inverter operating region requiring nonnegative active generation `0 ≤ pG n` and
apparent-power magnitude `‖pG n + I * qG n‖ ≤ C n` at every non-reference bus `n`. -/
def IsInverterFeasible {N : ℕ} (C pG qG : Fin N → ℝ) : Prop :=
  ∀ n : Fin N, 0 ≤ pG n ∧ ‖(pG n : ℂ) + Complex.I * (qG n : ℂ)‖ ≤ C n

/-- Unapplied definition of `IsInverterFeasible`. -/
theorem isInverterFeasible_def {N : ℕ} (C pG qG : Fin N → ℝ) :
    IsInverterFeasible C pG qG =
      ∀ n : Fin N, 0 ≤ pG n ∧ ‖(pG n : ℂ) + Complex.I * (qG n : ℂ)‖ ≤ C n := by rfl

/-- Pointwise characterization of `IsInverterFeasible`. -/
@[simp, grind =]
theorem isInverterFeasible_iff {N : ℕ} {C pG qG : Fin N → ℝ} :
    IsInverterFeasible C pG qG ↔
      ∀ n : Fin N, 0 ≤ pG n ∧ ‖(pG n : ℂ) + Complex.I * (qG n : ℂ)‖ ≤ C n := by rfl

/-- Every feasible inverter generation profile witnesses `0 ≤ C n` at every bus `n`. -/
theorem IsInverterFeasible.nonneg_capacity {N : ℕ} {C pG qG : Fin N → ℝ}
    (h : IsInverterFeasible C pG qG) (n : Fin N) : 0 ≤ C n :=
  (norm_nonneg _).trans (h n).2

/-- Every bus injection of an inverter-feasible profile belongs to `halfDisk (C n)`. -/
theorem IsInverterFeasible.mem_halfDisk {N : ℕ} {C pG qG : Fin N → ℝ}
    (h : IsInverterFeasible C pG qG) (n : Fin N) :
    ((pG n : ℂ) + Complex.I * (qG n : ℂ)) ∈ halfDisk (C n) :=
  mem_halfDisk_ofReal_add_I_mul_iff.mpr (h n)

/-- Steady-state distribution grid-code safety predicate requiring squared nodal voltages `ν` to
satisfy `IsVoltageBounded νMin νMax ν` and squared branch currents `l` to satisfy `0 ≤ l ≤ lMax`. -/
def IsGridCodeSafe {N : ℕ} (νMin νMax lMax ν l : Fin N → ℝ) : Prop :=
  IsVoltageBounded νMin νMax ν ∧ ∀ n : Fin N, 0 ≤ l n ∧ l n ≤ lMax n

/-- Unapplied definition of `IsGridCodeSafe`. -/
theorem isGridCodeSafe_def {N : ℕ} (νMin νMax lMax ν l : Fin N → ℝ) :
    IsGridCodeSafe νMin νMax lMax ν l =
      (IsVoltageBounded νMin νMax ν ∧ ∀ n : Fin N, 0 ≤ l n ∧ l n ≤ lMax n) := by rfl

/-- Characterization of `IsGridCodeSafe`. -/
@[simp, grind =]
theorem isGridCodeSafe_iff {N : ℕ} {νMin νMax lMax ν l : Fin N → ℝ} :
    IsGridCodeSafe νMin νMax lMax ν l ↔
      IsVoltageBounded νMin νMax ν ∧ ∀ n : Fin N, 0 ≤ l n ∧ l n ≤ lMax n := by rfl

/-- Set `S(I)` of net active and reactive bus power injections `(p, q)` resulting from uncontrolled
inverter update failures on `I ⊆ Fin N` while buses outside `I` follow `(pGNom, qGNom)`. -/
def failureInjectionSet {N : ℕ} (pL qL pGNom qGNom C : Fin N → ℝ)
    (I : Finset (Fin N)) : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {pq | ∃ pG qG : Fin N → ℝ,
    pq.1 = pG - pL ∧ pq.2 = qG - qL ∧
      (∀ n ∈ I, 0 ≤ pG n ∧ ‖(pG n : ℂ) + Complex.I * (qG n : ℂ)‖ ≤ C n) ∧
      (∀ n, n ∉ I → pG n = pGNom n ∧ qG n = qGNom n)}

/-- Unapplied definition of `failureInjectionSet`. -/
theorem failureInjectionSet_def {N : ℕ} (pL qL pGNom qGNom C : Fin N → ℝ)
    (I : Finset (Fin N)) :
    failureInjectionSet pL qL pGNom qGNom C I =
      {pq | ∃ pG qG : Fin N → ℝ,
        pq.1 = pG - pL ∧ pq.2 = qG - qL ∧
          (∀ n ∈ I, 0 ≤ pG n ∧ ‖(pG n : ℂ) + Complex.I * (qG n : ℂ)‖ ≤ C n) ∧
          (∀ n, n ∉ I → pG n = pGNom n ∧ qG n = qGNom n)} := by rfl

/-- Membership characterization for `failureInjectionSet`. -/
@[simp]
theorem mem_failureInjectionSet_iff {N : ℕ} {pL qL pGNom qGNom C : Fin N → ℝ}
    {I : Finset (Fin N)} {pq : (Fin N → ℝ) × (Fin N → ℝ)} :
    pq ∈ failureInjectionSet pL qL pGNom qGNom C I ↔
      ∃ pG qG : Fin N → ℝ,
        pq.1 = pG - pL ∧ pq.2 = qG - qL ∧
          (∀ n ∈ I, 0 ≤ pG n ∧ ‖(pG n : ℂ) + Complex.I * (qG n : ℂ)‖ ≤ C n) ∧
          (∀ n, n ∉ I → pG n = pGNom n ∧ qG n = qGNom n) := by rfl

/-- At `I = ∅`, `failureInjectionSet` reduces to the singleton nominal net injection. -/
@[simp]
theorem failureInjectionSet_empty {N : ℕ} (pL qL pGNom qGNom C : Fin N → ℝ) :
    failureInjectionSet pL qL pGNom qGNom C ∅ = {(pGNom - pL, qGNom - qL)} := by
  ext ⟨p, q⟩
  simp only [mem_failureInjectionSet_iff, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
    not_false_eq_true, forall_const, true_and, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨pG, qG, hp, hq, hall⟩ ↦ ⟨?_, ?_⟩,
    fun ⟨hp, hq⟩ ↦ ⟨pGNom, qGNom, hp, hq, fun _ ↦ ⟨rfl, rfl⟩⟩⟩
  · rw [hp, show pG = pGNom from funext fun n ↦ (hall n).1]
  · rw [hq, show qG = qGNom from funext fun n ↦ (hall n).2]

/-- At `I = Finset.univ`, `failureInjectionSet` consists of all inverter-feasible injections. -/
theorem mem_failureInjectionSet_univ_iff {N : ℕ} {pL qL pGNom qGNom C : Fin N → ℝ}
    {pq : (Fin N → ℝ) × (Fin N → ℝ)} :
    pq ∈ failureInjectionSet pL qL pGNom qGNom C Finset.univ ↔
      ∃ pG qG : Fin N → ℝ, pq.1 = pG - pL ∧ pq.2 = qG - qL ∧ IsInverterFeasible C pG qG := by
  simp [mem_failureInjectionSet_iff, isInverterFeasible_iff]

/-- Whenever nominal generation satisfies `IsInverterFeasible`, the nominal net injection belongs
to `failureInjectionSet` for every subset `I`. -/
theorem nominal_mem_failureInjectionSet {N : ℕ} {pL qL pGNom qGNom C : Fin N → ℝ}
    (hnom : IsInverterFeasible C pGNom qGNom) (I : Finset (Fin N)) :
    (pGNom - pL, qGNom - qL) ∈ failureInjectionSet pL qL pGNom qGNom C I :=
  ⟨pGNom, qGNom, rfl, rfl, fun n _ ↦ hnom n, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Monotonicity of `failureInjectionSet` in `I` when nominal generation is feasible. -/
theorem failureInjectionSet_mono {N : ℕ} {pL qL pGNom qGNom C : Fin N → ℝ}
    (hnom : IsInverterFeasible C pGNom qGNom) {I₁ I₂ : Finset (Fin N)} (hsub : I₁ ⊆ I₂) :
    failureInjectionSet pL qL pGNom qGNom C I₁ ⊆ failureInjectionSet pL qL pGNom qGNom C I₂ := by
  rintro pq ⟨pG, qG, hp, hq, hin, hout⟩
  refine ⟨pG, qG, hp, hq, fun n hn2 ↦ ?_, fun n hn2 ↦ hout n fun hn1 ↦ hn2 (hsub hn1)⟩
  by_cases hn1 : n ∈ I₁
  · exact hin n hn1
  · rcases hout n hn1 with ⟨hpG, hqG⟩; rw [hpG, hqG]; exact hnom n

/-- `failureInjectionSet` is nonempty if and only if `0 ≤ C n` for all `n ∈ I`. -/
@[simp]
theorem failureInjectionSet_nonempty_iff {N : ℕ} {pL qL pGNom qGNom C : Fin N → ℝ}
    {I : Finset (Fin N)} :
    (failureInjectionSet pL qL pGNom qGNom C I).Nonempty ↔ ∀ n ∈ I, 0 ≤ C n := by
  refine ⟨fun ⟨_, pG, qG, _, _, hin, _⟩ n hn ↦ (norm_nonneg _).trans (hin n hn).2, fun hC ↦ ?_⟩
  let pG : Fin N → ℝ := fun n ↦ if n ∈ I then 0 else pGNom n
  let qG : Fin N → ℝ := fun n ↦ if n ∈ I then 0 else qGNom n
  refine ⟨(pG - pL, qG - qL), pG, qG, rfl, rfl, fun n hn ↦ ?_,
    fun n hn ↦ by simp [pG, qG, hn]⟩
  simp [pG, qG, hn, hC n hn]

/-! ### 2. Appendix A Lemma 2: Worst-Case Descendant Apparent Power -/

/-- Magnitude `|(D (p + I * q)) n|` of total net complex apparent power across
`T.descendantSet n`. -/
noncomputable def descendantApparentPower {N : ℕ} (T : RadialTreeTopology N)
    (p q : Fin N → ℝ) (n : Fin N) : ℝ :=
  ‖((T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) *ᵥ
      fun m ↦ (p m : ℂ) + Complex.I * (q m : ℂ)) : Fin N → ℂ) n‖

/-- Evaluation of `descendantApparentPower`. -/
@[simp]
theorem descendantApparentPower_apply {N : ℕ} (T : RadialTreeTopology N)
    (p q : Fin N → ℝ) (n : Fin N) :
    descendantApparentPower T p q n =
      ‖((T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) *ᵥ
          fun m ↦ (p m : ℂ) + Complex.I * (q m : ℂ)) : Fin N → ℂ) n‖ := by rfl

/-- Subtree-sum formula `‖∑ m ∈ T.descendantSet n, (p m + I * q m)‖` for
`descendantApparentPower`. -/
theorem descendantApparentPower_eq_norm_sum {N : ℕ} (T : RadialTreeTopology N)
    (p q : Fin N → ℝ) (n : Fin N) :
    descendantApparentPower T p q n =
      ‖∑ m ∈ T.descendantSet n, ((p m : ℂ) + Complex.I * (q m : ℂ))‖ := by
  rw [descendantApparentPower_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, T.descendantMatrix_apply,
    T.descendantSet_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> simp

/-- Active-power aggregate parameter `a` of Lemma 2. -/
def dsMaxParamA {N : ℕ} (T : RadialTreeTopology N) (pL pGNom : Fin N → ℝ)
    (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  (T.descendantMatrix *ᵥ fun m ↦ pL m - (1 - indicatorVec I m) * pGNom m) n

/-- Evaluation of `dsMaxParamA`. -/
@[simp]
theorem dsMaxParamA_apply {N : ℕ} (T : RadialTreeTopology N) (pL pGNom : Fin N → ℝ)
    (I : Finset (Fin N)) (n : Fin N) :
    dsMaxParamA T pL pGNom I n =
      (T.descendantMatrix *ᵥ fun m ↦ pL m - (1 - indicatorVec I m) * pGNom m) n := by rfl

/-- Reactive-power aggregate parameter `b` of Lemma 2. -/
def dsMaxParamB {N : ℕ} (T : RadialTreeTopology N) (qL qGNom : Fin N → ℝ)
    (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  (T.descendantMatrix *ᵥ fun m ↦ qL m - (1 - indicatorVec I m) * qGNom m) n

/-- Evaluation of `dsMaxParamB`. -/
@[simp]
theorem dsMaxParamB_apply {N : ℕ} (T : RadialTreeTopology N) (qL qGNom : Fin N → ℝ)
    (I : Finset (Fin N)) (n : Fin N) :
    dsMaxParamB T qL qGNom I n =
      (T.descendantMatrix *ᵥ fun m ↦ qL m - (1 - indicatorVec I m) * qGNom m) n := by rfl

/-- Capacity-radius aggregate parameter `r` of Lemma 2. -/
def dsMaxParamR {N : ℕ} (T : RadialTreeTopology N) (C : Fin N → ℝ)
    (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  (T.descendantMatrix *ᵥ fun m ↦ indicatorVec I m * C m) n

/-- Evaluation of `dsMaxParamR`. -/
@[simp]
theorem dsMaxParamR_apply {N : ℕ} (T : RadialTreeTopology N) (C : Fin N → ℝ)
    (I : Finset (Fin N)) (n : Fin N) :
    dsMaxParamR T C I n = (T.descendantMatrix *ᵥ fun m ↦ indicatorVec I m * C m) n := by rfl

/-- Critical angle parameter `θ` of Lemma 2. -/
noncomputable def dsMaxAngle {N : ℕ} (T : RadialTreeTopology N)
    (pL qL pGNom qGNom : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  halfDiskAngle (dsMaxParamA T pL pGNom I n) (dsMaxParamB T qL qGNom I n)

/-- Closed-form optimal objective value of Lemma 2. -/
noncomputable def dsMaxVal {N : ℕ} (T : RadialTreeTopology N)
    (pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  halfDiskMaxVal (dsMaxParamA T pL pGNom I n) (dsMaxParamB T qL qGNom I n)
    (dsMaxParamR T C I n)

/-- Unfolding of `dsMaxVal`. -/
theorem dsMaxVal_def {N : ℕ} (T : RadialTreeTopology N)
    (pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    dsMaxVal T pL qL pGNom qGNom C I n =
      halfDiskMaxVal (dsMaxParamA T pL pGNom I n) (dsMaxParamB T qL qGNom I n)
        (dsMaxParamR T C I n) := by rfl

private lemma sum_inter_eq_sum_indicatorVec {N : ℕ} (S I : Finset (Fin N)) (f : Fin N → ℝ) :
    ∑ m ∈ S ∩ I, f m = ∑ m ∈ S, indicatorVec I m * f m := by
  rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : m ∈ I <;> simp [hm]

private lemma dsMax_sum_decomp {N : ℕ} (T : RadialTreeTopology N)
    (u uG uGNom : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N)
    (hout : ∀ m, m ∉ I → uG m = uGNom m) :
    ∑ m ∈ T.descendantSet n, (uG m - u m) =
      -(dsMaxParamA T u uGNom I n - ∑ m ∈ T.descendantSet n ∩ I, uG m) := by
  rw [dsMaxParamA_apply, T.descendantMatrix_mulVec_apply, sum_inter_eq_sum_indicatorVec,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : m ∈ I
  · simp [hm]
  · simp only [indicatorVec_apply, hm, ↓reduceIte, hout m hm]; ring

/-- **Appendix A Lemma 2**: exact maximum of `e_nᵀ |D (p + I * q)|` over
all failure injections `(p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I`, proved via the
Minkowski sum of closed right half-disks and Lemma 1 (`exists_halfDisk_eq_halfDiskMaxVal`). -/
theorem isGreatest_descendant_apparentPower {N : ℕ} (T : RadialTreeTopology N)
    (pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N)
    (hC : ∀ m ∈ I, 0 ≤ C m) :
    IsGreatest ((fun pq : (Fin N → ℝ) × (Fin N → ℝ) ↦ descendantApparentPower T pq.1 pq.2 n) ''
      failureInjectionSet pL qL pGNom qGNom C I)
      (dsMaxVal T pL qL pGNom qGNom C I n) := by
  set a := dsMaxParamA T pL pGNom I n
  set b := dsMaxParamB T qL qGNom I n
  set r := dsMaxParamR T C I n
  have hr_eq : r = ∑ m ∈ T.descendantSet n ∩ I, C m := by
    rw [show r = dsMaxParamR T C I n from rfl, dsMaxParamR_apply,
      T.descendantMatrix_mulVec_apply, sum_inter_eq_sum_indicatorVec]
  have hr_nonneg : 0 ≤ r := hr_eq ▸ Finset.sum_nonneg fun m hm ↦ hC m (Finset.mem_inter.mp hm).2
  obtain ⟨pStar, qStar, hpStar, hpqStar, hvalStar⟩ :=
    exists_halfDisk_eq_halfDiskMaxVal a b hr_nonneg
  let wStar : ℂ := (pStar : ℂ) + Complex.I * (qStar : ℂ)
  have hwStar : wStar ∈ halfDisk (∑ m ∈ T.descendantSet n ∩ I, C m) :=
    hr_eq ▸ mem_halfDisk_ofReal_add_I_mul_iff.mpr ⟨hpStar, hpqStar⟩
  obtain ⟨pG0, qG0, hin0, hout0, hsum0⟩ :=
    exists_sum_eq_of_mem_halfDisk_sum (T.descendantSet n ∩ I)
      (fun m hm ↦ hC m (Finset.mem_inter.mp hm).2) hwStar
  let pG : Fin N → ℝ := fun m ↦ if m ∈ I then pG0 m else pGNom m
  let qG : Fin N → ℝ := fun m ↦ if m ∈ I then qG0 m else qGNom m
  have hmem_S : (pG - pL, qG - qL) ∈ failureInjectionSet pL qL pGNom qGNom C I := by
    refine ⟨pG, qG, rfl, rfl, fun m hmI ↦ ?_, fun m hmI ↦ by simp [pG, qG, hmI]⟩
    simp only [pG, qG, hmI, ↓reduceIte]
    by_cases hmd : m ∈ T.descendantSet n
    · exact hin0 m (Finset.mem_inter.mpr ⟨hmd, hmI⟩)
    · rcases hout0 m (fun h ↦ hmd (Finset.mem_inter.mp h).1) with ⟨hp0, hq0⟩
      simp [hp0, hq0, hC m hmI]
  have hobj : ∀ (pG' qG' : Fin N → ℝ), (∀ m, m ∉ I → pG' m = pGNom m ∧ qG' m = qGNom m) →
      descendantApparentPower T (pG' - pL) (qG' - qL) n =
        ‖((a : ℂ) + Complex.I * (b : ℂ)) -
          ∑ m ∈ T.descendantSet n ∩ I, ((pG' m : ℂ) + Complex.I * (qG' m : ℂ))‖ := by
    intro pG' qG' hout'
    rw [descendantApparentPower_eq_norm_sum]
    have hre : ∑ m ∈ T.descendantSet n, (pG' m - pL m) =
        -(a - ∑ m ∈ T.descendantSet n ∩ I, pG' m) :=
      dsMax_sum_decomp T pL pG' pGNom I n (fun m hm ↦ (hout' m hm).1)
    have him : ∑ m ∈ T.descendantSet n, (qG' m - qL m) =
        -(b - ∑ m ∈ T.descendantSet n ∩ I, qG' m) :=
      dsMax_sum_decomp T qL qG' qGNom I n (fun m hm ↦ (hout' m hm).2)
    have hsum_c : ∑ m ∈ T.descendantSet n,
        (((pG' - pL) m : ℂ) + Complex.I * ((qG' - qL) m : ℂ)) =
        -(((a : ℂ) + Complex.I * (b : ℂ)) -
          ∑ m ∈ T.descendantSet n ∩ I, ((pG' m : ℂ) + Complex.I * (qG' m : ℂ))) := by
      simp only [Pi.sub_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcast_p : (∑ m ∈ T.descendantSet n, ((pG' m - pL m : ℝ) : ℂ)) =
          ((∑ m ∈ T.descendantSet n, (pG' m - pL m) : ℝ) : ℂ) := by push_cast; rfl
      have hcast_q : (∑ m ∈ T.descendantSet n, ((qG' m - qL m : ℝ) : ℂ)) =
          ((∑ m ∈ T.descendantSet n, (qG' m - qL m) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast_p, hcast_q, hre, him]
      push_cast; ring
    rw [hsum_c, norm_neg]
  refine ⟨⟨(pG - pL, qG - qL), hmem_S, ?_⟩, ?_⟩
  · dsimp only
    rw [hobj pG qG (fun m hm ↦ by simp [pG, qG, hm])]
    have hsum_eq : ∑ m ∈ T.descendantSet n ∩ I, ((pG m : ℂ) + Complex.I * (qG m : ℂ)) = wStar := by
      rw [← hsum0]
      exact Finset.sum_congr rfl fun m hm ↦ by simp [pG, qG, (Finset.mem_inter.mp hm).2]
    rw [hsum_eq, show wStar = (pStar : ℂ) + Complex.I * (qStar : ℂ) from rfl, hvalStar,
      dsMaxVal_def]
  · rintro _ ⟨⟨p, q⟩, ⟨pG', qG', rfl, rfl, hin', hout'⟩, rfl⟩
    dsimp only
    rw [hobj pG' qG' hout', dsMaxVal_def]
    refine le_halfDiskMaxVal ?_
    change _ ∈ halfDisk r
    rw [hr_eq]
    exact sum_mem_halfDisk _ fun m hm ↦
      mem_halfDisk_ofReal_add_I_mul_iff.mpr (hin' m (Finset.mem_inter.mp hm).2)

/-- Supremum formulation of Appendix A Lemma 2. -/
theorem sSup_descendant_apparentPower_eq {N : ℕ} (T : RadialTreeTopology N)
    (pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N)
    (hC : ∀ m ∈ I, 0 ≤ C m) :
    sSup ((fun pq : (Fin N → ℝ) × (Fin N → ℝ) ↦ descendantApparentPower T pq.1 pq.2 n) ''
      failureInjectionSet pL qL pGNom qGNom C I) =
      dsMaxVal T pL qL pGNom qGNom C I n :=
  let h := isGreatest_descendant_apparentPower T pL qL pGNom qGNom C I n hC
  h.isLUB.csSup_eq ⟨_, h.1⟩

/-! ### 3. Universal & Slot DistFlow Bounds (`\eqref{opt:vi_bounds}`, `\eqref{opt:vi_bounds_I}`)
and Algorithm 1 (`\ref{alg:fixed_point}`) -/

/-- Set of positive-voltage DistFlow squared nodal voltages `ν n` achievable under `S(I)`. -/
def slotVoltageSet {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : Set ℝ :=
  {νn : ℝ | ∃ p q P Q ν l : Fin N → ℝ,
    (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I ∧
      (∀ m : Fin N, 0 < ν m) ∧ IsRadialDistFlow T v₀ r x p q P Q ν l ∧ ν n = νn}

/-- Unapplied definition of `slotVoltageSet`. -/
theorem slotVoltageSet_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotVoltageSet T v₀ r x pL qL pGNom qGNom C I n =
      {νn : ℝ | ∃ p q P Q ν l : Fin N → ℝ,
        (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I ∧
          (∀ m : Fin N, 0 < ν m) ∧ IsRadialDistFlow T v₀ r x p q P Q ν l ∧ ν n = νn} := by rfl

/-- Membership characterization for `slotVoltageSet`. -/
@[simp, grind =]
theorem mem_slotVoltageSet_iff {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x pL qL pGNom qGNom C : Fin N → ℝ} {I : Finset (Fin N)} {n : Fin N} {νn : ℝ} :
    νn ∈ slotVoltageSet T v₀ r x pL qL pGNom qGNom C I n ↔
      ∃ p q P Q ν l : Fin N → ℝ,
        (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I ∧
          (∀ m : Fin N, 0 < ν m) ∧ IsRadialDistFlow T v₀ r x p q P Q ν l ∧ ν n = νn := by rfl

/-- Set of positive-voltage DistFlow squared branch currents `l n` achievable under `S(I)`. -/
def slotCurrentSet {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : Set ℝ :=
  {ln : ℝ | ∃ p q P Q ν l : Fin N → ℝ,
    (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I ∧
      (∀ m : Fin N, 0 < ν m) ∧ IsRadialDistFlow T v₀ r x p q P Q ν l ∧ l n = ln}

/-- Unapplied definition of `slotCurrentSet`. -/
theorem slotCurrentSet_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotCurrentSet T v₀ r x pL qL pGNom qGNom C I n =
      {ln : ℝ | ∃ p q P Q ν l : Fin N → ℝ,
        (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I ∧
          (∀ m : Fin N, 0 < ν m) ∧ IsRadialDistFlow T v₀ r x p q P Q ν l ∧ l n = ln} := by rfl

/-- Membership characterization for `slotCurrentSet`. -/
@[simp, grind =]
theorem mem_slotCurrentSet_iff {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x pL qL pGNom qGNom C : Fin N → ℝ} {I : Finset (Fin N)} {n : Fin N} {ln : ℝ} :
    ln ∈ slotCurrentSet T v₀ r x pL qL pGNom qGNom C I n ↔
      ∃ p q P Q ν l : Fin N → ℝ,
        (p, q) ∈ failureInjectionSet pL qL pGNom qGNom C I ∧
          (∀ m : Fin N, 0 < ν m) ∧ IsRadialDistFlow T v₀ r x p q P Q ν l ∧ l n = ln := by rfl

/-- Worst-case slot squared voltage lower bound `ν^L_n(I)`. -/
noncomputable def slotNuLower {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  sInf (slotVoltageSet T v₀ r x pL qL pGNom qGNom C I n)

/-- Unapplied definition of `slotNuLower`. -/
theorem slotNuLower_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) :
    slotNuLower T v₀ r x pL qL pGNom qGNom C I =
      fun n ↦ sInf (slotVoltageSet T v₀ r x pL qL pGNom qGNom C I n) := by rfl

/-- Coordinate evaluation of `slotNuLower`. -/
@[simp]
theorem slotNuLower_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotNuLower T v₀ r x pL qL pGNom qGNom C I n =
      sInf (slotVoltageSet T v₀ r x pL qL pGNom qGNom C I n) := by rfl

/-- Worst-case slot squared voltage upper bound `ν^U_n(I)`. -/
noncomputable def slotNuUpper {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  sSup (slotVoltageSet T v₀ r x pL qL pGNom qGNom C I n)

/-- Unapplied definition of `slotNuUpper`. -/
theorem slotNuUpper_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) :
    slotNuUpper T v₀ r x pL qL pGNom qGNom C I =
      fun n ↦ sSup (slotVoltageSet T v₀ r x pL qL pGNom qGNom C I n) := by rfl

/-- Coordinate evaluation of `slotNuUpper`. -/
@[simp]
theorem slotNuUpper_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotNuUpper T v₀ r x pL qL pGNom qGNom C I n =
      sSup (slotVoltageSet T v₀ r x pL qL pGNom qGNom C I n) := by rfl

/-- Worst-case slot squared branch current upper bound `ℓ^U_n(I)`. -/
noncomputable def slotEllUpper {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) : ℝ :=
  sSup (slotCurrentSet T v₀ r x pL qL pGNom qGNom C I n)

/-- Unapplied definition of `slotEllUpper`. -/
theorem slotEllUpper_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) :
    slotEllUpper T v₀ r x pL qL pGNom qGNom C I =
      fun n ↦ sSup (slotCurrentSet T v₀ r x pL qL pGNom qGNom C I n) := by rfl

/-- Coordinate evaluation of `slotEllUpper`. -/
@[simp]
theorem slotEllUpper_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    slotEllUpper T v₀ r x pL qL pGNom qGNom C I n =
      sSup (slotCurrentSet T v₀ r x pL qL pGNom qGNom C I n) := by rfl

/-- Universal squared voltage lower bound `ν^L_n` across all inverter-feasible injections and
positive-voltage DistFlow solutions. -/
noncomputable def nuLower {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C : Fin N → ℝ) (n : Fin N) : ℝ :=
  slotNuLower T v₀ r x pL qL 0 0 C Finset.univ n

/-- Unapplied definition of `nuLower`. -/
theorem nuLower_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C : Fin N → ℝ) :
    nuLower T v₀ r x pL qL C = slotNuLower T v₀ r x pL qL 0 0 C Finset.univ := by rfl

/-- Coordinate evaluation of `nuLower`. -/
@[simp]
theorem nuLower_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C : Fin N → ℝ) (n : Fin N) :
    nuLower T v₀ r x pL qL C n = slotNuLower T v₀ r x pL qL 0 0 C Finset.univ n := by rfl

/-- Universal squared branch current upper bound `ℓ^U_n` across all inverter-feasible injections
and positive-voltage DistFlow solutions. -/
noncomputable def ellUpper {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C : Fin N → ℝ) (n : Fin N) : ℝ :=
  slotEllUpper T v₀ r x pL qL 0 0 C Finset.univ n

/-- Unapplied definition of `ellUpper`. -/
theorem ellUpper_def {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C : Fin N → ℝ) :
    ellUpper T v₀ r x pL qL C = slotEllUpper T v₀ r x pL qL 0 0 C Finset.univ := by rfl

/-- Coordinate evaluation of `ellUpper`. -/
@[simp]
theorem ellUpper_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C : Fin N → ℝ) (n : Fin N) :
    ellUpper T v₀ r x pL qL C n = slotEllUpper T v₀ r x pL qL 0 0 C Finset.univ n := by rfl

/-- Independence of `slotNuLower` at `I = Finset.univ` from `(pGNom, qGNom)`. -/
theorem slotNuLower_univ_eq_nuLower {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (n : Fin N) :
    slotNuLower T v₀ r x pL qL pGNom qGNom C Finset.univ n = nuLower T v₀ r x pL qL C n := by
  simp only [slotNuLower_apply, nuLower_apply]
  congr 1; ext νn; simp only [mem_slotVoltageSet_iff, mem_failureInjectionSet_univ_iff]

/-- Independence of `slotEllUpper` at `I = Finset.univ` from `(pGNom, qGNom)`. -/
theorem slotEllUpper_univ_eq_ellUpper {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (n : Fin N) :
    slotEllUpper T v₀ r x pL qL pGNom qGNom C Finset.univ n = ellUpper T v₀ r x pL qL C n := by
  simp only [slotEllUpper_apply, ellUpper_apply]
  congr 1; ext ln; simp only [mem_slotCurrentSet_iff, mem_failureInjectionSet_univ_iff]

/-- Every `slotVoltageSet` is bounded below by `0`. -/
theorem bddBelow_slotVoltageSet {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    BddBelow (slotVoltageSet T v₀ r x pL qL pGNom qGNom C I n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, _, _, _, _, _, hv, _, rfl⟩
  exact (hv n).le

/-- Diagonal entry of `T.lossVoltageMatrix r x` is bounded above by `-((r n)^2 + (x n)^2)`. -/
theorem lossVoltageMatrix_diag_le {N : ℕ} (T : RadialTreeTopology N)
    {r x : Fin N → ℝ} (hr : ∀ k, 0 ≤ r k) (hx : ∀ k, 0 ≤ x k) (n : Fin N) :
    T.lossVoltageMatrix r x n n ≤ -((r n) ^ 2 + (x n) ^ 2) := by
  have hdiag : ∀ (d : Fin N → ℝ), (∀ k, 0 ≤ d k) →
      (T.descendantMatrixᵀ * Matrix.diagonal d * (1 - (2 : ℝ) • T.descendantMatrix) *
        Matrix.diagonal d) n n ≤ -(d n) ^ 2 := by
    intro d hd
    have hmul : (T.descendantMatrixᵀ * Matrix.diagonal d * (1 - (2 : ℝ) • T.descendantMatrix) *
        Matrix.diagonal d) n n =
        ∑ k : Fin N, T.descendantMatrix k n * d k * d n *
          ((if k = n then (1 : ℝ) else 0) - 2 * T.descendantMatrix k n) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ n,
        Finset.mem_univ, ↓reduceIte]
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hmul, ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
    have hself : T.descendantMatrix n n * d n * d n *
        ((if n = n then (1 : ℝ) else 0) - 2 * T.descendantMatrix n n) = -(d n) ^ 2 := by
      rw [T.descendantMatrix_diag n]; simp; ring
    have hrest : ∑ k ∈ Finset.univ.erase n, T.descendantMatrix k n * d k * d n *
        ((if k = n then (1 : ℝ) else 0) - 2 * T.descendantMatrix k n) ≤ 0 := by
      refine Finset.sum_nonpos fun k hk ↦ ?_
      have hkne : k ≠ n := (Finset.mem_erase.mp hk).1
      have h1 : 0 ≤ T.descendantMatrix k n * d k * d n :=
        mul_nonneg (mul_nonneg (T.descendantMatrix_nonneg k n) (hd k)) (hd n)
      have h2 : (if k = n then (1 : ℝ) else 0) - 2 * T.descendantMatrix k n ≤ 0 := by
        simp only [hkne, ↓reduceIte]; linarith [T.descendantMatrix_nonneg k n]
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    linarith
  rw [T.lossVoltageMatrix_def, Matrix.add_apply]
  linarith [hdiag r hr, hdiag x hx]

/-- Automatic `BddAbove` for `slotVoltageSet` and `slotCurrentSet` on any radial network with
`0 < v₀`, `0 < r`, and `0 < x`. -/
theorem bddAbove_slotVoltageSet_and_slotCurrentSet {N : ℕ} (T : RadialTreeTopology N)
    {v₀ : ℝ} (hv₀ : 0 < v₀) {r x : Fin N → ℝ} (hr : ∀ k, 0 < r k) (hx : ∀ k, 0 < x k)
    (pL qL pGNom qGNom C : Fin N → ℝ) (I : Finset (Fin N)) (n : Fin N) :
    BddAbove (slotVoltageSet T v₀ r x pL qL pGNom qGNom C I n) ∧
      BddAbove (slotCurrentSet T v₀ r x pL qL pGNom qGNom C I n) := by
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
    exact (hcore p q P Q v l hpq hv hrad).1
  · rintro _ ⟨p, q, P, Q, v, l, hpq, hv, hrad, rfl⟩
    rw [le_div_iff₀ hrx_pos, mul_comm]
    exact (hcore p q P Q v l hpq hv hrad).2

/-- Worst-case apparent-power vector `S̄` in Algorithm 1. -/
noncomputable def fpBarS {N : ℕ} (T : RadialTreeTopology N) (pL qL C : Fin N → ℝ)
    (n : Fin N) : ℝ :=
  halfDiskMaxVal ((T.descendantMatrix *ᵥ pL) n) ((T.descendantMatrix *ᵥ qL) n)
    ((T.descendantMatrix *ᵥ C) n)

/-- Evaluation of `fpBarS`. -/
@[simp]
theorem fpBarS_apply {N : ℕ} (T : RadialTreeTopology N) (pL qL C : Fin N → ℝ) (n : Fin N) :
    fpBarS T pL qL C n =
      halfDiskMaxVal ((T.descendantMatrix *ᵥ pL) n) ((T.descendantMatrix *ᵥ qL) n)
        ((T.descendantMatrix *ᵥ C) n) := by rfl

/-- Identification of `fpBarS` with `dsMaxVal` at `I = Finset.univ`. -/
theorem fpBarS_eq_dsMaxVal_univ {N : ℕ} (T : RadialTreeTopology N)
    (pL qL pGNom qGNom C : Fin N → ℝ) (n : Fin N) :
    fpBarS T pL qL C n = dsMaxVal T pL qL pGNom qGNom C Finset.univ n := by
  simp [fpBarS_apply, dsMaxVal_def]

/-- Complex impedance-loss magnitude `|((D - I) D_z ell) n|` in Algorithm 1 and
`\eqref{eqn:FP_i}`. -/
noncomputable def fpLossTerm {N : ℕ} (T : RadialTreeTopology N) (r x ell : Fin N → ℝ)
    (n : Fin N) : ℝ :=
  ‖(((T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) - (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
      fun m ↦ ((r m : ℂ) + Complex.I * (x m : ℂ)) * (ell m : ℂ)) : Fin N → ℂ) n‖

/-- Evaluation of `fpLossTerm`. -/
@[simp]
theorem fpLossTerm_apply {N : ℕ} (T : RadialTreeTopology N) (r x ell : Fin N → ℝ) (n : Fin N) :
    fpLossTerm T r x ell n =
      ‖(((T.descendantMatrix.map (fun t : ℝ ↦ (t : ℂ)) - (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
          fun m ↦ ((r m : ℂ) + Complex.I * (x m : ℂ)) * (ell m : ℂ)) : Fin N → ℂ) n‖ := by rfl

/-- Rectangular decomposition of `fpLossTerm` via `((D - 1) * diag r) *ᵥ ell` and
`((D - 1) * diag x) *ᵥ ell`. -/
theorem fpLossTerm_eq_norm_real_im {N : ℕ} (T : RadialTreeTopology N) (r x ell : Fin N → ℝ)
    (n : Fin N) :
    fpLossTerm T r x ell n =
      ‖(((((T.descendantMatrix - 1) * Matrix.diagonal r) *ᵥ ell) n : ℝ) : ℂ) +
        Complex.I * (((((T.descendantMatrix - 1) * Matrix.diagonal x) *ᵥ ell) n : ℝ) : ℂ)‖ := by
  rw [fpLossTerm_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply,
    Matrix.mul_diagonal]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs
  · push_cast; ring
  · push_cast; ring

/-- Radicand `ν₀ 1 - 2 R p̂^L - 2 X (q̂^L + C) + M ell` of Algorithm 1 Line 5 and
`\eqref{eqn:FP_v}`. -/
def fpRadicand {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C ell : Fin N → ℝ) : Fin N → ℝ :=
  (fun _ ↦ v₀) - (2 : ℝ) • (T.resistanceMatrix r *ᵥ pL) -
    (2 : ℝ) • (T.reactanceMatrix x *ᵥ (qL + C)) + T.lossVoltageMatrix r x *ᵥ ell

/-- Coordinate evaluation of `fpRadicand`. -/
@[simp]
theorem fpRadicand_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C ell : Fin N → ℝ) (n : Fin N) :
    fpRadicand T v₀ r x pL qL C ell n =
      v₀ - 2 * (T.resistanceMatrix r *ᵥ pL) n -
        2 * (T.reactanceMatrix x *ᵥ (qL + C)) n + (T.lossVoltageMatrix r x *ᵥ ell) n := by
  simp [fpRadicand]

/-- Voltage update map `v^{k+1}` of Algorithm 1 Line 5. -/
noncomputable def fpStepV {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C iVec : Fin N → ℝ) (n : Fin N) : ℝ :=
  Real.sqrt (fpRadicand T v₀ r x pL qL C (fun m ↦ (iVec m) ^ 2) n)

/-- Coordinate evaluation of `fpStepV`. -/
@[simp]
theorem fpStepV_apply {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C iVec : Fin N → ℝ) (n : Fin N) :
    fpStepV T v₀ r x pL qL C iVec n =
      Real.sqrt (fpRadicand T v₀ r x pL qL C (fun m ↦ (iVec m) ^ 2) n) := by rfl

/-- Current update map `i^{k+1}` of Algorithm 1 Line 6. -/
noncomputable def fpStepI {N : ℕ} (T : RadialTreeTopology N)
    (r x pL qL C vVec iVec : Fin N → ℝ) (n : Fin N) : ℝ :=
  (vVec n)⁻¹ * (fpBarS T pL qL C n + fpLossTerm T r x (fun m ↦ (iVec m) ^ 2) n)

/-- Coordinate evaluation of `fpStepI`. -/
@[simp]
theorem fpStepI_apply {N : ℕ} (T : RadialTreeTopology N)
    (r x pL qL C vVec iVec : Fin N → ℝ) (n : Fin N) :
    fpStepI T r x pL qL C vVec iVec n =
      (vVec n)⁻¹ * (fpBarS T pL qL C n + fpLossTerm T r x (fun m ↦ (iVec m) ^ 2) n) := by rfl

/-- Simultaneous `(v^k, i^k)` fixed-point iteration sequence of Algorithm 1. -/
noncomputable def fpIter {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C vInit iInit : Fin N → ℝ) : ℕ → (Fin N → ℝ) × (Fin N → ℝ)
  | 0 => (vInit, iInit)
  | k + 1 =>
    let prev := fpIter T v₀ r x pL qL C vInit iInit k
    (fpStepV T v₀ r x pL qL C prev.2, fpStepI T r x pL qL C prev.1 prev.2)

/-- Initial iterate `(v^0, i^0)` of `fpIter`. -/
@[simp]
theorem fpIter_zero {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C vInit iInit : Fin N → ℝ) :
    fpIter T v₀ r x pL qL C vInit iInit 0 = (vInit, iInit) := by rfl

/-- Successor step of `fpIter`. -/
@[simp]
theorem fpIter_succ {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C vInit iInit : Fin N → ℝ) (k : ℕ) :
    fpIter T v₀ r x pL qL C vInit iInit (k + 1) =
      (fpStepV T v₀ r x pL qL C (fpIter T v₀ r x pL qL C vInit iInit k).2,
       fpStepI T r x pL qL C (fpIter T v₀ r x pL qL C vInit iInit k).1
         (fpIter T v₀ r x pL qL C vInit iInit k).2) := by rfl

/-- Squared fixed-point system `\eqref{eqn:FP_vi}` characterizing converged limits `(ν★, ℓ★)`. -/
def IsFixedPointVI {N : ℕ} (T : RadialTreeTopology N) (v₀ : ℝ)
    (r x pL qL C νStar ellStar : Fin N → ℝ) : Prop :=
  νStar = fpRadicand T v₀ r x pL qL C ellStar ∧
    ∀ n : Fin N, ellStar n = (νStar n)⁻¹ * (fpBarS T pL qL C n + fpLossTerm T r x ellStar n) ^ 2

/-- Characterization of `IsFixedPointVI`. -/
@[simp]
theorem isFixedPointVI_iff {N : ℕ} {T : RadialTreeTopology N} {v₀ : ℝ}
    {r x pL qL C νStar ellStar : Fin N → ℝ} :
    IsFixedPointVI T v₀ r x pL qL C νStar ellStar ↔
      νStar = fpRadicand T v₀ r x pL qL C ellStar ∧
        ∀ n : Fin N,
          ellStar n = (νStar n)⁻¹ * (fpBarS T pL qL C n + fpLossTerm T r x ellStar n) ^ 2 := by
  rfl


end Papers.arxiv_2307_12277
