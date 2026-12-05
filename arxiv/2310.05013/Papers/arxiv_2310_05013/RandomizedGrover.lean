module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Hanxiang Shen, Weiguo Gao,
   Yingzhou Li, "Resource Efficient Boolean Function Solver on Quantum Computer",
   arXiv:2310.05013 (v1), https://arxiv.org/abs/2310.05013, DOI:
   https://doi.org/10.22331/q-2024-10-10-1500. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05013.GroverFramework
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Grover's Algorithm, Counterexample, and Multi-Shot Constraints

Formalization of Section 4.1, Eqs. (10)–(15), and the Section 5.2 single-shot ceiling bound from
`arXiv:2310.05013v1` under standard Lean axioms:
1. Equation-group solution sets (`groupSolutionSet`), inhomogeneous `K`-step Grover operator
   products `G_K ⋯ G_1` (`randomizedGroverProd`), fixed cyclic splitting schedules
   (`cyclicGroupSeq`), and solution-inclusion phase invariance.
2. The 2-variable two-equation alternating counterexample (`counterexampleSystem`,
   `alternatingTwoEqSeq`) exhibiting a period-4 state cycle up to global sign `(-1) ^ (k / 4)` and
   constant Born measurement probability `1 / 4` at every step `k`.
3. Multi-shot success probability `P(J, K) = 1 - (1 - p) ^ J` (`multiShotSuccessProb`), exact
   feasibility equivalence `P(J, K) > 1 - ε ↔ p > 1 - ε ^ (1 / J)` (`multiShotSuccessProb_gt_iff`),
   and single-shot ceiling bounds showing why bounded single-shot probability requires sufficiently
   many shots `J` to exceed a target nominal success rate `1 - ε`.

## Main declarations

- **Group oracles and inhomogeneous Grover products**: `groupSolutionSet`,
  `solutionSet_subset_groupSolutionSet`, `mem_solutionSet_iff_forall_mem_groupSolutionSet`,
  `randomizedGroverProd`, `randomizedGroverProd_succ_first`, `randomizedGroverProd_const`,
  `oraclePhaseFlip_ket_neg_of_subset`, `group_oraclePhaseFlip_ket_neg_of_mem_solutionSet`,
  `cyclicGroupSeq`, `solutionSet_subset_cyclicGroupSeq`.
- **Two-variable alternating counterexample**: `counterexamplePoly1`, `counterexamplePoly2`,
  `counterexampleSystem`, `counterexampleGroup1`, `counterexampleGroup2`,
  `solutionSet_counterexampleSystem`, `alternatingTwoEqSeq`,
  `alternatingTwoEqSeq_eq_cyclicGroupSeq`, `counterexampleCycleVec`, `counterexample_step_one`,
  `counterexample_step_two`, `counterexample_step_three`, `counterexample_step_four`,
  `randomizedGroverProd_alternatingTwoEqSeq`, `bornProb_alternatingTwoEqSeq`,
  `bornProb_alternatingTwoEqSeq_solution`.
- **Multi-shot success probability and shot ceiling**: `multiShotSuccessProb`,
  `multiShotSuccessProb_mem_Icc`, `multiShotSuccessProb_mono_left`,
  `multiShotSuccessProb_mono_right`, `multiShotSuccessProb_gt_iff`,
  `multiShotSuccessProb_le_of_le_ceiling`, `not_multiShotSuccessProb_gt_of_le_ceiling`,
  `lt_shots_of_le_ceiling_of_multiShotSuccessProb_gt`.

## Source correspondence

From `main.tex` (`arXiv:2310.05013v1`):
- Section 4.1 (`\label{sec:Algorithm}`, Eq. (10), `main.tex:1298-1315`): `groupSolutionSet`,
  `solutionSet_subset_groupSolutionSet`, `mem_solutionSet_iff_forall_mem_groupSolutionSet`,
  `randomizedGroverProd`, `oraclePhaseFlip_ket_neg_of_subset`, `cyclicGroupSeq`.
- Section 4.1 (`\label{eq:simple-two-eq-bad-example}`, `main.tex:1319-1386`):
  `counterexampleSystem`, `alternatingTwoEqSeq`, `alternatingTwoEqSeq_eq_cyclicGroupSeq`,
  `randomizedGroverProd_alternatingTwoEqSeq`, `bornProb_alternatingTwoEqSeq`,
  `bornProb_alternatingTwoEqSeq_solution`.
- Section 4.2 (`\label{eq:minimize-cost}`, `\label{eq:minimize-constraint-pjk}`,
  `main.tex:1424-1476`): `multiShotSuccessProb`, `multiShotSuccessProb_gt_iff`.
- Section 5.2 (`main.tex:1797-1798`): `multiShotSuccessProb_le_of_le_ceiling`,
  `not_multiShotSuccessProb_gt_of_le_ceiling`,
  `lt_shots_of_le_ceiling_of_multiShotSuccessProb_gt`.
-/

public section

namespace Papers.arxiv_2310_05013

open QuantumInformation
open scoped BigOperators InnerProductSpace

/-! ### Randomized Grover Iteration, Group Oracles, and Cyclic Splitting -/

/-- Solution set of a subset (group) `grp : Finset (Fin R)` of equations from a Boolean equation
system `fs : Fin R → MvPolynomial (Fin n) (ZMod 2)`. -/
noncomputable def groupSolutionSet {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2))
    (grp : Finset (Fin R)) : Finset (Fin n → Bool) :=
  @Finset.filter (Fin n → Bool) (fun y ↦ ∀ t ∈ grp, evalBoolPoly (fs t) y = 0)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional expansion of `groupSolutionSet`. -/
theorem groupSolutionSet_def {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2))
    (grp : Finset (Fin R)) :
    groupSolutionSet fs grp = @Finset.filter (Fin n → Bool)
      (fun y ↦ ∀ t ∈ grp, evalBoolPoly (fs t) y = 0)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_groupSolutionSet_iff {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2))
    (grp : Finset (Fin R)) (y : Fin n → Bool) :
    y ∈ groupSolutionSet fs grp ↔ ∀ t ∈ grp, evalBoolPoly (fs t) y = 0 := by
  rw [groupSolutionSet_def, @Finset.mem_filter]
  simp

/-- Every solution of the full Boolean system `fs` belongs to the solution set of any equation
group `grp`. -/
theorem solutionSet_subset_groupSolutionSet {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (grp : Finset (Fin R)) :
    solutionSet fs ⊆ groupSolutionSet fs grp := by
  intro y hy
  rw [mem_solutionSet_iff, isSystemSolution_iff] at hy
  rw [mem_groupSolutionSet_iff]
  intro t _
  exact hy t

/-- When equation groups `(groups i)_{i ∈ Fin s}` cover all `R` equations
(`Finset.univ.biUnion groups = Finset.univ`), an assignment `y` solves `fs` if and only if `y`
belongs to every group's solution set. -/
theorem mem_solutionSet_iff_forall_mem_groupSolutionSet {n R s : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (groups : Fin s → Finset (Fin R))
    (hcov : Finset.univ.biUnion groups = Finset.univ) (y : Fin n → Bool) :
    y ∈ solutionSet fs ↔ ∀ i : Fin s, y ∈ groupSolutionSet fs (groups i) := by
  rw [mem_solutionSet_iff, isSystemSolution_iff]
  simp only [mem_groupSolutionSet_iff]
  constructor
  · intro hy i t _
    exact hy t
  · intro hy t
    have ht : t ∈ Finset.univ.biUnion groups := hcov.symm ▸ Finset.mem_univ t
    rcases Finset.mem_biUnion.mp ht with ⟨i, _, hti⟩
    exact hy i t hti

/-- Non-commutative `K`-step inhomogeneous Grover iteration product `G_K ⋯ G_1` acting on
`QubitSpace n` with step-`i` marked set `S i`. -/
noncomputable def randomizedGroverProd {n : ℕ} :
    {K : ℕ} → (Fin K → Finset (Fin n → Bool)) → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
  | 0, _ => LinearIsometryEquiv.refl ℂ (QubitSpace n)
  | K + 1, S =>
    (randomizedGroverProd (fun i : Fin K ↦ S i.castSucc)).trans
      (groverOperator (S (Fin.last K)))

/-- Base case `K = 0` of `randomizedGroverProd`. -/
@[simp]
theorem randomizedGroverProd_zero {n : ℕ} (S : Fin 0 → Finset (Fin n → Bool)) :
    randomizedGroverProd S = LinearIsometryEquiv.refl ℂ (QubitSpace n) := by
  rfl

/-- Recursive step `K + 1` of `randomizedGroverProd`, peeling off the final Grover operator
`G_K`. -/
theorem randomizedGroverProd_succ {n K : ℕ} (S : Fin (K + 1) → Finset (Fin n → Bool)) :
    randomizedGroverProd S =
      (randomizedGroverProd (fun i : Fin K ↦ S i.castSucc)).trans
        (groverOperator (S (Fin.last K))) := by
  rfl

/-- Front-peeling identity for `randomizedGroverProd`, extracting the initial Grover operator
`G_0`. -/
theorem randomizedGroverProd_succ_first {n K : ℕ} (S : Fin (K + 1) → Finset (Fin n → Bool)) :
    randomizedGroverProd S =
      (groverOperator (S 0)).trans (randomizedGroverProd (fun i : Fin K ↦ S i.succ)) := by
  induction K with
  | zero =>
    rw [randomizedGroverProd_succ, randomizedGroverProd_zero, randomizedGroverProd_zero]
    ext v x
    simp [Fin.last_zero]
  | succ K ih =>
    rw [randomizedGroverProd_succ]
    have hcast :
        randomizedGroverProd (fun i : Fin (K + 1) ↦ S i.castSucc) =
          (groverOperator (S 0)).trans
            (randomizedGroverProd (fun i : Fin K ↦ S i.castSucc.succ)) := by
      have h0 : (fun i : Fin (K + 1) ↦ S i.castSucc) 0 = S 0 := rfl
      have h1 : (fun i : Fin K ↦ (fun j : Fin (K + 1) ↦ S j.castSucc) i.succ) =
          (fun i : Fin K ↦ S i.castSucc.succ) := rfl
      simpa [h0, h1] using ih (fun i : Fin (K + 1) ↦ S i.castSucc)
    have hsucc :
        randomizedGroverProd (fun i : Fin (K + 1) ↦ S i.succ) =
          (randomizedGroverProd (fun i : Fin K ↦ S i.castSucc.succ)).trans
            (groverOperator (S (Fin.last (K + 1)))) := by
      have hlast : S (Fin.last K).succ = S (Fin.last (K + 1)) := rfl
      have hcs : (fun i : Fin K ↦ S i.castSucc.succ) =
          (fun i : Fin K ↦ S i.succ.castSucc) := by
        funext i; congr 1
      rw [randomizedGroverProd_succ, hlast, hcs]
    rw [hcast, hsucc, LinearIsometryEquiv.trans_assoc]

/-- When all step sets `S i` equal a fixed target set `S₀`, `randomizedGroverProd` reduces to the
homogeneous `K`-th power `(groverOperator S₀) ^ K`. -/
theorem randomizedGroverProd_const {n : ℕ} (K : ℕ) (S₀ : Finset (Fin n → Bool)) :
    randomizedGroverProd (fun _ : Fin K ↦ S₀) = (groverOperator S₀) ^ K := by
  induction K with
  | zero => ext v; simp
  | succ K ih =>
    rw [randomizedGroverProd_succ, ih, pow_succ']
    ext v; rfl

/-- If `S_true ⊆ S i` for every `i`, then every basis ket `ket x` with `x ∈ S_true` receives `-1`
phase under `oraclePhaseFlip (S i)`. -/
theorem oraclePhaseFlip_ket_neg_of_subset {n K : ℕ} {S_true : Finset (Fin n → Bool)}
    {S : Fin K → Finset (Fin n → Bool)} (hsub : ∀ i : Fin K, S_true ⊆ S i)
    {x : Fin n → Bool} (hx : x ∈ S_true) (i : Fin K) :
    oraclePhaseFlip (S i) (ket x) = -ket x := by
  rw [oraclePhaseFlip_ket, ite_eq_left_iff.mpr (fun hn ↦ absurd (hsub i hx) hn)]

/-- Coordinate-level `-1` phase action of `oraclePhaseFlip (S i)` on every `x ∈ S_true` when
`S_true ⊆ S i`. -/
theorem oraclePhaseFlip_ofLp_neg_of_subset {n K : ℕ} {S_true : Finset (Fin n → Bool)}
    {S : Fin K → Finset (Fin n → Bool)} (hsub : ∀ i : Fin K, S_true ⊆ S i)
    (v : QubitSpace n) {x : Fin n → Bool} (hx : x ∈ S_true) (i : Fin K) :
    (oraclePhaseFlip (S i) v).ofLp x = -v.ofLp x := by
  rw [oraclePhaseFlip_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd (hsub i hx) hn)]

/-- Every true system solution `x ∈ solutionSet fs` receives `-1` phase under every equation-group
oracle `oraclePhaseFlip (groupSolutionSet fs (groups i))`. -/
theorem group_oraclePhaseFlip_ket_neg_of_mem_solutionSet {n R K : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (groups : Fin K → Finset (Fin R))
    {x : Fin n → Bool} (hx : x ∈ solutionSet fs) (i : Fin K) :
    oraclePhaseFlip (groupSolutionSet fs (groups i)) (ket x) = -ket x :=
  oraclePhaseFlip_ket_neg_of_subset
    (fun j ↦ solutionSet_subset_groupSolutionSet fs (groups j)) hx i

/-- Fixed cyclic group-splitting schedule of length `k` cycling through `s` equation groups
`groups 0, ..., groups (s - 1)` (`s ≥ 1`), mapping step `i` to
`groupSolutionSet fs (groups (i mod s))`. -/
noncomputable def cyclicGroupSeq {n R s : ℕ} (hs : 1 ≤ s)
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (groups : Fin s → Finset (Fin R))
    (k : ℕ) : Fin k → Finset (Fin n → Bool) :=
  fun i ↦ groupSolutionSet fs (groups ⟨i.1 % s, Nat.mod_lt i.1 hs⟩)

/-- Definitional expansion of `cyclicGroupSeq`. -/
theorem cyclicGroupSeq_def {n R s : ℕ} (hs : 1 ≤ s)
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (groups : Fin s → Finset (Fin R)) (k : ℕ) :
    cyclicGroupSeq hs fs groups k =
      fun i : Fin k ↦ groupSolutionSet fs (groups ⟨i.1 % s, Nat.mod_lt i.1 hs⟩) := by
  rfl

@[simp, grind =]
theorem cyclicGroupSeq_apply {n R s : ℕ} (hs : 1 ≤ s)
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (groups : Fin s → Finset (Fin R))
    (k : ℕ) (i : Fin k) :
    cyclicGroupSeq hs fs groups k i =
      groupSolutionSet fs (groups ⟨i.1 % s, Nat.mod_lt i.1 hs⟩) := by
  rfl

/-- Every full-system solution lies in the target set at every step `i` of `cyclicGroupSeq`. -/
theorem solutionSet_subset_cyclicGroupSeq {n R s : ℕ} (hs : 1 ≤ s)
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (groups : Fin s → Finset (Fin R))
    (k : ℕ) (i : Fin k) :
    solutionSet fs ⊆ cyclicGroupSeq hs fs groups k i := by
  rw [cyclicGroupSeq_apply]
  exact solutionSet_subset_groupSolutionSet fs _

/-! ### Two-Variable 4-Cycle Failure Counterexample (`\label{eq:simple-two-eq-bad-example}`) -/

/-- First polynomial `f₁(x₁, x₂) = x₁ + 1` over `ZMod 2` in the two-variable counterexample. -/
noncomputable def counterexamplePoly1 : MvPolynomial (Fin 2) (ZMod 2) :=
  MvPolynomial.X 0 + 1

/-- Definitional expansion of `counterexamplePoly1`. -/
theorem counterexamplePoly1_def :
    counterexamplePoly1 = (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 2) (ZMod 2)) := by
  rfl

/-- Second polynomial `f₂(x₁, x₂) = x₂ + 1` over `ZMod 2` in the two-variable counterexample. -/
noncomputable def counterexamplePoly2 : MvPolynomial (Fin 2) (ZMod 2) :=
  MvPolynomial.X 1 + 1

/-- Definitional expansion of `counterexamplePoly2`. -/
theorem counterexamplePoly2_def :
    counterexamplePoly2 = (MvPolynomial.X 1 + 1 : MvPolynomial (Fin 2) (ZMod 2)) := by
  rfl

/-- Two-equation Boolean system `![f₁, f₂]` on two variables `x₀, x₁`. -/
noncomputable def counterexampleSystem : Fin 2 → MvPolynomial (Fin 2) (ZMod 2) :=
  ![counterexamplePoly1, counterexamplePoly2]

/-- Definitional expansion of `counterexampleSystem`. -/
theorem counterexampleSystem_def :
    counterexampleSystem = ![counterexamplePoly1, counterexamplePoly2] := by
  rfl

/-- Solution set `{![true, false], ![true, true]}` of the first singleton group `{0}`. -/
noncomputable def counterexampleGroup1 : Finset (Fin 2 → Bool) :=
  groupSolutionSet counterexampleSystem {0}

/-- Definitional expansion of `counterexampleGroup1`. -/
theorem counterexampleGroup1_def :
    counterexampleGroup1 = groupSolutionSet counterexampleSystem {0} := by
  rfl

/-- Solution set `{![false, true], ![true, true]}` of the second singleton group `{1}`. -/
noncomputable def counterexampleGroup2 : Finset (Fin 2 → Bool) :=
  groupSolutionSet counterexampleSystem {1}

/-- Definitional expansion of `counterexampleGroup2`. -/
theorem counterexampleGroup2_def :
    counterexampleGroup2 = groupSolutionSet counterexampleSystem {1} := by
  rfl

@[simp]
theorem mem_counterexampleGroup1_iff (x : Fin 2 → Bool) :
    x ∈ counterexampleGroup1 ↔ x 0 = true := by
  rw [counterexampleGroup1_def, mem_groupSolutionSet_iff]
  constructor
  · intro h
    have h0 := h 0 (Finset.mem_singleton_self 0)
    simp only [counterexampleSystem_def, Matrix.cons_val_zero, counterexamplePoly1_def,
      evalBoolPoly_add, evalBoolPoly_X, evalBoolPoly_one] at h0
    cases hx : x 0
    · simp [hx] at h0
    · rfl
  · intro h t ht
    rw [Finset.mem_singleton.mp ht]
    simp only [counterexampleSystem_def, Matrix.cons_val_zero, counterexamplePoly1_def,
      evalBoolPoly_add, evalBoolPoly_X, evalBoolPoly_one, h]
    decide

@[simp]
theorem mem_counterexampleGroup2_iff (x : Fin 2 → Bool) :
    x ∈ counterexampleGroup2 ↔ x 1 = true := by
  rw [counterexampleGroup2_def, mem_groupSolutionSet_iff]
  constructor
  · intro h
    have h1 := h 1 (Finset.mem_singleton_self 1)
    simp only [counterexampleSystem_def, Matrix.cons_val_one, Matrix.cons_val_zero,
      counterexamplePoly2_def, evalBoolPoly_add, evalBoolPoly_X, evalBoolPoly_one] at h1
    cases hx : x 1
    · simp [hx] at h1
    · rfl
  · intro h t ht
    rw [Finset.mem_singleton.mp ht]
    simp only [counterexampleSystem_def, Matrix.cons_val_one, Matrix.cons_val_zero,
      counterexamplePoly2_def, evalBoolPoly_add, evalBoolPoly_X, evalBoolPoly_one, h]
    decide

/-- The unique joint solution of `counterexampleSystem` is `![true, true]`. -/
theorem solutionSet_counterexampleSystem :
    solutionSet counterexampleSystem = {![true, true]} := by
  ext x
  rw [mem_solutionSet_iff, isSystemSolution_iff, Finset.mem_singleton]
  constructor
  · intro h
    have hsol : x ∈ solutionSet counterexampleSystem :=
      (mem_solutionSet_iff _ _).mpr ((isSystemSolution_iff _ _).mpr h)
    have hx0 : x 0 = true := (mem_counterexampleGroup1_iff x).mp
      (solutionSet_subset_groupSolutionSet counterexampleSystem {0} hsol)
    have hx1 : x 1 = true := (mem_counterexampleGroup2_iff x).mp
      (solutionSet_subset_groupSolutionSet counterexampleSystem {1} hsol)
    ext i
    fin_cases i
    · simpa using hx0
    · simpa using hx1
  · intro hx j
    subst hx
    fin_cases j <;>
      (simp only [counterexampleSystem_def, counterexamplePoly1_def, counterexamplePoly2_def,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, evalBoolPoly_add,
        evalBoolPoly_X, evalBoolPoly_one]; decide)

/-- Alternating `k`-step schedule cycling between `counterexampleGroup1` (even steps) and
`counterexampleGroup2` (odd steps). -/
noncomputable def alternatingTwoEqSeq (k : ℕ) : Fin k → Finset (Fin 2 → Bool) :=
  fun i ↦ if i.1 % 2 = 0 then counterexampleGroup1 else counterexampleGroup2

/-- Definitional expansion of `alternatingTwoEqSeq`. -/
theorem alternatingTwoEqSeq_def (k : ℕ) :
    alternatingTwoEqSeq k =
      fun i : Fin k ↦ if i.1 % 2 = 0 then counterexampleGroup1 else counterexampleGroup2 := by
  rfl

@[simp]
theorem alternatingTwoEqSeq_apply (k : ℕ) (i : Fin k) :
    alternatingTwoEqSeq k i =
      if i.1 % 2 = 0 then counterexampleGroup1 else counterexampleGroup2 := by
  rfl

/-- `alternatingTwoEqSeq` is the `s = 2` instance of `cyclicGroupSeq` for singleton groups `{0}`
and `{1}` covering `Fin 2`. -/
theorem alternatingTwoEqSeq_eq_cyclicGroupSeq (k : ℕ) :
    alternatingTwoEqSeq k =
      cyclicGroupSeq (by decide : 1 ≤ 2) counterexampleSystem ![( {0} : Finset (Fin 2) ), {1}]
        k := by
  ext i x
  rw [alternatingTwoEqSeq_apply, cyclicGroupSeq_apply]
  have hmod : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hfin : (⟨i.1 % 2, Nat.mod_lt i.1 (by decide : 1 ≤ 2)⟩ : Fin 2) = 0 := Fin.ext h0
    rw [hfin]
    simp [h0, counterexampleGroup1_def]
  · have hfin : (⟨i.1 % 2, Nat.mod_lt i.1 (by decide : 1 ≤ 2)⟩ : Fin 2) = 1 := Fin.ext h1
    rw [hfin]
    simp [h1, counterexampleGroup2_def]

/-- Four phase-normalized basis-superposition states traversed by the alternating two-equation
schedule. -/
noncomputable def counterexampleCycleVec (r : Fin 4) : QubitSpace 2 :=
  WithLp.toLp 2 fun x ↦
    match r with
    | 0 => (1 / 2 : ℂ)
    | 1 => if x 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)
    | 2 => if x 0 = x 1 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)
    | 3 => if x 1 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)

/-- Definitional expansion of `counterexampleCycleVec`. -/
theorem counterexampleCycleVec_def (r : Fin 4) :
    counterexampleCycleVec r =
      WithLp.toLp 2 fun x ↦
        match r with
        | 0 => (1 / 2 : ℂ)
        | 1 => if x 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)
        | 2 => if x 0 = x 1 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)
        | 3 => if x 1 then (1 / 2 : ℂ) else -(1 / 2 : ℂ) := by
  rfl

@[simp]
theorem counterexampleCycleVec_apply (r : Fin 4) (x : Fin 2 → Bool) :
    (counterexampleCycleVec r).ofLp x =
      match r with
      | 0 => (1 / 2 : ℂ)
      | 1 => if x 0 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)
      | 2 => if x 0 = x 1 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)
      | 3 => if x 1 then (1 / 2 : ℂ) else -(1 / 2 : ℂ) := by
  rw [counterexampleCycleVec_def]

private lemma sqrt_two_sq : Real.sqrt ((2 : ℝ) ^ 2) = 2 :=
  Real.sqrt_sq (by norm_num)

/-- The initial cycle vector `counterexampleCycleVec 0` coincides with `uniformState 2`. -/
theorem counterexampleCycleVec_zero_eq_uniformState :
    counterexampleCycleVec 0 = uniformState 2 := by
  ext x
  rw [counterexampleCycleVec_apply, uniformState_apply, sqrt_two_sq]
  norm_num

private lemma sum_fin_two_bool {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    (∑ x : Fin 2 → Bool, f x) =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ f ![p.1, p.2]) f (fun _ ↦ rfl), Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, add_assoc]
  abel

/-- First alternating Grover step: `G₁ |ψ⟩ = 1/2 (-|00⟩ - |01⟩ + |10⟩ + |11⟩)`. -/
theorem counterexample_step_one :
    groverOperator counterexampleGroup1 (uniformState 2) = counterexampleCycleVec 1 := by
  ext x
  rw [groverOperator_def, LinearIsometryEquiv.trans_apply, diffusionOp_apply,
    sum_fin_two_bool]
  simp only [oraclePhaseFlip_apply, mem_counterexampleGroup1_iff, uniformState_apply,
    sqrt_two_sq, Matrix.cons_val_zero, counterexampleCycleVec_apply]
  cases x 0 <;> norm_num

/-- Second alternating Grover step: `G₂ (G₁ |ψ⟩) = 1/2 (|00⟩ - |01⟩ - |10⟩ + |11⟩)`. -/
theorem counterexample_step_two :
    groverOperator counterexampleGroup2 (counterexampleCycleVec 1) = counterexampleCycleVec 2 := by
  ext x
  rw [groverOperator_def, LinearIsometryEquiv.trans_apply, diffusionOp_apply,
    sum_fin_two_bool]
  simp only [oraclePhaseFlip_apply, mem_counterexampleGroup2_iff, counterexampleCycleVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  cases x 0 <;> cases x 1 <;> norm_num

/-- Third alternating Grover step: `G₁ (G₂ (G₁ |ψ⟩)) = 1/2 (-|00⟩ + |01⟩ - |10⟩ + |11⟩)`. -/
theorem counterexample_step_three :
    groverOperator counterexampleGroup1 (counterexampleCycleVec 2) = counterexampleCycleVec 3 := by
  ext x
  rw [groverOperator_def, LinearIsometryEquiv.trans_apply, diffusionOp_apply,
    sum_fin_two_bool]
  simp only [oraclePhaseFlip_apply, mem_counterexampleGroup1_iff, counterexampleCycleVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  cases x 0 <;> cases x 1 <;> norm_num

/-- Fourth alternating Grover step: `G₂ (G₁ (G₂ (G₁ |ψ⟩))) = -|ψ⟩`. -/
theorem counterexample_step_four :
    groverOperator counterexampleGroup2 (counterexampleCycleVec 3) = -uniformState 2 := by
  ext x
  rw [PiLp.neg_apply, uniformState_apply, sqrt_two_sq, groverOperator_def,
    LinearIsometryEquiv.trans_apply, diffusionOp_apply, sum_fin_two_bool]
  simp only [oraclePhaseFlip_apply, mem_counterexampleGroup2_iff, counterexampleCycleVec_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue]
  cases x 1 <;> norm_num

/-- Exact state after `k` steps of `alternatingTwoEqSeq`: a period-4 cycle through
`counterexampleCycleVec` up to the global sign `(-1) ^ (k / 4)`. -/
theorem randomizedGroverProd_alternatingTwoEqSeq (k : ℕ) :
    randomizedGroverProd (alternatingTwoEqSeq k) (uniformState 2) =
      ((-1 : ℂ) ^ (k / 4)) • counterexampleCycleVec ⟨k % 4, Nat.mod_lt k (by norm_num)⟩ := by
  induction k with
  | zero =>
    simp [counterexampleCycleVec_zero_eq_uniformState]
  | succ k ih =>
    rw [randomizedGroverProd_succ, LinearIsometryEquiv.trans_apply]
    have hprev :
        (fun i : Fin k ↦ alternatingTwoEqSeq (k + 1) i.castSucc) = alternatingTwoEqSeq k := by
      ext i; simp
    rw [hprev, ih, map_smul]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have hk2 : k % 2 = 0 := by omega
      have hq : (k + 1) / 4 = k / 4 := by omega
      have hm : (k + 1) % 4 = 1 := by omega
      have hfin0 : (⟨k % 4, Nat.mod_lt k (by norm_num)⟩ : Fin 4) = 0 := Fin.ext h
      have hfin1 : (⟨(k + 1) % 4, Nat.mod_lt (k + 1) (by norm_num)⟩ : Fin 4) = 1 := Fin.ext hm
      simp only [alternatingTwoEqSeq_apply, Fin.val_last, hk2, ↓reduceIte, hfin0, hfin1, hq]
      rw [counterexampleCycleVec_zero_eq_uniformState, counterexample_step_one]
    · have hk2 : k % 2 = 1 := by omega
      have hq : (k + 1) / 4 = k / 4 := by omega
      have hm : (k + 1) % 4 = 2 := by omega
      have hfin1 : (⟨k % 4, Nat.mod_lt k (by norm_num)⟩ : Fin 4) = 1 := Fin.ext h
      have hfin2 : (⟨(k + 1) % 4, Nat.mod_lt (k + 1) (by norm_num)⟩ : Fin 4) = 2 := Fin.ext hm
      simp only [alternatingTwoEqSeq_apply, Fin.val_last, hk2, hfin1, hfin2, hq]
      norm_num [counterexample_step_two]
    · have hk2 : k % 2 = 0 := by omega
      have hq : (k + 1) / 4 = k / 4 := by omega
      have hm : (k + 1) % 4 = 3 := by omega
      have hfin2 : (⟨k % 4, Nat.mod_lt k (by norm_num)⟩ : Fin 4) = 2 := Fin.ext h
      have hfin3 : (⟨(k + 1) % 4, Nat.mod_lt (k + 1) (by norm_num)⟩ : Fin 4) = 3 := Fin.ext hm
      simp only [alternatingTwoEqSeq_apply, Fin.val_last, hk2, ↓reduceIte, hfin2, hfin3, hq]
      rw [counterexample_step_three]
    · have hk2 : k % 2 = 1 := by omega
      have hq : (k + 1) / 4 = k / 4 + 1 := by omega
      have hm : (k + 1) % 4 = 0 := by omega
      have hfin3 : (⟨k % 4, Nat.mod_lt k (by norm_num)⟩ : Fin 4) = 3 := Fin.ext h
      have hfin0 : (⟨(k + 1) % 4, Nat.mod_lt (k + 1) (by norm_num)⟩ : Fin 4) = 0 := Fin.ext hm
      simp only [alternatingTwoEqSeq_apply, Fin.val_last, hk2, hfin3, hfin0, hq]
      norm_num [counterexample_step_four, ← counterexampleCycleVec_zero_eq_uniformState, pow_succ,
        smul_neg, neg_smul]

/-- Every computational basis state `x : Fin 2 → Bool` has constant Born measurement probability
`1 / 4` after any number of alternating iterations `k`. -/
theorem bornProb_alternatingTwoEqSeq (k : ℕ) (x : Fin 2 → Bool) :
    bornProb (randomizedGroverProd (alternatingTwoEqSeq k) (uniformState 2)) x = 1 / 4 := by
  rw [randomizedGroverProd_alternatingTwoEqSeq, bornProb_apply, PiLp.smul_apply, smul_eq_mul,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hnorm : ‖(counterexampleCycleVec ⟨k % 4, Nat.mod_lt k (by norm_num)⟩).ofLp x‖ = 1 / 2 := by
    have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hm with h | h | h | h <;>
      simp only [show (⟨k % 4, Nat.mod_lt k (by norm_num)⟩ : Fin 4) =
        ⟨_, by omega⟩ from Fin.ext h, counterexampleCycleVec_apply]
    · norm_num
    · cases x 0 <;> norm_num
    · cases x 0 <;> cases x 1 <;> norm_num
    · cases x 1 <;> norm_num
  rw [hnorm]
  norm_num

/-- The unique joint solution `![true, true]` of `counterexampleSystem` retains constant Born
measurement probability `1 / 4` for every iteration count `k : ℕ`. -/
theorem bornProb_alternatingTwoEqSeq_solution (k : ℕ) :
    bornProb (randomizedGroverProd (alternatingTwoEqSeq k) (uniformState 2)) ![true, true] =
      1 / 4 :=
  bornProb_alternatingTwoEqSeq k ![true, true]

/-! ### Multi-Shot Success Probability and Single-Shot Ceiling Bounds -/

/-- Multi-shot success probability `1 - (1 - p) ^ J` across `J` independent measurements with
single-shot success probability `p`. -/
def multiShotSuccessProb (p : ℝ) (J : ℕ) : ℝ :=
  1 - (1 - p) ^ J

/-- Definitional expansion of `multiShotSuccessProb`. -/
theorem multiShotSuccessProb_def :
    multiShotSuccessProb = fun (p : ℝ) (J : ℕ) ↦ 1 - (1 - p) ^ J := by
  rfl

@[simp, grind =]
theorem multiShotSuccessProb_apply (p : ℝ) (J : ℕ) :
    multiShotSuccessProb p J = 1 - (1 - p) ^ J := by
  rfl

/-- Multi-shot success probability at `p = 0` vanishes for every shot count `J : ℕ`. -/
theorem multiShotSuccessProb_zero_left (J : ℕ) :
    multiShotSuccessProb 0 J = 0 := by
  simp [multiShotSuccessProb_apply]

/-- Multi-shot success probability at `p = 1` equals `1` whenever `1 ≤ J`. -/
theorem multiShotSuccessProb_one_left {J : ℕ} (hJ : 1 ≤ J) :
    multiShotSuccessProb 1 J = 1 := by
  simp [multiShotSuccessProb_apply, Nat.ne_of_gt hJ]

/-- For `p ∈ [0, 1]`, `multiShotSuccessProb p J` lies in `[0, 1]`. -/
theorem multiShotSuccessProb_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (J : ℕ) :
    multiShotSuccessProb p J ∈ Set.Icc 0 1 := by
  rw [multiShotSuccessProb_apply, Set.mem_Icc]
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p1 : 1 - p ≤ 1 := sub_le_self 1 hp0
  have hpow0 : 0 ≤ (1 - p) ^ J := pow_nonneg h1p0 J
  have hpow1 : (1 - p) ^ J ≤ 1 := pow_le_one₀ h1p0 h1p1
  exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `multiShotSuccessProb p J` in the single-shot probability `p ≤ p₂ ≤ 1`. -/
theorem multiShotSuccessProb_mono_left {p₁ p₂ : ℝ} (hp₁ : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) (J : ℕ) :
    multiShotSuccessProb p₁ J ≤ multiShotSuccessProb p₂ J := by
  simp only [multiShotSuccessProb_apply]
  have hpow : (1 - p₂) ^ J ≤ (1 - p₁) ^ J :=
    pow_le_pow_left₀ (sub_nonneg.mpr hp₂) (sub_le_sub_left hp₁ 1) J
  linarith

/-- Monotonicity of `multiShotSuccessProb p J` in the number of shots `J` when `p ∈ [0, 1]`. -/
theorem multiShotSuccessProb_mono_right {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {J₁ J₂ : ℕ}
    (hJ : J₁ ≤ J₂) :
    multiShotSuccessProb p J₁ ≤ multiShotSuccessProb p J₂ := by
  simp only [multiShotSuccessProb_apply]
  have hpow : (1 - p) ^ J₂ ≤ (1 - p) ^ J₁ :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) hJ
  linarith

/-- Exact multi-shot feasibility equivalence: for `p ≤ 1`, `1 ≤ J`, and `0 < ε`,
`1 - (1 - p) ^ J > 1 - ε` holds if and only if `p > 1 - ε ^ (1 / J)`. -/
theorem multiShotSuccessProb_gt_iff {p ε : ℝ} {J : ℕ} (hp1 : p ≤ 1) (hJ : 1 ≤ J) (hε0 : 0 < ε) :
    multiShotSuccessProb p J > 1 - ε ↔ p > 1 - ε ^ ((1 : ℝ) / (J : ℝ)) := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hJ_ne : (J : ℝ) ≠ 0 := hJ_pos.ne'
  have hrpow : (ε ^ ((1 : ℝ) / (J : ℝ))) ^ (J : ℝ) = ε := by
    rw [← Real.rpow_mul hε0.le, one_div_mul_cancel hJ_ne, Real.rpow_one]
  rw [multiShotSuccessProb_apply]
  calc
    1 - (1 - p) ^ J > 1 - ε
      ↔ (1 - p) ^ J < ε := by constructor <;> intro h <;> linarith
    _ ↔ (1 - p) ^ (J : ℝ) < (ε ^ ((1 : ℝ) / (J : ℝ))) ^ (J : ℝ) := by
          rw [Real.rpow_natCast, hrpow]
    _ ↔ 1 - p < ε ^ ((1 : ℝ) / (J : ℝ)) :=
          Real.rpow_lt_rpow_iff (sub_nonneg.mpr hp1) (Real.rpow_nonneg hε0.le _) hJ_pos
    _ ↔ p > 1 - ε ^ ((1 : ℝ) / (J : ℝ)) := by
          constructor <;> intro h <;> linarith

/-- Single-shot ceiling bound: if `p ≤ p_max ≤ 1` and the `J`-shot failure ceiling satisfies
`ε ≤ (1 - p_max) ^ J`, then `multiShotSuccessProb p J ≤ 1 - ε`. -/
theorem multiShotSuccessProb_le_of_le_ceiling {p p_max ε : ℝ} {J : ℕ}
    (hp : p ≤ p_max) (hp_max : p_max ≤ 1) (hfail : ε ≤ (1 - p_max) ^ J) :
    multiShotSuccessProb p J ≤ 1 - ε := by
  have hmono := multiShotSuccessProb_mono_left hp hp_max J
  simp only [multiShotSuccessProb_apply] at hmono ⊢
  linarith

/-- Under a single-shot ceiling `p ≤ p_max ≤ 1` with `ε ≤ (1 - p_max) ^ J`, `J` shots cannot
strictly exceed the nominal target rate `1 - ε`. -/
theorem not_multiShotSuccessProb_gt_of_le_ceiling {p p_max ε : ℝ} {J : ℕ}
    (hp : p ≤ p_max) (hp_max : p_max ≤ 1) (hfail : ε ≤ (1 - p_max) ^ J) :
    ¬ (multiShotSuccessProb p J > 1 - ε) :=
  not_lt.mpr (multiShotSuccessProb_le_of_le_ceiling hp hp_max hfail)

/-- Minimum-shot consequence of a single-shot ceiling: if `0 ≤ p_max ≤ 1`, `p ≤ p_max`, and `J₀`
shots still satisfy `ε ≤ (1 - p_max) ^ J₀`, then any shot count `J` achieving
`multiShotSuccessProb p J > 1 - ε` must satisfy `J₀ < J`. -/
theorem lt_shots_of_le_ceiling_of_multiShotSuccessProb_gt {p p_max ε : ℝ} {J₀ J : ℕ}
    (hp_max0 : 0 ≤ p_max) (hp : p ≤ p_max) (hp_max1 : p_max ≤ 1)
    (hfail : ε ≤ (1 - p_max) ^ J₀) (hsucc : multiShotSuccessProb p J > 1 - ε) :
    J₀ < J := by
  by_contra hle
  have hpow : (1 - p_max) ^ J₀ ≤ (1 - p_max) ^ J :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hp_max1) (sub_le_self 1 hp_max0) (Nat.le_of_not_lt hle)
  exact not_multiShotSuccessProb_gt_of_le_ceiling hp hp_max1 (hfail.trans hpow) hsucc

end Papers.arxiv_2310_05013
