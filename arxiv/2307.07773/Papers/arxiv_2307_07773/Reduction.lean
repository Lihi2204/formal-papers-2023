module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilan Doron-Arad, Ariel Kulik, Hadas
   Shachnai, "Lower Bounds for Matroid Optimization Problems with a Linear Constraint",
   arXiv:2307.07773, https://arxiv.org/abs/2307.07773. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Constructions
public import Papers.arxiv_2307_07773.PiMatroid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matroid Optimization with a Linear Constraint and the EMB Reduction (Section 3)

This module formalizes the family of Matroid Optimization Problems with a Linear Constraint (MOL)
and the representation-independent reduction from Exact Matroid Basis (EMB) in Section 3 of
*Lower Bounds for Matroid Optimization Problems with a Linear Constraint* (`arXiv:2307.07773`):

- `MOLParam`, `MOLParam.IsNonTrivial` (`𝒫` and `𝒬 = 𝒫 \ {(min, IS, ≤)}`), and `MOLInstance`
  with genuine nonnegative objective/weight/bound in `ℝ≥0` and optimal/approximate solutions.
- `EMBInstance.reduce` (`def:reduction`) and `EMBInstance.eps` (`eq:epsI`).
- `redBoundInt_neg_counterexample` and `target_le_rank_mul_scaleH_of_isYes`: formalization note
  witnessing that `L_{I,P} = k_I * H_I - T` is negative when `d(P) = 1` and `T > k_I * H_I`,
  whereas every EMB "yes"-instance automatically satisfies `T ≤ k_I * H_I`.
- `emb_solution_of_reduce_solution` (`lem:FD2`), `reduce_solution_of_emb_solution` (`lem:FD1`),
  `reduce_value_le_of_max` (`lem:OptMaxBound`), `reduce_value_ge_of_min` (`lem:OptMinBound`),
  and `reduction_main` (`thm:H`).
-/

public section

open scoped NNReal

namespace Papers.arxiv_2307_07773

/-! ### MOL parameter space `𝒫` and non-trivial family `𝒬` -/

/-- Optimization direction (`max` or `min`) in `𝒫` (`main.tex:272`). -/
inductive OptDir
  /-- Maximize the linear objective `v(S)`. -/
  | max
  /-- Minimize the linear objective `v(S)`. -/
  | min
  deriving DecidableEq, Repr

/-- Matroid feasibility constraint (`IS` or `bases`) in `𝒫` (`main.tex:275`). -/
inductive MatroidConstraint
  /-- Any independent set `S ∈ ℐ`. -/
  | is
  /-- A matroid basis `S ∈ bases(ℳ)`. -/
  | bases
  deriving DecidableEq, Repr

/-- Linear constraint relation (`≤` or `≥`) in `𝒫` (`main.tex:278`). -/
inductive LinRel
  /-- Upper bound `w(S) ≤ L`. -/
  | le
  /-- Lower bound `w(S) ≥ L`. -/
  | ge
  deriving DecidableEq, Repr

/-- Parameter triple `P = (opt, ℱ, ◁) ∈ 𝒫` specifying a `P`-MOL problem (`main.tex:281`). -/
@[ext]
structure MOLParam where
  /-- Optimization direction (`max` or `min`). -/
  opt : OptDir
  /-- Matroid feasibility constraint (`IS` or `bases`). -/
  constraint : MatroidConstraint
  /-- Linear inequality relation (`≤` or `≥`). -/
  rel : LinRel
  deriving DecidableEq, Repr

namespace MOLParam

/-- The non-trivial MOL parameter family `𝒬 = 𝒫 \ {(min, IS, ≤)}` (`main.tex:303`). -/
def IsNonTrivial (P : MOLParam) : Prop :=
  P ≠ ⟨.min, .is, .le⟩

theorem isNonTrivial_iff (P : MOLParam) :
    P.IsNonTrivial ↔ P ≠ ⟨.min, .is, .le⟩ := by
  rfl

/-- Auxiliary binary indicator `d(P) ∈ {0, 1}` from Definition 3.1 (`def:reduction`). -/
def auxD (P : MOLParam) : ℕ :=
  if (P.opt = .max ∧ P.rel = .le) ∨ (P.opt = .min ∧ P.rel = .ge) then 0 else 1

theorem auxD_eq_zero_iff (P : MOLParam) :
    P.auxD = 0 ↔ (P.opt = .max ∧ P.rel = .le) ∨ (P.opt = .min ∧ P.rel = .ge) := by
  unfold auxD
  split_ifs with h <;> simp [h]

theorem auxD_eq_one_iff (P : MOLParam) :
    P.auxD = 1 ↔ (P.opt = .max ∧ P.rel = .ge) ∨ (P.opt = .min ∧ P.rel = .le) := by
  cases P with
  | mk o c r => cases o <;> cases r <;> simp [auxD]

end MOLParam

/-! ### MOL instances, solutions, optimal value, and `ρ`-approximations -/

/-- A representation-independent instance `I = (E, ℐ, v, w, L)` of `P`-MOL (`main.tex:283`). -/
@[ext]
structure MOLInstance where
  /-- Finite ground set `E ⊆ ℕ`. -/
  ground : Finset ℕ
  /-- Underlying matroid `(E, ℐ)`. -/
  matroid : Matroid ℕ
  /-- Ground-set compatibility `matroid.E = E`. -/
  ground_eq : matroid.E = (ground : Set ℕ)
  /-- Nonnegative objective function `v : E → ℝ≥0`. -/
  value : ℕ → ℝ≥0
  /-- Nonnegative weight function `w : E → ℝ≥0`. -/
  weight : ℕ → ℝ≥0
  /-- Nonnegative linear constraint bound `L ∈ ℝ≥0`. -/
  bound : ℝ≥0

namespace MOLInstance

/-- Whether `S` satisfies the matroid feasibility constraint `ℱ(ℳ)` (`IS` or `bases`). -/
def SatisfiesMatroid (I : MOLInstance) (c : MatroidConstraint) (S : Finset ℕ) : Prop :=
  match c with
  | .is => I.matroid.Indep (S : Set ℕ)
  | .bases => I.matroid.IsBase (S : Set ℕ)

/-- Whether `S` satisfies the linear constraint `w(S) ◁ L`. -/
def SatisfiesLin (I : MOLInstance) (r : LinRel) (S : Finset ℕ) : Prop :=
  match r with
  | .le => ∑ e ∈ S, I.weight e ≤ I.bound
  | .ge => I.bound ≤ ∑ e ∈ S, I.weight e

/-- `S` is a feasible solution for `P`-MOL on instance `I` (`eq:0`). -/
def IsSolution (P : MOLParam) (I : MOLInstance) (S : Finset ℕ) : Prop :=
  I.SatisfiesMatroid P.constraint S ∧ I.SatisfiesLin P.rel S

/-- `I` admits at least one feasible `P`-MOL solution. -/
def HasSolution (P : MOLParam) (I : MOLInstance) : Prop :=
  ∃ S : Finset ℕ, I.IsSolution P S

/-- Real-valued objective `v(S) = ∑ e ∈ S, v(e)` of a subset `S`. -/
def objVal (I : MOLInstance) (S : Finset ℕ) : ℝ :=
  ∑ e ∈ S, (I.value e : ℝ)

/-- `S` is a `ρ`-approximate solution of `I` for `P`-MOL (`main.tex:243`): `S` is feasible and for
every feasible solution `D`, `v(S) ≥ v(D) / ρ` (if `opt = max`) or `v(S) ≤ ρ * v(D)` (if
`opt = min`). -/
def IsApproxSolution (P : MOLParam) (I : MOLInstance) (ρ : ℝ) (S : Finset ℕ) : Prop :=
  I.IsSolution P S ∧
    ∀ D : Finset ℕ, I.IsSolution P D →
      match P.opt with
      | .max => I.objVal D / ρ ≤ I.objVal S
      | .min => I.objVal S ≤ ρ * I.objVal D

theorem satisfiesMatroid_is_iff {I : MOLInstance} {S : Finset ℕ} :
    I.SatisfiesMatroid .is S ↔ I.matroid.Indep (S : Set ℕ) := by
  rfl

theorem satisfiesMatroid_bases_iff {I : MOLInstance} {S : Finset ℕ} :
    I.SatisfiesMatroid .bases S ↔ I.matroid.IsBase (S : Set ℕ) := by
  rfl

theorem satisfiesLin_le_iff {I : MOLInstance} {S : Finset ℕ} :
    I.SatisfiesLin .le S ↔ ∑ e ∈ S, I.weight e ≤ I.bound := by
  rfl

theorem satisfiesLin_ge_iff {I : MOLInstance} {S : Finset ℕ} :
    I.SatisfiesLin .ge S ↔ I.bound ≤ ∑ e ∈ S, I.weight e := by
  rfl

theorem isSolution_iff {P : MOLParam} {I : MOLInstance} {S : Finset ℕ} :
    I.IsSolution P S ↔ I.SatisfiesMatroid P.constraint S ∧ I.SatisfiesLin P.rel S := by
  rfl

theorem hasSolution_iff {P : MOLParam} {I : MOLInstance} :
    I.HasSolution P ↔ ∃ S : Finset ℕ, I.IsSolution P S := by
  rfl

theorem isApproxSolution_iff {P : MOLParam} {I : MOLInstance} {ρ : ℝ} {S : Finset ℕ} :
    I.IsApproxSolution P ρ S ↔
      I.IsSolution P S ∧
        ∀ D : Finset ℕ, I.IsSolution P D →
          match P.opt with
          | .max => I.objVal D / ρ ≤ I.objVal S
          | .min => I.objVal S ≤ ρ * I.objVal D := by
  rfl

theorem objVal_eq (I : MOLInstance) (S : Finset ℕ) :
    I.objVal S = ∑ e ∈ S, (I.value e : ℝ) := by
  rfl

theorem indep_of_isSolution {P : MOLParam} {I : MOLInstance} {S : Finset ℕ}
    (hS : I.IsSolution P S) : I.matroid.Indep (S : Set ℕ) := by
  rcases hS with ⟨hm, -⟩
  cases h : P.constraint
  · rw [h] at hm
    exact hm
  · rw [h] at hm
    exact hm.indep

theorem subset_ground_of_isSolution {P : MOLParam} {I : MOLInstance} {S : Finset ℕ}
    (hS : I.IsSolution P S) : S ⊆ I.ground := by
  have h := (I.indep_of_isSolution hS).subset_ground
  rw [I.ground_eq] at h
  exact Finset.coe_subset.mp h

/-- The finite set of all feasible solutions of `I` for `P`-MOL. -/
noncomputable def solutionFinset (P : MOLParam) (I : MOLInstance) : Finset (Finset ℕ) := by
  classical
  exact I.ground.powerset.filter fun S => I.IsSolution P S

theorem mem_solutionFinset {P : MOLParam} {I : MOLInstance} {S : Finset ℕ} :
    S ∈ I.solutionFinset P ↔ I.IsSolution P S := by
  classical
  simp only [solutionFinset, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact fun h => I.subset_ground_of_isSolution h

/-- Optimal objective value `OPT(I)` of a feasible `P`-MOL instance (`0` if infeasible). -/
noncomputable def optVal (P : MOLParam) (I : MOLInstance) : ℝ := by
  classical
  exact if h : (I.solutionFinset P).Nonempty then
    match P.opt with
    | .max => (I.solutionFinset P).sup' h I.objVal
    | .min => (I.solutionFinset P).inf' h I.objVal
  else 0

/-- Equivalence between `IsApproxSolution` and the paper's `OPT`-based definition (`main.tex:243`)
for every feasible instance and `ρ > 0`. -/
theorem isApproxSolution_iff_optVal {P : MOLParam} {I : MOLInstance} {ρ : ℝ} {S : Finset ℕ}
    (hρ : 0 < ρ) (hhas : I.HasSolution P) :
    I.IsApproxSolution P ρ S ↔
      I.IsSolution P S ∧
        match P.opt with
        | .max => I.optVal P / ρ ≤ I.objVal S
        | .min => I.objVal S ≤ ρ * I.optVal P := by
  classical
  have hne : (I.solutionFinset P).Nonempty := by
    obtain ⟨D, hD⟩ := hhas
    exact ⟨D, I.mem_solutionFinset.mpr hD⟩
  unfold optVal
  rw [dite_eq_left hne]
  constructor
  · rintro ⟨hS, happrox⟩
    refine ⟨hS, ?_⟩
    cases ho : P.opt
    · obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_mem_eq_sup' hne I.objVal
      rw [hDmax]
      simpa [ho] using happrox D (I.mem_solutionFinset.mp hDmem)
    · obtain ⟨D, hDmem, hDmin⟩ := Finset.exists_mem_eq_inf' hne I.objVal
      rw [hDmin]
      simpa [ho] using happrox D (I.mem_solutionFinset.mp hDmem)
  · rintro ⟨hS, hopt⟩
    refine ⟨hS, fun D hD => ?_⟩
    have hDmem : D ∈ I.solutionFinset P := I.mem_solutionFinset.mpr hD
    cases ho : P.opt
    · rw [ho] at hopt
      have hle : I.objVal D ≤ (I.solutionFinset P).sup' hne I.objVal :=
        Finset.le_sup' I.objVal hDmem
      exact (div_le_div_of_nonneg_right hle hρ.le).trans hopt
    · rw [ho] at hopt
      have hge : (I.solutionFinset P).inf' hne I.objVal ≤ I.objVal D :=
        Finset.inf'_le I.objVal hDmem
      exact hopt.trans (mul_le_mul_of_nonneg_left hge hρ.le)

end MOLInstance

/-! ### Reduction `R_P(I)` (`def:reduction`, `eq:epsI`) -/

namespace EMBInstance

/-- Scaling constant `H_I = 2 * max {1, c(E)}` in Definition 3.1 (`def:reduction`). -/
def scaleH (I : EMBInstance) : ℕ :=
  2 * max 1 I.totalWeight

theorem scaleH_eq (I : EMBInstance) : I.scaleH = 2 * max 1 I.totalWeight := by
  rfl

theorem two_le_scaleH (I : EMBInstance) : 2 ≤ I.scaleH := by
  have : 1 ≤ max 1 I.totalWeight := le_max_left _ _
  unfold scaleH
  omega

theorem two_mul_totalWeight_le_scaleH (I : EMBInstance) : 2 * I.totalWeight ≤ I.scaleH := by
  have : I.totalWeight ≤ max 1 I.totalWeight := le_max_right _ _
  unfold scaleH
  omega

theorem totalWeight_lt_scaleH (I : EMBInstance) : I.totalWeight < I.scaleH := by
  have h1 := I.two_le_scaleH
  have h2 := I.two_mul_totalWeight_le_scaleH
  omega

theorem weight_le_totalWeight {I : EMBInstance} {e : ℕ} (he : e ∈ I.ground) :
    I.weight e ≤ I.totalWeight := by
  rw [I.totalWeight_eq]
  exact Finset.single_le_sum (f := I.weight) (fun _ _ => Nat.zero_le _) he

theorem sum_weight_le_totalWeight {I : EMBInstance} {S : Finset ℕ} (hS : S ⊆ I.ground) :
    ∑ e ∈ S, I.weight e ≤ I.totalWeight := by
  rw [I.totalWeight_eq]
  exact Finset.sum_le_sum_of_subset hS

/-- Reduced value function `v_I(e) = H_I + c(e)` (`def:reduction`, Item 3). -/
def redValue (I : EMBInstance) (e : ℕ) : ℕ :=
  I.scaleH + I.weight e

theorem redValue_eq (I : EMBInstance) (e : ℕ) : I.redValue e = I.scaleH + I.weight e := by
  rfl

/-- Reduced weight function `w_{I,P}(e) = H_I + c(e) * (-1)^{d(P)}` in `ℕ` (`def:reduction`,
Item 4). For all `e ∈ E`, `c(e) ≤ H_I`, so subtraction never truncates. -/
def redWeightNat (I : EMBInstance) (P : MOLParam) (e : ℕ) : ℕ :=
  if P.auxD = 0 then I.scaleH + I.weight e else I.scaleH - I.weight e

theorem redWeightNat_eq (I : EMBInstance) (P : MOLParam) (e : ℕ) :
    I.redWeightNat P e = if P.auxD = 0 then I.scaleH + I.weight e else I.scaleH - I.weight e := by
  rfl

/-- Signed linear bound `k_I * H_I + T * (-1)^{d(P)} ∈ ℤ` from Definition 3.1 (`def:reduction`,
Item 6). -/
noncomputable def redBoundInt (I : EMBInstance) (P : MOLParam) : ℤ :=
  (I.rank * I.scaleH : ℤ) + (I.target : ℤ) * (-1 : ℤ) ^ P.auxD

/-- Natural-number linear bound `L_{I,P}` (`def:reduction`, Item 6). Agrees with `redBoundInt`
whenever `I.target ≤ I.rank * I.scaleH`. -/
noncomputable def redBoundNat (I : EMBInstance) (P : MOLParam) : ℕ :=
  if P.auxD = 0 then I.rank * I.scaleH + I.target else I.rank * I.scaleH - I.target

theorem redBoundNat_eq (I : EMBInstance) (P : MOLParam) :
    I.redBoundNat P =
      if P.auxD = 0 then I.rank * I.scaleH + I.target else I.rank * I.scaleH - I.target := by
  rfl

theorem redBoundNat_cast_eq_redBoundInt {I : EMBInstance} {P : MOLParam}
    (hT : I.target ≤ I.rank * I.scaleH) :
    (I.redBoundNat P : ℤ) = I.redBoundInt P := by
  unfold redBoundNat redBoundInt
  by_cases hd : P.auxD = 0
  · simp [hd]
  · have hd1 : P.auxD = 1 := by
      unfold MOLParam.auxD at hd ⊢
      split_ifs at hd ⊢ <;> omega
    simp only [hd1, one_ne_zero, ↓reduceIte, pow_one, mul_neg_one]
    omega

theorem sum_redValue (I : EMBInstance) (S : Finset ℕ) :
    ∑ e ∈ S, I.redValue e = S.card * I.scaleH + ∑ e ∈ S, I.weight e := by
  simp only [redValue, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]

theorem sum_redWeightNat_of_auxD_zero {I : EMBInstance} {P : MOLParam}
    (hd : P.auxD = 0) (S : Finset ℕ) :
    ∑ e ∈ S, I.redWeightNat P e = S.card * I.scaleH + ∑ e ∈ S, I.weight e := by
  simp only [redWeightNat, hd, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]

theorem sum_redWeightNat_of_auxD_one {I : EMBInstance} {P : MOLParam}
    (hd : P.auxD = 1) {S : Finset ℕ} (hS : S ⊆ I.ground) :
    ∑ e ∈ S, I.redWeightNat P e + ∑ e ∈ S, I.weight e = S.card * I.scaleH := by
  have h1 : ∑ e ∈ S, (I.redWeightNat P e + I.weight e) = S.card * I.scaleH := by
    have hterm : ∀ e ∈ S, I.redWeightNat P e + I.weight e = I.scaleH := by
      intro e he
      have hle : I.weight e ≤ I.scaleH :=
        (I.weight_le_totalWeight (hS he)).trans I.totalWeight_lt_scaleH.le
      simp only [redWeightNat, hd, one_ne_zero, ↓reduceIte]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rwa [Finset.sum_add_distrib] at h1

/-- Every EMB "yes"-instance automatically satisfies `T ≤ k_I * H_I`. -/
theorem target_le_rank_mul_scaleH_of_isYes {I : EMBInstance} (hyes : I.IsYes) :
    I.target ≤ I.rank * I.scaleH := by
  obtain ⟨S, hS⟩ := I.isYes_iff.mp hyes
  obtain ⟨hB, hsum⟩ := I.isSolution_iff.mp hS
  have hcard : S.card = I.rank := I.card_eq_rank_of_isBase hB
  rcases Nat.eq_zero_or_pos I.rank with h0 | hpos
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (hcard.trans h0)
    rw [hS0, Finset.sum_empty] at hsum
    omega
  · have hsub : S ⊆ I.ground := I.subset_ground_of_indep hB.indep
    have hle : I.target ≤ I.totalWeight := hsum ▸ I.sum_weight_le_totalWeight hsub
    have hH : I.totalWeight ≤ I.scaleH := I.totalWeight_lt_scaleH.le
    calc I.target ≤ I.scaleH := hle.trans hH
      _ = 1 * I.scaleH := (one_mul _).symm
      _ ≤ I.rank * I.scaleH := Nat.mul_le_mul_right _ hpos

/-- Contrapositive guard: if `k_I * H_I < T`, then `I` is a "no"-instance of EMB. -/
theorem not_isYes_of_rank_mul_scaleH_lt_target {I : EMBInstance}
    (hlt : I.rank * I.scaleH < I.target) : ¬ I.IsYes :=
  fun hyes => (I.target_le_rank_mul_scaleH_of_isYes hyes).not_gt hlt

/-- The reduced `P`-MOL instance `R_P(I) = (E, ℐ, v_I, w_{I,P}, L_{I,P})` (`def:reduction`). -/
noncomputable def reduce (I : EMBInstance) (P : MOLParam) : MOLInstance where
  ground := I.ground
  matroid := I.matroid
  ground_eq := I.ground_eq
  value := fun e => (I.redValue e : ℝ≥0)
  weight := fun e => (I.redWeightNat P e : ℝ≥0)
  bound := (I.redBoundNat P : ℝ≥0)

@[simp]
theorem reduce_ground (I : EMBInstance) (P : MOLParam) :
    (I.reduce P).ground = I.ground := by
  rfl

@[simp]
theorem reduce_matroid (I : EMBInstance) (P : MOLParam) :
    (I.reduce P).matroid = I.matroid := by
  rfl

@[simp]
theorem reduce_value (I : EMBInstance) (P : MOLParam) (e : ℕ) :
    (I.reduce P).value e = (I.redValue e : ℝ≥0) := by
  rfl

@[simp]
theorem reduce_weight (I : EMBInstance) (P : MOLParam) (e : ℕ) :
    (I.reduce P).weight e = (I.redWeightNat P e : ℝ≥0) := by
  rfl

@[simp]
theorem reduce_bound (I : EMBInstance) (P : MOLParam) :
    (I.reduce P).bound = (I.redBoundNat P : ℝ≥0) := by
  rfl

@[simp]
theorem reduce_objVal (I : EMBInstance) (P : MOLParam) (S : Finset ℕ) :
    (I.reduce P).objVal S = ((∑ e ∈ S, I.redValue e : ℕ) : ℝ) := by
  simp [reduce, MOLInstance.objVal]

theorem reduce_satisfiesLin_le_iff {I : EMBInstance} {P : MOLParam} {S : Finset ℕ} :
    (I.reduce P).SatisfiesLin .le S ↔ ∑ e ∈ S, I.redWeightNat P e ≤ I.redBoundNat P := by
  simp only [MOLInstance.satisfiesLin_le_iff, reduce]
  exact_mod_cast Iff.rfl

theorem reduce_satisfiesLin_ge_iff {I : EMBInstance} {P : MOLParam} {S : Finset ℕ} :
    (I.reduce P).SatisfiesLin .ge S ↔ I.redBoundNat P ≤ ∑ e ∈ S, I.redWeightNat P e := by
  simp only [MOLInstance.satisfiesLin_ge_iff, reduce]
  exact_mod_cast Iff.rfl

/-- Inverse error parameter `8 * (|E| + 1) * (T + 1) * (c(E) + 1)` from equation (3) (`eq:epsI`). -/
def epsInv (I : EMBInstance) : ℕ :=
  8 * (I.ground.card + 1) * (I.target + 1) * (I.totalWeight + 1)

theorem epsInv_eq (I : EMBInstance) :
    I.epsInv = 8 * (I.ground.card + 1) * (I.target + 1) * (I.totalWeight + 1) := by
  rfl

theorem epsInv_pos (I : EMBInstance) : 0 < I.epsInv := by
  unfold epsInv
  positivity

/-- Error parameter `ε_I = 1 / (8 * (|E| + 1) * (T + 1) * (c(E) + 1))` (`eq:epsI`). -/
noncomputable def eps (I : EMBInstance) : ℝ :=
  1 / (I.epsInv : ℝ)

theorem eps_eq (I : EMBInstance) : I.eps = 1 / (I.epsInv : ℝ) := by
  rfl

theorem eps_pos (I : EMBInstance) : 0 < I.eps := by
  unfold eps
  have h : (0 : ℝ) < (I.epsInv : ℝ) := by exact_mod_cast I.epsInv_pos
  positivity

end EMBInstance

/-! ### Formalization Note Witnesses for `def:reduction` (`L_{I,P} < 0` when `T > k_I * H_I`) -/

/-- Counterexample witnessing that the signed formula `L_{I,P} = k_I * H_I + T * (-1)^{d(P)}` in
Definition 3.1 (`def:reduction`, `main.tex:843`) can be negative (violating `L ∈ ℝ≥0` in
`main.tex:283, 1185`) when `d(P) = 1` and `T > k_I * H_I`. -/
theorem redBoundInt_neg_counterexample :
    ∃ (I : EMBInstance) (P : MOLParam), P.IsNonTrivial ∧ I.redBoundInt P < 0 := by
  let I : EMBInstance := {
    ground := {1}
    matroid := Matroid.freeOn ({1} : Set ℕ)
    ground_eq := by simp
    weight := fun _ => 0
    target := 3
  }
  let P : MOLParam := ⟨.max, .is, .ge⟩
  refine ⟨I, P, (MOLParam.isNonTrivial_iff P).mpr (by decide), ?_⟩
  have hrk : I.rank = 1 := by
    rw [I.rank_eq]
    simp [I, Matroid.eRank_freeOn]
  have hH : I.scaleH = 2 := by
    simp [I, EMBInstance.scaleH, EMBInstance.totalWeight_eq]
  have hd : P.auxD = 1 := by decide
  simp [EMBInstance.redBoundInt, hrk, hH, hd, I]

/-- Counterexample witnessing that truncating `L_{I,P}` to `ℕ` (`max(0, k_I * H_I - T)`) breaks
Lemma 3.6 (`lem:OptMinBound`) when `k_I = 0`, `T > 0`, and `P = (min, bases, ≤)`. -/
theorem optMinBound_truncated_counterexample :
    ∃ (I : EMBInstance) (P : MOLParam) (S : Finset ℕ),
      P.IsNonTrivial ∧ P.opt = .min ∧ (I.reduce P).IsSolution P S ∧
        ∑ e ∈ S, I.redValue e < I.rank * I.scaleH + I.target := by
  let I : EMBInstance := {
    ground := ∅
    matroid := Matroid.emptyOn ℕ
    ground_eq := by simp
    weight := fun _ => 0
    target := 1
  }
  let P : MOLParam := ⟨.min, .bases, .le⟩
  refine ⟨I, P, ∅, (MOLParam.isNonTrivial_iff P).mpr (by decide), rfl, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change (Matroid.emptyOn ℕ).IsBase ((∅ : Finset ℕ) : Set ℕ)
      simp
    · rw [EMBInstance.reduce_satisfiesLin_le_iff]
      simp
  · have hrk : I.rank = 0 := by
      rw [I.rank_eq]
      simp [I]
    simp [I, hrk]

/-! ### Lemmas 3.3–3.6 (`lem:FD2`, `lem:FD1`, `lem:OptMaxBound`, `lem:OptMinBound`) -/

/-- **Lemma 3.3 (`lem:FD2`)**: If `S` is a solution for `R_P(I)` satisfying
`v_I(S) = k_I * H_I + T`, then `S` is a solution for `I`. -/
theorem emb_solution_of_reduce_solution {I : EMBInstance} {P : MOLParam} {S : Finset ℕ}
    (hS : (I.reduce P).IsSolution P S)
    (hval : ∑ e ∈ S, I.redValue e = I.rank * I.scaleH + I.target) :
    I.IsSolution S := by
  have hind : I.matroid.Indep (S : Set ℕ) := (I.reduce P).indep_of_isSolution hS
  have hsub : S ⊆ I.ground := I.subset_ground_of_indep hind
  have hle : S.card ≤ I.rank := I.card_le_rank_of_indep hind
  have hcard : S.card = I.rank := by
    by_contra hne
    have hlt : S.card < I.rank := lt_of_le_of_ne hle hne
    have hsum_val := I.sum_redValue S
    have hwt : ∑ e ∈ S, I.weight e < I.scaleH :=
      (I.sum_weight_le_totalWeight hsub).trans_lt I.totalWeight_lt_scaleH
    have hstep : (S.card + 1) * I.scaleH ≤ I.rank * I.scaleH :=
      Nat.mul_le_mul_right I.scaleH hlt
    nlinarith
  have hwt_eq : ∑ e ∈ S, I.weight e = I.target := by
    have hsum_val := I.sum_redValue S
    rw [hcard] at hsum_val
    omega
  exact I.isSolution_iff.mpr ⟨I.isBase_of_indep_card_eq_rank hind hcard, hwt_eq⟩

/-- **Lemma 3.4 (`lem:FD1`)**: If `S` is a solution for `I`, then for every `P ∈ 𝒬`, `S` is a
solution for `R_P(I)` with `v_I(S) = k_I * H_I + T`. -/
theorem reduce_solution_of_emb_solution {I : EMBInstance} {P : MOLParam} {S : Finset ℕ}
    (hS : I.IsSolution S) :
    (I.reduce P).IsSolution P S ∧ ∑ e ∈ S, I.redValue e = I.rank * I.scaleH + I.target := by
  obtain ⟨hB, hsum⟩ := I.isSolution_iff.mp hS
  have hcard : S.card = I.rank := I.card_eq_rank_of_isBase hB
  have hsub : S ⊆ I.ground := I.subset_ground_of_indep hB.indep
  have hT : I.target ≤ I.rank * I.scaleH :=
    I.target_le_rank_mul_scaleH_of_isYes (I.isYes_iff.mpr ⟨S, hS⟩)
  have hval : ∑ e ∈ S, I.redValue e = I.rank * I.scaleH + I.target := by
    rw [I.sum_redValue S, hcard, hsum]
  have hwt_eq : ∑ e ∈ S, I.redWeightNat P e = I.redBoundNat P := by
    by_cases hd : P.auxD = 0
    · rw [I.sum_redWeightNat_of_auxD_zero hd, hcard, hsum]
      simp [EMBInstance.redBoundNat, hd]
    · have hd1 : P.auxD = 1 := by
        unfold MOLParam.auxD at hd ⊢
        split_ifs at hd ⊢ <;> omega
      have hadd := I.sum_redWeightNat_of_auxD_one hd1 hsub
      rw [hcard, hsum] at hadd
      simp only [EMBInstance.redBoundNat, hd, ↓reduceIte]
      omega
  refine ⟨⟨?_, ?_⟩, hval⟩
  · cases hc : P.constraint
    · exact hB.indep
    · exact hB
  · cases hr : P.rel
    · rw [EMBInstance.reduce_satisfiesLin_le_iff, hwt_eq]
    · rw [EMBInstance.reduce_satisfiesLin_ge_iff, hwt_eq]

/-- **Lemma 3.5 (`lem:OptMaxBound`)**: For every `P ∈ 𝒬` with `P.opt = max` and every solution `S`
of `R_P(I)`, `v_I(S) ≤ k_I * H_I + T`. -/
theorem reduce_value_le_of_max {I : EMBInstance} {P : MOLParam} {S : Finset ℕ}
    (hopt : P.opt = .max) (hS : (I.reduce P).IsSolution P S) :
    ∑ e ∈ S, I.redValue e ≤ I.rank * I.scaleH + I.target := by
  have hind : I.matroid.Indep (S : Set ℕ) := (I.reduce P).indep_of_isSolution hS
  have hsub : S ⊆ I.ground := I.subset_ground_of_indep hind
  have hle : S.card ≤ I.rank := I.card_le_rank_of_indep hind
  by_cases hlt : S.card < I.rank
  · have hwt : ∑ e ∈ S, I.weight e < I.scaleH :=
      (I.sum_weight_le_totalWeight hsub).trans_lt I.totalWeight_lt_scaleH
    have hstep : (S.card + 1) * I.scaleH ≤ I.rank * I.scaleH :=
      Nat.mul_le_mul_right I.scaleH hlt
    rw [I.sum_redValue S]
    nlinarith
  · have hcard : S.card = I.rank := by omega
    cases hr : P.rel
    · -- Case 1: `◁` is `≤`, so `d(P) = 0`.
      have hd : P.auxD = 0 := (MOLParam.auxD_eq_zero_iff P).mpr (Or.inl ⟨hopt, hr⟩)
      have hlin := hS.2
      rw [hr, EMBInstance.reduce_satisfiesLin_le_iff] at hlin
      rw [I.sum_redValue S]
      have hvw : ∑ e ∈ S, I.redWeightNat P e = S.card * I.scaleH + ∑ e ∈ S, I.weight e :=
        I.sum_redWeightNat_of_auxD_zero hd S
      simp only [EMBInstance.redBoundNat, hd, ↓reduceIte] at hlin
      omega
    · -- Case 2: `◁` is `≥`, so `d(P) = 1`.
      have hd : P.auxD = 1 := (MOLParam.auxD_eq_one_iff P).mpr (Or.inl ⟨hopt, hr⟩)
      have hlin := hS.2
      rw [hr, EMBInstance.reduce_satisfiesLin_ge_iff] at hlin
      have hadd := I.sum_redWeightNat_of_auxD_one hd hsub
      rw [hcard] at hadd
      simp only [EMBInstance.redBoundNat, hd, one_ne_zero, ↓reduceIte] at hlin
      rw [I.sum_redValue S, hcard]
      omega

/-- **Lemma 3.6 (`lem:OptMinBound`)**: For every `P ∈ 𝒬` with `P.opt = min`, `T ≤ k_I * H_I`
(ensuring `L_{I,P} ∈ ℝ≥0` without truncation), and every solution `S` of `R_P(I)`,
`k_I * H_I + T ≤ v_I(S)`. -/
theorem reduce_value_ge_of_min {I : EMBInstance} {P : MOLParam} {S : Finset ℕ}
    (hP : P.IsNonTrivial) (hopt : P.opt = .min) (hT : I.target ≤ I.rank * I.scaleH)
    (hS : (I.reduce P).IsSolution P S) :
    I.rank * I.scaleH + I.target ≤ ∑ e ∈ S, I.redValue e := by
  have hind : I.matroid.Indep (S : Set ℕ) := (I.reduce P).indep_of_isSolution hS
  have hsub : S ⊆ I.ground := I.subset_ground_of_indep hind
  cases hr : P.rel
  · -- Case 2: `◁` is `≤`, so `d(P) = 1`; since `P ∈ 𝒬`, `ℱ = bases`, so `|S| = k_I`.
    have hc : P.constraint = .bases := by
      cases h : P.constraint
      · exfalso
        exact hP (MOLParam.ext hopt h hr)
      · rfl
    have hB : I.matroid.IsBase (S : Set ℕ) := by
      have hm := hS.1
      rw [hc] at hm
      exact hm
    have hcard : S.card = I.rank := I.card_eq_rank_of_isBase hB
    have hd : P.auxD = 1 := (MOLParam.auxD_eq_one_iff P).mpr (Or.inr ⟨hopt, hr⟩)
    have hlin := hS.2
    rw [hr, EMBInstance.reduce_satisfiesLin_le_iff] at hlin
    have hadd := I.sum_redWeightNat_of_auxD_one hd hsub
    rw [hcard] at hadd
    simp only [EMBInstance.redBoundNat, hd, one_ne_zero, ↓reduceIte] at hlin
    rw [I.sum_redValue S, hcard]
    omega
  · -- Case 1: `◁` is `≥`, so `d(P) = 0`.
    have hd : P.auxD = 0 := (MOLParam.auxD_eq_zero_iff P).mpr (Or.inr ⟨hopt, hr⟩)
    have hlin := hS.2
    rw [hr, EMBInstance.reduce_satisfiesLin_ge_iff] at hlin
    have hvw : ∑ e ∈ S, I.redWeightNat P e = S.card * I.scaleH + ∑ e ∈ S, I.weight e :=
      I.sum_redWeightNat_of_auxD_zero hd S
    simp only [EMBInstance.redBoundNat, hd, ↓reduceIte] at hlin
    rw [I.sum_redValue S]
    omega

/-! ### Theorem 3.2 (`thm:H`) -/

/-- Key error inequality (`eq:MinMax`, `main.tex:1050-1053`):
`ε_I * (k_I * H_I + T) < 1 / 2`. -/
theorem eps_mul_targetValue_lt_half (I : EMBInstance) :
    I.eps * ((I.rank * I.scaleH + I.target : ℕ) : ℝ) < (1 : ℝ) / 2 := by
  have hk : I.rank ≤ I.ground.card := I.rank_le_card_ground
  have hH : I.scaleH ≤ 2 * (I.totalWeight + 1) := by
    unfold EMBInstance.scaleH
    have : max 1 I.totalWeight ≤ I.totalWeight + 1 := max_le (by omega) (by omega)
    omega
  set n := I.ground.card + 1
  set m := I.totalWeight + 1
  set T := I.target
  have hn : 1 ≤ n := by omega
  have hm : 1 ≤ m := by omega
  have h1 : I.rank * I.scaleH + T < 4 * n * (T + 1) * m := by
    have hk_le : I.rank ≤ n := by omega
    have hrH : I.rank * I.scaleH ≤ 2 * n * m := by
      calc I.rank * I.scaleH ≤ n * (2 * m) := Nat.mul_le_mul hk_le hH
        _ = 2 * n * m := by ring
    have h2nm : 2 * n * m ≤ 2 * n * (T + 1) * m := by
      have hT1 : 1 ≤ T + 1 := Nat.succ_le_succ (Nat.zero_le T)
      calc 2 * n * m = 2 * n * 1 * m := by ring
        _ ≤ 2 * n * (T + 1) * m :=
          Nat.mul_le_mul_right m (Nat.mul_le_mul_left (2 * n) hT1)
    have hT_le : T < 2 * n * (T + 1) * m := by
      have h2nm_ge : 2 ≤ 2 * n * m := by nlinarith
      calc T < T + 1 := Nat.lt_succ_self T
        _ = 1 * (T + 1) := (one_mul _).symm
        _ ≤ (2 * n * m) * (T + 1) := Nat.mul_le_mul_right (T + 1) (by omega)
        _ = 2 * n * (T + 1) * m := by ring
    have h4 : 2 * n * (T + 1) * m + 2 * n * (T + 1) * m = 4 * n * (T + 1) * m := by ring
    omega
  have hnum_real : ((I.rank * I.scaleH + T : ℕ) : ℝ) <
      4 * (n : ℝ) * ((T + 1 : ℕ) : ℝ) * (m : ℝ) := by
    exact_mod_cast h1
  have hden_pos : (0 : ℝ) < (I.epsInv : ℝ) := by exact_mod_cast I.epsInv_pos
  have hden_eq : (I.epsInv : ℝ) = 8 * (n : ℝ) * ((T + 1 : ℕ) : ℝ) * (m : ℝ) := by
    simp only [EMBInstance.epsInv, n, m, T]
    push_cast
    ring
  unfold EMBInstance.eps
  rw [one_div, inv_mul_lt_iff₀ hden_pos, hden_eq]
  linarith

/-- **Theorem 3.2 (`thm:H`)**: Given an EMB instance `I = (E, ℐ, c, T)` and `P ∈ 𝒬`:
1. If there exists a solution `S` for `R_P(I)` with `v_I(S) = k_I * H_I + T`, then `I` is a
   "yes"-instance.
2. If `I` is a "yes"-instance, then (i) `R_P(I)` has a solution, and (ii) every
   `(1 + ε_I)`-approximate solution `S` for `R_P(I)` satisfies `v_I(S) = k_I * H_I + T`. -/
theorem reduction_main (I : EMBInstance) (P : MOLParam) (hP : P.IsNonTrivial) :
    ((∃ S : Finset ℕ, (I.reduce P).IsSolution P S ∧
        ∑ e ∈ S, I.redValue e = I.rank * I.scaleH + I.target) → I.IsYes) ∧
    (I.IsYes →
      (I.reduce P).HasSolution P ∧
        ∀ S : Finset ℕ, (I.reduce P).IsApproxSolution P (1 + I.eps) S →
          ∑ e ∈ S, I.redValue e = I.rank * I.scaleH + I.target) := by
  constructor
  · rintro ⟨S, hS, hval⟩
    exact I.isYes_iff.mpr ⟨S, emb_solution_of_reduce_solution hS hval⟩
  · intro hyes
    have hT : I.target ≤ I.rank * I.scaleH := I.target_le_rank_mul_scaleH_of_isYes hyes
    obtain ⟨D, hD⟩ := I.isYes_iff.mp hyes
    obtain ⟨hDsol, hDval⟩ := reduce_solution_of_emb_solution (P := P) hD
    refine ⟨⟨D, hDsol⟩, fun S hSapprox => ?_⟩
    obtain ⟨hSsol, hSopt⟩ := hSapprox
    set targetV : ℕ := I.rank * I.scaleH + I.target
    set sV : ℕ := ∑ e ∈ S, I.redValue e
    have hDapprox := hSopt D hDsol
    have hDobj : (I.reduce P).objVal D = (targetV : ℝ) := by
      rw [EMBInstance.reduce_objVal, hDval]
    have hSobj : (I.reduce P).objVal S = (sV : ℝ) := EMBInstance.reduce_objVal I P S
    have heps_pos : 0 < I.eps := I.eps_pos
    have hbound : |(sV : ℝ) - (targetV : ℝ)| ≤ I.eps * (targetV : ℝ) := by
      cases hopt : P.opt
      · -- Case 1: `P.opt = max`.
        rw [hopt, hDobj, hSobj] at hDapprox
        dsimp only at hDapprox
        have hle_nat : sV ≤ targetV := reduce_value_le_of_max hopt hSsol
        have hle_real : (sV : ℝ) ≤ (targetV : ℝ) := by exact_mod_cast hle_nat
        have h1pe : (0 : ℝ) < 1 + I.eps := by linarith
        have hdiff : (targetV : ℝ) - (sV : ℝ) ≤ I.eps * (targetV : ℝ) := by
          have hnonneg : (0 : ℝ) ≤ (targetV : ℝ) := by positivity
          have h1 : (targetV : ℝ) - (targetV : ℝ) / (1 + I.eps) =
              I.eps * (targetV : ℝ) / (1 + I.eps) := by
            field_simp [h1pe.ne']
            ring
          have h2 : I.eps * (targetV : ℝ) / (1 + I.eps) ≤ I.eps * (targetV : ℝ) := by
            rw [div_le_iff₀ h1pe]
            have hprod : 0 ≤ I.eps * (targetV : ℝ) := mul_nonneg heps_pos.le hnonneg
            nlinarith
          linarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      · -- Case 2: `P.opt = min`.
        rw [hopt, hDobj, hSobj] at hDapprox
        dsimp only at hDapprox
        have hge_nat : targetV ≤ sV := reduce_value_ge_of_min hP hopt hT hSsol
        have hge_real : (targetV : ℝ) ≤ (sV : ℝ) := by exact_mod_cast hge_nat
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hlt_half : |(sV : ℝ) - (targetV : ℝ)| < (1 : ℝ) / 2 :=
      lt_of_le_of_lt hbound (eps_mul_targetValue_lt_half I)
    have habs_int : |(sV : ℤ) - (targetV : ℤ)| < 1 := by
      have hreal : ((|(sV : ℤ) - (targetV : ℤ)| : ℤ) : ℝ) < 1 := by
        push_cast
        linarith
      exact_mod_cast hreal
    have ⟨hlo, hhi⟩ := abs_lt.mp habs_int
    omega

end Papers.arxiv_2307_07773

end
