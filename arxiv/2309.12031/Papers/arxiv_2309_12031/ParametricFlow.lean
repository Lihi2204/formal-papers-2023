module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Jäger, Philipp Warode, "Simple
   Approximation Algorithms for Minimizing the Total Weighted Completion Time of
   Precedence-Constrained Jobs", arXiv:2309.12031, https://arxiv.org/abs/2309.12031. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.MaxFlow.RelabelToFront
public import CslibFrontier.Computability.RAM.Cost
public import Papers.arxiv_2309_12031.FlowNetwork
public import Papers.arxiv_2309_12031.ParametricFlowCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametric Maximum Flow Solver (GGT89) and Integral Cleanup (Section 5 & Appendix A)

Implements the strongly polynomial smallest-breakpoint parametric maximum-flow subroutine
of Gallo, Grigoriadis, and Tarjan (1989) specialized to the precedence flow network `D_t(π)`
of `arXiv:2309.12031` (Sections 4, 5, and Appendix A):

* `IntegralInstance`: integer-valued scheduling instance on `Fin n`, with coercion
  `toSchedulingInstance : SchedulingInstance (Fin n)`.
* `ratBitLength`, `ratBitLength_le_of_ratDvdBound`, `bitLength_pow_le`: binary encoding-length
  lemmas built on `Cslib.RAM.bitLength` (`CslibFrontier.Computability.RAM.Cost`) for Lemma A.1.
* `nodeToFin`, `revCap`, `revCut_eq_forwardCutWeight`: reversed network `D_t^{rev}(λ)` on
  `Fin (n + 3)` with source `Z`, sink `A`, and monotonically increasing source capacities
  `λ * w_j`.
* `ggtNewtonLoop`, `scaledForwardNetwork`, `ggtParametricSolver`: `O(n³)` amortized parametric
  Relabel-to-Front breakpoint finder paired with integral cleanup via
  `Cslib.Algorithms.Lean.MaxFlow.relabelToFrontExact`.
* `ggtParametricSolver_spec`: proves exact breakpoint `(α_t, ρ_t)` (`α_t / ρ_t = piStar`),
  integral rate numerators `υ_i ≤ α_t` realizing an optimal `A`–`Z`-flow of value `m`,
  `≤ 22 * (n + 4) ^ 3` running time (`O(n³)`), and common-denominator/magnitude bounds for
  all intermediate rationals.
-/

public section

namespace Papers.arxiv_2309_12031

open Finset Cslib.Algorithms.Lean Cslib.Algorithms.Lean.MaxFlow Cslib.RAM Cslib.WeightedCut

/-! ### Integral scheduling instances and rational bit-length helpers -/

section IntegralAndBitLength

/-- An integer-valued scheduling instance on `n` jobs (`p_j, w_j ∈ ℕ`) with an acyclic
precedence relation `prec`. -/
structure IntegralInstance (n : ℕ) where
  /-- Integral processing time of each job. -/
  p : Fin n → ℕ
  /-- Integral weight of each job. -/
  w : Fin n → ℕ
  /-- Strict precedence relation (`prec i j` means `i → j`). -/
  prec : Fin n → Fin n → Prop
  /-- Acyclicity of `prec`. -/
  acyclic : ∀ j : Fin n, ¬Relation.TransGen prec j j

/-- Embed an `IntegralInstance n` as a real-valued `SchedulingInstance (Fin n)`. -/
@[expose] def IntegralInstance.toSchedulingInstance {n : ℕ} (I : IntegralInstance n) :
    SchedulingInstance (Fin n) where
  p j := (I.p j : ℝ)
  w j := (I.w j : ℝ)
  prec := I.prec
  p_nonneg j := Nat.cast_nonneg (I.p j)
  w_nonneg j := Nat.cast_nonneg (I.w j)
  acyclic := I.acyclic

theorem IntegralInstance.toSchedulingInstance_p {n : ℕ} (I : IntegralInstance n) (j : Fin n) :
    I.toSchedulingInstance.p j = (I.p j : ℝ) := rfl

theorem IntegralInstance.toSchedulingInstance_w {n : ℕ} (I : IntegralInstance n) (j : Fin n) :
    I.toSchedulingInstance.w j = (I.w j : ℝ) := rfl

theorem IntegralInstance.toSchedulingInstance_prec {n : ℕ} (I : IntegralInstance n) (i j : Fin n) :
    I.toSchedulingInstance.prec i j ↔ I.prec i j := Iff.rfl

/-- Total integral weight `∑ j, I.w j`. -/
@[expose] def IntegralInstance.totalWeight {n : ℕ} (I : IntegralInstance n) : ℕ :=
  ∑ j : Fin n, I.w j

theorem IntegralInstance.totalWeight_eq {n : ℕ} (I : IntegralInstance n) :
    I.totalWeight = ∑ j : Fin n, I.w j := rfl

/-- Total integral processing time `∑ j, I.p j`. -/
@[expose] def IntegralInstance.totalProc {n : ℕ} (I : IntegralInstance n) : ℕ :=
  ∑ j : Fin n, I.p j

theorem IntegralInstance.totalProc_eq {n : ℕ} (I : IntegralInstance n) :
    I.totalProc = ∑ j : Fin n, I.p j := rfl

/-- Integral weight of a subset `S ⊆ Fin n`. -/
@[expose] def IntegralInstance.subsetWeightNat {n : ℕ} (I : IntegralInstance n)
    (S : Finset (Fin n)) : ℕ :=
  ∑ j ∈ S, I.w j

theorem IntegralInstance.subsetWeight_eq_natCast {n : ℕ} (I : IntegralInstance n)
    (S : Finset (Fin n)) :
    I.toSchedulingInstance.subsetWeight S = (I.subsetWeightNat S : ℝ) := by
  rw [SchedulingInstance.subsetWeight_eq_sum]
  simp [IntegralInstance.toSchedulingInstance, IntegralInstance.subsetWeightNat]

theorem IntegralInstance.subsetWeightNat_le_totalWeight {n : ℕ} (I : IntegralInstance n)
    (S : Finset (Fin n)) :
    I.subsetWeightNat S ≤ I.totalWeight :=
  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Binary encoding length of a rational number `q` in reduced form `q.num / q.den`, measured via
`Cslib.RAM.bitLength`. -/
@[expose] def ratBitLength (q : ℚ) : ℕ :=
  bitLength q.num.natAbs + bitLength q.den

theorem bitLength_pow_le (a k : ℕ) : bitLength (a ^ k) ≤ k * bitLength a + 1 := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul, zero_add]
    have h1 : bitLength 1 = 1 := by
      rw [bitLength_eq_size (by decide)]; decide
    omega
  | succ k ih =>
    rw [pow_succ]
    have hmul := bitLength_mul_le (a ^ k) a
    have heq : (k + 1) * bitLength a + 1 = k * bitLength a + 1 + bitLength a := by ring
    omega

theorem bitLength_prod_le {α : Type*} (S : Finset α) (f : α → ℕ) :
    bitLength (∏ x ∈ S, f x) ≤ (∑ x ∈ S, bitLength (f x)) + 1 := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, zero_add]
    have h1 : bitLength 1 = 1 := by
      rw [bitLength_eq_size (by decide)]; decide
    omega
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hmul := bitLength_mul_le (f a) (∏ x ∈ s, f x)
    omega

/-- Any rational satisfying `RatDvdBound D Bnat q` (with `0 < D`) has reduced denominator dividing
`D`, numerator bounded by `Bnat * D`, and binary encoding length at most
`bitLength Bnat + 2 * bitLength D`. -/
theorem ratBitLength_le_of_ratDvdBound {D Bnat : ℕ} (hD : 0 < D) {q : ℚ}
    (hq : RatDvdBound D (Bnat : ℚ) q) :
    q.den ∣ D ∧ q.den ≤ D ∧ q.num.natAbs ≤ Bnat * D ∧
      ratBitLength q ≤ bitLength Bnat + 2 * bitLength D := by
  rcases hq with ⟨⟨z, hz⟩, hB⟩
  have hden_pos : 0 < q.den := q.den_pos
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hmul_q : (D : ℚ) * (q.num : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    have h1 := hz
    rw [hq_eq] at h1
    field_simp [hden_ne] at h1
    linarith
  have hmul_z : (D : ℤ) * q.num = z * (q.den : ℤ) := by exact_mod_cast hmul_q
  have hdvd_z : (q.den : ℤ) ∣ (D : ℤ) * q.num := ⟨z, by linarith⟩
  have hdvd_n : q.den ∣ D * q.num.natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_z
    simpa [Int.natAbs_mul] using h1
  have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
  have hdvd : q.den ∣ D := hcop.dvd_of_dvd_mul_right hdvd_n
  have hden_le : q.den ≤ D := Nat.le_of_dvd hD hdvd
  have hnum_le : q.num.natAbs ≤ Bnat * D := by
    have habs_q : |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
      conv_lhs => rw [hq_eq]
      rw [abs_div, Nat.abs_cast]
      congr 1
      have hna : ((q.num.natAbs : ℤ) : ℚ) = |(q.num : ℚ)| := by
        rw [← Int.abs_eq_natAbs, Int.cast_abs]
      rw [Int.cast_natCast] at hna
      exact hna.symm
    rw [habs_q] at hB
    have hden_qpos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hden_pos
    have h1 : (q.num.natAbs : ℚ) ≤ (Bnat : ℚ) * (q.den : ℚ) := (div_le_iff₀ hden_qpos).mp hB
    have h2 : q.num.natAbs ≤ Bnat * q.den := by exact_mod_cast h1
    exact h2.trans (Nat.mul_le_mul_left Bnat hden_le)
  have hbl_num : bitLength q.num.natAbs ≤ bitLength Bnat + bitLength D :=
    (bitLength_mono hnum_le).trans (bitLength_mul_le Bnat D)
  have hbl_den : bitLength q.den ≤ bitLength D := bitLength_mono hden_le
  refine ⟨hdvd, hden_le, hnum_le, ?_⟩
  dsimp only [ratBitLength]
  omega

end IntegralAndBitLength

/-! ### Reversed parametric network `D_t^{rev}(λ)` on `Fin (n + 3)` -/

section ReversedNetwork

/-- Canonical equivalence identifying `FlowNode (Fin n)` with `Fin (n + 3)`. -/
@[expose] def nodeToFin {n : ℕ} : FlowNode (Fin n) ≃ Fin (n + 3) where
  toFun
    | .job j => ⟨j.val, by omega⟩
    | .srcA => ⟨n, by omega⟩
    | .midB => ⟨n + 1, by omega⟩
    | .sinkZ => ⟨n + 2, by omega⟩
  invFun v :=
    if h : v.val < n then .job ⟨v.val, h⟩
    else if v.val = n then .srcA
    else if v.val = n + 1 then .midB
    else .sinkZ
  left_inv x := by
    cases x with
    | job j => simp [j.isLt]
    | srcA => simp
    | midB => simp
    | sinkZ => simp
  right_inv v := by
    by_cases h1 : v.val < n
    · ext; simp [h1]
    · by_cases h2 : v.val = n
      · ext; simp [h2]
      · by_cases h3 : v.val = n + 1
        · ext; simp [h3]
        · ext; simp [h1, h2, h3]; omega

/-- Source vertex `Z` in the reversed network `D_t^{rev}`. -/
@[expose] def srcRev (n : ℕ) : Fin (n + 3) := ⟨n + 2, by omega⟩

/-- Intermediate vertex `B` in the reversed network `D_t^{rev}`. -/
@[expose] def midRev (n : ℕ) : Fin (n + 3) := ⟨n + 1, by omega⟩

/-- Sink vertex `A` in the reversed network `D_t^{rev}`. -/
@[expose] def sinkRev (n : ℕ) : Fin (n + 3) := ⟨n, by omega⟩

/-- Job vertex `j` in `Fin (n + 3)`. -/
@[expose] def jobRev {n : ℕ} (j : Fin n) : Fin (n + 3) := ⟨j.val, by omega⟩

theorem nodeToFin_symm_srcRev (n : ℕ) : nodeToFin.symm (srcRev n) = .sinkZ :=
  Equiv.symm_apply_apply nodeToFin .sinkZ

theorem nodeToFin_symm_sinkRev (n : ℕ) : nodeToFin.symm (sinkRev n) = .srcA :=
  Equiv.symm_apply_apply nodeToFin .srcA

theorem nodeToFin_symm_jobRev {n : ℕ} (j : Fin n) : nodeToFin.symm (jobRev j) = .job j :=
  Equiv.symm_apply_apply nodeToFin (.job j)

theorem srcRev_ne_sinkRev (n : ℕ) : srcRev n ≠ sinkRev n := by
  intro h; have := congrArg Fin.val h; dsimp only [srcRev, sinkRev] at this; omega

/-- Decidable available-job set `F(U)` on `IntegralInstance n` with `[DecidableRel I.prec]`. -/
def availDec {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec] (U : Finset (Fin n)) :
    Finset (Fin n) :=
  U.filter fun j => ∀ k ∈ U, ¬I.prec k j

theorem availDec_eq_available {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) :
    availDec I U = I.toSchedulingInstance.available U := by
  ext j
  simp [availDec, SchedulingInstance.mem_available, IntegralInstance.toSchedulingInstance]

/-- Reversed parametric capacity matrix on `Fin (n + 3)` at parameter `lam = 1 / π`:
source arcs `(Z, j)` have capacity `lam * w_j` (strictly increasing in `lam`), while all other
arcs have constant capacities `m + 1`, `1`, and `m`. -/
def revCap {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) (m : ℕ) (lam : ℚ) (u v : Fin (n + 3)) : ℚ :=
  match nodeToFin.symm u, nodeToFin.symm v with
  | .sinkZ, .job j => if j ∈ U then lam * (I.w j : ℚ) else 0
  | .job b, .job a => if a ∈ U ∧ b ∈ U ∧ I.prec a b then ((m + 1 : ℕ) : ℚ) else 0
  | .job i, .midB => if i ∈ availDec I U then 1 else 0
  | .midB, .srcA => (m : ℚ)
  | _, _ => 0

theorem revCap_nonneg {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) (m : ℕ) {lam : ℚ} (hlam : 0 ≤ lam) (u v : Fin (n + 3)) :
    0 ≤ revCap I U m lam u v := by
  dsimp only [revCap]
  cases nodeToFin.symm u with
  | srcA => cases nodeToFin.symm v <;> exact le_rfl
  | midB =>
    cases nodeToFin.symm v with
    | srcA => exact Nat.cast_nonneg m
    | _ => exact le_rfl
  | sinkZ =>
    cases nodeToFin.symm v with
    | job j =>
      dsimp only
      split_ifs
      · exact mul_nonneg hlam (Nat.cast_nonneg _)
      · exact le_rfl
    | _ => exact le_rfl
  | job b =>
    cases nodeToFin.symm v with
    | midB =>
      dsimp only
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    | job a =>
      dsimp only
      split_ifs
      · exact Nat.cast_nonneg (m + 1)
      · exact le_rfl
    | _ => exact le_rfl

theorem revCap_diag {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) (m : ℕ) (lam : ℚ) (u : Fin (n + 3)) :
    revCap I U m lam u u = 0 := by
  dsimp only [revCap]
  cases h : nodeToFin.symm u with
  | job a =>
    have hirr : ¬I.prec a a := fun haa => I.acyclic a (Relation.TransGen.single haa)
    simp [hirr]
  | srcA => rfl
  | midB => rfl
  | sinkZ => rfl

theorem revCap_eq_other {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) (m : ℕ) (lam lam' : ℚ) {u v : Fin (n + 3)} (hu : u ≠ srcRev n) :
    revCap I U m lam' u v = revCap I U m lam u v := by
  have hne : nodeToFin.symm u ≠ .sinkZ := by
    intro h
    apply hu
    rw [← nodeToFin_symm_srcRev n] at h
    exact nodeToFin.symm.injective h
  dsimp only [revCap]
  cases h : nodeToFin.symm u with
  | sinkZ => exact absurd h hne
  | _ => cases nodeToFin.symm v <;> rfl

theorem revCap_mono_src {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) (m : ℕ) {lam lam' : ℚ} (hle : lam ≤ lam') (v : Fin (n + 3)) :
    revCap I U m lam (srcRev n) v ≤ revCap I U m lam' (srcRev n) v := by
  dsimp only [revCap]
  rw [nodeToFin_symm_srcRev]
  cases nodeToFin.symm v <;> dsimp only <;> try exact le_rfl
  split_ifs
  · exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  · exact le_rfl

theorem revCap_cast_eq_flowCap {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) (m : ℕ) {lam : ℚ} (_hlam : 0 < lam) (x y : FlowNode (Fin n)) :
    (revCap I U m lam (nodeToFin y) (nodeToFin x) : ℝ) =
      flowCap I.toSchedulingInstance U m (1 / (lam : ℝ)) x y := by
  dsimp only [revCap]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  cases x with
  | srcA =>
    cases y with
    | midB => rw [flowCap_srcA_midB]; norm_cast
    | srcA =>
      rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m (1 / (lam : ℝ))
        (not_isFlowArc_srcA_srcA _ _)]
      simp
    | sinkZ =>
      rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m (1 / (lam : ℝ))
        (not_isFlowArc_srcA_sinkZ _ _)]
      simp
    | job b =>
      rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m (1 / (lam : ℝ))
        (not_isFlowArc_srcA_job _ _ b)]
      simp
  | midB =>
    cases y with
    | job i =>
      dsimp only
      rw [availDec_eq_available]
      by_cases hi : i ∈ I.toSchedulingInstance.available U
      · rw [ite_eq_left hi, flowCap_midB_job I.toSchedulingInstance U m (1 / (lam : ℝ)) hi]; simp
      · rw [ite_eq_right hi, flowCap_eq_zero_of_not_arc (u := .midB) (v := .job i)
          I.toSchedulingInstance U m (1 / (lam : ℝ)) hi]
        simp
    | srcA =>
      rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m (1 / (lam : ℝ))
        (not_isFlowArc_midB_srcA _ _)]
      simp
    | midB =>
      rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m (1 / (lam : ℝ))
        (not_isFlowArc_midB_midB _ _)]
      simp
    | sinkZ =>
      rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m (1 / (lam : ℝ))
        (not_isFlowArc_midB_sinkZ _ _)]
      simp
  | job a =>
    cases y with
    | job b =>
      dsimp only
      by_cases hab : a ∈ U ∧ b ∈ U ∧ I.prec a b
      · rw [ite_eq_left hab, flowCap_job_job I.toSchedulingInstance U m (1 / (lam : ℝ))
          hab.1 hab.2.1 hab.2.2]
        push_cast; rfl
      · rw [ite_eq_right hab, flowCap_eq_zero_of_not_arc (u := .job a) (v := .job b)
          I.toSchedulingInstance U m (1 / (lam : ℝ)) hab]
        simp
    | sinkZ =>
      dsimp only
      by_cases ha : a ∈ U
      · rw [ite_eq_left ha, flowCap_job_sinkZ I.toSchedulingInstance U m (1 / (lam : ℝ)) ha]
        simp only [IntegralInstance.toSchedulingInstance, Rat.cast_mul, Rat.cast_natCast,
          one_div, div_inv_eq_mul]
        ring
      · rw [ite_eq_right ha, flowCap_eq_zero_of_not_arc (u := .job a) (v := .sinkZ)
          I.toSchedulingInstance U m (1 / (lam : ℝ)) ha]
        simp
    | srcA =>
      rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m (1 / (lam : ℝ))
        (not_isFlowArc_job_srcA _ _ a)]
      simp
    | midB =>
      rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m (1 / (lam : ℝ))
        (not_isFlowArc_job_midB _ _ a)]
      simp
  | sinkZ =>
    rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m (1 / (lam : ℝ))
      (not_isFlowArc_sinkZ _ _ y)]
    cases y <;> simp

/-- Cut-capacity duality between the reversed network `D_t^{rev}(λ)` and the forward network
`D_t(1 / λ)`: any `Z`–`A` cut `R` corresponds to the complementary `A`–`Z` cut `X = univ \ R`. -/
theorem revCut_eq_forwardCutWeight {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) (m : ℕ) {lam : ℚ} (hlam : 0 < lam) (R : Finset (Fin (n + 3))) :
    let X : Finset (FlowNode (Fin n)) := (Finset.univ \ R).map nodeToFin.symm.toEmbedding
    ((∑ u ∈ R, ∑ v ∈ Finset.univ \ R, revCap I U m lam u v : ℚ) : ℝ) =
      cutWeight (flowCap I.toSchedulingInstance U m (1 / (lam : ℝ))) X := by
  intro X
  have hX_compl : Finset.univ \ X = R.map nodeToFin.symm.toEmbedding := by
    ext y
    simp only [X, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro h
      refine ⟨nodeToFin y, ?_, Equiv.symm_apply_apply _ _⟩
      by_contra hnot
      exact h ⟨nodeToFin y, hnot, Equiv.symm_apply_apply _ _⟩
    · rintro ⟨a, haR, rfl⟩ ⟨b, hbnot, hEq⟩
      have hab : a = b := nodeToFin.symm.injective hEq.symm
      exact hbnot (hab ▸ haR)
  unfold cutWeight
  rw [hX_compl, Finset.sum_map]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Rat.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hcast := revCap_cast_eq_flowCap I U m hlam (nodeToFin.symm u) (nodeToFin.symm v)
  simpa using hcast

theorem revCap_ratDvdBound {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) {m a b D : ℕ} (hb : 0 < b) (hbD : b ∣ D) (ha : a ≤ m)
    (u v : Fin (n + 3)) :
    RatDvdBound D ((m * I.totalWeight + m + 1 : ℕ) : ℚ)
      (revCap I U m (((m - a : ℕ) : ℚ) / (b : ℚ)) u v) := by
  have hW : ∀ j : Fin n, I.w j ≤ I.totalWeight := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hlam_nn : (0 : ℚ) ≤ ((m - a : ℕ) : ℚ) / (b : ℚ) := by positivity
  have hlam_le : ((m - a : ℕ) : ℚ) / (b : ℚ) ≤ (m : ℚ) := by
    have hb1 : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
    have hma : ((m - a : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast Nat.sub_le m a
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hB_ge_m1 : ((m + 1 : ℕ) : ℚ) ≤ ((m * I.totalWeight + m + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.le_add_left (m + 1) (m * I.totalWeight)
  have hB_ge_0 : (0 : ℚ) ≤ ((m * I.totalWeight + m + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
  dsimp only [revCap]
  cases nodeToFin.symm u with
  | srcA => cases nodeToFin.symm v <;> exact ratDvdBound_zero D hB_ge_0
  | midB =>
    cases nodeToFin.symm v with
    | srcA =>
      dsimp only
      refine ⟨⟨D * m, by push_cast; ring⟩, ?_⟩
      rw [abs_of_nonneg (Nat.cast_nonneg m)]
      exact_mod_cast (show m ≤ m * I.totalWeight + m + 1 by omega)
    | _ => exact ratDvdBound_zero D hB_ge_0
  | sinkZ =>
    cases nodeToFin.symm v with
    | job j =>
      dsimp only
      split_ifs
      · rcases hbD with ⟨k, rfl⟩
        have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
        refine ⟨⟨((k * (m - a) * I.w j : ℕ) : ℤ), ?_⟩, ?_⟩
        · push_cast; field_simp [hb_ne]
        · rw [abs_of_nonneg (mul_nonneg hlam_nn (Nat.cast_nonneg _))]
          have hjW : (I.w j : ℚ) ≤ (I.totalWeight : ℚ) := by exact_mod_cast hW j
          have hmul : (((m - a : ℕ) : ℚ) / (b : ℚ)) * (I.w j : ℚ) ≤
              (m : ℚ) * (I.totalWeight : ℚ) :=
            mul_le_mul hlam_le hjW (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hle2 : (m : ℚ) * (I.totalWeight : ℚ) ≤
              ((m * I.totalWeight + m + 1 : ℕ) : ℚ) := by
            push_cast; linarith
          exact hmul.trans hle2
      · exact ratDvdBound_zero D hB_ge_0
    | _ => exact ratDvdBound_zero D hB_ge_0
  | job b =>
    cases nodeToFin.symm v with
    | midB =>
      dsimp only
      split_ifs
      · refine ⟨⟨D, by push_cast; ring⟩, ?_⟩
        rw [abs_of_nonneg zero_le_one]
        exact_mod_cast (show 1 ≤ m * I.totalWeight + m + 1 by omega)
      · exact ratDvdBound_zero D hB_ge_0
    | job a =>
      dsimp only
      split_ifs
      · refine ⟨⟨D * (m + 1), by push_cast; ring⟩, ?_⟩
        rw [abs_of_nonneg (Nat.cast_nonneg (m + 1))]
        exact hB_ge_m1
      · exact ratDvdBound_zero D hB_ge_0
    | _ => exact ratDvdBound_zero D hB_ge_0

end ReversedNetwork

/-! ### GGT89 Newton breakpoint loop and integral cleanup via `relabelToFrontExact` -/

section GGTSolver

/-- Output of the parametric max-flow solver for a single phase of Algorithm 4. -/
structure GGTResult (n : ℕ) where
  /-- Breakpoint numerator `α_t = w(S*) ∈ [1, W]`. -/
  alpha : ℕ
  /-- Breakpoint denominator `ρ_t = m - |F(U) \ S*| ∈ [1, m]`. -/
  rho : ℕ
  /-- Integral rate numerators `υ_i ≤ α_t` so that `R_i = υ_i / α_t` for `i ∈ F(U)`. -/
  upsilon : Fin n → ℕ
  /-- Complete trace of rational values computed during the parametric Relabel-to-Front run. -/
  traceRats : List ℚ

/-- Newton-method parametric Relabel-to-Front loop on `D_t^{rev}` (`GGT89`), returning
`(α_t, ρ_t, finalState)` in amortized `O(n³)` time across all `≤ m` phases combined. -/
def ggtNewtonLoop {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) (m : ℕ) :
    ℕ → ℕ → ℕ → QPRState (n + 3) → TimeM ℕ (ℕ × ℕ × QPRState (n + 3))
  | 0, a, b, st => pure (b, m - a, st)
  | fuel + 1, a, b, st => do
    let lam : ℚ := ((m - a : ℕ) : ℚ) / (b : ℚ)
    let cap := revCap I U m lam
    let st1 ← qRTFPhase cap st
    let R ← qReachableCut cap st1.f (srcRev n)
    TimeM.tick ((n + 3) * (n + 3))
    let cutVal : ℚ := ∑ u ∈ R, ∑ v ∈ Finset.univ \ R, cap u v
    if cutVal < (m : ℚ) then
      let S' : Finset (Fin n) := U.filter fun j => jobRev j ∉ R
      let a' : ℕ := (availDec I U \ S').card
      let b' : ℕ := I.subsetWeightNat S'
      let lam' : ℚ := ((m - a' : ℕ) : ℚ) / (b' : ℚ)
      let st2 ← qParamUpdate (srcRev n) (revCap I U m lam') st1
      ggtNewtonLoop I U m fuel a' b' st2
    else
      pure (b, m - a, st1)

/-- Integer-scaled forward network `D_t(α, ρ)` on `Fin (n + 3)` for integral cleanup via
`Cslib.Algorithms.Lean.MaxFlow.relabelToFrontExact`:
all capacities are scaled by `α` (`cap(A, B) = α * m`, `cap(B, i) = α`, `cap(u, v) = α * (m + 1)`,
`cap(j, Z) = ρ * w_j`). -/
@[expose] def scaledForwardNetwork {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) (m α ρ : ℕ) : Network (Fin (n + 3)) where
  cap u v :=
    match nodeToFin.symm u, nodeToFin.symm v with
    | .srcA, .midB => α * m
    | .midB, .job i => if i ∈ availDec I U then α else 0
    | .job a, .job b => if a ∈ U ∧ b ∈ U ∧ I.prec a b then α * (m + 1) else 0
    | .job j, .sinkZ => if j ∈ U then ρ * I.w j else 0
    | _, _ => 0
  s := sinkRev n
  t := srcRev n

/-- Full parametric max-flow solver for Algorithm 4 (`|F⁺(U)| > m`):
1. Runs `ggtNewtonLoop` (GGT89 parametric Relabel-to-Front on `D_t^{rev}`) in `O(n³)` time to
   find exact `(α_t, ρ_t)` with `α_t / ρ_t = piStar`.
2. Runs `Cslib.Algorithms.Lean.MaxFlow.relabelToFrontExact` on `scaledForwardNetwork I U m α_t ρ_t`
   in `≤ 8 * (n + 3)³` operations to obtain integral flow numerators `υ_i ≤ α_t`. -/
def ggtParametricSolver {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    (U : Finset (Fin n)) (m : ℕ) : TimeM ℕ (GGTResult n) := do
  TimeM.tick ((n + 3) * (n + 3))
  let b0 := I.subsetWeightNat U
  let lam0 : ℚ := (m : ℚ) / (b0 : ℚ)
  let st0 := qPRInit (srcRev n) (sinkRev n) (revCap I U m lam0)
  let (α, ρ, stFinal) ← ggtNewtonLoop I U m m 0 b0 st0
  let net := scaledForwardNetwork I U m α ρ
  let out := relabelToFrontExact net
  TimeM.tick (out.discharges + out.ops.length + out.advances)
  let υ : Fin n → ℕ := fun i => if i ∈ availDec I U then out.flow (midRev n) (jobRev i) else 0
  pure ⟨α, ρ, υ, stFinal.traceRats⟩

private theorem subsetWeightNat_pos_of_upwardClosed {n : ℕ} (I : IntegralInstance n)
    {U S : Finset (Fin n)} (hU : I.toSchedulingInstance.IsUpwardClosed U)
    (hSup : IsUpwardClosedIn I.toSchedulingInstance U S)
    {m : ℕ} (hm : 0 < m) (hFpos : m ≤ (I.toSchedulingInstance.posAvailable U).card)
    (ha : (I.toSchedulingInstance.available U \ S).card < m) :
    0 < I.subsetWeightNat S := by
  have hpos_r : 0 < I.toSchedulingInstance.subsetWeight S := by
    have hmem : S ∈ candidateCuts I.toSchedulingInstance U m :=
      mem_candidateCuts.mpr ⟨hSup, ha⟩
    have hpi_pos := piStar_pos I.toSchedulingInstance hU hm hFpos
    have hle := piStar_le_cutRatio I.toSchedulingInstance U hm hmem
    rw [cutRatio_eq] at hle
    have hden : 0 < (m : ℝ) - ((I.toSchedulingInstance.available U \ S).card : ℝ) := by
      have : ((I.toSchedulingInstance.available U \ S).card : ℝ) < (m : ℝ) := by exact_mod_cast ha
      linarith
    have hmul := (le_div_iff₀ hden).mp hle
    have hstrict : 0 < piStar I.toSchedulingInstance U m hm *
        ((m : ℝ) - ((I.toSchedulingInstance.available U \ S).card : ℝ)) :=
      mul_pos hpi_pos hden
    linarith
  rw [I.subsetWeight_eq_natCast] at hpos_r
  exact_mod_cast hpos_r

private theorem isUpwardClosedIn_mem_of_reachable {n : ℕ} {I : SchedulingInstance (Fin n)}
    {U S : Finset (Fin n)} (hU : I.IsUpwardClosed U) (hSup : IsUpwardClosedIn I U S)
    {u v : Fin n} (hu : u ∈ S) (hv : v ∈ U) (huv : I.Reachable u v) : v ∈ S := by
  have hrel := I.reachable_iff.mp huv
  clear huv
  revert hv
  induction hrel with
  | refl => intro _; exact hu
  | @tail x y hux hxy ih =>
    intro hy
    have hxU : x ∈ U :=
      SchedulingInstance.IsUpwardClosed.mem_of_reachable I hU (hSup.1 hu) (I.reachable_iff.mpr hux)
    exact hSup.2 x (ih hxU) y hy hxy

private theorem ggtNewtonLoop_spec {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {U : Finset (Fin n)} (hU : I.toSchedulingInstance.IsUpwardClosed U)
    {m : ℕ} (hm : 0 < m) (hFpos : m < (I.toSchedulingInstance.posAvailable U).card)
    (fuel : ℕ) :
    let B_cap : ℚ := ((m * I.totalWeight + m + 1 : ℕ) : ℚ)
    ∀ (a b phases D : ℕ) (st : QPRState (n + 3)) (S : Finset (Fin n)),
      IsUpwardClosedIn I.toSchedulingInstance U S →
      a = (I.toSchedulingInstance.available U \ S).card →
      b = I.subsetWeightNat S →
      a < m →
      0 < b →
      m - a ≤ fuel →
      phases ≤ a →
      0 < D →
      b ∣ D →
      D ≤ I.totalWeight ^ (phases + 1) →
      (a = 0 ∨ ∃ lamPrev : ℚ, 0 < lamPrev ∧ lamPrev < ((m - a : ℕ) : ℚ) / (b : ℚ) ∧
        ∀ T : Finset (Fin n), IsUpwardClosedIn I.toSchedulingInstance U T →
          (a : ℚ) + lamPrev * (b : ℚ) ≤
            ((I.toSchedulingInstance.available U \ T).card : ℚ) +
              lamPrev * (I.subsetWeightNat T : ℚ)) →
      QPRInv (srcRev n) (sinkRev n) (revCap I U m (((m - a : ℕ) : ℚ) / (b : ℚ)))
        phases D B_cap st →
      let out := ggtNewtonLoop I U m fuel a b st
      let α := out.ret.1
      let ρ := out.ret.2.1
      let stF := out.ret.2.2
      1 ≤ α ∧ α ≤ I.totalWeight ∧
      1 ≤ ρ ∧ ρ ≤ m ∧
      (α : ℝ) / (ρ : ℝ) = piStar I.toSchedulingInstance U m hm ∧
      st.discharges ≤ stF.discharges ∧
      st.relabels ≤ stF.relabels ∧
      st.advances ≤ stF.advances ∧
      st.nonsatPushes ≤ stF.nonsatPushes ∧
      out.time ≤
        (stF.discharges - st.discharges) +
        (n + 4) * (stF.relabels - st.relabels) +
        (stF.advances - st.advances) +
        (stF.nonsatPushes - st.nonsatPushes) +
        (m - a) * (2 * (n + 3) * (n + 3) + (n + 4)) ∧
      (∃ phF DF : ℕ, phF ≤ m ∧ 0 < DF ∧ DF ≤ I.totalWeight ^ m ∧
        QPRInv (srcRev n) (sinkRev n) (revCap I U m ((ρ : ℚ) / (α : ℚ))) phF DF B_cap stF) := by
  have hm_le_n : m ≤ n := by
    have h1 : (I.toSchedulingInstance.posAvailable U).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (I.toSchedulingInstance.posAvailable U)
    omega
  have hFpos_le : m ≤ (I.toSchedulingInstance.posAvailable U).card := hFpos.le
  intro B_cap
  have hB0 : 0 ≤ B_cap := Nat.cast_nonneg _
  induction fuel with
  | zero => intro a _ _ _ _ _ _ _ _ ha _ hfuel; omega
  | succ fuel ih =>
    intro a b phases D st S hSup ha_eq hb_eq ha_lt hb_pos hfuel hph_le hD_pos hbD hD_le hmin
      hinv
    let lam : ℚ := ((m - a : ℕ) : ℚ) / (b : ℚ)
    have hlam_pos : 0 < lam := div_pos (by exact_mod_cast Nat.sub_pos_of_lt ha_lt)
      (by exact_mod_cast hb_pos)
    have hph_le_N : phases ≤ n + 3 := by omega
    have hcapNN : ∀ u v, 0 ≤ revCap I U m lam u v := revCap_nonneg I U m hlam_pos.le
    have hcapB : ∀ u v, RatDvdBound D B_cap (revCap I U m lam u v) :=
      revCap_ratDvdBound I U hb_pos hbD ha_lt.le
    have hphase := qRTFPhase_spec hcapNN hcapB hB0 hph_le_N hinv
    dsimp only [ggtNewtonLoop]
    simp only [TimeM.time_bind, TimeM.ret_bind, TimeM.time_tick]
    set out1 := qRTFPhase (revCap I U m lam) st
    set st1 := out1.ret
    have hminCut := qRTFPhase_minCut hphase.1 hphase.2.1
    set outR := qReachableCut (revCap I U m lam) st1.f (srcRev n)
    set R := outR.ret
    have hR_time : outR.time ≤ (n + 3) * (n + 3) :=
      qReachableCut_time (revCap I U m lam) st1.f (srcRev n)
    set cutVal : ℚ := ∑ u ∈ R, ∑ v ∈ Finset.univ \ R, revCap I U m lam u v
    let X : Finset (FlowNode (Fin n)) := (Finset.univ \ R).map nodeToFin.symm.toEmbedding
    have hcut_dual : (cutVal : ℝ) =
        cutWeight (flowCap I.toSchedulingInstance U m (1 / (lam : ℝ))) X :=
      revCut_eq_forwardCutWeight I U m hlam_pos R
    have hXA : FlowNode.srcA ∈ X := by
      simp only [X, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      exact ⟨sinkRev n, hminCut.2.1, nodeToFin_symm_sinkRev n⟩
    have hXZ : FlowNode.sinkZ ∉ X := by
      simp only [X, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, not_exists, not_and]
      intro u hu hEq
      have : u = srcRev n := by
        rw [← nodeToFin_symm_srcRev n] at hEq
        exact nodeToFin.symm.injective hEq
      exact hu (this ▸ hminCut.1)
    have hcut_min_forward :
        ∀ Y : Finset (FlowNode (Fin n)), FlowNode.srcA ∈ Y → FlowNode.sinkZ ∉ Y →
          (cutVal : ℝ) ≤ cutWeight (flowCap I.toSchedulingInstance U m (1 / (lam : ℝ))) Y := by
      intro Y hYA hYZ
      let RY : Finset (Fin (n + 3)) := (Finset.univ \ Y).map nodeToFin.toEmbedding
      have hsRY : srcRev n ∈ RY := by
        simp only [RY, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply]
        exact ⟨.sinkZ, hYZ, rfl⟩
      have htRY : sinkRev n ∉ RY := by
        simp only [RY, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, not_exists, not_and]
        intro y hy hEq
        have hyeq : y = .srcA :=
          nodeToFin.injective (hEq.trans (rfl : sinkRev n = nodeToFin .srcA))
        exact hy (hyeq ▸ hYA)
      have hRY_X : (Finset.univ \ RY).map nodeToFin.symm.toEmbedding = Y := by
        ext y
        simp only [RY, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, not_exists, not_and]
        constructor
        · rintro ⟨u, hu, rfl⟩
          by_contra hnot
          exact hu (nodeToFin.symm u) hnot (Equiv.apply_symm_apply _ _)
        · intro hy
          refine ⟨nodeToFin y, fun z hz hEq => hz ((nodeToFin.injective hEq) ▸ hy),
            Equiv.symm_apply_apply _ _⟩
      have hle_q := hminCut.2.2.2.2 RY hsRY htRY
      have hle_r : (cutVal : ℝ) ≤
          ((∑ u ∈ RY, ∑ v ∈ Finset.univ \ RY, revCap I U m lam u v : ℚ) : ℝ) := by
        exact_mod_cast hle_q
      have hdualY := revCut_eq_forwardCutWeight I U m hlam_pos RY
      dsimp only at hdualY
      rw [hRY_X] at hdualY
      linarith
    by_cases hlt : cutVal < (m : ℚ)
    · simp only [hlt, ↓reduceIte]
      have hcut_lt_r : (cutVal : ℝ) < (m : ℝ) := by exact_mod_cast hlt
      have hlam_rpos : (0 : ℝ) < 1 / (lam : ℝ) := by
        have : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam_pos
        positivity
      rcases cutWeight_cases I.toSchedulingInstance U m hlam_rpos hXA hXZ with hge |
          ⟨S', hS'up, hXeq, hS'eq⟩
      · exfalso; linarith
      · have hS'_eq_filter : S' = U.filter fun j => jobRev j ∉ R := by
          ext j
          simp only [Finset.mem_filter]
          constructor
          · intro hj
            have hjU : j ∈ U := hS'up.1 hj
            have hjX : FlowNode.job j ∈ X := (hS'eq j hjU).mp hj
            simp only [X, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Equiv.toEmbedding_apply] at hjX
            rcases hjX with ⟨u, huR, hEq⟩
            have huj : u = jobRev j := by
              rw [← nodeToFin_symm_jobRev j] at hEq
              exact nodeToFin.symm.injective hEq
            exact ⟨hjU, huj ▸ huR⟩
          · rintro ⟨hjU, hjR⟩
            apply (hS'eq j hjU).mpr
            simp only [X, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Equiv.toEmbedding_apply]
            exact ⟨jobRev j, hjR, nodeToFin_symm_jobRev j⟩
        let a' : ℕ := (availDec I U \ S').card
        let b' : ℕ := I.subsetWeightNat S'
        have ha'_eq : a' = (I.toSchedulingInstance.available U \ S').card := by
          simp [a', availDec_eq_available]
        have hcut_ab' : cutVal = (a' : ℚ) + lam * (b' : ℚ) := by
          have h1 : (cutVal : ℝ) = ((a' : ℚ) + lam * (b' : ℚ) : ℚ) := by
            rw [hcut_dual, hXeq, ha'_eq, I.subsetWeight_eq_natCast S']
            push_cast
            rw [one_div, div_inv_eq_mul]
            ring
          exact_mod_cast h1
        have ha'_lt : a' < m := by
          have h1 : (a' : ℚ) + lam * (b' : ℚ) < (m : ℚ) := hcut_ab' ▸ hlt
          have h2 : 0 ≤ lam * (b' : ℚ) := mul_nonneg hlam_pos.le (Nat.cast_nonneg _)
          have h3 : (a' : ℚ) < (m : ℚ) := by linarith
          exact_mod_cast h3
        have hb'_pos : 0 < b' :=
          subsetWeightNat_pos_of_upwardClosed I hU hS'up hm hFpos_le (ha'_eq ▸ ha'_lt)
        have ha_lt_a' : a < a' := by
          rcases hmin with rfl | ⟨lamPrev, hlp_pos, hlp_lt, hlp_min⟩
          · by_contra hle0
            have ha'0 : a' = 0 := by omega
            have hFsub : I.toSchedulingInstance.available U ⊆ S' := by
              rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero, ← ha'_eq]
              exact ha'0
            have hS'_eq_U : S' = U := by
              refine Finset.Subset.antisymm hS'up.1 fun j hjU => ?_
              obtain ⟨i, hiF, hij⟩ := I.toSchedulingInstance.exists_available_reachable hjU
              exact isUpwardClosedIn_mem_of_reachable hU hS'up (hFsub hiF) hjU hij
            have hSU : S = U := by
              refine Finset.Subset.antisymm hSup.1 fun j hjU => ?_
              have hFsub0 : I.toSchedulingInstance.available U ⊆ S := by
                rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]
                exact ha_eq.symm
              obtain ⟨i, hiF, hij⟩ := I.toSchedulingInstance.exists_available_reachable hjU
              exact isUpwardClosedIn_mem_of_reachable hU hSup (hFsub0 hiF) hjU hij
            have hb'eq : b' = b := by simp [b', hb_eq, hS'_eq_U, hSU]
            have hsum_eq : (a' : ℚ) + lam * (b' : ℚ) = (m : ℚ) := by
              have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb_pos.ne'
              simp only [ha'0, hb'eq, Nat.cast_zero, zero_add, lam, Nat.sub_zero]
              field_simp [hb_ne]
            linarith
          · have h1 := hlp_min S' hS'up
            rw [← ha'_eq] at h1
            have h2 : (a' : ℚ) + lam * (b' : ℚ) < (a : ℚ) + lam * (b : ℚ) := by
              have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb_pos.ne'
              have hma : ((m - a : ℕ) : ℚ) = (m : ℚ) - (a : ℚ) := Nat.cast_sub ha_lt.le
              have heq : (a : ℚ) + lam * (b : ℚ) = (m : ℚ) := by
                dsimp only [lam]; rw [hma]; field_simp [hb_ne]; ring
              linarith
            have hb'_lt : (b' : ℚ) < (b : ℚ) := by nlinarith
            have ha_lt_q : (a : ℚ) < (a' : ℚ) := by nlinarith
            exact_mod_cast ha_lt_q
        let lam' : ℚ := ((m - a' : ℕ) : ℚ) / (b' : ℚ)
        have hlam_lt : lam < lam' := by
          have hb'_qpos : (0 : ℚ) < (b' : ℚ) := by exact_mod_cast hb'_pos
          have hma' : ((m - a' : ℕ) : ℚ) = (m : ℚ) - (a' : ℚ) := Nat.cast_sub ha'_lt.le
          dsimp only [lam']
          rw [lt_div_iff₀ hb'_qpos, hma']
          linarith
        have hlam'_pos : 0 < lam' := hlam_pos.trans hlam_lt
        let D' := D * b'
        have hD'_pos : 0 < D' := Nat.mul_pos hD_pos hb'_pos
        have hb'_le_W : b' ≤ I.totalWeight := I.subsetWeightNat_le_totalWeight S'
        have hD'_le : D' ≤ I.totalWeight ^ (phases + 1 + 1) := by
          rw [pow_succ]
          exact Nat.mul_le_mul hD_le hb'_le_W
        have hupd := qParamUpdate_inv
          (revCap_nonneg I U m hlam'_pos.le) (revCap_diag I U m lam')
          (revCap_mono_src I U m hlam_lt.le) (fun _ _ => revCap_eq_other I U m lam lam')
          (dvd_mul_right D b') le_rfl hB0
          (revCap_ratDvdBound I U hb'_pos (dvd_mul_left b' D) ha'_lt.le)
          hphase.1 hphase.2.1
        have hmin' : a' = 0 ∨ ∃ lamPrev : ℚ, 0 < lamPrev ∧ lamPrev < lam' ∧
            ∀ T : Finset (Fin n), IsUpwardClosedIn I.toSchedulingInstance U T →
              (a' : ℚ) + lamPrev * (b' : ℚ) ≤
                ((I.toSchedulingInstance.available U \ T).card : ℚ) +
                  lamPrev * (I.subsetWeightNat T : ℚ) := by
          right
          refine ⟨lam, hlam_pos, hlam_lt, fun T hTup => ?_⟩
          have hle_T := hcut_min_forward (cutOfSubset T)
            (srcA_mem_cutOfSubset T) (sinkZ_notMem_cutOfSubset T)
          rw [cutWeight_cutOfSubset I.toSchedulingInstance U T hTup m (1 / (lam : ℝ)),
            hcut_ab', I.subsetWeight_eq_natCast T] at hle_T
          have hle_T' : ((a' : ℚ) + lam * (b' : ℚ) : ℝ) ≤
              (((I.toSchedulingInstance.available U \ T).card : ℚ) +
                lam * (I.subsetWeightNat T : ℚ) : ℝ) := by
            push_cast at hle_T ⊢
            rw [one_div, div_inv_eq_mul] at hle_T
            linarith
          exact_mod_cast hle_T'
        set out2 := qParamUpdate (srcRev n) (revCap I U m lam') st1
        have hrec := ih a' b' (phases + 1) D' out2.ret S' hS'up ha'_eq rfl ha'_lt hb'_pos
          (by omega) (by omega) hD'_pos (dvd_mul_left b' D) hD'_le hmin' hupd.1
        have hS'_subst : (U.filter fun j => jobRev j ∉ R) = S' := hS'_eq_filter.symm
        simp only [hS'_subst, TimeM.time_bind, TimeM.ret_bind]
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          hphase.2.2.2.2.2.1.trans (hupd.2.2.2.2.1 ▸ hrec.2.2.2.2.2.1),
          hphase.2.2.1.trans (hupd.2.1 ▸ hrec.2.2.2.2.2.2.1),
          hphase.2.2.2.1.trans (hupd.2.2.1 ▸ hrec.2.2.2.2.2.2.2.1),
          hphase.2.2.2.2.1.trans (hupd.2.2.2.1 ▸ hrec.2.2.2.2.2.2.2.2.1), ?_,
          hrec.2.2.2.2.2.2.2.2.2.2⟩
        have ht1 : out1.time ≤ (st1.discharges - st.discharges) +
            (n + 4) * (st1.relabels - st.relabels) +
            (st1.advances - st.advances) + (st1.nonsatPushes - st.nonsatPushes) := by
          simpa [show n + 3 + 1 = n + 4 by omega] using hphase.2.2.2.2.2.2
        have ht2 : out2.time = n + 4 := by
          simpa [show n + 3 + 1 = n + 4 by omega] using hupd.2.2.2.2.2
        have ht3 := hrec.2.2.2.2.2.2.2.2.2.1
        have hd_mono1 : st.discharges ≤ st1.discharges := hphase.2.2.2.2.2.1
        have hd_mono2 := hrec.2.2.2.2.2.1
        have hr_mono1 : st.relabels ≤ st1.relabels := hphase.2.2.1
        have hr_mono2 := hrec.2.2.2.2.2.2.1
        have ha_mono1 : st.advances ≤ st1.advances := hphase.2.2.2.1
        have ha_mono2 := hrec.2.2.2.2.2.2.2.1
        have hn_mono1 : st.nonsatPushes ≤ st1.nonsatPushes := hphase.2.2.2.2.1
        have hn_mono2 := hrec.2.2.2.2.2.2.2.2.1
        have hupd_rel : out2.ret.relabels = st1.relabels := hupd.2.1
        have hupd_adv : out2.ret.advances = st1.advances := hupd.2.2.1
        have hupd_ns : out2.ret.nonsatPushes = st1.nonsatPushes := hupd.2.2.2.1
        have hupd_d : out2.ret.discharges = st1.discharges := hupd.2.2.2.2.1
        rw [hupd_rel, hupd_adv, hupd_ns, hupd_d] at ht3
        rw [hupd_d] at hd_mono2
        rw [hupd_rel] at hr_mono2
        rw [hupd_adv] at ha_mono2
        rw [hupd_ns] at hn_mono2
        have hmul_rel :
            (n + 4) * ((ggtNewtonLoop I U m fuel a' b' out2.ret).ret.2.2.relabels - st.relabels) =
            (n + 4) * (st1.relabels - st.relabels) +
              (n + 4) * ((ggtNewtonLoop I U m fuel a' b' out2.ret).ret.2.2.relabels -
                st1.relabels) := by
          rw [← Nat.mul_add]; congr 1; omega
        have hmul_ph :
            (m - a') * (2 * (n + 3) * (n + 3) + (n + 4)) +
              (2 * (n + 3) * (n + 3) + (n + 4)) ≤
            (m - a) * (2 * (n + 3) * (n + 3) + (n + 4)) := by
          have : (m - a') + 1 ≤ m - a := by omega
          calc (m - a') * (2 * (n + 3) * (n + 3) + (n + 4)) +
                  (2 * (n + 3) * (n + 3) + (n + 4))
              = (m - a' + 1) * (2 * (n + 3) * (n + 3) + (n + 4)) := by ring
            _ ≤ (m - a) * (2 * (n + 3) * (n + 3) + (n + 4)) :=
                Nat.mul_le_mul_right _ this
        have hsq2 : (n + 3) * (n + 3) + (n + 3) * (n + 3) = 2 * (n + 3) * (n + 3) := by ring
        change out1.time + (outR.time + ((n + 3) * (n + 3) +
            (out2.time + (ggtNewtonLoop I U m fuel a' b' out2.ret).time))) ≤
          ((ggtNewtonLoop I U m fuel a' b' out2.ret).ret.2.2.discharges - st.discharges) +
          (n + 4) * ((ggtNewtonLoop I U m fuel a' b' out2.ret).ret.2.2.relabels - st.relabels) +
          ((ggtNewtonLoop I U m fuel a' b' out2.ret).ret.2.2.advances - st.advances) +
          ((ggtNewtonLoop I U m fuel a' b' out2.ret).ret.2.2.nonsatPushes - st.nonsatPushes) +
          (m - a) * (2 * (n + 3) * (n + 3) + (n + 4))
        omega
    · -- `cutVal ≥ m`: exact breakpoint found!
      simp only [hlt, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      have hcut_ge_r : (m : ℝ) ≤ (cutVal : ℝ) := by exact_mod_cast not_lt.mp hlt
      have hlam_rpos : (0 : ℝ) < 1 / (lam : ℝ) := by
        have : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam_pos
        positivity
      have hmin_eq_m :
          minRealCutBetween (flowCap I.toSchedulingInstance U m (1 / (lam : ℝ))) .srcA .sinkZ =
            (m : ℝ) := by
        apply le_antisymm
        · rw [← cutWeight_singleton_srcA I.toSchedulingInstance U m (1 / (lam : ℝ))]
          exact minRealCutBetween_le_cutWeight _ (by simp) (by simp)
        · rw [le_minRealCutBetween_iff _ (fun h => by cases h)]
          intro Y hYA hYZ
          exact hcut_ge_r.trans (hcut_min_forward Y hYA hYZ)
      have hle_pi : 1 / (lam : ℝ) ≤ piStar I.toSchedulingInstance U m hm :=
        (minRealCutBetween_eq_m_iff I.toSchedulingInstance hU hm hFpos_le hlam_rpos).mp hmin_eq_m
      have hge_pi : piStar I.toSchedulingInstance U m hm ≤ 1 / (lam : ℝ) := by
        have hSmem : S ∈ candidateCuts I.toSchedulingInstance U m :=
          mem_candidateCuts.mpr ⟨hSup, ha_eq ▸ ha_lt⟩
        have h1 := piStar_le_cutRatio I.toSchedulingInstance U hm hSmem
        rw [cutRatio_eq, I.subsetWeight_eq_natCast S, ← hb_eq, ← ha_eq] at h1
        have h1_eq : (b : ℝ) / ((m : ℝ) - (a : ℝ)) = 1 / (lam : ℝ) := by
          dsimp only [lam]
          have hma : ((m - a : ℕ) : ℝ) = (m : ℝ) - (a : ℝ) := Nat.cast_sub ha_lt.le
          push_cast
          rw [hma, one_div_div]
        exact h1_eq ▸ h1
      have hpi_eq : (b : ℝ) / ((m - a : ℕ) : ℝ) = piStar I.toSchedulingInstance U m hm := by
        have heq1 : 1 / (lam : ℝ) = (b : ℝ) / ((m - a : ℕ) : ℝ) := by
          dsimp only [lam]; push_cast; rw [one_div_div]
        linarith [le_antisymm hle_pi hge_pi]
      have hD_le_m : D ≤ I.totalWeight ^ m := by
        have hW_pos : 1 ≤ I.totalWeight :=
          Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
            (hb_pos.trans_le (hb_eq ▸ I.subsetWeightNat_le_totalWeight S)))
        exact hD_le.trans (Nat.pow_le_pow_right hW_pos (by omega))
      refine ⟨hb_pos, hb_eq ▸ I.subsetWeightNat_le_totalWeight S,
        Nat.sub_pos_of_lt ha_lt, Nat.sub_le m a, hpi_eq,
        hphase.2.2.2.2.2.1, hphase.2.2.1, hphase.2.2.2.1, hphase.2.2.2.2.1, ?_,
        ⟨phases, D, by omega, hD_pos, hD_le_m, hphase.1⟩⟩
      have ht1 : out1.time ≤ (st1.discharges - st.discharges) +
          (n + 4) * (st1.relabels - st.relabels) +
          (st1.advances - st.advances) + (st1.nonsatPushes - st.nonsatPushes) := by
        simpa [show n + 3 + 1 = n + 4 by omega] using hphase.2.2.2.2.2.2
      have h1ph : 1 ≤ m - a := by omega
      have hmul1 : 2 * (n + 3) * (n + 3) + (n + 4) ≤
          (m - a) * (2 * (n + 3) * (n + 3) + (n + 4)) :=
        Nat.le_mul_of_pos_left _ h1ph
      have hsq2 : (n + 3) * (n + 3) + (n + 3) * (n + 3) = 2 * (n + 3) * (n + 3) := by ring
      omega

private theorem scaledForwardNetwork_flow_spec {n : ℕ} (I : IntegralInstance n)
    [DecidableRel I.prec] {U : Finset (Fin n)} (hU : I.toSchedulingInstance.IsUpwardClosed U)
    {m α ρ : ℕ} (hm : 0 < m) (hFpos_le : m ≤ (I.toSchedulingInstance.posAvailable U).card)
    (hα_pos : 1 ≤ α) (hρ_pos : 1 ≤ ρ)
    (hpi_eq : (α : ℝ) / (ρ : ℝ) = piStar I.toSchedulingInstance U m hm) :
    let net := scaledForwardNetwork I U m α ρ
    let outRTF := relabelToFrontExact net
    (∀ i : Fin n, (if i ∈ availDec I U then outRTF.flow (midRev n) (jobRev i) else 0) ≤ α) ∧
    (∃ x : FlowNode (Fin n) × FlowNode (Fin n) → ℝ,
      IsFieldFlow (flowCap I.toSchedulingInstance U m (piStar I.toSchedulingInstance U m hm))
        .srcA .sinkZ x ∧
      fieldNetOut x .srcA = (m : ℝ) ∧
      ∀ i ∈ I.toSchedulingInstance.available U,
        x (.midB, .job i) =
          ((if i ∈ availDec I U then outRTF.flow (midRev n) (jobRev i) else 0 : ℕ) : ℝ) /
            (α : ℝ)) ∧
    outRTF.discharges + outRTF.ops.length + outRTF.advances ≤ 8 * (n + 3) ^ 3 := by
  set net := scaledForwardNetwork I U m α ρ
  have hst_net : net.s ≠ net.t := (srcRev_ne_sinkRev n).symm
  have hrtf := relabelToFrontExact_correct (N := net) hst_net
  set outRTF := relabelToFrontExact net
  have hα_rpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα_pos
  have hρ_rpos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ_pos
  have hcap_scale : ∀ x y : FlowNode (Fin n),
      (net.cap (nodeToFin x) (nodeToFin y) : ℝ) =
        (α : ℝ) *
          flowCap I.toSchedulingInstance U m (piStar I.toSchedulingInstance U m hm) x y := by
    intro x y
    rw [← hpi_eq]
    dsimp only [net, scaledForwardNetwork]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    cases x with
    | srcA =>
      cases y with
      | midB => dsimp only; rw [flowCap_srcA_midB]; push_cast; ring
      | srcA =>
        dsimp only
        rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ))
          (not_isFlowArc_srcA_srcA _ _)]
        simp
      | sinkZ =>
        dsimp only
        rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ))
          (not_isFlowArc_srcA_sinkZ _ _)]
        simp
      | job b =>
        dsimp only
        rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ))
          (not_isFlowArc_srcA_job _ _ b)]
        simp
    | midB =>
      cases y with
      | job i =>
        dsimp only
        rw [availDec_eq_available]
        by_cases hi : i ∈ I.toSchedulingInstance.available U
        · rw [ite_eq_left hi, flowCap_midB_job I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ)) hi]
          simp
        · rw [ite_eq_right hi, flowCap_eq_zero_of_not_arc (u := .midB) (v := .job i)
            I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ)) hi]
          simp
      | srcA =>
        dsimp only
        rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ))
          (not_isFlowArc_midB_srcA _ _)]
        simp
      | midB =>
        dsimp only
        rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ))
          (not_isFlowArc_midB_midB _ _)]
        simp
      | sinkZ =>
        dsimp only
        rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ))
          (not_isFlowArc_midB_sinkZ _ _)]
        simp
    | job a =>
      cases y with
      | job b =>
        dsimp only
        by_cases hab : a ∈ U ∧ b ∈ U ∧ I.prec a b
        · rw [ite_eq_left hab, flowCap_job_job I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ))
            hab.1 hab.2.1 hab.2.2]
          push_cast; ring
        · rw [ite_eq_right hab, flowCap_eq_zero_of_not_arc (u := .job a) (v := .job b)
            I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ)) hab]
          simp
      | sinkZ =>
        dsimp only
        by_cases ha : a ∈ U
        · rw [ite_eq_left ha, flowCap_job_sinkZ I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ)) ha]
          simp only [IntegralInstance.toSchedulingInstance, Nat.cast_mul]
          field_simp [hα_rpos.ne', hρ_rpos.ne']
        · rw [ite_eq_right ha, flowCap_eq_zero_of_not_arc (u := .job a) (v := .sinkZ)
            I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ)) ha]
          simp
      | srcA =>
        dsimp only
        rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ))
          (not_isFlowArc_job_srcA _ _ a)]
        simp
      | midB =>
        dsimp only
        rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ))
          (not_isFlowArc_job_midB _ _ a)]
        simp
    | sinkZ =>
      rw [flowCap_eq_zero_of_not_arc I.toSchedulingInstance U m ((α : ℝ) / (ρ : ℝ))
        (not_isFlowArc_sinkZ _ _ y)]
      cases y <;> simp
  have hcut_scale : ∀ S : Finset (Fin (n + 3)),
      (net.cutCapacity S : ℝ) =
        (α : ℝ) * cutWeight
          (flowCap I.toSchedulingInstance U m (piStar I.toSchedulingInstance U m hm))
          (S.map nodeToFin.symm.toEmbedding) := by
    intro S
    have hcompl : Finset.univ \ (S.map nodeToFin.symm.toEmbedding) =
        (Finset.univ \ S).map nodeToFin.symm.toEmbedding := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · intro h
        refine ⟨nodeToFin y, fun hu => h ⟨nodeToFin y, hu, Equiv.symm_apply_apply _ _⟩,
          Equiv.symm_apply_apply _ _⟩
      · rintro ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
        exact hu ((nodeToFin.symm.injective hEq) ▸ hv)
    unfold Network.cutCapacity cutWeight
    rw [hcompl, Finset.sum_map, Finset.mul_sum]
    simp only [Finset.sum_map, Equiv.toEmbedding_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 := hcap_scale (nodeToFin.symm u) (nodeToFin.symm v)
    simpa using h1
  have hminCut_net : (net.cutCapacity outRTF.cut : ℝ) = (α : ℝ) * (m : ℝ) := by
    apply le_antisymm
    · have hsing : net.IsCut {net.s} := ⟨Finset.mem_singleton_self _, by simp [hst_net.symm]⟩
      have hle := hrtf.2.1.2 {net.s} hsing
      have hle_r : (net.cutCapacity outRTF.cut : ℝ) ≤ (net.cutCapacity {net.s} : ℝ) := by
        exact_mod_cast hle
      rw [hcut_scale {net.s}] at hle_r
      have hmap_sing :
          ({net.s} : Finset (Fin (n + 3))).map nodeToFin.symm.toEmbedding = {.srcA} := by
        ext y
        simp only [Finset.mem_map, Finset.mem_singleton, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨u, rfl, rfl⟩; exact nodeToFin_symm_sinkRev n
        · intro hy; exact ⟨net.s, rfl, hy ▸ nodeToFin_symm_sinkRev n⟩
      rw [hmap_sing, cutWeight_singleton_srcA] at hle_r
      exact hle_r
    · rw [hcut_scale outRTF.cut]
      have hA_in : FlowNode.srcA ∈ outRTF.cut.map nodeToFin.symm.toEmbedding := by
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        exact ⟨net.s, hrtf.2.1.1.1, nodeToFin_symm_sinkRev n⟩
      have hZ_not : FlowNode.sinkZ ∉ outRTF.cut.map nodeToFin.symm.toEmbedding := by
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, not_exists, not_and]
        intro u hu hEq
        have : u = net.t := by
          rw [← nodeToFin_symm_srcRev n] at hEq
          exact nodeToFin.symm.injective hEq
        exact hrtf.2.1.1.2 (this ▸ hu)
      have hpi_pos := piStar_pos I.toSchedulingInstance hU hm hFpos_le
      have hmin_m := (minRealCutBetween_eq_m_iff I.toSchedulingInstance hU hm hFpos_le hpi_pos).mpr
        le_rfl
      have hle_cw : (m : ℝ) ≤ cutWeight
          (flowCap I.toSchedulingInstance U m (piStar I.toSchedulingInstance U m hm))
          (outRTF.cut.map nodeToFin.symm.toEmbedding) := by
        rw [← hmin_m]
        exact minRealCutBetween_le_cutWeight _ hA_in hZ_not
      exact mul_le_mul_of_nonneg_left hle_cw hα_rpos.le
  let x : FlowNode (Fin n) × FlowNode (Fin n) → ℝ :=
    fun e => (outRTF.flow (nodeToFin e.1) (nodeToFin e.2) : ℝ) / (α : ℝ)
  have hx_feas : IsFieldFlow
      (flowCap I.toSchedulingInstance U m (piStar I.toSchedulingInstance U m hm)) .srcA .sinkZ x :=
    { nonneg := fun u v => div_nonneg (Nat.cast_nonneg _) hα_rpos.le
      le_cap := fun u v => by
        dsimp only [x]
        rw [div_le_iff₀ hα_rpos]
        have h1 : (outRTF.flow (nodeToFin u) (nodeToFin v) : ℝ) ≤
            (net.cap (nodeToFin u) (nodeToFin v) : ℝ) := by
          exact_mod_cast outRTF.flow.le_cap (nodeToFin u) (nodeToFin v)
        rw [hcap_scale u v] at h1
        linarith
      conservation := fun v hvs hvt => by
        dsimp only [x]
        rw [← Finset.sum_div, ← Finset.sum_div]
        congr 1
        rw [Equiv.sum_comp nodeToFin (fun w => (outRTF.flow w (nodeToFin v) : ℝ)),
          Equiv.sum_comp nodeToFin (fun w => (outRTF.flow (nodeToFin v) w : ℝ))]
        have hvs' : nodeToFin v ≠ net.s := fun h => hvs (nodeToFin.injective h)
        have hvt' : nodeToFin v ≠ net.t := fun h => hvt (nodeToFin.injective h)
        exact_mod_cast outRTF.flow.conserve (nodeToFin v) hvs' hvt' }
  have hx_val : fieldNetOut x .srcA = (m : ℝ) := by
    rw [fieldNetOut_eq_sub_sum]
    dsimp only [x]
    rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div,
      Equiv.sum_comp nodeToFin (fun w => (outRTF.flow (nodeToFin .srcA) w : ℝ)),
      Equiv.sum_comp nodeToFin (fun u => (outRTF.flow u (nodeToFin .srcA) : ℝ))]
    have hval_r : ((outRTF.flow.value : ℤ) : ℝ) = (α : ℝ) * (m : ℝ) := by
      rw [hrtf.2.2.1]
      exact_mod_cast hminCut_net
    have hval_eq : (∑ w : Fin (n + 3), (outRTF.flow (nodeToFin .srcA) w : ℝ)) -
        (∑ u : Fin (n + 3), (outRTF.flow u (nodeToFin .srcA) : ℝ)) =
          ((outRTF.flow.value : ℤ) : ℝ) := by
      simp only [Network.Flow.value, Network.Flow.netOut, Int.cast_sub, Int.cast_sum,
        Int.cast_natCast]
      rfl
    rw [hval_eq, hval_r, mul_div_cancel_left₀ _ hα_rpos.ne']
  have hυ_le : ∀ i : Fin n,
      (if i ∈ availDec I U then outRTF.flow (midRev n) (jobRev i) else 0) ≤ α := by
    intro i
    split_ifs with hi
    · have h1 := outRTF.flow.le_cap (midRev n) (jobRev i)
      have hcap_bi : net.cap (midRev n) (jobRev i) = α := by
        dsimp only [net, scaledForwardNetwork]
        have hb : nodeToFin.symm (midRev n) = .midB := Equiv.symm_apply_apply nodeToFin .midB
        rw [hb, nodeToFin_symm_jobRev i]
        dsimp only
        rw [ite_eq_left hi]
      omega
    · exact Nat.zero_le _
  refine ⟨hυ_le, ⟨x, hx_feas, hx_val, fun i hi => by
    have hi' : i ∈ availDec I U := by rwa [availDec_eq_available]
    simp [x, hi', midRev, jobRev, nodeToFin, outRTF]⟩, hrtf.2.2.2.2.2.2.2.2.2.2⟩

/-- Correctness, `O(n³)` running time, integral flow realization, and polynomial rational
encoding-length invariant for `ggtParametricSolver`. -/
theorem ggtParametricSolver_spec {n : ℕ} (I : IntegralInstance n) [DecidableRel I.prec]
    {U : Finset (Fin n)} (hU : I.toSchedulingInstance.IsUpwardClosed U)
    {m : ℕ} (hm : 0 < m) (hFpos : m < (I.toSchedulingInstance.posAvailable U).card) :
    let res := ggtParametricSolver I U m
    let out := res.ret
    1 ≤ out.alpha ∧ out.alpha ≤ I.totalWeight ∧
    1 ≤ out.rho ∧ out.rho ≤ m ∧
    (out.alpha : ℝ) / (out.rho : ℝ) = piStar I.toSchedulingInstance U m hm ∧
    (∀ i, out.upsilon i ≤ out.alpha) ∧
    (∃ x : FlowNode (Fin n) × FlowNode (Fin n) → ℝ,
      IsFieldFlow (flowCap I.toSchedulingInstance U m (piStar I.toSchedulingInstance U m hm))
        .srcA .sinkZ x ∧
      fieldNetOut x .srcA = (m : ℝ) ∧
      ∀ i ∈ I.toSchedulingInstance.available U,
        x (.midB, .job i) = (out.upsilon i : ℝ) / (out.alpha : ℝ)) ∧
    res.time ≤ 22 * (n + 4) ^ 3 ∧
    ∃ D : ℕ, 0 < D ∧ D ≤ I.totalWeight ^ m ∧
      ∀ q ∈ out.traceRats,
        RatDvdBound D (((n + 5 : ℕ) : ℚ) * ((m * I.totalWeight + m + 1 : ℕ) : ℚ)) q := by
  have hm_le_n : m ≤ n := by
    have h1 : (I.toSchedulingInstance.posAvailable U).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (I.toSchedulingInstance.posAvailable U)
    omega
  have hFpos_le : m ≤ (I.toSchedulingInstance.posAvailable U).card := hFpos.le
  set B_cap : ℚ := ((m * I.totalWeight + m + 1 : ℕ) : ℚ)
  have hB0 : 0 ≤ B_cap := Nat.cast_nonneg _
  have hU_up : IsUpwardClosedIn I.toSchedulingInstance U U :=
    ⟨Finset.Subset.rfl, fun _ _ _ hv _ => hv⟩
  have ha0 : 0 = (I.toSchedulingInstance.available U \ U).card := by
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (I.toSchedulingInstance.available_subset U)]
    simp
  have hb0_pos : 0 < I.subsetWeightNat U :=
    subsetWeightNat_pos_of_upwardClosed I hU hU_up hm hFpos_le (ha0 ▸ hm)
  let lam0 : ℚ := (m : ℚ) / (I.subsetWeightNat U : ℚ)
  have hlam0_pos : 0 < lam0 := div_pos (by exact_mod_cast hm) (by exact_mod_cast hb0_pos)
  have hinit_inv : QPRInv (srcRev n) (sinkRev n)
      (revCap I U m (((m - 0 : ℕ) : ℚ) / (I.subsetWeightNat U : ℚ))) 0
      (I.subsetWeightNat U) B_cap (qPRInit (srcRev n) (sinkRev n) (revCap I U m lam0)) := by
    simpa [lam0] using qPRInit_inv (srcRev_ne_sinkRev n)
      (revCap_nonneg I U m hlam0_pos.le) (revCap_diag I U m lam0) hB0
      (revCap_ratDvdBound I U hb0_pos dvd_rfl (Nat.zero_le m))
  have hNres := ggtNewtonLoop_spec I hU hm hFpos m 0 (I.subsetWeightNat U) 0 (I.subsetWeightNat U)
    (qPRInit (srcRev n) (sinkRev n) (revCap I U m lam0)) U
    hU_up ha0 rfl hm hb0_pos le_rfl le_rfl hb0_pos dvd_rfl
    (by simpa using I.subsetWeightNat_le_totalWeight U) (Or.inl rfl) hinit_inv
  set nOut := ggtNewtonLoop I U m m 0 (I.subsetWeightNat U)
    (qPRInit (srcRev n) (sinkRev n) (revCap I U m lam0))
  set α := nOut.ret.1
  set ρ := nOut.ret.2.1
  set stF := nOut.ret.2.2
  have hα_pos : 1 ≤ α := hNres.1
  have hα_le : α ≤ I.totalWeight := hNres.2.1
  have hρ_pos : 1 ≤ ρ := hNres.2.2.1
  have hρ_le : ρ ≤ m := hNres.2.2.2.1
  have hpi_eq : (α : ℝ) / (ρ : ℝ) = piStar I.toSchedulingInstance U m hm := hNres.2.2.2.2.1
  obtain ⟨phF, DF, hphF_le, hDF_pos, hDF_le, hstF_inv⟩ := hNres.2.2.2.2.2.2.2.2.2.2
  have hflow := scaledForwardNetwork_flow_spec I hU hm hFpos_le hα_pos hρ_pos hpi_eq
  have htime : (ggtParametricSolver I U m).time ≤ 22 * (n + 4) ^ 3 := by
    have hfold_nOut :
        ggtNewtonLoop I U m m 0 (I.subsetWeightNat U)
          (qPRInit (srcRev n) (sinkRev n)
            (revCap I U m ((m : ℚ) / (I.subsetWeightNat U : ℚ)))) = nOut := rfl
    dsimp only [ggtParametricSolver]
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    rw [hfold_nOut]
    change (n + 3) * (n + 3) +
      (nOut.time +
        ((relabelToFrontExact (scaledForwardNetwork I U m α ρ)).discharges +
          (relabelToFrontExact (scaledForwardNetwork I U m α ρ)).ops.length +
          (relabelToFrontExact (scaledForwardNetwork I U m α ρ)).advances)) ≤
      22 * (n + 4) ^ 3
    have hloop_t : nOut.time ≤
        (stF.discharges - (qPRInit (srcRev n) (sinkRev n) (revCap I U m lam0)).discharges) +
        (n + 4) * (stF.relabels - (qPRInit (srcRev n) (sinkRev n) (revCap I U m lam0)).relabels) +
        (stF.advances - (qPRInit (srcRev n) (sinkRev n) (revCap I U m lam0)).advances) +
        (stF.nonsatPushes - (qPRInit (srcRev n) (sinkRev n) (revCap I U m lam0)).nonsatPushes) +
        (m - 0) * (2 * (n + 3) * (n + 3) + (n + 4)) := hNres.2.2.2.2.2.2.2.2.2.1
    have hst0_z : (qPRInit (srcRev n) (sinkRev n) (revCap I U m lam0)).discharges = 0 ∧
        (qPRInit (srcRev n) (sinkRev n) (revCap I U m lam0)).relabels = 0 ∧
        (qPRInit (srcRev n) (sinkRev n) (revCap I U m lam0)).advances = 0 ∧
        (qPRInit (srcRev n) (sinkRev n) (revCap I U m lam0)).nonsatPushes = 0 :=
      ⟨rfl, rfl, rfl, rfl⟩
    have hcub := qPRInv_counters_cubic hstF_inv (show phF ≤ n + 3 by omega)
    have hrtf_t := hflow.2.2
    have h1 : (n + 3) * (n + 3) ≤ (n + 4) ^ 3 := by clear * -; nlinarith
    have h2 : (m - 0) * (2 * (n + 3) * (n + 3) + (n + 4)) ≤ 3 * (n + 4) ^ 3 := by
      have hm1 : m - 0 ≤ n + 4 := by omega
      have hinner : 2 * (n + 3) * (n + 3) + (n + 4) ≤ 3 * (n + 4) ^ 2 := by clear * -; nlinarith
      calc (m - 0) * (2 * (n + 3) * (n + 3) + (n + 4))
          ≤ (n + 4) * (3 * (n + 4) ^ 2) := Nat.mul_le_mul hm1 hinner
        _ = 3 * (n + 4) ^ 3 := by ring
    have h3 : 8 * (n + 3) ^ 3 ≤ 8 * (n + 4) ^ 3 :=
      Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 3)
    have h4 : stF.discharges + (n + 4) * stF.relabels + stF.advances + stF.nonsatPushes ≤
        9 * (n + 4) ^ 3 := by
      have hadd : n + 3 + 1 = n + 4 := by omega
      rw [hadd] at hcub
      exact hcub
    rw [hst0_z.1, hst0_z.2.1, hst0_z.2.2.1, hst0_z.2.2.2, Nat.sub_zero, Nat.sub_zero,
      Nat.sub_zero, Nat.sub_zero] at hloop_t
    omega
  dsimp only [ggtParametricSolver]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  refine ⟨hα_pos, hα_le, hρ_pos, hρ_le, hpi_eq, hflow.1, hflow.2.1, htime,
    ⟨DF, hDF_pos, hDF_le, fun q hq => by
      have h1 := hstF_inv.trace_bound q hq
      have hcast : ((n + 3 : ℕ) + 2 : ℚ) * B_cap =
          ((n + 5 : ℕ) : ℚ) * ((m * I.totalWeight + m + 1 : ℕ) : ℚ) := by
        dsimp only [B_cap]; push_cast; ring
      rw [hcast] at h1
      exact h1⟩⟩

end GGTSolver

end Papers.arxiv_2309_12031
