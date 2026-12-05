module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mate Soos, Randal E. Bryant, "Proof
   Generation for CDCL Solvers Using Gauss-Jordan Elimination", arXiv:2304.04292,
   https://arxiv.org/abs/2304.04292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.ParitySystem.Tseitin
public import CslibFrontier.Logics.Propositional.Tseitin
public import Papers.arxiv_2304_04292.Parity
public import Papers.arxiv_2304_04292.ShadowMatrix
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-!
# Benchmark Families: Urquhart / Tseitin Graph Formulas and Learning Parity with Noise (LPN)

This module formalizes the mathematical properties of the two benchmark families analyzed in
Section 3 of Mate Soos and Randal E. Bryant, *Proof Generation for CDCL Solvers Using Gauss-Jordan
Elimination* (`arXiv:2304.04292`, `main.tex`, Sections 3.1 and 3.2, lines 650–671 and 717–753).

## Main definitions

- `Papers.arxiv_2304_04292.urquhartParitySystem`, `urquhartFormula`: 1:1 recalls of
  `Cslib.Logic.PL.ParitySystem.tseitin` and `Cslib.Logic.PL.CNF.tseitinFormula` for undirected
  graph parity formulas.
- `Papers.arxiv_2304_04292.LPNInstance`: a Learning Parity with Noise (minimal disagreement
  parity) instance with `n` solution variables, `m` parity constraints, `m` corruption variables,
  a target solution, and a corrupted subset of constraints.
- `Papers.arxiv_2304_04292.LPNInstance.constraint`, `SatisfiesWithThreshold`,
  `SatisfiableWithThreshold`: the LPN parity constraints and at-most-`B` cardinality condition.

## Main results

- `Papers.arxiv_2304_04292.card_vertices_mem_incidence_eq_two`: every non-loop edge occurs in
  exactly two vertex parity constraints (`main.tex:656`).
- `Papers.arxiv_2304_04292.subsetParitySum_urquhart_univ`: summing all vertex constraints of an
  Urquhart/Tseitin graph cancels every edge variable and yields `0 = ∑ χ`, hence the infeasible
  constraint `0 = 1` whenever the total vertex charge is odd (`main.tex:656-658, 665-667`).
- `Papers.arxiv_2304_04292.not_satisfiable_urquhartFormula`,
  `satisfiable_urquhartFormula_iff`: direct 1:1 recalls of `CslibFrontier` Tseitin theorems.
- `Papers.arxiv_2304_04292.lpn_paritySystem_satisfiable` and
  `lpn_subsetParitySum_ne_infeasible`: the LPN parity constraints alone are always satisfiable and
  linearly independent, so Gauss–Jordan elimination alone never produces `0 = 1`
  (`main.tex:727-729`).
- `Papers.arxiv_2304_04292.lpn_target_satisfies_atMost_k` and
  `lpn_target_uncorrupted_count`: the target solution satisfies every LPN instance under the
  at-most-`k` corruption threshold, with exactly `m - k` constraints satisfied at `r_i = 0`
  (`main.tex:738-750`, also recording the minor `n - k` prose typo at `main.tex:742`).
- `Papers.arxiv_2304_04292.lpn_unsat_atMost_pred_k_of_min_distance`,
  `exists_lpn_unsat_atMost_pred_k`, `exists_lpn_sat_atMost_pred_k`: tightening the bound to
  at-most-`k - 1` generally yields unsatisfiability (guaranteed under sufficient minimum code
  distance), yet does not necessarily do so (`main.tex:750-752`).
-/

public section

namespace Papers.arxiv_2304_04292

open Finset
open Cslib (parityOn)
open Cslib.Logic.PL (Clause CNF ParityEquation ParitySystem)

/-! ### Section 3.1: Urquhart / Tseitin Graph Parity Formulas (`main.tex:650-671`) -/

section UrquhartFormulas

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- 1:1 recall of `Cslib.Logic.PL.ParitySystem.tseitin` for Urquhart / Tseitin graph parity
systems (`main.tex:652-658`). -/
noncomputable abbrev urquhartParitySystem (ends : E → Sym2 V) (χ : V → Bool) : ParitySystem E :=
  ParitySystem.tseitin ends χ

/-- 1:1 recall of `Cslib.Logic.PL.CNF.tseitinFormula` for clausal Urquhart / Tseitin formulas
(`main.tex:652-658`). -/
noncomputable abbrev urquhartFormula [DecidableEq E] (ends : E → Sym2 V) (χ : V → Bool) : CNF E :=
  CNF.tseitinFormula ends χ

/-- The vertex-indexed family of parity equations of an Urquhart / Tseitin graph. -/
def urquhartVertexEq (ends : E → Sym2 V) (χ : V → Bool) (v : V) : ParityEquation E :=
  ⟨Cslib.Multigraph.incidence ends v, χ v⟩

/-- **Odd-charge unsatisfiability of Urquhart parity systems** (`main.tex:656-658`): 1:1 recall
of `Cslib.Logic.PL.ParitySystem.not_holds_tseitin`. -/
theorem not_holds_urquhart {ends : E → Sym2 V} {χ : V → Bool}
    (h : parityOn univ χ = true) (a : E → Bool) :
    ¬ (urquhartParitySystem ends χ).Holds a :=
  ParitySystem.not_holds_tseitin h a

/-- **Odd-charge unsatisfiability of clausal Urquhart formulas** (`main.tex:656-658`): 1:1 recall
of `Cslib.Logic.PL.CNF.not_satisfiable_tseitinFormula`. -/
theorem not_satisfiable_urquhartFormula [DecidableEq E] {ends : E → Sym2 V} {χ : V → Bool}
    (h : parityOn univ χ = true) :
    ¬ (urquhartFormula ends χ).Satisfiable :=
  CNF.not_satisfiable_tseitinFormula h

/-- **Exact satisfiability characterization on connected graphs** (`main.tex:656-658`): 1:1 recall
of `Cslib.Logic.PL.CNF.satisfiable_tseitinFormula_iff`. -/
theorem satisfiable_urquhartFormula_iff [DecidableEq E] {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (Cslib.Multigraph.toSimpleGraph ends).Connected) :
    (urquhartFormula ends χ).Satisfiable ↔ parityOn univ χ = false :=
  CNF.satisfiable_tseitinFormula_iff hG

/-- **Each non-loop edge occurs in exactly two vertex constraints** (`main.tex:656`): for every
edge `e` whose endpoints are distinct (`¬ (ends e).IsDiag`), exactly two vertices `v` have
`e ∈ Cslib.Multigraph.incidence ends v`. -/
theorem card_vertices_mem_incidence_eq_two [DecidableEq E] (ends : E → Sym2 V) {e : E}
    (hnd : ¬ (ends e).IsDiag) :
    #{v : V | e ∈ Cslib.Multigraph.incidence ends v} = 2 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
    Sym2.ind (f := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
  have hne : a ≠ b := by
    intro h
    subst h
    exact hnd (by simp [hab])
  have hset : (univ.filter fun v : V => e ∈ Cslib.Multigraph.incidence ends v) = {a, b} := by
    ext v
    simp [Cslib.Multigraph.mem_incidence, hab, hne]
  rw [hset, card_pair hne]

/-- **Summing all Urquhart vertex constraints cancels every edge** (`main.tex:656-658, 665-667`):
`Σ(univ)` equals `⟨∅, parityOn univ χ⟩`, because each non-loop edge appears in `2` (even)
constraints and each self-loop appears in `0` constraints. -/
theorem subsetParitySum_urquhart_univ [DecidableEq E] (ends : E → Sym2 V) (χ : V → Bool) :
    subsetParitySum (urquhartVertexEq ends χ) (univ : Finset V) = ⟨∅, parityOn univ χ⟩ := by
  refine parityEquation_ext ?_ (by simp [urquhartVertexEq])
  ext e
  rw [mem_subsetParitySum_vars_iff]
  simp only [Finset.notMem_empty, iff_false]
  by_cases hdiag : (ends e).IsDiag
  · have hemp : {v ∈ (univ : Finset V) | e ∈ (urquhartVertexEq ends χ v).vars} = ∅ := by
      ext v
      simp [urquhartVertexEq, Cslib.Multigraph.mem_incidence, hdiag]
    rw [hemp, card_empty]
    exact Nat.not_odd_zero
  · have htwo : #{v ∈ (univ : Finset V) | e ∈ (urquhartVertexEq ends χ v).vars} = 2 :=
      card_vertices_mem_incidence_eq_two ends hdiag
    rw [htwo]
    decide

/-- When the total vertex charge is odd (`parityOn univ χ = true`), summing all vertex constraints
yields the infeasible parity constraint `0 = 1` (`main.tex:656-658, 665-667`). -/
theorem subsetParitySum_urquhart_eq_infeasible [DecidableEq E] (ends : E → Sym2 V)
    {χ : V → Bool} (hodd : parityOn univ χ = true) :
    subsetParitySum (urquhartVertexEq ends χ) (univ : Finset V) = infeasibleParity E := by
  rw [subsetParitySum_urquhart_univ, hodd]
  exact parityEquation_ext (by simp) (by simp)

/-- **Gaussian elimination on an odd-charge Urquhart formula yields `0 = 1`**
(`main.tex:665-667`): encoding the vertex equations over `Fin m` edges into an augmented matrix `M₀`
over `ZMod 2`, `Matrix.GaussJordan.reduceUpTo M₀ m` produces an infeasible row `0 = 1`. -/
theorem urquhart_gaussJordan_exists_infeasible_row [LinearOrder V] {m : ℕ}
    (ends : Fin m → Sym2 V) {χ : V → Bool} (hodd : parityOn univ χ = true) :
    let M₀ : Matrix V (Fin (m + 1)) (ZMod 2) :=
      Matrix.of fun v => rowOfParityEquation (urquhartVertexEq ends χ v)
    ∃ v : V, parityEquationOfRow (Matrix.GaussJordan.reduceUpTo M₀ m v) =
      infeasibleParity (Fin m) := by
  intro M₀
  rw [← unsat_iff_exists_infeasible_row_reduceVars M₀]
  intro σ hσ
  rw [matrixSatisfiedBy_iff] at hσ
  have hholds : (urquhartParitySystem ends χ).Holds σ := by
    rw [ParitySystem.holds_tseitin_iff]
    intro v
    have hv := (satisfiesParity_parityEquationOfRow_iff (M₀ v) σ).mpr (hσ v)
    have hrow : M₀ v = rowOfParityEquation (urquhartVertexEq ends χ v) := rfl
    rw [hrow, parityEquationOfRow_rowOfParityEquation, satisfiesParity_iff] at hv
    exact hv
  exact not_holds_urquhart hodd σ hholds

/-- Concrete triangle (`K₃`) incidence map for Urquhart non-vacuity witnesses. -/
def triangleEnds : Fin 3 → Sym2 (Fin 3)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(2, 0)

/-- Non-degenerate odd-charge `K₃` witness: all three vertex parities are `1`, so
`Σ(univ) = (0 = 1)` and the Urquhart formula is unsatisfiable. -/
theorem triangle_odd_urquhart_unsat :
    subsetParitySum (urquhartVertexEq triangleEnds (fun _ => true)) univ =
      infeasibleParity (Fin 3) ∧
    ¬ (urquhartFormula triangleEnds (fun _ => true)).Satisfiable := by
  have hodd : parityOn (univ : Finset (Fin 3)) (fun _ => true) = true := by decide
  exact ⟨subsetParitySum_urquhart_eq_infeasible triangleEnds hodd,
    not_satisfiable_urquhartFormula hodd⟩

/-- Non-degenerate even-charge `K₃` witness: assigning charge `1` to vertices `0, 1` and `0` to
vertex `2` yields a satisfiable Urquhart formula. -/
theorem triangle_even_urquhart_sat :
    (urquhartFormula triangleEnds (fun v => v != 2)).Satisfiable := by
  refine ⟨fun e => e == 0, ?_⟩
  rw [CNF.eval_tseitinFormula_eq_true_iff]
  intro v
  fin_cases v <;> decide

end UrquhartFormulas

/-! ### Section 3.2: Learning Parity with Noise (LPN) (`main.tex:717-753`) -/

section LPN

/-- A **Learning Parity with Noise (LPN)** / minimal disagreement parity instance
(`main.tex:733-752`), parameterized by `n` solution variables (`Fin n`), `m` parity constraints
and corruption variables (`Fin m`), random solution-variable subsets `coeffs`, a target solution
`target`, and a subset `corrupted` of `k = #corrupted` corrupted equations whose phases are
flipped. -/
@[ext] structure LPNInstance (n m : ℕ) where
  /-- For each constraint `i : Fin m`, the subset of solution variables occurring in `P_i`. -/
  coeffs : Fin m → Finset (Fin n)
  /-- Target Boolean solution `a₁, …, aₙ`. -/
  target : Fin n → Bool
  /-- Subset of corrupted equations (`k = #corrupted`) whose phases are flipped. -/
  corrupted : Finset (Fin m)

variable {n m : ℕ}

/-- Target phase of constraint `i`: equals `parityOn (coeffs i) target` if uncorrupted, and its
negation if `i ∈ corrupted` (`main.tex:738-746`). -/
def LPNInstance.phase (inst : LPNInstance n m) (i : Fin m) : Bool :=
  parityOn (inst.coeffs i) inst.target ^^ decide (i ∈ inst.corrupted)

/-- The `i`-th LPN parity constraint `P_i` over `Fin n ⊕ Fin m` (`Sum.inl` = solution variables
`s₁, …, sₙ`; `Sum.inr` = corruption variables `r₁, …, rₘ`) (`main.tex:733-738`). -/
def LPNInstance.constraint (inst : LPNInstance n m) (i : Fin m) :
    ParityEquation (Fin n ⊕ Fin m) :=
  ⟨(inst.coeffs i).image Sum.inl ∪ {Sum.inr i}, inst.phase i⟩

/-- Exact satisfaction criterion for the `i`-th LPN parity constraint under solution assignment `s`
and corruption assignment `r`. -/
theorem LPNInstance.satisfiesParity_constraint_iff (inst : LPNInstance n m) (i : Fin m)
    (s : Fin n → Bool) (r : Fin m → Bool) :
    satisfiesParity (inst.constraint i) (Sum.elim s r) ↔
      (parityOn (inst.coeffs i) s ^^ r i) = inst.phase i := by
  have hnotmem : Sum.inr i ∉ (inst.coeffs i).image Sum.inl := by simp
  have himg : parityOn ((inst.coeffs i).image Sum.inl) (Sum.elim s r) =
      parityOn (inst.coeffs i) s := by
    rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum,
      Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
    rfl
  have hunion : (inst.coeffs i).image Sum.inl ∪ {Sum.inr i} =
      insert (Sum.inr i) ((inst.coeffs i).image Sum.inl) := by
    ext x; simp
  rw [satisfiesParity_iff, LPNInstance.constraint]
  dsimp only
  rw [hunion, Cslib.parityOn_insert hnotmem, himg, Bool.xor_comm]
  rfl

/-- An assignment `(s, r)` satisfies the LPN instance with corruption threshold `B` when it
satisfies all `m` parity constraints and sets at most `B` corruption bits to `1`
(`main.tex:746-752`). -/
def LPNInstance.SatisfiesWithThreshold (inst : LPNInstance n m) (B : ℕ)
    (s : Fin n → Bool) (r : Fin m → Bool) : Prop :=
  (∀ i : Fin m, satisfiesParity (inst.constraint i) (Sum.elim s r)) ∧
  #{i : Fin m | r i = true} ≤ B

/-- Existence of a solution `(s, r)` with at most `B` active corruption bits. -/
def LPNInstance.SatisfiableWithThreshold (inst : LPNInstance n m) (B : ℕ) : Prop :=
  ∃ (s : Fin n → Bool) (r : Fin m → Bool), inst.SatisfiesWithThreshold B s r

/-- **Linear independence of LPN parity constraints** (`main.tex:727-729`): in any subset parity
sum `Σ(S)` of the LPN parity constraints, corruption variable `Sum.inr i` survives if and only if
`i ∈ S`. -/
theorem lpn_mem_subsetParitySum_corruption_iff (inst : LPNInstance n m) (S : Finset (Fin m))
    (i : Fin m) :
    Sum.inr i ∈ (subsetParitySum inst.constraint S).vars ↔ i ∈ S := by
  rw [mem_subsetParitySum_vars_iff]
  have hfilt : {j ∈ S | Sum.inr i ∈ (inst.constraint j).vars} =
      if i ∈ S then {i} else ∅ := by
    ext j
    simp only [LPNInstance.constraint, mem_filter, mem_union, mem_image, mem_singleton,
      Sum.inr.injEq, reduceCtorEq, and_false, exists_false, false_or]
    split_ifs with hi
    · simp only [mem_singleton]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl; exact ⟨hi, rfl⟩
    · simp only [notMem_empty, iff_false, not_and]
      intro hj hji
      exact hi (hji ▸ hj)
  rw [hfilt]
  split_ifs with hi
  · simp [hi]
  · simp [hi]

/-- **Gauss–Jordan elimination on the LPN parity constraints alone never derives `0 = 1`**
(`main.tex:727-729`): for every subset `S : Finset (Fin m)`, `Σ(S) ≠ (0 = 1)`. -/
theorem lpn_subsetParitySum_ne_infeasible (inst : LPNInstance n m) (S : Finset (Fin m)) :
    subsetParitySum inst.constraint S ≠ infeasibleParity (Fin n ⊕ Fin m) := by
  intro h
  by_cases hS : S = ∅
  · subst hS
    rw [subsetParitySum_empty] at h
    have hr := congrArg ParityEquation.rhs h
    simp only [emptyParity_rhs, infeasibleParity_rhs] at hr
    exact Bool.false_ne_true hr
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hmem : Sum.inr i ∈ (subsetParitySum inst.constraint S).vars :=
      (lpn_mem_subsetParitySum_corruption_iff inst S i).mpr hi
    rw [h, infeasibleParity_vars] at hmem
    exact Finset.notMem_empty _ hmem

/-- Every solution assignment `s` extends uniquely to a corruption assignment `r` satisfying all
`m` LPN parity constraints (confirming that the parity subsystem alone is always satisfiable). -/
theorem lpn_paritySystem_satisfiable (inst : LPNInstance n m) (s : Fin n → Bool) :
    ∃ r : Fin m → Bool, ∀ i : Fin m, satisfiesParity (inst.constraint i) (Sum.elim s r) := by
  refine ⟨fun i => parityOn (inst.coeffs i) s ^^ inst.phase i, fun i => ?_⟩
  rw [inst.satisfiesParity_constraint_iff]
  cases parityOn (inst.coeffs i) s <;> cases inst.phase i <;> decide

/-- **Hamming-weight characterization of LPN threshold satisfiability**: `(s, r)` can satisfy the
LPN formula with at most `B` active corruption bits if and only if some `s` disagrees with
`inst.phase` on at most `B` constraints. -/
theorem lpn_satisfiableWithThreshold_iff (inst : LPNInstance n m) (B : ℕ) :
    inst.SatisfiableWithThreshold B ↔
      ∃ s : Fin n → Bool, #{i : Fin m | parityOn (inst.coeffs i) s ≠ inst.phase i} ≤ B := by
  constructor
  · rintro ⟨s, r, hpar, hcard⟩
    refine ⟨s, ?_⟩
    have hset : (univ.filter fun i : Fin m => parityOn (inst.coeffs i) s ≠ inst.phase i) =
        (univ.filter fun i : Fin m => r i = true) := by
      ext i
      have hi := (inst.satisfiesParity_constraint_iff i s r).mp (hpar i)
      simp only [mem_filter, mem_univ, true_and]
      cases h1 : parityOn (inst.coeffs i) s <;> cases h2 : inst.phase i <;> cases h3 : r i <;>
        simp_all
    simpa [hset] using hcard
  · rintro ⟨s, hcard⟩
    let r : Fin m → Bool := fun i => decide (parityOn (inst.coeffs i) s ≠ inst.phase i)
    refine ⟨s, r, fun i => ?_, ?_⟩
    · rw [inst.satisfiesParity_constraint_iff]
      simp only [r]
      cases h1 : parityOn (inst.coeffs i) s <;> cases h2 : inst.phase i <;> decide
    · have hset : (univ.filter fun i : Fin m => r i = true) =
          (univ.filter fun i : Fin m => parityOn (inst.coeffs i) s ≠ inst.phase i) := by
        ext i; simp [r]
      simpa [hset] using hcard

/-- **Target solution count of uncorrupted constraints** (`main.tex:738-746`): under the target
solution `inst.target` with corruption bits `r_i = 0`, exactly `m - #inst.corrupted` of the `m`
constraints are satisfied (and `#inst.corrupted` require `r_i = 1`), clarifying the minor `n - k`
prose typo for `m - k` at `main.tex:742`. -/
theorem lpn_target_uncorrupted_count (inst : LPNInstance n m) :
    #{i : Fin m | satisfiesParity (inst.constraint i) (Sum.elim inst.target (fun _ => false))} =
      m - #inst.corrupted ∧
    #{i : Fin m | ¬ satisfiesParity (inst.constraint i) (Sum.elim inst.target (fun _ => false))} =
      #inst.corrupted := by
  have huncorr :
      (univ.filter fun i : Fin m =>
        satisfiesParity (inst.constraint i) (Sum.elim inst.target (fun _ => false))) =
      univ \ inst.corrupted := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, inst.satisfiesParity_constraint_iff,
      Bool.xor_false, LPNInstance.phase]
    by_cases hi : i ∈ inst.corrupted
    · simp only [hi, decide_true]
      cases parityOn (inst.coeffs i) inst.target <;> decide
    · simp [hi]
  have hcorr :
      (univ.filter fun i : Fin m =>
        ¬ satisfiesParity (inst.constraint i) (Sum.elim inst.target (fun _ => false))) =
      inst.corrupted := by
    ext i
    simp only [mem_filter, mem_univ, true_and, inst.satisfiesParity_constraint_iff,
      Bool.xor_false, LPNInstance.phase]
    by_cases hi : i ∈ inst.corrupted
    · simp only [hi, decide_true, iff_true]
      cases parityOn (inst.coeffs i) inst.target <;> decide
    · simp [hi]
  have h1 : #(univ \ inst.corrupted) = m - #inst.corrupted := by
    rw [card_sdiff_of_subset (subset_univ inst.corrupted), card_univ, Fintype.card_fin]
  exact ⟨by simpa [huncorr] using h1, by simp [hcorr]⟩

/-- **Standard LPN formulas are always satisfiable** (`main.tex:746-750`): setting `s = inst.target`
and `r i = decide (i ∈ inst.corrupted)` satisfies every constraint with `#inst.corrupted` active
corruption bits. -/
theorem lpn_target_satisfies_atMost_k (inst : LPNInstance n m) :
    inst.SatisfiesWithThreshold #inst.corrupted inst.target
      (fun i => decide (i ∈ inst.corrupted)) ∧
    inst.SatisfiableWithThreshold #inst.corrupted := by
  have hsat : inst.SatisfiesWithThreshold #inst.corrupted inst.target
      (fun i => decide (i ∈ inst.corrupted)) := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [inst.satisfiesParity_constraint_iff]
      simp [LPNInstance.phase]
    · simp
  exact ⟨hsat, ⟨inst.target, _, hsat⟩⟩

/-- When `k = #inst.corrupted ≥ 1`, the target solution fails the tightened `k - 1` corruption
threshold. -/
theorem lpn_target_fails_atMost_pred_k (inst : LPNInstance n m) (hk : 0 < #inst.corrupted) :
    ∀ r : Fin m → Bool, ¬ inst.SatisfiesWithThreshold (#inst.corrupted - 1) inst.target r := by
  rintro r ⟨hpar, hcard⟩
  have hreq : ∀ i : Fin m, r i = decide (i ∈ inst.corrupted) := by
    intro i
    have hi := (inst.satisfiesParity_constraint_iff i inst.target r).mp (hpar i)
    simp only [LPNInstance.phase] at hi
    cases h1 : parityOn (inst.coeffs i) inst.target <;> cases h2 : r i <;>
      cases h3 : decide (i ∈ inst.corrupted) <;> simp_all
  have hset : (univ.filter fun i : Fin m => r i = true) = inst.corrupted := by
    ext i; simp [hreq i]
  have hcard' : #inst.corrupted ≤ #inst.corrupted - 1 := by simpa [hset] using hcard
  omega

/-- **Sufficient condition for unsatisfiability under the `k - 1` bound**: if every alternative
solution `s ≠ inst.target` disagrees with `inst.target` on at least `2 * k` parity equations,
then the LPN instance with threshold `k - 1` is unsatisfiable. -/
theorem lpn_unsat_atMost_pred_k_of_min_distance (inst : LPNInstance n m)
    (hk : 0 < #inst.corrupted)
    (hdist : ∀ s : Fin n → Bool, s ≠ inst.target →
      2 * #inst.corrupted ≤
        #{i : Fin m | parityOn (inst.coeffs i) s ≠ parityOn (inst.coeffs i) inst.target}) :
    ¬ inst.SatisfiableWithThreshold (#inst.corrupted - 1) := by
  rw [lpn_satisfiableWithThreshold_iff]
  rintro ⟨s, hs⟩
  by_cases hst : s = inst.target
  · subst hst
    have hset : (univ.filter fun i : Fin m => parityOn (inst.coeffs i) inst.target ≠ inst.phase i) =
        inst.corrupted := by
      ext i
      rw [mem_filter]
      simp only [mem_univ, true_and, LPNInstance.phase]
      by_cases hi : i ∈ inst.corrupted
      · simp only [hi, decide_true, iff_true]
        cases parityOn (inst.coeffs i) inst.target <;> decide
      · simp [hi]
    have hs' : #inst.corrupted ≤ #inst.corrupted - 1 := by simpa [hset] using hs
    omega
  · have hd := hdist s hst
    have hsub :
        (univ.filter fun i : Fin m =>
          parityOn (inst.coeffs i) s ≠ parityOn (inst.coeffs i) inst.target) ⊆
        (univ.filter fun i : Fin m => parityOn (inst.coeffs i) s ≠ inst.phase i) ∪
          inst.corrupted := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases hc : i ∈ inst.corrupted
      · exact Or.inr hc
      · left
        simpa [LPNInstance.phase, hc] using hi
    have hle := le_trans (card_le_card hsub) (card_union_le _ _)
    omega

/-- Concrete non-degenerate LPN instance (`n = 2, m = 4, k = 1`) that becomes **unsatisfiable**
when the corruption bound is tightened from `k = 1` to `k - 1 = 0` (`main.tex:750-752`), and also
witnesses `m - k = 3 ≠ 1 = n - k` (`main.tex:742`). -/
def lpnUnsatExample : LPNInstance 2 4 where
  coeffs
    | 0 => {0}
    | 1 => {0}
    | 2 => {1}
    | 3 => {1}
  target := fun _ => false
  corrupted := {0}

theorem exists_lpn_unsat_atMost_pred_k :
    lpnUnsatExample.SatisfiableWithThreshold 1 ∧
    ¬ lpnUnsatExample.SatisfiableWithThreshold 0 ∧
    #{i : Fin 4 | satisfiesParity (lpnUnsatExample.constraint i)
      (Sum.elim lpnUnsatExample.target (fun _ => false))} = 3 := by
  have hk : #lpnUnsatExample.corrupted = 1 := by decide
  refine ⟨hk ▸ (lpn_target_satisfies_atMost_k lpnUnsatExample).2, ?_, ?_⟩
  · rw [lpn_satisfiableWithThreshold_iff]
    rintro ⟨s, hs⟩
    let S : Finset (Fin 4) :=
      univ.filter fun i : Fin 4 => parityOn (lpnUnsatExample.coeffs i) s ≠ lpnUnsatExample.phase i
    have h01 : (0 : Fin 4) ∈ S ∨ (1 : Fin 4) ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      simp only [lpnUnsatExample, LPNInstance.phase]
      cases h : s 0 <;> simp [Cslib.parityOn_singleton, h]
    have hpos : 0 < #S := by
      rcases h01 with h0 | h1
      · exact card_pos.mpr ⟨0, h0⟩
      · exact card_pos.mpr ⟨1, h1⟩
    have hs' : #S ≤ 0 := hs
    omega
  · have h := (lpn_target_uncorrupted_count lpnUnsatExample).1
    rw [hk] at h
    exact h

/-- Explicit refutation of the `n - k` uncorrupted-constraint slip (`main.tex:742`): in the
`n = 2, m = 4, k = 1` LPN instance `lpnUnsatExample`, the number of constraints satisfied by the
target solution with all corruption bits `r_i = 0` is `m - k = 3 ≠ 1 = n - k`. -/
theorem lpn_uncorrupted_count_ne_n_sub_k :
    ∃ (n m : ℕ) (inst : LPNInstance n m),
      #{i : Fin m | satisfiesParity (inst.constraint i) (Sum.elim inst.target (fun _ => false))} ≠
        n - #inst.corrupted := by
  refine ⟨2, 4, lpnUnsatExample, ?_⟩
  have hcount := exists_lpn_unsat_atMost_pred_k.2.2
  have hk : #lpnUnsatExample.corrupted = 1 := by decide
  rw [hcount, hk]
  omega

/-- Concrete non-degenerate LPN instance (`n = 2, m = 4, k = 1`) that remains **satisfiable** even
under the tightened `k - 1 = 0` bound (`main.tex:751-752`: *"generally (but not necessarily)
become unsatisfiable"*). -/
def lpnStillSatExample : LPNInstance 2 4 where
  coeffs
    | 0 => {0}
    | 1 => {1}
    | 2 => {1}
    | 3 => {1}
  target := fun _ => false
  corrupted := {0}

theorem exists_lpn_sat_atMost_pred_k :
    #lpnStillSatExample.corrupted = 1 ∧
    lpnStillSatExample.SatisfiableWithThreshold 0 := by
  refine ⟨by decide, ?_⟩
  rw [lpn_satisfiableWithThreshold_iff]
  refine ⟨fun j => j == 0, ?_⟩
  have hemp :
      (univ.filter fun i : Fin 4 =>
        parityOn (lpnStillSatExample.coeffs i) (fun j => j == 0) ≠ lpnStillSatExample.phase i) =
      ∅ := by
    ext i
    fin_cases i <;> decide
  simp [hemp]

end LPN

end Papers.arxiv_2304_04292
