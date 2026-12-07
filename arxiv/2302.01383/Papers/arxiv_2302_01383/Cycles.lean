module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Limiting Sets in Digital
   Topology", arXiv:2302.01383 (v3), https://arxiv.org/abs/2302.01383v3. Original paper copyright
   (c) 2023 Laurence Boxer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01383.Preliminaries
public import Papers.arxiv_2302_01383.LimitingSets

import Mathlib.Tactic.FinCases

/-!
# Simple Closed Curves and Limiting Sets on Digital Cycles

This module formalizes Section 6 (*Simple closed curves*) of Laurence Boxer, *"Limiting Sets in
Digital Topology"*, `arXiv:2302.01383v3`, under standard Lean axioms.

Working on canonical cycle graphs `SimpleGraph.cycleGraph v` over `Fin v` and the integer line
`Combinatorics.Grid.cuAdjGraph 1 1`, we formalize the displacement bound $D(v)$, cycle rotations
`SimpleGraph.cycleRotate` and flip maps `cycleFlip` as digital isomorphisms, the classification of
digitally continuous self-maps of $C_v$ into non-surjections, rotations, and dihedral reflections,
the discrete antipodal theorem for digitally continuous maps $C_v \to \mathbb{Z}$ on even cycles,
the $(v - 2)/4$ displacement lower bound for non-surjective self-maps of even cycles, the constant
displacement formula for rotations, and the analysis of $3$-point $(m, m)$-limiting sets on $C_v$
including both the counterexample to the stated bound on $C_8$ and the sharp necessary and
sufficient condition across all cycle lengths $v \ge 4$.

## Main declarations

- **Threshold $D(v)$, rotations, and flip maps**: `cycleBoundD`, `cycleBoundD_def`,
  `le_cycleBoundD_iff_four_mul_lt`, `four_mul_cycleBoundD_lt_sub_two`, `cycleRotateIso`,
  `isDigitalIso_cycleRotate`, `cycleFlip`, `cycleFlip_def`, `cycleFlip_zero`,
  `cycleFlip_involutive`, `cycleFlipIso`, `cycleFlip_isDigitalContinuous`,
  `isDigitalIso_cycleFlip`, `cycleFlip_comp_cycleRotate`, `cycleRotate_comp_cycleFlip`,
  `isDigitalIso_cycleFlip_comp_cycleRotate`, `isDigitalIso_cycleRotate_comp_cycleFlip`,
  `exists_eq_cycleFlip_comp_cycleRotate_iff`.
- **Classification of continuous self-maps of $C_v$**: `cycleGraph_continuous_trichotomy`,
  `cycleGraph_continuous_trichotomy_flip_comp`.
- **Discrete antipodal theorem on even cycles**: `cuAdjGraph_one_one_adjOrEq_iff`,
  `exists_antipodal_cuAdjOrEq`, `exists_antipodal_abs_sub_le_one`.
- **Non-surjective displacement bound on even cycles**:
  `exists_four_mul_dist_ge_of_not_surjective`, `not_isNMap_cycleBoundD_of_not_surjective`.
- **Rotation displacement**: `dist_cycleRotate_eq`, `isNMap_cycleRotate`,
  `isNMap_cycleRotate_iff`.
- **Three-point limiting sets on cycles**: `cycleEightCounterexampleSet`,
  `cycleEightCounterexampleMap`, `cycleEightCounterexampleMap_isDigitalContinuous`,
  `cycleEightCounterexampleMap_isNMapOn`, `cycleEightCounterexampleMap_dist_six`,
  `not_isLimitingSet_cycleGraph_eight_counterexample`,
  `isLimitingSet_triple_cycleGraph_of_two_mul_add_lt`,
  `not_isLimitingSet_triple_cycleGraph_of_le`, `isLimitingSet_triple_cycleGraph_iff`,
  `isLimitingSet_triple_cycleGraph_iff_of_le_cycleBoundD`,
  `isLimitingSet_cycleGraph_nine_witness`.

## Source correspondence

- **Threshold $D(v)$, rotations $r_d$, and flip map** (`arXiv:2302.01383v3`, lines 1053–1074):
  `cycleBoundD`, `SimpleGraph.cycleRotate`, `isDigitalIso_cycleRotate`, `cycleFlip`,
  `isDigitalIso_cycleFlip`.
- **Theorem 6.1** (, lines 1075–1085): `cycleGraph_continuous_trichotomy`,
  `cycleGraph_continuous_trichotomy_flip_comp`.
- **Theorem 6.2** (, lines 1087–1094): `exists_antipodal_cuAdjOrEq`,
  `exists_antipodal_abs_sub_le_one`. Note that any function `Fin v → ℤ` (or `Fin v → Fin 1 → ℤ`)
  is automatically non-surjective because `Fin v` is finite while `ℤ` is infinite; omitting the
  redundant `¬ Function.Surjective f` hypothesis generalizes the statement to `0 < v` with `2 ∣ v`
  while keeping every hypothesis genuinely used.
- **Proposition 6.3** (, lines 1096–1130):
  `exists_four_mul_dist_ge_of_not_surjective` (`v - 2 ≤ 4 * d(x_j, f(x_j))`, exact integer form of
  $d(x_j, f(x_j)) \ge (v - 2)/4$) and `not_isNMap_cycleBoundD_of_not_surjective`.
- **Proposition 6.4** (, lines 1132–1141): `dist_cycleRotate_eq` and
  `isNMap_cycleRotate` (holding for all `v : ℕ` and `d : Fin v`).
- **Theorem 6.5** (lines 1143–1189): counterexample
  `not_isLimitingSet_cycleGraph_eight_counterexample` and sharp characterization
  `isLimitingSet_triple_cycleGraph_of_two_mul_add_lt`,
  `not_isLimitingSet_triple_cycleGraph_of_le`, `isLimitingSet_triple_cycleGraph_iff`.

## Formalization Notes

- In `arXiv:2302.01383v3`, Theorem 6.5 (lines 1143–1189) states that if $A = \{x_i, x_j, x_k\}$ is
  a $3$-point subset of $C_v$ whose pairwise unique shorter arcs $R_{ij}, R_{ik}, R_{jk}$ cover
  $C_v$ and $0 \le m \le \min\{D(v), \mathrm{length}(R_{ij})/2, \mathrm{length}(R_{ik})/2,
  \mathrm{length}(R_{jk})/2\}$, then $(C_v, \kappa)$ is $(A, m, m)$-limited. On line 1163 the proof
  applies Proposition 6.3 as if $f$ were already globally an $m$-map on $C_v$, whereas the
  assumption only bounds $f|_A$ on $A$ (and Proposition 6.3 additionally assumes $v$ is even). On
  the even cycle $C_8$ with $A = \{0, 3, 5\}$ and $m = 1$, the unique shorter arcs have lengths
  $3, 2, 3$ covering $C_8$, $D(8) = 1$, and $m = 1 \le \min\{1, 3/2, 2/2, 3/2\}$, yet the digitally
  continuous self-map $f = [1, 2, 3, 3, 4, 4, 3, 2]$ satisfies $d(a, f(a)) \le 1$ for every
  $a \in A$ while $d(6, f(6)) = d(6, 3) = 3 > 1$
  (`not_isLimitingSet_cycleGraph_eight_counterexample`). For all $v \ge 4$ and $m < \lfloor v/2
  \rfloor$ (in particular for all $m \le D(v)$), $(C_v, \kappa)$ is $(A, m, m)$-limited if and only
  if $2m + 2\max(\mathrm{length}(R_{ij}), \mathrm{length}(R_{jk}), \mathrm{length}(R_{ki})) < v$
  (`isLimitingSet_triple_cycleGraph_iff`, `isLimitingSet_triple_cycleGraph_iff_of_le_cycleBoundD`).
-/

@[expose] public section

namespace Papers.arxiv_2302_01383

open Combinatorics.Grid SimpleGraph
open scoped Fin.CommRing

/-! ### 1. Threshold $D(v)$, Cycle Rotations, and Flip Maps -/

section RotationsAndFlips

/-- Threshold $D(v)$ for a $v$-vertex digital cycle: `(v - 2) / 4 - 1` when `4` divides `v - 2`,
and `(v - 2) / 4` otherwise. For `4 ≤ v`, `cycleBoundD v` is the largest natural number `m`
satisfying `4 * m < v - 2`. -/
def cycleBoundD (v : ℕ) : ℕ :=
  if (v - 2) % 4 = 0 then (v - 2) / 4 - 1 else (v - 2) / 4

/-- Definitional unfolding of `cycleBoundD`. -/
theorem cycleBoundD_def (v : ℕ) :
    cycleBoundD v = if (v - 2) % 4 = 0 then (v - 2) / 4 - 1 else (v - 2) / 4 := rfl

/-- Value of `cycleBoundD v` when `4` divides `v - 2`. -/
theorem cycleBoundD_of_mod_eq_zero {v : ℕ} (h : (v - 2) % 4 = 0) :
    cycleBoundD v = (v - 2) / 4 - 1 := by
  rw [cycleBoundD_def, ite_eq_left_iff.mpr fun hne ↦ absurd h hne]

/-- Value of `cycleBoundD v` when `4` does not divide `v - 2`. -/
theorem cycleBoundD_of_mod_ne_zero {v : ℕ} (h : (v - 2) % 4 ≠ 0) :
    cycleBoundD v = (v - 2) / 4 := by
  rw [cycleBoundD_def, ite_eq_right_iff.mpr fun hz ↦ absurd hz h]

/-- For `4 ≤ v`, a natural number `m` satisfies `m ≤ cycleBoundD v` if and only if
`4 * m < v - 2`. -/
theorem le_cycleBoundD_iff_four_mul_lt {v m : ℕ} (hv : 4 ≤ v) :
    m ≤ cycleBoundD v ↔ 4 * m < v - 2 := by
  rw [cycleBoundD_def]; split_ifs <;> omega

/-- For `4 ≤ v`, `cycleBoundD v` satisfies the strict inequality `4 * cycleBoundD v < v - 2`. -/
theorem four_mul_cycleBoundD_lt_sub_two {v : ℕ} (hv : 4 ≤ v) :
    4 * cycleBoundD v < v - 2 :=
  (le_cycleBoundD_iff_four_mul_lt hv).mp le_rfl

/-- For `4 ≤ v`, `cycleBoundD v` is strictly less than `v / 2`. -/
theorem cycleBoundD_lt_half {v : ℕ} (hv : 4 ≤ v) :
    cycleBoundD v < v / 2 := by
  have h := four_mul_cycleBoundD_lt_sub_two hv
  omega

/-- Graph isomorphism on `SimpleGraph.cycleGraph v` induced by rotation by `d : Fin v`. -/
def cycleRotateIso (v : ℕ) (d : Fin v) : cycleGraph v ≃g cycleGraph v where
  toEquiv :=
    let _ : NeZero v := ⟨d.pos.ne'⟩
    Equiv.addRight d
  map_rel_iff' {a b} := by
    let _ : NeZero v := ⟨d.pos.ne'⟩
    change (cycleGraph v).Adj (a + d) (b + d) ↔ (cycleGraph v).Adj a b
    rw [cycleGraph_adj', cycleGraph_adj', add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

@[simp, grind =]
lemma cycleRotateIso_apply (v : ℕ) (d i : Fin v) :
    cycleRotateIso v d i = i + d := rfl

@[simp, grind =]
lemma cycleRotateIso_symm_apply (v : ℕ) (d i : Fin v) :
    (cycleRotateIso v d).symm i = i - d := by
  let _ : NeZero v := ⟨d.pos.ne'⟩
  apply (cycleRotateIso v d).injective
  simp

/-- Every rotation `SimpleGraph.cycleRotate v d` is a digital isomorphism of `cycleGraph v`. -/
theorem isDigitalIso_cycleRotate (v : ℕ) (d : Fin v) :
    (cycleGraph v).IsDigitalIso (cycleGraph v) (cycleRotate v d) :=
  (cycleRotateIso v d).isDigitalIso

/-- The flip map on `Fin v` sending vertex `i` to `-i` (with index `(v - i) mod v`). -/
def cycleFlip (v : ℕ) (i : Fin v) : Fin v := -i

/-- Definitional unfolding of `cycleFlip`. -/
theorem cycleFlip_def (v : ℕ) (i : Fin v) : cycleFlip v i = -i := rfl

@[simp, grind =]
lemma cycleFlip_apply (v : ℕ) (i : Fin v) : cycleFlip v i = -i := rfl

/-- Modular coordinate formula `(cycleFlip v i).val = (v - i.val) % v`. -/
theorem cycleFlip_val (v : ℕ) (i : Fin v) :
    (cycleFlip v i).val = (v - i.val) % v := rfl

/-- The flip map fixes vertex `0`. -/
theorem cycleFlip_zero (v : ℕ) [NeZero v] : cycleFlip v 0 = 0 := neg_zero

/-- The flip map on `Fin v` is an involution. -/
theorem cycleFlip_involutive (v : ℕ) : Function.Involutive (cycleFlip v) := neg_neg

@[simp]
theorem cycleFlip_comp_self (v : ℕ) : cycleFlip v ∘ cycleFlip v = id :=
  (cycleFlip_involutive v).comp_self

/-- Graph isomorphism on `SimpleGraph.cycleGraph v` induced by `cycleFlip v`. -/
def cycleFlipIso (v : ℕ) : cycleGraph v ≃g cycleGraph v where
  toEquiv := Equiv.neg (Fin v)
  map_rel_iff' {a b} := by
    change (cycleGraph v).Adj (-a) (-b) ↔ (cycleGraph v).Adj a b
    match v with
    | 0 => exact a.elim0
    | 1 => simp [cycleGraph_one_adj]
    | m + 2 => rw [cycleGraph_adj, cycleGraph_adj, neg_sub_neg, neg_sub_neg, or_comm]

@[simp, grind =]
lemma cycleFlipIso_apply (v : ℕ) (i : Fin v) :
    cycleFlipIso v i = cycleFlip v i := rfl

@[simp, grind =]
lemma cycleFlipIso_symm_apply (v : ℕ) (i : Fin v) :
    (cycleFlipIso v).symm i = cycleFlip v i := rfl

/-- The flip map `cycleFlip v` is a digital isomorphism of `SimpleGraph.cycleGraph v`. -/
theorem isDigitalIso_cycleFlip (v : ℕ) :
    (cycleGraph v).IsDigitalIso (cycleGraph v) (cycleFlip v) :=
  (cycleFlipIso v).isDigitalIso

/-- The flip map `cycleFlip v` is digitally continuous on `SimpleGraph.cycleGraph v`. -/
theorem cycleFlip_isDigitalContinuous (v : ℕ) :
    (cycleGraph v).IsDigitalContinuous (cycleGraph v) (cycleFlip v) :=
  (isDigitalIso_cycleFlip v).2.1

/-- Bundled `SimpleGraph.DigitalMap` for `cycleFlip v`. -/
def cycleFlipDigitalMap (v : ℕ) : DigitalMap (cycleGraph v) (cycleGraph v) :=
  (cycleFlipIso v).toDigitalMap

@[simp, grind =]
lemma cycleFlipDigitalMap_apply (v : ℕ) (i : Fin v) :
    cycleFlipDigitalMap v i = cycleFlip v i := rfl

/-- Conjugation relation `cycleFlip v ∘ cycleRotate v d = cycleRotate v (-d) ∘ cycleFlip v`. -/
theorem cycleFlip_comp_cycleRotate (v : ℕ) (d : Fin v) :
    cycleFlip v ∘ (cycleRotate v d : Fin v → Fin v) =
      (cycleRotate v (-d) : Fin v → Fin v) ∘ cycleFlip v := by
  let _ : NeZero v := ⟨d.pos.ne'⟩
  ext i
  simp only [Function.comp_apply, cycleFlip_apply, cycleRotate_apply, neg_add]

/-- Conjugation relation `cycleRotate v d ∘ cycleFlip v = cycleFlip v ∘ cycleRotate v (-d)`. -/
theorem cycleRotate_comp_cycleFlip (v : ℕ) (d : Fin v) :
    (cycleRotate v d : Fin v → Fin v) ∘ cycleFlip v =
      cycleFlip v ∘ (cycleRotate v (-d) : Fin v → Fin v) := by
  let _ : NeZero v := ⟨d.pos.ne'⟩
  ext i
  simp only [Function.comp_apply, cycleFlip_apply, cycleRotate_apply, neg_add, neg_neg]

/-- Every composition `cycleFlip v ∘ cycleRotate v d` is a digital isomorphism of `cycleGraph v`. -/
theorem isDigitalIso_cycleFlip_comp_cycleRotate (v : ℕ) (d : Fin v) :
    (cycleGraph v).IsDigitalIso (cycleGraph v) (cycleFlip v ∘ cycleRotate v d) :=
  Iso.isDigitalIso ((cycleRotateIso v d).trans (cycleFlipIso v))

/-- Every composition `cycleRotate v d ∘ cycleFlip v` is a digital isomorphism of `cycleGraph v`. -/
theorem isDigitalIso_cycleRotate_comp_cycleFlip (v : ℕ) (d : Fin v) :
    (cycleGraph v).IsDigitalIso (cycleGraph v)
      ((cycleRotate v d : Fin v → Fin v) ∘ cycleFlip v) :=
  Iso.isDigitalIso ((cycleFlipIso v).trans (cycleRotateIso v d))

/-- Being of the form `cycleFlip v ∘ cycleRotate v d` is equivalent to being of the form
`cycleRotate v d ∘ cycleFlip v`. -/
theorem exists_eq_cycleFlip_comp_cycleRotate_iff (v : ℕ) (f : Fin v → Fin v) :
    (∃ d : Fin v, f = cycleFlip v ∘ cycleRotate v d) ↔
      (∃ d : Fin v, f = (cycleRotate v d : Fin v → Fin v) ∘ cycleFlip v) := by
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨-d, hd.trans (cycleFlip_comp_cycleRotate v d)⟩,
    fun ⟨d, hd⟩ ↦ ⟨-d, hd.trans (cycleRotate_comp_cycleFlip v d)⟩⟩

end RotationsAndFlips

/-! ### 2. Classification of Digitally Continuous Self-Maps of $C_v$ -/

section CycleMapTrichotomy

private lemma fin_one_val_of_four {m : ℕ} : (1 : Fin (m + 4)).val = 1 :=
  Nat.mod_eq_of_lt (by omega : 1 < m + 4)

private lemma fin_two_ne_zero_of_four {m : ℕ} : (1 + 1 : Fin (m + 4)) ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  rw [Fin.val_add, fin_one_val_of_four, Nat.mod_eq_of_lt (by omega : 2 < m + 4),
    Fin.val_zero] at hval
  omega

/-- For `4 ≤ v`, every digitally continuous self-map `f` of `SimpleGraph.cycleGraph v` is either
non-surjective, a rotation `cycleRotate v d`, or a reflection `cycleRotate v d ∘ cycleFlip v`. -/
theorem cycleGraph_continuous_trichotomy {v : ℕ} (hv : 4 ≤ v) {f : Fin v → Fin v}
    (hf : (cycleGraph v).IsDigitalContinuous (cycleGraph v) f) :
    ¬ Function.Surjective f ∨
      (∃ d : Fin v, f = cycleRotate v d) ∨
      (∃ d : Fin v, f = (cycleRotate v d : Fin v → Fin v) ∘ cycleFlip v) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, v = m + 4 := ⟨v - 4, by omega⟩
  by_cases hsurj : Function.Surjective f
  · right
    have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
    have hstep_adj : ∀ i : Fin (m + 4), (cycleGraph (m + 4)).Adj (f i) (f (i + 1)) := by
      intro i
      have hadj : (cycleGraph (m + 4)).Adj i (i + 1) :=
        cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left i 1))
      have hne : i ≠ i + 1 := fun hEq ↦ by
        have h1 : (1 : Fin (m + 4)) = 0 := add_left_cancel (hEq.symm.trans (add_zero i).symm)
        have hval := congrArg Fin.val h1
        rw [fin_one_val_of_four, Fin.val_zero] at hval
        omega
      exact (adjOrEq_iff.mp (hf.adjOrEq hadj)).resolve_right fun hfeq ↦ hne (hinj hfeq)
    have hstep_cases : ∀ i : Fin (m + 4), f (i + 1) = f i + 1 ∨ f (i + 1) = f i - 1 := by
      intro i
      rcases cycleGraph_adj.mp (hstep_adj i) with h1 | h2
      · right; linear_combination -h1
      · left; linear_combination h2
    have hno_flip : ∀ i : Fin (m + 4), f (i + 1 + 1) ≠ f i := by
      intro i hEq
      have hi := hinj hEq
      exact fin_two_ne_zero_of_four (add_left_cancel ((add_assoc i 1 1).symm.trans
        (hi.trans (add_zero i).symm)))
    rcases hstep_cases 0 with hpos0 | hneg0
    · left
      have hall_pos : ∀ k : ℕ,
          f ((k : Fin (m + 4)) + 1) = f (k : Fin (m + 4)) + 1 := by
        intro k
        induction k with
        | zero => simpa using hpos0
        | succ k ih =>
          have hk : ((k + 1 : ℕ) : Fin (m + 4)) = (k : Fin (m + 4)) + 1 := by push_cast; rfl
          rw [hk]
          rcases hstep_cases ((k : Fin (m + 4)) + 1) with h1 | h2
          · exact h1
          · exfalso
            apply hno_flip (k : Fin (m + 4))
            rw [h2, ih, add_sub_cancel_right]
      have hform : ∀ k : ℕ, f (k : Fin (m + 4)) = (k : Fin (m + 4)) + f 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hk : ((k + 1 : ℕ) : Fin (m + 4)) = (k : Fin (m + 4)) + 1 := by push_cast; rfl
          rw [hk, hall_pos k, ih]
          ring
      refine ⟨f 0, funext fun i ↦ ?_⟩
      simpa only [Fin.cast_val_eq_self, cycleRotate_apply] using hform i.val
    · right
      have hall_neg : ∀ k : ℕ,
          f ((k : Fin (m + 4)) + 1) = f (k : Fin (m + 4)) - 1 := by
        intro k
        induction k with
        | zero => simpa using hneg0
        | succ k ih =>
          have hk : ((k + 1 : ℕ) : Fin (m + 4)) = (k : Fin (m + 4)) + 1 := by push_cast; rfl
          rw [hk]
          rcases hstep_cases ((k : Fin (m + 4)) + 1) with h1 | h2
          · exfalso
            apply hno_flip (k : Fin (m + 4))
            rw [h1, ih, sub_add_cancel]
          · exact h2
      have hform : ∀ k : ℕ, f (k : Fin (m + 4)) = -(k : Fin (m + 4)) + f 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hk : ((k + 1 : ℕ) : Fin (m + 4)) = (k : Fin (m + 4)) + 1 := by push_cast; rfl
          rw [hk, hall_neg k, ih]
          ring
      refine ⟨f 0, funext fun i ↦ ?_⟩
      simpa only [Fin.cast_val_eq_self, Function.comp_apply, cycleFlip_apply,
        cycleRotate_apply] using hform i.val
  · exact Or.inl hsurj

/-- Variant of `cycleGraph_continuous_trichotomy` writing the orientation-reversing branch in the
equivalent order `cycleFlip v ∘ cycleRotate v d`. -/
theorem cycleGraph_continuous_trichotomy_flip_comp {v : ℕ} (hv : 4 ≤ v) {f : Fin v → Fin v}
    (hf : (cycleGraph v).IsDigitalContinuous (cycleGraph v) f) :
    ¬ Function.Surjective f ∨
      (∃ d : Fin v, f = cycleRotate v d) ∨
      (∃ d : Fin v, f = cycleFlip v ∘ cycleRotate v d) := by
  rw [exists_eq_cycleFlip_comp_cycleRotate_iff]
  exact cycleGraph_continuous_trichotomy hv hf

end CycleMapTrichotomy

/-! ### 3. Discrete Antipodal Theorem on Even Cycles -/

section Antipodes

/-- Reflexive $c_1$-adjacency on `Fin 1 → ℤ` is equivalent to unit-bounded coordinate difference
`|x 0 - y 0| ≤ 1`. -/
theorem cuAdjGraph_one_one_adjOrEq_iff {x y : Fin 1 → ℤ} :
    (cuAdjGraph 1 1).AdjOrEq x y ↔ |x 0 - y 0| ≤ 1 := by
  refine ⟨fun h ↦ by simpa only [coordProj_apply] using abs_coordProj_sub_le_of_cuAdjOrEq 0 h,
    fun hle ↦ ?_⟩
  by_cases hEq : x 0 = y 0
  · exact adjOrEq_iff.mpr (Or.inr (funext fun j ↦ by rw [Fin.eq_zero j]; exact hEq))
  · refine adjOrEq_iff.mpr (Or.inl ?_)
    rw [cuAdjGraph_one_eq_intLatticeGraph, intLatticeGraph_adj, Fin.sum_univ_one]
    have hpos : 0 < |x 0 - y 0| := abs_pos.mpr (sub_ne_zero.mpr hEq)
    omega

private lemma exists_abs_le_one_of_step_le_two {g : ℕ → ℤ} {k : ℕ}
    (hstep : ∀ t < k, |g (t + 1) - g t| ≤ 2) (hopp : g k = -g 0) :
    ∃ t ≤ k, |g t| ≤ 1 := by
  by_contra! hall
  have htwo : ∀ t ≤ k, g t ≤ -2 ∨ 2 ≤ g t := by
    intro t ht
    have hgt := hall t ht
    rcases le_total 0 (g t) with h0 | h0
    · right; rw [abs_of_nonneg h0] at hgt; omega
    · left; rw [abs_of_nonpos h0] at hgt; omega
  rcases htwo 0 (Nat.zero_le k) with hneg0 | hpos0
  · have hall_neg : ∀ t ≤ k, g t ≤ -2 := by
      intro t
      induction t with
      | zero => intro _; exact hneg0
      | succ t ih =>
        intro ht1
        have iht := ih (by omega)
        have hst := abs_le.mp (hstep t (by omega))
        rcases htwo (t + 1) ht1 with h1 | h2
        · exact h1
        · omega
    have hgk := hall_neg k le_rfl
    omega
  · have hall_pos : ∀ t ≤ k, 2 ≤ g t := by
      intro t
      induction t with
      | zero => intro _; exact hpos0
      | succ t ih =>
        intro ht1
        have iht := ih (by omega)
        have hst := abs_le.mp (hstep t (by omega))
        rcases htwo (t + 1) ht1 with h1 | h2
        · omega
        · exact h2
    have hgk := hall_pos k le_rfl
    omega

private lemma val_nsmul_one_mod {v : ℕ} [NeZero v] :
    ∀ t : ℕ, (t • (1 : Fin v)).val = t % v
  | 0 => by rw [zero_nsmul, Fin.val_zero, Nat.zero_mod]
  | t + 1 => by
      rw [add_nsmul, one_nsmul, Fin.val_add, val_nsmul_one_mod t, Fin.val_one', ← Nat.add_mod]

private lemma cycleGraph_adjOrEq_succ :
    ∀ {v : ℕ} [NeZero v] (x : Fin v), (cycleGraph v).AdjOrEq x (x + 1)
  | 0, _, x => x.elim0
  | 1, _, _ => adjOrEq_iff.mpr (Or.inr (Subsingleton.elim _ _))
  | _ + 2, _, x =>
      adjOrEq_iff.mpr (Or.inl (cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left x 1))))

/-- Discrete antipodal theorem on even digital cycles: for `0 < v` with `2 ∣ v`, every digitally
continuous map `f : Fin v → Fin 1 → ℤ` from `cycleGraph v` to `cuAdjGraph 1 1` sends some pair of
antipodal vertices `u` and `u + v / 2` to reflexively $c_1$-adjacent points. -/
theorem exists_antipodal_cuAdjOrEq {v : ℕ} (hv : 0 < v) (heven : 2 ∣ v)
    {f : Fin v → Fin 1 → ℤ} (hf : (cycleGraph v).IsDigitalContinuous (cuAdjGraph 1 1) f) :
    ∃ u : Fin v,
      (cuAdjGraph 1 1).AdjOrEq (f u) (f (u + ⟨v / 2, Nat.div_lt_self hv (by decide)⟩)) := by
  let _ : NeZero v := ⟨hv.ne'⟩
  let k : ℕ := v / 2
  let half : Fin v := ⟨k, Nat.div_lt_self hv (by decide)⟩
  have h2k : 2 * k = v := Nat.mul_div_cancel' heven
  have hhalf_add : half + half = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_zero]
    change (k + k) % v = 0
    rw [show k + k = v by omega, Nat.mod_self]
  have hk_nsmul : k • (1 : Fin v) = half := by
    apply Fin.ext
    rw [val_nsmul_one_mod]
    exact Nat.mod_eq_of_lt half.isLt
  have hunit : ∀ x : Fin v, |f (x + 1) 0 - f x 0| ≤ 1 := by
    intro x
    rw [abs_sub_comm]
    exact cuAdjGraph_one_one_adjOrEq_iff.mp
      ((isDigitalContinuous_iff_adjOrEq_of_adjOrEq.mp hf) (cycleGraph_adjOrEq_succ x))
  let g : ℕ → ℤ := fun t ↦ f (t • (1 : Fin v)) 0 - f (t • (1 : Fin v) + half) 0
  have hg_opp : g k = -g 0 := by
    dsimp only [g]
    rw [hk_nsmul, hhalf_add, zero_nsmul, zero_add]
    ring
  have hg_step : ∀ t < k, |g (t + 1) - g t| ≤ 2 := by
    intro t _
    dsimp only [g]
    rw [add_nsmul, one_nsmul]
    have h1 := abs_le.mp (hunit (t • (1 : Fin v)))
    have h2 := abs_le.mp (hunit (t • (1 : Fin v) + half))
    have hshift : t • (1 : Fin v) + 1 + half = t • (1 : Fin v) + half + 1 := by abel
    rw [hshift]
    exact abs_le.mpr ⟨by omega, by omega⟩
  obtain ⟨t, _, ht⟩ := exists_abs_le_one_of_step_le_two hg_step hg_opp
  exact ⟨t • (1 : Fin v), cuAdjGraph_one_one_adjOrEq_iff.mpr ht⟩

/-- Scalar integer formulation of `exists_antipodal_cuAdjOrEq` for maps `f : Fin v → ℤ` satisfying
`|f x - f y| ≤ 1` on adjacent cycle vertices. -/
theorem exists_antipodal_abs_sub_le_one {v : ℕ} (hv : 0 < v) (heven : 2 ∣ v)
    {f : Fin v → ℤ} (hf : ∀ ⦃x y : Fin v⦄, (cycleGraph v).Adj x y → |f x - f y| ≤ 1) :
    ∃ u : Fin v, |f u - f (u + ⟨v / 2, Nat.div_lt_self hv (by decide)⟩)| ≤ 1 := by
  have hcont : (cycleGraph v).IsDigitalContinuous (cuAdjGraph 1 1) (fun x _ ↦ f x) :=
    isDigitalContinuous_iff_adjOrEq.mpr fun _ _ hadj ↦
      cuAdjGraph_one_one_adjOrEq_iff.mpr (hf hadj)
  obtain ⟨u, hu⟩ := exists_antipodal_cuAdjOrEq hv heven hcont
  exact ⟨u, cuAdjGraph_one_one_adjOrEq_iff.mp hu⟩

end Antipodes

/-! ### 4. Displacement Lower Bound for Non-Surjective Maps on Even Cycles -/

section NonSurjectiveBound

private lemma sub_one_val_lt_of_ne {m : ℕ} {z w : Fin (m + 4)} (hzw : z ≠ w) :
    (z - w - 1).val < m + 3 := by
  by_contra hge
  have hval : (z - w - 1).val = m + 3 := by have := (z - w - 1).isLt; omega
  have hzero : (z - w - 1) + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, hval, fin_one_val_of_four, Fin.val_zero]
    have hsum : m + 3 + 1 = m + 4 := by omega
    rw [hsum, Nat.mod_self]
  rw [sub_add_cancel] at hzero
  exact hzw (sub_eq_zero.mp hzero)

/-- For `4 ≤ v` with `2 ∣ v`, if `f : Fin v → Fin v` is digitally continuous on `cycleGraph v` and
not surjective, then there exists a vertex `j : Fin v` satisfying
`v - 2 ≤ 4 * (cycleGraph v).dist j (f j)` (i.e. $d(x_j, f(x_j)) \ge (v - 2)/4$). -/
theorem exists_four_mul_dist_ge_of_not_surjective {v : ℕ} (hv : 4 ≤ v) (heven : 2 ∣ v)
    {f : Fin v → Fin v} (hf : (cycleGraph v).IsDigitalContinuous (cycleGraph v) f)
    (hnsurj : ¬ Function.Surjective f) :
    ∃ j : Fin v, v - 2 ≤ 4 * (cycleGraph v).dist j (f j) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, v = m + 4 := ⟨v - 4, by omega⟩
  have hnot_all : ∃ w : Fin (m + 4), ∀ x : Fin (m + 4), f x ≠ w := by
    unfold Function.Surjective at hnsurj
    push Not at hnsurj
    exact hnsurj
  obtain ⟨w, hw⟩ := hnot_all
  let θ : Fin (m + 4) → ℤ := fun z ↦ ((z - w - 1).val : ℤ)
  have hθ_step : ∀ ⦃x y : Fin (m + 4)⦄, (cycleGraph (m + 4)).Adj x y →
      |θ (f x) - θ (f y)| ≤ 1 := by
    intro x y hadj
    rcases adjOrEq_iff.mp (hf.adjOrEq hadj) with hadjf | hEq
    · rcases cycleGraph_adj.mp hadjf with h1 | h2
      · have hlt := sub_one_val_lt_of_ne (hw y)
        have hrel : f x - w - 1 = (f y - w - 1) + 1 := by linear_combination h1
        have hval : (f x - w - 1).val = (f y - w - 1).val + 1 := by
          rw [hrel, Fin.val_add, fin_one_val_of_four, Nat.mod_eq_of_lt (by omega)]
        dsimp only [θ]
        rw [hval, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
        simp
      · have hlt := sub_one_val_lt_of_ne (hw x)
        have hrel : f y - w - 1 = (f x - w - 1) + 1 := by linear_combination h2
        have hval : (f y - w - 1).val = (f x - w - 1).val + 1 := by
          rw [hrel, Fin.val_add, fin_one_val_of_four, Nat.mod_eq_of_lt (by omega)]
        dsimp only [θ]
        rw [hval, Nat.cast_add, Nat.cast_one, sub_add_cancel_left]
        simp
    · simp [θ, hEq]
  obtain ⟨u, hu⟩ := exists_antipodal_abs_sub_le_one (by omega : 0 < m + 4) heven hθ_step
  let half : Fin (m + 4) := ⟨(m + 4) / 2, Nat.div_lt_self (by omega) (by decide)⟩
  have hdist_fu : (cycleGraph (m + 4)).dist (f u) (f (u + half)) ≤ 1 := by
    dsimp only [θ] at hu
    have habs := abs_le.mp hu
    set p := (f u - w - 1).val
    set q := (f (u + half) - w - 1).val
    have hcases : p = q ∨ p = q + 1 ∨ q = p + 1 := by omega
    rcases hcases with hpq | hpq1 | hqp1
    · have hEq_sub : f u - w - 1 = f (u + half) - w - 1 := Fin.ext hpq
      have hEq : f u = f (u + half) := by linear_combination hEq_sub
      simp [hEq]
    · have hsub1 : (f u - w - 1) - (f (u + half) - w - 1) = 1 := by
        apply Fin.ext
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega)), fin_one_val_of_four]; omega
      have hadj_f : (cycleGraph (m + 4)).Adj (f u) (f (u + half)) :=
        cycleGraph_adj.mpr (Or.inl (by linear_combination hsub1))
      exact (dist_eq_one_iff_adj.mpr hadj_f).le
    · have hsub1 : (f (u + half) - w - 1) - (f u - w - 1) = 1 := by
        apply Fin.ext
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega)), fin_one_val_of_four]; omega
      have hadj_f : (cycleGraph (m + 4)).Adj (f u) (f (u + half)) :=
        cycleGraph_adj.mpr (Or.inr (by linear_combination hsub1))
      exact (dist_eq_one_iff_adj.mpr hadj_f).le
  have hdist_antip : (cycleGraph (m + 4)).dist u (u + half) = (m + 4) / 2 := by
    rw [cycleGraph_dist_eq, add_sub_cancel_left]
    have h2 : 2 * ((m + 4) / 2) = m + 4 := Nat.mul_div_cancel' heven
    have hrev : (u - (u + half)).val = (m + 4) / 2 := by
      have hneg : u - (u + half) = -half := by abel
      rw [hneg]
      change (m + 4 - (m + 4) / 2) % (m + 4) = (m + 4) / 2
      rw [show m + 4 - (m + 4) / 2 = (m + 4) / 2 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hrev]
    exact Nat.min_self _
  have hconn : (cycleGraph (m + 4)).Connected := connected_cycleGraph_add_one (n := m + 3)
  have htri₁ := hconn.dist_triangle (u := u) (v := f u) (w := u + half)
  have htri₂ := hconn.dist_triangle (u := f u) (v := f (u + half)) (w := u + half)
  rw [SimpleGraph.dist_comm (u := f (u + half)) (v := u + half)] at htri₂
  have h2 : 2 * ((m + 4) / 2) = m + 4 := Nat.mul_div_cancel' heven
  by_cases hcmp : (cycleGraph (m + 4)).dist (u + half) (f (u + half)) ≤
      (cycleGraph (m + 4)).dist u (f u)
  · exact ⟨u, by omega⟩
  · exact ⟨u + half, by omega⟩

/-- For `4 ≤ v` with `2 ∣ v`, no non-surjective digitally continuous self-map of `cycleGraph v`
is a `cycleBoundD v`-map. -/
theorem not_isNMap_cycleBoundD_of_not_surjective {v : ℕ} (hv : 4 ≤ v) (heven : 2 ∣ v)
    {f : Fin v → Fin v} (hf : (cycleGraph v).IsDigitalContinuous (cycleGraph v) f)
    (hnsurj : ¬ Function.Surjective f) :
    ¬ IsNMap (cycleGraph v) (cycleBoundD v) f := by
  intro hN
  obtain ⟨j, hj⟩ := exists_four_mul_dist_ge_of_not_surjective hv heven hf hnsurj
  have hle := isNMap_iff.mp hN j
  have hlt := four_mul_cycleBoundD_lt_sub_two hv
  omega

end NonSurjectiveBound

/-! ### 5. Constant Displacement of Cycle Rotations -/

section RotationLimitation

/-- Every rotation `SimpleGraph.cycleRotate v d` moves every vertex `i : Fin v` by constant graph
distance `min d.val (v - d.val)`. -/
theorem dist_cycleRotate_eq (v : ℕ) (d i : Fin v) :
    (cycleGraph v).dist i (cycleRotate v d i) = min d.val (v - d.val) := by
  let _ : NeZero v := ⟨d.pos.ne'⟩
  rw [cycleRotate_apply, cycleGraph_dist_eq, add_sub_cancel_left]
  have hneg : i - (i + d) = -d := by abel
  rw [hneg]
  by_cases hd0 : d.val = 0
  · have hd : d = 0 := Fin.ext hd0; rw [hd]; simp
  · have hneg_val : (-d).val = v - d.val := Nat.mod_eq_of_lt (by omega : v - d.val < v)
    rw [hneg_val]

/-- The rotation `SimpleGraph.cycleRotate v d` is an `m_d`-map on `cycleGraph v` for
`m_d = min d.val (v - d.val)`. -/
theorem isNMap_cycleRotate (v : ℕ) (d : Fin v) :
    IsNMap (cycleGraph v) (min d.val (v - d.val)) (cycleRotate v d) :=
  isNMap_iff.mpr fun i ↦ (dist_cycleRotate_eq v d i).le

/-- A rotation `SimpleGraph.cycleRotate v d` is an `m`-map on `cycleGraph v` if and only if
`min d.val (v - d.val) ≤ m`. -/
theorem isNMap_cycleRotate_iff {v m : ℕ} (d : Fin v) :
    IsNMap (cycleGraph v) m (cycleRotate v d) ↔ min d.val (v - d.val) ≤ m := by
  rw [isNMap_iff]
  refine ⟨fun h ↦ (dist_cycleRotate_eq v d d).symm.trans_le (h d),
    fun h i ↦ (dist_cycleRotate_eq v d i).trans_le h⟩

end RotationLimitation

/-! ### 6. Three-Point Limiting Sets on Cycles: Counterexample and Sharp Characterization -/

section ThreePointLimitingSets

/-- The $3$-point subset $A = \{0, 3, 5\} \subseteq \mathrm{Fin}\,8$ on the $8$-cycle `cycleGraph 8`
whose unique shorter arcs have lengths $3, 2, 3$ and cover `cycleGraph 8`. -/
def cycleEightCounterexampleSet : Set (Fin 8) := {0, 3, 5}

/-- Definitional unfolding of `cycleEightCounterexampleSet`. -/
theorem cycleEightCounterexampleSet_def :
    cycleEightCounterexampleSet = ({0, 3, 5} : Set (Fin 8)) := rfl

/-- Non-surjective digitally continuous map $f = [1, 2, 3, 3, 4, 4, 3, 2]$ on `cycleGraph 8`
moving $\{0, 3, 5\}$ by distance at most $1$ while moving vertex $6$ to vertex $3$ at distance $3$.
-/
def cycleEightCounterexampleMap : Fin 8 → Fin 8 :=
  ![1, 2, 3, 3, 4, 4, 3, 2]

/-- Definitional unfolding of `cycleEightCounterexampleMap`. -/
theorem cycleEightCounterexampleMap_def :
    cycleEightCounterexampleMap = ![1, 2, 3, 3, 4, 4, 3, 2] := rfl

/-- `cycleEightCounterexampleMap` is digitally continuous on `cycleGraph 8`. -/
theorem cycleEightCounterexampleMap_isDigitalContinuous :
    (cycleGraph 8).IsDigitalContinuous (cycleGraph 8) cycleEightCounterexampleMap := by
  rw [isDigitalContinuous_iff_adjOrEq]
  intro x y hadj
  rw [adjOrEq_iff]
  revert x y hadj
  decide

/-- Restricted to `cycleEightCounterexampleSet = {0, 3, 5}`, `cycleEightCounterexampleMap` is a
$1$-map on `cycleGraph 8`. -/
theorem cycleEightCounterexampleMap_isNMapOn :
    IsNMapOn (cycleGraph 8) 1 cycleEightCounterexampleSet cycleEightCounterexampleMap := by
  rw [isNMapOn_iff, cycleEightCounterexampleSet_def]
  intro x hx
  rcases hx with rfl | rfl | rfl <;>
    · rw [cycleGraph_dist_eq]; decide

/-- At vertex `6 : Fin 8`, `cycleEightCounterexampleMap` has displacement `3`. -/
theorem cycleEightCounterexampleMap_dist_six :
    (cycleGraph 8).dist 6 (cycleEightCounterexampleMap 6) = 3 := by
  rw [cycleGraph_dist_eq]; decide

/-- Counterexample on the even cycle `cycleGraph 8` with `A = {0, 3, 5}` and `m = 1`: all pairs in
`A` determine unique shorter arcs (`2 * dist < 8`) whose union is `Set.univ`, `1 ≤ cycleBoundD 8`,
and `2 * 1 ≤ dist` on all three arcs, yet `cycleGraph 8` is not `(A, 1, 1)`-limited. -/
theorem not_isLimitingSet_cycleGraph_eight_counterexample :
    2 ∣ (8 : ℕ) ∧
    2 * (cycleGraph 8).dist (0 : Fin 8) 3 < 8 ∧
    2 * (cycleGraph 8).dist (3 : Fin 8) 5 < 8 ∧
    2 * (cycleGraph 8).dist (5 : Fin 8) 0 < 8 ∧
    cycleShortestArcSet 8 0 3 ∪ cycleShortestArcSet 8 3 5 ∪
      cycleShortestArcSet 8 5 0 = Set.univ ∧
    1 ≤ cycleBoundD 8 ∧
    2 * 1 ≤ (cycleGraph 8).dist (0 : Fin 8) 3 ∧
    2 * 1 ≤ (cycleGraph 8).dist (3 : Fin 8) 5 ∧
    2 * 1 ≤ (cycleGraph 8).dist (5 : Fin 8) 0 ∧
    ¬ IsLimitingSet (cycleGraph 8) cycleEightCounterexampleSet 1 1 := by
  have hd03 : (cycleGraph 8).dist (0 : Fin 8) 3 = 3 := by rw [cycleGraph_dist_eq]; decide
  have hd35 : (cycleGraph 8).dist (3 : Fin 8) 5 = 2 := by rw [cycleGraph_dist_eq]; decide
  have hd50 : (cycleGraph 8).dist (5 : Fin 8) 0 = 3 := by rw [cycleGraph_dist_eq]; decide
  have hD8 : cycleBoundD 8 = 1 := by rw [cycleBoundD_def]; decide
  have hcov : cycleShortestArcSet 8 0 3 ∪ cycleShortestArcSet 8 3 5 ∪
      cycleShortestArcSet 8 5 0 = Set.univ := by
    ext z
    simp only [Set.mem_union, mem_cycleShortestArcSet_iff, Set.mem_univ, iff_true,
      cycleGraph_dist_eq]
    fin_cases z <;> decide
  have hnot : ¬ IsLimitingSet (cycleGraph 8) cycleEightCounterexampleSet 1 1 := by
    intro hlim
    have h6 := isNMap_iff.mp (isLimitingSet_iff.mp hlim cycleEightCounterexampleMap
      cycleEightCounterexampleMap_isDigitalContinuous cycleEightCounterexampleMap_isNMapOn) 6
    rw [cycleEightCounterexampleMap_dist_six] at h6
    omega
  rw [hd03, hd35, hd50, hD8]
  exact ⟨by decide, by decide, by decide, by decide, hcov, le_rfl, by decide, by decide,
    by decide, hnot⟩

private lemma fin_sub_val_add_rev_of_ne {v : ℕ} {x y : Fin v} (hne : x ≠ y) :
    (y - x).val + (x - y).val = v := by
  by_cases hle : x.val ≤ y.val
  · rw [Fin.sub_val_of_le hle, Fin.coe_sub_iff_lt.mpr (lt_of_le_of_ne hle hne)]; omega
  · rw [Fin.coe_sub_iff_lt.mpr (by omega : y.val < x.val), Fin.sub_val_of_le (by omega)]; omega

/-- Ordered arc-length decomposition when `0 < a < b < v` and the three unique shortest arcs among
`0`, `x_j`, `x_k` cover `cycleGraph v`: all three shortest arcs follow the positive cyclic order,
giving `dist 0 x_j = a`, `dist x_j x_k = b - a`, and `dist x_k 0 = v - b`. -/
private lemma ordered_triple_arc_lengths {v : ℕ} [NeZero v] (hv : 4 < v) {x_j x_k : Fin v}
    (h0j : 0 < x_j.val) (hjk : x_j.val < x_k.val)
    (hd_0j : 2 * (cycleGraph v).dist 0 x_j < v)
    (hd_jk : 2 * (cycleGraph v).dist x_j x_k < v)
    (hd_k0 : 2 * (cycleGraph v).dist x_k 0 < v)
    (hcover : cycleShortestArcSet v 0 x_j ∪ cycleShortestArcSet v x_j x_k ∪
      cycleShortestArcSet v x_k 0 = Set.univ) :
    2 * x_j.val < v ∧ 2 * (x_k.val - x_j.val) < v ∧ 2 * (v - x_k.val) < v ∧
      (cycleGraph v).dist 0 x_j = x_j.val ∧
      (cycleGraph v).dist x_j x_k = x_k.val - x_j.val ∧
      (cycleGraph v).dist x_k 0 = v - x_k.val := by
  have hb_lt : x_k.val < v := x_k.isLt
  have hkj_val : (x_k - x_j).val = x_k.val - x_j.val := Fin.sub_val_of_le (Fin.le_def.mpr hjk.le)
  have hjk_val : (x_j - x_k).val = v - (x_k.val - x_j.val) := by
    have hrev := fin_sub_val_add_rev_of_ne
      (fun h : x_j = x_k ↦ lt_irrefl _ (congrArg Fin.val h ▸ hjk))
    omega
  have h0k_val : (0 - x_k).val = v - x_k.val := by
    have hrev := fin_sub_val_add_rev_of_ne
      (fun h : x_k = 0 ↦ by have hv0 := congrArg Fin.val h; rw [Fin.val_zero] at hv0; omega)
    rw [sub_zero] at hrev; omega
  have h0j_rev : (0 - x_j).val = v - x_j.val := by
    have hrev := fin_sub_val_add_rev_of_ne
      (fun h : x_j = 0 ↦ by have hv0 := congrArg Fin.val h; rw [Fin.val_zero] at hv0; omega)
    rw [sub_zero] at hrev; omega
  have h0j_sub : (x_j - 0).val = x_j.val := by rw [sub_zero]
  have h0k_sub : (x_k - 0).val = x_k.val := by rw [sub_zero]
  have ha_lt : 2 * x_j.val < v := by
    by_contra hge
    rw [cycleGraph_dist_eq, sub_zero, h0j_rev] at hd_0j
    have h2va : 2 * (v - x_j.val) < v := by omega
    have h2ba : 2 * (x_k.val - x_j.val) < v := by omega
    have h2vb : 2 * (v - x_k.val) < v := by omega
    let z : Fin v := ⟨1, by omega⟩
    have hz_mem : z ∈ cycleShortestArcSet v 0 x_j ∪ cycleShortestArcSet v x_j x_k ∪
        cycleShortestArcSet v x_k 0 := hcover ▸ Set.mem_univ z
    have hzx_j : (z - x_j).val = v + 1 - x_j.val :=
      Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp [z]; omega))
    have hzx_k : (z - x_k).val = v + 1 - x_k.val :=
      Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp [z]; omega))
    rcases hz_mem with (hz1 | hz2) | hz3
    · rw [cycleShortestArcSet_comm, mem_cycleShortestArcSet_iff_sub_le (by rwa [h0j_rev]),
        hzx_j, h0j_rev] at hz1; omega
    · rw [mem_cycleShortestArcSet_iff_sub_le (by rwa [hkj_val]), hzx_j, hkj_val] at hz2; omega
    · rw [mem_cycleShortestArcSet_iff_sub_le (by rwa [h0k_val]), hzx_k, h0k_val] at hz3; omega
  have hvb_lt : 2 * (v - x_k.val) < v := by
    by_contra hge
    rw [cycleGraph_dist_eq, h0k_val, sub_zero] at hd_k0
    have h2b : 2 * x_k.val < v := by omega
    have h2ba : 2 * (x_k.val - x_j.val) < v := by omega
    let z : Fin v := ⟨v - 1, by omega⟩
    have hz_mem : z ∈ cycleShortestArcSet v 0 x_j ∪ cycleShortestArcSet v x_j x_k ∪
        cycleShortestArcSet v x_k 0 := hcover ▸ Set.mem_univ z
    have hzx_j : (z - x_j).val = v - 1 - x_j.val :=
      Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp [z]; omega))
    rcases hz_mem with (hz1 | hz2) | hz3
    · rw [mem_cycleShortestArcSet_iff_sub_le (by rwa [h0j_sub]), sub_zero, h0j_sub] at hz1
      dsimp [z] at hz1; omega
    · rw [mem_cycleShortestArcSet_iff_sub_le (by rwa [hkj_val]), hzx_j, hkj_val] at hz2; omega
    · rw [cycleShortestArcSet_comm, mem_cycleShortestArcSet_iff_sub_le (by rwa [h0k_sub]),
        sub_zero, h0k_sub] at hz3
      dsimp [z] at hz3; omega
  have hba_lt : 2 * (x_k.val - x_j.val) < v := by
    by_contra hge
    rw [cycleGraph_dist_eq, hkj_val, hjk_val] at hd_jk
    have h2rev : 2 * (v - (x_k.val - x_j.val)) < v := by omega
    let z : Fin v := ⟨x_j.val + 1, by omega⟩
    have hz_mem : z ∈ cycleShortestArcSet v 0 x_j ∪ cycleShortestArcSet v x_j x_k ∪
        cycleShortestArcSet v x_k 0 := hcover ▸ Set.mem_univ z
    have hzx_k : (z - x_k).val = v + x_j.val + 1 - x_k.val := by
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp [z]; omega))]; dsimp [z]; omega
    rcases hz_mem with (hz1 | hz2) | hz3
    · rw [mem_cycleShortestArcSet_iff_sub_le (by rwa [h0j_sub]), sub_zero, h0j_sub] at hz1
      dsimp [z] at hz1; omega
    · rw [cycleShortestArcSet_comm, mem_cycleShortestArcSet_iff_sub_le (by rwa [hjk_val]),
        hzx_k, hjk_val] at hz2; omega
    · rw [mem_cycleShortestArcSet_iff_sub_le (by rwa [h0k_val]), hzx_k, h0k_val] at hz3; omega
  exact ⟨ha_lt, hba_lt, hvb_lt,
    by rw [cycleGraph_dist_eq, sub_zero, h0j_rev]; omega,
    by rw [cycleGraph_dist_eq, hkj_val, hjk_val]; omega,
    by rw [cycleGraph_dist_eq, h0k_val, sub_zero]; omega⟩

private def cycleMapStep {v : ℕ} [NeZero v] (f : Fin v → Fin v) (z : Fin v) : ℤ :=
  if f (z + 1) = f z + 1 then 1 else if f (z + 1) = f z - 1 then -1 else 0

private def cycleMapLift {v : ℕ} [NeZero v] (f : Fin v → Fin v) : ℕ → ℤ
  | 0 => (f 0).val
  | t + 1 => cycleMapLift f t + cycleMapStep f (t : Fin v)

private lemma abs_cycleMapStep_le {v : ℕ} [NeZero v] (f : Fin v → Fin v) (z : Fin v) :
    |cycleMapStep f z| ≤ 1 := by
  dsimp only [cycleMapStep]; split_ifs <;> simp

private lemma cycleMapLift_diff_le {v : ℕ} [NeZero v] (f : Fin v → Fin v) :
    ∀ (t k : ℕ), |cycleMapLift f (t + k) - cycleMapLift f t| ≤ k
  | _, 0 => by simp
  | t, k + 1 => by
      rw [← add_assoc, Nat.cast_succ]
      have ih := abs_le.mp (cycleMapLift_diff_le f t k)
      have hst := abs_le.mp (abs_cycleMapStep_le f ((t + k : ℕ) : Fin v))
      dsimp only [cycleMapLift]
      exact abs_le.mpr ⟨by omega, by omega⟩

private lemma cycleMapLift_dvd_val {m : ℕ} {f : Fin (m + 4) → Fin (m + 4)}
    (hf : (cycleGraph (m + 4)).IsDigitalContinuous (cycleGraph (m + 4)) f) :
    ∀ t : ℕ, ((m + 4 : ℕ) : ℤ) ∣
      (cycleMapLift f t - ((f (t : Fin (m + 4))).val : ℤ))
  | 0 => by simp [cycleMapLift]
  | t + 1 => by
      have ih := cycleMapLift_dvd_val hf t
      set z : Fin (m + 4) := (t : Fin (m + 4))
      have hz_succ : ((t + 1 : ℕ) : Fin (m + 4)) = z + 1 := by push_cast; rfl
      rw [hz_succ]
      have hadj : (cycleGraph (m + 4)).Adj z (z + 1) :=
        cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left z 1))
      have hstep_dvd : ((m + 4 : ℕ) : ℤ) ∣
          (((f z).val : ℤ) + cycleMapStep f z - ((f (z + 1)).val : ℤ)) := by
        dsimp only [cycleMapStep]
        split_ifs with hpos hneg
        · rw [hpos, Fin.val_add, fin_one_val_of_four]
          by_cases hlt : (f z).val + 1 < m + 4
          · rw [Nat.mod_eq_of_lt hlt]; exact ⟨0, by omega⟩
          · rw [show (f z).val + 1 = m + 4 by have := (f z).isLt; omega, Nat.mod_self]
            exact ⟨1, by omega⟩
        · rw [hneg]
          by_cases hz0 : (f z).val = 0
          · have hfz : f z = 0 := Fin.ext hz0
            rw [hfz, zero_sub, Fin.val_zero]
            have hneg1 : (-1 : Fin (m + 4)).val = m + 3 :=
              Nat.mod_eq_of_lt (by omega : m + 4 - 1 < m + 4)
            rw [hneg1]; exact ⟨-1, by omega⟩
          · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by rw [fin_one_val_of_four]; omega)),
              fin_one_val_of_four]
            exact ⟨0, by omega⟩
        · rcases adjOrEq_iff.mp (hf.adjOrEq hadj) with hadjf | hEq
          · rcases cycleGraph_adj.mp hadjf with h1 | h2
            · exact absurd (by linear_combination -h1 : f (z + 1) = f z - 1) hneg
            · exact absurd (by linear_combination h2 : f (z + 1) = f z + 1) hpos
          · rw [hEq]; simp
      dsimp only [cycleMapLift]
      convert dvd_add ih hstep_dvd using 1; ring

private lemma exists_signed_disp_of_dist_le {v m : ℕ} {x y : Fin v}
    (hd : (cycleGraph v).dist x y ≤ m) :
    ∃ s : ℤ, |s| ≤ m ∧ (v : ℤ) ∣ ((y.val : ℤ) - (x.val : ℤ) - s) := by
  rw [cycleGraph_dist_eq] at hd
  by_cases hle : (y - x).val ≤ (x - y).val
  · rw [min_eq_left hle] at hd
    refine ⟨((y - x).val : ℤ), by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hd, ?_⟩
    by_cases hxy : x.val ≤ y.val
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hxy)]; exact ⟨0, by omega⟩
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; exact ⟨-1, by omega⟩
  · rw [min_eq_right (by omega)] at hd
    refine ⟨-((x - y).val : ℤ),
      by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hd, ?_⟩
    by_cases hyx : y.val ≤ x.val
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hyx)]; exact ⟨0, by omega⟩
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; exact ⟨1, by omega⟩

private lemma isLimitingSet_ordered_zero {v₀ m : ℕ} {x_j x_k : Fin (v₀ + 5)}
    (h0j : 0 < x_j.val) (hjk : x_j.val < x_k.val)
    (hd_0j : 2 * (cycleGraph (v₀ + 5)).dist 0 x_j < v₀ + 5)
    (hd_jk : 2 * (cycleGraph (v₀ + 5)).dist x_j x_k < v₀ + 5)
    (hd_k0 : 2 * (cycleGraph (v₀ + 5)).dist x_k 0 < v₀ + 5)
    (hcover : cycleShortestArcSet (v₀ + 5) 0 x_j ∪ cycleShortestArcSet (v₀ + 5) x_j x_k ∪
      cycleShortestArcSet (v₀ + 5) x_k 0 = Set.univ)
    (hm : 2 * m + 2 * max ((cycleGraph (v₀ + 5)).dist 0 x_j)
      (max ((cycleGraph (v₀ + 5)).dist x_j x_k) ((cycleGraph (v₀ + 5)).dist x_k 0)) < v₀ + 5) :
    IsLimitingSet (cycleGraph (v₀ + 5)) ({0, x_j, x_k} : Set (Fin (v₀ + 5))) m m := by
  obtain ⟨_, _, _, hd1, hd2, hd3⟩ :=
    ordered_triple_arc_lengths (by omega : 4 < v₀ + 5) h0j hjk hd_0j hd_jk hd_k0 hcover
  rw [hd1, hd2, hd3] at hm
  set a := x_j.val
  set b := x_k.val
  have hb_lt : b < v₀ + 5 := x_k.isLt
  have h2m_a : 2 * m + 2 * a < v₀ + 5 := by
    have := le_max_left a (max (b - a) (v₀ + 5 - b)); omega
  have h2m_ba : 2 * m + 2 * (b - a) < v₀ + 5 := by
    have := (le_max_left (b - a) (v₀ + 5 - b)).trans (le_max_right a _); omega
  have h2m_vb : 2 * m + 2 * (v₀ + 5 - b) < v₀ + 5 := by
    have := (le_max_right (b - a) (v₀ + 5 - b)).trans (le_max_right a _); omega
  rw [isLimitingSet_iff]
  intro f hf hfA
  rw [isNMapOn_iff] at hfA
  obtain ⟨s₀, hs₀, hdvd₀⟩ := exists_signed_disp_of_dist_le (hfA 0 (by simp))
  obtain ⟨s₁, hs₁, hdvd₁⟩ := exists_signed_disp_of_dist_le (hfA x_j (by simp))
  obtain ⟨s₂, hs₂, hdvd₂⟩ := exists_signed_disp_of_dist_le (hfA x_k (by simp))
  rw [Fin.val_zero, Nat.cast_zero, sub_zero] at hdvd₀
  have ha_cast : (a : Fin (v₀ + 5)) = x_j := Fin.cast_val_eq_self x_j
  have hb_cast : (b : Fin (v₀ + 5)) = x_k := Fin.cast_val_eq_self x_k
  have hv_cast : ((v₀ + 5 : ℕ) : Fin (v₀ + 5)) = 0 := Fin.ext (by simp)
  have hl_0 : ((v₀ + 5 : ℕ) : ℤ) ∣ (cycleMapLift f 0 - ((f 0).val : ℤ)) := by
    simpa only [Nat.cast_zero] using cycleMapLift_dvd_val (m := v₀ + 1) hf 0
  have hl_a : ((v₀ + 5 : ℕ) : ℤ) ∣ (cycleMapLift f a - ((f x_j).val : ℤ)) := by
    simpa only [ha_cast] using cycleMapLift_dvd_val (m := v₀ + 1) hf a
  have hl_b : ((v₀ + 5 : ℕ) : ℤ) ∣ (cycleMapLift f b - ((f x_k).val : ℤ)) := by
    simpa only [hb_cast] using cycleMapLift_dvd_val (m := v₀ + 1) hf b
  have hl_v : ((v₀ + 5 : ℕ) : ℤ) ∣ (cycleMapLift f (v₀ + 5) - ((f 0).val : ℤ)) := by
    simpa only [hv_cast] using cycleMapLift_dvd_val (m := v₀ + 1) hf (v₀ + 5)
  have hdvd_arc1 : ((v₀ + 5 : ℕ) : ℤ) ∣
      ((cycleMapLift f a - cycleMapLift f 0) - ((a : ℤ) + s₁ - s₀)) := by
    convert dvd_sub (dvd_add hl_a hdvd₁) (dvd_add hl_0 hdvd₀) using 1; dsimp [a]; ring
  have hdvd_arc2 : ((v₀ + 5 : ℕ) : ℤ) ∣
      ((cycleMapLift f b - cycleMapLift f a) - (((b - a : ℕ) : ℤ) + s₂ - s₁)) := by
    rw [Int.ofNat_sub hjk.le]
    convert dvd_sub (dvd_add hl_b hdvd₂) (dvd_add hl_a hdvd₁) using 1; dsimp [a, b]; ring
  have hdvd_arc3 : ((v₀ + 5 : ℕ) : ℤ) ∣
      ((cycleMapLift f (v₀ + 5) - cycleMapLift f b) - (((v₀ + 5 - b : ℕ) : ℤ) + s₀ - s₂)) := by
    rw [Int.ofNat_sub hb_lt.le]
    convert dvd_sub (dvd_sub (dvd_add hl_v hdvd₀) (dvd_add hl_b hdvd₂))
      (dvd_refl ((v₀ + 5 : ℕ) : ℤ)) using 1
    dsimp [b]; ring
  have hdiff_a := abs_le.mp (by simpa using cycleMapLift_diff_le f 0 a)
  have hdiff_ba := abs_le.mp (by
    simpa [Nat.add_sub_of_le hjk.le] using cycleMapLift_diff_le f a (b - a))
  have hdiff_vb := abs_le.mp (by
    simpa [Nat.add_sub_of_le hb_lt.le] using cycleMapLift_diff_le f b (v₀ + 5 - b))
  have hs₀' := abs_le.mp hs₀; have hs₁' := abs_le.mp hs₁; have hs₂' := abs_le.mp hs₂
  have heq_arc1 : cycleMapLift f a - cycleMapLift f 0 = (a : ℤ) + s₁ - s₀ :=
    sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd_arc1 (abs_lt.mpr ⟨by omega, by omega⟩))
  have heq_arc2 : cycleMapLift f b - cycleMapLift f a = ((b - a : ℕ) : ℤ) + s₂ - s₁ :=
    sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd_arc2 (abs_lt.mpr ⟨by omega, by omega⟩))
  have heq_arc3 : cycleMapLift f (v₀ + 5) - cycleMapLift f b =
      ((v₀ + 5 - b : ℕ) : ℤ) + s₀ - s₂ :=
    sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd_arc3 (abs_lt.mpr ⟨by omega, by omega⟩))
  have htotal : cycleMapLift f (v₀ + 5) - cycleMapLift f 0 = ((v₀ + 5 : ℕ) : ℤ) := by
    have hsum : (a : ℤ) + ((b - a : ℕ) : ℤ) + ((v₀ + 5 - b : ℕ) : ℤ) = ((v₀ + 5 : ℕ) : ℤ) := by
      omega
    linear_combination heq_arc1 + heq_arc2 + heq_arc3 + hsum
  have hall_step : ∀ t < v₀ + 5, cycleMapStep f (t : Fin (v₀ + 5)) = 1 := by
    intro t ht
    have hle1 := (abs_le.mp (by simpa using cycleMapLift_diff_le f 0 t)).2
    have hadd_t : (t + 1) + (v₀ + 5 - (t + 1)) = v₀ + 5 := by omega
    have hle2 : cycleMapLift f (v₀ + 5) - cycleMapLift f (t + 1) ≤
        ((v₀ + 5 - (t + 1) : ℕ) : ℤ) := by
      have hraw := (abs_le.mp (cycleMapLift_diff_le f (t + 1) (v₀ + 5 - (t + 1)))).2
      rwa [hadd_t] at hraw
    have hst := (abs_le.mp (abs_cycleMapStep_le f (t : Fin (v₀ + 5)))).2
    have hstep_def : cycleMapLift f (t + 1) =
        cycleMapLift f t + cycleMapStep f (t : Fin (v₀ + 5)) := rfl
    omega
  have hall_rot : ∀ k : ℕ, f (k : Fin (v₀ + 5)) = (k : Fin (v₀ + 5)) + f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_mod : ((k : ℕ) : Fin (v₀ + 5)) = (((k % (v₀ + 5) : ℕ)) : Fin (v₀ + 5)) :=
        Fin.ext (by simp [Fin.val_natCast])
      have hst := hall_step (k % (v₀ + 5)) (Nat.mod_lt k (by omega))
      rw [← hk_mod] at hst
      dsimp only [cycleMapStep] at hst
      have hpos : f ((k : Fin (v₀ + 5)) + 1) = f (k : Fin (v₀ + 5)) + 1 := by
        by_contra hne; simp only [hne, ↓reduceIte] at hst; split_ifs at hst; omega
      have hsucc : ((k + 1 : ℕ) : Fin (v₀ + 5)) = (k : Fin (v₀ + 5)) + 1 := by push_cast; rfl
      rw [hsucc, hpos, ih]; ring
  have hf_eq : f = cycleRotate (v₀ + 5) (f 0) := funext fun z ↦ by
    simpa only [Fin.cast_val_eq_self, cycleRotate_apply] using hall_rot z.val
  rw [hf_eq]
  have hd0 : min (f 0).val (v₀ + 5 - (f 0).val) ≤ m := by
    have h := hfA 0 (by simp); rwa [hf_eq, dist_cycleRotate_eq] at h
  exact (isNMap_cycleRotate_iff (f 0)).mpr hd0

private lemma image_cycleRotate_triple {v : ℕ} (d a b c : Fin v) :
    (cycleRotate v d : Fin v → Fin v) '' ({a, b, c} : Set (Fin v)) =
      ({a + d, b + d, c + d} : Set (Fin v)) := by
  ext z
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, cycleRotate_apply]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> simp
  · rcases h with rfl | rfl | rfl
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩

private lemma image_cycleFlip_triple {v : ℕ} (a b c : Fin v) :
    cycleFlip v '' ({a, b, c} : Set (Fin v)) = ({-a, -b, -c} : Set (Fin v)) := by
  ext z
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, cycleFlip_apply]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> simp
  · rcases h with rfl | rfl | rfl
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩

private lemma iso_cycleShortestArcSet_eq {v : ℕ} (e : cycleGraph v ≃g cycleGraph v)
    (a b : Fin v) :
    cycleShortestArcSet v (e a) (e b) = e '' cycleShortestArcSet v a b := by
  ext z
  simp only [mem_cycleShortestArcSet_iff, Set.mem_image]
  constructor
  · intro hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    rw [← e.dist_eq a (e.symm z), ← e.dist_eq (e.symm z) b, ← e.dist_eq a b,
      e.apply_symm_apply]
    exact hz
  · rintro ⟨x, hx, rfl⟩
    rwa [e.dist_eq, e.dist_eq, e.dist_eq]

private lemma cover_of_iso {v : ℕ} (e : cycleGraph v ≃g cycleGraph v) {a b c : Fin v}
    (hcover : cycleShortestArcSet v a b ∪ cycleShortestArcSet v b c ∪
      cycleShortestArcSet v c a = Set.univ) :
    cycleShortestArcSet v (e a) (e b) ∪ cycleShortestArcSet v (e b) (e c) ∪
      cycleShortestArcSet v (e c) (e a) = Set.univ := by
  rw [iso_cycleShortestArcSet_eq, iso_cycleShortestArcSet_eq, iso_cycleShortestArcSet_eq,
    ← Set.image_union, ← Set.image_union, hcover, Set.image_univ]
  exact e.surjective.range_eq

private lemma four_lt_of_cycleShortestArcSet_cover {v : ℕ} (hv : 4 ≤ v) {x_i x_j x_k : Fin v}
    (hd_ij : 2 * (cycleGraph v).dist x_i x_j < v)
    (hd_jk : 2 * (cycleGraph v).dist x_j x_k < v)
    (hd_ki : 2 * (cycleGraph v).dist x_k x_i < v)
    (hcover : cycleShortestArcSet v x_i x_j ∪ cycleShortestArcSet v x_j x_k ∪
      cycleShortestArcSet v x_k x_i = Set.univ) : 4 < v := by
  by_contra hnot
  obtain rfl : v = 4 := by omega
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hsub : ∀ {u w z : Fin 4}, 2 * (cycleGraph 4).dist u w < 4 →
      z ∈ cycleShortestArcSet 4 u w → z = u ∨ z = w := fun {u w z} hd hz ↦ by
    rw [mem_cycleShortestArcSet_iff] at hz
    rcases (by omega : (cycleGraph 4).dist u z = 0 ∨ (cycleGraph 4).dist z w = 0) with h0 | h0
    · exact Or.inl (hconn.dist_eq_zero_iff.mp h0).symm
    · exact Or.inr (hconn.dist_eq_zero_iff.mp h0)
  have huniv : (Finset.univ : Finset (Fin 4)) ⊆ {x_i, x_j, x_k} := fun z _ ↦ by
    rcases (hcover ▸ Set.mem_univ z : z ∈ _) with (hz | hz) | hz
    · rcases hsub hd_ij hz with rfl | rfl <;> simp
    · rcases hsub hd_jk hz with rfl | rfl <;> simp
    · rcases hsub hd_ki hz with rfl | rfl <;> simp
  have hcard : (Finset.univ : Finset (Fin 4)).card ≤ ({x_i, x_j, x_k} : Finset (Fin 4)).card :=
    Finset.card_le_card huniv
  have hle3 : ({x_i, x_j, x_k} : Finset (Fin 4)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  simp only [Finset.card_univ, Fintype.card_fin] at hcard; omega

/-- Sharp repaired $3$-point limiting theorem on cycles: for `4 ≤ v`, if the pairwise unique
shorter arcs among `x_i, x_j, x_k : Fin v` cover `SimpleGraph.cycleGraph v` and
`2 * m + 2 * L_max < v` (where `L_max` is the maximum of the three shortest-arc lengths), then
`cycleGraph v` is `({x_i, x_j, x_k}, m, m)`-limited. -/
theorem isLimitingSet_triple_cycleGraph_of_two_mul_add_lt {v m : ℕ} (hv : 4 ≤ v)
    {x_i x_j x_k : Fin v}
    (hd_ij : 2 * (cycleGraph v).dist x_i x_j < v)
    (hd_jk : 2 * (cycleGraph v).dist x_j x_k < v)
    (hd_ki : 2 * (cycleGraph v).dist x_k x_i < v)
    (hcover : cycleShortestArcSet v x_i x_j ∪ cycleShortestArcSet v x_j x_k ∪
      cycleShortestArcSet v x_k x_i = Set.univ)
    (hm : 2 * m + 2 * max ((cycleGraph v).dist x_i x_j)
      (max ((cycleGraph v).dist x_j x_k) ((cycleGraph v).dist x_k x_i)) < v) :
    IsLimitingSet (cycleGraph v) ({x_i, x_j, x_k} : Set (Fin v)) m m := by
  have hv' := four_lt_of_cycleShortestArcSet_cover hv hd_ij hd_jk hd_ki hcover
  obtain ⟨v₀, rfl⟩ : ∃ v₀ : ℕ, v = v₀ + 5 := ⟨v - 5, by omega⟩
  obtain ⟨hne_ij, hne_jk, hne_ki⟩ :=
    pairwise_ne_of_cycleShortestArcSet_cover hv' hd_ij hd_jk hd_ki hcover
  rw [← IsDigitalIso.isLimitingSet_image_iff (isDigitalIso_cycleRotate (v₀ + 5) (-x_i)),
    image_cycleRotate_triple (-x_i) x_i x_j x_k, add_neg_cancel]
  let e := cycleRotateIso (v₀ + 5) (-x_i)
  have hd_0j : (cycleGraph (v₀ + 5)).dist 0 (x_j + -x_i) = (cycleGraph (v₀ + 5)).dist x_i x_j := by
    simpa [e] using e.dist_eq x_i x_j
  have hd_jk' : (cycleGraph (v₀ + 5)).dist (x_j + -x_i) (x_k + -x_i) =
      (cycleGraph (v₀ + 5)).dist x_j x_k := by simpa [e] using e.dist_eq x_j x_k
  have hd_k0 : (cycleGraph (v₀ + 5)).dist (x_k + -x_i) 0 = (cycleGraph (v₀ + 5)).dist x_k x_i := by
    simpa [e] using e.dist_eq x_k x_i
  have hcov0 : cycleShortestArcSet (v₀ + 5) 0 (x_j + -x_i) ∪
      cycleShortestArcSet (v₀ + 5) (x_j + -x_i) (x_k + -x_i) ∪
      cycleShortestArcSet (v₀ + 5) (x_k + -x_i) 0 = Set.univ := by
    simpa [e] using cover_of_iso e hcover
  set y_j := x_j + -x_i; set y_k := x_k + -x_i
  have hy_j0 : 0 < y_j.val := Nat.pos_of_ne_zero fun hz ↦ hne_ij.symm
    (eq_of_sub_eq_zero (sub_eq_add_neg x_j x_i ▸ Fin.ext hz))
  have hy_k0 : 0 < y_k.val := Nat.pos_of_ne_zero fun hz ↦ hne_ki
    (eq_of_sub_eq_zero (sub_eq_add_neg x_k x_i ▸ Fin.ext hz))
  have hy_ne : y_j ≠ y_k := fun hEq ↦ hne_jk (add_right_cancel hEq)
  by_cases hlt : y_j.val < y_k.val
  · refine isLimitingSet_ordered_zero hy_j0 hlt (hd_0j ▸ hd_ij) (hd_jk' ▸ hd_jk)
      (hd_k0 ▸ hd_ki) hcov0 ?_
    rwa [hd_0j, hd_jk', hd_k0]
  · have hlt' : y_k.val < y_j.val :=
      lt_of_le_of_ne (not_lt.mp hlt) fun hEq ↦ hy_ne (Fin.ext hEq).symm
    have hset_eq : ({0, y_j, y_k} : Set (Fin (v₀ + 5))) = {0, y_k, y_j} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset_eq]
    have hcov_swap : cycleShortestArcSet (v₀ + 5) 0 y_k ∪
        cycleShortestArcSet (v₀ + 5) y_k y_j ∪
        cycleShortestArcSet (v₀ + 5) y_j 0 = Set.univ := by
      rw [cycleShortestArcSet_comm (v₀ + 5) 0 y_k, cycleShortestArcSet_comm (v₀ + 5) y_k y_j,
        cycleShortestArcSet_comm (v₀ + 5) y_j 0]
      ext z; have hz := Set.ext_iff.mp hcov0 z
      simp only [Set.mem_union, Set.mem_univ] at hz ⊢; tauto
    refine isLimitingSet_ordered_zero hy_k0 hlt' (by rwa [SimpleGraph.dist_comm, hd_k0])
      (by rwa [SimpleGraph.dist_comm, hd_jk']) (by rwa [SimpleGraph.dist_comm, hd_0j]) hcov_swap ?_
    rw [SimpleGraph.dist_comm (u := 0) (v := y_k), hd_k0,
      SimpleGraph.dist_comm (u := y_k) (v := y_j), hd_jk',
      SimpleGraph.dist_comm (u := y_j) (v := 0), hd_0j]; omega

private def intLinInterp (y₀ y₁ : ℤ) (t : ℕ) : ℤ :=
  if y₀ ≤ y₁ then min y₁ (y₀ + t) else max y₁ (y₀ - t)

private lemma intLinInterp_zero (y₀ y₁ : ℤ) : intLinInterp y₀ y₁ 0 = y₀ := by
  dsimp only [intLinInterp]; split_ifs <;> omega

private lemma intLinInterp_end {y₀ y₁ : ℤ} {L : ℕ} (h : |y₁ - y₀| ≤ L) :
    intLinInterp y₀ y₁ L = y₁ := by
  have habs := abs_le.mp h; dsimp only [intLinInterp]; split_ifs <;> omega

private lemma intLinInterp_step_le (y₀ y₁ : ℤ) (t : ℕ) :
    |intLinInterp y₀ y₁ (t + 1) - intLinInterp y₀ y₁ t| ≤ 1 := by
  dsimp only [intLinInterp]; rw [Nat.cast_succ]; split_ifs <;> exact abs_le.mpr ⟨by omega, by omega⟩

private lemma cycleGraph_adjOrEq_intCast {m : ℕ} {p q : ℤ} (hpq : |p - q| ≤ 1) :
    (cycleGraph (m + 4)).AdjOrEq (p : Fin (m + 4)) (q : Fin (m + 4)) := by
  have h := abs_le.mp hpq
  have hcases : p = q ∨ q = p + 1 ∨ p = q + 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact adjOrEq_refl _ _
  · refine adjOrEq_iff.mpr (Or.inl (cycleGraph_adj.mpr (Or.inr ?_))); push_cast; ring
  · refine adjOrEq_iff.mpr (Or.inl (cycleGraph_adj.mpr (Or.inl ?_))); push_cast; ring

private lemma cycleGraph_dist_intCast_le {v₀ m : ℕ} {x : Fin (v₀ + 5)} {y : ℤ}
    (hy : |y - (x.val : ℤ)| ≤ m) :
    (cycleGraph (v₀ + 5)).dist x (y : Fin (v₀ + 5)) ≤ m := by
  rw [cycleGraph_dist_eq]
  have hy_bds := abs_le.mp hy
  set k : ℕ := (y - (x.val : ℤ)).natAbs
  have hk_le : k ≤ m := by dsimp [k]; omega
  by_cases hnonneg : (x.val : ℤ) ≤ y
  · have hy_eq : y = (x.val : ℤ) + (k : ℤ) := by dsimp [k]; omega
    have hcast : (y : Fin (v₀ + 5)) - x = (k : Fin (v₀ + 5)) := by rw [hy_eq]; push_cast; ring
    rw [hcast]
    exact (Nat.min_le_left _ _).trans
      ((Fin.val_natCast k (v₀ + 5) ▸ Nat.mod_le k (v₀ + 5)).trans hk_le)
  · have hy_eq : y = (x.val : ℤ) - (k : ℤ) := by dsimp [k]; omega
    have hcast : x - (y : Fin (v₀ + 5)) = (k : Fin (v₀ + 5)) := by rw [hy_eq]; push_cast; ring
    rw [hcast]
    exact (Nat.min_le_right _ _).trans
      ((Fin.val_natCast k (v₀ + 5) ▸ Nat.mod_le k (v₀ + 5)).trans hk_le)

private lemma not_isLimitingSet_ordered_zero {v₀ m : ℕ} (hm_lt : m < (v₀ + 5) / 2)
    {x_j x_k : Fin (v₀ + 5)} (h0j : 0 < x_j.val) (hjk : x_j.val < x_k.val)
    (hd_0j : 2 * (cycleGraph (v₀ + 5)).dist 0 x_j < v₀ + 5)
    (hd_jk : 2 * (cycleGraph (v₀ + 5)).dist x_j x_k < v₀ + 5)
    (hd_k0 : 2 * (cycleGraph (v₀ + 5)).dist x_k 0 < v₀ + 5)
    (hcover : cycleShortestArcSet (v₀ + 5) 0 x_j ∪ cycleShortestArcSet (v₀ + 5) x_j x_k ∪
      cycleShortestArcSet (v₀ + 5) x_k 0 = Set.univ)
    (hmax1 : (cycleGraph (v₀ + 5)).dist x_j x_k ≤ (cycleGraph (v₀ + 5)).dist 0 x_j)
    (hle : v₀ + 5 ≤ 2 * m + 2 * (cycleGraph (v₀ + 5)).dist 0 x_j) :
    ¬ IsLimitingSet (cycleGraph (v₀ + 5)) ({0, x_j, x_k} : Set (Fin (v₀ + 5))) m m := by
  obtain ⟨ha2, hba2, hvb2, hd1, hd2, hd3⟩ :=
    ordered_triple_arc_lengths (by omega : 4 < v₀ + 5) h0j hjk hd_0j hd_jk hd_k0 hcover
  rw [hd1, hd2] at hmax1; rw [hd1] at hle
  set a := x_j.val; set b := x_k.val
  have hb_lt : b < v₀ + 5 := x_k.isLt
  have ha_ge2 : 2 ≤ a := by omega
  let z₀ : ℤ := ((v₀ + 5 : ℕ) : ℤ) - m
  let z₁ : ℤ := (a : ℤ) + m
  let z₂ : ℤ := max ((b : ℤ) - m) (2 * (a : ℤ) - b + m)
  have hz₀₁ : |z₁ - z₀| ≤ a := abs_le.mpr ⟨by dsimp [z₀, z₁]; omega, by dsimp [z₀, z₁]; omega⟩
  have hz₁₂ : |z₂ - z₁| ≤ (b - a : ℕ) :=
    abs_le.mpr ⟨by dsimp [z₁, z₂]; omega, by dsimp [z₁, z₂]; omega⟩
  have hz₂₀ : |z₀ - z₂| ≤ (v₀ + 5 - b : ℕ) :=
    abs_le.mpr ⟨by dsimp [z₀, z₂]; omega, by dsimp [z₀, z₂]; omega⟩
  let z : ℕ → ℤ := fun t ↦
    if t ≤ a then intLinInterp z₀ z₁ t
    else if t ≤ b then intLinInterp z₁ z₂ (t - a)
    else intLinInterp z₂ z₀ (t - b)
  have hz_zero : z 0 = z₀ := by simp [z, intLinInterp_zero]
  have hz_a : z a = z₁ := by simp [z, intLinInterp_end hz₀₁]
  have hz_b : z b = z₂ := by
    have hnot : ¬ b ≤ a := by omega
    simp only [z, hnot, ↓reduceIte, le_rfl]
    simpa only [Int.ofNat_sub hjk.le] using intLinInterp_end hz₁₂
  have hz_v : z (v₀ + 5) = z₀ := by
    have hna : ¬ v₀ + 5 ≤ a := by omega
    have hnb : ¬ v₀ + 5 ≤ b := by omega
    simp only [z, hna, hnb, ↓reduceIte]; exact intLinInterp_end hz₂₀
  have hz_step : ∀ t < v₀ + 5, |z (t + 1) - z t| ≤ 1 := by
    intro t ht
    by_cases hta : t + 1 ≤ a
    · have hta' : t ≤ a := by omega
      simp only [z, hta, hta', ↓reduceIte]; exact intLinInterp_step_le z₀ z₁ t
    · by_cases hteq_a : t = a
      · rw [hteq_a, hz_a]
        have hna : ¬ a + 1 ≤ a := by omega
        have htb : a + 1 ≤ b := by omega
        simp only [z, hna, htb, ↓reduceIte, Nat.add_sub_cancel_left]
        simpa [intLinInterp_zero] using intLinInterp_step_le z₁ z₂ 0
      · by_cases htb : t + 1 ≤ b
        · have hna0 : ¬ t ≤ a := by omega
          have htb0 : t ≤ b := by omega
          simp only [z, hta, hna0, htb, htb0, ↓reduceIte, show t + 1 - a = (t - a) + 1 by omega]
          exact intLinInterp_step_le z₁ z₂ (t - a)
        · by_cases hteq_b : t = b
          · rw [hteq_b, hz_b]
            have hna : ¬ b + 1 ≤ a := by omega
            have hnb : ¬ b + 1 ≤ b := by omega
            simp only [z, hna, hnb, ↓reduceIte, Nat.add_sub_cancel_left]
            simpa [intLinInterp_zero] using intLinInterp_step_le z₂ z₀ 0
          · have hna0 : ¬ t ≤ a := by omega
            have hnb0 : ¬ t ≤ b := by omega
            simp only [z, hta, hna0, htb, hnb0, ↓reduceIte, show t + 1 - b = (t - b) + 1 by omega]
            exact intLinInterp_step_le z₂ z₀ (t - b)
  let f : Fin (v₀ + 5) → Fin (v₀ + 5) := fun i ↦ (z i.val : Fin (v₀ + 5))
  have hf_cont : (cycleGraph (v₀ + 5)).IsDigitalContinuous (cycleGraph (v₀ + 5)) f := by
    rw [isDigitalContinuous_iff_adjOrEq]
    have hsucc : ∀ i : Fin (v₀ + 5), (cycleGraph (v₀ + 5)).AdjOrEq (f i) (f (i + 1)) := by
      intro i
      have h1_val : (1 : Fin (v₀ + 5)).val = 1 := fin_one_val_of_four (m := v₀ + 1)
      by_cases hwrap : i.val + 1 < v₀ + 5
      · dsimp only [f]; rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hwrap]
        apply cycleGraph_adjOrEq_intCast (m := v₀ + 1); rw [abs_sub_comm]
        exact hz_step i.val (by omega)
      · have hi_end : i.val + 1 = v₀ + 5 := by have := i.isLt; omega
        have hfi1 : f (i + 1) = (z (i.val + 1) : Fin (v₀ + 5)) := by
          dsimp only [f]; rw [Fin.val_add, h1_val, hi_end, Nat.mod_self, hz_zero, ← hz_v]
        rw [hfi1]; apply cycleGraph_adjOrEq_intCast (m := v₀ + 1); rw [abs_sub_comm]
        exact hz_step i.val i.isLt
    intro x y hadj
    rcases cycleGraph_adj.mp hadj with h1 | h2
    · obtain rfl : x = y + 1 := eq_add_of_sub_eq' h1; exact adjOrEq_symm (hsucc y)
    · obtain rfl : y = x + 1 := eq_add_of_sub_eq' h2; exact hsucc x
  have hd_f0 : (cycleGraph (v₀ + 5)).dist 0 (f 0) ≤ m := by
    have hv0_cast : Int.cast ((v₀ + 5 : ℕ) : ℤ) = (0 : Fin (v₀ + 5)) := by
      rw [Int.cast_natCast]; exact Fin.ext (by simp)
    have hcast0 : f 0 = Int.cast (-(m : ℤ)) := by
      dsimp only [f, z₀]; rw [Fin.val_zero, hz_zero, Int.cast_sub, hv0_cast, zero_sub, Int.cast_neg]
    rw [hcast0]
    exact cycleGraph_dist_intCast_le (x := 0) (y := -(m : ℤ))
      (by rw [Fin.val_zero, Nat.cast_zero, sub_zero, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)])
  have hd_fj : (cycleGraph (v₀ + 5)).dist x_j (f x_j) ≤ m := by
    change (cycleGraph (v₀ + 5)).dist x_j (Int.cast (z a)) ≤ m; rw [hz_a]
    exact cycleGraph_dist_intCast_le (x := x_j) (y := z₁)
      (by dsimp [z₁, a]; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg m)])
  have hd_fk : (cycleGraph (v₀ + 5)).dist x_k (f x_k) ≤ m := by
    change (cycleGraph (v₀ + 5)).dist x_k (Int.cast (z b)) ≤ m; rw [hz_b]
    exact cycleGraph_dist_intCast_le (x := x_k) (y := z₂)
      (abs_le.mpr ⟨by dsimp [z₂, b]; omega, by dsimp [z₂, b]; omega⟩)
  have hfA : IsNMapOn (cycleGraph (v₀ + 5)) m ({0, x_j, x_k} : Set (Fin (v₀ + 5))) f := by
    rw [isNMapOn_iff]; intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h0 | hj | hk
    · exact h0 ▸ hd_f0
    · exact hj ▸ hd_fj
    · exact hk ▸ hd_fk
  have hbad : ∃ t₀ : Fin (v₀ + 5), m < (cycleGraph (v₀ + 5)).dist t₀ (f t₀) := by
    have hex_t : ∃ t₀ < a, (m : ℤ) < z t₀ - (t₀ : ℤ) ∧
        z t₀ - (t₀ : ℤ) < ((v₀ + 5 : ℕ) : ℤ) - m := by
      by_cases hord : z₀ ≤ z₁
      · refine ⟨a - 1, by omega, ?_, ?_⟩ <;>
        · dsimp only [z]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : a - 1 ≤ a) h]
          dsimp only [intLinInterp]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hord h]
          dsimp only [z₀, z₁]; omega
      · refine ⟨1, by omega, ?_, ?_⟩ <;>
        · dsimp only [z]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 ≤ a) h]
          dsimp only [intLinInterp]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hord]
          dsimp only [z₀, z₁] at hord ⊢; omega
    obtain ⟨t₀, ht₀_lt, hgt_m, hlt_vm⟩ := hex_t
    let x₀ : Fin (v₀ + 5) := ⟨t₀, by omega⟩
    refine ⟨x₀, ?_⟩
    set d₀ : ℕ := (z t₀ - (t₀ : ℤ)).toNat
    have hd₀_cast : (d₀ : ℤ) = z t₀ - (t₀ : ℤ) := Int.toNat_of_nonneg (by omega)
    have hd₀_lt : d₀ < v₀ + 5 := by omega
    have hf_x₀ : f x₀ - x₀ = ⟨d₀, hd₀_lt⟩ := by
      have hzt : z t₀ = (t₀ : ℤ) + (d₀ : ℤ) := by omega
      dsimp only [f, x₀]; rw [hzt]
      have hx_cast : (⟨t₀, by omega⟩ : Fin (v₀ + 5)) = (t₀ : Fin (v₀ + 5)) :=
        Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
      have hd_cast : (⟨d₀, hd₀_lt⟩ : Fin (v₀ + 5)) = (d₀ : Fin (v₀ + 5)) :=
        Fin.ext (Nat.mod_eq_of_lt hd₀_lt).symm
      rw [hx_cast, hd_cast]; push_cast; ring
    rw [cycleGraph_dist_eq, hf_x₀]
    have hne_fx : x₀ ≠ f x₀ := fun hEq ↦ by
      have hz0 : (f x₀ - x₀).val = 0 := by rw [← hEq, sub_self, Fin.val_zero]
      rw [hf_x₀] at hz0; dsimp only at hz0; omega
    have hrev := fin_sub_val_add_rev_of_ne hne_fx
    rw [hf_x₀] at hrev; dsimp only at hrev ⊢; omega
  intro hlim; obtain ⟨t₀, ht₀⟩ := hbad
  have hle_m := isNMap_iff.mp (isLimitingSet_iff.mp hlim f hf_cont hfA) t₀; omega

private lemma not_isLimitingSet_of_first_max {v m : ℕ} (hv : 4 < v) (hm_lt : m < v / 2)
    {p q r : Fin v}
    (hd_pq : 2 * (cycleGraph v).dist p q < v)
    (hd_qr : 2 * (cycleGraph v).dist q r < v)
    (hd_rp : 2 * (cycleGraph v).dist r p < v)
    (hcover : cycleShortestArcSet v p q ∪ cycleShortestArcSet v q r ∪
      cycleShortestArcSet v r p = Set.univ)
    (hmax1 : (cycleGraph v).dist q r ≤ (cycleGraph v).dist p q)
    (hle : v ≤ 2 * m + 2 * (cycleGraph v).dist p q) :
    ¬ IsLimitingSet (cycleGraph v) ({p, q, r} : Set (Fin v)) m m := by
  obtain ⟨v₀, rfl⟩ : ∃ v₀ : ℕ, v = v₀ + 5 := ⟨v - 5, by omega⟩
  obtain ⟨hne_pq, hne_qr, hne_rp⟩ :=
    pairwise_ne_of_cycleShortestArcSet_cover hv hd_pq hd_qr hd_rp hcover
  rw [← IsDigitalIso.isLimitingSet_image_iff (isDigitalIso_cycleRotate (v₀ + 5) (-p)),
    image_cycleRotate_triple (-p) p q r, add_neg_cancel]
  let e := cycleRotateIso (v₀ + 5) (-p)
  have hd_0q : (cycleGraph (v₀ + 5)).dist 0 (q + -p) = (cycleGraph (v₀ + 5)).dist p q := by
    simpa [e] using e.dist_eq p q
  have hd_qr' : (cycleGraph (v₀ + 5)).dist (q + -p) (r + -p) = (cycleGraph (v₀ + 5)).dist q r := by
    simpa [e] using e.dist_eq q r
  have hd_r0 : (cycleGraph (v₀ + 5)).dist (r + -p) 0 = (cycleGraph (v₀ + 5)).dist r p := by
    simpa [e] using e.dist_eq r p
  have hcov0 : cycleShortestArcSet (v₀ + 5) 0 (q + -p) ∪
      cycleShortestArcSet (v₀ + 5) (q + -p) (r + -p) ∪
      cycleShortestArcSet (v₀ + 5) (r + -p) 0 = Set.univ := by
    simpa [e] using cover_of_iso e hcover
  set y_q := q + -p; set y_r := r + -p
  have hy_q0 : 0 < y_q.val := Nat.pos_of_ne_zero fun hz ↦ hne_pq.symm
    (eq_of_sub_eq_zero (sub_eq_add_neg q p ▸ Fin.ext hz))
  have hy_r0 : 0 < y_r.val := Nat.pos_of_ne_zero fun hz ↦ hne_rp
    (eq_of_sub_eq_zero (sub_eq_add_neg r p ▸ Fin.ext hz))
  have hy_ne : y_q ≠ y_r := fun hEq ↦ hne_qr (add_right_cancel hEq)
  by_cases hlt : y_q.val < y_r.val
  · exact not_isLimitingSet_ordered_zero hm_lt hy_q0 hlt (hd_0q ▸ hd_pq) (hd_qr' ▸ hd_qr)
      (hd_r0 ▸ hd_rp) hcov0 (by rwa [hd_qr', hd_0q]) (by rwa [hd_0q])
  · have hlt' : y_r.val < y_q.val :=
      lt_of_le_of_ne (not_lt.mp hlt) fun hEq ↦ hy_ne (Fin.ext hEq).symm
    rw [← IsDigitalIso.isLimitingSet_image_iff (isDigitalIso_cycleFlip (v₀ + 5)),
      image_cycleFlip_triple, neg_zero]
    let ef := cycleFlipIso (v₀ + 5)
    have hcov_f : cycleShortestArcSet (v₀ + 5) 0 (-y_q) ∪
        cycleShortestArcSet (v₀ + 5) (-y_q) (-y_r) ∪
        cycleShortestArcSet (v₀ + 5) (-y_r) 0 = Set.univ := by
      simpa [ef] using cover_of_iso ef hcov0
    have hneg_q_val : (-y_q).val = v₀ + 5 - y_q.val :=
      Nat.mod_eq_of_lt (by omega : v₀ + 5 - y_q.val < v₀ + 5)
    have hneg_r_val : (-y_r).val = v₀ + 5 - y_r.val :=
      Nat.mod_eq_of_lt (by omega : v₀ + 5 - y_r.val < v₀ + 5)
    have hd_f1 : (cycleGraph (v₀ + 5)).dist 0 (-y_q) = (cycleGraph (v₀ + 5)).dist 0 y_q := by
      simpa [ef] using ef.dist_eq 0 y_q
    have hd_f2 : (cycleGraph (v₀ + 5)).dist (-y_q) (-y_r) = (cycleGraph (v₀ + 5)).dist y_q y_r := by
      simpa [ef] using ef.dist_eq y_q y_r
    have hd_f3 : (cycleGraph (v₀ + 5)).dist (-y_r) 0 = (cycleGraph (v₀ + 5)).dist y_r 0 := by
      simpa [ef] using ef.dist_eq y_r 0
    have hy_q_lt : y_q.val < v₀ + 5 := y_q.isLt
    exact not_isLimitingSet_ordered_zero hm_lt (by rw [hneg_q_val]; omega)
      (by rw [hneg_q_val, hneg_r_val]; omega)
      (by rwa [hd_f1, hd_0q]) (by rwa [hd_f2, hd_qr']) (by rwa [hd_f3, hd_r0]) hcov_f
      (by rwa [hd_f2, hd_f1, hd_qr', hd_0q]) (by rwa [hd_f1, hd_0q])

/-- Sharpness converse for $3$-point limiting sets on cycles: for `4 ≤ v` and `m < v / 2`, if the
pairwise unique shorter arcs among `x_i, x_j, x_k` cover `cycleGraph v` and
`v ≤ 2 * m + 2 * L_max`, then `cycleGraph v` is not `({x_i, x_j, x_k}, m, m)`-limited. -/
theorem not_isLimitingSet_triple_cycleGraph_of_le {v m : ℕ} (hv : 4 ≤ v) (hm_lt : m < v / 2)
    {x_i x_j x_k : Fin v}
    (hd_ij : 2 * (cycleGraph v).dist x_i x_j < v)
    (hd_jk : 2 * (cycleGraph v).dist x_j x_k < v)
    (hd_ki : 2 * (cycleGraph v).dist x_k x_i < v)
    (hcover : cycleShortestArcSet v x_i x_j ∪ cycleShortestArcSet v x_j x_k ∪
      cycleShortestArcSet v x_k x_i = Set.univ)
    (hle : v ≤ 2 * m + 2 * max ((cycleGraph v).dist x_i x_j)
      (max ((cycleGraph v).dist x_j x_k) ((cycleGraph v).dist x_k x_i))) :
    ¬ IsLimitingSet (cycleGraph v) ({x_i, x_j, x_k} : Set (Fin v)) m m := by
  have hv' := four_lt_of_cycleShortestArcSet_cover hv hd_ij hd_jk hd_ki hcover
  set L₁ := (cycleGraph v).dist x_i x_j
  set L₂ := (cycleGraph v).dist x_j x_k
  set L₃ := (cycleGraph v).dist x_k x_i
  by_cases h1 : L₂ ≤ L₁ ∧ L₃ ≤ L₁
  · exact not_isLimitingSet_of_first_max hv' hm_lt hd_ij hd_jk hd_ki hcover h1.1 (by omega)
  · by_cases h2 : L₁ ≤ L₂ ∧ L₃ ≤ L₂
    · have hset : ({x_i, x_j, x_k} : Set (Fin v)) = {x_j, x_k, x_i} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hcov' : cycleShortestArcSet v x_j x_k ∪ cycleShortestArcSet v x_k x_i ∪
          cycleShortestArcSet v x_i x_j = Set.univ := by
        ext z; have hz := Set.ext_iff.mp hcover z
        simp only [Set.mem_union, Set.mem_univ] at hz ⊢; tauto
      rw [hset]
      exact not_isLimitingSet_of_first_max hv' hm_lt hd_jk hd_ki hd_ij hcov' h2.2 (by omega)
    · have h3 : L₁ ≤ L₃ ∧ L₂ ≤ L₃ := by omega
      have hset : ({x_i, x_j, x_k} : Set (Fin v)) = {x_k, x_i, x_j} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hcov' : cycleShortestArcSet v x_k x_i ∪ cycleShortestArcSet v x_i x_j ∪
          cycleShortestArcSet v x_j x_k = Set.univ := by
        ext z; have hz := Set.ext_iff.mp hcover z
        simp only [Set.mem_union, Set.mem_univ] at hz ⊢; tauto
      rw [hset]
      exact not_isLimitingSet_of_first_max hv' hm_lt hd_ki hd_ij hd_jk hcov' h3.1 (by omega)

/-- Complete necessary and sufficient condition for $3$-point $(m, m)$-limiting sets on digital
cycles `cycleGraph v` (`4 ≤ v`): a shortest-arc-covering triple `{x_i, x_j, x_k}` is an
`(m, m)`-limiting set if and only if either `2 * m + 2 * L_max < v` or `v / 2 ≤ m` (where every
self-map of `cycleGraph v` is already an `m`-map). -/
theorem isLimitingSet_triple_cycleGraph_iff {v m : ℕ} (hv : 4 ≤ v) {x_i x_j x_k : Fin v}
    (hd_ij : 2 * (cycleGraph v).dist x_i x_j < v)
    (hd_jk : 2 * (cycleGraph v).dist x_j x_k < v)
    (hd_ki : 2 * (cycleGraph v).dist x_k x_i < v)
    (hcover : cycleShortestArcSet v x_i x_j ∪ cycleShortestArcSet v x_j x_k ∪
      cycleShortestArcSet v x_k x_i = Set.univ) :
    IsLimitingSet (cycleGraph v) ({x_i, x_j, x_k} : Set (Fin v)) m m ↔
      2 * m + 2 * max ((cycleGraph v).dist x_i x_j)
        (max ((cycleGraph v).dist x_j x_k) ((cycleGraph v).dist x_k x_i)) < v ∨
      v / 2 ≤ m := by
  let _ : NeZero v := ⟨by omega⟩
  constructor
  · intro hlim; by_contra hnot; push Not at hnot
    exact not_isLimitingSet_triple_cycleGraph_of_le hv hnot.2 hd_ij hd_jk hd_ki hcover hnot.1 hlim
  · rintro (hlt | hdiam)
    · exact isLimitingSet_triple_cycleGraph_of_two_mul_add_lt hv hd_ij hd_jk hd_ki hcover hlt
    · rw [isLimitingSet_iff]; intro f _ _; rw [isNMap_iff]; intro x; rw [cycleGraph_dist_eq]
      by_cases hfx : x = f x
      · rw [← hfx]; simp
      · have hrev := fin_sub_val_add_rev_of_ne hfx; omega

/-- Below the threshold `cycleBoundD v` (`m ≤ cycleBoundD v`), a shortest-arc-covering triple
`{x_i, x_j, x_k}` on `cycleGraph v` (`4 ≤ v`) is an `(m, m)`-limiting set if and only if
`2 * m + 2 * L_max < v`. -/
theorem isLimitingSet_triple_cycleGraph_iff_of_le_cycleBoundD {v m : ℕ} (hv : 4 ≤ v)
    (hm : m ≤ cycleBoundD v) {x_i x_j x_k : Fin v}
    (hd_ij : 2 * (cycleGraph v).dist x_i x_j < v)
    (hd_jk : 2 * (cycleGraph v).dist x_j x_k < v)
    (hd_ki : 2 * (cycleGraph v).dist x_k x_i < v)
    (hcover : cycleShortestArcSet v x_i x_j ∪ cycleShortestArcSet v x_j x_k ∪
      cycleShortestArcSet v x_k x_i = Set.univ) :
    IsLimitingSet (cycleGraph v) ({x_i, x_j, x_k} : Set (Fin v)) m m ↔
      2 * m + 2 * max ((cycleGraph v).dist x_i x_j)
        (max ((cycleGraph v).dist x_j x_k) ((cycleGraph v).dist x_k x_i)) < v := by
  rw [isLimitingSet_triple_cycleGraph_iff hv hd_ij hd_jk hd_ki hcover]
  have hlt_half : m < v / 2 := hm.trans_lt (cycleBoundD_lt_half hv)
  exact ⟨fun h ↦ h.resolve_right (not_le.mpr hlt_half), Or.inl⟩

/-- Non-degenerate positive witness on `cycleGraph 9` at `m = 1`: `{0, 3, 6}` has unique shorter
arcs of length `3` covering `cycleGraph 9`, satisfies `2 * 1 + 2 * 3 = 8 < 9`, and is a `(1, 1)`-
limiting set for `cycleGraph 9`. -/
theorem isLimitingSet_cycleGraph_nine_witness :
    IsLimitingSet (cycleGraph 9) ({0, 3, 6} : Set (Fin 9)) 1 1 := by
  have hd03 : (cycleGraph 9).dist (0 : Fin 9) 3 = 3 := by rw [cycleGraph_dist_eq]; decide
  have hd36 : (cycleGraph 9).dist (3 : Fin 9) 6 = 3 := by rw [cycleGraph_dist_eq]; decide
  have hd60 : (cycleGraph 9).dist (6 : Fin 9) 0 = 3 := by rw [cycleGraph_dist_eq]; decide
  have hcov : cycleShortestArcSet 9 0 3 ∪ cycleShortestArcSet 9 3 6 ∪
      cycleShortestArcSet 9 6 0 = Set.univ := by
    ext z
    simp only [Set.mem_union, mem_cycleShortestArcSet_iff, Set.mem_univ, iff_true,
      cycleGraph_dist_eq]
    fin_cases z <;> decide
  exact isLimitingSet_triple_cycleGraph_of_two_mul_add_lt (by decide)
    (by rw [hd03]; decide) (by rw [hd36]; decide) (by rw [hd60]; decide) hcov
    (by rw [hd03, hd36, hd60]; decide)

end ThreePointLimitingSets

end Papers.arxiv_2302_01383
