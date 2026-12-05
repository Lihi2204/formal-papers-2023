module

/- Source paper attribution (adapted work):
   Adapted from: Anas Mifrani, "A Counterexample and a Corrective to the Vector Extension of the
   Bellman Equations of a Markov Decision Process", arXiv:2306.16937 (2023-06-29),
   https://arxiv.org/abs/2306.16937. Copyright © 2023 Anas Mifrani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2306_16937.HistoryPolicies

import Mathlib.Data.List.Dedup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Counterexample to White's Conjecture and Experimental Verification

This module formalizes the concrete `4`-epoch, `2`-state, `2`-action, `2`-objective Markov decision
processes from Sections 2 and 6 of Mifrani (arXiv:2306.16937):

- **The stochastic counterexample (`counterexampleMDP`)**: computes the exact `13`-element solution
  `U_1(s_1) = counterexampleMDP.whiteSet 0 0` and proves that `![1921 / 64, -497 / 64]` belongs
  to `counterexampleMDP.whiteSet 0 0` (and hence to `whitePreSet 0 0`) yet is unattainable by any
  Markovian policy (`∉ counterexampleMDP.markovReturnSet 0 0`). It follows that Property `(P)`
  fails (`¬ counterexampleMDP.HasPropertyP`), computes the exact `6`-element Markovian efficient set
  `Order.maximalElements (counterexampleMDP.markovReturnSet 0 0)`, refutes White's 1982 claim
  (`white1982_conjecture_disproof`), and verifies Theorem 5 on the exact `13`-element
  history-dependent efficient set `Order.maximalElements (counterexampleMDP.historyReturnSet 0 _)`.
- **The deterministic specialization (`detExampleMDP`)**: verifies `detExampleMDP.IsDeterministic`
  and computes
  `U_1(s_1) = e(V_1(s_1)) = e(V'_1(s_1)) = {![34, -15], ![31, -4], ![26, 5], ![23, 16]}`
  in accord with Corollaries 2 and 3.

## Main declarations

- `ProbabilityTheory.VectorMDP.cexReward`,
  `ProbabilityTheory.VectorMDP.cexTerminalReward`,
  `ProbabilityTheory.VectorMDP.cexTransition`,
  `ProbabilityTheory.VectorMDP.counterexampleMDP`.
- `ProbabilityTheory.VectorMDP.counterexampleMDP_whiteSet_zero_zero`,
  `ProbabilityTheory.VectorMDP.infeasibleVec_mem_whiteSet`,
  `ProbabilityTheory.VectorMDP.infeasibleVec_notMem_markovReturnSet`,
  `ProbabilityTheory.VectorMDP.counterexampleMDP_not_hasPropertyP`,
  `ProbabilityTheory.VectorMDP.counterexampleMDP_maximalElements_markovReturnSet_zero_zero`,
  `ProbabilityTheory.VectorMDP.counterexampleMDP_whiteSet_ne_maximalElements_markovReturnSet`,
  `ProbabilityTheory.VectorMDP.white1982_conjecture_disproof`,
  `ProbabilityTheory.VectorMDP.counterexampleMDP_maximalElements_historyReturnSet_zero_zero`.
- `ProbabilityTheory.VectorMDP.detExampleTransition`,
  `ProbabilityTheory.VectorMDP.detExampleMDP`,
  `ProbabilityTheory.VectorMDP.detExampleMDP_isDeterministic`,
  `ProbabilityTheory.VectorMDP.detExampleMDP_whiteSet_zero_zero`,
  `ProbabilityTheory.VectorMDP.detExampleMDP_maximalElements_markovReturnSet_zero_zero`,
  `ProbabilityTheory.VectorMDP.detExampleMDP_maximalElements_historyReturnSet_zero_zero`.

## Source correspondence

- `main.tex` (Sections 2 and 6):
  - Section 2 model and Eq. (7): `VectorMDP.counterexampleMDP`,
    `VectorMDP.counterexampleMDP_whiteSet_zero_zero`.
  - Section 2 Eq. (6) and infeasibility of `(30.0, -7.8) ≈ (1921/64, -497/64)`:
    `VectorMDP.infeasibleVec_mem_whiteSet`, `VectorMDP.infeasibleVec_notMem_markovReturnSet`,
    `VectorMDP.counterexampleMDP_not_hasPropertyP`,
    `VectorMDP.counterexampleMDP_maximalElements_markovReturnSet_zero_zero`,
    `VectorMDP.counterexampleMDP_whiteSet_ne_maximalElements_markovReturnSet`,
    `VectorMDP.white1982_conjecture_disproof`.
  - Section 6 Eq. (30) (`U_1(s_1) = e(V'_1(s_1))`):
    `VectorMDP.counterexampleMDP_maximalElements_historyReturnSet_zero_zero`.
  - Section 6 Eqs. (31)–(32) (deterministic example): `VectorMDP.detExampleMDP`,
    `VectorMDP.detExampleMDP_isDeterministic`, `VectorMDP.detExampleMDP_whiteSet_zero_zero`,
    `VectorMDP.detExampleMDP_maximalElements_markovReturnSet_zero_zero`,
    `VectorMDP.detExampleMDP_maximalElements_historyReturnSet_zero_zero`.

## Formalization Notes

- Eqs. (6)–(7), (29)–(30), and line 135 of `main.tex` report values rounded or truncated to one
  decimal place (for example `(28.7, -2)` for `(115/4, -2) = (28.75, -2)`, `(30.0, -7.8)` for
  `(1921/64, -497/64) = (30.015625, -7.765625)`, `(27.3, 1.6)` for `(875/32, 53/32)`, and
  `(25.8, 6.6)` for `(827/32, 213/32)`). All theorems here use the exact dyadic rationals
  determined by the model data.
-/

@[expose] public section

open scoped BigOperators

namespace ProbabilityTheory

namespace VectorMDP

section ComputableIntKernel

private def isParetoIn (L : List (ℤ × ℤ)) (p : ℤ × ℤ) : Bool :=
  !L.any fun q ↦ decide (q ≠ p ∧ p.1 ≤ q.1 ∧ p.2 ≤ q.2)

private def listMax (L : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  (L.filter (isParetoIn L)).dedup

private lemma mem_listMax_iff {L : List (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ listMax L ↔ p ∈ L ∧ ∀ q ∈ L, p.1 ≤ q.1 → p.2 ≤ q.2 → q = p := by
  simp only [listMax, List.mem_dedup, List.mem_filter, isParetoIn, Bool.not_eq_true',
    List.any_eq_false, decide_eq_true_eq, not_and, ne_eq]
  constructor
  · rintro ⟨hpL, hmax⟩
    refine ⟨hpL, fun q hqL h1 h2 ↦ ?_⟩
    by_contra hne
    exact hmax q hqL hne h1 h2
  · rintro ⟨hpL, hmax⟩
    refine ⟨hpL, fun q hqL hne h1 h2 ↦ hne (hmax q hqL h1 h2)⟩

private def pow4 : ℕ → ℤ
  | 0 => 1
  | n + 1 => 4 * pow4 n

private def listPreZ (rZ : Fin 2 → Fin 2 → ℤ × ℤ) (p4 : Fin 2 → Fin 2 → Fin 2 → ℤ)
    (sc : ℤ) (u0 u1 : List (ℤ × ℤ)) (s : Fin 2) : List (ℤ × ℤ) :=
  ([0, 1] : List (Fin 2)).flatMap fun a ↦
    u0.flatMap fun v0 ↦
      u1.map fun v1 ↦
        (4 * sc * (rZ s a).1 + p4 s a 0 * v0.1 + p4 s a 1 * v1.1,
         4 * sc * (rZ s a).2 + p4 s a 0 * v0.2 + p4 s a 1 * v1.2)

private def evalMarkovAuxZ (rZ : Fin 2 → Fin 2 → ℤ × ℤ) (p4 : Fin 2 → Fin 2 → Fin 2 → ℤ)
    (termZ : Fin 2 → ℤ × ℤ) (d : Fin 3 → Fin 2 → Fin 2) : ℕ → ℕ → Fin 2 → ℤ × ℤ
  | 0, _, s => termZ s
  | r + 1, t, s =>
    if ht : t < 3 then
      let a := d ⟨t, ht⟩ s
      let q0 := evalMarkovAuxZ rZ p4 termZ d r (t + 1) 0
      let q1 := evalMarkovAuxZ rZ p4 termZ d r (t + 1) 1
      let sc := pow4 (r + 1)
      (sc * (rZ s a).1 + p4 s a 0 * q0.1 + p4 s a 1 * q1.1,
       sc * (rZ s a).2 + p4 s a 0 * q0.2 + p4 s a 1 * q1.2)
    else termZ s

private def evalMarkovZ (rZ : Fin 2 → Fin 2 → ℤ × ℤ) (p4 : Fin 2 → Fin 2 → Fin 2 → ℤ)
    (termZ : Fin 2 → ℤ × ℤ) (d : Fin 3 → Fin 2 → Fin 2) (t : Fin 4) (s : Fin 2) : ℤ × ℤ :=
  evalMarkovAuxZ rZ p4 termZ d (3 - t.val) t.val s

private def mkPolicy64 (k : ℕ) : Fin 3 → Fin 2 → Fin 2
  | 0, 0 => ⟨k % 2, Nat.mod_lt _ (by omega)⟩
  | 0, 1 => ⟨(k / 2) % 2, Nat.mod_lt _ (by omega)⟩
  | 1, 0 => ⟨(k / 4) % 2, Nat.mod_lt _ (by omega)⟩
  | 1, 1 => ⟨(k / 8) % 2, Nat.mod_lt _ (by omega)⟩
  | 2, 0 => ⟨(k / 16) % 2, Nat.mod_lt _ (by omega)⟩
  | 2, 1 => ⟨(k / 32) % 2, Nat.mod_lt _ (by omega)⟩

private lemma exists_lt_64_mkPolicy64 (d : Fin 3 → Fin 2 → Fin 2) :
    ∃ k < 64, mkPolicy64 k = d := by
  let k := (d 0 0).val + 2 * (d 0 1).val + 4 * (d 1 0).val +
    8 * (d 1 1).val + 16 * (d 2 0).val + 32 * (d 2 1).val
  have h00 := (d 0 0).isLt
  have h01 := (d 0 1).isLt
  have h10 := (d 1 0).isLt
  have h11 := (d 1 1).isLt
  have h20 := (d 2 0).isLt
  have h21 := (d 2 1).isLt
  refine ⟨k, by omega, ?_⟩
  ext t s
  have ht : t = 0 ∨ t = 1 ∨ t = 2 := by fin_cases t <;> simp
  have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases ht with rfl | rfl | rfl <;> rcases hs with rfl | rfl <;>
    exact congrArg Fin.val (Fin.ext (by
      simp only [mkPolicy64, k]
      omega) : mkPolicy64 k _ _ = d _ _)

private def cexRZ : Fin 2 → Fin 2 → ℤ × ℤ
  | 0, 0 => (11, -5)
  | 0, 1 => (9, 5)
  | 1, 0 => (5, 5)
  | 1, 1 => (5, -10)

private def cexTermZ : Fin 2 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)

private def cexP4 (s a j : Fin 2) : ℤ :=
  if s = 0 ∧ a = 0 then (if j = 0 then 3 else 1) else 2

private def detP4 (_ a j : Fin 2) : ℤ :=
  if j = a then 4 else 0

private def cexU3 (s : Fin 2) : List (ℤ × ℤ) := [cexTermZ s]
private def cexU2 (s : Fin 2) : List (ℤ × ℤ) :=
  listMax (listPreZ cexRZ cexP4 1 (cexU3 0) (cexU3 1) s)
private def cexU1 (s : Fin 2) : List (ℤ × ℤ) :=
  listMax (listPreZ cexRZ cexP4 4 (cexU2 0) (cexU2 1) s)
private def cexU0 (s : Fin 2) : List (ℤ × ℤ) :=
  listMax (listPreZ cexRZ cexP4 16 (cexU1 0) (cexU1 1) s)

private def detU3 (s : Fin 2) : List (ℤ × ℤ) := [cexTermZ s]
private def detU2 (s : Fin 2) : List (ℤ × ℤ) :=
  listMax (listPreZ cexRZ detP4 1 (detU3 0) (detU3 1) s)
private def detU1 (s : Fin 2) : List (ℤ × ℤ) :=
  listMax (listPreZ cexRZ detP4 4 (detU2 0) (detU2 1) s)
private def detU0 (s : Fin 2) : List (ℤ × ℤ) :=
  listMax (listPreZ cexRZ detP4 16 (detU1 0) (detU1 1) s)

private def cexU0Expected : List (ℤ × ℤ) :=
  [(1939, -579), (1921, -497), (1858, -210), (1840, -128), (1768, 24),
   (1750, 106), (1714, 270), (1696, 352), (1654, 426), (1636, 508),
   (1600, 672), (1540, 828), (1504, 992)]

private def cexEVExpected : List (ℤ × ℤ) :=
  [(1939, -579), (1840, -128), (1768, 24), (1696, 352), (1600, 672), (1504, 992)]

private def detU0Expected : List (ℤ × ℤ) :=
  [(2176, -960), (1984, -256), (1664, 320), (1472, 1024)]

private lemma cexU0_eq_expected : cexU0 0 = cexU0Expected := by decide
private lemma detU0_eq_expected : detU0 0 = detU0Expected := by decide

private lemma all64_ne_infeasible :
    (List.range 64).all (fun k ↦
      decide (evalMarkovZ cexRZ cexP4 cexTermZ (mkPolicy64 k) 0 0 ≠ (1921, -497))) = true := by
  decide

private lemma all_cexEV_attained :
    cexEVExpected.all (fun p ↦
      (List.range 64).any fun k ↦
        decide (evalMarkovZ cexRZ cexP4 cexTermZ (mkPolicy64 k) 0 0 = p)) = true := by
  decide

private lemma all_cexEV_undominated :
    cexEVExpected.all (fun p ↦
      (List.range 64).all fun k ↦
        let q := evalMarkovZ cexRZ cexP4 cexTermZ (mkPolicy64 k) 0 0
        decide (p.1 ≤ q.1 → p.2 ≤ q.2 → q = p)) = true := by
  decide

private lemma all64_dominated_by_cexEV :
    (List.range 64).all (fun k ↦
      let q := evalMarkovZ cexRZ cexP4 cexTermZ (mkPolicy64 k) 0 0
      decide (q ∈ cexEVExpected ∨
        ∃ p ∈ cexEVExpected, p ≠ q ∧ q.1 ≤ p.1 ∧ q.2 ≤ p.2)) = true := by
  decide

end ComputableIntKernel

noncomputable section

section RealEmbedding

private def toVecZ (sc : ℤ) (p : ℤ × ℤ) : Fin 2 → ℝ := ![(p.1 : ℝ) / sc, (p.2 : ℝ) / sc]

private lemma toVecZ_inj {sc : ℤ} (hsc : 0 < sc) {p q : ℤ × ℤ}
    (h : toVecZ sc p = toVecZ sc q) : p = q := by
  have hsc_pos : (0 : ℝ) < (sc : ℝ) := Int.cast_pos.mpr hsc
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [toVecZ, Matrix.cons_val_zero, Matrix.cons_val_one,
    div_left_inj₀ hsc_pos.ne', Int.cast_inj] at h0 h1
  exact Prod.ext h0 h1

private lemma toVecZ_le_iff {sc : ℤ} (hsc : 0 < sc) {p q : ℤ × ℤ} :
    toVecZ sc p ≤ toVecZ sc q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  have hsc_pos : (0 : ℝ) < (sc : ℝ) := Int.cast_pos.mpr hsc
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [toVecZ, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_le_div_iff_of_pos_right hsc_pos, Int.cast_le] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h1, h2⟩ i
    fin_cases i
    · simpa [toVecZ, div_le_div_iff_of_pos_right hsc_pos] using h1
    · simpa [toVecZ, div_le_div_iff_of_pos_right hsc_pos] using h2

private lemma toVecZ_step {sc : ℤ} (hsc : 0 < sc) (r0 v0 v1 : ℤ × ℤ) (p0 p1 : ℤ) :
    ![(r0.1 : ℝ), (r0.2 : ℝ)] + ((p0 : ℝ) / 4) • toVecZ sc v0 +
        ((p1 : ℝ) / 4) • toVecZ sc v1 =
      toVecZ (4 * sc)
        (4 * sc * r0.1 + p0 * v0.1 + p1 * v1.1,
         4 * sc * r0.2 + p0 * v0.2 + p1 * v1.2) := by
  have hsc_ne : (sc : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hsc.ne'
  ext i
  fin_cases i <;> simp only [toVecZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    push_cast <;> field_simp

private def listSetZ (sc : ℤ) (L : List (ℤ × ℤ)) : Set (Fin 2 → ℝ) :=
  {v | ∃ p ∈ L, v = toVecZ sc p}

private lemma maximalElements_listSetZ {sc : ℤ} (hsc : 0 < sc) (L : List (ℤ × ℤ)) :
    Order.maximalElements (listSetZ sc L) = listSetZ sc (listMax L) := by
  ext v
  simp only [Order.mem_maximalElements_iff, listSetZ, Set.mem_ofPred_eq, mem_listMax_iff]
  constructor
  · rintro ⟨⟨p, hpL, rfl⟩, hmax⟩
    refine ⟨p, ⟨hpL, fun q hqL h1 h2 ↦ ?_⟩, rfl⟩
    exact toVecZ_inj hsc (hmax (toVecZ sc q) ⟨q, hqL, rfl⟩ ((toVecZ_le_iff hsc).mpr ⟨h1, h2⟩))
  · rintro ⟨p, ⟨hpL, hmax⟩, rfl⟩
    refine ⟨⟨p, hpL, rfl⟩, ?_⟩
    rintro y ⟨q, hqL, rfl⟩ hle
    obtain ⟨h1, h2⟩ := (toVecZ_le_iff hsc).mp hle
    exact congrArg (toVecZ sc) (hmax q hqL h1 h2)

private lemma whitePreSet_eq_listSetZ {M : VectorMDP (Fin 2) (Fin 2) 2 4}
    {rZ : Fin 2 → Fin 2 → ℤ × ℤ} {p4 : Fin 2 → Fin 2 → Fin 2 → ℤ}
    (hAv : ∀ s, M.avail s = Set.univ)
    (hR : ∀ t s a, M.reward t s a = ![((rZ s a).1 : ℝ), ((rZ s a).2 : ℝ)])
    (hP : ∀ t s a j, M.transition t s a j = (p4 s a j : ℝ) / 4)
    {sc : ℤ} (hsc : 0 < sc) {t : Fin 3} {u0 u1 : List (ℤ × ℤ)}
    (hu0 : M.whiteSet (M.succEpoch t) 0 = listSetZ sc u0)
    (hu1 : M.whiteSet (M.succEpoch t) 1 = listSetZ sc u1) (s : Fin 2) :
    M.whitePreSet t s = listSetZ (4 * sc) (listPreZ rZ p4 sc u0 u1 s) := by
  ext w
  rw [M.mem_whitePreSet_iff]
  simp only [listSetZ, listPreZ, Set.mem_ofPred_eq, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, v, hv, rfl⟩
    have hv0 : ∃ p0 ∈ u0, v 0 = toVecZ sc p0 := by
      have hmem := hv 0
      rw [hu0] at hmem
      exact hmem
    have hv1 : ∃ p1 ∈ u1, v 1 = toVecZ sc p1 := by
      have hmem := hv 1
      rw [hu1] at hmem
      exact hmem
    obtain ⟨p0, hp0, hv0_eq⟩ := hv0
    obtain ⟨p1, hp1, hv1_eq⟩ := hv1
    have ha : a.1 = 0 ∨ a.1 = 1 := by
      obtain ⟨ax, _⟩ := a
      fin_cases ax <;> simp
    refine ⟨_, ⟨a.1, ha, p0, hp0, p1, hp1, rfl⟩, ?_⟩
    rw [Fin.sum_univ_two, hR t s a.1, hP t s a.1 0, hP t s a.1 1, hv0_eq, hv1_eq, ← add_assoc,
      toVecZ_step hsc]
  · rintro ⟨q, ⟨a, _, p0, hp0, p1, hp1, rfl⟩, rfl⟩
    have ha_mem : a ∈ M.avail s := by rw [hAv s]; trivial
    let v : Fin 2 → Fin 2 → ℝ := fun j ↦ if j = 0 then toVecZ sc p0 else toVecZ sc p1
    refine ⟨⟨a, ha_mem⟩, v, fun j ↦ ?_, ?_⟩
    · fin_cases j
      · change toVecZ sc p0 ∈ M.whiteSet (M.succEpoch t) 0
        rw [hu0]; exact ⟨p0, hp0, rfl⟩
      · change toVecZ sc p1 ∈ M.whiteSet (M.succEpoch t) 1
        rw [hu1]; exact ⟨p1, hp1, rfl⟩
    · rw [Fin.sum_univ_two, hR t s a, hP t s a 0, hP t s a 1]
      dsimp only [v]
      simp only [↓reduceIte, one_ne_zero, ← add_assoc]
      exact (toVecZ_step hsc (rZ s a) p0 p1 (p4 s a 0) (p4 s a 1)).symm

private lemma whiteSet_step_listSetZ (M : VectorMDP (Fin 2) (Fin 2) 2 4)
    {rZ : Fin 2 → Fin 2 → ℤ × ℤ} {p4 : Fin 2 → Fin 2 → Fin 2 → ℤ}
    (hAv : ∀ s, M.avail s = Set.univ)
    (hR : ∀ t s a, M.reward t s a = ![((rZ s a).1 : ℝ), ((rZ s a).2 : ℝ)])
    (hP : ∀ t s a j, M.transition t s a j = (p4 s a j : ℝ) / 4)
    {sc : ℤ} (hsc : 0 < sc) (t : Fin 3) {u0 u1 : List (ℤ × ℤ)}
    (hu0 : M.whiteSet (M.succEpoch t) 0 = listSetZ sc u0)
    (hu1 : M.whiteSet (M.succEpoch t) 1 = listSetZ sc u1) (s : Fin 2) :
    M.whiteSet (M.epochCast t) s = listSetZ (4 * sc) (listMax (listPreZ rZ p4 sc u0 u1 s)) := by
  rw [M.whiteSet_epochCast t s, whitePreSet_eq_listSetZ hAv hR hP hsc hu0 hu1 s,
    maximalElements_listSetZ (by omega)]

private lemma pow4_pos (n : ℕ) : 0 < pow4 n := by
  induction n with
  | zero => decide
  | succ n ih => unfold pow4; omega

private lemma markovExpectedReward_eq_toVecZ_evalMarkovZ {M : VectorMDP (Fin 2) (Fin 2) 2 4}
    {rZ : Fin 2 → Fin 2 → ℤ × ℤ} {p4 : Fin 2 → Fin 2 → Fin 2 → ℤ} {termZ : Fin 2 → ℤ × ℤ}
    (hR : ∀ t s a, M.reward t s a = ![((rZ s a).1 : ℝ), ((rZ s a).2 : ℝ)])
    (hP : ∀ t s a j, M.transition t s a j = (p4 s a j : ℝ) / 4)
    (hTerm : ∀ s, M.terminalReward s = toVecZ (pow4 0) (termZ s)) (π : M.MarkovPolicy) :
    ∀ (r t₀ : ℕ) (ht₀ : t₀ < 4), 3 - t₀ = r → ∀ s : Fin 2,
      M.markovExpectedReward π ⟨t₀, ht₀⟩ s =
        toVecZ (pow4 r) (evalMarkovZ rZ p4 termZ (fun k j ↦ (π k j).1) ⟨t₀, ht₀⟩ s)
  | 0, t₀, ht₀, htr, s => by
    have hteq : t₀ = 3 := by omega
    subst hteq
    change M.markovExpectedReward π M.lastEpoch s = toVecZ (pow4 0) (termZ s)
    rw [M.markovExpectedReward_lastEpoch π s, hTerm s]
  | r + 1, t₀, ht₀, htr, s => by
    have ht1 : t₀ < 3 := by omega
    let t' : Fin 3 := ⟨t₀, ht1⟩
    have heq : (⟨t₀, ht₀⟩ : Fin 4) = M.epochCast t' := rfl
    have hsucc : M.succEpoch t' = ⟨t₀ + 1, by omega⟩ := rfl
    have hr1 : 3 - (t₀ + 1) = r := by omega
    rw [heq, M.markovExpectedReward_step π t' s, Fin.sum_univ_two, hR t' s (π t' s).1,
      hP t' s (π t' s).1 0, hP t' s (π t' s).1 1, hsucc]
    rw [markovExpectedReward_eq_toVecZ_evalMarkovZ hR hP hTerm π r (t₀ + 1) (by omega) hr1 0,
      markovExpectedReward_eq_toVecZ_evalMarkovZ hR hP hTerm π r (t₀ + 1) (by omega) hr1 1,
      ← add_assoc, toVecZ_step (pow4_pos r)]
    have hsc : pow4 (r + 1) = 4 * pow4 r := rfl
    rw [← hsc]
    congr 1
    change _ = evalMarkovAuxZ rZ p4 termZ (fun k j ↦ (π k j).1) (3 - t₀) t₀ s
    rw [htr, evalMarkovAuxZ]
    simp only [ht1, ↓reduceDIte, evalMarkovZ, hr1]
    rfl

end RealEmbedding

section CounterexampleData

/-- Stage reward vector `R_t(s, a) ∈ ℝ^2` for `counterexampleMDP` and `detExampleMDP`. -/
def cexReward (s a : Fin 2) : Fin 2 → ℝ :=
  match s, a with
  | 0, 0 => ![11, -5]
  | 0, 1 => ![9, 5]
  | 1, 0 => ![5, 5]
  | 1, 1 => ![5, -10]

/-- Definitional unfolding of `VectorMDP.cexReward`. -/
lemma cexReward_def (s a : Fin 2) :
    cexReward s a =
      match s, a with
      | 0, 0 => ![11, -5]
      | 0, 1 => ![9, 5]
      | 1, 0 => ![5, 5]
      | 1, 1 => ![5, -10] := rfl

/-- Terminal state reward in `ℝ^2` for `counterexampleMDP` and `detExampleMDP`. -/
def cexTerminalReward (s : Fin 2) : Fin 2 → ℝ :=
  match s with
  | 0 => ![1, 0]
  | 1 => ![0, 1]

/-- Definitional unfolding of `VectorMDP.cexTerminalReward`. -/
lemma cexTerminalReward_def (s : Fin 2) :
    cexTerminalReward s = match s with | 0 => ![1, 0] | 1 => ![0, 1] := rfl

/-- Transition probabilities `p_t(j | s, a)` for `counterexampleMDP`. -/
def cexTransition (s a j : Fin 2) : ℝ :=
  if s = 0 ∧ a = 0 then (if j = 0 then 3 / 4 else 1 / 4) else 1 / 2

/-- Definitional unfolding of `VectorMDP.cexTransition`. -/
lemma cexTransition_def (s a j : Fin 2) :
    cexTransition s a j =
      if s = 0 ∧ a = 0 then (if j = 0 then 3 / 4 else 1 / 4) else 1 / 2 := rfl

private lemma cexReward_eq_int (s a : Fin 2) :
    cexReward s a = ![((cexRZ s a).1 : ℝ), ((cexRZ s a).2 : ℝ)] := by
  fin_cases s <;> fin_cases a <;> norm_num [cexReward, cexRZ]

private lemma cexTerminalReward_eq_toVecZ (s : Fin 2) :
    cexTerminalReward s = toVecZ (pow4 0) (cexTermZ s) := by
  fin_cases s <;> simp [cexTerminalReward, cexTermZ, toVecZ, pow4]

private lemma cexTransition_eq_int (s a j : Fin 2) :
    cexTransition s a j = (cexP4 s a j : ℝ) / 4 := by
  fin_cases s <;> fin_cases a <;> fin_cases j <;> norm_num [cexTransition, cexP4]

/-- Concrete `4`-epoch, `2`-state, `2`-action, `2`-objective stochastic vector MDP exhibiting
infeasibility of a vector in `whiteSet 0 0` under Markovian policies. -/
def counterexampleMDP : VectorMDP (Fin 2) (Fin 2) 2 4 where
  horizon_ge := by omega
  state_nonempty := ⟨0⟩
  avail _ := Set.univ
  avail_compact _ := isCompact_univ
  avail_nonempty _ := Set.univ_nonempty
  reward _ s a := cexReward s a
  reward_continuous _ _ := continuous_of_discreteTopology.continuousOn
  terminalReward s := cexTerminalReward s
  transition _ s a j := cexTransition s a j
  transition_nonneg _ s a j _ := by
    fin_cases s <;> fin_cases a <;> fin_cases j <;> norm_num [cexTransition]
  transition_sum_one _ s a _ := by
    fin_cases s <;> fin_cases a <;> norm_num [cexTransition]
  transition_continuous _ _ _ := continuous_of_discreteTopology.continuousOn

private lemma counterexampleMDP_whiteSet_listSetZ :
    counterexampleMDP.whiteSet 0 0 = listSetZ 64 cexU0Expected := by
  have hR : ∀ t s a, counterexampleMDP.reward t s a =
      ![((cexRZ s a).1 : ℝ), ((cexRZ s a).2 : ℝ)] :=
    fun _ s a ↦ cexReward_eq_int s a
  have hP : ∀ t s a j, counterexampleMDP.transition t s a j = (cexP4 s a j : ℝ) / 4 :=
    fun _ s a j ↦ cexTransition_eq_int s a j
  have h3 : ∀ s, counterexampleMDP.whiteSet 3 s = listSetZ 1 (cexU3 s) := fun s ↦ by
    have hl : (3 : Fin 4) = counterexampleMDP.lastEpoch := rfl
    rw [hl, counterexampleMDP.whiteSet_lastEpoch s]
    ext v
    simp [listSetZ, cexU3, counterexampleMDP, cexTerminalReward_eq_toVecZ s, pow4]
  have h2 : ∀ s, counterexampleMDP.whiteSet 2 s = listSetZ 4 (cexU2 s) := fun s ↦ by
    have hl : (2 : Fin 4) = counterexampleMDP.epochCast 2 := rfl
    rw [hl]
    exact whiteSet_step_listSetZ counterexampleMDP (fun _ ↦ rfl) hR hP (by decide) 2
      (h3 0) (h3 1) s
  have h1 : ∀ s, counterexampleMDP.whiteSet 1 s = listSetZ 16 (cexU1 s) := fun s ↦ by
    have hl : (1 : Fin 4) = counterexampleMDP.epochCast 1 := rfl
    rw [hl]
    exact whiteSet_step_listSetZ counterexampleMDP (fun _ ↦ rfl) hR hP (by decide) 1
      (h2 0) (h2 1) s
  have h0 : (0 : Fin 4) = counterexampleMDP.epochCast 0 := rfl
  rw [h0, whiteSet_step_listSetZ counterexampleMDP (fun _ ↦ rfl) hR hP (by decide) 0
    (h1 0) (h1 1) 0]
  change listSetZ 64 (cexU0 0) = listSetZ 64 cexU0Expected
  rw [cexU0_eq_expected]

/-- Exact evaluation of `counterexampleMDP.whiteSet 0 0` in dyadic rationals (`13` Pareto-efficient
one-step backup vectors). -/
theorem counterexampleMDP_whiteSet_zero_zero :
    counterexampleMDP.whiteSet 0 0 =
      {![1939 / 64, -579 / 64], ![1921 / 64, -497 / 64], ![929 / 32, -105 / 32],
       ![115 / 4, -2], ![221 / 8, 3 / 8], ![875 / 32, 53 / 32], ![857 / 32, 135 / 32],
       ![53 / 2, 11 / 2], ![827 / 32, 213 / 32], ![409 / 16, 127 / 16], ![25, 21 / 2],
       ![385 / 16, 207 / 16], ![47 / 2, 31 / 2]} := by
  rw [counterexampleMDP_whiteSet_listSetZ]
  ext v
  simp only [listSetZ, cexU0Expected, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [toVecZ]
  norm_num

/-- The vector `![1921 / 64, -497 / 64]` belongs to `counterexampleMDP.whiteSet 0 0`. -/
theorem infeasibleVec_mem_whiteSet :
    ![(1921 / 64 : ℝ), -497 / 64] ∈ counterexampleMDP.whiteSet 0 0 := by
  rw [counterexampleMDP_whiteSet_zero_zero]
  simp

private lemma markovReturnSet_eq_evalSet :
    counterexampleMDP.markovReturnSet 0 0 =
      {v | ∃ d : Fin 3 → Fin 2 → Fin 2,
        v = toVecZ 64 (evalMarkovZ cexRZ cexP4 cexTermZ d 0 0)} := by
  have hR : ∀ t s a, counterexampleMDP.reward t s a =
      ![((cexRZ s a).1 : ℝ), ((cexRZ s a).2 : ℝ)] :=
    fun _ s a ↦ cexReward_eq_int s a
  have hP : ∀ t s a j, counterexampleMDP.transition t s a j = (cexP4 s a j : ℝ) / 4 :=
    fun _ s a j ↦ cexTransition_eq_int s a j
  have hTerm : ∀ s, counterexampleMDP.terminalReward s = toVecZ (pow4 0) (cexTermZ s) :=
    cexTerminalReward_eq_toVecZ
  have h64 : pow4 3 = 64 := rfl
  ext v
  rw [counterexampleMDP.mem_markovReturnSet_iff]
  constructor
  · rintro ⟨π, rfl⟩
    refine ⟨fun k j ↦ (π k j).1, ?_⟩
    rw [← h64]
    exact markovExpectedReward_eq_toVecZ_evalMarkovZ (M := counterexampleMDP)
      hR hP hTerm π 3 0 (by omega) rfl 0
  · rintro ⟨d, rfl⟩
    let π : counterexampleMDP.MarkovPolicy := fun k j ↦ ⟨d k j, Set.mem_univ _⟩
    refine ⟨π, ?_⟩
    rw [← h64]
    exact markovExpectedReward_eq_toVecZ_evalMarkovZ (M := counterexampleMDP)
      hR hP hTerm π 3 0 (by omega) rfl 0

/-- No Markovian policy attains `![1921 / 64, -497 / 64]` from state `0` at epoch `0` in
`counterexampleMDP`. -/
theorem infeasibleVec_notMem_markovReturnSet :
    ![(1921 / 64 : ℝ), -497 / 64] ∉ counterexampleMDP.markovReturnSet 0 0 := by
  rw [markovReturnSet_eq_evalSet]
  rintro ⟨d, hd⟩
  have hq : evalMarkovZ cexRZ cexP4 cexTermZ d 0 0 = (1921, -497) := by
    apply toVecZ_inj (sc := 64) (by decide)
    rw [← hd]
    simp only [toVecZ]
    norm_num
  obtain ⟨k, hk, rfl⟩ := exists_lt_64_mkPolicy64 d
  have hmem := List.all_eq_true.mp all64_ne_infeasible k (List.mem_range.mpr hk)
  exact decide_eq_true_eq.mp hmem hq

/-- Markovian backup feasibility (`counterexampleMDP.HasPropertyP`) fails for
`counterexampleMDP`. -/
theorem counterexampleMDP_not_hasPropertyP : ¬ counterexampleMDP.HasPropertyP := by
  intro hP
  have hmem_pre : ![(1921 / 64 : ℝ), -497 / 64] ∈ counterexampleMDP.whitePreSet 0 0 :=
    counterexampleMDP.whiteSet_subset_whitePreSet 0 0 infeasibleVec_mem_whiteSet
  exact infeasibleVec_notMem_markovReturnSet (counterexampleMDP.hasPropertyP_iff.mp hP 0 0 hmem_pre)

private lemma cexEV_attained (p : ℤ × ℤ) (hp : p ∈ cexEVExpected) :
    ∃ d : Fin 3 → Fin 2 → Fin 2, evalMarkovZ cexRZ cexP4 cexTermZ d 0 0 = p := by
  have hex := List.any_eq_true.mp (List.all_eq_true.mp all_cexEV_attained p hp)
  obtain ⟨k, _, hk_eq⟩ := hex
  exact ⟨mkPolicy64 k, decide_eq_true_eq.mp hk_eq⟩

private lemma cexEV_undominated (p : ℤ × ℤ) (hp : p ∈ cexEVExpected)
    (d : Fin 3 → Fin 2 → Fin 2)
    (h1 : p.1 ≤ (evalMarkovZ cexRZ cexP4 cexTermZ d 0 0).1)
    (h2 : p.2 ≤ (evalMarkovZ cexRZ cexP4 cexTermZ d 0 0).2) :
    evalMarkovZ cexRZ cexP4 cexTermZ d 0 0 = p := by
  obtain ⟨k, hk, rfl⟩ := exists_lt_64_mkPolicy64 d
  have hall := List.all_eq_true.mp (List.all_eq_true.mp all_cexEV_undominated p hp) k
    (List.mem_range.mpr hk)
  exact decide_eq_true_eq.mp hall h1 h2

private lemma cexEV_dominates (d : Fin 3 → Fin 2 → Fin 2) :
    evalMarkovZ cexRZ cexP4 cexTermZ d 0 0 ∈ cexEVExpected ∨
      ∃ p ∈ cexEVExpected, p ≠ evalMarkovZ cexRZ cexP4 cexTermZ d 0 0 ∧
        (evalMarkovZ cexRZ cexP4 cexTermZ d 0 0).1 ≤ p.1 ∧
        (evalMarkovZ cexRZ cexP4 cexTermZ d 0 0).2 ≤ p.2 := by
  obtain ⟨k, hk, rfl⟩ := exists_lt_64_mkPolicy64 d
  have hmem := List.all_eq_true.mp all64_dominated_by_cexEV k (List.mem_range.mpr hk)
  exact decide_eq_true_eq.mp hmem

/-- Exact evaluation of `Order.maximalElements (counterexampleMDP.markovReturnSet 0 0)` over all
`64` Markovian policies in exact dyadic rationals (`6` Pareto-efficient vectors). -/
theorem counterexampleMDP_maximalElements_markovReturnSet_zero_zero :
    Order.maximalElements (counterexampleMDP.markovReturnSet 0 0) =
      {![1939 / 64, -579 / 64], ![115 / 4, -2], ![221 / 8, 3 / 8],
       ![53 / 2, 11 / 2], ![25, 21 / 2], ![47 / 2, 31 / 2]} := by
  have hlist : Order.maximalElements (counterexampleMDP.markovReturnSet 0 0) =
      listSetZ 64 cexEVExpected := by
    ext v
    rw [Order.mem_maximalElements_iff, markovReturnSet_eq_evalSet]
    simp only [listSetZ, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨d, rfl⟩, hmax⟩
      rcases cexEV_dominates d with hmem | ⟨p, hp, hne, h1, h2⟩
      · exact ⟨_, hmem, rfl⟩
      · obtain ⟨d', hd'⟩ := cexEV_attained p hp
        have heq := hmax (toVecZ 64 (evalMarkovZ cexRZ cexP4 cexTermZ d' 0 0)) ⟨d', rfl⟩
          (by rw [hd']; exact (toVecZ_le_iff (sc := 64) (by decide)).mpr ⟨h1, h2⟩)
        rw [hd'] at heq
        exact absurd (toVecZ_inj (sc := 64) (by decide) heq) hne
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨d, rfl⟩ := cexEV_attained p hp
      refine ⟨⟨d, rfl⟩, ?_⟩
      rintro y ⟨d', rfl⟩ hle
      obtain ⟨h1, h2⟩ := (toVecZ_le_iff (sc := 64) (by decide)).mp hle
      exact congrArg (toVecZ 64) (cexEV_undominated _ hp d' h1 h2)
  rw [hlist]
  ext v
  simp only [listSetZ, cexEVExpected, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [toVecZ]
  norm_num

/-- In `counterexampleMDP`, `counterexampleMDP.whiteSet 0 0` differs from
`Order.maximalElements (counterexampleMDP.markovReturnSet 0 0)`. -/
theorem counterexampleMDP_whiteSet_ne_maximalElements_markovReturnSet :
    counterexampleMDP.whiteSet 0 0 ≠
      Order.maximalElements (counterexampleMDP.markovReturnSet 0 0) := by
  intro heq
  have hmem := infeasibleVec_mem_whiteSet
  rw [heq] at hmem
  exact infeasibleVec_notMem_markovReturnSet hmem.1

/-- Existence of a finite-horizon `VectorMDP` whose `whiteSet` disagrees with
`Order.maximalElements` of its Markovian return set `markovReturnSet`. -/
theorem white1982_conjecture_disproof :
    ∃ (S A : Type) (m N : ℕ) (_ : Fintype S) (_ : TopologicalSpace A)
      (M : VectorMDP S A m N) (t : Fin N) (s : S),
      M.whiteSet t s ≠ Order.maximalElements (M.markovReturnSet t s) :=
  ⟨Fin 2, Fin 2, 2, 4, inferInstance, inferInstance, counterexampleMDP, 0, 0,
    counterexampleMDP_whiteSet_ne_maximalElements_markovReturnSet⟩

/-- Exact evaluation of `Order.maximalElements (counterexampleMDP.historyReturnSet 0 (fun _ ↦ 0))`
over state-history policies, matching the `13`-element set `counterexampleMDP.whiteSet 0 0`. -/
theorem counterexampleMDP_maximalElements_historyReturnSet_zero_zero :
    Order.maximalElements (counterexampleMDP.historyReturnSet 0 (fun _ ↦ 0)) =
      {![1939 / 64, -579 / 64], ![1921 / 64, -497 / 64], ![929 / 32, -105 / 32],
       ![115 / 4, -2], ![221 / 8, 3 / 8], ![875 / 32, 53 / 32], ![857 / 32, 135 / 32],
       ![53 / 2, 11 / 2], ![827 / 32, 213 / 32], ![409 / 16, 127 / 16], ![25, 21 / 2],
       ![385 / 16, 207 / 16], ![47 / 2, 31 / 2]} := by
  have h := counterexampleMDP.whiteSet_eq_maximalElements_historyReturnSet 0 (fun _ ↦ 0)
  rw [← h]
  exact counterexampleMDP_whiteSet_zero_zero

end CounterexampleData

section DeterministicExample

/-- Deterministic transition kernel for `detExampleMDP`: action `0` moves deterministically to
state `0`, and action `1` moves deterministically to state `1`. -/
def detExampleTransition (_ a j : Fin 2) : ℝ :=
  if j = a then 1 else 0

/-- Definitional unfolding of `VectorMDP.detExampleTransition`. -/
lemma detExampleTransition_def (s a j : Fin 2) :
    detExampleTransition s a j = if j = a then 1 else 0 := rfl

private lemma detExampleTransition_eq_int (s a j : Fin 2) :
    detExampleTransition s a j = (detP4 s a j : ℝ) / 4 := by
  fin_cases a <;> fin_cases j <;> norm_num [detExampleTransition, detP4]

/-- Concrete `4`-epoch, `2`-state, `2`-action, `2`-objective deterministic vector MDP sharing
the reward structure of `counterexampleMDP`. -/
def detExampleMDP : VectorMDP (Fin 2) (Fin 2) 2 4 where
  horizon_ge := by omega
  state_nonempty := ⟨0⟩
  avail _ := Set.univ
  avail_compact _ := isCompact_univ
  avail_nonempty _ := Set.univ_nonempty
  reward _ s a := cexReward s a
  reward_continuous _ _ := continuous_of_discreteTopology.continuousOn
  terminalReward s := cexTerminalReward s
  transition _ s a j := detExampleTransition s a j
  transition_nonneg _ s a j _ := by
    fin_cases a <;> fin_cases j <;> norm_num [detExampleTransition]
  transition_sum_one _ s a _ := by
    fin_cases a <;> norm_num [detExampleTransition]
  transition_continuous _ _ _ := continuous_of_discreteTopology.continuousOn

/-- `detExampleMDP` has deterministic transition dynamics (`detExampleMDP.IsDeterministic`). -/
theorem detExampleMDP_isDeterministic : detExampleMDP.IsDeterministic := by
  intro _ s a
  refine ⟨a.1, ?_⟩
  change detExampleTransition s a.1 a.1 = 1
  simp [detExampleTransition]

/-- Exact evaluation of `detExampleMDP.whiteSet 0 0` (`4` Pareto-efficient vectors). -/
theorem detExampleMDP_whiteSet_zero_zero :
    detExampleMDP.whiteSet 0 0 = {![34, -15], ![31, -4], ![26, 5], ![23, 16]} := by
  have hR : ∀ t s a, detExampleMDP.reward t s a =
      ![((cexRZ s a).1 : ℝ), ((cexRZ s a).2 : ℝ)] :=
    fun _ s a ↦ cexReward_eq_int s a
  have hP : ∀ t s a j, detExampleMDP.transition t s a j = (detP4 s a j : ℝ) / 4 :=
    fun _ s a j ↦ detExampleTransition_eq_int s a j
  have h3 : ∀ s, detExampleMDP.whiteSet 3 s = listSetZ 1 (detU3 s) := fun s ↦ by
    have hl : (3 : Fin 4) = detExampleMDP.lastEpoch := rfl
    rw [hl, detExampleMDP.whiteSet_lastEpoch s]
    ext v
    simp [listSetZ, detU3, detExampleMDP, cexTerminalReward_eq_toVecZ s, pow4]
  have h2 : ∀ s, detExampleMDP.whiteSet 2 s = listSetZ 4 (detU2 s) := fun s ↦ by
    have hl : (2 : Fin 4) = detExampleMDP.epochCast 2 := rfl
    rw [hl]
    exact whiteSet_step_listSetZ detExampleMDP (fun _ ↦ rfl) hR hP (by decide) 2
      (h3 0) (h3 1) s
  have h1 : ∀ s, detExampleMDP.whiteSet 1 s = listSetZ 16 (detU1 s) := fun s ↦ by
    have hl : (1 : Fin 4) = detExampleMDP.epochCast 1 := rfl
    rw [hl]
    exact whiteSet_step_listSetZ detExampleMDP (fun _ ↦ rfl) hR hP (by decide) 1
      (h2 0) (h2 1) s
  have h0 : (0 : Fin 4) = detExampleMDP.epochCast 0 := rfl
  have hlist : detExampleMDP.whiteSet 0 0 = listSetZ 64 detU0Expected := by
    rw [h0, whiteSet_step_listSetZ detExampleMDP (fun _ ↦ rfl) hR hP (by decide) 0
      (h1 0) (h1 1) 0]
    change listSetZ 64 (detU0 0) = listSetZ 64 detU0Expected
    rw [detU0_eq_expected]
  rw [hlist]
  ext v
  simp only [listSetZ, detU0Expected, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [toVecZ]
  norm_num

/-- Exact evaluation of `Order.maximalElements (detExampleMDP.markovReturnSet 0 0)` for
`detExampleMDP`. -/
theorem detExampleMDP_maximalElements_markovReturnSet_zero_zero :
    Order.maximalElements (detExampleMDP.markovReturnSet 0 0) =
      {![34, -15], ![31, -4], ![26, 5], ![23, 16]} := by
  rw [← detExampleMDP_isDeterministic.whiteSet_eq_maximalElements_markovReturnSet 0 0]
  exact detExampleMDP_whiteSet_zero_zero

/-- Exact evaluation of `Order.maximalElements (detExampleMDP.historyReturnSet 0 (fun _ ↦ 0))`
for `detExampleMDP`. -/
theorem detExampleMDP_maximalElements_historyReturnSet_zero_zero :
    Order.maximalElements (detExampleMDP.historyReturnSet 0 (fun _ ↦ 0)) =
      {![34, -15], ![31, -4], ![26, 5], ![23, 16]} := by
  have h := detExampleMDP_isDeterministic.maximalElements_markovReturnSet_eq_historyReturnSet 0
  change Order.maximalElements (detExampleMDP.markovReturnSet 0 0) =
    Order.maximalElements (detExampleMDP.historyReturnSet 0 (fun _ ↦ 0)) at h
  rw [← h]
  exact detExampleMDP_maximalElements_markovReturnSet_zero_zero

end DeterministicExample

end

end VectorMDP

end ProbabilityTheory
