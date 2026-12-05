module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2312_11446.TwoRecursiveTCM

import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Recurrences for 2-Recursive Weights, Greedy Construction, and Small-`m` Values

This module formalizes Section 5.1, the greedy construction and Lemma 5.2 of Section 5.2, and the
exact small-`m` table values (`m = 1..8` at `α = 2`, plus `H_2(4, α)` for arbitrary real `α`) from
Wallace Peaslee, Attila Sali, and Jun Yan, *An intermediate case of exponential multivalued
forbidden matrix configuration* (`arXiv:2312.11446v1`), under standard Lean axioms.

## Main declarations

- `normTwoRecWeight`, `maxTwoRecWeight_recurrence`, `normTwoRecWeight_recurrence`,
  `maxTwoRecWeight_ge_split`, `exists_split_maxTwoRecWeight`, `mul_normTwoRecWeight_ge_split`,
  `normTwoRecWeight_ge_split`, `exists_split_normTwoRecWeight`: normalized 2-recursive weight
  `h_2(m, α)` and Lemma 5.1 (`hrbrecurrence`).
- `dyadicExp`, `dyadicExp_spec`, `dyadicExp_unique`: unique dyadic split exponent `k(m)` for
  `3 ≤ m` satisfying `2 ^ k + 2 ^ (k - 1) ≤ m < 2 ^ k + 2 ^ (k + 1)`.
- `greedyTwoRecTCM`, `greedyTwoRecTCM_isTwoRecursive`, `barTwoRecWeight`, `barNormWeight`,
  `barTwoRecWeight_recurrence`, `barNormWeight_recurrence`: explicit greedy 2-recursive TCM `G(m)`,
  weights `H̄_2(m, α)` and `h̄_2(m, α)`, and Equation (7) (`h2barrecurrence`).
- `dyadicSum`, `dyadicSum_eq_sum_Icc`, `barNormWeight_pow_two`: dyadic partial sums `g(k, α)` and
  Lemma 5.2 (`2knice`).
- `maxTwoRecWeight_four`, `maxTwoRecWeight_two_val_*`, `normTwoRecWeight_two_val_*`: exact values
  of `H_2(4, α)` (`α : ℝ`) and `H_2(m, 2)`, `h_2(m, 2)` for `m = 1..8`.
- `maxTwoRecWeight_recurrence_neg_counterexample`,
  `normTwoRecWeight_recurrence_neg_counterexample`: negative-`α` counterexamples showing why `0 ≤ α`
  and `0 < α` are needed in Lemma 5.1.

## Source correspondence

- Lemma 5.1 (`hrbrecurrence`, `mainr_3.tex`): `maxTwoRecWeight_recurrence`,
  `normTwoRecWeight_recurrence`.
- Section 5.2 (`lowerboundconstruction`, Eq. (7), Lemma 5.2 `2knice`): `greedyTwoRecTCM`,
  `barNormWeight_recurrence`, `barNormWeight_pow_two`.
- Section 5.3 table (`h2exact`, `mainr_3.tex`): `maxTwoRecWeight_two_val_one` through
  `maxTwoRecWeight_two_val_eight`.

## Formalization Notes

- Lemma 5.1 (`hrbrecurrence`, `arXiv:2312.11446v1`, p. 19) omits `0 ≤ α` on the `H_2(m, α)`
  recurrence and `0 < α` on the `h_2(m, α)` recurrence: multiplying sub-problem upper bounds by
  `α ^ (m - m')` fails when `α < 0` (`maxTwoRecWeight_recurrence_neg_counterexample` at
  `m = 5, α = -3`), and dividing by `m α ^ m` flips the maximum when `m` is odd and `α < 0`
  (`normTwoRecWeight_recurrence_neg_counterexample` at `m = 5, α = -1`). All applications in the
  paper satisfy `α > 1`.
-/

public section

open Set Finset

namespace Papers.arxiv_2312_11446

/-! ### Normalized 2-recursive weight and Lemma 5.1 (`hrbrecurrence`) -/

section Recurrence

/-- The normalized extremal 2-recursive weight `h_2(m, α) = 2 H_2(m, α) / (m α^m)`. -/
noncomputable def normTwoRecWeight (m : ℕ) (α : ℝ) : ℝ :=
  2 * maxTwoRecWeight m α / ((m : ℝ) * α ^ m)

theorem normTwoRecWeight_def (m : ℕ) (α : ℝ) :
    normTwoRecWeight m α = 2 * maxTwoRecWeight m α / ((m : ℝ) * α ^ m) := by rfl

@[simp]
theorem normTwoRecWeight_zero (α : ℝ) : normTwoRecWeight 0 α = 0 := by
  simp [normTwoRecWeight]

@[simp]
theorem normTwoRecWeight_one (α : ℝ) : normTwoRecWeight 1 α = 0 := by
  simp [normTwoRecWeight]

theorem normTwoRecWeight_two {α : ℝ} (hα : α ≠ 0) :
    normTwoRecWeight 2 α = 1 / α ^ 2 := by
  rw [normTwoRecWeight_def, maxTwoRecWeight_two]
  norm_num
  field_simp [hα]

theorem normTwoRecWeight_three (α : ℝ) :
    normTwoRecWeight 3 α = 2 * (α + 2) / (3 * α ^ 3) := by
  rw [normTwoRecWeight_def, maxTwoRecWeight_three]; norm_num

theorem maxTwoRecWeight_nonneg (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ maxTwoRecWeight m α := by
  obtain ⟨G, _, hG⟩ := exists_extremal_twoRecursive m α
  exact hG ▸ G.tcmWeight_nonneg hα

theorem normTwoRecWeight_nonneg (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ normTwoRecWeight m α := by
  rw [normTwoRecWeight_def]
  exact div_nonneg (mul_nonneg (by positivity) (maxTwoRecWeight_nonneg m hα))
    (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hα m))

private def finSplitLeft (m a : ℕ) : Set (Fin m) := {i : Fin m | i.1 < a}

private def finSplitRight (m a : ℕ) : Set (Fin m) := {i : Fin m | a ≤ i.1}

private lemma finSplit_disjoint (m a : ℕ) : Disjoint (finSplitLeft m a) (finSplitRight m a) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ Nat.not_le_of_lt h1 h2

private lemma finSplit_union (m a : ℕ) : finSplitLeft m a ∪ finSplitRight m a = Set.univ := by
  ext i; simp only [Set.mem_union, finSplitLeft, finSplitRight, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  exact lt_or_ge i.1 a

private def finSplitLeftEquiv {m a : ℕ} (ha : a ≤ m) : finSplitLeft m a ≃ Fin a where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, lt_of_lt_of_le y.2 ha⟩, y.2⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl

private def finSplitRightEquiv {m a : ℕ} (ha : a ≤ m) : finSplitRight m a ≃ Fin (m - a) where
  toFun x := ⟨x.1.1 - a, by have h1 := x.1.2; have h2 : a ≤ x.1.1 := x.2; omega⟩
  invFun y := ⟨⟨a + y.1, by have hy := y.2; omega⟩, Nat.le_add_right a y.1⟩
  left_inv x := by ext; dsimp; have h2 : a ≤ x.1.1 := x.2; omega
  right_inv y := by ext; dsimp; omega

private lemma joinTwoRec_eq_of_split {V : Type*} {G : TCM V}
    {V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ)
    (hl : ∀ T hT u v w, u ∈ T → v ∈ T → w ∈ T → u ∈ V₁ → v ∈ V₁ → w ∈ V₂ → u ≠ v →
      G.choice T hT = s(u, v))
    (hr : ∀ T hT u v w, u ∈ T → v ∈ T → w ∈ T → u ∈ V₁ → v ∈ V₂ → w ∈ V₂ → v ≠ w →
      G.choice T hT = s(v, w)) :
    G = TCM.joinTwoRec V₁ V₂ hdisj huniv (G.restrict V₁) (G.restrict V₂) := by
  classical
  let J := TCM.joinTwoRec V₁ V₂ hdisj huniv (G.restrict V₁) (G.restrict V₂)
  refine TCM.ext fun T hT ↦ ?_
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
  have hmem (z : V) : z ∈ V₁ ∨ z ∈ V₂ := by simpa [← huniv] using Set.mem_univ z
  have hsub (S : Set V) [DecidablePred (· ∈ S)] (hS : ∀ v ∈ ({a, b, c} : Finset V), v ∈ S)
      (hres : J.restrict S = G.restrict S) : G.choice {a, b, c} hT = J.choice {a, b, c} hT := by
    let T' : Finset S := ({a, b, c} : Finset V).subtype (· ∈ S)
    have hm : T'.map (Function.Embedding.subtype (· ∈ S)) = {a, b, c} := by
      ext v; simp only [T', Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hS v hv, hv⟩⟩
    have hT' : T'.card = 3 := by
      rw [← Finset.card_map (Function.Embedding.subtype (· ∈ S)), hm]; exact hT
    have h1 := G.map_comap_choice (Function.Embedding.subtype (· ∈ S)) T' hT'
    have h2 := J.map_comap_choice (Function.Embedding.subtype (· ∈ S)) T' hT'
    have hEq : (G.restrict S).choice T' hT' = (J.restrict S).choice T' hT' := by rw [hres]
    have hmap := congrArg (Sym2.map (Function.Embedding.subtype (· ∈ S))) hEq
    rw [h1, h2] at hmap
    simpa [hm] using hmap
  rcases hmem a with ha1 | ha2 <;> rcases hmem b with hb1 | hb2 <;> rcases hmem c with hc1 | hc2
  · exact hsub V₁ (fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption)
      (TCM.restrict_joinTwoRec_left V₁ V₂ hdisj huniv _ _)
  · exact (hl _ hT a b c (by simp) (by simp) (by simp) ha1 hb1 hc2 hab).trans
      (TCM.joinTwoRec_choice_left V₁ V₂ hdisj huniv _ _ hT (by simp) (by simp) (by simp)
        ha1 hb1 hc2 hab).symm
  · exact (hl _ hT a c b (by simp) (by simp) (by simp) ha1 hc1 hb2 hac).trans
      (TCM.joinTwoRec_choice_left V₁ V₂ hdisj huniv _ _ hT (by simp) (by simp) (by simp)
        ha1 hc1 hb2 hac).symm
  · exact (hr _ hT a b c (by simp) (by simp) (by simp) ha1 hb2 hc2 hbc).trans
      (TCM.joinTwoRec_choice_right V₁ V₂ hdisj huniv _ _ hT (by simp) (by simp) (by simp)
        ha1 hb2 hc2 hbc).symm
  · exact (hl _ hT b c a (by simp) (by simp) (by simp) hb1 hc1 ha2 hbc).trans
      (TCM.joinTwoRec_choice_left V₁ V₂ hdisj huniv _ _ hT (by simp) (by simp) (by simp)
        hb1 hc1 ha2 hbc).symm
  · exact (hr _ hT b a c (by simp) (by simp) (by simp) hb1 ha2 hc2 hac).trans
      (TCM.joinTwoRec_choice_right V₁ V₂ hdisj huniv _ _ hT (by simp) (by simp) (by simp)
        hb1 ha2 hc2 hac).symm
  · exact (hr _ hT c a b (by simp) (by simp) (by simp) hc1 ha2 hb2 hab).trans
      (TCM.joinTwoRec_choice_right V₁ V₂ hdisj huniv _ _ hT (by simp) (by simp) (by simp)
        hc1 ha2 hb2 hab).symm
  · exact hsub V₂ (fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> assumption)
      (TCM.restrict_joinTwoRec_right V₁ V₂ hdisj huniv _ _)

/-- Lower bound on `H_2(m, α)` from any nontrivial split `a + b = m` (`1 ≤ a`, `1 ≤ b`). -/
theorem maxTwoRecWeight_ge_split {m a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = m)
    (α : ℝ) :
    maxTwoRecWeight a α * α ^ b + maxTwoRecWeight b α * α ^ a + (a : ℝ) * (b : ℝ) ≤
      maxTwoRecWeight m α := by
  classical
  have hm3 : 2 ≤ m := by omega
  by_cases hm_eq : m = 2
  · have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    subst hm_eq ha1 hb1; simp
  · have hm : 3 ≤ m := by omega
    have hale : a ≤ m := by omega
    have hbm : m - a = b := by omega
    obtain ⟨G₁, hG₁rec, hG₁w⟩ := exists_extremal_twoRecursive a α
    obtain ⟨G₂, hG₂rec, hG₂w⟩ := exists_extremal_twoRecursive b α
    let e₁ : finSplitLeft m a ≃ Fin a := finSplitLeftEquiv hale
    let e₂ : finSplitRight m a ≃ Fin b := hbm ▸ finSplitRightEquiv hale
    let H₁ : TCM (finSplitLeft m a) := G₁.comap e₁.toEmbedding
    let H₂ : TCM (finSplitRight m a) := G₂.comap e₂.toEmbedding
    have hV₁ : (finSplitLeft m a).Nonempty := ⟨⟨0, by omega⟩, by simp [finSplitLeft]; omega⟩
    have hV₂ : (finSplitRight m a).Nonempty := ⟨⟨a, by omega⟩, by simp [finSplitRight]⟩
    let G := TCM.joinTwoRec (finSplitLeft m a) (finSplitRight m a)
      (finSplit_disjoint m a) (finSplit_union m a) H₁ H₂
    have hGrec : G.IsTwoRecursive :=
      TCM.isTwoRecursive_joinTwoRec (by simpa using hm) _ _ hV₁ hV₂
        (finSplit_disjoint m a) (finSplit_union m a) H₁ H₂
        ((TCM.isTwoRecursive_comap_equiv e₁ G₁).mpr hG₁rec)
        ((TCM.isTwoRecursive_comap_equiv e₂ G₂).mpr hG₂rec)
    have hc1 : Fintype.card (finSplitLeft m a) = a := by
      simpa using Fintype.card_congr e₁
    have hc2 : Fintype.card (finSplitRight m a) = b := by
      simpa using Fintype.card_congr e₂
    have hw : G.tcmWeight α =
        maxTwoRecWeight a α * α ^ b + maxTwoRecWeight b α * α ^ a + (a : ℝ) * (b : ℝ) := by
      rw [TCM.tcmWeight_joinTwoRec, hc1, hc2, TCM.tcmWeight_comap_equiv e₁,
        TCM.tcmWeight_comap_equiv e₂, hG₁w, hG₂w]
    exact hw ▸ tcmWeight_le_maxTwoRecWeight hGrec α

/-- Existence of an optimal split `a + b = m` (`1 ≤ b ≤ a`) achieving `H_2(m, α)` for `3 ≤ m` and
`0 ≤ α`. -/
theorem exists_split_maxTwoRecWeight {m : ℕ} (hm : 3 ≤ m) {α : ℝ} (hα : 0 ≤ α) :
    ∃ a b : ℕ, 1 ≤ b ∧ b ≤ a ∧ a + b = m ∧
      maxTwoRecWeight m α =
        maxTwoRecWeight a α * α ^ b + maxTwoRecWeight b α * α ^ a + (a : ℝ) * (b : ℝ) := by
  classical
  obtain ⟨G, hGrec, hGw⟩ := exists_extremal_twoRecursive m α
  obtain ⟨V₁, V₂, hV₁, hV₂, hdisj, huniv, hrec₁, hrec₂, hl, hr⟩ :=
    (TCM.isTwoRecursive_iff G (by simpa using hm)).mp hGrec
  have hGeq := joinTwoRec_eq_of_split (V₁ := (V₁ : Set (Fin m))) (V₂ := (V₂ : Set (Fin m)))
    (by simpa [Finset.disjoint_coe] using hdisj)
    (by ext x; simpa using (huniv ▸ Finset.mem_univ x : x ∈ V₁ ∪ V₂)) hl hr
  let p := V₁.card
  let q := V₂.card
  have hp : 1 ≤ p := Finset.card_pos.mpr hV₁
  have hq : 1 ≤ q := Finset.card_pos.mpr hV₂
  have hpq : p + q = m := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hu
    exact hu.symm
  have hc1 : Fintype.card (V₁ : Set (Fin m)) = p := Fintype.card_coe V₁
  have hc2 : Fintype.card (V₂ : Set (Fin m)) = q := Fintype.card_coe V₂
  have hw1 : (G.restrict (V₁ : Set (Fin m))).tcmWeight α ≤ maxTwoRecWeight p α := by
    rw [← hc1]; exact tcmWeight_le_maxTwoRecWeight_of_card hrec₁ α
  have hw2 : (G.restrict (V₂ : Set (Fin m))).tcmWeight α ≤ maxTwoRecWeight q α := by
    rw [← hc2]; exact tcmWeight_le_maxTwoRecWeight_of_card hrec₂ α
  have hub : maxTwoRecWeight m α ≤
      maxTwoRecWeight p α * α ^ q + maxTwoRecWeight q α * α ^ p + (p : ℝ) * (q : ℝ) := by
    rw [← hGw]
    have hJw := congrArg (fun H : TCM (Fin m) ↦ H.tcmWeight α) hGeq
    rw [TCM.tcmWeight_joinTwoRec, hc1, hc2] at hJw
    rw [hJw]
    have h1 := mul_le_mul_of_nonneg_right hw1 (pow_nonneg hα q)
    have h2 := mul_le_mul_of_nonneg_right hw2 (pow_nonneg hα p)
    linarith
  have heq : maxTwoRecWeight m α =
      maxTwoRecWeight p α * α ^ q + maxTwoRecWeight q α * α ^ p + (p : ℝ) * (q : ℝ) :=
    le_antisymm hub (maxTwoRecWeight_ge_split hp hq hpq α)
  rcases le_total q p with hqp | hpq_le
  · exact ⟨p, q, hq, hqp, hpq, heq⟩
  · refine ⟨q, p, hp, hpq_le, by omega, ?_⟩
    linarith

/-- **Lemma 5.1 (`hrbrecurrence`, unnormalized)**: recurrence relation for `H_2(m, α)` when
`3 ≤ m` and `0 ≤ α`. -/
theorem maxTwoRecWeight_recurrence {m : ℕ} (hm : 3 ≤ m) {α : ℝ} (hα : 0 ≤ α) :
    maxTwoRecWeight m α =
      (Finset.Icc 1 (m - 1)).sup' (by simp; omega) fun a ↦
        maxTwoRecWeight a α * α ^ (m - a) + maxTwoRecWeight (m - a) α * α ^ a +
          (a : ℝ) * ((m - a : ℕ) : ℝ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, b, hb, _, hab, heq⟩ := exists_split_maxTwoRecWeight hm hα
    have ha_mem : a ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hbm : m - a = b := by omega
    refine (le_of_eq (by rw [heq, ← hbm])).trans ?_
    exact Finset.le_sup' (f := fun x ↦
      maxTwoRecWeight x α * α ^ (m - x) + maxTwoRecWeight (m - x) α * α ^ x +
        (x : ℝ) * ((m - x : ℕ) : ℝ)) ha_mem
  · rw [Finset.sup'_le_iff]
    intro a ha
    rw [Finset.mem_Icc] at ha
    exact maxTwoRecWeight_ge_split ha.1 (by omega) (by omega) α

/-- Lower bound on `m * h_2(m, α)` from any nontrivial split `a + b = m` (`1 ≤ a`, `1 ≤ b`,
`0 < α`). -/
theorem mul_normTwoRecWeight_ge_split {m a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = m)
    {α : ℝ} (hα : 0 < α) :
    (a : ℝ) * normTwoRecWeight a α + (b : ℝ) * normTwoRecWeight b α +
      2 * (a : ℝ) * (b : ℝ) / α ^ m ≤ (m : ℝ) * normTwoRecWeight m α := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have hpow_pos : 0 < α ^ m := pow_pos hα m
  have hrec := maxTwoRecWeight_ge_split ha hb hab α
  have hmul : 2 * (maxTwoRecWeight a α * α ^ b + maxTwoRecWeight b α * α ^ a + (a : ℝ) * (b : ℝ)) /
      α ^ m ≤ 2 * maxTwoRecWeight m α / α ^ m :=
    div_le_div_of_nonneg_right (by linarith) hpow_pos.le
  have hLHS : 2 * (maxTwoRecWeight a α * α ^ b + maxTwoRecWeight b α * α ^ a + (a : ℝ) * (b : ℝ)) /
      α ^ m = (a : ℝ) * normTwoRecWeight a α + (b : ℝ) * normTwoRecWeight b α +
        2 * (a : ℝ) * (b : ℝ) / α ^ m := by
    rw [normTwoRecWeight_def, normTwoRecWeight_def, ← hab, pow_add]
    field_simp [ha_ne, hb_ne, hα_ne]
  have hRHS : 2 * maxTwoRecWeight m α / α ^ m = (m : ℝ) * normTwoRecWeight m α := by
    rw [normTwoRecWeight_def]
    field_simp [hm_ne, hα_ne]
  rwa [hLHS, hRHS] at hmul

/-- Lower bound on `h_2(m, α)` from any nontrivial split `a + b = m` (`1 ≤ a`, `1 ≤ b`, `0 < α`). -/
theorem normTwoRecWeight_ge_split {m a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = m)
    {α : ℝ} (hα : 0 < α) :
    (a : ℝ) * normTwoRecWeight a α / m + (b : ℝ) * normTwoRecWeight b α / m +
      2 * (a : ℝ) * (b : ℝ) / ((m : ℝ) * α ^ m) ≤ normTwoRecWeight m α := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h := div_le_div_of_nonneg_right (mul_normTwoRecWeight_ge_split ha hb hab hα) hm_pos.le
  have hRHS : (m : ℝ) * normTwoRecWeight m α / (m : ℝ) = normTwoRecWeight m α :=
    mul_div_cancel_left₀ _ hm_pos.ne'
  rw [hRHS] at h
  refine le_trans (le_of_eq ?_) h
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  field_simp [hm_ne]

/-- Existence of an optimal split `a + b = m` (`1 ≤ b ≤ a`) achieving `h_2(m, α)` for `3 ≤ m` and
`0 < α`. -/
theorem exists_split_normTwoRecWeight {m : ℕ} (hm : 3 ≤ m) {α : ℝ} (hα : 0 < α) :
    ∃ a b : ℕ, 1 ≤ b ∧ b ≤ a ∧ a + b = m ∧
      normTwoRecWeight m α =
        (a : ℝ) * normTwoRecWeight a α / m + (b : ℝ) * normTwoRecWeight b α / m +
          2 * (a : ℝ) * (b : ℝ) / ((m : ℝ) * α ^ m) := by
  obtain ⟨a, b, hb, hba, hab, heq⟩ := exists_split_maxTwoRecWeight hm hα.le
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hα_ne : α ≠ 0 := hα.ne'
  refine ⟨a, b, hb, hba, hab, ?_⟩
  rw [normTwoRecWeight_def, normTwoRecWeight_def, normTwoRecWeight_def, heq, ← hab, pow_add]
  push_cast
  field_simp [ha_ne, hb_ne, hm_ne, hα_ne]

/-- **Lemma 5.1 (`hrbrecurrence`, normalized)**: recurrence relation for `h_2(m, α)` when
`3 ≤ m` and `0 < α`. -/
theorem normTwoRecWeight_recurrence {m : ℕ} (hm : 3 ≤ m) {α : ℝ} (hα : 0 < α) :
    normTwoRecWeight m α =
      (Finset.Icc 1 (m - 1)).sup' (by simp; omega) fun a ↦
        (a : ℝ) * normTwoRecWeight a α / m +
          ((m - a : ℕ) : ℝ) * normTwoRecWeight (m - a) α / m +
          2 * (a : ℝ) * ((m - a : ℕ) : ℝ) / ((m : ℝ) * α ^ m) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, b, hb, _, hab, heq⟩ := exists_split_normTwoRecWeight hm hα
    have ha_mem : a ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hbm : m - a = b := by omega
    refine (le_of_eq (by rw [heq, ← hbm])).trans ?_
    exact Finset.le_sup' (f := fun (x : ℕ) ↦
      (x : ℝ) * normTwoRecWeight x α / m +
        ((m - x : ℕ) : ℝ) * normTwoRecWeight (m - x) α / m +
        2 * (x : ℝ) * ((m - x : ℕ) : ℝ) / ((m : ℝ) * α ^ m)) ha_mem
  · rw [Finset.sup'_le_iff]
    intro a ha
    rw [Finset.mem_Icc] at ha
    exact normTwoRecWeight_ge_split ha.1 (by omega) (by omega) hα

end Recurrence

/-! ### Greedy 2-recursive construction `G(m)` and Lemma 5.2 (`2knice`) -/

section GreedyConstruction

/-- For `3 ≤ m`, `dyadicExp m` (`k(m)` in Section 5.2) is the unique exponent `k` satisfying
`2 ^ k + 2 ^ (k - 1) ≤ m < 2 ^ k + 2 ^ (k + 1)`. -/
def dyadicExp (m : ℕ) : ℕ :=
  Nat.log 2 (m / 3) + 1

theorem dyadicExp_def (m : ℕ) : dyadicExp m = Nat.log 2 (m / 3) + 1 := by rfl

theorem one_le_dyadicExp (m : ℕ) : 1 ≤ dyadicExp m := Nat.le_add_left 1 _

theorem dyadicExp_spec {m : ℕ} (hm : 3 ≤ m) :
    2 ^ dyadicExp m + 2 ^ (dyadicExp m - 1) ≤ m ∧
      m < 2 ^ dyadicExp m + 2 ^ (dyadicExp m + 1) := by
  set l := Nat.log 2 (m / 3)
  have hm3 : m / 3 ≠ 0 := by omega
  have hlo : 2 ^ l ≤ m / 3 := Nat.pow_log_le_self 2 hm3
  have hhi : m / 3 < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by decide) (m / 3)
  have heq : dyadicExp m = l + 1 := rfl
  rw [heq]
  have hp1 : 2 ^ (l + 1) = 2 * 2 ^ l := by ring
  have hp2 : 2 ^ (l + 1 + 1) = 4 * 2 ^ l := by ring
  simp only [Nat.add_sub_cancel, hp1, hp2]
  omega

theorem dyadicExp_unique {m k : ℕ} (hm : 3 ≤ m)
    (hlo : 2 ^ k + 2 ^ (k - 1) ≤ m) (hhi : m < 2 ^ k + 2 ^ (k + 1)) :
    k = dyadicExp m := by
  rcases k with _ | l
  · norm_num at hhi; omega
  · have hp1 : 2 ^ (l + 1) + 2 ^ l = 3 * 2 ^ l := by ring
    have hp2 : 2 ^ (l + 1) + 2 ^ (l + 2) = 3 * 2 ^ (l + 1) := by ring
    rw [Nat.add_sub_cancel, hp1] at hlo
    rw [hp2] at hhi
    have hlog : Nat.log 2 (m / 3) = l :=
      Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩) |>.mpr ⟨by omega, by omega⟩
    rw [dyadicExp_def, hlog]

theorem two_pow_dyadicExp_lt {m : ℕ} (hm : 3 ≤ m) : 2 ^ dyadicExp m < m := by
  have hspec := (dyadicExp_spec hm).1
  have hpos : 1 ≤ 2 ^ (dyadicExp m - 1) := Nat.one_le_pow _ 2 (by decide)
  omega

theorem sub_two_pow_dyadicExp_lt {m : ℕ} (hm : 3 ≤ m) : m - 2 ^ dyadicExp m < m := by
  have hlt := two_pow_dyadicExp_lt hm
  have hpos : 1 ≤ 2 ^ dyadicExp m := Nat.one_le_pow _ 2 (by decide)
  omega

/-- The explicit greedy 2-recursive triangular choice multigraph `G(m)` on `Fin m` from Section 5.2,
splitting `[m]` into `[2^{k(m)}]` and `[m] \ [2^{k(m)}]` for `3 ≤ m`. -/
noncomputable def greedyTwoRecTCM : (m : ℕ) → TCM (Fin m)
  | m =>
    if hm : m ≤ 2 then
      Classical.choice (TCM.instNonempty (Fin m))
    else
      let k := dyadicExp m
      have hle : 2 ^ k ≤ m := (two_pow_dyadicExp_lt (by omega)).le
      TCM.joinTwoRec (finSplitLeft m (2 ^ k)) (finSplitRight m (2 ^ k))
        (finSplit_disjoint m (2 ^ k)) (finSplit_union m (2 ^ k))
        ((greedyTwoRecTCM (2 ^ k)).comap (finSplitLeftEquiv hle).toEmbedding)
        ((greedyTwoRecTCM (m - 2 ^ k)).comap (finSplitRightEquiv hle).toEmbedding)
termination_by m => m
decreasing_by
  · exact two_pow_dyadicExp_lt (by omega)
  · exact sub_two_pow_dyadicExp_lt (by omega)

theorem greedyTwoRecTCM_isTwoRecursive (m : ℕ) : (greedyTwoRecTCM m).IsTwoRecursive := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [greedyTwoRecTCM]
    by_cases hm : m ≤ 2
    · simp only [hm, ↓reduceDIte]
      exact TCM.isTwoRecursive_of_card_le_two (by simpa using hm) _
    · simp only [hm, ↓reduceDIte]
      have hm3 : 3 ≤ m := by omega
      set k := dyadicExp m
      have hlt1 : 2 ^ k < m := two_pow_dyadicExp_lt hm3
      have hlt2 : m - 2 ^ k < m := sub_two_pow_dyadicExp_lt hm3
      have hV₁ : (finSplitLeft m (2 ^ k)).Nonempty :=
        ⟨⟨0, by omega⟩, by simp [finSplitLeft]⟩
      have hV₂ : (finSplitRight m (2 ^ k)).Nonempty :=
        ⟨⟨2 ^ k, hlt1⟩, by simp [finSplitRight]⟩
      exact TCM.isTwoRecursive_joinTwoRec (by simpa using hm3) _ _ hV₁ hV₂
        (finSplit_disjoint m (2 ^ k)) (finSplit_union m (2 ^ k)) _ _
        ((TCM.isTwoRecursive_comap_equiv (finSplitLeftEquiv hlt1.le) _).mpr (ih (2 ^ k) hlt1))
        ((TCM.isTwoRecursive_comap_equiv (finSplitRightEquiv hlt1.le) _).mpr
          (ih (m - 2 ^ k) hlt2))

/-- The exponential weight `H̄_2(m, α) = w(G(m), α)` of the greedy 2-recursive TCM `G(m)`. -/
noncomputable def barTwoRecWeight (m : ℕ) (α : ℝ) : ℝ :=
  (greedyTwoRecTCM m).tcmWeight α

theorem barTwoRecWeight_def (m : ℕ) (α : ℝ) :
    barTwoRecWeight m α = (greedyTwoRecTCM m).tcmWeight α := by rfl

/-- The normalized greedy 2-recursive weight `h̄_2(m, α) = 2 H̄_2(m, α) / (m α^m)`. -/
noncomputable def barNormWeight (m : ℕ) (α : ℝ) : ℝ :=
  2 * barTwoRecWeight m α / ((m : ℝ) * α ^ m)

theorem barNormWeight_def (m : ℕ) (α : ℝ) :
    barNormWeight m α = 2 * barTwoRecWeight m α / ((m : ℝ) * α ^ m) := by rfl

theorem barTwoRecWeight_le_maxTwoRecWeight (m : ℕ) (α : ℝ) :
    barTwoRecWeight m α ≤ maxTwoRecWeight m α :=
  tcmWeight_le_maxTwoRecWeight (greedyTwoRecTCM_isTwoRecursive m) α

theorem barNormWeight_le_normTwoRecWeight (m : ℕ) {α : ℝ} (hα : 0 < α) :
    barNormWeight m α ≤ normTwoRecWeight m α := by
  by_cases hm : m = 0
  · subst hm; simp [barNormWeight, normTwoRecWeight]
  · rw [barNormWeight_def, normTwoRecWeight_def]
    have hden : 0 < (m : ℝ) * α ^ m :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) (pow_pos hα m)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (barTwoRecWeight_le_maxTwoRecWeight m α) (by positivity))
      hden.le

theorem barTwoRecWeight_nonneg (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ barTwoRecWeight m α :=
  (greedyTwoRecTCM m).tcmWeight_nonneg hα

theorem barNormWeight_nonneg (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ barNormWeight m α := by
  rw [barNormWeight_def]
  exact div_nonneg (mul_nonneg (by positivity) (barTwoRecWeight_nonneg m hα))
    (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hα m))

@[simp]
theorem barTwoRecWeight_zero (α : ℝ) : barTwoRecWeight 0 α = 0 := by
  refine le_antisymm ?_ ?_
  · simpa using barTwoRecWeight_le_maxTwoRecWeight 0 α
  · simp [barTwoRecWeight, TCM.tcmWeight_def]

@[simp]
theorem barTwoRecWeight_one (α : ℝ) : barTwoRecWeight 1 α = 0 := by
  have hempty : ((Finset.univ : Finset (Sym2 (Fin 1))).filter (¬ ·.IsDiag)) = ∅ := by decide
  rw [barTwoRecWeight_def, TCM.tcmWeight_def, hempty, Finset.sum_empty]

@[simp]
theorem barTwoRecWeight_two (α : ℝ) : barTwoRecWeight 2 α = 1 := by
  have hd : ((Finset.univ : Finset (Sym2 (Fin 2))).filter (¬ ·.IsDiag)) = {s(0, 1)} := by decide
  have hp : (Finset.univ : Finset (Fin 2)).powersetCard 3 = ∅ := by decide
  have h01 : (greedyTwoRecTCM 2).sym2Mult s(0, 1) = 0 := by
    rw [TCM.sym2Mult_eq_card_filter]; simp [hp]
  rw [barTwoRecWeight_def, TCM.tcmWeight_def, hd, Finset.sum_singleton, h01, pow_zero]

@[simp]
theorem barNormWeight_zero (α : ℝ) : barNormWeight 0 α = 0 := by
  simp [barNormWeight]

@[simp]
theorem barNormWeight_one (α : ℝ) : barNormWeight 1 α = 0 := by
  simp [barNormWeight]

theorem barNormWeight_two {α : ℝ} (hα : α ≠ 0) :
    barNormWeight 2 α = 1 / α ^ 2 := by
  rw [barNormWeight_def, barTwoRecWeight_two]
  norm_num
  field_simp [hα]

/-- Unnormalized recurrence for `H̄_2(m, α)` (`3 ≤ m`). -/
theorem barTwoRecWeight_recurrence {m : ℕ} (hm : 3 ≤ m) (α : ℝ) :
    barTwoRecWeight m α =
      barTwoRecWeight (2 ^ dyadicExp m) α * α ^ (m - 2 ^ dyadicExp m) +
        barTwoRecWeight (m - 2 ^ dyadicExp m) α * α ^ (2 ^ dyadicExp m) +
        ((2 : ℝ) ^ dyadicExp m) * ((m - 2 ^ dyadicExp m : ℕ) : ℝ) := by
  classical
  have hnot : ¬ (m ≤ 2) := by omega
  set k := dyadicExp m
  have hle : 2 ^ k ≤ m := (two_pow_dyadicExp_lt hm).le
  rw [barTwoRecWeight_def, greedyTwoRecTCM]
  simp only [hnot, ↓reduceDIte]
  have hc1 : Fintype.card (finSplitLeft m (2 ^ k)) = 2 ^ k := by
    simpa using Fintype.card_congr (finSplitLeftEquiv hle)
  have hc2 : Fintype.card (finSplitRight m (2 ^ k)) = m - 2 ^ k := by
    simpa using Fintype.card_congr (finSplitRightEquiv hle)
  rw [TCM.tcmWeight_joinTwoRec, hc1, hc2,
    TCM.tcmWeight_comap_equiv (finSplitLeftEquiv hle),
    TCM.tcmWeight_comap_equiv (finSplitRightEquiv hle),
    ← barTwoRecWeight_def, ← barTwoRecWeight_def]
  push_cast
  rfl

/-- **Equation (7) (`h2barrecurrence`)**: normalized recurrence for `h̄_2(m, α)` (`3 ≤ m`,
`α ≠ 0`). -/
theorem barNormWeight_recurrence {m : ℕ} (hm : 3 ≤ m) {α : ℝ} (hα : α ≠ 0) :
    barNormWeight m α =
      (2 : ℝ) ^ dyadicExp m * barNormWeight (2 ^ dyadicExp m) α / m +
        ((m - 2 ^ dyadicExp m : ℕ) : ℝ) * barNormWeight (m - 2 ^ dyadicExp m) α / m +
        (2 : ℝ) ^ (dyadicExp m + 1) * ((m - 2 ^ dyadicExp m : ℕ) : ℝ) /
          ((m : ℝ) * α ^ m) := by
  set k := dyadicExp m
  have hrec : barTwoRecWeight m α =
      barTwoRecWeight (2 ^ k) α * α ^ (m - 2 ^ k) +
        barTwoRecWeight (m - 2 ^ k) α * α ^ (2 ^ k) +
        ((2 : ℝ) ^ k) * ((m - 2 ^ k : ℕ) : ℝ) := barTwoRecWeight_recurrence hm α
  have hlt1 : 2 ^ k < m := two_pow_dyadicExp_lt hm
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h2k_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  have hc_ne : ((m - 2 ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - 2 ^ k ≠ 0)
  have hpow : α ^ m = α ^ (2 ^ k) * α ^ (m - 2 ^ k) := by
    rw [← pow_add, show 2 ^ k + (m - 2 ^ k) = m by omega]
  rw [barNormWeight_def, hrec, barNormWeight_def, barNormWeight_def]
  have hp2 : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  rw [hp2] at h2k_ne ⊢
  rw [pow_succ']
  field_simp [hm_ne, h2k_ne, hc_ne, hα]
  rw [hpow]
  ring

/-- Dyadic partial sum `g(k, α) = ∑_{j=0}^{k-1} 2^j / α^{2^{j+1}} = ∑_{j=1}^k 2^{j-1} / α^{2^j}`. -/
noncomputable def dyadicSum (k : ℕ) (α : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, (2 : ℝ) ^ j / α ^ (2 ^ (j + 1))

theorem dyadicSum_def (k : ℕ) (α : ℝ) :
    dyadicSum k α = ∑ j ∈ Finset.range k, (2 : ℝ) ^ j / α ^ (2 ^ (j + 1)) := by rfl

@[simp]
theorem dyadicSum_zero (α : ℝ) : dyadicSum 0 α = 0 := by
  simp [dyadicSum]

theorem dyadicSum_succ (k : ℕ) (α : ℝ) :
    dyadicSum (k + 1) α = dyadicSum k α + (2 : ℝ) ^ k / α ^ (2 ^ (k + 1)) :=
  Finset.sum_range_succ _ k

theorem dyadicSum_eq_sum_Icc (k : ℕ) (α : ℝ) :
    dyadicSum k α = ∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ (j - 1) / α ^ (2 ^ j) := by
  rw [dyadicSum_def]
  refine Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
      by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun j _ ↦ by simp)

theorem dyadicExp_pow_two {k : ℕ} (hk : 2 ≤ k) : dyadicExp (2 ^ k) = k - 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  have hm : 3 ≤ 2 ^ (r + 2) := by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hp : 2 ^ (r + 2) = 4 * 2 ^ r := by ring
    omega
  symm
  refine dyadicExp_unique hm ?_ ?_
  · change 2 ^ (r + 1) + 2 ^ r ≤ 2 ^ (r + 2)
    have hp : 2 ^ (r + 1) + 2 ^ r = 3 * 2 ^ r := by ring
    have hq : 2 ^ (r + 2) = 4 * 2 ^ r := by ring
    omega
  · change 2 ^ (r + 2) < 2 ^ (r + 1) + 2 ^ (r + 2)
    have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow (r + 1) 2 (by decide)
    omega

/-- **Lemma 5.2 (`2knice`)**: for every `k : ℕ` and `α ≠ 0`,
`h̄_2(2^k, α) = ∑_{j=1}^k 2^{j-1} / α^{2^j}`. -/
theorem barNormWeight_pow_two (k : ℕ) {α : ℝ} (hα : α ≠ 0) :
    barNormWeight (2 ^ k) α = dyadicSum k α := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | r
    · simp [dyadicSum_succ, barNormWeight_two hα]
    · have hk2 : 2 ≤ r + 2 := by omega
      have hm : 3 ≤ 2 ^ (r + 2) := by
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
        have hp : 2 ^ (r + 2) = 4 * 2 ^ r := by ring
        omega
      have hexp : dyadicExp (2 ^ (r + 2)) = r + 1 := by
        simpa using dyadicExp_pow_two hk2
      have hsub : 2 ^ (r + 2) - 2 ^ (r + 1) = 2 ^ (r + 1) := by
        have hp : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by ring
        omega
      rw [barNormWeight_recurrence hm hα, hexp, hsub, ih, dyadicSum_succ (r + 1) α]
      have h2r_ne : ((2 ^ (r + 2) : ℕ) : ℝ) ≠ 0 := by positivity
      have hαp_ne : α ^ (2 ^ (r + 2)) ≠ 0 := pow_ne_zero _ hα
      have hp1 : ((2 ^ (r + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (r + 1) := by push_cast; rfl
      have hp2 : ((2 ^ (r + 2) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (r + 1) := by push_cast; ring
      rw [hp1, hp2]
      have h2r_ne' : (2 : ℝ) ^ (r + 1) ≠ 0 := by positivity
      field_simp [h2r_ne', hαp_ne]
      ring

end GreedyConstruction

/-! ### Exact small-`m` values (`m = 1..8`) and negative-`α` counterexamples -/

section SmallValues

private lemma sup'_Icc_succ {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    (Finset.Icc a (b + 1)).sup' (by simp; omega) f =
      max ((Finset.Icc a b).sup' (by simp [hab]) f) (f (b + 1)) := by
  have heq : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  simp_rw [heq]
  rw [Finset.sup'_insert]
  exact max_comm _ _

private lemma tcmWeight_eq_of_card_le_three {V : Type*} [Fintype V] (G : TCM V) (α : ℝ) :
    Fintype.card V = 1 → G.tcmWeight α = 0 := by
  intro hc
  let e : Fin 1 ≃ V := (Fintype.equivFinOfCardEq hc).symm
  rw [← G.tcmWeight_comap_equiv e α]
  have hempty : ((Finset.univ : Finset (Sym2 (Fin 1))).filter (¬ ·.IsDiag)) = ∅ := by decide
  rw [TCM.tcmWeight_def, hempty, Finset.sum_empty]

private lemma tcmWeight_eq_of_card_two {V : Type*} [Fintype V] (G : TCM V) (α : ℝ)
    (hc : Fintype.card V = 2) : G.tcmWeight α = 1 := by
  let e : Fin 2 ≃ V := (Fintype.equivFinOfCardEq hc).symm
  rw [← G.tcmWeight_comap_equiv e α]
  have hd : ((Finset.univ : Finset (Sym2 (Fin 2))).filter (¬ ·.IsDiag)) = {s(0, 1)} := by decide
  have hp : (Finset.univ : Finset (Fin 2)).powersetCard 3 = ∅ := by decide
  have h01 : (G.comap e.toEmbedding).sym2Mult s(0, 1) = 0 := by
    rw [TCM.sym2Mult_eq_card_filter]; simp [hp]
  rw [TCM.tcmWeight_def, hd, Finset.sum_singleton, h01, pow_zero]

private lemma tcmWeight_eq_of_card_three {V : Type*} [Fintype V] (G : TCM V) (α : ℝ)
    (hc : Fintype.card V = 3) : G.tcmWeight α = α + 2 := by
  let e : Fin 3 ≃ V := (Fintype.equivFinOfCardEq hc).symm
  rw [← G.tcmWeight_comap_equiv e α]
  exact tcmWeight_fin_three (G.comap e.toEmbedding) α

/-- Exact value `H_2(4, α) = 2 α^2 + 4` for every `α : ℝ`. -/
theorem maxTwoRecWeight_four (α : ℝ) :
    maxTwoRecWeight 4 α = 2 * α ^ 2 + 4 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [maxTwoRecWeight_le_iff]
    intro G hG
    obtain ⟨V₁, V₂, hV₁, hV₂, hdisj, huniv, _, _, hl, hr⟩ :=
      (TCM.isTwoRecursive_iff G (by decide)).mp hG
    have hGeq := joinTwoRec_eq_of_split (V₁ := (V₁ : Set (Fin 4))) (V₂ := (V₂ : Set (Fin 4)))
      (by simpa [Finset.disjoint_coe] using hdisj)
      (by ext x; simpa using (huniv ▸ Finset.mem_univ x : x ∈ V₁ ∪ V₂)) hl hr
    have hcV1 : Fintype.card (V₁ : Set (Fin 4)) = V₁.card := Fintype.card_coe V₁
    have hcV2 : Fintype.card (V₂ : Set (Fin 4)) = V₂.card := Fintype.card_coe V₂
    have hJw := congrArg (fun H : TCM (Fin 4) ↦ H.tcmWeight α) hGeq
    rw [TCM.tcmWeight_joinTwoRec, hcV1, hcV2] at hJw
    have hp : 1 ≤ V₁.card := Finset.card_pos.mpr hV₁
    have hq : 1 ≤ V₂.card := Finset.card_pos.mpr hV₂
    have hpq : V₁.card + V₂.card = 4 := by
      have hu := Finset.card_union_of_disjoint hdisj
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hu
      exact hu.symm
    have hcases : V₁.card = 1 ∧ V₂.card = 3 ∨ V₁.card = 2 ∧ V₂.card = 2 ∨
        V₁.card = 3 ∧ V₂.card = 1 := by omega
    rcases hcases with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · rw [hJw, tcmWeight_eq_of_card_le_three _ α (hcV1.trans hc1),
        tcmWeight_eq_of_card_three _ α (hcV2.trans hc2), hc1, hc2]
      push_cast; nlinarith [sq_nonneg (α - 1)]
    · rw [hJw, tcmWeight_eq_of_card_two _ α (hcV1.trans hc1),
        tcmWeight_eq_of_card_two _ α (hcV2.trans hc2), hc1, hc2]
      push_cast; linarith
    · rw [hJw, tcmWeight_eq_of_card_three _ α (hcV1.trans hc1),
        tcmWeight_eq_of_card_le_three _ α (hcV2.trans hc2), hc1, hc2]
      push_cast; nlinarith [sq_nonneg (α - 1)]
  · have h := maxTwoRecWeight_ge_split (m := 4) (a := 2) (b := 2) (by decide) (by decide) rfl α
    rw [maxTwoRecWeight_two] at h
    push_cast at h
    linarith

theorem maxTwoRecWeight_two_val_one : maxTwoRecWeight 1 2 = 0 := maxTwoRecWeight_one 2

theorem maxTwoRecWeight_two_val_two : maxTwoRecWeight 2 2 = 1 := maxTwoRecWeight_two 2

theorem maxTwoRecWeight_two_val_three : maxTwoRecWeight 3 2 = 4 := by
  rw [maxTwoRecWeight_three]; norm_num

theorem maxTwoRecWeight_two_val_four : maxTwoRecWeight 4 2 = 12 := by
  rw [maxTwoRecWeight_four]; norm_num

theorem maxTwoRecWeight_two_val_five : maxTwoRecWeight 5 2 = 30 := by
  rw [maxTwoRecWeight_recurrence (by decide) (by positivity : (0 : ℝ) ≤ 2)]
  change (Finset.Icc 1 (3 + 1)).sup' _ _ = _
  rw [sup'_Icc_succ (by decide), sup'_Icc_succ (by decide), sup'_Icc_succ (by decide)]
  simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sup'_singleton, Nat.reduceSub,
    maxTwoRecWeight_one, maxTwoRecWeight_two, maxTwoRecWeight_two_val_three,
    maxTwoRecWeight_two_val_four]
  norm_num

theorem maxTwoRecWeight_two_val_six : maxTwoRecWeight 6 2 = 73 := by
  rw [maxTwoRecWeight_recurrence (by decide) (by positivity : (0 : ℝ) ≤ 2)]
  change (Finset.Icc 1 (4 + 1)).sup' _ _ = _
  rw [sup'_Icc_succ (by decide), sup'_Icc_succ (by decide), sup'_Icc_succ (by decide),
    sup'_Icc_succ (by decide)]
  simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sup'_singleton, Nat.reduceSub,
    maxTwoRecWeight_one, maxTwoRecWeight_two, maxTwoRecWeight_two_val_three,
    maxTwoRecWeight_two_val_four, maxTwoRecWeight_two_val_five]
  norm_num

theorem maxTwoRecWeight_two_val_seven : maxTwoRecWeight 7 2 = 172 := by
  rw [maxTwoRecWeight_recurrence (by decide) (by positivity : (0 : ℝ) ≤ 2)]
  change (Finset.Icc 1 (5 + 1)).sup' _ _ = _
  rw [sup'_Icc_succ (by decide), sup'_Icc_succ (by decide), sup'_Icc_succ (by decide),
    sup'_Icc_succ (by decide), sup'_Icc_succ (by decide)]
  simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sup'_singleton, Nat.reduceSub,
    maxTwoRecWeight_one, maxTwoRecWeight_two, maxTwoRecWeight_two_val_three,
    maxTwoRecWeight_two_val_four, maxTwoRecWeight_two_val_five, maxTwoRecWeight_two_val_six]
  norm_num

theorem maxTwoRecWeight_two_val_eight : maxTwoRecWeight 8 2 = 400 := by
  rw [maxTwoRecWeight_recurrence (by decide) (by positivity : (0 : ℝ) ≤ 2)]
  change (Finset.Icc 1 (6 + 1)).sup' _ _ = _
  rw [sup'_Icc_succ (by decide), sup'_Icc_succ (by decide), sup'_Icc_succ (by decide),
    sup'_Icc_succ (by decide), sup'_Icc_succ (by decide), sup'_Icc_succ (by decide)]
  simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sup'_singleton, Nat.reduceSub,
    maxTwoRecWeight_one, maxTwoRecWeight_two, maxTwoRecWeight_two_val_three,
    maxTwoRecWeight_two_val_four, maxTwoRecWeight_two_val_five, maxTwoRecWeight_two_val_six,
    maxTwoRecWeight_two_val_seven]
  norm_num

theorem normTwoRecWeight_two_val_one : normTwoRecWeight 1 2 = 0 := normTwoRecWeight_one 2

theorem normTwoRecWeight_two_val_two : normTwoRecWeight 2 2 = 1 / 4 := by
  rw [normTwoRecWeight_def, maxTwoRecWeight_two]; norm_num

theorem normTwoRecWeight_two_val_three : normTwoRecWeight 3 2 = 1 / 3 := by
  rw [normTwoRecWeight_def, maxTwoRecWeight_two_val_three]; norm_num

theorem normTwoRecWeight_two_val_four : normTwoRecWeight 4 2 = 3 / 8 := by
  rw [normTwoRecWeight_def, maxTwoRecWeight_two_val_four]; norm_num

theorem normTwoRecWeight_two_val_five : normTwoRecWeight 5 2 = 3 / 8 := by
  rw [normTwoRecWeight_def, maxTwoRecWeight_two_val_five]; norm_num

theorem normTwoRecWeight_two_val_six : normTwoRecWeight 6 2 = 73 / 192 := by
  rw [normTwoRecWeight_def, maxTwoRecWeight_two_val_six]; norm_num

theorem normTwoRecWeight_two_val_seven : normTwoRecWeight 7 2 = 43 / 112 := by
  rw [normTwoRecWeight_def, maxTwoRecWeight_two_val_seven]; norm_num

theorem normTwoRecWeight_two_val_eight : normTwoRecWeight 8 2 = 25 / 64 := by
  rw [normTwoRecWeight_def, maxTwoRecWeight_two_val_eight]; norm_num

/-- Counterexample showing that the unnormalized recurrence of Lemma 5.1 (`hrbrecurrence`) fails
when `α < 0` (`m = 5`, `α = -3`). -/
theorem maxTwoRecWeight_recurrence_neg_counterexample :
    maxTwoRecWeight 5 (-3) ≠
      (Finset.Icc 1 (5 - 1)).sup' (by decide) fun a ↦
        maxTwoRecWeight a (-3) * (-3 : ℝ) ^ (5 - a) +
          maxTwoRecWeight (5 - a) (-3) * (-3 : ℝ) ^ a +
          (a : ℝ) * ((5 - a : ℕ) : ℝ) := by
  classical
  have hRHS : ((Finset.Icc 1 (5 - 1)).sup' (by decide) fun a ↦
      maxTwoRecWeight a (-3) * (-3 : ℝ) ^ (5 - a) +
        maxTwoRecWeight (5 - a) (-3) * (-3 : ℝ) ^ a +
        (a : ℝ) * ((5 - a : ℕ) : ℝ)) = -30 := by
    change (Finset.Icc 1 (3 + 1)).sup' _ _ = _
    rw [sup'_Icc_succ (by decide), sup'_Icc_succ (by decide), sup'_Icc_succ (by decide)]
    simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sup'_singleton, Nat.reduceSub,
      maxTwoRecWeight_one, maxTwoRecWeight_two, maxTwoRecWeight_three, maxTwoRecWeight_four]
    norm_num
  let G₃ : TCM (Fin 3) := greedyTwoRecTCM 3
  let G₁ : TCM (Fin 1) := greedyTwoRecTCM 1
  let H₄ : TCM (Fin 4) := TCM.joinTwoRec (finSplitLeft 4 3) (finSplitRight 4 3)
    (finSplit_disjoint 4 3) (finSplit_union 4 3)
    (G₃.comap (finSplitLeftEquiv (by decide)).toEmbedding)
    (G₁.comap (finSplitRightEquiv (by decide)).toEmbedding)
  have hH₄_rec : H₄.IsTwoRecursive :=
    TCM.isTwoRecursive_joinTwoRec (by simp) _ _
      ⟨0, by simp [finSplitLeft]⟩ ⟨3, by simp [finSplitRight]⟩
      (finSplit_disjoint 4 3) (finSplit_union 4 3) _ _
      ((TCM.isTwoRecursive_comap_equiv _ _).mpr (greedyTwoRecTCM_isTwoRecursive 3))
      ((TCM.isTwoRecursive_comap_equiv _ _).mpr (greedyTwoRecTCM_isTwoRecursive 1))
  have hc41 : Fintype.card (finSplitLeft 4 3) = 3 := by
    simpa using Fintype.card_congr (finSplitLeftEquiv (m := 4) (a := 3) (by decide))
  have hc42 : Fintype.card (finSplitRight 4 3) = 1 := by
    simpa using Fintype.card_congr (finSplitRightEquiv (m := 4) (a := 3) (by decide))
  have hH₄_w : H₄.tcmWeight (-3) = 6 := by
    dsimp [H₄]
    rw [TCM.tcmWeight_joinTwoRec, hc41, hc42, TCM.tcmWeight_comap_equiv,
      TCM.tcmWeight_comap_equiv, tcmWeight_fin_three,
      tcmWeight_eq_of_card_le_three G₁ (-3) (by decide)]
    norm_num
  let H₅ : TCM (Fin 5) := TCM.joinTwoRec (finSplitLeft 5 4) (finSplitRight 5 4)
    (finSplit_disjoint 5 4) (finSplit_union 5 4)
    (H₄.comap (finSplitLeftEquiv (by decide)).toEmbedding)
    (G₁.comap (finSplitRightEquiv (by decide)).toEmbedding)
  have hH₅_rec : H₅.IsTwoRecursive :=
    TCM.isTwoRecursive_joinTwoRec (by simp) _ _
      ⟨0, by simp [finSplitLeft]⟩ ⟨4, by simp [finSplitRight]⟩
      (finSplit_disjoint 5 4) (finSplit_union 5 4) _ _
      ((TCM.isTwoRecursive_comap_equiv _ _).mpr hH₄_rec)
      ((TCM.isTwoRecursive_comap_equiv _ _).mpr (greedyTwoRecTCM_isTwoRecursive 1))
  have hc51 : Fintype.card (finSplitLeft 5 4) = 4 := by
    simpa using Fintype.card_congr (finSplitLeftEquiv (m := 5) (a := 4) (by decide))
  have hc52 : Fintype.card (finSplitRight 5 4) = 1 := by
    simpa using Fintype.card_congr (finSplitRightEquiv (m := 5) (a := 4) (by decide))
  have hH₅_w : H₅.tcmWeight (-3) = -14 := by
    dsimp [H₅]
    rw [TCM.tcmWeight_joinTwoRec, hc51, hc52, TCM.tcmWeight_comap_equiv,
      TCM.tcmWeight_comap_equiv, hH₄_w, tcmWeight_eq_of_card_le_three G₁ (-3) (by decide)]
    norm_num
  have hLHS : (-14 : ℝ) ≤ maxTwoRecWeight 5 (-3) :=
    hH₅_w ▸ tcmWeight_le_maxTwoRecWeight hH₅_rec (-3)
  rw [hRHS]
  linarith

/-- Counterexample showing that the normalized recurrence of Lemma 5.1 (`hrbrecurrence`) fails
when `α < 0` (`m = 5`, `α = -1 ≠ 0`). -/
theorem normTwoRecWeight_recurrence_neg_counterexample :
    normTwoRecWeight 5 (-1) ≠
      (Finset.Icc (1 : ℕ) (5 - 1)).sup' (by decide) fun a ↦
        (a : ℝ) * normTwoRecWeight a (-1) / 5 +
          ((5 - a : ℕ) : ℝ) * normTwoRecWeight (5 - a) (-1) / 5 +
          2 * (a : ℝ) * ((5 - a : ℕ) : ℝ) / ((5 : ℝ) * (-1 : ℝ) ^ 5) := by
  have hH5 : (6 : ℝ) ≤ maxTwoRecWeight 5 (-1) := by
    have h := maxTwoRecWeight_ge_split (m := 5) (a := 2) (b := 3) (by decide) (by decide) rfl (-1)
    rw [maxTwoRecWeight_two, maxTwoRecWeight_three] at h
    norm_num at h
    exact h
  have hLHS : normTwoRecWeight 5 (-1) ≤ -12 / 5 := by
    rw [normTwoRecWeight_def]
    norm_num
    linarith
  have hh4 : normTwoRecWeight 4 (-1) = 3 := by
    rw [normTwoRecWeight_def, maxTwoRecWeight_four]; norm_num
  have hRHS : (4 / 5 : ℝ) ≤
      (Finset.Icc (1 : ℕ) (5 - 1)).sup' (by decide) fun a ↦
        (a : ℝ) * normTwoRecWeight a (-1) / 5 +
          ((5 - a : ℕ) : ℝ) * normTwoRecWeight (5 - a) (-1) / 5 +
          2 * (a : ℝ) * ((5 - a : ℕ) : ℝ) / ((5 : ℝ) * (-1 : ℝ) ^ 5) := by
    have hmem : (4 : ℕ) ∈ Finset.Icc 1 (5 - 1) := by decide
    refine le_trans ?_ (Finset.le_sup' (f := fun (a : ℕ) ↦
      (a : ℝ) * normTwoRecWeight a (-1) / 5 +
        ((5 - a : ℕ) : ℝ) * normTwoRecWeight (5 - a) (-1) / 5 +
        2 * (a : ℝ) * ((5 - a : ℕ) : ℝ) / ((5 : ℝ) * (-1 : ℝ) ^ 5)) hmem)
    simp only [Nat.reduceSub, hh4, normTwoRecWeight_one]
    norm_num
  linarith

end SmallValues

end Papers.arxiv_2312_11446
