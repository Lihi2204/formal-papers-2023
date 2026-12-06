module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael A. Henning, Sandi Klavžar, and
Ismael G. Yero, "Resolvability and convexity properties in the Sierpiński product of graphs",
arXiv:2309.15196 (v1), https://arxiv.org/abs/2309.15196. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.TreeMetricDimension
public import Papers.arxiv_2309_15196.Defs
public import Papers.arxiv_2309_15196.TriangleCrown

import Papers.arxiv_2309_15196.MetricProperties
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Sierpiński Products of Cycles

This module formalizes Theorems 3.1 and 3.3 of Section 3 ("Sierpiński products of cycles") of
Henning, Klavžar, and Yero (`arXiv:2309.15196v1`) on canonical `SimpleGraph` carriers under
standard Lean axioms, building on `TriangleCrown` ($F_k$ and Lemma 3.2):

1. **Upper Sierpiński metric dimension of $(C_n, C_3)$ (Theorem 3.1)**: for every $n \ge 3$,
   `upperSierpinskiMetricDim_cycleGraph_three` establishes $\mathrm{Dim}_{\mathrm{S}}(C_n, C_3) = n$
   by combining a twin-pair lower bound on the constant function $f_0 = 0$ with an explicit
   $n$-vertex resolving set construction for an arbitrary function
   $f : \mathrm{Fin}\, n \to \mathrm{Fin}\, 3$.
2. **Sierpiński metric dimension of $(C_n, C_3)$ (Theorem 3.3)**: defines the explicit sequence
   family `sierpinskiCycleThreeMap` ($f_n : \mathrm{Fin}\, n \to \mathrm{Fin}\, 3$), proves the
   shift-separation property `sierpinskiCycleThreeMap_shift_ne` ($f_n(i + 1) \ne f_n(i - 1)$ for all
   $i$ when $n \ge 3$), constructs the explicit graph isomorphism
   `sierpinskiProdCycleThreeIsoTriangleCrown`
   (`sierpinskiProd (cycleGraph n) (cycleGraph 3) f ≃g triangleCrownGraph n` whenever
   $\forall i,\, f(i + 1) \ne f(i - 1)$), and deduces `sierpinskiMetricDim_cycleGraph_three`
   ($\dim_{\mathrm{S}}(C_n, C_3) = 2$ for all $n \ge 3$).
3. **Concrete witnesses**: evaluates all invariants on the $n = 5$ benchmark $(C_5, C_3)$
   (`upperSierpinskiMetricDim_cycleGraph_five_three`, `sierpinskiMetricDim_cycleGraph_five_three`,
   `metricDim_sierpinskiProd_cycleGraph_five_three`).

## Main declarations

* `Papers.arxiv_2309_15196.upperSierpinskiMetricDim_cycleGraph_three`.
* `Papers.arxiv_2309_15196.sierpinskiCycleThreeMap`,
  `Papers.arxiv_2309_15196.sierpinskiCycleThreeMap_def`,
  `Papers.arxiv_2309_15196.sierpinskiCycleThreeMap_shift_ne`,
  `Papers.arxiv_2309_15196.sierpinskiProdCycleThreeIsoTriangleCrown`,
  `Papers.arxiv_2309_15196.sierpinskiMetricDim_cycleGraph_three`.
* `Papers.arxiv_2309_15196.upperSierpinskiMetricDim_cycleGraph_five_three`,
  `Papers.arxiv_2309_15196.sierpinskiMetricDim_cycleGraph_five_three`,
  `Papers.arxiv_2309_15196.metricDim_sierpinskiProd_cycleGraph_five_three`.

## Source correspondence

* Section 3:
  * Theorem 3.1: `upperSierpinskiMetricDim_cycleGraph_three`.
  * Theorem 3.3: `sierpinskiCycleThreeMap`,
    `sierpinskiCycleThreeMap_shift_ne`, `sierpinskiProdCycleThreeIsoTriangleCrown`,
    `sierpinskiMetricDim_cycleGraph_three`.
  * Figure 1 (`main.tex:648-650`, $C_5 \otimes_{f_5} C_3$):
    `upperSierpinskiMetricDim_cycleGraph_five_three`, `sierpinskiMetricDim_cycleGraph_five_three`,
    `metricDim_sierpinskiProd_cycleGraph_five_three`.

## Formalization Notes

* None for Theorems 3.1 (`main.tex:399-402`) and 3.3 (`main.tex:448-451`) (see `TriangleCrown`
  for minor intermediate index-notation notes in Lemma 3.2 at `main.tex:419-446`).
-/

public section

namespace Papers.arxiv_2309_15196

open SimpleGraph
open scoped Papers.arxiv_2309_15196

/-! ### 1. Cycle and Triangle Fiber Helpers -/

section CycleHelpers

private lemma cycleGraph_three_adj_decide :
    ∀ a b : Fin 3, (cycleGraph 3).Adj a b ↔ a ≠ b := by decide

private lemma cycleGraph_three_adj_iff {a b : Fin 3} :
    (cycleGraph 3).Adj a b ↔ a ≠ b := cycleGraph_three_adj_decide a b

private lemma fin_three_add_one_ne : ∀ a : Fin 3, a + 1 ≠ a := by decide
private lemma fin_three_add_two_ne : ∀ a : Fin 3, a + 2 ≠ a := by decide
private lemma fin_three_add_one_ne_add_two : ∀ a : Fin 3, a + 1 ≠ a + 2 := by decide
private lemma fin_three_eq_or_eq : ∀ x a : Fin 3, x ≠ a + 1 → x = a ∨ x = a + 2 := by decide
private lemma fin_three_neg_add_ne :
    ∀ a b : Fin 3, a ≠ b → -(b + a) ≠ a ∧ -(b + a) ≠ b := by decide
private lemma fin_three_eq_neg_add :
    ∀ a b c : Fin 3, a ≠ b → c ≠ a → c ≠ b → -(b + a) = c := by decide

private lemma connected_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).Connected :=
  (show n = (n - 1) + 1 by omega) ▸ connected_cycleGraph_add_one

private lemma cycleGraph_three_dist_le_one (a b : Fin 3) : (cycleGraph 3).dist a b ≤ 1 := by
  by_cases h : a = b
  · subst h; simp
  · exact (dist_eq_one_iff_adj.mpr (cycleGraph_three_adj_iff.mpr h)).le

private lemma fin_add_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (u : Fin m) :
    (u + 1).1 = if u.1 + 1 < m then u.1 + 1 else 0 := by
  have h1 : (1 : Fin m).val = 1 := Fin.val_one' m ▸ Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  by_cases hlt : u.1 + 1 < m
  · simp [hlt, Nat.mod_eq_of_lt hlt]
  · simp [show u.1 + 1 = m by omega]

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h; have hval := congrArg Fin.val h
  rw [fin_add_one_val hn i] at hval; have := i.2; split_ifs at hval <;> omega

private lemma fin_add_one_ne_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i + 1 ≠ i - 1 := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by
    have hsub : (i + 1) - (i - 1) = 0 := sub_eq_zero.mpr h
    rwa [show (i + 1) - (i - 1) = (1 : Fin n) + 1 by abel] at hsub
  have h1val : (1 : Fin n).val = 1 := Fin.val_one' n ▸ Nat.mod_eq_of_lt (by omega)
  have h2val : ((1 : Fin n) + 1).val = 2 := by
    rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : 2 < n)]
  have h0 : ((1 : Fin n) + 1).val = 0 := congrArg Fin.val h2
  omega

private lemma cycleGraph_adj_iff_eq_add_one_or_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (i j : Fin n) : (cycleGraph n).Adj i j ↔ j = i + 1 ∨ j = i - 1 := by
  refine ⟨fun hadj ↦ ?_, ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (add_sub_cancel_right j 1).symm
  · rintro (rfl | rfl)
    · exact TauCeti.cycleGraph_adj_add_one hn i
    · convert (TauCeti.cycleGraph_adj_add_one hn (i - 1)).symm using 2
      exact (sub_add_cancel i 1).symm

private lemma isNonLeaf_sierpinskiProd_cycleGraph_three {n : ℕ} (f : Fin n → Fin 3)
    (v : Fin n × Fin 3) : (sierpinskiProd (cycleGraph n) (cycleGraph 3) f).IsNonLeaf v :=
  isNonLeaf_iff.mpr ⟨(v.1, v.2 + 1),
    sierpinskiProd_adj_same_fst.mpr (cycleGraph_three_adj_iff.mpr (fin_three_add_one_ne v.2).symm),
    (v.1, v.2 + 2),
    sierpinskiProd_adj_same_fst.mpr (cycleGraph_three_adj_iff.mpr (fin_three_add_two_ne v.2).symm),
    fun heq ↦ fin_three_add_one_ne_add_two v.2 (Prod.mk.inj heq).2⟩

end CycleHelpers

/-! ### 2. Upper Sierpiński Metric Dimension of $(C_n, C_3)$ -/

section UpperCycleThree

private def cycleThreeBasisVertex {n : ℕ} [NeZero n] (f : Fin n → Fin 3) (i : Fin n) :
    Fin n × Fin 3 :=
  if f (i + 1) = f (i - 1) then (i, f (i + 1) + 1) else (i, f (i - 1))

private lemma cycleThreeBasisVertex_fst {n : ℕ} [NeZero n] (f : Fin n → Fin 3) (i : Fin n) :
    (cycleThreeBasisVertex f i).1 = i := by unfold cycleThreeBasisVertex; split_ifs <;> rfl

private lemma cycleThreeBasisVertex_snd_ne_add_one {n : ℕ} [NeZero n] (f : Fin n → Fin 3)
    (i : Fin n) : (cycleThreeBasisVertex f i).2 ≠ f (i + 1) := by
  unfold cycleThreeBasisVertex; split_ifs with h
  · exact fin_three_add_one_ne (f (i + 1))
  · exact Ne.symm h

private lemma not_adj_cycleThreeBasisVertex_of_ne_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (f : Fin n → Fin 3) {k j : Fin n} (hjk : j ≠ k) (hjsub : j ≠ k - 1) (b : Fin 3) :
    ¬ (sierpinskiProd (cycleGraph n) (cycleGraph 3) f).Adj (cycleThreeBasisVertex f k) (j, b) := by
  intro hadj
  have hk : cycleThreeBasisVertex f k = (k, _) := Prod.ext (cycleThreeBasisVertex_fst f k) rfl
  rw [hk, sierpinskiProd_adj_of_ne_fst hjk.symm] at hadj
  rcases (cycleGraph_adj_iff_eq_add_one_or_sub_one hn k j).mp hadj.1 with rfl | rfl
  · exact cycleThreeBasisVertex_snd_ne_add_one f k hadj.2.1
  · exact hjsub rfl

private lemma fst_eq_of_adj_of_ne_neighbors {n : ℕ} [NeZero n] (hn : 3 ≤ n) (f : Fin n → Fin 3)
    {i : Fin n} {c : Fin 3} (hc1 : c ≠ f (i + 1)) (hc2 : c ≠ f (i - 1)) {w : Fin n × Fin 3}
    (hadj : (sierpinskiProd (cycleGraph n) (cycleGraph 3) f).Adj (i, c) w) : w.1 = i := by
  rcases sierpinskiProd_adj.mp hadj with ⟨h1, -⟩ | ⟨hg, hc, -⟩
  · exact h1.symm
  · rcases (cycleGraph_adj_iff_eq_add_one_or_sub_one hn i w.1).mp hg with hw | hw
    · exact (hc1 (hw ▸ hc)).elim
    · exact (hc2 (hw ▸ hc)).elim

private lemma dist_add_one_le_walk_length_of_shift_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (f : Fin n → Fin 3) {i : Fin n} (heq : f (i + 1) = f (i - 1)) {s : Fin n × Fin 3}
    (hs : s.1 ≠ i) {u : Fin n × Fin 3}
    (p : (sierpinskiProd (cycleGraph n) (cycleGraph 3) f).Walk u s)
    (hu1 : u.1 = i) (hu2 : u.2 ≠ f (i + 1)) :
    (sierpinskiProd (cycleGraph n) (cycleGraph 3) f).dist (i, f (i + 1)) s + 1 ≤ p.length := by
  induction p with
  | nil => exact (hs hu1).elim
  | @cons a w _ hadj q ih =>
    rcases a with ⟨ia, ca⟩
    dsimp at hu1 hu2; cases hu1
    have hw1 : w.1 = i := fst_eq_of_adj_of_ne_neighbors hn f hu2 (heq ▸ hu2) hadj
    by_cases hw2 : w.2 = f (i + 1)
    · have hw : w = (i, f (i + 1)) := Prod.ext hw1 hw2
      subst hw; rw [Walk.length_cons]; exact Nat.add_le_add_right (dist_le q) 1
    · rw [Walk.length_cons]; have hih := ih hs hw1 hw2; omega

private lemma three_le_walk_length_of_nonconnecting {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (f : Fin n → Fin 3) {i j : Fin n} (hij : i ≠ j) {c d : Fin 3}
    (hc1 : c ≠ f (i + 1)) (hc2 : c ≠ f (i - 1)) (hd1 : d ≠ f (j + 1)) (hd2 : d ≠ f (j - 1))
    (p : (sierpinskiProd (cycleGraph n) (cycleGraph 3) f).Walk (i, c) (j, d)) : 3 ≤ p.length := by
  cases p with
  | nil => exact (hij rfl).elim
  | @cons _ w _ hadj₁ q₁ =>
    have hw1 : w.1 = i := fst_eq_of_adj_of_ne_neighbors hn f hc1 hc2 hadj₁
    cases q₁ with
    | nil => exact (hij hw1.symm).elim
    | @cons _ _ _ hadj₂ q₂ =>
      cases q₂ with
      | nil =>
        exact (hij (hw1.symm.trans
          (fst_eq_of_adj_of_ne_neighbors hn f hd1 hd2 hadj₂.symm))).elim
      | @cons _ _ _ _ _ => simp [Walk.length_cons]

private lemma isMetricGenerator_range_cycleThreeBasisVertex {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (f : Fin n → Fin 3) :
    (sierpinskiProd (cycleGraph n) (cycleGraph 3) f).IsMetricGenerator
      (Set.range (cycleThreeBasisVertex f)) := by
  let X := sierpinskiProd (cycleGraph n) (cycleGraph 3) f
  have hconn : X.Connected :=
    connected_sierpinskiProd (connected_cycleGraph_of_three_le hn)
      (connected_cycleGraph_of_three_le le_rfl) f
  have hdist_le_one : ∀ (k : Fin n) (a : Fin 3), X.dist (cycleThreeBasisVertex f k) (k, a) ≤ 1 := by
    intro k a
    have hzk : cycleThreeBasisVertex f k = (k, (cycleThreeBasisVertex f k).2) :=
      Prod.ext (cycleThreeBasisVertex_fst f k) rfl
    rw [hzk, dist_sierpinskiProd_same_fst]; exact cycleGraph_three_dist_le_one _ a
  have htwo_le : ∀ {k j : Fin n} (hjk : j ≠ k) (hjsub : j ≠ k - 1) (b : Fin 3),
      2 ≤ X.dist (cycleThreeBasisVertex f k) (j, b) := by
    intro k j hjk hjsub b
    have hne : cycleThreeBasisVertex f k ≠ (j, b) := fun heq ↦
      hjk ((congrArg Prod.fst heq).symm.trans (cycleThreeBasisVertex_fst f k))
    have h0 : X.dist (cycleThreeBasisVertex f k) (j, b) ≠ 0 :=
      fun h ↦ hne (hconn.dist_eq_zero_iff.mp h)
    have h1 : X.dist (cycleThreeBasisVertex f k) (j, b) ≠ 1 :=
      fun h ↦ not_adj_cycleThreeBasisVertex_of_ne_sub_one hn f hjk hjsub b
        (dist_eq_one_iff_adj.mp h)
    omega
  rw [hconn.isMetricGenerator_iff_dist]
  rintro ⟨i, a⟩ ⟨j, b⟩ hne
  by_cases hij : i = j
  · subst hij
    have hab : a ≠ b := fun h ↦ hne (congrArg (Prod.mk i) h)
    by_cases ha : a = (cycleThreeBasisVertex f i).2
    · refine ⟨cycleThreeBasisVertex f i, ⟨i, rfl⟩, ?_⟩
      have hu : cycleThreeBasisVertex f i = (i, a) :=
        Prod.ext (cycleThreeBasisVertex_fst f i) ha.symm
      rw [hu, dist_self, ne_eq, eq_comm, hconn.dist_eq_zero_iff]; exact hne
    · by_cases hb : b = (cycleThreeBasisVertex f i).2
      · refine ⟨cycleThreeBasisVertex f i, ⟨i, rfl⟩, ?_⟩
        have hv : cycleThreeBasisVertex f i = (i, b) :=
          Prod.ext (cycleThreeBasisVertex_fst f i) hb.symm
        rw [hv, dist_self, ne_eq, hconn.dist_eq_zero_iff]; exact hne.symm
      · refine ⟨cycleThreeBasisVertex f (i + 1), ⟨i + 1, rfl⟩, ?_⟩
        have hfst_next : (cycleThreeBasisVertex f (i + 1)).1 ≠ i :=
          (cycleThreeBasisVertex_fst f (i + 1)).trans_ne (fin_add_one_ne_self (by omega) i)
        by_cases hshift : f (i + 1) = f (i - 1)
        · have hz_snd : (cycleThreeBasisVertex f i).2 = f (i + 1) + 1 := by
            simp [cycleThreeBasisVertex, hshift]
          rw [hz_snd] at ha hb
          rcases fin_three_eq_or_eq a (f (i + 1)) ha with rfl | rfl
          · obtain ⟨p, hp⟩ :=
              (hconn (i, b) (cycleThreeBasisVertex f (i + 1))).exists_walk_length_eq_dist
            have hlt := dist_add_one_le_walk_length_of_shift_eq hn f hshift hfst_next p rfl
              (Ne.symm hab)
            change X.dist _ _ + 1 ≤ p.length at hlt
            rw [hp, dist_comm (u := (i, f (i + 1))), dist_comm (u := (i, b))] at hlt; omega
          · rcases fin_three_eq_or_eq b (f (i + 1)) hb with rfl | hb2
            · obtain ⟨p, hp⟩ := (hconn (i, f (i + 1) + 2)
                (cycleThreeBasisVertex f (i + 1))).exists_walk_length_eq_dist
              have hlt := dist_add_one_le_walk_length_of_shift_eq hn f hshift hfst_next p rfl
                (fin_three_add_two_ne (f (i + 1)))
              change X.dist _ _ + 1 ≤ p.length at hlt
              rw [hp, dist_comm (u := (i, f (i + 1))), dist_comm (u := (i, f (i + 1) + 2))] at hlt
              omega
            · exact (hab hb2.symm).elim
        · have hz_snd : (cycleThreeBasisVertex f i).2 = f (i - 1) := by
            simp [cycleThreeBasisVertex, hshift]
          rw [hz_snd] at ha hb
          have hadj_conn : X.Adj (i, f (i + 1)) (i + 1, f i) :=
            sierpinskiProd_adj_connecting (cycleGraph 3) f (TauCeti.cycleGraph_adj_add_one hn i)
          have hdist_conn : ∀ c : Fin 3, c ≠ f (i + 1) → c ≠ f (i - 1) →
              X.dist (cycleThreeBasisVertex f (i + 1)) (i, f (i + 1)) <
                X.dist (cycleThreeBasisVertex f (i + 1)) (i, c) := by
            intro c hc1 hc2
            by_cases hnext : f (i + 1 + 1) = f (i + 1 - 1)
            · have hz_next : cycleThreeBasisVertex f (i + 1) = (i + 1, f (i + 1 + 1) + 1) := by
                simp [cycleThreeBasisVertex, hnext]
              have hle2 : X.dist (cycleThreeBasisVertex f (i + 1)) (i, f (i + 1)) ≤ 2 := by
                rw [hz_next, dist_comm]
                calc
                  X.dist (i, f (i + 1)) (i + 1, f (i + 1 + 1) + 1) ≤
                      X.dist (i, f (i + 1)) (i + 1, f i) +
                        X.dist (i + 1, f i) (i + 1, f (i + 1 + 1) + 1) := hconn.dist_triangle
                  _ ≤ 1 + 1 := Nat.add_le_add (dist_eq_one_iff_adj.mpr hadj_conn).le
                    (by rw [dist_sierpinskiProd_same_fst]; exact cycleGraph_three_dist_le_one _ _)
              obtain ⟨p, hp⟩ :=
                (hconn (i, c) (i + 1, f (i + 1 + 1) + 1)).exists_walk_length_eq_dist
              have hd1 : f (i + 1 + 1) + 1 ≠ f (i + 1 + 1) := fin_three_add_one_ne _
              have hge3 := three_le_walk_length_of_nonconnecting hn f
                (fin_add_one_ne_self (by omega) i).symm hc1 hc2 hd1 (hnext ▸ hd1) p
              rw [hp, dist_comm] at hge3; rw [hz_next] at hle2 ⊢; omega
            · have hz_next : cycleThreeBasisVertex f (i + 1) = (i + 1, f i) := by
                unfold cycleThreeBasisVertex; split_ifs; rw [add_sub_cancel_right]
              have hd_one : X.dist (cycleThreeBasisVertex f (i + 1)) (i, f (i + 1)) = 1 := by
                rw [hz_next, dist_comm]; exact dist_eq_one_iff_adj.mpr hadj_conn
              have hnot_adj : ¬ X.Adj (i, c) (i + 1, f i) := fun hadj ↦
                fin_add_one_ne_self (by omega) i (fst_eq_of_adj_of_ne_neighbors hn f hc1 hc2 hadj)
              have hne_c : (i + 1, f i) ≠ (i, c) := fun h ↦
                fin_add_one_ne_self (by omega) i (Prod.mk.inj h).1
              have hd_ne0 : X.dist (i + 1, f i) (i, c) ≠ 0 :=
                fun h ↦ hne_c (hconn.dist_eq_zero_iff.mp h)
              have hd_ne1 : X.dist (i + 1, f i) (i, c) ≠ 1 :=
                fun h ↦ hnot_adj (dist_eq_one_iff_adj.mp h).symm
              rw [hz_next] at hd_one ⊢; omega
          by_cases ha_x : a = f (i + 1)
          · subst ha_x; exact (hdist_conn b (Ne.symm hab) hb).ne
          · by_cases hb_x : b = f (i + 1)
            · subst hb_x; exact (hdist_conn a ha_x ha).ne'
            · exact (hab ((fin_three_eq_neg_add _ _ a hshift ha_x ha).symm.trans
                (fin_three_eq_neg_add _ _ b hshift hb_x hb))).elim
  · by_cases hjsub : j = i - 1
    · refine ⟨cycleThreeBasisVertex f j, ⟨j, rfl⟩, ?_⟩
      have hisub : i ≠ j - 1 := by
        rw [hjsub]
        exact fun heq ↦ fin_add_one_ne_sub_one hn (i - 1) ((sub_add_cancel i 1).trans heq)
      have h1 := hdist_le_one j b; have h2 := htwo_le hij hisub a; omega
    · refine ⟨cycleThreeBasisVertex f i, ⟨i, rfl⟩, ?_⟩
      have h1 := hdist_le_one i a; have h2 := htwo_le (Ne.symm hij) hjsub b; omega

/-- For every `n ≥ 3`, the upper Sierpiński metric dimension of `cycleGraph n` and `cycleGraph 3`
equals `n`: $\mathrm{Dim}_{\mathrm{S}}(C_n, C_3) = n$. -/
theorem upperSierpinskiMetricDim_cycleGraph_three {n : ℕ} (hn : 3 ≤ n) :
    upperSierpinskiMetricDim (cycleGraph n) (cycleGraph 3) = n := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n → Fin 3) := ⟨fun _ ↦ 0⟩
  refine le_antisymm ?_ ?_
  · rw [upperSierpinskiMetricDim_le_iff]
    intro f
    let Z : Finset (Fin n × Fin 3) := Finset.univ.image (cycleThreeBasisVertex f)
    have hgen : (sierpinskiProd (cycleGraph n) (cycleGraph 3) f).IsMetricGenerator
        (Z : Set (Fin n × Fin 3)) := by
      rw [show (Z : Set (Fin n × Fin 3)) = Set.range (cycleThreeBasisVertex f) by simp [Z]]
      exact isMetricGenerator_range_cycleThreeBasisVertex hn f
    exact (metricDim_le_of_isMetricGenerator hgen).trans (Finset.card_image_le.trans_eq (by simp))
  · let f₀ : Fin n → Fin 3 := fun _ ↦ 0
    refine le_trans ?_ (le_upperSierpinskiMetricDim (cycleGraph n) (cycleGraph 3) f₀)
    obtain ⟨S, hcard, hS⟩ :=
      (sierpinskiProd (cycleGraph n) (cycleGraph 3) f₀).exists_finset_card_eq_metricDim
    rw [← hcard]
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ S.image Prod.fst := by
      intro i _
      have h12 : (i, (1 : Fin 3)) ≠ (i, (2 : Fin 3)) :=
        fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (Prod.mk.inj h).2
      have htwin : ∀ w : Fin n × Fin 3, w ≠ (i, 1) → w ≠ (i, 2) →
          ((sierpinskiProd (cycleGraph n) (cycleGraph 3) f₀).Adj (i, 1) w ↔
            (sierpinskiProd (cycleGraph n) (cycleGraph 3) f₀).Adj (i, 2) w) := by
        rintro ⟨j, c⟩ hw1 hw2
        simp only [sierpinskiProd_adj, f₀, show ((1 : Fin 3) = 0) ↔ False by decide,
          show ((2 : Fin 3) = 0) ↔ False by decide, and_false, false_and, or_false]
        by_cases hij : i = j
        · subst hij
          have hc1 : c ≠ 1 := fun h ↦ hw1 (congrArg (Prod.mk i) h)
          have hc2 : c ≠ 2 := fun h ↦ hw2 (congrArg (Prod.mk i) h)
          simp [cycleGraph_three_adj_iff, hc1.symm, hc2.symm]
        · simp [hij]
      rcases mem_or_mem_of_isMetricGenerator_of_forall_adj_iff hS h12 htwin with h1 | h2
      · exact Finset.mem_image.mpr ⟨(i, 1), h1, rfl⟩
      · exact Finset.mem_image.mpr ⟨(i, 2), h2, rfl⟩
    exact (by simp : n = (Finset.univ : Finset (Fin n)).card).trans_le
      ((Finset.card_le_card hsub).trans Finset.card_image_le)

end UpperCycleThree

/-! ### 3. Sierpiński Metric Dimension of $(C_n, C_3)$ -/

section LowerCycleThree

private def evenCycleVertex {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨2 * i.1, by omega⟩

private lemma evenCycleVertex_inj {k : ℕ} {i j : Fin k} :
    evenCycleVertex i = evenCycleVertex j ↔ i = j := by simp [evenCycleVertex, Fin.ext_iff]

private lemma evenCycleVertex_sub_one_val {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k) (i : Fin k) :
    (evenCycleVertex i - 1).1 = if i.1 = 0 then 2 * k - 1 else 2 * i.1 - 1 := by
  have h1val : (1 : Fin (2 * k)).val = 1 := Fin.val_one' (2 * k) ▸ Nat.mod_eq_of_lt (by omega)
  by_cases hi : i.1 = 0
  · have hev : evenCycleVertex i = 0 := Fin.ext (by simp [evenCycleVertex, hi])
    have h1ne0 : (1 : Fin (2 * k)) ≠ 0 := fun h ↦ by
      have h0 := congrArg Fin.val h; rw [h1val] at h0; exact Nat.one_ne_zero h0
    rw [hev, zero_sub, Fin.val_neg]; simp only [h1ne0, ↓reduceIte, hi]; rw [h1val]
  · have hle : (1 : Fin (2 * k)) ≤ evenCycleVertex i := by
      rw [Fin.le_def, h1val]; dsimp [evenCycleVertex]; omega
    rw [Fin.coe_sub_iff_le.mpr hle, h1val]; simp [evenCycleVertex, hi]

private lemma evenCycleVertex_ne_sub_one {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k) (i j : Fin k) :
    evenCycleVertex i ≠ evenCycleVertex j - 1 := by
  intro heq; have hval := congrArg Fin.val heq
  rw [evenCycleVertex_sub_one_val hk j] at hval
  dsimp [evenCycleVertex] at hval; have := i.2; have := j.2; split_ifs at hval <;> omega

private lemma evenCycleVertex_add_one {k : ℕ} [NeZero k] [NeZero (2 * k)] (hk : 3 ≤ k)
    (i : Fin k) : evenCycleVertex (i + 1) - 1 = evenCycleVertex i + 1 := by
  have h12k : (1 : Fin (2 * k)).val = 1 := Fin.val_one' (2 * k) ▸ Nat.mod_eq_of_lt (by omega)
  have hi2 : (evenCycleVertex i + 1).1 = 2 * i.1 + 1 := by
    rw [Fin.val_add, h12k]; exact Nat.mod_eq_of_lt (by dsimp [evenCycleVertex]; have := i.2; omega)
  ext; rw [evenCycleVertex_sub_one_val (by omega) (i + 1), hi2]
  simp only [fin_add_one_val (by omega) i]; have := i.2
  by_cases hlt : i.1 + 1 < k
  · simp only [hlt, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]; omega
  · simp only [hlt, ↓reduceIte]; omega

private lemma triangleCrownGraph_adj_inr_inl_iff_fin {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k)
    (i : Fin k) (a : Fin (2 * k)) :
    (triangleCrownGraph k).Adj (.inr i) (.inl a) ↔
      a = evenCycleVertex i ∨ a = evenCycleVertex i - 1 := by
  rw [triangleCrownGraph_adj_inr_inl, ← evenCycleVertex_sub_one_val hk i, Fin.ext_iff, Fin.ext_iff]
  rfl

/-- Explicit sequence `sierpinskiCycleThreeMap n : Fin n → Fin 3` ($f_n$) realizing the Sierpiński
metric dimension $\dim_{\mathrm{S}}(C_n, C_3) = 2$ for every $n \ge 3$:
* for even $n$: $(0, 0, 1, 1, 2, 2, 1, 1, \dots)$;
* for odd $n$: $(0, 1, 2)$ followed by period-$4$ blocks of $(2, 0, 1, 2)$ (truncated to $(2, 0)$
  when $n \equiv 1 \pmod 4$). -/
@[expose, nolint defsWithUnderscore] def sierpinskiCycleThreeMap (n : ℕ) (i : Fin n) : Fin 3 :=
  if n % 2 = 0 then
    if i.1 < 2 then 0 else if ((i.1 - 2) / 2) % 2 = 0 then 1 else 2
  else
    if i.1 = 0 then 0 else if i.1 = 1 then 1 else if i.1 = 2 then 2
    else if (i.1 - 3) % 4 = 1 then 0 else if (i.1 - 3) % 4 = 2 then 1 else 2

/-- Definitional unfolding of `sierpinskiCycleThreeMap`. -/
theorem sierpinskiCycleThreeMap_def (n : ℕ) (i : Fin n) :
    sierpinskiCycleThreeMap n i =
      if n % 2 = 0 then
        if i.1 < 2 then 0 else if ((i.1 - 2) / 2) % 2 = 0 then 1 else 2
      else
        if i.1 = 0 then 0 else if i.1 = 1 then 1 else if i.1 = 2 then 2
        else if (i.1 - 3) % 4 = 1 then 0 else if (i.1 - 3) % 4 = 2 then 1 else 2 := rfl

/-- For every `n ≥ 3` and every `i : Fin n`, `sierpinskiCycleThreeMap n` assigns distinct values to
the two neighbors `i + 1` and `i - 1` of `i` in `cycleGraph n`. -/
theorem sierpinskiCycleThreeMap_shift_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    sierpinskiCycleThreeMap n (i + 1) ≠ sierpinskiCycleThreeMap n (i - 1) := by
  have h1val : (1 : Fin n).val = 1 := Fin.val_one' n ▸ Nat.mod_eq_of_lt (by omega)
  have hsub : (i - 1).1 = if i.1 = 0 then n - 1 else i.1 - 1 := by
    by_cases hi0 : i.1 = 0
    · have h1ne0 : (1 : Fin n) ≠ 0 := fun h ↦ by
        have h0 := congrArg Fin.val h; rw [h1val] at h0; exact Nat.one_ne_zero h0
      rw [show i = 0 from Fin.ext hi0, zero_sub, Fin.val_neg]
      simp only [h1ne0, ↓reduceIte, Fin.val_zero]; rw [h1val]
    · have hle : (1 : Fin n) ≤ i := by rw [Fin.le_def, h1val]; omega
      rw [Fin.coe_sub_iff_le.mpr hle, h1val]; simp [hi0]
  intro heq
  have hval := congrArg Fin.val heq
  have := i.2
  simp only [sierpinskiCycleThreeMap_def, fin_add_one_val (by omega) i, hsub] at hval
  split_ifs at hval <;> simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hval <;> omega

private def cycleThreeCrownMap {n : ℕ} [NeZero n] [NeZero (2 * n)] (f : Fin n → Fin 3)
    (p : Fin n × Fin 3) : Fin (2 * n) ⊕ Fin n :=
  if p.2 = f (p.1 + 1) then .inl (evenCycleVertex p.1)
  else if p.2 = f (p.1 - 1) then .inl (evenCycleVertex p.1 - 1) else .inr p.1

private lemma cycleThreeCrownMap_of_add_one {n : ℕ} [NeZero n] [NeZero (2 * n)]
    {f : Fin n → Fin 3} {i : Fin n} {a : Fin 3} (ha1 : a = f (i + 1)) :
    cycleThreeCrownMap f (i, a) = .inl (evenCycleVertex i) := by simp [cycleThreeCrownMap, ha1]

private lemma cycleThreeCrownMap_of_sub_one {n : ℕ} [NeZero n] [NeZero (2 * n)]
    {f : Fin n → Fin 3} {i : Fin n} {a : Fin 3} (ha1 : a ≠ f (i + 1)) (ha2 : a = f (i - 1)) :
    cycleThreeCrownMap f (i, a) = .inl (evenCycleVertex i - 1) := by
  dsimp only [cycleThreeCrownMap]; simp only [ha1, ↓reduceIte]; simp only [ha2, ↓reduceIte]

private lemma cycleThreeCrownMap_of_ne {n : ℕ} [NeZero n] [NeZero (2 * n)]
    {f : Fin n → Fin 3} {i : Fin n} {a : Fin 3} (ha1 : a ≠ f (i + 1)) (ha2 : a ≠ f (i - 1)) :
    cycleThreeCrownMap f (i, a) = .inr i := by simp [cycleThreeCrownMap, ha1, ha2]

private lemma cycleThreeCrownMap_adj_of_nonconnecting {n : ℕ} [NeZero n] [NeZero (2 * n)]
    (hn : 3 ≤ n) {f : Fin n → Fin 3} (hf : ∀ i : Fin n, f (i + 1) ≠ f (i - 1))
    {i j : Fin n} {a b : Fin 3} (ha1 : a ≠ f (i + 1)) (ha2 : a ≠ f (i - 1)) :
    (triangleCrownGraph n).Adj (cycleThreeCrownMap f (i, a)) (cycleThreeCrownMap f (j, b)) ↔
      (sierpinskiProd (cycleGraph n) (cycleGraph 3) f).Adj (i, a) (j, b) := by
  have hn2 : 2 ≤ n := by omega
  rw [cycleThreeCrownMap_of_ne ha1 ha2, sierpinskiProd_adj, cycleGraph_three_adj_iff,
    cycleGraph_adj_iff_eq_add_one_or_sub_one hn]; dsimp only
  by_cases hb1 : b = f (j + 1)
  · rw [cycleThreeCrownMap_of_add_one hb1, triangleCrownGraph_adj_inr_inl_iff_fin hn2,
      evenCycleVertex_inj]
    refine ⟨fun h ↦ h.elim (fun hji ↦ Or.inl ⟨hji.symm, hb1 ▸ hji ▸ ha1⟩)
      (fun h ↦ (evenCycleVertex_ne_sub_one hn2 j i h).elim),
      fun h ↦ h.elim (fun ⟨rfl, _⟩ ↦ Or.inl rfl)
        (fun ⟨hj, h1, _⟩ ↦ hj.elim (fun h ↦ (ha1 (h ▸ h1)).elim) (fun h ↦ (ha2 (h ▸ h1)).elim))⟩
  · by_cases hb2 : b = f (j - 1)
    · rw [cycleThreeCrownMap_of_sub_one hb1 hb2, triangleCrownGraph_adj_inr_inl_iff_fin hn2,
        sub_left_inj, evenCycleVertex_inj]
      refine ⟨fun h ↦ h.elim (fun h ↦ (evenCycleVertex_ne_sub_one hn2 i j h.symm).elim)
        (fun hji ↦ Or.inl ⟨hji.symm, hb2 ▸ hji ▸ ha2⟩),
        fun h ↦ h.elim (fun ⟨rfl, _⟩ ↦ Or.inr rfl)
          (fun ⟨hj, h1, _⟩ ↦ hj.elim (fun h ↦ (ha1 (h ▸ h1)).elim) (fun h ↦ (ha2 (h ▸ h1)).elim))⟩
    · rw [cycleThreeCrownMap_of_ne hb1 hb2, triangleCrownGraph_adj_inr_inr, false_iff]
      exact fun h ↦ h.elim (fun ⟨rfl, hab⟩ ↦ hab ((fin_three_eq_neg_add _ _ a (hf i) ha1 ha2).symm
        |>.trans (fin_three_eq_neg_add _ _ b (hf i) hb1 hb2)))
        (fun ⟨hj, h1, _⟩ ↦ hj.elim (fun h ↦ ha1 (h ▸ h1)) (fun h ↦ ha2 (h ▸ h1)))

private lemma cycleThreeCrownMap_adj_iff {n : ℕ} [NeZero n] [NeZero (2 * n)] (hn : 3 ≤ n)
    {f : Fin n → Fin 3} (hf : ∀ i : Fin n, f (i + 1) ≠ f (i - 1)) (x y : Fin n × Fin 3) :
    (triangleCrownGraph n).Adj (cycleThreeCrownMap f x) (cycleThreeCrownMap f y) ↔
      (sierpinskiProd (cycleGraph n) (cycleGraph 3) f).Adj x y := by
  have hn2 : 2 ≤ n := by omega
  have h2n : 3 ≤ 2 * n := by omega
  have hpm : ∀ (i j : Fin n) (a b : Fin 3), a = f (i + 1) → b ≠ f (j + 1) → b = f (j - 1) →
      ((triangleCrownGraph n).Adj (cycleThreeCrownMap f (i, a)) (cycleThreeCrownMap f (j, b)) ↔
        (sierpinskiProd (cycleGraph n) (cycleGraph 3) f).Adj (i, a) (j, b)) := by
    intro i j a b ha1 hb1 hb2
    rw [cycleThreeCrownMap_of_add_one ha1, cycleThreeCrownMap_of_sub_one hb1 hb2,
      triangleCrownGraph_adj_inl_inl, cycleGraph_adj_iff_eq_add_one_or_sub_one h2n,
      ← evenCycleVertex_add_one hn i, sub_left_inj, sub_left_inj, evenCycleVertex_inj,
      evenCycleVertex_inj, sierpinskiProd_adj, cycleGraph_three_adj_iff,
      cycleGraph_adj_iff_eq_add_one_or_sub_one hn]
    dsimp only
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact Or.inr ⟨Or.inl rfl, ha1, hb2.trans (congrArg f (add_sub_cancel_right i 1))⟩
      · exact Or.inl ⟨rfl, ha1.trans_ne (hb2 ▸ hf j)⟩
    · rintro (⟨rfl, -⟩ | ⟨rfl | rfl, h1, -⟩)
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact (hf i (ha1.symm.trans h1)).elim
  rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩
  by_cases ha1 : a = f (i + 1)
  · by_cases hb1 : b = f (j + 1)
    · rw [cycleThreeCrownMap_of_add_one ha1, cycleThreeCrownMap_of_add_one hb1,
        triangleCrownGraph_adj_inl_inl, cycleGraph_adj_iff_eq_add_one_or_sub_one h2n,
        ← evenCycleVertex_add_one hn i, sierpinskiProd_adj, cycleGraph_three_adj_iff,
        cycleGraph_adj_iff_eq_add_one_or_sub_one hn]
      dsimp only
      refine ⟨fun h ↦ h.elim (fun h ↦ (evenCycleVertex_ne_sub_one hn2 j (i + 1) h).elim)
        (fun h ↦ (evenCycleVertex_ne_sub_one hn2 j i h).elim), ?_⟩
      rintro (⟨rfl, hab⟩ | ⟨rfl | rfl, h1, h2⟩)
      · exact (hab (ha1.trans hb1.symm)).elim
      · exact (hf (i + 1) (by rw [add_sub_cancel_right]; exact hb1.symm.trans h2)).elim
      · exact (hf i (ha1.symm.trans h1)).elim
    · by_cases hb2 : b = f (j - 1)
      · exact hpm i j a b ha1 hb1 hb2
      · rw [adj_comm (triangleCrownGraph n), adj_comm (sierpinskiProd (cycleGraph n) _ _)]
        exact cycleThreeCrownMap_adj_of_nonconnecting hn hf hb1 hb2
  · by_cases ha2 : a = f (i - 1)
    · by_cases hb1 : b = f (j + 1)
      · rw [adj_comm (triangleCrownGraph n), adj_comm (sierpinskiProd (cycleGraph n) _ _)]
        exact hpm j i b a hb1 ha1 ha2
      · by_cases hb2 : b = f (j - 1)
        · have hsub2 : evenCycleVertex i - 1 - 1 = evenCycleVertex (i - 1) := by
            have h := evenCycleVertex_add_one hn (i - 1)
            rw [sub_add_cancel] at h; rw [h, add_sub_cancel_right]
          rw [cycleThreeCrownMap_of_sub_one ha1 ha2, cycleThreeCrownMap_of_sub_one hb1 hb2,
            triangleCrownGraph_adj_inl_inl, cycleGraph_adj_iff_eq_add_one_or_sub_one h2n,
            sub_add_cancel, hsub2, sierpinskiProd_adj, cycleGraph_three_adj_iff,
            cycleGraph_adj_iff_eq_add_one_or_sub_one hn]
          dsimp only
          refine ⟨fun h ↦ h.elim (fun h ↦ (evenCycleVertex_ne_sub_one hn2 i j h.symm).elim)
            (fun h ↦ (evenCycleVertex_ne_sub_one hn2 (i - 1) j h.symm).elim), ?_⟩
          rintro (⟨rfl, hab⟩ | ⟨rfl | rfl, h1, h2⟩)
          · exact (hab (ha2.trans hb2.symm)).elim
          · exact (hf i (h1.symm.trans ha2)).elim
          · exact (hf (i - 1) (by rw [sub_add_cancel]; exact h2.symm.trans hb2)).elim
        · rw [adj_comm (triangleCrownGraph n), adj_comm (sierpinskiProd (cycleGraph n) _ _)]
          exact cycleThreeCrownMap_adj_of_nonconnecting hn hf hb1 hb2
    · exact cycleThreeCrownMap_adj_of_nonconnecting hn hf ha1 ha2

/-- Whenever `f (i + 1) ≠ f (i - 1)` for every `i : Fin n` (`n ≥ 3`), the Sierpiński product
`sierpinskiProd (cycleGraph n) (cycleGraph 3) f` is isomorphic to `triangleCrownGraph n` ($F_n$). -/
@[nolint defsWithUnderscore]
def sierpinskiProdCycleThreeIsoTriangleCrown {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (f : Fin n → Fin 3) (hf : ∀ i : Fin n, f (i + 1) ≠ f (i - 1)) :
    sierpinskiProd (cycleGraph n) (cycleGraph 3) f ≃g triangleCrownGraph n where
  toFun p :=
    if p.2 = f (p.1 + 1) then .inl ⟨2 * p.1.1, by have := p.1.2; omega⟩
    else if p.2 = f (p.1 - 1) then
      .inl ⟨if p.1.1 = 0 then 2 * n - 1 else 2 * p.1.1 - 1, by
        have := p.1.2; split_ifs <;> omega⟩
    else .inr p.1
  invFun
    | .inl a =>
      if a.1 % 2 = 0 then
        let i : Fin n := ⟨a.1 / 2, by have := a.2; omega⟩
        (i, f (i + 1))
      else
        let i : Fin n := ⟨if a.1 + 1 = 2 * n then 0 else (a.1 + 1) / 2, by
          have := a.2; split_ifs <;> omega⟩
        (i, f (i - 1))
    | .inr i => (i, -(f (i - 1) + f (i + 1)))
  left_inv := fun ⟨i, c⟩ ↦ by
    by_cases hc1 : c = f (i + 1)
    · subst hc1
      have hev : (2 * i.1) % 2 = 0 := by omega
      have hdiv : (⟨2 * i.1 / 2, by omega⟩ : Fin n) = i := by ext; dsimp; omega
      simp only [↓reduceIte, hev]; rw [hdiv]
    · by_cases hc2 : c = f (i - 1)
      · subst hc2
        have hodd : ¬ (if i.1 = 0 then 2 * n - 1 else 2 * i.1 - 1) % 2 = 0 := by
          have := i.2; split_ifs <;> omega
        have hrec : (⟨if (if i.1 = 0 then 2 * n - 1 else 2 * i.1 - 1) + 1 = 2 * n then 0
            else ((if i.1 = 0 then 2 * n - 1 else 2 * i.1 - 1) + 1) / 2,
              by have := i.2; split_ifs <;> omega⟩ : Fin n) = i := by
          ext; dsimp; have := i.2; split_ifs <;> omega
        simp only [hc1, ↓reduceIte, hodd]; rw [hrec]
      · simp only [hc1, hc2, ↓reduceIte]
        exact Prod.ext rfl (fin_three_eq_neg_add _ _ c (hf i) hc1 hc2)
  right_inv := fun x ↦ by
    rcases x with a | i
    · by_cases hev : a.1 % 2 = 0
      · simp only [hev, ↓reduceIte]; congr 1; ext; dsimp; omega
      · simp only [hev, ↓reduceIte]
        let i₀ : Fin n := ⟨if a.1 + 1 = 2 * n then 0 else (a.1 + 1) / 2, by
          have := a.2; split_ifs <;> omega⟩
        have hne_add : f (i₀ - 1) ≠ f (i₀ + 1) := (hf i₀).symm
        change (if f (i₀ - 1) = f (i₀ + 1) then _ else _) = Sum.inl a
        simp only [hne_add, ↓reduceIte]; congr 1; ext; dsimp [i₀]; have := a.2; split_ifs <;> omega
    · have ⟨hne1, hne2⟩ := fin_three_neg_add_ne (f (i + 1)) (f (i - 1)) (hf i)
      change (if -(f (i - 1) + f (i + 1)) = f (i + 1) then _
        else if -(f (i - 1) + f (i + 1)) = f (i - 1) then _ else Sum.inr i) = Sum.inr i
      simp only [hne1, hne2, ↓reduceIte]
  map_rel_iff' {x y} := by
    have : NeZero (2 * n) := ⟨by omega⟩
    have hn2 : 2 ≤ n := by omega
    have hto : ∀ p : Fin n × Fin 3,
        (if p.2 = f (p.1 + 1) then Sum.inl (⟨2 * p.1.1, by have := p.1.2; omega⟩ : Fin (2 * n))
        else if p.2 = f (p.1 - 1) then
          Sum.inl ⟨if p.1.1 = 0 then 2 * n - 1 else 2 * p.1.1 - 1, by
            have := p.1.2; split_ifs <;> omega⟩
        else Sum.inr p.1) = cycleThreeCrownMap f p := fun ⟨k, c⟩ ↦ by
      have hodd : (⟨if k.1 = 0 then 2 * n - 1 else 2 * k.1 - 1, by
          have := k.2; split_ifs <;> omega⟩ : Fin (2 * n)) = evenCycleVertex k - 1 :=
        Fin.ext (evenCycleVertex_sub_one_val hn2 k).symm
      dsimp only [cycleThreeCrownMap]; rw [hodd]; rfl
    simp only [Equiv.coe_fn_mk, hto]; exact cycleThreeCrownMap_adj_iff hn hf x y

/-- For every `n ≥ 3`, the Sierpiński metric dimension of `cycleGraph n` and `cycleGraph 3` equals
`2`: $\dim_{\mathrm{S}}(C_n, C_3) = 2$. -/
theorem sierpinskiMetricDim_cycleGraph_three {n : ℕ} (hn : 3 ≤ n) :
    sierpinskiMetricDim (cycleGraph n) (cycleGraph 3) = 2 := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n → Fin 3) := ⟨fun _ ↦ 0⟩
  have : Nontrivial (Fin n × Fin 3) :=
    ⟨(⟨0, by omega⟩, 0), (⟨0, by omega⟩, 1),
      fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (Prod.mk.inj h).2⟩
  refine le_antisymm ?_ ?_
  · calc
      sierpinskiMetricDim (cycleGraph n) (cycleGraph 3) ≤
          (sierpinskiProd (cycleGraph n) (cycleGraph 3)
            (sierpinskiCycleThreeMap n)).metricDim :=
        sierpinskiMetricDim_le (cycleGraph n) (cycleGraph 3) (sierpinskiCycleThreeMap n)
      _ = (triangleCrownGraph n).metricDim :=
        (sierpinskiProdCycleThreeIsoTriangleCrown hn (sierpinskiCycleThreeMap n)
          (sierpinskiCycleThreeMap_shift_ne hn)).metricDim_eq
      _ = 2 := metricDim_triangleCrownGraph hn
  · rw [le_sierpinskiMetricDim_iff]
    intro f
    exact two_le_metricDim_of_forall_isNonLeaf (isNonLeaf_sierpinskiProd_cycleGraph_three f)

end LowerCycleThree

/-! ### 4. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Concrete evaluation of the upper Sierpiński metric dimension on $(C_5, C_3)$:
$\mathrm{Dim}_{\mathrm{S}}(C_5, C_3) = 5$. -/
theorem upperSierpinskiMetricDim_cycleGraph_five_three :
    upperSierpinskiMetricDim (cycleGraph 5) (cycleGraph 3) = 5 :=
  upperSierpinskiMetricDim_cycleGraph_three (by decide)

/-- Concrete evaluation of the Sierpiński metric dimension on $(C_5, C_3)$:
$\dim_{\mathrm{S}}(C_5, C_3) = 2$. -/
theorem sierpinskiMetricDim_cycleGraph_five_three :
    sierpinskiMetricDim (cycleGraph 5) (cycleGraph 3) = 2 :=
  sierpinskiMetricDim_cycleGraph_three (by decide)

/-- Concrete evaluation of the metric dimension of the Sierpiński product
`sierpinskiProd (cycleGraph 5) (cycleGraph 3) (sierpinskiCycleThreeMap 5)`, confirming that
`sierpinskiCycleThreeMap 5` attains metric dimension `2`. -/
theorem metricDim_sierpinskiProd_cycleGraph_five_three :
    (sierpinskiProd (cycleGraph 5) (cycleGraph 3) (sierpinskiCycleThreeMap 5)).metricDim = 2 :=
  (sierpinskiProdCycleThreeIsoTriangleCrown (by decide) (sierpinskiCycleThreeMap 5)
    (sierpinskiCycleThreeMap_shift_ne (by decide))).metricDim_eq.trans
    (metricDim_triangleCrownGraph (by decide))

end Witnesses

end Papers.arxiv_2309_15196
