module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canh V. Pham, Tan D. Tran, Dung T. K. Ha,
   My T. Thai, "Linear Query Approximation Algorithms for Non-monotone Submodular Maximization
   under Knapsack Constraint", arXiv:2305.10292, https://arxiv.org/abs/2305.10292. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10292.DLABase

import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 3 (`DLA`): Feasibility, Lemmas 3-4, and Theorem 3 (`(6 + ε)`-Approximation)

This module proves feasibility, Lemma 3 (`lem:dla1`, `main.tex:385-392`), Lemma 4 (`lem:dla2`,
`main.tex:393-400`), and the `(6 + ε)` approximation guarantee of Theorem 3 (`theo:dla`,
`main.tex:401-436`) for Algorithm 3 (`DLA`) of Pham, Tran, Ha, and Thai (`arXiv:2305.10292`).

## Main results

* `Papers.arxiv_2305_10292.dlaAlg_feasible`: `dlaAlg` always outputs a feasible solution
  (`S ⊆ V` and `c(S) ≤ B`).
* `Papers.arxiv_2305_10292.dla_lemma_3`: Lemma 3 (`lem:dla1`), clauses (a)-(d) when
  `c(r) < (1 - ε') B`.
* `Papers.arxiv_2305_10292.dla_lemma_4`: Lemma 4 (`lem:dla2`), clauses (e)-(h) when
  `c(r) ≥ (1 - ε') B`.
* `Papers.arxiv_2305_10292.dla_theorem_3_approx`,
  `Papers.arxiv_2305_10292.dla_theorem_3_optValue`: Theorem 3 (`theo:dla`),
  `f O ≤ (6 + ε) * f (dlaAlg f c B xs ε)` for every `ε ∈ (0, 1)`.
-/

public section

open Cslib.Algorithms.Lean.Submodular
open scoped BigOperators

namespace Papers.arxiv_2305_10292

/-! ## Phase 1 and Phase 2 structural invariants -/

private structure DLAPassInv {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B : ℝ) (u : List α)
    (xl yl : List α) : Prop where
  xl_nodup : xl.Nodup
  yl_nodup : yl.Nodup
  disj : Disjoint xl.toFinset yl.toFinset
  xl_sub : xl.toFinset ⊆ u.toFinset
  yl_sub : yl.toFinset ⊆ u.toFinset
  xl_cost : modularSum c xl.toFinset ≤ B
  yl_cost : modularSum c yl.toFinset ≤ B
  xl_gain_nonneg : ∀ t (ht : t < xl.length),
    0 ≤ marginalGain f (prefixFinset xl t) (xl[t]'ht)
  yl_gain_nonneg : ∀ t (ht : t < yl.length),
    0 ≤ marginalGain f (prefixFinset yl t) (yl[t]'ht)

private theorem dlaStep_preserves_prefix {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B θ : ℝ) (e : α) (st : List α × List α) :
    st.1 <+: (dlaStep f c B θ e st).1 ∧ st.2 <+: (dlaStep f c B θ e st).2 := by
  rw [dlaStep_eq]
  dsimp only
  split_ifs
  all_goals first
    | exact ⟨List.prefix_rfl, List.prefix_rfl⟩
    | exact ⟨List.prefix_append _ _, List.prefix_rfl⟩
    | exact ⟨List.prefix_rfl, List.prefix_append _ _⟩

private theorem dlaPass_preserves_prefix {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B θ : ℝ) (rem : List α) (st : List α × List α) :
    st.1 <+: (dlaPass f c B θ rem st).1 ∧ st.2 <+: (dlaPass f c B θ rem st).2 := by
  induction rem generalizing st with
  | nil => rw [dlaPass_nil]; exact ⟨List.prefix_rfl, List.prefix_rfl⟩
  | cons e rest ih =>
      rw [dlaPass_cons]
      have h1 := dlaStep_preserves_prefix f c B θ e st
      have h2 := ih (dlaStep f c B θ e st)
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem dlaPhase1Loop_prefix_le {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (dlaPhase1Loop f c B Γ ε' u k₁).1 <+: (dlaPhase1Loop f c B Γ ε' u k₂).1 ∧
    (dlaPhase1Loop f c B Γ ε' u k₁).2 <+: (dlaPhase1Loop f c B Γ ε' u k₂).2 := by
  induction hk with
  | refl => exact ⟨List.prefix_rfl, List.prefix_rfl⟩
  | @step m _ ih =>
      rw [dlaPhase1Loop_succ]
      have hstep := dlaPass_preserves_prefix f c B (dlaTheta Γ ε' B m) u
        (dlaPhase1Loop f c B Γ ε' u m)
      exact ⟨ih.1.trans hstep.1, ih.2.trans hstep.2⟩

private theorem dlaPassInv_append_left {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} {u xl yl : List α} {e : α}
    (hinv : DLAPassInv f c B u xl yl) (he_u : e ∈ u)
    (heX : e ∉ xl.toFinset) (heY : e ∉ yl.toFinset)
    (hcost : modularSum c (insert e xl.toFinset) ≤ B)
    (hgain : 0 ≤ marginalGain f xl.toFinset e) :
    DLAPassInv f c B u (xl ++ [e]) yl := by
  have hins : (xl ++ [e]).toFinset = insert e xl.toFinset := by ext x; simp
  refine ⟨?_, hinv.yl_nodup, ?_, ?_, hinv.yl_sub, ?_, hinv.yl_cost, ?_, hinv.yl_gain_nonneg⟩
  · exact List.nodup_append.mpr ⟨hinv.xl_nodup, List.nodup_singleton e,
      fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; intro h; exact heX (List.mem_toFinset.mpr (h ▸ ha))⟩
  · rw [hins]; exact Finset.disjoint_insert_left.mpr ⟨heY, hinv.disj⟩
  · rw [hins]; exact Finset.insert_subset_iff.mpr ⟨List.mem_toFinset.mpr he_u, hinv.xl_sub⟩
  · rw [hins]; exact hcost
  · intro t ht
    rw [List.length_append, List.length_singleton] at ht
    by_cases htl : t < xl.length
    · have hpf : prefixFinset (xl ++ [e]) t = prefixFinset xl t :=
        (prefixFinset_of_isPrefix (List.prefix_append xl [e]) (le_of_lt htl)).symm
      rw [hpf, List.getElem_append_left htl]
      exact hinv.xl_gain_nonneg t htl
    · have hteq : t = xl.length := by omega
      subst hteq
      have hpf : prefixFinset (xl ++ [e]) xl.length = xl.toFinset :=
        prefixFinset_append_length xl [e]
      have hget : (xl ++ [e])[xl.length] = e := by simp
      rw [hpf, hget]; exact hgain

private theorem dlaPassInv_symm {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B : ℝ} {u xl yl : List α}
    (hinv : DLAPassInv f c B u xl yl) : DLAPassInv f c B u yl xl :=
  ⟨hinv.yl_nodup, hinv.xl_nodup, hinv.disj.symm, hinv.yl_sub, hinv.xl_sub,
    hinv.yl_cost, hinv.xl_cost, hinv.yl_gain_nonneg, hinv.xl_gain_nonneg⟩

private theorem dlaStep_inv {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B θ : ℝ} {u : List α} {e : α} {xl yl : List α}
    (hinv : DLAPassInv f c B u xl yl) (he_u : e ∈ u) (hce : 0 < c e) (hθ : 0 ≤ θ) :
    let st := dlaStep f c B θ e (xl, yl)
    DLAPassInv f c B u st.1 st.2 := by
  dsimp only
  rw [dlaStep_eq]
  dsimp only
  split_ifs with hmem hboth _ hcanX hcanY
  · exact hinv
  · exact dlaPassInv_append_left hinv he_u (fun h => hmem (Or.inl h)) (fun h => hmem (Or.inr h))
      hboth.1.1 (by have := (le_div_iff₀ hce).mp hboth.1.2; nlinarith)
  · exact dlaPassInv_symm (dlaPassInv_append_left (dlaPassInv_symm hinv) he_u
      (fun h => hmem (Or.inr h)) (fun h => hmem (Or.inl h))
      hboth.2.1 (by have := (le_div_iff₀ hce).mp hboth.2.2; nlinarith))
  · exact dlaPassInv_append_left hinv he_u (fun h => hmem (Or.inl h)) (fun h => hmem (Or.inr h))
      hcanX.1 (by have := (le_div_iff₀ hce).mp hcanX.2; nlinarith)
  · exact dlaPassInv_symm (dlaPassInv_append_left (dlaPassInv_symm hinv) he_u
      (fun h => hmem (Or.inr h)) (fun h => hmem (Or.inl h))
      hcanY.1 (by have := (le_div_iff₀ hce).mp hcanY.2; nlinarith))
  · exact hinv

private theorem dlaPass_inv {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B θ : ℝ} {u rem : List α} {st : List α × List α}
    (hinv : DLAPassInv f c B u st.1 st.2)
    (hrem : ∀ e ∈ rem, e ∈ u) (hc : ∀ e ∈ u, 0 < c e) (hθ : 0 ≤ θ) :
    let res := dlaPass f c B θ rem st
    DLAPassInv f c B u res.1 res.2 := by
  induction rem generalizing st with
  | nil => simpa [dlaPass_nil] using hinv
  | cons e rest ih =>
      dsimp only
      rw [dlaPass_cons]
      have h1 := dlaStep_inv hinv (hrem e List.mem_cons_self)
        (hc e (hrem e List.mem_cons_self)) hθ
      exact ih h1 (fun x hx => hrem x (List.mem_cons_of_mem _ hx))

private theorem dlaPhase1Loop_inv {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B Γ ε' : ℝ} {u : List α}
    (hB : 0 < B) (hΓ : 0 ≤ Γ) (h0 : 0 < ε') (h1 : ε' < 1)
    (hc : ∀ e ∈ u, 0 < c e) (k : ℕ) :
    let res := dlaPhase1Loop f c B Γ ε' u k
    DLAPassInv f c B u res.1 res.2 := by
  induction k with
  | zero =>
      dsimp only; rw [dlaPhase1Loop_zero]
      exact ⟨List.nodup_nil, List.nodup_nil, Finset.disjoint_empty_left _,
        by simp, by simp, by simp [modularSum, le_of_lt hB],
        by simp [modularSum, le_of_lt hB], fun _ ht => by simp at ht, fun _ ht => by simp at ht⟩
  | succ k ih =>
      dsimp only; rw [dlaPhase1Loop_succ]
      exact dlaPass_inv ih (fun _ h => h) hc (dlaTheta_nonneg hΓ h0 h1 hB k)

private theorem dlaPass_element_props {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B θ : ℝ} {rem : List α} {st : List α × List α}
    (hc : ∀ e ∈ rem, 0 < c e) :
    let res := dlaPass f c B θ rem st
    (∀ t (ht : t < res.1.length), st.1.length ≤ t →
      θ * c (res.1[t]'ht) ≤ marginalGain f (prefixFinset res.1 t) (res.1[t]'ht) ∧
      ∃ s ≤ res.2.length,
        modularSum c (insert (res.1[t]'ht) (prefixFinset res.2 s)) ≤ B →
          marginalGain f (prefixFinset res.2 s) (res.1[t]'ht) ≤
            marginalGain f (prefixFinset res.1 t) (res.1[t]'ht)) ∧
    (∀ t (ht : t < res.2.length), st.2.length ≤ t →
      θ * c (res.2[t]'ht) ≤ marginalGain f (prefixFinset res.2 t) (res.2[t]'ht) ∧
      ∃ s ≤ res.1.length,
        modularSum c (insert (res.2[t]'ht) (prefixFinset res.1 s)) ≤ B →
          marginalGain f (prefixFinset res.1 s) (res.2[t]'ht) ≤
            marginalGain f (prefixFinset res.2 t) (res.2[t]'ht)) ∧
    (∀ e ∈ rem, e ∉ res.1.toFinset → e ∉ res.2.toFinset →
      (∃ s ≤ res.1.length,
        modularSum c (insert e (prefixFinset res.1 s)) ≤ B →
          marginalGain f (prefixFinset res.1 s) e < θ * c e) ∧
      (∃ s ≤ res.2.length,
        modularSum c (insert e (prefixFinset res.2 s)) ≤ B →
          marginalGain f (prefixFinset res.2 s) e < θ * c e)) := by
  induction rem generalizing st with
  | nil =>
      refine ⟨fun t ht hge => by rw [dlaPass_nil] at ht; omega,
        fun t ht hge => by rw [dlaPass_nil] at ht; omega,
        fun _ he => by simp at he⟩
  | cons e rest ih =>
      have hce : 0 < c e := hc e List.mem_cons_self
      let st1 := dlaStep f c B θ e st
      have hpre1 := dlaStep_preserves_prefix f c B θ e st
      have hpre2 := dlaPass_preserves_prefix f c B θ rest st1
      have hres_eq : dlaPass f c B θ (e :: rest) st = dlaPass f c B θ rest st1 :=
        dlaPass_cons f c B θ e rest st
      set res := dlaPass f c B θ rest st1
      obtain ⟨ihX, ihY, ihSkip⟩ := ih (st := st1) (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      have hstepX : ∀ t (ht : t < st1.1.length), st.1.length ≤ t →
          θ * c (st1.1[t]'ht) ≤ marginalGain f (prefixFinset st1.1 t) (st1.1[t]'ht) ∧
          ∃ s ≤ st1.2.length,
            modularSum c (insert (st1.1[t]'ht) (prefixFinset st1.2 s)) ≤ B →
              marginalGain f (prefixFinset st1.2 s) (st1.1[t]'ht) ≤
                marginalGain f (prefixFinset st1.1 t) (st1.1[t]'ht) := by
        intro t ht hge
        have hst1_def : st1 = dlaStep f c B θ e st := rfl
        rw [dlaStep_eq] at hst1_def
        dsimp only at hst1_def
        split_ifs at hst1_def with hmem hboth hge' hcanX hcanY
        · rw [hst1_def] at ht; omega
        · have hteq : t = st.1.length := by rw [hst1_def] at ht; simp at ht; omega
          subst hteq
          have hget : st1.1[st.1.length]'ht = e := by simp [hst1_def]
          have hpfX : prefixFinset st1.1 st.1.length = st.1.toFinset := by
            rw [hst1_def]; simp
          have hpfY : prefixFinset st1.2 st.2.length = st.2.toFinset := by
            rw [hst1_def]; simp
          rw [hget, hpfX]
          refine ⟨(le_div_iff₀ hce).mp hboth.1.2, st.2.length, by simp [hst1_def], fun _ => ?_⟩
          rw [hpfY]; exact (div_le_div_iff_of_pos_right hce).mp hge'
        · rw [hst1_def] at ht; simp at ht; omega
        · have hteq : t = st.1.length := by rw [hst1_def] at ht; simp at ht; omega
          subst hteq
          have hget : st1.1[st.1.length]'ht = e := by simp [hst1_def]
          have hpfX : prefixFinset st1.1 st.1.length = st.1.toFinset := by
            rw [hst1_def]; simp
          have hpfY : prefixFinset st1.2 st.2.length = st.2.toFinset := by
            rw [hst1_def]; simp
          rw [hget, hpfX]
          refine ⟨(le_div_iff₀ hce).mp hcanX.2, st.2.length, by simp [hst1_def], fun hcostY => ?_⟩
          rw [hpfY] at hcostY ⊢
          have hnotY : ¬ (θ ≤ marginalGain f st.2.toFinset e / c e) :=
            fun hθY => hboth ⟨hcanX, ⟨hcostY, hθY⟩⟩
          push Not at hnotY
          exact le_of_lt ((div_lt_div_iff_of_pos_right hce).mp (lt_of_lt_of_le hnotY hcanX.2))
        · rw [hst1_def] at ht; simp at ht; omega
        · rw [hst1_def] at ht; omega
      have hstepY : ∀ t (ht : t < st1.2.length), st.2.length ≤ t →
          θ * c (st1.2[t]'ht) ≤ marginalGain f (prefixFinset st1.2 t) (st1.2[t]'ht) ∧
          ∃ s ≤ st1.1.length,
            modularSum c (insert (st1.2[t]'ht) (prefixFinset st1.1 s)) ≤ B →
              marginalGain f (prefixFinset st1.1 s) (st1.2[t]'ht) ≤
                marginalGain f (prefixFinset st1.2 t) (st1.2[t]'ht) := by
        intro t ht hge
        have hst1_def : st1 = dlaStep f c B θ e st := rfl
        rw [dlaStep_eq] at hst1_def
        dsimp only at hst1_def
        split_ifs at hst1_def with hmem hboth hge' hcanX hcanY
        · rw [hst1_def] at ht; omega
        · rw [hst1_def] at ht; simp at ht; omega
        · have hteq : t = st.2.length := by rw [hst1_def] at ht; simp at ht; omega
          subst hteq
          have hget : st1.2[st.2.length]'ht = e := by simp [hst1_def]
          have hpfY : prefixFinset st1.2 st.2.length = st.2.toFinset := by
            rw [hst1_def]; simp
          have hpfX : prefixFinset st1.1 st.1.length = st.1.toFinset := by
            rw [hst1_def]; simp
          rw [hget, hpfY]
          refine ⟨(le_div_iff₀ hce).mp hboth.2.2, st.1.length, by simp [hst1_def], fun _ => ?_⟩
          rw [hpfX]; push Not at hge'
          exact le_of_lt ((div_lt_div_iff_of_pos_right hce).mp hge')
        · rw [hst1_def] at ht; simp at ht; omega
        · have hteq : t = st.2.length := by rw [hst1_def] at ht; simp at ht; omega
          subst hteq
          have hget : st1.2[st.2.length]'ht = e := by simp [hst1_def]
          have hpfY : prefixFinset st1.2 st.2.length = st.2.toFinset := by
            rw [hst1_def]; simp
          have hpfX : prefixFinset st1.1 st.1.length = st.1.toFinset := by
            rw [hst1_def]; simp
          rw [hget, hpfY]
          refine ⟨(le_div_iff₀ hce).mp hcanY.2, st.1.length, by simp [hst1_def], fun hcostX => ?_⟩
          rw [hpfX] at hcostX ⊢
          have hnotX : ¬ (θ ≤ marginalGain f st.1.toFinset e / c e) :=
            fun hθX => hcanX ⟨hcostX, hθX⟩
          push Not at hnotX
          exact le_of_lt ((div_lt_div_iff_of_pos_right hce).mp (lt_of_lt_of_le hnotX hcanY.2))
        · rw [hst1_def] at ht; omega
      have hstepSkip : e ∉ st1.1.toFinset → e ∉ st1.2.toFinset →
          (modularSum c (insert e st.1.toFinset) ≤ B →
            marginalGain f st.1.toFinset e < θ * c e) ∧
          (modularSum c (insert e st.2.toFinset) ≤ B →
            marginalGain f st.2.toFinset e < θ * c e) := by
        intro he1 he2
        have hst1_def : st1 = dlaStep f c B θ e st := rfl
        rw [dlaStep_eq] at hst1_def
        dsimp only at hst1_def
        split_ifs at hst1_def with hmem hboth hge' hcanX hcanY
        · rw [hst1_def] at he1 he2
          rcases hmem with h1 | h2
          · exact False.elim (he1 h1)
          · exact False.elim (he2 h2)
        · rw [hst1_def] at he1; simp at he1
        · rw [hst1_def] at he2; simp at he2
        · rw [hst1_def] at he1; simp at he1
        · rw [hst1_def] at he2; simp at he2
        · constructor
          · intro hcostX
            have hnotX : ¬ (θ ≤ marginalGain f st.1.toFinset e / c e) :=
              fun hθX => hcanX ⟨hcostX, hθX⟩
            push Not at hnotX
            exact (div_lt_iff₀ hce).mp hnotX
          · intro hcostY
            have hnotY : ¬ (θ ≤ marginalGain f st.2.toFinset e / c e) :=
              fun hθY => hcanY ⟨hcostY, hθY⟩
            push Not at hnotY
            exact (div_lt_iff₀ hce).mp hnotY
      dsimp only
      rw [hres_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro t ht hge
        by_cases ht1 : st1.1.length ≤ t
        · exact ihX t ht ht1
        · have ht1' : t < st1.1.length := by omega
          obtain ⟨h1, s, hs, h2⟩ := hstepX t ht1' hge
          have hget : res.1[t]'ht = st1.1[t]'ht1' := by
            obtain ⟨r, hr⟩ := hpre2.1
            simp only [← hr, List.getElem_append_left ht1']
          have hpf : prefixFinset res.1 t = prefixFinset st1.1 t :=
            (prefixFinset_of_isPrefix hpre2.1 (le_of_lt ht1')).symm
          rw [hget, hpf]
          refine ⟨h1, s, le_trans hs hpre2.2.length_le, ?_⟩
          rw [(prefixFinset_of_isPrefix hpre2.2 hs).symm]; exact h2
      · intro t ht hge
        by_cases ht1 : st1.2.length ≤ t
        · exact ihY t ht ht1
        · have ht1' : t < st1.2.length := by omega
          obtain ⟨h1, s, hs, h2⟩ := hstepY t ht1' hge
          have hget : res.2[t]'ht = st1.2[t]'ht1' := by
            obtain ⟨r, hr⟩ := hpre2.2
            simp only [← hr, List.getElem_append_left ht1']
          have hpf : prefixFinset res.2 t = prefixFinset st1.2 t :=
            (prefixFinset_of_isPrefix hpre2.2 (le_of_lt ht1')).symm
          rw [hget, hpf]
          refine ⟨h1, s, le_trans hs hpre2.1.length_le, ?_⟩
          rw [(prefixFinset_of_isPrefix hpre2.1 hs).symm]; exact h2
      · intro x hx hx1 hx2
        rcases List.mem_cons.mp hx with rfl | hx'
        · have he1 : x ∉ st1.1.toFinset := fun h =>
            hx1 (List.mem_toFinset.mpr (hpre2.1.subset (List.mem_toFinset.mp h)))
          have he2 : x ∉ st1.2.toFinset := fun h =>
            hx2 (List.mem_toFinset.mpr (hpre2.2.subset (List.mem_toFinset.mp h)))
          obtain ⟨hskX, hskY⟩ := hstepSkip he1 he2
          have hpreX := hpre1.1.trans hpre2.1
          have hpreY := hpre1.2.trans hpre2.2
          refine ⟨⟨st.1.length, hpreX.length_le, ?_⟩, ⟨st.2.length, hpreY.length_le, ?_⟩⟩
          · rw [← toFinset_eq_prefixFinset_of_isPrefix hpreX]; exact hskX
          · rw [← toFinset_eq_prefixFinset_of_isPrefix hpreY]; exact hskY
        · exact ihSkip x hx' hx1 hx2

private theorem dlaPhase1_elem_round {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B Γ ε' : ℝ} {u : List α}
    (hc : ∀ e ∈ u, 0 < c e) (k : ℕ) :
    let st := dlaPhase1Loop f c B Γ ε' u k
    (∀ t (ht : t < st.1.length), ∃ r < k,
      dlaTheta Γ ε' B r * c (st.1[t]'ht) ≤ marginalGain f (prefixFinset st.1 t) (st.1[t]'ht) ∧
      (∃ sy ≤ (dlaPhase1Loop f c B Γ ε' u (r + 1)).2.length,
        modularSum c (insert (st.1[t]'ht) (prefixFinset st.2 sy)) ≤ B →
          marginalGain f (prefixFinset st.2 sy) (st.1[t]'ht) ≤
            marginalGain f (prefixFinset st.1 t) (st.1[t]'ht)) ∧
      (dlaPhase1Loop f c B Γ ε' u r).1.length ≤ t ∧
      t < (dlaPhase1Loop f c B Γ ε' u (r + 1)).1.length) ∧
    (∀ t (ht : t < st.2.length), ∃ r < k,
      dlaTheta Γ ε' B r * c (st.2[t]'ht) ≤ marginalGain f (prefixFinset st.2 t) (st.2[t]'ht) ∧
      (∃ sx ≤ (dlaPhase1Loop f c B Γ ε' u (r + 1)).1.length,
        modularSum c (insert (st.2[t]'ht) (prefixFinset st.1 sx)) ≤ B →
          marginalGain f (prefixFinset st.1 sx) (st.2[t]'ht) ≤
            marginalGain f (prefixFinset st.2 t) (st.2[t]'ht)) ∧
      (dlaPhase1Loop f c B Γ ε' u r).2.length ≤ t ∧
      t < (dlaPhase1Loop f c B Γ ε' u (r + 1)).2.length) := by
  induction k with
  | zero =>
      dsimp only; rw [dlaPhase1Loop_zero]
      exact ⟨fun _ ht => by simp at ht, fun _ ht => by simp at ht⟩
  | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      set prev := dlaPhase1Loop f c B Γ ε' u k
      set cur := dlaPhase1Loop f c B Γ ε' u (k + 1)
      have hcur_eq : cur = dlaPass f c B (dlaTheta Γ ε' B k) u prev := dlaPhase1Loop_succ ..
      have hpre : prev.1 <+: cur.1 ∧ prev.2 <+: cur.2 := by
        rw [hcur_eq]; exact dlaPass_preserves_prefix f c B (dlaTheta Γ ε' B k) u prev
      obtain ⟨hpX, hpY, _⟩ := dlaPass_element_props (f := f) (c := c) (B := B)
        (θ := dlaTheta Γ ε' B k) (rem := u) (st := prev) hc
      rw [← hcur_eq] at hpX hpY
      refine ⟨?_, ?_⟩
      · intro t ht
        by_cases hlt : t < prev.1.length
        · obtain ⟨r, hr, hth, ⟨sy, hsy, hle⟩, hlo, hhi⟩ := ih1 t hlt
          have hget : cur.1[t]'ht = prev.1[t]'hlt := by
            obtain ⟨s, hs⟩ := hpre.1; simp only [← hs, List.getElem_append_left hlt]
          have hpf : prefixFinset cur.1 t = prefixFinset prev.1 t :=
            (prefixFinset_of_isPrefix hpre.1 (le_of_lt hlt)).symm
          have hsy_prev : sy ≤ prev.2.length :=
            le_trans hsy (dlaPhase1Loop_prefix_le f c B Γ ε' u (by omega : r + 1 ≤ k)).2.length_le
          have hpfY : prefixFinset cur.2 sy = prefixFinset prev.2 sy :=
            (prefixFinset_of_isPrefix hpre.2 hsy_prev).symm
          rw [hget, hpf]
          refine ⟨r, Nat.lt_succ_of_lt hr, hth, ⟨sy, hsy, ?_⟩, hlo, hhi⟩
          rw [hpfY]; exact hle
        · obtain ⟨hth, sy, hsy, hle⟩ := hpX t ht (by omega)
          have hprev_eq : prev.1.length = (dlaPhase1Loop f c B Γ ε' u k).1.length := rfl
          exact ⟨k, Nat.lt_succ_self k, hth, ⟨sy, hsy, hle⟩, by omega, ht⟩
      · intro t ht
        by_cases hlt : t < prev.2.length
        · obtain ⟨r, hr, hth, ⟨sx, hsx, hle⟩, hlo, hhi⟩ := ih2 t hlt
          have hget : cur.2[t]'ht = prev.2[t]'hlt := by
            obtain ⟨s, hs⟩ := hpre.2; simp only [← hs, List.getElem_append_left hlt]
          have hpf : prefixFinset cur.2 t = prefixFinset prev.2 t :=
            (prefixFinset_of_isPrefix hpre.2 (le_of_lt hlt)).symm
          have hsx_prev : sx ≤ prev.1.length :=
            le_trans hsx (dlaPhase1Loop_prefix_le f c B Γ ε' u (by omega : r + 1 ≤ k)).1.length_le
          have hpfX : prefixFinset cur.1 sx = prefixFinset prev.1 sx :=
            (prefixFinset_of_isPrefix hpre.1 hsx_prev).symm
          rw [hget, hpf]
          refine ⟨r, Nat.lt_succ_of_lt hr, hth, ⟨sx, hsx, ?_⟩, hlo, hhi⟩
          rw [hpfX]; exact hle
        · obtain ⟨hth, sx, hsx, hle⟩ := hpY t ht (by omega)
          have hprev_eq : prev.2.length = (dlaPhase1Loop f c B Γ ε' u k).2.length := rfl
          exact ⟨k, Nat.lt_succ_self k, hth, ⟨sx, hsx, hle⟩, by omega, ht⟩

private theorem dlaPhase2Scan_props {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B ε' : ℝ) (u xl yl : List α)
    (n : ℕ) (best : Finset α)
    (hbest_sub : best ⊆ u.toFinset) (hbest_cost : modularSum c best ≤ B)
    (hxl_sub : xl.toFinset ⊆ u.toFinset) (hyl_sub : yl.toFinset ⊆ u.toFinset)
    (hxl_cost : modularSum c xl.toFinset ≤ B) (hyl_cost : modularSum c yl.toFinset ≤ B)
    (hc_pos : ∀ e ∈ u, 0 < c e) :
    let res := dlaPhase2Scan f c B ε' u xl yl n (best, f best)
    res.2 = f res.1 ∧
    res.1 ⊆ u.toFinset ∧
    modularSum c res.1 ≤ B ∧
    f best ≤ res.2 ∧
    (∀ l < n, f (dlaCandX f c B ε' u xl l) ≤ res.2 ∧
      f (dlaCandY f c B ε' u yl l) ≤ res.2) := by
  induction n with
  | zero =>
      dsimp only; rw [dlaPhase2Scan_zero]
      exact ⟨rfl, hbest_sub, hbest_cost, le_rfl, fun _ hl => by omega⟩
  | succ n ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      dsimp only; rw [dlaPhase2Scan_succ]
      set prev := dlaPhase2Scan f c B ε' u xl yl n (best, f best)
      set bx := bestAdd f c B u (bestPrefix c (ε' * B * (1 + ε') ^ n) xl)
      set by_ := bestAdd f c B u (bestPrefix c (ε' * B * (1 + ε') ^ n) yl)
      have hbx_snd : bx.2 = f bx.1 := bestAdd_snd f c B u _
      have hby_snd : by_.2 = f by_.1 := bestAdd_snd f c B u _
      have hpx_sub : bestPrefix c (ε' * B * (1 + ε') ^ n) xl ⊆ u.toFinset :=
        Finset.Subset.trans (bestPrefix_subset _ _ _) hxl_sub
      have hpy_sub : bestPrefix c (ε' * B * (1 + ε') ^ n) yl ⊆ u.toFinset :=
        Finset.Subset.trans (bestPrefix_subset _ _ _) hyl_sub
      have hpx_cost : modularSum c (bestPrefix c (ε' * B * (1 + ε') ^ n) xl) ≤ B :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (bestPrefix_subset _ _ _)
          (fun e he _ => le_of_lt (hc_pos e (List.mem_toFinset.mp (hxl_sub he))))) hxl_cost
      have hpy_cost : modularSum c (bestPrefix c (ε' * B * (1 + ε') ^ n) yl) ≤ B :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (bestPrefix_subset _ _ _)
          (fun e he _ => le_of_lt (hc_pos e (List.mem_toFinset.mp (hyl_sub he))))) hyl_cost
      have hbx_feas := bestAdd_feasible f c B hpx_sub hpx_cost
      have hby_feas := bestAdd_feasible f c B hpy_sub hpy_cost
      set prev1 := if prev.2 < bx.2 then bx else prev
      have hprev1_snd : prev1.2 = f prev1.1 := by dsimp only [prev1]; split_ifs <;> assumption
      have hprev1_sub : prev1.1 ⊆ u.toFinset := by
        dsimp only [prev1]; split_ifs
        · exact hbx_feas.1
        · exact h2
      have hprev1_cost : modularSum c prev1.1 ≤ B := by
        dsimp only [prev1]; split_ifs
        · exact hbx_feas.2
        · exact h3
      have hprev_le1 : prev.2 ≤ prev1.2 := by dsimp only [prev1]; split_ifs with h <;> linarith
      have hbx_le1 : bx.2 ≤ prev1.2 := by dsimp only [prev1]; split_ifs with h <;> linarith
      set final := if prev1.2 < by_.2 then by_ else prev1
      have hfinal_snd : final.2 = f final.1 := by dsimp only [final]; split_ifs <;> assumption
      have hfinal_sub : final.1 ⊆ u.toFinset := by
        dsimp only [final]; split_ifs
        · exact hby_feas.1
        · exact hprev1_sub
      have hfinal_cost : modularSum c final.1 ≤ B := by
        dsimp only [final]; split_ifs
        · exact hby_feas.2
        · exact hprev1_cost
      have hprev1_le : prev1.2 ≤ final.2 := by dsimp only [final]; split_ifs with h <;> linarith
      have hby_le : by_.2 ≤ final.2 := by dsimp only [final]; split_ifs with h <;> linarith
      refine ⟨hfinal_snd, hfinal_sub, hfinal_cost,
        le_trans h4 (le_trans hprev_le1 hprev1_le), ?_⟩
      intro l hl
      by_cases hln : l < n
      · obtain ⟨hx, hy⟩ := h5 l hln
        exact ⟨le_trans hx (le_trans hprev_le1 hprev1_le),
          le_trans hy (le_trans hprev_le1 hprev1_le)⟩
      · have heq : l = n := by omega
        subst heq
        exact ⟨by rw [dlaCandX_eq]; simpa [bx, ← hbx_snd] using le_trans hbx_le1 hprev1_le,
          by rw [dlaCandY_eq]; simpa [by_, ← hby_snd] using hby_le⟩

private theorem dlaAlg_common_props {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B ε : ℝ} {xs : List α}
    (hf_nonneg : ∀ T, 0 ≤ f T) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc_pos : ∀ e ∈ xs, 0 < c e) (hc_le : ∀ e ∈ xs, c e ≤ B) :
    let u := xs.eraseDups
    let S' := laAlg f c B xs
    let Γ := f S'
    let ε' := dlaEps' ε
    let (xl, yl) := dlaPhase1 f c B Γ ε' u
    let S := dlaAlg f c B xs ε
    S ⊆ xs.toFinset ∧ modularSum c S ≤ B ∧
    Γ ≤ f S ∧ f xl.toFinset ≤ f S ∧ f yl.toFinset ≤ f S ∧
    f (maxSingleton f u).1 ≤ f S ∧
    (∀ l ≤ dlaDelta ε', f (dlaCandX f c B ε' u xl l) ≤ f S ∧
      f (dlaCandY f c B ε' u yl l) ≤ f S) := by
  have hε'0 : 0 < dlaEps' ε := by rw [dlaEps'_eq]; linarith
  have hε'1 : dlaEps' ε < 1 := by rw [dlaEps'_eq]; linarith
  set u := xs.eraseDups
  set S' := laAlg f c B xs
  set Γ := f S'
  set ε' := dlaEps' ε
  set ph := dlaPhase1 f c B Γ ε' u
  have hu_eq : u.toFinset = xs.toFinset := by ext e; simp [u]
  have hc_u : ∀ e ∈ u, 0 < c e := fun e he => hc_pos e (List.mem_eraseDups.mp he)
  have hS'_feas : S' ⊆ u.toFinset ∧ modularSum c S' ≤ B := by
    have h := laAlg_feasible f (le_of_lt hB) hc_pos hc_le
    rw [hu_eq]; exact h
  have hinv : DLAPassInv f c B u ph.1 ph.2 := by
    simpa only [ph, dlaPhase1_eq] using
      dlaPhase1Loop_inv (f := f) (c := c) (B := B) (Γ := Γ) (ε' := ε') (u := u)
        hB (hf_nonneg S') hε'0 hε'1 hc_u (dlaNumIters ε')
  set best0 : Finset α := S'
  set best1 : Finset α := if f best0 < f ph.1.toFinset then ph.1.toFinset else best0
  set best2 : Finset α := if f best1 < f ph.2.toFinset then ph.2.toFinset else best1
  have hbest1_sub : best1 ⊆ u.toFinset := by
    dsimp only [best1]; split_ifs
    · exact hinv.xl_sub
    · exact hS'_feas.1
  have hbest1_cost : modularSum c best1 ≤ B := by
    dsimp only [best1]; split_ifs
    · exact hinv.xl_cost
    · exact hS'_feas.2
  have hbest2_sub : best2 ⊆ u.toFinset := by
    dsimp only [best2]; split_ifs
    · exact hinv.yl_sub
    · exact hbest1_sub
  have hbest2_cost : modularSum c best2 ≤ B := by
    dsimp only [best2]; split_ifs
    · exact hinv.yl_cost
    · exact hbest1_cost
  have hscan := dlaPhase2Scan_props f c B ε' u ph.1 ph.2 (dlaDelta ε' + 1) best2
    hbest2_sub hbest2_cost hinv.xl_sub hinv.yl_sub hinv.xl_cost hinv.yl_cost hc_u
  have hdla_eq : dlaAlg f c B xs ε =
      (dlaPhase2Scan f c B ε' u ph.1 ph.2 (dlaDelta ε' + 1) (best2, f best2)).1 := by
    rw [dlaAlg_eq]
    dsimp only [u, S', Γ, ε', ph, best0, best1, best2]
    split_ifs <;> rfl
  have hfS_eq : f (dlaAlg f c B xs ε) =
      (dlaPhase2Scan f c B ε' u ph.1 ph.2 (dlaDelta ε' + 1) (best2, f best2)).2 := by
    rw [hdla_eq, hscan.1]
  have hΓ_le_b2 : Γ ≤ f best2 := by
    have h1 : Γ ≤ f best1 := by dsimp only [best1, best0, Γ]; split_ifs with h <;> linarith
    have h2 : f best1 ≤ f best2 := by dsimp only [best2]; split_ifs with h <;> linarith
    linarith
  have hX_le_b2 : f ph.1.toFinset ≤ f best2 := by
    have h1 : f ph.1.toFinset ≤ f best1 := by dsimp only [best1]; split_ifs with h <;> linarith
    have h2 : f best1 ≤ f best2 := by dsimp only [best2]; split_ifs with h <;> linarith
    linarith
  have hY_le_b2 : f ph.2.toFinset ≤ f best2 := by
    dsimp only [best2]; split_ifs with h <;> linarith
  have hemax_le_Γ : f (maxSingleton f u).1 ≤ Γ := maxSingleton_le_laAlg f c B xs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdla_eq, ← hu_eq]; exact hscan.2.1
  · rw [hdla_eq]; exact hscan.2.2.1
  · rw [hfS_eq]; exact le_trans hΓ_le_b2 hscan.2.2.2.1
  · rw [hfS_eq]; exact le_trans hX_le_b2 hscan.2.2.2.1
  · rw [hfS_eq]; exact le_trans hY_le_b2 hscan.2.2.2.1
  · rw [hfS_eq]; exact le_trans hemax_le_Γ (le_trans hΓ_le_b2 hscan.2.2.2.1)
  · intro l hl; rw [hfS_eq]; exact hscan.2.2.2.2 l (Nat.lt_succ_of_le hl)

/-- Feasibility of Algorithm 3 (`DLA`): `dlaAlg` always returns a subset `S ⊆ V` with `c(S) ≤ B`. -/
theorem dlaAlg_feasible {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B ε : ℝ} {xs : List α}
    (hf_nonneg : ∀ T, 0 ≤ f T) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc_pos : ∀ e ∈ xs, 0 < c e) (hc_le : ∀ e ∈ xs, c e ≤ B) :
    dlaAlg f c B xs ε ⊆ xs.toFinset ∧ modularSum c (dlaAlg f c B xs ε) ≤ B :=
  let h := dlaAlg_common_props hf_nonneg hB hε0 hε1 hc_pos hc_le
  ⟨h.1, h.2.1⟩

/-! ## Symmetric side specification and sum helpers -/

private structure DLASideSpec {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (c : α → ℝ) (B Γ ε' : ℝ) (u : List α)
    (xl yl : List α) (S : Finset α) : Prop where
  xl_nodup : xl.Nodup
  yl_nodup : yl.Nodup
  xl_sub : xl.toFinset ⊆ u.toFinset
  yl_sub : yl.toFinset ⊆ u.toFinset
  xl_cost : modularSum c xl.toFinset ≤ B
  yl_cost : modularSum c yl.toFinset ≤ B
  xl_gain_nonneg : ∀ t (ht : t < xl.length),
    0 ≤ marginalGain f (prefixFinset xl t) (xl[t]'ht)
  yl_gain_nonneg : ∀ t (ht : t < yl.length),
    0 ≤ marginalGain f (prefixFinset yl t) (yl[t]'ht)
  f_S'_le : Γ ≤ f S
  f_X_le : f xl.toFinset ≤ f S
  f_Y_le : f yl.toFinset ≤ f S
  f_emax_le : f (maxSingleton f u).1 ≤ f S
  f_cand_le : ∀ l ≤ dlaDelta ε',
    f (bestAdd f c B u (bestPrefix c (ε' * B * (1 + ε') ^ l) xl)).1 ≤ f S
  round_of_idx : ∀ t (ht : t < xl.length), ∃ k < dlaNumIters ε',
    (∀ t' (ht' : t' ≤ t),
      dlaTheta Γ ε' B k * c (xl[t']'(by omega)) ≤
        marginalGain f (prefixFinset xl t') (xl[t']'(by omega))) ∧
    (0 < k → ∀ e ∈ u, e ∉ prefixFinset xl t →
      (∃ (ty : ℕ) (hty : ty < yl.length), yl[ty]'hty = e ∧
        ∃ sx ≤ t,
          modularSum c (insert e (prefixFinset xl sx)) ≤ B →
            marginalGain f (prefixFinset xl sx) e ≤
              marginalGain f (prefixFinset yl ty) (yl[ty]'hty)) ∨
      (∃ sx ≤ t,
        modularSum c (insert e (prefixFinset xl sx)) ≤ B →
          marginalGain f (prefixFinset xl sx) e < dlaTheta Γ ε' B (k - 1) * c e))
  end_prop : ∀ e ∈ u, e ∉ xl.toFinset →
    (∃ (ty : ℕ) (hty : ty < yl.length), yl[ty]'hty = e ∧
      ∃ sx ≤ xl.length,
        modularSum c (insert e (prefixFinset xl sx)) ≤ B →
          marginalGain f (prefixFinset xl sx) e ≤
            marginalGain f (prefixFinset yl ty) (yl[ty]'hty)) ∨
    (∃ sx ≤ xl.length,
      modularSum c (insert e (prefixFinset xl sx)) ≤ B →
        marginalGain f (prefixFinset xl sx) e <
          dlaTheta Γ ε' B (dlaNumIters ε' - 1) * c e)

/-! ## Extracting `DLASideSpec` for `(X, Y)` and `(Y, X)` -/

private theorem dla_make_sideSpec_left {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B ε : ℝ} {xs : List α}
    (hf_nonneg : ∀ T, 0 ≤ f T) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc_pos : ∀ e ∈ xs, 0 < c e) (hc_le : ∀ e ∈ xs, c e ≤ B) :
    let u := xs.eraseDups
    let Γ := f (laAlg f c B xs)
    let ε' := dlaEps' ε
    let (xl, yl) := dlaPhase1 f c B Γ ε' u
    DLASideSpec f c B Γ ε' u xl yl (dlaAlg f c B xs ε) := by
  have hε'0 : 0 < dlaEps' ε := by rw [dlaEps'_eq]; linarith
  have hε'1 : dlaEps' ε < 1 := by rw [dlaEps'_eq]; linarith
  set u := xs.eraseDups
  set Γ := f (laAlg f c B xs)
  set ε' := dlaEps' ε
  set K := dlaNumIters ε'
  set ph := dlaPhase1Loop f c B Γ ε' u K
  have hc_u : ∀ e ∈ u, 0 < c e := fun e he => hc_pos e (List.mem_eraseDups.mp he)
  have hinv := dlaPhase1Loop_inv (f := f) (c := c) (B := B) (Γ := Γ) (ε' := ε') (u := u)
    hB (hf_nonneg _) hε'0 hε'1 hc_u K
  have hcom := dlaAlg_common_props hf_nonneg hB hε0 hε1 hc_pos hc_le
  obtain ⟨hrX, hrY⟩ := dlaPhase1_elem_round (f := f) (c := c) (B := B) (Γ := Γ) (ε' := ε') hc_u K
  have hph_eq : dlaPhase1 f c B Γ ε' u = ph := dlaPhase1_eq ..
  dsimp only
  rw [hph_eq]
  refine ⟨hinv.xl_nodup, hinv.yl_nodup, hinv.xl_sub, hinv.yl_sub, hinv.xl_cost, hinv.yl_cost,
    hinv.xl_gain_nonneg, hinv.yl_gain_nonneg, hcom.2.2.1,
    by rw [← hph_eq]; exact hcom.2.2.2.1, by rw [← hph_eq]; exact hcom.2.2.2.2.1,
    hcom.2.2.2.2.2.1,
    fun l hl => by
      have h := (hcom.2.2.2.2.2.2 l hl).1
      rw [hph_eq, dlaCandX_eq] at h; exact h,
    ?_, ?_⟩
  · intro t ht
    obtain ⟨k, hk, _, _, hlo, _⟩ := hrX t ht
    refine ⟨k, hk, ?_, ?_⟩
    · intro t' ht'
      have ht'_lt : t' < (dlaPhase1Loop f c B Γ ε' u K).1.length := by
        have hlen : ph.1.length = (dlaPhase1Loop f c B Γ ε' u K).1.length := rfl
        omega
      obtain ⟨r, _, hth, _, hlo', _⟩ := hrX t' ht'_lt
      have hr_le : r ≤ k := by
        by_contra hgt; push Not at hgt
        have hpre := (dlaPhase1Loop_prefix_le f c B Γ ε' u (by omega : k + 1 ≤ r)).1.length_le
        omega
      have hce : 0 ≤ c (ph.1[t']'(by omega)) :=
        le_of_lt (hc_u _ (List.mem_toFinset.mp (hinv.xl_sub (List.mem_toFinset.mpr
          (List.getElem_mem (by omega))))))
      exact le_trans (mul_le_mul_of_nonneg_right
        (dlaTheta_antitone (hf_nonneg _) hε'0 hε'1 hB hr_le) hce) hth
    · intro hk_pos e he_u he_notX
      set prev := dlaPhase1Loop f c B Γ ε' u k
      have hpre_k := dlaPhase1Loop_prefix_le f c B Γ ε' u (le_of_lt hk)
      have he_not_prevX : e ∉ prev.1.toFinset := by
        intro hmem
        rw [toFinset_eq_prefixFinset_of_isPrefix hpre_k.1] at hmem
        exact he_notX (prefixFinset_subset_of_le ph.1 hlo hmem)
      by_cases he_prevY : e ∈ prev.2.toFinset
      · left
        have he_phY : e ∈ ph.2 := hpre_k.2.subset (List.mem_toFinset.mp he_prevY)
        obtain ⟨ty, hty, hget⟩ := List.getElem_of_mem he_phY
        obtain ⟨ry, _, _, ⟨sx, hsx, hle⟩, hlo_y, _⟩ := hrY ty hty
        have hry_lt : ry < k := by
          by_contra hge; push Not at hge
          obtain ⟨ty', hty', hget'⟩ := List.getElem_of_mem (List.mem_toFinset.mp he_prevY)
          have hget_ph : ph.2[ty']'(lt_of_lt_of_le hty' hpre_k.2.length_le) = e := by
            obtain ⟨s, hs⟩ := hpre_k.2
            have h1 : (prev.2 ++ s)[ty']'(by
                rw [hs]; exact lt_of_lt_of_le hty' hpre_k.2.length_le) =
                prev.2[ty']'hty' := List.getElem_append_left hty'
            have h2 : ∀ {l1 l2 : List α} (h : l1 = l2) (j) (hj : j < l1.length),
                l2[j]'(h ▸ hj) = l1[j]'hj := by rintro l _ rfl _ _; rfl
            rw [← hget', ← h1]
            exact h2 hs ty' _
          have hty_eq : ty = ty' :=
            (List.Nodup.getElem_inj_iff hinv.yl_nodup).mp (by rw [hget, hget_ph])
          have hpre_ky := (dlaPhase1Loop_prefix_le f c B Γ ε' u (by omega : k ≤ ry)).2.length_le
          have hprev_len : prev.2.length = (dlaPhase1Loop f c B Γ ε' u k).2.length := rfl
          omega
        have hsx_le_prev : sx ≤ prev.1.length :=
          le_trans hsx (dlaPhase1Loop_prefix_le f c B Γ ε' u (by omega : ry + 1 ≤ k)).1.length_le
        refine ⟨ty, hty, hget, sx, le_trans hsx_le_prev hlo, ?_⟩
        rw [← hget]; exact hle
      · right
        have hk_succ : k - 1 + 1 = k := by omega
        have hprev_eq : prev = dlaPass f c B (dlaTheta Γ ε' B (k - 1)) u
            (dlaPhase1Loop f c B Γ ε' u (k - 1)) := by
          change dlaPhase1Loop f c B Γ ε' u k = _
          conv_lhs => rw [← hk_succ]
          exact dlaPhase1Loop_succ ..
        obtain ⟨_, _, hskip⟩ := dlaPass_element_props (f := f) (c := c) (B := B)
          (θ := dlaTheta Γ ε' B (k - 1)) (rem := u)
          (st := dlaPhase1Loop f c B Γ ε' u (k - 1)) hc_u
        rw [← hprev_eq] at hskip
        obtain ⟨⟨sx, hsx, hlt⟩, _⟩ := hskip e he_u he_not_prevX he_prevY
        refine ⟨sx, le_trans hsx hlo, ?_⟩
        rw [(prefixFinset_of_isPrefix hpre_k.1 hsx).symm]; exact hlt
  · intro e he_u he_notX
    by_cases heY : e ∈ ph.2.toFinset
    · left
      obtain ⟨ty, hty, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp heY)
      obtain ⟨ry, hry, _, ⟨sx, hsx, hle⟩, _, _⟩ := hrY ty hty
      have hsx_le : sx ≤ ph.1.length :=
        le_trans hsx (dlaPhase1Loop_prefix_le f c B Γ ε' u (by omega : ry + 1 ≤ K)).1.length_le
      refine ⟨ty, hty, hget, sx, hsx_le, ?_⟩
      rw [← hget]; exact hle
    · right
      have hK_pos := dlaNumIters_pos hε'0 hε'1
      have hK_succ : K - 1 + 1 = K := by omega
      have hph_step : ph = dlaPass f c B (dlaTheta Γ ε' B (K - 1)) u
          (dlaPhase1Loop f c B Γ ε' u (K - 1)) := by
        change dlaPhase1Loop f c B Γ ε' u K = _
        conv_lhs => rw [← hK_succ]
        exact dlaPhase1Loop_succ ..
      obtain ⟨_, _, hskip⟩ := dlaPass_element_props (f := f) (c := c) (B := B)
        (θ := dlaTheta Γ ε' B (K - 1)) (rem := u)
        (st := dlaPhase1Loop f c B Γ ε' u (K - 1)) hc_u
      rw [← hph_step] at hskip
      exact (hskip e he_u he_notX heY).1

private theorem dla_make_sideSpec_right {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B ε : ℝ} {xs : List α}
    (hf_nonneg : ∀ T, 0 ≤ f T) (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc_pos : ∀ e ∈ xs, 0 < c e) (hc_le : ∀ e ∈ xs, c e ≤ B) :
    let u := xs.eraseDups
    let Γ := f (laAlg f c B xs)
    let ε' := dlaEps' ε
    let (xl, yl) := dlaPhase1 f c B Γ ε' u
    DLASideSpec f c B Γ ε' u yl xl (dlaAlg f c B xs ε) := by
  have hε'0 : 0 < dlaEps' ε := by rw [dlaEps'_eq]; linarith
  have hε'1 : dlaEps' ε < 1 := by rw [dlaEps'_eq]; linarith
  set u := xs.eraseDups
  set Γ := f (laAlg f c B xs)
  set ε' := dlaEps' ε
  set K := dlaNumIters ε'
  set ph := dlaPhase1Loop f c B Γ ε' u K
  have hc_u : ∀ e ∈ u, 0 < c e := fun e he => hc_pos e (List.mem_eraseDups.mp he)
  have hinv := dlaPhase1Loop_inv (f := f) (c := c) (B := B) (Γ := Γ) (ε' := ε') (u := u)
    hB (hf_nonneg _) hε'0 hε'1 hc_u K
  have hcom := dlaAlg_common_props hf_nonneg hB hε0 hε1 hc_pos hc_le
  obtain ⟨hrX, hrY⟩ := dlaPhase1_elem_round (f := f) (c := c) (B := B) (Γ := Γ) (ε' := ε') hc_u K
  have hph_eq : dlaPhase1 f c B Γ ε' u = ph := dlaPhase1_eq ..
  dsimp only
  rw [hph_eq]
  refine ⟨hinv.yl_nodup, hinv.xl_nodup, hinv.yl_sub, hinv.xl_sub, hinv.yl_cost, hinv.xl_cost,
    hinv.yl_gain_nonneg, hinv.xl_gain_nonneg, hcom.2.2.1,
    by rw [← hph_eq]; exact hcom.2.2.2.2.1, by rw [← hph_eq]; exact hcom.2.2.2.1,
    hcom.2.2.2.2.2.1,
    fun l hl => by
      have h := (hcom.2.2.2.2.2.2 l hl).2
      rw [hph_eq, dlaCandY_eq] at h; exact h,
    ?_, ?_⟩
  · intro t ht
    obtain ⟨k, hk, _, _, hlo, _⟩ := hrY t ht
    refine ⟨k, hk, ?_, ?_⟩
    · intro t' ht'
      have ht'_lt : t' < (dlaPhase1Loop f c B Γ ε' u K).2.length := by
        have hlen : ph.2.length = (dlaPhase1Loop f c B Γ ε' u K).2.length := rfl
        omega
      obtain ⟨r, _, hth, _, hlo', _⟩ := hrY t' ht'_lt
      have hr_le : r ≤ k := by
        by_contra hgt; push Not at hgt
        have hpre := (dlaPhase1Loop_prefix_le f c B Γ ε' u (by omega : k + 1 ≤ r)).2.length_le
        omega
      have hce : 0 ≤ c (ph.2[t']'(by omega)) :=
        le_of_lt (hc_u _ (List.mem_toFinset.mp (hinv.yl_sub (List.mem_toFinset.mpr
          (List.getElem_mem (by omega))))))
      exact le_trans (mul_le_mul_of_nonneg_right
        (dlaTheta_antitone (hf_nonneg _) hε'0 hε'1 hB hr_le) hce) hth
    · intro hk_pos e he_u he_notY
      set prev := dlaPhase1Loop f c B Γ ε' u k
      have hpre_k := dlaPhase1Loop_prefix_le f c B Γ ε' u (le_of_lt hk)
      have he_not_prevY : e ∉ prev.2.toFinset := by
        intro hmem
        rw [toFinset_eq_prefixFinset_of_isPrefix hpre_k.2] at hmem
        exact he_notY (prefixFinset_subset_of_le ph.2 hlo hmem)
      by_cases he_prevX : e ∈ prev.1.toFinset
      · left
        have he_phX : e ∈ ph.1 := hpre_k.1.subset (List.mem_toFinset.mp he_prevX)
        obtain ⟨tx, htx, hget⟩ := List.getElem_of_mem he_phX
        obtain ⟨rx, _, _, ⟨sy, hsy, hle⟩, hlo_x, _⟩ := hrX tx htx
        have hrx_lt : rx < k := by
          by_contra hge; push Not at hge
          obtain ⟨tx', htx', hget'⟩ := List.getElem_of_mem (List.mem_toFinset.mp he_prevX)
          have hget_ph : ph.1[tx']'(lt_of_lt_of_le htx' hpre_k.1.length_le) = e := by
            obtain ⟨s, hs⟩ := hpre_k.1
            have h1 : (prev.1 ++ s)[tx']'(by
                rw [hs]; exact lt_of_lt_of_le htx' hpre_k.1.length_le) =
                prev.1[tx']'htx' := List.getElem_append_left htx'
            have h2 : ∀ {l1 l2 : List α} (h : l1 = l2) (j) (hj : j < l1.length),
                l2[j]'(h ▸ hj) = l1[j]'hj := by rintro l _ rfl _ _; rfl
            rw [← hget', ← h1]
            exact h2 hs tx' _
          have htx_eq : tx = tx' :=
            (List.Nodup.getElem_inj_iff hinv.xl_nodup).mp (by rw [hget, hget_ph])
          have hpre_kx := (dlaPhase1Loop_prefix_le f c B Γ ε' u (by omega : k ≤ rx)).1.length_le
          have hprev_len : prev.1.length = (dlaPhase1Loop f c B Γ ε' u k).1.length := rfl
          omega
        have hsy_le_prev : sy ≤ prev.2.length :=
          le_trans hsy (dlaPhase1Loop_prefix_le f c B Γ ε' u (by omega : rx + 1 ≤ k)).2.length_le
        refine ⟨tx, htx, hget, sy, le_trans hsy_le_prev hlo, ?_⟩
        rw [← hget]; exact hle
      · right
        have hk_succ : k - 1 + 1 = k := by omega
        have hprev_eq : prev = dlaPass f c B (dlaTheta Γ ε' B (k - 1)) u
            (dlaPhase1Loop f c B Γ ε' u (k - 1)) := by
          change dlaPhase1Loop f c B Γ ε' u k = _
          conv_lhs => rw [← hk_succ]
          exact dlaPhase1Loop_succ ..
        obtain ⟨_, _, hskip⟩ := dlaPass_element_props (f := f) (c := c) (B := B)
          (θ := dlaTheta Γ ε' B (k - 1)) (rem := u)
          (st := dlaPhase1Loop f c B Γ ε' u (k - 1)) hc_u
        rw [← hprev_eq] at hskip
        obtain ⟨_, ⟨sy, hsy, hlt⟩⟩ := hskip e he_u he_prevX he_not_prevY
        refine ⟨sy, le_trans hsy hlo, ?_⟩
        rw [(prefixFinset_of_isPrefix hpre_k.2 hsy).symm]; exact hlt
  · intro e he_u he_notY
    by_cases heX : e ∈ ph.1.toFinset
    · left
      obtain ⟨tx, htx, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp heX)
      obtain ⟨rx, hrx, _, ⟨sy, hsy, hle⟩, _, _⟩ := hrX tx htx
      have hsy_le : sy ≤ ph.2.length :=
        le_trans hsy (dlaPhase1Loop_prefix_le f c B Γ ε' u (by omega : rx + 1 ≤ K)).2.length_le
      refine ⟨tx, htx, hget, sy, hsy_le, ?_⟩
      rw [← hget]; exact hle
    · right
      have hK_pos := dlaNumIters_pos hε'0 hε'1
      have hK_succ : K - 1 + 1 = K := by omega
      have hph_step : ph = dlaPass f c B (dlaTheta Γ ε' B (K - 1)) u
          (dlaPhase1Loop f c B Γ ε' u (K - 1)) := by
        change dlaPhase1Loop f c B Γ ε' u K = _
        conv_lhs => rw [← hK_succ]
        exact dlaPhase1Loop_succ ..
      obtain ⟨_, _, hskip⟩ := dlaPass_element_props (f := f) (c := c) (B := B)
        (θ := dlaTheta Γ ε' B (K - 1)) (rem := u)
        (st := dlaPhase1Loop f c B Γ ε' u (K - 1)) hc_u
      rw [← hph_step] at hskip
      exact (hskip e he_u heX he_notY).2

/-! ## Symmetric core proofs of Lemma 3 (`lem:dla1`) and Lemma 4 (`lem:dla2`) -/

private theorem dla_side_lemma_3 {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B Γ ε' : ℝ} {u xl yl : List α} {S O : Finset α} {r : α}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ T, 0 ≤ f T) (hf_empty : f ∅ = 0)
    (hB : 0 < B) (h0 : 0 < ε') (h1 : ε' < 1) (hc_pos : ∀ e ∈ u, 0 < c e)
    (hΓ_nonneg : 0 ≤ Γ) (hΓ_approx : f O ≤ 19 * Γ)
    (hO_sub : O ⊆ u.toFinset) (hO_cost : modularSum c O ≤ B)
    (hr_mem : r ∈ O) (hr_max : ∀ o ∈ O, c o ≤ c r) (hr_lt : c r < (1 - ε') * B)
    (hspec : DLASideSpec f c B Γ ε' u xl yl S) :
    f S ≥ (1 / (6 * (1 + ε'))) * f O ∨
      ∃ X' ⊆ xl.toFinset,
        f (O ∪ X') ≤ 2 * f S + max (((1 + ε') / (1 - ε')) * f S) (((1 - ε') / 6) * f O) := by
  have h1m : 0 < 1 - ε' := sub_pos.mpr h1
  have h1p : 0 < 1 + ε' := by linarith
  by_cases hΓ0 : Γ = 0
  · left
    have hO0 : f O = 0 := le_antisymm (by linarith [hΓ_approx]) (hf_nonneg O)
    rw [hO0, mul_zero]; exact hf_nonneg S
  have hΓ : 0 < Γ := lt_of_le_of_ne hΓ_nonneg (Ne.symm hΓ0)
  have hr_u : r ∈ u := List.mem_toFinset.mp (hO_sub hr_mem)
  have hcr_pos : 0 < c r := hc_pos r hr_u
  have hO_sdiff_cost : modularSum c (O.erase r) ≤ B - c r := by
    have hadd := Finset.add_sum_erase O c hr_mem
    unfold modularSum at hO_cost ⊢; linarith
  by_cases hX_le : modularSum c xl.toFinset ≤ B - c r
  · right
    refine ⟨xl.toFinset, Finset.Subset.rfl, ?_⟩
    have hLΔ : B ≤ ε' * B * (1 + ε') ^ dlaDelta ε' := by
      have := mul_le_mul_of_nonneg_left (one_le_mul_pow_dlaDelta h0 (le_of_lt h1)) (le_of_lt hB)
      linarith
    have hbpΔ : bestPrefix c (ε' * B * (1 + ε') ^ dlaDelta ε') xl = xl.toFinset :=
      bestPrefix_eq_toFinset_of_cost_le (le_trans hspec.xl_cost hLΔ)
    have hXr_cost : modularSum c (insert r xl.toFinset) ≤ B := by
      by_cases hrX : r ∈ xl.toFinset
      · rw [Finset.insert_eq_of_mem hrX]; exact hspec.xl_cost
      · unfold modularSum at hX_le ⊢; rw [Finset.sum_insert hrX]; linarith
    have hXr_le_S : f (insert r xl.toFinset) ≤ f S := by
      have h1' := bestAdd_ge f c B (base := bestPrefix c (ε' * B * (1 + ε') ^ dlaDelta ε') xl)
        hr_u (by rwa [hbpΔ])
      have hle := le_trans h1' (hspec.f_cand_le (dlaDelta ε') le_rfl)
      rwa [hbpΔ] at hle
    have hgain_sum : f (O ∪ xl.toFinset) - f (insert r xl.toFinset) ≤
        ∑ e ∈ O \ insert r xl.toFinset, marginalGain f xl.toFinset e := by
      have h1' := hf_sub.sub_le_sum_marginalGain_sdiff (insert r xl.toFinset) O
      have h2' : insert r xl.toFinset ∪ O = O ∪ xl.toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]
        exact ⟨by rintro ((rfl | h) | h); exacts [Or.inl hr_mem, Or.inr h, Or.inl h],
          by rintro (h | h); exacts [Or.inr h, Or.inl (Or.inr h)]⟩
      rw [h2'] at h1'
      exact le_trans h1' (Finset.sum_le_sum fun e he =>
        hf_sub.marginalGain_le e (Finset.subset_insert r xl.toFinset) (Finset.mem_sdiff.mp he).2)
    let A := O \ insert r xl.toFinset
    have hA_cost : modularSum c A ≤ B :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun e he _ => le_of_lt (hc_pos e (List.mem_toFinset.mp (hO_sub he)))) hO_cost
    have hfit : ∀ e ∈ A, ∀ sx ≤ xl.length,
        modularSum c (insert e (prefixFinset xl sx)) ≤ B := by
      intro e he sx hsx
      have heO : e ∈ O := (Finset.mem_sdiff.mp he).1
      have hpf_cost : modularSum c (prefixFinset xl sx) ≤ modularSum c xl.toFinset :=
        Finset.sum_le_sum_of_subset_of_nonneg (prefixFinset_subset_toFinset xl sx)
          fun x hx _ => le_of_lt (hc_pos x (List.mem_toFinset.mp (hspec.xl_sub hx)))
      by_cases hmem : e ∈ prefixFinset xl sx
      · rw [Finset.insert_eq_of_mem hmem]; linarith
      · unfold modularSum at hpf_cost hX_le ⊢
        rw [Finset.sum_insert hmem]; linarith [hr_max e heO]
    have hsum_le : ∑ e ∈ A, marginalGain f xl.toFinset e ≤
        f yl.toFinset + dlaTheta Γ ε' B (dlaNumIters ε' - 1) * modularSum c A := by
      apply sum_split_by_yl_or_thresh hf_empty hspec.yl_gain_nonneg
        (dlaTheta_nonneg hΓ_nonneg h0 h1 hB _)
        (fun e he => le_of_lt (hc_pos e (List.mem_toFinset.mp (hO_sub (Finset.mem_sdiff.mp he).1))))
      intro e he
      have heO : e ∈ O := (Finset.mem_sdiff.mp he).1
      have heX : e ∉ xl.toFinset := fun h =>
        (Finset.mem_sdiff.mp he).2 (Finset.mem_insert_of_mem h)
      rcases hspec.end_prop e (List.mem_toFinset.mp (hO_sub heO)) heX with
        ⟨ty, hty, hget, sx, hsx, hle⟩ | ⟨sx, hsx, hlt⟩
      · exact Or.inl ⟨ty, hty, hget, le_trans
          (hf_sub.marginalGain_le e (prefixFinset_subset_toFinset xl sx) heX)
          (hle (hfit e he sx hsx))⟩
      · exact Or.inr (le_trans (hf_sub.marginalGain_le e (prefixFinset_subset_toFinset xl sx) heX)
          (le_of_lt (hlt (hfit e he sx hsx))))
    have hth_last : dlaTheta Γ ε' B (dlaNumIters ε' - 1) * modularSum c A ≤
        ((1 + ε') / (1 - ε')) * f S := by
      have h1' := mul_le_mul_of_nonneg_left hA_cost
        (dlaTheta_nonneg hΓ_nonneg h0 h1 hB (dlaNumIters ε' - 1))
      have h2' : dlaTheta Γ ε' B (dlaNumIters ε' - 1) * B < Γ / 6 := by
        have hmul := mul_lt_mul_of_pos_right (dlaTheta_last_lt hΓ h0 h1 hB) hB
        have heq : Γ / (6 * B) * B = Γ / 6 := by field_simp [ne_of_gt hB]
        linarith
      have h4' : (1 : ℝ) / 6 ≤ (1 + ε') / (1 - ε') := by
        rw [div_le_div_iff₀ (by norm_num) h1m]; linarith
      have h5' := mul_le_mul_of_nonneg_right h4' (hf_nonneg S)
      linarith [hspec.f_S'_le]
    have hmax := le_max_left (((1 + ε') / (1 - ε')) * f S) (((1 - ε') / 6) * f O)
    linarith [hspec.f_Y_le]
  · push Not at hX_le
    obtain ⟨l, hl_le, hLl_le, hLl_gt⟩ :=
      exists_dlaDelta_bracket h0 (le_of_lt h1) hB (x := B - c r) (by linarith) (by linarith)
    set L := ε' * B * (1 + ε') ^ l
    have hL_nonneg : 0 ≤ L := by positivity
    obtain ⟨hi_lt, hsucc_gt⟩ :=
      bestPrefixIdx_lt_of_limit_lt_cost hL_nonneg (lt_of_le_of_lt hLl_le hX_le)
    set i := bestPrefixIdx c L xl
    set X' := prefixFinset xl i
    set x := xl[i]'hi_lt
    have hX'_eq : X' = bestPrefix c L xl := (bestPrefix_eq c L xl).symm
    have hX'_cost : modularSum c X' ≤ L := by rw [hX'_eq]; exact bestPrefix_cost_le c hL_nonneg xl
    have hX'x_eq : insert x X' = prefixFinset xl (i + 1) := (prefixFinset_succ xl hi_lt).symm
    have hX'x_cost_le_B : modularSum c (insert x X') ≤ B := by
      rw [hX'x_eq]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (prefixFinset_subset_toFinset xl _)
        fun e he _ => le_of_lt (hc_pos e (List.mem_toFinset.mp (hspec.xl_sub he)))) hspec.xl_cost
    have hX'r_cost_le_B : modularSum c (insert r X') ≤ B := by
      by_cases hrX' : r ∈ X'
      · rw [Finset.insert_eq_of_mem hrX']; linarith
      · unfold modularSum at hX'_cost ⊢; rw [Finset.sum_insert hrX']; linarith
    have hx_u : x ∈ u :=
      List.mem_toFinset.mp (hspec.xl_sub (List.mem_toFinset.mpr (List.getElem_mem hi_lt)))
    have hX'x_le_S : f (insert x X') ≤ f S := by
      have h1' := bestAdd_ge f c B (base := bestPrefix c L xl) hx_u (by rwa [← hX'_eq])
      have hle := le_trans h1' (hspec.f_cand_le l hl_le)
      rwa [← hX'_eq] at hle
    have hX'r_le_S : f (insert r X') ≤ f S := by
      have h1' := bestAdd_ge f c B (base := bestPrefix c L xl) hr_u (by rwa [← hX'_eq])
      have hle := le_trans h1' (hspec.f_cand_le l hl_le)
      rwa [← hX'_eq] at hle
    obtain ⟨k, _, hstep_ge, hprev_prop⟩ := hspec.round_of_idx i hi_lt
    have hX'x_lb : dlaTheta Γ ε' B k * modularSum c (insert x X') ≤ f (insert x X') := by
      rw [hX'x_eq]
      exact prefix_cost_mul_le_f hf_empty hspec.xl_nodup (by omega)
        (fun t ht => hstep_ge t (by omega))
    by_cases hk0 : k = 0
    · left
      subst hk0
      have hth0_ge : f O / (6 * ε' * B) ≤ dlaTheta Γ ε' B 0 := by
        rw [dlaTheta_eq, dlaThetaInit_eq, pow_zero, one_mul]
        exact div_le_div_of_nonneg_right hΓ_approx (by positivity)
      have hL_ge : ε' * B ≤ L := by
        have hpow : (1 : ℝ) ≤ (1 + ε') ^ l := one_le_pow₀ (by linarith)
        have : 0 ≤ ε' * B := by positivity
        nlinarith
      have hcost_ge : ε' * B < modularSum c (insert x X') := by rw [hX'x_eq]; linarith
      have hf_ge : f O / 6 ≤ f S := by
        have h1' := mul_le_mul hth0_ge (le_of_lt hcost_ge) (by positivity)
          (dlaTheta_nonneg hΓ_nonneg h0 h1 hB 0)
        have hrew : (f O / (6 * ε' * B)) * (ε' * B) = f O / 6 := by
          field_simp [ne_of_gt h0, ne_of_gt hB]
        linarith
      have hcoef : (1 : ℝ) / (6 * (1 + ε')) ≤ 1 / 6 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have := mul_le_mul_of_nonneg_right hcoef (hf_nonneg O)
      linarith
    · right
      refine ⟨X', prefixFinset_subset_toFinset xl i, ?_⟩
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hgain_sum : f (O ∪ X') - f (insert r X') ≤
          ∑ e ∈ O \ insert r X', marginalGain f X' e := by
        have h1' := hf_sub.sub_le_sum_marginalGain_sdiff (insert r X') O
        have h2' : insert r X' ∪ O = O ∪ X' := by
          ext y; simp only [Finset.mem_union, Finset.mem_insert]
          exact ⟨by rintro ((rfl | h) | h); exacts [Or.inl hr_mem, Or.inr h, Or.inl h],
            by rintro (h | h); exacts [Or.inr h, Or.inl (Or.inr h)]⟩
        rw [h2'] at h1'
        exact le_trans h1' (Finset.sum_le_sum fun e he =>
          hf_sub.marginalGain_le e (Finset.subset_insert r X') (Finset.mem_sdiff.mp he).2)
      let A := O \ insert r X'
      have hA_sub_Oer : A ⊆ O.erase r := fun e he =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp he).2 (h ▸ Finset.mem_insert_self r X'),
          (Finset.mem_sdiff.mp he).1⟩
      have hA_cost : modularSum c A ≤ B - c r :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hA_sub_Oer
          fun e he _ =>
            le_of_lt (hc_pos e (List.mem_toFinset.mp (hO_sub (Finset.mem_of_mem_erase he)))))
          hO_sdiff_cost
      have hfit : ∀ e ∈ A, ∀ sx ≤ i, modularSum c (insert e (prefixFinset xl sx)) ≤ B := by
        intro e he sx hsx
        have hpf_sub : prefixFinset xl sx ⊆ X' := prefixFinset_subset_of_le xl hsx
        have hpf_cost : modularSum c (prefixFinset xl sx) ≤ modularSum c X' :=
          Finset.sum_le_sum_of_subset_of_nonneg hpf_sub
            fun y hy _ => le_of_lt (hc_pos y (List.mem_toFinset.mp
              (hspec.xl_sub (prefixFinset_subset_toFinset xl i hy))))
        by_cases hmem : e ∈ prefixFinset xl sx
        · rw [Finset.insert_eq_of_mem hmem]; linarith
        · unfold modularSum at hpf_cost hX'_cost ⊢
          rw [Finset.sum_insert hmem]; linarith [hr_max e (Finset.mem_sdiff.mp he).1]
      have hsum_le : ∑ e ∈ A, marginalGain f X' e ≤
          f yl.toFinset + dlaTheta Γ ε' B (k - 1) * modularSum c A := by
        apply sum_split_by_yl_or_thresh hf_empty hspec.yl_gain_nonneg
          (dlaTheta_nonneg hΓ_nonneg h0 h1 hB _)
          (fun e he =>
            le_of_lt (hc_pos e (List.mem_toFinset.mp (hO_sub (Finset.mem_sdiff.mp he).1))))
        intro e he
        have heO : e ∈ O := (Finset.mem_sdiff.mp he).1
        have heX' : e ∉ X' := fun h => (Finset.mem_sdiff.mp he).2 (Finset.mem_insert_of_mem h)
        rcases hprev_prop hk_pos e (List.mem_toFinset.mp (hO_sub heO)) heX' with
          ⟨ty, hty, hget, sx, hsx, hle⟩ | ⟨sx, hsx, hlt⟩
        · exact Or.inl ⟨ty, hty, hget,
            le_trans (hf_sub.marginalGain_le e (prefixFinset_subset_of_le xl hsx) heX')
              (hle (hfit e he sx hsx))⟩
        · exact Or.inr (le_trans (hf_sub.marginalGain_le e (prefixFinset_subset_of_le xl hsx) heX')
            (le_of_lt (hlt (hfit e he sx hsx))))
      have hth_eq : dlaTheta Γ ε' B k = (1 - ε') * dlaTheta Γ ε' B (k - 1) := by
        have hk_succ : k - 1 + 1 = k := by omega
        conv_lhs => rw [← hk_succ, dlaTheta_succ]
      have hBcr_lt : B - c r < (1 + ε') * modularSum c (insert x X') := by
        have hpow_eq : ε' * B * (1 + ε') ^ (l + 1) = (1 + ε') * L := by rw [pow_succ]; ring
        rw [hX'x_eq]; nlinarith
      have hth_term : dlaTheta Γ ε' B (k - 1) * modularSum c A ≤
          ((1 + ε') / (1 - ε')) * f S := by
        have h1' := mul_le_mul_of_nonneg_left (le_trans hA_cost (le_of_lt hBcr_lt))
          (dlaTheta_nonneg hΓ_nonneg h0 h1 hB (k - 1))
        have h2' : (1 - ε') * (dlaTheta Γ ε' B (k - 1) * ((1 + ε') * modularSum c (insert x X'))) =
            (1 + ε') * (dlaTheta Γ ε' B k * modularSum c (insert x X')) := by rw [hth_eq]; ring
        have h3' := mul_le_mul_of_nonneg_left (le_trans hX'x_lb hX'x_le_S) (le_of_lt h1p)
        have h4' : dlaTheta Γ ε' B (k - 1) * ((1 + ε') * modularSum c (insert x X')) ≤
            ((1 + ε') / (1 - ε')) * f S := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith
        linarith
      have hmax := le_max_left (((1 + ε') / (1 - ε')) * f S) (((1 - ε') / 6) * f O)
      linarith [hspec.f_Y_le]

private theorem dla_side_lemma_4 {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B Γ ε' : ℝ} {u xl yl : List α} {S O : Finset α} {r : α}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ T, 0 ≤ f T) (hf_empty : f ∅ = 0)
    (hB : 0 < B) (h0 : 0 < ε') (h1 : ε' < 1) (hc_pos : ∀ e ∈ u, 0 < c e)
    (hΓ_nonneg : 0 ≤ Γ) (hΓ_le_O : Γ ≤ f O) (hΓ_approx : f O ≤ 19 * Γ)
    (hO_sub : O ⊆ u.toFinset) (hO_cost : modularSum c O ≤ B)
    (hr_mem : r ∈ O) (hr_ge : (1 - ε') * B ≤ c r)
    (hspec : DLASideSpec f c B Γ ε' u xl yl S) :
    f S ≥ ((1 - ε') ^ 2 / 6) * f O ∨
      ∃ X' ⊆ xl.toFinset,
        f (O ∪ X') ≤ 2 * f S + max (((1 - ε') * f O) / 6) (f S + (ε' * f O) / 6) := by
  have h1m : 0 < 1 - ε' := sub_pos.mpr h1
  by_cases hΓ0 : Γ = 0
  · left
    have hO0 : f O = 0 := le_antisymm (by linarith [hΓ_approx]) (hf_nonneg O)
    rw [hO0, mul_zero]; exact hf_nonneg S
  have hΓ : 0 < Γ := lt_of_le_of_ne hΓ_nonneg (Ne.symm hΓ0)
  have hfr_le_S : f {r} ≤ f S :=
    le_trans (singleton_le_maxSingleton f (List.mem_toFinset.mp (hO_sub hr_mem))) hspec.f_emax_le
  have hOer_cost : modularSum c (O.erase r) ≤ ε' * B := by
    have hadd := Finset.add_sum_erase O c hr_mem
    unfold modularSum at hO_cost ⊢; linarith
  have hce_le : ∀ e ∈ O.erase r, c e ≤ ε' * B := fun e he => by
    have h1' : c e ≤ modularSum c (O.erase r) := Finset.single_le_sum
      (fun x hx => le_of_lt (hc_pos x (List.mem_toFinset.mp (hO_sub (Finset.mem_of_mem_erase hx)))))
      he
    linarith
  have hunion_eq : ∀ T : Finset α, O ∪ T = {r} ∪ (O.erase r ∪ T) := fun T => by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro (hxO | hxT)
      · by_cases hxr : x = r
        · exact Or.inl hxr
        · exact Or.inr (Or.inl ⟨hxr, hxO⟩)
      · exact Or.inr (Or.inr hxT)
    · rintro (rfl | ⟨_, hxO⟩ | hxT)
      · exact Or.inl hr_mem
      · exact Or.inl hxO
      · exact Or.inr hxT
  by_cases hX_le : modularSum c xl.toFinset ≤ (1 - ε') * B
  · right
    refine ⟨xl.toFinset, Finset.Subset.rfl, ?_⟩
    have hsubadd : f (O ∪ xl.toFinset) ≤ f {r} + f (O.erase r ∪ xl.toFinset) := by
      rw [hunion_eq]; exact union_le_add_of_map_empty hf_sub hf_nonneg _ _
    have hgain_sum : f (O.erase r ∪ xl.toFinset) - f xl.toFinset ≤
        ∑ e ∈ O.erase r \ xl.toFinset, marginalGain f xl.toFinset e := by
      rw [Finset.union_comm]
      exact hf_sub.sub_le_sum_marginalGain_sdiff xl.toFinset (O.erase r)
    let A := O.erase r \ xl.toFinset
    have hA_cost : modularSum c A ≤ ε' * B :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun e he _ =>
          le_of_lt (hc_pos e (List.mem_toFinset.mp (hO_sub (Finset.mem_of_mem_erase he)))))
        hOer_cost
    have hfit : ∀ e ∈ A, ∀ sx ≤ xl.length, modularSum c (insert e (prefixFinset xl sx)) ≤ B := by
      intro e he sx hsx
      have hpf_cost : modularSum c (prefixFinset xl sx) ≤ modularSum c xl.toFinset :=
        Finset.sum_le_sum_of_subset_of_nonneg (prefixFinset_subset_toFinset xl sx)
          fun y hy _ => le_of_lt (hc_pos y (List.mem_toFinset.mp (hspec.xl_sub hy)))
      by_cases hmem : e ∈ prefixFinset xl sx
      · rw [Finset.insert_eq_of_mem hmem]; nlinarith
      · unfold modularSum at hpf_cost hX_le ⊢
        rw [Finset.sum_insert hmem]; linarith [hce_le e (Finset.sdiff_subset he)]
    have hsum_le : ∑ e ∈ A, marginalGain f xl.toFinset e ≤
        f yl.toFinset + dlaTheta Γ ε' B (dlaNumIters ε' - 1) * modularSum c A := by
      apply sum_split_by_yl_or_thresh hf_empty hspec.yl_gain_nonneg
        (dlaTheta_nonneg hΓ_nonneg h0 h1 hB _)
        (fun e he => le_of_lt (hc_pos e (List.mem_toFinset.mp
          (hO_sub (Finset.mem_of_mem_erase (Finset.sdiff_subset he))))))
      intro e he
      have heO : e ∈ O := Finset.mem_of_mem_erase (Finset.sdiff_subset he)
      have heX : e ∉ xl.toFinset := (Finset.mem_sdiff.mp he).2
      rcases hspec.end_prop e (List.mem_toFinset.mp (hO_sub heO)) heX with
        ⟨ty, hty, hget, sx, hsx, hle⟩ | ⟨sx, hsx, hlt⟩
      · exact Or.inl ⟨ty, hty, hget, le_trans
          (hf_sub.marginalGain_le e (prefixFinset_subset_toFinset xl sx) heX)
          (hle (hfit e he sx hsx))⟩
      · exact Or.inr (le_trans (hf_sub.marginalGain_le e (prefixFinset_subset_toFinset xl sx) heX)
          (le_of_lt (hlt (hfit e he sx hsx))))
    have hth_term : dlaTheta Γ ε' B (dlaNumIters ε' - 1) * modularSum c A ≤ (ε' * f O) / 6 := by
      have h1' := mul_le_mul_of_nonneg_left hA_cost
        (dlaTheta_nonneg hΓ_nonneg h0 h1 hB (dlaNumIters ε' - 1))
      have h2' : dlaTheta Γ ε' B (dlaNumIters ε' - 1) * (ε' * B) < (ε' * Γ) / 6 := by
        have hmul := mul_lt_mul_of_pos_right (dlaTheta_last_lt hΓ h0 h1 hB) (mul_pos h0 hB)
        have heq : Γ / (6 * B) * (ε' * B) = (ε' * Γ) / 6 := by field_simp [ne_of_gt hB]
        linarith
      nlinarith
    have hmax := le_max_right (((1 - ε') * f O) / 6) (f S + (ε' * f O) / 6)
    linarith [hspec.f_X_le, hspec.f_Y_le]
  · push Not at hX_le
    by_cases hS_big : f S ≥ ((1 - ε') ^ 2 / 6) * f O
    · exact Or.inl hS_big
    push Not at hS_big
    set L := (1 - ε') * B
    have hL_nonneg : 0 ≤ L := by positivity
    obtain ⟨hi_lt, hsucc_gt⟩ := bestPrefixIdx_lt_of_limit_lt_cost hL_nonneg hX_le
    set i := bestPrefixIdx c L xl
    set X' := prefixFinset xl i
    have hX'_cost : modularSum c X' ≤ L := by
      have hbp : X' = bestPrefix c L xl := (bestPrefix_eq c L xl).symm
      rw [hbp]; exact bestPrefix_cost_le c hL_nonneg xl
    have hX'_f_le_S : f X' ≤ f S :=
      le_trans (prefix_f_mono hspec.xl_gain_nonneg (le_of_lt hi_lt) le_rfl)
        (by simpa [prefixFinset_length] using hspec.f_X_le)
    have hX'x_f_le_S : f (prefixFinset xl (i + 1)) ≤ f S :=
      le_trans (prefix_f_mono hspec.xl_gain_nonneg (by omega) le_rfl)
        (by simpa [prefixFinset_length] using hspec.f_X_le)
    obtain ⟨k, _, hstep_ge, hprev_prop⟩ := hspec.round_of_idx i hi_lt
    have hX'x_lb : dlaTheta Γ ε' B k * modularSum c (prefixFinset xl (i + 1)) ≤
        f (prefixFinset xl (i + 1)) :=
      prefix_cost_mul_le_f hf_empty hspec.xl_nodup (by omega)
        (fun t ht => hstep_ge t (by omega))
    by_cases hk0 : k = 0
    · exfalso; subst hk0
      have hth0_ge : f O / (6 * ε' * B) ≤ dlaTheta Γ ε' B 0 := by
        rw [dlaTheta_eq, dlaThetaInit_eq, pow_zero, one_mul]
        exact div_le_div_of_nonneg_right hΓ_approx (by positivity)
      have h1' := mul_le_mul hth0_ge (le_of_lt hsucc_gt) (by positivity)
        (dlaTheta_nonneg hΓ_nonneg h0 h1 hB 0)
      have hrew : (f O / (6 * ε' * B)) * ((1 - ε') * B) = ((1 - ε') / (6 * ε')) * f O := by
        field_simp [ne_of_gt h0, ne_of_gt hB]
      have hcoef : (1 - ε') ^ 2 / 6 ≤ (1 - ε') / (6 * ε') := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      have := mul_le_mul_of_nonneg_right hcoef (hf_nonneg O)
      linarith
    · right
      refine ⟨X', prefixFinset_subset_toFinset xl i, ?_⟩
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hth_eq : dlaTheta Γ ε' B k = (1 - ε') * dlaTheta Γ ε' B (k - 1) := by
        have hk_succ : k - 1 + 1 = k := by omega
        conv_lhs => rw [← hk_succ, dlaTheta_succ]
      have hB_th_prev : dlaTheta Γ ε' B (k - 1) * B < f O / 6 := by
        have h1' := mul_lt_mul_of_pos_left hsucc_gt (dlaTheta_pos hΓ h0 h1 hB k)
        have heq : dlaTheta Γ ε' B k * ((1 - ε') * B) =
            (1 - ε') ^ 2 * (dlaTheta Γ ε' B (k - 1) * B) := by rw [hth_eq]; ring
        have h3' : (1 - ε') ^ 2 * (dlaTheta Γ ε' B (k - 1) * B) < (1 - ε') ^ 2 * (f O / 6) := by
          linarith
        exact lt_of_mul_lt_mul_left h3' (le_of_lt (pow_pos h1m 2))
      have hsubadd : f (O ∪ X') ≤ f {r} + f (O.erase r ∪ X') := by
        rw [hunion_eq]; exact union_le_add_of_map_empty hf_sub hf_nonneg _ _
      have hgain_sum : f (O.erase r ∪ X') - f X' ≤
          ∑ e ∈ O.erase r \ X', marginalGain f X' e := by
        rw [Finset.union_comm]
        exact hf_sub.sub_le_sum_marginalGain_sdiff X' (O.erase r)
      let A := O.erase r \ X'
      have hA_cost : modularSum c A ≤ ε' * B :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun e he _ =>
            le_of_lt (hc_pos e (List.mem_toFinset.mp (hO_sub (Finset.mem_of_mem_erase he)))))
          hOer_cost
      have hfit : ∀ e ∈ A, ∀ sx ≤ i, modularSum c (insert e (prefixFinset xl sx)) ≤ B := by
        intro e he sx hsx
        have hsub_pf : prefixFinset xl sx ⊆ X' := prefixFinset_subset_of_le xl hsx
        have hpf_cost : modularSum c (prefixFinset xl sx) ≤ modularSum c X' :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_pf
            fun y hy _ => le_of_lt (hc_pos y (List.mem_toFinset.mp
              (hspec.xl_sub (prefixFinset_subset_toFinset xl i hy))))
        by_cases hmem : e ∈ prefixFinset xl sx
        · rw [Finset.insert_eq_of_mem hmem]; nlinarith
        · unfold modularSum at hpf_cost hX'_cost ⊢
          rw [Finset.sum_insert hmem]; linarith [hce_le e (Finset.sdiff_subset he)]
      have hsum_le : ∑ e ∈ A, marginalGain f X' e ≤
          f yl.toFinset + dlaTheta Γ ε' B (k - 1) * modularSum c A := by
        apply sum_split_by_yl_or_thresh hf_empty hspec.yl_gain_nonneg
          (dlaTheta_nonneg hΓ_nonneg h0 h1 hB _)
          (fun e he => le_of_lt (hc_pos e (List.mem_toFinset.mp
            (hO_sub (Finset.mem_of_mem_erase (Finset.sdiff_subset he))))))
        intro e he
        have heO : e ∈ O := Finset.mem_of_mem_erase (Finset.sdiff_subset he)
        have heX' : e ∉ X' := (Finset.mem_sdiff.mp he).2
        rcases hprev_prop hk_pos e (List.mem_toFinset.mp (hO_sub heO)) heX' with
          ⟨ty, hty, hget, sx, hsx, hle⟩ | ⟨sx, hsx, hlt⟩
        · exact Or.inl ⟨ty, hty, hget,
            le_trans (hf_sub.marginalGain_le e (prefixFinset_subset_of_le xl hsx) heX')
              (hle (hfit e he sx hsx))⟩
        · exact Or.inr (le_trans (hf_sub.marginalGain_le e (prefixFinset_subset_of_le xl hsx) heX')
            (le_of_lt (hlt (hfit e he sx hsx))))
      have hth_term : dlaTheta Γ ε' B (k - 1) * modularSum c A ≤ (ε' * f O) / 6 := by
        have h1' := mul_le_mul_of_nonneg_left hA_cost (dlaTheta_nonneg hΓ_nonneg h0 h1 hB (k - 1))
        have h2' : dlaTheta Γ ε' B (k - 1) * (ε' * B) =
            ε' * (dlaTheta Γ ε' B (k - 1) * B) := by ring
        have h3' := mul_lt_mul_of_pos_left hB_th_prev h0
        linarith
      have hmax := le_max_right (((1 - ε') * f O) / 6) (f S + (ε' * f O) / 6)
      linarith [hspec.f_Y_le]

/-! ## Lemma 3 (`lem:dla1`), Lemma 4 (`lem:dla2`), and Theorem 3 (`theo:dla`) -/

/-- **Lemma 3** (`lem:dla1`, `main.tex:385-392`):
When `c(r) < (1 - ε') B`, for `X` and `Y` produced by Phase 1 of Algorithm 3 (`DLA`) and output
`S = dlaAlg f c B xs ε`:
- Either **(a)** `f S ≥ (1 / (6 * (1 + ε'))) * f O`, or **(b)** `∃ X' ⊆ X` with
  `f (O ∪ X') ≤ 2 * f S + max (((1 + ε') / (1 - ε')) * f S) (((1 - ε') / 6) * f O)`;
- Symmetrically, either **(c)** `f S ≥ (1 / (6 * (1 + ε'))) * f O`, or **(d)** `∃ Y' ⊆ Y` with
  `f (O ∪ Y') ≤ 2 * f S + max (((1 + ε') / (1 - ε')) * f S) (((1 - ε') / 6) * f O)`. -/
theorem dla_lemma_3 {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B ε : ℝ} {xs : List α}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ T, 0 ≤ f T) (hf_empty : f ∅ = 0)
    (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc_pos : ∀ e ∈ xs, 0 < c e) (hc_le : ∀ e ∈ xs, c e ≤ B)
    {O : Finset α} (hO_sub : O ⊆ xs.toFinset) (hO_cost : modularSum c O ≤ B)
    {r : α} (hr_mem : r ∈ O) (hr_max : ∀ o ∈ O, c o ≤ c r)
    (hr_lt : c r < (1 - dlaEps' ε) * B) :
    let u := xs.eraseDups
    let ε' := dlaEps' ε
    let (xl, yl) := dlaPhase1 f c B (f (laAlg f c B xs)) ε' u
    let S := dlaAlg f c B xs ε
    (f S ≥ (1 / (6 * (1 + ε'))) * f O ∨
      ∃ X' ⊆ xl.toFinset,
        f (O ∪ X') ≤ 2 * f S + max (((1 + ε') / (1 - ε')) * f S) (((1 - ε') / 6) * f O)) ∧
    (f S ≥ (1 / (6 * (1 + ε'))) * f O ∨
      ∃ Y' ⊆ yl.toFinset,
        f (O ∪ Y') ≤ 2 * f S + max (((1 + ε') / (1 - ε')) * f S) (((1 - ε') / 6) * f O)) := by
  have hε'0 : 0 < dlaEps' ε := by rw [dlaEps'_eq]; linarith
  have hε'1 : dlaEps' ε < 1 := by rw [dlaEps'_eq]; linarith
  have hu_eq : xs.eraseDups.toFinset = xs.toFinset := by ext e; simp
  have hc_u : ∀ e ∈ xs.eraseDups, 0 < c e := fun e he => hc_pos e (List.mem_eraseDups.mp he)
  have hO_u : O ⊆ xs.eraseDups.toFinset := hu_eq ▸ hO_sub
  have hΓ_approx : f O ≤ 19 * f (laAlg f c B xs) :=
    la_theorem_1_approx hf_sub hf_nonneg hf_empty hB hc_pos hO_sub hO_cost
  have hL := dla_make_sideSpec_left hf_nonneg hB hε0 hε1 hc_pos hc_le
  have hR := dla_make_sideSpec_right hf_nonneg hB hε0 hε1 hc_pos hc_le
  exact ⟨dla_side_lemma_3 hf_sub hf_nonneg hf_empty hB hε'0 hε'1 hc_u (hf_nonneg _) hΓ_approx
      hO_u hO_cost hr_mem hr_max hr_lt hL,
    dla_side_lemma_3 hf_sub hf_nonneg hf_empty hB hε'0 hε'1 hc_u (hf_nonneg _) hΓ_approx
      hO_u hO_cost hr_mem hr_max hr_lt hR⟩

/-- **Lemma 4** (`lem:dla2`, `main.tex:393-400`):
When `c(r) ≥ (1 - ε') B` and `O` is optimal (`∀ T, T ⊆ V → c(T) ≤ B → f T ≤ f O`),
for `X` and `Y` produced by Phase 1 of Algorithm 3 (`DLA`) and output `S = dlaAlg f c B xs ε`:
- Either **(e)** `f S ≥ ((1 - ε') ^ 2 / 6) * f O`, or **(f)** `∃ X' ⊆ X` with
  `f (O ∪ X') ≤ 2 * f S + max (((1 - ε') * f O) / 6) (f S + (ε' * f O) / 6)`;
- Symmetrically, either **(g)** `f S ≥ ((1 - ε') ^ 2 / 6) * f O`, or **(h)** `∃ Y' ⊆ Y` with
  `f (O ∪ Y') ≤ 2 * f S + max (((1 - ε') * f O) / 6) (f S + (ε' * f O) / 6)`. -/
theorem dla_lemma_4 {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B ε : ℝ} {xs : List α}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ T, 0 ≤ f T) (hf_empty : f ∅ = 0)
    (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc_pos : ∀ e ∈ xs, 0 < c e) (hc_le : ∀ e ∈ xs, c e ≤ B)
    {O : Finset α} (hO_sub : O ⊆ xs.toFinset) (hO_cost : modularSum c O ≤ B)
    (hO_opt : ∀ T, T ⊆ xs.toFinset → modularSum c T ≤ B → f T ≤ f O)
    {r : α} (hr_mem : r ∈ O) (hr_ge : (1 - dlaEps' ε) * B ≤ c r) :
    let u := xs.eraseDups
    let ε' := dlaEps' ε
    let (xl, yl) := dlaPhase1 f c B (f (laAlg f c B xs)) ε' u
    let S := dlaAlg f c B xs ε
    (f S ≥ ((1 - ε') ^ 2 / 6) * f O ∨
      ∃ X' ⊆ xl.toFinset,
        f (O ∪ X') ≤ 2 * f S + max (((1 - ε') * f O) / 6) (f S + (ε' * f O) / 6)) ∧
    (f S ≥ ((1 - ε') ^ 2 / 6) * f O ∨
      ∃ Y' ⊆ yl.toFinset,
        f (O ∪ Y') ≤ 2 * f S + max (((1 - ε') * f O) / 6) (f S + (ε' * f O) / 6)) := by
  have hε'0 : 0 < dlaEps' ε := by rw [dlaEps'_eq]; linarith
  have hε'1 : dlaEps' ε < 1 := by rw [dlaEps'_eq]; linarith
  have hu_eq : xs.eraseDups.toFinset = xs.toFinset := by ext e; simp
  have hc_u : ∀ e ∈ xs.eraseDups, 0 < c e := fun e he => hc_pos e (List.mem_eraseDups.mp he)
  have hO_u : O ⊆ xs.eraseDups.toFinset := hu_eq ▸ hO_sub
  have hS'_feas := laAlg_feasible f (le_of_lt hB) hc_pos hc_le
  have hΓ_le_O : f (laAlg f c B xs) ≤ f O := hO_opt _ hS'_feas.1 hS'_feas.2
  have hΓ_approx : f O ≤ 19 * f (laAlg f c B xs) :=
    la_theorem_1_approx hf_sub hf_nonneg hf_empty hB hc_pos hO_sub hO_cost
  have hL := dla_make_sideSpec_left hf_nonneg hB hε0 hε1 hc_pos hc_le
  have hR := dla_make_sideSpec_right hf_nonneg hB hε0 hε1 hc_pos hc_le
  exact ⟨dla_side_lemma_4 hf_sub hf_nonneg hf_empty hB hε'0 hε'1 hc_u (hf_nonneg _) hΓ_le_O
      hΓ_approx hO_u hO_cost hr_mem hr_ge hL,
    dla_side_lemma_4 hf_sub hf_nonneg hf_empty hB hε'0 hε'1 hc_u (hf_nonneg _) hΓ_le_O
      hΓ_approx hO_u hO_cost hr_mem hr_ge hR⟩

/-- **Theorem 3 (Approximation factor)** (`theo:dla`, `main.tex:401-436`):
For every `ε ∈ (0, 1)`, Algorithm 3 (`DLA`) returns a feasible solution with approximation factor
`6 + ε`: `optValue f c xs B ≤ (6 + ε) * f (dlaAlg f c B xs ε)`. -/
theorem dla_theorem_3_optValue {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B ε : ℝ} {xs : List α}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ T, 0 ≤ f T) (hf_empty : f ∅ = 0)
    (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc_pos : ∀ e ∈ xs, 0 < c e) (hc_le : ∀ e ∈ xs, c e ≤ B) :
    optValue f c xs B ≤ (6 + ε) * f (dlaAlg f c B xs ε) := by
  obtain ⟨O, hO_sub, hO_cost, hO_eq⟩ := exists_opt_subset f c xs (le_of_lt hB)
  rw [← hO_eq]
  have hO_opt : ∀ T, T ⊆ xs.toFinset → modularSum c T ≤ B → f T ≤ f O := fun T hsub hcost => by
    rw [hO_eq]; exact le_optValue hsub hcost
  set S := dlaAlg f c B xs ε
  have hfS_nonneg : 0 ≤ f S := hf_nonneg S
  by_cases hO_empty : O = ∅
  · rw [hO_empty, hf_empty]; positivity
  obtain ⟨r, hr_mem, hr_max⟩ := O.exists_max_image c (Finset.nonempty_iff_ne_empty.mpr hO_empty)
  set ε' := dlaEps' ε
  have hε'_eq : ε = 14 * ε' := by rw [show ε' = ε / 14 from dlaEps'_eq ε]; ring
  have hε'0 : 0 < ε' := by linarith
  have hε'_lt : ε' < 1 / 14 := by linarith
  have h1m : 0 < 1 - ε' := by linarith
  have hinv : DLAPassInv f c B xs.eraseDups
      (dlaPhase1 f c B (f (laAlg f c B xs)) ε' xs.eraseDups).1
      (dlaPhase1 f c B (f (laAlg f c B xs)) ε' xs.eraseDups).2 := by
    rw [dlaPhase1_eq]
    exact dlaPhase1Loop_inv hB (hf_nonneg _) hε'0 (by linarith)
      (fun e he => hc_pos e (List.mem_eraseDups.mp he)) (dlaNumIters ε')
  by_cases hcr : (1 - ε') * B ≤ c r
  · -- Case 1: `c(r) ≥ (1 - ε') B` (Lemma 4)
    obtain ⟨hL, hR⟩ := dla_lemma_4 hf_sub hf_nonneg hf_empty hB hε0 hε1 hc_pos hc_le
      hO_sub hO_cost hO_opt hr_mem hcr
    have hcase_eg : f S ≥ ((1 - ε') ^ 2 / 6) * f O → f O ≤ (6 + ε) * f S := by
      intro hge
      have hpoly : (6 : ℝ) ≤ (6 + 14 * ε') * (1 - ε') ^ 2 := by
        have hfact : (6 + 14 * ε') * (1 - ε') ^ 2 - 6 = ε' * (2 - 22 * ε' + 14 * ε' ^ 2) := by
          ring
        have hinner : 0 < 2 - 22 * ε' + 14 * ε' ^ 2 := by nlinarith
        nlinarith
      rw [hε'_eq]
      nlinarith [hf_nonneg O]
    rcases hL with he | ⟨X', hX'sub, hX'bd⟩
    · exact hcase_eg he
    rcases hR with hg | ⟨Y', hY'sub, hY'bd⟩
    · exact hcase_eg hg
    have hdisj : Disjoint X' Y' := hinv.disj.mono hX'sub hY'sub
    have h2 := le_union_add_union_of_disjoint hf_sub hf_nonneg O X' Y' hdisj
    by_cases hbig : f O / 6 ≤ f S
    · nlinarith
    · have hmax_le : max (((1 - ε') * f O) / 6) (f S + (ε' * f O) / 6) ≤
          ((1 + ε') * f O) / 6 :=
        max_le (by nlinarith [hf_nonneg O]) (by linarith)
      have hcomb : (2 - ε') * f O ≤ 12 * f S := by linarith
      have hpoly : (12 : ℝ) ≤ (6 + 14 * ε') * (2 - ε') := by nlinarith
      rw [hε'_eq]
      nlinarith [hf_nonneg O]
  · -- Case 2: `c(r) < (1 - ε') B` (Lemma 3)
    push Not at hcr
    obtain ⟨hL, hR⟩ := dla_lemma_3 hf_sub hf_nonneg hf_empty hB hε0 hε1 hc_pos hc_le
      hO_sub hO_cost hr_mem hr_max hcr
    have hcase_ac : f S ≥ (1 / (6 * (1 + ε'))) * f O → f O ≤ (6 + ε) * f S := by
      intro hge
      have h1 : f O ≤ (6 * (1 + ε')) * f S := by
        have hmul := mul_le_mul_of_nonneg_left hge (show (0 : ℝ) ≤ 6 * (1 + ε') by positivity)
        have hrew : 6 * (1 + ε') * (1 / (6 * (1 + ε')) * f O) = f O := by
          field_simp [show (6 : ℝ) * (1 + ε') ≠ 0 by positivity]
        linarith
      rw [hε'_eq]; nlinarith
    rcases hL with ha | ⟨X', hX'sub, hX'bd⟩
    · exact hcase_ac ha
    rcases hR with hc | ⟨Y', hY'sub, hY'bd⟩
    · exact hcase_ac hc
    have hdisj : Disjoint X' Y' := hinv.disj.mono hX'sub hY'sub
    have h2 := le_union_add_union_of_disjoint hf_sub hf_nonneg O X' Y' hdisj
    by_cases hbig : f O / 6 ≤ f S
    · nlinarith
    · have hmax_le : max (((1 + ε') / (1 - ε')) * f S) (((1 - ε') / 6) * f O) ≤
          ((1 + ε') / (1 - ε')) * (f O / 6) := by
        refine max_le (mul_le_mul_of_nonneg_left (le_of_not_ge hbig) (by positivity)) ?_
        have hcoef : 1 - ε' ≤ (1 + ε') / (1 - ε') := by
          rw [le_div_iff₀ h1m]; nlinarith
        have := mul_le_mul_of_nonneg_right hcoef (show (0 : ℝ) ≤ f O / 6 by linarith [hf_nonneg O])
        linarith
      have hcomb : (1 - 2 * ε') * f O ≤ 6 * (1 - ε') * f S := by
        have hraw : f O ≤ 4 * f S + 2 * (((1 + ε') / (1 - ε')) * (f O / 6)) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hraw (show (0 : ℝ) ≤ 3 * (1 - ε') by positivity)
        have hrew : 3 * (1 - ε') * (4 * f S + 2 * ((1 + ε') / (1 - ε') * (f O / 6))) =
            12 * (1 - ε') * f S + (1 + ε') * f O := by
          field_simp [ne_of_gt h1m]; ring
        linarith
      have hpoly : 6 * (1 - ε') ≤ (6 + 14 * ε') * (1 - 2 * ε') := by nlinarith
      have h1_2e : 0 < 1 - 2 * ε' := by linarith
      rw [hε'_eq]
      nlinarith [hf_nonneg O]

/-- **Theorem 3 (Approximation factor for any feasible subset)** (`theo:dla`, `main.tex:401-436`):
for every `ε ∈ (0, 1)` and every feasible `O ⊆ V` with `c(O) ≤ B`,
`f O ≤ (6 + ε) * f (dlaAlg f c B xs ε)`. -/
theorem dla_theorem_3_approx {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {c : α → ℝ} {B ε : ℝ} {xs : List α}
    (hf_sub : IsSubmodular f) (hf_nonneg : ∀ T, 0 ≤ f T) (hf_empty : f ∅ = 0)
    (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc_pos : ∀ e ∈ xs, 0 < c e) (hc_le : ∀ e ∈ xs, c e ≤ B)
    {O : Finset α} (hO_sub : O ⊆ xs.toFinset) (hO_cost : modularSum c O ≤ B) :
    f O ≤ (6 + ε) * f (dlaAlg f c B xs ε) :=
  le_trans (le_optValue hO_sub hO_cost)
    (dla_theorem_3_optValue hf_sub hf_nonneg hf_empty hB hε0 hε1 hc_pos hc_le)

end Papers.arxiv_2305_10292
