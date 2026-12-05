module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe, Dan Lascu, "Hausdorff
   dimension of exceptional sets arising in $\theta$-expansions", arXiv:2309.12662 (v1),
   https://arxiv.org/abs/2309.12662v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12662.ExtremeBlocks

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multi-Index Continuant Deletion, Admissible Cylinders, and Gap Bounds

This module formalizes equation `(5.2)`, Lemmas 5.3–5.4,
and equations `(5.4)`–`(5.8)` of Sebe and Lascu (`arXiv:2309.12662v1`), together with multi-index
continuant deletion estimates and Section 5 counterexamples.

## Main declarations

- `Papers.arxiv_2309_12662.convDen_le_convDen_deleteSquareIndices_mul`,
  `Papers.arxiv_2309_12662.diam_cylinder_admissible_ge_pow`: multi-index continuant deletion
  bound and admissible cylinder lower bound.
- `Papers.arxiv_2309_12662.fundamentalIvlFrom_subset_cylinder`,
  `Papers.arxiv_2309_12662.fundamentalIvlFrom_inter_eq`,
  `Papers.arxiv_2309_12662.exceptionalMaxGrowthBoundedFrom_eq_iInter_cylinder`,
  `Papers.arxiv_2309_12662.exceptionalMaxGrowthBoundedFrom_eq_iInter_fundamentalIvlFrom`,
  `Papers.arxiv_2309_12662.exceptionalMaxGrowthBounded_eq_iInter_cylinder`,
  `Papers.arxiv_2309_12662.exceptionalMaxGrowthBounded_eq_iInter_fundamentalIvl`:
  cylinder and fundamental-interval intersection decompositions (`(5.2)`).
- `Papers.arxiv_2309_12662.exists_common_prefix_of_mem_exceptionalMaxGrowthBoundedFrom`,
  `Papers.arxiv_2309_12662.gap_le_mul_diam_of_admissible`: gap lower bound between distinct
  fundamental intervals.
- `Papers.arxiv_2309_12662.counterexample_exceptionalMaxGrowthBounded_empty`,
  `Papers.arxiv_2309_12662.counterexample_betaSeq_not_monotone`: Section 5 boundary witnesses.

## Source correspondence

- `main.tex` (`arXiv:2309.12662v1`):
  - Equation `(5.2)`: `exceptionalMaxGrowthBounded_eq_iInter_cylinder`,
    `exceptionalMaxGrowthBounded_eq_iInter_fundamentalIvl`,
    `exceptionalMaxGrowthBoundedFrom_eq_iInter_cylinder`,
    `exceptionalMaxGrowthBoundedFrom_eq_iInter_fundamentalIvlFrom`
  - : `diam_cylinder_admissible_ge_pow`
  - : `gap_le_mul_diam_of_admissible`

## Formalization Notes

See `README.md#formalization-notes` for details on empty $E_M(\eta)$ at small $\eta > 0$ and
non-monotonicity of $\{\beta_k(\eta)\}_{k \ge 2}$ at small indices.
-/

@[expose] public section

namespace Papers.arxiv_2309_12662

open Filter MeasureTheory Set Topology
open scoped ENNReal MeasureTheory NNReal

/-! ### Multi-Index Continuant Deletion and Admissible Cylinder Lower Bound -/

private noncomputable def deleteAtPred (p : ℕ → Bool) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | idx, a :: rest =>
    if p idx then a :: deleteAtPred p (idx + 1) rest
    else deleteAtPred p (idx + 1) rest

private noncomputable def deletedProd (m : ℕ) (p : ℕ → Bool) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | idx, a :: rest =>
    (if p idx then 1 else ((a : ℝ) + m) * theta m) * deletedProd m p (idx + 1) rest

private def falseCount (p : ℕ → Bool) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | idx, _ :: rest => (if p idx then 0 else 1) + falseCount p (idx + 1) rest

private lemma deleteAtPred_congr {p q : ℕ → Bool} (h : ∀ i, p i = q i) (idx : ℕ)
    (l : List ℕ) : deleteAtPred p idx l = deleteAtPred q idx l := by
  induction l generalizing idx with
  | nil => rfl
  | cons a rest ih => simp only [deleteAtPred, h idx, ih (idx + 1)]

private lemma filter_range_map_eq_deleteAtPred (f : ℕ → Bool) (idx : ℕ) (w : List ℕ) :
    ((List.range w.length).filter fun i ↦ f (idx + i)).map (fun i ↦ w[i]!) =
      deleteAtPred f idx w := by
  induction w generalizing idx with
  | nil => simp [deleteAtPred]
  | cons a rest ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, add_zero, deleteAtPred]
    cases hf : f idx
    · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_map, List.map_map]
      have hcomp : ((fun x ↦ f (idx + x)) ∘ (· + 1)) = fun i ↦ f ((idx + 1) + i) := by
        ext i
        simp only [Function.comp_apply, add_assoc, add_comm 1 i]
      have hmap : ((fun i ↦ (a :: rest)[i]!) ∘ (· + 1)) = fun i ↦ rest[i]! := by
        ext i
        simp [Function.comp_apply]
      rw [hcomp, hmap]
      exact ih (idx + 1)
    · simp only [↓reduceIte, List.map_cons, List.filter_map, List.map_map]
      congr 1
      have hcomp : ((fun x ↦ f (idx + x)) ∘ (· + 1)) = fun i ↦ f ((idx + 1) + i) := by
        ext i
        simp only [Function.comp_apply, add_assoc, add_comm 1 i]
      have hmap : ((fun i ↦ (a :: rest)[i]!) ∘ (· + 1)) = fun i ↦ rest[i]! := by
        ext i
        simp [Function.comp_apply]
      rw [hcomp, hmap]
      exact ih (idx + 1)

private lemma filter_range_map_eq_deleteAtPred_zero (f : ℕ → Bool) (w : List ℕ) :
    ((List.range w.length).filter f).map (fun i ↦ w[i]!) = deleteAtPred f 0 w := by
  simpa using filter_range_map_eq_deleteAtPred f 0 w

private lemma deleteSquareIndices_eq_deleteAtPred (l : List ℕ) :
    deleteSquareIndices l =
      deleteAtPred (fun i ↦ decide (¬ isSquareIdx i)) 0 l := by
  rw [deleteSquareIndices_def, filter_range_map_eq_deleteAtPred_zero]
  refine deleteAtPred_congr (fun i ↦ Bool.eq_iff_iff.mpr ?_) 0 l
  simp only [decide_eq_true_eq, isSquareIdx_iff_mem_Icc]

private lemma falseCount_eq_squareIndexCount (l : List ℕ) :
    falseCount (fun i ↦ decide (¬ isSquareIdx i)) 0 l = squareIndexCount l.length := by
  let p : ℕ → Bool := fun i ↦ decide (¬ isSquareIdx i)
  have hgen : ∀ (idx : ℕ) (w : List ℕ),
      falseCount p idx w = ((List.range w.length).filter fun i ↦ !(p (idx + i))).length := by
    intro idx w
    induction w generalizing idx with
    | nil => simp [falseCount]
    | cons a rest ih =>
      rw [falseCount, List.length_cons, List.range_succ_eq_map, List.filter_cons, add_zero]
      cases hp : p idx
      · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, List.length_cons,
          List.filter_map, List.length_map]
        have hcomp : ((fun x ↦ !(p (idx + x))) ∘ (· + 1)) = fun i ↦ !(p ((idx + 1) + i)) := by
          ext i
          simp only [Function.comp_apply, add_assoc, add_comm 1 i]
        rw [hcomp, ih (idx + 1), Nat.add_comm 1]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add, List.filter_map,
          List.length_map]
        have hcomp : ((fun x ↦ !(p (idx + x))) ∘ (· + 1)) = fun i ↦ !(p ((idx + 1) + i)) := by
          ext i
          simp only [Function.comp_apply, add_assoc, add_comm 1 i]
        rw [hcomp, ih (idx + 1)]
  rw [hgen 0 l]
  have hnot : (fun i ↦ !(p (0 + i))) = fun i ↦ decide (isSquareIdx i) := by
    ext i
    simp [p]
  rw [hnot]
  have hnodup : ((List.range l.length).filter fun i ↦ decide (isSquareIdx i)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  have hset : ((List.range l.length).filter fun i ↦ decide (isSquareIdx i)).toFinset =
      Finset.filter isSquareIdx (Finset.range l.length) := by
    ext i
    simp
  rw [hset, squareIndexCount_def]
  refine Finset.card_bij (fun i _ ↦ Nat.sqrt (i + 1)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rcases hi.2 with ⟨k, hk2, hk⟩
    have hsqrt : Nat.sqrt (i + 1) = k := by rw [← hk, sq, Nat.sqrt_eq]
    rw [hsqrt]
    have hki : k ≤ l.length := by
      calc
        k ≤ k * k := Nat.le_mul_self k
        _ = k ^ 2 := (sq k).symm
        _ = i + 1 := hk
        _ ≤ l.length := hi.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk2, hki⟩, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    rcases (Finset.mem_filter.mp hi₁).2 with ⟨k₁, _, hk₁⟩
    rcases (Finset.mem_filter.mp hi₂).2 with ⟨k₂, _, hk₂⟩
    have hs₁ : Nat.sqrt (i₁ + 1) = k₁ := by rw [← hk₁, sq, Nat.sqrt_eq]
    have hs₂ : Nat.sqrt (i₂ + 1) = k₂ := by rw [← hk₂, sq, Nat.sqrt_eq]
    have hk_eq : k₁ = k₂ := hs₁ ▸ hs₂ ▸ heq
    have h1 : i₁ + 1 = k₁ ^ 2 := hk₁.symm
    have h2 : i₂ + 1 = k₂ ^ 2 := hk₂.symm
    subst hk_eq
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    have hk4 : 4 ≤ k * k := by nlinarith [hk.1.1]
    have hk_sq : k ^ 2 = k * k := sq k
    refine ⟨k ^ 2 - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      ⟨k, hk.1.1, by omega⟩⟩, ?_⟩
    rw [show k ^ 2 - 1 + 1 = k * k by omega, Nat.sqrt_eq]

private lemma deleteAtPred_eraseIdx (p : ℕ → Bool) (idx : ℕ) (u v : List ℕ) (a : ℕ)
    (hp : p (idx + u.length) = false) :
    deleteAtPred (fun k ↦ if k < idx + u.length then p k else p (k + 1)) idx (u ++ v) =
      deleteAtPred p idx (u ++ a :: v) := by
  induction u generalizing idx with
  | nil =>
    simp only [List.nil_append, List.length_nil, add_zero] at hp ⊢
    simp only [deleteAtPred, hp, Bool.false_eq_true, ↓reduceIte]
    have hcongr : ∀ (t : ℕ) (w : List ℕ),
        deleteAtPred (fun k ↦ if k < idx then p k else p (k + 1)) (idx + t) w =
          deleteAtPred p (idx + 1 + t) w := by
      intro t w
      induction w generalizing t with
      | nil => rfl
      | cons b rest ihw =>
        have hlt : ¬ (idx + t < idx) := by omega
        have hp_eq : (if idx + t < idx then p (idx + t) else p (idx + t + 1)) =
            p (idx + 1 + t) := by
          rw [ite_eq_right hlt, add_right_comm idx t 1]
        simp only [deleteAtPred, hp_eq]
        split_ifs
        · congr 1
          simpa [add_assoc] using ihw (t + 1)
        · simpa [add_assoc] using ihw (t + 1)
    simpa using hcongr 0 v
  | cons b u' ih =>
    simp only [List.cons_append, List.length_cons] at hp ⊢
    have hlt : idx < idx + (u'.length + 1) := by omega
    have hp_eq : (if idx < idx + (u'.length + 1) then p idx else p (idx + 1)) = p idx :=
      ite_eq_left hlt
    have hp' : p ((idx + 1) + u'.length) = false := by
      simpa [add_assoc, add_comm 1 u'.length] using hp
    have ih' := ih (idx + 1) hp'
    have hp'_eq : (fun k ↦ if k < idx + 1 + u'.length then p k else p (k + 1)) =
        fun k ↦ if k < idx + (u'.length + 1) then p k else p (k + 1) := by
      ext k
      simp only [add_assoc, add_comm 1 u'.length]
    rw [hp'_eq] at ih'
    simp only [deleteAtPred, hp_eq]
    split_ifs
    · rw [ih']
    · exact ih'

private lemma deletedProd_eraseIdx (m : ℕ) (p : ℕ → Bool) (idx : ℕ) (u v : List ℕ) (a : ℕ)
    (hp : p (idx + u.length) = false) :
    (((a : ℝ) + m) * theta m) *
        deletedProd m (fun k ↦ if k < idx + u.length then p k else p (k + 1)) idx (u ++ v) =
      deletedProd m p idx (u ++ a :: v) := by
  induction u generalizing idx with
  | nil =>
    simp only [List.nil_append, List.length_nil, add_zero] at hp ⊢
    simp only [deletedProd, hp, Bool.false_eq_true, ↓reduceIte]
    have hcongr : ∀ (t : ℕ) (w : List ℕ),
        deletedProd m (fun k ↦ if k < idx then p k else p (k + 1)) (idx + t) w =
          deletedProd m p (idx + 1 + t) w := by
      intro t w
      induction w generalizing t with
      | nil => rfl
      | cons b rest ihw =>
        have hlt : ¬ (idx + t < idx) := by omega
        have hp_eq : (if idx + t < idx then p (idx + t) else p (idx + t + 1)) =
            p (idx + 1 + t) := by
          rw [ite_eq_right hlt, add_right_comm idx t 1]
        simp only [deletedProd, hp_eq]
        congr 1
        simpa [add_assoc] using ihw (t + 1)
    congr 1
    simpa using hcongr 0 v
  | cons b u' ih =>
    simp only [List.cons_append, List.length_cons] at hp ⊢
    have hlt : idx < idx + (u'.length + 1) := by omega
    have hp_eq : (if idx < idx + (u'.length + 1) then p idx else p (idx + 1)) = p idx :=
      ite_eq_left hlt
    have hp' : p ((idx + 1) + u'.length) = false := by
      simpa [add_assoc, add_comm 1 u'.length] using hp
    have ih' := ih (idx + 1) hp'
    have hp'_eq : (fun k ↦ if k < idx + 1 + u'.length then p k else p (k + 1)) =
        fun k ↦ if k < idx + (u'.length + 1) then p k else p (k + 1) := by
      ext k
      simp only [add_assoc, add_comm 1 u'.length]
    rw [hp'_eq] at ih'
    simp only [deletedProd, hp_eq]
    rw [← mul_assoc, mul_comm (((a : ℝ) + m) * theta m) _, mul_assoc, ih']

private lemma convDen_le_deleteAtPred_mul {m : ℕ} (hm : 1 ≤ m) (p : ℕ → Bool)
    (idx : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, m ≤ a) :
    convDen m l ≤ convDen m (deleteAtPred p idx l) * deletedProd m p idx l := by
  induction hn : l.length using Nat.strong_induction_on generalizing p idx l with
  | ind n ih =>
    by_cases hall : ∀ i < l.length, p (idx + i) = true
    · have hdel : deleteAtPred p idx l = l := by
        clear hn ih hl
        induction l generalizing idx with
        | nil => rfl
        | cons a rest ihw =>
          have h0 : p idx = true := hall 0 (by simp)
          simp only [deleteAtPred, h0, ↓reduceIte]
          congr 1
          exact ihw (idx + 1) fun i hi ↦ by
            simpa [add_assoc, add_comm 1 i] using hall (i + 1) (Nat.succ_lt_succ hi)
      have hprod : deletedProd m p idx l = 1 := by
        clear hn ih hl hdel
        induction l generalizing idx with
        | nil => rfl
        | cons a rest ihw =>
          have h0 : p idx = true := hall 0 (by simp)
          simp only [deletedProd, h0, ↓reduceIte, one_mul]
          exact ihw (idx + 1) fun i hi ↦ by
            simpa [add_assoc, add_comm 1 i] using hall (i + 1) (Nat.succ_lt_succ hi)
      rw [hdel, hprod, mul_one]
    · push Not at hall
      obtain ⟨j, hj_lt, hj_ne⟩ := hall
      have hj_false : p (idx + j) = false := Bool.eq_false_iff.mpr hj_ne
      have hsplit : l = l.take j ++ l[j] :: l.drop (j + 1) := by
        rw [← List.drop_eq_getElem_cons hj_lt, List.take_append_drop]
      have herase : l.eraseIdx j = l.take j ++ l.drop (j + 1) :=
        List.eraseIdx_eq_take_drop_succ l j
      have htake_len : (l.take j).length = j := List.length_take_of_le hj_lt.le
      have hp_take : p (idx + (l.take j).length) = false := by
        rw [htake_len]
        exact hj_false
      let p' : ℕ → Bool := fun k ↦ if k < idx + (l.take j).length then p k else p (k + 1)
      have hdel_eq : deleteAtPred p' idx (l.eraseIdx j) = deleteAtPred p idx l := by
        rw [herase]
        conv_rhs => rw [hsplit]
        exact deleteAtPred_eraseIdx p idx (l.take j) (l.drop (j + 1)) l[j] hp_take
      have hprod_eq : (((l[j] : ℝ) + m) * theta m) * deletedProd m p' idx (l.eraseIdx j) =
          deletedProd m p idx l := by
        rw [herase]
        conv_rhs => rw [hsplit]
        exact deletedProd_eraseIdx m p idx (l.take j) (l.drop (j + 1)) l[j] hp_take
      have herase_len : (l.eraseIdx j).length < n := by
        rw [List.length_eraseIdx, ite_eq_left hj_lt, ← hn]
        omega
      have herase_mem : ∀ a ∈ l.eraseIdx j, m ≤ a := fun a ha ↦ hl a (List.eraseIdx_subset ha)
      have herase_pos : 0 < convDen m (l.eraseIdx j) := convDen_pos hm herase_mem
      have hsingle : convDen m l ≤ ((l[j] : ℝ) + m) * theta m * convDen m (l.eraseIdx j) :=
        (div_le_iff₀ herase_pos).mp (convDen_div_eraseIdx_bounds hm hl hj_lt).2
      have hih := ih (l.eraseIdx j).length herase_len p' idx (l.eraseIdx j) herase_mem rfl
      have hθ := theta_pos hm
      have hfac_nn : 0 ≤ ((l[j] : ℝ) + m) * theta m := by positivity
      have hdel_mem : ∀ (q : ℕ → Bool) (r : ℕ) (w : List ℕ),
          (∀ a ∈ w, m ≤ a) → ∀ a ∈ deleteAtPred q r w, m ≤ a := by
        intro q r w hw
        induction w generalizing r with
        | nil => simp [deleteAtPred]
        | cons b rest ihw =>
          simp only [deleteAtPred]
          split_ifs
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact hw c List.mem_cons_self
            · exact ihw (r + 1) (fun d hd ↦ hw d (List.mem_cons_of_mem _ hd)) c hc
          · exact ihw (r + 1) fun d hd ↦ hw d (List.mem_cons_of_mem _ hd)
      have hdel_nn : 0 ≤ convDen m (deleteAtPred p' idx (l.eraseIdx j)) :=
        (convDen_pos hm (hdel_mem p' idx (l.eraseIdx j) herase_mem)).le
      calc
        convDen m l ≤ ((l[j] : ℝ) + m) * theta m * convDen m (l.eraseIdx j) := hsingle
        _ ≤ ((l[j] : ℝ) + m) * theta m *
              (convDen m (deleteAtPred p' idx (l.eraseIdx j)) *
                deletedProd m p' idx (l.eraseIdx j)) :=
            mul_le_mul_of_nonneg_left hih hfac_nn
        _ = convDen m (deleteAtPred p' idx (l.eraseIdx j)) *
              ((((l[j] : ℝ) + m) * theta m) * deletedProd m p' idx (l.eraseIdx j)) := by
            ring
        _ = convDen m (deleteAtPred p idx l) * deletedProd m p idx l := by
            rw [hdel_eq, hprod_eq]

private lemma deletedProd_le_pow {m : ℕ} (hm : 1 ≤ m) (p : ℕ → Bool) (idx : ℕ) (l : List ℕ)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ (i : ℕ) (hi : i < l.length), p (idx + i) = false → ((l[i] : ℝ) + m) * theta m ≤ B) :
    deletedProd m p idx l ≤ B ^ falseCount p idx l := by
  have hprod_nonneg : ∀ (r : ℕ) (w : List ℕ), 0 ≤ deletedProd m p r w := by
    intro r w
    have hθ := theta_pos hm
    induction w generalizing r with
    | nil => simp [deletedProd]
    | cons b tl iht =>
      simp only [deletedProd]
      split_ifs <;> exact mul_nonneg (by positivity) (iht (r + 1))
  induction l generalizing idx with
  | nil => simp [deletedProd, falseCount]
  | cons a rest ih =>
    simp only [deletedProd, falseCount]
    have hrest : ∀ (i : ℕ) (hi : i < rest.length),
        p (idx + 1 + i) = false → ((rest[i] : ℝ) + m) * theta m ≤ B := by
      intro i hi hp
      have hp' : p (idx + (i + 1)) = false := by simpa [add_assoc, add_comm 1 i] using hp
      exact hB (i + 1) (Nat.succ_lt_succ hi) hp'
    have hih := ih (idx + 1) hrest
    have hprod_nn : 0 ≤ deletedProd m p (idx + 1) rest := hprod_nonneg (idx + 1) rest
    cases hp : p idx
    · have ha : ((a : ℝ) + m) * theta m ≤ B := hB 0 (by simp) (by simpa using hp)
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_comm 1 _, pow_succ']
      exact mul_le_mul ha hih hprod_nn hB_nn
    · simp only [↓reduceIte, one_mul, zero_add]
      exact hih

/-- **Multi-index continuant deletion bound**: for any $1 \le m$, $M, k_0, n \in \mathbb{N}$,
$\eta \in \mathbb{R}$, and $l \in A_n(\eta, k_0)$, letting
$G(n) := \max_{2 \le j \le \lfloor\sqrt{n}\rfloor}
((\text{if } k_0 \le j \text{ then } \beta_j(\eta) \text{ else } m) + m)$,
we have
$$q_n(l) \le q_{n - c(n)}(\overline{l}) \cdot G(n)^{c(n)} \cdot \theta^{c(n)}.$$ -/
theorem convDen_le_convDen_deleteSquareIndices_mul {m M k₀ n : ℕ} (hm : 1 ≤ m)
    {η : ℝ} {l : List ℕ} (hl : l ∈ admissiblePrefixFrom m M η k₀ n) :
    let G : ℕ := (Finset.Icc 2 (Nat.sqrt n)).sup
      fun j ↦ (if k₀ ≤ j then betaSeq η j else m) + m
    convDen m l ≤
      convDen m (deleteSquareIndices l) * (G : ℝ) ^ squareIndexCount n *
        theta m ^ squareIndexCount n := by
  intro G
  rcases mem_admissiblePrefixFrom_iff.mp hl with ⟨hlen, hm_l, hdig⟩
  let p : ℕ → Bool := fun i ↦ decide (¬ isSquareIdx i)
  have hdel := convDen_le_deleteAtPred_mul hm p 0 l hm_l
  rw [← deleteSquareIndices_eq_deleteAtPred] at hdel
  have hθ := theta_pos hm
  have hB : ∀ (i : ℕ) (hi : i < l.length),
      p (0 + i) = false → ((l[i] : ℝ) + m) * theta m ≤ (G : ℝ) * theta m := by
    intro i hi hp
    have hsq : isSquareIdx i := by
      by_contra hnot
      have : p (0 + i) = true := decide_eq_true (by simpa using hnot)
      rw [this] at hp
      exact Bool.noConfusion hp
    rcases hsq with ⟨j, hj2, hj⟩
    have hj_sqrt : j ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rw [← sq]; omega)
    have hij : l[i] = if k₀ ≤ j then betaSeq η j else m := (hdig i hi).1 j hj2 hj
    have hle_G : l[i] + m ≤ G := by
      rw [hij]
      exact Finset.le_sup (f := fun r ↦ (if k₀ ≤ r then betaSeq η r else m) + m)
        (Finset.mem_Icc.mpr ⟨hj2, hj_sqrt⟩)
    have hle_R : (l[i] : ℝ) + m ≤ G := by exact_mod_cast hle_G
    exact mul_le_mul_of_nonneg_right hle_R hθ.le
  have hprod := deletedProd_le_pow hm p 0 l (B := (G : ℝ) * theta m) (by positivity) hB
  rw [falseCount_eq_squareIndexCount, hlen, mul_pow] at hprod
  have hq_nn : 0 ≤ convDen m (deleteSquareIndices l) :=
    (convDen_pos hm fun a ha ↦
      hm_l a (by
        rw [deleteSquareIndices_def, List.mem_map] at ha
        rcases ha with ⟨i, hi, rfl⟩
        have hi_lt : i < l.length := (List.mem_range.mp (List.mem_filter.mp hi).1)
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
          Option.getD_some]
        exact List.getElem_mem hi_lt)).le
  calc
    convDen m l ≤ convDen m (deleteSquareIndices l) * deletedProd m p 0 l := hdel
    _ ≤ convDen m (deleteSquareIndices l) *
          ((G : ℝ) ^ squareIndexCount n * theta m ^ squareIndexCount n) :=
        mul_le_mul_of_nonneg_left hprod hq_nn
    _ = convDen m (deleteSquareIndices l) * (G : ℝ) ^ squareIndexCount n *
          theta m ^ squareIndexCount n := by ring

/-- **Admissible cylinder diameter lower bound**: for any $1 \le m$, $M \in \mathbb{N}$,
$\eta > 0$, $k_0 \ge 2$, and $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for
all $n \ge N_0$ and all $l \in A_n(\eta, k_0)$,
$$|I_n(l)| \ge \frac{1}{(1 + \theta^2)\theta^{1 + \varepsilon}}
|\overline{I}_n(l)|^{1 + \varepsilon}.$$ -/
theorem diam_cylinder_admissible_ge_pow {m M : ℕ} (hm : 1 ≤ m)
    {η : ℝ} (hη : 0 < η) {k₀ : ℕ} (hk₀ : 2 ≤ k₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l ∈ admissiblePrefixFrom m M η k₀ n,
      (1 / ((1 + theta m ^ 2) * theta m ^ (1 + ε))) *
        Metric.diam (cylinder m (deleteSquareIndices l)) ^ (1 + ε) ≤
        Metric.diam (cylinder m l) := by
  let B₀ : ℕ := (Finset.Icc 2 16).sup fun j ↦ (if k₀ ≤ j then betaSeq η j else m) + m
  let C : ℝ := (B₀ : ℝ) + η + m + 1
  have hC_pos : 0 < C := by positivity
  have hm1_gt : (1 : ℝ) < (m : ℝ) + 1 := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  have hlog_pos : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos hm1_gt
  let r : ℝ := ε / 4 * Real.log ((m : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  let K₀ : ℕ := max (max k₀ 16) (Nat.ceil (6 * C / r ^ 3))
  refine ⟨K₀ ^ 2, fun n hn l hl ↦ ?_⟩
  rcases mem_admissiblePrefixFrom_iff.mp hl with ⟨hlen, hm_l, _⟩
  have hdel_mem : ∀ a ∈ deleteSquareIndices l, m ≤ a :=
    fun a ha ↦ (deleteSquareIndices_mem_Icc hl a ha).1
  set q : ℝ := convDen m l
  set qbar : ℝ := convDen m (deleteSquareIndices l)
  have hθ := theta_pos hm
  have hθ1 := theta_le_one hm
  have hq_pos : 0 < q := convDen_pos hm hm_l
  have hqbar_pos : 0 < qbar := convDen_pos hm hdel_mem
  have hdiam_lo := (diam_cylinder_bounds hm hm_l).1
  have hdiam_bar_hi := (diam_cylinder_bounds hm hdel_mem).2
  set K : ℕ := Nat.sqrt n
  have hK_ge : K₀ ≤ K := Nat.le_sqrt.mpr (by simpa [sq] using hn)
  have hK_k₀ : k₀ ≤ K := (le_max_left k₀ 16).trans ((le_max_left _ _).trans hK_ge)
  have hK_16 : 16 ≤ K := (le_max_right k₀ 16).trans ((le_max_left _ _).trans hK_ge)
  have hK_ceil : Nat.ceil (6 * C / r ^ 3) ≤ K := (le_max_right _ _).trans hK_ge
  have hK2_le : K ^ 2 ≤ n := Nat.sqrt_le' n
  have hK2_mul : K * K ≤ n := Nat.sqrt_le n
  have hcn_eq : squareIndexCount n = K - 1 := squareIndexCount_eq_nat_sqrt_sub n
  have hcn_ge1 : 1 ≤ squareIndexCount n := by omega
  have hcn_lt_K : squareIndexCount n < K := by omega
  have h2K_le_K2 : 2 * K ≤ K * K := by nlinarith [hK_16]
  have hcn_lt_n : squareIndexCount n + 2 ≤ n := by omega
  have hdel_len : (deleteSquareIndices l).length = n - squareIndexCount n := by
    rw [deleteSquareIndices_length, hlen]
  have hdel_ne : deleteSquareIndices l ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, hdel_len]
    omega
  have hqbar_pow : ((m : ℝ) + 1) ^ (((n - squareIndexCount n : ℕ) : ℝ) - 1) ≤ qbar ^ 2 := by
    have hge := convDen_ge_pow hm hdel_ne hdel_mem
    rw [hdel_len] at hge
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hnn : 0 ≤ (((n - squareIndexCount n : ℕ) : ℝ) - 1) / 2 := by
      have : 1 ≤ n - squareIndexCount n := by omega
      have : (1 : ℝ) ≤ ((n - squareIndexCount n : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    calc
      ((m : ℝ) + 1) ^ (((n - squareIndexCount n : ℕ) : ℝ) - 1)
        = ((m : ℝ) + 1) ^ (((((n - squareIndexCount n : ℕ) : ℝ) - 1) / 2) * 2) := by
          rw [div_mul_cancel₀ _ (by norm_num)]
      _ = (((m : ℝ) + 1) ^ ((((n - squareIndexCount n : ℕ) : ℝ) - 1) / 2)) ^ (2 : ℕ) := by
          rw [Real.rpow_mul hm1_pos.le, Real.rpow_two]
      _ ≤ qbar ^ 2 := by gcongr
  set G : ℕ := (Finset.Icc 2 K).sup fun j ↦ (if k₀ ≤ j then betaSeq η j else m) + m
  have hG_ge1 : (1 : ℝ) ≤ G := by
    have hmem : 2 ∈ Finset.Icc 2 K := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle : (if k₀ ≤ 2 then betaSeq η 2 else m) + m ≤ G :=
      Finset.le_sup (f := fun j ↦ (if k₀ ≤ j then betaSeq η j else m) + m) hmem
    have : 1 ≤ (if k₀ ≤ 2 then betaSeq η 2 else m) + m := by omega
    exact_mod_cast this.trans hle
  have hG_le : (G : ℝ) ≤ C * (K : ℝ) ^ 2 := by
    have hsup_le : G ≤ B₀ + betaSeq η K + m := by
      refine Finset.sup_le fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
      by_cases hj16 : j ≤ 16
      · have hle_B₀ : (if k₀ ≤ j then betaSeq η j else m) + m ≤ B₀ :=
          Finset.le_sup (f := fun r ↦ (if k₀ ≤ r then betaSeq η r else m) + m)
            (Finset.mem_Icc.mpr ⟨hj2, hj16⟩)
        omega
      · push Not at hj16
        by_cases hjk₀ : k₀ ≤ j
        · have hmono : betaSeq η j ≤ betaSeq η K := betaSeq_mono_of_le hη.le hj16.le hjK
          simp only [hjk₀, ↓reduceIte]
          omega
        · have h2_B₀ : (if k₀ ≤ 2 then betaSeq η 2 else m) + m ≤ B₀ :=
            Finset.le_sup (f := fun r ↦ (if k₀ ≤ r then betaSeq η r else m) + m)
              (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
          have hmm_B₀ : m + m ≤ B₀ := by
            split_ifs at h2_B₀ <;> omega
          simp only [hjk₀, ↓reduceIte]
          omega
    have hbeta_le : (betaSeq η K : ℝ) ≤ η * (K : ℝ) ^ 2 := by
      have hK_sq256 : (256 : ℝ) ≤ (K : ℝ) ^ 2 := by
        have : (16 : ℝ) ≤ K := by exact_mod_cast hK_16
        nlinarith
      have hll_gt1 : 1 < Real.log (Real.log ((K : ℝ) ^ 2)) := by
        have hexp3 : Real.exp 3 < (K : ℝ) ^ 2 := by
          have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add, ← Real.exp_add]
            norm_num
          have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
          have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
          nlinarith
        have hK_log3 : 3 < Real.log ((K : ℝ) ^ 2) := by
          rw [← Real.log_exp 3]
          exact Real.log_lt_log (Real.exp_pos 3) hexp3
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans hK_log3)
      rw [betaSeq_def]
      refine (Nat.floor_le (by positivity)).trans ?_
      exact div_le_self (by positivity) hll_gt1.le
    have h1_le_K2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
      nlinarith
    have hG_cast : (G : ℝ) ≤ (B₀ : ℝ) + (betaSeq η K : ℝ) + m := by exact_mod_cast hsup_le
    calc
      (G : ℝ) ≤ (B₀ : ℝ) + η * (K : ℝ) ^ 2 + m := by linarith
      _ ≤ (B₀ : ℝ) * (K : ℝ) ^ 2 + η * (K : ℝ) ^ 2 + (m : ℝ) * (K : ℝ) ^ 2 +
            1 * (K : ℝ) ^ 2 := by
          have h1 : (B₀ : ℝ) ≤ (B₀ : ℝ) * (K : ℝ) ^ 2 :=
            le_mul_of_one_le_right (Nat.cast_nonneg B₀) h1_le_K2
          have h2 : (m : ℝ) ≤ (m : ℝ) * (K : ℝ) ^ 2 :=
            le_mul_of_one_le_right (Nat.cast_nonneg m) h1_le_K2
          linarith
      _ = C * (K : ℝ) ^ 2 := by
          dsimp only [C]
          ring
  have hG_exp : (G : ℝ) ≤ ((m : ℝ) + 1) ^ (ε / 4 * (K : ℝ)) := by
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [Real.rpow_def_of_pos hm1_pos]
    have harg_eq : Real.log ((m : ℝ) + 1) * (ε / 4 * (K : ℝ)) = r * (K : ℝ) := by
      dsimp only [r]
      ring
    rw [harg_eq]
    have hrK_nn : 0 ≤ r * (K : ℝ) := by positivity
    have htaylor : (∑ i ∈ Finset.range 4, (r * (K : ℝ)) ^ i / (Nat.factorial i : ℝ)) ≤
        Real.exp (r * (K : ℝ)) :=
      Real.sum_le_exp_of_nonneg hrK_nn 4
    have hpoly : r ^ 3 * (K : ℝ) ^ 3 / 6 ≤ Real.exp (r * (K : ℝ)) := by
      have hsum : (∑ i ∈ Finset.range 4, (r * (K : ℝ)) ^ i / (Nat.factorial i : ℝ)) =
          1 + r * (K : ℝ) + (r * (K : ℝ)) ^ 2 / 2 + r ^ 3 * (K : ℝ) ^ 3 / 6 := by
        simp [Finset.sum_range_succ, Nat.factorial]
        ring
      have hnonneg : 0 ≤ 1 + r * (K : ℝ) + (r * (K : ℝ)) ^ 2 / 2 := by positivity
      linarith
    have hK_ge_ceil : 6 * C / r ^ 3 ≤ (K : ℝ) := by
      exact_mod_cast (Nat.ceil_le.mp hK_ceil)
    have hC_le_rK : C ≤ r ^ 3 * (K : ℝ) / 6 := by
      rw [div_le_iff₀ (by positivity)] at hK_ge_ceil
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc
      (G : ℝ) ≤ C * (K : ℝ) ^ 2 := hG_le
      _ ≤ (r ^ 3 * (K : ℝ) / 6) * (K : ℝ) ^ 2 := by gcongr
      _ = r ^ 3 * (K : ℝ) ^ 3 / 6 := by ring
      _ ≤ Real.exp (r * (K : ℝ)) := hpoly
  have hG_pow : (G : ℝ) ^ (2 * squareIndexCount n) ≤ qbar ^ (2 * ε) := by
    have h2cn_nn : (0 : ℝ) ≤ ((2 * squareIndexCount n : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : (G : ℝ) ^ (2 * squareIndexCount n) ≤
        ((m : ℝ) + 1) ^ (ε / 4 * (K : ℝ) * ((2 * squareIndexCount n : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (G : ℝ)]
      calc
        (G : ℝ) ^ ((2 * squareIndexCount n : ℕ) : ℝ)
          ≤ (((m : ℝ) + 1) ^ (ε / 4 * (K : ℝ))) ^ ((2 * squareIndexCount n : ℕ) : ℝ) :=
              Real.rpow_le_rpow (by positivity) hG_exp h2cn_nn
        _ = ((m : ℝ) + 1) ^ (ε / 4 * (K : ℝ) * ((2 * squareIndexCount n : ℕ) : ℝ)) := by
              rw [← Real.rpow_mul (by positivity)]
    have hexp_le : ε / 4 * (K : ℝ) * ((2 * squareIndexCount n : ℕ) : ℝ) ≤
        ((((n - squareIndexCount n : ℕ) : ℝ) - 1) * ε) := by
      have hcn_lt_K_real : ((squareIndexCount n : ℕ) : ℝ) ≤ K := by
        rw [hcn_eq]
        exact_mod_cast Nat.sub_le K 1
      have hK2_real : (K : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hK2_le
      have hcn_le_n : squareIndexCount n ≤ n := by omega
      have hsub_cast : (((n - squareIndexCount n : ℕ) : ℝ)) = (n : ℝ) - (squareIndexCount n : ℝ) :=
        Nat.cast_sub hcn_le_n
      have hK_poly : (K : ℝ) ^ 2 ≤ 2 * ((K : ℝ) ^ 2 - (K : ℝ)) := by
        have : (2 : ℝ) ≤ K := by exact_mod_cast (by omega : 2 ≤ K)
        nlinarith
      calc
        ε / 4 * (K : ℝ) * ((2 * squareIndexCount n : ℕ) : ℝ)
          = (ε / 2) * ((K : ℝ) * (squareIndexCount n : ℝ)) := by
              push_cast
              ring
        _ ≤ (ε / 2) * ((K : ℝ) * (K : ℝ)) := by gcongr
        _ = (ε / 2) * (K : ℝ) ^ 2 := by ring
        _ ≤ (ε / 2) * (2 * ((K : ℝ) ^ 2 - (K : ℝ))) := by gcongr
        _ = ((K : ℝ) ^ 2 - (K : ℝ)) * ε := by ring
        _ ≤ ((n : ℝ) - (squareIndexCount n : ℝ) - 1) * ε := by
              have h1 : (K : ℝ) ^ 2 - (K : ℝ) ≤ (n : ℝ) - (squareIndexCount n : ℝ) - 1 := by
                rw [hcn_eq]
                have hK1_pos : 1 ≤ K := by omega
                have hsub1 : (((K - 1 : ℕ) : ℝ)) = (K : ℝ) - 1 := by
                  rw [Nat.cast_sub hK1_pos, Nat.cast_one]
                linarith
              exact mul_le_mul_of_nonneg_right h1 hε.le
        _ = ((((n - squareIndexCount n : ℕ) : ℝ) - 1) * ε) := by rw [hsub_cast]
    have h2 : ((m : ℝ) + 1) ^ (ε / 4 * (K : ℝ) * ((2 * squareIndexCount n : ℕ) : ℝ)) ≤
        ((m : ℝ) + 1) ^ ((((n - squareIndexCount n : ℕ) : ℝ) - 1) * ε) :=
      Real.rpow_le_rpow_of_exponent_le hm1_gt.le hexp_le
    have h3 : ((m : ℝ) + 1) ^ ((((n - squareIndexCount n : ℕ) : ℝ) - 1) * ε) ≤
        qbar ^ (2 * ε) := by
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [Real.rpow_mul hm1_pos.le, Real.rpow_mul hqbar_pos.le, Real.rpow_two]
      exact Real.rpow_le_rpow (by positivity) hqbar_pow hε.le
    exact h1.trans (h2.trans h3)
  have hdel_bound := convDen_le_convDen_deleteSquareIndices_mul hm hl
  change q ≤ qbar * (G : ℝ) ^ squareIndexCount n * theta m ^ squareIndexCount n at hdel_bound
  have hq2_le : q ^ 2 ≤ theta m * qbar ^ (2 * (1 + ε)) := by
    have hsq : q ^ 2 ≤
        (qbar * (G : ℝ) ^ squareIndexCount n * theta m ^ squareIndexCount n) ^ 2 := by
      gcongr
    have hθ_pow : theta m ^ (2 * squareIndexCount n) ≤ theta m := by
      have h2cn : 1 ≤ 2 * squareIndexCount n := by omega
      calc
        theta m ^ (2 * squareIndexCount n) ≤ theta m ^ 1 :=
          pow_le_pow_of_le_one hθ.le hθ1 h2cn
        _ = theta m := pow_one _
    have hqbar_mul : qbar ^ 2 * qbar ^ (2 * ε) = qbar ^ (2 * (1 + ε)) := by
      rw [← Real.rpow_natCast qbar 2, ← Real.rpow_add hqbar_pos]
      congr 1
      push_cast
      ring
    calc
      q ^ 2 ≤ (qbar * (G : ℝ) ^ squareIndexCount n * theta m ^ squareIndexCount n) ^ 2 := hsq
      _ = theta m ^ (2 * squareIndexCount n) * (qbar ^ 2 * (G : ℝ) ^ (2 * squareIndexCount n)) := by
          ring
      _ ≤ theta m * (qbar ^ 2 * qbar ^ (2 * ε)) := by
          gcongr
      _ = theta m * qbar ^ (2 * (1 + ε)) := by rw [hqbar_mul]
  have hdiam_bar_pow : Metric.diam (cylinder m (deleteSquareIndices l)) ^ (1 + ε) ≤
      theta m ^ (1 + ε) / qbar ^ (2 * (1 + ε)) := by
    have h1 : Metric.diam (cylinder m (deleteSquareIndices l)) ^ (1 + ε) ≤
        (theta m / qbar ^ 2) ^ (1 + ε) :=
      Real.rpow_le_rpow Metric.diam_nonneg hdiam_bar_hi (by positivity)
    rw [Real.div_rpow hθ.le (by positivity), ← Real.rpow_natCast qbar 2,
      ← Real.rpow_mul hqbar_pos.le] at h1
    simpa [mul_comm 2 (1 + ε)] using h1
  have hden_pos : 0 < (1 + theta m ^ 2) * q ^ 2 := by positivity
  calc
    (1 / ((1 + theta m ^ 2) * theta m ^ (1 + ε))) *
        Metric.diam (cylinder m (deleteSquareIndices l)) ^ (1 + ε)
      ≤ (1 / ((1 + theta m ^ 2) * theta m ^ (1 + ε))) *
          (theta m ^ (1 + ε) / qbar ^ (2 * (1 + ε))) := by
          gcongr
    _ = theta m / ((1 + theta m ^ 2) * theta m * qbar ^ (2 * (1 + ε))) := by
          have hθ1ε : theta m ^ (1 + ε) ≠ 0 := (Real.rpow_pos_of_pos hθ (1 + ε)).ne'
          have h1θ2 : 1 + theta m ^ 2 ≠ 0 := by positivity
          have hqbar_ne : qbar ^ (2 * (1 + ε)) ≠ 0 :=
            (Real.rpow_pos_of_pos hqbar_pos (2 * (1 + ε))).ne'
          field_simp [hθ.ne', hθ1ε, h1θ2, hqbar_ne]
    _ ≤ theta m / ((1 + theta m ^ 2) * q ^ 2) := by
          refine div_le_div_of_nonneg_left hθ.le hden_pos ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hq2_le (by positivity)
    _ ≤ Metric.diam (cylinder m l) := hdiam_lo

/-! ### Admissible Cylinders and Fundamental Intervals -/

/-- Inclusion $J_n(l) \subseteq I_n(l)$ for any fundamental interval `fundamentalIvlFrom`. -/
theorem fundamentalIvlFrom_subset_cylinder (m M : ℕ) (η : ℝ) (k₀ : ℕ) (l : List ℕ) :
    fundamentalIvlFrom m M η k₀ l ⊆ cylinder m l := by
  intro x hx
  rcases mem_fundamentalIvlFrom_iff.mp hx with ⟨a, _, hxa⟩
  rcases mem_cylinder_iff.mp hxa with ⟨hxΩ, hdig⟩
  refine mem_cylinder_iff.mpr ⟨hxΩ, fun i hi ↦ ?_⟩
  have hi' : i < (l ++ [a]).length := by simp [Nat.lt_succ_of_lt hi]
  simpa [List.getElem_append_left hi] using hdig i hi'

private lemma prefix_mem_admissiblePrefixFrom_of_mem {m M k₀ : ℕ} (hm : 1 ≤ m) {η : ℝ} {x : ℝ}
    (hx : x ∈ exceptionalMaxGrowthBoundedFrom m M η k₀) (n : ℕ) :
    let w : List ℕ := (List.range n).map fun i ↦ (digit m (i + 1) x).toNat
    w ∈ admissiblePrefixFrom m M η k₀ n ∧ x ∈ cylinder m w := by
  intro w
  rcases mem_exceptionalMaxGrowthBoundedFrom_iff.mp hx with ⟨hxΩ, hsq, hnonsq⟩
  have hfin : ∀ i, 1 ≤ i → digit m i x ≠ ⊤ := by
    intro i hi
    by_cases hex : ∃ k, 2 ≤ k ∧ i = k ^ 2
    · rcases hex with ⟨k, hk2, rfl⟩
      rw [hsq k hk2]
      exact ENat.natCast_ne_top _
    · push Not at hex
      exact lt_top_iff_ne_top.mp ((hnonsq i hi hex).2.trans_lt (ENat.natCast_lt_top M))
  have hxIco := mem_omegaSet_iff.mp hxΩ
  obtain ⟨hα_m, _⟩ := eq_infThetaEval_of_digit_ne_top hm hxIco.1 hxIco.2.1 hfin
  refine ⟨mem_admissiblePrefixFrom_iff.mpr ⟨by simp [w], fun a ha ↦ ?_, fun i hi ↦ ?_⟩,
    mem_cylinder_iff.mpr ⟨hxΩ, fun i hi ↦ ?_⟩⟩
  · rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    exact hα_m i
  · have hi_n : i < n := by simpa [w] using hi
    have hget : w[i] = (digit m (i + 1) x).toNat := by simp [w]
    rw [hget]
    refine ⟨fun k hk2 hk ↦ ?_, fun hns ↦ ?_⟩
    · have hdig := hsq k hk2
      rw [hk] at hdig
      rw [hdig]
      split_ifs <;> simp
    · have hle := (hnonsq (i + 1) (by omega) hns).2
      rwa [← ENat.natCast_toNat (hfin (i + 1) (by omega)), Nat.cast_le] at hle
  · have hi_n : i < n := by simpa [w] using hi
    have hget : w[i] = (digit m (i + 1) x).toNat := by simp [w]
    rw [hget]
    exact (ENat.natCast_toNat (hfin (i + 1) (by omega))).symm

/-- On $E_M(\eta, k_0)$, intersecting with a fundamental interval $J_n(l)$ coincides with
intersecting with the cylinder $I_n(l)$:
$J_n(l) \cap E_M(\eta, k_0) = I_n(l) \cap E_M(\eta, k_0)$ for $m \ge 1$. -/
theorem fundamentalIvlFrom_inter_eq {m M k₀ : ℕ} (hm : 1 ≤ m) {η : ℝ} (l : List ℕ) :
    fundamentalIvlFrom m M η k₀ l ∩ exceptionalMaxGrowthBoundedFrom m M η k₀ =
      cylinder m l ∩ exceptionalMaxGrowthBoundedFrom m M η k₀ := by
  refine Set.Subset.antisymm
    (Set.inter_subset_inter_left _ (fundamentalIvlFrom_subset_cylinder m M η k₀ l)) ?_
  rintro x ⟨hxl, hx⟩
  refine ⟨mem_fundamentalIvlFrom_iff.mpr ?_, hx⟩
  obtain ⟨hw_adm, hxw⟩ := prefix_mem_admissiblePrefixFrom_of_mem hm hx (l.length + 1)
  have hl_eq : (List.range l.length).map (fun i ↦ (digit m (i + 1) x).toNat) = l := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    have hi_len : i < l.length := by simpa using hi1
    have hd := (mem_cylinder_iff.mp hxl).2 i hi_len
    have hfin : digit m (i + 1) x ≠ ⊤ := by
      rw [hd]
      exact ENat.natCast_ne_top _
    rw [← ENat.natCast_toNat hfin, Nat.cast_inj] at hd
    simpa using hd
  have hw_eq : (List.range (l.length + 1)).map (fun i ↦ (digit m (i + 1) x).toNat) =
      l ++ [(digit m (l.length + 1) x).toNat] := by
    rw [List.range_succ, List.map_append, List.map_singleton, hl_eq]
  rw [hw_eq] at hw_adm hxw
  exact ⟨(digit m (l.length + 1) x).toNat, hw_adm, hxw⟩

/-- Representation of $E_M(\eta, k_0)$ as the intersection of admissible cylinder unions for
$m \ge 1$:
$E_M(\eta, k_0) = \bigcap_{n \ge 1} \bigcup_{l \in A_n(\eta, k_0)} I_n(l)$. -/
theorem exceptionalMaxGrowthBoundedFrom_eq_iInter_cylinder {m M k₀ : ℕ} (hm : 1 ≤ m) (η : ℝ) :
    exceptionalMaxGrowthBoundedFrom m M η k₀ =
      ⋂ n : {n : ℕ // 1 ≤ n}, ⋃ l ∈ admissiblePrefixFrom m M η k₀ n.1, cylinder m l := by
  ext x
  simp only [Set.mem_iInter, Set.mem_iUnion]
  constructor
  · intro hx ⟨n, _⟩
    obtain ⟨hw_adm, hxw⟩ := prefix_mem_admissiblePrefixFrom_of_mem hm hx n
    exact ⟨_, hw_adm, hxw⟩
  · intro hx
    obtain ⟨l₁, _, hx₁⟩ := hx ⟨1, le_rfl⟩
    refine mem_exceptionalMaxGrowthBoundedFrom_iff.mpr
      ⟨(mem_cylinder_iff.mp hx₁).1, fun k hk2 ↦ ?_, fun i hi hnonsq ↦ ?_⟩
    · have hk_pos : 1 ≤ k ^ 2 := by nlinarith
      obtain ⟨l, hl, hxl⟩ := hx ⟨k ^ 2, hk_pos⟩
      rcases mem_admissiblePrefixFrom_iff.mp hl with ⟨hlen, _, hdig⟩
      have hidx : k ^ 2 - 1 < l.length := by dsimp only at hlen; omega
      have hadd : k ^ 2 - 1 + 1 = k ^ 2 := by omega
      have hd := (mem_cylinder_iff.mp hxl).2 (k ^ 2 - 1) hidx
      rw [hadd, (hdig (k ^ 2 - 1) hidx).1 k hk2 hadd.symm] at hd
      exact hd
    · obtain ⟨l, hl, hxl⟩ := hx ⟨i, hi⟩
      rcases mem_admissiblePrefixFrom_iff.mp hl with ⟨hlen, hm_l, hdig⟩
      have hidx : i - 1 < l.length := by dsimp only at hlen; omega
      have hadd : i - 1 + 1 = i := by omega
      have hd := (mem_cylinder_iff.mp hxl).2 (i - 1) hidx
      rw [hadd] at hd
      have hns : ∀ k, 2 ≤ k → i - 1 + 1 ≠ k ^ 2 := by
        rw [hadd]
        exact hnonsq
      rw [hd, Nat.cast_le, Nat.cast_le]
      exact ⟨hm_l l[i - 1] (List.getElem_mem hidx), (hdig (i - 1) hidx).2 hns⟩

/-- Representation of $E_M(\eta, k_0)$ as the intersection of admissible fundamental-interval
unions for $m \ge 1$:
$E_M(\eta, k_0) = \bigcap_{n \ge 1} \bigcup_{l \in A_n(\eta, k_0)} J_n(l)$. -/
theorem exceptionalMaxGrowthBoundedFrom_eq_iInter_fundamentalIvlFrom {m M k₀ : ℕ} (hm : 1 ≤ m)
    (η : ℝ) :
    exceptionalMaxGrowthBoundedFrom m M η k₀ =
      ⋂ n : {n : ℕ // 1 ≤ n},
        ⋃ l ∈ admissiblePrefixFrom m M η k₀ n.1, fundamentalIvlFrom m M η k₀ l := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    simp only [Set.mem_iInter, Set.mem_iUnion]
    rintro ⟨n, _⟩
    obtain ⟨hw_adm, hxw⟩ := prefix_mem_admissiblePrefixFrom_of_mem hm hx n
    refine ⟨_, hw_adm, ?_⟩
    have hmem : x ∈ cylinder m ((List.range n).map fun i ↦ (digit m (i + 1) x).toNat) ∩
        exceptionalMaxGrowthBoundedFrom m M η k₀ := ⟨hxw, hx⟩
    rw [← fundamentalIvlFrom_inter_eq hm] at hmem
    exact hmem.1
  · refine Set.Subset.trans ?_ (exceptionalMaxGrowthBoundedFrom_eq_iInter_cylinder hm η).ge
    exact Set.iInter_mono fun _ ↦ Set.biUnion_mono Subset.rfl fun l _ ↦
      fundamentalIvlFrom_subset_cylinder m M η k₀ l

/-- Representation of $E_M(\eta)$ as $\bigcap_{n \ge 1} \bigcup_{l \in A_n} I_n(l)$ for
$m \ge 1$. -/
theorem exceptionalMaxGrowthBounded_eq_iInter_cylinder {m M : ℕ} (hm : 1 ≤ m) (η : ℝ) :
    exceptionalMaxGrowthBounded m M η =
      ⋂ n : {n : ℕ // 1 ≤ n}, ⋃ l ∈ admissiblePrefix m M η n.1, cylinder m l :=
  exceptionalMaxGrowthBoundedFrom_eq_iInter_cylinder hm η

/-- Representation of $E_M(\eta)$ as $\bigcap_{n \ge 1} \bigcup_{l \in A_n} J_n(l)$ for
$m \ge 1$. -/
theorem exceptionalMaxGrowthBounded_eq_iInter_fundamentalIvl {m M : ℕ} (hm : 1 ≤ m) (η : ℝ) :
    exceptionalMaxGrowthBounded m M η =
      ⋂ n : {n : ℕ // 1 ≤ n}, ⋃ l ∈ admissiblePrefix m M η n.1, fundamentalIvl m M η l :=
  exceptionalMaxGrowthBoundedFrom_eq_iInter_fundamentalIvlFrom hm η

/-! ### Gap Between Distinct Admissible Fundamental Intervals -/

/-- **Longest common admissible prefix of distinct points in $E_M(\eta, k_0)$**: for any
$1 \le m$, $M, k_0 \in \mathbb{N}$, $\eta \in \mathbb{R}$, and $x < y$ in
`exceptionalMaxGrowthBoundedFrom m M η k₀`, there exists a maximal common prefix
`l ∈ admissiblePrefixFrom m M η k₀ n` such that `x ∈ cylinder m (l ++ [u])` and
`y ∈ cylinder m (l ++ [v])` with `u ≠ v`. -/
theorem exists_common_prefix_of_mem_exceptionalMaxGrowthBoundedFrom {m M k₀ : ℕ} (hm : 1 ≤ m)
    {η : ℝ} {x y : ℝ}
    (hx : x ∈ exceptionalMaxGrowthBoundedFrom m M η k₀)
    (hy : y ∈ exceptionalMaxGrowthBoundedFrom m M η k₀) (hxy : x < y) :
    ∃ (n : ℕ) (l : List ℕ) (u v : ℕ),
      l ∈ admissiblePrefixFrom m M η k₀ n ∧
      u ≠ v ∧
      x ∈ cylinder m (l ++ [u]) ∧
      y ∈ cylinder m (l ++ [v]) := by
  classical
  rcases mem_exceptionalMaxGrowthBoundedFrom_iff.mp hx with ⟨hxΩ, hsq_x, hnonsq_x⟩
  rcases mem_exceptionalMaxGrowthBoundedFrom_iff.mp hy with ⟨hyΩ, hsq_y, hnonsq_y⟩
  have hfin_x : ∀ i, 1 ≤ i → digit m i x ≠ ⊤ := by
    intro i hi
    by_cases hex : ∃ k, 2 ≤ k ∧ i = k ^ 2
    · rcases hex with ⟨k, hk2, rfl⟩
      rw [hsq_x k hk2]
      exact ENat.natCast_ne_top _
    · push Not at hex
      exact lt_top_iff_ne_top.mp ((hnonsq_x i hi hex).2.trans_lt (ENat.natCast_lt_top M))
  have hfin_y : ∀ i, 1 ≤ i → digit m i y ≠ ⊤ := by
    intro i hi
    by_cases hex : ∃ k, 2 ≤ k ∧ i = k ^ 2
    · rcases hex with ⟨k, hk2, rfl⟩
      rw [hsq_y k hk2]
      exact ENat.natCast_ne_top _
    · push Not at hex
      exact lt_top_iff_ne_top.mp ((hnonsq_y i hi hex).2.trans_lt (ENat.natCast_lt_top M))
  have hxIco := mem_omegaSet_iff.mp hxΩ
  have hyIco := mem_omegaSet_iff.mp hyΩ
  obtain ⟨hα_m, hx_eq⟩ := eq_infThetaEval_of_digit_ne_top hm hxIco.1 hxIco.2.1 hfin_x
  obtain ⟨hβ_m, hy_eq⟩ := eq_infThetaEval_of_digit_ne_top hm hyIco.1 hyIco.2.1 hfin_y
  set α : ℕ → ℕ := fun i ↦ (digit m (i + 1) x).toNat
  set β : ℕ → ℕ := fun i ↦ (digit m (i + 1) y).toNat
  have hex : ∃ i : ℕ, α i ≠ β i := by
    by_contra hall
    push Not at hall
    have hfun : α = β := funext hall
    rw [hx_eq, hy_eq, hfun] at hxy
    exact lt_irrefl _ hxy
  set n : ℕ := Nat.find hex
  have hn_ne : α n ≠ β n := Nat.find_spec hex
  have hn_min : ∀ i < n, α i = β i := fun i hi ↦ not_ne_iff.mp (Nat.find_min hex hi)
  set l : List ℕ := (List.range n).map α
  have hl_mem : l ∈ admissiblePrefixFrom m M η k₀ n := by
    rw [mem_admissiblePrefixFrom_iff]
    refine ⟨by simp [l], fun a ha ↦ ?_, fun i hi ↦ ?_⟩
    · rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
      exact hα_m i
    · have hi_n : i < n := by simpa [l] using hi
      have hget : l[i] = α i := by simp [l]
      rw [hget]
      refine ⟨fun k hk2 hk ↦ ?_, fun hnonsq ↦ ?_⟩
      · have hdig := hsq_x k hk2
        rw [hk] at hdig
        simp only [α, hdig]
        split_ifs <;> simp
      · have hle := (hnonsq_x (i + 1) (by omega) hnonsq).2
        rw [← ENat.natCast_toNat (hfin_x (i + 1) (by omega)), Nat.cast_le] at hle
        exact hle
  have hxu : x ∈ cylinder m (l ++ [α n]) := by
    rw [mem_cylinder_iff]
    refine ⟨hxΩ, fun i hi ↦ ?_⟩
    have hi' : i < n + 1 := by simpa [l] using hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hin | rfl
    · have hget : (l ++ [α n])[i] = α i := by
        rw [List.getElem_append_left (by simp [l, hin])]
        simp [l]
      rw [hget]
      exact (ENat.natCast_toNat (hfin_x (i + 1) (by omega))).symm
    · have hget : (l ++ [α n])[n] = α n := by
        rw [List.getElem_append_right (by simp [l])]
        simp [l]
      rw [hget]
      exact (ENat.natCast_toNat (hfin_x (n + 1) (by omega))).symm
  have hyv : y ∈ cylinder m (l ++ [β n]) := by
    rw [mem_cylinder_iff]
    refine ⟨hyΩ, fun i hi ↦ ?_⟩
    have hi' : i < n + 1 := by simpa [l] using hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hin | rfl
    · have hget : (l ++ [β n])[i] = α i := by
        rw [List.getElem_append_left (by simp [l, hin])]
        simp [l]
      rw [hget, hn_min i hin]
      exact (ENat.natCast_toNat (hfin_y (i + 1) (by omega))).symm
    · have hget : (l ++ [β n])[n] = β n := by
        rw [List.getElem_append_right (by simp [l])]
        simp [l]
      rw [hget]
      exact (ENat.natCast_toNat (hfin_y (n + 1) (by omega))).symm
  exact ⟨n, l, α n, β n, hl_mem, hn_ne, hxu, hyv⟩

private lemma gap_algebra_bound {m M u v : ℕ} (hm : 1 ≤ m) (hM : m ≤ M)
    {l : List ℕ} (hm_l : ∀ a ∈ l, m ≤ a) (huv : u ≠ v) (huM : u ≤ M) (hvM : v ≤ M)
    {Dx Dy : ℝ} (hDx_pos : 0 < Dx) (hDy_pos : 0 < Dy)
    (hDx_ub : Dx ≤ ((u : ℝ) + 1) * theta m) (hDy_ub : Dy ≤ ((v : ℝ) + 1) * theta m)
    (hD_diff : (m : ℝ) / ((M : ℝ) + 1) * theta m ≤ |Dx - Dy|) :
    khintchineConst m M * Metric.diam (cylinder m l) ≤
      |finThetaEvalReal m l Dy⁻¹ - finThetaEvalReal m l Dx⁻¹| := by
  have hθ := theta_pos hm
  have hθ1 := theta_le_one hm
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hmM : (m : ℝ) ≤ M := Nat.cast_le.mpr hM
  have hM_ge1 : (1 : ℝ) ≤ M := by linarith
  have hq := convDen_pos hm hm_l
  have hqp := convDenPrev_nonneg hm hm_l
  have hqp_le := convDenPrev_le_theta_mul_convDen hm hm_l
  have hsub_eq : finThetaEvalReal m l Dy⁻¹ - finThetaEvalReal m l Dx⁻¹ =
      (-1 : ℝ) ^ l.length * (Dx - Dy) /
        ((Dx * convDen m l + convDenPrev m l) * (Dy * convDen m l + convDenPrev m l)) := by
    rw [finThetaEvalReal_sub hm hm_l (inv_nonneg.mpr hDy_pos.le) (inv_nonneg.mpr hDx_pos.le)]
    field_simp [hDx_pos.ne', hDy_pos.ne']
  have hden_x : Dx * convDen m l + convDenPrev m l ≤ ((u : ℝ) + 2) * theta m * convDen m l := by
    have hdx_mul : Dx * convDen m l ≤ ((u : ℝ) + 1) * theta m * convDen m l :=
      mul_le_mul_of_nonneg_right hDx_ub hq.le
    calc
      Dx * convDen m l + convDenPrev m l
        ≤ ((u : ℝ) + 1) * theta m * convDen m l + theta m * convDen m l :=
          add_le_add hdx_mul hqp_le
      _ = ((u : ℝ) + 2) * theta m * convDen m l := by ring
  have hden_y : Dy * convDen m l + convDenPrev m l ≤ ((v : ℝ) + 2) * theta m * convDen m l := by
    have hdy_mul : Dy * convDen m l ≤ ((v : ℝ) + 1) * theta m * convDen m l :=
      mul_le_mul_of_nonneg_right hDy_ub hq.le
    calc
      Dy * convDen m l + convDenPrev m l
        ≤ ((v : ℝ) + 1) * theta m * convDen m l + theta m * convDen m l :=
          add_le_add hdy_mul hqp_le
      _ = ((v : ℝ) + 2) * theta m * convDen m l := by ring
  have huv_prod : ((u : ℝ) + 2) * ((v : ℝ) + 2) ≤ ((M : ℝ) + 1) * ((M : ℝ) + 2) := by
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have hu1 : (u : ℝ) + 2 ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : u + 2 ≤ M + 1)
      have hv2 : (v : ℝ) + 2 ≤ (M : ℝ) + 2 := by exact_mod_cast (by omega : v + 2 ≤ M + 2)
      exact mul_le_mul hu1 hv2 (by positivity) (by positivity)
    · have hu2 : (u : ℝ) + 2 ≤ (M : ℝ) + 2 := by exact_mod_cast (by omega : u + 2 ≤ M + 2)
      have hv1 : (v : ℝ) + 2 ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : v + 2 ≤ M + 1)
      rw [mul_comm ((M : ℝ) + 1) ((M : ℝ) + 2)]
      exact mul_le_mul hu2 hv1 (by positivity) (by positivity)
  have hden_prod : (Dx * convDen m l + convDenPrev m l) * (Dy * convDen m l + convDenPrev m l) ≤
      ((M : ℝ) + 1) * ((M : ℝ) + 2) * theta m ^ 2 * convDen m l ^ 2 := by
    calc
      (Dx * convDen m l + convDenPrev m l) * (Dy * convDen m l + convDenPrev m l)
        ≤ (((u : ℝ) + 2) * theta m * convDen m l) * (((v : ℝ) + 2) * theta m * convDen m l) :=
          mul_le_mul hden_x hden_y (by positivity) (by positivity)
      _ = (((u : ℝ) + 2) * ((v : ℝ) + 2)) * (theta m ^ 2 * convDen m l ^ 2) := by ring
      _ ≤ (((M : ℝ) + 1) * ((M : ℝ) + 2)) * (theta m ^ 2 * convDen m l ^ 2) :=
          mul_le_mul_of_nonneg_right huv_prod (by positivity)
      _ = ((M : ℝ) + 1) * ((M : ℝ) + 2) * theta m ^ 2 * convDen m l ^ 2 := by ring
  have hK_le : khintchineConst m M ≤
      (m : ℝ) ^ 2 / (((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2)) := by
    rw [khintchineConst_def]
    have hsq : (m : ℝ) * theta m ^ 2 = 1 := mul_theta_sq hm
    have hden_k_pos : 0 < theta m * ((M : ℝ) * ((M : ℝ) + 1) + ((M : ℝ) + 1) * theta m + (m : ℝ)) *
        ((M : ℝ) + theta m + 1) := by positivity
    rw [div_le_div_iff₀ hden_k_pos (by positivity)]
    have hpoly : theta m * ((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2) ≤
        ((M : ℝ) * ((M : ℝ) + 1) + ((M : ℝ) + 1) * theta m + (m : ℝ)) *
          ((M : ℝ) + theta m + 1) := by
      have h1 : ((M : ℝ) + 1) * ((M : ℝ) + theta m) ≤
          (M : ℝ) * ((M : ℝ) + 1) + ((M : ℝ) + 1) * theta m + (m : ℝ) := by
        nlinarith [hm_ge1]
      have h2 : theta m * ((M : ℝ) + 1) * ((M : ℝ) + 2) ≤
          ((M : ℝ) + theta m) * ((M : ℝ) + theta m + 1) := by
        have hdiff : ((M : ℝ) + theta m) * ((M : ℝ) + theta m + 1) -
            theta m * ((M : ℝ) + 1) * ((M : ℝ) + 2) =
            (1 - theta m) * ((M : ℝ) ^ 2 + (M : ℝ) - theta m) := by ring
        have hnonneg : 0 ≤ (1 - theta m) * ((M : ℝ) ^ 2 + (M : ℝ) - theta m) := by
          have h1θ : 0 ≤ 1 - theta m := sub_nonneg.mpr hθ1
          have hM2 : theta m ≤ (M : ℝ) ^ 2 + (M : ℝ) := by nlinarith [hM_ge1, hθ1]
          exact mul_nonneg h1θ (sub_nonneg.mpr hM2)
        linarith
      calc
        theta m * ((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2)
          = ((M : ℝ) + 1) * (theta m * ((M : ℝ) + 1) * ((M : ℝ) + 2)) := by ring
        _ ≤ ((M : ℝ) + 1) * (((M : ℝ) + theta m) * ((M : ℝ) + theta m + 1)) := by gcongr
        _ = (((M : ℝ) + 1) * ((M : ℝ) + theta m)) * ((M : ℝ) + theta m + 1) := by ring
        _ ≤ ((M : ℝ) * ((M : ℝ) + 1) + ((M : ℝ) + 1) * theta m + (m : ℝ)) *
              ((M : ℝ) + theta m + 1) := by gcongr
    calc
      (m : ℝ) * (((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2))
        = (m : ℝ) * ((m : ℝ) * theta m ^ 2) * (((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2)) := by
            rw [hsq, mul_one]
      _ = (m : ℝ) ^ 2 * theta m * (theta m * ((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2)) := by ring
      _ ≤ (m : ℝ) ^ 2 * theta m *
            (((M : ℝ) * ((M : ℝ) + 1) + ((M : ℝ) + 1) * theta m + (m : ℝ)) *
              ((M : ℝ) + theta m + 1)) := by gcongr
      _ = (m : ℝ) ^ 2 * (theta m * ((M : ℝ) * ((M : ℝ) + 1) + ((M : ℝ) + 1) * theta m + (m : ℝ)) *
            ((M : ℝ) + theta m + 1)) := by ring
  have hdiam_ub := (diam_cylinder_bounds hm hm_l).2
  have hsq : (m : ℝ) * theta m ^ 2 = 1 := mul_theta_sq hm
  rw [hsub_eq, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hden_pos_act :
      0 < (Dx * convDen m l + convDenPrev m l) * (Dy * convDen m l + convDenPrev m l) := by
    positivity
  rw [abs_of_pos hden_pos_act]
  have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
  have hM2 : (M : ℝ) + 2 ≠ 0 := by positivity
  calc
    khintchineConst m M * Metric.diam (cylinder m l)
      ≤ ((m : ℝ) ^ 2 / (((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2))) * (theta m / convDen m l ^ 2) := by
          exact mul_le_mul hK_le hdiam_ub Metric.diam_nonneg (by positivity)
    _ = ((m : ℝ) * ((m : ℝ) * theta m ^ 2) * theta m) /
          (((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2) * theta m ^ 2 * convDen m l ^ 2) := by
          rw [hsq, mul_one]
          field_simp [hθ.ne', hq.ne', hM1, hM2]
          exact hsq
    _ = ((m : ℝ) / ((M : ℝ) + 1) * theta m) /
          (((M : ℝ) + 1) * ((M : ℝ) + 2) * theta m ^ 2 * convDen m l ^ 2) := by
          field_simp [hθ.ne', hq.ne', hM1, hM2]
          exact hsq
    _ ≤ |Dx - Dy| /
          ((Dx * convDen m l + convDenPrev m l) * (Dy * convDen m l + convDenPrev m l)) :=
        div_le_div₀ (by positivity) hD_diff hden_pos_act hden_prod

/-- **Gap between distinct fundamental intervals**: for any $1 \le m \le M$,
$k_0 \in \mathbb{N}$, $\eta \in \mathbb{R}$, and $x < y$ in
`exceptionalMaxGrowthBoundedFrom m M η k₀` with common prefix
`l ∈ admissiblePrefixFrom m M η k₀ n` (`x ∈ cylinder m (l ++ [u])`,
`y ∈ cylinder m (l ++ [v])`, `u ≠ v`),
$$y - x \ge \mathcal{K}(\theta, M) \cdot |I_n(l)|.$$ -/
theorem gap_le_mul_diam_of_admissible {m M k₀ : ℕ} (hm : 1 ≤ m) (hM : m ≤ M)
    {η : ℝ} {x y : ℝ}
    (hx : x ∈ exceptionalMaxGrowthBoundedFrom m M η k₀)
    (hy : y ∈ exceptionalMaxGrowthBoundedFrom m M η k₀) (hxy : x < y)
    {n : ℕ} {l : List ℕ} (hl : l ∈ admissiblePrefixFrom m M η k₀ n)
    {u v : ℕ} (huv : u ≠ v) (hxu : x ∈ cylinder m (l ++ [u])) (hyv : y ∈ cylinder m (l ++ [v])) :
    khintchineConst m M * Metric.diam (cylinder m l) ≤ y - x := by
  rcases mem_exceptionalMaxGrowthBoundedFrom_iff.mp hx with ⟨hxΩ, hsq_x, hnonsq_x⟩
  rcases mem_exceptionalMaxGrowthBoundedFrom_iff.mp hy with ⟨hyΩ, hsq_y, hnonsq_y⟩
  rcases mem_admissiblePrefixFrom_iff.mp hl with ⟨hlen, hm_l, _⟩
  have hfin_x : ∀ i, 1 ≤ i → digit m i x ≠ ⊤ := by
    intro i hi
    by_cases hex : ∃ k, 2 ≤ k ∧ i = k ^ 2
    · rcases hex with ⟨k, hk2, rfl⟩
      rw [hsq_x k hk2]
      exact ENat.natCast_ne_top _
    · push Not at hex
      exact lt_top_iff_ne_top.mp ((hnonsq_x i hi hex).2.trans_lt (ENat.natCast_lt_top M))
  have hfin_y : ∀ i, 1 ≤ i → digit m i y ≠ ⊤ := by
    intro i hi
    by_cases hex : ∃ k, 2 ≤ k ∧ i = k ^ 2
    · rcases hex with ⟨k, hk2, rfl⟩
      rw [hsq_y k hk2]
      exact ENat.natCast_ne_top _
    · push Not at hex
      exact lt_top_iff_ne_top.mp ((hnonsq_y i hi hex).2.trans_lt (ENat.natCast_lt_top M))
  have hxIco := mem_omegaSet_iff.mp hxΩ
  have hyIco := mem_omegaSet_iff.mp hyΩ
  obtain ⟨hα_m, hx_eq⟩ := eq_infThetaEval_of_digit_ne_top hm hxIco.1 hxIco.2.1 hfin_x
  obtain ⟨hβ_m, hy_eq⟩ := eq_infThetaEval_of_digit_ne_top hm hyIco.1 hyIco.2.1 hfin_y
  set α : ℕ → ℕ := fun i ↦ (digit m (i + 1) x).toNat
  set β : ℕ → ℕ := fun i ↦ (digit m (i + 1) y).toNat
  have hpref_α : (List.range n).map α = l := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
    have hi_n : i < n := by simpa using hi1
    have hi_len : i < (l ++ [u]).length := by simp [hlen, Nat.lt_succ_of_lt hi_n]
    have hd := (mem_cylinder_iff.mp hxu).2 i hi_len
    have hget : (l ++ [u])[i] = l[i] := List.getElem_append_left (by omega)
    rw [hget, ← ENat.natCast_toNat (hfin_x (i + 1) (by omega)), Nat.cast_inj] at hd
    simpa [α] using hd
  have hpref_β : (List.range n).map β = l := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
    have hi_n : i < n := by simpa using hi1
    have hi_len : i < (l ++ [v]).length := by simp [hlen, Nat.lt_succ_of_lt hi_n]
    have hd := (mem_cylinder_iff.mp hyv).2 i hi_len
    have hget : (l ++ [v])[i] = l[i] := List.getElem_append_left (by omega)
    rw [hget, ← ENat.natCast_toNat (hfin_y (i + 1) (by omega)), Nat.cast_inj] at hd
    simpa [β] using hd
  have hαn : α n = u := by
    have hn_len : n < (l ++ [u]).length := by simp [hlen]
    have hd := (mem_cylinder_iff.mp hxu).2 n hn_len
    have hget : (l ++ [u])[n] = u := by
      rw [List.getElem_append_right (by omega)]
      simp [hlen]
    rw [hget, ← ENat.natCast_toNat (hfin_x (n + 1) (by omega)), Nat.cast_inj] at hd
    exact hd
  have hβn : β n = v := by
    have hn_len : n < (l ++ [v]).length := by simp [hlen]
    have hd := (mem_cylinder_iff.mp hyv).2 n hn_len
    have hget : (l ++ [v])[n] = v := by
      rw [List.getElem_append_right (by omega)]
      simp [hlen]
    rw [hget, ← ENat.natCast_toNat (hfin_y (n + 1) (by omega)), Nat.cast_inj] at hd
    exact hd
  have hn1_nonsq : ∀ k, 2 ≤ k → n + 1 ≠ k ^ 2 := by
    intro k hk2 heq
    have hdx := hsq_x k hk2
    have hdy := hsq_y k hk2
    rw [← heq] at hdx hdy
    have h1 : (u : ℕ∞) = (v : ℕ∞) := by
      rw [← hαn, ← hβn]
      dsimp only [α, β]
      rw [← ENat.natCast_toNat (hfin_x (n + 1) (by omega)),
        ← ENat.natCast_toNat (hfin_y (n + 1) (by omega)), hdx, hdy]
    exact huv (Nat.cast_inj.mp h1)
  have hu_bounds : m ≤ u ∧ u ≤ M := by
    have hle := (hnonsq_x (n + 1) (by omega) hn1_nonsq).2
    rw [← ENat.natCast_toNat (hfin_x (n + 1) (by omega)), Nat.cast_le] at hle
    exact ⟨hαn ▸ hα_m n, hαn ▸ hle⟩
  have hv_bounds : m ≤ v ∧ v ≤ M := by
    have hle := (hnonsq_y (n + 1) (by omega) hn1_nonsq).2
    rw [← ENat.natCast_toNat (hfin_y (n + 1) (by omega)), Nat.cast_le] at hle
    exact ⟨hβn ▸ hβ_m n, hβn ▸ hle⟩
  set tx : ℝ := infThetaEval m fun i ↦ α (n + 2 + i)
  set ty : ℝ := infThetaEval m fun i ↦ β (n + 2 + i)
  have htx_mem : tx ∈ Set.Ioo 0 (theta m) := infThetaEval_mem_Ioo hm fun i ↦ hα_m (n + 2 + i)
  have hty_mem : ty ∈ Set.Ioo 0 (theta m) := infThetaEval_mem_Ioo hm fun i ↦ hβ_m (n + 2 + i)
  have hθ := theta_pos hm
  have hm_pos_R : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set rx : ℝ := ((α (n + 1) : ℝ) * theta m + tx)⁻¹
  set ry : ℝ := ((β (n + 1) : ℝ) * theta m + ty)⁻¹
  set Dx : ℝ := (u : ℝ) * theta m + rx
  set Dy : ℝ := (v : ℝ) * theta m + ry
  have ha1_pos : (0 : ℝ) < (α (n + 1) : ℝ) * theta m :=
    mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hm (hα_m (n + 1)))) hθ
  have hb1_pos : (0 : ℝ) < (β (n + 1) : ℝ) * theta m :=
    mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hm (hβ_m (n + 1)))) hθ
  have hrx_pos : 0 < rx := inv_pos.mpr (add_pos ha1_pos htx_mem.1)
  have hry_pos : 0 < ry := inv_pos.mpr (add_pos hb1_pos hty_mem.1)
  have hrx_le : rx ≤ theta m := by
    have ha1 : (m : ℝ) ≤ α (n + 1) := Nat.cast_le.mpr (hα_m (n + 1))
    have hm_pos : (0 : ℝ) < (m : ℝ) * theta m := mul_pos hm_pos_R hθ
    calc
      rx = ((α (n + 1) : ℝ) * theta m + tx)⁻¹ := rfl
      _ ≤ ((m : ℝ) * theta m)⁻¹ := inv_anti₀ hm_pos (by nlinarith [htx_mem.1])
      _ = theta m := inv_mul_theta_eq_theta hm
  have hry_le : ry ≤ theta m := by
    have hb1 : (m : ℝ) ≤ β (n + 1) := Nat.cast_le.mpr (hβ_m (n + 1))
    have hm_pos : (0 : ℝ) < (m : ℝ) * theta m := mul_pos hm_pos_R hθ
    calc
      ry = ((β (n + 1) : ℝ) * theta m + ty)⁻¹ := rfl
      _ ≤ ((m : ℝ) * theta m)⁻¹ := inv_anti₀ hm_pos (by nlinarith [hty_mem.1])
      _ = theta m := inv_mul_theta_eq_theta hm
  have hr_diff : |rx - ry| ≤ theta m - (m : ℝ) / ((M : ℝ) + 1) * theta m := by
    have hm_inv_eq : (m : ℝ) / ((M : ℝ) + 1) * theta m = (((M : ℝ) + 1) * theta m)⁻¹ := by
      have hsq : (m : ℝ) * theta m ^ 2 = 1 := mul_theta_sq hm
      have hM1 : (M : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hθ.ne', hM1]
      exact hsq
    rw [hm_inv_eq]
    by_cases hex2 : ∃ k, 2 ≤ k ∧ n + 2 = k ^ 2
    · rcases hex2 with ⟨k, hk2, hk⟩
      have hdx := hsq_x k hk2
      have hdy := hsq_y k hk2
      rw [← hk] at hdx hdy
      have hab_eq : α (n + 1) = β (n + 1) := by
        have h1 : (α (n + 1) : ℕ∞) = (β (n + 1) : ℕ∞) := by
          dsimp only [α, β]
          rw [← ENat.natCast_toNat (hfin_x (n + 2) (by omega)),
            ← ENat.natCast_toNat (hfin_y (n + 2) (by omega)), hdx, hdy]
        exact Nat.cast_inj.mp h1
      set d : ℕ := α (n + 1)
      have hd_m : m ≤ d := hα_m (n + 1)
      have hd_pos_N : 0 < d := lt_of_lt_of_le hm hd_m
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hd_pos : (0 : ℝ) < (d : ℝ) * theta m := mul_pos (Nat.cast_pos.mpr hd_pos_N) hθ
      have hd1_pos : 0 < ((d : ℝ) + 1) * theta m := mul_pos (by positivity) hθ
      have hdenx_pos : 0 < (d : ℝ) * theta m + tx := add_pos hd_pos htx_mem.1
      have hdeny_pos : 0 < (d : ℝ) * theta m + ty := add_pos hd_pos hty_mem.1
      have hlo_x : (((d : ℝ) + 1) * theta m)⁻¹ < rx := by
        dsimp only [rx, d]
        rw [inv_lt_inv₀ hd1_pos hdenx_pos]
        nlinarith [htx_mem.2]
      have hhi_x : rx < ((d : ℝ) * theta m)⁻¹ := by
        dsimp only [rx, d]
        rw [inv_lt_inv₀ hdenx_pos hd_pos]
        nlinarith [htx_mem.1]
      have hlo_y : (((d : ℝ) + 1) * theta m)⁻¹ < ry := by
        dsimp only [ry]
        rw [← hab_eq, inv_lt_inv₀ hd1_pos hdeny_pos]
        nlinarith [hty_mem.2]
      have hhi_y : ry < ((d : ℝ) * theta m)⁻¹ := by
        dsimp only [ry]
        rw [← hab_eq, inv_lt_inv₀ hdeny_pos hd_pos]
        nlinarith [hty_mem.1]
      have h1 : |rx - ry| ≤ ((d : ℝ) * theta m)⁻¹ - (((d : ℝ) + 1) * theta m)⁻¹ := by
        rw [abs_le]
        constructor <;> linarith
      have h2 : ((d : ℝ) * theta m)⁻¹ - (((d : ℝ) + 1) * theta m)⁻¹ ≤
          theta m - (((M : ℝ) + 1) * theta m)⁻¹ := by
        have hd_cast : (m : ℝ) ≤ d := Nat.cast_le.mpr hd_m
        have hm_pos : (0 : ℝ) < (m : ℝ) * theta m := mul_pos hm_pos_R hθ
        have hm1_pos : (0 : ℝ) < ((m : ℝ) + 1) * theta m := mul_pos (by positivity) hθ
        have hM1_pos : (0 : ℝ) < ((M : ℝ) + 1) * theta m := mul_pos (by positivity) hθ
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos_N.ne'
        have hstep1 : ((d : ℝ) * theta m)⁻¹ - (((d : ℝ) + 1) * theta m)⁻¹ =
            (((d : ℝ) * ((d : ℝ) + 1)) * theta m)⁻¹ := by
          field_simp [hθ.ne', hd_ne]
          ring
        have hstep2 : (((d : ℝ) * ((d : ℝ) + 1)) * theta m)⁻¹ ≤
            (((m : ℝ) * ((m : ℝ) + 1)) * theta m)⁻¹ := by
          refine inv_anti₀ (mul_pos (mul_pos hm_pos_R (by positivity)) hθ) ?_
          gcongr
        have hstep3 : (((m : ℝ) * ((m : ℝ) + 1)) * theta m)⁻¹ =
            theta m - (((m : ℝ) + 1) * theta m)⁻¹ := by
          have hsq : (m : ℝ) * theta m ^ 2 = 1 := mul_theta_sq hm
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hθ.ne', hm1]
          linear_combination -((m : ℝ) + 1) * hsq
        have hstep4 : theta m - (((m : ℝ) + 1) * theta m)⁻¹ ≤
            theta m - (((M : ℝ) + 1) * theta m)⁻¹ := by
          have : (((M : ℝ) + 1) * theta m)⁻¹ ≤ (((m : ℝ) + 1) * theta m)⁻¹ := by
            refine inv_anti₀ hm1_pos ?_
            gcongr
          linarith
        linarith
      exact h1.trans h2
    · push Not at hex2
      have ha1_le : α (n + 1) ≤ M := by
        have hle := (hnonsq_x (n + 2) (by omega) hex2).2
        rw [← ENat.natCast_toNat (hfin_x (n + 2) (by omega)), Nat.cast_le] at hle
        exact hle
      have hb1_le : β (n + 1) ≤ M := by
        have hle := (hnonsq_y (n + 2) (by omega) hex2).2
        rw [← ENat.natCast_toNat (hfin_y (n + 2) (by omega)), Nat.cast_le] at hle
        exact hle
      have hdenx_pos : 0 < (α (n + 1) : ℝ) * theta m + tx := add_pos ha1_pos htx_mem.1
      have hdeny_pos : 0 < (β (n + 1) : ℝ) * theta m + ty := add_pos hb1_pos hty_mem.1
      have hlo_x : (((M : ℝ) + 1) * theta m)⁻¹ ≤ rx := by
        refine inv_anti₀ hdenx_pos ?_
        have : (α (n + 1) : ℝ) ≤ M := Nat.cast_le.mpr ha1_le
        nlinarith [htx_mem.2]
      have hlo_y : (((M : ℝ) + 1) * theta m)⁻¹ ≤ ry := by
        refine inv_anti₀ hdeny_pos ?_
        have : (β (n + 1) : ℝ) ≤ M := Nat.cast_le.mpr hb1_le
        nlinarith [hty_mem.2]
      rw [abs_le]
      constructor <;> linarith
  have hD_diff : (m : ℝ) / ((M : ℝ) + 1) * theta m ≤ |Dx - Dy| := by
    have huv_int : ((u : ℤ) - (v : ℤ)) ≠ 0 := by omega
    have huv_abs : (1 : ℝ) ≤ |(u : ℝ) - (v : ℝ)| := by exact_mod_cast Int.one_le_abs huv_int
    have huv_θ : theta m ≤ |((u : ℝ) - (v : ℝ)) * theta m| := by
      rw [abs_mul, abs_of_pos hθ]
      exact le_mul_of_one_le_left hθ.le huv_abs
    have htri : |((u : ℝ) - (v : ℝ)) * theta m| - |rx - ry| ≤
        |((u : ℝ) - (v : ℝ)) * theta m + (rx - ry)| :=
      abs_sub_abs_le_abs_add _ _
    have heq : Dx - Dy = ((u : ℝ) - (v : ℝ)) * theta m + (rx - ry) := by
      dsimp only [Dx, Dy]
      ring
    rw [heq]
    linarith
  have hx_split : x = finThetaEvalReal m l Dx⁻¹ := by
    have hsplit_n := infThetaEval_eq_finThetaEvalReal hm hα_m n
    have hsplit_2 := infThetaEval_eq_finThetaEvalReal hm (fun i ↦ hα_m (n + i)) 2
    have hr2 : (List.range 2).map (fun i ↦ α (n + i)) = [α n, α (n + 1)] := by
      simp [List.range_succ]
    rw [hr2, finThetaEvalReal_cons, finThetaEvalReal_cons, finThetaEvalReal_nil] at hsplit_2
    have hshift : (fun i ↦ α (n + (2 + i))) = fun i ↦ α (n + 2 + i) := by
      ext i
      ring_nf
    rw [hshift, hαn] at hsplit_2
    rw [hx_eq, hsplit_n, hpref_α, hsplit_2]
  have hy_split : y = finThetaEvalReal m l Dy⁻¹ := by
    have hsplit_n := infThetaEval_eq_finThetaEvalReal hm hβ_m n
    have hsplit_2 := infThetaEval_eq_finThetaEvalReal hm (fun i ↦ hβ_m (n + i)) 2
    have hr2 : (List.range 2).map (fun i ↦ β (n + i)) = [β n, β (n + 1)] := by
      simp [List.range_succ]
    rw [hr2, finThetaEvalReal_cons, finThetaEvalReal_cons, finThetaEvalReal_nil] at hsplit_2
    have hshift : (fun i ↦ β (n + (2 + i))) = fun i ↦ β (n + 2 + i) := by
      ext i
      ring_nf
    rw [hshift, hβn] at hsplit_2
    rw [hy_eq, hsplit_n, hpref_β, hsplit_2]
  have hu_pos_R : (0 : ℝ) < (u : ℝ) * theta m :=
    mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hm hu_bounds.1)) hθ
  have hv_pos_R : (0 : ℝ) < (v : ℝ) * theta m :=
    mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le hm hv_bounds.1)) hθ
  have hDx_pos : 0 < Dx := add_pos hu_pos_R hrx_pos
  have hDy_pos : 0 < Dy := add_pos hv_pos_R hry_pos
  have hDx_ub : Dx ≤ ((u : ℝ) + 1) * theta m := by
    dsimp only [Dx]
    linarith
  have hDy_ub : Dy ≤ ((v : ℝ) + 1) * theta m := by
    dsimp only [Dy]
    linarith
  rw [(abs_of_pos (sub_pos.mpr hxy)).symm, hy_split, hx_split]
  exact gap_algebra_bound hm hM hm_l huv hu_bounds.2 hv_bounds.2 hDx_pos hDy_pos hDx_ub hDy_ub
    hD_diff

/-! ### Section 5 Counterexamples -/

/-- Counterexample showing that for small $\eta > 0$ (e.g. $m = 2$, $M = 6 > 2m + 1$,
$\eta = 1/10$), $\beta_2(1/10) = 1 < 2 = m$, so the unshifted set $E_6(1/10)$
(`exceptionalMaxGrowthBounded`) is empty and has Hausdorff dimension
$0 < 1 - \frac{2(2+1)}{(6+1)\log(2+1)}$. -/
theorem counterexample_exceptionalMaxGrowthBounded_empty :
    betaSeq (1 / 10) 2 < 2 ∧
      exceptionalMaxGrowthBounded 2 6 (1 / 10) = ∅ ∧
      dimH (exceptionalMaxGrowthBounded 2 6 (1 / 10)) = 0 ∧
      dimH (exceptionalMaxGrowthBounded 2 6 (1 / 10)) <
        ENNReal.ofReal (1 - 2 * ((2 : ℝ) + 1) / ((6 : ℝ) + 1) / Real.log ((2 : ℝ) + 1)) := by
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog4_gt : (69 / 50 : ℝ) < Real.log ((2 : ℝ) ^ 2) := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hll4_gt : (1 / 4 : ℝ) < Real.log (Real.log ((2 : ℝ) ^ 2)) := by
    have h1 : 1 - (69 / 50 : ℝ)⁻¹ ≤ Real.log (69 / 50 : ℝ) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    have h2 : Real.log (69 / 50 : ℝ) < Real.log (Real.log ((2 : ℝ) ^ 2)) :=
      Real.log_lt_log (by norm_num) hlog4_gt
    have hinv : (69 / 50 : ℝ)⁻¹ < 3 / 4 := by
      rw [inv_lt_comm₀ (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hll4_pos : 0 < Real.log (Real.log ((2 : ℝ) ^ 2)) := lt_trans (by norm_num) hll4_gt
  have hdiv_lt : (1 / 10 : ℝ) * (2 : ℝ) ^ 2 / Real.log (Real.log ((2 : ℝ) ^ 2)) < 2 := by
    have hnum : (1 / 10 : ℝ) * (2 : ℝ) ^ 2 = 2 / 5 := by norm_num
    have h2 : (2 / 5 : ℝ) < 2 * (1 / 4 : ℝ) := by norm_num
    have hmul : 2 * (1 / 4 : ℝ) < 2 * Real.log (Real.log ((2 : ℝ) ^ 2)) := by linarith
    rw [hnum, div_lt_iff₀ hll4_pos]
    exact h2.trans hmul
  have hbeta_lt : betaSeq (1 / 10) 2 < 2 := by
    rw [betaSeq_def]
    exact Nat.floor_lt' (by norm_num) |>.mpr hdiv_lt
  have hempty : exceptionalMaxGrowthBounded 2 6 (1 / 10) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rcases mem_exceptionalMaxGrowthBoundedFrom_iff.mp hx with ⟨hxΩ, hsq, _⟩
    have h4 := hsq 2 le_rfl
    simp only [le_refl, ↓reduceIte] at h4
    have hxIco := mem_omegaSet_iff.mp hxΩ
    have h3_Ico := gaussMap_iterate_mem_Ico (by norm_num) hxIco.1 hxIco.2.1 3
    have h3_ne0 : (gaussMap 2)^[3] x ≠ 0 := by
      intro hz
      have htop : digit 2 (2 ^ 2) x = ⊤ := by
        rw [show (2 ^ 2 : ℕ) = 3 + 1 from rfl, digit_add_one, hz, digitOne_zero]
      rw [htop] at h4
      exact ENat.top_ne_natCast _ h4
    have hle := le_digitOne_of_mem_Ioc (by norm_num)
      (lt_of_le_of_ne h3_Ico.1 h3_ne0.symm) h3_Ico.2.le
    rw [← digit_add_one, show (3 + 1 : ℕ) = 2 ^ 2 from rfl, h4, Nat.cast_le] at hle
    omega
  have hdim0 : dimH (exceptionalMaxGrowthBounded 2 6 (1 / 10)) = 0 := by
    rw [hempty, dimH_empty]
  have hlb_pos : 0 < 1 - 2 * ((2 : ℝ) + 1) / ((6 : ℝ) + 1) / Real.log ((2 : ℝ) + 1) := by
    have hlog3_gt : (1.0986122885 : ℝ) < Real.log ((2 : ℝ) + 1) := by
      norm_num
      linarith [(abs_sub_le_iff.mp Real.log_three_near_10).2]
    have hlog3_pos : 0 < Real.log ((2 : ℝ) + 1) := lt_trans (by norm_num) hlog3_gt
    have hdiv : 2 * ((2 : ℝ) + 1) / ((6 : ℝ) + 1) / Real.log ((2 : ℝ) + 1) < 1 := by
      rw [div_lt_one hlog3_pos]
      linarith
    linarith
  exact ⟨hbeta_lt, hempty, hdim0, by rw [hdim0]; exact ENNReal.ofReal_pos.mpr hlb_pos⟩

/-- Counterexample showing that $\{\beta_k(\eta)\}_{k \ge 2}$ is not monotone increasing at small
indices: for $\eta = 1/2$, $\beta_2(1/2) \ge 6 > 5 \ge \beta_3(1/2)$. -/
theorem counterexample_betaSeq_not_monotone :
    6 ≤ betaSeq (1 / 2) 2 ∧
      betaSeq (1 / 2) 3 ≤ 5 ∧
      betaSeq (1 / 2) 3 < betaSeq (1 / 2) 2 := by
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog3_near := Real.log_three_near_10
  have hlog3_gt : (1.0986122885 : ℝ) < Real.log 3 := by
    linarith [(abs_sub_le_iff.mp hlog3_near).2]
  have hlog3_lt : Real.log 3 < (1.0986122888 : ℝ) := by
    linarith [(abs_sub_le_iff.mp hlog3_near).1]
  have hlog4_lt : Real.log ((2 : ℝ) ^ 2) < (1.3862943616 : ℝ) := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hlog4_gt : (1 : ℝ) < Real.log ((2 : ℝ) ^ 2) := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hll4_lt : Real.log (Real.log ((2 : ℝ) ^ 2)) < (1 / 3 : ℝ) := by
    have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [show (4 / 3 : ℝ) = 2 ^ 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
        Real.log_pow]
      push_cast
      ring
    have hdiv_pos : 0 < Real.log ((2 : ℝ) ^ 2) / (4 / 3 : ℝ) := by positivity
    have h1 : Real.log (Real.log ((2 : ℝ) ^ 2)) =
        Real.log (4 / 3 : ℝ) + Real.log (Real.log ((2 : ℝ) ^ 2) / (4 / 3 : ℝ)) := by
      rw [← Real.log_mul (by norm_num) hdiv_pos.ne']
      congr 1
      ring
    have h2 : Real.log (Real.log ((2 : ℝ) ^ 2) / (4 / 3 : ℝ)) ≤
        Real.log ((2 : ℝ) ^ 2) / (4 / 3 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hdiv_pos
    linarith
  have hll4_pos : 0 < Real.log (Real.log ((2 : ℝ) ^ 2)) := Real.log_pos hlog4_gt
  have h6_le : (6 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ 2 / Real.log (Real.log ((2 : ℝ) ^ 2)) := by
    rw [le_div_iff₀ hll4_pos]
    linarith
  have hbeta2 : 6 ≤ betaSeq (1 / 2) 2 := by
    rw [betaSeq_def]
    exact Nat.le_floor h6_le
  have hlog9_gt : (218 / 100 : ℝ) < Real.log ((3 : ℝ) ^ 2) := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hll9_gt : (3 / 4 : ℝ) < Real.log (Real.log ((3 : ℝ) ^ 2)) := by
    have hdiv_pos : 0 < Real.log ((3 : ℝ) ^ 2) / 2 := by positivity
    have h1 : Real.log (Real.log ((3 : ℝ) ^ 2)) =
        Real.log 2 + Real.log (Real.log ((3 : ℝ) ^ 2) / 2) := by
      rw [← Real.log_mul (by norm_num) hdiv_pos.ne']
      congr 1
      ring
    have h2 : 1 - (Real.log ((3 : ℝ) ^ 2) / 2)⁻¹ ≤ Real.log (Real.log ((3 : ℝ) ^ 2) / 2) :=
      Real.one_sub_inv_le_log_of_pos hdiv_pos
    have hinv_lt : (Real.log ((3 : ℝ) ^ 2) / 2)⁻¹ < (109 / 100 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) (by linarith)
    have hnum_inv : (109 / 100 : ℝ)⁻¹ < 92 / 100 := by
      rw [inv_lt_comm₀ (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hll9_pos : 0 < Real.log (Real.log ((3 : ℝ) ^ 2)) := lt_trans (by norm_num) hll9_gt
  have hdiv3_lt : (1 / 2 : ℝ) * (3 : ℝ) ^ 2 / Real.log (Real.log ((3 : ℝ) ^ 2)) < 6 := by
    have hnum : (1 / 2 : ℝ) * (3 : ℝ) ^ 2 = 9 / 2 := by norm_num
    have h2 : (9 / 2 : ℝ) ≤ 6 * (3 / 4 : ℝ) := by norm_num
    have hmul : 6 * (3 / 4 : ℝ) < 6 * Real.log (Real.log ((3 : ℝ) ^ 2)) := by linarith
    rw [hnum, div_lt_iff₀ hll9_pos]
    exact h2.trans_lt hmul
  have hbeta3 : betaSeq (1 / 2) 3 ≤ 5 := by
    rw [betaSeq_def]
    exact Nat.lt_succ_iff.mp ((Nat.floor_lt' (by norm_num)).mpr hdiv3_lt)
  exact ⟨hbeta2, hbeta3, by omega⟩

end Papers.arxiv_2309_12662
