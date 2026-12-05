module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Elif Tan,
   "Generalized Pell graphs", arXiv:2307.13317 (v2), https://arxiv.org/abs/2307.13317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13317.GraphDefs
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Degree Distribution of Generalized Pell Graphs

This module formalizes the vertex degree formula (Proposition 5.4, `prop:degrees`,
`main.tex:961-964`), the maximum and minimum degrees (Corollary 5.5, `cor:deltas`,
`main.tex:973-976`), and the count of vertices of degree $\Delta(\Pi_{n,k}) - 1$ (Corollary 5.6,
`cor:Delta-1`, `main.tex:983-986`, including a counterexample to the literal source formula with
swapped base and exponent and a proof of the repaired formula) for generalized Pell graphs
$\Pi_{n,k}$ from `arXiv:2307.13317v2`, using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

private theorem consLetter_eq_iff {n k : ℕ} {a b : Fin k} {u v : KPellString n k} :
    consLetter a u = consLetter b v ↔ a = b ∧ u = v :=
  ⟨fun h => Prod.mk.inj (@consLetter_injective n k (a, u) (b, v) h),
   by rintro ⟨rfl, rfl⟩; rfl⟩

/-! ### 1. Letter and Run Counting Recurrences -/

private theorem countLetter_consLetter {n k : ℕ} (a : Fin k) (u : KPellString n k)
    (c : Fin (k + 1)) :
    countLetter (consLetter a u).1 c =
      (if (⟨a.val, by omega⟩ : Fin (k + 1)) = c then 1 else 0) + countLetter u.1 c := by
  simp only [countLetter_def]
  have hsum : (Finset.univ.filter fun i : Fin (n + 1) => (consLetter a u).1 i = c).card =
      ∑ i : Fin (n + 1), if (consLetter a u).1 i = c then 1 else 0 := by
    simp [Finset.sum_boole]
  rw [hsum, Fin.sum_univ_succ]
  simp only [consLetter_val_zero, consLetter_val_succ]
  congr 1
  simp [Finset.sum_boole]

private theorem countLetter_consKK {n k : ℕ} (u : KPellString n k) (c : Fin (k + 1)) :
    countLetter (consKK u).1 c =
      (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = c then 2 else 0) + countLetter u.1 c := by
  simp only [countLetter_def]
  have hsum : (Finset.univ.filter fun i : Fin (n + 2) => (consKK u).1 i = c).card =
      ∑ i : Fin (n + 2), if (consKK u).1 i = c then 1 else 0 := by
    simp [Finset.sum_boole]
  rw [hsum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [consKK_val_zero, Fin.succ_zero_eq_one, consKK_val_one, consKK_val_succ_succ]
  have htail : (∑ i : Fin n, if u.1 i = c then 1 else 0) =
      (Finset.univ.filter fun i : Fin n => u.1 i = c).card := by
    simp [Finset.sum_boole]
  rw [htail]
  split_ifs <;> omega

/-- Every generalized Pell string contains an even number of occurrences of the letter $k$. -/
theorem even_countLetter_k {n k : ℕ} (t : KPellString n k) :
    Even (countLetter t.1 ⟨k, Nat.lt_succ_self k⟩) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      have h0 : countLetter t.1 ⟨k, Nat.lt_succ_self k⟩ = 0 := by
        simp [countLetter_def]
      rw [h0]; exact ⟨0, rfl⟩
    | 1 =>
      have h0 : countLetter t.1 ⟨k, Nat.lt_succ_self k⟩ = 0 := by
        rw [countLetter_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hi
        fin_cases i
        have hlt := (kPellStringOneEquiv k t).isLt
        rw [kPellStringOneEquiv_val] at hlt
        have hval := congrArg Fin.val hi
        dsimp at hval
        omega
      rw [h0]; exact ⟨0, rfl⟩
    | m + 2 =>
      have ht := (kPellStringDecompEquiv m k).symm_apply_apply t
      generalize kPellStringDecompEquiv m k t = s at ht
      subst ht
      cases s with
      | inl p =>
        rcases p with ⟨a, u⟩
        rw [kPellStringDecompEquiv_symm_inl, countLetter_consLetter]
        have hne : (⟨a.val, by omega⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; exact Nat.ne_of_lt a.isLt this
        simp only [hne, ↓reduceIte, zero_add]
        exact ih (m + 1) (by omega) u
      | inr u =>
        rw [kPellStringDecompEquiv_symm_inr, countLetter_consKK]
        simp only [↓reduceIte]
        exact Even.add (by decide) (ih m (by omega) u)

private theorem countRuns_consLetter {n k : ℕ} (a : Fin k) (u : KPellString (n + 1) k)
    (c : Fin (k + 1)) :
    countRuns (consLetter a u).1 c =
      countRuns u.1 c +
        if (⟨a.val, by omega⟩ : Fin (k + 1)) = c ∧ u.1 0 ≠ c then 1 else 0 := by
  simp only [countRuns_def]
  have hsum : ∀ {m : ℕ} (w : Fin m → Fin (k + 1)),
      (Finset.univ.filter fun i : Fin m =>
        w i = c ∧ ∀ (h : 0 < i.val), w ⟨i.val - 1, by omega⟩ ≠ c).card =
      ∑ i : Fin m, if w i = c ∧ ∀ (h : 0 < i.val), w ⟨i.val - 1, by omega⟩ ≠ c then 1 else 0 := by
    intro m w; simp [Finset.sum_boole]
  rw [hsum, hsum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail :
      (∑ j : Fin n,
        if (consLetter a u).1 j.succ.succ = c ∧
            ∀ (h : 0 < j.succ.succ.val),
              (consLetter a u).1 ⟨j.succ.succ.val - 1, by omega⟩ ≠ c
        then 1 else 0) =
      ∑ j : Fin n,
        if u.1 j.succ = c ∧
            ∀ (h : 0 < j.succ.val), u.1 ⟨j.succ.val - 1, by omega⟩ ≠ c
        then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprev : (⟨j.succ.succ.val - 1, by omega⟩ : Fin (n + 2)) =
        (⟨j.succ.val - 1, by omega⟩ : Fin (n + 1)).succ := Fin.ext (by simp)
    simp only [consLetter_val_succ, hprev]
    simp
  rw [htail]
  have hterm1 :
      (if (consLetter a u).1 (0 : Fin (n + 1)).succ = c ∧
          ∀ (h : 0 < (0 : Fin (n + 1)).succ.val),
            (consLetter a u).1 ⟨(0 : Fin (n + 1)).succ.val - 1, by omega⟩ ≠ c
        then (1 : ℕ) else 0) =
      if u.1 0 = c ∧ (⟨a.val, by omega⟩ : Fin (k + 1)) ≠ c then 1 else 0 := by
    rw [consLetter_val_succ]
    simp
  rw [hterm1]
  simp only [consLetter_val_zero, Fin.val_zero, lt_self_iff_false, IsEmpty.forall_iff, and_true]
  by_cases ha : (⟨a.val, by omega⟩ : Fin (k + 1)) = c <;>
    by_cases hu : u.1 0 = c <;> simp [ha, hu]
  omega

private theorem countRuns_consKK {n k : ℕ} (u : KPellString n k) {c : Fin (k + 1)}
    (hc : c.val < k) :
    countRuns (consKK u).1 c = countRuns u.1 c := by
  simp only [countRuns_def]
  have hsum : ∀ {m : ℕ} (w : Fin m → Fin (k + 1)),
      (Finset.univ.filter fun i : Fin m =>
        w i = c ∧ ∀ (h : 0 < i.val), w ⟨i.val - 1, by omega⟩ ≠ c).card =
      ∑ i : Fin m, if w i = c ∧ ∀ (h : 0 < i.val), w ⟨i.val - 1, by omega⟩ ≠ c then 1 else 0 := by
    intro m w; simp [Finset.sum_boole]
  rw [hsum, hsum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hkc : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ c := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp only [consKK_val_zero, Fin.succ_zero_eq_one, consKK_val_one, hkc, false_and, ↓reduceIte,
    zero_add]
  cases n with
  | zero => simp
  | succ m =>
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [consKK_val_succ_succ]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨r, rfl⟩
    · refine if_congr ?_ rfl rfl
      simp only [Fin.val_zero, lt_self_iff_false, IsEmpty.forall_iff, and_true]
      refine and_iff_left fun _ => ?_
      have hidx : (⟨(0 : Fin (m + 1)).succ.succ.val - 1, by omega⟩ : Fin (m + 3)) = 1 :=
        Fin.ext (by simp)
      rwa [hidx, consKK_val_one]
    · have hprev : (⟨r.succ.succ.succ.val - 1, by omega⟩ : Fin (m + 3)) =
          (⟨r.succ.val - 1, by omega⟩ : Fin (m + 1)).succ.succ := Fin.ext (by simp)
      simp only [hprev, consKK_val_succ_succ]
      simp

/-! ### 2. Local Degree Decomposition and Proposition 5.4 -/

private theorem card_fin_pathNeighbors (k : ℕ) (a : Fin k) :
    (Finset.univ.filter fun b : Fin k => a.val + 1 = b.val ∨ b.val + 1 = a.val).card =
      (if 0 < a.val then 1 else 0) + (if a.val + 1 < k then 1 else 0) := by
  have hsplit :
      (Finset.univ.filter fun b : Fin k => a.val + 1 = b.val ∨ b.val + 1 = a.val) =
      (Finset.univ.filter fun b : Fin k => b.val + 1 = a.val) ∪
        (Finset.univ.filter fun b : Fin k => a.val + 1 = b.val) := by
    ext b; simp [or_comm]
  rw [hsplit, Finset.card_union_of_disjoint]
  · congr 1
    · split_ifs with h0
      · rw [Finset.card_eq_one]
        refine ⟨⟨a.val - 1, by omega⟩, ?_⟩
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b _; omega
    · split_ifs with hk
      · rw [Finset.card_eq_one]
        refine ⟨⟨a.val + 1, hk⟩, ?_⟩
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b _ hb
        have := b.isLt; omega
  · rw [Finset.disjoint_left]
    intro b hb1 hb2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
    omega

private theorem degree_kPellGraph_eq_card_filter {n k : ℕ} (w : KPellString n k) :
    (kPellGraph n k).degree w = (Finset.univ.filter fun x => (kPellGraph n k).Adj w x).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]

private theorem card_filter_kPellString_add_two {n k : ℕ} (P : KPellString (n + 2) k → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun p : Fin k × KPellString (n + 1) k => P (consLetter p.1 p.2)).card +
        (Finset.univ.filter fun v : KPellString n k => P (consKK v)).card := by
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp (kPellStringDecompEquiv n k).symm, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun ⟨a, u⟩ _ => ?_
    simp
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp

private theorem degree_kPellGraph_consLetter {n k : ℕ} (a : Fin k) (u : KPellString (n + 1) k) :
    (kPellGraph (n + 2) k).degree (consLetter a u) =
      (kPellGraph (n + 1) k).degree u +
        (if 0 < a.val then 1 else 0) + (if a.val + 1 < k then 1 else 0) +
        (if a.val + 1 = k ∧ (u.1 0).val + 1 = k then 1 else 0) := by
  rw [degree_kPellGraph_eq_card_filter, card_filter_kPellString_add_two]
  have hfirst :
      (Finset.univ.filter fun p : Fin k × KPellString (n + 1) k =>
        (kPellGraph (n + 2) k).Adj (consLetter a u) (consLetter p.1 p.2)).card =
      (kPellGraph (n + 1) k).degree u +
        (if 0 < a.val then 1 else 0) + (if a.val + 1 < k then 1 else 0) := by
    have hsplit :
        (Finset.univ.filter fun p : Fin k × KPellString (n + 1) k =>
          (kPellGraph (n + 2) k).Adj (consLetter a u) (consLetter p.1 p.2)) =
        (Finset.univ.filter fun p : Fin k × KPellString (n + 1) k =>
          (a.val + 1 = p.1.val ∨ p.1.val + 1 = a.val) ∧ u = p.2) ∪
        (Finset.univ.filter fun p : Fin k × KPellString (n + 1) k =>
          a = p.1 ∧ (kPellGraph (n + 1) k).Adj u p.2) := by
      ext ⟨b, v⟩; simp [consLetter_adj_consLetter_iff]
    rw [hsplit, Finset.card_union_of_disjoint]
    · have hA :
          (Finset.univ.filter fun p : Fin k × KPellString (n + 1) k =>
            (a.val + 1 = p.1.val ∨ p.1.val + 1 = a.val) ∧ u = p.2).card =
          (if 0 < a.val then 1 else 0) + (if a.val + 1 < k then 1 else 0) := by
        rw [← card_fin_pathNeighbors k a]
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro ⟨b, v⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp.1
        · intro ⟨b₁, v₁⟩ h1 ⟨b₂, v₂⟩ h2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Prod.ext heq (h1.2.symm.trans h2.2)
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact ⟨(b, u), by simp [hb], rfl⟩
      have hB :
          (Finset.univ.filter fun p : Fin k × KPellString (n + 1) k =>
            a = p.1 ∧ (kPellGraph (n + 1) k).Adj u p.2).card =
          (kPellGraph (n + 1) k).degree u := by
        rw [degree_kPellGraph_eq_card_filter]
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro ⟨b, v⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp.2
        · intro ⟨b₁, v₁⟩ h1 ⟨b₂, v₂⟩ h2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Prod.ext (h1.1.symm.trans h2.1) heq
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact ⟨(a, v), by simp [hv], rfl⟩
      rw [hA, hB]; omega
    · rw [Finset.disjoint_left]
      intro ⟨b, v⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hba : a.val = b.val := congrArg Fin.val h2.1
      omega
  have hsecond :
      (Finset.univ.filter fun v : KPellString n k =>
        (kPellGraph (n + 2) k).Adj (consLetter a u) (consKK v)).card =
      if a.val + 1 = k ∧ (u.1 0).val + 1 = k then 1 else 0 := by
    split_ifs with hcond
    · rcases hcond with ⟨ha, hu0⟩
      have hlt : (u.1 0).val < k := by omega
      let v₀ : KPellString n k := ⟨fun i => u.1 i.succ, by
        have hw := (isKPellWord_iff u.1).mp u.2
        rw [List.ofFn_succ, isKPellList_cons_of_lt hlt] at hw
        exact (isKPellWord_iff _).mpr hw⟩
      have huv₀ : u = consLetter ⟨k - 1, by omega⟩ v₀ := by
        apply Subtype.ext; funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · apply Fin.ext; simp only [consLetter_val_zero]; omega
        · simp [v₀]
      rw [Finset.card_eq_one]
      refine ⟨v₀, ?_⟩
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        consLetter_adj_consKK_iff]
      constructor
      · rintro ⟨_, hv⟩
        exact ((consLetter_eq_iff.mp (huv₀.symm.trans hv)).2).symm
      · rintro rfl; exact ⟨ha, huv₀⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hadj
      rw [consLetter_adj_consKK_iff] at hadj
      rcases hadj with ⟨ha, hu⟩
      apply hcond
      refine ⟨ha, ?_⟩
      rw [hu, consLetter_val_zero]; dsimp; omega
  rw [hfirst, hsecond]

private theorem degree_kPellGraph_consKK {n k : ℕ} (hk : 1 ≤ k) (u : KPellString n k) :
    (kPellGraph (n + 2) k).degree (consKK u) = (kPellGraph n k).degree u + 1 := by
  rw [degree_kPellGraph_eq_card_filter, card_filter_kPellString_add_two]
  have hfirst :
      (Finset.univ.filter fun p : Fin k × KPellString (n + 1) k =>
        (kPellGraph (n + 2) k).Adj (consKK u) (consLetter p.1 p.2)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨(⟨k - 1, by omega⟩, consLetter ⟨k - 1, by omega⟩ u), ?_⟩
    ext ⟨a, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [SimpleGraph.adj_comm, consLetter_adj_consKK_iff]
    constructor
    · rintro ⟨ha, hv⟩; exact Prod.ext (Fin.ext (by dsimp; omega)) hv
    · rintro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨by dsimp; omega, rfl⟩
  have hsecond :
      (Finset.univ.filter fun v : KPellString n k =>
        (kPellGraph (n + 2) k).Adj (consKK u) (consKK v)).card =
      (kPellGraph n k).degree u := by
    rw [degree_kPellGraph_eq_card_filter]
    congr 1; ext v; simp [consKK_adj_consKK_iff]
  rw [hfirst, hsecond, add_comm]

private theorem degree_kPellGraph_one {k : ℕ} (u : KPellString 1 k) :
    (kPellGraph 1 k).degree u =
      (if 0 < (kPellStringOneEquiv k u).val then 1 else 0) +
      (if (kPellStringOneEquiv k u).val + 1 < k then 1 else 0) := by
  rw [degree_kPellGraph_eq_card_filter, ← card_fin_pathNeighbors k (kPellStringOneEquiv k u)]
  refine Finset.card_bij (fun v _ => kPellStringOneEquiv k v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hadj : (SimpleGraph.pathGraph k).Adj (kPellGraphOneIsoPathGraph k u)
        (kPellGraphOneIsoPathGraph k v) := (kPellGraphOneIsoPathGraph k).map_rel_iff.mpr hv
    simpa [SimpleGraph.pathGraph_adj] using hadj
  · intro v₁ _ v₂ _ heq; exact (kPellStringOneEquiv k).injective heq
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨(kPellStringOneEquiv k).symm b, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hadj : (SimpleGraph.pathGraph k).Adj (kPellGraphOneIsoPathGraph k u)
        (kPellGraphOneIsoPathGraph k ((kPellStringOneEquiv k).symm b)) := by
      simpa [SimpleGraph.pathGraph_adj] using hb
    exact (kPellGraphOneIsoPathGraph k).map_rel_iff.mp hadj

private theorem sum_indicator_mid {k : ℕ} (hk : 3 ≤ k) (a : Fin k) :
    (∑ i ∈ Finset.Icc (⟨1, by omega⟩ : Fin (k + 1)) ⟨k - 1, by omega⟩,
      if (⟨a.val, by omega⟩ : Fin (k + 1)) = i then (1 : ℕ) else 0) =
    if 0 < a.val then 1 else 0 := by
  let a' : Fin (k + 1) := ⟨a.val, by omega⟩
  by_cases ha : 0 < a.val
  · have hmem : a' ∈ Finset.Icc (⟨1, by omega⟩ : Fin (k + 1)) ⟨k - 1, by omega⟩ := by
      rw [Finset.mem_Icc]
      have := a.isLt
      exact ⟨Fin.le_def.mpr (by dsimp [a']; omega), Fin.le_def.mpr (by dsimp [a']; omega)⟩
    rw [ite_eq_left_iff.mpr (fun h => (h ha).elim), Finset.sum_eq_single a']
    · simp [a']
    · intro i _ hi
      have hne : a' ≠ i := Ne.symm hi
      simp [a', hne]
    · intro h; exact (h hmem).elim
  · rw [ite_eq_right_iff.mpr (fun h => (ha h).elim), Finset.sum_eq_zero]
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hne : a' ≠ i := by
      intro h; have := congrArg Fin.val h; have h1 : 1 ≤ i.val := hi.1
      dsimp [a'] at this; omega
    simp [a', hne]

private theorem sum_countLetter_mid_consLetter {n k : ℕ} (hk : 3 ≤ k) (a : Fin k)
    (u : KPellString n k) :
    (∑ i ∈ Finset.Icc (⟨1, by omega⟩ : Fin (k + 1)) ⟨k - 1, by omega⟩,
      countLetter (consLetter a u).1 i) =
    (if 0 < a.val then 1 else 0) +
      ∑ i ∈ Finset.Icc (⟨1, by omega⟩ : Fin (k + 1)) ⟨k - 1, by omega⟩,
        countLetter u.1 i := by
  simp_rw [countLetter_consLetter, Finset.sum_add_distrib]
  rw [sum_indicator_mid hk a]

private theorem sum_countLetter_mid_consKK {n k : ℕ} (hk : 3 ≤ k) (u : KPellString n k) :
    (∑ i ∈ Finset.Icc (⟨1, by omega⟩ : Fin (k + 1)) ⟨k - 1, by omega⟩,
      countLetter (consKK u).1 i) =
    ∑ i ∈ Finset.Icc (⟨1, by omega⟩ : Fin (k + 1)) ⟨k - 1, by omega⟩,
      countLetter u.1 i := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [countLetter_consKK]
  rw [Finset.mem_Icc] at hi
  have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ i := by
    intro h; have := congrArg Fin.val h; have h2 : i.val ≤ k - 1 := hi.2; dsimp at this; omega
  simp [hne]

private theorem degree_kPellGraph_add_runs_aux {n k : ℕ} (hk : 3 ≤ k) (t : KPellString n k) :
    (kPellGraph n k).degree t + countRuns t.1 ⟨k - 1, by omega⟩ =
      countLetter t.1 ⟨0, by omega⟩ +
        2 * (∑ i ∈ Finset.Icc (⟨1, by omega⟩ : Fin (k + 1)) ⟨k - 1, by omega⟩,
          countLetter t.1 i) +
        countLetter t.1 ⟨k, Nat.lt_succ_self k⟩ / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      have hdeg : (kPellGraph 0 k).degree t = 0 := by
        rw [degree_kPellGraph_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hadj
        have htx : t = x := (kPellStringZeroEquiv k).injective rfl
        exact (kPellGraph 0 k).loopless.irrefl t (htx ▸ hadj)
      rw [hdeg]
      simp [countRuns_def, countLetter_def]
    | 1 =>
      rw [degree_kPellGraph_one]
      let a : Fin k := kPellStringOneEquiv k t
      have ha_eq : kPellStringOneEquiv k t = a := rfl
      rw [ha_eq]
      have ht0 : t.1 0 = ⟨a.val, by omega⟩ := Fin.ext (kPellStringOneEquiv_val t).symm
      have hcount : ∀ c : Fin (k + 1),
          countLetter t.1 c = if (⟨a.val, by omega⟩ : Fin (k + 1)) = c then 1 else 0 := by
        intro c
        simp only [countLetter_def, Finset.card_filter, Fin.sum_univ_one, ht0]
      have hruns : countRuns t.1 ⟨k - 1, by omega⟩ = if a.val + 1 = k then 1 else 0 := by
        simp only [countRuns_def, Finset.card_filter, Fin.sum_univ_one, ht0, Fin.val_zero,
          lt_self_iff_false, IsEmpty.forall_iff, and_true, Fin.ext_iff]
        have := a.isLt
        by_cases h : a.val = k - 1 <;> simp [h] <;> omega
      have hmid :
          (∑ i ∈ Finset.Icc (⟨1, by omega⟩ : Fin (k + 1)) ⟨k - 1, by omega⟩,
            countLetter t.1 i) = if 0 < a.val then 1 else 0 := by
        simp_rw [hcount]
        exact sum_indicator_mid hk a
      rw [hruns, hmid, hcount ⟨0, by omega⟩, hcount ⟨k, Nat.lt_succ_self k⟩]
      have hlt : a.val < k := a.isLt
      have hnek : (⟨a.val, by omega⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp only [hnek, ↓reduceIte, Nat.zero_div, add_zero]
      have h0iff : ((⟨a.val, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩) ↔ a.val = 0 := by
        simp [Fin.ext_iff]
      simp only [h0iff]
      split_ifs <;> omega
    | m + 2 =>
      have ht := (kPellStringDecompEquiv m k).symm_apply_apply t
      generalize kPellStringDecompEquiv m k t = s at ht
      subst ht
      cases s with
      | inl p =>
        rcases p with ⟨a, u⟩
        rw [kPellStringDecompEquiv_symm_inl, degree_kPellGraph_consLetter, countRuns_consLetter,
          countLetter_consLetter, sum_countLetter_mid_consLetter hk, countLetter_consLetter]
        have hih := ih (m + 1) (by omega) u
        have hlt : a.val < k := a.isLt
        have hu0lt : (u.1 0).val < k + 1 := (u.1 0).isLt
        simp only [ne_eq, Fin.ext_iff, show a.val ≠ k by omega, ↓reduceIte, zero_add]
        split_ifs <;> omega
      | inr u =>
        rw [kPellStringDecompEquiv_symm_inr, degree_kPellGraph_consKK (by omega),
          countRuns_consKK u (by dsimp; omega), countLetter_consKK,
          sum_countLetter_mid_consKK hk, countLetter_consKK]
        have hih := ih m (by omega) u
        have hne0 : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [hne0, ↓reduceIte, zero_add]
        have hdiv : (2 + countLetter u.1 ⟨k, Nat.lt_succ_self k⟩) / 2 =
            1 + countLetter u.1 ⟨k, Nat.lt_succ_self k⟩ / 2 := by omega
        rw [hdiv]
        omega

/-- Non-subtraction form of the vertex degree formula for $\Pi_{n,k}$ (Proposition 5.4,
`prop:degrees`, `main.tex:961-964`). -/
theorem degree_kPellGraph_add_runs {n k : ℕ} (hk : 3 ≤ k) (t : KPellString n k) :
    (kPellGraph n k).degree t + countRuns t.1 ⟨k - 1, by omega⟩ =
      countLetter t.1 ⟨0, by omega⟩ +
        2 * (∑ i ∈ Finset.Icc (⟨1, by omega⟩ : Fin (k + 1)) ⟨k - 1, by omega⟩,
          countLetter t.1 i) +
        countLetter t.1 ⟨k, Nat.lt_succ_self k⟩ / 2 :=
  degree_kPellGraph_add_runs_aux hk t

/-- Vertex degree formula for $\Pi_{n,k}$ (Proposition 5.4, `prop:degrees`, `main.tex:961-964`):
$\deg(t) = |t|_0 + 2 \sum_{i=1}^{k-1} |t|_i + \frac{1}{2} |t|_k - r$. -/
theorem degree_kPellGraph_eq {n k : ℕ} (hk : 3 ≤ k) (t : KPellString n k) :
    (kPellGraph n k).degree t =
      countLetter t.1 ⟨0, by omega⟩ +
        2 * (∑ i ∈ Finset.Icc (⟨1, by omega⟩ : Fin (k + 1)) ⟨k - 1, by omega⟩,
          countLetter t.1 i) +
        countLetter t.1 ⟨k, Nat.lt_succ_self k⟩ / 2 -
        countRuns t.1 ⟨k - 1, by omega⟩ := by
  have h := degree_kPellGraph_add_runs hk t
  omega

/-! ### 3. Maximum and Minimum Degrees (Corollary 5.5) -/

private theorem sum_countLetter_split {n k : ℕ} (hk : 3 ≤ k) (t : KPellString n k) :
    countLetter t.1 ⟨0, by omega⟩ +
      (∑ i ∈ Finset.Icc (⟨1, by omega⟩ : Fin (k + 1)) ⟨k - 1, by omega⟩,
        countLetter t.1 i) +
      countLetter t.1 ⟨k, Nat.lt_succ_self k⟩ = n := by
  have htot := sum_countLetter t.1
  let mid := Finset.Icc (⟨1, by omega⟩ : Fin (k + 1)) ⟨k - 1, by omega⟩
  have hpart : (Finset.univ : Finset (Fin (k + 1))) =
      insert (⟨0, by omega⟩ : Fin (k + 1)) (insert ⟨k, Nat.lt_succ_self k⟩ mid) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Icc, mid, Fin.ext_iff, Fin.le_def,
      true_iff]
    have := i.isLt
    omega
  have h0_not : (⟨0, by omega⟩ : Fin (k + 1)) ∉ insert ⟨k, Nat.lt_succ_self k⟩ mid := by
    simp only [Finset.mem_insert, Finset.mem_Icc, mid, Fin.ext_iff, Fin.le_def]
    omega
  have hk_not : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∉ mid := by
    simp only [Finset.mem_Icc, mid, Fin.le_def]
    omega
  rw [hpart, Finset.sum_insert h0_not, Finset.sum_insert hk_not] at htot
  dsimp only [mid] at htot
  omega

private theorem degree_kPellGraph_deficit {n k : ℕ} (hk : 3 ≤ k)
    (t : KPellString n k) :
    (kPellGraph n k).degree t +
      (countLetter t.1 ⟨0, by omega⟩ + 3 * (countLetter t.1 ⟨k, Nat.lt_succ_self k⟩ / 2) +
        countRuns t.1 ⟨k - 1, by omega⟩) = 2 * n := by
  have hdeg := degree_kPellGraph_add_runs hk t
  have hsplit := sum_countLetter_split hk t
  rcases even_countLetter_k t with ⟨m, hm⟩
  omega

private theorem countRuns_le_countLetter {n : ℕ} {α : Type*} [DecidableEq α]
    (t : Fin n → α) (a : α) :
    countRuns t a ≤ countLetter t a := by
  simp only [countRuns_def, countLetter_def]
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.1

private theorem isKPellWord_of_forall_lt {n k : ℕ} (w : Fin n → Fin (k + 1))
    (h : ∀ i : Fin n, (w i).val < k) : IsKPellWord w := by
  rw [isKPellWord_iff]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, isKPellList_cons_of_lt (h 0)]
    exact ih (fun i => w i.succ) (fun i => h i.succ)

private def allOneKPellString (n k : ℕ) (hk : 3 ≤ k) : KPellString n k :=
  ⟨fun _ => ⟨1, by omega⟩, isKPellWord_of_forall_lt _ fun _ => by dsimp; omega⟩

private def minDegWitness (k : ℕ) (hk : 3 ≤ k) : ∀ n : ℕ, KPellString n k
  | 0 => (kPellStringZeroEquiv k).symm ()
  | 1 => (kPellStringOneEquiv k).symm ⟨k - 1, by omega⟩
  | n + 2 => consKK (minDegWitness k hk n)

private theorem degree_minDegWitness (k : ℕ) (hk : 3 ≤ k) (n : ℕ) :
    (kPellGraph n k).degree (minDegWitness k hk n) = (n + 1) / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      rw [degree_kPellGraph_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hadj
      have h : minDegWitness k hk 0 = x := (kPellStringZeroEquiv k).injective rfl
      rw [h] at hadj
      exact (kPellGraph 0 k).loopless.irrefl x hadj
    | 1 =>
      rw [minDegWitness, degree_kPellGraph_one, Equiv.apply_symm_apply]
      dsimp only
      split_ifs <;> omega
    | m + 2 =>
      rw [minDegWitness, degree_kPellGraph_consKK (by omega), ih m (by omega)]
      omega

/-- The maximum degree of $\Pi_{n,k}$ is $2n$ for all $n \ge 0$ (in particular $n \ge 1$) and
$k \ge 3$ (Corollary 5.5, `cor:deltas`, `main.tex:973-976`). -/
theorem maxDegree_kPellGraph {n k : ℕ} (hk : 3 ≤ k) :
    (kPellGraph n k).maxDegree = 2 * n := by
  have : Nonempty (KPellString n k) := ⟨allOneKPellString n k hk⟩
  apply le_antisymm
  · rcases (kPellGraph n k).exists_maximal_degree_vertex with ⟨t, ht⟩
    rw [ht]
    have hdef := degree_kPellGraph_deficit hk t
    omega
  · have hle := (kPellGraph n k).degree_le_maxDegree (allOneKPellString n k hk)
    have hdef := degree_kPellGraph_deficit hk (allOneKPellString n k hk)
    have hc0 : countLetter (allOneKPellString n k hk).1 ⟨0, by omega⟩ = 0 := by
      rw [countLetter_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ h; have := congrArg Fin.val h; simp [allOneKPellString] at this
    have hck : countLetter (allOneKPellString n k hk).1 ⟨k, Nat.lt_succ_self k⟩ = 0 := by
      rw [countLetter_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ h; have := congrArg Fin.val h; simp [allOneKPellString] at this; omega
    have hr : countRuns (allOneKPellString n k hk).1 ⟨k - 1, by omega⟩ = 0 := by
      rw [countRuns_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ h; have := congrArg Fin.val h.1; simp [allOneKPellString] at this; omega
    rw [hc0, hck, hr] at hdef
    omega

/-- The minimum degree of $\Pi_{n,k}$ is $\lceil n / 2 \rceil = (n + 1) / 2$ for all $n \ge 0$
(in particular $n \ge 1$) and $k \ge 3$ (Corollary 5.5, `cor:deltas`, `main.tex:973-976`). -/
theorem minDegree_kPellGraph {n k : ℕ} (hk : 3 ≤ k) :
    (kPellGraph n k).minDegree = (n + 1) / 2 := by
  have : Nonempty (KPellString n k) := ⟨minDegWitness k hk n⟩
  apply le_antisymm
  · calc (kPellGraph n k).minDegree
        ≤ (kPellGraph n k).degree (minDegWitness k hk n) :=
          (kPellGraph n k).minDegree_le_degree (minDegWitness k hk n)
      _ = (n + 1) / 2 := degree_minDegWitness k hk n
  · rcases (kPellGraph n k).exists_minimal_degree_vertex with ⟨t, ht⟩
    rw [ht]
    have hdeg := degree_kPellGraph_add_runs hk t
    have hsplit := sum_countLetter_split hk t
    have hruns_le : countRuns t.1 ⟨k - 1, by omega⟩ ≤
        ∑ i ∈ Finset.Icc (⟨1, by omega⟩ : Fin (k + 1)) ⟨k - 1, by omega⟩,
          countLetter t.1 i := by
      calc countRuns t.1 ⟨k - 1, by omega⟩
          ≤ countLetter t.1 ⟨k - 1, by omega⟩ := countRuns_le_countLetter t.1 _
        _ ≤ ∑ i ∈ Finset.Icc (⟨1, by omega⟩ : Fin (k + 1)) ⟨k - 1, by omega⟩,
              countLetter t.1 i := by
            refine Finset.single_le_sum (fun _ _ => Nat.zero_le _) ?_
            rw [Finset.mem_Icc]
            exact ⟨Fin.le_def.mpr (by dsimp; omega), le_rfl⟩
    rcases even_countLetter_k t with ⟨m, hm⟩
    omega

/-! ### 4. Vertices of Degree $\Delta(\Pi_{n,k}) - 1$ (Corollary 5.6: Counterexample and Repair) -/

private theorem countRuns_eq_zero_iff {n : ℕ} {α : Type*} [DecidableEq α]
    (t : Fin n → α) (a : α) :
    countRuns t a = 0 ↔ ∀ i : Fin n, t i ≠ a := by
  constructor
  · intro h0 i hi
    let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => t j = a
    have hne : S.Nonempty := ⟨i, by simp [S, hi]⟩
    let j₀ : Fin n := S.min' hne
    have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hne
    have hj₀_eq : t j₀ = a := (Finset.mem_filter.mp hj₀_mem).2
    have hprev : ∀ (h : 0 < j₀.val), t ⟨j₀.val - 1, by omega⟩ ≠ a := by
      intro h hprev_eq
      have hmem : (⟨j₀.val - 1, by omega⟩ : Fin n) ∈ S := by simp [S, hprev_eq]
      have hle : j₀ ≤ ⟨j₀.val - 1, by omega⟩ := Finset.min'_le S _ hmem
      have : j₀.val ≤ j₀.val - 1 := hle
      omega
    have hj₀_run : j₀ ∈ Finset.univ.filter (fun j : Fin n =>
        t j = a ∧ ∀ (h : 0 < j.val), t ⟨j.val - 1, by omega⟩ ≠ a) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hj₀_eq, hprev⟩
    rw [countRuns_def, Finset.card_eq_zero] at h0
    rw [h0] at hj₀_run
    exact Finset.notMem_empty _ hj₀_run
  · intro hall
    rw [countRuns_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h; exact hall i h.1

private theorem countLetter_eq_zero_iff {n : ℕ} {α : Type*} [DecidableEq α]
    (t : Fin n → α) (a : α) :
    countLetter t a = 0 ↔ ∀ i : Fin n, t i ≠ a := by
  rw [countLetter_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

private theorem countRuns_eq_one_iff {n : ℕ} {α : Type*} [DecidableEq α]
    (t : Fin n → α) (a : α) :
    countRuns t a = 1 ↔
      ∃ (l s : ℕ), 1 ≤ l ∧ l ≤ n ∧ s + l ≤ n ∧
        ∀ i : Fin n, t i = a ↔ s ≤ i.val ∧ i.val < s + l := by
  constructor
  · intro h1
    rw [countRuns_def, Finset.card_eq_one] at h1
    rcases h1 with ⟨s₀, hs₀⟩
    have hs₀_mem : s₀ ∈ Finset.univ.filter (fun i : Fin n =>
        t i = a ∧ ∀ (h : 0 < i.val), t ⟨i.val - 1, by omega⟩ ≠ a) := by
      rw [hs₀]; exact Finset.mem_singleton_self s₀
    have hs₀_eq : t s₀ = a := (Finset.mem_filter.mp hs₀_mem).2.1
    have hunique : ∀ i : Fin n,
        (t i = a ∧ ∀ (h : 0 < i.val), t ⟨i.val - 1, by omega⟩ ≠ a) → i = s₀ := by
      intro i hi
      have hmem : i ∈ Finset.univ.filter (fun j : Fin n =>
          t j = a ∧ ∀ (h : 0 < j.val), t ⟨j.val - 1, by omega⟩ ≠ a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [hs₀, Finset.mem_singleton] at hmem
      exact hmem
    have hlt_ne : ∀ i : Fin n, i.val < s₀.val → t i ≠ a := by
      intro i hi hti
      let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => t j = a
      have hne : S.Nonempty := ⟨i, by simp [S, hti]⟩
      let j₀ : Fin n := S.min' hne
      have hj₀_eq : t j₀ = a := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
      have hj₀_le : j₀.val ≤ i.val := Finset.min'_le S i (by simp [S, hti])
      have hj₀_run : ∀ (h : 0 < j₀.val), t ⟨j₀.val - 1, by omega⟩ ≠ a := by
        intro h heq
        have hle := Finset.min'_le S ⟨j₀.val - 1, by omega⟩ (by simp [S, heq])
        have : j₀.val ≤ j₀.val - 1 := hle
        omega
      have heq : j₀ = s₀ := hunique j₀ ⟨hj₀_eq, hj₀_run⟩
      rw [heq] at hj₀_le
      omega
    have hcontig : ∀ (i j : Fin n), s₀.val ≤ i.val → i.val < j.val → t j = a → t i = a := by
      intro i j his hij htj
      by_contra hti
      let T : Finset (Fin n) := Finset.univ.filter fun r : Fin n => i.val < r.val ∧ t r = a
      have hj_in : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, htj⟩
      have hne : T.Nonempty := ⟨j, hj_in⟩
      let r₀ : Fin n := T.min' hne
      have hr₀_mem := Finset.mem_filter.mp (Finset.min'_mem T hne)
      have hr₀_gt : i.val < r₀.val := hr₀_mem.2.1
      have hr₀_eq : t r₀ = a := hr₀_mem.2.2
      have hr₀_prev : ∀ (h : 0 < r₀.val), t ⟨r₀.val - 1, by omega⟩ ≠ a := by
        intro h heq
        by_cases hpred : i.val < r₀.val - 1
        · have hmem : (⟨r₀.val - 1, by omega⟩ : Fin n) ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpred, heq⟩
          have hle := Finset.min'_le T ⟨r₀.val - 1, by omega⟩ hmem
          have : r₀.val ≤ r₀.val - 1 := hle
          omega
        · have hri : (⟨r₀.val - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          rw [hri] at heq
          exact hti heq
      have heq : r₀ = s₀ := hunique r₀ ⟨hr₀_eq, hr₀_prev⟩
      rw [heq] at hr₀_gt
      omega
    let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => t j = a
    have hS_ne : S.Nonempty := ⟨s₀, by simp [S, hs₀_eq]⟩
    let e₀ : Fin n := S.max' hS_ne
    have he₀_eq : t e₀ = a := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have hse : s₀.val ≤ e₀.val := Finset.le_max' S s₀ (by simp [S, hs₀_eq])
    refine ⟨e₀.val - s₀.val + 1, s₀.val, by omega, by have := e₀.isLt; omega,
      by have := e₀.isLt; omega, fun i => ?_⟩
    constructor
    · intro hti
      have h1 : s₀.val ≤ i.val := by
        by_contra h; exact hlt_ne i (by omega) hti
      have h2 : i.val ≤ e₀.val := Finset.le_max' S i (by simp [S, hti])
      omega
    · rintro ⟨h1, h2⟩
      by_cases hie : i.val = e₀.val
      · have : i = e₀ := Fin.ext hie; rwa [this]
      · exact hcontig i e₀ h1 (by omega) he₀_eq
  · rintro ⟨l, s, hl1, _, hsl, hiff⟩
    rw [countRuns_def, Finset.card_eq_one]
    refine ⟨⟨s, by omega⟩, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hti, hprev⟩
      rw [hiff] at hti
      apply Fin.ext; dsimp only
      by_contra hne
      have hp := hprev (by omega)
      rw [ne_eq, hiff] at hp
      exact hp ⟨by dsimp; omega, by dsimp; omega⟩
    · rintro rfl
      refine ⟨(hiff _).mpr ⟨le_rfl, by dsimp; omega⟩, fun h hbad => ?_⟩
      rw [hiff] at hbad
      dsimp at hbad h
      omega

private theorem card_degree_sub_one_type1 {n k : ℕ} (hk : 3 ≤ k) :
    (Finset.univ.filter fun t : KPellString n k =>
      countLetter t.1 ⟨0, by omega⟩ = 1 ∧
      countLetter t.1 ⟨k, Nat.lt_succ_self k⟩ = 0 ∧
      countRuns t.1 ⟨k - 1, by omega⟩ = 0).card = n * (k - 2) ^ (n - 1) := by
  let S (p : Fin n) : Finset (KPellString n k) :=
    Finset.univ.filter fun t : KPellString n k =>
      t.1 p = ⟨0, by omega⟩ ∧
      ∀ i : Fin n, i ≠ p → 1 ≤ (t.1 i).val ∧ (t.1 i).val ≤ k - 2
  have hunion :
      (Finset.univ.filter fun t : KPellString n k =>
        countLetter t.1 ⟨0, by omega⟩ = 1 ∧
        countLetter t.1 ⟨k, Nat.lt_succ_self k⟩ = 0 ∧
        countRuns t.1 ⟨k - 1, by omega⟩ = 0) =
      Finset.univ.biUnion S := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S,
      countLetter_eq_zero_iff, countRuns_eq_zero_iff]
    constructor
    · rintro ⟨hc0, hck, hr⟩
      rw [countLetter_def, Finset.card_eq_one] at hc0
      rcases hc0 with ⟨p, hp⟩
      refine ⟨p, ?_, ?_⟩
      · have hpmem : p ∈ Finset.univ.filter fun i : Fin n => t.1 i = ⟨0, by omega⟩ := by
          rw [hp]; exact Finset.mem_singleton_self p
        exact (Finset.mem_filter.mp hpmem).2
      · intro i hip
        have hi0 : t.1 i ≠ ⟨0, by omega⟩ := by
          intro heq
          have himem : i ∈ Finset.univ.filter fun j : Fin n => t.1 j = ⟨0, by omega⟩ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          rw [hp, Finset.mem_singleton] at himem
          exact hip himem
        have hik : t.1 i ≠ ⟨k, Nat.lt_succ_self k⟩ := hck i
        have hik1 : t.1 i ≠ ⟨k - 1, by omega⟩ := hr i
        have hlt := (t.1 i).isLt
        have h0v : (t.1 i).val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hkv : (t.1 i).val ≠ k := fun h => hik (Fin.ext h)
        have hk1v : (t.1 i).val ≠ k - 1 := fun h => hik1 (Fin.ext h)
        omega
    · rintro ⟨p, hp0, hrest⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [countLetter_def, Finset.card_eq_one]
        refine ⟨p, ?_⟩
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hi0
          by_contra hip
          have := (hrest i hip).1
          rw [hi0] at this; dsimp at this; omega
        · rintro rfl; exact hp0
      · intro i hi
        by_cases hip : i = p
        · subst hip; rw [hp0] at hi; have := congrArg Fin.val hi; dsimp at this; omega
        · have := (hrest i hip).2; rw [hi] at this; dsimp at this; omega
      · intro i hi
        by_cases hip : i = p
        · subst hip; rw [hp0] at hi; have := congrArg Fin.val hi; dsimp at this; omega
        · have := (hrest i hip).2; rw [hi] at this; dsimp at this; omega
  rw [hunion, Finset.card_biUnion]
  · have hcardS : ∀ p : Fin n, (S p).card = (k - 2) ^ (n - 1) := by
      intro p
      let e : {t : KPellString n k // t ∈ S p} ≃ ({i : Fin n // i ≠ p} → Fin (k - 2)) :=
        { toFun := fun t i =>
            ⟨(t.1.1 i.1).val - 1, by
              have ht := (Finset.mem_filter.mp t.2).2.2 i.1 i.2
              omega⟩
          invFun := fun g =>
            ⟨⟨fun i => if h : i = p then ⟨0, by omega⟩ else ⟨(g ⟨i, h⟩).val + 1, by omega⟩,
              isKPellWord_of_forall_lt _ fun i => by
                split_ifs with h
                · dsimp; omega
                · dsimp; have := (g ⟨i, h⟩).isLt; omega⟩, by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by simp, fun i hi => ?_⟩
              simp only [hi, ↓reduceDIte]
              have := (g ⟨i, hi⟩).isLt
              omega⟩
          left_inv := fun t => by
            apply Subtype.ext; apply Subtype.ext; funext i
            by_cases hip : i = p
            · subst hip
              simp only [↓reduceDIte]
              exact (Finset.mem_filter.mp t.2).2.1.symm
            · simp only [hip, ↓reduceDIte]
              apply Fin.ext; dsimp
              have := (Finset.mem_filter.mp t.2).2.2 i hip
              omega
          right_inv := fun g => by
            funext ⟨i, hi⟩
            apply Fin.ext
            simp [hi] }
      have hcard_sub : Fintype.card {i : Fin n // i ≠ p} = n - 1 := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun i : Fin n => i ≠ p) = Finset.univ.erase p := by
          ext i; simp
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
      calc (S p).card
          = Fintype.card {t : KPellString n k // t ∈ S p} := (Fintype.card_coe (S p)).symm
        _ = Fintype.card ({i : Fin n // i ≠ p} → Fin (k - 2)) := Fintype.card_congr e
        _ = (k - 2) ^ (n - 1) := by rw [Fintype.card_fun, Fintype.card_fin, hcard_sub]
    simp_rw [hcardS]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro t hp hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have := (hp.2 q (Ne.symm hpq)).1
    rw [hq.1] at this; dsimp at this; omega

private theorem card_degree_sub_one_type2 {n k : ℕ} (hk : 3 ≤ k) :
    (Finset.univ.filter fun t : KPellString n k =>
      countLetter t.1 ⟨0, by omega⟩ = 0 ∧
      countLetter t.1 ⟨k, Nat.lt_succ_self k⟩ = 0 ∧
      countRuns t.1 ⟨k - 1, by omega⟩ = 1).card =
      ∑ l ∈ Finset.Icc 1 n, (n - l + 1) * (k - 2) ^ (n - l) := by
  let S (l s : ℕ) : Finset (KPellString n k) :=
    Finset.univ.filter fun t : KPellString n k =>
      ∀ i : Fin n,
        (s ≤ i.val ∧ i.val < s + l → t.1 i = ⟨k - 1, by omega⟩) ∧
        (¬ (s ≤ i.val ∧ i.val < s + l) → 1 ≤ (t.1 i).val ∧ (t.1 i).val ≤ k - 2)
  have hunion :
      (Finset.univ.filter fun t : KPellString n k =>
        countLetter t.1 ⟨0, by omega⟩ = 0 ∧
        countLetter t.1 ⟨k, Nat.lt_succ_self k⟩ = 0 ∧
        countRuns t.1 ⟨k - 1, by omega⟩ = 1) =
      (Finset.Icc 1 n).biUnion fun l => (Finset.range (n - l + 1)).biUnion fun s => S l s := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_range, S, countLetter_eq_zero_iff, countRuns_eq_one_iff]
    constructor
    · rintro ⟨hc0, hck, l, s, hl1, hln, hsl, hiff⟩
      refine ⟨l, ⟨hl1, hln⟩, s, by omega, fun i => ?_⟩
      refine ⟨fun hi => (hiff i).mpr hi, fun hi => ?_⟩
      have hi1 : t.1 i ≠ ⟨k - 1, by omega⟩ := fun h => hi ((hiff i).mp h)
      have hi0 : t.1 i ≠ ⟨0, by omega⟩ := hc0 i
      have hik : t.1 i ≠ ⟨k, Nat.lt_succ_self k⟩ := hck i
      have hlt := (t.1 i).isLt
      have h0v : (t.1 i).val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hkv : (t.1 i).val ≠ k := fun h => hik (Fin.ext h)
      have hk1v : (t.1 i).val ≠ k - 1 := fun h => hi1 (Fin.ext h)
      omega
    · rintro ⟨l, ⟨hl1, hln⟩, s, hs, hspec⟩
      refine ⟨?_, ?_, l, s, hl1, hln, by omega, fun i => ?_⟩
      · intro i hi0
        by_cases hin : s ≤ i.val ∧ i.val < s + l
        · have := (hspec i).1 hin; rw [hi0] at this; have := congrArg Fin.val this; dsimp at this
          omega
        · have := ((hspec i).2 hin).1; rw [hi0] at this; dsimp at this; omega
      · intro i hik
        by_cases hin : s ≤ i.val ∧ i.val < s + l
        · have := (hspec i).1 hin; rw [hik] at this; have := congrArg Fin.val this; dsimp at this
          omega
        · have := ((hspec i).2 hin).2; rw [hik] at this; dsimp at this; omega
      · constructor
        · intro hi
          by_contra hin
          have := ((hspec i).2 hin).2; rw [hi] at this; dsimp at this; omega
        · exact (hspec i).1
  have hdisj_pair : ∀ {l₁ s₁ l₂ s₂ : ℕ},
      1 ≤ l₁ → l₁ ≤ n → s₁ < n - l₁ + 1 →
      1 ≤ l₂ → l₂ ≤ n → s₂ < n - l₂ + 1 →
      (l₁ ≠ l₂ ∨ s₁ ≠ s₂) → Disjoint (S l₁ s₁) (S l₂ s₂) := by
    intro l₁ s₁ l₂ s₂ hl1 hln1 hs1 hl2 hln2 hs2 hne
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    have hiff : ∀ i : Fin n,
        (s₁ ≤ i.val ∧ i.val < s₁ + l₁) ↔ (s₂ ≤ i.val ∧ i.val < s₂ + l₂) := by
      intro i
      constructor
      · intro h1
        by_contra h2
        have eq1 := (ht1 i).1 h1
        have lt2 := ((ht2 i).2 h2).2
        rw [eq1] at lt2; dsimp at lt2; omega
      · intro h2
        by_contra h1
        have eq2 := (ht2 i).1 h2
        have lt1 := ((ht1 i).2 h1).2
        rw [eq2] at lt1; dsimp at lt1; omega
    have hs1_in : s₂ ≤ s₁ ∧ s₁ < s₂ + l₂ :=
      (hiff ⟨s₁, by omega⟩).mp ⟨le_rfl, by dsimp; omega⟩
    have hs2_in : s₁ ≤ s₂ ∧ s₂ < s₁ + l₁ :=
      (hiff ⟨s₂, by omega⟩).mpr ⟨le_rfl, by dsimp; omega⟩
    have hs_eq : s₁ = s₂ := by omega
    subst hs_eq
    have he1_in : s₁ ≤ s₁ + l₁ - 1 ∧ s₁ + l₁ - 1 < s₁ + l₂ :=
      (hiff ⟨s₁ + l₁ - 1, by omega⟩).mp ⟨by dsimp; omega, by dsimp; omega⟩
    have he2_in : s₁ ≤ s₁ + l₂ - 1 ∧ s₁ + l₂ - 1 < s₁ + l₁ :=
      (hiff ⟨s₁ + l₂ - 1, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩
    omega
  rw [hunion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hln⟩
    rw [Finset.card_biUnion]
    · have hcardS : ∀ s ∈ Finset.range (n - l + 1), (S l s).card = (k - 2) ^ (n - l) := by
        intro s hs
        have hs' : s < n - l + 1 := Finset.mem_range.mp hs
        let e : {t : KPellString n k // t ∈ S l s} ≃
            ({i : Fin n // ¬ (s ≤ i.val ∧ i.val < s + l)} → Fin (k - 2)) :=
          { toFun := fun t i =>
              ⟨(t.1.1 i.1).val - 1, by
                have ht := (Finset.mem_filter.mp t.2).2 i.1
                have := ht.2 i.2
                omega⟩
            invFun := fun g =>
              ⟨⟨fun i =>
                  if h : s ≤ i.val ∧ i.val < s + l then ⟨k - 1, by omega⟩
                  else ⟨(g ⟨i, h⟩).val + 1, by omega⟩,
                isKPellWord_of_forall_lt _ fun i => by
                  split_ifs with h
                  · dsimp; omega
                  · dsimp; have := (g ⟨i, h⟩).isLt; omega⟩, by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                intro i
                refine ⟨fun hin => by simp [hin], fun hout => ?_⟩
                simp only [hout, ↓reduceDIte]
                have := (g ⟨i, hout⟩).isLt
                omega⟩
            left_inv := fun t => by
              apply Subtype.ext; apply Subtype.ext; funext i
              by_cases hin : s ≤ i.val ∧ i.val < s + l
              · simp only [hin]
                exact ((Finset.mem_filter.mp t.2).2 i).1 hin |>.symm
              · simp only [hin, ↓reduceDIte]
                apply Fin.ext; dsimp
                have := ((Finset.mem_filter.mp t.2).2 i).2 hin
                omega
            right_inv := fun g => by
              funext ⟨i, hi⟩
              apply Fin.ext
              simp [hi] }
        have hcard_in :
            (Finset.univ.filter fun i : Fin n => s ≤ i.val ∧ i.val < s + l).card = l := by
          have hbij : (Finset.univ : Finset (Fin l)).card =
              (Finset.univ.filter fun i : Fin n => s ≤ i.val ∧ i.val < s + l).card := by
            refine Finset.card_bij (fun (j : Fin l) _ => (⟨s + j.val, by omega⟩ : Fin n)) ?_ ?_ ?_
            · intro j _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have := j.isLt
              omega
            · intro j₁ _ j₂ _ heq
              exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              refine ⟨⟨i.val - s, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          rw [Finset.card_univ, Fintype.card_fin] at hbij
          exact hbij.symm
        have hcard_out : Fintype.card {i : Fin n // ¬ (s ≤ i.val ∧ i.val < s + l)} = n - l := by
          rw [Fintype.card_subtype]
          have hadd :
              (Finset.univ.filter fun i : Fin n => s ≤ i.val ∧ i.val < s + l).card +
                (Finset.univ.filter fun i : Fin n => ¬ (s ≤ i.val ∧ i.val < s + l)).card =
              (Finset.univ : Finset (Fin n)).card := by
            rw [← Finset.card_union_of_disjoint]
            · congr 1; ext i
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact Classical.em _
            · rw [Finset.disjoint_left]
              intro i h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact h2 h1
          rw [hcard_in, Finset.card_univ, Fintype.card_fin] at hadd
          omega
        calc (S l s).card
            = Fintype.card {t : KPellString n k // t ∈ S l s} := (Fintype.card_coe (S l s)).symm
          _ = Fintype.card ({i : Fin n // ¬ (s ≤ i.val ∧ i.val < s + l)} → Fin (k - 2)) :=
              Fintype.card_congr e
          _ = (k - 2) ^ (n - l) := by rw [Fintype.card_fun, Fintype.card_fin, hcard_out]
      rw [Finset.sum_congr rfl hcardS, Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro s₁ hs₁ s₂ hs₂ hne
      exact hdisj_pair hl1 hln (Finset.mem_range.mp hs₁) hl1 hln (Finset.mem_range.mp hs₂)
        (Or.inr hne)
  · intro l₁ hl₁ l₂ hl₂ hne
    rcases Finset.mem_Icc.mp hl₁ with ⟨hl1, hln1⟩
    rcases Finset.mem_Icc.mp hl₂ with ⟨hl2, hln2⟩
    rw [Function.onFun, Finset.disjoint_biUnion_left]
    intro s₁ hs₁
    rw [Finset.disjoint_biUnion_right]
    intro s₂ hs₂
    exact hdisj_pair hl1 hln1 (Finset.mem_range.mp hs₁) hl2 hln2 (Finset.mem_range.mp hs₂)
      (Or.inl hne)

/-- Repaired Corollary 5.6 (`cor:Delta-1`, `main.tex:983-986`): for $n \ge 1$ and $k \ge 3$, the
number of vertices of $\Pi_{n,k}$ having degree $\Delta(\Pi_{n,k}) - 1 = 2n - 1$ is
$n (k - 2)^{n - 1} + \sum_{\ell = 1}^{n} (n - \ell + 1) (k - 2)^{n - \ell}$. -/
theorem card_degree_eq_maxDegree_sub_one {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    (Finset.univ.filter fun t : KPellString n k =>
      (kPellGraph n k).degree t = (kPellGraph n k).maxDegree - 1).card =
      n * (k - 2) ^ (n - 1) +
        ∑ l ∈ Finset.Icc 1 n, (n - l + 1) * (k - 2) ^ (n - l) := by
  have hsplit :
      (Finset.univ.filter fun t : KPellString n k =>
        (kPellGraph n k).degree t = (kPellGraph n k).maxDegree - 1) =
      (Finset.univ.filter fun t : KPellString n k =>
        countLetter t.1 ⟨0, by omega⟩ = 1 ∧
        countLetter t.1 ⟨k, Nat.lt_succ_self k⟩ = 0 ∧
        countRuns t.1 ⟨k - 1, by omega⟩ = 0) ∪
      (Finset.univ.filter fun t : KPellString n k =>
        countLetter t.1 ⟨0, by omega⟩ = 0 ∧
        countLetter t.1 ⟨k, Nat.lt_succ_self k⟩ = 0 ∧
        countRuns t.1 ⟨k - 1, by omega⟩ = 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      maxDegree_kPellGraph hk]
    have hdef := degree_kPellGraph_deficit hk t
    rcases even_countLetter_k t with ⟨m, hm⟩
    omega
  rw [hsplit, Finset.card_union_of_disjoint]
  · rw [card_degree_sub_one_type1 hk, card_degree_sub_one_type2 hk]
  · rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega

/-- Concrete counterexample to the literal formula stated in Corollary 5.6 (`cor:Delta-1`,
`main.tex:983-986`) of `arXiv:2307.13317v2` (which swaps base and exponent, writing
$(n - 1)^{k - 2}$ and $(n - \ell)^{k - 2}$ instead of $(k - 2)^{n - 1}$ and $(k - 2)^{n - \ell}$):
for $n = 2$ and $k = 3$, the true count is $5$ while the literal formula evaluates to $4$. -/
theorem cor_Delta_sub_one_counterexample :
    let n := 2
    let k := 3
    1 ≤ n ∧ 3 ≤ k ∧
    (Finset.univ.filter fun t : KPellString n k =>
      (kPellGraph n k).degree t = (kPellGraph n k).maxDegree - 1).card ≠
      n * (n - 1) ^ (k - 2) +
        ∑ l ∈ Finset.Icc 1 n, (n - l + 1) * (n - l) ^ (k - 2) := by
  refine ⟨by omega, by omega, ?_⟩
  rw [card_degree_eq_maxDegree_sub_one (by omega) (by omega)]
  decide

/-- Concrete value for the $n = 2, k = 3$ counterexample: the actual count is $5$. -/
theorem card_degree_eq_maxDegree_sub_one_two_three :
    (Finset.univ.filter fun t : KPellString 2 3 =>
      (kPellGraph 2 3).degree t = (kPellGraph 2 3).maxDegree - 1).card = 5 := by
  rw [card_degree_eq_maxDegree_sub_one (by omega) (by omega)]
  decide

/-- Negation of the literal universally quantified formula in Corollary 5.6 (`cor:Delta-1`,
`main.tex:983-986`) of `arXiv:2307.13317v2`. -/
theorem not_cor_Delta_sub_one_literal :
    ¬ ∀ n ≥ 1, ∀ k ≥ 3,
      (Finset.univ.filter fun t : KPellString n k =>
        (kPellGraph n k).degree t = (kPellGraph n k).maxDegree - 1).card =
        n * (n - 1) ^ (k - 2) +
          ∑ l ∈ Finset.Icc 1 n, (n - l + 1) * (n - l) ^ (k - 2) := by
  intro hall
  rcases cor_Delta_sub_one_counterexample with ⟨h1, h2, hne⟩
  exact hne (hall 2 h1 3 h2)

end Papers.arxiv_2307_13317
