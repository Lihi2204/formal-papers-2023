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

public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import Papers.arxiv_2307_13317.Defs
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Basic Properties of Generalized Pell Graphs

This module formalizes the edge count recurrence, the generating function for the number of edges
(Proposition 3.1, `prop:gf-edges`, `main.tex:447-454`), the closed-form convolution formula for
the number of edges (Proposition 3.2, `main.tex:475-480`), and the existence of a Hamiltonian
path (Proposition 3.3, `prop:hamiltonian-path`, `main.tex:510-513`) for generalized Pell graphs
$\Pi_{n,k}$ from `arXiv:2307.13317v2`, using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

private theorem consLetter_eq_iff {n k : ℕ} {a b : Fin k} {u v : KPellString n k} :
    consLetter a u = consLetter b v ↔ a = b ∧ u = v :=
  ⟨fun h => Prod.mk.inj (@consLetter_injective n k (a, u) (b, v) h),
   by rintro ⟨rfl, rfl⟩; rfl⟩

private theorem kFib_toNat_add_two (k n : ℕ) :
    (LinearRecurrence.kFib (k : ℤ) (n + 2)).toNat =
      k * (LinearRecurrence.kFib (k : ℤ) (n + 1)).toNat +
        (LinearRecurrence.kFib (k : ℤ) n).toNat := by
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  apply (Nat.cast_inj (R := ℤ)).mp
  push_cast
  rw [Int.toNat_of_nonneg (LinearRecurrence.kFib_nonneg hk0 _),
    Int.toNat_of_nonneg (LinearRecurrence.kFib_nonneg hk0 _),
    Int.toNat_of_nonneg (LinearRecurrence.kFib_nonneg hk0 _),
    LinearRecurrence.kFib_add_two]

/-! ### 1. Degree Decomposition and Edge Count Recurrence -/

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
      · refine Finset.card_eq_one.mpr ⟨⟨a.val - 1, by omega⟩, by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro b _; omega
    · split_ifs with hk
      · refine Finset.card_eq_one.mpr ⟨⟨a.val + 1, hk⟩, by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro b _; have := b.isLt; omega
  · rw [Finset.disjoint_left]; intro b hb1 hb2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2; omega

private theorem sum_fin_pos_indicator (k : ℕ) :
    ∑ a : Fin k, (if 0 < a.val then 1 else 0) = k - 1 := by
  rw [Finset.sum_boole, Nat.cast_id]
  cases k with
  | zero => simp
  | succ m =>
    have hfilt : (Finset.univ.filter fun a : Fin (m + 1) => 0 < a.val) =
        Finset.univ.erase (0 : Fin (m + 1)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
        Fin.ext_iff, Fin.val_zero]
      omega
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private theorem sum_fin_lt_pred_indicator (k : ℕ) :
    ∑ a : Fin k, (if a.val + 1 < k then 1 else 0) = k - 1 := by
  rw [Finset.sum_boole, Nat.cast_id]
  cases k with
  | zero => simp
  | succ m =>
    have hfilt : (Finset.univ.filter fun a : Fin (m + 1) => a.val + 1 < m + 1) =
        Finset.univ.erase (Fin.last m) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
        Fin.ext_iff, Fin.val_last]
      have := a.isLt; omega
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private theorem sum_kPellString_add_two {n k : ℕ} (f : KPellString (n + 2) k → ℕ) :
    ∑ w : KPellString (n + 2) k, f w =
      (∑ a : Fin k, ∑ u : KPellString (n + 1) k, f (consLetter a u)) +
        ∑ v : KPellString n k, f (consKK v) := by
  rw [← Equiv.sum_comp (kPellStringDecompEquiv n k).symm f, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp

private theorem card_filter_kPellString_add_two {n k : ℕ} (P : KPellString (n + 2) k → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun p : Fin k × KPellString (n + 1) k => P (consLetter p.1 p.2)).card +
        (Finset.univ.filter fun v : KPellString n k => P (consKK v)).card := by
  simp only [Finset.card_filter]
  rw [← Equiv.sum_comp (kPellStringDecompEquiv n k).symm, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun ⟨a, u⟩ _ => ?_; simp
  · refine Finset.sum_congr rfl fun v _ => ?_; simp

private theorem degree_kPellGraph_eq_card_filter {n k : ℕ} (w : KPellString n k) :
    (kPellGraph n k).degree w = (Finset.univ.filter fun x => (kPellGraph n k).Adj w x).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]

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
        · intro ⟨b, v⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ,
          true_and] at hp ⊢; exact hp.1
        · intro ⟨b₁, v₁⟩ h1 ⟨b₂, v₂⟩ h2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Prod.ext heq (h1.2.symm.trans h2.2)
        · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact ⟨(b, u), by simp [hb], rfl⟩
      have hB :
          (Finset.univ.filter fun p : Fin k × KPellString (n + 1) k =>
            a = p.1 ∧ (kPellGraph (n + 1) k).Adj u p.2).card =
          (kPellGraph (n + 1) k).degree u := by
        rw [degree_kPellGraph_eq_card_filter]
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro ⟨b, v⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ,
          true_and] at hp ⊢; exact hp.2
        · intro ⟨b₁, v₁⟩ h1 ⟨b₂, v₂⟩ h2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Prod.ext (h1.1.symm.trans h2.1) heq
        · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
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

/-- The $0$-th generalized Pell graph $\Pi_{0,k}$ has $0$ edges. -/
theorem card_edgeFinset_kPellGraph_zero (k : ℕ) :
    (kPellGraph 0 k).edgeFinset.card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he
    have huv : u = v := (kPellStringZeroEquiv k).injective rfl
    rw [huv] at he
    exact (kPellGraph 0 k).loopless.irrefl v he

/-- The $1$-st generalized Pell graph $\Pi_{1,k} \cong P_k$ has $k - 1$ edges. -/
theorem card_edgeFinset_kPellGraph_one (k : ℕ) :
    (kPellGraph 1 k).edgeFinset.card = k - 1 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (kPellGraph 1 k)
  have hdeg : ∀ u : KPellString 1 k,
      (kPellGraph 1 k).degree u =
        (if 0 < (kPellStringOneEquiv k u).val then 1 else 0) +
        (if (kPellStringOneEquiv k u).val + 1 < k then 1 else 0) := by
    intro u
    rw [degree_kPellGraph_eq_card_filter, ← card_fin_pathNeighbors k (kPellStringOneEquiv k u)]
    refine Finset.card_bij (fun v _ => kPellStringOneEquiv k v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hadj : (SimpleGraph.pathGraph k).Adj (kPellGraphOneIsoPathGraph k u)
          (kPellGraphOneIsoPathGraph k v) := (kPellGraphOneIsoPathGraph k).map_rel_iff.mpr hv
      simpa [SimpleGraph.pathGraph_adj] using hadj
    · intro v₁ _ v₂ _ heq
      exact (kPellStringOneEquiv k).injective heq
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨(kPellStringOneEquiv k).symm b, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hadj : (SimpleGraph.pathGraph k).Adj (kPellGraphOneIsoPathGraph k u)
          (kPellGraphOneIsoPathGraph k ((kPellStringOneEquiv k).symm b)) := by
        simpa [SimpleGraph.pathGraph_adj] using hb
      exact (kPellGraphOneIsoPathGraph k).map_rel_iff.mp hadj
  have htot : ∑ u : KPellString 1 k, (kPellGraph 1 k).degree u = 2 * (k - 1) := by
    simp_rw [hdeg]
    rw [Equiv.sum_comp (kPellStringOneEquiv k) (fun a : Fin k =>
      (if 0 < a.val then 1 else 0) + (if a.val + 1 < k then 1 else 0))]
    rw [Finset.sum_add_distrib, sum_fin_pos_indicator, sum_fin_lt_pred_indicator]
    omega
  omega

/-- Edge count recurrence for $\Pi_{n+2,k}$ from the fundamental decomposition:
$|E(\Pi_{n+2,k})| = k |E(\Pi_{n+1,k})| + |E(\Pi_{n,k})| + (k - 1) F_{n+2,k} + F_{n+1,k}$. -/
theorem card_edgeFinset_kPellGraph_add_two (n k : ℕ) (hk : 2 ≤ k) :
    (kPellGraph (n + 2) k).edgeFinset.card =
      k * (kPellGraph (n + 1) k).edgeFinset.card + (kPellGraph n k).edgeFinset.card +
        (k - 1) * (LinearRecurrence.kFib (k : ℤ) (n + 2)).toNat +
        (LinearRecurrence.kFib (k : ℤ) (n + 1)).toNat := by
  have hsum2 := SimpleGraph.sum_degrees_eq_twice_card_edges (kPellGraph (n + 2) k)
  have hsum1 := SimpleGraph.sum_degrees_eq_twice_card_edges (kPellGraph (n + 1) k)
  have hsum0 := SimpleGraph.sum_degrees_eq_twice_card_edges (kPellGraph n k)
  rw [sum_kPellString_add_two] at hsum2
  simp_rw [degree_kPellGraph_consLetter, degree_kPellGraph_consKK (by omega : 1 ≤ k)] at hsum2
  have h1 :
      ∑ a : Fin k, ∑ u : KPellString (n + 1) k,
        ((kPellGraph (n + 1) k).degree u + (if 0 < a.val then 1 else 0) +
          (if a.val + 1 < k then 1 else 0) +
          (if a.val + 1 = k ∧ (u.1 0).val + 1 = k then 1 else 0)) =
      k * (2 * (kPellGraph (n + 1) k).edgeFinset.card) +
        2 * ((k - 1) * (LinearRecurrence.kFib (k : ℤ) (n + 2)).toNat) +
        (LinearRecurrence.kFib (k : ℤ) (n + 1)).toNat := by
    simp_rw [Finset.sum_add_distrib]
    have hdeg_part :
        ∑ _a : Fin k, ∑ u : KPellString (n + 1) k, (kPellGraph (n + 1) k).degree u =
        k * (2 * (kPellGraph (n + 1) k).edgeFinset.card) := by
      rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hpos_part :
        ∑ a : Fin k, ∑ _u : KPellString (n + 1) k, (if 0 < a.val then 1 else 0) =
        (k - 1) * (LinearRecurrence.kFib (k : ℤ) (n + 2)).toNat := by
      simp_rw [Finset.sum_const, Finset.card_univ, card_kPellString, smul_eq_mul]
      rw [← Finset.mul_sum, sum_fin_pos_indicator, mul_comm]
    have hlt_part :
        ∑ a : Fin k, ∑ _u : KPellString (n + 1) k, (if a.val + 1 < k then 1 else 0) =
        (k - 1) * (LinearRecurrence.kFib (k : ℤ) (n + 2)).toNat := by
      simp_rw [Finset.sum_const, Finset.card_univ, card_kPellString, smul_eq_mul]
      rw [← Finset.mul_sum, sum_fin_lt_pred_indicator, mul_comm]
    have hlink_part :
        ∑ a : Fin k, ∑ u : KPellString (n + 1) k,
          (if a.val + 1 = k ∧ (u.1 0).val + 1 = k then 1 else 0) =
          (LinearRecurrence.kFib (k : ℤ) (n + 1)).toNat := by
      let aLast : Fin k := ⟨k - 1, by omega⟩
      rw [Finset.sum_eq_single aLast]
      · have hfilt :
            ∑ u : KPellString (n + 1) k,
              (if aLast.val + 1 = k ∧ (u.1 0).val + 1 = k then 1 else 0) =
            (Finset.univ.filter fun u : KPellString (n + 1) k => (u.1 0).val + 1 = k).card := by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, aLast]
          omega
        rw [hfilt, ← card_kPellString n k, ← Finset.card_univ]
        symm
        refine Finset.card_bij (fun v _ => consLetter aLast v) ?_ ?_ ?_
        · intro v _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, consLetter_val_zero, aLast]
          omega
        · intro v₁ _ v₂ _ heq
          exact (consLetter_eq_iff.mp heq).2
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hlt : (u.1 0).val < k := by omega
          let v : KPellString n k := ⟨fun i => u.1 i.succ, by
            have hw := (isKPellWord_iff u.1).mp u.2
            rw [List.ofFn_succ, isKPellList_cons_of_lt hlt] at hw
            exact (isKPellWord_iff _).mpr hw⟩
          refine ⟨v, Finset.mem_univ _, ?_⟩
          apply Subtype.ext; funext i
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · apply Fin.ext; simp only [consLetter_val_zero, aLast]; omega
          · simp [v]
      · intro a _ ha
        refine Finset.sum_eq_zero fun u _ => ?_
        have hne : a.val + 1 ≠ k := fun h => ha (Fin.ext (by dsimp [aLast]; omega))
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hdeg_part, hpos_part, hlt_part, hlink_part]
    omega
  have h2 :
      ∑ v : KPellString n k, ((kPellGraph n k).degree v + 1) =
      2 * (kPellGraph n k).edgeFinset.card + (LinearRecurrence.kFib (k : ℤ) (n + 1)).toNat := by
    rw [Finset.sum_add_distrib, hsum0, Finset.sum_const, Finset.card_univ, card_kPellString,
      smul_eq_mul, mul_one]
  rw [h1, h2] at hsum2
  have hmul : k * (2 * (kPellGraph (n + 1) k).edgeFinset.card) =
      2 * (k * (kPellGraph (n + 1) k).edgeFinset.card) := by ring
  omega

/-- Edge count recurrence in $\mathbb{Z}$ using the $k$-Fibonacci recurrence:
$|E(\Pi_{n+2,k})| = k |E(\Pi_{n+1,k})| + |E(\Pi_{n,k})| + F_{n+3,k} - F_{n+2,k}$. -/
theorem card_edgeFinset_kPellGraph_add_two_sub (n k : ℕ) (hk : 2 ≤ k) :
    ((kPellGraph (n + 2) k).edgeFinset.card : ℤ) =
      (k : ℤ) * ((kPellGraph (n + 1) k).edgeFinset.card : ℤ) +
        ((kPellGraph n k).edgeFinset.card : ℤ) +
        LinearRecurrence.kFib (k : ℤ) (n + 3) - LinearRecurrence.kFib (k : ℤ) (n + 2) := by
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  have hsub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hrecZ : ((kPellGraph (n + 2) k).edgeFinset.card : ℤ) =
      (k : ℤ) * ((kPellGraph (n + 1) k).edgeFinset.card : ℤ) +
        ((kPellGraph n k).edgeFinset.card : ℤ) +
        ((k - 1 : ℕ) : ℤ) * ((LinearRecurrence.kFib (k : ℤ) (n + 2)).toNat : ℤ) +
        ((LinearRecurrence.kFib (k : ℤ) (n + 1)).toNat : ℤ) := by
    exact_mod_cast card_edgeFinset_kPellGraph_add_two n k hk
  rw [hsub, Int.toNat_of_nonneg (LinearRecurrence.kFib_nonneg hk0 _),
    Int.toNat_of_nonneg (LinearRecurrence.kFib_nonneg hk0 _)] at hrecZ
  have hfibZ := LinearRecurrence.kFib_add_two (k : ℤ) (n + 1)
  linarith

/-! ### 2. Generating Function for the Number of Edges (Proposition 3.1) -/

/-- The formal generating function $\sum_{n \ge 0} |E(\Pi_{n,k})| t^n$ in `PowerSeries ℤ`. -/
noncomputable def kPellEdgeGF (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((kPellGraph n k).edgeFinset.card : ℤ)

@[simp] theorem coeff_kPellEdgeGF (k n : ℕ) :
    PowerSeries.coeff n (kPellEdgeGF k) = ((kPellGraph n k).edgeFinset.card : ℤ) := by
  simp [kPellEdgeGF]

private theorem X_mul_denom_mul_kPellEdgeGF {k : ℕ} (hk : 2 ≤ k) :
    PowerSeries.X *
      ((1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2) * kPellEdgeGF k) =
    (1 - PowerSeries.X) * kFibGF k - PowerSeries.X := by
  ext n
  have hlhs :
      PowerSeries.X *
        ((1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2) * kPellEdgeGF k) =
      PowerSeries.X * kPellEdgeGF k -
        PowerSeries.C (k : ℤ) * (PowerSeries.X * (PowerSeries.X * kPellEdgeGF k)) -
        PowerSeries.X * (PowerSeries.X * (PowerSeries.X * kPellEdgeGF k)) := by ring
  have hrhs :
      (1 - PowerSeries.X) * kFibGF k - PowerSeries.X =
      kFibGF k - PowerSeries.X * kFibGF k - PowerSeries.X := by ring
  rw [hlhs, hrhs, map_sub, map_sub, map_sub, map_sub, PowerSeries.coeff_C_mul]
  match n with
  | 0 => simp [PowerSeries.coeff_zero_X_mul]
  | 1 =>
    simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
      card_edgeFinset_kPellGraph_zero]
  | 2 =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_X]
    simp only [coeff_kPellEdgeGF, coeff_kFibGF, card_edgeFinset_kPellGraph_one,
      card_edgeFinset_kPellGraph_zero, LinearRecurrence.kFib_two]
    have hsub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    simp [hsub]
  | m + 3 =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
    simp only [coeff_kPellEdgeGF, coeff_kFibGF, show m + 3 ≠ 1 by omega, ↓reduceIte, sub_zero]
    have hrec := card_edgeFinset_kPellGraph_add_two_sub m k hk
    linarith

/-- Generating function identity for the number of edges in $\Pi_{n,k}$ (Proposition 3.1,
`prop:gf-edges`, `main.tex:447-454`): $(1 - kt - t^2)^2 E(t) = (k - 1 + t) t$. -/
theorem kPellEdgeGF_mul_denom_sq {k : ℕ} (hk : 2 ≤ k) :
    (1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2) ^ 2 * kPellEdgeGF k =
      (PowerSeries.C ((k : ℤ) - 1) + PowerSeries.X) * PowerSeries.X := by
  set D : PowerSeries ℤ := 1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2
  have hmul : PowerSeries.X * (D ^ 2 * kPellEdgeGF k) =
      PowerSeries.X * ((PowerSeries.C ((k : ℤ) - 1) + PowerSeries.X) * PowerSeries.X) := by
    calc PowerSeries.X * (D ^ 2 * kPellEdgeGF k)
        = D * (PowerSeries.X * (D * kPellEdgeGF k)) := by ring
      _ = D * ((1 - PowerSeries.X) * kFibGF k - PowerSeries.X) := by
          rw [X_mul_denom_mul_kPellEdgeGF hk]
      _ = (1 - PowerSeries.X) * (D * kFibGF k) - D * PowerSeries.X := by ring
      _ = (1 - PowerSeries.X) * PowerSeries.X - D * PowerSeries.X := by
          rw [kFibGF_mul_denom k]
      _ = PowerSeries.X * ((PowerSeries.C ((k : ℤ) - 1) + PowerSeries.X) * PowerSeries.X) := by
          simp only [D, map_sub, map_one]; ring
  ext n
  have h := congrArg (PowerSeries.coeff (n + 1)) hmul
  simpa only [PowerSeries.coeff_succ_X_mul] using h

/-- Explicit rational generating function for the number of edges in $\Pi_{n,k}$
(Proposition 3.1, `prop:gf-edges`, `main.tex:447-454`). -/
theorem kPellEdgeGF_eq {k : ℕ} (hk : 2 ≤ k) :
    kPellEdgeGF k =
      ((PowerSeries.C ((k : ℤ) - 1) + PowerSeries.X) * PowerSeries.X) *
        Ring.inverse ((1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2) ^ 2) := by
  set D : PowerSeries ℤ := 1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2
  have hunit : IsUnit (D ^ 2) := (isUnit_kFibDenom k).pow 2
  have hinv : D ^ 2 * Ring.inverse (D ^ 2) = 1 := Ring.mul_inverse_cancel _ hunit
  calc kPellEdgeGF k
      = (D ^ 2 * kPellEdgeGF k) * Ring.inverse (D ^ 2) := by
          rw [mul_right_comm, hinv, one_mul]
    _ = ((PowerSeries.C ((k : ℤ) - 1) + PowerSeries.X) * PowerSeries.X) *
          Ring.inverse (D ^ 2) := by
          rw [kPellEdgeGF_mul_denom_sq hk]

/-! ### 3. Closed-Form Edge Count (Proposition 3.2) -/

/-- Closed-form convolution formula for the number of edges in $\Pi_{n,k}$ over $\mathbb{Z}$
(Proposition 3.2, `main.tex:475-480`). -/
theorem card_edgeFinset_kPellGraph_eq_sum_int (n k : ℕ) (hk : 2 ≤ k) :
    ((kPellGraph n k).edgeFinset.card : ℤ) =
      ∑ i ∈ Finset.range (n + 1),
        LinearRecurrence.kFib (k : ℤ) i *
          (LinearRecurrence.kFib (k : ℤ) (n - i + 2) -
            LinearRecurrence.kFib (k : ℤ) (n - i + 1)) := by
  set D : PowerSeries ℤ := 1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2
  have hunit : IsUnit (D ^ 2) := (isUnit_kFibDenom k).pow 2
  have hseries :
      PowerSeries.X * kPellEdgeGF k =
        (PowerSeries.C ((k : ℤ) - 1) + PowerSeries.X) * (kFibGF k * kFibGF k) := by
    apply hunit.mul_left_cancel
    calc D ^ 2 * (PowerSeries.X * kPellEdgeGF k)
        = PowerSeries.X * (D ^ 2 * kPellEdgeGF k) := by ring
      _ = PowerSeries.X * ((PowerSeries.C ((k : ℤ) - 1) + PowerSeries.X) * PowerSeries.X) := by
          rw [kPellEdgeGF_mul_denom_sq hk]
      _ = (PowerSeries.C ((k : ℤ) - 1) + PowerSeries.X) * (PowerSeries.X * PowerSeries.X) := by
          ring
      _ = (PowerSeries.C ((k : ℤ) - 1) + PowerSeries.X) *
            ((D * kFibGF k) * (D * kFibGF k)) := by
          rw [kFibGF_mul_denom k]
      _ = D ^ 2 * ((PowerSeries.C ((k : ℤ) - 1) + PowerSeries.X) *
            (kFibGF k * kFibGF k)) := by ring
  have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hseries
  rw [PowerSeries.coeff_succ_X_mul, coeff_kPellEdgeGF, add_mul, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at hcoeff
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (kFibGF k) * PowerSeries.coeff j (kFibGF k)) (n + 1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (kFibGF k) * PowerSeries.coeff j (kFibGF k)) n] at hcoeff
  rw [Finset.sum_range_succ] at hcoeff
  simp only [coeff_kFibGF, Nat.sub_self, LinearRecurrence.kFib_zero, mul_zero, add_zero] at hcoeff
  rw [hcoeff, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hidx1 : n + 1 - i = n - i + 1 := by omega
  have hfibZ := LinearRecurrence.kFib_add_two (k : ℤ) (n - i)
  rw [hidx1, hfibZ]
  ring

/-- Closed-form convolution formula for the number of edges in $\Pi_{n,k}$ over $\mathbb{N}$
(Proposition 3.2, `main.tex:475-480`). -/
theorem card_edgeFinset_kPellGraph_eq_sum (n k : ℕ) (hk : 2 ≤ k) :
    (kPellGraph n k).edgeFinset.card =
      ∑ i ∈ Finset.range (n + 1),
        (LinearRecurrence.kFib (k : ℤ) i).toNat *
          ((LinearRecurrence.kFib (k : ℤ) (n - i + 2)).toNat -
            (LinearRecurrence.kFib (k : ℤ) (n - i + 1)).toNat) := by
  have hint := card_edgeFinset_kPellGraph_eq_sum_int n k hk
  apply (Nat.cast_inj (R := ℤ)).mp
  rw [hint, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  have h1 := LinearRecurrence.kFib_nonneg hk0 i
  have h2 := LinearRecurrence.kFib_nonneg hk0 (n - i + 1)
  have h3 := LinearRecurrence.kFib_nonneg hk0 (n - i + 2)
  have hle : (LinearRecurrence.kFib (k : ℤ) (n - i + 1)).toNat ≤
      (LinearRecurrence.kFib (k : ℤ) (n - i + 2)).toNat := by
    rw [kFib_toNat_add_two]; nlinarith
  rw [Nat.cast_mul, Nat.cast_sub hle, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h3,
    Int.toNat_of_nonneg h2]

/-! ### 4. Hamiltonian Path in $\Pi_{n,k}$ (Proposition 3.3) -/

private def IsHamList (n k : ℕ) (L : List (KPellString n k)) : Prop :=
  L.Nodup ∧ L.length = Fintype.card (KPellString n k) ∧ L.IsChain (kPellGraph n k).Adj

private theorem exists_walk_of_isChain {V : Type*} {G : SimpleGraph V}
    (L : List V) (hne : L ≠ []) (hch : L.IsChain G.Adj) :
    ∃ p : G.Walk (L.head hne) (L.getLast hne), p.support = L := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | cons y ys =>
      have hxy : G.Adj x y := (List.isChain_cons_cons.mp hch).1
      rcases ih (List.cons_ne_nil y ys) (List.isChain_cons_cons.mp hch).2 with ⟨p, hp⟩
      exact ⟨SimpleGraph.Walk.cons hxy p, by change x :: p.support = x :: y :: ys; rw [hp]⟩

private theorem hasHamiltonianPath_of_isHamList {n k : ℕ} {L : List (KPellString n k)}
    (hL : IsHamList n k L) (hne : L ≠ []) :
    (kPellGraph n k).HasHamiltonianPath := by
  rcases hL with ⟨hnodup, hlen, hch⟩
  rcases exists_walk_of_isChain L hne hch with ⟨p, hp⟩
  rw [SimpleGraph.hasHamiltonianPath_def]
  refine ⟨L.head hne, L.getLast hne, p, fun w => ?_⟩
  rw [hp]
  have huniv : L.toFinset = Finset.univ :=
    Finset.eq_univ_of_card L.toFinset (by rw [List.toFinset_card_of_nodup hnodup, hlen])
  have hmem : w ∈ L := by rw [← List.mem_toFinset, huniv]; exact Finset.mem_univ w
  convert List.count_eq_one_of_mem hnodup hmem

private theorem isChain_append_of_adj {V : Type*} {R : V → V → Prop}
    {L₁ L₂ : List V} (h1 : L₁.IsChain R) (h2 : L₂.IsChain R)
    (hlink : ∀ (hne1 : L₁ ≠ []) (hne2 : L₂ ≠ []), R (L₁.getLast hne1) (L₂.head hne2)) :
    (L₁ ++ L₂).IsChain R := by
  induction L₁ with
  | nil => simpa using h2
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases L₂ with
      | nil => simp
      | cons y ys =>
        rw [List.singleton_append, List.isChain_cons_cons]
        exact ⟨hlink (List.cons_ne_nil _ _) (List.cons_ne_nil _ _), h2⟩
    | cons x' xs' =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      refine ⟨(List.isChain_cons_cons.mp h1).1, ?_⟩
      apply ih (List.isChain_cons_cons.mp h1).2
      intro _ hne2
      simpa using hlink (List.cons_ne_nil _ _) hne2

private theorem isChain_reverse_symm {V : Type*} {G : SimpleGraph V}
    {L : List V} (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj :=
  (List.isChain_reverse.mpr h).imp fun _ _ hab => G.symm.symm _ _ hab

private theorem isChain_map_consKK {n k : ℕ} {L : List (KPellString n k)}
    (h : L.IsChain (kPellGraph n k).Adj) :
    (L.map consKK).IsChain (kPellGraph (n + 2) k).Adj := by
  rw [List.isChain_map]
  exact h.imp fun u v huv => (consKK_adj_consKK_iff u v).mpr huv

private theorem isChain_prefix_of_append {V : Type*} {R : V → V → Prop}
    {A B : List V} (h : (A ++ B).IsChain R) : A.IsChain R := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
      exact List.isChain_cons_cons.mpr ⟨h.1, ih h.2⟩

private theorem isChain_suffix_of_append {V : Type*} {R : V → V → Prop}
    {A B : List V} (h : (A ++ B).IsChain R) : B.IsChain R := by
  induction A with
  | nil => simpa using h
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases B with
      | nil => simp
      | cons _ _ => exact (List.isChain_cons_cons.mp h).2
    | cons _ _ => exact ih (List.isChain_cons_cons.mp h).2

/-- Single column traversal of `Fin k × {c}`, going up (`down = false`) or down (`down = true`). -/
private def colList {m : ℕ} (k : ℕ) (down : Bool) (c : KPellString (m + 1) k) :
    List (KPellString (m + 2) k) :=
  let up := List.ofFn fun a : Fin k => consLetter a c
  if down then up.reverse else up

private theorem colList_length {m : ℕ} (k : ℕ) (down : Bool) (c : KPellString (m + 1) k) :
    (colList k down c).length = k := by
  cases down <;> simp [colList]

private theorem mem_colList_iff {m : ℕ} (k : ℕ) (down : Bool) (c : KPellString (m + 1) k)
    (x : KPellString (m + 2) k) :
    x ∈ colList k down c ↔ ∃ a : Fin k, x = consLetter a c := by
  cases down <;> simp only [colList, ↓reduceIte, Bool.false_eq_true, List.mem_reverse,
    List.mem_ofFn, eq_comm]

private theorem colList_nodup {m : ℕ} (k : ℕ) (down : Bool) (c : KPellString (m + 1) k) :
    (colList k down c).Nodup := by
  have hup : (List.ofFn fun a : Fin k => consLetter a c).Nodup := by
    rw [List.nodup_ofFn]
    intro a b h; exact (consLetter_eq_iff.mp h).1
  cases down
  · simpa [colList] using hup
  · simpa [colList] using List.nodup_reverse.mpr hup

private theorem colList_isChain {m : ℕ} (k : ℕ) (down : Bool) (c : KPellString (m + 1) k) :
    (colList k down c).IsChain (kPellGraph (m + 2) k).Adj := by
  have hup : (List.ofFn fun a : Fin k => consLetter a c).IsChain (kPellGraph (m + 2) k).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp [consLetter_adj_consLetter_iff]
  cases down
  · simpa [colList] using hup
  · simpa [colList] using isChain_reverse_symm hup

private theorem colList_ne_nil {m : ℕ} {k : ℕ} (hk : 1 ≤ k) (down : Bool)
    (c : KPellString (m + 1) k) : colList k down c ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [colList_length, List.length_nil] at this
  omega

private theorem colList_head {m : ℕ} {k : ℕ} (hk : 1 ≤ k) (down : Bool)
    (c : KPellString (m + 1) k) :
    (colList k down c).head (colList_ne_nil hk down c) =
      consLetter (if down then ⟨k - 1, by omega⟩ else ⟨0, by omega⟩) c := by
  cases down
  · rw [List.head_eq_getElem]; simp [colList]
  · simp only [colList, ↓reduceIte, List.head_reverse, List.getLast_eq_getElem, List.length_ofFn,
      List.getElem_ofFn]

private theorem colList_getLast {m : ℕ} {k : ℕ} (hk : 1 ≤ k) (down : Bool)
    (c : KPellString (m + 1) k) :
    (colList k down c).getLast (colList_ne_nil hk down c) =
      consLetter (if down then ⟨0, by omega⟩ else ⟨k - 1, by omega⟩) c := by
  cases down
  · rw [List.getLast_eq_getElem]; simp [colList]
  · simp only [colList, ↓reduceIte, List.getLast_reverse, List.head_eq_getElem, List.getElem_ofFn]

private def colSnake {m : ℕ} (k : ℕ) :
    Bool → List (KPellString (m + 1) k) → List (KPellString (m + 2) k)
  | _, [] => []
  | down, c :: cs => colList k down c ++ colSnake k (!down) cs

private theorem colSnake_length {m : ℕ} (k : ℕ) (down : Bool)
    (cols : List (KPellString (m + 1) k)) :
    (colSnake k down cols).length = k * cols.length := by
  induction cols generalizing down with
  | nil => simp [colSnake]
  | cons c cs ih =>
    simp only [colSnake, List.length_append, colList_length, ih, List.length_cons]
    ring

private theorem mem_colSnake_iff {m : ℕ} (k : ℕ) (down : Bool)
    (cols : List (KPellString (m + 1) k)) (x : KPellString (m + 2) k) :
    x ∈ colSnake k down cols ↔ ∃ (a : Fin k) (c : KPellString (m + 1) k),
      c ∈ cols ∧ x = consLetter a c := by
  induction cols generalizing down with
  | nil => simp [colSnake]
  | cons c cs ih =>
    simp only [colSnake, List.mem_append, mem_colList_iff, ih, List.mem_cons]
    constructor
    · rintro (⟨a, rfl⟩ | ⟨a, c', hc', rfl⟩)
      · exact ⟨a, c, Or.inl rfl, rfl⟩
      · exact ⟨a, c', Or.inr hc', rfl⟩
    · rintro ⟨a, c', rfl | hc', rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨a, c', hc', rfl⟩

private theorem colSnake_nodup {m : ℕ} (k : ℕ) (down : Bool)
    {cols : List (KPellString (m + 1) k)} (hnd : cols.Nodup) :
    (colSnake k down cols).Nodup := by
  induction cols generalizing down with
  | nil => simp [colSnake]
  | cons c cs ih =>
    rw [List.nodup_cons] at hnd
    rw [colSnake, List.nodup_append]
    refine ⟨colList_nodup k down c, ih (!down) hnd.2, fun x hx1 y hy2 hxy => ?_⟩
    subst hxy
    rw [mem_colList_iff] at hx1
    rw [mem_colSnake_iff] at hy2
    rcases hx1 with ⟨a, rfl⟩
    rcases hy2 with ⟨b, c', hc', heq⟩
    exact hnd.1 ((consLetter_eq_iff.mp heq).2 ▸ hc')

private theorem colSnake_ne_nil {m : ℕ} {k : ℕ} (hk : 1 ≤ k) (down : Bool)
    {cols : List (KPellString (m + 1) k)} (hne : cols ≠ []) :
    colSnake k down cols ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [colSnake_length, List.length_nil] at hlen
  have hc : 0 < cols.length := List.length_pos_of_ne_nil hne
  have : 0 < k * cols.length := Nat.mul_pos (by omega) hc
  omega

private theorem colSnake_head {m : ℕ} {k : ℕ} (hk : 1 ≤ k) (down : Bool)
    {cols : List (KPellString (m + 1) k)} (hne : cols ≠ []) :
    (colSnake k down cols).head (colSnake_ne_nil hk down hne) =
      consLetter (if down then ⟨k - 1, by omega⟩ else ⟨0, by omega⟩) (cols.head hne) := by
  cases cols with
  | nil => exact (hne rfl).elim
  | cons c cs =>
    simp only [colSnake, List.head_append_of_ne_nil (colList_ne_nil hk down c), List.head_cons]
    exact colList_head hk down c

private theorem colSnake_cons {m : ℕ} (k : ℕ) (down : Bool) (c : KPellString (m + 1) k)
    (cs : List (KPellString (m + 1) k)) :
    colSnake k down (c :: cs) = colList k down c ++ colSnake k (!down) cs := rfl

private theorem colSnake_getLast {m : ℕ} {k : ℕ} (hk : 1 ≤ k) (down : Bool)
    {cols : List (KPellString (m + 1) k)} (hne : cols ≠ []) :
    (colSnake k down cols).getLast (colSnake_ne_nil hk down hne) =
      consLetter
        (if down == (cols.length % 2 == 0) then ⟨k - 1, by omega⟩ else ⟨0, by omega⟩)
        (cols.getLast hne) := by
  induction cols generalizing down with
  | nil => exact (hne rfl).elim
  | cons c cs ih =>
    cases cs with
    | nil =>
      have h1 : (colSnake k down [c]).getLast (colSnake_ne_nil hk down hne) =
          (colList k down c).getLast (colList_ne_nil hk down c) := by
        simp [colSnake]
      rw [h1, colList_getLast hk down c, List.getLast_singleton]
      cases down <;> simp
    | cons c' cs' =>
      have hne' : c' :: cs' ≠ [] := List.cons_ne_nil _ _
      have h1 : (colSnake k down (c :: c' :: cs')).getLast (colSnake_ne_nil hk down hne) =
          (colSnake k (!down) (c' :: cs')).getLast (colSnake_ne_nil hk (!down) hne') := by
        change (colList k down c ++ colSnake k (!down) (c' :: cs')).getLast _ = _
        exact List.getLast_append_of_ne_nil _ (colSnake_ne_nil hk (!down) hne')
      rw [h1, ih (!down) hne']
      have hbool : ((!down) == ((c' :: cs').length % 2 == 0)) =
          (down == ((c :: c' :: cs').length % 2 == 0)) := by
        simp only [List.length_cons]
        cases down <;> rcases Nat.mod_two_eq_zero_or_one (cs'.length + 1) with h | h <;>
          simp [h, Nat.add_mod]
      rw [hbool]; rfl

private theorem colSnake_isChain {m : ℕ} {k : ℕ} (hk : 1 ≤ k) (down : Bool)
    {cols : List (KPellString (m + 1) k)} (hch : cols.IsChain (kPellGraph (m + 1) k).Adj) :
    (colSnake k down cols).IsChain (kPellGraph (m + 2) k).Adj := by
  induction cols generalizing down with
  | nil => simp [colSnake]
  | cons c cs ih =>
    cases cs with
    | nil => simpa [colSnake] using colList_isChain k down c
    | cons c' cs' =>
      have hcc' : (kPellGraph (m + 1) k).Adj c c' := (List.isChain_cons_cons.mp hch).1
      have hch' : (c' :: cs').IsChain (kPellGraph (m + 1) k).Adj :=
        (List.isChain_cons_cons.mp hch).2
      rw [colSnake_cons]
      refine isChain_append_of_adj (colList_isChain k down c) (ih (!down) hch') ?_
      intro _ _
      rw [colList_getLast hk down c, colSnake_head hk (!down) (List.cons_ne_nil _ _)]
      cases down <;> simp [consLetter_adj_consLetter_iff, hcc']

/-- Zigzag traversal of `rows × {c1, c2}` alternating direction on each row. -/
private def rowZigzag {m k : ℕ} (c1 c2 : KPellString (m + 1) k) :
    Bool → List (Fin k) → List (KPellString (m + 2) k)
  | _, [] => []
  | fromRight, a :: as =>
    consLetter a (if fromRight then c2 else c1) ::
      consLetter a (if fromRight then c1 else c2) :: rowZigzag c1 c2 (!fromRight) as

private theorem rowZigzag_cons {m k : ℕ} (c1 c2 : KPellString (m + 1) k) (fromRight : Bool)
    (a : Fin k) (as : List (Fin k)) :
    rowZigzag c1 c2 fromRight (a :: as) =
      consLetter a (if fromRight then c2 else c1) ::
        consLetter a (if fromRight then c1 else c2) :: rowZigzag c1 c2 (!fromRight) as := rfl

private theorem rowZigzag_length {m k : ℕ} (c1 c2 : KPellString (m + 1) k)
    (fromRight : Bool) (rows : List (Fin k)) :
    (rowZigzag c1 c2 fromRight rows).length = 2 * rows.length := by
  induction rows generalizing fromRight with
  | nil => simp [rowZigzag]
  | cons a as ih => simp only [rowZigzag_cons, List.length_cons, ih]; omega

private theorem mem_rowZigzag_iff {m k : ℕ} (c1 c2 : KPellString (m + 1) k)
    (fromRight : Bool) (rows : List (Fin k)) (x : KPellString (m + 2) k) :
    x ∈ rowZigzag c1 c2 fromRight rows ↔
      ∃ a ∈ rows, x = consLetter a c1 ∨ x = consLetter a c2 := by
  induction rows generalizing fromRight with
  | nil => simp [rowZigzag]
  | cons a as ih =>
    cases fromRight <;>
      simp only [rowZigzag_cons, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
    · exact ⟨fun | Or.inl h => ⟨a, Or.inl rfl, Or.inl h⟩
                  | Or.inr (Or.inl h) => ⟨a, Or.inl rfl, Or.inr h⟩
                  | Or.inr (Or.inr ⟨b, hb, h⟩) => ⟨b, Or.inr hb, h⟩,
             fun | ⟨_, Or.inl rfl, Or.inl h⟩ => Or.inl h
                 | ⟨_, Or.inl rfl, Or.inr h⟩ => Or.inr (Or.inl h)
                 | ⟨b, Or.inr hb, h⟩ => Or.inr (Or.inr ⟨b, hb, h⟩)⟩
    · exact ⟨fun | Or.inl h => ⟨a, Or.inl rfl, Or.inr h⟩
                  | Or.inr (Or.inl h) => ⟨a, Or.inl rfl, Or.inl h⟩
                  | Or.inr (Or.inr ⟨b, hb, h⟩) => ⟨b, Or.inr hb, h⟩,
             fun | ⟨_, Or.inl rfl, Or.inl h⟩ => Or.inr (Or.inl h)
                 | ⟨_, Or.inl rfl, Or.inr h⟩ => Or.inl h
                 | ⟨b, Or.inr hb, h⟩ => Or.inr (Or.inr ⟨b, hb, h⟩)⟩

private theorem rowZigzag_nodup {m k : ℕ} {c1 c2 : KPellString (m + 1) k} (hne : c1 ≠ c2)
    (fromRight : Bool) {rows : List (Fin k)} (hnd : rows.Nodup) :
    (rowZigzag c1 c2 fromRight rows).Nodup := by
  induction rows generalizing fromRight with
  | nil => simp [rowZigzag]
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    cases fromRight <;>
      simp only [rowZigzag_cons, Bool.false_eq_true, ↓reduceIte, List.nodup_cons, List.mem_cons,
        mem_rowZigzag_iff]
    · exact ⟨fun | Or.inl h => hne (consLetter_eq_iff.mp h).2
                 | Or.inr ⟨_, hb, Or.inl h⟩ => hnd.1 ((consLetter_eq_iff.mp h).1 ▸ hb)
                 | Or.inr ⟨_, hb, Or.inr h⟩ => hnd.1 ((consLetter_eq_iff.mp h).1 ▸ hb),
             fun | ⟨_, hb, Or.inl h⟩ => hnd.1 ((consLetter_eq_iff.mp h).1 ▸ hb)
                 | ⟨_, hb, Or.inr h⟩ => hnd.1 ((consLetter_eq_iff.mp h).1 ▸ hb),
             ih true hnd.2⟩
    · exact ⟨fun | Or.inl h => hne (consLetter_eq_iff.mp h).2.symm
                 | Or.inr ⟨_, hb, Or.inl h⟩ => hnd.1 ((consLetter_eq_iff.mp h).1 ▸ hb)
                 | Or.inr ⟨_, hb, Or.inr h⟩ => hnd.1 ((consLetter_eq_iff.mp h).1 ▸ hb),
             fun | ⟨_, hb, Or.inl h⟩ => hnd.1 ((consLetter_eq_iff.mp h).1 ▸ hb)
                 | ⟨_, hb, Or.inr h⟩ => hnd.1 ((consLetter_eq_iff.mp h).1 ▸ hb),
             ih false hnd.2⟩

private theorem rowZigzag_ne_nil {m k : ℕ} (c1 c2 : KPellString (m + 1) k)
    (fromRight : Bool) {rows : List (Fin k)} (hne : rows ≠ []) :
    rowZigzag c1 c2 fromRight rows ≠ [] := by
  intro h; have := congrArg List.length h
  rw [rowZigzag_length, List.length_nil] at this
  have := List.length_pos_of_ne_nil hne; omega

private theorem rowZigzag_getLast {m k : ℕ} (c1 c2 : KPellString (m + 1) k)
    (fromRight : Bool) {rows : List (Fin k)} (hne : rows ≠ []) :
    (rowZigzag c1 c2 fromRight rows).getLast (rowZigzag_ne_nil c1 c2 fromRight hne) =
      consLetter (rows.getLast hne)
        (if fromRight == (rows.length % 2 == 0) then c2 else c1) := by
  induction rows generalizing fromRight with
  | nil => exact (hne rfl).elim
  | cons a as ih =>
    cases as with
    | nil => cases fromRight <;> simp [rowZigzag]
    | cons a' as' =>
      have hne' : a' :: as' ≠ [] := List.cons_ne_nil _ _
      have h1 : (rowZigzag c1 c2 fromRight (a :: a' :: as')).getLast
          (rowZigzag_ne_nil c1 c2 fromRight hne) =
          (rowZigzag c1 c2 (!fromRight) (a' :: as')).getLast
            (rowZigzag_ne_nil c1 c2 (!fromRight) hne') := by
        change (consLetter a (if fromRight then c2 else c1) ::
          consLetter a (if fromRight then c1 else c2) ::
          rowZigzag c1 c2 (!fromRight) (a' :: as')).getLast _ = _
        rw [List.getLast_cons (List.cons_ne_nil _ _),
          List.getLast_cons (rowZigzag_ne_nil c1 c2 (!fromRight) hne')]
      rw [h1, ih (!fromRight) hne']
      have hbool : ((!fromRight) == ((a' :: as').length % 2 == 0)) =
          (fromRight == ((a :: a' :: as').length % 2 == 0)) := by
        simp only [List.length_cons]
        cases fromRight <;> rcases Nat.mod_two_eq_zero_or_one (as'.length + 1) with h | h <;>
          simp [h, Nat.add_mod]
      rw [hbool]; rfl

private theorem rowZigzag_isChain {m k : ℕ} {c1 c2 : KPellString (m + 1) k}
    (hadj : (kPellGraph (m + 1) k).Adj c1 c2) (fromRight : Bool)
    {rows : List (Fin k)} (hrows : rows.IsChain fun a b : Fin k => a.val + 1 = b.val) :
    (rowZigzag c1 c2 fromRight rows).IsChain (kPellGraph (m + 2) k).Adj := by
  induction rows generalizing fromRight with
  | nil => simp [rowZigzag]
  | cons a as ih =>
    cases as with
    | nil =>
      cases fromRight
      · simp [rowZigzag, consLetter_adj_consLetter_iff, hadj]
      · simp [rowZigzag, consLetter_adj_consLetter_iff,
          (kPellGraph (m + 1) k).symm.symm _ _ hadj]
    | cons a' as' =>
      have haa' : a.val + 1 = a'.val := (List.isChain_cons_cons.mp hrows).1
      have hrows' : (a' :: as').IsChain fun x y : Fin k => x.val + 1 = y.val :=
        (List.isChain_cons_cons.mp hrows).2
      have hih := ih (!fromRight) hrows'
      rw [rowZigzag_cons, List.isChain_cons_cons]
      refine ⟨?_, ?_⟩
      · cases fromRight
        · simp [consLetter_adj_consLetter_iff, hadj]
        · simp [consLetter_adj_consLetter_iff, (kPellGraph (m + 1) k).symm.symm _ _ hadj]
      · rw [rowZigzag_cons] at hih ⊢
        rw [List.isChain_cons_cons]
        refine ⟨?_, hih⟩
        cases fromRight <;> simp [consLetter_adj_consLetter_iff, haa']

/-- Last-3-column Hamiltonian path for odd `k ≥ 3`, from `(k - 1, c0)` to `(k - 1, c2)`. -/
private def tail3 {m : ℕ} (k : ℕ) (hk : 2 ≤ k) (c0 c1 c2 : KPellString (m + 1) k) :
    List (KPellString (m + 2) k) :=
  colList k true c0 ++
    (consLetter ⟨0, by omega⟩ c1 :: consLetter ⟨0, by omega⟩ c2 ::
      rowZigzag c1 c2 true (List.ofFn fun i : Fin (k - 1) => ⟨i.val + 1, by omega⟩))

private theorem tail3_length {m : ℕ} (k : ℕ) (hk : 2 ≤ k) (c0 c1 c2 : KPellString (m + 1) k) :
    (tail3 k hk c0 c1 c2).length = 3 * k := by
  simp only [tail3, List.length_append, colList_length, List.length_cons, rowZigzag_length,
    List.length_ofFn]
  omega

private theorem mem_tail3_iff {m : ℕ} (k : ℕ) (hk : 2 ≤ k) (c0 c1 c2 : KPellString (m + 1) k)
    (x : KPellString (m + 2) k) :
    x ∈ tail3 k hk c0 c1 c2 ↔
      ∃ (a : Fin k), x = consLetter a c0 ∨ x = consLetter a c1 ∨ x = consLetter a c2 := by
  simp only [tail3, List.mem_append, mem_colList_iff, List.mem_cons, mem_rowZigzag_iff,
    List.mem_ofFn]
  constructor
  · rintro (⟨a, rfl⟩ | rfl | rfl | ⟨a, ⟨i, rfl⟩, rfl | rfl⟩)
    · exact ⟨a, Or.inl rfl⟩
    · exact ⟨⟨0, by omega⟩, Or.inr (Or.inl rfl)⟩
    · exact ⟨⟨0, by omega⟩, Or.inr (Or.inr rfl)⟩
    · exact ⟨⟨i.val + 1, by omega⟩, Or.inr (Or.inl rfl)⟩
    · exact ⟨⟨i.val + 1, by omega⟩, Or.inr (Or.inr rfl)⟩
  · rintro ⟨a, rfl | rfl | rfl⟩
    · exact Or.inl ⟨a, rfl⟩
    · by_cases ha : a.val = 0
      · have ha0 : a = ⟨0, by omega⟩ := Fin.ext ha
        rw [ha0]; exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨a, ⟨⟨a.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩,
          Or.inl rfl⟩))
    · by_cases ha : a.val = 0
      · have ha0 : a = ⟨0, by omega⟩ := Fin.ext ha
        rw [ha0]; exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr ⟨a, ⟨⟨a.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩,
          Or.inr rfl⟩))

private theorem tail3_nodup {m : ℕ} (k : ℕ) (hk : 2 ≤ k) {c0 c1 c2 : KPellString (m + 1) k}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    (tail3 k hk c0 c1 c2).Nodup := by
  unfold tail3
  rw [List.nodup_append]
  have hrows_nd : (List.ofFn fun i : Fin (k - 1) => (⟨i.val + 1, by omega⟩ : Fin k)).Nodup := by
    rw [List.nodup_ofFn]
    intro i j h
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  refine ⟨colList_nodup k true c0, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, mem_rowZigzag_iff, List.mem_ofFn]
    refine ⟨?_, ?_, rowZigzag_nodup h12 true hrows_nd⟩
    · rintro (h | ⟨a, ⟨i, rfl⟩, h | h⟩)
      · exact h12 (consLetter_eq_iff.mp h).2
      · have := congrArg Fin.val (consLetter_eq_iff.mp h).1; dsimp at this; omega
      · have := congrArg Fin.val (consLetter_eq_iff.mp h).1; dsimp at this; omega
    · rintro ⟨a, ⟨i, rfl⟩, h | h⟩
      · have := congrArg Fin.val (consLetter_eq_iff.mp h).1; dsimp at this; omega
      · have := congrArg Fin.val (consLetter_eq_iff.mp h).1; dsimp at this; omega
  · intro x hx1 y hy2 hxy
    subst hxy
    rw [mem_colList_iff] at hx1
    rcases hx1 with ⟨a, rfl⟩
    simp only [List.mem_cons, mem_rowZigzag_iff, List.mem_ofFn] at hy2
    rcases hy2 with h | h | ⟨b, ⟨_, rfl⟩, h | h⟩
    · exact h01 (consLetter_eq_iff.mp h).2
    · exact h02 (consLetter_eq_iff.mp h).2
    · exact h01 (consLetter_eq_iff.mp h).2
    · exact h02 (consLetter_eq_iff.mp h).2

private theorem tail3_ne_nil {m : ℕ} (k : ℕ) (hk : 2 ≤ k) (c0 c1 c2 : KPellString (m + 1) k) :
    tail3 k hk c0 c1 c2 ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [tail3_length, List.length_nil] at this
  omega

private theorem tail3_head {m : ℕ} (k : ℕ) (hk : 2 ≤ k) (c0 c1 c2 : KPellString (m + 1) k) :
    (tail3 k hk c0 c1 c2).head (tail3_ne_nil k hk c0 c1 c2) =
      consLetter ⟨k - 1, by omega⟩ c0 := by
  simp only [tail3, List.head_append_of_ne_nil (colList_ne_nil (by omega : 1 ≤ k) true c0)]
  exact colList_head (by omega) true c0

private theorem tail3_getLast {m : ℕ} (k : ℕ) (hk : 2 ≤ k) (hodd : k % 2 = 1)
    (c0 c1 c2 : KPellString (m + 1) k) :
    (tail3 k hk c0 c1 c2).getLast (tail3_ne_nil k hk c0 c1 c2) =
      consLetter ⟨k - 1, by omega⟩ c2 := by
  let rows : List (Fin k) := List.ofFn fun i : Fin (k - 1) => ⟨i.val + 1, by omega⟩
  have hrows_len : rows.length = k - 1 := by simp [rows]
  have hrows_ne : rows ≠ [] := by
    intro h; have := congrArg List.length h; rw [hrows_len, List.length_nil] at this; omega
  have hzz_ne : rowZigzag c1 c2 true rows ≠ [] := rowZigzag_ne_nil c1 c2 true hrows_ne
  have hne_rhs : consLetter ⟨0, by omega⟩ c1 :: consLetter ⟨0, by omega⟩ c2 ::
      rowZigzag c1 c2 true rows ≠ [] := List.cons_ne_nil _ _
  simp only [tail3]
  rw [List.getLast_append_of_ne_nil _ hne_rhs, List.getLast_cons (List.cons_ne_nil _ _),
    List.getLast_cons hzz_ne, rowZigzag_getLast c1 c2 true hrows_ne]
  have heven : rows.length % 2 = 0 := by rw [hrows_len]; omega
  simp only [heven, beq_self_eq_true, ↓reduceIte]
  congr 1
  rw [List.getLast_eq_getElem]
  simp only [rows, List.length_ofFn, List.getElem_ofFn]
  exact Fin.ext (by dsimp; omega)

private theorem tail3_isChain {m : ℕ} (k : ℕ) (hk : 2 ≤ k) {c0 c1 c2 : KPellString (m + 1) k}
    (h01 : (kPellGraph (m + 1) k).Adj c0 c1) (h12 : (kPellGraph (m + 1) k).Adj c1 c2) :
    (tail3 k hk c0 c1 c2).IsChain (kPellGraph (m + 2) k).Adj := by
  let rows : List (Fin k) := List.ofFn fun i : Fin (k - 1) => ⟨i.val + 1, by omega⟩
  have hrows_ch : rows.IsChain fun a b : Fin k => a.val + 1 = b.val := by
    rw [List.isChain_iff_getElem]; intro i hi; simp [rows]
  have hzz_ch : (rowZigzag c1 c2 true rows).IsChain (kPellGraph (m + 2) k).Adj :=
    rowZigzag_isChain h12 true hrows_ch
  have hrows_eq : ∃ rs, rows = ⟨1, by omega⟩ :: rs := by
    cases h : rows with
    | nil =>
      have := congrArg List.length h
      simp [rows] at this; omega
    | cons a rs =>
      have ha : a = ⟨1, by omega⟩ := by
        have h0 := congrArg (fun l => l[0]?) h
        simp only [rows, List.getElem?_ofFn, show 0 < k - 1 by omega, ↓reduceDIte,
          List.getElem?_cons_zero, Option.some.injEq] at h0
        exact h0.symm
      exact ⟨rs, ha ▸ rfl⟩
  have hrhs_ch :
      (consLetter ⟨0, by omega⟩ c1 :: consLetter ⟨0, by omega⟩ c2 ::
        rowZigzag c1 c2 true rows).IsChain (kPellGraph (m + 2) k).Adj := by
    rw [List.isChain_cons_cons]
    refine ⟨(consLetter_adj_consLetter_iff _ _ _ _).mpr (Or.inr ⟨rfl, h12⟩), ?_⟩
    rcases hrows_eq with ⟨rs, hrs⟩
    rw [hrs, rowZigzag, List.isChain_cons_cons]
    refine ⟨(consLetter_adj_consLetter_iff _ _ _ _).mpr (Or.inl ⟨Or.inl rfl, rfl⟩), ?_⟩
    rw [← rowZigzag, ← hrs]
    exact hzz_ch
  unfold tail3
  refine isChain_append_of_adj (colList_isChain k true c0) hrhs_ch ?_
  intro _ _
  rw [colList_getLast (by omega) true c0, List.head_cons]
  simp [consLetter_adj_consLetter_iff, h01]

private theorem kFib_mod_two_of_even {k : ℕ} (heven : k % 2 = 0) (r : ℕ) :
    (LinearRecurrence.kFib (k : ℤ) r).toNat % 2 = r % 2 := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [kFib_toNat_add_two, Nat.add_mod, Nat.mul_mod, heven, Nat.zero_mul, Nat.zero_mod,
        Nat.zero_add, Nat.mod_mod, ih m (by omega)]
      omega

private theorem kFib_ge_two {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    2 ≤ (LinearRecurrence.kFib (k : ℤ) (n + 2)).toNat := by
  induction n with
  | zero => simp; omega
  | succ m ih =>
    rw [kFib_toNat_add_two]
    have hpos : 0 < (LinearRecurrence.kFib (k : ℤ) (m + 1)).toNat :=
      Int.lt_toNat.mpr (LinearRecurrence.kFib_pos (by omega) (by omega))
    nlinarith

/-- Inductive invariant bundling Hamiltonian paths on consecutive levels `n` and `n + 1`. -/
private structure HamPair (k : ℕ) (hk : 2 ≤ k) (n : ℕ)
    (L₀ : List (KPellString n k)) (L₁ : List (KPellString (n + 1) k)) : Prop where
  ham₀ : IsHamList n k L₀
  ham₁ : IsHamList (n + 1) k L₁
  ne₀ : L₀ ≠ []
  ne₁ : L₁ ≠ []
  last_eq : L₁.getLast ne₁ = consLetter ⟨k - 1, by omega⟩ (L₀.head ne₀)
  even_split : k % 2 = 0 → (n + 1) % 2 = 0 →
    ∃ (Lpref : List (KPellString (n + 1) k)) (h : KPellString (n + 1) k)
      (Lsuff : List (KPellString (n + 1) k)),
      L₁ = Lpref ++ h :: Lsuff ∧
      Lpref.length % 2 = 1 ∧ Lsuff.length % 2 = 1 ∧
      h = consLetter ⟨k - 1, by omega⟩ (L₀.getLast ne₀)

private theorem isHamList_kk_append_grid {k m : ℕ} (hk : 2 ≤ k)
    {L₀ : List (KPellString m k)} {L₁ : List (KPellString (m + 1) k)}
    (hpair : HamPair k hk m L₀ L₁) {G : List (KPellString (m + 2) k)}
    (hG_nd : G.Nodup) (hG_len : G.length = k * L₁.length)
    (hG_ch : G.IsChain (kPellGraph (m + 2) k).Adj)
    (hG_mem : ∀ x ∈ G, ∃ (a : Fin k) (c : KPellString (m + 1) k), x = consLetter a c)
    (hneG : G ≠ []) (hG_head : G.head hneG = consLetter ⟨k - 1, by omega⟩ (L₁.getLast hpair.ne₁)) :
    IsHamList (m + 2) k (L₀.reverse.map consKK ++ G) := by
  have hlen₀ : L₀.length = (LinearRecurrence.kFib (k : ℤ) (m + 1)).toNat := by
    rw [hpair.ham₀.2.1, card_kPellString]
  have hlen₁ : L₁.length = (LinearRecurrence.kFib (k : ℤ) (m + 2)).toNat := by
    rw [hpair.ham₁.2.1, card_kPellString]
  have hne_kk : L₀.reverse.map consKK ≠ [] := by simp [hpair.ne₀]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨(List.nodup_reverse.mpr hpair.ham₀.1).map consKK_injective, hG_nd,
      fun x hx1 y hy2 hxy => ?_⟩
    subst hxy
    rw [List.mem_map] at hx1
    rcases hx1 with ⟨v, _, rfl⟩
    rcases hG_mem _ hy2 with ⟨a, c, h⟩
    exact consLetter_ne_consKK a c v h.symm
  · simp only [List.length_append, List.length_map, List.length_reverse, hG_len, hlen₀, hlen₁,
      card_kPellString]
    rw [show m + 2 + 1 = (m + 1) + 2 from rfl, kFib_toNat_add_two k (m + 1),
      show m + 1 + 1 = m + 2 from rfl]
    omega
  · refine isChain_append_of_adj
      (isChain_map_consKK (isChain_reverse_symm hpair.ham₀.2.2)) hG_ch ?_
    intro _ _
    have hkk_last : (L₀.reverse.map consKK).getLast hne_kk = consKK (L₀.head hpair.ne₀) := by
      rw [List.getLast_map, List.getLast_reverse]
    rw [hkk_last, hG_head, hpair.last_eq, SimpleGraph.adj_comm, consLetter_adj_consKK_iff]
    exact ⟨by dsimp; omega, rfl⟩

private theorem exists_hamPair (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    ∃ (L₀ : List (KPellString n k)) (L₁ : List (KPellString (n + 1) k)),
      HamPair k hk n L₀ L₁ := by
  induction n with
  | zero =>
    let L₀ : List (KPellString 0 k) := [(kPellStringZeroEquiv k).symm ()]
    let L₁ : List (KPellString 1 k) := List.ofFn fun a : Fin k => (kPellStringOneEquiv k).symm a
    refine ⟨L₀, L₁, ?_⟩
    have hne₀ : L₀ ≠ [] := List.cons_ne_nil _ _
    have hne₁ : L₁ ≠ [] := by
      intro h; have := congrArg List.length h; simp [L₁] at this; omega
    refine ⟨?_, ?_, hne₀, hne₁, ?_, ?_⟩
    · refine ⟨by simp [L₀], ?_, by simp [L₀]⟩
      simp [L₀, card_kPellString]
    · refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_ofFn]; exact (kPellStringOneEquiv k).symm.injective
      · simp [L₁, card_kPellString]
      · rw [List.isChain_iff_getElem]
        intro i hi
        have hik : i + 1 < k := by simp only [L₁, List.length_ofFn] at hi; exact hi
        simp only [L₁, List.getElem_ofFn]
        have hadj : (SimpleGraph.pathGraph k).Adj
            (kPellGraphOneIsoPathGraph k ((kPellStringOneEquiv k).symm ⟨i, by omega⟩))
            (kPellGraphOneIsoPathGraph k ((kPellStringOneEquiv k).symm ⟨i + 1, hik⟩)) := by
          simp [SimpleGraph.pathGraph_adj]
        exact (kPellGraphOneIsoPathGraph k).map_rel_iff.mp hadj
    · rw [List.getLast_eq_getElem]
      apply Subtype.ext; funext i
      fin_cases i
      change ((L₁[L₁.length - 1]'(by simp [L₁]; omega)).1 0) =
        (consLetter ⟨k - 1, by omega⟩ (L₀.head hne₀)).1 0
      simp [L₁, L₀]
    · intro _ hodd; omega
  | succ m ih =>
    rcases ih with ⟨L₀, L₁, hpair⟩
    have hlen₀ : L₀.length = (LinearRecurrence.kFib (k : ℤ) (m + 1)).toNat := by
      rw [hpair.ham₀.2.1, card_kPellString]
    have hlen₁ : L₁.length = (LinearRecurrence.kFib (k : ℤ) (m + 2)).toNat := by
      rw [hpair.ham₁.2.1, card_kPellString]
    have hlen₁_ge2 : 2 ≤ L₁.length := by rw [hlen₁]; exact kFib_ge_two hk m
    by_cases hkodd : k % 2 = 1
    · -- Case A: k is odd
      let cols : List (KPellString (m + 1) k) := L₁.reverse
      have hcols_nd : cols.Nodup := List.nodup_reverse.mpr hpair.ham₁.1
      have hcols_ch : cols.IsChain (kPellGraph (m + 1) k).Adj :=
        isChain_reverse_symm hpair.ham₁.2.2
      have hcols_len : cols.length = L₁.length := List.length_reverse
      have hcols_ne : cols ≠ [] := by rw [ne_eq, List.reverse_eq_nil_iff]; exact hpair.ne₁
      have hcols_head : cols.head hcols_ne = L₁.getLast hpair.ne₁ := List.head_reverse _
      have hcols_last : cols.getLast hcols_ne = L₁.head hpair.ne₁ := List.getLast_reverse _
      have hgrid :
          ∃ G : List (KPellString (m + 2) k),
            G.Nodup ∧ G.length = k * L₁.length ∧
            G.IsChain (kPellGraph (m + 2) k).Adj ∧
            (∀ x ∈ G, ∃ (a : Fin k) (c : KPellString (m + 1) k), x = consLetter a c) ∧
            ∃ hneG : G ≠ [],
              G.head hneG = consLetter ⟨k - 1, by omega⟩ (L₁.getLast hpair.ne₁) ∧
              G.getLast hneG = consLetter ⟨k - 1, by omega⟩ (L₁.head hpair.ne₁) := by
        by_cases hpar : cols.length % 2 = 0
        · refine ⟨colSnake k true cols, colSnake_nodup k true hcols_nd,
            by rw [colSnake_length, hcols_len], colSnake_isChain (by omega) true hcols_ch,
            fun x hx => by
              rcases (mem_colSnake_iff k true cols x).mp hx with ⟨a, c, _, rfl⟩
              exact ⟨a, c, rfl⟩,
            colSnake_ne_nil (by omega) true hcols_ne, ?_, ?_⟩
          · rw [colSnake_head (by omega) true hcols_ne]; simp [hcols_head]
          · rw [colSnake_getLast (by omega) true hcols_ne]
            simp only [hpar, beq_self_eq_true, ↓reduceIte, hcols_last]
        · have hge3 : 3 ≤ cols.length := by omega
          let p := cols.length - 3
          let pref : List (KPellString (m + 1) k) := cols.take p
          let c0 : KPellString (m + 1) k := cols[p]'(by omega)
          let c1 : KPellString (m + 1) k := cols[p + 1]'(by omega)
          let c2 : KPellString (m + 1) k := cols[p + 2]'(by omega)
          have hdrop : cols.drop p = [c0, c1, c2] := by
            apply List.ext_getElem
            · simp only [List.length_drop, List.length_cons, List.length_nil]; omega
            · intro i hi1 hi2
              simp only [List.getElem_drop]
              have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by
                simp only [List.length_cons, List.length_nil] at hi2; omega
              rcases hcases with rfl | rfl | rfl
              · simp [c0]
              · simp [c1]
              · simp [c2]
          have hdecomp : cols = pref ++ [c0, c1, c2] := by
            rw [← hdrop]; exact (List.take_append_drop p cols).symm
          have hpref_len : pref.length = p := by simp [pref]; omega
          have hpref_even : pref.length % 2 = 0 := by rw [hpref_len]; omega
          have hnd_split : pref.Nodup ∧ ([c0, c1, c2] : List _).Nodup ∧
              ∀ a ∈ pref, ∀ b ∈ ([c0, c1, c2] : List _), a ≠ b := by
            have := hcols_nd
            rw [hdecomp, List.nodup_append] at this
            exact this
          have hnd_c : c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 := by
            have h := hnd_split.2.1
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true] at h
            exact ⟨h.1.1, h.1.2, h.2.1⟩
          have hch_pref : pref.IsChain (kPellGraph (m + 1) k).Adj :=
            isChain_prefix_of_append (hdecomp ▸ hcols_ch)
          have hch_t : ([c0, c1, c2] : List _).IsChain (kPellGraph (m + 1) k).Adj :=
            isChain_suffix_of_append (hdecomp ▸ hcols_ch)
          have hadj01 : (kPellGraph (m + 1) k).Adj c0 c1 := (List.isChain_cons_cons.mp hch_t).1
          have hadj12 : (kPellGraph (m + 1) k).Adj c1 c2 :=
            (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch_t).2).1
          let G := colSnake k true pref ++ tail3 k hk c0 c1 c2
          have hneG : G ≠ [] := by
            intro h; exact tail3_ne_nil k hk c0 c1 c2 (List.append_eq_nil_iff.mp h).2
          refine ⟨G, ?_, ?_, ?_, ?_, hneG, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨colSnake_nodup k true hnd_split.1,
              tail3_nodup k hk hnd_c.1 hnd_c.2.1 hnd_c.2.2,
              fun x hx1 y hy2 hxy => ?_⟩
            subst hxy
            rw [mem_colSnake_iff] at hx1
            rw [mem_tail3_iff] at hy2
            rcases hx1 with ⟨a, c, hc, rfl⟩
            rcases hy2 with ⟨b, h | h | h⟩
            · exact hnd_split.2.2 c hc c0 (by simp) (consLetter_eq_iff.mp h).2
            · exact hnd_split.2.2 c hc c1 (by simp) (consLetter_eq_iff.mp h).2
            · exact hnd_split.2.2 c hc c2 (by simp) (consLetter_eq_iff.mp h).2
          · simp only [G, List.length_append, colSnake_length, tail3_length, hpref_len]
            have hcol_eq : p + 3 = L₁.length := by omega
            calc k * p + 3 * k = k * (p + 3) := by ring
              _ = k * L₁.length := by rw [hcol_eq]
          · refine isChain_append_of_adj (colSnake_isChain (by omega) true hch_pref)
              (tail3_isChain k hk hadj01 hadj12) ?_
            intro hne_snake _
            have hne_pref : pref ≠ [] := by intro h; simp [h, colSnake] at hne_snake
            rw [colSnake_getLast (by omega) true hne_pref, tail3_head k hk c0 c1 c2]
            simp only [hpref_even, beq_self_eq_true, ↓reduceIte]
            rw [consLetter_adj_consLetter_iff]
            right
            refine ⟨rfl, ?_⟩
            have hpos_p : 0 < p := by
              have hlen_pos := List.length_pos_of_ne_nil hne_pref
              rw [hpref_len] at hlen_pos; exact hlen_pos
            have hlast_eq : pref.getLast hne_pref = cols[p - 1]'(by omega) := by
              rw [List.getLast_eq_getElem]
              simp only [pref, List.getElem_take]
              congr 1; exact congrArg (· - 1) hpref_len
            rw [hlast_eq]
            have hch_get := (List.isChain_iff_getElem.mp hcols_ch) (p - 1) (by omega)
            have hp_eq : p - 1 + 1 = p := by omega
            simpa [c0, hp_eq] using hch_get
          · intro x hx
            rw [List.mem_append] at hx
            rcases hx with hx1 | hx2
            · rcases (mem_colSnake_iff k true pref x).mp hx1 with ⟨a, c, _, rfl⟩
              exact ⟨a, c, rfl⟩
            · rcases (mem_tail3_iff k hk c0 c1 c2 x).mp hx2 with ⟨a, rfl | rfl | rfl⟩
              · exact ⟨a, c0, rfl⟩
              · exact ⟨a, c1, rfl⟩
              · exact ⟨a, c2, rfl⟩
          · by_cases hpref_nil : pref = []
            · have hp0 : p = 0 := by
                have := congrArg List.length hpref_nil
                rw [hpref_len, List.length_nil] at this; exact this
              have hhead_eq : cols.head hcols_ne = c0 := by
                rw [List.head_eq_getElem]; simp [c0, hp0]
              simp only [G, hpref_nil, colSnake, List.nil_append]
              rw [tail3_head, ← hhead_eq, hcols_head]
            · rw [show G.head hneG =
                (colSnake k true pref).head (colSnake_ne_nil (by omega) true hpref_nil) from
                List.head_append_of_ne_nil (colSnake_ne_nil (by omega) true hpref_nil)]
              rw [colSnake_head (by omega) true hpref_nil]
              have hhead_pref : pref.head hpref_nil = cols.head hcols_ne := by
                rw [List.head_eq_getElem, List.head_eq_getElem]; simp [pref]
              simp [hhead_pref, hcols_head]
          · simp only [G]
            rw [List.getLast_append_of_ne_nil _ (tail3_ne_nil k hk c0 c1 c2),
              tail3_getLast k hk hkodd c0 c1 c2]
            have hlast_eq : cols.getLast hcols_ne = c2 := by
              rw [List.getLast_eq_getElem]; simp only [c2]; congr 1; omega
            rw [← hlast_eq, hcols_last]
      rcases hgrid with ⟨G, hG_nd, hG_len, hG_ch, hG_mem, hneG, hG_head, hG_last⟩
      let L₂ := L₀.reverse.map consKK ++ G
      have hne₂ : L₂ ≠ [] := by intro h; exact hneG (List.append_eq_nil_iff.mp h).2
      refine ⟨L₁, L₂, hpair.ham₁,
        isHamList_kk_append_grid hk hpair hG_nd hG_len hG_ch hG_mem hneG hG_head,
        hpair.ne₁, hne₂, ?_, fun hev => by omega⟩
      simp only [L₂]
      rw [List.getLast_append_of_ne_nil _ hneG, hG_last]
    · -- Case B & C: k is even
      have hkeven : k % 2 = 0 := by omega
      by_cases hneven : (m + 2) % 2 = 0
      · -- Case B: m + 2 is even
        let cols : List (KPellString (m + 1) k) := L₁.reverse
        have hcols_nd : cols.Nodup := List.nodup_reverse.mpr hpair.ham₁.1
        have hcols_ch : cols.IsChain (kPellGraph (m + 1) k).Adj :=
          isChain_reverse_symm hpair.ham₁.2.2
        have hcols_ne : cols ≠ [] := by rw [ne_eq, List.reverse_eq_nil_iff]; exact hpair.ne₁
        have hcols_even : cols.length % 2 = 0 := by
          rw [List.length_reverse, hlen₁, kFib_mod_two_of_even hkeven]; omega
        let Lpref := L₀.reverse.map consKK
        let G := colSnake k true cols
        let L₂ := Lpref ++ G
        have hneG : G ≠ [] := colSnake_ne_nil (by omega) true hcols_ne
        have hne₂ : L₂ ≠ [] := by intro h; exact hneG (List.append_eq_nil_iff.mp h).2
        have hG_head : G.head hneG = consLetter ⟨k - 1, by omega⟩ (L₁.getLast hpair.ne₁) := by
          rw [colSnake_head (by omega) true hcols_ne]; simp [cols]
        have hG_last : G.getLast hneG = consLetter ⟨k - 1, by omega⟩ (L₁.head hpair.ne₁) := by
          rw [colSnake_getLast (by omega) true hcols_ne]
          simp only [hcols_even, beq_self_eq_true, ↓reduceIte, cols, List.getLast_reverse]
        have hG_mem : ∀ x ∈ G, ∃ (a : Fin k) (c : KPellString (m + 1) k), x = consLetter a c := by
          intro x hx; rcases (mem_colSnake_iff k true cols x).mp hx with ⟨a, c, _, rfl⟩
          exact ⟨a, c, rfl⟩
        refine ⟨L₁, L₂, hpair.ham₁,
          isHamList_kk_append_grid hk hpair (colSnake_nodup k true hcols_nd)
            (by rw [colSnake_length, List.length_reverse])
            (colSnake_isChain (by omega) true hcols_ch) hG_mem hneG hG_head,
          hpair.ne₁, hne₂, ?_, ?_⟩
        · simp only [L₂]
          rw [List.getLast_append_of_ne_nil _ hneG, hG_last]
        · intro _ _
          cases hG : G with
          | nil => exact (hneG hG).elim
          | cons h Gtail =>
            refine ⟨Lpref, h, Gtail, by simp [L₂, hG], ?_, ?_, ?_⟩
            · simp only [Lpref, List.length_map, List.length_reverse, hlen₀,
                kFib_mod_two_of_even hkeven]
              omega
            · have hGlen : G.length = k * L₁.length := by simp [G, colSnake_length, cols]
              have hGtail_len : Gtail.length + 1 = k * L₁.length := by
                have := congrArg List.length hG; simp only [List.length_cons] at this; omega
              have hkmul : (k * L₁.length) % 2 = 0 := by rw [Nat.mul_mod, hkeven]; simp
              omega
            · have hh : G.head hneG = h := by simp [hG]
              rw [← hh, hG_head]
      · -- Case C: k is even and m + 2 is odd, so m + 1 is even
        have hm1_even : (m + 1) % 2 = 0 := by omega
        rcases hpair.even_split hkeven hm1_even with
          ⟨Lpref, h, Lsuff, hL1_eq, hpref_odd, hsuff_odd, hh_eq⟩
        have hpref_ne : Lpref ≠ [] := by intro hnil; simp [hnil] at hpref_odd
        have hsuff_ne : Lsuff ≠ [] := by intro hnil; simp [hnil] at hsuff_odd
        let rightCols : List (KPellString (m + 1) k) := h :: Lpref.reverse
        have hright_eq : rightCols = (Lpref ++ [h]).reverse := by simp [rightCols]
        have hright_ne : rightCols ≠ [] := List.cons_ne_nil _ _
        have hright_even : rightCols.length % 2 = 0 := by
          simp only [rightCols, List.length_cons, List.length_reverse]; omega
        have hL1_reassoc : L₁ = (Lpref ++ [h]) ++ Lsuff := by
          rw [hL1_eq, List.append_assoc, List.singleton_append]
        have hnd_L1 : (Lpref ++ [h]).Nodup ∧ Lsuff.Nodup ∧
            ∀ a ∈ Lpref ++ [h], ∀ b ∈ Lsuff, a ≠ b := by
          have := hpair.ham₁.1
          rw [hL1_reassoc, List.nodup_append] at this
          exact this
        have hright_nd : rightCols.Nodup := by
          rw [hright_eq]; exact List.nodup_reverse.mpr hnd_L1.1
        have hright_ch : rightCols.IsChain (kPellGraph (m + 1) k).Adj := by
          rw [hright_eq]
          exact isChain_reverse_symm (isChain_prefix_of_append (hL1_reassoc ▸ hpair.ham₁.2.2))
        have hsuff_ch : Lsuff.IsChain (kPellGraph (m + 1) k).Adj :=
          isChain_suffix_of_append (hL1_reassoc ▸ hpair.ham₁.2.2)
        have hsuff_last : Lsuff.getLast hsuff_ne = L₁.getLast hpair.ne₁ := by
          have h1 : L₁.getLast hpair.ne₁ =
              ((Lpref ++ [h]) ++ Lsuff).getLast (by rw [← hL1_reassoc]; exact hpair.ne₁) := by
            congr 1
          rw [h1, List.getLast_append_of_ne_nil _ hsuff_ne]
        have hright_last : rightCols.getLast hright_ne = L₁.head hpair.ne₁ := by
          have h1 : L₁.head hpair.ne₁ = Lpref.head hpref_ne := by
            have h2 : L₁.head hpair.ne₁ =
                (Lpref ++ h :: Lsuff).head (by rw [← hL1_eq]; exact hpair.ne₁) := by congr 1
            rw [h2, List.head_append_of_ne_nil hpref_ne]
          rw [h1]
          simp only [rightCols]
          rw [List.getLast_cons (by simp [hpref_ne]), List.getLast_reverse]
        let A := colSnake k false Lsuff
        let B := L₀.map consKK
        let C := colSnake k true rightCols
        let L₂ := A ++ (B ++ C)
        have hneA : A ≠ [] := colSnake_ne_nil (by omega) false hsuff_ne
        have hneB : B ≠ [] := by simp [B, hpair.ne₀]
        have hneC : C ≠ [] := colSnake_ne_nil (by omega) true hright_ne
        have hneBC : B ++ C ≠ [] := by intro h; exact hneC (List.append_eq_nil_iff.mp h).2
        have hne₂ : L₂ ≠ [] := by intro h; exact hneBC (List.append_eq_nil_iff.mp h).2
        refine ⟨L₁, L₂, hpair.ham₁, ?_, hpair.ne₁, hne₂, ?_, fun _ hcontra => by omega⟩
        · refine ⟨?_, ?_, ?_⟩
          · rw [List.nodup_append, List.nodup_append]
            refine ⟨colSnake_nodup k false hnd_L1.2.1,
              ⟨hpair.ham₀.1.map consKK_injective, colSnake_nodup k true hright_nd,
                fun x hx1 y hy2 hxy => ?_⟩,
              fun x hxA y hyBC hxy => ?_⟩
            · subst hxy
              rw [List.mem_map] at hx1
              rcases hx1 with ⟨v, _, rfl⟩
              rw [mem_colSnake_iff] at hy2
              rcases hy2 with ⟨a, c, _, heq⟩
              exact consLetter_ne_consKK a c v heq.symm
            · subst hxy
              rw [mem_colSnake_iff] at hxA
              rcases hxA with ⟨a, c, hc, rfl⟩
              rw [List.mem_append] at hyBC
              rcases hyBC with hxB | hxC
              · rw [List.mem_map] at hxB
                rcases hxB with ⟨v, _, heq⟩
                exact consLetter_ne_consKK a c v heq.symm
              · rw [mem_colSnake_iff] at hxC
                rcases hxC with ⟨b, c', hc', heq⟩
                rw [hright_eq, List.mem_reverse] at hc'
                exact hnd_L1.2.2 c' hc' c hc (consLetter_eq_iff.mp heq).2.symm
          · have hL1_len_split : L₁.length = Lsuff.length + rightCols.length := by
              have hlen_eq := congrArg List.length hL1_eq
              simp only [List.length_append, List.length_cons] at hlen_eq
              simp only [rightCols, List.length_cons, List.length_reverse]
              omega
            simp only [L₂, A, B, C, List.length_append, colSnake_length, List.length_map,
              card_kPellString]
            rw [show m + 2 + 1 = (m + 1) + 2 from rfl, kFib_toNat_add_two k (m + 1),
              show m + 1 + 1 = m + 2 from rfl, ← hlen₀, ← hlen₁, hL1_len_split]
            ring
          · refine isChain_append_of_adj (colSnake_isChain (by omega) false hsuff_ch)
              (isChain_append_of_adj (isChain_map_consKK hpair.ham₀.2.2)
                (colSnake_isChain (by omega) true hright_ch) ?_) ?_
            · intro _ _
              have hB_last : B.getLast hneB = consKK (L₀.getLast hpair.ne₀) := by
                simp [B, List.getLast_map]
              have hC_head : C.head hneC = consLetter ⟨k - 1, by omega⟩ h := by
                rw [colSnake_head (by omega) true hright_ne]; rfl
              rw [hB_last, hC_head, hh_eq, SimpleGraph.adj_comm, consLetter_adj_consKK_iff]
              exact ⟨by dsimp; omega, rfl⟩
            · intro _ _
              have hA_last : A.getLast hneA =
                  consLetter ⟨k - 1, by omega⟩ (L₁.getLast hpair.ne₁) := by
                rw [colSnake_getLast (by omega) false hsuff_ne]
                have hodd : (Lsuff.length % 2 == 0) = false := by simp [hsuff_odd]
                simp only [hodd, beq_self_eq_true, ↓reduceIte, hsuff_last]
              have hBC_head : (B ++ C).head hneBC = consKK (L₀.head hpair.ne₀) := by
                rw [List.head_append_of_ne_nil hneB]; simp [B, List.head_map]
              rw [hA_last, hBC_head, hpair.last_eq, consLetter_adj_consKK_iff]
              exact ⟨by dsimp; omega, rfl⟩
        · simp only [L₂]
          rw [List.getLast_append_of_ne_nil _ hneBC, List.getLast_append_of_ne_nil _ hneC,
            colSnake_getLast (by omega) true hright_ne]
          simp only [hright_even, beq_self_eq_true, ↓reduceIte, hright_last]

/-- Every generalized Pell graph $\Pi_{n,k}$ ($n \ge 0$, $k \ge 2$) admits a Hamiltonian path
(Proposition 3.3, `prop:hamiltonian-path`, `main.tex:510-513`). -/
theorem hasHamiltonianPath_kPellGraph (n k : ℕ) (hk : 2 ≤ k) :
    (kPellGraph n k).HasHamiltonianPath := by
  rcases exists_hamPair k hk n with ⟨L₀, _, hpair⟩
  exact hasHamiltonianPath_of_isHamList hpair.ham₀ hpair.ne₀

end Papers.arxiv_2307_13317
