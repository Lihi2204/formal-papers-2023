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

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.SimpleGraph.FibonacciCube
public import Papers.arxiv_2307_13317.Center

/-!
# Fibonacci-Cube Isomorphism for the Center of $\Pi_{n,k}$ (Even $k$)

This module establishes the induced subgraph isomorphism $\Pi_{n,k}[C(\Pi_{n,k})] \cong \Gamma_n$
and exact cardinality $|C(\Pi_{n,k})| = F_{n+2}$ for even $k \ge 2$ and $n \ge 2$
(**Theorem 4.2**, `thm:center`, `main.tex:588-603`, `arXiv:2307.13317v2`).
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

private theorem isKPellList_of_forall_lt {k : ℕ} {l : List (Fin (k + 1))}
    (hlt : ∀ x ∈ l, x.val < k) : IsKPellList k l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [isKPellList_cons_of_lt (hlt a List.mem_cons_self)]
    exact ih fun x hx => hlt x (List.mem_cons_of_mem _ hx)

/-- Induced subgraph isomorphism $\Pi_{n,k}[\Theta_n(k)] \cong \Gamma_n$ for even $k \ge 2$. -/
def thetaSetIsoFibonacciCube {n k : ℕ} (hk : 2 ≤ k) (hke : Even k) :
    (kPellGraph n k).induce (thetaSet n k) ≃g SimpleGraph.fibonacciCube n where
  toFun t := ⟨fun i => decide ((t.1.1 i).val = k / 2 - 1),
    SimpleGraph.isFibonacciString_iff.mpr fun i hi ⟨h1, h2⟩ => by
      simp only [decide_eq_true_eq] at h1 h2
      exact ((mem_thetaSet_iff).mp t.2).2 i hi ⟨h1, h2⟩⟩
  invFun x := ⟨⟨fun i => if x.1 i then ⟨k / 2 - 1, by omega⟩ else ⟨k / 2, by omega⟩,
    (isKPellWord_iff _).mpr (isKPellList_of_forall_lt fun y hy => by
      rw [List.mem_ofFn] at hy; rcases hy with ⟨i, rfl⟩; split_ifs <;> dsimp only <;> omega)⟩,
    (mem_thetaSet_iff).mpr ⟨fun i => by dsimp only; split_ifs <;> simp,
      fun i hi ⟨h1, h2⟩ => by
        have h2k : 2 * (k / 2) = k := by rcases hke with ⟨r, rfl⟩; omega
        have hx1 : x.1 i = true := by
          cases h : x.1 i
          · simp only [h, Bool.false_eq_true, ↓reduceIte] at h1; omega
          · rfl
        have hx2 : x.1 ⟨i.val + 1, hi⟩ = true := by
          cases h : x.1 ⟨i.val + 1, hi⟩
          · simp only [h, Bool.false_eq_true, ↓reduceIte] at h2; omega
          · rfl
        exact SimpleGraph.isFibonacciString_iff.mp x.2 i hi ⟨hx1, hx2⟩⟩⟩
  left_inv t := by
    have h2k : 2 * (k / 2) = k := by rcases hke with ⟨r, rfl⟩; omega
    have hne : k / 2 ≠ k / 2 - 1 := by omega
    apply Subtype.ext; apply Subtype.ext; funext i; apply Fin.ext
    rcases ((mem_thetaSet_iff).mp t.2).1 i with h | h <;> simp [h, hne]
  right_inv x := by
    have h2k : 2 * (k / 2) = k := by rcases hke with ⟨r, rfl⟩; omega
    have hne : k / 2 ≠ k / 2 - 1 := by omega
    apply Subtype.ext; funext i; cases hx : x.1 i <;> simp [hx, hne]
  map_rel_iff' := by
    intro u v
    have h2k : 2 * (k / 2) = k := by rcases hke with ⟨r, rfl⟩; omega
    have hu := ((mem_thetaSet_iff).mp u.2).1
    have hv := ((mem_thetaSet_iff).mp v.2).1
    rw [SimpleGraph.fibonacciCube_adj, SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one]
    change hammingDist (fun i => decide ((u.1.1 i).val = k / 2 - 1))
      (fun i => decide ((v.1.1 i).val = k / 2 - 1)) = 1 ↔ (kPellGraph n k).Adj u.1 v.1
    rw [kPellGraph_adj_iff, kPellSingleAdj_iff, kPellPairAdj_iff]
    have hnopair : ¬ ∃ (i : Fin n) (hi : i.val + 1 < n),
        ((((u.1.1 i).val + 1 = k ∧ (u.1.1 ⟨i.val + 1, hi⟩).val + 1 = k ∧
           (v.1.1 i).val = k ∧ (v.1.1 ⟨i.val + 1, hi⟩).val = k) ∨
          ((v.1.1 i).val + 1 = k ∧ (v.1.1 ⟨i.val + 1, hi⟩).val + 1 = k ∧
           (u.1.1 i).val = k ∧ (u.1.1 ⟨i.val + 1, hi⟩).val = k)) ∧
        ∀ j : Fin n, j ≠ i → j ≠ ⟨i.val + 1, hi⟩ → u.1.1 j = v.1.1 j) := by
      rintro ⟨i, _, (⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩), _⟩
      · rcases hv i with h | h <;> omega
      · rcases hu i with h | h <;> omega
    simp only [hnopair, or_false]
    have hne : k / 2 ≠ k / 2 - 1 := by omega
    have hhd : hammingDist (fun i => decide ((u.1.1 i).val = k / 2 - 1))
        (fun i => decide ((v.1.1 i).val = k / 2 - 1)) =
        (Finset.univ.filter fun i : Fin n => u.1.1 i ≠ v.1.1 i).card := by
      simp only [hammingDist]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;>
        simp [h1, h2, Fin.ext_iff, hne, hne.symm]
    rw [hhd, Finset.card_eq_one]
    constructor
    · rintro ⟨i, hi⟩
      have hmem : i ∈ Finset.univ.filter fun j : Fin n => u.1.1 j ≠ v.1.1 j := by
        rw [hi]; exact Finset.mem_singleton_self i
      have hne : u.1.1 i ≠ v.1.1 i := (Finset.mem_filter.mp hmem).2
      have hvalne : (u.1.1 i).val ≠ (v.1.1 i).val := fun h => hne (Fin.ext h)
      refine ⟨i, by rcases hu i with h | h <;> omega, by rcases hv i with h | h <;> omega,
        by rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;> omega, fun j hj => ?_⟩
      by_contra hne'
      have hjmem : j ∈ Finset.univ.filter fun r : Fin n => u.1.1 r ≠ v.1.1 r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne'⟩
      rw [hi, Finset.mem_singleton] at hjmem
      exact hj hjmem
    · rintro ⟨i, _, _, hstep, hrest⟩
      refine ⟨i, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hne => by_contra fun hji => hne (hrest j hji),
        fun h => h ▸ fun hEq => by have := congrArg Fin.val hEq; omega⟩

/-- **Theorem 4.2 (Even $k$, induced subgraph)** (`thm:center`, `main.tex:602`):
If $n \ge 2$ and $k \ge 2$ is even, then $\Pi_{n,k}[C(\Pi_{n,k})] \cong \Gamma_n$. -/
def center_kPellGraph_even_iso_fibonacciCube {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hke : Even k) :
    (kPellGraph n k).induce (kPellGraph n k).center ≃g SimpleGraph.fibonacciCube n :=
  ({ toFun := fun x => ⟨x.1, (center_kPellGraph_even hn hk hke) ▸ x.2⟩
     invFun := fun x => ⟨x.1, (center_kPellGraph_even hn hk hke).symm ▸ x.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_rel_iff' := Iff.rfl } :
    (kPellGraph n k).induce (kPellGraph n k).center ≃g
      (kPellGraph n k).induce (thetaSet n k)).trans
    (thetaSetIsoFibonacciCube hk hke)

/-- **Theorem 4.2 (Even $k$, cardinality)** (`thm:center`, `main.tex:598`):
If $n \ge 2$ and $k \ge 2$ is even, then $|C(\Pi_{n,k})| = F_{n+2}$. -/
theorem ncard_center_kPellGraph_even {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hke : Even k) :
    (kPellGraph n k).center.ncard = Nat.fib (n + 2) := by
  rw [← Nat.card_coe_set_eq,
    Nat.card_congr (center_kPellGraph_even_iso_fibonacciCube hn hk hke).toEquiv,
    Nat.card_eq_fintype_card, SimpleGraph.card_fibonacciString]

end Papers.arxiv_2307_13317
