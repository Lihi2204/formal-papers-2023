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

public import Papers.arxiv_2307_13317.Embedding
public import PaperLib.Combinatorics.SimpleGraph.FibonacciCube

/-!
# Fibonacci-Cube Embedding of Generalized Pell Graphs $\Pi_{n,k}$

This module defines the trailing-zero-deleted embedding
$\varphi : \Pi_{n,k} \hookrightarrow \Gamma_{(2k-2)n - 1}$ and establishes **Proposition 5.8**
(`prop:subgraph-fib`, `main.tex:1014-1017`) of `arXiv:2307.13317v2` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

/-- The trailing-zero-deleted map $\varphi : \mathcal{F}_{n,k} \to \mathcal{F}_{(2k-2)n - 1}$. -/
def phi {n k : ℕ} (hk : 2 ≤ k) (u : KPellString n k) :
    {x : Fin ((2 * k - 2) * n - 1) → Bool // SimpleGraph.IsFibonacciString x} :=
  ⟨fun i => phiPrime hk u ⟨i.val, by omega⟩,
    SimpleGraph.isFibonacciString_iff.mpr fun i hi => by
      have hlen : (phiPrimeList k (List.ofFn u.1)).length = (2 * k - 2) * n := by
        rw [length_phiPrimeList hk ((isKPellWord_iff u.1).mp u.2), List.length_ofFn]
      have hget : ∀ (j : ℕ) (hj : j < (2 * k - 2) * n),
          phiPrime hk u ⟨j, hj⟩ = (phiPrimeList k (List.ofFn u.1))[j]'(by omega) := by
        intro j hj
        have h1 : (List.ofFn (phiPrime hk u))[j]'(by simp [hj]) =
            (phiPrimeList k (List.ofFn u.1))[j]'(by omega) := by
          simp only [ofFn_phiPrime]
        simpa [List.getElem_ofFn] using h1
      rw [hget i.val (by omega), hget (i.val + 1) (by omega)]
      exact noConsecTrue_phiPrimeList hk ((isKPellWord_iff u.1).mp u.2) i.val (by omega)⟩


theorem hammingDist_phi_eq_hammingDist_phiPrime {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (u v : KPellString n k) :
    hammingDist (phi hk u).1 (phi hk v).1 =
      hammingDist (phiPrime hk u) (phiPrime hk v) := by
  have hm : 1 ≤ (2 * k - 2) * n := by
    have := Nat.mul_le_mul (by omega : 2 ≤ 2 * k - 2) hn; omega
  set M := (2 * k - 2) * n - 1
  have hlast : phiPrime hk u ⟨M, by omega⟩ = phiPrime hk v ⟨M, by omega⟩ := by
    rw [phi_last_false hn hk u, phi_last_false hn hk v]
  simp only [hammingDist]
  refine Finset.card_bij (fun (i : Fin M) _ => (⟨i.val, by omega⟩ : Fin ((2 * k - 2) * n)))
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjlt : j.val < M := by
      by_contra hge
      have hjeq : j = ⟨M, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hjeq] at hj
      exact hj hlast
    exact ⟨⟨j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, Fin.ext rfl⟩


/-- **Proposition 5.8** (`prop:subgraph-fib`, `main.tex:1014-1017`):
If $n \ge 1$ and $k \ge 2$, then $\Pi_{n,k}$ embeds as an induced subgraph into the Fibonacci
cube $\Gamma_{(2k-2)n - 1}$. -/
def kPellGraphEmbeddingFibonacciCube {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    kPellGraph n k ↪g SimpleGraph.fibonacciCube ((2 * k - 2) * n - 1) where
  toFun := phi hk
  inj' u v h := by
    have hd : hammingDist (phiPrime hk u) (phiPrime hk v) = 0 := by
      rw [← hammingDist_phi_eq_hammingDist_phiPrime hn hk u v, h, hammingDist_self]
    exact phiPrime_injective hk (hammingDist_eq_zero.mp hd)
  map_rel_iff' := by
    intro u v
    rw [SimpleGraph.fibonacciCube_adj, SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one]
    change hammingDist (phi hk u).1 (phi hk v).1 = 1 ↔ (kPellGraph n k).Adj u v
    rw [hammingDist_phi_eq_hammingDist_phiPrime hn hk u v,
      kPellGraph_adj_iff_hammingDist_phiPrime hk u v]


end Papers.arxiv_2307_13317
