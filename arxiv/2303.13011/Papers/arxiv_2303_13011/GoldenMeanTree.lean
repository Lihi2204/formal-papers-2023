module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Wen-Guei Hu, Guan-Yu Lai,
   "The entropy structures of axial products on $\mathbb{N}^d$ and Trees", arXiv:2303.13011
   (v1), https://arxiv.org/abs/2303.13011v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_13011.Defs
public import Papers.arxiv_2303_13011.MarkovCayleyChain
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Entropy of Full Axial Extensions on the Golden-Mean Tree (`arXiv:2303.13011v1`, Section 4)

This module formalizes the first half of Section 4 (`banaxialextension.tex` lines 571--646) of:
Jung-Chao Ban, Wen-Guei Hu, and Guan-Yu Lai,
*"The entropy structures of axial products on $\mathbb{N}^d$ and Trees"*, `arXiv:2303.13011v1`.

## Main results

* **Maximal chain partition on Markov-Cayley trees** (`markovCayleyProjCard_full_left`,
  `markovCayleyProjCard_full_right`): for any $2 \times 2$ adjacency matrix $M$ and any
  shift-invariant $1$-dimensional shift space $X \subseteq A^{\mathbb{N}}$, the $n$-ball
  $\Delta_n^{\mathcal{T}_M}$ decomposes into maximal $f_c$-chains rooted at words in
  `markovCayleyChainRoots M c n`, yielding exact product formulas for
  $|\mathcal{P}(\Delta_n^{\mathcal{T}_M}, E \times X)|$ and
  $|\mathcal{P}(\Delta_n^{\mathcal{T}_M}, X \times E)|$.
* **Golden-mean tree $\mathcal{G}$ sphere and ball cardinalities**
  (`card_markovCayleySphere_goldenMean`, `card_markovCayleyBall_goldenMean`):
  $|\mathcal{T}_n^{\mathcal{G}}| = F_{n+2} = a_{n+1}$ and
  $|\Delta_n^{\mathcal{G}}| = F_{n+4} - 2 = \sum_{i=1}^{n+1} a_i$.
* **Theorem 4.1** (`markovCayleyProjCard_goldenMean_full_left`,
  `markovCayleyProjCard_goldenMean_full_right`, `theorem_4_1_full_left`,
  `theorem_4_1_full_right`, `theorem_4_1`): for any non-empty shift-invariant subshift
  $X \subseteq A^{\mathbb{N}}$ over a finite alphabet $A$, the topological entropies of
  $E \times X$ and $X \times E$ on the golden-mean tree $\mathcal{G}$ are
  $$h^{\mathcal{G}}(E \times X)
    = \frac{\log |\mathcal{P}(\mathbb{Z}_1, X)|}{\rho^3}
      + \frac{\log |\mathcal{P}(\mathbb{Z}_2, X)|}{\rho^2}, \qquad
    h^{\mathcal{G}}(X \times E)
    = \sum_{i=1}^\infty \frac{\log |\mathcal{P}(\mathbb{Z}_i, X)|}{\rho^{i+3}},$$
  where $\rho = \frac{1 + \sqrt{5}}{2}$.
* **Remark 4.2** (`remark_4_2_fullShift`, `remark_4_2_identitySFT`,
  `remark_4_2_not_coincident`): explicit evaluations showing
  $h^{\mathcal{G}}(E \times X_A) = h^{\mathcal{G}}(X_A \times E) = h(X_A) = \log 2$ for the full
  shift $A = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, whereas for
  $A = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$,
  $h^{\mathcal{G}}(E \times X_A) = (\rho^{-3} + \rho^{-2}) \log 2$,
  $h^{\mathcal{G}}(X_A \times E) = \rho^{-2} \log 2$, and $h(X_A) = 0$ are pairwise distinct.
-/

public section

noncomputable section

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology BigOperators

namespace Papers.arxiv_2303_13011

/-! ### 2. Golden-mean tree $\mathcal{G}$ sphere and ball cardinalities -/

private theorem goldenMeanAdjMatrix_zero (j : Fin 2) :
    goldenMeanAdjMatrix 0 j = 1 := by
  rw [goldenMeanAdjMatrix_def]; fin_cases j <;> rfl

private theorem goldenMeanAdjMatrix_one_iff (j : Fin 2) :
    goldenMeanAdjMatrix 1 j = 1 ↔ j = 0 := by
  rw [goldenMeanAdjMatrix_def]; fin_cases j <;> decide

private theorem isMarkovCayleyList_goldenMean_cons_zero (l : List (Fin 2)) :
    IsMarkovCayleyList goldenMeanAdjMatrix (0 :: l) ↔
      IsMarkovCayleyList goldenMeanAdjMatrix l := by
  cases l with
  | nil => simp
  | cons b rest =>
    rw [isMarkovCayleyList_cons_cons]
    simp [goldenMeanAdjMatrix_zero]

private theorem isMarkovCayleyList_goldenMean_cons_one (a : Fin 2) (l : List (Fin 2)) :
    IsMarkovCayleyList goldenMeanAdjMatrix (1 :: a :: l) ↔
      a = 0 ∧ IsMarkovCayleyList goldenMeanAdjMatrix l := by
  rw [isMarkovCayleyList_cons_cons, goldenMeanAdjMatrix_one_iff]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, (isMarkovCayleyList_goldenMean_cons_zero l).mp h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, (isMarkovCayleyList_goldenMean_cons_zero l).mpr h⟩

private theorem isMarkovCayleyList_goldenMean_snoc_zero (l : List (Fin 2)) :
    IsMarkovCayleyList goldenMeanAdjMatrix (l ++ [0]) ↔
      IsMarkovCayleyList goldenMeanAdjMatrix l := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil =>
      change IsMarkovCayleyList goldenMeanAdjMatrix [a, 0] ↔ True
      rw [isMarkovCayleyList_cons_cons, goldenMeanAdjMatrix_def]
      fin_cases a <;> decide
    | cons b tail =>
      change (goldenMeanAdjMatrix a b = 1 ∧
        IsMarkovCayleyList goldenMeanAdjMatrix ((b :: tail) ++ [0])) ↔
        (goldenMeanAdjMatrix a b = 1 ∧ IsMarkovCayleyList goldenMeanAdjMatrix (b :: tail))
      rw [ih]

private theorem isMarkovCayleyList_goldenMean_snoc_one (l : List (Fin 2)) :
    IsMarkovCayleyList goldenMeanAdjMatrix (l ++ [1]) ↔
      IsMarkovCayleyList goldenMeanAdjMatrix l ∧ l.getLast? ≠ some 1 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil =>
      change IsMarkovCayleyList goldenMeanAdjMatrix [a, 1] ↔ True ∧ some a ≠ some 1
      rw [isMarkovCayleyList_cons_cons, goldenMeanAdjMatrix_def]
      fin_cases a <;> decide
    | cons b tail =>
      change (goldenMeanAdjMatrix a b = 1 ∧
        IsMarkovCayleyList goldenMeanAdjMatrix ((b :: tail) ++ [1])) ↔
        (goldenMeanAdjMatrix a b = 1 ∧ IsMarkovCayleyList goldenMeanAdjMatrix (b :: tail)) ∧
        (b :: tail).getLast? ≠ some 1
      rw [ih, and_assoc]

/-- The $n$-th sphere $\mathcal{T}_n^{\mathcal{G}}$ of the golden-mean tree has cardinality
$|\mathcal{T}_n^{\mathcal{G}}| = F_{n+2} = a_{n+1}$ (`banaxialextension.tex` lines 591, 595). -/
theorem card_markovCayleySphere_goldenMean :
    ∀ n : ℕ, (markovCayleySphere goldenMeanAdjMatrix n).card = Nat.fib (n + 2)
  | 0 => by
    have heq : markovCayleySphere goldenMeanAdjMatrix 0 = {1} := by
      ext w
      simp only [mem_markovCayleySphere, Finset.mem_singleton, List.length_eq_zero_iff]
      refine ⟨fun h ↦ FreeMonoid.ext h.1, ?_⟩
      rintro rfl
      exact ⟨rfl, trivial⟩
    rw [heq]; rfl
  | 1 => by
    have heq : markovCayleySphere goldenMeanAdjMatrix 1 =
        {FreeMonoid.of 0, FreeMonoid.of 1} := by
      ext w
      simp only [mem_markovCayleySphere, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, _⟩
        rcases hw : w.toList with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · rw [hw] at hlen; contradiction
        · fin_cases a
          · left; exact FreeMonoid.ext hw
          · right; exact FreeMonoid.ext hw
        · rw [hw, List.length_cons, List.length_cons] at hlen; omega
      · rintro (rfl | rfl) <;> exact ⟨rfl, trivial⟩
    rw [heq, Finset.card_pair]
    · rfl
    · intro h
      have hlist := congrArg FreeMonoid.toList h
      injection hlist with h01
      nomatch h01
  | n + 2 => by
    have hsplit :
        markovCayleySphere goldenMeanAdjMatrix (n + 2) =
          (markovCayleySphere goldenMeanAdjMatrix (n + 1)).map
            (mulLeftEmbedding (FreeMonoid.of 0)) ∪
          (markovCayleySphere goldenMeanAdjMatrix n).map
            (mulLeftEmbedding (FreeMonoid.of 1 * FreeMonoid.of 0)) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_map, mem_markovCayleySphere,
        mulLeftEmbedding_apply]
      constructor
      · rintro ⟨hlen, hmc⟩
        rw [isMarkovCayleyWord_def] at hmc
        rcases hw : w.toList with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · rw [hw] at hlen; contradiction
        · rw [hw, List.length_singleton] at hlen; omega
        · rw [hw] at hlen hmc
          fin_cases a
          · left
            refine ⟨FreeMonoid.ofList (b :: rest), ?_, ?_⟩
            · rw [FreeMonoid.toList_ofList, isMarkovCayleyWord_def, FreeMonoid.toList_ofList]
              exact ⟨by simpa using hlen,
                (isMarkovCayleyList_goldenMean_cons_zero (b :: rest)).mp hmc⟩
            · apply FreeMonoid.ext
              simpa [FreeMonoid.toList_mul] using hw.symm
          · have h1 := (isMarkovCayleyList_goldenMean_cons_one b rest).mp hmc
            rcases h1 with ⟨rfl, hrest⟩
            right
            refine ⟨FreeMonoid.ofList rest, ?_, ?_⟩
            · rw [FreeMonoid.toList_ofList, isMarkovCayleyWord_def, FreeMonoid.toList_ofList]
              exact ⟨by simpa using hlen, hrest⟩
            · apply FreeMonoid.ext
              simpa [FreeMonoid.toList_mul] using hw.symm
      · rintro (⟨u, ⟨hlen, hmc⟩, rfl⟩ | ⟨u, ⟨hlen, hmc⟩, rfl⟩)
        · refine ⟨?_, ?_⟩
          · rw [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of,
              List.length_singleton, hlen]
            omega
          · rw [isMarkovCayleyWord_def] at hmc ⊢
            simpa [FreeMonoid.toList_mul,
              isMarkovCayleyList_goldenMean_cons_zero] using hmc
        · refine ⟨?_, ?_⟩
          · have h10 : (FreeMonoid.of (1 : Fin 2) * FreeMonoid.of 0).toList.length = 2 := rfl
            rw [FreeMonoid.toList_mul, List.length_append, h10, hlen]
            omega
          · rw [isMarkovCayleyWord_def] at hmc ⊢
            change IsMarkovCayleyList goldenMeanAdjMatrix (1 :: 0 :: u.toList)
            exact (isMarkovCayleyList_goldenMean_cons_one 0 u.toList).mpr ⟨rfl, hmc⟩
    have hdisj :
        Disjoint
          ((markovCayleySphere goldenMeanAdjMatrix (n + 1)).map
            (mulLeftEmbedding (FreeMonoid.of 0)))
          ((markovCayleySphere goldenMeanAdjMatrix n).map
            (mulLeftEmbedding (FreeMonoid.of 1 * FreeMonoid.of 0))) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_map.mp hw1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_map.mp hw2 with ⟨u2, _, heq⟩
      have hlist : (0 :: u1.toList : List (Fin 2)) = 1 :: 0 :: u2.toList :=
        congrArg FreeMonoid.toList heq.symm
      injection hlist with h01
      nomatch h01
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      card_markovCayleySphere_goldenMean (n + 1), card_markovCayleySphere_goldenMean n,
      Nat.add_comm (Nat.fib (n + 1 + 2)), ← Nat.fib_add_two]

/-- The $n$-ball $\Delta_n^{\mathcal{G}}$ of the golden-mean tree has cardinality
$|\Delta_n^{\mathcal{G}}| = \sum_{i=1}^{n+1} a_i = a_{n+3} - 2 = F_{n+4} - 2$
(`banaxialextension.tex` lines 595, 606). -/
theorem card_markovCayleyBall_goldenMean (n : ℕ) :
    (markovCayleyBall goldenMeanAdjMatrix n).card = Nat.fib (n + 4) - 2 := by
  induction n with
  | zero =>
    rw [card_markovCayleyBall_eq_sum_sphere, Finset.sum_range_one,
      card_markovCayleySphere_goldenMean 0]
    rfl
  | succ n ih =>
    rw [card_markovCayleyBall_eq_sum_sphere, Finset.sum_range_succ,
      ← card_markovCayleyBall_eq_sum_sphere, ih, card_markovCayleySphere_goldenMean (n + 1)]
    have h3 : n + 1 + 2 = n + 3 := by omega
    have h5 : n + 1 + 4 = n + 5 := by omega
    rw [h3, h5]
    have hge : 2 ≤ Nat.fib (n + 4) := by
      have : Nat.fib 3 ≤ Nat.fib (n + 4) := Nat.fib_mono (by omega)
      have hfib3 : Nat.fib 3 = 2 := rfl
      omega
    have hfib : Nat.fib (n + 3) + Nat.fib (n + 4) = Nat.fib (n + 5) := Nat.fib_add_two.symm
    omega

/-! ### 3. Block-cardinality formulas for $E \times X$ and $X \times E$ on $\mathcal{G}$ -/

private theorem markovCayleyChainLen_goldenMean_one {n : ℕ} {u : FreeMonoid (Fin 2)}
    (hu : u ∈ markovCayleyChainRoots goldenMeanAdjMatrix 1 n) :
    markovCayleyChainLen goldenMeanAdjMatrix 1 n u =
      if u.toList.length = n then 1 else 2 := by
  rcases mem_markovCayleyChainRoots.mp hu with ⟨huball, hulast⟩
  rcases mem_markovCayleyBall.mp huball with ⟨hulen, humc⟩
  have hnot2 : u * (FreeMonoid.of 1) ^ 2 ∉ markovCayleyBall goldenMeanAdjMatrix n := by
    rw [mem_markovCayleyBall]
    rintro ⟨_, hmc2⟩
    have hlist : (u * (FreeMonoid.of 1) ^ 2).toList = (u.toList ++ [1]) ++ [1] := by
      rw [FreeMonoid.toList_mul, toList_of_pow, List.replicate, List.replicate,
        List.append_assoc]
      rfl
    have h1 := (isMarkovCayleyList_goldenMean_snoc_one (u.toList ++ [1])).mp
      (by simpa [isMarkovCayleyWord_def, hlist] using hmc2)
    exact h1.2 (by simp)
  split_ifs with hlen_eq
  · have hnot1 : u * (FreeMonoid.of 1) ^ 1 ∉ markovCayleyBall goldenMeanAdjMatrix n := by
      rw [mem_markovCayleyBall]
      rintro ⟨hlen1, _⟩
      rw [pow_one, FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of,
        List.length_singleton, hlen_eq] at hlen1
      omega
    have hlt : markovCayleyChainLen goldenMeanAdjMatrix 1 n u ≤ 1 :=
      not_lt.mp (mt (mul_pow_mem_markovCayleyBall_iff goldenMeanAdjMatrix 1 n u 1).mpr hnot1)
    have hge : 1 ≤ markovCayleyChainLen goldenMeanAdjMatrix 1 n u :=
      (markovCayleyChainLen_bounds hu).1
    omega
  · have h1 : u * (FreeMonoid.of 1) ^ 1 ∈ markovCayleyBall goldenMeanAdjMatrix n := by
      rw [mem_markovCayleyBall, pow_one]
      refine ⟨?_, ?_⟩
      · rw [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of,
          List.length_singleton]
        omega
      · rw [isMarkovCayleyWord_def] at humc ⊢
        change IsMarkovCayleyList goldenMeanAdjMatrix (u.toList ++ [1])
        exact (isMarkovCayleyList_goldenMean_snoc_one u.toList).mpr ⟨humc, hulast⟩
    have hge2 : 2 ≤ markovCayleyChainLen goldenMeanAdjMatrix 1 n u :=
      (mul_pow_mem_markovCayleyBall_iff goldenMeanAdjMatrix 1 n u 1).mp h1
    have hle2 : markovCayleyChainLen goldenMeanAdjMatrix 1 n u ≤ 2 :=
      not_lt.mp (mt (mul_pow_mem_markovCayleyBall_iff goldenMeanAdjMatrix 1 n u 2).mpr hnot2)
    omega

private theorem card_chainRoots_goldenMean_one_length_eq {n : ℕ} (hn : 1 ≤ n) :
    ((markovCayleyChainRoots goldenMeanAdjMatrix 1 n).filter
      (fun u ↦ u.toList.length = n)).card =
      (markovCayleySphere goldenMeanAdjMatrix (n - 1)).card := by
  symm
  refine Finset.card_bij (fun w _ ↦ w * FreeMonoid.of 0) ?_ ?_ ?_
  · intro w hw
    rw [mem_markovCayleySphere] at hw
    rw [Finset.mem_filter, mem_markovCayleyChainRoots, mem_markovCayleyBall]
    have hlen : (w * FreeMonoid.of 0).toList.length = n := by
      rw [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of,
        List.length_singleton, hw.1]
      omega
    refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, hlen⟩
    · rw [isMarkovCayleyWord_def, FreeMonoid.toList_mul, FreeMonoid.toList_of,
        isMarkovCayleyList_goldenMean_snoc_zero]
      exact hw.2
    · rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.getLast?_append_of_ne_nil _ (by simp)]
      decide
  · intro w₁ _ w₂ _ heq
    apply FreeMonoid.ext
    have hlist : w₁.toList ++ [0] = w₂.toList ++ [0] :=
      congrArg FreeMonoid.toList heq
    exact List.append_inj_left' hlist rfl
  · intro u hu
    rw [Finset.mem_filter, mem_markovCayleyChainRoots, mem_markovCayleyBall] at hu
    rcases hu with ⟨⟨⟨_, humc⟩, hulast⟩, hulen⟩
    have hne : u.toList ≠ [] := by
      intro h; rw [h, List.length_nil] at hulen; omega
    rcases List.eq_nil_or_concat u.toList with hnil | ⟨init, a, hsnoc⟩
    · exact absurd hnil hne
    · rw [List.concat_eq_append] at hsnoc
      have ha0 : a = 0 := by
        rw [hsnoc, List.getLast?_append_of_ne_nil _ (by simp)] at hulast
        fin_cases a
        · rfl
        · exact absurd rfl hulast
      subst ha0
      refine ⟨FreeMonoid.ofList init, ?_, ?_⟩
      · rw [mem_markovCayleySphere, FreeMonoid.toList_ofList, isMarkovCayleyWord_def,
          FreeMonoid.toList_ofList]
        have hlen_init : init.length = n - 1 := by
          have h0 := congrArg List.length hsnoc
          rw [hulen, List.length_append, List.length_singleton] at h0
          omega
        rw [isMarkovCayleyWord_def, hsnoc, isMarkovCayleyList_goldenMean_snoc_zero] at humc
        exact ⟨hlen_init, humc⟩
      · apply FreeMonoid.ext
        simpa [FreeMonoid.toList_mul] using hsnoc.symm

private theorem card_chainRoots_goldenMean_one_length_ne {n : ℕ} (hn : 1 ≤ n) :
    ((markovCayleyChainRoots goldenMeanAdjMatrix 1 n).filter
      (fun u ↦ ¬ u.toList.length = n)).card =
      Nat.fib (n + 2) - 1 ∧
      2 * (Nat.fib (n + 2) - 1) =
        (markovCayleyBall goldenMeanAdjMatrix n).card -
          (markovCayleySphere goldenMeanAdjMatrix (n - 1)).card := by
  let S := markovCayleyChainRoots goldenMeanAdjMatrix 1 n
  have hsum := sum_markovCayleyChainLen_eq_card_ball goldenMeanAdjMatrix 1 n
  have hcongr :
      ∑ u ∈ S, markovCayleyChainLen goldenMeanAdjMatrix 1 n u =
        ∑ u ∈ S, (if u.toList.length = n then 1 else 2) :=
    Finset.sum_congr rfl fun u hu ↦ markovCayleyChainLen_goldenMean_one hu
  rw [hcongr, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    mul_one, mul_comm _ 2] at hsum
  have hcard1 := card_chainRoots_goldenMean_one_length_eq hn
  have hfib_sphere : (markovCayleySphere goldenMeanAdjMatrix (n - 1)).card =
      Nat.fib (n + 1) := by
    rw [card_markovCayleySphere_goldenMean]
    congr 1; omega
  have hball := card_markovCayleyBall_goldenMean n
  have hfib4 : Nat.fib (n + 4) = Nat.fib (n + 1) + 2 * Nat.fib (n + 2) := by
    have h1 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have h2 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    omega
  have hge1 : 1 ≤ Nat.fib (n + 2) := by
    have : Nat.fib 2 ≤ Nat.fib (n + 2) := Nat.fib_mono (by omega)
    have hfib2 : Nat.fib 2 = 1 := rfl
    omega
  dsimp [S] at hsum
  rw [hcard1] at hsum
  rw [hfib_sphere, hball] at hsum ⊢
  omega

/-- **Exact block-cardinality formula for $E \times X$ on the golden-mean tree $\mathcal{G}$**
(`banaxialextension.tex` Equations (589) and (593)): for $n \ge 1$ and any non-empty
shift-invariant $1$-dimensional shift space $X \subseteq A^{\mathbb{N}}$,
$$|\mathcal{P}(\Delta_n^{\mathcal{G}}, E \times X)|
  = |\mathcal{P}(\mathbb{Z}_1, X)|^{|\mathcal{T}_{n-1}^{\mathcal{G}}|}
    \cdot |\mathcal{P}(\mathbb{Z}_2, X)|^{\frac{|\Delta_n^{\mathcal{G}}| -
      |\mathcal{T}_{n-1}^{\mathcal{G}}|}{2}}
  = |\mathcal{P}(\mathbb{Z}_1, X)|^{F_{n+1}}
    \cdot |\mathcal{P}(\mathbb{Z}_2, X)|^{F_{n+2} - 1}.$$ -/
theorem markovCayleyProjCard_goldenMean_full_left {A : Type*} {X : Set (ℕ → A)}
    (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) {n : ℕ} (hn : 1 ≤ n) :
    markovCayleyProjCard goldenMeanAdjMatrix ![Set.univ, X] n =
      (wordComplexity X 1) ^ (Nat.fib (n + 1)) *
        (wordComplexity X 2) ^ (Nat.fib (n + 2) - 1) ∧
    markovCayleyProjCard goldenMeanAdjMatrix ![Set.univ, X] n =
      (wordComplexity X 1) ^ ((markovCayleySphere goldenMeanAdjMatrix (n - 1)).card) *
        (wordComplexity X 2) ^
          (((markovCayleyBall goldenMeanAdjMatrix n).card -
            (markovCayleySphere goldenMeanAdjMatrix (n - 1)).card) / 2) := by
  have hmain :
      markovCayleyProjCard goldenMeanAdjMatrix ![Set.univ, X] n =
        (wordComplexity X 1) ^ (Nat.fib (n + 1)) *
          (wordComplexity X 2) ^ (Nat.fib (n + 2) - 1) := by
    rw [markovCayleyProjCard_full_left goldenMeanAdjMatrix hX hinv n]
    have hcongr :
        ∏ u ∈ markovCayleyChainRoots goldenMeanAdjMatrix 1 n,
          wordComplexity X (markovCayleyChainLen goldenMeanAdjMatrix 1 n u) =
        ∏ u ∈ markovCayleyChainRoots goldenMeanAdjMatrix 1 n,
          (if u.toList.length = n then wordComplexity X 1 else wordComplexity X 2) := by
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      rw [markovCayleyChainLen_goldenMean_one hu]
      split_ifs <;> rfl
    rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      card_chainRoots_goldenMean_one_length_eq hn,
      (card_chainRoots_goldenMean_one_length_ne hn).1,
      card_markovCayleySphere_goldenMean]
    have hsub : n - 1 + 2 = n + 1 := by omega
    rw [hsub]
  refine ⟨hmain, ?_⟩
  rw [hmain, ← (card_chainRoots_goldenMean_one_length_ne hn).2,
    Nat.mul_div_right _ (by omega), card_markovCayleySphere_goldenMean]
  have hsub : n - 1 + 2 = n + 1 := by omega
  rw [hsub]

private theorem isMarkovCayleyList_goldenMean_append_replicate_zero
    {l : List (Fin 2)} (hl : IsMarkovCayleyList goldenMeanAdjMatrix l) :
    ∀ k : ℕ, IsMarkovCayleyList goldenMeanAdjMatrix (l ++ List.replicate k 0)
  | 0 => by simpa using hl
  | k + 1 => by
    have hrep : List.replicate (k + 1) (0 : Fin 2) = List.replicate k 0 ++ [0] := by
      rw [← List.replicate_succ']
    rw [hrep, ← List.append_assoc, isMarkovCayleyList_goldenMean_snoc_zero]
    exact isMarkovCayleyList_goldenMean_append_replicate_zero hl k

private theorem markovCayleyChainLen_goldenMean_zero {n : ℕ} {u : FreeMonoid (Fin 2)}
    (hu : u ∈ markovCayleyChainRoots goldenMeanAdjMatrix 0 n) :
    markovCayleyChainLen goldenMeanAdjMatrix 0 n u = n + 1 - u.toList.length := by
  rcases mem_markovCayleyChainRoots.mp hu with ⟨huball, _⟩
  rcases mem_markovCayleyBall.mp huball with ⟨hulen, humc⟩
  have hiff : ∀ k : ℕ,
      u * (FreeMonoid.of 0) ^ k ∈ markovCayleyBall goldenMeanAdjMatrix n ↔
        k < n + 1 - u.toList.length := by
    intro k
    rw [mem_markovCayleyBall, FreeMonoid.toList_mul, List.length_append, toList_of_pow,
      List.length_replicate, isMarkovCayleyWord_def, FreeMonoid.toList_mul, toList_of_pow]
    refine ⟨fun h ↦ by omega, fun hk ↦ ⟨by omega,
      isMarkovCayleyList_goldenMean_append_replicate_zero humc k⟩⟩
  have h1 : markovCayleyChainLen goldenMeanAdjMatrix 0 n u ≤ n + 1 - u.toList.length := by
    by_contra hlt
    rw [not_le] at hlt
    have hmem := (mul_pow_mem_markovCayleyBall_iff goldenMeanAdjMatrix 0 n u
      (n + 1 - u.toList.length)).mpr hlt
    exact (lt_irrefl _) ((hiff _).mp hmem)
  have h2 : n + 1 - u.toList.length ≤ markovCayleyChainLen goldenMeanAdjMatrix 0 n u := by
    have hpos : 0 < n + 1 - u.toList.length := by omega
    have hmem := (hiff (n - u.toList.length)).mpr (by omega)
    have hlt := (mul_pow_mem_markovCayleyBall_iff goldenMeanAdjMatrix 0 n u
      (n - u.toList.length)).mp hmem
    omega
  omega

private theorem card_chainRoots_goldenMean_zero_of_length {n m : ℕ} (hmn : m ≤ n) :
    ((markovCayleyChainRoots goldenMeanAdjMatrix 0 n).filter
      (fun u ↦ u.toList.length = m)).card =
      if m = 0 then 1 else if m = 1 then 1 else Nat.fib m := by
  rcases m with _ | _ | m
  · have heq :
        (markovCayleyChainRoots goldenMeanAdjMatrix 0 n).filter
          (fun u ↦ u.toList.length = 0) = {1} := by
      ext u
      simp only [Finset.mem_filter, mem_markovCayleyChainRoots, mem_markovCayleyBall,
        Finset.mem_singleton, List.length_eq_zero_iff]
      refine ⟨fun h ↦ FreeMonoid.ext h.2, ?_⟩
      rintro rfl
      exact ⟨⟨⟨Nat.zero_le n, trivial⟩, by simp⟩, rfl⟩
    rw [heq]; rfl
  · have heq :
        (markovCayleyChainRoots goldenMeanAdjMatrix 0 n).filter
          (fun u ↦ u.toList.length = 1) = {FreeMonoid.of 1} := by
      ext u
      simp only [Finset.mem_filter, mem_markovCayleyChainRoots, mem_markovCayleyBall,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hlast⟩, hlen⟩
        rcases hu : u.toList with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · rw [hu] at hlen; contradiction
        · rw [hu] at hlast
          fin_cases a
          · exact absurd rfl hlast
          · exact FreeMonoid.ext hu
        · rw [hu, List.length_cons, List.length_cons] at hlen; omega
      · rintro rfl
        refine ⟨⟨⟨by simpa using hmn, trivial⟩, by decide⟩, rfl⟩
    rw [heq]; rfl
  · have hm0 : m + 2 ≠ 0 := by omega
    have hm1 : m + 2 ≠ 1 := by omega
    simp only [hm0, hm1, ↓reduceIte]
    rw [← card_markovCayleySphere_goldenMean m]
    symm
    refine Finset.card_bij (fun w _ ↦ w * FreeMonoid.of 0 * FreeMonoid.of 1) ?_ ?_ ?_
    · intro w hw
      rw [mem_markovCayleySphere] at hw
      rw [Finset.mem_filter, mem_markovCayleyChainRoots, mem_markovCayleyBall]
      have hlist : (w * FreeMonoid.of 0 * FreeMonoid.of 1).toList =
          (w.toList ++ [0]) ++ [1] := by
        simp [FreeMonoid.toList_mul]
      have hlen : (w * FreeMonoid.of 0 * FreeMonoid.of 1).toList.length = m + 2 := by
        rw [hlist, List.length_append, List.length_append, hw.1]
        rfl
      refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, hlen⟩
      · rw [isMarkovCayleyWord_def, hlist, isMarkovCayleyList_goldenMean_snoc_one,
          isMarkovCayleyList_goldenMean_snoc_zero]
        refine ⟨hw.2, ?_⟩
        rw [List.getLast?_append_of_ne_nil _ (by simp)]
        decide
      · rw [hlist, List.getLast?_append_of_ne_nil _ (by simp)]
        decide
    · intro w₁ _ w₂ _ heq
      apply FreeMonoid.ext
      have hlist : (w₁.toList ++ [0]) ++ [1] = (w₂.toList ++ [0]) ++ [1] := by
        simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList heq
      exact List.append_inj_left' (List.append_inj_left' hlist rfl) rfl
    · intro u hu
      rw [Finset.mem_filter, mem_markovCayleyChainRoots, mem_markovCayleyBall] at hu
      rcases hu with ⟨⟨⟨_, humc⟩, hulast⟩, hulen⟩
      have hne1 : u.toList ≠ [] := by intro h; rw [h] at hulen; contradiction
      rcases List.eq_nil_or_concat u.toList with hnil | ⟨init1, a, hsnoc1⟩
      · exact absurd hnil hne1
      · rw [List.concat_eq_append] at hsnoc1
        have ha1 : a = 1 := by
          rw [hsnoc1, List.getLast?_append_of_ne_nil _ (by simp)] at hulast
          fin_cases a
          · exact absurd rfl hulast
          · rfl
        subst ha1
        rw [isMarkovCayleyWord_def, hsnoc1, isMarkovCayleyList_goldenMean_snoc_one] at humc
        have hlen1 : init1.length = m + 1 := by
          have h0 := congrArg List.length hsnoc1
          rw [hulen, List.length_append, List.length_singleton] at h0
          omega
        have hne2 : init1 ≠ [] := by intro h; rw [h] at hlen1; contradiction
        rcases List.eq_nil_or_concat init1 with hnil2 | ⟨init2, b, hsnoc2⟩
        · exact absurd hnil2 hne2
        · rw [List.concat_eq_append] at hsnoc2
          have hb0 : b = 0 := by
            have hlast2 := humc.2
            rw [hsnoc2, List.getLast?_append_of_ne_nil _ (by simp)] at hlast2
            fin_cases b
            · rfl
            · exact absurd rfl hlast2
          subst hb0
          have hmc2 : IsMarkovCayleyList goldenMeanAdjMatrix init2 :=
            (isMarkovCayleyList_goldenMean_snoc_zero init2).mp (by rw [← hsnoc2]; exact humc.1)
          have hlen2 : init2.length = m := by
            have h0 := congrArg List.length hsnoc2
            rw [hlen1, List.length_append, List.length_singleton] at h0
            omega
          refine ⟨FreeMonoid.ofList init2, ?_, ?_⟩
          · rw [mem_markovCayleySphere, FreeMonoid.toList_ofList, isMarkovCayleyWord_def,
              FreeMonoid.toList_ofList]
            exact ⟨hlen2, hmc2⟩
          · apply FreeMonoid.ext
            rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_ofList,
              FreeMonoid.toList_of, FreeMonoid.toList_of, ← hsnoc2, ← hsnoc1]

/-- **Exact block-cardinality formula for $X \times E$ on the golden-mean tree $\mathcal{G}$**
(`banaxialextension.tex` Equations (614), (618), (622), (626)): for $n \ge 1$ and any
non-empty shift-invariant $1$-dimensional shift space $X \subseteq A^{\mathbb{N}}$,
$$|\mathcal{P}(\Delta_n^{\mathcal{G}}, X \times E)|
  = |\mathcal{P}(\mathbb{Z}_{n+1}, X)| \cdot |\mathcal{P}(\mathbb{Z}_n, X)|
    \cdot \prod_{i=1}^{n-1} |\mathcal{P}(\mathbb{Z}_i, X)|^{F_{n-i+1}}.$$ -/
theorem markovCayleyProjCard_goldenMean_full_right {A : Type*} {X : Set (ℕ → A)}
    (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) {n : ℕ} (hn : 1 ≤ n) :
    markovCayleyProjCard goldenMeanAdjMatrix ![X, Set.univ] n =
      wordComplexity X (n + 1) * wordComplexity X n *
        ∏ i ∈ Finset.Icc 1 (n - 1),
          (wordComplexity X i) ^ (Nat.fib (n - i + 1)) := by
  rw [markovCayleyProjCard_full_right goldenMeanAdjMatrix hX hinv n]
  let S := markovCayleyChainRoots goldenMeanAdjMatrix 0 n
  have hcongr :
      ∏ u ∈ S, wordComplexity X (markovCayleyChainLen goldenMeanAdjMatrix 0 n u) =
      ∏ u ∈ S, wordComplexity X (n + 1 - u.toList.length) :=
    Finset.prod_congr rfl fun u hu ↦ by rw [markovCayleyChainLen_goldenMean_zero hu]
  rw [hcongr]
  have hmaps : ∀ u ∈ S, u.toList.length ∈ Finset.range (n + 1) := fun u hu ↦ by
    rw [Finset.mem_range]
    have hlen := (mem_markovCayleyBall.mp (mem_markovCayleyChainRoots.mp hu).1).1
    omega
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  have hfiber :
      ∏ m ∈ Finset.range (n + 1),
        ∏ u ∈ S.filter (fun u ↦ u.toList.length = m),
          wordComplexity X (n + 1 - u.toList.length) =
      ∏ m ∈ Finset.range (n + 1),
        (wordComplexity X (n + 1 - m)) ^
          (if m = 0 then 1 else if m = 1 then 1 else Nat.fib m) := by
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hinner :
        ∏ u ∈ S.filter (fun u ↦ u.toList.length = m),
          wordComplexity X (n + 1 - u.toList.length) =
        ∏ _u ∈ S.filter (fun u ↦ u.toList.length = m),
          wordComplexity X (n + 1 - m) :=
      Finset.prod_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
    rw [hinner, Finset.prod_const, card_chainRoots_goldenMean_zero_of_length hm_le]
  rw [hfiber]
  rcases n with _ | n'
  · omega
  · rw [Finset.prod_range_succ' _ (n' + 1), Finset.prod_range_succ' _ n']
    simp only [Nat.sub_zero, pow_one, ↓reduceIte, Nat.add_sub_cancel_right]
    have hprod_bij :
        (∏ k ∈ Finset.range n',
          wordComplexity X (n' + 1 + 1 - (k + 1 + 1)) ^
            (if k + 1 + 1 = 0 then 1 else if k + 1 + 1 = 1 then 1 else Nat.fib (k + 1 + 1))) =
        ∏ i ∈ Finset.Icc 1 n', wordComplexity X i ^ Nat.fib (n' + 1 - i + 1) := by
      refine Finset.prod_bij (fun k _ ↦ n' - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_range] at hk₁ hk₂
        omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        exact ⟨n' - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_range] at hk
        have h1 : n' + 1 + 1 - (k + 1 + 1) = n' - k := by omega
        have h2 : n' + 1 - (n' - k) + 1 = k + 1 + 1 := by omega
        have hk0 : k + 1 + 1 ≠ 0 := by omega
        have hk1 : k + 1 + 1 ≠ 1 := by omega
        simp only [hk0, hk1, ↓reduceIte, h1, h2]
    rw [hprod_bij]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_one]
    ring

/-! ### 4. Binet asymptotics and proof of Theorem 4.1 -/

private theorem abs_goldenConj_lt_one : |Real.goldenConj| < 1 := by
  rw [abs_lt]
  exact ⟨Real.neg_one_lt_goldenConj, lt_trans Real.goldenConj_neg zero_lt_one⟩

private theorem tendsto_fib_sub_div_pow_goldenRatio (k : ℕ) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((Nat.fib (n + k) : ℝ) - c) / Real.goldenRatio ^ (n + k))
      atTop (𝓝 (1 / Real.sqrt 5)) := by
  have hrho_gt := Real.one_lt_goldenRatio
  have hrho_pos := Real.goldenRatio_pos
  have hconj := abs_goldenConj_lt_one
  have hq : |Real.goldenConj / Real.goldenRatio| < 1 := by
    rw [abs_div, abs_of_pos hrho_pos, div_lt_iff₀ hrho_pos]
    linarith
  have hpow1 : Tendsto (fun n : ℕ ↦ (Real.goldenConj / Real.goldenRatio) ^ (n + k))
      atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).comp (tendsto_add_atTop_nat k)
  have hpow2 : Tendsto (fun n : ℕ ↦ (Real.goldenRatio⁻¹) ^ (n + k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hrho_pos.le)
      (inv_lt_one_of_one_lt₀ hrho_gt)).comp (tendsto_add_atTop_nat k)
  have hlim :
      Tendsto (fun n : ℕ ↦
        (1 - (Real.goldenConj / Real.goldenRatio) ^ (n + k)) / Real.sqrt 5 -
          c * (Real.goldenRatio⁻¹) ^ (n + k))
        atTop (𝓝 ((1 - 0) / Real.sqrt 5 - c * 0)) :=
    ((tendsto_const_nhds.sub hpow1).div_const (Real.sqrt 5)).sub (hpow2.const_mul c)
  rw [sub_zero, mul_zero, sub_zero] at hlim
  refine hlim.congr fun n ↦ ?_
  have h5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hrn : Real.goldenRatio ^ (n + k) ≠ 0 := pow_ne_zero _ hrho_pos.ne'
  rw [Real.coe_fib_eq (n + k), div_pow, inv_pow]
  field_simp [h5, hrn]

private theorem card_markovCayleyBall_goldenMean_cast (n : ℕ) :
    ((markovCayleyBall goldenMeanAdjMatrix n).card : ℝ) = (Nat.fib (n + 4) : ℝ) - 2 := by
  rw [card_markovCayleyBall_goldenMean]
  have hge : 2 ≤ Nat.fib (n + 4) := by
    have : Nat.fib 3 ≤ Nat.fib (n + 4) := Nat.fib_mono (by omega)
    have hfib3 : Nat.fib 3 = 2 := rfl
    omega
  rw [Nat.cast_sub hge, Nat.cast_ofNat]

private theorem tendsto_fib_ratio_goldenMean (k : ℕ) (hk : k ≤ 4) (c : ℝ) :
    Tendsto (fun n : ℕ ↦
      ((Nat.fib (n + k) : ℝ) - c) / ((markovCayleyBall goldenMeanAdjMatrix n).card : ℝ))
      atTop (𝓝 (1 / Real.goldenRatio ^ (4 - k))) := by
  have hnum := tendsto_fib_sub_div_pow_goldenRatio k c
  have hden := tendsto_fib_sub_div_pow_goldenRatio 4 2
  have h5 : (1 : ℝ) / Real.sqrt 5 ≠ 0 := one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hquot := (hnum.div hden h5).const_mul (1 / Real.goldenRatio ^ (4 - k))
  rw [div_self h5, mul_one] at hquot
  refine hquot.congr fun n ↦ ?_
  dsimp
  rw [card_markovCayleyBall_goldenMean_cast]
  have hpow :
      Real.goldenRatio ^ (n + 4) = Real.goldenRatio ^ (n + k) * Real.goldenRatio ^ (4 - k) := by
    rw [← pow_add]; congr 1; omega
  have hr1 : Real.goldenRatio ^ (n + k) ≠ 0 := pow_ne_zero _ Real.goldenRatio_pos.ne'
  have hr2 : Real.goldenRatio ^ (4 - k) ≠ 0 := pow_ne_zero _ Real.goldenRatio_pos.ne'
  rw [hpow]
  field_simp [hr1, hr2]

/-- **Theorem 4.1 (Part 1, $E \times X$) — `HasMarkovCayleyEntropy` form**
(`banaxialextension.tex` lines 582--610): for any non-empty shift-invariant
$1$-dimensional subshift $X \subseteq A^{\mathbb{N}}$ over a finite alphabet $A$,
$$h^{\mathcal{G}}(E \times X)
  = \frac{\log |\mathcal{P}(\mathbb{Z}_1, X)|}{\rho^3}
    + \frac{\log |\mathcal{P}(\mathbb{Z}_2, X)|}{\rho^2}.$$ -/
theorem hasMarkovCayleyEntropy_goldenMean_full_left {A : Type*} [Finite A]
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) :
    HasMarkovCayleyEntropy goldenMeanAdjMatrix ![Set.univ, X]
      (Real.log (wordComplexity X 1) / Real.goldenRatio ^ 3 +
        Real.log (wordComplexity X 2) / Real.goldenRatio ^ 2) := by
  rw [hasMarkovCayleyEntropy_def]
  have h1 := (tendsto_fib_ratio_goldenMean 1 (by omega) 0).mul_const
    (Real.log (wordComplexity X 1))
  have h2 := (tendsto_fib_ratio_goldenMean 2 (by omega) 1).mul_const
    (Real.log (wordComplexity X 2))
  have hsum := h1.add h2
  simp only [one_div_mul_eq_div] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [markovCayleyEntropyRatio_def,
    (markovCayleyProjCard_goldenMean_full_left hX hinv hn).1]
  have hpos1 : (wordComplexity X 1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_wordComplexity hX 1))
  have hpos2 : (wordComplexity X 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_wordComplexity hX 2))
  have hge1 : 1 ≤ Nat.fib (n + 2) := by
    have : Nat.fib 2 ≤ Nat.fib (n + 2) := Nat.fib_mono (by omega)
    have hfib2 : Nat.fib 2 = 1 := rfl
    omega
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Real.log_mul (pow_ne_zero _ hpos1) (pow_ne_zero _ hpos2),
    Real.log_pow, Real.log_pow, Nat.cast_sub hge1, Nat.cast_one]
  ring

/-- **Theorem 4.1 (Part 1, $E \times X$)** (`banaxialextension.tex`
line 583):
$$h^{\mathcal{G}}(E \times X)
  = \frac{\log |\mathcal{P}(\mathbb{Z}_1, X)|}{\rho^3}
    + \frac{\log |\mathcal{P}(\mathbb{Z}_2, X)|}{\rho^2}.$$ -/
theorem theorem_4_1_full_left {A : Type*} [Finite A]
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) :
    markovCayleyEntropy goldenMeanAdjMatrix ![Set.univ, X] =
      Real.log (wordComplexity X 1) / Real.goldenRatio ^ 3 +
        Real.log (wordComplexity X 2) / Real.goldenRatio ^ 2 :=
  (hasMarkovCayleyEntropy_goldenMean_full_left hX hinv).markovCayleyEntropy_eq

private theorem wordComplexity_le_natCard_pow {A : Type*} [Finite A] (X : Set (ℕ → A))
    (k : ℕ) :
    wordComplexity X k ≤ Nat.card A ^ k := by
  cases nonempty_fintype A; classical
  rw [Nat.card_eq_fintype_card]
  exact wordComplexity_le_card_pow X k

private theorem log_wordComplexity_bounds {A : Type*} [Finite A] (X : Set (ℕ → A)) (k : ℕ) :
    0 ≤ Real.log (wordComplexity X k) ∧
      Real.log (wordComplexity X k) ≤ (k : ℝ) * Real.log (Nat.card A) := by
  refine ⟨Real.log_natCast_nonneg _, ?_⟩
  by_cases h0 : wordComplexity X k = 0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · calc
      Real.log (wordComplexity X k) ≤ Real.log ((Nat.card A ^ k : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))
          (Nat.cast_le.mpr (wordComplexity_le_natCard_pow X k))
      _ = (k : ℝ) * Real.log (Nat.card A) := by rw [Nat.cast_pow, Real.log_pow]

/-- Summability of the golden-mean tree right-extension entropy series
$\sum_{j=0}^\infty \frac{\log |\mathcal{P}(\mathbb{Z}_{j+1}, X)|}{\rho^{j+4}}$
(`banaxialextension.tex` line 633). -/
theorem summable_log_wordComplexity_div_goldenRatio_pow {A : Type*} [Finite A]
    (X : Set (ℕ → A)) :
    Summable (fun j : ℕ ↦
      Real.log (wordComplexity X (j + 1)) / Real.goldenRatio ^ (j + 4)) := by
  have hrho_gt := Real.one_lt_goldenRatio
  have hrho_pos := Real.goldenRatio_pos
  have hinv_nonneg : 0 ≤ Real.goldenRatio⁻¹ := inv_nonneg.mpr hrho_pos.le
  have hinv_lt : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ hrho_gt
  have hnorm : ‖Real.goldenRatio⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg hinv_nonneg]; exact hinv_lt
  have h1 : Summable (fun j : ℕ ↦ (j : ℝ) * (Real.goldenRatio⁻¹) ^ j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h2 : Summable (fun j : ℕ ↦ (Real.goldenRatio⁻¹) ^ j) :=
    summable_geometric_of_lt_one hinv_nonneg hinv_lt
  have hdom :
      Summable (fun j : ℕ ↦
        (Real.log (Nat.card A) / Real.goldenRatio ^ 4) *
          (((j : ℝ) + 1) * (Real.goldenRatio⁻¹) ^ j)) := by
    refine ((h1.add h2).mul_left (Real.log (Nat.card A) / Real.goldenRatio ^ 4)).congr
      fun j ↦ ?_
    ring
  refine Summable.of_nonneg_of_le
    (fun j ↦ div_nonneg (log_wordComplexity_bounds X (j + 1)).1 (pow_nonneg hrho_pos.le _))
    (fun j ↦ ?_) hdom
  have hpow_pos : 0 < Real.goldenRatio ^ (j + 4) := pow_pos hrho_pos (j + 4)
  calc
    Real.log (wordComplexity X (j + 1)) / Real.goldenRatio ^ (j + 4)
      ≤ (((j + 1 : ℕ) : ℝ) * Real.log (Nat.card A)) / Real.goldenRatio ^ (j + 4) :=
        div_le_div_of_nonneg_right (log_wordComplexity_bounds X (j + 1)).2 hpow_pos.le
    _ = (Real.log (Nat.card A) / Real.goldenRatio ^ 4) *
          (((j : ℝ) + 1) * (Real.goldenRatio⁻¹) ^ j) := by
        push_cast; rw [pow_add Real.goldenRatio j 4, inv_pow]; field_simp [hpow_pos.ne']

private theorem tendsto_poly_div_goldenMeanBall (p : ℕ) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) + 2) ^ p / ((markovCayleyBall goldenMeanAdjMatrix n).card : ℝ))
      atTop (𝓝 0) := by
  have hrho_gt := Real.one_lt_goldenRatio
  have hrho_pos := Real.goldenRatio_pos
  have hinv_nonneg : 0 ≤ Real.goldenRatio⁻¹ := inv_nonneg.mpr hrho_pos.le
  have hinv_lt : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ hrho_gt
  have hnorm : ‖Real.goldenRatio⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg hinv_nonneg]; exact hinv_lt
  have hpoly : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ p * (Real.goldenRatio⁻¹) ^ m) atTop (𝓝 0) :=
    (summable_pow_mul_geometric_of_norm_lt_one p hnorm).tendsto_atTop_zero
  have hpoly_shift :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ p * (Real.goldenRatio⁻¹) ^ (n + 2))
        atTop (𝓝 0) := by
    have hcomp := hpoly.comp (tendsto_add_atTop_nat 2)
    refine hcomp.congr fun n ↦ ?_
    dsimp; push_cast; rfl
  have hden := tendsto_fib_sub_div_pow_goldenRatio 4 2
  have h5 : (1 : ℝ) / Real.sqrt 5 ≠ 0 := one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hquot := ((hpoly_shift.div hden h5).mul_const (Real.goldenRatio⁻¹ ^ 2))
  rw [zero_div, zero_mul] at hquot
  refine hquot.congr fun n ↦ ?_
  dsimp
  rw [card_markovCayleyBall_goldenMean_cast]
  have hpow :
      Real.goldenRatio ^ (n + 4) = Real.goldenRatio ^ (n + 2) * Real.goldenRatio ^ 2 := by
    rw [← pow_add]
  have hr1 : Real.goldenRatio ^ (n + 2) ≠ 0 := pow_ne_zero _ hrho_pos.ne'
  have hr2 : Real.goldenRatio ^ 2 ≠ 0 := pow_ne_zero _ hrho_pos.ne'
  rw [hpow, inv_pow, inv_pow]
  field_simp [hr1, hr2]

/-- **Theorem 4.1 (Part 2, $X \times E$) — `HasMarkovCayleyEntropy` form**
(`banaxialextension.tex` lines 582--584, 612--635, $0$-indexed series):
for any non-empty shift-invariant $1$-dimensional subshift $X \subseteq A^{\mathbb{N}}$ over a
finite alphabet $A$,
$$h^{\mathcal{G}}(X \times E)
  = \sum_{j=0}^\infty \frac{\log |\mathcal{P}(\mathbb{Z}_{j+1}, X)|}{\rho^{j+4}}.$$ -/
theorem hasMarkovCayleyEntropy_goldenMean_full_right {A : Type*} [Finite A]
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) :
    HasMarkovCayleyEntropy goldenMeanAdjMatrix ![X, Set.univ]
      (∑' j : ℕ, Real.log (wordComplexity X (j + 1)) / Real.goldenRatio ^ (j + 4)) := by
  rw [hasMarkovCayleyEntropy_def]
  let c : ℕ → ℝ := fun k ↦ Real.log (wordComplexity X k)
  let S : ℝ := ∑' j : ℕ, c (j + 1) / Real.goldenRatio ^ (j + 4)
  have h5_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hmain_coeff :
      Tendsto (fun n : ℕ ↦
        (Real.goldenRatio ^ (n + 4) / Real.sqrt 5) /
          ((markovCayleyBall goldenMeanAdjMatrix n).card : ℝ))
        atTop (𝓝 1) := by
    have hden := tendsto_fib_sub_div_pow_goldenRatio 4 2
    have h5_inv : (1 : ℝ) / Real.sqrt 5 ≠ 0 := one_div_ne_zero h5_ne
    have hinv_lim := (tendsto_const_nhds (x := 1 / Real.sqrt 5)).div hden h5_inv
    rw [div_self h5_inv] at hinv_lim
    refine hinv_lim.congr fun n ↦ ?_
    dsimp
    rw [card_markovCayleyBall_goldenMean_cast]
    have hr : Real.goldenRatio ^ (n + 4) ≠ 0 := pow_ne_zero _ Real.goldenRatio_pos.ne'
    field_simp [h5_ne, hr]
  have hpart :
      Tendsto (fun n : ℕ ↦
        ∑ j ∈ Finset.range (n - 1), c (j + 1) / Real.goldenRatio ^ (j + 4))
        atTop (𝓝 S) := by
    have hsum := (summable_log_wordComplexity_div_goldenRatio_pow X).hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
    exact hsum.comp hsub
  have hmain := hmain_coeff.mul hpart
  rw [one_mul] at hmain
  let rem : ℕ → ℝ := fun n ↦
    (c (n + 1) + c n -
      (∑ j ∈ Finset.range (n - 1), Real.goldenConj ^ (n - j) * c (j + 1)) / Real.sqrt 5) /
      ((markovCayleyBall goldenMeanAdjMatrix n).card : ℝ)
  have hrem : Tendsto rem atTop (𝓝 0) := by
    have hbound := (tendsto_poly_div_goldenMeanBall 2).const_mul (Real.log (Nat.card A))
    rw [mul_zero] at hbound
    have hneg := hbound.neg
    rw [neg_zero] at hneg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hbound (fun n ↦ ?_) (fun n ↦ ?_)
    all_goals
      have hcard_nonneg : (0 : ℝ) ≤ ((markovCayleyBall goldenMeanAdjMatrix n).card : ℝ) :=
        Nat.cast_nonneg _
      have hc_le : ∀ k ≤ n + 1, |c k| ≤ ((n : ℝ) + 2) * Real.log (Nat.card A) := by
        intro k hk
        rw [abs_of_nonneg (log_wordComplexity_bounds X k).1]
        calc
          c k ≤ (k : ℝ) * Real.log (Nat.card A) := (log_wordComplexity_bounds X k).2
          _ ≤ ((n : ℝ) + 2) * Real.log (Nat.card A) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
            have : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk
            push_cast at this; linarith
      have hsum_abs :
          |(∑ j ∈ Finset.range (n - 1), Real.goldenConj ^ (n - j) * c (j + 1)) /
              Real.sqrt 5| ≤
            ((n : ℝ) - 1 + 1) * (((n : ℝ) + 2) * Real.log (Nat.card A)) := by
        have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt 5 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        calc
          |(∑ j ∈ Finset.range (n - 1), Real.goldenConj ^ (n - j) * c (j + 1)) /
              Real.sqrt 5|
            = |∑ j ∈ Finset.range (n - 1), Real.goldenConj ^ (n - j) * c (j + 1)| /
                Real.sqrt 5 := by
              rw [abs_div, abs_of_pos h5_pos]
          _ ≤ |∑ j ∈ Finset.range (n - 1), Real.goldenConj ^ (n - j) * c (j + 1)| / 1 :=
              div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hsqrt_ge
          _ = |∑ j ∈ Finset.range (n - 1), Real.goldenConj ^ (n - j) * c (j + 1)| :=
              div_one _
          _ ≤ ∑ j ∈ Finset.range (n - 1), |Real.goldenConj ^ (n - j) * c (j + 1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range (n - 1), ((n : ℝ) + 2) * Real.log (Nat.card A) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              rw [Finset.mem_range] at hj
              rw [abs_mul, abs_pow]
              have hpow_le : |Real.goldenConj| ^ (n - j) ≤ 1 :=
                pow_le_one₀ (abs_nonneg _) (le_of_lt abs_goldenConj_lt_one)
              calc
                |Real.goldenConj| ^ (n - j) * |c (j + 1)|
                  ≤ 1 * (((n : ℝ) + 2) * Real.log (Nat.card A)) :=
                    mul_le_mul hpow_le (hc_le (j + 1) (by omega)) (abs_nonneg _) zero_le_one
                _ = ((n : ℝ) + 2) * Real.log (Nat.card A) := one_mul _
          _ = ((n - 1 : ℕ) : ℝ) * (((n : ℝ) + 2) * Real.log (Nat.card A)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((n : ℝ) - 1 + 1) * (((n : ℝ) + 2) * Real.log (Nat.card A)) := by
              refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
              have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
              linarith
      have hnum_abs :
          |c (n + 1) + c n -
            (∑ j ∈ Finset.range (n - 1), Real.goldenConj ^ (n - j) * c (j + 1)) /
              Real.sqrt 5| ≤
          Real.log (Nat.card A) * ((n : ℝ) + 2) ^ 2 := by
        have h1 := hc_le (n + 1) (le_refl _)
        have h2 := hc_le n (by omega)
        have htri1 := abs_sub (c (n + 1) + c n)
          ((∑ j ∈ Finset.range (n - 1), Real.goldenConj ^ (n - j) * c (j + 1)) /
            Real.sqrt 5)
        have htri2 := abs_add_le (c (n + 1)) (c n)
        calc
          |c (n + 1) + c n -
              (∑ j ∈ Finset.range (n - 1), Real.goldenConj ^ (n - j) * c (j + 1)) /
                Real.sqrt 5|
            ≤ ((n : ℝ) + 2) * Real.log (Nat.card A) +
                ((n : ℝ) + 2) * Real.log (Nat.card A) +
                ((n : ℝ) - 1 + 1) * (((n : ℝ) + 2) * Real.log (Nat.card A)) := by
              linarith
          _ = Real.log (Nat.card A) * ((n : ℝ) + 2) ^ 2 := by ring
    · dsimp [rem]
      rw [← mul_div_assoc, ← neg_div]
      exact div_le_div_of_nonneg_right (neg_le_of_abs_le hnum_abs) hcard_nonneg
    · dsimp [rem]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_of_abs_le hnum_abs) hcard_nonneg
  have htot := hmain.add hrem
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [markovCayleyEntropyRatio_def,
    markovCayleyProjCard_goldenMean_full_right hX hinv hn]
  have hpos : ∀ m : ℕ, (wordComplexity X m : ℝ) ≠ 0 := fun m ↦
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_wordComplexity hX m))
  have hpow_ne : ∀ (m e : ℕ), ((wordComplexity X m ^ e : ℕ) : ℝ) ≠ 0 := fun m e ↦ by
    rw [Nat.cast_pow]; exact pow_ne_zero e (hpos m)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod,
    Real.log_mul (mul_ne_zero (hpos (n + 1)) (hpos n))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hpow_ne i _),
    Real.log_mul (hpos (n + 1)) (hpos n), Real.log_prod (fun i _ ↦ hpow_ne i _)]
  simp only [Nat.cast_pow, Real.log_pow]
  have hbij :
      ∑ i ∈ Finset.Icc 1 (n - 1), (Nat.fib (n - i + 1) : ℝ) * c i =
      ∑ j ∈ Finset.range (n - 1), (Nat.fib (n - j) : ℝ) * c (j + 1) := by
    refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; rw [Finset.mem_Icc] at hi
      have h1 : n - i + 1 = n - (i - 1) := by omega
      have h2 : i - 1 + 1 = i := by omega
      rw [h1, h2]
  have hbinet_sum :
      ∑ j ∈ Finset.range (n - 1), (Nat.fib (n - j) : ℝ) * c (j + 1) =
        (Real.goldenRatio ^ (n + 4) / Real.sqrt 5) *
          (∑ j ∈ Finset.range (n - 1), c (j + 1) / Real.goldenRatio ^ (j + 4)) -
        (∑ j ∈ Finset.range (n - 1), Real.goldenConj ^ (n - j) * c (j + 1)) /
          Real.sqrt 5 := by
    have hdiv2 :
        (∑ j ∈ Finset.range (n - 1), Real.goldenConj ^ (n - j) * c (j + 1)) / Real.sqrt 5 =
          ∑ j ∈ Finset.range (n - 1),
            (Real.goldenConj ^ (n - j) * c (j + 1)) / Real.sqrt 5 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_eq_mul_inv]
    rw [Finset.mul_sum, hdiv2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Real.coe_fib_eq (n - j)]
    have hpow :
        Real.goldenRatio ^ (n + 4) =
          Real.goldenRatio ^ (n - j) * Real.goldenRatio ^ (j + 4) := by
      rw [← pow_add]; congr 1; omega
    have hr : Real.goldenRatio ^ (j + 4) ≠ 0 := pow_ne_zero _ Real.goldenRatio_pos.ne'
    rw [hpow]; field_simp [h5_ne, hr]
  dsimp [c, rem] at hbij hbinet_sum ⊢
  rw [hbij, hbinet_sum]
  ring

/-- **Theorem 4.1 (Part 2, $X \times E$)** (`banaxialextension.tex`
line 583, $0$-indexed series):
$$h^{\mathcal{G}}(X \times E)
  = \sum_{j=0}^\infty \frac{\log |\mathcal{P}(\mathbb{Z}_{j+1}, X)|}{\rho^{j+4}}.$$ -/
theorem theorem_4_1_full_right {A : Type*} [Finite A]
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) :
    markovCayleyEntropy goldenMeanAdjMatrix ![X, Set.univ] =
      ∑' j : ℕ, Real.log (wordComplexity X (j + 1)) / Real.goldenRatio ^ (j + 4) :=
  (hasMarkovCayleyEntropy_goldenMean_full_right hX hinv).markovCayleyEntropy_eq

/-- **Theorem 4.1 (Part 2, $X \times E$, $1$-indexed series)** (
`banaxialextension.tex` line 583):
$$h^{\mathcal{G}}(X \times E)
  = \sum_{i=1}^\infty \frac{\log |\mathcal{P}(\mathbb{Z}_i, X)|}{\rho^{i+3}}.$$ -/
theorem theorem_4_1_full_right_one_indexed {A : Type*} [Finite A]
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) :
    markovCayleyEntropy goldenMeanAdjMatrix ![X, Set.univ] =
      ∑' i : ℕ,
        if i = 0 then 0
        else Real.log (wordComplexity X i) / Real.goldenRatio ^ (i + 3) := by
  rw [theorem_4_1_full_right hX hinv]
  let f : ℕ → ℝ := fun i ↦
    if i = 0 then 0 else Real.log (wordComplexity X i) / Real.goldenRatio ^ (i + 3)
  have hf : Summable f := by
    rw [← summable_nat_add_iff 1]
    simpa [f] using summable_log_wordComplexity_div_goldenRatio_pow X
  rw [hf.tsum_eq_zero_add]
  simp [f]

/-- **Theorem 4.1 (Golden-mean tree)** (`banaxialextension.tex`
lines 582--584): for any non-empty shift-invariant subshift $X \subseteq A^{\mathbb{N}}$ over a
finite alphabet $A$, the topological entropies of $E \times X$ and $X \times E$ on the
golden-mean tree $\mathcal{G}$ are
$$h^{\mathcal{G}}(E \times X)
  = \frac{\log |\mathcal{P}(\mathbb{Z}_1, X)|}{\rho^3}
    + \frac{\log |\mathcal{P}(\mathbb{Z}_2, X)|}{\rho^2} \quad \text{and} \quad
  h^{\mathcal{G}}(X \times E)
  = \sum_{j=0}^\infty \frac{\log |\mathcal{P}(\mathbb{Z}_{j+1}, X)|}{\rho^{j+4}},$$
where $\rho = \frac{1 + \sqrt{5}}{2}$. -/
theorem theorem_4_1 {A : Type*} [Finite A]
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) :
    markovCayleyEntropy goldenMeanAdjMatrix ![Set.univ, X] =
      Real.log (wordComplexity X 1) / Real.goldenRatio ^ 3 +
        Real.log (wordComplexity X 2) / Real.goldenRatio ^ 2 ∧
    markovCayleyEntropy goldenMeanAdjMatrix ![X, Set.univ] =
      ∑' j : ℕ, Real.log (wordComplexity X (j + 1)) / Real.goldenRatio ^ (j + 4) :=
  ⟨theorem_4_1_full_left hX hinv, theorem_4_1_full_right hX hinv⟩

/-! ### 5. Remark 4.2: Full shift vs. identity SFT on the golden-mean tree $\mathcal{G}$ -/

/-- The $2 \times 2$ all-ones transition matrix
$A = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ of the full shift on `Fin 2`
(`banaxialextension.tex` lines 639--642). -/
@[nolint defsWithUnderscore]
def fullMarkovMatrix2 : Matrix (Fin 2) (Fin 2) ℕ :=
  !![1, 1; 1, 1]

/-- Definitional expansion of `fullMarkovMatrix2`. -/
theorem fullMarkovMatrix2_def : fullMarkovMatrix2 = !![1, 1; 1, 1] := by rfl

/-- The $2 \times 2$ identity transition matrix
$A = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ (`banaxialextension.tex` lines 642--646). -/
@[nolint defsWithUnderscore]
def identityMarkovMatrix2 : Matrix (Fin 2) (Fin 2) ℕ :=
  !![1, 0; 0, 1]

/-- Definitional expansion of `identityMarkovMatrix2`. -/
theorem identityMarkovMatrix2_def : identityMarkovMatrix2 = !![1, 0; 0, 1] := by rfl

/-- The one-sided Markov shift with transition matrix `fullMarkovMatrix2` is the full shift
`Set.univ` on `ℕ → Fin 2`. -/
theorem coe_oneSidedMarkovShift_fullMarkovMatrix2 :
    (oneSidedMarkovShift fullMarkovMatrix2 : Set (ℕ → Fin 2)) = Set.univ := by
  ext x
  simp only [SetLike.mem_coe, mem_oneSidedMarkovShift_iff, mem_univ, iff_true]
  intro n
  rw [fullMarkovMatrix2_def]
  generalize x n = a
  generalize x (n + 1) = b
  fin_cases a <;> fin_cases b <;> rfl

/-- **Remark 4.2 (Full shift case)** (`banaxialextension.tex` lines 639--642): for
$A = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ and $X = X_A$,
$|\mathcal{P}(\mathbb{Z}_i, X)| = 2^i$ for all $i \ge 1$, and
$$h^{\mathcal{G}}(E \times X) = h^{\mathcal{G}}(X \times E) = h(X) = \log 2.$$ -/
theorem remark_4_2_fullShift :
    let X : Set (ℕ → Fin 2) := (oneSidedMarkovShift fullMarkovMatrix2 : Set (ℕ → Fin 2))
    (∀ i : ℕ, wordComplexity X i = 2 ^ i) ∧
    markovCayleyEntropy goldenMeanAdjMatrix ![Set.univ, X] = Real.log 2 ∧
    markovCayleyEntropy goldenMeanAdjMatrix ![X, Set.univ] = Real.log 2 ∧
    subshiftEntropy1D X = Real.log 2 := by
  intro X
  have hX_eq : X = Set.univ := coe_oneSidedMarkovShift_fullMarkovMatrix2
  have hne : X.Nonempty := by rw [hX_eq]; exact univ_nonempty
  have hinv : MapsTo (shift (1 : ℕ)) X X := by rw [hX_eq]; exact mapsTo_univ _ _
  have hwc : ∀ i : ℕ, wordComplexity X i = 2 ^ i := fun i ↦ by
    rw [hX_eq, wordComplexity_univ, Fintype.card_fin]
  have hrho3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
    calc
      Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
      _ = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
      _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
      _ = 2 * Real.goldenRatio + 1 := by rw [Real.goldenRatio_sq]; ring
  have hleft : markovCayleyEntropy goldenMeanAdjMatrix ![Set.univ, X] = Real.log 2 := by
    rw [theorem_4_1_full_left hne hinv, hwc 1, hwc 2, pow_one, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow, Nat.cast_ofNat]
    have hr : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
    have hsum_rho : (1 : ℝ) / Real.goldenRatio ^ 3 + 2 / Real.goldenRatio ^ 2 = 1 := by
      generalize Real.goldenRatio = φ at hrho3 hr ⊢
      field_simp [hr]
      linarith
    calc
      Real.log 2 / Real.goldenRatio ^ 3 + 2 * Real.log 2 / Real.goldenRatio ^ 2
        = (1 / Real.goldenRatio ^ 3 + 2 / Real.goldenRatio ^ 2) * Real.log 2 := by ring
      _ = Real.log 2 := by rw [hsum_rho, one_mul]
  have hright : markovCayleyEntropy goldenMeanAdjMatrix ![X, Set.univ] = Real.log 2 := by
    have hmat : (![X, Set.univ] : Fin 2 → Set (ℕ → Fin 2)) = ![Set.univ, X] := by
      rw [hX_eq]
    rw [hmat, hleft]
  have h1d : subshiftEntropy1D X = Real.log 2 := by
    rw [subshiftEntropy1D_def]
    have hconst : (fun n : ℕ ↦ Real.log (wordComplexity X (n + 1)) / ((n + 1 : ℕ) : ℝ)) =
        fun _ : ℕ ↦ Real.log 2 := by
      ext n
      rw [hwc (n + 1), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
    rw [hconst]
    exact tendsto_const_nhds.limUnder_eq
  exact ⟨hwc, hleft, hright, h1d⟩

private theorem mem_oneSidedMarkovShift_identityMarkovMatrix2_iff (x : ℕ → Fin 2) :
    x ∈ (oneSidedMarkovShift identityMarkovMatrix2 : Set (ℕ → Fin 2)) ↔
      ∀ n : ℕ, x n = x 0 := by
  simp only [SetLike.mem_coe, mem_oneSidedMarkovShift_iff]
  have hstep : ∀ a b : Fin 2, identityMarkovMatrix2 a b = 1 ↔ a = b := by
    intro a b; rw [identityMarkovMatrix2_def]; fin_cases a <;> fin_cases b <;> decide
  simp only [hstep]
  constructor
  · intro h n
    induction n with
    | zero => rfl
    | succ n ih => rw [← h n, ih]
  · intro h n
    rw [h n, h (n + 1)]

/-- **Remark 4.2 (Identity SFT case)** (`banaxialextension.tex` lines 642--646): for
$A = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ and $X = X_A$,
$|\mathcal{P}(\mathbb{Z}_i, X)| = 2$ for all $i \ge 1$, and
$$h^{\mathcal{G}}(E \times X)
  = \left(\frac{1}{\rho^3} + \frac{1}{\rho^2}\right) \log 2, \quad
  h^{\mathcal{G}}(X \times E) = \frac{1}{\rho^2} \log 2, \quad
  h(X) = 0.$$ -/
theorem remark_4_2_identitySFT :
    let X : Set (ℕ → Fin 2) := (oneSidedMarkovShift identityMarkovMatrix2 : Set (ℕ → Fin 2))
    (∀ i ≥ 1, wordComplexity X i = 2) ∧
    markovCayleyEntropy goldenMeanAdjMatrix ![Set.univ, X] =
      (1 / Real.goldenRatio ^ 3 + 1 / Real.goldenRatio ^ 2) * Real.log 2 ∧
    markovCayleyEntropy goldenMeanAdjMatrix ![X, Set.univ] =
      (1 / Real.goldenRatio ^ 2) * Real.log 2 ∧
    subshiftEntropy1D X = 0 := by
  intro X
  have hne : X.Nonempty :=
    ⟨fun _ ↦ 0, (mem_oneSidedMarkovShift_identityMarkovMatrix2_iff _).mpr fun _ ↦ rfl⟩
  have hinv : MapsTo (shift (1 : ℕ)) X X := (oneSidedMarkovShift identityMarkovMatrix2).mapsTo 1
  have hwc : ∀ i ≥ 1, wordComplexity X i = 2 := by
    intro i hi
    have hpb : prefixBlocks X i = {fun _ ↦ 0, fun _ ↦ 1} := by
      ext w
      simp only [mem_prefixBlocks_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hconst := (mem_oneSidedMarkovShift_identityMarkovMatrix2_iff x).mp hx
        generalize h0 : x 0 = a
        fin_cases a
        · left; ext k; rw [hconst k.1, h0]; rfl
        · right; ext k; rw [hconst k.1, h0]; rfl
      · rintro (rfl | rfl)
        · exact ⟨fun _ ↦ 0,
            (mem_oneSidedMarkovShift_identityMarkovMatrix2_iff _).mpr fun _ ↦ rfl, rfl⟩
        · exact ⟨fun _ ↦ 1,
            (mem_oneSidedMarkovShift_identityMarkovMatrix2_iff _).mpr fun _ ↦ rfl, rfl⟩
    rw [wordComplexity_def, hpb, Nat.card_coe_set_eq, Set.ncard_pair]
    intro h
    have h0 := congrFun h ⟨0, hi⟩
    nomatch h0
  have hleft :
      markovCayleyEntropy goldenMeanAdjMatrix ![Set.univ, X] =
        (1 / Real.goldenRatio ^ 3 + 1 / Real.goldenRatio ^ 2) * Real.log 2 := by
    rw [theorem_4_1_full_left hne hinv, hwc 1 (le_refl 1), hwc 2 (by omega)]
    push_cast; ring
  have hright :
      markovCayleyEntropy goldenMeanAdjMatrix ![X, Set.univ] =
        (1 / Real.goldenRatio ^ 2) * Real.log 2 := by
    rw [theorem_4_1_full_right hne hinv]
    have hcongr :
        (fun j : ℕ ↦ Real.log (wordComplexity X (j + 1)) / Real.goldenRatio ^ (j + 4)) =
          fun j : ℕ ↦ (Real.log 2 / Real.goldenRatio ^ 4) * (Real.goldenRatio⁻¹) ^ j := by
      ext j
      rw [hwc (j + 1) (by omega), pow_add Real.goldenRatio j 4, inv_pow,
        div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      push_cast; ring
    rw [hcongr, tsum_mul_left,
      tsum_geometric_of_lt_one (inv_nonneg.mpr Real.goldenRatio_pos.le)
        (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)]
    have hr : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
    have hsq := Real.goldenRatio_sq
    have hsub_ne : Real.goldenRatio - 1 ≠ 0 := sub_ne_zero.mpr Real.one_lt_goldenRatio.ne'
    generalize Real.goldenRatio = φ at hr hsq hsub_ne ⊢
    have hsub : 1 - φ⁻¹ = (φ - 1) / φ := by field_simp [hr]
    rw [hsub]
    field_simp [hr, hsub_ne]
    nlinarith [hsq]
  have h1d : subshiftEntropy1D X = 0 := by
    rw [subshiftEntropy1D_def]
    have hlim :
        Tendsto (fun n : ℕ ↦ Real.log (wordComplexity X (n + 1)) / ((n + 1 : ℕ) : ℝ))
          atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ Real.log 2 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).comp (tendsto_add_atTop_nat 1)
      refine h0.congr fun n ↦ ?_
      rw [hwc (n + 1) (by omega)]
      push_cast; rfl
    exact hlim.limUnder_eq
  exact ⟨hwc, hleft, hright, h1d⟩

/-- **Non-coincidence of $h^{\mathcal{G}}(E \times X)$, $h^{\mathcal{G}}(X \times E)$, and $h(X)$**
(`banaxialextension.tex` lines 581, 642--646): for the SFT $X = X_A$ with
$A = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$, the three entropies
$h^{\mathcal{G}}(E \times X) > h^{\mathcal{G}}(X \times E) > h(X) = 0$ are strictly separated. -/
theorem remark_4_2_not_coincident :
    let X : Set (ℕ → Fin 2) := (oneSidedMarkovShift identityMarkovMatrix2 : Set (ℕ → Fin 2))
    subshiftEntropy1D X < markovCayleyEntropy goldenMeanAdjMatrix ![X, Set.univ] ∧
    markovCayleyEntropy goldenMeanAdjMatrix ![X, Set.univ] <
      markovCayleyEntropy goldenMeanAdjMatrix ![Set.univ, X] := by
  intro X
  rcases remark_4_2_identitySFT with ⟨_, hleft, hright, h1d⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hr2 : 0 < 1 / Real.goldenRatio ^ 2 := one_div_pos.mpr (pow_pos Real.goldenRatio_pos 2)
  have hr3 : 0 < 1 / Real.goldenRatio ^ 3 := one_div_pos.mpr (pow_pos Real.goldenRatio_pos 3)
  rw [h1d, hright, hleft]
  exact ⟨mul_pos hr2 hlog2, by nlinarith⟩

end Papers.arxiv_2303_13011
