module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, Nurettin Irmak, Steven J.
   Miller, Laszlo Szalay, Sindy Xin Zhang, "Schreier Multisets and the $s$-step Fibonacci
   Sequences", arXiv:2304.05409 (v2), https://arxiv.org/abs/2304.05409. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.SchreierFamily.Basic
public import Papers.arxiv_2304_05409.Prelims
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlinear Schreier Conditions and Restricted Integer Compositions

This module formalizes Section 3, Theorem 4, and Remark 1 of
Chu–Irmak–Miller–Szalay–Zhang (`arXiv:2304.05409v2`):

- `card_restrictedCompositionsK`, `card_restrictedCompositions_eq_sum_K`,
  `card_restrictedCompositions`, `card_restrictedCompositions_13_1`, and
  `card_restrictedCompositions_one_initial_values`: Proposition 1, initial values
  $(K_{n, 1})_{n=1}^8$, and the worked example $K_{13, 1} = 12$.
- `card_restrictedCompositions_zero`: Corollary 1, $K_{n, 0} = F_{n - 1}$ for $n \ge 1$.
- `card_nonlinearSchreierStrict_filter_card`, `card_nonlinearSchreierStrict`,
  `card_nonlinearSchreierStrict_one`, `card_nonlinearSchreierA_filter_card`,
  `card_nonlinearSchreierStrict_succ`, and `card_nonlinearSchreierA`: Theorem 4,
  $|\mathcal{S}^p_n| = K_{n, p - 1}$ and
  $|\mathcal{A}^p_n| = |\mathcal{S}^p_{n + 1}| = K_{n + 1, p - 1}$.
- `card_nonlinearSchreierA_one`, `card_nonlinearSchreierStrict_one_pow`,
  `mem_nonlinearSchreierA_one_iff_isSchreier`, and
  `nonlinearSchreierA_one_eq_schreierMaxFinset`: Remark 1, recovering
  $|\mathcal{A}^1_n| = F_n$ and $|\mathcal{S}^1_n| = F_{n - 1}$, together with canonical
  bridges to `Finset.IsSchreier` and `Finset.schreierMaxFinset`.
- `card_nonlinearSchreierB_filter_zero`, `card_nonlinearSchreierB_filter_one`,
  `card_nonlinearSchreierB_filter_card`, `card_nonlinearSchreierA_eq_B`, and
  `nonlinearSchreier_witness`: Theorem 5 (unlabeled theorem in Section 3),
  $|\mathcal{A}^p_n| = |\mathcal{B}^p_n|$ for all $n, p \ge 1$, and a non-degenerate witness
  at $n = 5, p = 2$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_05409

open PaperLib

/-! ### Restricted compositions (Proposition 1 and Corollary 1) -/

/-- Each block of a composition of $n$ is at most $n$. -/
private theorem composition_block_le {n : ℕ} (c : Composition n) {x : ℕ} (hx : x ∈ c.blocks) :
    x ≤ n := by
  have hle : x ≤ c.blocks.sum := List.le_sum_of_mem hx
  rwa [c.blocks_sum] at hle

/-- Every composition of a positive integer $n$ has at least one part. -/
private theorem composition_length_pos {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    1 ≤ c.length := by
  by_contra h
  have hlen : c.blocks.length = 0 := by
    have : c.length = 0 := by omega
    rw [c.blocks_length, this]
  have hnil : c.blocks = [] := List.eq_nil_of_length_eq_zero hlen
  have hsum := c.blocks_sum
  rw [hnil, List.sum_nil] at hsum
  omega

/-- Proposition 1 (part 1): the number of compositions of $n$ into $k$ parts whose smallest
part exceeds $k^p$ is $K_{n, p, k} = \binom{n - k^{p+1} - 1}{k - 1}$. -/
theorem card_restrictedCompositionsK {n : ℕ} (hn : 1 ≤ n) (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (restrictedCompositionsK n p k).card =
      intChoose ((n : ℤ) - (k : ℤ) ^ (p + 1) - 1) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hbij :
      (restrictedCompositionsK (m + 1) p k).card =
        (Finset.univ.filter (fun x : Fin k → Fin (m + 1 + 1) =>
          (∑ i, (x i : ℕ)) = m + 1 ∧ ∀ i, k ^ p + 1 ≤ (x i : ℕ))).card := by
    refine Finset.card_bij
      (fun c hc => fun i : Fin k =>
        ⟨c.blocks[i.1]'(by
            have hlen : c.length = k := (mem_restrictedCompositionsK.mp hc).2
            rw [c.blocks_length, hlen]
            exact i.isLt),
          Nat.lt_succ_of_le (composition_block_le c (List.getElem_mem _))⟩)
      ?_ ?_ ?_
    · intro c hc
      have hc' := mem_restrictedCompositionsK.mp hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · have hofFn :
            List.ofFn (fun i : Fin k =>
              c.blocks[i.1]'(by rw [c.blocks_length, hc'.2]; exact i.isLt)) = c.blocks := by
          refine List.ext_getElem ?_ ?_
          · rw [List.length_ofFn, c.blocks_length, hc'.2]
          · intro i hi₁ hi₂
            simp
        have hsum := List.sum_ofFn (f := fun i : Fin k =>
          c.blocks[i.1]'(by rw [c.blocks_length, hc'.2]; exact i.isLt))
        rw [hofFn, c.blocks_sum] at hsum
        exact hsum.symm
      · intro i
        have hmem : c.blocks[i.1]'(by rw [c.blocks_length, hc'.2]; exact i.isLt) ∈ c.blocks :=
          List.getElem_mem _
        have hlt := hc'.1 _ hmem
        have hpow : c.length ^ p = k ^ p := by rw [hc'.2]
        omega
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := (mem_restrictedCompositionsK.mp hc₁).2
      have h2 := (mem_restrictedCompositionsK.mp hc₂).2
      have hblocks : c₁.blocks = c₂.blocks := by
        refine List.ext_getElem ?_ ?_
        · rw [c₁.blocks_length, c₂.blocks_length, h1, h2]
        · intro i hi₁ hi₂
          have hik : i < k := by rw [c₁.blocks_length, h1] at hi₁; exact hi₁
          have hi := congrArg Fin.val (congrFun heq ⟨i, hik⟩)
          exact hi
      cases c₁
      cases c₂
      simp_all
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      let c : Composition (m + 1) :=
        { blocks := List.ofFn (fun i : Fin k => (x i : ℕ))
          blocks_pos := by
            intro b hb
            rw [List.mem_ofFn] at hb
            obtain ⟨i, rfl⟩ := hb
            have hi := hx.2 i
            omega
          blocks_sum := by
            rw [List.sum_ofFn, hx.1] }
      have hclen : c.length = k := by
        rw [← c.blocks_length]
        simp [c]
      refine ⟨c, ?_, ?_⟩
      · rw [mem_restrictedCompositionsK]
        refine ⟨?_, hclen⟩
        intro b hb
        rw [hclen]
        simp only [c, List.mem_ofFn] at hb
        obtain ⟨i, rfl⟩ := hb
        have hi := hx.2 i
        omega
      · funext i
        apply Fin.ext
        simp [c]
  rw [hbij, card_solutions_ge hk (m + 1) (fun _ => k ^ p + 1)]
  have harg :
      ((m + 1 : ℕ) : ℤ) - (∑ _i : Fin k, ((k ^ p + 1 : ℕ) : ℤ)) + ((k - 1 : ℕ) : ℤ) =
        ((m + 1 : ℕ) : ℤ) - (k : ℤ) ^ (p + 1) - 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    have hkcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hkcast]
    ring
  rw [harg]

/-- Proposition 1 (partition by number of parts):
$K_{n, p} = \sum_{k=1}^{n} K_{n, p, k}$ for $n \ge 1$. -/
theorem card_restrictedCompositions_eq_sum_K {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    (restrictedCompositions n p).card =
      ∑ k ∈ Finset.Icc 1 n, (restrictedCompositionsK n p k).card := by
  have hmaps : ∀ c ∈ restrictedCompositions n p, c.length ∈ Finset.Icc 1 n := by
    intro c _
    exact Finset.mem_Icc.mpr ⟨composition_length_pos hn c, c.length_le⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ext c
  simp [mem_restrictedCompositions, mem_restrictedCompositionsK]

/-- Proposition 1 (part 2, Eq. (11)):
$K_{n, p} = \sum_{k=1}^{n} \binom{n - k^{p+1} - 1}{k - 1}$ for $n \ge 1$ and $p \ge 0$. -/
theorem card_restrictedCompositions {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    (restrictedCompositions n p).card =
      ∑ k ∈ Finset.Icc 1 n, intChoose ((n : ℤ) - (k : ℤ) ^ (p + 1) - 1) (k - 1) := by
  rw [card_restrictedCompositions_eq_sum_K hn p]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact card_restrictedCompositionsK hn p (Finset.mem_Icc.mp hk).1

/-- Worked example: $K_{13, 1} = 12$. -/
theorem card_restrictedCompositions_13_1 : (restrictedCompositions 13 1).card = 12 := by
  rw [card_restrictedCompositions (by omega) 1]
  have hIcc : Finset.Icc 1 13 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by decide
  rw [hIcc]
  simp only [intChoose_def]
  decide

/-- Evaluation helper for $K_{n, 1}$ at concrete $n \ge 1$. -/
private theorem card_restrictedCompositions_one_eval {n m : ℕ} (hn : 1 ≤ n)
    (hsum : ∑ k ∈ Finset.Icc 1 n,
      (if (n : ℤ) - (k : ℤ) ^ 2 - 1 < ((k - 1 : ℕ) : ℤ) then 0
       else Nat.choose ((n : ℤ) - (k : ℤ) ^ 2 - 1).toNat (k - 1)) = m) :
    (restrictedCompositions n 1).card = m := by
  rw [card_restrictedCompositions hn 1]
  simp only [intChoose_def]
  exact hsum

/-- Initial values of $(K_{n, 1})_{n=1}^8$: $0, 1, 1, 1, 1, 2, 3, 4$ (Section 1, OEIS A098132). -/
theorem card_restrictedCompositions_one_initial_values :
    (restrictedCompositions 1 1).card = 0 ∧ (restrictedCompositions 2 1).card = 1 ∧
    (restrictedCompositions 3 1).card = 1 ∧ (restrictedCompositions 4 1).card = 1 ∧
    (restrictedCompositions 5 1).card = 1 ∧ (restrictedCompositions 6 1).card = 2 ∧
    (restrictedCompositions 7 1).card = 3 ∧ (restrictedCompositions 8 1).card = 4 :=
  ⟨card_restrictedCompositions_one_eval (by omega) (by decide),
   card_restrictedCompositions_one_eval (by omega) (by decide),
   card_restrictedCompositions_one_eval (by omega) (by decide),
   card_restrictedCompositions_one_eval (by omega) (by decide),
   card_restrictedCompositions_one_eval (by omega) (by decide),
   card_restrictedCompositions_one_eval (by omega) (by decide),
   card_restrictedCompositions_one_eval (by omega) (by decide),
   card_restrictedCompositions_one_eval (by omega) (by decide)⟩

/-- Corollary 1: for $p = 0$ and all $n \ge 1$, $K_{n, 0} = F_{n - 1}$. -/
theorem card_restrictedCompositions_zero {n : ℕ} (hn : 1 ≤ n) :
    (restrictedCompositions n 0).card = Nat.fib (n - 1) := by
  match n with
  | 0 => omega
  | 1 =>
    rw [card_restrictedCompositions (by omega) 0]
    have hIcc : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc, Finset.sum_singleton]
    simp
  | m + 2 =>
    rw [card_restrictedCompositions (by omega) 0]
    have hreindex :
        ∑ k ∈ Finset.Icc 1 (m + 2),
            intChoose (((m + 2 : ℕ) : ℤ) - (k : ℤ) ^ (0 + 1) - 1) (k - 1) =
          ∑ j ∈ Finset.Icc 0 (m + 1), intChoose ((m : ℤ) - (j : ℤ)) j := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_Icc.mp hk₁).1
        have h2 := (Finset.mem_Icc.mp hk₂).1
        omega
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have harg :
            ((m + 2 : ℕ) : ℤ) - (k : ℤ) ^ (0 + 1) - 1 = (m : ℤ) - ((k - 1 : ℕ) : ℤ) := by
          simp only [Nat.zero_add, pow_one]
          omega
        rw [harg]
    rw [hreindex]
    have hle : 1 * m / (1 + 1) ≤ m + 1 := by omega
    have hsub : Finset.Icc 0 (1 * m / (1 + 1)) ⊆ Finset.Icc 0 (m + 1) :=
      Finset.Icc_subset_Icc_right hle
    rw [← Finset.sum_subset hsub]
    · have hcongr :
          ∑ j ∈ Finset.Icc 0 (1 * m / (1 + 1)), intChoose ((m : ℤ) - (j : ℤ)) j =
            ∑ j ∈ Finset.Icc 0 (1 * m / (1 + 1)), sPascal 1 (m - j) j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ 1 * m / (1 + 1) := (Finset.mem_Icc.mp hj).2
        have hcast : (m : ℤ) - (j : ℤ) = ((m - j : ℕ) : ℤ) := by omega
        rw [hcast, intChoose_natCast, sPascal_one]
      rw [hcongr, sum_sPascal_diag 1 m, sStepFib_two_eq_fib (m + 1)]
      rfl
    · intro j hj hnot
      have hgt : 1 * m / (1 + 1) < j := by
        by_contra hle'
        exact hnot (Finset.mem_Icc.mpr ⟨Nat.zero_le _, not_lt.mp hle'⟩)
      exact intChoose_of_lt (by omega)

/-! ### Nonlinear Schreier families $\mathcal{S}^p_n$ and $\mathcal{A}^p_n$ (Theorem 4) -/

/-- Slice count for the strict nonlinear Schreier family $\mathcal{S}^p_n$: the number of
$k$-element sets in $\mathcal{S}^p_n$ is $\binom{n - k^p - 1}{k - 1}$. -/
theorem card_nonlinearSchreierStrict_filter_card {n p k : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hk : 1 ≤ k) :
    ((nonlinearSchreierStrict p n).filter (fun S => S.card = k)).card =
      intChoose ((n : ℤ) - (k : ℤ) ^ p - 1) (k - 1) := by
  have hkp : k ≤ k ^ p := Nat.le_self_pow (by omega) k
  by_cases hkn : k ^ p + 1 ≤ n
  · have hcast : (n : ℤ) - (k : ℤ) ^ p - 1 = ((n - 1 - k ^ p : ℕ) : ℤ) := by
      have hpow : ((k ^ p : ℕ) : ℤ) = (k : ℤ) ^ p := by exact_mod_cast rfl
      rw [← hpow]
      omega
    rw [hcast, intChoose_natCast]
    have hcard :
        ((Finset.Icc (k ^ p + 1) (n - 1)).powersetCard (k - 1)).card =
          Nat.choose (n - 1 - k ^ p) (k - 1) := by
      rw [Finset.card_powersetCard, Nat.card_Icc]
      congr 1
      omega
    rw [← hcard]
    refine Finset.card_bij (fun S _ => S.erase n) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, mem_nonlinearSchreierStrict] at hS
      rcases hS with ⟨⟨hsub, hnS, hmin⟩, hScard⟩
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        have hne : x ≠ n := (Finset.mem_erase.mp hx).1
        have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
        have hxle : x ≤ n := (Finset.mem_Icc.mp (hsub hxS)).2
        have hxgt : k ^ p < x := by
          have := hmin x hxS
          rwa [hScard] at this
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [Finset.card_erase_of_mem hnS, hScard]
    · intro S₁ hS₁ S₂ hS₂ heq
      have hn₁ : n ∈ S₁ := (mem_nonlinearSchreierStrict.mp (Finset.mem_filter.mp hS₁).1).2.1
      have hn₂ : n ∈ S₂ := (mem_nonlinearSchreierStrict.mp (Finset.mem_filter.mp hS₂).1).2.1
      rw [← Finset.insert_erase hn₁, ← Finset.insert_erase hn₂, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      rcases hT with ⟨hTsub, hTcard⟩
      have hnnot : n ∉ T := by
        intro hnT
        have hle := (Finset.mem_Icc.mp (hTsub hnT)).2
        omega
      refine ⟨insert n T, ?_, Finset.erase_insert hnnot⟩
      simp only [Finset.mem_filter, mem_nonlinearSchreierStrict]
      have hcard' : (insert n T).card = k := by
        rw [Finset.card_insert_of_notMem hnnot, hTcard]
        omega
      refine ⟨⟨?_, Finset.mem_insert_self n T, ?_⟩, hcard'⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxEq | hxT
        · rw [hxEq]
          exact Finset.mem_Icc.mpr ⟨hn, le_refl n⟩
        · have hx' := Finset.mem_Icc.mp (hTsub hxT)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro x hx
        rw [hcard']
        rcases Finset.mem_insert.mp hx with hxEq | hxT
        · rw [hxEq]
          omega
        · have hx' := (Finset.mem_Icc.mp (hTsub hxT)).1
          omega
  · have hlt : (n : ℤ) - (k : ℤ) ^ p - 1 < ((k - 1 : ℕ) : ℤ) := by
      have hpow : ((k ^ p : ℕ) : ℤ) = (k : ℤ) ^ p := by exact_mod_cast rfl
      rw [← hpow]
      omega
    rw [intChoose_of_lt hlt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hScard
    have hS' := mem_nonlinearSchreierStrict.mp hS
    have hgt := hS'.2.2 n hS'.2.1
    rw [hScard] at hgt
    omega

/-- Any subset $S \subseteq \{1, \dots, n\}$ containing $n$ satisfies $|S| \in \{1, \dots, n\}$. -/
private theorem card_mem_Icc_of_subset_mem {n : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 n) (hn : n ∈ S) : S.card ∈ Finset.Icc 1 n := by
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨n, hn⟩
  have hle : S.card ≤ n := by
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    omega
  exact Finset.mem_Icc.mpr ⟨hpos, hle⟩

/-- Theorem 4 (Eq. (1) / Eq. (12)): $|\mathcal{S}^p_n| = K_{n, p - 1}$ for all $n, p \ge 1$. -/
theorem card_nonlinearSchreierStrict {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (nonlinearSchreierStrict p n).card = (restrictedCompositions n (p - 1)).card := by
  have hmaps : ∀ S ∈ nonlinearSchreierStrict p n, S.card ∈ Finset.Icc 1 n := fun S hS =>
    card_mem_Icc_of_subset_mem (mem_nonlinearSchreierStrict.mp hS).1
      (mem_nonlinearSchreierStrict.mp hS).2.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps, card_restrictedCompositions hn (p - 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [card_nonlinearSchreierStrict_filter_card hn hp (Finset.mem_Icc.mp hk).1]
  have hp1 : p - 1 + 1 = p := by omega
  rw [hp1]

/-- Theorem 4 (base case): $|\mathcal{S}^p_1| = 0$ for all $p \ge 1$. -/
theorem card_nonlinearSchreierStrict_one {p : ℕ} (hp : 1 ≤ p) :
    (nonlinearSchreierStrict p 1).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  have hS' := mem_nonlinearSchreierStrict.mp hS
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨1, hS'.2.1⟩
  have hpow : S.card ≤ S.card ^ p := Nat.le_self_pow (by omega) S.card
  have hgt := hS'.2.2 1 hS'.2.1
  omega

/-- Slice count (Eq. (13)) for the weak nonlinear Schreier family
$\mathcal{A}^p_n$: the number of $k$-element sets in $\mathcal{A}^p_n$ is
$\binom{n - k^p}{k - 1}$. -/
theorem card_nonlinearSchreierA_filter_card {n p k : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hk : 1 ≤ k) :
    ((nonlinearSchreierA p n).filter (fun S => S.card = k)).card =
      intChoose ((n : ℤ) - (k : ℤ) ^ p) (k - 1) := by
  have hkp : k ≤ k ^ p := Nat.le_self_pow (by omega) k
  by_cases hkn : k ^ p ≤ n
  · have hcast : (n : ℤ) - (k : ℤ) ^ p = ((n - k ^ p : ℕ) : ℤ) := by
      have hpow : ((k ^ p : ℕ) : ℤ) = (k : ℤ) ^ p := by exact_mod_cast rfl
      rw [← hpow]
      omega
    rw [hcast, intChoose_natCast]
    have hcard :
        ((Finset.Icc (k ^ p) (n - 1)).powersetCard (k - 1)).card =
          Nat.choose (n - k ^ p) (k - 1) := by
      rw [Finset.card_powersetCard, Nat.card_Icc]
      congr 1
      omega
    rw [← hcard]
    refine Finset.card_bij (fun S _ => S.erase n) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, mem_nonlinearSchreierA] at hS
      rcases hS with ⟨⟨hsub, hnS, hmin⟩, hScard⟩
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        have hne : x ≠ n := (Finset.mem_erase.mp hx).1
        have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
        have hxle : x ≤ n := (Finset.mem_Icc.mp (hsub hxS)).2
        have hxge : k ^ p ≤ x := by
          have := hmin x hxS
          rwa [hScard] at this
        exact Finset.mem_Icc.mpr ⟨hxge, by omega⟩
      · rw [Finset.card_erase_of_mem hnS, hScard]
    · intro S₁ hS₁ S₂ hS₂ heq
      have hn₁ : n ∈ S₁ := (mem_nonlinearSchreierA.mp (Finset.mem_filter.mp hS₁).1).2.1
      have hn₂ : n ∈ S₂ := (mem_nonlinearSchreierA.mp (Finset.mem_filter.mp hS₂).1).2.1
      rw [← Finset.insert_erase hn₁, ← Finset.insert_erase hn₂, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      rcases hT with ⟨hTsub, hTcard⟩
      have hnnot : n ∉ T := by
        intro hnT
        have hle := (Finset.mem_Icc.mp (hTsub hnT)).2
        omega
      refine ⟨insert n T, ?_, Finset.erase_insert hnnot⟩
      simp only [Finset.mem_filter, mem_nonlinearSchreierA]
      have hcard' : (insert n T).card = k := by
        rw [Finset.card_insert_of_notMem hnnot, hTcard]
        omega
      refine ⟨⟨?_, Finset.mem_insert_self n T, ?_⟩, hcard'⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxEq | hxT
        · rw [hxEq]
          exact Finset.mem_Icc.mpr ⟨hn, le_refl n⟩
        · have hx' := Finset.mem_Icc.mp (hTsub hxT)
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro x hx
        rw [hcard']
        rcases Finset.mem_insert.mp hx with hxEq | hxT
        · rw [hxEq]
          exact hkn
        · exact (Finset.mem_Icc.mp (hTsub hxT)).1
  · have hlt : (n : ℤ) - (k : ℤ) ^ p < ((k - 1 : ℕ) : ℤ) := by
      have hpow : ((k ^ p : ℕ) : ℤ) = (k : ℤ) ^ p := by exact_mod_cast rfl
      rw [← hpow]
      omega
    rw [intChoose_of_lt hlt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hScard
    have hS' := mem_nonlinearSchreierA.mp hS
    have hge := hS'.2.2 n hS'.2.1
    rw [hScard] at hge
    omega

/-- Theorem 4 (shift relation): $|\mathcal{S}^p_{n+1}| = |\mathcal{A}^p_n|$ for $n, p \ge 1$. -/
theorem card_nonlinearSchreierStrict_succ {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (nonlinearSchreierStrict p (n + 1)).card = (nonlinearSchreierA p n).card := by
  have hmapsS : ∀ S ∈ nonlinearSchreierStrict p (n + 1), S.card ∈ Finset.Icc 1 (n + 1) :=
    fun S hS =>
      card_mem_Icc_of_subset_mem (mem_nonlinearSchreierStrict.mp hS).1
        (mem_nonlinearSchreierStrict.mp hS).2.1
  have hmapsA : ∀ S ∈ nonlinearSchreierA p n, S.card ∈ Finset.Icc 1 n := fun S hS =>
    card_mem_Icc_of_subset_mem (mem_nonlinearSchreierA.mp hS).1
      (mem_nonlinearSchreierA.mp hS).2.1
  rw [Finset.card_eq_sum_card_fiberwise hmapsS, Finset.card_eq_sum_card_fiberwise hmapsA]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hlast :
      ((nonlinearSchreierStrict p (n + 1)).filter (fun S => S.card = n + 1)).card = 0 := by
    rw [card_nonlinearSchreierStrict_filter_card (by omega) hp (by omega)]
    have hpow : n + 1 ≤ (n + 1) ^ p := Nat.le_self_pow (by omega) (n + 1)
    have hlt : (((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) ^ p - 1) < ((n + 1 - 1 : ℕ) : ℤ) := by
      have hcast : (((n + 1) ^ p : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) ^ p := by exact_mod_cast rfl
      rw [← hcast]
      omega
    exact intChoose_of_lt hlt
  rw [hlast, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [card_nonlinearSchreierStrict_filter_card (by omega) hp hk1,
    card_nonlinearSchreierA_filter_card hn hp hk1]
  have harg : ((n + 1 : ℕ) : ℤ) - (k : ℤ) ^ p - 1 = (n : ℤ) - (k : ℤ) ^ p := by
    push_cast
    ring
  rw [harg]

/-- Theorem 4 (Eq. (2)): $|\mathcal{A}^p_n| = K_{n + 1, p - 1}$ for all
$n, p \ge 1$. -/
theorem card_nonlinearSchreierA {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (nonlinearSchreierA p n).card = (restrictedCompositions (n + 1) (p - 1)).card := by
  rw [← card_nonlinearSchreierStrict_succ hn hp, card_nonlinearSchreierStrict (by omega) hp]

/-! ### Linear specializations (Remark 1) -/

/-- Remark 1 (Bird's theorem): $|\mathcal{A}^1_n| = F_n$ for all $n \ge 1$. -/
theorem card_nonlinearSchreierA_one {n : ℕ} (hn : 1 ≤ n) :
    (nonlinearSchreierA 1 n).card = Nat.fib n := by
  rw [card_nonlinearSchreierA hn (le_refl 1), Nat.sub_self,
    card_restrictedCompositions_zero (by omega), Nat.add_sub_cancel]

/-- Remark 1: $|\mathcal{S}^1_n| = F_{n - 1}$ for all $n \ge 1$. -/
theorem card_nonlinearSchreierStrict_one_pow {n : ℕ} (hn : 1 ≤ n) :
    (nonlinearSchreierStrict 1 n).card = Nat.fib (n - 1) := by
  rw [card_nonlinearSchreierStrict hn (le_refl 1), Nat.sub_self,
    card_restrictedCompositions_zero hn]

/-- At $p = 1$, membership in $\mathcal{A}^1_n$ coincides with `PaperLib`'s `Finset.IsSchreier`
sets with maximum $n$. -/
theorem mem_nonlinearSchreierA_one_iff_isSchreier {n : ℕ} {S : Finset ℕ} :
    S ∈ nonlinearSchreierA 1 n ↔ S.IsSchreier ∧ ∃ hS : S.Nonempty, S.max' hS = n := by
  rw [mem_nonlinearSchreierA, Finset.isSchreier_iff_forall]
  constructor
  · rintro ⟨hsub, hnS, hmin⟩
    have hS : S.Nonempty := ⟨n, hnS⟩
    refine ⟨⟨hS, fun x hx => ?_⟩, hS, le_antisymm ?_ (Finset.le_max' S n hnS)⟩
    · simpa only [pow_one] using hmin x hx
    · exact Finset.max'_le S hS n fun x hx => (Finset.mem_Icc.mp (hsub hx)).2
  · rintro ⟨⟨hS, hmin⟩, hS', hmax⟩
    refine ⟨fun x hx => Finset.mem_Icc.mpr ⟨?_, ?_⟩, hmax ▸ Finset.max'_mem S hS', ?_⟩
    · have hpos : 1 ≤ S.card := Finset.card_pos.mpr hS
      exact hpos.trans (hmin x hx)
    · exact hmax ▸ Finset.le_max' S x hx
    · simpa only [pow_one] using hmin

/-- At $p = 1$, $\mathcal{A}^1_n$ coincides with `PaperLib`'s `Finset.schreierMaxFinset n`. -/
theorem nonlinearSchreierA_one_eq_schreierMaxFinset (n : ℕ) :
    nonlinearSchreierA 1 n = Finset.schreierMaxFinset n := by
  ext S
  rw [mem_nonlinearSchreierA_one_iff_isSchreier, Finset.mem_schreierMaxFinset_iff]

/-! ### Unfixed-maximum nonlinear Schreier family $\mathcal{B}^p_n$ (Theorem 5) -/

/-- The unique empty set in $\mathcal{B}^p_n$ gives $|\{S \in \mathcal{B}^p_n : |S| = 0\}| = 1$. -/
theorem card_nonlinearSchreierB_filter_zero (p n : ℕ) :
    ((nonlinearSchreierB p n).filter (fun S => S.card = 0)).card = 1 := by
  have h : (nonlinearSchreierB p n).filter (fun S => S.card = 0) = {∅} := by
    ext S
    simp only [Finset.mem_filter, mem_nonlinearSchreierB, Finset.card_eq_zero,
      Finset.mem_singleton]
    constructor
    · intro hS
      exact hS.2
    · rintro rfl
      exact ⟨⟨Finset.empty_subset _, Or.inl rfl⟩, rfl⟩
  rw [h, Finset.card_singleton]

/-- No singleton belongs to $\mathcal{B}^p_n$: $|\{S \in \mathcal{B}^p_n : |S| = 1\}| = 0$. -/
theorem card_nonlinearSchreierB_filter_one (p n : ℕ) :
    ((nonlinearSchreierB p n).filter (fun S => S.card = 1)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hcard
  have hS' := mem_nonlinearSchreierB.mp hS
  rcases hS'.2 with rfl | ⟨hne, hprev, _⟩
  · simp at hcard
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    have hmax : ({a} : Finset ℕ).max' hne = a := Finset.max'_singleton a
    rw [hmax] at hprev
    have haeq : a - 1 = a := Finset.mem_singleton.mp hprev
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hS'.1 (Finset.mem_singleton_self a))).1
    omega

/-- Slice count (Eq. (14)) for $\mathcal{B}^p_n$: for $n, p \ge 1$ and $k \ge 2$,
$|\{S \in \mathcal{B}^p_n : |S| = k\}| = \binom{n - k^p}{k - 1}$. -/
theorem card_nonlinearSchreierB_filter_card {n p k : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hk : 2 ≤ k) :
    ((nonlinearSchreierB p n).filter (fun S => S.card = k)).card =
      intChoose ((n : ℤ) - (k : ℤ) ^ p) (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hkp : k ≤ k ^ p := Nat.le_self_pow (by omega) k
  let maxVal : Finset ℕ → ℕ := fun S => if h : S.Nonempty then S.max' h else 0
  have hmaps :
      ∀ S ∈ (nonlinearSchreierB p (r + 1)).filter (fun S => S.card = k),
        maxVal S ∈ Finset.Icc (k ^ p + 1) (r + 1) := by
    intro S hS
    simp only [Finset.mem_filter, mem_nonlinearSchreierB] at hS
    rcases hS with ⟨⟨hsub, hcond⟩, hcard⟩
    rcases hcond with rfl | ⟨hne, hprev, hmin⟩
    · rw [Finset.card_empty] at hcard
      omega
    · have hmv : maxVal S = S.max' hne := by simp only [maxVal, hne, ↓reduceDIte]
      rw [hmv]
      have hle : S.max' hne ≤ r + 1 :=
        (Finset.mem_Icc.mp (hsub (Finset.max'_mem S hne))).2
      have hge : k ^ p ≤ S.max' hne - 1 := by
        have := hmin (S.max' hne - 1) hprev
        rwa [hcard] at this
      exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber :
      ∀ m ∈ Finset.Icc (k ^ p + 1) (r + 1),
        (((nonlinearSchreierB p (r + 1)).filter (fun S => S.card = k)).filter
          (fun S => maxVal S = m)).card = Nat.choose (m - k ^ p - 1) (k - 2) := by
    intro m hm
    have hm1 : k ^ p + 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ r + 1 := (Finset.mem_Icc.mp hm).2
    have hcard :
        ((Finset.Icc (k ^ p) (m - 2)).powersetCard (k - 2)).card =
          Nat.choose (m - k ^ p - 1) (k - 2) := by
      rw [Finset.card_powersetCard, Nat.card_Icc]
      congr 1
      omega
    rw [← hcard]
    refine Finset.card_bij (fun S _ => (S.erase m).erase (m - 1)) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, mem_nonlinearSchreierB] at hS
      rcases hS with ⟨⟨⟨hsub, hcond⟩, hScard⟩, hmv⟩
      rcases hcond with rfl | ⟨hne, hprev, hmin⟩
      · rw [Finset.card_empty] at hScard
        omega
      · have hmax : S.max' hne = m := by
          have hmv' : maxVal S = S.max' hne := by simp only [maxVal, hne, ↓reduceDIte]
          exact hmv'.symm.trans hmv
        rw [hmax] at hprev
        have hmS : m ∈ S := hmax ▸ Finset.max'_mem S hne
        have hm1ne : m - 1 ≠ m := by omega
        have hm1er : m - 1 ∈ S.erase m := Finset.mem_erase.mpr ⟨hm1ne, hprev⟩
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hxne1 : x ≠ m - 1 := (Finset.mem_erase.mp hx).1
          have hx' := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
          have hxne : x ≠ m := hx'.1
          have hxS : x ∈ S := hx'.2
          have hxle : x ≤ m := hmax ▸ Finset.le_max' S x hxS
          have hxge : k ^ p ≤ x := by
            have := hmin x hxS
            rwa [hScard] at this
          exact Finset.mem_Icc.mpr ⟨hxge, by omega⟩
        · rw [Finset.card_erase_of_mem hm1er, Finset.card_erase_of_mem hmS, hScard]
          omega
    · intro S₁ hS₁ S₂ hS₂ heq
      have extract :
          ∀ S ∈ ((nonlinearSchreierB p (r + 1)).filter (fun S => S.card = k)).filter
            (fun S => maxVal S = m), m ∈ S ∧ m - 1 ∈ S := by
        intro S hS
        simp only [Finset.mem_filter, mem_nonlinearSchreierB] at hS
        rcases hS with ⟨⟨⟨_, hcond⟩, hScard⟩, hmv⟩
        rcases hcond with rfl | ⟨hne, hprev, _⟩
        · rw [Finset.card_empty] at hScard
          omega
        · have hmax : S.max' hne = m := by
            have hmv' : maxVal S = S.max' hne := by simp only [maxVal, hne, ↓reduceDIte]
            exact hmv'.symm.trans hmv
          exact ⟨hmax ▸ Finset.max'_mem S hne, hmax ▸ hprev⟩
      obtain ⟨hm₁, hm1₁⟩ := extract S₁ hS₁
      obtain ⟨hm₂, hm1₂⟩ := extract S₂ hS₂
      have hm1ne : m - 1 ≠ m := by omega
      have her₁ : m - 1 ∈ S₁.erase m := Finset.mem_erase.mpr ⟨hm1ne, hm1₁⟩
      have her₂ : m - 1 ∈ S₂.erase m := Finset.mem_erase.mpr ⟨hm1ne, hm1₂⟩
      have herEq : S₁.erase m = S₂.erase m := by
        rw [← Finset.insert_erase her₁, ← Finset.insert_erase her₂, heq]
      rw [← Finset.insert_erase hm₁, ← Finset.insert_erase hm₂, herEq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      rcases hT with ⟨hTsub, hTcard⟩
      have hm1not : m - 1 ∉ T := by
        intro hmem
        have hle := (Finset.mem_Icc.mp (hTsub hmem)).2
        omega
      have hmnot : m ∉ insert (m - 1) T := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · omega
        · have hle := (Finset.mem_Icc.mp (hTsub h)).2
          omega
      let S : Finset ℕ := insert m (insert (m - 1) T)
      have hScard : S.card = k := by
        simp only [S]
        rw [Finset.card_insert_of_notMem hmnot, Finset.card_insert_of_notMem hm1not, hTcard]
        omega
      have hne : S.Nonempty := ⟨m, Finset.mem_insert_self m _⟩
      have hmax : S.max' hne = m := by
        refine le_antisymm ?_ (Finset.le_max' S m (Finset.mem_insert_self m _))
        refine Finset.max'_le S hne m fun x hx => ?_
        rcases Finset.mem_insert.mp hx with hxEq | hx1
        · rw [hxEq]
        · rcases Finset.mem_insert.mp hx1 with hxEq1 | hxT
          · rw [hxEq1]
            omega
          · have hle := (Finset.mem_Icc.mp (hTsub hxT)).2
            omega
      refine ⟨S, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_nonlinearSchreierB]
        refine ⟨⟨⟨?_, Or.inr ⟨hne, ?_, ?_⟩⟩, hScard⟩, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with hxEq | hx1
          · rw [hxEq]
            exact Finset.mem_Icc.mpr ⟨by omega, hmn⟩
          · rcases Finset.mem_insert.mp hx1 with hxEq1 | hxT
            · rw [hxEq1]
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · have hx' := Finset.mem_Icc.mp (hTsub hxT)
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rw [hmax]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self (m - 1) T)
        · intro x hx
          rw [hScard]
          rcases Finset.mem_insert.mp hx with hxEq | hx1
          · rw [hxEq]
            omega
          · rcases Finset.mem_insert.mp hx1 with hxEq1 | hxT
            · rw [hxEq1]
              omega
            · exact (Finset.mem_Icc.mp (hTsub hxT)).1
        · simp only [maxVal, hne, ↓reduceDIte, hmax]
      · simp only [S]
        rw [Finset.erase_insert hmnot, Finset.erase_insert hm1not]
  rw [Finset.sum_congr rfl hfiber]
  by_cases hkn : k ^ p + k - 1 ≤ r + 1
  · have hsub : Finset.Icc (k ^ p + k - 1) (r + 1) ⊆ Finset.Icc (k ^ p + 1) (r + 1) :=
      Finset.Icc_subset_Icc_left (by omega)
    rw [← Finset.sum_subset hsub]
    · have hreindex :
          ∑ m ∈ Finset.Icc (k ^ p + k - 1) (r + 1), Nat.choose (m - k ^ p - 1) (k - 2) =
            ∑ t ∈ Finset.range (r + 1 - (k ^ p + k - 1) + 1),
              Nat.choose (t + (k - 2)) (k - 2) := by
        refine Finset.sum_bij (fun m _ => m - (k ^ p + k - 1)) ?_ ?_ ?_ ?_
        · intro m hm
          have hm' := Finset.mem_Icc.mp hm
          exact Finset.mem_range.mpr (by omega)
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 := (Finset.mem_Icc.mp hm₁).1
          have h2 := (Finset.mem_Icc.mp hm₂).1
          omega
        · intro t ht
          have ht' := Finset.mem_range.mp ht
          refine ⟨t + (k ^ p + k - 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          have hm1 := (Finset.mem_Icc.mp hm).1
          congr 1
          omega
      rw [hreindex, sum_range_choose_add]
      have hcast : ((r + 1 : ℕ) : ℤ) - (k : ℤ) ^ p = ((r + 1 - k ^ p : ℕ) : ℤ) := by
        have hpow : ((k ^ p : ℕ) : ℤ) = (k : ℤ) ^ p := by exact_mod_cast rfl
        rw [← hpow]
        omega
      rw [hcast, intChoose_natCast]
      have h1 : r + 1 - (k ^ p + k - 1) + (k - 2) + 1 = r + 1 - k ^ p := by omega
      have h2 : k - 2 + 1 = k - 1 := by omega
      rw [h1, h2]
    · intro m hm hnot
      have hm' := Finset.mem_Icc.mp hm
      have hlt : m < k ^ p + k - 1 := by
        by_contra hge
        exact hnot (Finset.mem_Icc.mpr ⟨not_lt.mp hge, hm'.2⟩)
      exact Nat.choose_eq_zero_of_lt (by omega)
  · have hlt : ((r + 1 : ℕ) : ℤ) - (k : ℤ) ^ p < ((k - 1 : ℕ) : ℤ) := by
      have hpow : ((k ^ p : ℕ) : ℤ) = (k : ℤ) ^ p := by exact_mod_cast rfl
      rw [← hpow]
      omega
    rw [intChoose_of_lt hlt]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' := Finset.mem_Icc.mp hm
    exact Nat.choose_eq_zero_of_lt (by omega)

/-- Theorem 5 (unlabeled theorem in Section 3): $|\mathcal{A}^p_n| = |\mathcal{B}^p_n|$ for all
$n, p \ge 1$. -/
theorem card_nonlinearSchreierA_eq_B {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (nonlinearSchreierA p n).card = (nonlinearSchreierB p n).card := by
  have hmapsA : ∀ S ∈ nonlinearSchreierA p n, S.card ∈ Finset.Icc 1 n := fun S hS =>
    card_mem_Icc_of_subset_mem (mem_nonlinearSchreierA.mp hS).1
      (mem_nonlinearSchreierA.mp hS).2.1
  have hmapsB : ∀ S ∈ nonlinearSchreierB p n, S.card ∈ Finset.Icc 0 n := by
    intro S hS
    have hS' := mem_nonlinearSchreierB.mp hS
    have hle : S.card ≤ n := by
      have h := Finset.card_le_card hS'.1
      rw [Nat.card_Icc] at h
      omega
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩
  rw [Finset.card_eq_sum_card_fiberwise hmapsA, Finset.card_eq_sum_card_fiberwise hmapsB]
  have hIcc0 : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hIcc1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc0, Finset.sum_insert (by simp), hIcc1,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hA1 : ((nonlinearSchreierA p n).filter (fun S => S.card = 1)).card = 1 := by
    rw [card_nonlinearSchreierA_filter_card hn hp (le_refl 1)]
    have hcast : (n : ℤ) - ((1 : ℕ) : ℤ) ^ p = ((n - 1 : ℕ) : ℤ) := by
      simp only [Nat.cast_one, one_pow]
      omega
    rw [hcast, intChoose_natCast, Nat.sub_self, Nat.choose_zero_right]
  rw [hA1, card_nonlinearSchreierB_filter_zero, card_nonlinearSchreierB_filter_one, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [card_nonlinearSchreierA_filter_card hn hp (by omega),
    card_nonlinearSchreierB_filter_card hn hp hk2]

/-- Non-degenerate witness for Theorems 4 and 5 at $n = 5$ and $p = 2$:
$|\mathcal{S}^2_5| = K_{5, 1} = 1$ and $|\mathcal{A}^2_5| = |\mathcal{B}^2_5| = K_{6, 1} = 2$. -/
theorem nonlinearSchreier_witness :
    (nonlinearSchreierStrict 2 5).card = 1 ∧
    (restrictedCompositions 5 1).card = 1 ∧
    (nonlinearSchreierA 2 5).card = 2 ∧
    (nonlinearSchreierB 2 5).card = 2 ∧
    (restrictedCompositions 6 1).card = 2 := by
  have h5 : (restrictedCompositions 5 1).card = 1 :=
    card_restrictedCompositions_one_initial_values.2.2.2.2.1
  have h6 : (restrictedCompositions 6 1).card = 2 :=
    card_restrictedCompositions_one_initial_values.2.2.2.2.2.1
  have hS : (nonlinearSchreierStrict 2 5).card = 1 := by
    rw [card_nonlinearSchreierStrict (by omega) (by omega), show 2 - 1 = 1 by decide, h5]
  have hA : (nonlinearSchreierA 2 5).card = 2 := by
    rw [card_nonlinearSchreierA (by omega) (by omega), show 5 + 1 = 6 by decide,
      show 2 - 1 = 1 by decide, h6]
  have hB : (nonlinearSchreierB 2 5).card = 2 := by
    rw [← card_nonlinearSchreierA_eq_B (by omega) (by omega), hA]
  exact ⟨hS, h5, hA, hB, h6⟩

end Papers.arxiv_2304_05409
