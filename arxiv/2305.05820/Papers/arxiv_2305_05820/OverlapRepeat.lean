module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kel Levick, Ilan Shomorony, "Fundamental
   Limits of Multiple Sequence Reconstruction from Substrings", arXiv:2305.05820 (v1),
   https://arxiv.org/abs/2305.05820v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05820.RepeatFree

/-!
# Appendix A — Overlapping $k$-mer Repeat Pairs (Lemma 4) and Event $\mathcal{B}$

This module formalizes Appendix A (`main.tex` lines 864–925) and Eq. (3) (`\label{eq:prB}`,
`main.tex` lines 506–509) of Kel Levick and Ilan Shomorony,
*Fundamental Limits of Multiple Sequence Reconstruction from Substrings* (`arXiv:2305.05820v1`):

1. **Exact joint probability of two $k$-mer matches across two sequences**:
   - `card_filter_two_kmerAt_eq`: for a single sequence $\mathbf{x} \in \{0,1\}^n$ and two window
     positions $a \le b$ with overlap parameter $s = \min(k, b - a)$, the number of sequences
     satisfying $\mathbf{x}(a) = u$ and $\mathbf{x}(b) = v$ is $2^{n - (k + s)}$ if $u$ and $v$
     agree on their $(k - s)$-bit overlap, and $0$ otherwise.
   - `sourceProb_two_kmerAt_eq_of_offset_ne` & `lemma_independent` (**Lemma 4**, `main.tex`
     lines 871–918): for $i \ne j$, $a \le b$, and
     $d - c \ne b - a$ in $\mathbb{Z}$,
     $$\Pr(\mathbf{x}_i(a) = \mathbf{x}_j(c) \land \mathbf{x}_i(b) = \mathbf{x}_j(d)) = 2^{-2k}.$$
     When $b - a < k$, the proof conditions on $\mathbf{x}_j$: the compatibility event that
     $\mathbf{x}_j(c)$ and $\mathbf{x}_j(d)$ agree on their $(k - (b - a))$-bit overlap is a
     single-sequence subword collision at distinct positions $c + (b - a) \ne d$, which holds
     with probability $2^{-(k - (b - a))}$ by `Tuple.card_filter_subwordOfLe_eq_of_lt`, while given
     compatibility $\mathbf{x}_i$ has $2k - (k - (b - a)) = k + (b - a)$ fixed bits and thus
     conditional probability $2^{-(k + (b - a))}$, yielding product $2^{-2k}$.
   - `errata_lemma_independent_same_offset_counterexample`: counterexample showing that the display
     statement of Lemma 4 in `arXiv:2305.05820v1` (`main.tex` line 873), which writes $|d - c| > 1$
     instead of the proof's actual offset hypothesis $d - c \ne b - a$ (`main.tex` line 871), fails
     when $d - c = b - a > 1$ (specifically $m = 2, n = 5, k = 3, a = c = 0, b = d = 2$, where the
     probability is $2^{-5} = 1/32 > 2^{-6} = 1/64$).
   - `sourceProb_triple_seq` & `sourceProb_two_kmerAt_eq_of_three_ne`: for three pairwise distinct
     sequences $i, j, l$, $\Pr(\mathbf{x}_i(a) = \mathbf{x}_j(c) \land \mathbf{x}_i(b) =
     \mathbf{x}_l(d)) = 2^{-2k}$.
2. **Union bound and asymptotic convergence for event $\mathcal{B}$**:
   - `sourceProb_eventB_le_single` (Appendix A Eq. (17), `main.tex` line 922) and
     `sourceProb_eventB_le` (Eq. (3) and Eq. (16), `main.tex` lines 506–509, 869).
   - `tendsto_sourceProb_eventB_zero`: for $\alpha > 0$ and
     $\beta > \frac{3}{2}\alpha + \frac{3}{2}$, $\Pr(\mathcal{B}) \to 0$ as $n \to \infty$.

## Main declarations

- `Papers.arxiv_2305_05820.card_filter_two_kmerAt_eq`
- `Papers.arxiv_2305_05820.sourceProb_two_kmerAt_eq_of_offset_ne`,
  `Papers.arxiv_2305_05820.lemma_independent`
- `Papers.arxiv_2305_05820.errata_lemma_independent_same_offset_counterexample`
- `Papers.arxiv_2305_05820.sourceProb_triple_seq`,
  `Papers.arxiv_2305_05820.sourceProb_two_kmerAt_eq_of_three_ne`
- `Papers.arxiv_2305_05820.sourceProb_eventB_le_single`,
  `Papers.arxiv_2305_05820.sourceProb_eventB_le`,
  `Papers.arxiv_2305_05820.tendsto_sourceProb_eventB_zero`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.05820v1`):
- Section IV (Eq. (3), lines 506–509, 516): `sourceProb_eventB_le`,
  `tendsto_sourceProb_eventB_zero`.
- Appendix A (lines 864–925, Lemma 4 `\label{lm:independent}`): `card_filter_two_kmerAt_eq`,
  `sourceProb_two_kmerAt_eq_of_offset_ne`, `lemma_independent`, `sourceProb_eventB_le_single`.

## Formalization Notes

`errata_lemma_independent_same_offset_counterexample` documents `README.md#formalization-notes` §1
(`main.tex` line
873): the displayed statement of Lemma 4 writes `|d - c| > 1` rather than the offset-inequality
hypothesis `d - c ≠ b - a` used in line 871 and inside the proof (line 881).
-/

public section

namespace Papers.arxiv_2305_05820

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Exact joint probability of two $k$-mer matches (Lemma 4) -/

private lemma card_filter_Ico_fin {n : ℕ} (c d : ℕ) (hcd : c + d ≤ n) :
    (Finset.univ.filter fun x : Fin n ↦ c ≤ x.val ∧ x.val < c + d).card = d := by
  let e : {x : Fin n // c ≤ x.val ∧ x.val < c + d} ≃ Fin d :=
    { toFun := fun x ↦ ⟨x.1.val - c, by omega⟩
      invFun := fun r ↦ ⟨⟨c + r.val, by omega⟩, by dsimp; omega, by dsimp; omega⟩
      left_inv := fun ⟨x, hx⟩ ↦ by ext; dsimp; omega
      right_inv := fun r ↦ by ext; dsimp; omega }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_of_subtype (Finset.univ.filter fun x : Fin n ↦ c ≤ x.val ∧ x.val < c + d)
    (by simp), Fintype.card_fin] at hcard
  exact hcard

/-- For a single sequence `x : Seq n`, two window indices `a, b : Fin (n + 1 - k)` with
`a.val ≤ b.val`, and two target $k$-mers `u, v : Seq k`, the number of sequences `x : Seq n`
satisfying `kmerAt k x a = u ∧ kmerAt k x b = v` equals `2 ^ (n - (k + min k (b.val - a.val)))`
if `u` and `v` agree on their overlap (`∀ r : Fin (k - min k (b.val - a.val)),
u ⟨(b.val - a.val) + r.val, _⟩ = v ⟨r.val, _⟩`), and `0` otherwise. -/
theorem card_filter_two_kmerAt_eq {n k : ℕ} {a b : Fin (n + 1 - k)} (hab : a.val ≤ b.val)
    (u v : Seq k) :
    (Finset.univ.filter fun x : Seq n ↦ kmerAt k x a = u ∧ kmerAt k x b = v).card =
      if ∀ r : Fin (k - min k (b.val - a.val)),
          u ⟨(b.val - a.val) + r.val, by omega⟩ = v ⟨r.val, by omega⟩
      then 2 ^ (n - (k + min k (b.val - a.val)))
      else 0 := by
  classical
  set s := min k (b.val - a.val)
  split_ifs with hcompat
  · let IA : Finset (Fin n) :=
      Finset.univ.filter fun x : Fin n ↦ a.val ≤ x.val ∧ x.val < a.val + k
    let IB : Finset (Fin n) :=
      Finset.univ.filter fun x : Fin n ↦ b.val ≤ x.val ∧ x.val < b.val + k
    let I : Finset (Fin n) := IA ∪ IB
    have hI_card : I.card = k + s := by
      have hIA : IA.card = k := card_filter_Ico_fin a.val k (by omega)
      have hIB : IB.card = k := card_filter_Ico_fin b.val k (by omega)
      have hinter_eq : IA ∩ IB =
          Finset.univ.filter fun x : Fin n ↦ b.val ≤ x.val ∧ x.val < b.val + (k - s) := by
        ext x
        simp only [IA, IB, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hinter : (IA ∩ IB).card = k - s := by
        rw [hinter_eq]
        exact card_filter_Ico_fin b.val (k - s) (by omega)
      have hunion := Finset.card_union_add_card_inter IA IB
      rw [hIA, hIB, hinter] at hunion
      have hs_le : s ≤ k := Nat.min_le_left k (b.val - a.val)
      change (IA ∪ IB).card = k + s
      omega
    let g : Fin n → Bool := fun x ↦
      if ha : a.val ≤ x.val ∧ x.val < a.val + k then u ⟨x.val - a.val, by omega⟩
      else if hb : b.val ≤ x.val ∧ x.val < b.val + k then v ⟨x.val - b.val, by omega⟩
      else false
    have hgA : ∀ x : Fin n, (hx : a.val ≤ x.val ∧ x.val < a.val + k) →
        g x = u ⟨x.val - a.val, by omega⟩ := by
      intro x hx
      dsimp only [g]
      split_ifs
      rfl
    have hgB : ∀ x : Fin n, (hx : b.val ≤ x.val ∧ x.val < b.val + k) →
        g x = v ⟨x.val - b.val, by omega⟩ := by
      intro x hx
      dsimp only [g]
      split_ifs with ha
      · have hr_lt : x.val - b.val < k - s := by omega
        have hc := hcompat ⟨x.val - b.val, hr_lt⟩
        rw [← hc]
        congr 1
        ext
        dsimp
        omega
      · rfl
    have hset : (Finset.univ.filter fun x : Seq n ↦ kmerAt k x a = u ∧ kmerAt k x b = v) =
        Finset.univ.filter fun x : Seq n ↦ ∀ r ∈ I, x r = g r := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, I, IA, IB, Finset.mem_union]
      constructor
      · rintro ⟨hxa, hxb⟩ r (hrA | hrB)
        · rw [hgA r hrA]
          have h1 := congr_fun hxa ⟨r.val - a.val, by omega⟩
          simpa [Nat.add_sub_of_le hrA.1] using h1
        · rw [hgB r hrB]
          have h2 := congr_fun hxb ⟨r.val - b.val, by omega⟩
          simpa [Nat.add_sub_of_le hrB.1] using h2
      · intro hx
        refine ⟨?_, ?_⟩
        · ext r₁
          have hr₁ : a.val ≤ a.val + r₁.val ∧ a.val + r₁.val < a.val + k :=
            ⟨by omega, by omega⟩
          have h1 := hx ⟨a.val + r₁.val, by omega⟩ (Or.inl hr₁)
          rw [hgA ⟨a.val + r₁.val, by omega⟩ hr₁] at h1
          simpa using h1
        · ext r₂
          have hr₂ : b.val ≤ b.val + r₂.val ∧ b.val + r₂.val < b.val + k :=
            ⟨by omega, by omega⟩
          have h2 := hx ⟨b.val + r₂.val, by omega⟩ (Or.inr hr₂)
          rw [hgB ⟨b.val + r₂.val, by omega⟩ hr₂] at h2
          simpa using h2
    rw [hset, card_filter_forall_mem_eq, hI_card]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ ⟨hxa, hxb⟩
    apply hcompat
    intro r
    have h1 := congr_fun hxa ⟨(b.val - a.val) + r.val, by omega⟩
    have h2 := congr_fun hxb ⟨r.val, by omega⟩
    rw [← h1, ← h2]
    simp only [kmerAt_apply]
    congr 1
    ext
    dsimp
    omega

/-- Exact overlapping-pair probability (`\label{lm:independent}`, `main.tex` lines 871–918): for
any two distinct sequences $i \ne j$ and $k$-mer indices $a, b, c, d \in \mathrm{Fin}(n + 1 - k)$
with $a \le b$ and $d - c \ne b - a$ in $\mathbb{Z}$,
$\Pr(\mathbf{x}_i(a) = \mathbf{x}_j(c) \land \mathbf{x}_i(b) = \mathbf{x}_j(d)) = 2^{-2k}$. -/
theorem sourceProb_two_kmerAt_eq_of_offset_ne {m n k : ℕ} {i j : Fin m} (hij : i ≠ j)
    {a b c d : Fin (n + 1 - k)} (hab : a.val ≤ b.val)
    (hd : (d.val : ℤ) - (c.val : ℤ) ≠ (b.val : ℤ) - (a.val : ℤ)) :
    sourceProb m n {X | kmerAt k (X i) a = kmerAt k (X j) c ∧
      kmerAt k (X i) b = kmerAt k (X j) d} = ((2 : ℝ) ^ (2 * k))⁻¹ := by
  classical
  rw [sourceProb_pair_seq hij
    (fun x y ↦ kmerAt k x a = kmerAt k y c ∧ kmerAt k x b = kmerAt k y d)]
  set s := min k (b.val - a.val)
  set t := k - s
  have hcount : (Finset.univ.filter fun p : Seq n × Seq n ↦
      kmerAt k p.1 a = kmerAt k p.2 c ∧ kmerAt k p.1 b = kmerAt k p.2 d).card =
      2 ^ (n - t) * 2 ^ (n - (k + s)) := by
    have hinner : ∀ y : Seq n,
        (Finset.univ.filter fun x : Seq n ↦
          kmerAt k x a = kmerAt k y c ∧ kmerAt k x b = kmerAt k y d).card =
        if ∀ r : Fin t,
            kmerAt k y c ⟨(b.val - a.val) + r.val, by omega⟩ =
              kmerAt k y d ⟨r.val, by omega⟩
        then 2 ^ (n - (k + s)) else 0 := by
      intro y
      exact card_filter_two_kmerAt_eq hab (kmerAt k y c) (kmerAt k y d)
    have hprod_sum : (Finset.univ.filter fun p : Seq n × Seq n ↦
        kmerAt k p.1 a = kmerAt k p.2 c ∧ kmerAt k p.1 b = kmerAt k p.2 d).card =
        ∑ y : Seq n, (Finset.univ.filter fun x : Seq n ↦
          kmerAt k x a = kmerAt k y c ∧ kmerAt k x b = kmerAt k y d).card := by
      simp only [Finset.card_filter]
      rw [← Finset.univ_product_univ, Finset.sum_product_right]
    rw [hprod_sum]
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    by_cases hbk : k ≤ b.val - a.val
    · have ht0 : t = 0 := by omega
      have hfilter : (Finset.univ.filter fun y : Seq n ↦
          ∀ r : Fin t,
            kmerAt k y c ⟨(b.val - a.val) + r.val, by omega⟩ =
              kmerAt k y d ⟨r.val, by omega⟩) = Finset.univ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro r
        exact Fin.elim0 (Fin.cast ht0 r)
      rw [hfilter, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ht0,
        Nat.sub_zero]
    · have hs_eq : s = b.val - a.val := Nat.min_eq_right (by omega)
      have hc_le : (c.val + (b.val - a.val)) + t ≤ n := by omega
      have hd_le : d.val + t ≤ n := by omega
      have hne_off : c.val + (b.val - a.val) ≠ d.val := by omega
      have hfilter : (Finset.univ.filter fun y : Seq n ↦
          ∀ r : Fin t,
            kmerAt k y c ⟨(b.val - a.val) + r.val, by omega⟩ =
              kmerAt k y d ⟨r.val, by omega⟩) =
          Finset.univ.filter fun y : Seq n ↦
            Tuple.subwordOfLe y hc_le = Tuple.subwordOfLe y hd_le := by
        ext y
        rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, funext_iff,
          Tuple.subwordOfLe_apply, kmerAt_apply]
        refine forall_congr' fun r ↦ ?_
        have hidx : (⟨c.val + (b.val - a.val + r.val), by omega⟩ : Fin n) =
            ⟨c.val + (b.val - a.val) + r.val, by omega⟩ := by
          ext
          dsimp
          omega
        rw [hidx]
      rw [hfilter]
      rcases lt_or_gt_of_ne hne_off with hlt | hgt
      · simpa using Tuple.card_filter_subwordOfLe_eq_of_lt (α := Bool) hlt hc_le hd_le
      · have hsymm : (Finset.univ.filter fun y : Seq n ↦
            Tuple.subwordOfLe y hc_le = Tuple.subwordOfLe y hd_le) =
            Finset.univ.filter fun y : Seq n ↦
              Tuple.subwordOfLe y hd_le = Tuple.subwordOfLe y hc_le := by
          ext y
          simp [eq_comm]
        rw [hsymm]
        simpa using Tuple.card_filter_subwordOfLe_eq_of_lt (α := Bool) hgt hd_le hc_le
  rw [hcount]
  push_cast
  have htn : t ≤ n := by have := a.isLt; omega
  have hksn : k + s ≤ n := by have := b.isLt; omega
  have hpow : (2 : ℝ) ^ (2 * n) =
      ((2 : ℝ) ^ (n - t) * (2 : ℝ) ^ (n - (k + s))) * (2 : ℝ) ^ (2 * k) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hpow]
  have hpos : (2 : ℝ) ^ (n - t) * (2 : ℝ) ^ (n - (k + s)) ≠ 0 := by positivity
  field_simp [hpos]

/-- Inequality bound on overlapping $k$-mer pairs (`\label{lm:independent}`, `main.tex` lines
871–874): under $i \ne j$, $a \le b$, and $d - c \ne b - a$,
$\Pr(\mathbf{x}_i(a) = \mathbf{x}_j(c) \land \mathbf{x}_i(b) = \mathbf{x}_j(d)) \le 2^{-2k}$. -/
theorem lemma_independent {m n k : ℕ} {i j : Fin m} (hij : i ≠ j)
    {a b c d : Fin (n + 1 - k)} (hab : a.val ≤ b.val)
    (hd : (d.val : ℤ) - (c.val : ℤ) ≠ (b.val : ℤ) - (a.val : ℤ)) :
    sourceProb m n {X | kmerAt k (X i) a = kmerAt k (X j) c ∧
      kmerAt k (X i) b = kmerAt k (X j) d} ≤ ((2 : ℝ) ^ (2 * k))⁻¹ :=
  (sourceProb_two_kmerAt_eq_of_offset_ne hij hab hd).le

/-- **Errata counterexample for overlapping $k$-mer pairs without $d - c \ne b - a$**
(`\label{lm:independent}`, `main.tex` lines 871–874):
For $m = 2$, $n = 5$, $k = 3$, $i = 0$, $j = 1$, $a = c = 0$, $b = d = 2$ (satisfying $b > a$,
$b - a = 2 > 1$, and $|d - c| = 2 > 1$, but $d - c = b - a$), the two $3$-mer equalities
$\mathbf{x}_0(0) = \mathbf{x}_1(0)$ and $\mathbf{x}_0(2) = \mathbf{x}_1(2)$ hold with probability
$2^{-5} = 1/32$, which strictly exceeds $2^{-2k} = 2^{-6} = 1/64$. -/
theorem errata_lemma_independent_same_offset_counterexample :
    sourceProb 2 5
        {X | kmerAt 3 (X 0) ⟨0, by decide⟩ = kmerAt 3 (X 1) ⟨0, by decide⟩ ∧
          kmerAt 3 (X 0) ⟨2, by decide⟩ = kmerAt 3 (X 1) ⟨2, by decide⟩} =
      (1 / 32 : ℝ) ∧
    ¬ (sourceProb 2 5
        {X | kmerAt 3 (X 0) ⟨0, by decide⟩ = kmerAt 3 (X 1) ⟨0, by decide⟩ ∧
          kmerAt 3 (X 0) ⟨2, by decide⟩ = kmerAt 3 (X 1) ⟨2, by decide⟩} ≤
      ((2 : ℝ) ^ (2 * 3))⁻¹) := by
  have hprob : sourceProb 2 5
      {X | kmerAt 3 (X 0) ⟨0, by decide⟩ = kmerAt 3 (X 1) ⟨0, by decide⟩ ∧
        kmerAt 3 (X 0) ⟨2, by decide⟩ = kmerAt 3 (X 1) ⟨2, by decide⟩} = (1 / 32 : ℝ) := by
    rw [sourceProb_pair_seq (by decide : (0 : Fin 2) ≠ 1)
      (fun x y ↦ kmerAt 3 x ⟨0, by decide⟩ = kmerAt 3 y ⟨0, by decide⟩ ∧
        kmerAt 3 x ⟨2, by decide⟩ = kmerAt 3 y ⟨2, by decide⟩)]
    have hcard : (Finset.univ.filter fun p : Seq 5 × Seq 5 ↦
        kmerAt 3 p.1 ⟨0, by decide⟩ = kmerAt 3 p.2 ⟨0, by decide⟩ ∧
        kmerAt 3 p.1 ⟨2, by decide⟩ = kmerAt 3 p.2 ⟨2, by decide⟩).card = 32 := by
      have hprod_sum : (Finset.univ.filter fun p : Seq 5 × Seq 5 ↦
          kmerAt 3 p.1 ⟨0, by decide⟩ = kmerAt 3 p.2 ⟨0, by decide⟩ ∧
          kmerAt 3 p.1 ⟨2, by decide⟩ = kmerAt 3 p.2 ⟨2, by decide⟩).card =
          ∑ y : Seq 5, (Finset.univ.filter fun x : Seq 5 ↦
            kmerAt 3 x ⟨0, by decide⟩ = kmerAt 3 y ⟨0, by decide⟩ ∧
            kmerAt 3 x ⟨2, by decide⟩ = kmerAt 3 y ⟨2, by decide⟩).card := by
        simp only [Finset.card_filter]
        rw [← Finset.univ_product_univ, Finset.sum_product_right]
      rw [hprod_sum]
      have hinner : ∀ y : Seq 5,
          (Finset.univ.filter fun x : Seq 5 ↦
            kmerAt 3 x ⟨0, by decide⟩ = kmerAt 3 y ⟨0, by decide⟩ ∧
            kmerAt 3 x ⟨2, by decide⟩ = kmerAt 3 y ⟨2, by decide⟩).card = 1 := by
        intro y
        rw [card_filter_two_kmerAt_eq (by decide : (0 : ℕ) ≤ 2)
          (kmerAt 3 y ⟨0, by decide⟩) (kmerAt 3 y ⟨2, by decide⟩)]
        have htriv : ∀ r : Fin (3 - min 3 (2 - 0)),
            kmerAt 3 y ⟨0, by decide⟩ ⟨(2 - 0) + r.val, by omega⟩ =
              kmerAt 3 y ⟨2, by decide⟩ ⟨r.val, by omega⟩ := by
          intro r
          simp
        simp only [htriv]
        rfl
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
      rfl
    rw [hcard]
    norm_num
  refine ⟨hprob, ?_⟩
  rw [hprob]
  norm_num

/-- Projecting `sourceProb m n` onto three pairwise distinct sequence coordinates `i, j, l` in
`Fin m`. -/
theorem sourceProb_triple_seq {m n : ℕ} {i j l : Fin m}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (P : Seq n → Seq n → Seq n → Prop)
    [DecidablePred (fun p : Seq n × Seq n × Seq n ↦ P p.1 p.2.1 p.2.2)] :
    sourceProb m n {X | P (X i) (X j) (X l)} =
      ((Finset.univ.filter fun p : Seq n × Seq n × Seq n ↦ P p.1 p.2.1 p.2.2).card : ℝ) /
        (2 : ℝ) ^ (3 * n) := by
  classical
  rw [sourceProb_eq_card_div]
  simp only [Set.mem_ofPred_eq]
  let e : {X : SeqEnsemble m n // P (X i) (X j) (X l)} ≃
      {p : Seq n × Seq n × Seq n // P p.1 p.2.1 p.2.2} ×
      ({r : Fin m // r ≠ i ∧ r ≠ j ∧ r ≠ l} → Seq n) :=
    { toFun := fun X ↦ (⟨(X.1 i, X.1 j, X.1 l), X.2⟩, fun r ↦ X.1 r.1)
      invFun := fun q ↦
        ⟨fun r ↦
          if hi : r = i then q.1.1.1
          else if hj : r = j then q.1.1.2.1
          else if hl : r = l then q.1.1.2.2
          else q.2 ⟨r, hi, hj, hl⟩,
        by simp [hij.symm, hil.symm, hjl.symm, q.1.2]⟩
      left_inv := fun ⟨X, hX⟩ ↦ by
        ext r s
        by_cases hi : r = i
        · subst hi; simp
        · by_cases hj : r = j
          · subst hj; simp [hi]
          · by_cases hl : r = l
            · subst hl; simp [hi, hj]
            · simp [hi, hj, hl]
      right_inv := fun ⟨⟨⟨x, y, z⟩, hxyz⟩, w⟩ ↦ by
        ext
        · simp
        · simp [hij.symm]
        · simp [hil.symm, hjl.symm]
        · rename_i r _
          simp [r.2.1, r.2.2.1, r.2.2.2] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype, Fintype.card_fun] at hcard
  have hm3 : 3 ≤ m := by
    have hcard_ge : ({i, j, l} : Finset (Fin m)).card ≤ Fintype.card (Fin m) :=
      Finset.card_le_univ _
    have hcard3 : ({i, j, l} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hil]), Finset.card_pair hjl]
    rw [hcard3, Fintype.card_fin] at hcard_ge
    exact hcard_ge
  have hcompl : Fintype.card {r : Fin m // r ≠ i ∧ r ≠ j ∧ r ≠ l} = m - 3 := by
    have hset : (Finset.univ.filter fun r : Fin m ↦ r ∉ ({i, j, l} : Finset (Fin m))) =
        ({i, j, l} : Finset (Fin m))ᶜ := by
      ext r
      simp
    have hcard_set : ({i, j, l} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hil]), Finset.card_pair hjl]
    have hsub : Fintype.card {r : Fin m // r ≠ i ∧ r ≠ j ∧ r ≠ l} =
        (({i, j, l} : Finset (Fin m))ᶜ).card := by
      rw [← hset]
      refine Fintype.card_of_subtype _ fun r ↦ ?_
      simp [not_or]
    rw [hsub, Finset.card_compl, Fintype.card_fin, hcard_set]
  have hsplit : (2 : ℝ) ^ (m * n) = (2 : ℝ) ^ (3 * n) * (2 : ℝ) ^ ((m - 3) * n) := by
    rw [← pow_add]
    congr 1
    calc m * n = (3 + (m - 3)) * n := by rw [Nat.add_sub_of_le hm3]
      _ = 3 * n + (m - 3) * n := by ring
  have hEq : (Finset.univ.filter fun X : SeqEnsemble m n ↦ P (X i) (X j) (X l)).card =
      (Finset.univ.filter fun p : Seq n × Seq n × Seq n ↦ P p.1 p.2.1 p.2.2).card *
        2 ^ ((m - 3) * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
    simpa [hcompl, ← pow_mul, Nat.mul_comm] using hcard
  rw [hEq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsplit,
    mul_div_mul_right _ _ (by positivity)]

/-- For three distinct sequence indices $i \ne j$, $i \ne l$, and $j \ne l$, and any $k$-mer
positions $a, b, c, d \in \mathrm{Fin}(n + 1 - k)$,
$\Pr(\mathbf{x}_i(a) = \mathbf{x}_j(c) \land \mathbf{x}_i(b) = \mathbf{x}_l(d)) = 2^{-2k}$. -/
theorem sourceProb_two_kmerAt_eq_of_three_ne {m n k : ℕ} {i j l : Fin m}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (a b c d : Fin (n + 1 - k)) :
    sourceProb m n {X | kmerAt k (X i) a = kmerAt k (X j) c ∧
      kmerAt k (X i) b = kmerAt k (X l) d} = ((2 : ℝ) ^ (2 * k))⁻¹ := by
  have hkn : k ≤ n := by have := a.isLt; omega
  rw [sourceProb_triple_seq hij hil hjl
    (fun x y z ↦ kmerAt k x a = kmerAt k y c ∧ kmerAt k x b = kmerAt k z d)]
  have hcount : (Finset.univ.filter fun p : Seq n × Seq n × Seq n ↦
      kmerAt k p.1 a = kmerAt k p.2.1 c ∧ kmerAt k p.1 b = kmerAt k p.2.2 d).card =
      2 ^ n * (2 ^ (n - k) * 2 ^ (n - k)) := by
    have h1 : (Finset.univ.filter fun p : Seq n × Seq n × Seq n ↦
        kmerAt k p.1 a = kmerAt k p.2.1 c ∧ kmerAt k p.1 b = kmerAt k p.2.2 d).card =
        ∑ x : Seq n, (Finset.univ.filter fun q : Seq n × Seq n ↦
          kmerAt k x a = kmerAt k q.1 c ∧ kmerAt k x b = kmerAt k q.2 d).card := by
      simp only [Finset.card_filter]
      rw [← Finset.univ_product_univ, Finset.sum_product]
    rw [h1]
    have hinner : ∀ x : Seq n,
        (Finset.univ.filter fun q : Seq n × Seq n ↦
          kmerAt k x a = kmerAt k q.1 c ∧ kmerAt k x b = kmerAt k q.2 d).card =
        2 ^ (n - k) * 2 ^ (n - k) := by
      intro x
      have hprod : (Finset.univ.filter fun q : Seq n × Seq n ↦
          kmerAt k x a = kmerAt k q.1 c ∧ kmerAt k x b = kmerAt k q.2 d) =
          (Finset.univ.filter fun y : Seq n ↦ kmerAt k y c = kmerAt k x a) ×ˢ
          (Finset.univ.filter fun z : Seq n ↦ kmerAt k z d = kmerAt k x b) := by
        ext ⟨y, z⟩
        simp [eq_comm]
      rw [hprod, Finset.card_product, card_filter_kmerAt_eq c (kmerAt k x a),
        card_filter_kmerAt_eq d (kmerAt k x b)]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
  rw [hcount]
  push_cast
  have hpow : (2 : ℝ) ^ (3 * n) =
      ((2 : ℝ) ^ n * ((2 : ℝ) ^ (n - k) * (2 : ℝ) ^ (n - k))) * (2 : ℝ) ^ (2 * k) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [hpow]
  have hpos : (2 : ℝ) ^ n * ((2 : ℝ) ^ (n - k) * (2 : ℝ) ^ (n - k)) ≠ 0 := by positivity
  field_simp [hpos]

/-! ### 2. Union bound and asymptotic convergence for event $\mathcal{B}$ -/

private lemma card_filter_offset_lt_le {n k : ℕ} (a : Fin (n + 1 - k)) :
    (Finset.univ.filter fun b : Fin (n + 1 - k) ↦ a.val ≤ b.val ∧ b.val - a.val < k).card ≤ k := by
  by_cases hk0 : k = 0
  · subst hk0
    have hemp : (Finset.univ.filter fun b : Fin (n + 1 - 0) ↦
        a.val ≤ b.val ∧ b.val - a.val < 0) = ∅ := by
      ext b
      simp
    rw [hemp, Finset.card_empty]
  · let f : Fin (n + 1 - k) → Fin k := fun b ↦
      ⟨(b.val - a.val) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)⟩
    have hinj : Set.InjOn f
        (Finset.univ.filter fun b : Fin (n + 1 - k) ↦ a.val ≤ b.val ∧ b.val - a.val < k) := by
      intro b₁ hb₁ b₂ hb₂ hfb
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb₁ hb₂
      have hval : (b₁.val - a.val) % k = (b₂.val - a.val) % k := congr_arg Fin.val hfb
      rw [Nat.mod_eq_of_lt hb₁.2, Nat.mod_eq_of_lt hb₂.2] at hval
      ext
      omega
    have hle := Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
    simpa using hle

/-- Finite-$(m, n, k)$ single-term upper bound on $\Pr(\mathcal{B})$ (`main.tex` Appendix A,
line 922): for $k \ge 1$,
$\Pr(\mathcal{B}) \le m^3 n^3 k \cdot 2^{-2k} \le m^3 n^3 (2k) 2^{-2k}$. -/
theorem sourceProb_eventB_le_single (m n k : ℕ) (hk : 1 ≤ k) :
    sourceProb m n (eventB m n k) ≤
      (m : ℝ) ^ 3 * (n : ℝ) ^ 3 * (2 * (k : ℝ)) * ((2 : ℝ) ^ (2 * k))⁻¹ := by
  by_cases hkn : k ≤ n
  · let E (i j l : Fin m) (a b c d : Fin (n + 1 - k)) : Set (SeqEnsemble m n) :=
      if i ≠ j ∧ i ≠ l ∧ a.val ≤ b.val ∧ b.val - a.val < k ∧
          (j ≠ l ∨ (j = l ∧ (d.val : ℤ) - (c.val : ℤ) ≠ (b.val : ℤ) - (a.val : ℤ)))
      then {X | kmerAt k (X i) a = kmerAt k (X j) c ∧ kmerAt k (X i) b = kmerAt k (X l) d}
      else ∅
    have hE_le : ∀ (i j l : Fin m) (a c d : Fin (n + 1 - k)),
        (∑ b ∈ Finset.univ.filter (fun b : Fin (n + 1 - k) ↦ a.val ≤ b.val ∧ b.val - a.val < k),
          sourceProb m n (E i j l a b c d)) ≤ (k : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ := by
      intro i j l a c d
      have hterm : ∀ b ∈ Finset.univ.filter
          (fun b : Fin (n + 1 - k) ↦ a.val ≤ b.val ∧ b.val - a.val < k),
          sourceProb m n (E i j l a b c d) ≤ ((2 : ℝ) ^ (2 * k))⁻¹ := by
        intro b _
        dsimp only [E]
        split_ifs with hcond
        · rcases hcond with ⟨hij, hil, hab, _, hjl | ⟨rfl, hd⟩⟩
          · exact (sourceProb_two_kmerAt_eq_of_three_ne hij hil hjl a b c d).le
          · exact (sourceProb_two_kmerAt_eq_of_offset_ne hij hab hd).le
        · rw [sourceProb_empty]
          positivity
      calc (∑ b ∈ Finset.univ.filter
              (fun b : Fin (n + 1 - k) ↦ a.val ≤ b.val ∧ b.val - a.val < k),
              sourceProb m n (E i j l a b c d))
          ≤ ∑ _b ∈ Finset.univ.filter
              (fun b : Fin (n + 1 - k) ↦ a.val ≤ b.val ∧ b.val - a.val < k),
              ((2 : ℝ) ^ (2 * k))⁻¹ := Finset.sum_le_sum hterm
        _ = ((Finset.univ.filter
              (fun b : Fin (n + 1 - k) ↦ a.val ≤ b.val ∧ b.val - a.val < k)).card : ℝ) *
              ((2 : ℝ) ^ (2 * k))⁻¹ := by simp
        _ ≤ (k : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ := by
            gcongr
            exact_mod_cast card_filter_offset_lt_le a
    let T : Finset (Fin m × Fin m × Fin m ×
        Fin (n + 1 - k) × Fin (n + 1 - k) × Fin (n + 1 - k)) := Finset.univ
    have hsub : eventB m n k ⊆
        ⋃ q ∈ T,
          ⋃ b ∈ Finset.univ.filter
            (fun b : Fin (n + 1 - k) ↦ q.2.2.2.1.val ≤ b.val ∧ b.val - q.2.2.2.1.val < k),
            E q.1 q.2.1 q.2.2.1 q.2.2.2.1 b q.2.2.2.2.1 q.2.2.2.2.2 := by
      intro X hX
      rw [mem_eventB] at hX
      rcases hX with ⟨i, j, l, a, b, c, d, hij, hil, h1, h2, hab, hbk, hjl⟩
      refine Set.mem_biUnion (Finset.mem_univ (i, j, l, a, c, d)) ?_
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab, hbk⟩) ?_
      have : i ≠ j ∧ i ≠ l ∧ a.val ≤ b.val ∧ b.val - a.val < k ∧
          (j ≠ l ∨ (j = l ∧ (d.val : ℤ) - (c.val : ℤ) ≠ (b.val : ℤ) - (a.val : ℤ))) :=
        ⟨hij, hil, hab, hbk, hjl⟩
      dsimp only [E]
      split_ifs
      exact ⟨h1, h2⟩
    have hT_card : (T.card : ℝ) ≤ (m : ℝ) ^ 3 * (n : ℝ) ^ 3 := by
      have hcard : T.card = m * (m * (m * ((n + 1 - k) * ((n + 1 - k) * (n + 1 - k))))) := by
        simp [T, Fintype.card_prod]
      have hn' : n + 1 - k ≤ n := by omega
      have hle : T.card ≤ m ^ 3 * n ^ 3 := by
        rw [hcard]
        have h1 : (n + 1 - k) * ((n + 1 - k) * (n + 1 - k)) ≤ n * (n * n) :=
          Nat.mul_le_mul hn' (Nat.mul_le_mul hn' hn')
        calc m * (m * (m * ((n + 1 - k) * ((n + 1 - k) * (n + 1 - k)))))
            ≤ m * (m * (m * (n * (n * n)))) :=
              Nat.mul_le_mul_left m (Nat.mul_le_mul_left m (Nat.mul_le_mul_left m h1))
          _ = m ^ 3 * n ^ 3 := by ring
      exact_mod_cast hle
    calc sourceProb m n (eventB m n k)
        ≤ sourceProb m n
            (⋃ q ∈ T,
              ⋃ b ∈ Finset.univ.filter
                (fun b : Fin (n + 1 - k) ↦ q.2.2.2.1.val ≤ b.val ∧ b.val - q.2.2.2.1.val < k),
                E q.1 q.2.1 q.2.2.1 q.2.2.2.1 b q.2.2.2.2.1 q.2.2.2.2.2) :=
          sourceProb_mono hsub
      _ ≤ ∑ q ∈ T,
            sourceProb m n
              (⋃ b ∈ Finset.univ.filter
                (fun b : Fin (n + 1 - k) ↦ q.2.2.2.1.val ≤ b.val ∧ b.val - q.2.2.2.1.val < k),
                E q.1 q.2.1 q.2.2.1 q.2.2.2.1 b q.2.2.2.2.1 q.2.2.2.2.2) :=
          sourceProb_biUnion_le T _
      _ ≤ ∑ q ∈ T,
            ∑ b ∈ Finset.univ.filter
              (fun b : Fin (n + 1 - k) ↦ q.2.2.2.1.val ≤ b.val ∧ b.val - q.2.2.2.1.val < k),
              sourceProb m n (E q.1 q.2.1 q.2.2.1 q.2.2.2.1 b q.2.2.2.2.1 q.2.2.2.2.2) :=
          Finset.sum_le_sum fun q _ ↦ sourceProb_biUnion_le _ _
      _ ≤ ∑ _q ∈ T, (k : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹ :=
          Finset.sum_le_sum fun q _ ↦
            hE_le q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2
      _ = (T.card : ℝ) * ((k : ℝ) * ((2 : ℝ) ^ (2 * k))⁻¹) := by simp
      _ ≤ ((m : ℝ) ^ 3 * (n : ℝ) ^ 3) * ((2 * (k : ℝ)) * ((2 : ℝ) ^ (2 * k))⁻¹) := by
          refine mul_le_mul hT_card ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 3 * (n : ℝ) ^ 3 * (2 * (k : ℝ)) * ((2 : ℝ) ^ (2 * k))⁻¹ := by ring
  · have hemp : eventB m n k = ∅ := by
      ext X
      simp only [mem_eventB, Set.mem_empty_iff_false, iff_false, not_exists]
      intro i j l a
      exact Fin.elim0 (Fin.cast (by omega) a)
    rw [hemp, sourceProb_empty]
    positivity

/-- Finite-$(m, n, k)$ two-term upper bound on $\Pr(\mathcal{B})$ (`\label{eq:prB}`, `main.tex`
lines 506–509 & Appendix A line 869): for $k \ge 1$,
$\Pr(\mathcal{B}) \le (m^3 n^3 (2k) + m^2 n^2 (2k)^2) 2^{-2k}$. -/
theorem sourceProb_eventB_le (m n k : ℕ) (hk : 1 ≤ k) :
    sourceProb m n (eventB m n k) ≤
      ((m : ℝ) ^ 3 * (n : ℝ) ^ 3 * (2 * (k : ℝ)) +
        (m : ℝ) ^ 2 * (n : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2) * ((2 : ℝ) ^ (2 * k))⁻¹ := by
  have h1 := sourceProb_eventB_le_single m n k hk
  have h2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2 * ((2 : ℝ) ^ (2 * k))⁻¹ := by
    positivity
  linarith

/-- For $\alpha > 0$ and $\beta > \frac{3}{2}\alpha + \frac{3}{2}$, $\Pr(\mathcal{B}) \to 0$ as
$n \to \infty$ (`main.tex` lines 508, 516, 924). -/
theorem tendsto_sourceProb_eventB_zero {α β : ℝ} (hα : 0 < α)
    (hβ : (3 / 2 : ℝ) * α + 3 / 2 < β) :
    Tendsto
      (fun n : ℕ ↦ sourceProb (mSeq α n) n (eventB (mSeq α n) n (kSeq β n)))
      atTop (nhds 0) := by
  have hβ_pos : 0 < β := by linarith
  set ε : ℝ := (2 * β - (3 * α + 3)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  set C : ℝ := 8 * β / (ε * Real.log 2)
  have h_tendsto : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-ε)) atTop (nhds 0) := by
    simpa using (tendsto_natCast_rpow_neg_zero (by linarith : -ε < 0)).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun n ↦ sourceProb_nonneg _ _ _) ?_ h_tendsto
  filter_upwards [eventually_ge_atTop 1, eventually_two_le_kSeq_and_lt hβ_pos] with n hn ⟨hk2, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm3 : (mSeq α n : ℝ) ^ 3 ≤ (n : ℝ) ^ (3 * α) := by
    calc (mSeq α n : ℝ) ^ 3 ≤ ((n : ℝ) ^ α) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (mSeq_le_rpow α n) 3
      _ = (n : ℝ) ^ (3 * α) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ α) 3, ← Real.rpow_mul hn_pos.le]
          ring_nf
  have hk_le : 2 * (kSeq β n : ℝ) ≤ (2 * β / (ε * Real.log 2)) * (n : ℝ) ^ ε := by
    calc 2 * (kSeq β n : ℝ) ≤ 2 * (β * Real.logb 2 (n : ℝ)) := by
          linarith [kSeq_le_mul_logb hβ_pos hn]
      _ ≤ 2 * (β * ((n : ℝ) ^ ε / (ε * Real.log 2))) := by
          gcongr
          exact logb_two_le_rpow_div hn_pos hε
      _ = (2 * β / (ε * Real.log 2)) * (n : ℝ) ^ ε := by ring
  have h2k_inv : ((2 : ℝ) ^ (2 * kSeq β n))⁻¹ ≤ 4 * (n : ℝ) ^ (-2 * β) := by
    have hpow2 : ((2 : ℝ) ^ (2 * kSeq β n))⁻¹ = (((2 : ℝ) ^ (kSeq β n))⁻¹) ^ 2 := by
      rw [mul_comm 2, pow_mul, inv_pow]
    rw [hpow2]
    calc (((2 : ℝ) ^ (kSeq β n))⁻¹) ^ 2 ≤ (2 * (n : ℝ) ^ (-β)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (two_pow_kSeq_inv_le hn) 2
      _ = 4 * ((n : ℝ) ^ (-β)) ^ (2 : ℕ) := by ring
      _ = 4 * (n : ℝ) ^ (-2 * β) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (-β)) 2, ← Real.rpow_mul hn_pos.le]
          ring_nf
  calc sourceProb (mSeq α n) n (eventB (mSeq α n) n (kSeq β n))
      ≤ (mSeq α n : ℝ) ^ 3 * (n : ℝ) ^ 3 * (2 * (kSeq β n : ℝ)) *
          ((2 : ℝ) ^ (2 * kSeq β n))⁻¹ := sourceProb_eventB_le_single _ _ _ (by omega)
    _ ≤ ((n : ℝ) ^ (3 * α) * (n : ℝ) ^ (3 : ℝ) *
          ((2 * β / (ε * Real.log 2)) * (n : ℝ) ^ ε)) * (4 * (n : ℝ) ^ (-2 * β)) := by
        have hr3 : (n : ℝ) ^ 3 = (n : ℝ) ^ (3 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 3]
          norm_num
        rw [hr3]
        refine mul_le_mul ?_ h2k_inv (by positivity) (by positivity)
        refine mul_le_mul ?_ hk_le (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hm3 (by positivity)
    _ = C * (n : ℝ) ^ (-ε) := by
        have hexp : 3 * α + 3 + ε + (-2 * β) = -ε := by dsimp [ε]; ring
        calc ((n : ℝ) ^ (3 * α) * (n : ℝ) ^ (3 : ℝ) *
              ((2 * β / (ε * Real.log 2)) * (n : ℝ) ^ ε)) * (4 * (n : ℝ) ^ (-2 * β))
            = C * ((n : ℝ) ^ (3 * α) * (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ ε *
                (n : ℝ) ^ (-2 * β)) := by dsimp [C]; ring
          _ = C * (n : ℝ) ^ (3 * α + 3 + ε + (-2 * β)) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          _ = C * (n : ℝ) ^ (-ε) := by rw [hexp]

end Papers.arxiv_2305_05820
