module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca,
   "$6$-regular partitions: new combinatorial properties, congruences, and linear inequalities",
   arXiv:2302.01253 (v1), https://arxiv.org/abs/2302.01253. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01253.FranklinInvolution
public import Papers.arxiv_2302_01253.WrightBijection

import Papers.arxiv_2302_01253.ParityAnalytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Proof of the Generalized-Octagonal Recurrence for $Q_2(n)$

This module formalizes, in Lean with standard axioms, the four-step purely combinatorial proof of
the generalized-octagonal linear recurrence for $Q_2(n)$ in Section 7.3 of Cristina Ballantine and
Mircea Merca, "$6$-regular partitions: new combinatorial properties, congruences, and linear
inequalities" (`arXiv:2302.01253v1`), without using analytic generating-series arguments:

1. Define $\mathcal{A}(n)$ (`CalA n`) and $\mathcal{EA}(n)$ (`calEA n`), and lift Franklin's
   involution $\varphi_F$ (`franklinInvolution`) to $\mathcal{A}(n) \setminus \mathcal{EA}(n)$
   while mapping $\mathcal{EA}(n)$ bijectively via `pentagonalPartitionEquiv`.
2. Split $\lambda = \lambda^{3\mid} \cup \lambda^{3\nmid}$ and apply a parity-reversing
   involution (`calAMergeInv`) on
   $\{(\lambda, \mu) \in \mathcal{A}(n) : \lambda^{3\mid} \neq \mu\}$, reducing to
   $\mathcal{B}(n)$ (`CalB n`) via $(\lambda, \lambda^{3\mid}) \mapsto
   (\lambda^{3\nmid}, 2\lambda^{3\mid})$.
3. Transport $\mathcal{B}(n) \simeq \mathcal{C}(n)$ (`calBEquivCalC`) via Wright's bijection
   $\xi_{6,1}$ (`xi61Equiv`).
4. Define the largest-part involution $\zeta$ (`zetaInv`) on $\{(\gamma, k(3k - 2), \beta) \in
   \mathcal{C}(n) : (\gamma, \beta) \neq (\emptyset, \emptyset)\}$, leaving a unique fixed point
   $(\emptyset, n, \emptyset)$ iff $n = k(3k - 2)$ is generalized octagonal.

## Main declarations

- **Step 1**: `CalA`, `calEA`, `mem_calEA`, `calAFranklinInv`,
  `sum_Icc_three_pentagonal_mul_q2Int_eq_sum_calA`.
- **Step 2**: `calAMergeInv`, `CalB`, `calAFixedEquivCalB`, `sum_calA_eq_sum_calB`.
- **Step 3**: `CalC`, `calBEquivCalC`, `sum_calB_eq_sum_calC`.
- **Step 4**: `zetaInv`, `sum_calC_eq_octagonal_ite`.
- **Theorem 10 (ii)**: `sum_Icc_neg_one_pow_three_pentagonal_mul_q2Int_combinatorial`,
  `finsum_neg_one_pow_three_pentagonal_mul_q2Int_combinatorial`,
  `tsum_neg_one_pow_three_pentagonal_mul_q2Int_combinatorial`, `theorem10_combinatorial_witnesses`,
  `calAMergeInv_erratum_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2302.01253v1`):

- Lines 481–496 (`\ref{Th:10}` (ii)):
  `sum_Icc_neg_one_pow_three_pentagonal_mul_q2Int_combinatorial`,
  `finsum_neg_one_pow_three_pentagonal_mul_q2Int_combinatorial`,
  `tsum_neg_one_pow_three_pentagonal_mul_q2Int_combinatorial`.
- Lines 849–856 (Step 1): `CalA`, `calEA`, `mem_calEA`, `calAFranklinInv`,
  `sum_Icc_three_pentagonal_mul_q2Int_eq_sum_calA`.
- Lines 857–858 (Step 2): `calAMergeInv`, `CalB`, `calAFixedEquivCalB`, `sum_calA_eq_sum_calB`,
  `calAMergeInv_erratum_witness`.
- Lines 859–863 (Step 3): `CalC`, `calBEquivCalC`, `sum_calB_eq_sum_calC`.
- Lines 864–866 (Step 4): `zetaInv`, `sum_calC_eq_octagonal_ite`.

## Formalization notes

- **Line 857 (Section 7.3, second case of the involution on $\mathcal{A}(n)$)**: The source prints
  $\ell(\lambda^{3\mid}) \not\equiv \ell(\mu) \pmod{2}$ in the second case as well as the first,
  whereas the second case (moving the largest part at the first differing index between
  $\lambda^{3\mid}$ and $\mu$) applies when $\ell(\lambda^{3\mid}) \equiv \ell(\mu) \pmod{2}$ and
  $\lambda^{3\mid} \neq \mu$ so that the two cases cover all pairs with $\lambda^{3\mid} \neq \mu$
  and preserve the parity relation within each case (`calAMergeInv`, witnessed by
  `calAMergeInv_erratum_witness` at $n = 9$, $\lambda = (6)$, $\mu = (3)$).
-/

public section

open scoped Finset

namespace Papers.arxiv_2302_01253

/-! ### Common Private Helpers -/

private def copyPart {m₁ m₂ : ℕ} (p : m₁.Partition) (h : m₁ = m₂) : m₂.Partition :=
  ⟨p.parts, p.parts_pos, p.parts_sum.trans h⟩

@[simp] private lemma copyPart_parts {m₁ m₂ : ℕ} (p : m₁.Partition) (h : m₁ = m₂) :
    (copyPart p h).parts = p.parts := rfl

private lemma sum_eq_zero_of_involution {α : Type*} {S : Finset α} {sgn : α → ℤ} (ι : α → α)
    (hmem : ∀ x ∈ S, ι x ∈ S) (hinv : ∀ x ∈ S, ι (ι x) = x)
    (hrev : ∀ x ∈ S, sgn (ι x) = -sgn x) : ∑ x ∈ S, sgn x = 0 := by
  have h1 : ∑ x ∈ S, sgn (ι x) = ∑ x ∈ S, sgn x :=
    Finset.sum_bij (fun x _ ↦ ι x) hmem
      (fun x hx y hy hxy ↦ by have := congrArg ι hxy; rwa [hinv x hx, hinv y hy] at this)
      (fun y hy ↦ ⟨ι y, hmem y hy, hinv y hy⟩) (fun _ _ ↦ rfl)
  have h2 : ∑ x ∈ S, sgn (ι x) = -∑ x ∈ S, sgn x := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl hrev
  linarith

private lemma isQ2Part_of_dvd_three {m : ℕ} (h : 3 ∣ m) : IsQ2Part m := by
  rw [isQ2Part_def]; rw [Nat.dvd_iff_mod_eq_zero] at h; omega

private lemma neg_one_pow_eq_neg_of_mod_two_ne {a b : ℕ} (h : a % 2 ≠ b % 2) :
    (-1 : ℤ) ^ a = -((-1 : ℤ) ^ b) := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · exfalso; rw [Nat.even_iff] at ha hb; omega
  · rw [ha.neg_one_pow, hb.neg_one_pow, neg_neg]
  · rw [ha.neg_one_pow, hb.neg_one_pow]
  · exfalso; rw [Nat.odd_iff] at ha hb; omega

private lemma map_div_mul (k : ℕ) (hk : 0 < k) (s : Multiset ℕ) :
    (s.map (k * ·)).map (· / k) = s := by
  rw [Multiset.map_map]
  exact (Multiset.map_congr rfl fun a _ ↦ Nat.mul_div_right a hk).trans (Multiset.map_id' s)

private lemma map_mul_div (k : ℕ) {s : Multiset ℕ} (hs : ∀ a ∈ s, k ∣ a) :
    (s.map (· / k)).map (k * ·) = s := by
  rw [Multiset.map_map]
  exact (Multiset.map_congr rfl fun a ha ↦ Nat.mul_div_cancel' (hs a ha)).trans
    (Multiset.map_id' s)

private lemma nat_lt_three_pentagonal_of_lt_abs {n : ℕ} {k : ℤ} (hk : (n : ℤ) < |k|) :
    n < 3 * pentagonal k := by
  have h := two_mul_natCast_pentagonal k
  have hlt : n < pentagonal k := by
    rcases le_or_gt 0 k with h0 | h0 <;>
      [rw [abs_of_nonneg h0] at hk; rw [abs_of_neg h0] at hk] <;> nlinarith
  omega

/-! ### 1. Step 1: Families $\mathcal{A}(n)$, $\mathcal{EA}(n)$, and Franklin's Involution -/

/-- Carrier for $\mathcal{A}(n)$: pairs $(\lambda, \mu)$ with $\lambda \in \mathcal{Q}_2$,
$\mu = 3\eta$ ($\eta \in \mathcal{Q}$), and $|\lambda| + |\mu| = n$. -/
structure CalA (n : ℕ) where
  /-- Sum of parts $|\lambda|$ of the first partition $\lambda$. -/
  lamSize : ℕ
  /-- Bound $|\lambda| \le n$ so $|\mu| = n - |\lambda|$. -/
  lam_size_le : lamSize ≤ n
  /-- First partition $\lambda$ of $|\lambda|$. -/
  lam : lamSize.Partition
  /-- Condition $\lambda \in \mathcal{Q}_2(|\lambda|)$. -/
  lam_mem : lam ∈ q2Partitions lamSize
  /-- Second partition $\mu$ of $n - |\lambda|$. -/
  mu : (n - lamSize).Partition
  /-- Distinctness condition on the parts of $\mu$. -/
  mu_nodup : mu.parts.Nodup
  /-- Divisibility condition: every part of $\mu$ is divisible by $3$. -/
  mu_dvd : ∀ a ∈ mu.parts, 3 ∣ a

private lemma calA_ext {n : ℕ} {x y : CalA n}
    (hlam : x.lam.parts = y.lam.parts) (hmu : x.mu.parts = y.mu.parts) : x = y := by
  rcases x with ⟨sx, _, lx, _, ux, _, _⟩; rcases y with ⟨sy, _, ly, _, uy, _, _⟩
  dsimp at hlam hmu
  have hs : sx = sy := by rw [← lx.parts_sum, ← ly.parts_sum, hlam]
  subst hs; obtain rfl := Nat.Partition.ext hlam; obtain rfl := Nat.Partition.ext hmu; rfl

/-- Decidable equality on `CalA n`. -/
instance instDecidableEqCalA (n : ℕ) : DecidableEq (CalA n) := fun x y ↦
  decidable_of_iff (x.lam.parts = y.lam.parts ∧ x.mu.parts = y.mu.parts)
    ⟨fun ⟨hl, hu⟩ ↦ by
      rcases x with ⟨sx, _, lx, _, ux, _, _⟩; rcases y with ⟨sy, _, ly, _, uy, _, _⟩
      dsimp at hl hu
      have hs : sx = sy := by rw [← lx.parts_sum, ← ly.parts_sum, hl]
      subst hs; obtain rfl := Nat.Partition.ext hl; obtain rfl := Nat.Partition.ext hu; rfl,
     fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- `Fintype` instance on `CalA n`. -/
instance instFintypeCalA (n : ℕ) : Fintype (CalA n) :=
  Fintype.ofEquiv
    ((m : Fin (n + 1)) × {p : m.1.Partition // p ∈ q2Partitions m.1} ×
      {q : (n - m.1).Partition // q.parts.Nodup ∧ ∀ a ∈ q.parts, 3 ∣ a})
    { toFun := fun x ↦ ⟨x.1.1, Nat.le_of_lt_succ x.1.2, x.2.1.1, x.2.1.2,
        x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
      invFun := fun x ↦ ⟨⟨x.lamSize, Nat.lt_succ_of_le x.lam_size_le⟩,
        ⟨x.lam, x.lam_mem⟩, ⟨x.mu, x.mu_nodup, x.mu_dvd⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma three_mul_div_three_of_calA {n : ℕ} (x : CalA n) :
    3 * ((n - x.lamSize) / 3) = n - x.lamSize := by
  have h := mul_multiset_sum_map_div x.mu.parts x.mu_dvd
  rw [x.mu.parts_sum] at h; exact Nat.mul_div_cancel' ⟨_, h.symm⟩

/-- The exceptional subset $\mathcal{EA}(n) \subseteq \mathcal{A}(n)$ where $\mu_{/3}$ is a
pentagonal partition. -/
def calEA (n : ℕ) : Finset (CalA n) :=
  Finset.univ.filter fun x ↦
    divPartition 3 (Nat.succ_pos 2) x.mu x.mu_dvd ∈ pentagonalPartitions ((n - x.lamSize) / 3)

/-- Definitional unfolding of `calEA`. -/
theorem calEA_def (n : ℕ) :
    calEA n =
      Finset.univ.filter fun x ↦
        divPartition 3 (Nat.succ_pos 2) x.mu x.mu_dvd ∈
          pentagonalPartitions ((n - x.lamSize) / 3) := by
  rfl

/-- Membership characterization for `calEA n`. -/
@[simp] theorem mem_calEA {n : ℕ} {x : CalA n} :
    x ∈ calEA n ↔
      divPartition 3 (Nat.succ_pos 2) x.mu x.mu_dvd ∈
        pentagonalPartitions ((n - x.lamSize) / 3) := by
  simp [calEA_def]

/-- Involution $(\lambda, \mu) \mapsto (\lambda, 3 \varphi_F(\mu_{/3}))$ on $\mathcal{A}(n)$,
fixing $\mathcal{EA}(n)$ and reversing the length parity of $\mu$ on $\mathcal{A}(n) \setminus
\mathcal{EA}(n)$. -/
def calAFranklinInv (n : ℕ) (x : CalA n) : CalA n :=
  let eta := divPartition 3 (Nat.succ_pos 2) x.mu x.mu_dvd
  let eta' := franklinInvolution ((n - x.lamSize) / 3) eta
  let mu' := copyPart (scalePartition 3 (Nat.succ_pos 2) eta') (three_mul_div_three_of_calA x)
  ⟨x.lamSize, x.lam_size_le, x.lam, x.lam_mem, mu',
    (nodup_scalePartition_parts 3 (Nat.succ_pos 2) eta').mpr (by
      have hdist : eta ∈ Nat.Partition.distincts ((n - x.lamSize) / 3) :=
        mem_distincts_iff.mpr ((nodup_divPartition_parts 3 (Nat.succ_pos 2) x.mu x.mu_dvd).mpr
          x.mu_nodup)
      exact mem_distincts_iff.mp (franklinInvolution_mem_distincts hdist)),
    fun _ ha ↦ dvd_of_mem_scalePartition_parts (Nat.succ_pos 2) ha⟩

private lemma calAFranklinInv_mu_parts {n : ℕ} (x : CalA n) :
    (calAFranklinInv n x).mu.parts =
      (scalePartition 3 (Nat.succ_pos 2)
        (franklinInvolution ((n - x.lamSize) / 3)
          (divPartition 3 (Nat.succ_pos 2) x.mu x.mu_dvd))).parts := rfl

private lemma div_calAFranklinInv_parts {n : ℕ} (x : CalA n) :
    (divPartition 3 (Nat.succ_pos 2) (calAFranklinInv n x).mu
        (calAFranklinInv n x).mu_dvd).parts =
      (franklinInvolution ((n - x.lamSize) / 3)
        (divPartition 3 (Nat.succ_pos 2) x.mu x.mu_dvd)).parts := by
  rw [divPartition_parts, calAFranklinInv_mu_parts, scalePartition_parts,
    map_div_mul 3 (Nat.succ_pos 2)]

private lemma franklinInvolution_parts_congr {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (p₁ : m₁.Partition) (p₂ : m₂.Partition) (hp : p₁.parts = p₂.parts) :
    (franklinInvolution m₁ p₁).parts = (franklinInvolution m₂ p₂).parts := by
  subst hm; rw [Nat.Partition.ext hp]

private lemma mem_pentagonalPartitions_congr {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (p₁ : m₁.Partition) (p₂ : m₂.Partition) (hp : p₁.parts = p₂.parts) :
    p₁ ∈ pentagonalPartitions m₁ ↔ p₂ ∈ pentagonalPartitions m₂ := by
  subst hm; rw [Nat.Partition.ext hp]

private lemma calAFranklinInv_involutive (n : ℕ) (x : CalA n) :
    calAFranklinInv n (calAFranklinInv n x) = x := by
  apply calA_ext
  · rfl
  · have hparts : (calAFranklinInv n (calAFranklinInv n x)).mu.parts =
        (scalePartition 3 (Nat.succ_pos 2)
          (franklinInvolution ((n - (calAFranklinInv n x).lamSize) / 3)
            (divPartition 3 (Nat.succ_pos 2) (calAFranklinInv n x).mu
              (calAFranklinInv n x).mu_dvd))).parts := rfl
    have hsz : (n - (calAFranklinInv n x).lamSize) / 3 = (n - x.lamSize) / 3 := rfl
    have hinv : (franklinInvolution ((n - (calAFranklinInv n x).lamSize) / 3)
          (divPartition 3 (Nat.succ_pos 2) (calAFranklinInv n x).mu
            (calAFranklinInv n x).mu_dvd)).parts =
        (divPartition 3 (Nat.succ_pos 2) x.mu x.mu_dvd).parts := by
      rw [franklinInvolution_parts_congr hsz _ _ (div_calAFranklinInv_parts x),
        involutive_franklinInvolution]
    rw [hparts, scalePartition_parts, hinv, divPartition_parts, map_mul_div 3 x.mu_dvd]

private lemma calAFranklinInv_mem_calEA_iff {n : ℕ} (x : CalA n) :
    calAFranklinInv n x ∈ calEA n ↔ x ∈ calEA n := by
  have hsz : (n - (calAFranklinInv n x).lamSize) / 3 = (n - x.lamSize) / 3 := rfl
  rw [mem_calEA, mem_calEA,
    mem_pentagonalPartitions_congr hsz _ _ (div_calAFranklinInv_parts x)]
  have hdist : divPartition 3 (Nat.succ_pos 2) x.mu x.mu_dvd ∈
      Nat.Partition.distincts ((n - x.lamSize) / 3) :=
    mem_distincts_iff.mpr ((nodup_divPartition_parts 3 (Nat.succ_pos 2) x.mu x.mu_dvd).mpr
      x.mu_nodup)
  have hdist' := franklinInvolution_mem_distincts hdist
  rw [← franklinInvolution_eq_self_iff_mem_pentagonalPartitions hdist',
    ← franklinInvolution_eq_self_iff_mem_pentagonalPartitions hdist,
    involutive_franklinInvolution]
  exact eq_comm

private lemma div_eq_of_pentEquiv_eq {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (p₁ : m₁.Partition) (hp₁ : p₁ ∈ pentagonalPartitions m₁)
    (p₂ : m₂.Partition) (hp₂ : p₂ ∈ pentagonalPartitions m₂)
    (hj : (pentagonalPartitionEquiv m₁ ⟨p₁, hp₁⟩).1 =
      (pentagonalPartitionEquiv m₂ ⟨p₂, hp₂⟩).1) : p₁.parts = p₂.parts := by
  subst hm
  exact congrArg (fun u : {p // p ∈ pentagonalPartitions m₁} ↦ u.1.parts)
    ((pentagonalPartitionEquiv m₁).injective (Subtype.ext hj))

private lemma sigma_q2_parts_eq {n : ℕ} {j₁ j₂ : ℤ}
    {p₁ : (n - 3 * pentagonal j₁).Partition} {p₂ : (n - 3 * pentagonal j₂).Partition}
    (h : (⟨j₁, p₁⟩ : Σ j : ℤ, (n - 3 * pentagonal j).Partition) = ⟨j₂, p₂⟩) :
    j₁ = j₂ ∧ p₁.parts = p₂.parts := by
  cases h; exact ⟨rfl, rfl⟩

/-- Step 1 of Section 7.3: Franklin's involution cancels $\mathcal{A}(n) \setminus
\mathcal{EA}(n)$, identifying the alternating sum with $\sum_{x \in \mathcal{A}(n)}
(-1)^{\ell(\mu)}$. -/
theorem sum_Icc_three_pentagonal_mul_q2Int_eq_sum_calA (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, j.negOnePow * (q2Int ((n : ℤ) - 3 * (pentagonal j : ℤ)) : ℤ) =
      ∑ x : CalA n, (-1 : ℤ) ^ x.mu.parts.card := by
  rw [← Finset.sum_sdiff (Finset.subset_univ (calEA n))]
  have hcancel : ∑ x ∈ Finset.univ \ calEA n, (-1 : ℤ) ^ x.mu.parts.card = 0 := by
    refine sum_eq_zero_of_involution (calAFranklinInv n) ?_
      (fun x _ ↦ calAFranklinInv_involutive n x) ?_
    · intro x hx; rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_univ _, fun h ↦ hx.2 ((calAFranklinInv_mem_calEA_iff x).mp h)⟩
    · intro x hx
      have hnp : x ∉ calEA n := (Finset.mem_sdiff.mp hx).2
      have hdist : divPartition 3 (Nat.succ_pos 2) x.mu x.mu_dvd ∈
          Nat.Partition.distincts ((n - x.lamSize) / 3) :=
        mem_distincts_iff.mpr ((nodup_divPartition_parts 3 (Nat.succ_pos 2) x.mu x.mu_dvd).mpr
          x.mu_nodup)
      have h1 : (calAFranklinInv n x).mu.parts.card =
          (franklinInvolution ((n - x.lamSize) / 3)
            (divPartition 3 (Nat.succ_pos 2) x.mu x.mu_dvd)).parts.card := by
        rw [← div_calAFranklinInv_parts x]; simp
      have h2 : x.mu.parts.card =
          (divPartition 3 (Nat.succ_pos 2) x.mu x.mu_dvd).parts.card := by simp
      rw [h1, h2]
      exact neg_one_pow_card_parts_franklinInvolution hdist (fun h ↦ hnp (mem_calEA.mpr h))
  rw [hcancel, zero_add]
  let S := (Finset.Icc (-(n : ℤ)) n).filter (fun j ↦ 3 * pentagonal j ≤ n)
  let T : Finset (Σ j : ℤ, (n - 3 * pentagonal j).Partition) :=
    S.sigma fun j ↦ q2Partitions (n - 3 * pentagonal j)
  let idx := fun (x : CalA n) (hx : x ∈ calEA n) ↦
    (pentagonalPartitionEquiv ((n - x.lamSize) / 3)
      ⟨divPartition 3 (Nat.succ_pos 2) x.mu x.mu_dvd, mem_calEA.mp hx⟩).1
  have hmul_eq : ∀ x hx, 3 * pentagonal (idx x hx) = n - x.lamSize := fun x hx ↦ by
    rw [(pentagonalPartitionEquiv ((n - x.lamSize) / 3) _).2]
    exact three_mul_div_three_of_calA x
  have hbij : ∑ x ∈ calEA n, (-1 : ℤ) ^ x.mu.parts.card = ∑ p ∈ T, (p.1.negOnePow : ℤ) := by
    refine Finset.sum_bij
      (fun x hx ↦ ⟨idx x hx,
        copyPart x.lam (by have := hmul_eq x hx; have := x.lam_size_le; omega)⟩)
      ?_ ?_ ?_ ?_
    · intro x hx
      have hmul := hmul_eq x hx; have hle := x.lam_size_le
      have hS : idx x hx ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr (neg_le_and_le_of_pentagonal_le (by omega)), by omega⟩
      refine Finset.mem_sigma.mpr ⟨hS, ?_⟩
      dsimp only
      have hq : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (p : m₁.Partition),
          p ∈ q2Partitions m₁ → copyPart p hm ∈ q2Partitions m₂ := by
        intro m₁ m₂ hm p h; subst hm; exact h
      exact hq (by omega) x.lam x.lam_mem
    · intro x₁ hx₁ x₂ hx₂ heq
      obtain ⟨hj, hlam⟩ := sigma_q2_parts_eq heq
      rw [copyPart_parts, copyPart_parts] at hlam
      have hsz : x₁.lamSize = x₂.lamSize := by
        rw [← x₁.lam.parts_sum, ← x₂.lam.parts_sum, hlam]
      have hdiv := div_eq_of_pentEquiv_eq (by rw [hsz]) _ (mem_calEA.mp hx₁) _ (mem_calEA.mp hx₂) hj
      rw [divPartition_parts, divPartition_parts] at hdiv
      have hmu : x₁.mu.parts = x₂.mu.parts := by
        have := congrArg (Multiset.map (3 * ·)) hdiv
        rwa [map_mul_div 3 x₁.mu_dvd, map_mul_div 3 x₂.mu_dvd] at this
      exact calA_ext hlam hmu
    · rintro ⟨j, lam⟩ hp
      obtain ⟨hjS, hlam⟩ := Finset.mem_sigma.mp hp
      have hle : 3 * pentagonal j ≤ n := (Finset.mem_filter.mp hjS).2
      let lamSize := n - 3 * pentagonal j
      let eta := (pentagonalPartitionEquiv (pentagonal j)).symm ⟨j, rfl⟩
      let mu := copyPart (scalePartition 3 (Nat.succ_pos 2) eta.1)
        (by omega : 3 * pentagonal j = n - lamSize)
      have hmu_nodup : mu.parts.Nodup :=
        (nodup_scalePartition_parts 3 (Nat.succ_pos 2) eta.1).mpr
          (mem_pentagonalPartitions.mp eta.2).1
      have hmu_dvd : ∀ a ∈ mu.parts, 3 ∣ a :=
        fun _ ha ↦ dvd_of_mem_scalePartition_parts (Nat.succ_pos 2) ha
      let x : CalA n := ⟨lamSize, Nat.sub_le n _, lam, hlam, mu, hmu_nodup, hmu_dvd⟩
      have hdiv : (divPartition 3 (Nat.succ_pos 2) mu hmu_dvd).parts = eta.1.parts := by
        rw [divPartition_parts, copyPart_parts, scalePartition_parts,
          map_div_mul 3 (Nat.succ_pos 2)]
      have hdiv3 : (n - x.lamSize) / 3 = pentagonal j := by dsimp only [x, lamSize]; omega
      have hmem_ea : x ∈ calEA n := by
        rw [mem_calEA]
        have hm : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (p₁ : m₁.Partition) (p₂ : m₂.Partition),
            p₁.parts = p₂.parts → p₂ ∈ pentagonalPartitions m₂ → p₁ ∈ pentagonalPartitions m₁ :=
          fun _ _ hm p₁ p₂ hp h2 ↦ by subst hm; rwa [Nat.Partition.ext hp]
        exact hm _ _ hdiv3 _ eta.1 hdiv eta.2
      refine ⟨x, hmem_ea, ?_⟩
      have hj_eq : idx x hmem_ea = j := by
        have hpe := (pentagonalPartitionEquiv ((n - x.lamSize) / 3)
          ⟨divPartition 3 (Nat.succ_pos 2) mu hmu_dvd, mem_calEA.mp hmem_ea⟩).2
        exact pentagonal_injective (hpe.trans hdiv3)
      refine Sigma.ext hj_eq ?_
      have hrec : ∀ {j₁ j₂ : ℤ} (_ : j₁ = j₂) (p : (n - 3 * pentagonal j₁).Partition)
          (q : (n - 3 * pentagonal j₂).Partition), p.parts = q.parts → HEq p q := by
        rintro j₁ j₂ rfl p q hp; exact heq_of_eq (Nat.Partition.ext hp)
      exact hrec hj_eq _ lam rfl
    · intro x hx; dsimp only
      have hc : x.mu.parts.card =
          (divPartition 3 (Nat.succ_pos 2) x.mu x.mu_dvd).parts.card := by simp
      rw [hc]
      exact neg_one_pow_card_parts_pentagonalPartitionEquiv ((n - x.lamSize) / 3)
        ⟨_, mem_calEA.mp hx⟩
  rw [hbij, Finset.sum_sigma]
  have hsumS : ∑ j ∈ S, ∑ _ ∈ q2Partitions (n - 3 * pentagonal j), (j.negOnePow : ℤ) =
      ∑ j ∈ S, j.negOnePow * (q2 (n - 3 * pentagonal j) : ℤ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_const, ← q2_def, nsmul_eq_mul, mul_comm]
  rw [hsumS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hle
  · have hsub : (n : ℤ) - 3 * (pentagonal j : ℤ) = ((n - 3 * pentagonal j : ℕ) : ℤ) := by omega
    rw [hsub, q2Int_natCast]
  · rw [q2Int_of_neg (by omega), Nat.cast_zero, mul_zero]

/-! ### 2. Step 2: Merging Involution on $\mathcal{A}(n)$ and Reduction to $\mathcal{B}(n)$ -/

private def calALamThree {n : ℕ} (x : CalA n) : Finset ℕ := (x.lam.parts.filter (3 ∣ ·)).toFinset
private def calALamNonThree {n : ℕ} (x : CalA n) : Finset ℕ :=
  (x.lam.parts.filter (fun a ↦ ¬ 3 ∣ a)).toFinset
private def calAMuSet {n : ℕ} (x : CalA n) : Finset ℕ := x.mu.parts.toFinset

private lemma calALamThree_val {n : ℕ} (x : CalA n) :
    (calALamThree x).val = x.lam.parts.filter (3 ∣ ·) := by
  rw [calALamThree, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (Multiset.Nodup.filter _ (mem_q2Partitions.mp x.lam_mem).1)]

private lemma calALamNonThree_val {n : ℕ} (x : CalA n) :
    (calALamNonThree x).val = x.lam.parts.filter (fun a ↦ ¬ 3 ∣ a) := by
  rw [calALamNonThree, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (Multiset.Nodup.filter _ (mem_q2Partitions.mp x.lam_mem).1)]

private lemma calAMuSet_val {n : ℕ} (x : CalA n) : (calAMuSet x).val = x.mu.parts := by
  rw [calAMuSet, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr x.mu_nodup]

private def symmDiffMove (S T : Finset ℕ) : Finset ℕ × Finset ℕ :=
  if h : S = T then (S, T)
  else
    let m := (symmDiff S T).max' (Finset.symmDiff_nonempty.mpr h)
    if m ∈ S then (S.erase m, insert m T) else (insert m S, T.erase m)

private lemma symmDiff_erase_insert {S T : Finset ℕ} {m : ℕ} (hmS : m ∈ S) (hmT : m ∉ T) :
    symmDiff (S.erase m) (insert m T) = symmDiff S T := by
  ext a; simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_insert]
  by_cases ha : a = m
  · subst ha; simp [hmS, hmT]
  · simp [ha]

private lemma symmDiffMove_of_mem {S T : Finset ℕ} (h : S ≠ T)
    (hmS : (symmDiff S T).max' (Finset.symmDiff_nonempty.mpr h) ∈ S) :
    symmDiffMove S T =
      (S.erase ((symmDiff S T).max' (Finset.symmDiff_nonempty.mpr h)),
       insert ((symmDiff S T).max' (Finset.symmDiff_nonempty.mpr h)) T) := by
  dsimp only [symmDiffMove]; rw [dite_eq_right h, ite_eq_left_iff.mpr fun hc ↦ absurd hmS hc]

private lemma symmDiffMove_of_notMem {S T : Finset ℕ} (h : S ≠ T)
    (hmS : (symmDiff S T).max' (Finset.symmDiff_nonempty.mpr h) ∉ S) :
    symmDiffMove S T =
      (insert ((symmDiff S T).max' (Finset.symmDiff_nonempty.mpr h)) S,
       T.erase ((symmDiff S T).max' (Finset.symmDiff_nonempty.mpr h))) := by
  dsimp only [symmDiffMove]; rw [dite_eq_right h, ite_eq_right_iff.mpr fun hc ↦ absurd hc hmS]

private lemma symmDiff_symmDiffMove {S T : Finset ℕ} (h : S ≠ T) :
    symmDiff (symmDiffMove S T).1 (symmDiffMove S T).2 = symmDiff S T := by
  have hm := Finset.max'_mem _ (Finset.symmDiff_nonempty.mpr h)
  by_cases hmS : (symmDiff S T).max' (Finset.symmDiff_nonempty.mpr h) ∈ S
  · have hmT := ((Finset.mem_symmDiff.mp hm).resolve_right (fun hk ↦ hk.2 hmS)).2
    rw [symmDiffMove_of_mem h hmS, symmDiff_erase_insert hmS hmT]
  · have hmT := ((Finset.mem_symmDiff.mp hm).resolve_left (fun hk ↦ hmS hk.1)).1
    rw [symmDiffMove_of_notMem h hmS, symmDiff_comm, symmDiff_erase_insert hmT hmS, symmDiff_comm]

private lemma symmDiffMove_ne {S T : Finset ℕ} (h : S ≠ T) :
    (symmDiffMove S T).1 ≠ (symmDiffMove S T).2 := by
  intro heq; have hsd := symmDiff_symmDiffMove h; rw [heq, symmDiff_self] at hsd
  exact (Finset.symmDiff_nonempty.mpr h).ne_empty hsd.symm

private lemma symmDiffMove_involutive (S T : Finset ℕ) :
    symmDiffMove (symmDiffMove S T).1 (symmDiffMove S T).2 = (S, T) := by
  by_cases h : S = T
  · subst h; dsimp only [symmDiffMove]; rw [dite_eq_left rfl, dite_eq_left rfl]
  · have h' := symmDiffMove_ne h
    have hm := Finset.max'_mem _ (Finset.symmDiff_nonempty.mpr h)
    have hmax : (symmDiff (symmDiffMove S T).1 (symmDiffMove S T).2).max'
        (Finset.symmDiff_nonempty.mpr h') =
        (symmDiff S T).max' (Finset.symmDiff_nonempty.mpr h) := by
      congr 1; exact symmDiff_symmDiffMove h
    by_cases hmS : (symmDiff S T).max' (Finset.symmDiff_nonempty.mpr h) ∈ S
    · have hmT := ((Finset.mem_symmDiff.mp hm).resolve_right (fun hk ↦ hk.2 hmS)).2
      have hnot : (symmDiff (symmDiffMove S T).1 (symmDiffMove S T).2).max'
          (Finset.symmDiff_nonempty.mpr h') ∉ (symmDiffMove S T).1 := by
        rw [hmax, symmDiffMove_of_mem h hmS]; exact Finset.notMem_erase _ _
      rw [symmDiffMove_of_notMem h' hnot, hmax, symmDiffMove_of_mem h hmS]
      exact Prod.ext (Finset.insert_erase hmS) (Finset.erase_insert hmT)
    · have hmT := ((Finset.mem_symmDiff.mp hm).resolve_left (fun hk ↦ hmS hk.1)).1
      have hmem : (symmDiff (symmDiffMove S T).1 (symmDiffMove S T).2).max'
          (Finset.symmDiff_nonempty.mpr h') ∈ (symmDiffMove S T).1 := by
        rw [hmax, symmDiffMove_of_notMem h hmS]; exact Finset.mem_insert_self _ _
      rw [symmDiffMove_of_mem h' hmem, hmax, symmDiffMove_of_notMem h hmS]
      exact Prod.ext (Finset.erase_insert hmS) (Finset.insert_erase hmT)

private lemma finset_move_props {A B : Finset ℕ} {m : ℕ} (hmA : m ∈ A) (hmB : m ∉ B) :
    (A.erase m).val.sum + (insert m B).val.sum = A.val.sum + B.val.sum ∧
      (#(A.erase m) % 2 = #(insert m B) % 2 ↔ #A % 2 = #B % 2) ∧
      (-1 : ℤ) ^ #(insert m B) = -((-1 : ℤ) ^ #B) := by
  have h1 := congrArg Multiset.sum (Multiset.cons_erase hmA)
  have h2 : (insert m B).val = m ::ₘ B.val := by
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem hmB]
  have hsum : (A.erase m).val.sum + (insert m B).val.sum = A.val.sum + B.val.sum := by
    rw [Finset.erase_val, h2, Multiset.sum_cons]; rw [Multiset.sum_cons] at h1; omega
  have hpos : 0 < #A := Finset.card_pos.mpr ⟨m, hmA⟩
  have hc1 := Finset.card_erase_of_mem hmA
  have hc2 := Finset.card_insert_of_notMem hmB
  refine ⟨hsum, by rw [hc1, hc2]; omega, ?_⟩
  rw [hc2, pow_succ]; ring

private lemma symmDiffMove_props {S T : Finset ℕ} (h : S ≠ T) :
    (∀ a ∈ (symmDiffMove S T).1, a ∈ S ∨ a ∈ T) ∧
      (∀ a ∈ (symmDiffMove S T).2, a ∈ S ∨ a ∈ T) ∧
      (symmDiffMove S T).1.val.sum + (symmDiffMove S T).2.val.sum = S.val.sum + T.val.sum ∧
      (#(symmDiffMove S T).1 % 2 = #(symmDiffMove S T).2 % 2 ↔ #S % 2 = #T % 2) ∧
      (-1 : ℤ) ^ #(symmDiffMove S T).2 = -((-1 : ℤ) ^ #T) := by
  have hm := Finset.max'_mem _ (Finset.symmDiff_nonempty.mpr h)
  by_cases hmS : (symmDiff S T).max' (Finset.symmDiff_nonempty.mpr h) ∈ S
  · have hmT := ((Finset.mem_symmDiff.mp hm).resolve_right (fun hk ↦ hk.2 hmS)).2
    have hp := finset_move_props hmS hmT
    rw [symmDiffMove_of_mem h hmS]
    exact ⟨fun a ha ↦ Or.inl (Finset.mem_of_mem_erase ha),
      fun a ha ↦ (Finset.mem_insert.mp ha).elim (fun e ↦ Or.inl (e ▸ hmS)) Or.inr, hp⟩
  · have hmT := ((Finset.mem_symmDiff.mp hm).resolve_left (fun hk ↦ hmS hk.1)).1
    have hp := finset_move_props hmT hmS
    rw [symmDiffMove_of_notMem h hmS]
    refine ⟨fun a ha ↦ (Finset.mem_insert.mp ha).elim (fun e ↦ Or.inr (e ▸ hmT)) Or.inl,
      fun a ha ↦ Or.inr (Finset.mem_of_mem_erase ha),
      by dsimp only; omega, by dsimp only; rw [eq_comm, hp.2.1, eq_comm], ?_⟩
    have hc : (-1 : ℤ) ^ #T = -((-1 : ℤ) ^ #(T.erase ((symmDiff S T).max'
        (Finset.symmDiff_nonempty.mpr h)))) := by
      let m := (symmDiff S T).max' (Finset.symmDiff_nonempty.mpr h)
      have h' : (-1 : ℤ) ^ #(insert m (T.erase m)) = -((-1 : ℤ) ^ #(T.erase m)) := by
        rw [Finset.card_insert_of_notMem (Finset.notMem_erase m T), pow_succ]; ring
      rwa [Finset.insert_erase hmT] at h'
    rw [hc, neg_neg]

private lemma calA_sets_mem {n : ℕ} {x : CalA n} {a : ℕ}
    (ha : a ∈ calALamThree x ∨ a ∈ calAMuSet x) : 0 < a ∧ 3 ∣ a := by
  rcases ha with h | h
  · rw [Finset.mem_def, calALamThree_val, Multiset.mem_filter] at h
    exact ⟨x.lam.parts_pos h.1, h.2⟩
  · rw [Finset.mem_def, calAMuSet_val] at h
    exact ⟨x.mu.parts_pos h, x.mu_dvd a h⟩

private lemma calA_sets_sum {n : ℕ} (x : CalA n) :
    (calALamThree x).val.sum + (calALamNonThree x).val.sum + (calAMuSet x).val.sum = n := by
  rw [calALamThree_val, calALamNonThree_val, calAMuSet_val, ← Multiset.sum_add,
    Multiset.filter_add_not, x.lam.parts_sum, x.mu.parts_sum]
  have := x.lam_size_le; omega

private def mkCalAMove {n : ℕ} (x : CalA n) (L3' M' : Finset ℕ)
    (hsub : ∀ a, a ∈ L3' ∨ a ∈ M' → a ∈ calALamThree x ∨ a ∈ calAMuSet x)
    (hsum : L3'.val.sum + M'.val.sum = (calALamThree x).val.sum + (calAMuSet x).val.sum) :
    CalA n :=
  let Lnd3 := calALamNonThree x
  let lamParts := L3'.val + Lnd3.val
  have htot : lamParts.sum + M'.val.sum = n := by
    rw [Multiset.sum_add]; linarith [calA_sets_sum x]
  have hLnd3 : ∀ a ∈ Lnd3.val, 0 < a ∧ IsQ2Part a ∧ ¬ 3 ∣ a := fun a ha ↦ by
    have ha' : a ∈ x.lam.parts.filter (fun b ↦ ¬ 3 ∣ b) := by
      simpa [← calALamNonThree_val] using ha
    obtain ⟨hmem, hnd⟩ := Multiset.mem_filter.mp ha'
    exact ⟨x.lam.parts_pos hmem, (mem_q2Partitions.mp x.lam_mem).2 a hmem, hnd⟩
  have hdisj : Disjoint L3'.val Lnd3.val := Multiset.disjoint_left.mpr fun {a} ha1 ha2 ↦
    (hLnd3 a ha2).2.2 (calA_sets_mem (hsub a (Or.inl (Finset.mem_def.mpr ha1)))).2
  ⟨lamParts.sum, by omega,
    ⟨lamParts, fun ha ↦ (Multiset.mem_add.mp ha).elim
      (fun h ↦ (calA_sets_mem (hsub _ (Or.inl (Finset.mem_def.mpr h)))).1)
      (fun h ↦ (hLnd3 _ h).1), rfl⟩,
    mem_q2Partitions.mpr ⟨Multiset.nodup_add.mpr ⟨L3'.nodup, Lnd3.nodup, hdisj⟩,
      fun a ha ↦ (Multiset.mem_add.mp ha).elim
        (fun h ↦ isQ2Part_of_dvd_three
          (calA_sets_mem (hsub a (Or.inl (Finset.mem_def.mpr h)))).2)
        (fun h ↦ (hLnd3 a h).2.1)⟩,
    ⟨M'.val, fun ha ↦ (calA_sets_mem (hsub _ (Or.inr (Finset.mem_def.mpr ha)))).1,
      by omega⟩,
    M'.nodup, fun a ha ↦ (calA_sets_mem (hsub a (Or.inr (Finset.mem_def.mpr ha)))).2⟩

private lemma calA_sets_mkCalAMove {n : ℕ} {x : CalA n} {L3' M' : Finset ℕ} {hsub hsum} :
    calALamThree (mkCalAMove x L3' M' hsub hsum) = L3' ∧
      calALamNonThree (mkCalAMove x L3' M' hsub hsum) = calALamNonThree x ∧
      calAMuSet (mkCalAMove x L3' M' hsub hsum) = M' := by
  have hL3' : ∀ a ∈ L3'.val, 3 ∣ a :=
    fun a ha ↦ (calA_sets_mem (hsub a (Or.inl (Finset.mem_def.mpr ha)))).2
  have hLnd3 : ∀ a ∈ (calALamNonThree x).val, ¬ 3 ∣ a := fun a ha ↦ by
    have : a ∈ x.lam.parts.filter (fun b ↦ ¬ 3 ∣ b) := by
      simpa [← calALamNonThree_val] using ha
    exact (Multiset.mem_filter.mp this).2
  refine ⟨Finset.val_injective ?_, Finset.val_injective ?_, Finset.val_injective ?_⟩
  · rw [calALamThree_val]
    change (L3'.val + (calALamNonThree x).val).filter (3 ∣ ·) = L3'.val
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hL3',
      Multiset.filter_eq_nil.mpr (fun a ha hd ↦ hLnd3 a ha hd), add_zero]
  · rw [calALamNonThree_val]
    change (L3'.val + (calALamNonThree x).val).filter (fun a ↦ ¬ 3 ∣ a) = (calALamNonThree x).val
    rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun a ha hnd ↦ hnd (hL3' a ha)),
      zero_add, Multiset.filter_eq_self.mpr hLnd3]
  · rw [calAMuSet_val]; rfl

private lemma calA_ext_sets {n : ℕ} {x y : CalA n}
    (h1 : calALamThree x = calALamThree y) (h2 : calALamNonThree x = calALamNonThree y)
    (h3 : calAMuSet x = calAMuSet y) : x = y := by
  apply calA_ext
  · rw [← Multiset.filter_add_not (3 ∣ ·) x.lam.parts,
      ← Multiset.filter_add_not (3 ∣ ·) y.lam.parts,
      ← calALamThree_val, ← calALamNonThree_val, ← calALamThree_val, ← calALamNonThree_val,
      h1, h2]
  · rw [← calAMuSet_val x, ← calAMuSet_val y, h3]

/-- Step 2 involution on $\mathcal{A}(n)$ acting on $\{x \in \mathcal{A}(n) : \lambda^{3\mid} \neq
\mu\}$: swaps $\lambda^{3\mid}$ and $\mu$ if their part-count parities differ, and otherwise
moves the largest element of $\lambda^{3\mid} \triangle \mu$ (the larger part at the first
differing index) between $\lambda^{3\mid}$ and $\mu$. -/
def calAMergeInv (n : ℕ) (x : CalA n) : CalA n :=
  let L3 := calALamThree x
  let M := calAMuSet x
  if hdiff : L3 = M then x
  else if #L3 % 2 ≠ #M % 2 then
    mkCalAMove x M L3 (fun _ h ↦ h.symm) (add_comm _ _)
  else
    let st := symmDiffMove L3 M
    have hst := symmDiffMove_props hdiff
    mkCalAMove x st.1 st.2
      (fun a ha ↦ ha.elim (hst.1 a) (hst.2.1 a)) hst.2.2.1

private lemma calAMergeInv_of_eq {n : ℕ} {x : CalA n} (h : calALamThree x = calAMuSet x) :
    calAMergeInv n x = x := by
  dsimp only [calAMergeInv]; exact dite_eq_left h

private lemma calAMergeInv_sets_swap {n : ℕ} {x : CalA n} (hdiff : calALamThree x ≠ calAMuSet x)
    (hpar : #(calALamThree x) % 2 ≠ #(calAMuSet x) % 2) :
    calALamThree (calAMergeInv n x) = calAMuSet x ∧
      calALamNonThree (calAMergeInv n x) = calALamNonThree x ∧
      calAMuSet (calAMergeInv n x) = calALamThree x := by
  dsimp only [calAMergeInv]
  rw [dite_eq_right hdiff, ite_eq_left_iff.mpr fun h ↦ absurd hpar h]
  exact calA_sets_mkCalAMove

private lemma calAMergeInv_sets_move {n : ℕ} {x : CalA n} (hdiff : calALamThree x ≠ calAMuSet x)
    (hpar : #(calALamThree x) % 2 = #(calAMuSet x) % 2) :
    calALamThree (calAMergeInv n x) = (symmDiffMove (calALamThree x) (calAMuSet x)).1 ∧
      calALamNonThree (calAMergeInv n x) = calALamNonThree x ∧
      calAMuSet (calAMergeInv n x) = (symmDiffMove (calALamThree x) (calAMuSet x)).2 := by
  dsimp only [calAMergeInv]
  rw [dite_eq_right hdiff, ite_eq_right_iff.mpr fun h ↦ absurd hpar h]
  exact calA_sets_mkCalAMove

private lemma calAMergeInv_sets_ne {n : ℕ} {x : CalA n} (hdiff : calALamThree x ≠ calAMuSet x) :
    calALamThree (calAMergeInv n x) ≠ calAMuSet (calAMergeInv n x) := by
  by_cases hpar : #(calALamThree x) % 2 ≠ #(calAMuSet x) % 2
  · obtain ⟨h1, _, h3⟩ := calAMergeInv_sets_swap hdiff hpar; rw [h1, h3]; exact hdiff.symm
  · obtain ⟨h1, _, h3⟩ := calAMergeInv_sets_move hdiff (not_not.mp hpar)
    rw [h1, h3]; exact symmDiffMove_ne hdiff

private lemma calAMergeInv_involutive (n : ℕ) (x : CalA n) :
    calAMergeInv n (calAMergeInv n x) = x := by
  by_cases hdiff : calALamThree x = calAMuSet x
  · rw [calAMergeInv_of_eq hdiff, calAMergeInv_of_eq hdiff]
  · have hdiff' := calAMergeInv_sets_ne hdiff
    by_cases hpar : #(calALamThree x) % 2 ≠ #(calAMuSet x) % 2
    · obtain ⟨h1, h2, h3⟩ := calAMergeInv_sets_swap hdiff hpar
      have hpar' : #(calALamThree (calAMergeInv n x)) % 2 ≠
          #(calAMuSet (calAMergeInv n x)) % 2 := by rw [h1, h3]; exact hpar.symm
      obtain ⟨g1, g2, g3⟩ := calAMergeInv_sets_swap hdiff' hpar'
      exact calA_ext_sets (g1.trans h3) (g2.trans h2) (g3.trans h1)
    · have hpar_eq := not_not.mp hpar
      obtain ⟨h1, h2, h3⟩ := calAMergeInv_sets_move hdiff hpar_eq
      have hpar' : #(calALamThree (calAMergeInv n x)) % 2 =
          #(calAMuSet (calAMergeInv n x)) % 2 := by
        rw [h1, h3]; exact (symmDiffMove_props hdiff).2.2.2.1.mpr hpar_eq
      obtain ⟨g1, g2, g3⟩ := calAMergeInv_sets_move hdiff' hpar'
      have hinv := symmDiffMove_involutive (calALamThree x) (calAMuSet x)
      exact calA_ext_sets (by rw [g1, h1, h3, congrArg Prod.fst hinv]) (g2.trans h2)
        (by rw [g3, h1, h3, congrArg Prod.snd hinv])

private lemma calAMergeInv_sign {n : ℕ} {x : CalA n} (hdiff : calALamThree x ≠ calAMuSet x) :
    (-1 : ℤ) ^ (calAMergeInv n x).mu.parts.card = -((-1 : ℤ) ^ x.mu.parts.card) := by
  have hc : ∀ y : CalA n, y.mu.parts.card = #(calAMuSet y) :=
    fun y ↦ by rw [← calAMuSet_val y]; rfl
  rw [hc, hc]
  by_cases hpar : #(calALamThree x) % 2 ≠ #(calAMuSet x) % 2
  · rw [(calAMergeInv_sets_swap hdiff hpar).2.2]; exact neg_one_pow_eq_neg_of_mod_two_ne hpar
  · rw [(calAMergeInv_sets_move hdiff (not_not.mp hpar)).2.2]
    exact (symmDiffMove_props hdiff).2.2.2.2

/-- Carrier for $\mathcal{B}(n)$: pairs $(\alpha, \beta)$ with $\alpha \in \mathcal{Q}_{6,1}$,
$\beta = 6\gamma$ ($\gamma \in \mathcal{Q}$), and $|\alpha| + |\beta| = n$. -/
structure CalB (n : ℕ) where
  /-- Sum of parts $|\alpha|$ of the first partition $\alpha$. -/
  alphaSize : ℕ
  /-- Bound $|\alpha| \le n$ so $|\beta| = n - |\alpha|$. -/
  alpha_size_le : alphaSize ≤ n
  /-- First partition $\alpha$ of $|\alpha|$. -/
  alpha : alphaSize.Partition
  /-- Condition $\alpha \in \mathcal{Q}_{6,1}(|\alpha|)$. -/
  alpha_mem : alpha ∈ q61Partitions alphaSize
  /-- Second partition $\beta$ of $n - |\alpha|$. -/
  beta : (n - alphaSize).Partition
  /-- Distinctness condition on the parts of $\beta$. -/
  beta_nodup : beta.parts.Nodup
  /-- Divisibility condition: every part of $\beta$ is divisible by $6$. -/
  beta_dvd : ∀ a ∈ beta.parts, 6 ∣ a

private lemma calB_ext {n : ℕ} {x y : CalB n}
    (ha : x.alpha.parts = y.alpha.parts) (hb : x.beta.parts = y.beta.parts) : x = y := by
  rcases x with ⟨sx, _, ax, _, bx, _, _⟩; rcases y with ⟨sy, _, ay, _, by_, _, _⟩
  dsimp at ha hb
  have hs : sx = sy := by rw [← ax.parts_sum, ← ay.parts_sum, ha]
  subst hs; obtain rfl := Nat.Partition.ext ha; obtain rfl := Nat.Partition.ext hb; rfl

/-- Decidable equality on `CalB n`. -/
instance instDecidableEqCalB (n : ℕ) : DecidableEq (CalB n) := fun x y ↦
  decidable_of_iff (x.alpha.parts = y.alpha.parts ∧ x.beta.parts = y.beta.parts)
    ⟨fun ⟨ha, hb⟩ ↦ by
      rcases x with ⟨sx, _, ax, _, bx, _, _⟩; rcases y with ⟨sy, _, ay, _, by_, _, _⟩
      dsimp at ha hb
      have hs : sx = sy := by rw [← ax.parts_sum, ← ay.parts_sum, ha]
      subst hs; obtain rfl := Nat.Partition.ext ha; obtain rfl := Nat.Partition.ext hb; rfl,
     fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- `Fintype` instance on `CalB n`. -/
instance instFintypeCalB (n : ℕ) : Fintype (CalB n) :=
  Fintype.ofEquiv
    ((m : Fin (n + 1)) × {p : m.1.Partition // p ∈ q61Partitions m.1} ×
      {q : (n - m.1).Partition // q.parts.Nodup ∧ ∀ a ∈ q.parts, 6 ∣ a})
    { toFun := fun x ↦ ⟨x.1.1, Nat.le_of_lt_succ x.1.2, x.2.1.1, x.2.1.2,
        x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
      invFun := fun x ↦ ⟨⟨x.alphaSize, Nat.lt_succ_of_le x.alpha_size_le⟩,
        ⟨x.alpha, x.alpha_mem⟩, ⟨x.beta, x.beta_nodup, x.beta_dvd⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def calAFixedToCalB (n : ℕ)
    (x : {x : CalA n // x.lam.parts.filter (3 ∣ ·) = x.mu.parts}) : CalB n :=
  let ap := x.1.lam.parts.filter (fun a ↦ ¬ 3 ∣ a)
  have hsum_lam : x.1.mu.parts.sum + ap.sum = x.1.lamSize := by
    calc x.1.mu.parts.sum + ap.sum
        = (x.1.lam.parts.filter (3 ∣ ·) + ap).sum := by rw [x.2, Multiset.sum_add]
      _ = x.1.lam.parts.sum := by rw [Multiset.filter_add_not]
      _ = x.1.lamSize := x.1.lam.parts_sum
  have hle : ap.sum ≤ n := by have := x.1.lam_size_le; omega
  have hb_eq : 2 * (n - x.1.lamSize) = n - ap.sum := by have := x.1.mu.parts_sum; omega
  ⟨ap.sum, hle, ⟨ap, fun ha ↦ x.1.lam.parts_pos (Multiset.mem_of_mem_filter ha), rfl⟩,
    mem_q61Partitions.mpr ⟨Multiset.Nodup.filter _ (mem_q2Partitions.mp x.1.lam_mem).1,
      fun m hm ↦ let ⟨hm', hnd⟩ := Multiset.mem_filter.mp hm
        (isQ61Part_iff m).mpr ⟨(mem_q2Partitions.mp x.1.lam_mem).2 m hm', hnd⟩⟩,
    copyPart (scalePartition 2 (Nat.succ_pos 1) x.1.mu) hb_eq,
    (nodup_scalePartition_parts 2 (Nat.succ_pos 1) x.1.mu).mpr x.1.mu_nodup,
    fun _ ha ↦ by
      obtain ⟨b, hb, rfl⟩ := (mem_scalePartition_parts (Nat.succ_pos 1)).mp ha
      exact mul_dvd_mul_left 2 (x.1.mu_dvd b hb)⟩

private def calBToCalAFixed (n : ℕ) (y : CalB n) :
    {x : CalA n // x.lam.parts.filter (3 ∣ ·) = x.mu.parts} :=
  have hdvd2 : ∀ a ∈ y.beta.parts, 2 ∣ a := fun a ha ↦ dvd_trans ⟨3, rfl⟩ (y.beta_dvd a ha)
  have h2 : 2 * ((n - y.alphaSize) / 2) = n - y.alphaSize := by
    have h := mul_multiset_sum_map_div y.beta.parts hdvd2
    rw [y.beta.parts_sum] at h; exact Nat.mul_div_cancel' ⟨_, h.symm⟩
  let mu0 := divPartition 2 (Nat.succ_pos 1) y.beta hdvd2
  let lamSize := y.alphaSize + (n - y.alphaSize) / 2
  have hle0 := y.alpha_size_le
  have hmu0_dvd3 : ∀ a ∈ mu0.parts, 3 ∣ a := fun a ha ↦ by
    obtain ⟨_, ha'⟩ := (mem_divPartition_parts (Nat.succ_pos 1) hdvd2).mp ha
    obtain ⟨q, hq⟩ := y.beta_dvd _ ha'; exact ⟨q, by omega⟩
  have ha_q61 := mem_q61Partitions.mp y.alpha_mem
  have hdisj : Disjoint y.alpha.parts mu0.parts :=
    Multiset.disjoint_left.mpr fun {a} ha hm ↦
      ((isQ61Part_iff a).mp (ha_q61.2 a ha)).2 (hmu0_dvd3 a hm)
  ⟨⟨lamSize, by omega,
    ⟨y.alpha.parts + mu0.parts,
      fun ha ↦ (Multiset.mem_add.mp ha).elim
        (fun h ↦ y.alpha.parts_pos h) (fun h ↦ mu0.parts_pos h),
      by rw [Multiset.sum_add, y.alpha.parts_sum, mu0.parts_sum]⟩,
    mem_q2Partitions.mpr ⟨Multiset.nodup_add.mpr
        ⟨ha_q61.1, (nodup_divPartition_parts 2 (Nat.succ_pos 1) y.beta hdvd2).mpr y.beta_nodup,
          hdisj⟩,
      fun a ha ↦ (Multiset.mem_add.mp ha).elim
        (fun h ↦ ((isQ61Part_iff a).mp (ha_q61.2 a h)).1)
        (fun h ↦ isQ2Part_of_dvd_three (hmu0_dvd3 a h))⟩,
    copyPart mu0 (by omega),
    (nodup_divPartition_parts 2 (Nat.succ_pos 1) y.beta hdvd2).mpr y.beta_nodup, hmu0_dvd3⟩,
    by
      change (y.alpha.parts + mu0.parts).filter (3 ∣ ·) = mu0.parts
      rw [Multiset.filter_add,
        Multiset.filter_eq_nil.mpr (fun a ha hd ↦ ((isQ61Part_iff a).mp (ha_q61.2 a ha)).2 hd),
        zero_add, Multiset.filter_eq_self.mpr hmu0_dvd3]⟩

private lemma calAFixedToCalB_alpha_parts {n : ℕ} (x) :
    (calAFixedToCalB n x).alpha.parts = x.1.lam.parts.filter (fun a ↦ ¬ 3 ∣ a) := rfl

private lemma calAFixedToCalB_beta_parts {n : ℕ} (x) :
    (calAFixedToCalB n x).beta.parts = x.1.mu.parts.map (2 * ·) := by
  dsimp only [calAFixedToCalB]; rw [copyPart_parts, scalePartition_parts]

private lemma calBToCalAFixed_lam_parts {n : ℕ} (y : CalB n) :
    (calBToCalAFixed n y).1.lam.parts = y.alpha.parts + y.beta.parts.map (· / 2) := by
  dsimp only [calBToCalAFixed]; rw [divPartition_parts]

private lemma calBToCalAFixed_mu_parts {n : ℕ} (y : CalB n) :
    (calBToCalAFixed n y).1.mu.parts = y.beta.parts.map (· / 2) := by
  dsimp only [calBToCalAFixed]; rw [copyPart_parts, divPartition_parts]

/-- Bijection from fixed points $\{x \in \mathcal{A}(n) : \lambda^{3\mid} = \mu\}$ to
$\mathcal{B}(n)$, mapping $(\lambda, \lambda^{3\mid}) \mapsto (\lambda^{3\nmid}, 2\lambda^{3\mid})$
and preserving the length of the second partition. -/
def calAFixedEquivCalB (n : ℕ) :
    {x : CalA n // x.lam.parts.filter (3 ∣ ·) = x.mu.parts} ≃ CalB n where
  toFun := calAFixedToCalB n
  invFun := calBToCalAFixed n
  left_inv x := by
    apply Subtype.ext; apply calA_ext
    · rw [calBToCalAFixed_lam_parts, calAFixedToCalB_alpha_parts, calAFixedToCalB_beta_parts,
        map_div_mul 2 (Nat.succ_pos 1), ← x.2, add_comm, Multiset.filter_add_not]
    · rw [calBToCalAFixed_mu_parts, calAFixedToCalB_beta_parts, map_div_mul 2 (Nat.succ_pos 1)]
  right_inv y := by
    apply calB_ext
    · rw [calAFixedToCalB_alpha_parts, calBToCalAFixed_lam_parts]
      have ha_nd3 : ∀ a ∈ y.alpha.parts, ¬ 3 ∣ a := fun a ha ↦
        ((isQ61Part_iff a).mp ((mem_q61Partitions.mp y.alpha_mem).2 a ha)).2
      have hb_d3 : ∀ a ∈ y.beta.parts.map (· / 2), 3 ∣ a := fun a ha ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
        obtain ⟨q, hq⟩ := y.beta_dvd b hb; exact ⟨q, by omega⟩
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr ha_nd3,
        Multiset.filter_eq_nil.mpr (fun a ha hnd ↦ hnd (hb_d3 a ha)), add_zero]
    · rw [calAFixedToCalB_beta_parts, calBToCalAFixed_mu_parts,
        map_mul_div 2 fun a ha ↦ dvd_trans ⟨3, rfl⟩ (y.beta_dvd a ha)]

/-- Step 2 of Section 7.3: the merging involution reduces $\sum_{x \in \mathcal{A}(n)}
(-1)^{\ell(\mu)}$ to $\sum_{y \in \mathcal{B}(n)} (-1)^{\ell(\beta)}$. -/
theorem sum_calA_eq_sum_calB (n : ℕ) :
    ∑ x : CalA n, (-1 : ℤ) ^ x.mu.parts.card = ∑ y : CalB n, (-1 : ℤ) ^ y.beta.parts.card := by
  let Sfix : Finset (CalA n) := Finset.univ.filter fun x ↦ x.lam.parts.filter (3 ∣ ·) = x.mu.parts
  rw [← Finset.sum_sdiff (Finset.subset_univ Sfix)]
  have hcancel : ∑ x ∈ Finset.univ \ Sfix, (-1 : ℤ) ^ x.mu.parts.card = 0 := by
    refine sum_eq_zero_of_involution (calAMergeInv n) ?_ (fun x _ ↦ calAMergeInv_involutive n x) ?_
    · intro x hx; rw [Finset.mem_sdiff] at hx ⊢
      have hdiff : calALamThree x ≠ calAMuSet x := fun heq ↦ hx.2 (by
        simp only [Sfix, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← calALamThree_val, ← calAMuSet_val, heq])
      refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
      simp only [Sfix, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact calAMergeInv_sets_ne hdiff (Finset.val_injective (by
        rw [calALamThree_val, calAMuSet_val, hmem]))
    · intro x hx
      have hdiff : calALamThree x ≠ calAMuSet x := fun heq ↦ (Finset.mem_sdiff.mp hx).2 (by
        simp only [Sfix, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← calALamThree_val, ← calAMuSet_val, heq])
      exact calAMergeInv_sign hdiff
  rw [hcancel, zero_add, ← Finset.sum_coe_sort Sfix]
  have hcoe :
      ∑ x : {x : CalA n // x ∈ Sfix}, (-1 : ℤ) ^ x.1.mu.parts.card =
        ∑ x : {x : CalA n // x.lam.parts.filter (3 ∣ ·) = x.mu.parts},
          (-1 : ℤ) ^ x.1.mu.parts.card :=
    Fintype.sum_equiv
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } _ _ (fun _ ↦ rfl)
  rw [hcoe]
  refine Fintype.sum_equiv (calAFixedEquivCalB n) _ _ fun x ↦ ?_
  change (-1 : ℤ) ^ x.1.mu.parts.card = (-1 : ℤ) ^ (calAFixedToCalB n x).beta.parts.card
  rw [calAFixedToCalB_beta_parts, Multiset.card_map]

/-! ### 3. Step 3: Family $\mathcal{C}(n)$ and Wright's Bijection $\xi_{6,1}$ -/

/-- Carrier for $\mathcal{C}(n)$: triples $(\gamma, k(3k - 2), \beta)$ with $k \in \mathbb{Z}$,
$\gamma$ and $\beta$ partitions into multiples of $6$, $\beta$ having distinct parts, and
$|\gamma| + k(3k - 2) + |\beta| = n$. -/
structure CalC (n : ℕ) where
  /-- Index $k \in \mathbb{Z}$ for the generalized octagonal summand $k(3k - 2)$. -/
  k : ℤ
  /-- Bound $k(3k - 2) \le n$. -/
  oct_le : k * (3 * k - 2) ≤ (n : ℤ)
  /-- Size $|\gamma|$ of the partition $\gamma$. -/
  gammaSize : ℕ
  /-- Bound $|\gamma| \le n - k(3k - 2)$ so $|\beta| = n - k(3k - 2) - |\gamma|$. -/
  gamma_size_le : gammaSize ≤ ((n : ℤ) - k * (3 * k - 2)).toNat
  /-- Partition $\gamma$ of $|\gamma|$. -/
  gamma : gammaSize.Partition
  /-- Divisibility condition: every part of $\gamma$ is divisible by $6$. -/
  gamma_dvd : ∀ a ∈ gamma.parts, 6 ∣ a
  /-- Partition $\beta$ of $n - k(3k - 2) - |\gamma|$. -/
  beta : (((n : ℤ) - k * (3 * k - 2)).toNat - gammaSize).Partition
  /-- Distinctness condition on the parts of $\beta$. -/
  beta_nodup : beta.parts.Nodup
  /-- Divisibility condition: every part of $\beta$ is divisible by $6$. -/
  beta_dvd : ∀ a ∈ beta.parts, 6 ∣ a

private lemma calC_ext {n : ℕ} {x y : CalC n} (hk : x.k = y.k)
    (hg : x.gamma.parts = y.gamma.parts) (hb : x.beta.parts = y.beta.parts) : x = y := by
  rcases x with ⟨kx, _, gx, _, gamx, _, betx, _, _⟩
  rcases y with ⟨ky, _, gy, _, gamy, _, bety, _, _⟩
  dsimp at hk hg hb; subst hk
  have hgs : gx = gy := by rw [← gamx.parts_sum, ← gamy.parts_sum, hg]
  subst hgs; obtain rfl := Nat.Partition.ext hg; obtain rfl := Nat.Partition.ext hb; rfl

/-- Decidable equality on `CalC n`. -/
instance instDecidableEqCalC (n : ℕ) : DecidableEq (CalC n) := fun x y ↦
  decidable_of_iff (x.k = y.k ∧ x.gamma.parts = y.gamma.parts ∧ x.beta.parts = y.beta.parts)
    ⟨fun ⟨hk, hg, hb⟩ ↦ by
      rcases x with ⟨kx, _, gx, _, gamx, _, betx, _, _⟩
      rcases y with ⟨ky, _, gy, _, gamy, _, bety, _, _⟩
      dsimp at hk hg hb; subst hk
      have hgs : gx = gy := by rw [← gamx.parts_sum, ← gamy.parts_sum, hg]
      subst hgs; obtain rfl := Nat.Partition.ext hg; obtain rfl := Nat.Partition.ext hb; rfl,
     fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- `Fintype` instance on `CalC n`. -/
instance instFintypeCalC (n : ℕ) : Fintype (CalC n) :=
  Fintype.ofEquiv
    ((x : BetaArgLe n) ×
      (g : Fin (((n : ℤ) - x.k * (3 * x.k - 2)).toNat + 1)) ×
      {γ : g.1.Partition // ∀ a ∈ γ.parts, 6 ∣ a} ×
      {β : (((n : ℤ) - x.k * (3 * x.k - 2)).toNat - g.1).Partition //
        β.parts.Nodup ∧ ∀ a ∈ β.parts, 6 ∣ a})
    { toFun := fun x ↦ ⟨x.1.k, x.1.hk, x.2.1.1, Nat.le_of_lt_succ x.2.1.2,
        x.2.2.1.1, x.2.2.1.2, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩
      invFun := fun x ↦ ⟨⟨x.k, x.oct_le⟩, ⟨x.gammaSize, Nat.lt_succ_of_le x.gamma_size_le⟩,
        ⟨x.gamma, x.gamma_dvd⟩, ⟨x.beta, x.beta_nodup, x.beta_dvd⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma xi61Equiv_symm_parts_of_eq {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (w₁ : W61Index m₁) (w₂ : W61Index m₂)
    (hk : w₁.1.k = w₂.1.k) (hp : w₁.2.1.parts = w₂.2.1.parts) :
    ((xi61Equiv m₁).symm w₁).1.parts = ((xi61Equiv m₂).symm w₂).1.parts := by
  subst hm
  have hw : w₁ = w₂ := by
    rcases w₁ with ⟨⟨k₁, _⟩, ⟨p₁, _⟩⟩; rcases w₂ with ⟨⟨k₂, _⟩, ⟨p₂, _⟩⟩
    dsimp at hk hp; subst hk; obtain rfl := Nat.Partition.ext hp; rfl
  rw [hw]

/-- Bijection $\mathcal{B}(n) \simeq \mathcal{C}(n)$ induced by Wright's bijection $\xi_{6,1}$ on
the first component $\alpha$. -/
def calBEquivCalC (n : ℕ) : CalB n ≃ CalC n where
  toFun y :=
    let w := xi61Equiv y.alphaSize ⟨y.alpha, y.alpha_mem⟩
    have hoct : w.1.k * (3 * w.1.k - 2) ≤ (n : ℤ) := by
      have h1 := w.1.hk; have h2 := y.alpha_size_le; omega
    have hnn := betaArg_nonneg w.1.k
    have hgs : ((y.alphaSize : ℤ) - w.1.k * (3 * w.1.k - 2)).toNat ≤
        ((n : ℤ) - w.1.k * (3 * w.1.k - 2)).toNat := by have h2 := y.alpha_size_le; omega
    have hbeta : n - y.alphaSize =
        ((n : ℤ) - w.1.k * (3 * w.1.k - 2)).toNat -
          ((y.alphaSize : ℤ) - w.1.k * (3 * w.1.k - 2)).toNat := by
      have h1 := w.1.hk; have h2 := y.alpha_size_le; omega
    ⟨w.1.k, hoct, ((y.alphaSize : ℤ) - w.1.k * (3 * w.1.k - 2)).toNat, hgs,
      w.2.1, mem_sixMultiplePartitions.mp w.2.2,
      copyPart y.beta hbeta, y.beta_nodup, y.beta_dvd⟩
  invFun z :=
    have hnn := betaArg_nonneg z.k
    let asz := (z.k * (3 * z.k - 2)).toNat + z.gammaSize
    have hle : asz ≤ n := by have h1 := z.oct_le; have h2 := z.gamma_size_le; omega
    have hoct : z.k * (3 * z.k - 2) ≤ (asz : ℤ) := by omega
    have hg : ((asz : ℤ) - z.k * (3 * z.k - 2)).toNat = z.gammaSize := by omega
    let α := (xi61Equiv asz).symm
      ⟨⟨z.k, hoct⟩, ⟨copyPart z.gamma hg.symm, mem_sixMultiplePartitions.mpr z.gamma_dvd⟩⟩
    have hbeta : ((n : ℤ) - z.k * (3 * z.k - 2)).toNat - z.gammaSize = n - asz := by
      have h1 := z.oct_le; have h2 := z.gamma_size_le; omega
    ⟨asz, hle, α.1, α.2, copyPart z.beta hbeta, z.beta_nodup, z.beta_dvd⟩
  left_inv y := by
    apply calB_ext
    · set w := xi61Equiv y.alphaSize ⟨y.alpha, y.alpha_mem⟩
      have hnn := betaArg_nonneg w.1.k; have h1 := w.1.hk
      have hsz : (w.1.k * (3 * w.1.k - 2)).toNat +
          ((y.alphaSize : ℤ) - w.1.k * (3 * w.1.k - 2)).toNat = y.alphaSize := by omega
      refine (xi61Equiv_symm_parts_of_eq hsz _ w rfl rfl).trans ?_
      exact congrArg (fun p : {p // p ∈ q61Partitions y.alphaSize} ↦ p.1.parts)
        ((xi61Equiv y.alphaSize).left_inv ⟨y.alpha, y.alpha_mem⟩)
    · rfl
  right_inv z := by
    have hnn := betaArg_nonneg z.k
    let asz := (z.k * (3 * z.k - 2)).toNat + z.gammaSize
    have hoct : z.k * (3 * z.k - 2) ≤ (asz : ℤ) := by omega
    have hg : ((asz : ℤ) - z.k * (3 * z.k - 2)).toNat = z.gammaSize := by omega
    let w : W61Index asz := ⟨⟨z.k, hoct⟩,
      ⟨copyPart z.gamma hg.symm, mem_sixMultiplePartitions.mpr z.gamma_dvd⟩⟩
    have hinv := (xi61Equiv asz).right_inv w
    exact calC_ext (congrArg (fun u : W61Index asz ↦ u.1.k) hinv)
      (congrArg (fun u : W61Index asz ↦ u.2.1.parts) hinv) rfl

/-- Step 3 of Section 7.3: $\mathcal{B}(n) \simeq \mathcal{C}(n)$ preserves the sign
$(-1)^{\ell(\beta)}$. -/
theorem sum_calB_eq_sum_calC (n : ℕ) :
    ∑ y : CalB n, (-1 : ℤ) ^ y.beta.parts.card = ∑ z : CalC n, (-1 : ℤ) ^ z.beta.parts.card :=
  Fintype.sum_equiv (calBEquivCalC n) _ _ fun _ ↦ rfl

/-! ### 4. Step 4: Largest-Part Involution $\zeta$ on $\mathcal{C}(n)$ -/

private lemma sup_id_mem_of_nonempty {s : Finset ℕ} (hs : s.Nonempty) : s.sup id ∈ s := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t _ ih =>
    rw [Finset.sup_insert, id_eq]
    rcases Finset.eq_empty_or_nonempty t with rfl | ht
    · simp
    · rcases le_total a (t.sup id) with h | h
      · rw [sup_eq_right.mpr h]; exact Finset.mem_insert_of_mem (ih ht)
      · rw [sup_eq_left.mpr h]; exact Finset.mem_insert_self a t

private def msMax (s : Multiset ℕ) : ℕ := s.toFinset.sup id

private lemma msMax_mem {s : Multiset ℕ} (hs : s ≠ 0) : msMax s ∈ s := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs
  exact Multiset.mem_toFinset.mp (sup_id_mem_of_nonempty ⟨a, Multiset.mem_toFinset.mpr ha⟩)

private lemma le_msMax {s : Multiset ℕ} {a : ℕ} (ha : a ∈ s) : a ≤ msMax s :=
  Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr ha)

private lemma msMax_le_of {s : Multiset ℕ} {b : ℕ} (hb : ∀ a ∈ s, a ≤ b) : msMax s ≤ b :=
  Finset.sup_le fun a ha ↦ hb a (Multiset.mem_toFinset.mp ha)

private lemma msMax_cons_of_le {s : Multiset ℕ} {a : ℕ} (ha : ∀ b ∈ s, b ≤ a) :
    msMax (a ::ₘ s) = a :=
  le_antisymm (msMax_le_of fun b hb ↦ (Multiset.mem_cons.mp hb).elim le_of_eq (ha b))
    (le_msMax (Multiset.mem_cons_self a s))

private lemma msMax_erase_le (s : Multiset ℕ) (a : ℕ) : msMax (s.erase a) ≤ msMax s :=
  msMax_le_of fun _ hb ↦ le_msMax (Multiset.mem_of_mem_erase hb)

private lemma msMax_erase_lt_of_nodup {s : Multiset ℕ} (hnd : s.Nodup) (hne : s ≠ 0)
    (hpos : ∀ a ∈ s, 0 < a) : msMax (s.erase (msMax s)) < msMax s := by
  by_cases h0 : s.erase (msMax s) = 0
  · rw [msMax, h0]; simp [hpos _ (msMax_mem hne)]
  · have hm := msMax_mem h0
    have hne' : msMax (s.erase (msMax s)) ≠ msMax s :=
      fun heq ↦ Multiset.Nodup.notMem_erase hnd (heq ▸ hm)
    exact lt_of_le_of_ne (le_msMax (Multiset.mem_of_mem_erase hm)) hne'

private lemma beta_ne_zero_of_msMax_le {n : ℕ} {z : CalC n}
    (hne : ¬ (z.gamma.parts = 0 ∧ z.beta.parts = 0))
    (hle : msMax z.gamma.parts ≤ msMax z.beta.parts) : z.beta.parts ≠ 0 := by
  intro hb0; have hbm : msMax z.beta.parts = 0 := by simp [msMax, hb0]
  have hgm : msMax z.gamma.parts = 0 := by omega
  have hgne : z.gamma.parts ≠ 0 := fun hg0 ↦ hne ⟨hg0, hb0⟩
  have hpos := z.gamma.parts_pos (msMax_mem hgne); omega

/-- Step 4 involution $\zeta$ on $\mathcal{C}(n)$, acting on $\{(\gamma, k(3k - 2), \beta) \in
\mathcal{C}(n) : (\gamma, \beta) \neq (\emptyset, \emptyset)\}$ by moving the largest part
between $\gamma$ and $\beta$. -/
def zetaInv (n : ℕ) (z : CalC n) : CalC n :=
  if hfixed : z.gamma.parts = 0 ∧ z.beta.parts = 0 then z
  else if hgt : msMax z.beta.parts < msMax z.gamma.parts then
    let gmax := msMax z.gamma.parts
    have hgne : z.gamma.parts ≠ 0 := fun hg0 ↦ by
      have hgm : msMax z.gamma.parts = 0 := by simp [msMax, hg0]
      omega
    have hmem : gmax ∈ z.gamma.parts := msMax_mem hgne
    have hle_sum : gmax ≤ z.gammaSize := by
      rw [← z.gamma.parts_sum]; exact Multiset.le_sum_of_mem hmem
    have hgs := z.gamma_size_le
    have hnotMem : gmax ∉ z.beta.parts := fun h ↦ by have := le_msMax h; omega
    ⟨z.k, z.oct_le, z.gammaSize - gmax, le_trans (Nat.sub_le _ _) hgs,
      ⟨z.gamma.parts.erase gmax, fun ha ↦ z.gamma.parts_pos (Multiset.mem_of_mem_erase ha), by
        have hsum := congrArg Multiset.sum (Multiset.cons_erase hmem)
        rw [Multiset.sum_cons, z.gamma.parts_sum] at hsum; omega⟩,
      fun a ha ↦ z.gamma_dvd a (Multiset.mem_of_mem_erase ha),
      ⟨gmax ::ₘ z.beta.parts, fun ha ↦ (Multiset.mem_cons.mp ha).elim
          (fun h ↦ h ▸ z.gamma.parts_pos hmem) (fun h ↦ z.beta.parts_pos h),
        by rw [Multiset.sum_cons, z.beta.parts_sum]; omega⟩,
      Multiset.nodup_cons.mpr ⟨hnotMem, z.beta_nodup⟩,
      fun a ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ z.gamma_dvd gmax hmem)
        (fun h ↦ z.beta_dvd a h)⟩
  else
    let bmax := msMax z.beta.parts
    have hbne : z.beta.parts ≠ 0 := beta_ne_zero_of_msMax_le hfixed (le_of_not_gt hgt)
    have hmem : bmax ∈ z.beta.parts := msMax_mem hbne
    have hle_sum : bmax ≤ ((n : ℤ) - z.k * (3 * z.k - 2)).toNat - z.gammaSize := by
      rw [← z.beta.parts_sum]; exact Multiset.le_sum_of_mem hmem
    have hgs := z.gamma_size_le
    ⟨z.k, z.oct_le, z.gammaSize + bmax, by omega,
      ⟨bmax ::ₘ z.gamma.parts, fun ha ↦ (Multiset.mem_cons.mp ha).elim
          (fun h ↦ h ▸ z.beta.parts_pos hmem) (fun h ↦ z.gamma.parts_pos h),
        by rw [Multiset.sum_cons, z.gamma.parts_sum]; omega⟩,
      fun a ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ z.beta_dvd bmax hmem)
        (fun h ↦ z.gamma_dvd a h),
      ⟨z.beta.parts.erase bmax, fun ha ↦ z.beta.parts_pos (Multiset.mem_of_mem_erase ha), by
        have hsum := congrArg Multiset.sum (Multiset.cons_erase hmem)
        rw [Multiset.sum_cons, z.beta.parts_sum] at hsum; omega⟩,
      Multiset.Nodup.erase bmax z.beta_nodup,
      fun a ha ↦ z.beta_dvd a (Multiset.mem_of_mem_erase ha)⟩

private lemma zetaInv_of_fixed {n : ℕ} {z : CalC n}
    (hf : z.gamma.parts = 0 ∧ z.beta.parts = 0) : zetaInv n z = z := by
  dsimp only [zetaInv]; exact dite_eq_left hf

private lemma zetaInv_of_gt {n : ℕ} {z : CalC n}
    (hgt : msMax z.beta.parts < msMax z.gamma.parts) :
    (zetaInv n z).k = z.k ∧
      (zetaInv n z).gamma.parts = z.gamma.parts.erase (msMax z.gamma.parts) ∧
      (zetaInv n z).beta.parts = msMax z.gamma.parts ::ₘ z.beta.parts := by
  have hne : ¬ (z.gamma.parts = 0 ∧ z.beta.parts = 0) := fun ⟨hg0, _⟩ ↦ by
    have hgm : msMax z.gamma.parts = 0 := by simp [msMax, hg0]
    omega
  dsimp only [zetaInv]; rw [dite_eq_right hne, dite_eq_left hgt]; exact ⟨rfl, rfl, rfl⟩

private lemma zetaInv_of_le {n : ℕ} {z : CalC n}
    (hne : ¬ (z.gamma.parts = 0 ∧ z.beta.parts = 0))
    (hle : msMax z.gamma.parts ≤ msMax z.beta.parts) :
    (zetaInv n z).k = z.k ∧
      (zetaInv n z).gamma.parts = msMax z.beta.parts ::ₘ z.gamma.parts ∧
      (zetaInv n z).beta.parts = z.beta.parts.erase (msMax z.beta.parts) := by
  dsimp only [zetaInv]
  rw [dite_eq_right hne, dite_eq_right (not_lt.mpr hle)]
  exact ⟨rfl, rfl, rfl⟩

private lemma zetaInv_not_fixed {n : ℕ} {z : CalC n}
    (hne : ¬ (z.gamma.parts = 0 ∧ z.beta.parts = 0)) :
    ¬ ((zetaInv n z).gamma.parts = 0 ∧ (zetaInv n z).beta.parts = 0) := by
  rcases lt_or_ge (msMax z.beta.parts) (msMax z.gamma.parts) with hgt | hle
  · have h := zetaInv_of_gt hgt; rw [h.2.2]; exact fun ⟨_, hb⟩ ↦ Multiset.cons_ne_zero hb
  · have h := zetaInv_of_le hne hle; rw [h.2.1]; exact fun ⟨hg, _⟩ ↦ Multiset.cons_ne_zero hg

private lemma zetaInv_involutive (n : ℕ) (z : CalC n) : zetaInv n (zetaInv n z) = z := by
  by_cases hf : z.gamma.parts = 0 ∧ z.beta.parts = 0
  · rw [zetaInv_of_fixed hf, zetaInv_of_fixed hf]
  · have hne' := zetaInv_not_fixed hf
    rcases lt_or_ge (msMax z.beta.parts) (msMax z.gamma.parts) with hgt | hle
    · obtain ⟨hk1, hg1, hb1⟩ := zetaInv_of_gt hgt
      have hbm : msMax (zetaInv n z).beta.parts = msMax z.gamma.parts := by
        rw [hb1]; exact msMax_cons_of_le fun b hb ↦ (le_msMax hb).trans hgt.le
      have hgm : msMax (zetaInv n z).gamma.parts ≤ msMax (zetaInv n z).beta.parts := by
        rw [hg1, hbm]; exact msMax_erase_le _ _
      obtain ⟨hk2, hg2, hb2⟩ := zetaInv_of_le hne' hgm
      have hgne : z.gamma.parts ≠ 0 := fun hg0 ↦ by
        have h0 : msMax z.gamma.parts = 0 := by simp [msMax, hg0]
        omega
      refine calC_ext (hk2.trans hk1) ?_ ?_
      · rw [hg2, hbm, hg1, Multiset.cons_erase (msMax_mem hgne)]
      · rw [hb2, hbm, hb1, Multiset.erase_cons_head]
    · obtain ⟨hk1, hg1, hb1⟩ := zetaInv_of_le hf hle
      have hbne := beta_ne_zero_of_msMax_le hf hle
      have hgm : msMax (zetaInv n z).gamma.parts = msMax z.beta.parts := by
        rw [hg1]; exact msMax_cons_of_le fun b hb ↦ (le_msMax hb).trans hle
      have hgt : msMax (zetaInv n z).beta.parts < msMax (zetaInv n z).gamma.parts := by
        rw [hb1, hgm]
        exact msMax_erase_lt_of_nodup z.beta_nodup hbne fun _ ha ↦ z.beta.parts_pos ha
      obtain ⟨hk2, hg2, hb2⟩ := zetaInv_of_gt hgt
      refine calC_ext (hk2.trans hk1) ?_ ?_
      · rw [hg2, hgm, hg1, Multiset.erase_cons_head]
      · rw [hb2, hgm, hb1, Multiset.cons_erase (msMax_mem hbne)]

private lemma zetaInv_sign {n : ℕ} {z : CalC n}
    (hne : ¬ (z.gamma.parts = 0 ∧ z.beta.parts = 0)) :
    (-1 : ℤ) ^ (zetaInv n z).beta.parts.card = -((-1 : ℤ) ^ z.beta.parts.card) := by
  rcases lt_or_ge (msMax z.beta.parts) (msMax z.gamma.parts) with hgt | hle
  · rw [(zetaInv_of_gt hgt).2.2, Multiset.card_cons, pow_succ]; ring
  · rw [(zetaInv_of_le hne hle).2.2]
    have hmem := msMax_mem (beta_ne_zero_of_msMax_le hne hle)
    have hc : z.beta.parts.card = (z.beta.parts.erase (msMax z.beta.parts)).card + 1 := by
      have h := congrArg Multiset.card (Multiset.cons_erase hmem)
      rw [Multiset.card_cons] at h; exact h.symm
    conv_rhs => rw [hc, pow_succ]
    ring

private lemma calC_oct_eq_of_parts_zero {n : ℕ} {z : CalC n}
    (hg : z.gamma.parts = 0) (hb : z.beta.parts = 0) : z.k * (3 * z.k - 2) = (n : ℤ) := by
  have hgs : z.gammaSize = 0 := by rw [← z.gamma.parts_sum, hg, Multiset.sum_zero]
  have hbs : ((n : ℤ) - z.k * (3 * z.k - 2)).toNat - z.gammaSize = 0 := by
    rw [← z.beta.parts_sum, hb, Multiset.sum_zero]
  have := z.oct_le; omega

/-- Step 4 of Section 7.3: $\zeta$ cancels all triples with $(\gamma, \beta) \neq (\emptyset,
\emptyset)$, leaving $1$ if $n$ is generalized octagonal and $0$ otherwise. -/
theorem sum_calC_eq_octagonal_ite (n : ℕ) :
    ∑ z : CalC n, (-1 : ℤ) ^ z.beta.parts.card = if IsGeneralizedOctagonal n then 1 else 0 := by
  let Sfix : Finset (CalC n) := Finset.univ.filter fun z ↦ z.gamma.parts = 0 ∧ z.beta.parts = 0
  rw [← Finset.sum_sdiff (Finset.subset_univ Sfix)]
  have hcancel : ∑ z ∈ Finset.univ \ Sfix, (-1 : ℤ) ^ z.beta.parts.card = 0 := by
    refine sum_eq_zero_of_involution (zetaInv n) ?_ (fun z _ ↦ zetaInv_involutive n z) ?_
    · intro z hz; rw [Finset.mem_sdiff] at hz ⊢
      have hne : ¬ (z.gamma.parts = 0 ∧ z.beta.parts = 0) := by simpa [Sfix] using hz.2
      exact ⟨Finset.mem_univ _, fun hmem ↦ zetaInv_not_fixed hne (Finset.mem_filter.mp hmem).2⟩
    · intro z hz; exact zetaInv_sign (by simpa [Sfix] using (Finset.mem_sdiff.mp hz).2)
  rw [hcancel, zero_add]
  have hone : ∑ z ∈ Sfix, (-1 : ℤ) ^ z.beta.parts.card = (Sfix.card : ℤ) := by
    rw [Finset.sum_congr rfl fun z hz ↦ by
      rw [(Finset.mem_filter.mp hz).2.2, Multiset.card_zero, pow_zero],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hone]
  by_cases hoct : IsGeneralizedOctagonal n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hoct h]
    obtain ⟨k, hk⟩ := hoct
    let z0 : CalC n :=
      ⟨k, le_of_eq hk, 0, Nat.zero_le _, default, fun _ ha ↦ by simp at ha,
        copyPart default (by rw [hk, sub_self, Int.toNat_zero, Nat.sub_zero]),
        by simp, fun _ ha ↦ by simp at ha⟩
    have hSfix : Sfix = {z0} := by
      ext z; simp only [Sfix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hg, hb⟩ ↦ ?_, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
      exact calC_ext (betaArg_injective ((calC_oct_eq_of_parts_zero hg hb).trans hk.symm))
        (by rw [hg]; rfl) (by rw [hb]; rfl)
    rw [hSfix, Finset.card_singleton, Nat.cast_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hoct]
    have hSfix : Sfix = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz; obtain ⟨hg, hb⟩ := (Finset.mem_filter.mp hz).2
      exact hoct ⟨z.k, calC_oct_eq_of_parts_zero hg hb⟩
    rw [hSfix, Finset.card_empty, Nat.cast_zero]

/-! ### 5. Combinatorial Proof of Theorem 10 (ii) and Concrete Witnesses -/

/-- Combinatorial proof of the generalized-octagonal linear recurrence for $Q_2(n)$ over
`Finset.Icc (-n) n`. -/
theorem sum_Icc_neg_one_pow_three_pentagonal_mul_q2Int_combinatorial (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, j.negOnePow * (q2Int ((n : ℤ) - 3 * (pentagonal j : ℤ)) : ℤ) =
      if IsGeneralizedOctagonal n then 1 else 0 :=
  (sum_Icc_three_pentagonal_mul_q2Int_eq_sum_calA n).trans
    ((sum_calA_eq_sum_calB n).trans
      ((sum_calB_eq_sum_calC n).trans (sum_calC_eq_octagonal_ite n)))

/-- Combinatorial bilateral `finsum` form of the generalized-octagonal linear recurrence for
$Q_2(n)$. -/
theorem finsum_neg_one_pow_three_pentagonal_mul_q2Int_combinatorial (n : ℕ) :
    ∑ᶠ j : ℤ, j.negOnePow * (q2Int ((n : ℤ) - 3 * (pentagonal j : ℤ)) : ℤ) =
      if IsGeneralizedOctagonal n then 1 else 0 := by
  rw [← sum_Icc_neg_one_pow_three_pentagonal_mul_q2Int_combinatorial n,
    Int.finsum_eq_sum_Icc_symm]
  intro j hj
  have := nat_lt_three_pentagonal_of_lt_abs hj
  rw [q2Int_of_neg (by omega), Nat.cast_zero, mul_zero]

/-- Combinatorial bilateral `tsum` form of the generalized-octagonal linear recurrence for
$Q_2(n)$. -/
theorem tsum_neg_one_pow_three_pentagonal_mul_q2Int_combinatorial (n : ℕ) :
    ∑' j : ℤ, j.negOnePow * (q2Int ((n : ℤ) - 3 * (pentagonal j : ℤ)) : ℤ) =
      if IsGeneralizedOctagonal n then 1 else 0 := by
  have hsupp : Function.HasFiniteSupport
      (fun j : ℤ ↦ j.negOnePow * (q2Int ((n : ℤ) - 3 * (pentagonal j : ℤ)) : ℤ)) :=
    (Finset.Icc (-(n : ℤ)) n).finite_toSet.subset fun j hj ↦ by
      by_contra hnot
      have hlt : (n : ℤ) < |j| := by
        rw [Finset.mem_coe, Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h | h <;>
          [exact lt_of_lt_of_le (by omega) (neg_le_abs j); exact lt_of_lt_of_le h (le_abs_self j)]
      have := nat_lt_three_pentagonal_of_lt_abs hlt
      exact hj (by dsimp only; rw [q2Int_of_neg (by omega), Nat.cast_zero, mul_zero])
  rw [tsum_eq_finsum hsupp]
  exact finsum_neg_one_pow_three_pentagonal_mul_q2Int_combinatorial n

/-- Concrete non-vacuity checks at $n = 5$ (octagonal, $(-1)(3(-1) - 2) = 5$), $n = 6$ (non-fixed
involutions in $\mathcal{A}(6)$ and $\mathcal{C}(6)$), and $n = 14$ (non-octagonal). -/
theorem theorem10_combinatorial_witnesses :
    IsGeneralizedOctagonal 5 ∧ ¬ IsGeneralizedOctagonal 14 ∧
      (∑ j ∈ Finset.Icc (-5 : ℤ) 5,
        j.negOnePow * (q2Int (5 - 3 * (pentagonal j : ℤ)) : ℤ) = 1) ∧
      (∑ j ∈ Finset.Icc (-14 : ℤ) 14,
        j.negOnePow * (q2Int (14 - 3 * (pentagonal j : ℤ)) : ℤ) = 0) ∧
      (∃ x : CalA 6, calAMergeInv 6 x ≠ x) ∧
      (∃ z : CalC 6, zetaInv 6 z ≠ z) := by
  have h5 : IsGeneralizedOctagonal 5 := ⟨-1, by decide⟩
  have h14 : ¬ IsGeneralizedOctagonal 14 := by decide
  have hs5 : ∑ j ∈ Finset.Icc (-5 : ℤ) 5,
      j.negOnePow * (q2Int (5 - 3 * (pentagonal j : ℤ)) : ℤ) = 1 := by
    simpa [h5] using sum_Icc_neg_one_pow_three_pentagonal_mul_q2Int_combinatorial 5
  have hs14 : ∑ j ∈ Finset.Icc (-14 : ℤ) 14,
      j.negOnePow * (q2Int (14 - 3 * (pentagonal j : ℤ)) : ℤ) = 0 := by
    simpa [h14] using sum_Icc_neg_one_pow_three_pentagonal_mul_q2Int_combinatorial 14
  let p6 : Nat.Partition 6 := Nat.Partition.indiscrete 6
  have hp6 : p6.parts = {6} := Nat.Partition.indiscrete_parts (by decide)
  have hx6_mem : p6 ∈ q2Partitions 6 := by
    rw [mem_q2Partitions, hp6]; refine ⟨by decide, fun m hm ↦ ?_⟩
    rw [Multiset.mem_singleton.mp hm, isQ2Part_def]; decide
  let x6 : CalA 6 := ⟨6, le_rfl, p6, hx6_mem, default, by simp, fun _ ha ↦ by simp at ha⟩
  have hx6_ne : calAMergeInv 6 x6 ≠ x6 := by
    intro heq
    have hmu := congrArg (fun x : CalA 6 ↦ x.mu.parts.card) heq
    have hne : calALamThree x6 ≠ calAMuSet x6 := by
      intro h; have h2 := congrArg Finset.card h
      have hL : (calALamThree x6).card = 1 := by
        rw [Finset.card_def, calALamThree_val]; change (p6.parts.filter (3 ∣ ·)).card = 1
        rw [hp6]; decide
      have hM : (calAMuSet x6).card = 0 := by
        rw [Finset.card_def, calAMuSet_val]; simp [x6]
      omega
    have hsign := calAMergeInv_sign hne; rw [hmu] at hsign
    exact pow_ne_zero x6.mu.parts.card (by decide : (-1 : ℤ) ≠ 0) (by linarith)
  let z6 : CalC 6 :=
    ⟨0, by decide, 6, by decide, p6,
      fun a ha ↦ by rw [hp6, Multiset.mem_singleton] at ha; simp [ha],
      default, by simp, fun _ ha ↦ by simp at ha⟩
  have hz6_ne : zetaInv 6 z6 ≠ z6 := by
    intro heq
    have hnf : ¬ (z6.gamma.parts = 0 ∧ z6.beta.parts = 0) := by
      rintro ⟨h0, _⟩; rw [show z6.gamma = p6 from rfl, hp6] at h0; simp at h0
    have hsign := zetaInv_sign hnf
    rw [congrArg (fun z : CalC 6 ↦ z.beta.parts.card) heq] at hsign
    exact pow_ne_zero z6.beta.parts.card (by decide : (-1 : ℤ) ≠ 0) (by linarith)
  exact ⟨h5, h14, hs5, hs14, ⟨x6, hx6_ne⟩, ⟨z6, hz6_ne⟩⟩

/-- Erratum witness for `main.tex` line 857: at $n = 9$, $\lambda = (6)$ and $\mu = (3)$ form a
pair in $\mathcal{A}(9)$ with $\lambda^{3\mid} \neq \mu$ and
$\ell(\lambda^{3\mid}) \equiv \ell(\mu) \pmod{2}$, demonstrating that the second case of the
involution on $\mathcal{A}(n)$ requires $\ell(\lambda^{3\mid}) \equiv \ell(\mu) \pmod{2}$ rather
than the printed $\ell(\lambda^{3\mid}) \not\equiv \ell(\mu) \pmod{2}$; `calAMergeInv 9 x`
maps $(\lambda, \mu) = ((6), (3))$ to $(\emptyset, (6, 3))$ and reverses the parity of $\ell(\mu)$.
-/
theorem calAMergeInv_erratum_witness :
    ∃ x : CalA 9,
      x.lam.parts.filter (3 ∣ ·) ≠ x.mu.parts ∧
        (x.lam.parts.filter (3 ∣ ·)).card % 2 = x.mu.parts.card % 2 ∧
        (calAMergeInv 9 x).mu.parts.card % 2 ≠ x.mu.parts.card % 2 := by
  let p6 : Nat.Partition 6 := Nat.Partition.indiscrete 6
  let p3 : Nat.Partition 3 := Nat.Partition.indiscrete 3
  have hp6 : p6.parts = {6} := Nat.Partition.indiscrete_parts (by decide)
  have hp3 : p3.parts = {3} := Nat.Partition.indiscrete_parts (by decide)
  have hp6_mem : p6 ∈ q2Partitions 6 := by
    rw [mem_q2Partitions, hp6]
    refine ⟨by decide, fun m hm ↦ ?_⟩
    rw [Multiset.mem_singleton.mp hm, isQ2Part_def]
    decide
  have hp3_nodup : p3.parts.Nodup := by rw [hp3]; decide
  have hp3_dvd : ∀ a ∈ p3.parts, 3 ∣ a := fun a ha ↦ by
    rw [hp3, Multiset.mem_singleton] at ha
    rw [ha]
  let x : CalA 9 := ⟨6, by decide, p6, hp6_mem, p3, hp3_nodup, hp3_dvd⟩
  have hL : (calALamThree x).val = {6} := by
    rw [calALamThree_val]; change p6.parts.filter (3 ∣ ·) = {6}; rw [hp6]; decide
  have hM : (calAMuSet x).val = {3} := by rw [calAMuSet_val]; exact hp3
  have hne : calALamThree x ≠ calAMuSet x := fun h ↦ by
    have hval := congrArg Finset.val h
    rw [hL, hM] at hval
    have h6 : (6 : ℕ) ∈ ({3} : Multiset ℕ) := hval ▸ Multiset.mem_singleton_self 6
    simp at h6
  have hflt_ne : x.lam.parts.filter (3 ∣ ·) ≠ x.mu.parts := by
    intro h
    rw [← calALamThree_val, ← calAMuSet_val] at h
    exact hne (Finset.val_injective h)
  have hpar : (x.lam.parts.filter (3 ∣ ·)).card % 2 = x.mu.parts.card % 2 := by
    change (p6.parts.filter (3 ∣ ·)).card % 2 = p3.parts.card % 2
    rw [hp6, hp3]
    decide
  have hsign := calAMergeInv_sign hne
  have hpar_flip : (calAMergeInv 9 x).mu.parts.card % 2 ≠ x.mu.parts.card % 2 := by
    intro heq
    rcases Nat.even_or_odd (calAMergeInv 9 x).mu.parts.card with ha | ha <;>
      rcases Nat.even_or_odd x.mu.parts.card with hb | hb
    · rw [ha.neg_one_pow, hb.neg_one_pow] at hsign; omega
    · rw [Nat.even_iff] at ha; rw [Nat.odd_iff] at hb; omega
    · rw [Nat.odd_iff] at ha; rw [Nat.even_iff] at hb; omega
    · rw [ha.neg_one_pow, hb.neg_one_pow] at hsign; omega
  exact ⟨x, hflt_ne, hpar, hpar_flip⟩

end Papers.arxiv_2302_01253
