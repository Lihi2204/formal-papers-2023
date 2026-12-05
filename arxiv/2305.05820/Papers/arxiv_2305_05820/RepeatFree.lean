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

public import Papers.arxiv_2305_05820.Asymptotics
public import PaperLib.Combinatorics.Words.SubwordCollision

/-!
# Section III — Repeat-Free Reconstruction, Collision Probabilities, and Union Bounds

This module formalizes Section III of Kel Levick and Ilan Shomorony,
*Fundamental Limits of Multiple Sequence Reconstruction from Substrings* (`arXiv:2305.05820v1`):

1. **Deterministic reconstruction in the repeat-free regime**:
   - `eq_of_forall_kmerAt_eq`: a sequence of length $n$ with $1 \le k \le n$ is uniquely determined
     by its sequence of $k$-mers $(\mathbf{x}_i(a))_{0 \le a \le n-k}$.
   - `reconstructs_of_noRepeatedKmers`: if $1 \le k < n$ and $\mathcal{X}$ has no repeated $k$-mers
     across or within its sequences (`NoRepeatedKmers k X`), then the $(k+1)$-mer spectrum
     $\mathcal{Y}(\mathcal{X})$ uniquely reconstructs $\mathcal{X}$ up to relabeling.
2. **Coordinate-fixing and sequence-projection counting lemmas**:
   - `card_filter_forall_mem_eq`, `card_filter_kmerAt_eq`, `sourceProb_single_seq`, and
     `sourceProb_pair_seq`.
3. **Exact single-$k$-mer collision probabilities**:
   - `sourceProb_kmerAt_eq_of_ne`: for $i \ne j$, $\Pr(\mathbf{x}_i(a) = \mathbf{x}_j(b)) = 2^{-k}$.
   - `sourceProb_kmerAt_self_eq_of_ne`: for $a \ne b$,
     $\Pr(\mathbf{x}_i(a) = \mathbf{x}_i(b)) = 2^{-k}$, derived from
     `Tuple.card_filter_subwordAt_eq_of_ne` in `PaperLib.Combinatorics.Words.SubwordCollision`.
4. **Finite-$(m, n, k)$ union bounds and Lemma 1**:
   - `sourceProb_eventA_le` (Eq. (2)), `sourceProb_hasRepeatEvent_le`, `sourceProb_eventC_le`
     (Eq. (4)), and `sourceProb_eventD_le` (Eq. (5)).
   - `tendsto_sourceProb_hasRepeatEvent_zero`, `lemma_norepeat` (**Lemma 1**), and
     `isFeasiblePair_of_two_mul_add_two_lt` ($\beta > 2\alpha + 2$).
   - `tendsto_sourceProb_eventA_zero` ($\beta > \alpha + 2$),
     `tendsto_sourceProb_eventC_zero` ($\beta > 2\alpha + 1$), and
     `tendsto_sourceProb_eventD_zero` ($\beta > 2\alpha + 1$).

## Main declarations

- `Papers.arxiv_2305_05820.eq_of_forall_kmerAt_eq`,
  `Papers.arxiv_2305_05820.reconstructs_of_noRepeatedKmers`
- `Papers.arxiv_2305_05820.card_filter_forall_mem_eq`,
  `Papers.arxiv_2305_05820.card_filter_kmerAt_eq`,
  `Papers.arxiv_2305_05820.sourceProb_single_seq`,
  `Papers.arxiv_2305_05820.sourceProb_pair_seq`
- `Papers.arxiv_2305_05820.sourceProb_kmerAt_eq_of_ne`,
  `Papers.arxiv_2305_05820.sourceProb_kmerAt_self_eq_of_ne`
- `Papers.arxiv_2305_05820.sourceProb_eventA_le`,
  `Papers.arxiv_2305_05820.sourceProb_hasRepeatEvent_le`,
  `Papers.arxiv_2305_05820.sourceProb_eventC_le`,
  `Papers.arxiv_2305_05820.sourceProb_eventD_le`
- `Papers.arxiv_2305_05820.lemma_norepeat`,
  `Papers.arxiv_2305_05820.isFeasiblePair_of_two_mul_add_two_lt`,
  `Papers.arxiv_2305_05820.tendsto_sourceProb_eventA_zero`,
  `Papers.arxiv_2305_05820.tendsto_sourceProb_eventC_zero`,
  `Papers.arxiv_2305_05820.tendsto_sourceProb_eventD_zero`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.05820v1`):
- Section III (lines 388–428): repeat-free deterministic reconstruction, Lemma 1, and
  single-$k$-mer collision probabilities.
- Section IV (Eqs. (2), (4), (5), lines 500–516): finite-$(m, n, k)$ and asymptotic union bounds for
  events $\mathcal{A}$, $\mathcal{C}$, and $\mathcal{D}$.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_05820

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Deterministic reconstruction in the repeat-free regime -/

/-- Two length-$n$ sequences with $1 \le k \le n$ that have identical $k$-mers at every window
position are equal. -/
theorem eq_of_forall_kmerAt_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x y : Seq n}
    (h : ∀ a : Fin (n + 1 - k), kmerAt k x a = kmerAt k y a) : x = y := by
  ext r
  by_cases hr : r.val ≤ n - k
  · have ha := congr_fun (h ⟨r.val, by omega⟩) ⟨0, hk⟩
    simpa using ha
  · have ha := congr_fun (h ⟨n - k, by omega⟩) ⟨r.val - (n - k), by omega⟩
    have hidx : n - k + (r.val - (n - k)) = r.val := by omega
    simpa [hidx] using ha

private lemma kmerAt_step_of_noRepeatedKmers {m n k : ℕ} (hkn : k < n)
    {X X' : SeqEnsemble m n} (hnr : NoRepeatedKmers k X) (hspec : spectrum k X' = spectrum k X)
    (r i₀ : Fin m) (a₀ : ℕ) :
    ∀ (b : ℕ) (hb : b ≤ n - k) (ha₀ : a₀ ≤ n - k),
      kmerAt k (X' r) ⟨0, by omega⟩ = kmerAt k (X i₀) ⟨a₀, by omega⟩ →
      ∃ hab : a₀ + b ≤ n - k,
        kmerAt k (X' r) ⟨b, by omega⟩ = kmerAt k (X i₀) ⟨a₀ + b, by omega⟩
  | 0, _, ha₀, h0 => ⟨by omega, by simpa using h0⟩
  | b + 1, hb, ha₀, h0 => by
    obtain ⟨hab, hkb⟩ := kmerAt_step_of_noRepeatedKmers hkn hnr hspec r i₀ a₀ b (by omega) ha₀ h0
    have hmem : kp1merAt k (X' r) ⟨b, by omega⟩ ∈ spectrum k X := by
      rw [← hspec, mem_spectrum]
      exact ⟨r, ⟨b, by omega⟩, rfl⟩
    rw [mem_spectrum] at hmem
    rcases hmem with ⟨i, a, he⟩
    have hinit := congr_arg Fin.init he
    simp only [init_kp1merAt] at hinit
    have heq_kmer :
        kmerAt k (X i) ⟨a.val, by omega⟩ = kmerAt k (X i₀) ⟨a₀ + b, by omega⟩ :=
      hinit.trans hkb
    have hinj : (i, (⟨a.val, by omega⟩ : Fin (n + 1 - k))) = (i₀, ⟨a₀ + b, by omega⟩) :=
      noRepeatedKmers_iff.mp hnr heq_kmer
    have hi : i = i₀ := congr_arg Prod.fst hinj
    have ha_val : a.val = a₀ + b := congr_arg (fun p ↦ p.2.val) hinj
    have htail := congr_arg Fin.tail he
    simp only [tail_kp1merAt] at htail
    subst hi
    have hab1 : a₀ + (b + 1) ≤ n - k := by have := a.isLt; omega
    refine ⟨hab1, ?_⟩
    rw [← htail]
    congr 2
    omega

/-- When $1 \le k < n$ and $\mathcal{X}$ has no repeated $k$-mers across or within its sequences
(`NoRepeatedKmers k X`), the $(k+1)$-mer spectrum $\mathcal{Y}(\mathcal{X})$ uniquely reconstructs
$\mathcal{X}$ up to relabeling (`main.tex` lines 392–394). -/
theorem reconstructs_of_noRepeatedKmers {m n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {X : SeqEnsemble m n} (hnr : NoRepeatedKmers k X) : Reconstructs k X := by
  rw [reconstructs_iff]
  intro X' hspec
  have hex : ∀ r : Fin m, ∃ i : Fin m, X' r = X i := by
    intro r
    have hmem0 : kp1merAt k (X' r) ⟨0, by omega⟩ ∈ spectrum k X := by
      rw [← hspec, mem_spectrum]
      exact ⟨r, ⟨0, by omega⟩, rfl⟩
    rw [mem_spectrum] at hmem0
    rcases hmem0 with ⟨i₀, a₀, he0⟩
    have hinit0 : kmerAt k (X' r) ⟨0, by omega⟩ = kmerAt k (X i₀) ⟨a₀.val, by omega⟩ := by
      simpa using (congr_arg Fin.init he0).symm
    obtain ⟨hlast, _⟩ := kmerAt_step_of_noRepeatedKmers hkn hnr hspec r i₀ a₀.val (n - k) le_rfl
      (by omega) hinit0
    have ha₀_zero : a₀.val = 0 := by omega
    refine ⟨i₀, eq_of_forall_kmerAt_eq hk (by omega) fun b ↦ ?_⟩
    obtain ⟨_, hb⟩ := kmerAt_step_of_noRepeatedKmers hkn hnr hspec r i₀ a₀.val b.val (by omega)
      (by omega) hinit0
    simpa [ha₀_zero] using hb
  choose f hf using hex
  have hsurj : Function.Surjective f := by
    intro i
    have hmem : kp1merAt k (X i) ⟨0, by omega⟩ ∈ spectrum k X' := by
      rw [hspec, mem_spectrum]
      exact ⟨i, ⟨0, by omega⟩, rfl⟩
    rw [mem_spectrum] at hmem
    rcases hmem with ⟨r, b, he⟩
    have hinit := congr_arg Fin.init he
    simp only [init_kp1merAt, hf r] at hinit
    have hinj : (f r, (⟨b.val, by omega⟩ : Fin (n + 1 - k))) = (i, ⟨0, by omega⟩) :=
      noRepeatedKmers_iff.mp hnr hinit
    exact ⟨r, congr_arg Prod.fst hinj⟩
  have hbij : Function.Bijective f := Finite.surjective_iff_bijective.mp hsurj
  rw [sameUpToRelabeling_iff]
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  ext r s
  simp [hf r]

/-! ### 2. Coordinate-fixing and sequence-projection counting lemmas -/

/-- Fixing a finite set of coordinates `I : Finset (Fin n)` of a binary sequence `x : Seq n` to
prescribed values `g : Fin n → Bool` leaves exactly `2 ^ (n - I.card)` sequences. -/
theorem card_filter_forall_mem_eq {n : ℕ} (I : Finset (Fin n)) (g : Fin n → Bool) :
    (Finset.univ.filter fun x : Seq n ↦ ∀ r ∈ I, x r = g r).card = 2 ^ (n - I.card) := by
  classical
  let e : {x : Seq n // ∀ r ∈ I, x r = g r} ≃ ({r : Fin n // r ∉ I} → Bool) :=
    { toFun := fun x r ↦ x.1 r.1
      invFun := fun y ↦ ⟨fun r ↦ if hr : r ∈ I then g r else y ⟨r, hr⟩,
        fun r hr ↦ by simp [hr]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext r
        by_cases hr : r ∈ I
        · simp [hr, hx r hr]
        · simp [hr]
      right_inv := fun y ↦ by
        ext ⟨r, hr⟩
        simp [hr] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_coe] at hcard
  exact hcard

/-- For any window position `a : Fin (n + 1 - k)` and target $k$-mer `v : Seq k`, exactly
`2 ^ (n - k)` sequences `x : Seq n` satisfy `kmerAt k x a = v`. -/
theorem card_filter_kmerAt_eq {n k : ℕ} (a : Fin (n + 1 - k)) (v : Seq k) :
    (Finset.univ.filter fun x : Seq n ↦ kmerAt k x a = v).card = 2 ^ (n - k) := by
  classical
  let emb : Fin k ↪ Fin n :=
    ⟨fun r ↦ ⟨a.val + r.val, by omega⟩, fun r₁ r₂ h ↦ by
      ext
      have hv := congr_arg Fin.val h
      dsimp at hv
      omega⟩
  let I : Finset (Fin n) := Finset.univ.map emb
  have hI_card : I.card = k := by simp [I]
  let g : Fin n → Bool := fun r ↦
    if h : a.val ≤ r.val ∧ r.val < a.val + k then v ⟨r.val - a.val, by omega⟩ else false
  have hg : ∀ r : Fin k, g (emb r) = v r := by
    intro r
    change (if h : a.val ≤ a.val + r.val ∧ a.val + r.val < a.val + k
      then v ⟨a.val + r.val - a.val, by omega⟩ else false) = v r
    split_ifs with h
    · congr 1
      ext
      dsimp
      omega
    · exfalso
      apply h
      exact ⟨by omega, by omega⟩
  have hset : (Finset.univ.filter fun x : Seq n ↦ kmerAt k x a = v) =
      Finset.univ.filter fun x : Seq n ↦ ∀ r ∈ I, x r = g r := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, I, Finset.mem_map,
      forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro hx r
      rw [hg r]
      exact congr_fun hx r
    · intro hx
      ext r
      have hr := hx r
      rw [hg r] at hr
      exact hr
  rw [hset, card_filter_forall_mem_eq, hI_card]

/-- Projecting `sourceProb m n` onto a single sequence coordinate `i : Fin m`. -/
theorem sourceProb_single_seq {m n : ℕ} (i : Fin m) (P : Seq n → Prop) [DecidablePred P] :
    sourceProb m n {X | P (X i)} =
      ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n := by
  classical
  rw [sourceProb_eq_card_div]
  simp only [Set.mem_ofPred_eq]
  let e : {X : SeqEnsemble m n // P (X i)} ≃
      {x : Seq n // P x} × ({l : Fin m // l ≠ i} → Seq n) :=
    { toFun := fun X ↦ (⟨X.1 i, X.2⟩, fun l ↦ X.1 l.1)
      invFun := fun p ↦ ⟨fun l ↦ if h : l = i then p.1.1 else p.2 ⟨l, h⟩, by simp [p.1.2]⟩
      left_inv := fun ⟨X, hX⟩ ↦ by
        ext l r
        by_cases hl : l = i
        · subst hl; simp
        · simp [hl]
      right_inv := fun ⟨⟨x, hx⟩, y⟩ ↦ by
        ext
        · simp
        · rename_i l _
          simp [l.2] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype, Fintype.card_fun] at hcard
  have hcompl : Fintype.card {l : Fin m // l ≠ i} = m - 1 := by
    have hset : (Finset.univ.filter fun l : Fin m ↦ l ≠ i) = Finset.univ.erase i := by
      ext l
      simp
    rw [Fintype.card_of_subtype (Finset.univ.filter fun l : Fin m ↦ l ≠ i) (by simp), hset,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hm : 1 ≤ m := Fin.pos i
  have hsplit : (2 : ℝ) ^ (m * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ ((m - 1) * n) := by
    rw [← pow_add]
    congr 1
    calc m * n = (1 + (m - 1)) * n := by rw [Nat.add_sub_of_le hm]
      _ = n + (m - 1) * n := by ring
  have hEq : (Finset.univ.filter fun X : SeqEnsemble m n ↦ P (X i)).card =
      (Finset.univ.filter P).card * 2 ^ ((m - 1) * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
    simpa [hcompl, ← pow_mul, Nat.mul_comm] using hcard
  rw [hEq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsplit,
    mul_div_mul_right _ _ (by positivity)]

/-- Projecting `sourceProb m n` onto a pair of distinct sequence coordinates `i ≠ j` in `Fin m`. -/
theorem sourceProb_pair_seq {m n : ℕ} {i j : Fin m} (hij : i ≠ j)
    (P : Seq n → Seq n → Prop) [DecidablePred (fun p : Seq n × Seq n ↦ P p.1 p.2)] :
    sourceProb m n {X | P (X i) (X j)} =
      ((Finset.univ.filter fun p : Seq n × Seq n ↦ P p.1 p.2).card : ℝ) /
        (2 : ℝ) ^ (2 * n) := by
  classical
  rw [sourceProb_eq_card_div]
  simp only [Set.mem_ofPred_eq]
  let e : {X : SeqEnsemble m n // P (X i) (X j)} ≃
      {p : Seq n × Seq n // P p.1 p.2} × ({l : Fin m // l ≠ i ∧ l ≠ j} → Seq n) :=
    { toFun := fun X ↦ (⟨(X.1 i, X.1 j), X.2⟩, fun l ↦ X.1 l.1)
      invFun := fun q ↦
        ⟨fun l ↦ if hi : l = i then q.1.1.1 else if hj : l = j then q.1.1.2 else q.2 ⟨l, hi, hj⟩,
          by simp [hij.symm, q.1.2]⟩
      left_inv := fun ⟨X, hX⟩ ↦ by
        ext l r
        by_cases hi : l = i
        · subst hi; simp
        · by_cases hj : l = j
          · subst hj; simp [hi]
          · simp [hi, hj]
      right_inv := fun ⟨⟨⟨x, y⟩, hxy⟩, z⟩ ↦ by
        ext
        · simp
        · simp [hij.symm]
        · rename_i l _
          simp [l.2.1, l.2.2] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype, Fintype.card_fun] at hcard
  have hcompl : Fintype.card {l : Fin m // l ≠ i ∧ l ≠ j} = m - 2 := by
    have hset : (Finset.univ.filter fun l : Fin m ↦ l ≠ i ∧ l ≠ j) =
        (Finset.univ.erase i).erase j := by
      ext l
      simp [and_comm]
    rw [Fintype.card_of_subtype (Finset.univ.filter fun l : Fin m ↦ l ≠ i ∧ l ≠ j)
      (by simp), hset,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hm2 : 2 ≤ m := by
    have hcard_ge : ({i, j} : Finset (Fin m)).card ≤ Fintype.card (Fin m) :=
      Finset.card_le_univ _
    rw [Finset.card_pair hij, Fintype.card_fin] at hcard_ge
    exact hcard_ge
  have hsplit : (2 : ℝ) ^ (m * n) = (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ ((m - 2) * n) := by
    rw [← pow_add]
    congr 1
    calc m * n = (2 + (m - 2)) * n := by rw [Nat.add_sub_of_le hm2]
      _ = 2 * n + (m - 2) * n := by ring
  have hEq : (Finset.univ.filter fun X : SeqEnsemble m n ↦ P (X i) (X j)).card =
      (Finset.univ.filter fun p : Seq n × Seq n ↦ P p.1 p.2).card *
        2 ^ ((m - 2) * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
    simpa [hcompl, ← pow_mul, Nat.mul_comm] using hcard
  rw [hEq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsplit,
    mul_div_mul_right _ _ (by positivity)]

/-! ### 3. Inter-sequence and intra-sequence $k$-mer collision probabilities -/

/-- For two distinct sequences $i \ne j$ and any window indices $a, b \in \mathrm{Fin}(n + 1 - k)$,
$\Pr(\mathbf{x}_i(a) = \mathbf{x}_j(b)) = 2^{-k}$ (`main.tex` line 407). -/
theorem sourceProb_kmerAt_eq_of_ne {m n k : ℕ} {i j : Fin m} (hij : i ≠ j)
    (a b : Fin (n + 1 - k)) :
    sourceProb m n {X | kmerAt k (X i) a = kmerAt k (X j) b} = ((2 : ℝ) ^ k)⁻¹ := by
  have hkn : k ≤ n := by have := a.isLt; omega
  rw [sourceProb_pair_seq hij (fun x y ↦ kmerAt k x a = kmerAt k y b)]
  have hcount : (Finset.univ.filter fun p : Seq n × Seq n ↦
      kmerAt k p.1 a = kmerAt k p.2 b).card = 2 ^ n * 2 ^ (n - k) := by
    have h1 : (Finset.univ.filter fun p : Seq n × Seq n ↦
        kmerAt k p.1 a = kmerAt k p.2 b).card =
        ∑ y : Seq n, (Finset.univ.filter fun x : Seq n ↦ kmerAt k x a = kmerAt k y b).card := by
      simp only [Finset.card_filter]
      rw [← Finset.univ_product_univ, Finset.sum_product_right]
    rw [h1]
    simp_rw [card_filter_kmerAt_eq a, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
  rw [hcount]
  push_cast
  have hpow : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * ((2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k) := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel hkn, two_mul]
  rw [hpow]
  have hpos1 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpos2 : (2 : ℝ) ^ (n - k) ≠ 0 := by positivity
  field_simp [hpos1, hpos2]

/-- For any sequence $i \in \mathrm{Fin}\ m$ and distinct window indices $a \ne b$ in
$\mathrm{Fin}(n + 1 - k)$ (including overlapping windows $|b - a| < k$),
$\Pr(\mathbf{x}_i(a) = \mathbf{x}_i(b)) = 2^{-k}$ (`main.tex` line 417). -/
theorem sourceProb_kmerAt_self_eq_of_ne {m n k : ℕ} (i : Fin m)
    {a b : Fin (n + 1 - k)} (hab : a ≠ b) :
    sourceProb m n {X | kmerAt k (X i) a = kmerAt k (X i) b} = ((2 : ℝ) ^ k)⁻¹ := by
  have hkn : k ≤ n := by have := a.isLt; omega
  rw [sourceProb_single_seq i (fun x ↦ kmerAt k x a = kmerAt k x b)]
  have hcard : (Finset.univ.filter fun x : Seq n ↦ kmerAt k x a = kmerAt k x b).card =
      2 ^ (n - k) :=
    Tuple.card_filter_subwordAt_eq_of_ne (α := Bool) hab
  rw [hcard]
  push_cast
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [hpow]
  have hpos : (2 : ℝ) ^ (n - k) ≠ 0 := by positivity
  field_simp [hpos]

/-! ### 4. Finite-$(m, n, k)$ union bounds on repeat events -/

/-- General finite union bound for `sourceProb m n` over a `Finset`. -/
theorem sourceProb_biUnion_le {m n : ℕ} {ι : Type*} (s : Finset ι)
    (E : ι → Set (SeqEnsemble m n)) :
    sourceProb m n (⋃ x ∈ s, E x) ≤ ∑ x ∈ s, sourceProb m n (E x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (sourceProb_union_le m n _ _).trans (add_le_add_right ih _)

/-- Finite-$(m, n, k)$ union bound for event $\mathcal{A}$ (`main.tex` lines 500–501):
for $k \ge 1$, $\Pr(\mathcal{A}) \le m n^2 2^{-k}$. -/
theorem sourceProb_eventA_le (m n k : ℕ) (hk : 1 ≤ k) :
    sourceProb m n (eventA m n k) ≤ (m : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ k)⁻¹ := by
  by_cases hkn : k ≤ n
  · let S : Finset (Fin m × Fin (n + 1 - k) × Fin (n + 1 - k)) :=
      Finset.univ.filter fun p ↦ p.2.1 ≠ p.2.2
    have hsub : eventA m n k ⊆ ⋃ p ∈ S, {X | kmerAt k (X p.1) p.2.1 = kmerAt k (X p.1) p.2.2} := by
      intro X hX
      rw [mem_eventA] at hX
      rcases hX with ⟨i, a, b, hab, heq⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, a, b), hab⟩) heq
    calc sourceProb m n (eventA m n k)
        ≤ sourceProb m n (⋃ p ∈ S, {X | kmerAt k (X p.1) p.2.1 = kmerAt k (X p.1) p.2.2}) :=
          sourceProb_mono hsub
      _ ≤ ∑ p ∈ S, sourceProb m n {X | kmerAt k (X p.1) p.2.1 = kmerAt k (X p.1) p.2.2} :=
          sourceProb_biUnion_le S _
      _ = ∑ _p ∈ S, ((2 : ℝ) ^ k)⁻¹ := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          exact sourceProb_kmerAt_self_eq_of_ne p.1 (Finset.mem_filter.mp hp).2
      _ = (S.card : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by simp
      _ ≤ (m : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ k)⁻¹ := by
          gcongr
          have hcard : S.card ≤ m * n ^ 2 := by
            have hle1 : S.card ≤ Fintype.card (Fin m × Fin (n + 1 - k) × Fin (n + 1 - k)) :=
              Finset.card_le_univ S
            rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle1
            have hn' : n + 1 - k ≤ n := by omega
            calc S.card ≤ m * ((n + 1 - k) * (n + 1 - k)) := hle1
              _ ≤ m * (n * n) := Nat.mul_le_mul_left m (Nat.mul_le_mul hn' hn')
              _ = m * n ^ 2 := by ring
          exact_mod_cast hcard
  · have hemp : eventA m n k = ∅ := by
      ext X
      simp only [mem_eventA, Set.mem_empty_iff_false, iff_false, not_exists]
      intro i a
      exact Fin.elim0 (Fin.cast (by omega) a)
    rw [hemp, sourceProb_empty]
    positivity

/-- Finite-$(m, n, k)$ union bound for the event of any inter-sequence or intra-sequence repeated
$k$-mer (`main.tex` line 424): for $k \ge 1$,
$\Pr(\mathrm{hasRepeatEvent}) \le (m^2 n^2 + m n^2) 2^{-k}$. -/
theorem sourceProb_hasRepeatEvent_le (m n k : ℕ) (hk : 1 ≤ k) :
    sourceProb m n (hasRepeatEvent m n k) ≤
      ((m : ℝ) ^ 2 * (n : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) ^ 2) * ((2 : ℝ) ^ k)⁻¹ := by
  by_cases hkn : k ≤ n
  · let S_inter : Finset ((Fin m × Fin m) × (Fin (n + 1 - k) × Fin (n + 1 - k))) :=
      Finset.univ.filter fun p ↦ p.1.1 ≠ p.1.2
    have hsub : hasRepeatEvent m n k ⊆
        (⋃ p ∈ S_inter, {X | kmerAt k (X p.1.1) p.2.1 = kmerAt k (X p.1.2) p.2.2}) ∪
          eventA m n k := by
      intro X hX
      rw [mem_hasRepeatEvent, noRepeatedKmers_iff, Function.Injective] at hX
      push Not at hX
      rcases hX with ⟨⟨i, a⟩, ⟨j, b⟩, heq, hne⟩
      by_cases hij : i = j
      · subst hij
        right
        exact mem_eventA.mpr ⟨i, a, b, fun hab ↦ hne (Prod.ext rfl hab), heq⟩
      · left
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ ((i, j), (a, b)), hij⟩) heq
    have hinter : sourceProb m n
        (⋃ p ∈ S_inter, {X | kmerAt k (X p.1.1) p.2.1 = kmerAt k (X p.1.2) p.2.2}) ≤
        (m : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ k)⁻¹ := by
      calc sourceProb m n
            (⋃ p ∈ S_inter, {X | kmerAt k (X p.1.1) p.2.1 = kmerAt k (X p.1.2) p.2.2})
          ≤ ∑ p ∈ S_inter,
              sourceProb m n {X | kmerAt k (X p.1.1) p.2.1 = kmerAt k (X p.1.2) p.2.2} :=
            sourceProb_biUnion_le S_inter _
        _ = ∑ _p ∈ S_inter, ((2 : ℝ) ^ k)⁻¹ := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            exact sourceProb_kmerAt_eq_of_ne (Finset.mem_filter.mp hp).2 p.2.1 p.2.2
        _ = (S_inter.card : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by simp
        _ ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ k)⁻¹ := by
            gcongr
            have hcard : S_inter.card ≤ m ^ 2 * n ^ 2 := by
              have hle1 : S_inter.card ≤
                  Fintype.card ((Fin m × Fin m) × (Fin (n + 1 - k) × Fin (n + 1 - k))) :=
                Finset.card_le_univ S_inter
              rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
                Fintype.card_fin] at hle1
              have hn' : n + 1 - k ≤ n := by omega
              calc S_inter.card ≤ (m * m) * ((n + 1 - k) * (n + 1 - k)) := hle1
                _ ≤ (m * m) * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn' hn')
                _ = m ^ 2 * n ^ 2 := by ring
            exact_mod_cast hcard
    calc sourceProb m n (hasRepeatEvent m n k)
        ≤ sourceProb m n
            ((⋃ p ∈ S_inter, {X | kmerAt k (X p.1.1) p.2.1 = kmerAt k (X p.1.2) p.2.2}) ∪
              eventA m n k) := sourceProb_mono hsub
      _ ≤ sourceProb m n
            (⋃ p ∈ S_inter, {X | kmerAt k (X p.1.1) p.2.1 = kmerAt k (X p.1.2) p.2.2}) +
            sourceProb m n (eventA m n k) := sourceProb_union_le m n _ _
      _ ≤ (m : ℝ) ^ 2 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ k)⁻¹ +
            (m : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ k)⁻¹ :=
          add_le_add hinter (sourceProb_eventA_le m n k hk)
      _ = ((m : ℝ) ^ 2 * (n : ℝ) ^ 2 + (m : ℝ) * (n : ℝ) ^ 2) * ((2 : ℝ) ^ k)⁻¹ := by ring
  · have hemp : hasRepeatEvent m n k = ∅ := by
      ext X
      simp only [mem_hasRepeatEvent, noRepeatedKmers_iff, Set.mem_empty_iff_false, iff_false,
        not_not]
      intro p
      exact Fin.elim0 (Fin.cast (by omega) p.2)
    rw [hemp, sourceProb_empty]
    positivity

/-- Finite-$(m, n, k)$ union bound for event $\mathcal{C}$ (`main.tex` line 511):
for $k \ge 1$, $\Pr(\mathcal{C}) \le 2 m^2 n 2^{-k}$. -/
theorem sourceProb_eventC_le (m n k : ℕ) (hk : 1 ≤ k) :
    sourceProb m n (eventC m n k) ≤ 2 * (m : ℝ) ^ 2 * (n : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
  by_cases hkn : k ≤ n
  · let a0 : Fin (n + 1 - k) := ⟨0, by omega⟩
    let an : Fin (n + 1 - k) := ⟨n - k, by omega⟩
    let S0 : Finset (Fin m × Fin m × Fin (n + 1 - k)) :=
      Finset.univ.filter fun p ↦ a0 ≠ p.2.2 ∨ p.1 ≠ p.2.1
    let Sn : Finset (Fin m × Fin m × Fin (n + 1 - k)) :=
      Finset.univ.filter fun p ↦ an ≠ p.2.2 ∨ p.1 ≠ p.2.1
    have hbound : ∀ (a_end : Fin (n + 1 - k))
        (S : Finset (Fin m × Fin m × Fin (n + 1 - k))),
        (∀ p ∈ S, a_end ≠ p.2.2 ∨ p.1 ≠ p.2.1) →
        sourceProb m n (⋃ p ∈ S, {X | kmerAt k (X p.1) a_end = kmerAt k (X p.2.1) p.2.2}) ≤
          (m : ℝ) ^ 2 * (n : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
      intro a_end S hS
      calc sourceProb m n (⋃ p ∈ S, {X | kmerAt k (X p.1) a_end = kmerAt k (X p.2.1) p.2.2})
          ≤ ∑ p ∈ S, sourceProb m n {X | kmerAt k (X p.1) a_end = kmerAt k (X p.2.1) p.2.2} :=
            sourceProb_biUnion_le S _
        _ = ∑ _p ∈ S, ((2 : ℝ) ^ k)⁻¹ := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            by_cases hij : p.1 = p.2.1
            · rcases hS p hp with hne | hne
              · rw [← hij]
                exact sourceProb_kmerAt_self_eq_of_ne p.1 hne
              · exact (hne hij).elim
            · exact sourceProb_kmerAt_eq_of_ne hij a_end p.2.2
        _ = (S.card : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by simp
        _ ≤ (m : ℝ) ^ 2 * (n : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
            gcongr
            have hcard : S.card ≤ m ^ 2 * n := by
              have hle1 : S.card ≤ Fintype.card (Fin m × Fin m × Fin (n + 1 - k)) :=
                Finset.card_le_univ S
              rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle1
              have hn' : n + 1 - k ≤ n := by omega
              calc S.card ≤ m * (m * (n + 1 - k)) := hle1
                _ ≤ m * (m * n) := Nat.mul_le_mul_left m (Nat.mul_le_mul_left m hn')
                _ = m ^ 2 * n := by ring
            exact_mod_cast hcard
    have hsub : eventC m n k ⊆
        (⋃ p ∈ S0, {X | kmerAt k (X p.1) a0 = kmerAt k (X p.2.1) p.2.2}) ∪
        (⋃ p ∈ Sn, {X | kmerAt k (X p.1) an = kmerAt k (X p.2.1) p.2.2}) := by
      intro X hX
      rw [mem_eventC] at hX
      rcases hX with ⟨_, i, j, a, hcond, heq⟩ | ⟨_, i, j, a, hcond, heq⟩
      · left
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j, a), hcond⟩) heq
      · right
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j, a), hcond⟩) heq
    calc sourceProb m n (eventC m n k)
        ≤ sourceProb m n
            ((⋃ p ∈ S0, {X | kmerAt k (X p.1) a0 = kmerAt k (X p.2.1) p.2.2}) ∪
              (⋃ p ∈ Sn, {X | kmerAt k (X p.1) an = kmerAt k (X p.2.1) p.2.2})) :=
          sourceProb_mono hsub
      _ ≤ sourceProb m n (⋃ p ∈ S0, {X | kmerAt k (X p.1) a0 = kmerAt k (X p.2.1) p.2.2}) +
            sourceProb m n (⋃ p ∈ Sn, {X | kmerAt k (X p.1) an = kmerAt k (X p.2.1) p.2.2}) :=
          sourceProb_union_le m n _ _
      _ ≤ (m : ℝ) ^ 2 * (n : ℝ) * ((2 : ℝ) ^ k)⁻¹ +
            (m : ℝ) ^ 2 * (n : ℝ) * ((2 : ℝ) ^ k)⁻¹ :=
          add_le_add (hbound a0 S0 fun _ hp ↦ (Finset.mem_filter.mp hp).2)
            (hbound an Sn fun _ hp ↦ (Finset.mem_filter.mp hp).2)
      _ = 2 * (m : ℝ) ^ 2 * (n : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by ring
  · have hemp : eventC m n k = ∅ := by
      ext X
      simp [eventC_def, hkn]
    rw [hemp, sourceProb_empty]
    positivity

/-- Finite-$(m, n, k)$ union bound for event $\mathcal{D}$ (`main.tex` line 512):
for $k \ge 1$, $\Pr(\mathcal{D}) \le m^2 n 2^{-k}$. -/
theorem sourceProb_eventD_le (m n k : ℕ) (hk : 1 ≤ k) :
    sourceProb m n (eventD m n k) ≤ (m : ℝ) ^ 2 * (n : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
  by_cases hkn : k ≤ n
  · let S : Finset (Fin m × Fin m × Fin (n + 1 - k)) :=
      Finset.univ.filter fun p ↦ p.1 ≠ p.2.1
    have hsub : eventD m n k ⊆
        ⋃ p ∈ S, {X | kmerAt k (X p.1) p.2.2 = kmerAt k (X p.2.1) p.2.2} := by
      intro X hX
      rw [mem_eventD] at hX
      rcases hX with ⟨i, j, a, hij, heq⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j, a), hij⟩) heq
    calc sourceProb m n (eventD m n k)
        ≤ sourceProb m n (⋃ p ∈ S, {X | kmerAt k (X p.1) p.2.2 = kmerAt k (X p.2.1) p.2.2}) :=
          sourceProb_mono hsub
      _ ≤ ∑ p ∈ S, sourceProb m n {X | kmerAt k (X p.1) p.2.2 = kmerAt k (X p.2.1) p.2.2} :=
          sourceProb_biUnion_le S _
      _ = ∑ _p ∈ S, ((2 : ℝ) ^ k)⁻¹ := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          exact sourceProb_kmerAt_eq_of_ne (Finset.mem_filter.mp hp).2 p.2.2 p.2.2
      _ = (S.card : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by simp
      _ ≤ (m : ℝ) ^ 2 * (n : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
          gcongr
          have hcard : S.card ≤ m ^ 2 * n := by
            have hle1 : S.card ≤ Fintype.card (Fin m × Fin m × Fin (n + 1 - k)) :=
              Finset.card_le_univ S
            rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle1
            have hn' : n + 1 - k ≤ n := by omega
            calc S.card ≤ m * (m * (n + 1 - k)) := hle1
              _ ≤ m * (m * n) := Nat.mul_le_mul_left m (Nat.mul_le_mul_left m hn')
              _ = m ^ 2 * n := by ring
          exact_mod_cast hcard
  · have hemp : eventD m n k = ∅ := by
      ext X
      simp only [mem_eventD, Set.mem_empty_iff_false, iff_false, not_exists]
      intro i j a
      exact Fin.elim0 (Fin.cast (by omega) a)
    rw [hemp, sourceProb_empty]
    positivity

/-! ### 5. Lemma 1 and asymptotic repeat bounds -/

/-- Asymptotic convergence of $\Pr(\mathrm{hasRepeatEvent}) \to 0$ when $\beta > 2\alpha + 2$
(`main.tex` lines 422–426). -/
theorem tendsto_sourceProb_hasRepeatEvent_zero {α β : ℝ} (hα : 0 < α)
    (hβ : 2 * α + 2 < β) :
    Tendsto
      (fun n : ℕ ↦ sourceProb (mSeq α n) n (hasRepeatEvent (mSeq α n) n (kSeq β n)))
      atTop (nhds 0) := by
  have hβ_pos : 0 < β := by linarith
  have h_tendsto : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) ^ (2 * α + 2 - β)) atTop (nhds 0) := by
    simpa using (tendsto_natCast_rpow_neg_zero (by linarith : 2 * α + 2 - β < 0)).const_mul 4
  refine squeeze_zero' (Eventually.of_forall fun n ↦ sourceProb_nonneg _ _ _) ?_ h_tendsto
  filter_upwards [eventually_ge_atTop 1, eventually_two_le_kSeq_and_lt hβ_pos] with n hn ⟨hk2, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm : (mSeq α n : ℝ) ≤ (n : ℝ) ^ α := mSeq_le_rpow α n
  have hm1 : (mSeq α n : ℝ) ≤ (mSeq α n : ℝ) ^ 2 := by
    have hm_ge : (1 : ℝ) ≤ (mSeq α n : ℝ) := by
      exact_mod_cast one_le_mSeq hα.le hn
    nlinarith
  have hk : ((2 : ℝ) ^ (kSeq β n))⁻¹ ≤ 2 * (n : ℝ) ^ (-β) := two_pow_kSeq_inv_le hn
  calc sourceProb (mSeq α n) n (hasRepeatEvent (mSeq α n) n (kSeq β n))
      ≤ ((mSeq α n : ℝ) ^ 2 * (n : ℝ) ^ 2 + (mSeq α n : ℝ) * (n : ℝ) ^ 2) *
          ((2 : ℝ) ^ (kSeq β n))⁻¹ := sourceProb_hasRepeatEvent_le _ _ _ (by omega)
    _ ≤ (2 * ((n : ℝ) ^ α) ^ 2 * (n : ℝ) ^ 2) * (2 * (n : ℝ) ^ (-β)) := by
        refine mul_le_mul ?_ hk (by positivity) (by positivity)
        have hsq : (mSeq α n : ℝ) ^ 2 ≤ ((n : ℝ) ^ α) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hm 2
        nlinarith [sq_nonneg (n : ℝ)]
    _ = 4 * (n : ℝ) ^ (2 * α + 2 - β) := by
        have hr1 : ((n : ℝ) ^ α) ^ 2 = (n : ℝ) ^ (2 * α) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ α) 2, ← Real.rpow_mul hn_pos.le]
          ring_nf
        have hr2 : (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) := (Real.rpow_two (n : ℝ)).symm
        rw [hr1, hr2]
        calc 2 * (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (2 : ℝ) * (2 * (n : ℝ) ^ (-β))
            = 4 * ((n : ℝ) ^ (2 * α) * (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-β)) := by ring
          _ = 4 * (n : ℝ) ^ (2 * α + 2 - β) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              ring_nf

/-- Repeat-free asymptotic probability (`\label{lem:norepeat}`, `main.tex` lines 398–400): if
$\beta > 2\alpha + 2$ (with $\alpha > 0$), then with probability tending to $1$ as $n \to \infty$,
there are no repeated $k$-mers across or within $\mathbf{x}_1, \dots, \mathbf{x}_m$. -/
theorem lemma_norepeat {α β : ℝ} (hα : 0 < α) (hβ : 2 * α + 2 < β) :
    Tendsto
      (fun n : ℕ ↦ sourceProb (mSeq α n) n {X | NoRepeatedKmers (kSeq β n) X})
      atTop (nhds 1) := by
  have hcompl : ∀ n : ℕ,
      sourceProb (mSeq α n) n {X | NoRepeatedKmers (kSeq β n) X} =
        1 - sourceProb (mSeq α n) n (hasRepeatEvent (mSeq α n) n (kSeq β n)) := by
    intro n
    have hset : ({X : SeqEnsemble (mSeq α n) n | NoRepeatedKmers (kSeq β n) X} : Set _) =
        (hasRepeatEvent (mSeq α n) n (kSeq β n))ᶜ := by
      ext X
      simp
    rw [hset, sourceProb_compl]
  simp_rw [hcompl]
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  simpa using h1.sub (tendsto_sourceProb_hasRepeatEvent_zero hα hβ)

/-- Every pair $(\alpha, \beta)$ with $\alpha > 0$ and $\beta > 2\alpha + 2$ lies in the
feasibility region $\mathcal{F}$ (via repeat-free reconstruction, `main.tex` lines 393,
398–400). -/
theorem isFeasiblePair_of_two_mul_add_two_lt {α β : ℝ} (hα : 0 < α) (hβ : 2 * α + 2 < β) :
    IsFeasiblePair α β := by
  have hβ_pos : 0 < β := by linarith
  rw [isFeasiblePair_iff]
  refine ⟨hα, hβ_pos, (tendsto_reconstructs_one_iff_tendsto_errorEvent_zero α β).mpr ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun n ↦ sourceProb_nonneg _ _ _) ?_
    (tendsto_sourceProb_hasRepeatEvent_zero hα hβ)
  filter_upwards [eventually_two_le_kSeq_and_lt hβ_pos] with n ⟨hk2, hkn⟩
  apply sourceProb_mono
  intro X hX
  rw [mem_hasRepeatEvent]
  intro hnr
  rw [mem_errorEvent] at hX
  exact hX (reconstructs_of_noRepeatedKmers (by omega) hkn hnr)

/-- For $\alpha > 0$ and $\beta > \alpha + 2$, $\Pr(\mathcal{A}) \to 0$ as $n \to \infty$
(`main.tex` line 504). -/
theorem tendsto_sourceProb_eventA_zero {α β : ℝ} (hα : 0 < α) (hβ : α + 2 < β) :
    Tendsto
      (fun n : ℕ ↦ sourceProb (mSeq α n) n (eventA (mSeq α n) n (kSeq β n)))
      atTop (nhds 0) := by
  have hβ_pos : 0 < β := by linarith
  have h_tendsto : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (α + 2 - β)) atTop (nhds 0) := by
    simpa using (tendsto_natCast_rpow_neg_zero (by linarith : α + 2 - β < 0)).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun n ↦ sourceProb_nonneg _ _ _) ?_ h_tendsto
  filter_upwards [eventually_ge_atTop 1, eventually_two_le_kSeq_and_lt hβ_pos] with n hn ⟨hk2, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc sourceProb (mSeq α n) n (eventA (mSeq α n) n (kSeq β n))
      ≤ (mSeq α n : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (kSeq β n))⁻¹ :=
        sourceProb_eventA_le _ _ _ (by omega)
    _ ≤ ((n : ℝ) ^ α * (n : ℝ) ^ 2) * (2 * (n : ℝ) ^ (-β)) := by
        refine mul_le_mul ?_ (two_pow_kSeq_inv_le hn) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mSeq_le_rpow α n) (by positivity)
    _ = 2 * (n : ℝ) ^ (α + 2 - β) := by
        rw [← Real.rpow_two (n : ℝ)]
        calc (n : ℝ) ^ α * (n : ℝ) ^ (2 : ℝ) * (2 * (n : ℝ) ^ (-β))
            = 2 * ((n : ℝ) ^ α * (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-β)) := by ring
          _ = 2 * (n : ℝ) ^ (α + 2 - β) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              ring_nf

/-- For $\alpha > 0$ and $\beta > 2\alpha + 1$, $\Pr(\mathcal{C}) \to 0$ as $n \to \infty$
(`main.tex` line 511, 516). -/
theorem tendsto_sourceProb_eventC_zero {α β : ℝ} (hα : 0 < α) (hβ : 2 * α + 1 < β) :
    Tendsto
      (fun n : ℕ ↦ sourceProb (mSeq α n) n (eventC (mSeq α n) n (kSeq β n)))
      atTop (nhds 0) := by
  have hβ_pos : 0 < β := by linarith
  have h_tendsto : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) ^ (2 * α + 1 - β)) atTop (nhds 0) := by
    simpa using (tendsto_natCast_rpow_neg_zero (by linarith : 2 * α + 1 - β < 0)).const_mul 4
  refine squeeze_zero' (Eventually.of_forall fun n ↦ sourceProb_nonneg _ _ _) ?_ h_tendsto
  filter_upwards [eventually_ge_atTop 1, eventually_two_le_kSeq_and_lt hβ_pos] with n hn ⟨hk2, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq : (mSeq α n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * α) := by
    calc (mSeq α n : ℝ) ^ 2 ≤ ((n : ℝ) ^ α) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mSeq_le_rpow α n) 2
      _ = (n : ℝ) ^ (2 * α) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ α) 2, ← Real.rpow_mul hn_pos.le]
          ring_nf
  calc sourceProb (mSeq α n) n (eventC (mSeq α n) n (kSeq β n))
      ≤ 2 * (mSeq α n : ℝ) ^ 2 * (n : ℝ) * ((2 : ℝ) ^ (kSeq β n))⁻¹ :=
        sourceProb_eventC_le _ _ _ (by omega)
    _ ≤ (2 * (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (1 : ℝ)) * (2 * (n : ℝ) ^ (-β)) := by
        rw [Real.rpow_one]
        refine mul_le_mul ?_ (two_pow_kSeq_inv_le hn) (by positivity) (by positivity)
        nlinarith
    _ = 4 * (n : ℝ) ^ (2 * α + 1 - β) := by
        calc 2 * (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (1 : ℝ) * (2 * (n : ℝ) ^ (-β))
            = 4 * ((n : ℝ) ^ (2 * α) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-β)) := by ring
          _ = 4 * (n : ℝ) ^ (2 * α + 1 - β) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              ring_nf

/-- For $\alpha > 0$ and $\beta > 2\alpha + 1$, $\Pr(\mathcal{D}) \to 0$ as $n \to \infty$
(`main.tex` line 512, 516). -/
theorem tendsto_sourceProb_eventD_zero {α β : ℝ} (hα : 0 < α) (hβ : 2 * α + 1 < β) :
    Tendsto
      (fun n : ℕ ↦ sourceProb (mSeq α n) n (eventD (mSeq α n) n (kSeq β n)))
      atTop (nhds 0) := by
  have hβ_pos : 0 < β := by linarith
  have h_tendsto : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (2 * α + 1 - β)) atTop (nhds 0) := by
    simpa using (tendsto_natCast_rpow_neg_zero (by linarith : 2 * α + 1 - β < 0)).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun n ↦ sourceProb_nonneg _ _ _) ?_ h_tendsto
  filter_upwards [eventually_ge_atTop 1, eventually_two_le_kSeq_and_lt hβ_pos] with n hn ⟨hk2, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq : (mSeq α n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * α) := by
    calc (mSeq α n : ℝ) ^ 2 ≤ ((n : ℝ) ^ α) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mSeq_le_rpow α n) 2
      _ = (n : ℝ) ^ (2 * α) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ α) 2, ← Real.rpow_mul hn_pos.le]
          ring_nf
  calc sourceProb (mSeq α n) n (eventD (mSeq α n) n (kSeq β n))
      ≤ (mSeq α n : ℝ) ^ 2 * (n : ℝ) * ((2 : ℝ) ^ (kSeq β n))⁻¹ :=
        sourceProb_eventD_le _ _ _ (by omega)
    _ ≤ ((n : ℝ) ^ (2 * α) * (n : ℝ) ^ (1 : ℝ)) * (2 * (n : ℝ) ^ (-β)) := by
        rw [Real.rpow_one]
        refine mul_le_mul ?_ (two_pow_kSeq_inv_le hn) (by positivity) (by positivity)
        nlinarith
    _ = 2 * (n : ℝ) ^ (2 * α + 1 - β) := by
        calc (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (1 : ℝ) * (2 * (n : ℝ) ^ (-β))
            = 2 * ((n : ℝ) ^ (2 * α) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-β)) := by ring
          _ = 2 * (n : ℝ) ^ (2 * α + 1 - β) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
              ring_nf

end Papers.arxiv_2305_05820
