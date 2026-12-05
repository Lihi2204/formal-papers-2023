module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Akina Kuperus, Natasha
   Morrison, Ashna Wright, "Improved Bounds for Cross-Sperner Systems", arXiv:2302.02516,
   https://arxiv.org/abs/2302.02516, DOI: https://doi.org/10.37236/11860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2302_02516.Defs

import Mathlib.Combinatorics.Colex
import Mathlib.Tactic

/-!
# Lower Bounds on the Cross-Sperner Product

This module proves the lower bounds on the maximum product $\pi(n, k)$ of family sizes in a
cross-Sperner $k$-tuple in $\mathcal{P}(\mathrm{Fin}\ n)$ using balanced partitions of $[n]$
into $k$ parts and colexicographic initial segments, together with the concrete $n = 6$, $k = 3$
construction.

## Main declarations

- `Papers.arxiv_2302_02516.maxCrossSpernerProd_ge_of_gt_mul_logb`: for $k \ge 2$ and
  $n > k \log_2 k + k$,
  $\pi(n, k) \ge \bigl((1/k - 2^{-\lfloor n/k \rfloor})(1 - 1/k)^{k-1}\bigr)^k 2^{kn}$.
- `Papers.arxiv_2302_02516.maxCrossSpernerProd_ge_of_pow_two`: when $k = 2^r \ge 2$ and
  $n \ge r k$, $\pi(n, k) \ge \bigl(\frac{1}{k}(1 - \frac{1}{k})^{k-1}\bigr)^k 2^{kn}$.
- `Papers.arxiv_2302_02516.maxCrossSpernerProd_ge_exp_eventually`: for every $k \ge 2$,
  $\pi(n, k) \ge (2^n / (e k))^k$ for all sufficiently large $n$.
- `Papers.arxiv_2302_02516.crossSpernerExample63`,
  `Papers.arxiv_2302_02516.isCrossSperner_crossSpernerExample63`,
  `Papers.arxiv_2302_02516.card_crossSpernerExample63`: concrete $n = 6$, $k = 3$ cross-Sperner
  triple of size $(8, 8, 8)$ (product $512$).

## Source correspondence

From `sperner20230201.tex` (arXiv:2302.02516):

- Section 1 / 3.1: `maxCrossSpernerProd_ge_exp_eventually`.
- Section 3.1: `maxCrossSpernerProd_ge_of_gt_mul_logb`.
- Section 3.1 (Remark after Lemma `lem:prodlower`): `maxCrossSpernerProd_ge_of_pow_two`.
- Section 3.1: `crossSpernerExample63`,
  `isCrossSperner_crossSpernerExample63`, `card_crossSpernerExample63`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02516

open Finset

section ProductLower

/-- Given a finite linear order `A` and `t ≤ 2 ^ #A`, there exists a downset `X ⊆ A.powerset`
(constructed as an initial segment of the colexicographic order on `Finset α`) of size `t`, so
that no member of `A.powerset \ X` is a subset of any member of `X`. -/
private lemma exists_colex_initSeg_card {α : Type*} [LinearOrder α] (A : Finset α)
    {t : ℕ} (ht : t ≤ 2 ^ #A) :
    ∃ X ⊆ A.powerset, #X = t ∧ ∀ Y ∈ A.powerset \ X, ∀ S ∈ X, ¬ Y ⊆ S := by
  set P := A.powerset
  have hPcard : #P = 2 ^ #A := card_powerset A
  let emb : Fin #P ↪o Colex (Finset α) :=
    (P.image toColex).orderEmbOfFin (by
      rw [card_image_of_injective _ toColex.injective])
  let X : Finset (Finset α) :=
    (univ.filter fun j : Fin #P ↦ j.val < t).image (fun j ↦ ofColex (emb j))
  have hXsub : X ⊆ P := by
    intro S hS
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    have hmem : emb j ∈ P.image toColex := orderEmbOfFin_mem _ _ j
    obtain ⟨T, hTP, hTeq⟩ := mem_image.mp hmem
    simpa [← hTeq] using hTP
  have hXcard : #X = t := by
    have hinj : Function.Injective (fun j : Fin #P ↦ ofColex (emb j)) :=
      ofColex.injective.comp emb.injective
    rw [card_image_of_injective _ hinj]
    have ht' : t ≤ #P := hPcard ▸ ht
    have hEq : (univ.filter fun j : Fin #P ↦ j.val < t) =
        (univ : Finset (Fin t)).image (Fin.castLE ht') := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hj
        exact ⟨⟨j.val, hj⟩, by ext; rfl⟩
      · rintro ⟨a, rfl⟩
        exact a.isLt
    rw [hEq, card_image_of_injective _ (Fin.castLE_injective ht'), card_univ, Fintype.card_fin]
  refine ⟨X, hXsub, hXcard, ?_⟩
  intro Y hY S hS hYS
  rw [mem_sdiff] at hY
  obtain ⟨jS, hjS, rfl⟩ := mem_image.mp hS
  rw [mem_filter] at hjS
  have hYmem : toColex Y ∈ P.image toColex := mem_image_of_mem toColex hY.1
  have hYrange : toColex Y ∈ Set.range emb := by
    rw [range_orderEmbOfFin]
    exact hYmem
  obtain ⟨jY, hjY⟩ := hYrange
  have hcolex : emb jY ≤ emb jS := by
    rw [hjY]
    exact Colex.toColex_le_toColex_of_subset hYS
  have hjle : jY ≤ jS := emb.le_iff_le.mp hcolex
  have hYinX : Y ∈ X := by
    refine mem_image.mpr ⟨jY, mem_filter.mpr ⟨mem_univ _, Nat.lt_of_le_of_lt hjle hjS.2⟩, ?_⟩
    rw [hjY, ofColex_toColex]
  exact hY.2 hYinX

/-- Given a partition of `Fin n` into `k` disjoint parts `A : Fin k → Finset (Fin n)` covering
`univ`, and downsets `X i ⊆ (A i).powerset` with `0 < #X i < 2 ^ #(A i)`, the family
$\mathcal{F}_i = \{F \subseteq [n] : F \cap A_i \in X_i,\ F \cap A_j \notin X_j\ (j \ne i)\}$
is cross-Sperner with exact size
$|\mathcal{F}_i| = |X_i| \prod_{j \ne i} (2^{|A_j|} - |X_j|)$. -/
private lemma exists_crossSperner_of_partition {n k : ℕ}
    (A : Fin k → Finset (Fin n))
    (hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hcover : ∀ x : Fin n, ∃ i : Fin k, x ∈ A i)
    (t : Fin k → ℕ)
    (ht_pos : ∀ i, 0 < t i)
    (ht_lt : ∀ i, t i < 2 ^ #(A i)) :
    ∃ F : Fin k → Finset (Finset (Fin n)),
      IsCrossSperner F ∧
      ∀ i, #(F i) = t i * ∏ j ∈ univ.erase i, (2 ^ #(A j) - t j) := by
  choose X hXsub hXcard hXdown using fun i ↦ exists_colex_initSeg_card (A i) (ht_lt i).le
  let Y : Fin k → Finset (Finset (Fin n)) := fun i ↦ (A i).powerset \ X i
  have hYcard : ∀ i, #(Y i) = 2 ^ #(A i) - t i := fun i ↦ by
    rw [card_sdiff_of_subset (hXsub i), card_powerset, hXcard i]
  let F : Fin k → Finset (Finset (Fin n)) := fun i ↦
    univ.filter fun S : Finset (Fin n) ↦
      S ∩ A i ∈ X i ∧ ∀ j, j ≠ i → S ∩ A j ∈ Y j
  have hFcard : ∀ i, #(F i) = t i * ∏ j ∈ univ.erase i, (2 ^ #(A j) - t j) := by
    intro i
    let choiceFam : Fin k → Finset (Finset (Fin n)) := fun j ↦ if j = i then X i else Y j
    let prodSet : Finset (∀ j : Fin k, Finset (Fin n)) := Fintype.piFinset choiceFam
    let phi : (∀ j : Fin k, Finset (Fin n)) → Finset (Fin n) :=
      fun f ↦ univ.biUnion f
    have hphi_inter : ∀ f ∈ prodSet, ∀ j, phi f ∩ A j = f j := by
      intro f hf j
      have hfsub : ∀ l, f l ⊆ A l := fun l ↦ by
        have hfl : f l ∈ choiceFam l := Fintype.mem_piFinset.mp hf l
        by_cases hli : l = i
        · subst hli; simp only [choiceFam, ↓reduceIte] at hfl
          exact mem_powerset.mp (hXsub l hfl)
        · simp only [choiceFam, hli, ↓reduceIte] at hfl
          exact mem_powerset.mp (sdiff_subset hfl)
      ext x
      simp only [phi, mem_inter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨l, hxl⟩, hxj⟩
        have hlj : l = j := by
          by_contra hne
          exact disjoint_left.mp (hdisj hne) (hfsub l hxl) hxj
        exact hlj ▸ hxl
      · intro hxj
        exact ⟨⟨j, hxj⟩, hfsub j hxj⟩
    have hEq : F i = prodSet.image phi := by
      ext S
      simp only [F, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨hSi, hSj⟩
        refine ⟨fun j ↦ S ∩ A j, Fintype.mem_piFinset.mpr fun j ↦ ?_, ?_⟩
        · by_cases hji : j = i
          · subst hji; simpa [choiceFam] using hSi
          · simpa [choiceFam, hji] using hSj j hji
        · ext x
          simp only [phi, mem_biUnion, mem_univ, true_and, mem_inter]
          exact ⟨fun ⟨j, hxS, _⟩ ↦ hxS, fun hxS ↦ by
            obtain ⟨j, hj⟩ := hcover x
            exact ⟨j, hxS, hj⟩⟩
      · rintro ⟨f, hf, rfl⟩
        refine ⟨?_, fun j hji ↦ ?_⟩
        · rw [hphi_inter f hf i]
          simpa [choiceFam] using Fintype.mem_piFinset.mp hf i
        · rw [hphi_inter f hf j]
          simpa [choiceFam, hji] using Fintype.mem_piFinset.mp hf j
    have hinj : Set.InjOn phi prodSet := by
      intro f₁ hf₁ f₂ hf₂ heq
      funext j
      rw [← hphi_inter f₁ hf₁ j, ← hphi_inter f₂ hf₂ j, heq]
    rw [hEq, card_image_of_injOn hinj, Fintype.card_piFinset,
      ← mul_prod_erase univ (fun j ↦ #(choiceFam j)) (mem_univ i)]
    have hi_term : #(choiceFam i) = t i := by simp [choiceFam, hXcard i]
    rw [hi_term]
    congr 1
    refine prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (mem_erase.mp hj).1
    simp [choiceFam, hji, hYcard j]
  refine ⟨F, isCrossSperner_def.mpr ⟨fun i ↦ ?_, ?_⟩, hFcard⟩
  · rw [← card_pos, hFcard i]
    refine Nat.mul_pos (ht_pos i) (Finset.prod_pos fun j _ ↦ Nat.sub_pos_of_lt (ht_lt j))
  · intro i j hij S hS T hT hST
    simp only [F, mem_filter, mem_univ, true_and] at hS hT
    have hSj : S ∩ A j ∈ Y j := hS.2 j hij.symm
    have hTj : T ∩ A j ∈ X j := hT.1
    exact hXdown j (S ∩ A j) hSj (T ∩ A j) hTj (inter_subset_inter_right hST)

/-- Balanced partition of `Fin n` into `k` parts (`k ≥ 1`) by residue modulo `k`, so every part
has size at least `n / k`. -/
private lemma exists_balanced_partition {n k : ℕ} (hk : 0 < k) :
    ∃ A : Fin k → Finset (Fin n),
      (Pairwise fun i j ↦ Disjoint (A i) (A j)) ∧
      (∀ x : Fin n, ∃ i : Fin k, x ∈ A i) ∧
      (∀ i : Fin k, n / k ≤ #(A i)) ∧
      ∑ i : Fin k, #(A i) = n := by
  let A : Fin k → Finset (Fin n) := fun i ↦ univ.filter fun x : Fin n ↦ x.val % k = i.val
  have hdisj : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
    intro i j hij
    rw [disjoint_left]
    intro x hxi hxj
    simp only [A, mem_filter, mem_univ, true_and] at hxi hxj
    exact hij (Fin.ext (by omega))
  have hcover : ∀ x : Fin n, ∃ i : Fin k, x ∈ A i := fun x ↦
    ⟨⟨x.val % k, Nat.mod_lt _ hk⟩, by simp [A]⟩
  have hsum : ∑ i : Fin k, #(A i) = n := by
    have hU : (univ : Finset (Fin k)).biUnion A = univ := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and, iff_true]
      exact hcover x
    rw [← card_biUnion (fun i _ j _ hij ↦ hdisj hij), hU, card_univ, Fintype.card_fin]
  have hge : ∀ i : Fin k, n / k ≤ #(A i) := by
    intro i
    let f : Fin (n / k) → Fin n := fun q ↦
      ⟨q.val * k + i.val, by
        have hq : q.val + 1 ≤ n / k := q.isLt
        have h1 : (q.val + 1) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hq
        have h2 : (n / k) * k ≤ n := Nat.div_mul_le_self n k
        have h3 : q.val * k + i.val < (q.val + 1) * k := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega⟩
    have hinj : Function.Injective f := by
      intro q₁ q₂ hq
      have hval : q₁.val * k + i.val = q₂.val * k + i.val :=
        congrArg (Fin.val : Fin n → ℕ) hq
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk (by omega))
    have hsub : (univ : Finset (Fin (n / k))).image f ⊆ A i := by
      intro x hx
      obtain ⟨q, _, rfl⟩ := mem_image.mp hx
      simp only [A, mem_filter, mem_univ, true_and, f]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    calc n / k = #((univ : Finset (Fin (n / k))).image f) := by
            rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      _ ≤ #(A i) := card_le_card hsub
  exact ⟨A, hdisj, hcover, hge, hsum⟩

private lemma prod_two_pow {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    ∏ j ∈ S, (2 : ℝ) ^ f j = (2 : ℝ) ^ ∑ j ∈ S, f j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, pow_add, ih]

private lemma prod_le_prod_nonneg {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hfg : ∀ i ∈ S, f i ≤ g i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi ↦ hf i (mem_insert_of_mem hi)) (fun i hi ↦ hfg i (mem_insert_of_mem hi)))
      (prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi))
      ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

/-- Lower bound on $\pi(n, k)$: for integers $k \ge 2$ and
$n > k \log_2 k + k$,
$\pi(n, k) \ge \bigl((1/k - 2^{-\lfloor n/k \rfloor})(1 - 1/k)^{k-1}\bigr)^k 2^{kn}$. -/
theorem maxCrossSpernerProd_ge_of_gt_mul_logb {n k : ℕ} (hk : 2 ≤ k)
    (hn : (k : ℝ) * Real.logb 2 (k : ℝ) + (k : ℝ) < (n : ℝ)) :
    (((1 / (k : ℝ) - 1 / (2 : ℝ) ^ (n / k)) * (1 - 1 / (k : ℝ)) ^ (k - 1)) ^ k) *
        (2 : ℝ) ^ (k * n) ≤
      (maxCrossSpernerProd n k : ℝ) := by
  have hk_pos : 0 < k := by omega
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hlog_lt : Real.logb 2 (k : ℝ) < ((n / k : ℕ) : ℝ) := by
    have hmod : n < (n / k + 1) * k := by
      have hdiv : k * (n / k) + n % k = n := Nat.div_add_mod n k
      have hrem : n % k < k := Nat.mod_lt n hk_pos
      linarith [show (n / k + 1) * k = k * (n / k) + k by ring]
    have hmodR : (n : ℝ) < (k : ℝ) * (((n / k : ℕ) : ℝ) + 1) := by
      have h1 : (n : ℝ) < (((n / k : ℕ) : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hmod
      linarith [show (((n / k : ℕ) : ℝ) + 1) * (k : ℝ) = (k : ℝ) * (((n / k : ℕ) : ℝ) + 1) by ring]
    have hmul_lt : (k : ℝ) * Real.logb 2 (k : ℝ) < (k : ℝ) * ((n / k : ℕ) : ℝ) := by linarith
    exact lt_of_mul_lt_mul_left hmul_lt hkR_pos.le
  have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ (n / k) := by
    have h1 : (2 : ℝ) ^ Real.logb 2 (k : ℝ) < (2 : ℝ) ^ ((n / k : ℕ) : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlog_lt
    rw [Real.rpow_logb (by norm_num) (by norm_num) hkR_pos, Real.rpow_natCast] at h1
    exact h1
  have hk_lt_pow_nat : k < 2 ^ (n / k) := by exact_mod_cast hk_lt_pow
  obtain ⟨A, hdisj, hcover, hAge, hAsum⟩ := exists_balanced_partition (n := n) hk_pos
  let t : Fin k → ℕ := fun i ↦ 2 ^ #(A i) / k
  have ht_pos : ∀ i, 0 < t i := fun i ↦ by
    have hpow : 2 ^ (n / k) ≤ 2 ^ #(A i) := Nat.pow_le_pow_right (by omega) (hAge i)
    exact Nat.div_pos (by omega) hk_pos
  have ht_lt : ∀ i, t i < 2 ^ #(A i) := fun i ↦ by
    have hpow_pos : 0 < 2 ^ #(A i) := by positivity
    exact Nat.div_lt_self hpow_pos (by omega)
  obtain ⟨F, hF, hFcard⟩ := exists_crossSperner_of_partition A hdisj hcover t ht_pos ht_lt
  have hpiR : ((∏ i : Fin k, #(F i) : ℕ) : ℝ) ≤ (maxCrossSpernerProd n k : ℝ) := by
    exact_mod_cast prod_card_le_maxCrossSpernerProd hF
  let lam : Fin k → ℝ := fun i ↦ (t i : ℝ) / (2 : ℝ) ^ #(A i)
  have hFcardR : ∀ i : Fin k,
      (#(F i) : ℝ) = lam i * (∏ j ∈ univ.erase i, (1 - lam j)) * (2 : ℝ) ^ n := by
    intro i
    rw [hFcard i, Nat.cast_mul, Nat.cast_prod]
    have hmul_pow : (2 : ℝ) ^ #(A i) * ∏ j ∈ univ.erase i, (2 : ℝ) ^ #(A j) = (2 : ℝ) ^ n := by
      rw [mul_prod_erase univ (fun j ↦ (2 : ℝ) ^ #(A j)) (mem_univ i), prod_two_pow, hAsum]
    have hsub : ∀ j ∈ univ.erase i,
        ((2 ^ #(A j) - t j : ℕ) : ℝ) = (1 - lam j) * (2 : ℝ) ^ #(A j) := fun j _ ↦ by
      rw [Nat.cast_sub (ht_lt j).le, Nat.cast_pow, Nat.cast_ofNat]
      have hpos : (2 : ℝ) ^ #(A j) ≠ 0 := by positivity
      simp only [lam]
      field_simp [hpos]
    rw [prod_congr rfl hsub, prod_mul_distrib]
    have hpos_i : (2 : ℝ) ^ #(A i) ≠ 0 := by positivity
    have hti : (t i : ℝ) = lam i * (2 : ℝ) ^ #(A i) := by
      simp only [lam]; field_simp [hpos_i]
    rw [hti, ← hmul_pow]
    ring
  have hProdEq : ((∏ i : Fin k, #(F i) : ℕ) : ℝ) =
      (∏ i : Fin k, (lam i * (1 - lam i) ^ (k - 1))) * (2 : ℝ) ^ (k * n) := by
    rw [Nat.cast_prod, prod_congr rfl (fun i _ ↦ hFcardR i)]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm n k]
    congr 1
    rw [prod_mul_distrib, prod_mul_distrib]
    congr 1
    calc ∏ i : Fin k, ∏ j ∈ univ.erase i, (1 - lam j)
        = ∏ i : Fin k, ∏ j : Fin k, if j = i then (1 : ℝ) else (1 - lam j) := by
          refine prod_congr rfl fun i _ ↦ ?_
          rw [← mul_prod_erase univ (fun j ↦ if j = i then (1 : ℝ) else (1 - lam j))
            (mem_univ i)]
          simp only [↓reduceIte, one_mul]
          exact prod_congr rfl fun j hj ↦ by simp [(mem_erase.mp hj).1]
      _ = ∏ j : Fin k, ∏ i : Fin k, if j = i then (1 : ℝ) else (1 - lam j) :=
          prod_comm
      _ = ∏ j : Fin k, (1 - lam j) ^ (k - 1) := by
          refine prod_congr rfl fun j _ ↦ ?_
          rw [← mul_prod_erase univ (fun i ↦ if j = i then (1 : ℝ) else (1 - lam j))
            (mem_univ j)]
          simp only [↓reduceIte, one_mul]
          have hconst : ∏ i ∈ univ.erase j, (if j = i then (1 : ℝ) else (1 - lam j)) =
              ∏ _i ∈ univ.erase j, (1 - lam j) :=
            prod_congr rfl fun i hi ↦ by simp [(mem_erase.mp hi).1.symm]
          rw [hconst, prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  have hlam_lo : ∀ i : Fin k, 1 / (k : ℝ) - 1 / (2 : ℝ) ^ (n / k) ≤ lam i := fun i ↦ by
    have hpow_ge : (2 : ℝ) ^ (n / k) ≤ (2 : ℝ) ^ #(A i) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (hAge i)
    have hdiv : (2 : ℝ) ^ #(A i) - (k : ℝ) < (k : ℝ) * (t i : ℝ) := by
      have hNat : 2 ^ #(A i) < (t i + 1) * k := by
        have hdiv0 : k * t i + 2 ^ #(A i) % k = 2 ^ #(A i) := Nat.div_add_mod (2 ^ #(A i)) k
        have hrem0 : 2 ^ #(A i) % k < k := Nat.mod_lt (2 ^ #(A i)) hk_pos
        linarith [show (t i + 1) * k = k * t i + k by ring]
      have hR : (2 : ℝ) ^ #(A i) < ((t i : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hNat
      linarith
    have h1 : 1 / (k : ℝ) - 1 / (2 : ℝ) ^ #(A i) ≤ lam i := by
      simp only [lam]
      have hposA : (0 : ℝ) < (2 : ℝ) ^ #(A i) := by positivity
      rw [div_sub_div _ _ hkR_pos.ne' hposA.ne', div_le_div_iff₀ (mul_pos hkR_pos hposA) hposA]
      nlinarith
    have h2 : 1 / (2 : ℝ) ^ #(A i) ≤ 1 / (2 : ℝ) ^ (n / k) :=
      one_div_le_one_div_of_le (by positivity) hpow_ge
    linarith
  have hlam_hi : ∀ i : Fin k, lam i ≤ 1 / (k : ℝ) := fun i ↦ by
    simp only [lam]
    have hNat : t i * k ≤ 2 ^ #(A i) := Nat.div_mul_le_self (2 ^ #(A i)) k
    have hR : (t i : ℝ) * (k : ℝ) ≤ (2 : ℝ) ^ #(A i) := by exact_mod_cast hNat
    rw [div_le_div_iff₀ (by positivity) hkR_pos]
    linarith
  have hbase_nonneg : 0 ≤ 1 / (k : ℝ) - 1 / (2 : ℝ) ^ (n / k) := by
    have : 1 / (2 : ℝ) ^ (n / k) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le hkR_pos hk_lt_pow.le
    linarith
  have h1sub_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ k by omega)) hkR_pos.le
    linarith
  have hFactor : ∀ i : Fin k,
      (1 / (k : ℝ) - 1 / (2 : ℝ) ^ (n / k)) * (1 - 1 / (k : ℝ)) ^ (k - 1) ≤
        lam i * (1 - lam i) ^ (k - 1) := fun i ↦ by
    have h1 : 1 - 1 / (k : ℝ) ≤ 1 - lam i := by linarith [hlam_hi i]
    have h2 : (1 - 1 / (k : ℝ)) ^ (k - 1) ≤ (1 - lam i) ^ (k - 1) :=
      pow_le_pow_left₀ h1sub_nonneg h1 (k - 1)
    exact mul_le_mul (hlam_lo i) h2 (pow_nonneg h1sub_nonneg _)
      (hbase_nonneg.trans (hlam_lo i))
  have hProdGe :
      ((1 / (k : ℝ) - 1 / (2 : ℝ) ^ (n / k)) * (1 - 1 / (k : ℝ)) ^ (k - 1)) ^ k ≤
        ∏ i : Fin k, (lam i * (1 - lam i) ^ (k - 1)) := by
    calc ((1 / (k : ℝ) - 1 / (2 : ℝ) ^ (n / k)) * (1 - 1 / (k : ℝ)) ^ (k - 1)) ^ k
        = ∏ _i : Fin k, ((1 / (k : ℝ) - 1 / (2 : ℝ) ^ (n / k)) *
            (1 - 1 / (k : ℝ)) ^ (k - 1)) := by
          rw [prod_const, card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin k, (lam i * (1 - lam i) ^ (k - 1)) :=
          prod_le_prod_nonneg univ _ _
            (fun _ _ ↦ mul_nonneg hbase_nonneg (pow_nonneg h1sub_nonneg _))
            (fun i _ ↦ hFactor i)
  calc (((1 / (k : ℝ) - 1 / (2 : ℝ) ^ (n / k)) * (1 - 1 / (k : ℝ)) ^ (k - 1)) ^ k) *
          (2 : ℝ) ^ (k * n)
      ≤ (∏ i : Fin k, (lam i * (1 - lam i) ^ (k - 1))) * (2 : ℝ) ^ (k * n) :=
        mul_le_mul_of_nonneg_right hProdGe (by positivity)
    _ = ((∏ i : Fin k, #(F i) : ℕ) : ℝ) := hProdEq.symm
    _ ≤ (maxCrossSpernerProd n k : ℝ) := hpiR

/-- When $k = 2^r$ ($r \ge 1$) is a power of $2$ and $n \ge r k$, each part in the balanced
partition has size at least $r$, so $2^{|A_i|}$ is divisible by $k$ and the error term
$-2^{-\lfloor n/k \rfloor}$ disappears (Remark after Lemma `lem:prodlower`):
$\pi(n, k) \ge \bigl(\frac{1}{k}(1 - \frac{1}{k})^{k-1}\bigr)^k 2^{kn}$. -/
theorem maxCrossSpernerProd_ge_of_pow_two {n r : ℕ} (hr : 1 ≤ r) (hn : r * 2 ^ r ≤ n) :
    (((1 / ((2 ^ r : ℕ) : ℝ)) * (1 - 1 / ((2 ^ r : ℕ) : ℝ)) ^ (2 ^ r - 1)) ^ (2 ^ r)) *
        (2 : ℝ) ^ (2 ^ r * n) ≤
      (maxCrossSpernerProd n (2 ^ r) : ℝ) := by
  set k := 2 ^ r
  have hk_pos : 0 < k := by positivity
  have hk2 : 2 ≤ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hr_le_div : r ≤ n / k := (Nat.le_div_iff_mul_le hk_pos).mpr hn
  obtain ⟨A, hdisj, hcover, hAge, hAsum⟩ := exists_balanced_partition (n := n) hk_pos
  let t : Fin k → ℕ := fun i ↦ 2 ^ (#(A i) - r)
  have ht_mul : ∀ i, t i * k = 2 ^ #(A i) := fun i ↦ by
    have hri : r ≤ #(A i) := hr_le_div.trans (hAge i)
    simp only [t, k, ← pow_add, Nat.sub_add_cancel hri]
  have ht_pos : ∀ i, 0 < t i := fun _ ↦ by positivity
  have ht_lt : ∀ i, t i < 2 ^ #(A i) := fun i ↦ by
    rw [← ht_mul i]
    exact lt_mul_of_one_lt_right (ht_pos i) (by omega)
  obtain ⟨F, hF, hFcard⟩ := exists_crossSperner_of_partition A hdisj hcover t ht_pos ht_lt
  have hpiR : ((∏ i : Fin k, #(F i) : ℕ) : ℝ) ≤ (maxCrossSpernerProd n k : ℝ) := by
    exact_mod_cast prod_card_le_maxCrossSpernerProd hF
  have hkR_ne : (k : ℝ) ≠ 0 := by positivity
  have hFcardR : ∀ i : Fin k,
      (#(F i) : ℝ) = (1 / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ (k - 1) * (2 : ℝ) ^ n := by
    intro i
    rw [hFcard i, Nat.cast_mul, Nat.cast_prod]
    have hmul_pow : (2 : ℝ) ^ #(A i) * ∏ j ∈ univ.erase i, (2 : ℝ) ^ #(A j) = (2 : ℝ) ^ n := by
      rw [mul_prod_erase univ (fun j ↦ (2 : ℝ) ^ #(A j)) (mem_univ i), prod_two_pow, hAsum]
    have hti : (t i : ℝ) = (1 / (k : ℝ)) * (2 : ℝ) ^ #(A i) := by
      have hR : (t i : ℝ) * (k : ℝ) = (2 : ℝ) ^ #(A i) := by exact_mod_cast ht_mul i
      field_simp [hkR_ne]
      linarith
    have hsub : ∀ j ∈ univ.erase i,
        ((2 ^ #(A j) - t j : ℕ) : ℝ) = (1 - 1 / (k : ℝ)) * (2 : ℝ) ^ #(A j) := fun j _ ↦ by
      rw [Nat.cast_sub (ht_lt j).le, Nat.cast_pow, Nat.cast_ofNat]
      have hR : (t j : ℝ) * (k : ℝ) = (2 : ℝ) ^ #(A j) := by exact_mod_cast ht_mul j
      field_simp [hkR_ne]
      linarith
    rw [prod_congr rfl hsub, prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin, hti, ← hmul_pow]
    ring
  rw [Nat.cast_prod, prod_congr rfl (fun i _ ↦ hFcardR i), prod_mul_distrib, prod_const, prod_const,
    card_univ, Fintype.card_fin, ← pow_mul, mul_comm n k] at hpiR
  exact hpiR

/-- Standard elementary inequality: for every integer $m \ge 1$, $(1 + 1/m)^m < e$. -/
private lemma one_add_inv_pow_lt_exp {m : ℕ} (hm : 1 ≤ m) :
    (1 + 1 / (m : ℝ)) ^ m < Real.exp 1 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : 1 + 1 / (m : ℝ) < Real.exp (1 / (m : ℝ)) := by
    have := Real.add_one_lt_exp (div_ne_zero one_ne_zero hmR.ne')
    linarith
  calc (1 + 1 / (m : ℝ)) ^ m
      < (Real.exp (1 / (m : ℝ))) ^ m :=
        pow_lt_pow_left₀ hlt (by positivity) (by omega)
    _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
    _ = Real.exp 1 := by congr 1; field_simp [hmR.ne']

/-- Asymptotic lower bound on $\pi(n, k)$: for every $k \ge 2$, there
exists $N$ such that for all $n \ge N$, $\bigl(\frac{2^n}{e k}\bigr)^k \le \pi(n, k)$. -/
theorem maxCrossSpernerProd_ge_exp_eventually {k : ℕ} (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ n ≥ N,
      ((2 : ℝ) ^ n / (Real.exp 1 * (k : ℝ))) ^ k ≤ (maxCrossSpernerProd n k : ℝ) := by
  have hk_pos : 0 < k := by omega
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk1_pos : 1 ≤ k - 1 := by omega
  have hlt_exp : (1 + 1 / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) < Real.exp 1 :=
    one_add_inv_pow_lt_exp hk1_pos
  set δ : ℝ := (Real.exp 1 - (1 + 1 / ((k - 1 : ℕ) : ℝ)) ^ (k - 1)) / (Real.exp 1 * (k : ℝ))
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt_exp) (mul_pos (Real.exp_pos 1) hkR_pos)
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (1 / δ)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (Real.logb 2 (k : ℝ) + 1)
  refine ⟨k * max M₁ M₂, fun n hn ↦ ?_⟩
  have hdiv_ge : max M₁ M₂ ≤ n / k :=
    (Nat.le_div_iff_mul_le hk_pos).mpr (by rw [mul_comm]; exact hn)
  have hM₁_le : M₁ ≤ n / k := (le_max_left M₁ M₂).trans hdiv_ge
  have hM₂_le : M₂ ≤ n / k := (le_max_right M₁ M₂).trans hdiv_ge
  have hn_gt : (k : ℝ) * Real.logb 2 (k : ℝ) + (k : ℝ) < (n : ℝ) := by
    have h1 : Real.logb 2 (k : ℝ) + 1 < ((n / k : ℕ) : ℝ) :=
      hM₂.trans_le (by exact_mod_cast hM₂_le)
    have h2 : (n / k : ℕ) * k ≤ n := Nat.div_mul_le_self n k
    have h2R : ((n / k : ℕ) : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    nlinarith
  have hStep := maxCrossSpernerProd_ge_of_gt_mul_logb hk hn_gt
  have hPow_ge : 1 / δ ≤ (2 : ℝ) ^ (n / k) := by
    have hM₁_lt : (M₁ : ℝ) < (2 : ℝ) ^ M₁ := by exact_mod_cast Nat.lt_two_pow_self (n := M₁)
    have h2mono : (2 : ℝ) ^ M₁ ≤ (2 : ℝ) ^ (n / k) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hM₁_le
    linarith
  have hInv_le : 1 / (2 : ℝ) ^ (n / k) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hδ_pos).mp hPow_ge
    linarith
  have hBase_ge :
      1 / (Real.exp 1 * (k : ℝ)) * (1 + 1 / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) ≤
        1 / (k : ℝ) - 1 / (2 : ℝ) ^ (n / k) := by
    have hEq : 1 / (k : ℝ) - δ =
        1 / (Real.exp 1 * (k : ℝ)) * (1 + 1 / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) := by
      simp only [δ]
      have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [hexp, hkR_pos.ne']
      ring
    linarith
  have hCancel : (1 + 1 / ((k - 1 : ℕ) : ℝ)) * (1 - 1 / (k : ℝ)) = 1 := by
    have hk1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [hk1R]
    field_simp [hkR_pos.ne', hk1_ne]
    ring
  have hProd_eq :
      1 / (Real.exp 1 * (k : ℝ)) * (1 + 1 / ((k - 1 : ℕ) : ℝ)) ^ (k - 1) *
          (1 - 1 / (k : ℝ)) ^ (k - 1) =
        1 / (Real.exp 1 * (k : ℝ)) := by
    rw [mul_assoc, ← mul_pow, hCancel, one_pow, mul_one]
  have h1sub_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ k by omega)) hkR_pos.le
    linarith
  have hInner : 1 / (Real.exp 1 * (k : ℝ)) ≤
      (1 / (k : ℝ) - 1 / (2 : ℝ) ^ (n / k)) * (1 - 1 / (k : ℝ)) ^ (k - 1) := by
    rw [← hProd_eq]
    exact mul_le_mul_of_nonneg_right hBase_ge (pow_nonneg h1sub_nonneg _)
  have hPow : (1 / (Real.exp 1 * (k : ℝ))) ^ k ≤
      ((1 / (k : ℝ) - 1 / (2 : ℝ) ^ (n / k)) * (1 - 1 / (k : ℝ)) ^ (k - 1)) ^ k :=
    pow_le_pow_left₀ (by positivity) hInner k
  have hLHS : ((2 : ℝ) ^ n / (Real.exp 1 * (k : ℝ))) ^ k =
      (1 / (Real.exp 1 * (k : ℝ))) ^ k * (2 : ℝ) ^ (k * n) := by
    rw [div_eq_mul_one_div, mul_pow, ← pow_mul, mul_comm n k, mul_comm]
  rw [hLHS]
  exact (mul_le_mul_of_nonneg_right hPow (by positivity)).trans hStep

/-- Concrete $(n, k) = (6, 3)$ cross-Sperner construction: the triple in
$\mathcal{P}(\mathrm{Fin}\ 6)$ built from $A_1 = \{0, 1\}$, $A_2 = \{2, 3\}$, $A_3 = \{4, 5\}$
and colex initial segments of size $2$ on each part. -/
def crossSpernerExample63 : Fin 3 → Finset (Finset (Fin 6))
  | ⟨0, _⟩ =>
      univ.filter fun S : Finset (Fin 6) ↦ (1 : Fin 6) ∉ S ∧ (3 : Fin 6) ∈ S ∧ (5 : Fin 6) ∈ S
  | ⟨1, _⟩ =>
      univ.filter fun S : Finset (Fin 6) ↦ (1 : Fin 6) ∈ S ∧ (3 : Fin 6) ∉ S ∧ (5 : Fin 6) ∈ S
  | ⟨2, _⟩ =>
      univ.filter fun S : Finset (Fin 6) ↦ (1 : Fin 6) ∈ S ∧ (3 : Fin 6) ∈ S ∧ (5 : Fin 6) ∉ S

/-- `crossSpernerExample63` is a genuine cross-Sperner $3$-tuple in
$\mathcal{P}(\mathrm{Fin}\ 6)$. -/
theorem isCrossSperner_crossSpernerExample63 : IsCrossSperner crossSpernerExample63 := by
  refine isCrossSperner_def.mpr ⟨fun i ↦ ?_, fun i j hij A hA B hB hAB ↦ ?_⟩
  · fin_cases i
    · exact ⟨{(3 : Fin 6), (5 : Fin 6)}, by decide⟩
    · exact ⟨{(1 : Fin 6), (5 : Fin 6)}, by decide⟩
    · exact ⟨{(1 : Fin 6), (3 : Fin 6)}, by decide⟩
  · rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩
    · exact (hij rfl).elim
    · simp only [crossSpernerExample63, mem_filter, mem_univ, true_and] at hA hB
      exact hB.2.1 (hAB hA.2.1)
    · simp only [crossSpernerExample63, mem_filter, mem_univ, true_and] at hA hB
      exact hB.2.2 (hAB hA.2.2)
    · omega
    · simp only [crossSpernerExample63, mem_filter, mem_univ, true_and] at hA hB
      exact hB.1 (hAB hA.1)
    · exact (hij rfl).elim
    · simp only [crossSpernerExample63, mem_filter, mem_univ, true_and] at hA hB
      exact hB.2.2 (hAB hA.2.2)
    · omega
    · simp only [crossSpernerExample63, mem_filter, mem_univ, true_and] at hA hB
      exact hB.1 (hAB hA.1)
    · simp only [crossSpernerExample63, mem_filter, mem_univ, true_and] at hA hB
      exact hB.2.1 (hAB hA.2.1)
    · exact (hij rfl).elim
    · omega
    · omega
    · omega
    · omega
    · omega

/-- Each of the three families in `crossSpernerExample63` has cardinality $8$. -/
theorem card_crossSpernerExample63 (i : Fin 3) : #(crossSpernerExample63 i) = 8 := by
  fin_cases i <;> decide

end ProductLower

end Papers.arxiv_2302_02516
