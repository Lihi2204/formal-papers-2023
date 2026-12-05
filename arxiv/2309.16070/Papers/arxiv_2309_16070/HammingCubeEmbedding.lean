module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin Robertson, "Negative type and
   bi-lipschitz embeddings into Hilbert space", arXiv:2309.16070,
   https://arxiv.org/abs/2309.16070. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16070.DistortedNegativeType

/-!
# Hamming Cube $H_n$ and Optimal Euclidean Embeddings

This module formalizes Subsection 4.2 (*The Hamming Cube $H_n$*, `main.tex:481-543`) of Gavin
Robertson, *Negative type and bi-lipschitz embeddings into Hilbert space* (`arXiv:2309.16070`).

## Main Definitions & Results

- `HammingVertex`, `hammingDist`, `hammingDist_isSemimetric`: the Hamming cube $H_n = \{0, 1\}^n$
  equipped with the $\ell^1$ Hamming metric (`main.tex:483`).
- `hammingWitnessMatrix`, `hammingWitnessMatrix_isCenteredPosSemidef`,
  `hammingWitnessMatrix_ne_zero`: Lemma 4.6 (centered positive semidefiniteness of the adjacency–
  antipodal witness matrix $Q \in \mathcal{O}_{2^n}(\mathbb{R})$, proved via the Walsh–Hadamard
  spectral decomposition).
- `hammingCubeEmbedding`, `dist_hammingCubeEmbedding_sq`, `hammingCube_hasPNegativeType_one`,
  `hammingCubeEmbedding_semimetricDistortion`, `hammingCube_supremalSemimetricPNegativeType`,
  `hammingCube_euclideanDistortion_toReal_of_le_one`,
  `hammingCube_euclideanDistortion_toReal_of_one_le`, `hammingCube_optimal_embedding`: Theorem 4.7
  (optimality of the canonical inclusion $H_n \hookrightarrow \mathbb{R}^n$ for $p \ge 1$ and
  exact Euclidean distortion $c_2(H_n, d_X^{p/2}) = \max\{1, n^{(p-1)/2}\}$).
- `hammingCube_hasDistortedPNegativeType_iff`: Corollary 4.8.
- `hammingCube_hasStrictDistortedPNegativeType_iff`: Corollary 4.9.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2309_16070

open scoped InnerProductSpace RealInnerProductSpace ENNReal Matrix

section HammingCube

/-- **Hamming cube vertices (`main.tex:483`).** Elements of $H_n = \{0, 1\}^n$ represented as
Boolean tuples `Fin n → Bool`. -/
abbrev HammingVertex (n : ℕ) := Fin n → Bool

/-- **Hamming distance (`main.tex:483`).** On $H_n = \{0, 1\}^n$,
$d_X(x, y) = \sum_{i = 1}^n |x_i - y_i|$ counts the coordinates where $x$ and $y$ differ. -/
def hammingDist (n : ℕ) (x y : HammingVertex n) : ℝ :=
  ((Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card : ℝ)

/-- Hamming distance is nonnegative. -/
theorem hammingDist_nonneg (n : ℕ) (x y : HammingVertex n) : 0 ≤ hammingDist n x y :=
  Nat.cast_nonneg _

/-- Hamming distance from a vertex to itself is zero. -/
@[simp]
theorem hammingDist_self (n : ℕ) (x : HammingVertex n) : hammingDist n x x = 0 := by
  simp [hammingDist]

/-- Hamming distance vanishes if and only if the two vertices coincide. -/
theorem hammingDist_eq_zero_iff {n : ℕ} {x y : HammingVertex n} :
    hammingDist n x y = 0 ↔ x = y := by
  simp only [hammingDist, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, forall_true_left, ne_eq, Classical.not_not]
  exact ⟨fun h ↦ funext h, fun h i ↦ congr_fun h i⟩

/-- Hamming distance is symmetric. -/
theorem hammingDist_comm (n : ℕ) (x y : HammingVertex n) :
    hammingDist n x y = hammingDist n y x := by
  simp only [hammingDist]
  congr 2
  ext i
  simp [ne_comm]

/-- Hamming distance on $H_n$ is bounded above by $n$. -/
theorem hammingDist_le_nat_cast (n : ℕ) (x y : HammingVertex n) :
    hammingDist n x y ≤ (n : ℝ) := by
  rw [hammingDist]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- Distinct vertices in $H_n$ have strictly positive Hamming distance. -/
theorem hammingDist_pos_of_ne {n : ℕ} {x y : HammingVertex n} (hxy : x ≠ y) :
    0 < hammingDist n x y :=
  lt_of_le_of_ne (hammingDist_nonneg n x y) (fun h ↦ hxy (hammingDist_eq_zero_iff.mp h.symm))

/-- Distinct vertices in $H_n$ have Hamming distance at least $1$. -/
theorem one_le_hammingDist_of_ne {n : ℕ} {x y : HammingVertex n} (hxy : x ≠ y) :
    1 ≤ hammingDist n x y := by
  rw [hammingDist]
  have hpos : 0 < (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card := by
    rw [Finset.card_pos]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    exact hxy (funext fun i ↦ Classical.not_not.mp (hemp (Finset.mem_univ i)))
  exact_mod_cast hpos

/-- The Hamming distance on $H_n$ is a semimetric. -/
theorem hammingDist_isSemimetric (n : ℕ) : Metric.IsSemimetric (hammingDist n) :=
  Metric.isSemimetric_iff.mpr
    ⟨hammingDist_nonneg n, fun _ _ ↦ hammingDist_eq_zero_iff, hammingDist_comm n⟩

private lemma hammingDist_eq_one_iff {n : ℕ} {x y : HammingVertex n} :
    hammingDist n x y = 1 ↔ ∃ i : Fin n, y = Function.update x i (!x i) := by
  simp only [hammingDist, Nat.cast_eq_one, Finset.card_eq_one]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, funext fun j ↦ ?_⟩, fun ⟨i, hy⟩ ↦ ⟨i, ?_⟩⟩
  · have hmem : j ∈ Finset.univ.filter (fun k : Fin n ↦ x k ≠ y k) ↔ j = i := by
      rw [hi, Finset.mem_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hmem
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have hne : x j ≠ y j := hmem.mpr rfl
      cases hxj : x j <;> cases hyj : y j <;> simp_all
    · rw [Function.update_of_ne hji]
      exact (Classical.not_not.mp (mt hmem.mp hji)).symm
  · ext j
    simp only [hy, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji
      cases x j <;> simp
    · simp [hji]

private lemma hammingDist_eq_nat_cast_iff {n : ℕ} {x y : HammingVertex n} :
    hammingDist n x y = (n : ℝ) ↔ y = fun i ↦ !x i := by
  simp only [hammingDist, Nat.cast_inj]
  have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  refine ⟨fun hcard ↦ funext fun i ↦ ?_, fun hy ↦ ?_⟩
  · have huniv : Finset.univ.filter (fun j : Fin n ↦ x j ≠ y j) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hcard])
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ x j ≠ y j) := by
      rw [huniv]
      exact Finset.mem_univ i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hmem
    cases hxj : x i <;> cases hyj : y i <;> simp_all
  · have huniv : Finset.univ.filter (fun j : Fin n ↦ x j ≠ y j) = Finset.univ := by
      ext j
      cases x j <;> simp [hy]
    rw [huniv, hcard_univ]

private lemma update_not_injective {n : ℕ} (x : HammingVertex n) :
    Function.Injective fun i : Fin n ↦ Function.update x i (!x i) := by
  intro i j hij
  by_contra hne
  have hval := congr_fun hij i
  dsimp only at hval
  rw [Function.update_self, Function.update_of_ne hne] at hval
  cases x i <;> simp at hval

private lemma update_not_ne_self {n : ℕ} (x : HammingVertex n) (i : Fin n) :
    Function.update x i (!x i) ≠ x := by
  intro h
  have hval := congr_fun h i
  rw [Function.update_self] at hval
  cases x i <;> simp at hval

private lemma not_fun_ne_self {n : ℕ} (hn : 2 ≤ n) (x : HammingVertex n) :
    (fun i : Fin n ↦ !x i) ≠ x := by
  intro h
  let i₀ : Fin n := ⟨0, by omega⟩
  have hval := congr_fun h i₀
  cases x i₀ <;> simp at hval

private lemma update_not_ne_not_fun {n : ℕ} (hn : 2 ≤ n) (x : HammingVertex n) (i : Fin n) :
    Function.update x i (!x i) ≠ fun j : Fin n ↦ !x j := by
  intro h
  let j₀ : Fin n := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hne : j₀ ≠ i := by
    intro heq
    have hval : j₀.1 = i.1 := congr_arg Fin.val heq
    dsimp [j₀] at hval
    split_ifs at hval <;> omega
  have hval := congr_fun h j₀
  rw [Function.update_of_ne hne] at hval
  cases x j₀ <;> simp at hval

/-- **Lemma 4.6 witness matrix (`main.tex:490-492`).** On $H_n$, $Q = (q_{x, y})_{x, y \in H_n}$ has
entries $n - 1$ on the diagonal, $-1$ at Hamming distance $1$, $1$ at Hamming distance $n$, and $0$
otherwise. -/
noncomputable def hammingWitnessMatrix (n : ℕ) : Matrix (HammingVertex n) (HammingVertex n) ℝ :=
  Matrix.of fun x y ↦
    if x = y then (n : ℝ) - 1
    else if hammingDist n x y = 1 then -1
    else if hammingDist n x y = (n : ℝ) then 1
    else 0

/-- Entry formula for `hammingWitnessMatrix`. -/
@[simp]
theorem hammingWitnessMatrix_apply (n : ℕ) (x y : HammingVertex n) :
    hammingWitnessMatrix n x y =
      if x = y then (n : ℝ) - 1
      else if hammingDist n x y = 1 then -1
      else if hammingDist n x y = (n : ℝ) then 1
      else 0 :=
  rfl

/-- For $n \ge 2$, the witness matrix $Q$ on $H_n$ is nonzero. -/
theorem hammingWitnessMatrix_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    hammingWitnessMatrix n ≠ 0 := by
  intro h0
  let x₀ : HammingVertex n := fun _ ↦ false
  have hdiag := congr_fun (congr_fun h0 x₀) x₀
  simp only [hammingWitnessMatrix_apply, ↓reduceIte, Matrix.zero_apply] at hdiag
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private def walshChar {n : ℕ} (S : Finset (Fin n)) (x : HammingVertex n) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

private lemma walshChar_empty {n : ℕ} (x : HammingVertex n) :
    walshChar (∅ : Finset (Fin n)) x = 1 := by
  simp [walshChar]

private lemma walshChar_update_not {n : ℕ} (S : Finset (Fin n)) (x : HammingVertex n) (i : Fin n) :
    walshChar S (Function.update x i (!x i)) =
      (if i ∈ S then (-1 : ℝ) else 1) * walshChar S x := by
  by_cases hi : i ∈ S
  · simp only [walshChar, hi, ↓reduceIte]
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
    have herase : (∏ j ∈ S.erase i, if Function.update x i (!x i) j then (-1 : ℝ) else 1) =
        ∏ j ∈ S.erase i, if x j then (-1 : ℝ) else 1 := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [herase]
    cases x i <;> norm_num
  · simp only [walshChar, hi, ↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

private lemma walshChar_not {n : ℕ} (S : Finset (Fin n)) (x : HammingVertex n) :
    walshChar S (fun i ↦ !x i) = (-1 : ℝ) ^ S.card * walshChar S x := by
  simp only [walshChar]
  have hprod : (∏ i ∈ S, if !x i then (-1 : ℝ) else 1) =
      ∏ i ∈ S, ((-1 : ℝ) * if x i then (-1 : ℝ) else 1) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases x i <;> norm_num
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const]

private def walshEigenvalue {n : ℕ} (S : Finset (Fin n)) : ℝ :=
  2 * (S.card : ℝ) - 1 + (-1 : ℝ) ^ S.card

private lemma walshEigenvalue_nonneg {n : ℕ} (S : Finset (Fin n)) :
    0 ≤ walshEigenvalue S := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · simp [walshEigenvalue, h0]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | h2
    · rw [walshEigenvalue, ← h1]
      norm_num
    · have hcard : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2
      have hpow : (-1 : ℝ) ≤ (-1 : ℝ) ^ S.card := by
        rcases Nat.even_or_odd S.card with hev | hodd
        · rw [hev.neg_one_pow]
          norm_num
        · rw [hodd.neg_one_pow]
      dsimp only [walshEigenvalue]
      linarith

private lemma hammingWitnessMatrix_mulVec_walshChar {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin n)) :
    hammingWitnessMatrix n *ᵥ walshChar S = walshEigenvalue S • walshChar S := by
  ext x
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hn_ne_one : (n : ℝ) ≠ 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpoint (y : HammingVertex n) :
      hammingWitnessMatrix n x y * walshChar S y =
        (if y = x then ((n : ℝ) - 1) * walshChar S x else 0) +
        (if y = (fun i ↦ !x i) then walshChar S (fun i ↦ !x i) else 0) +
        ∑ i : Fin n,
          if y = Function.update x i (!x i) then
            -walshChar S (Function.update x i (!x i))
          else 0 := by
    by_cases hyx : y = x
    · subst hyx
      have hnot : y ≠ fun i ↦ !y i := (not_fun_ne_self hn y).symm
      have hupd : ∀ i : Fin n, y ≠ Function.update y i (!y i) :=
        fun i ↦ (update_not_ne_self y i).symm
      simp [hnot, hupd]
    · by_cases hynot : y = fun i ↦ !x i
      · subst hynot
        have hd : hammingDist n x (fun i ↦ !x i) = (n : ℝ) :=
          hammingDist_eq_nat_cast_iff.mpr rfl
        have hupd : ∀ i : Fin n, (fun j : Fin n ↦ !x j) ≠ Function.update x i (!x i) :=
          fun i ↦ (update_not_ne_not_fun hn x i).symm
        have hxy' : x ≠ fun i ↦ !x i := Ne.symm hyx
        simp [hxy', hyx, hd, hn_ne_one, hupd]
      · by_cases hyupd : ∃ i : Fin n, y = Function.update x i (!x i)
        · obtain ⟨i₀, rfl⟩ := hyupd
          have hd : hammingDist n x (Function.update x i₀ (!x i₀)) = 1 :=
            hammingDist_eq_one_iff.mpr ⟨i₀, rfl⟩
          have hxy' : x ≠ Function.update x i₀ (!x i₀) := (update_not_ne_self x i₀).symm
          have hsum : (∑ i : Fin n,
              if Function.update x i₀ (!x i₀) = Function.update x i (!x i) then
                -walshChar S (Function.update x i (!x i))
              else 0) = -walshChar S (Function.update x i₀ (!x i₀)) := by
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro i _ hii
              have hne : Function.update x i₀ (!x i₀) ≠ Function.update x i (!x i) :=
                fun heq ↦ hii (update_not_injective x heq.symm)
              simp [hne]
            · intro hi
              exact absurd (Finset.mem_univ i₀) hi
          simp [hxy', hynot, hd, hsum]
        · have hd1 : hammingDist n x y ≠ 1 := mt hammingDist_eq_one_iff.mp hyupd
          have hdn : hammingDist n x y ≠ (n : ℝ) := mt hammingDist_eq_nat_cast_iff.mp hynot
          have hxy' : x ≠ y := Ne.symm hyx
          have hupd : ∀ i : Fin n, y ≠ Function.update x i (!x i) :=
            fun i heq ↦ hyupd ⟨i, heq⟩
          simp [hxy', hyx, hynot, hd1, hdn, hupd]
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, walshChar_not, walshChar_update_not]
  have hupd_sum : (∑ i : Fin n, -((if i ∈ S then (-1 : ℝ) else 1) * walshChar S x)) =
      (2 * (S.card : ℝ) - (n : ℝ)) * walshChar S x := by
    have hterm (i : Fin n) : -((if i ∈ S then (-1 : ℝ) else 1) * walshChar S x) =
        ((if i ∈ S then (2 : ℝ) else 0) - 1) * walshChar S x := by
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_comm (S.card : ℝ) (2 : ℝ)]
    ring
  rw [hupd_sum]
  dsimp only [walshEigenvalue]
  ring

private lemma sum_walshChar_mul_walshChar {n : ℕ} (x y : HammingVertex n) :
    (∑ S : Finset (Fin n), walshChar S x * walshChar S y) =
      if x = y then (2 : ℝ) ^ n else 0 := by
  let f : Fin n → ℝ := fun i ↦
    (if x i then (-1 : ℝ) else 1) * (if y i then (-1 : ℝ) else 1)
  have hprod : (∏ i ∈ (Finset.univ : Finset (Fin n)), (1 + f i)) =
      ∑ S : Finset (Fin n), walshChar S x * walshChar S y := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [walshChar, f, Finset.prod_mul_distrib]
  rw [← hprod]
  by_cases hxy : x = y
  · subst hxy
    have hfac (i : Fin n) : 1 + f i = 2 := by
      dsimp only [f]
      cases x i <;> norm_num
    simp [hfac]
  · simp only [hxy, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    dsimp only [f]
    cases hxi : x i₀ <;> cases hyi : y i₀ <;> simp_all

private def walshRankOne {n : ℕ} (S : Finset (Fin n)) :
    Matrix (HammingVertex n) (HammingVertex n) ℝ :=
  Matrix.of fun x y ↦ walshChar S x * walshChar S y

private lemma walshRankOne_posSemidef {n : ℕ} (S : Finset (Fin n)) :
    (walshRankOne S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · ext x y
    simp [walshRankOne, mul_comm]
  · have hquad : star z ⬝ᵥ (walshRankOne S *ᵥ z) =
        (∑ x : HammingVertex n, walshChar S x * z x) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, walshRankOne, Matrix.of_apply, star_trivial, sq,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hquad]
    exact sq_nonneg _

private lemma hammingWitnessMatrix_eq_walsh_sum {n : ℕ} (hn : 2 ≤ n) :
    hammingWitnessMatrix n =
      ((2 : ℝ) ^ n)⁻¹ • ∑ S : Finset (Fin n), walshEigenvalue S • walshRankOne S := by
  ext x z
  have h2pow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  simp only [Matrix.smul_apply, Matrix.sum_apply, walshRankOne, Matrix.of_apply, smul_eq_mul]
  have heig (S : Finset (Fin n)) :
      walshEigenvalue S * (walshChar S x * walshChar S z) =
        (∑ y : HammingVertex n, hammingWitnessMatrix n x y * walshChar S y) * walshChar S z := by
    have hmul := congr_fun (hammingWitnessMatrix_mulVec_walshChar hn S) x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmul
    rw [← mul_assoc, ← hmul]
  simp_rw [heig, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (y : HammingVertex n) :
      (∑ S : Finset (Fin n), hammingWitnessMatrix n x y * walshChar S y * walshChar S z) =
        hammingWitnessMatrix n x y * (if y = z then (2 : ℝ) ^ n else 0) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_walshChar_mul_walshChar]
  simp_rw [hinner, mul_ite, mul_zero, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp [h2pow]

/-- **Lemma 4.6 (`Hamming Cube Nullity`, `main.tex:489-494`).** For $n \ge 2$, the witness matrix
$Q \in M_{2^n}(\mathbb{R})$ on $H_n$ belongs to $\mathcal{O}_{2^n}(\mathbb{R})$, i.e., $Q$ is
symmetric positive semidefinite with zero row sums. -/
theorem hammingWitnessMatrix_isCenteredPosSemidef {n : ℕ} (hn : 2 ≤ n) :
    (hammingWitnessMatrix n).IsCenteredPosSemidef := by
  rw [Matrix.isCenteredPosSemidef_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [hammingWitnessMatrix_eq_walsh_sum hn]
    refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (pow_nonneg zero_le_two n))
    induction (Finset.univ : Finset (Finset (Fin n))) using Finset.induction_on with
    | empty =>
      simp [Matrix.PosSemidef.zero]
    | @insert S s hS ih =>
      rw [Finset.sum_insert hS]
      exact ((walshRankOne_posSemidef S).smul (walshEigenvalue_nonneg S)).add ih
  · have hmul := congr_fun (hammingWitnessMatrix_mulVec_walshChar hn ∅) x
    simp only [Matrix.mulVec, dotProduct, walshChar_empty, mul_one, Pi.smul_apply, smul_eq_mul,
      walshEigenvalue, Finset.card_empty, Nat.cast_zero, pow_zero] at hmul
    linarith

private lemma distortedQuad_hammingWitnessMatrix {n : ℕ} (hn : 2 ≤ n) (p C : ℝ) :
    Metric.distortedQuad (Metric.semimetricDistPow (hammingDist n) p) C
      (hammingWitnessMatrix n) =
      (2 : ℝ) ^ n * ((n : ℝ) ^ p - C ^ 2 * (n : ℝ)) := by
  rw [Metric.distortedQuad_def]
  have hn_two : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ne_one : (n : ℝ) ≠ 1 := by linarith
  have hpos_row (x : HammingVertex n) :
      (∑ y : HammingVertex n,
        if 0 < hammingWitnessMatrix n x y then
          Metric.semimetricDistPow (hammingDist n) p x y * hammingWitnessMatrix n x y
        else 0) = (n : ℝ) ^ p := by
    have hterm (y : HammingVertex n) :
        (if 0 < hammingWitnessMatrix n x y then
          Metric.semimetricDistPow (hammingDist n) p x y * hammingWitnessMatrix n x y
        else 0) = if y = (fun i ↦ !x i) then (n : ℝ) ^ p else 0 := by
      by_cases hyx : y = x
      · subst hyx
        have hnot : y ≠ fun i ↦ !y i := (not_fun_ne_self hn y).symm
        simp [hnot]
      · by_cases hynot : y = fun i ↦ !x i
        · subst hynot
          have hd : hammingDist n x (fun i ↦ !x i) = (n : ℝ) :=
            hammingDist_eq_nat_cast_iff.mpr rfl
          have hd_ne : hammingDist n x (fun i ↦ !x i) ≠ 0 := by
            rw [hd]
            exact hn_pos.ne'
          have hxy' : x ≠ fun i ↦ !x i := Ne.symm hyx
          simp [hxy', hd, hn_ne_one, Metric.semimetricDistPow_of_ne_zero hd_ne]
        · have hdn : hammingDist n x y ≠ (n : ℝ) := mt hammingDist_eq_nat_cast_iff.mp hynot
          have hxy' : x ≠ y := Ne.symm hyx
          by_cases hd1 : hammingDist n x y = 1
          · simp [hxy', hynot, hd1]
          · simp [hxy', hynot, hd1, hdn]
    simp_rw [hterm, Finset.sum_ite_eq']
    simp
  have hneg_row (x : HammingVertex n) :
      (∑ y : HammingVertex n,
        if hammingWitnessMatrix n x y < 0 then
          Metric.semimetricDistPow (hammingDist n) p x y * hammingWitnessMatrix n x y
        else 0) = -(n : ℝ) := by
    have hterm (y : HammingVertex n) :
        (if hammingWitnessMatrix n x y < 0 then
          Metric.semimetricDistPow (hammingDist n) p x y * hammingWitnessMatrix n x y
        else 0) =
        ∑ i : Fin n, if y = Function.update x i (!x i) then (-1 : ℝ) else 0 := by
      by_cases hyx : y = x
      · subst hyx
        have hupd : ∀ i : Fin n, y ≠ Function.update y i (!y i) :=
          fun i ↦ (update_not_ne_self y i).symm
        have hnpos : ¬ (n : ℝ) - 1 < 0 := by linarith
        simp [hnpos, hupd]
      · by_cases hyupd : ∃ i : Fin n, y = Function.update x i (!x i)
        · obtain ⟨i₀, rfl⟩ := hyupd
          have hd : hammingDist n x (Function.update x i₀ (!x i₀)) = 1 :=
            hammingDist_eq_one_iff.mpr ⟨i₀, rfl⟩
          have hd_ne : hammingDist n x (Function.update x i₀ (!x i₀)) ≠ 0 := by
            rw [hd]
            exact one_ne_zero
          have hxy' : x ≠ Function.update x i₀ (!x i₀) := (update_not_ne_self x i₀).symm
          have hsum : (∑ i : Fin n,
              if Function.update x i₀ (!x i₀) = Function.update x i (!x i) then (-1 : ℝ) else 0) =
              -1 := by
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro i _ hii
              have hne : Function.update x i₀ (!x i₀) ≠ Function.update x i (!x i) :=
                fun heq ↦ hii (update_not_injective x heq.symm)
              simp [hne]
            · intro hi
              exact absurd (Finset.mem_univ i₀) hi
          simp [hxy', hd, hsum, Metric.semimetricDistPow_of_ne_zero hd_ne]
        · have hd1 : hammingDist n x y ≠ 1 := mt hammingDist_eq_one_iff.mp hyupd
          have hxy' : x ≠ y := Ne.symm hyx
          have hupd : ∀ i : Fin n, y ≠ Function.update x i (!x i) :=
            fun i heq ↦ hyupd ⟨i, heq⟩
          by_cases hdn : hammingDist n x y = (n : ℝ)
          · simp [hxy', hdn, hn_ne_one, hupd]
          · simp [hxy', hd1, hdn, hupd]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_neg_one]
  simp_rw [hpos_row, hneg_row]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma hammingWitnessMatrix_quad_nonpos_iff {n : ℕ} (hn : 2 ≤ n) {p C : ℝ} (hC : 0 ≤ C) :
    Metric.distortedQuad (Metric.semimetricDistPow (hammingDist n) p) C
      (hammingWitnessMatrix n) ≤ 0 ↔ (n : ℝ) ^ ((p - 1) / 2) ≤ C := by
  rw [distortedQuad_hammingWitnessMatrix hn p C]
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow_split : (n : ℝ) ^ p = ((n : ℝ) ^ ((p - 1) / 2)) ^ 2 * (n : ℝ) := by
    rw [← Real.rpow_two ((n : ℝ) ^ ((p - 1) / 2)), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_add_one hn_pos.ne']
    congr 1
    ring
  have hmul : (2 : ℝ) ^ n * ((n : ℝ) ^ p - C ^ 2 * (n : ℝ)) ≤ 0 ↔
      (n : ℝ) ^ p - C ^ 2 * (n : ℝ) ≤ 0 :=
    ⟨fun h ↦ nonpos_of_mul_nonpos_right h h2pow,
     fun h ↦ mul_nonpos_of_nonneg_of_nonpos h2pow.le h⟩
  rw [hmul, sub_nonpos, hpow_split, mul_le_mul_iff_left₀ hn_pos]
  exact ⟨fun h ↦ (sq_le_sq₀ (Real.rpow_nonneg hn_pos.le _) hC).mp h,
    fun h ↦ (sq_le_sq₀ (Real.rpow_nonneg hn_pos.le _) hC).mpr h⟩

private lemma hammingWitnessMatrix_quad_neg_iff {n : ℕ} (hn : 2 ≤ n) {p C : ℝ} (hC : 0 ≤ C) :
    Metric.distortedQuad (Metric.semimetricDistPow (hammingDist n) p) C
      (hammingWitnessMatrix n) < 0 ↔ (n : ℝ) ^ ((p - 1) / 2) < C := by
  rw [distortedQuad_hammingWitnessMatrix hn p C]
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow_split : (n : ℝ) ^ p = ((n : ℝ) ^ ((p - 1) / 2)) ^ 2 * (n : ℝ) := by
    rw [← Real.rpow_two ((n : ℝ) ^ ((p - 1) / 2)), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_add_one hn_pos.ne']
    congr 1
    ring
  have hmul : (2 : ℝ) ^ n * ((n : ℝ) ^ p - C ^ 2 * (n : ℝ)) < 0 ↔
      (n : ℝ) ^ p - C ^ 2 * (n : ℝ) < 0 :=
    ⟨fun h ↦ neg_of_mul_neg_right h h2pow.le,
     fun h ↦ mul_neg_of_pos_of_neg h2pow h⟩
  rw [hmul, sub_neg, hpow_split, mul_lt_mul_iff_left₀ hn_pos]
  exact ⟨fun h ↦ (sq_lt_sq₀ (Real.rpow_nonneg hn_pos.le _) hC).mp h,
    fun h ↦ (sq_lt_sq₀ (Real.rpow_nonneg hn_pos.le _) hC).mpr h⟩

/-- **Canonical inclusion $H_n \hookrightarrow \mathbb{R}^n$ (`main.tex:497`).** Maps each vertex
$x \in \{0, 1\}^n$ to the corresponding $\{0, 1\}$-vector in `EuclideanSpace ℝ (Fin n)`. -/
def hammingCubeEmbedding (n : ℕ) (x : HammingVertex n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if x i then (1 : ℝ) else 0

/-- Coordinate evaluation of `hammingCubeEmbedding`. -/
@[simp]
theorem ofLp_hammingCubeEmbedding_apply (n : ℕ) (x : HammingVertex n) (i : Fin n) :
    (hammingCubeEmbedding n x).ofLp i = if x i then (1 : ℝ) else 0 :=
  rfl

/-- **Euclidean distance identity on $H_n$ (`main.tex:503`).** For all $x, y \in H_n$,
$\|\phi(x) - \phi(y)\|_2^2 = d_X(x, y)$. -/
theorem dist_hammingCubeEmbedding_sq (n : ℕ) (x y : HammingVertex n) :
    dist (hammingCubeEmbedding n x) (hammingCubeEmbedding n y) ^ 2 = hammingDist n x y := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  have hterm (i : Fin n) :
      ((hammingCubeEmbedding n x - hammingCubeEmbedding n y).ofLp i) ^ 2 =
        if x i ≠ y i then (1 : ℝ) else 0 := by
    simp only [PiLp.sub_apply, ofLp_hammingCubeEmbedding_apply]
    cases x i <;> cases y i <;> simp
  simp_rw [hterm, Finset.sum_boole, hammingDist]

private lemma dist_hammingCubeEmbedding_eq_rpow_half (n : ℕ) (x y : HammingVertex n) :
    dist (hammingCubeEmbedding n x) (hammingCubeEmbedding n y) =
      Metric.semimetricDistPow (hammingDist n) (1 / 2) x y := by
  by_cases hxy : x = y
  · subst hxy
    simp [Metric.semimetricDistPow_self]
  · have hpos := hammingDist_pos_of_ne hxy
    rw [Metric.semimetricDistPow_of_ne_zero hpos.ne']
    refine (sq_eq_sq₀ dist_nonneg (Real.rpow_nonneg hpos.le _)).mp ?_
    rw [dist_hammingCubeEmbedding_sq, ← Real.rpow_two, ← Real.rpow_mul hpos.le]
    norm_num

private lemma hammingCubeEmbedding_hasSemimetricDistortion {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 1 ≤ p) :
    Metric.HasSemimetricDistortion (Metric.semimetricDistPow (hammingDist n) (p / 2)) dist
      ((n : ℝ) ^ ((p - 1) / 2)) (hammingCubeEmbedding n) := by
  rw [Metric.hasSemimetricDistortion_iff]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  refine ⟨(n : ℝ) ^ ((1 - p) / 2), Real.rpow_pos_of_pos hn_pos _, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp [Metric.semimetricDistPow_self]
  · have hk1 : 1 ≤ hammingDist n x y := one_le_hammingDist_of_ne hxy
    have hkn : hammingDist n x y ≤ (n : ℝ) := hammingDist_le_nat_cast n x y
    have hk_pos : 0 < hammingDist n x y := zero_lt_one.trans_le hk1
    rw [dist_hammingCubeEmbedding_eq_rpow_half,
      Metric.semimetricDistPow_of_ne_zero hk_pos.ne',
      Metric.semimetricDistPow_of_ne_zero hk_pos.ne']
    refine ⟨?_, ?_⟩
    · have h1 : hammingDist n x y ^ (p / 2) =
          hammingDist n x y ^ ((1 : ℝ) / 2) * hammingDist n x y ^ ((p - 1) / 2) := by
        rw [← Real.rpow_add hk_pos]
        congr 1
        ring
      have h2 : hammingDist n x y ^ ((p - 1) / 2) ≤ (n : ℝ) ^ ((p - 1) / 2) :=
        Real.rpow_le_rpow hk_pos.le hkn (by linarith)
      have h3 : (n : ℝ) ^ ((1 - p) / 2) * (n : ℝ) ^ ((p - 1) / 2) = 1 := by
        rw [← Real.rpow_add hn_pos]
        have hexp : (1 - p) / 2 + (p - 1) / 2 = 0 := by ring
        rw [hexp, Real.rpow_zero]
      calc (n : ℝ) ^ ((1 - p) / 2) * hammingDist n x y ^ (p / 2)
          = (n : ℝ) ^ ((1 - p) / 2) *
              (hammingDist n x y ^ ((1 : ℝ) / 2) * hammingDist n x y ^ ((p - 1) / 2)) := by
            rw [h1]
        _ ≤ (n : ℝ) ^ ((1 - p) / 2) *
              (hammingDist n x y ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((p - 1) / 2)) := by
            gcongr
        _ = ((n : ℝ) ^ ((1 - p) / 2) * (n : ℝ) ^ ((p - 1) / 2)) *
              hammingDist n x y ^ ((1 : ℝ) / 2) := by ring
        _ = hammingDist n x y ^ ((1 : ℝ) / 2) := by rw [h3, one_mul]
    · have h3 : (n : ℝ) ^ ((1 - p) / 2) * (n : ℝ) ^ ((p - 1) / 2) = 1 := by
        rw [← Real.rpow_add hn_pos]
        have hexp : (1 - p) / 2 + (p - 1) / 2 = 0 := by ring
        rw [hexp, Real.rpow_zero]
      rw [h3, one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)

/-- **Theorem 4.7 (Isometric embedding at $p = 1$, `main.tex:503,524`).** The Hamming cube $H_n$
has $1$-negative type. -/
theorem hammingCube_hasPNegativeType_one (n : ℕ) :
    HasPNegativeType (hammingDist n) 1 := by
  rw [basic_negative_type_hilbert_iff (hammingDist_isSemimetric n) 1]
  exact ⟨EuclideanSpace ℝ (Fin n), inferInstance, inferInstance, inferInstance,
    hammingCubeEmbedding n, dist_hammingCubeEmbedding_eq_rpow_half n⟩

private lemma hammingCube_hasPNegativeType_of_le_one (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasPNegativeType (hammingDist n) p := by
  rw [hasPNegativeType_iff_isSemimetricPNegativeType]
  exact (hammingDist_isSemimetric n).isSemimetricPNegativeType_mono
    ((hasPNegativeType_iff_isSemimetricPNegativeType _ _).mp
      (hammingCube_hasPNegativeType_one n)) hp0 hp1

/-- **Supremal negative type of the Hamming cube (`main.tex:524`).** For $n \ge 2$,
$\wp_{H_n} = 1$. -/
theorem hammingCube_supremalSemimetricPNegativeType {n : ℕ} (hn : 2 ≤ n) :
    Metric.supremalSemimetricPNegativeType (hammingDist n) = 1 := by
  apply le_antisymm
  · rw [Metric.supremalSemimetricPNegativeType_def]
    refine sSup_le ?_
    rintro _ ⟨p, ⟨_, hp_neg⟩, rfl⟩
    have hdist1 : HasDistortedPNegativeType (hammingDist n) p 1 :=
      (hasDistortedPNegativeType_one_iff (hammingDist n) p).mp
        ((hasPNegativeType_iff_isSemimetricPNegativeType _ _).mpr hp_neg)
    have hquad := (hasDistortedPNegativeType_fintype_iff (hammingDist n) p 1).mp hdist1
      (hammingWitnessMatrix n) (hammingWitnessMatrix_isCenteredPosSemidef hn)
    have hrpow : (n : ℝ) ^ ((p - 1) / 2) ≤ 1 :=
      (hammingWitnessMatrix_quad_nonpos_iff hn zero_le_one).mp hquad
    have hn_gt_one : (1 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hexp : (p - 1) / 2 ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have h1 : (1 : ℝ) < (n : ℝ) ^ ((p - 1) / 2) := Real.one_lt_rpow hn_gt_one hgt
      linarith
    have hp1 : p ≤ 1 := by linarith
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1
  · have hle := Metric.le_supremalSemimetricPNegativeType_of
      ((hasPNegativeType_iff_isSemimetricPNegativeType _ _).mp
        (hammingCube_hasPNegativeType_one n))
    simpa only [ENNReal.ofReal_one] using hle

private lemma HasDistortedPNegativeType.mono_distortion_finite {X : Type*} [Finite X]
    {d : X → X → ℝ} (hd : Metric.IsSemimetric d) {p C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₁₂ : C₁ ≤ C₂)
    (h : HasDistortedPNegativeType d p C₁) : HasDistortedPNegativeType d p C₂ := by
  cases nonempty_fintype X
  rw [hasDistortedPNegativeType_fintype_iff] at h ⊢
  intro Q hQ
  have hmono := Metric.distortedQuad_mono
    (fun i j ↦ (hd.semimetricDistPow p).nonneg i j) hC₁ hC₁₂ Q
  exact hmono.trans (h Q hQ)

private lemma HasStrictDistortedPNegativeType.mono_distortion_finite {X : Type*} [Finite X]
    {d : X → X → ℝ} (hd : Metric.IsSemimetric d) {p C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₁₂ : C₁ ≤ C₂)
    (h : HasStrictDistortedPNegativeType d p C₁) :
    HasStrictDistortedPNegativeType d p C₂ := by
  cases nonempty_fintype X
  rw [hasStrictDistortedPNegativeType_fintype_iff] at h ⊢
  intro Q hQ hQ_ne
  have hmono := Metric.distortedQuad_mono
    (fun i j ↦ (hd.semimetricDistPow p).nonneg i j) hC₁ hC₁₂ Q
  exact hmono.trans_lt (h Q hQ hQ_ne)

/-- **Corollary 4.8 (`main.tex:527-531`).** For $n \ge 2$, $0 \le p < \infty$, and
$1 \le C < \infty$, the Hamming cube $H_n$ has $p$-negative type with distortion $C$ if and only if
$p \le 1$ or $C \ge n^{(p-1)/2}$. -/
theorem hammingCube_hasDistortedPNegativeType_iff {n : ℕ} (hn : 2 ≤ n)
    {p C : ℝ} (hp : 0 ≤ p) (hC : 1 ≤ C) :
    HasDistortedPNegativeType (hammingDist n) p C ↔
      p ≤ 1 ∨ (n : ℝ) ^ ((p - 1) / 2) ≤ C := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hp1 : p ≤ 1
    · exact Or.inl hp1
    · right
      have hquad := (hasDistortedPNegativeType_fintype_iff (hammingDist n) p C).mp h
        (hammingWitnessMatrix n) (hammingWitnessMatrix_isCenteredPosSemidef hn)
      exact (hammingWitnessMatrix_quad_nonpos_iff hn (zero_le_one.trans hC)).mp hquad
  · rcases h with hp1 | hC_ge
    · have h1 : HasDistortedPNegativeType (hammingDist n) p 1 :=
        (hasDistortedPNegativeType_one_iff (hammingDist n) p).mp
          (hammingCube_hasPNegativeType_of_le_one n hp hp1)
      exact h1.mono_distortion_finite (hammingDist_isSemimetric n) zero_le_one hC
    · by_cases hp1 : 1 ≤ p
      · have hdp := (hammingDist_isSemimetric n).semimetricDistPow (p / 2)
        have hdist : Metric.HasSemimetricDistortion
            (Metric.semimetricDistPow (hammingDist n) (p / 2)) dist C
            (hammingCubeEmbedding n) :=
          (hammingCubeEmbedding_hasSemimetricDistortion hn hp1).mono
            (fun x y ↦ hdp.nonneg x y) hC_ge
        have hn_le_card : n ≤ Fintype.card (HammingVertex n) := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          exact Nat.lt_two_pow_self.le
        let emb : Fin n ↪ Fin (Fintype.card (HammingVertex n)) := Fin.castLEEmb hn_le_card
        let Ψ : HammingVertex n →
            EuclideanSpace ℝ (Fin (Fintype.card (HammingVertex n))) :=
          fun x ↦ WithLp.toLp 2 fun k ↦
            if hk : ∃ i : Fin n, emb i = k then
              (hammingCubeEmbedding n x).ofLp hk.choose
            else 0
        have hΨ : Metric.HasSemimetricDistortion
            (Metric.semimetricDistPow (hammingDist n) (p / 2)) dist C Ψ := by
          obtain ⟨s, hs, hbound⟩ := Metric.hasSemimetricDistortion_iff.mp hdist
          refine Metric.hasSemimetricDistortion_iff.mpr ⟨s, hs, fun x y ↦ ?_⟩
          have hdist_eq : dist (Ψ x) (Ψ y) =
              dist (hammingCubeEmbedding n x) (hammingCubeEmbedding n y) := by
            refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
            rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
              EuclideanSpace.real_norm_sq_eq]
            have hsum_emb :
                (∑ k : Fin (Fintype.card (HammingVertex n)),
                  ((Ψ x - Ψ y).ofLp k) ^ 2) =
                ∑ i : Fin n, ((Ψ x - Ψ y).ofLp (emb i)) ^ 2 := by
              rw [← Finset.sum_subset (Finset.univ.image emb).subset_univ]
              · exact Finset.sum_image fun i _ j _ hij ↦ emb.injective hij
              · intro k _ hk
                rw [Finset.mem_image] at hk
                have hnot : ¬ ∃ i : Fin n, emb i = k := by
                  push Not at hk ⊢
                  intro i
                  exact hk i (Finset.mem_univ i)
                simp [Ψ, PiLp.sub_apply, hnot]
            rw [hsum_emb]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hex : ∃ j : Fin n, emb j = emb i := ⟨i, rfl⟩
            have hchoose : hex.choose = i := emb.injective hex.choose_spec
            simp only [Ψ, PiLp.sub_apply, hex, ↓reduceDIte, hchoose]
          rw [hdist_eq]
          exact hbound x y
        have hquad_all :=
          (hdp.exists_euclidean_hasSemimetricDistortion_iff_forall_centeredPosSemidef hC).mp
            ⟨Ψ, hΨ⟩
        rw [hasDistortedPNegativeType_fintype_iff]
        intro Q hQ
        have hpow : (fun x y : HammingVertex n ↦
            Metric.semimetricDistPow (hammingDist n) (p / 2) x y ^ 2) =
            Metric.semimetricDistPow (hammingDist n) p := by
          ext x y
          exact Metric.semimetricDistPow_div_two_sq p (hammingDist_nonneg n x y)
        rw [← hpow]
        exact hquad_all Q hQ
      · push Not at hp1
        have h1 : HasDistortedPNegativeType (hammingDist n) p 1 :=
          (hasDistortedPNegativeType_one_iff (hammingDist n) p).mp
            (hammingCube_hasPNegativeType_of_le_one n hp hp1.le)
        exact h1.mono_distortion_finite (hammingDist_isSemimetric n) zero_le_one hC

/-- **Corollary 4.9 (`main.tex:536-540`).** For $n \ge 2$, $0 \le p < \infty$, and
$1 \le C < \infty$, the Hamming cube $H_n$ has strict $p$-negative type with distortion $C$ if and
only if $p < 1$ or $C > n^{(p-1)/2}$. -/
theorem hammingCube_hasStrictDistortedPNegativeType_iff {n : ℕ} (hn : 2 ≤ n)
    {p C : ℝ} (hp : 0 ≤ p) (hC : 1 ≤ C) :
    HasStrictDistortedPNegativeType (hammingDist n) p C ↔
      p < 1 ∨ (n : ℝ) ^ ((p - 1) / 2) < C := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hp1 : p < 1
    · exact Or.inl hp1
    · right
      have hquad := (hasStrictDistortedPNegativeType_fintype_iff (hammingDist n) p C).mp h
        (hammingWitnessMatrix n) (hammingWitnessMatrix_isCenteredPosSemidef hn)
        (hammingWitnessMatrix_ne_zero hn)
      exact (hammingWitnessMatrix_quad_neg_iff hn (zero_le_one.trans hC)).mp hquad
  · rcases h with hp1 | hC_gt
    · have hstrict : HasStrictPNegativeType (hammingDist n) p :=
        basic_negative_type_strict_of_lt (hammingDist_isSemimetric n) hp hp1
          (hammingCube_hasPNegativeType_one n)
      have h1 : HasStrictDistortedPNegativeType (hammingDist n) p 1 :=
        (hasStrictDistortedPNegativeType_one_iff (hammingDist n) p).mp hstrict
      exact h1.mono_distortion_finite (hammingDist_isSemimetric n) zero_le_one hC
    · by_cases hp1 : p < 1
      · have hstrict : HasStrictPNegativeType (hammingDist n) p :=
          basic_negative_type_strict_of_lt (hammingDist_isSemimetric n) hp hp1
            (hammingCube_hasPNegativeType_one n)
        have h1 : HasStrictDistortedPNegativeType (hammingDist n) p 1 :=
          (hasStrictDistortedPNegativeType_one_iff (hammingDist n) p).mp hstrict
        exact h1.mono_distortion_finite (hammingDist_isSemimetric n) zero_le_one hC
      · push Not at hp1
        have hp_pos : 0 < p := zero_lt_one.trans_le hp1
        have hn_one : (1 : ℝ) ≤ (n : ℝ) := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hC₁_one : 1 ≤ (n : ℝ) ^ ((p - 1) / 2) := Real.one_le_rpow hn_one (by linarith)
        have hdist : HasDistortedPNegativeType (hammingDist n) p ((n : ℝ) ^ ((p - 1) / 2)) :=
          (hammingCube_hasDistortedPNegativeType_iff hn hp hC₁_one).mpr (Or.inr le_rfl)
        exact hdist.strict_of_lt_distortion (hammingDist_isSemimetric n) hp_pos hC₁_one hC_gt

private lemma hammingVertex_two_le_card {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ Fintype.card (HammingVertex n) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  calc 2 ≤ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn

/-- **Theorem 4.7 (Euclidean distortion for $0 \le p \le 1$, `main.tex:498`).** For $n \ge 2$ and
$0 \le p \le 1$, $c_2(H_n, d_X^{p/2}) = 1$. -/
theorem hammingCube_euclideanDistortion_toReal_of_le_one {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (euclideanDistortion (Metric.semimetricDistPow (hammingDist n) (p / 2))).toReal = 1 := by
  have hd := hammingDist_isSemimetric n
  have hdp := hd.semimetricDistPow (p / 2)
  have hcard := hammingVertex_two_le_card hn
  rw [← sq_eq_sq₀ ENNReal.toReal_nonneg zero_le_one, one_pow,
    euclideanDistortion_distPow_sq_eq_max_one_sSup hcard hd p]
  have hle_one : sSup (Matrix.llrRatio (Metric.semimetricDistPow (hammingDist n) (p / 2)) ''
      Matrix.centeredPosSemidefUnit (HammingVertex n)) ≤ 1 := by
    have hne_set : (Matrix.llrRatio (Metric.semimetricDistPow (hammingDist n) (p / 2)) ''
        Matrix.centeredPosSemidefUnit (HammingVertex n)).Nonempty :=
      (Matrix.nonempty_centeredPosSemidefUnit_of_two_le_card hcard).image _
    refine csSup_le hne_set ?_
    rintro _ ⟨Q, hQ_mem, rfl⟩
    obtain ⟨hQ, hpos1⟩ := Matrix.mem_centeredPosSemidefUnit_iff.mp hQ_mem
    have hQ_ne : Q ≠ 0 := by
      intro h0
      rw [h0, Matrix.posEntrySum_zero] at hpos1
      exact zero_ne_one hpos1
    have hdist1 : HasDistortedPNegativeType (hammingDist n) p 1 :=
      (hasDistortedPNegativeType_one_iff (hammingDist n) p).mp
        (hammingCube_hasPNegativeType_of_le_one n hp0 hp1)
    have hquad := (hasDistortedPNegativeType_fintype_iff (hammingDist n) p 1).mp hdist1 Q hQ
    have hpow : (fun x y : HammingVertex n ↦
        Metric.semimetricDistPow (hammingDist n) (p / 2) x y ^ 2) =
        Metric.semimetricDistPow (hammingDist n) p := by
      ext x y
      exact Metric.semimetricDistPow_div_two_sq p (hammingDist_nonneg n x y)
    rw [← hpow] at hquad
    simpa only [one_pow] using (Matrix.llrRatio_le_sq_iff hdp hQ hQ_ne 1).mpr hquad
  exact max_eq_left hle_one

private lemma hsSup_llrRatio_hammingCube {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    sSup (Matrix.llrRatio (Metric.semimetricDistPow (hammingDist n) (p / 2)) ''
      Matrix.centeredPosSemidefUnit (HammingVertex n)) =
      ((n : ℝ) ^ ((p - 1) / 2)) ^ 2 := by
  have hd := hammingDist_isSemimetric n
  have hdp := hd.semimetricDistPow (p / 2)
  have hcard := hammingVertex_two_le_card hn
  have hn_two : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by linarith
  let C : ℝ := (n : ℝ) ^ ((p - 1) / 2)
  have hC_one : 1 ≤ C := Real.one_le_rpow hn_one (by linarith)
  have hpow : (fun x y : HammingVertex n ↦
      Metric.semimetricDistPow (hammingDist n) (p / 2) x y ^ 2) =
      Metric.semimetricDistPow (hammingDist n) p := by
    ext x y
    exact Metric.semimetricDistPow_div_two_sq p (hammingDist_nonneg n x y)
  apply le_antisymm
  · have hne_set : (Matrix.llrRatio (Metric.semimetricDistPow (hammingDist n) (p / 2)) ''
        Matrix.centeredPosSemidefUnit (HammingVertex n)).Nonempty :=
      (Matrix.nonempty_centeredPosSemidefUnit_of_two_le_card hcard).image _
    refine csSup_le hne_set ?_
    rintro _ ⟨Q, hQ_mem, rfl⟩
    obtain ⟨hQ, hpos1⟩ := Matrix.mem_centeredPosSemidefUnit_iff.mp hQ_mem
    have hQ_ne : Q ≠ 0 := by
      intro h0
      rw [h0, Matrix.posEntrySum_zero] at hpos1
      exact zero_ne_one hpos1
    have hdistC : HasDistortedPNegativeType (hammingDist n) p C :=
      (hammingCube_hasDistortedPNegativeType_iff hn (zero_le_one.trans hp) hC_one).mpr
        (Or.inr le_rfl)
    have hquad := (hasDistortedPNegativeType_fintype_iff (hammingDist n) p C).mp hdistC Q hQ
    rw [← hpow] at hquad
    exact (Matrix.llrRatio_le_sq_iff hdp hQ hQ_ne C).mpr hquad
  · have hQ₀ := hammingWitnessMatrix_isCenteredPosSemidef hn
    have hQ₀_ne := hammingWitnessMatrix_ne_zero hn
    have hs_pos : 0 < Matrix.posEntrySum (hammingWitnessMatrix n) :=
      hQ₀.posEntrySum_pos_of_ne_zero hQ₀_ne
    let Q₁ := (Matrix.posEntrySum (hammingWitnessMatrix n))⁻¹ • hammingWitnessMatrix n
    have hQ₁ : Q₁.IsCenteredPosSemidef := hQ₀.smul (inv_nonneg.mpr hs_pos.le)
    have hQ₁_sum : Matrix.posEntrySum Q₁ = 1 := by
      rw [Matrix.posEntrySum_smul (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne']
    have hQ₁_mem : Q₁ ∈ Matrix.centeredPosSemidefUnit (HammingVertex n) :=
      Matrix.mem_centeredPosSemidefUnit_iff.mpr ⟨hQ₁, hQ₁_sum⟩
    have hquad0 : Metric.distortedQuad
        (fun x y : HammingVertex n ↦
          Metric.semimetricDistPow (hammingDist n) (p / 2) x y ^ 2) C
        (hammingWitnessMatrix n) = 0 := by
      rw [hpow, distortedQuad_hammingWitnessMatrix hn p C]
      have hpow_split : (n : ℝ) ^ p = C ^ 2 * (n : ℝ) := by
        dsimp only [C]
        rw [← Real.rpow_two ((n : ℝ) ^ ((p - 1) / 2)), ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_add_one hn_pos.ne']
        congr 1
        ring
      rw [hpow_split, sub_self, mul_zero]
    have hratio0 : Matrix.llrRatio (Metric.semimetricDistPow (hammingDist n) (p / 2))
        (hammingWitnessMatrix n) = C ^ 2 := by
      apply le_antisymm
      · exact (Matrix.llrRatio_le_sq_iff hdp hQ₀ hQ₀_ne C).mpr hquad0.le
      · by_contra hlt
        push Not at hlt
        have hC_pos : 0 < C := zero_lt_one.trans_le hC_one
        let r := Real.sqrt (Matrix.llrRatio
          (Metric.semimetricDistPow (hammingDist n) (p / 2)) (hammingWitnessMatrix n))
        have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
        have hr_lt : r < C := (Real.sqrt_lt' hC_pos).mpr hlt
        have hr_sq : Matrix.llrRatio (Metric.semimetricDistPow (hammingDist n) (p / 2))
            (hammingWitnessMatrix n) ≤ r ^ 2 :=
          (Real.sq_sqrt (Matrix.llrRatio_nonneg _ _)).ge
        have hquad_r := (Matrix.llrRatio_le_sq_iff hdp hQ₀ hQ₀_ne r).mp hr_sq
        have hstrict := Metric.distortedQuad_strict_mono
          (fun x y hxy ↦ sq_pos_of_pos (hdp.pos_of_ne hxy)) hr_nonneg hr_lt hQ₀ hQ₀_ne
        linarith
    have hratio1 : Matrix.llrRatio (Metric.semimetricDistPow (hammingDist n) (p / 2)) Q₁ =
        C ^ 2 := by
      rw [Matrix.llrRatio_smul _ (inv_pos.mpr hs_pos), hratio0]
    have hbdd : BddAbove (Matrix.llrRatio (Metric.semimetricDistPow (hammingDist n) (p / 2)) ''
        Matrix.centeredPosSemidefUnit (HammingVertex n)) :=
      ((Matrix.isCompact_centeredPosSemidefUnit (HammingVertex n)).image_of_continuousOn
        (Matrix.continuousOn_llrRatio hdp)).bddAbove
    exact le_csSup hbdd ⟨Q₁, hQ₁_mem, hratio1⟩

/-- **Theorem 4.7 (Euclidean distortion for $p \ge 1$, `main.tex:498`).** For $n \ge 2$ and
$p \ge 1$, $c_2(H_n, d_X^{p/2}) = n^{(p-1)/2}$. -/
theorem hammingCube_euclideanDistortion_toReal_of_one_le {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 1 ≤ p) :
    (euclideanDistortion (Metric.semimetricDistPow (hammingDist n) (p / 2))).toReal =
      (n : ℝ) ^ ((p - 1) / 2) := by
  have hd := hammingDist_isSemimetric n
  have hcard := hammingVertex_two_le_card hn
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hC_one : 1 ≤ (n : ℝ) ^ ((p - 1) / 2) := Real.one_le_rpow hn_one (by linarith)
  have hC_nonneg : 0 ≤ (n : ℝ) ^ ((p - 1) / 2) := zero_le_one.trans hC_one
  have h1_le_Csq : 1 ≤ ((n : ℝ) ^ ((p - 1) / 2)) ^ 2 := by nlinarith
  rw [← sq_eq_sq₀ ENNReal.toReal_nonneg hC_nonneg,
    euclideanDistortion_distPow_sq_eq_max_one_sSup hcard hd p,
    hsSup_llrRatio_hammingCube hn hp, max_eq_right h1_le_Csq]

/-- **Theorem 4.7 (Optimality of $\phi : H_n \hookrightarrow \mathbb{R}^n$, `main.tex:497`).**
For $n \ge 2$ and $p \ge 1$, the canonical inclusion $\phi(x) = x$ achieves the optimal Euclidean
distortion of $(H_n, d_X^{p/2})$. -/
theorem hammingCubeEmbedding_semimetricDistortion {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p) :
    Metric.semimetricDistortion (Metric.semimetricDistPow (hammingDist n) (p / 2)) dist
      (hammingCubeEmbedding n) =
      Metric.infEuclideanDistortion (Metric.semimetricDistPow (hammingDist n) (p / 2)) := by
  have hdp := (hammingDist_isSemimetric n).semimetricDistPow (p / 2)
  have hcard := hammingVertex_two_le_card hn
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hC_one : 1 ≤ (n : ℝ) ^ ((p - 1) / 2) := Real.one_le_rpow hn_one (by linarith)
  have hC_nonneg : 0 ≤ (n : ℝ) ^ ((p - 1) / 2) := zero_le_one.trans hC_one
  have h1_le_Csq : 1 ≤ ((n : ℝ) ^ ((p - 1) / 2)) ^ 2 := by nlinarith
  have hmap_le : Metric.semimetricDistortion (Metric.semimetricDistPow (hammingDist n) (p / 2)) dist
      (hammingCubeEmbedding n) ≤ ENNReal.ofReal ((n : ℝ) ^ ((p - 1) / 2)) :=
    Metric.semimetricDistortion_le_ofReal hC_one
      (hammingCubeEmbedding_hasSemimetricDistortion hn hp)
  have heuc_le : Metric.infEuclideanDistortion (Metric.semimetricDistPow (hammingDist n) (p / 2)) ≤
      Metric.semimetricDistortion (Metric.semimetricDistPow (hammingDist n) (p / 2)) dist
        (hammingCubeEmbedding n) := by
    refine (Metric.infEuclideanDistortion_le_infFiniteEuclideanDistortion _ n).trans ?_
    rw [Metric.infFiniteEuclideanDistortion_def]
    exact Metric.infSemimetricDistortion_le_semimetricDistortion _ _ _
  have heuc_toReal :
      (Metric.infEuclideanDistortion (Metric.semimetricDistPow (hammingDist n) (p / 2))).toReal =
        (n : ℝ) ^ ((p - 1) / 2) := by
    rw [← sq_eq_sq₀ ENNReal.toReal_nonneg hC_nonneg,
      hdp.toReal_infEuclideanDistortion_sq_eq_max_one_sSup hcard,
      hsSup_llrRatio_hammingCube hn hp, max_eq_right h1_le_Csq]
  have heuc_eq :
      Metric.infEuclideanDistortion (Metric.semimetricDistPow (hammingDist n) (p / 2)) =
        ENNReal.ofReal ((n : ℝ) ^ ((p - 1) / 2)) := by
    rw [← heuc_toReal, ENNReal.ofReal_toReal hdp.infEuclideanDistortion_ne_top_of_finite]
  exact le_antisymm (heuc_eq ▸ hmap_le) heuc_le

/-- **Theorem 4.7 (`Hamming Cube Embedding`, `main.tex:496-500`).** Summary of optimal distortion
embedding, supremal negative type, and exact $c_2(H_n, d_X^{p/2})$ formulas for $n \ge 2$. -/
theorem hammingCube_optimal_embedding {n : ℕ} (hn : 2 ≤ n) :
    (∀ {p : ℝ}, 1 ≤ p →
      Metric.semimetricDistortion (Metric.semimetricDistPow (hammingDist n) (p / 2)) dist
        (hammingCubeEmbedding n) =
        Metric.infEuclideanDistortion (Metric.semimetricDistPow (hammingDist n) (p / 2))) ∧
    Metric.supremalSemimetricPNegativeType (hammingDist n) = 1 ∧
    (∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      (euclideanDistortion (Metric.semimetricDistPow (hammingDist n) (p / 2))).toReal = 1) ∧
    (∀ {p : ℝ}, 1 ≤ p →
      (euclideanDistortion (Metric.semimetricDistPow (hammingDist n) (p / 2))).toReal =
        (n : ℝ) ^ ((p - 1) / 2)) :=
  ⟨fun hp ↦ hammingCubeEmbedding_semimetricDistortion hn hp,
   hammingCube_supremalSemimetricPNegativeType hn,
   fun hp0 hp1 ↦ hammingCube_euclideanDistortion_toReal_of_le_one hn hp0 hp1,
   fun hp ↦ hammingCube_euclideanDistortion_toReal_of_one_le hn hp⟩

end HammingCube

end Papers.arxiv_2309_16070

end
