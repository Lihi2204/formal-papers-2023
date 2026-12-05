module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayato Isa, "Generalized Werner's formula
   and the connection between trigonometry with target sum problems", arXiv:2311.03398 (v1),
   https://arxiv.org/abs/2311.03398. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2311_03398.TargetSum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trigonometric Product-to-Sum Identities and Generalized Werner's Formula

This module establishes the trigonometric sum and product identities leading to Generalized
Werner's formula (`generalized_werner_formula`):

- `Papers.arxiv_2311_03398.prefixSignProd`: the partial sign product $\prod_{j=1}^m e_j$.
- `Papers.arxiv_2311_03398.integral_cos_int_mul`: orthogonality integral
  $\int_{-q\pi}^{p\pi} \cos(kx)\,dx$.
- `Papers.arxiv_2311_03398.integral_sin_int_mul_of_even_add`: vanishing integral
  $\int_{-q\pi}^{p\pi} \sin(kx)\,dx = 0$ when $p + q$ is even.
- `Papers.arxiv_2311_03398.integral_sum_cos_eq_targetSum_mul_pi`: Lemma 2 of the paper.
- `Papers.arxiv_2311_03398.prod_cos_eq_sum_cos`: Lemma 3 of the paper (product of cosines as a
  sum over sign choices).
- `Papers.arxiv_2311_03398.generalized_werner_formula`: Lemma 4 of the paper ("Generalized
  Werner's formula").

## Source correspondence

- `main.tex`, Section 2, Lemma 2 (`lines 77-95`):
  `integral_sum_cos_eq_targetSum_mul_pi`.
- `main.tex`, Section 2, Lemma 3 (`lines 97-116`):
  `prod_cos_eq_sum_cos`.
- `main.tex`, Section 2, Lemma 4 (`lines 118-139`):
  `generalized_werner_formula`.
-/

public section

namespace Papers.arxiv_2311_03398

/-- Partial product $\prod_{j=1}^m e_j$ of the first `m` signs of `s : Fin n → Bool`. -/
def prefixSignProd {n : ℕ} (m : ℤ) (s : Fin n → Bool) : ℤ :=
  ∏ j : Fin n with (j.1 + 1 : ℤ) ≤ m, signVal (s j)

lemma prefixSignProd_def {n : ℕ} (m : ℤ) (s : Fin n → Bool) :
    prefixSignProd m s = ∏ j : Fin n with (j.1 + 1 : ℤ) ≤ m, signVal (s j) := by
  rw [prefixSignProd]

@[simp]
lemma prefixSignProd_neg_one {n : ℕ} (s : Fin n → Bool) : prefixSignProd (-1) s = 1 := by
  rw [prefixSignProd_def]
  apply Finset.prod_eq_one
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  omega

@[simp]
lemma prefixSignProd_zero {n : ℕ} (s : Fin n → Bool) : prefixSignProd 0 s = 1 := by
  rw [prefixSignProd_def]
  apply Finset.prod_eq_one
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  omega

lemma prefixSignProd_step {n : ℕ} {m : ℤ} (hm0 : 0 ≤ m) (hmn : m < n) (s : Fin n → Bool) :
    prefixSignProd (m + 1) s = signVal (s ⟨m.toNat, by omega⟩) * prefixSignProd m s := by
  let k : Fin n := ⟨m.toNat, by omega⟩
  have hfilter :
      (Finset.univ.filter fun j : Fin n ↦ (j.1 + 1 : ℤ) ≤ m + 1) =
        insert k (Finset.univ.filter fun j : Fin n ↦ (j.1 + 1 : ℤ) ≤ m) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, k]
    omega
  have hk_not_mem : k ∉ (Finset.univ.filter fun j : Fin n ↦ (j.1 + 1 : ℤ) ≤ m) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, k]
    omega
  rw [prefixSignProd_def, hfilter, Finset.prod_insert hk_not_mem, prefixSignProd_def]

lemma prefixSignProd_update_of_ge {n : ℕ} {m : ℤ} (k : Fin n) (hmk : m ≤ k.1)
    (s : Fin n → Bool) (c : Bool) :
    prefixSignProd m (Function.update s k c) = prefixSignProd m s := by
  rw [prefixSignProd_def, prefixSignProd_def]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hjk : j ≠ k := by
    intro heq
    subst heq
    omega
  simp [Function.update_of_ne hjk]

/-- Parity relation between $\prod_{j=1}^m e_j$ and the count of positive signs among
`b₁, ..., bₘ` when `1 ≤ m ≤ n` and `m` is odd: `-(∏_{j=1}^m e_j)` is `1` if the positive-sign
count is even and `-1` otherwise. -/
lemma neg_prefixSignProd_eq_ite_even {n : ℕ} {m : ℤ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hm_odd : Odd m) (s : Fin n → Bool) :
    -(prefixSignProd m s : ℝ) = if Even (posSignCount m s) then 1 else -1 := by
  let F : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j.1 + 1 : ℤ) ≤ m
  let Fpos : Finset (Fin n) := F.filter fun j ↦ s j = true
  let Fneg : Finset (Fin n) := F.filter fun j ↦ ¬(s j = true)
  have hF_card : F.card = m.toNat := by
    have hbij : F.card = (Finset.range m.toNat).card := by
      refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
      · intro j hj
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]
        omega
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro r hr
        simp only [Finset.mem_range] at hr
        refine ⟨⟨r, by omega⟩, ?_, rfl⟩
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    rw [hbij, Finset.card_range]
  have hFpos_card : Fpos.card = posSignCount m s := by
    rw [posSignCount_def]
    congr 1
    ext j
    simp only [Fpos, F, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum_card : Fpos.card + Fneg.card = F.card :=
    Finset.card_filter_add_card_filter_not (fun j ↦ s j = true)
  have hprod : prefixSignProd m s = (-1 : ℤ) ^ Fneg.card := by
    rw [prefixSignProd_def]
    change ∏ j ∈ F, signVal (s j) = (-1 : ℤ) ^ Fneg.card
    rw [← Finset.prod_filter_mul_prod_filter_not F (fun j ↦ s j = true)]
    have h1 : ∏ j ∈ Fpos, signVal (s j) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp only [Fpos, Finset.mem_filter] at hj
      simp [hj.2]
    have h2 : ∏ j ∈ Fneg, signVal (s j) = (-1 : ℤ) ^ Fneg.card := by
      calc
        ∏ j ∈ Fneg, signVal (s j) = ∏ _j ∈ Fneg, (-1 : ℤ) := by
          apply Finset.prod_congr rfl
          intro j hj
          simp only [Fneg, Finset.mem_filter] at hj
          cases hsj : s j
          · simp
          · exact absurd hsj hj.2
        _ = (-1 : ℤ) ^ Fneg.card := Finset.prod_const (-1 : ℤ)
    change (∏ j ∈ Fpos, signVal (s j)) * (∏ j ∈ Fneg, signVal (s j)) = (-1 : ℤ) ^ Fneg.card
    rw [h1, h2, one_mul]
  have hm_odd_nat : Odd m.toNat := by
    obtain ⟨r, hr⟩ := hm_odd
    refine ⟨r.toNat, ?_⟩
    omega
  have hparity : Even (posSignCount m s) ↔ Odd Fneg.card := by
    rw [← hFpos_card]
    have hsum : Fpos.card + Fneg.card = m.toNat := hsum_card.trans hF_card
    obtain ⟨t, ht⟩ := hm_odd_nat
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨t - a, ?_⟩
      omega
    · rintro ⟨b, hb⟩
      refine ⟨t - b, ?_⟩
      omega
  rw [hprod]
  split_ifs with heven
  · have hodd_neg : Odd Fneg.card := hparity.mp heven
    rw [hodd_neg.neg_one_pow]
    norm_num
  · have heven_neg : Even Fneg.card := Nat.not_odd_iff_even.mp (fun h ↦ heven (hparity.mpr h))
    rw [heven_neg.neg_one_pow]
    norm_num

/-- Orthogonality integral $\int_{-q\pi}^{p\pi} \cos(kx)\,dx$ for integers `k, p, q`. -/
lemma integral_cos_int_mul (k p q : ℤ) :
    (∫ x in ((-q : ℤ) : ℝ) * Real.pi..((p : ℤ) : ℝ) * Real.pi, Real.cos ((k : ℝ) * x)) =
      if k = 0 then ((p + q : ℤ) : ℝ) * Real.pi else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, Int.cast_neg, Int.cast_add]
    ring
  · have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hk_ne, integral_cos]
    have h1 : (k : ℝ) * (((p : ℤ) : ℝ) * Real.pi) = ((k * p : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    have h2 : (k : ℝ) * (((-q : ℤ) : ℝ) * Real.pi) = ((k * (-q) : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [h1, h2, Real.sin_int_mul_pi, Real.sin_int_mul_pi]
    simp

/-- Vanishing integral $\int_{-q\pi}^{p\pi} \sin(kx)\,dx = 0$ for any integer `k` whenever
`p + q` is even. -/
lemma integral_sin_int_mul_of_even_add (k : ℤ) {p q : ℤ} (hpq : Even (p + q)) :
    (∫ x in ((-q : ℤ) : ℝ) * Real.pi..((p : ℤ) : ℝ) * Real.pi, Real.sin ((k : ℝ) * x)) = 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sin x) hk_ne, integral_sin]
    have h1 : (k : ℝ) * (((-q : ℤ) : ℝ) * Real.pi) = ((k * (-q) : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    have h2 : (k : ℝ) * (((p : ℤ) : ℝ) * Real.pi) = ((k * p : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [h1, h2, Real.cos_int_mul_pi, Real.cos_int_mul_pi]
    obtain ⟨r, hr⟩ := hpq
    have hkp : k * p = k * (-q) + 2 * (k * r) := by
      calc
        k * p = k * (p + q) + k * (-q) := by ring
        _ = k * (r + r) + k * (-q) := by rw [hr]
        _ = k * (-q) + 2 * (k * r) := by ring
    have htwo : (-1 : ℝ) ^ (2 * (k * r)) = 1 := by
      rw [zpow_mul]
      norm_num
    have hpow : (-1 : ℝ) ^ (k * p) = (-1 : ℝ) ^ (k * (-q)) := by
      rw [hkp, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), htwo, mul_one]
    simp [hpow]

/-- **Lemma 2** (`main.tex`, lines 77–95): For every sequence $X_n = \{b_i\}_{i=0}^n$,
$$\int_0^\pi \sum_{s \in \{1,-1\}^n} \cos((-b_0 + e_1 b_1 + \dots + e_n b_n)x)\,dx = T(X_n)\pi.$$ -/
lemma integral_sum_cos_eq_targetSum_mul_pi {n : ℕ} (b : Fin (n + 1) → ℤ) :
    (∫ x in (0 : ℝ)..Real.pi,
      ∑ s : Fin n → Bool, Real.cos (((-b 0 + signedSum b s : ℤ) : ℝ) * x)) =
      (targetSum b : ℝ) * Real.pi := by
  have hint :
      ∀ s ∈ (Finset.univ : Finset (Fin n → Bool)),
        IntervalIntegrable
          (fun x ↦ Real.cos (((-b 0 + signedSum b s : ℤ) : ℝ) * x))
          MeasureTheory.volume 0 Real.pi := fun s _ ↦
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint]
  have h0 : ∀ k : ℤ,
      (∫ x in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * x)) = if k = 0 then Real.pi else 0 := by
    intro k
    have h := integral_cos_int_mul k 1 0
    simpa using h
  simp_rw [h0]
  have hsum :
      (∑ s : Fin n → Bool, if -b 0 + signedSum b s = 0 then Real.pi else 0) =
        ((Finset.univ.filter fun s : Fin n → Bool ↦ signedSum b s = b 0).card : ℝ) *
          Real.pi := by
    have hrewrite :
        (∑ s : Fin n → Bool, if -b 0 + signedSum b s = 0 then Real.pi else 0) =
          ∑ s : Fin n → Bool, if signedSum b s = b 0 then Real.pi else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      have hcond : (-b 0 + signedSum b s = 0) ↔ (signedSum b s = b 0) := by omega
      by_cases h : signedSum b s = b 0
      · simp [h]
      · simp only [mt hcond.mp h, h, ↓reduceIte]
    rw [hrewrite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, targetSum_def]

private def finSuccBoolEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun s := (Fin.init s, s (Fin.last n))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv s := Fin.snoc_init_self s

private lemma sum_fin_succ_bool {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    (∑ s : Fin (n + 1) → Bool, f s) =
      ∑ s : Fin n → Bool, (f (Fin.snoc s true) + f (Fin.snoc s false)) := by
  rw [← Equiv.sum_comp (finSuccBoolEquiv n) f, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  simp [finSuccBoolEquiv]

/-- **Lemma 3** (`main.tex`, lines 97–116): For every sequence $X_n = \{b_i\}_{i=0}^n$ and real
number $x$,
$$\prod_{i=0}^n \cos(b_i x) = \frac{1}{2^n} \sum_{s \in \{1,-1\}^n}
  \cos((-b_0 + e_1 b_1 + \dots + e_n b_n)x).$$ -/
lemma prod_cos_eq_sum_cos {n : ℕ} (b : Fin (n + 1) → ℤ) (x : ℝ) :
    (∏ i : Fin (n + 1), Real.cos ((b i : ℝ) * x)) =
      (1 / (2 : ℝ) ^ n) *
        ∑ s : Fin n → Bool, Real.cos (((-b 0 + signedSum b s : ℤ) : ℝ) * x) := by
  induction n with
  | zero =>
    simp only [pow_zero, div_one, one_mul, Fintype.sum_unique,
      signedSum_zero, add_zero, Int.cast_neg, neg_mul, Real.cos_neg]
    exact Fin.prod_univ_one (fun i : Fin 1 ↦ Real.cos ((b i : ℝ) * x))
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    have hcast :
        (∏ i : Fin (n + 1), Real.cos ((b i.castSucc : ℝ) * x)) =
          (1 / (2 : ℝ) ^ n) *
            ∑ s : Fin n → Bool,
              Real.cos (((-(b ∘ Fin.castSucc) 0 + signedSum (b ∘ Fin.castSucc) s : ℤ) : ℝ) * x) :=
      ih (b ∘ Fin.castSucc)
    rw [hcast, sum_fin_succ_bool]
    have hterm :
        ∀ s : Fin n → Bool,
          Real.cos (((-(b ∘ Fin.castSucc) 0 + signedSum (b ∘ Fin.castSucc) s : ℤ) : ℝ) * x) *
              Real.cos ((b (Fin.last (n + 1)) : ℝ) * x) =
            (1 / 2 : ℝ) *
              (Real.cos (((-b 0 + signedSum b (Fin.snoc s true) : ℤ) : ℝ) * x) +
                Real.cos (((-b 0 + signedSum b (Fin.snoc s false) : ℤ) : ℝ) * x)) := by
      intro s
      set A : ℝ := (((-b 0 + signedSum (b ∘ Fin.castSucc) s : ℤ) : ℝ) * x)
      set B : ℝ := ((b (Fin.last (n + 1)) : ℝ) * x)
      have hA :
          (((-(b ∘ Fin.castSucc) 0 + signedSum (b ∘ Fin.castSucc) s : ℤ) : ℝ) * x) = A := rfl
      have hplus : (((-b 0 + signedSum b (Fin.snoc s true) : ℤ) : ℝ) * x) = A + B := by
        simp only [signedSum_snoc, signVal_true, one_mul, A, B]
        push_cast
        ring
      have hminus : (((-b 0 + signedSum b (Fin.snoc s false) : ℤ) : ℝ) * x) = A - B := by
        simp only [signedSum_snoc, signVal_false, neg_one_mul, A, B]
        push_cast
        ring
      rw [hA, hplus, hminus]
      have htrig := Real.two_mul_cos_mul_cos A B
      linarith
    rw [mul_assoc, Finset.sum_mul]
    simp_rw [hterm, ← Finset.mul_sum]
    ring

/-- Variant of Lemma 3 with `+b₀` in place of `-b₀`, obtained by applying `prod_cos_eq_sum_cos`
to the sequence with `b₀` negated. -/
lemma prod_cos_eq_sum_cos_pos {n : ℕ} (b : Fin (n + 1) → ℤ) (x : ℝ) :
    (∏ i : Fin (n + 1), Real.cos ((b i : ℝ) * x)) =
      (1 / (2 : ℝ) ^ n) *
        ∑ s : Fin n → Bool, Real.cos (((b 0 + signedSum b s : ℤ) : ℝ) * x) := by
  let b' : Fin (n + 1) → ℤ := Function.update b 0 (-b 0)
  have hprod :
      (∏ i : Fin (n + 1), Real.cos ((b' i : ℝ) * x)) =
        ∏ i : Fin (n + 1), Real.cos ((b i : ℝ) * x) := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = 0
    · subst hi
      simp [b']
    · simp [b', hi]
  have hsum :
      (∑ s : Fin n → Bool, Real.cos (((-b' 0 + signedSum b' s : ℤ) : ℝ) * x)) =
        ∑ s : Fin n → Bool, Real.cos (((b 0 + signedSum b s : ℤ) : ℝ) * x) := by
    apply Finset.sum_congr rfl
    intro s _
    have hb'0 : -b' 0 = b 0 := by simp [b']
    have hs' : signedSum b' s = signedSum b s := by
      rw [signedSum_def, signedSum_def]
      apply Finset.sum_congr rfl
      intro i _
      simp [b', Fin.succ_ne_zero i]
    rw [hb'0, hs']
  rw [← hprod, prod_cos_eq_sum_cos b' x, hsum]

private lemma sum_bool_split_at {n : ℕ} (k : Fin n) (f : (Fin n → Bool) → ℝ) :
    (∑ s : Fin n → Bool, f s) =
      ∑ s : Fin n → Bool,
        if s k = true then (f s + f (Function.update s k false)) else 0 := by
  have hpart := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin n → Bool)) (fun s : Fin n → Bool ↦ s k = true) f
  rw [← Finset.sum_filter, Finset.sum_add_distrib, ← hpart]
  congr 1
  symm
  refine Finset.sum_bij (fun s _ ↦ Function.update s k false) ?_ ?_ ?_ ?_
  · intro s _
    simp
  · intro s₁ hs₁ s₂ hs₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    funext i
    by_cases hik : i = k
    · subst hik; rw [hs₁, hs₂]
    · have := congrFun h i
      simpa [Function.update_of_ne hik] using this
  · intro s' hs'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs'
    have hsk_false : s' k = false := Bool.eq_false_iff.mpr hs'
    refine ⟨Function.update s' k true, by simp, ?_⟩
    funext i
    by_cases hik : i = k
    · subst hik; simp [hsk_false]
    · simp [Function.update_of_ne hik]
  · intro _ _
    rfl

private lemma signedSum_update_false_of_true {n : ℕ} (b : Fin (n + 1) → ℤ) (k : Fin n)
    {s : Fin n → Bool} (hsk : s k = true) :
    signedSum b (Function.update s k false) = signedSum b s - 2 * b k.succ := by
  rw [signedSum_def, signedSum_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hsum_eq :
      (∑ i ∈ Finset.univ.erase k, signVal (Function.update s k false i) * b i.succ) =
        ∑ i ∈ Finset.univ.erase k, signVal (s i) * b i.succ := by
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    simp [Function.update_of_ne hik]
  rw [hsum_eq, Function.update_self, hsk, signVal_false, signVal_true]
  ring

private lemma eq_of_cos_mul_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a : ℝ)
    (h : ∀ x : ℝ, Real.cos (a * x) * f x = Real.cos (a * x) * g x) (x : ℝ) :
    f x = g x := by
  by_cases hcos : Real.cos (a * x) ≠ 0
  · exact mul_left_cancel₀ hcos (h x)
  · push Not at hcos
    have ha : a ≠ 0 := by
      intro ha0
      subst ha0
      simp at hcos
    have hsin_sq : Real.sin (a * x) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (a * x)
      rw [hcos] at this
      linarith
    have hsin_ne : Real.sin (a * x) ≠ 0 := by
      intro hs0
      rw [hs0] at hsin_sq
      norm_num at hsin_sq
    let δ : ℝ := Real.pi / (2 * |a|)
    have hδ : 0 < δ := div_pos Real.pi_pos (mul_pos (by norm_num) (abs_pos.mpr ha))
    have hev : ∀ t ∈ Set.Ioo x (x + δ), f t = g t := by
      intro t ht
      apply mul_left_cancel₀ _ (h t)
      have harg_pos : 0 < |a * (t - x)| := by
        rw [abs_mul]
        exact mul_pos (abs_pos.mpr ha) (abs_pos.mpr (sub_ne_zero.mpr ht.1.ne'))
      have harg_lt : |a * (t - x)| < Real.pi / 2 := by
        rw [abs_mul, abs_of_pos (sub_pos.mpr ht.1)]
        have h1 : t - x < Real.pi / (2 * |a|) := by linarith [ht.2]
        calc
          |a| * (t - x) < |a| * (Real.pi / (2 * |a|)) :=
            mul_lt_mul_of_pos_left h1 (abs_pos.mpr ha)
          _ = Real.pi / 2 := by
            field_simp [abs_ne_zero.mpr ha]
      have hsin_diff : Real.sin (a * (t - x)) ≠ 0 := by
        intro hsd0
        have habs_sin : Real.sin |a * (t - x)| = 0 := by
          rcases abs_cases (a * (t - x)) with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1, hsd0]
          · rw [h1, Real.sin_neg, hsd0, neg_zero]
        have hpos_sin := Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])
        linarith
      have hcos_t : Real.cos (a * t) = -Real.sin (a * x) * Real.sin (a * (t - x)) := by
        have hsplit : a * t = a * x + a * (t - x) := by ring
        rw [hsplit, Real.cos_add, hcos]
        ring
      rw [hcos_t]
      exact mul_ne_zero (neg_ne_zero.mpr hsin_ne) hsin_diff
    have hmem : x ∈ closure (Set.Ioo x (x + δ)) := by
      rw [closure_Ioo (by linarith)]
      exact ⟨le_rfl, by linarith⟩
    have hne : Filter.NeBot (nhdsWithin x (Set.Ioo x (x + δ))) :=
      (mem_closure_iff_nhdsWithin_neBot (s := Set.Ioo x (x + δ))).mp hmem
    have hle : nhdsWithin x (Set.Ioo x (x + δ)) ≤ nhds x := nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left hle) ?_
    refine Filter.Tendsto.congr' ?_ (hg.continuousAt.tendsto.mono_left hle)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hev t ht).symm

private lemma generalized_werner_nat {n : ℕ} (b : Fin (n + 1) → ℤ) :
    ∀ (r : ℕ), r ≤ n + 1 → ∀ (x : ℝ),
      let m : ℤ := (r : ℤ) - 1
      (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b i : ℝ) * x)) *
        (∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b i : ℝ) * x)) =
        ((-1 : ℝ) ^ ((m + 1) / 2) / (2 : ℝ) ^ n) *
          if Odd m then
            ∑ s : Fin n → Bool,
              Real.cos (((b 0 + signedSum b s : ℤ) : ℝ) * x) * (prefixSignProd m s : ℝ)
          else
            ∑ s : Fin n → Bool,
              Real.sin (((b 0 + signedSum b s : ℤ) : ℝ) * x) * (prefixSignProd m s : ℝ)
  | 0, _, x => by
    dsimp only
    have hm : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
    rw [hm]
    have hsin :
        (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ -1, Real.sin ((b i : ℝ) * x)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      omega
    have hcos :
        (∏ i : Fin (n + 1) with (-1 : ℤ) < (i.1 : ℤ), Real.cos ((b i : ℝ) * x)) =
          ∏ i : Fin (n + 1), Real.cos ((b i : ℝ) * x) := by
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (by linarith [Nat.cast_nonneg (α := ℤ) i.1])
    have hodd : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩
    simp only [hsin, one_mul, hcos, hodd, ↓reduceIte, prod_cos_eq_sum_cos_pos,
      neg_add_cancel, Int.zero_ediv, zpow_zero, one_div, prefixSignProd_neg_one,
      Int.cast_one, mul_one]
  | r + 1, hr, x => by
    dsimp only
    set m : ℤ := (r : ℤ) - 1
    have hm1_eq : ((r + 1 : ℕ) : ℤ) - 1 = m + 1 := by omega
    rw [hm1_eq]
    let i₀ : Fin (n + 1) := ⟨r, by omega⟩
    have hsin_split :
        ∀ t : ℝ,
          (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m + 1, Real.sin ((b i : ℝ) * t)) =
            Real.sin ((b i₀ : ℝ) * t) *
              (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b i : ℝ) * t)) := by
      intro t
      have hf :
          (Finset.univ.filter fun i : Fin (n + 1) ↦ (i.1 : ℤ) ≤ m + 1) =
            insert i₀ (Finset.univ.filter fun i : Fin (n + 1) ↦ (i.1 : ℤ) ≤ m) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          i₀, m]
        omega
      have hi₀_not : i₀ ∉ (Finset.univ.filter fun i : Fin (n + 1) ↦ (i.1 : ℤ) ≤ m) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, i₀, m]
        omega
      rw [hf, Finset.prod_insert hi₀_not]
    have hcos_split :
        ∀ t : ℝ,
          (∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b i : ℝ) * t)) =
            Real.cos ((b i₀ : ℝ) * t) *
              (∏ i : Fin (n + 1) with m + 1 < (i.1 : ℤ), Real.cos ((b i : ℝ) * t)) := by
      intro t
      have hf :
          (Finset.univ.filter fun i : Fin (n + 1) ↦ m < (i.1 : ℤ)) =
            insert i₀ (Finset.univ.filter fun i : Fin (n + 1) ↦ m + 1 < (i.1 : ℤ)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
          i₀, m]
        omega
      have hi₀_not : i₀ ∉ (Finset.univ.filter fun i : Fin (n + 1) ↦ m + 1 < (i.1 : ℤ)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, i₀, m]
        omega
      rw [hf, Finset.prod_insert hi₀_not]
    cases r with
    | zero =>
      have hm1_val : m + 1 = 0 := by simp [m]
      rw [hm1_val]
      have hsin0 :
          (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ 0, Real.sin ((b i : ℝ) * x)) =
            Real.sin ((b 0 : ℝ) * x) := by
        have hf : (Finset.univ.filter fun i : Fin (n + 1) ↦ (i.1 : ℤ) ≤ 0) = {0} := by
          ext i
          have := i.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.val_zero]
          omega
        rw [hf, Finset.prod_singleton]
      have hcos0 :
          (∏ i : Fin (n + 1) with (0 : ℤ) < (i.1 : ℤ), Real.cos ((b i : ℝ) * x)) =
            ∏ j : Fin n, Real.cos ((b j.succ : ℝ) * x) := by
        refine Finset.prod_bij
          (fun i hi ↦ ⟨i.1 - 1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have := i.isLt
            omega⟩) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          simp only [Fin.ext_iff] at h ⊢
          omega
        · intro j _
          refine ⟨j.succ, ?_, by ext; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Nat.cast_add,
            Nat.cast_one]
          linarith [Nat.cast_nonneg (α := ℤ) j.1]
        · intro i hi
          have := i.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          congr 4
          ext
          simp only [Fin.val_succ]
          omega
      rw [hsin0, hcos0]
      have htail :
          (∏ j : Fin n, Real.cos ((b j.succ : ℝ) * x)) =
            (1 / (2 : ℝ) ^ n) *
              ∑ s : Fin n → Bool, Real.cos (((signedSum b s : ℤ) : ℝ) * x) := by
        let btail : Fin (n + 1) → ℤ := Fin.cons 0 (fun j : Fin n ↦ b j.succ)
        have hbtail_prod :
            (∏ i : Fin (n + 1), Real.cos ((btail i : ℝ) * x)) =
              ∏ j : Fin n, Real.cos ((b j.succ : ℝ) * x) := by
          rw [Fin.prod_univ_succ]
          simp [btail]
        have hbtail_sum :
            (∑ s : Fin n → Bool, Real.cos (((-btail 0 + signedSum btail s : ℤ) : ℝ) * x)) =
              ∑ s : Fin n → Bool, Real.cos (((signedSum b s : ℤ) : ℝ) * x) := by
          apply Finset.sum_congr rfl
          intro s _
          have hs_eq : signedSum btail s = signedSum b s := by
            rw [signedSum_def, signedSum_def]
            apply Finset.sum_congr rfl
            intro j _
            simp [btail]
          simp [btail, hs_eq]
        rw [← hbtail_prod, prod_cos_eq_sum_cos btail x, hbtail_sum]
      rw [htail]
      have heven0 : ¬Odd (0 : ℤ) := by decide
      have hpow0 : ((-1 : ℝ) ^ (((0 : ℤ) + 1) / 2) / (2 : ℝ) ^ n) = ((2 : ℝ) ^ n)⁻¹ := by
        norm_num
      simp only [heven0, ↓reduceIte, hpow0, prefixSignProd_zero, Int.cast_one, mul_one, one_div]
      rw [← mul_assoc, mul_comm (Real.sin ((b 0 : ℝ) * x)) ((2 : ℝ) ^ n)⁻¹, mul_assoc,
        Finset.mul_sum]
      congr 1
      let negS : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun s i ↦ !s i
          invFun := fun s i ↦ !s i
          left_inv := fun s ↦ by funext i; simp
          right_inv := fun s ↦ by funext i; simp }
      have hneg_signedSum : ∀ s : Fin n → Bool, signedSum b (negS s) = -signedSum b s := by
        intro s
        simp only [negS, Equiv.coe_fn_mk, signedSum_def, signVal_not, neg_mul,
          Finset.sum_neg_distrib]
      apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      have hdouble_lhs :
          (2 : ℝ) * ∑ s : Fin n → Bool,
            Real.sin ((b 0 : ℝ) * x) * Real.cos (((signedSum b s : ℤ) : ℝ) * x) =
            ∑ s : Fin n → Bool,
              (Real.sin ((b 0 : ℝ) * x) * Real.cos (((signedSum b s : ℤ) : ℝ) * x) +
                Real.sin ((b 0 : ℝ) * x) * Real.cos (((signedSum b (negS s) : ℤ) : ℝ) * x)) := by
        rw [two_mul, Finset.sum_add_distrib]
        congr 1
        exact (Equiv.sum_comp negS _).symm
      have hdouble_rhs :
          (2 : ℝ) * ∑ s : Fin n → Bool, Real.sin (((b 0 + signedSum b s : ℤ) : ℝ) * x) =
            ∑ s : Fin n → Bool,
              (Real.sin (((b 0 + signedSum b s : ℤ) : ℝ) * x) +
                Real.sin (((b 0 + signedSum b (negS s) : ℤ) : ℝ) * x)) := by
        rw [two_mul, Finset.sum_add_distrib]
        congr 1
        exact (Equiv.sum_comp negS _).symm
      rw [hdouble_lhs, hdouble_rhs]
      apply Finset.sum_congr rfl
      intro s _
      set A : ℝ := ((b 0 : ℝ) * x)
      set B : ℝ := ((signedSum b s : ℤ) : ℝ) * x
      have hB_neg : (((signedSum b (negS s) : ℤ) : ℝ) * x) = -B := by
        rw [hneg_signedSum]; simp only [B]; push_cast; ring
      have hAB_plus : (((b 0 + signedSum b s : ℤ) : ℝ) * x) = A + B := by
        simp only [A, B]; push_cast; ring
      have hAB_minus : (((b 0 + signedSum b (negS s) : ℤ) : ℝ) * x) = A - B := by
        rw [hneg_signedSum]; simp only [A, B]; push_cast; ring
      rw [hB_neg, hAB_plus, hAB_minus, Real.cos_neg]
      have h1 := Real.two_mul_sin_mul_cos A B
      linarith
    | succ r' =>
      let k : Fin n := ⟨r', by omega⟩
      have hi₀_eq : i₀ = k.succ := by
        ext; simp [i₀, k]
      have hm_nonneg : 0 ≤ m := by simp [m]
      have hm_lt_n : m < n := by simp [m]; omega
      have hk_nat : m.toNat = r' := by simp [m]
      have hk_fin : (⟨m.toNat, by omega⟩ : Fin n) = k := by
        ext; simp [hk_nat, k]
      have hf_cont :
          Continuous fun t : ℝ ↦
            (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m + 1, Real.sin ((b i : ℝ) * t)) *
              (∏ i : Fin (n + 1) with m + 1 < (i.1 : ℤ), Real.cos ((b i : ℝ) * t)) := by
        fun_prop
      have hg_cont :
          Continuous fun t : ℝ ↦
            ((-1 : ℝ) ^ ((m + 1 + 1) / 2) / (2 : ℝ) ^ n) *
              if Odd (m + 1) then
                ∑ s : Fin n → Bool,
                  Real.cos (((b 0 + signedSum b s : ℤ) : ℝ) * t) *
                    (prefixSignProd (m + 1) s : ℝ)
              else
                ∑ s : Fin n → Bool,
                  Real.sin (((b 0 + signedSum b s : ℤ) : ℝ) * t) *
                    (prefixSignProd (m + 1) s : ℝ) := by
        split_ifs <;> fun_prop
      refine eq_of_cos_mul_eq hf_cont hg_cont (b i₀ : ℝ) (fun t ↦ ?_) x
      have ih_t :
          (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b i : ℝ) * t)) *
            (∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b i : ℝ) * t)) =
            ((-1 : ℝ) ^ ((m + 1) / 2) / (2 : ℝ) ^ n) *
              if Odd m then
                ∑ s : Fin n → Bool,
                  Real.cos (((b 0 + signedSum b s : ℤ) : ℝ) * t) * (prefixSignProd m s : ℝ)
              else
                ∑ s : Fin n → Bool,
                  Real.sin (((b 0 + signedSum b s : ℤ) : ℝ) * t) * (prefixSignProd m s : ℝ) := by
        simpa [m] using generalized_werner_nat b (r' + 1) (by omega) t
      by_cases hm_odd : Odd m
      · have hm1_even : ¬Odd (m + 1) := by
          obtain ⟨u, hu⟩ := hm_odd
          intro ⟨v, hv⟩
          omega
        have hfloor : (m + 1 + 1) / 2 = (m + 1) / 2 := by
          obtain ⟨u, hu⟩ := hm_odd
          omega
        simp only [hm1_even, ↓reduceIte, hfloor]
        simp only [hm_odd, ↓reduceIte] at ih_t
        have hstep_sum :
            Real.sin ((b i₀ : ℝ) * t) *
                (∑ s : Fin n → Bool,
                  Real.cos (((b 0 + signedSum b s : ℤ) : ℝ) * t) * (prefixSignProd m s : ℝ)) =
              Real.cos ((b i₀ : ℝ) * t) *
                (∑ s : Fin n → Bool,
                  Real.sin (((b 0 + signedSum b s : ℤ) : ℝ) * t) *
                    (prefixSignProd (m + 1) s : ℝ)) := by
          conv_lhs => rw [sum_bool_split_at k]
          conv_rhs => rw [sum_bool_split_at k]
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          by_cases hsk : s k = true
          · simp only [hsk, ↓reduceIte]
            set s' : Fin n → Bool := Function.update s k false
            have hP_s' : prefixSignProd m s' = prefixSignProd m s :=
              prefixSignProd_update_of_ge k (by simp [m, k]) s false
            have hP1_s : prefixSignProd (m + 1) s = prefixSignProd m s := by
              rw [prefixSignProd_step hm_nonneg hm_lt_n, hk_fin, hsk, signVal_true, one_mul]
            have hP1_s' : prefixSignProd (m + 1) s' = -prefixSignProd m s := by
              rw [prefixSignProd_step hm_nonneg hm_lt_n, hk_fin]
              simp only [s', Function.update_self, signVal_false, neg_one_mul, hP_s']
            have hsum_s' : signedSum b s' = signedSum b s - 2 * b k.succ :=
              signedSum_update_false_of_true b k hsk
            set y : ℝ := (b i₀ : ℝ) * t
            set θ : ℝ := (((b 0 + signedSum b s - b k.succ : ℤ) : ℝ) * t)
            have hθ_plus : (((b 0 + signedSum b s : ℤ) : ℝ) * t) = θ + y := by
              simp only [θ, y, hi₀_eq]; push_cast; ring
            have hθ_minus : (((b 0 + signedSum b s' : ℤ) : ℝ) * t) = θ - y := by
              rw [hsum_s']; simp only [θ, y, hi₀_eq]; push_cast; ring
            rw [hθ_plus, hθ_minus, hP_s', hP1_s, hP1_s']
            push_cast
            have h1 : Real.cos (θ + y) + Real.cos (θ - y) = 2 * Real.cos θ * Real.cos y := by
              linarith [Real.two_mul_cos_mul_cos θ y]
            have h2 : Real.sin (θ + y) - Real.sin (θ - y) = 2 * Real.sin y * Real.cos θ := by
              have hneg : Real.sin (y - θ) = -Real.sin (θ - y) := by
                rw [← Real.sin_neg, neg_sub]
              have hcomm : y + θ = θ + y := add_comm y θ
              have hraw := Real.two_mul_sin_mul_cos y θ
              rw [hneg, hcomm] at hraw
              linarith
            calc
              Real.sin y *
                  (Real.cos (θ + y) * (prefixSignProd m s : ℝ) +
                    Real.cos (θ - y) * (prefixSignProd m s : ℝ))
                = (Real.cos (θ + y) + Real.cos (θ - y)) * Real.sin y *
                    (prefixSignProd m s : ℝ) := by ring
              _ = (2 * Real.cos θ * Real.cos y) * Real.sin y * (prefixSignProd m s : ℝ) := by
                  rw [h1]
              _ = (2 * Real.sin y * Real.cos θ) * Real.cos y * (prefixSignProd m s : ℝ) := by
                  ring
              _ = (Real.sin (θ + y) - Real.sin (θ - y)) * Real.cos y *
                    (prefixSignProd m s : ℝ) := by
                  rw [h2]
              _ = Real.cos y *
                  (Real.sin (θ + y) * (prefixSignProd m s : ℝ) +
                    Real.sin (θ - y) * -(prefixSignProd m s : ℝ)) := by ring
          · simp [hsk]
        calc
          Real.cos ((b i₀ : ℝ) * t) *
              ((∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m + 1, Real.sin ((b i : ℝ) * t)) *
                (∏ i : Fin (n + 1) with m + 1 < (i.1 : ℤ), Real.cos ((b i : ℝ) * t)))
            = Real.sin ((b i₀ : ℝ) * t) *
                ((∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b i : ℝ) * t)) *
                  (∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b i : ℝ) * t))) := by
              rw [hsin_split t, hcos_split t]
              ring
          _ = ((-1 : ℝ) ^ ((m + 1) / 2) / (2 : ℝ) ^ n) *
                (Real.sin ((b i₀ : ℝ) * t) *
                  ∑ s : Fin n → Bool,
                    Real.cos (((b 0 + signedSum b s : ℤ) : ℝ) * t) * (prefixSignProd m s : ℝ)) := by
              rw [ih_t]
              ring
          _ = Real.cos ((b i₀ : ℝ) * t) *
                (((-1 : ℝ) ^ ((m + 1) / 2) / (2 : ℝ) ^ n) *
                  ∑ s : Fin n → Bool,
                    Real.sin (((b 0 + signedSum b s : ℤ) : ℝ) * t) *
                      (prefixSignProd (m + 1) s : ℝ)) := by
              rw [hstep_sum]
              ring
      · have hm_even : Even m := Int.not_odd_iff_even.mp hm_odd
        have hm1_odd : Odd (m + 1) := hm_even.add_one
        have hfloor : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by
          obtain ⟨u, hu⟩ := hm_even
          omega
        simp only [hm1_odd, ↓reduceIte, hfloor, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
        simp only [hm_odd, ↓reduceIte] at ih_t
        have hstep_sum :
            Real.sin ((b i₀ : ℝ) * t) *
                (∑ s : Fin n → Bool,
                  Real.sin (((b 0 + signedSum b s : ℤ) : ℝ) * t) * (prefixSignProd m s : ℝ)) =
              -Real.cos ((b i₀ : ℝ) * t) *
                (∑ s : Fin n → Bool,
                  Real.cos (((b 0 + signedSum b s : ℤ) : ℝ) * t) *
                    (prefixSignProd (m + 1) s : ℝ)) := by
          conv_lhs => rw [sum_bool_split_at k]
          conv_rhs => rw [sum_bool_split_at k]
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          by_cases hsk : s k = true
          · simp only [hsk, ↓reduceIte]
            set s' : Fin n → Bool := Function.update s k false
            have hP_s' : prefixSignProd m s' = prefixSignProd m s :=
              prefixSignProd_update_of_ge k (by simp [m, k]) s false
            have hP1_s : prefixSignProd (m + 1) s = prefixSignProd m s := by
              rw [prefixSignProd_step hm_nonneg hm_lt_n, hk_fin, hsk, signVal_true, one_mul]
            have hP1_s' : prefixSignProd (m + 1) s' = -prefixSignProd m s := by
              rw [prefixSignProd_step hm_nonneg hm_lt_n, hk_fin]
              simp only [s', Function.update_self, signVal_false, neg_one_mul, hP_s']
            have hsum_s' : signedSum b s' = signedSum b s - 2 * b k.succ :=
              signedSum_update_false_of_true b k hsk
            set y : ℝ := (b i₀ : ℝ) * t
            set θ : ℝ := (((b 0 + signedSum b s - b k.succ : ℤ) : ℝ) * t)
            have hθ_plus : (((b 0 + signedSum b s : ℤ) : ℝ) * t) = θ + y := by
              simp only [θ, y, hi₀_eq]; push_cast; ring
            have hθ_minus : (((b 0 + signedSum b s' : ℤ) : ℝ) * t) = θ - y := by
              rw [hsum_s']; simp only [θ, y, hi₀_eq]; push_cast; ring
            rw [hθ_plus, hθ_minus, hP_s', hP1_s, hP1_s']
            push_cast
            have h1 : Real.sin (θ + y) + Real.sin (θ - y) = 2 * Real.sin θ * Real.cos y := by
              linarith [Real.two_mul_sin_mul_cos θ y]
            have h2 : Real.cos (θ - y) - Real.cos (θ + y) = 2 * Real.sin θ * Real.sin y := by
              linarith [Real.two_mul_sin_mul_sin θ y]
            calc
              Real.sin y *
                  (Real.sin (θ + y) * (prefixSignProd m s : ℝ) +
                    Real.sin (θ - y) * (prefixSignProd m s : ℝ))
                = (Real.sin (θ + y) + Real.sin (θ - y)) * Real.sin y *
                    (prefixSignProd m s : ℝ) := by ring
              _ = (2 * Real.sin θ * Real.cos y) * Real.sin y * (prefixSignProd m s : ℝ) := by
                  rw [h1]
              _ = (2 * Real.sin θ * Real.sin y) * Real.cos y * (prefixSignProd m s : ℝ) := by
                  ring
              _ = (Real.cos (θ - y) - Real.cos (θ + y)) * Real.cos y *
                    (prefixSignProd m s : ℝ) := by
                  rw [h2]
              _ = -Real.cos y *
                  (Real.cos (θ + y) * (prefixSignProd m s : ℝ) +
                    Real.cos (θ - y) * -(prefixSignProd m s : ℝ)) := by ring
          · simp [hsk]
        calc
          Real.cos ((b i₀ : ℝ) * t) *
              ((∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m + 1, Real.sin ((b i : ℝ) * t)) *
                (∏ i : Fin (n + 1) with m + 1 < (i.1 : ℤ), Real.cos ((b i : ℝ) * t)))
            = Real.sin ((b i₀ : ℝ) * t) *
                ((∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b i : ℝ) * t)) *
                  (∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b i : ℝ) * t))) := by
              rw [hsin_split t, hcos_split t]
              ring
          _ = ((-1 : ℝ) ^ ((m + 1) / 2) / (2 : ℝ) ^ n) *
                (Real.sin ((b i₀ : ℝ) * t) *
                  ∑ s : Fin n → Bool,
                    Real.sin (((b 0 + signedSum b s : ℤ) : ℝ) * t) * (prefixSignProd m s : ℝ)) := by
              rw [ih_t]
              ring
          _ = Real.cos ((b i₀ : ℝ) * t) *
                (((-1 : ℝ) ^ ((m + 1) / 2) * -1 / (2 : ℝ) ^ n) *
                  ∑ s : Fin n → Bool,
                    Real.cos (((b 0 + signedSum b s : ℤ) : ℝ) * t) *
                      (prefixSignProd (m + 1) s : ℝ)) := by
              rw [hstep_sum]
              ring

/-- **Lemma 4 — Generalized Werner's formula** (`main.tex`, lines 118–139): For every sequence
$X_n = \{b_i\}_{i=0}^n$, integer $-1 \le m \le n$, and real number $x$,
$$\prod_{i=0}^m \sin(b_i x) \prod_{i=m+1}^n \cos(b_i x) =
\frac{(-1)^{\lfloor \frac{m+1}{2} \rfloor}}{2^n}
\begin{cases}
\sum_{s \in \{1,-1\}^n} \cos((b_0 + e_1 b_1 + \dots + e_n b_n)x) \prod_{j=1}^m e_j & m\text{ odd},\\
\sum_{s \in \{1,-1\}^n} \sin((b_0 + e_1 b_1 + \dots + e_n b_n)x) \prod_{j=1}^m e_j & m\text{ even}.
\end{cases}$$ -/
lemma generalized_werner_formula {n : ℕ} (b : Fin (n + 1) → ℤ) {m : ℤ}
    (hm1 : -1 ≤ m) (hmn : m ≤ n) (x : ℝ) :
    (∏ i : Fin (n + 1) with (i.1 : ℤ) ≤ m, Real.sin ((b i : ℝ) * x)) *
      (∏ i : Fin (n + 1) with m < (i.1 : ℤ), Real.cos ((b i : ℝ) * x)) =
      ((-1 : ℝ) ^ ((m + 1) / 2) / (2 : ℝ) ^ n) *
        if Odd m then
          ∑ s : Fin n → Bool,
            Real.cos (((b 0 + signedSum b s : ℤ) : ℝ) * x) * (prefixSignProd m s : ℝ)
        else
          ∑ s : Fin n → Bool,
            Real.sin (((b 0 + signedSum b s : ℤ) : ℝ) * x) * (prefixSignProd m s : ℝ) := by
  have h := generalized_werner_nat b (m + 1).toNat (by omega) x
  dsimp only at h
  have hm_eq : (((m + 1).toNat : ℤ) - 1) = m := by omega
  rwa [hm_eq] at h

end Papers.arxiv_2311_03398
end
