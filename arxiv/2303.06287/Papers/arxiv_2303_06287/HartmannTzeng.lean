module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Fang, Fang-Wei Fu, Bin Chen, Shu-Tao
   Xia, "Singleton-Optimal LRCs and Perfect LRCs via Cyclic and Constacyclic Codes",
   arXiv:2303.06287 (v1), https://arxiv.org/abs/2303.06287. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.06287/README.md.
-/

public import Papers.arxiv_2303_06287.Defs

/-!
# BCH and Hartmann–Tzeng Bounds for Constacyclic Codes (`arXiv:2303.06287v1`, Section 2)

This module formalizes the BCH bound and the Hartmann–Tzeng bound for constacyclic codes from
Section 2 of Weijun Fang, Fang-Wei Fu, Bin Chen, and Shu-Tao Xia, *Singleton-Optimal LRCs and
Perfect LRCs via Cyclic and Constacyclic Codes* (`arXiv:2303.06287v1`), under standard Lean axioms.
Both bounds are established in full integer-exponent generality (`u, b, b₁, b₂ : ℤ`) via elementary
annihilator polynomials `f₁(x)` and `f₂(x)`, together with natural-exponent specializations.

## Main declarations

* `Papers.arxiv_2303_06287.hartmannTzeng_le_hammingNorm_constacyclic`,
  `Papers.arxiv_2303_06287.hartmannTzeng_bound_constacyclic`,
  `Papers.arxiv_2303_06287.hartmannTzeng_le_hammingNorm_constacyclic_nat`,
  `Papers.arxiv_2303_06287.hartmannTzeng_bound_constacyclic_nat`
* `Papers.arxiv_2303_06287.bch_le_hammingNorm_constacyclic`,
  `Papers.arxiv_2303_06287.bch_bound_constacyclic`,
  `Papers.arxiv_2303_06287.bch_bound_constacyclic_nat`

## Source correspondence

* Section 2, Lemma 3 (`\label{BCH}`, lines 166–168): `bch_le_hammingNorm_constacyclic`,
  `bch_bound_constacyclic`, and `bch_bound_constacyclic_nat`.
* Section 2, Lemma 4 (`\label{HT}`, lines 171–199): `hartmannTzeng_le_hammingNorm_constacyclic`,
  `hartmannTzeng_bound_constacyclic`, `hartmannTzeng_le_hammingNorm_constacyclic_nat`, and
  `hartmannTzeng_bound_constacyclic_nat`.
-/

public section

namespace Papers.arxiv_2303_06287

open Finset Polynomial TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

section BCHAndHartmannTzeng

private lemma exists_union_card_le {α : Type*} [DecidableEq α] (S : Finset α) {m₁ m₂ : ℕ}
    (hcard : S.card ≤ m₁ + m₂) :
    ∃ J₁ J₂ : Finset α, J₁ ⊆ S ∧ J₂ ⊆ S ∧ S ⊆ J₁ ∪ J₂ ∧ J₁.card ≤ m₁ ∧ J₂.card ≤ m₂ := by
  induction S using Finset.induction generalizing m₁ m₂ with
  | empty =>
    exact ⟨∅, ∅, Subset.rfl, Subset.rfl, Subset.rfl, Nat.zero_le m₁, Nat.zero_le m₂⟩
  | @insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx] at hcard
    rcases m₁ with _ | m₁
    · rcases m₂ with _ | m₂
      · omega
      · obtain ⟨J₁, J₂, hJ₁, hJ₂, hcov, hc₁, hc₂⟩ := ih (m₁ := 0) (m₂ := m₂) (by omega)
        refine ⟨J₁, insert x J₂, hJ₁.trans (Finset.subset_insert x s),
          Finset.insert_subset_insert x hJ₂, ?_, hc₁, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hys
          · exact Finset.mem_union.mpr (.inr (Finset.mem_insert_self y J₂))
          · rcases Finset.mem_union.mp (hcov hys) with hy₁ | hy₂
            · exact Finset.mem_union.mpr (.inl hy₁)
            · exact Finset.mem_union.mpr (.inr (Finset.mem_insert_of_mem hy₂))
        · exact (Finset.card_insert_le x J₂).trans (Nat.add_le_add_right hc₂ 1)
    · obtain ⟨J₁, J₂, hJ₁, hJ₂, hcov, hc₁, hc₂⟩ := ih (m₁ := m₁) (m₂ := m₂) (by omega)
      refine ⟨insert x J₁, J₂, Finset.insert_subset_insert x hJ₁,
        hJ₂.trans (Finset.subset_insert x s), ?_,
        (Finset.card_insert_le x J₁).trans (Nat.add_le_add_right hc₁ 1), hc₂⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hys
      · exact Finset.mem_union.mpr (.inl (Finset.mem_insert_self y J₁))
      · rcases Finset.mem_union.mp (hcov hys) with hy₁ | hy₂
        · exact Finset.mem_union.mpr (.inl (Finset.mem_insert_of_mem hy₁))
        · exact Finset.mem_union.mpr (.inr hy₂)

private lemma eval_eq_sum_range_of_natDegree_le {K : Type*} [CommRing K] {f : K[X]} {m : ℕ}
    (hdeg : f.natDegree ≤ m) (z : K) :
    f.eval z = ∑ i ∈ Finset.range (m + 1), f.coeff i * z ^ i := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]

private lemma aeval_codewordToPoly_eq_sum_wordSupport {F K : Type*} [Field F] [Field K]
    [Algebra F K] [DecidableEq F] {n : ℕ} (c : Fin n → F) (z : K) :
    aeval z (codewordToPoly c) =
      ∑ k ∈ wordSupport c, algebraMap F K (c k) * z ^ (k : ℕ) := by
  rw [aeval_def, eval₂_eq_sum_range' (algebraMap F K)
    (lt_of_le_of_lt (natDegree_le_of_degree_le
      (le_of_lt (degree_codewordToPoly_lt c))) (Nat.lt_succ_self n))]
  have h1 : ∑ i ∈ Finset.range n, algebraMap F K ((codewordToPoly c).coeff i) * z ^ i =
      ∑ k : Fin n, algebraMap F K (c k) * z ^ (k : ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_codewordToPoly]
  have h0 : algebraMap F K ((codewordToPoly c).coeff n) * z ^ n = 0 := by
    rw [coeff_codewordToPoly_of_ge c le_rfl, map_zero, zero_mul]
  rw [Finset.sum_range_succ, h0, add_zero, h1]
  refine (Finset.sum_subset (Finset.subset_univ (wordSupport c)) ?_).symm
  intro k _ hk
  have hck : c k = 0 := by
    by_contra hne
    exact hk (mem_wordSupport.mpr hne)
  rw [hck, map_zero, zero_mul]

private lemma pow_mul_ne_of_coprime {K : Type*} [Field K] {n : ℕ} {α : K}
    (hα : IsPrimitiveRoot α n) {b : ℕ} (hb : Nat.Coprime b n) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    α ^ ((k₁ : ℕ) * b) ≠ α ^ ((k₂ : ℕ) * b) := by
  intro hEq
  wlog hlt : (k₁ : ℕ) < (k₂ : ℕ) generalizing k₁ k₂
  · have hlt' : (k₂ : ℕ) < (k₁ : ℕ) :=
      lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h ↦ hne (Fin.ext h.symm))
    exact this hne.symm hEq.symm hlt'
  have hpow : α ^ (((k₂ : ℕ) - (k₁ : ℕ)) * b) = 1 := by
    have h1 : α ^ ((k₂ : ℕ) * b) = α ^ (((k₂ : ℕ) - (k₁ : ℕ)) * b) * α ^ ((k₁ : ℕ) * b) := by
      rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel hlt.le]
    have hα0 : α ^ ((k₁ : ℕ) * b) ≠ 0 := pow_ne_zero _ (hα.ne_zero (Ne.symm (by omega)))
    exact mul_right_cancel₀ hα0 (h1.symm.trans (hEq.symm.trans (one_mul _).symm))
  have hdvd : n ∣ ((k₂ : ℕ) - (k₁ : ℕ)) * b := hα.dvd_of_pow_eq_one _ hpow
  have hdvd' : n ∣ (k₂ : ℕ) - (k₁ : ℕ) := hb.symm.dvd_of_dvd_mul_right hdvd
  have hpos : 0 < (k₂ : ℕ) - (k₁ : ℕ) := Nat.sub_pos_of_lt hlt
  have hle : n ≤ (k₂ : ℕ) - (k₁ : ℕ) := Nat.le_of_dvd hpos hdvd'
  have hk₂ : (k₂ : ℕ) < n := k₂.2
  omega

/-- Natural-exponent codeword-weight form of the Hartmann–Tzeng bound for constacyclic codes:
if `θ ≠ 0`, `α` is a primitive `n`-th root of unity, `gcd(b₁, n) = gcd(b₂, n) = 1`, `2 ≤ δ`, and
`g(θ α^(u + i₁ b₁ + i₂ b₂)) = 0` for all `i₁ < δ - 1` and `i₂ < γ + 1`, then every nonzero
codeword `c ∈ cyclicCodeOfGenPoly n g` has Hamming weight at least `δ + γ`. -/
theorem hartmannTzeng_le_hammingNorm_constacyclic_nat {F K : Type*} [Field F] [Field K]
    [Algebra F K] [DecidableEq F] {n : ℕ} [NeZero n] {g : F[X]} {θ α : K} (hθ : θ ≠ 0)
    (hα : IsPrimitiveRoot α n) (u b₁ b₂ : ℕ) (hb₁ : Nat.Coprime b₁ n) (hb₂ : Nat.Coprime b₂ n)
    {δ γ : ℕ} (hδ : 2 ≤ δ)
    (hroots : ∀ i₁ < δ - 1, ∀ i₂ < γ + 1, aeval (θ * α ^ (u + i₁ * b₁ + i₂ * b₂)) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGenPoly n g) (hc_ne : c ≠ 0) :
    δ + γ ≤ hammingNorm c := by
  classical
  rw [← card_wordSupport]
  by_contra! hlt
  have hsupp_ne : (wordSupport c).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hc_ne
    ext i
    by_contra hi
    have hmem : i ∈ wordSupport c := mem_wordSupport.mpr hi
    rw [hemp] at hmem
    exact Finset.notMem_empty i hmem
  obtain ⟨k₀, hk₀⟩ := hsupp_ne
  let S' : Finset (Fin n) := (wordSupport c).erase k₀
  have hS'_card : S'.card ≤ (δ - 2) + γ := by
    have h1 : S'.card + 1 = (wordSupport c).card := Finset.card_erase_add_one hk₀
    omega
  obtain ⟨J₁, J₂, hJ₁_sub, hJ₂_sub, hcov, hJ₁_card, hJ₂_card⟩ :=
    exists_union_card_le S' hS'_card
  let f₁ : K[X] := ∏ k ∈ J₁, (X - C (α ^ ((k : ℕ) * b₁)))
  let f₂ : K[X] := ∏ k ∈ J₂, (X - C (α ^ ((k : ℕ) * b₂)))
  have hf₁_deg : f₁.natDegree ≤ δ - 2 := by
    dsimp only [f₁]
    rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C _]
    have h1 : (∑ k ∈ J₁, (X - C (α ^ ((k : ℕ) * b₁))).natDegree) = J₁.card := by
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    rwa [h1]
  have hf₂_deg : f₂.natDegree ≤ γ := by
    dsimp only [f₂]
    rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C _]
    have h1 : (∑ k ∈ J₂, (X - C (α ^ ((k : ℕ) * b₂))).natDegree) = J₂.card := by
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    rwa [h1]
  have hk₀_not_J₁ : k₀ ∉ J₁ := fun h ↦ (Finset.notMem_erase k₀ _) (hJ₁_sub h)
  have hk₀_not_J₂ : k₀ ∉ J₂ := fun h ↦ (Finset.notMem_erase k₀ _) (hJ₂_sub h)
  have hf₁_k₀ : f₁.eval (α ^ ((k₀ : ℕ) * b₁)) ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro k hk
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact pow_mul_ne_of_coprime hα hb₁ (fun hEq ↦ hk₀_not_J₁ (hEq ▸ hk))
  have hf₂_k₀ : f₂.eval (α ^ ((k₀ : ℕ) * b₂)) ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro k hk
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact pow_mul_ne_of_coprime hα hb₂ (fun hEq ↦ hk₀_not_J₂ (hEq ▸ hk))
  have hf₁_vanish : ∀ k ∈ J₁, f₁.eval (α ^ ((k : ℕ) * b₁)) = 0 := fun k hk ↦ by
    rw [eval_prod]
    exact Finset.prod_eq_zero hk (by simp)
  have hf₂_vanish : ∀ k ∈ J₂, f₂.eval (α ^ ((k : ℕ) * b₂)) = 0 := fun k hk ↦ by
    rw [eval_prod]
    exact Finset.prod_eq_zero hk (by simp)
  have hc_eval_zero : ∀ i₁ < δ - 1, ∀ i₂ < γ + 1,
      aeval (θ * α ^ (u + i₁ * b₁ + i₂ * b₂)) (codewordToPoly c) = 0 := by
    intro i₁ hi₁ i₂ hi₂
    obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hc
    rw [hq, map_mul, hroots i₁ hi₁ i₂ hi₂, zero_mul]
  have hsum_zero :
      ∑ i₁ ∈ Finset.range (δ - 1), ∑ i₂ ∈ Finset.range (γ + 1),
        f₁.coeff i₁ * f₂.coeff i₂ *
          aeval (θ * α ^ (u + i₁ * b₁ + i₂ * b₂)) (codewordToPoly c) = 0 := by
    refine Finset.sum_eq_zero fun i₁ hi₁ ↦ Finset.sum_eq_zero fun i₂ hi₂ ↦ ?_
    rw [hc_eval_zero i₁ (Finset.mem_range.mp hi₁) i₂ (Finset.mem_range.mp hi₂), mul_zero]
  have hδ_eq : δ - 2 + 1 = δ - 1 := by omega
  have hsum_eval :
      ∑ i₁ ∈ Finset.range (δ - 1), ∑ i₂ ∈ Finset.range (γ + 1),
        f₁.coeff i₁ * f₂.coeff i₂ *
          aeval (θ * α ^ (u + i₁ * b₁ + i₂ * b₂)) (codewordToPoly c) =
      ∑ k ∈ wordSupport c,
        algebraMap F K (c k) * (θ * α ^ u) ^ (k : ℕ) *
          f₁.eval (α ^ ((k : ℕ) * b₁)) * f₂.eval (α ^ ((k : ℕ) * b₂)) := by
    simp_rw [aeval_codewordToPoly_eq_sum_wordSupport, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext i₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eval_eq_sum_range_of_natDegree_le hf₁_deg, hδ_eq,
      eval_eq_sum_range_of_natDegree_le hf₂_deg]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
    have hpow : (θ * α ^ (u + i₁ * b₁ + i₂ * b₂)) ^ (k : ℕ) =
        (θ * α ^ u) ^ (k : ℕ) * (α ^ ((k : ℕ) * b₁)) ^ i₁ * (α ^ ((k : ℕ) * b₂)) ^ i₂ := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      have hexp : (u + i₁ * b₁ + i₂ * b₂) * (k : ℕ) =
          u * (k : ℕ) + (k : ℕ) * b₁ * i₁ + (k : ℕ) * b₂ * i₂ := by ring
      rw [hexp, pow_add, pow_add]
      ring
    rw [hpow]
    ring
  rw [hsum_eval] at hsum_zero
  rw [Finset.sum_eq_single k₀] at hsum_zero
  · have hck₀ : algebraMap F K (c k₀) ≠ 0 :=
      (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr (mem_wordSupport.mp hk₀)
    have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
    have hθu : (θ * α ^ u) ^ (k₀ : ℕ) ≠ 0 := pow_ne_zero _ (mul_ne_zero hθ (pow_ne_zero _ hα0))
    exact absurd hsum_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hck₀ hθu) hf₁_k₀) hf₂_k₀)
  · intro k hk hne
    have hk_S' : k ∈ S' := Finset.mem_erase.mpr ⟨hne, hk⟩
    rcases Finset.mem_union.mp (hcov hk_S') with hk₁ | hk₂
    · rw [hf₁_vanish k hk₁, mul_zero, zero_mul]
    · rw [hf₂_vanish k hk₂, mul_zero]
  · intro hk₀_not
    exact absurd hk₀ hk₀_not

private lemma natMod_coe_eq_emod (m : ℤ) {n : ℕ} [NeZero n] :
    (Int.natMod m (n : ℤ) : ℤ) = m % (n : ℤ) := by
  have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact Int.toNat_of_nonneg (Int.emod_nonneg m hn0)

private lemma natCoprime_natMod_of_intGcd_eq_one {b : ℤ} {n : ℕ} [NeZero n]
    (hb : Int.gcd b (n : ℤ) = 1) :
    Nat.Coprime (Int.natMod b (n : ℤ)) n := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.dvd_antisymm ?_ (one_dvd _)
  have hd_b' : (Nat.gcd (Int.natMod b (n : ℤ)) n : ℤ) ∣ (Int.natMod b (n : ℤ) : ℤ) :=
    Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd_n : (Nat.gcd (Int.natMod b (n : ℤ)) n : ℤ) ∣ (n : ℤ) :=
    Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
  rw [natMod_coe_eq_emod] at hd_b'
  have hd_b : (Nat.gcd (Int.natMod b (n : ℤ)) n : ℤ) ∣ b := by
    have hdiv := Int.emod_add_mul_ediv b (n : ℤ)
    have hsum : (Nat.gcd (Int.natMod b (n : ℤ)) n : ℤ) ∣ b % (n : ℤ) + (n : ℤ) * (b / (n : ℤ)) :=
      dvd_add hd_b' (dvd_mul_of_dvd_left hd_n _)
    rwa [hdiv] at hsum
  have hd_gcd : Nat.gcd (Int.natMod b (n : ℤ)) n ∣ Int.gcd b (n : ℤ) :=
    Int.dvd_gcd hd_b hd_n
  rwa [hb] at hd_gcd

private lemma zpow_eq_pow_of_sub_dvd {K : Type*} [Field K] {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {z : ℤ} {m : ℕ} (hdvd : (n : ℤ) ∣ z - (m : ℤ)) :
    α ^ z = α ^ m := by
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  obtain ⟨k, hk⟩ := hdvd
  have hz : z = (m : ℤ) + (n : ℤ) * k := eq_add_of_sub_eq' hk
  rw [hz, zpow_add₀ hα0, zpow_natCast, zpow_mul, zpow_natCast, hα.pow_eq_one, one_zpow, mul_one]

/-- Codeword-weight form of the Hartmann–Tzeng bound for constacyclic codes with integer shift `u`
and strides `b₁, b₂ : ℤ` satisfying `Int.gcd b₁ n = 1` and `Int.gcd b₂ n = 1`. -/
theorem hartmannTzeng_le_hammingNorm_constacyclic {F K : Type*} [Field F] [Field K] [Algebra F K]
    [DecidableEq F] {n : ℕ} [NeZero n] {g : F[X]} {θ α : K} (hθ : θ ≠ 0)
    (hα : IsPrimitiveRoot α n) (u b₁ b₂ : ℤ) (hb₁ : Int.gcd b₁ (n : ℤ) = 1)
    (hb₂ : Int.gcd b₂ (n : ℤ) = 1) {δ γ : ℕ} (hδ : 2 ≤ δ)
    (hroots : ∀ i₁ < δ - 1, ∀ i₂ < γ + 1,
      aeval (θ * α ^ (u + (i₁ : ℤ) * b₁ + (i₂ : ℤ) * b₂)) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGenPoly n g) (hc_ne : c ≠ 0) :
    δ + γ ≤ hammingNorm c := by
  let u' : ℕ := Int.natMod u (n : ℤ)
  let b₁' : ℕ := Int.natMod b₁ (n : ℤ)
  let b₂' : ℕ := Int.natMod b₂ (n : ℤ)
  refine hartmannTzeng_le_hammingNorm_constacyclic_nat hθ hα u' b₁' b₂'
    (natCoprime_natMod_of_intGcd_eq_one hb₁) (natCoprime_natMod_of_intGcd_eq_one hb₂) hδ
    (fun i₁ hi₁ i₂ hi₂ ↦ ?_) hc hc_ne
  have hu_eq : u - (u' : ℤ) = (n : ℤ) * (u / (n : ℤ)) := by
    have h := Int.emod_add_mul_ediv u (n : ℤ)
    have hm : (u' : ℤ) = u % (n : ℤ) := natMod_coe_eq_emod u
    linarith
  have hb₁_eq : b₁ - (b₁' : ℤ) = (n : ℤ) * (b₁ / (n : ℤ)) := by
    have h := Int.emod_add_mul_ediv b₁ (n : ℤ)
    have hm : (b₁' : ℤ) = b₁ % (n : ℤ) := natMod_coe_eq_emod b₁
    linarith
  have hb₂_eq : b₂ - (b₂' : ℤ) = (n : ℤ) * (b₂ / (n : ℤ)) := by
    have h := Int.emod_add_mul_ediv b₂ (n : ℤ)
    have hm : (b₂' : ℤ) = b₂ % (n : ℤ) := natMod_coe_eq_emod b₂
    linarith
  have hdvd : (n : ℤ) ∣
      (u + (i₁ : ℤ) * b₁ + (i₂ : ℤ) * b₂) - ((u' + i₁ * b₁' + i₂ * b₂' : ℕ) : ℤ) := by
    refine ⟨u / (n : ℤ) + (i₁ : ℤ) * (b₁ / (n : ℤ)) + (i₂ : ℤ) * (b₂ / (n : ℤ)), ?_⟩
    push_cast
    linear_combination hu_eq + (i₁ : ℤ) * hb₁_eq + (i₂ : ℤ) * hb₂_eq
  rw [← zpow_eq_pow_of_sub_dvd hα hdvd]
  exact hroots i₁ hi₁ i₂ hi₂

/-- Minimum-distance Hartmann–Tzeng bound for a nonzero constacyclic code `cyclicCodeOfGenPoly n g`
with integer parameters `u, b₁, b₂ : ℤ` satisfying `Int.gcd b₁ n = 1` and `Int.gcd b₂ n = 1`. -/
theorem hartmannTzeng_bound_constacyclic {F K : Type*} [Field F] [Field K] [Algebra F K]
    [DecidableEq F] {n : ℕ} [NeZero n] {g : F[X]} {θ α : K} (hθ : θ ≠ 0)
    (hα : IsPrimitiveRoot α n) (u b₁ b₂ : ℤ) (hb₁ : Int.gcd b₁ (n : ℤ) = 1)
    (hb₂ : Int.gcd b₂ (n : ℤ) = 1) {δ γ : ℕ} (hδ : 2 ≤ δ)
    (hroots : ∀ i₁ < δ - 1, ∀ i₂ < γ + 1,
      aeval (θ * α ^ (u + (i₁ : ℤ) * b₁ + (i₂ : ℤ) * b₂)) g = 0)
    (hne : cyclicCodeOfGenPoly n g ≠ ⊥) :
    δ + γ ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnt : (cyclicCodeOfGenPoly n g : Set (Fin n → F)).Nontrivial :=
    ⟨0, Submodule.zero_mem _, c, hc_mem, hc_ne.symm⟩
  obtain ⟨x, hx_mem, y, hy_mem, hxy, hdist⟩ :=
    (cyclicCodeOfGenPoly n g : Set (Fin n → F)).exists_hammingDist_eq_hammingMinDist hnt
  rw [← hdist, hammingDist_eq_hammingNorm_sub]
  exact hartmannTzeng_le_hammingNorm_constacyclic hθ hα u b₁ b₂ hb₁ hb₂ hδ hroots
    (Submodule.sub_mem _ hx_mem hy_mem) (sub_ne_zero.mpr hxy)

/-- Natural-exponent minimum-distance Hartmann–Tzeng bound for a nonzero constacyclic code. -/
theorem hartmannTzeng_bound_constacyclic_nat {F K : Type*} [Field F] [Field K] [Algebra F K]
    [DecidableEq F] {n : ℕ} [NeZero n] {g : F[X]} {θ α : K} (hθ : θ ≠ 0)
    (hα : IsPrimitiveRoot α n) (u b₁ b₂ : ℕ) (hb₁ : Nat.Coprime b₁ n) (hb₂ : Nat.Coprime b₂ n)
    {δ γ : ℕ} (hδ : 2 ≤ δ)
    (hroots : ∀ i₁ < δ - 1, ∀ i₂ < γ + 1, aeval (θ * α ^ (u + i₁ * b₁ + i₂ * b₂)) g = 0)
    (hne : cyclicCodeOfGenPoly n g ≠ ⊥) :
    δ + γ ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  refine hartmannTzeng_bound_constacyclic hθ hα u b₁ b₂
    (by simpa [Int.gcd_natCast_natCast] using hb₁.gcd_eq_one)
    (by simpa [Int.gcd_natCast_natCast] using hb₂.gcd_eq_one) hδ
    (fun i₁ hi₁ i₂ hi₂ ↦ ?_) hne
  have hexp : (u : ℤ) + (i₁ : ℤ) * (b₁ : ℤ) + (i₂ : ℤ) * (b₂ : ℤ) =
      ((u + i₁ * b₁ + i₂ * b₂ : ℕ) : ℤ) := by push_cast; ring
  rw [hexp, zpow_natCast]
  exact hroots i₁ hi₁ i₂ hi₂

/-- Codeword-weight BCH bound for constacyclic codes with integer shift `u : ℤ` and stride `b : ℤ`
coprime to `n`, obtained as the `γ = 0, b₂ = 1` specialization of the Hartmann–Tzeng bound. -/
theorem bch_le_hammingNorm_constacyclic {F K : Type*} [Field F] [Field K] [Algebra F K]
    [DecidableEq F] {n : ℕ} [NeZero n] {g : F[X]} {θ α : K} (hθ : θ ≠ 0)
    (hα : IsPrimitiveRoot α n) (u b : ℤ) (hb : Int.gcd b (n : ℤ) = 1) {δ : ℕ} (hδ : 2 ≤ δ)
    (hroots : ∀ i < δ - 1, aeval (θ * α ^ (u + (i : ℤ) * b)) g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGenPoly n g) (hc_ne : c ≠ 0) :
    δ ≤ hammingNorm c := by
  simpa only [add_zero] using
    hartmannTzeng_le_hammingNorm_constacyclic hθ hα u b 1 hb (Int.gcd_one_left (n : ℤ)) hδ
      (γ := 0) (fun i₁ hi₁ i₂ hi₂ ↦ by
        obtain rfl : i₂ = 0 := by omega
        simpa using hroots i₁ hi₁)
      hc hc_ne

/-- Minimum-distance BCH bound for a nonzero constacyclic code with integer shift `u : ℤ` and
stride `b : ℤ` coprime to `n`. -/
theorem bch_bound_constacyclic {F K : Type*} [Field F] [Field K] [Algebra F K]
    [DecidableEq F] {n : ℕ} [NeZero n] {g : F[X]} {θ α : K} (hθ : θ ≠ 0)
    (hα : IsPrimitiveRoot α n) (u b : ℤ) (hb : Int.gcd b (n : ℤ) = 1) {δ : ℕ} (hδ : 2 ≤ δ)
    (hroots : ∀ i < δ - 1, aeval (θ * α ^ (u + (i : ℤ) * b)) g = 0)
    (hne : cyclicCodeOfGenPoly n g ≠ ⊥) :
    δ ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  simpa only [add_zero] using
    hartmannTzeng_bound_constacyclic hθ hα u b 1 hb (Int.gcd_one_left (n : ℤ)) hδ
      (γ := 0) (fun i₁ hi₁ i₂ hi₂ ↦ by
        obtain rfl : i₂ = 0 := by omega
        simpa using hroots i₁ hi₁)
      hne

/-- Natural-exponent minimum-distance BCH bound for a nonzero constacyclic code. -/
theorem bch_bound_constacyclic_nat {F K : Type*} [Field F] [Field K] [Algebra F K]
    [DecidableEq F] {n : ℕ} [NeZero n] {g : F[X]} {θ α : K} (hθ : θ ≠ 0)
    (hα : IsPrimitiveRoot α n) (u b : ℕ) (hb : Nat.Coprime b n) {δ : ℕ} (hδ : 2 ≤ δ)
    (hroots : ∀ i < δ - 1, aeval (θ * α ^ (u + i * b)) g = 0)
    (hne : cyclicCodeOfGenPoly n g ≠ ⊥) :
    δ ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  simpa only [add_zero] using
    hartmannTzeng_bound_constacyclic_nat hθ hα u b 1 hb (Nat.coprime_one_left n) hδ
      (γ := 0) (fun i₁ hi₁ i₂ hi₂ ↦ by
        obtain rfl : i₂ = 0 := by omega
        simp [hroots i₁ hi₁])
      hne

end BCHAndHartmannTzeng

end Papers.arxiv_2303_06287
