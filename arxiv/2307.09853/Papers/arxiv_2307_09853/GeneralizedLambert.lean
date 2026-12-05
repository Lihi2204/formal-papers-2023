module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renrong Mao, Ernest X.W. Xia, "A proof of a
   conjecture of Mao on Beck's partition statistics modulo 8", arXiv:2307.09853,
   https://arxiv.org/abs/2307.09853, DOI: https://doi.org/10.1016/j.jmaa.2023.127837. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_09853/README.md.
-/

public import PaperLib.NumberTheory.QSeries.LaurentPochhammer

/-!
# Generalized Lambert Series `X(a; q)`

Formalizes the generalized Lambert series $X(a; q)$ (`main.tex` `\eqref{defx}`), together with
order bounds, `ℕ`-shifting for Hahn summable families, and basic transformation laws (`Xlam_inv`,
`Xlam_mul_q`, `Xlam_neg_mid`, `Xlam_neg_self`, `Xlam_map`, `Xlam_of_embDomain_two`).

## Main declarations

* `Papers.arxiv_2307_09853.Xlam`: the generalized Lambert series $X(a; q)$ (`\eqref{defx}`).
* `Papers.arxiv_2307_09853.Xlam_inv`, `Papers.arxiv_2307_09853.Xlam_mul_q`,
  `Papers.arxiv_2307_09853.Xlam_neg_mid`, `Papers.arxiv_2307_09853.Xlam_neg_self`,
  `Papers.arxiv_2307_09853.Xlam_map`, `Papers.arxiv_2307_09853.Xlam_of_embDomain_two`:
  inversion, $q$-shift, special evaluations, and functoriality identities for $X(a; q)$.

## Source correspondence

`main.tex`: `\eqref{defx}` and line 577.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_09853

open HahnSeries LaurentSeries
open scoped LaurentSeries

/-! ### Section 1: Order Bounds and `ℕ`-Shifting for Hahn Summable Families -/

section SummableHelpers

/-- Order bound `(n : WithTop ℤ) ≤ (q ^ n).orderTop` when `q ≠ 0` and `0 < q.orderTop`. -/
theorem orderTop_pow_ge_nat {R : Type*} [CommRing R] {q : R⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) (n : ℕ) :
    ((n : ℤ) : WithTop ℤ) ≤ (q ^ n).orderTop := by
  have hqo : 1 ≤ q.order := by have := (zero_lt_orderTop_iff hq0).mp hq; omega
  calc ((n : ℤ) : WithTop ℤ) = n • ((1 : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
    _ ≤ n • q.orderTop := by
        gcongr; rw [← order_eq_orderTop_of_ne_zero hq0, WithTop.coe_le_coe]; exact hqo
    _ ≤ (q ^ n).orderTop := orderTop_nsmul_le_orderTop_pow

/-- Positive-order perturbations of `1` have `orderTop = 0`. -/
theorem orderTop_one_sub_eq_zero {R : Type*} [CommRing R] [Nontrivial R] {u : R⸨X⸩}
    (hu : 0 < u.orderTop) : (1 - u).orderTop = 0 :=
  ((HahnSeries.orderTop_self_sub_one_pos_iff (1 - u)).mp (by
    rw [show (1 - u) - 1 = -u by ring, orderTop_neg]; exact hu)).1

/-- Dividing a positive-order series `u` by `1 - u` preserves the lower bound on `orderTop`. -/
theorem orderTop_div_one_sub_ge {K : Type*} [Field K] {u : K⸨X⸩}
    (hu : 0 < u.orderTop) : u.orderTop ≤ (u / (1 - u)).orderTop := by
  have h0 : (1 - u).orderTop = 0 := orderTop_one_sub_eq_zero hu
  have hne : 1 - u ≠ 0 := fun h ↦ by rw [h, orderTop_zero] at h0; exact WithTop.top_ne_zero h0
  have hinv : ((1 - u)⁻¹).orderTop = 0 := by
    have hm : (1 - u).orderTop + ((1 - u)⁻¹).orderTop = (1 : K⸨X⸩).orderTop := by
      rw [← orderTop_mul, mul_inv_cancel₀ hne]
    rw [h0, zero_add, orderTop_one] at hm; exact hm
  rw [div_eq_mul_inv, ← add_zero u.orderTop, ← hinv]
  exact orderTop_add_le_mul

/-- Finiteness of indices failing an order bound for geometric terms `a * q^n / (1 - a * q^n)`. -/
theorem finite_lambert_geom_neg {K : Type*} [Field K] (a q : K⸨X⸩)
    (hq : 0 < q.orderTop) (D : ℤ) :
    {n : ℕ | ¬ (D : WithTop ℤ) ≤ (a * q ^ n / (1 - a * q ^ n)).orderTop}.Finite := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hq0 : q = 0
  · refine (Finset.range 1).finite_toSet.subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hn ⊢
    by_contra hge
    have hn0 : n ≠ 0 := by omega
    exact hn (by simp [hq0, zero_pow hn0])
  obtain ⟨N₀, hN₀⟩ := exists_orderTop_pos_mul_pow a hq
  set B : ℕ := N₀ + D.toNat + 1
  refine (Finset.range B).finite_toSet.subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hn ⊢
  by_contra hge
  have hn_le : B ≤ n := Nat.le_of_not_lt hge
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N₀ ≤ n by omega)
  have hqk : ((k : ℤ) : WithTop ℤ) ≤ (q ^ k).orderTop := orderTop_pow_ge_nat hq0 hq k
  have hu : 0 < (a * q ^ (N₀ + k)).orderTop := by
    rw [pow_add, ← mul_assoc]
    have h0 : 0 ≤ (q ^ k).orderTop := (WithTop.coe_nonneg.mpr (Nat.cast_nonneg k)).trans hqk
    have hlt : 0 < (a * q ^ N₀).orderTop + (q ^ k).orderTop := by
      cases hx : (a * q ^ N₀).orderTop with
      | top => simp
      | coe x =>
        cases hy : (q ^ k).orderTop with
        | top => simp
        | coe y =>
          rw [← WithTop.coe_add, WithTop.coe_pos]
          rw [hx, WithTop.coe_pos] at hN₀; rw [hy, WithTop.coe_nonneg] at h0; omega
    exact hlt.trans_le orderTop_add_le_mul
  have hge_k : (D : WithTop ℤ) ≤ (a * q ^ (N₀ + k)).orderTop := by
    have hkD : D ≤ (k : ℤ) := by omega
    calc (D : WithTop ℤ) ≤ ((k : ℤ) : WithTop ℤ) := WithTop.coe_le_coe.mpr hkD
      _ = 0 + ((k : ℤ) : WithTop ℤ) := (zero_add _).symm
      _ ≤ (a * q ^ N₀).orderTop + (q ^ k).orderTop := add_le_add hN₀.le hqk
      _ ≤ (a * q ^ (N₀ + k)).orderTop := by
          rw [pow_add, ← mul_assoc]; exact orderTop_add_le_mul
  exact hn (hge_k.trans (orderTop_div_one_sub_ge hu))

/-- Finiteness of indices failing an order bound for paired Lambert terms `X(a; q)`. -/
theorem finite_lambert_geom_pair {K : Type*} [Field K] (a q : K⸨X⸩)
    (hq : 0 < q.orderTop) (D : ℤ) :
    {n : ℕ | ¬ (D : WithTop ℤ) ≤
      (a * q ^ n / (1 - a * q ^ n) - q ^ (n + 1) / a / (1 - q ^ (n + 1) / a)).orderTop}.Finite := by
  refine ((finite_lambert_geom_neg a q hq D).union
    (finite_lambert_geom_neg (q / a) q hq D)).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hn ⊢
  by_contra hboth; push Not at hboth
  rcases hboth with ⟨h1, h2⟩
  have h2' : (D : WithTop ℤ) ≤ (q ^ (n + 1) / a / (1 - q ^ (n + 1) / a)).orderTop := by
    rwa [show q / a * q ^ n = q ^ (n + 1) / a by ring] at h2
  have h2n : (D : WithTop ℤ) ≤ (-(q ^ (n + 1) / a / (1 - q ^ (n + 1) / a))).orderTop := by
    rwa [orderTop_neg]
  rw [sub_eq_add_neg] at hn
  exact hn (le_trans (le_min h1 h2n) min_orderTop_le_orderTop_add)

/-- Reindex a `ℕ`-indexed Hahn summable family by `n ↦ n + k`. -/
noncomputable def shiftNatFamily {R : Type*} [AddCommMonoid R]
    (s : HahnSeries.SummableFamily ℤ R ℕ) (k : ℕ) : HahnSeries.SummableFamily ℤ R ℕ where
  toFun n := s (n + k)
  isPWO_iUnion_support' := s.isPWO_iUnion_support.mono
    (Set.iUnion_subset fun n ↦ Set.subset_iUnion (fun m ↦ (s m).support) (n + k))
  finite_co_support' g := by
    refine ((s.finite_co_support g).preimage (add_left_injective k).injOn).subset fun n hn ↦ ?_
    exact hn

@[simp, grind =]
theorem shiftNatFamily_apply {R : Type*} [AddCommMonoid R]
    (s : HahnSeries.SummableFamily ℤ R ℕ) (k n : ℕ) :
    shiftNatFamily s k n = s (n + k) := rfl

private lemma finsum_nat_shift {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (hf : (Function.support f).Finite) (k : ℕ) :
    ∑ᶠ n : ℕ, f n = (∑ i ∈ Finset.range k, f i) + ∑ᶠ n : ℕ, f (n + k) := by
  classical
  set B : ℕ := k + (hf.toFinset.sup id + 1)
  have hsupp₁ : Function.support f ⊆ Finset.range B := fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    have hle : n ≤ hf.toFinset.sup id := Finset.le_sup (f := id) (hf.mem_toFinset.mpr hn)
    omega
  have hfin₂ : (Function.support (fun n ↦ f (n + k))).Finite :=
    (hf.preimage (add_left_injective k).injOn)
  have hsupp₂ : Function.support (fun n ↦ f (n + k)) ⊆ Finset.range (hf.toFinset.sup id + 1) :=
    fun n hn ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      have hle : n + k ≤ hf.toFinset.sup id := Finset.le_sup (f := id) (hf.mem_toFinset.mpr hn)
      omega
  rw [finsum_eq_sum_of_support_subset _ hsupp₁, finsum_eq_sum_of_support_subset _ hsupp₂,
    Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by rw [add_comm k n]

/-- Splitting off the first `k` terms from the `hsum` of a `ℕ`-indexed summable family. -/
theorem hsum_eq_sum_range_add_shiftNat {R : Type*} [AddCommMonoid R]
    (s : HahnSeries.SummableFamily ℤ R ℕ) (k : ℕ) :
    s.hsum = (∑ i ∈ Finset.range k, s i) + (shiftNatFamily s k).hsum := by
  ext d
  rw [HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.SummableFamily.coeff_hsum,
    HahnSeries.SummableFamily.coeff_hsum]
  exact finsum_nat_shift (fun n ↦ (s n).coeff d) (s.finite_co_support d) k

end SummableHelpers

/-! ### Section 2: Generalized Lambert Series `X(a; q)` -/

section XlamDefs

/-- Hahn-summable family defining Chan's Lambert series $X(a; q)$ (`main.tex` `\eqref{defx}`). -/
noncomputable def xlamFamily {K : Type*} [Field K] (a q : K⸨X⸩) :
    HahnSeries.SummableFamily ℤ K ℕ := by
  classical
  exact if h : 0 < q.orderTop ∧ a ≠ 0 then
    summableFamilyOfOrderTopFinite
      (fun n ↦ a * q ^ n / (1 - a * q ^ n) - q ^ (n + 1) / a / (1 - q ^ (n + 1) / a))
      (finite_lambert_geom_pair a q h.1)
  else 0

/-- Generalized Lambert series $X(a; q)$ (`main.tex` `\eqref{defx}`):
$X(a; q) := \sum_{n=0}^\infty \left(\frac{a q^n}{1 - a q^n} -
\frac{q^{n+1}/a}{1 - q^{n+1}/a}\right)$, guarded to `0` if `¬ 0 < q.orderTop` or `a = 0`. -/
noncomputable def Xlam {K : Type*} [Field K] (a q : K⸨X⸩) : K⸨X⸩ :=
  (xlamFamily a q).hsum

/-- Definitional unfolding of `Xlam`. -/
theorem Xlam_def {K : Type*} [Field K] (a q : K⸨X⸩) :
    Xlam a q = (xlamFamily a q).hsum := rfl

/-- Pointwise evaluation of `xlamFamily` when `0 < q.orderTop` and `a ≠ 0`. -/
@[simp, grind =]
theorem xlamFamily_apply {K : Type*} [Field K] {a q : K⸨X⸩}
    (hq : 0 < q.orderTop) (ha : a ≠ 0) (n : ℕ) :
    xlamFamily a q n =
      a * q ^ n / (1 - a * q ^ n) - q ^ (n + 1) / a / (1 - q ^ (n + 1) / a) := by
  classical
  change (if h : 0 < q.orderTop ∧ a ≠ 0 then
    summableFamilyOfOrderTopFinite
      (fun n ↦ a * q ^ n / (1 - a * q ^ n) - q ^ (n + 1) / a / (1 - q ^ (n + 1) / a))
      (finite_lambert_geom_pair a q h.1)
    else 0) n = _
  rw [dite_eq_left ⟨hq, ha⟩, summableFamilyOfOrderTopFinite_apply]

/-- Guard value `Xlam a q = 0` when `a = 0` or `¬ 0 < q.orderTop`. -/
theorem Xlam_of_not_cond {K : Type*} [Field K] {a q : K⸨X⸩}
    (h : ¬ (0 < q.orderTop ∧ a ≠ 0)) : Xlam a q = 0 := by
  classical
  change (if h' : 0 < q.orderTop ∧ a ≠ 0 then
    summableFamilyOfOrderTopFinite
      (fun n ↦ a * q ^ n / (1 - a * q ^ n) - q ^ (n + 1) / a / (1 - q ^ (n + 1) / a))
      (finite_lambert_geom_pair a q h'.1)
    else 0).hsum = 0
  rw [dite_eq_right h]; simp

/-- Auxiliary one-sided geometric Lambert family $\sum_{n=0}^\infty \frac{c q^n}{1 - c q^n}$. -/
noncomputable def geomLambertFamily {K : Type*} [Field K] (c q : K⸨X⸩) :
    HahnSeries.SummableFamily ℤ K ℕ := by
  classical
  exact if hq : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite (fun n ↦ c * q ^ n / (1 - c * q ^ n))
      (finite_lambert_geom_neg c q hq)
  else 0

@[simp, grind =]
theorem geomLambertFamily_apply {K : Type*} [Field K] (c : K⸨X⸩) {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (n : ℕ) :
    geomLambertFamily c q n = c * q ^ n / (1 - c * q ^ n) := by
  classical
  change (if h : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite (fun n ↦ c * q ^ n / (1 - c * q ^ n))
      (finite_lambert_geom_neg c q h) else 0) n = _
  rw [dite_eq_left hq, summableFamilyOfOrderTopFinite_apply]

/-- Decomposition $X(a; q) = \sum_{n=0}^\infty \frac{a q^n}{1 - a q^n} -
\sum_{n=0}^\infty \frac{(q/a) q^n}{1 - (q/a) q^n}$. -/
theorem Xlam_eq_sub_geom {K : Type*} [Field K] {a q : K⸨X⸩}
    (hq : 0 < q.orderTop) (ha : a ≠ 0) :
    Xlam a q = (geomLambertFamily a q).hsum - (geomLambertFamily (q / a) q).hsum := by
  rw [Xlam_def, ← HahnSeries.SummableFamily.hsum_sub]
  congr 1; ext n d
  rw [HahnSeries.SummableFamily.coe_sub, Pi.sub_apply, xlamFamily_apply hq ha,
    geomLambertFamily_apply _ hq, geomLambertFamily_apply _ hq]
  rw [show q / a * q ^ n = q ^ (n + 1) / a by ring]

/-- Reciprocal relation $X(a^{-1}; q) = -1 - X(a; q)$ (`\eqref{x4}` helper). -/
theorem Xlam_inv {K : Type*} [Field K] {a q : K⸨X⸩}
    (hq : 0 < q.orderTop) (ha : a ≠ 0) (ha1 : a ≠ 1) :
    Xlam a⁻¹ q = -1 - Xlam a q := by
  have ha_inv : a⁻¹ ≠ 0 := inv_ne_zero ha
  rw [Xlam_eq_sub_geom hq ha_inv, Xlam_eq_sub_geom hq ha]
  have h1 : (geomLambertFamily a⁻¹ q).hsum =
      a⁻¹ / (1 - a⁻¹) + (geomLambertFamily (a⁻¹ * q) q).hsum := by
    have hsplit := hsum_eq_sum_range_add_shiftNat (geomLambertFamily a⁻¹ q) 1
    simp only [Finset.sum_range_one, geomLambertFamily_apply _ hq, pow_zero, mul_one] at hsplit
    rw [hsplit]; congr 2; ext n
    simp only [shiftNatFamily_apply, geomLambertFamily_apply _ hq]
    rw [pow_succ', mul_assoc]
  have h2 : (geomLambertFamily (q / a⁻¹) q).hsum =
      (geomLambertFamily a q).hsum - a / (1 - a) := by
    have hsplit := hsum_eq_sum_range_add_shiftNat (geomLambertFamily a q) 1
    simp only [Finset.sum_range_one, geomLambertFamily_apply _ hq, pow_zero, mul_one] at hsplit
    have hsub : geomLambertFamily (q / a⁻¹) q = shiftNatFamily (geomLambertFamily a q) 1 := by
      apply HahnSeries.SummableFamily.ext; intro n
      simp only [shiftNatFamily_apply, geomLambertFamily_apply _ hq, div_inv_eq_mul]
      rw [pow_succ']; ring
    rw [hsub, hsplit]; ring
  have hfrac : a⁻¹ / (1 - a⁻¹) + a / (1 - a) = -1 := by
    have h1ai : 1 - a⁻¹ ≠ 0 := fun h ↦ ha1 (inv_injective (by linear_combination -h))
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
    field_simp [ha, h1ai, h1a]; ring
  rw [h1, h2, show a⁻¹ * q = q / a by ring]
  linear_combination hfrac

/-- Quasi-periodicity $X(a q; q) = X(a; q) + 1$ when `a ≠ 0` and `a ≠ 1`. -/
theorem Xlam_mul_q {K : Type*} [Field K] {a q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (ha : a ≠ 0) (ha1 : a ≠ 1) :
    Xlam (a * q) q = Xlam a q + 1 := by
  have haq : a * q ≠ 0 := mul_ne_zero ha hq0
  rw [Xlam_eq_sub_geom hq haq, Xlam_eq_sub_geom hq ha]
  have h1 : (geomLambertFamily (a * q) q).hsum =
      (geomLambertFamily a q).hsum - a / (1 - a) := by
    have hsplit := hsum_eq_sum_range_add_shiftNat (geomLambertFamily a q) 1
    simp only [Finset.sum_range_one, geomLambertFamily_apply _ hq, pow_zero, mul_one] at hsplit
    have hsub : geomLambertFamily (a * q) q = shiftNatFamily (geomLambertFamily a q) 1 := by
      apply HahnSeries.SummableFamily.ext; intro n
      simp only [shiftNatFamily_apply, geomLambertFamily_apply _ hq]
      rw [pow_succ']; ring
    rw [hsub, hsplit]; ring
  have h2 : (geomLambertFamily (q / (a * q)) q).hsum =
      a⁻¹ / (1 - a⁻¹) + (geomLambertFamily (q / a) q).hsum := by
    have hsplit := hsum_eq_sum_range_add_shiftNat (geomLambertFamily (q / (a * q)) q) 1
    simp only [Finset.sum_range_one, geomLambertFamily_apply _ hq, pow_zero, mul_one] at hsplit
    rw [hsplit, show q / (a * q) = a⁻¹ by field_simp [ha, hq0]]
    congr 2; apply HahnSeries.SummableFamily.ext; intro n
    simp only [shiftNatFamily_apply, geomLambertFamily_apply _ hq]
    rw [show a⁻¹ * q ^ (n + 1) = (q / a) * q ^ n by rw [pow_succ']; ring]
  have hfrac : a⁻¹ / (1 - a⁻¹) + a / (1 - a) = -1 := by
    have h1ai : 1 - a⁻¹ ≠ 0 := fun h ↦ ha1 (inv_injective (by linear_combination -h))
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
    field_simp [ha, h1ai, h1a]; ring
  rw [h1, h2]
  linear_combination -hfrac

/-- Evaluation $X(-t; t^2) = 0$ (`main.tex` line 577: $X(-q^8; q^{16}) = 0$). -/
theorem Xlam_neg_mid {K : Type*} [Field K] {t : K⸨X⸩}
    (ht0 : t ≠ 0) (ht : 0 < t.orderTop) : Xlam (-t) (t ^ 2) = 0 := by
  have ht2 : 0 < (t ^ 2).orderTop := by
    have h2t : (2 : ℕ) • t.orderTop ≤ (t ^ 2).orderTop := orderTop_nsmul_le_orderTop_pow
    exact (nsmul_pos ht (by omega : 2 ≠ 0)).trans_le h2t
  rw [Xlam_def]; ext d
  rw [HahnSeries.SummableFamily.coeff_hsum, HahnSeries.coeff_zero]
  refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  rw [xlamFamily_apply ht2 (neg_ne_zero.mpr ht0)]
  have heq : -t * (t ^ 2) ^ n = (t ^ 2) ^ (n + 1) / (-t) := by
    field_simp [ht0]; ring
  rw [heq, sub_self, HahnSeries.coeff_zero]

/-- Evaluation $X(-q; q) = 1/2$ when `(2 : K) ≠ 0` (`main.tex` line 577). -/
theorem Xlam_neg_self {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) : Xlam (-q) q = (2 : K⸨X⸩)⁻¹ := by
  have h2q : (2 : K⸨X⸩) ≠ 0 := by
    intro h0; apply h2
    have h0' : (HahnSeries.C (2 : K) : K⸨X⸩) = 0 := by
      simpa only [map_ofNat] using h0
    have hc := congrArg (fun x : K⸨X⸩ ↦ x.coeff 0) h0'
    simpa [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] using hc
  rw [Xlam_eq_sub_geom hq (neg_ne_zero.mpr hq0)]
  have h1 : (geomLambertFamily (-q) q).hsum =
      (shiftNatFamily (geomLambertFamily (-1) q) 1).hsum := by
    congr 1; apply HahnSeries.SummableFamily.ext; intro n
    simp only [shiftNatFamily_apply, geomLambertFamily_apply _ hq]
    rw [pow_succ']; ring
  have h2s : (geomLambertFamily (q / -q) q).hsum = (geomLambertFamily (-1) q).hsum := by
    congr 1; apply HahnSeries.SummableFamily.ext; intro n
    simp only [geomLambertFamily_apply _ hq, show q / -q = (-1 : K⸨X⸩) by field_simp [hq0]]
  have hsplit := hsum_eq_sum_range_add_shiftNat (geomLambertFamily (-1) q) 1
  simp only [Finset.sum_range_one, geomLambertFamily_apply _ hq, pow_zero, mul_one] at hsplit
  rw [h1, h2s, hsplit]
  have hhalf : -(-1 / (1 - (-1 : K⸨X⸩))) = (2 : K⸨X⸩)⁻¹ := by
    have : 1 - (-1 : K⸨X⸩) = 2 := by ring
    rw [this]; field_simp [h2q]
  linear_combination hhalf

/-- Functoriality of `Xlam` along field homomorphisms `φ : K →+* L`. -/
theorem Xlam_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {a q : K⸨X⸩} (hq : 0 < q.orderTop) (ha : a ≠ 0) :
    HahnSeries.mapRingHom φ (Xlam a q) =
      Xlam (HahnSeries.mapRingHom φ a) (HahnSeries.mapRingHom φ q) := by
  have hinj := φ.injective
  set f := HahnSeries.mapRingHom φ (Γ := ℤ)
  have hqφ : 0 < (f q).orderTop := by
    dsimp [f]; rw [HahnSeries.mapRingHom_apply]
    rwa [orderTop_map_of_injective q hinj]
  have haφ : f a ≠ 0 :=
    fun h0 ↦ ha (HahnSeries.mapRingHom_injective hinj (h0.trans (map_zero f).symm))
  rw [Xlam_def, Xlam_def]
  ext d
  rw [HahnSeries.coeff_mapRingHom, HahnSeries.SummableFamily.coeff_hsum,
    HahnSeries.SummableFamily.coeff_hsum]
  let S := {n : ℕ | ((xlamFamily a q) n).coeff d ≠ 0}
  have hfin : S.Finite := by
    refine (finite_lambert_geom_pair a q hq (d + 1)).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, S] at hn ⊢
    rw [xlamFamily_apply hq ha] at hn
    intro hord; apply hn
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (lt_add_one d)).trans_le hord)
  have hS_supp : Function.support (fun n ↦ ((xlamFamily a q) n).coeff d) ⊆ hfin.toFinset :=
    fun n hn ↦ hfin.mem_toFinset.mpr hn
  have heq_term : ∀ n : ℕ, xlamFamily (f a) (f q) n = f (xlamFamily a q n) := fun n ↦ by
    rw [xlamFamily_apply hqφ haφ, xlamFamily_apply hq ha]
    simp only [map_sub, map_div₀, map_mul, map_pow, map_one]
  have hSφ_supp : Function.support (fun n ↦ ((xlamFamily (f a) (f q)) n).coeff d) ⊆
      hfin.toFinset := fun n hn ↦ hfin.mem_toFinset.mpr (by
    simp only [Function.mem_support, ne_eq] at hn
    simp only [Set.mem_ofPred_eq, S]
    intro h0; apply hn
    rw [heq_term n, HahnSeries.coeff_mapRingHom, h0, map_zero])
  rw [finsum_eq_sum_of_support_subset _ hS_supp,
    finsum_eq_sum_of_support_subset _ hSφ_supp, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [heq_term n, HahnSeries.coeff_mapRingHom]

/-- Functoriality of `Xlam` along the `X ↦ X^2` doubling endomorphism `e : K⸨X⸩ →+* K⸨X⸩`. -/
theorem Xlam_of_embDomain_two {K : Type*} [Field K]
    (e : K⸨X⸩ →+* K⸨X⸩)
    (he : ∀ x g, (e x).coeff (2 * g) = x.coeff g ∧ (∀ r : ℤ, ¬ 2 ∣ r → (e x).coeff r = 0))
    {a q : K⸨X⸩} (hq : 0 < q.orderTop) (ha : a ≠ 0) :
    e (Xlam a q) = Xlam (e a) (e q) := by
  have he_inj : Function.Injective e := fun x y hxy ↦ by
    ext g; have := (he (x - y) g).1
    rw [map_sub, hxy, sub_self, HahnSeries.coeff_zero, HahnSeries.coeff_sub] at this
    exact (sub_eq_zero.mp this.symm)
  have hq_e : 0 < (e q).orderTop := by
    by_cases hq0 : q = 0
    · simp [hq0, map_zero]
    have heq0 : e q ≠ 0 := fun h ↦ hq0 (he_inj (h.trans (map_zero e).symm))
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero heq0, WithTop.coe_pos]
    have hq_ord : 0 < q.order := (zero_lt_orderTop_iff hq0).mp hq
    have hc : (e q).coeff (e q).order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr heq0
    have hdvd : 2 ∣ (e q).order := by
      by_contra hnd; exact hc ((he q 0).2 _ hnd)
    obtain ⟨g, hg⟩ := hdvd
    rw [hg, (he q g).1] at hc
    have := HahnSeries.order_le_of_coeff_ne_zero hc
    omega
  have ha_e : e a ≠ 0 := fun h ↦ ha (he_inj (h.trans (map_zero e).symm))
  have he_term : ∀ n : ℕ, xlamFamily (e a) (e q) n = e (xlamFamily a q n) := fun n ↦ by
    rw [xlamFamily_apply hq_e ha_e, xlamFamily_apply hq ha]
    simp only [map_sub, map_div₀, map_mul, map_pow, map_one]
  rw [Xlam_def, Xlam_def]; ext d
  rw [HahnSeries.SummableFamily.coeff_hsum]
  by_cases hd : 2 ∣ d
  · obtain ⟨g, rfl⟩ := hd
    rw [(he (xlamFamily a q).hsum g).1, HahnSeries.SummableFamily.coeff_hsum]
    have heq_coeff : (fun n ↦ ((xlamFamily (e a) (e q)) n).coeff (2 * g)) =
        (fun n ↦ ((xlamFamily a q) n).coeff g) := funext fun n ↦ by
      rw [he_term n, (he _ g).1]
    rw [heq_coeff]
  · rw [(he (xlamFamily a q).hsum 0).2 d hd]
    symm; refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
    rw [he_term n]; exact (he _ 0).2 d hd

end XlamDefs

end Papers.arxiv_2307_09853
