module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Rubinstein, "On Cayley algorithm for
   double partition", arXiv:2310.00538, https://arxiv.org/abs/2310.00538. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00538.Defs
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Generating Series for Scalar, Signed Scalar, and Double Partition Functions

This module formalizes the formal Laurent and bivariate power series generating functions for
scalar, signed scalar, and double restricted partition functions from Boris Rubinstein,
*On Cayley algorithm for double partition* (`arXiv:2310.00538`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2310_00538.laurentMonomial`, `Papers.arxiv_2310_00538.oneSubLaurent`,
  `Papers.arxiv_2310_00538.invOneSubLaurent`, `Papers.arxiv_2310_00538.signedScalarGF`,
  `Papers.arxiv_2310_00538.scalarGF`: formal Laurent series $t^d$, $1 - t^d$, $(1 - t^d)^{-1}$,
  and generating series for signed and nonnegative scalar partition functions
  (`coeff_signedScalarGF`, `coeff_scalarGF`).
- `Papers.arxiv_2310_00538.colFactorPS`, `Papers.arxiv_2310_00538.doublePartitionGF`,
  `Papers.arxiv_2310_00538.coeff_doublePartitionGF`: bivariate formal generating series
  $\prod_{i=1}^m (1 - x^{b_i} y^{\beta_i})^{-1}$ in `PowerSeries (LaurentSeries ℤ)`.

## Source correspondence

Cites `main.tex` (`arXiv:2310.00538`):
- , , : `laurentMonomial`, `oneSubLaurent`,
  `invOneSubLaurent`, `signedScalarGF`, `scalarGF`, `coeff_signedScalarGF`, `coeff_scalarGF`.
- , : `colFactorPS`, `doublePartitionGF`,
  `coeff_doublePartitionGF`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for typographical extraneous
summation signs in Appendix A (–).
-/

@[expose] public section

namespace Papers.arxiv_2310_00538

open scoped Matrix

/-! ### Section 1.1: Scalar and Signed Scalar Generating Series in `LaurentSeries ℤ` -/

section ScalarGeneratingSeries

/-- Formal Laurent monomial $t^d$ in `LaurentSeries ℤ`. -/
noncomputable def laurentMonomial (d : ℤ) : LaurentSeries ℤ :=
  HahnSeries.single d 1

/-- Definitional expansion of `laurentMonomial`. -/
theorem laurentMonomial_def (d : ℤ) : laurentMonomial d = HahnSeries.single d 1 := rfl

/-- Coefficient of `laurentMonomial d` at exponent `s`. -/
@[simp]
theorem coeff_laurentMonomial (d s : ℤ) :
    (laurentMonomial d).coeff s = if s = d then 1 else 0 := by
  rw [laurentMonomial_def, HahnSeries.coeff_single]; split_ifs <;> rfl

/-- `laurentMonomial 0 = 1`. -/
@[simp]
theorem laurentMonomial_zero : laurentMonomial 0 = 1 := rfl

/-- Multiplication of formal Laurent monomials adds exponents: $t^a t^b = t^{a+b}$. -/
@[simp]
theorem laurentMonomial_add (a b : ℤ) :
    laurentMonomial (a + b) = laurentMonomial a * laurentMonomial b := by
  ext s
  rw [coeff_laurentMonomial, laurentMonomial_def, HahnSeries.coeff_single_mul, one_mul,
    coeff_laurentMonomial]
  by_cases h : s = a + b <;> simp [h, show s - a = b ↔ s = a + b by omega]

/-- Natural power of `laurentMonomial d` multiplies the exponent by `n`. -/
@[simp]
theorem laurentMonomial_pow (d : ℤ) (n : ℕ) :
    laurentMonomial d ^ n = laurentMonomial ((n : ℤ) * d) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← laurentMonomial_add]; congr 1; push_cast; ring

/-- Product of `laurentMonomial (-a)` and `laurentMonomial a` is `1`. -/
@[simp]
theorem laurentMonomial_neg_mul (a : ℤ) :
    laurentMonomial (-a) * laurentMonomial a = 1 := by
  rw [← laurentMonomial_add, neg_add_cancel, laurentMonomial_zero]

/-- Product of `laurentMonomial a` and `laurentMonomial (-a)` is `1`. -/
@[simp]
theorem laurentMonomial_mul_neg (a : ℤ) :
    laurentMonomial a * laurentMonomial (-a) = 1 := by
  rw [← laurentMonomial_add, add_neg_cancel, laurentMonomial_zero]

/-- Coefficient shift under left multiplication by `laurentMonomial d`. -/
@[simp]
theorem coeff_laurentMonomial_mul (d : ℤ) (f : LaurentSeries ℤ) (s : ℤ) :
    (laurentMonomial d * f).coeff s = f.coeff (s - d) := by
  rw [laurentMonomial_def, HahnSeries.coeff_single_mul, one_mul]

/-- Coefficient shift under right multiplication by `laurentMonomial d`. -/
@[simp]
theorem coeff_mul_laurentMonomial (f : LaurentSeries ℤ) (d s : ℤ) :
    (f * laurentMonomial d).coeff s = f.coeff (s - d) := by
  rw [laurentMonomial_def, HahnSeries.coeff_mul_single, mul_one]

/-- Coefficient of scalar multiple `(c • laurentMonomial d)` at `s`. -/
theorem coeff_zsmul_laurentMonomial (c : ℤ) (d s : ℤ) :
    (c • laurentMonomial d).coeff s = if s = d then c else 0 := by
  rw [HahnSeries.coeff_smul, coeff_laurentMonomial, smul_eq_mul]; split_ifs <;> ring

/-- Binomial factor $1 - t^d$ in `LaurentSeries ℤ`. -/
noncomputable def oneSubLaurent (d : ℤ) : LaurentSeries ℤ :=
  1 - laurentMonomial d

/-- Definitional expansion of `oneSubLaurent`. -/
theorem oneSubLaurent_def (d : ℤ) : oneSubLaurent d = 1 - laurentMonomial d := rfl

/-- Coefficient formula for left multiplication by `oneSubLaurent d`. -/
theorem coeff_oneSubLaurent_mul (d : ℤ) (f : LaurentSeries ℤ) (s : ℤ) :
    (oneSubLaurent d * f).coeff s = f.coeff s - f.coeff (s - d) := by
  rw [oneSubLaurent_def, sub_mul, one_mul, HahnSeries.coeff_sub, coeff_laurentMonomial_mul]

/-- Reflection identity $1 - t^d = -t^d (1 - t^{-d})$ in `LaurentSeries ℤ`. -/
theorem oneSubLaurent_neg_eq (d : ℤ) :
    oneSubLaurent d = -laurentMonomial d * oneSubLaurent (-d) := by
  rw [oneSubLaurent_def, oneSubLaurent_def, mul_sub, mul_one, neg_mul,
    ← laurentMonomial_add, add_neg_cancel, laurentMonomial_zero]
  ring

/-- Formal Laurent series $\sum_{n \ge 0} t^{nk}$ in `LaurentSeries ℤ` for a natural step `k`. -/
noncomputable def invOneSubLaurentPos (k : ℕ) : LaurentSeries ℤ :=
  HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk fun n ↦ if k ∣ n then 1 else 0)

private theorem coeff_invOneSubLaurentPos {k : ℕ} (hk : 0 < k) (s : ℤ) :
    (invOneSubLaurentPos k).coeff s = (scalarPartition (fun _ : Fin 1 ↦ k) s : ℤ) := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [scalarPartition_of_neg _ hs, Nat.cast_zero, invOneSubLaurentPos,
      HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨n, hn⟩; change (n : ℤ) = s at hn; omega
  · have hs_eq : s = (s.toNat : ℤ) := (Int.toNat_of_nonneg hs).symm
    rw [hs_eq, invOneSubLaurentPos, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk,
      scalarPartition_def, Nat.linearDenumerant_def]
    by_cases hdvd : k ∣ s.toNat
    · have hset : Nat.linearDenumerantSet (fun _ : Fin 1 ↦ k) (s.toNat : ℤ) =
          {fun _ : Fin 1 ↦ s.toNat / k} := by
        ext x
        simp only [Nat.mem_linearDenumerantSet_iff, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, fun h ↦ by subst h; exact_mod_cast Nat.mul_div_cancel' hdvd⟩
        have hx0 : k * x 0 = s.toNat := by exact_mod_cast hx
        ext i; fin_cases i; exact Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hk) hx0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h, hset, Set.ncard_singleton, Nat.cast_one]
    · have hset : Nat.linearDenumerantSet (fun _ : Fin 1 ↦ k) (s.toNat : ℤ) = ∅ := by
        ext x
        simp only [Nat.mem_linearDenumerantSet_iff, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Set.mem_empty_iff_false, iff_false]
        intro hx; have hx0 : k * x 0 = s.toNat := by exact_mod_cast hx
        exact hdvd ⟨x 0, hx0.symm⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd, hset, Set.ncard_empty, Nat.cast_zero]

private theorem coeff_invOneSubLaurentPos_ite (k : ℕ) (t : ℤ) :
    (invOneSubLaurentPos k).coeff t = if 0 ≤ t ∧ k ∣ t.toNat then 1 else 0 := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega, invOneSubLaurentPos,
      HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨n, hn⟩; change (n : ℤ) = t at hn; omega
  · have ht_eq : t = (t.toNat : ℤ) := (Int.toNat_of_nonneg ht).symm
    conv_lhs => rw [ht_eq]
    rw [invOneSubLaurentPos, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
    by_cases hdvd : k ∣ t.toNat <;> simp [ht, hdvd]

private theorem oneSubLaurent_mul_invOneSubLaurentPos {k : ℕ} (hk : 0 < k) :
    oneSubLaurent (k : ℤ) * invOneSubLaurentPos k = 1 := by
  ext s
  rw [coeff_oneSubLaurent_mul, HahnSeries.coeff_one, coeff_invOneSubLaurentPos_ite k s,
    coeff_invOneSubLaurentPos_ite k (s - (k : ℤ))]
  by_cases hs0 : s = 0
  · subst hs0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, dvd_zero k⟩ h,
      ite_eq_right_iff.mpr fun h ↦ by omega]
    simp
  · simp only [hs0, ↓reduceIte]
    rcases lt_or_ge s (k : ℤ) with hsk | hsk
    · have h1 : ¬ (0 ≤ s ∧ k ∣ s.toNat) := by
        rintro ⟨hs, hdvd⟩
        have hle : k ≤ s.toNat := Nat.le_of_dvd (by omega) hdvd
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ by omega]
      rfl
    · have htoNat : s.toNat = (s - (k : ℤ)).toNat + k := by omega
      have hdvd_iff : k ∣ s.toNat ↔ k ∣ (s - (k : ℤ)).toNat := by
        rw [htoNat]; exact Nat.dvd_add_self_right
      by_cases hdvd : k ∣ (s - (k : ℤ)).toNat
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, hdvd_iff.mpr hdvd⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, hdvd⟩ h, sub_self]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hdvd_iff.mp h.2) hdvd,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 hdvd, sub_self]

/-- Explicit formal Laurent series inverse $(1 - t^d)^{-1}$ for nonzero integer exponents `d ≠ 0`,
given by $\sum_{n \ge 0} t^{nd}$ for $d > 0$ and $-t^{-d} (1 - t^{-d})^{-1}$ for $d < 0$. -/
noncomputable def invOneSubLaurent (d : ℤ) : LaurentSeries ℤ :=
  if 0 < d then invOneSubLaurentPos d.toNat
  else if d < 0 then -laurentMonomial (-d) * invOneSubLaurentPos (-d).toNat
  else 0

/-- For `0 < d`, `invOneSubLaurent d` equals `invOneSubLaurentPos d.toNat`. -/
theorem invOneSubLaurent_of_pos {d : ℤ} (hd : 0 < d) :
    invOneSubLaurent d = invOneSubLaurentPos d.toNat := by
  rw [invOneSubLaurent, ite_eq_left_iff.mpr fun h ↦ absurd hd h]

/-- For `d < 0`, `invOneSubLaurent d` satisfies the reflection formula
$(1 - t^d)^{-1} = -t^{-d} (1 - t^{-d})^{-1}$. -/
theorem invOneSubLaurent_of_neg {d : ℤ} (hd : d < 0) :
    invOneSubLaurent d = -laurentMonomial (-d) * invOneSubLaurent (-d) := by
  rw [invOneSubLaurent, ite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_left_iff.mpr fun h ↦ absurd hd h, invOneSubLaurent_of_pos (neg_pos.mpr hd)]

/-- Right inverse identity $(1 - t^d)(1 - t^d)^{-1} = 1$ in `LaurentSeries ℤ` for `d ≠ 0`. -/
theorem oneSubLaurent_mul_invOneSubLaurent {d : ℤ} (hd : d ≠ 0) :
    oneSubLaurent d * invOneSubLaurent d = 1 := by
  rcases lt_trichotomy d 0 with hneg | rfl | hpos
  · rw [invOneSubLaurent_of_neg hneg, oneSubLaurent_neg_eq d]
    have hpos : 0 < -d := neg_pos.mpr hneg
    have hmul : (-laurentMonomial d * oneSubLaurent (-d)) *
        (-laurentMonomial (-d) * invOneSubLaurent (-d)) =
        (laurentMonomial d * laurentMonomial (-d)) *
          (oneSubLaurent (-d) * invOneSubLaurent (-d)) := by ring
    rw [hmul, laurentMonomial_mul_neg, one_mul, invOneSubLaurent_of_pos hpos]
    have h1 := oneSubLaurent_mul_invOneSubLaurentPos (by omega : 0 < (-d).toNat)
    rwa [Int.toNat_of_nonneg (le_of_lt hpos)] at h1
  · exact absurd rfl hd
  · rw [invOneSubLaurent_of_pos hpos]
    have h1 := oneSubLaurent_mul_invOneSubLaurentPos (by omega : 0 < d.toNat)
    rwa [Int.toNat_of_nonneg (le_of_lt hpos)] at h1

/-- Left inverse identity $(1 - t^d)^{-1}(1 - t^d) = 1$ in `LaurentSeries ℤ` for `d ≠ 0`. -/
theorem invOneSubLaurent_mul_oneSubLaurent {d : ℤ} (hd : d ≠ 0) :
    invOneSubLaurent d * oneSubLaurent d = 1 := by
  rw [mul_comm]; exact oneSubLaurent_mul_invOneSubLaurent hd

/-- Coefficient extraction for `(1 - t^d)^{-1}` recovers the 1-generator signed scalar partition
function. -/
theorem coeff_invOneSubLaurent {d : ℤ} (hd : d ≠ 0) (s : ℤ) :
    (invOneSubLaurent d).coeff s = signedScalarPartition (fun _ : Fin 1 ↦ d) s := by
  rcases lt_trichotomy d 0 with hneg | rfl | hpos
  · rw [invOneSubLaurent_of_neg hneg, invOneSubLaurent_of_pos (neg_pos.mpr hneg), neg_mul,
      HahnSeries.coeff_neg, coeff_laurentMonomial_mul,
      coeff_invOneSubLaurentPos (by omega : 0 < (-d).toNat), signedScalarPartition_reflection]
    have hfilt : (Finset.univ.filter fun _ : Fin 1 ↦ d < 0) = {0} := by
      ext i; fin_cases i; simp [hneg]
    rw [hfilt, Finset.card_singleton, pow_one, neg_one_mul, Finset.sum_singleton, sub_neg_eq_add]
    have habs : (fun _ : Fin 1 ↦ d.natAbs) = fun _ : Fin 1 ↦ (-d).toNat := by ext _; omega
    rw [habs]
  · exact absurd rfl hd
  · rw [invOneSubLaurent_of_pos hpos, coeff_invOneSubLaurentPos (by omega : 0 < d.toNat),
      signedScalarPartition_of_nonneg (fun _ ↦ le_of_lt hpos)]

private theorem coeff_invOneSubLaurent_eq_zero_of_lt {d : ℤ} (hd : d ≠ 0) {s : ℤ}
    (hs : s < min 0 d) :
    (invOneSubLaurent d).coeff s = 0 := by
  rw [coeff_invOneSubLaurent hd, signedScalarPartition_reflection]
  have hneg : s + ∑ i ∈ Finset.univ.filter (fun _ : Fin 1 ↦ d < 0), d < 0 := by
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · have hfilt : (Finset.univ.filter fun _ : Fin 1 ↦ d < 0) = {0} := by
        ext i; fin_cases i; simp [hlt]
      rw [hfilt, Finset.sum_singleton]; omega
    · have hfilt : (Finset.univ.filter fun _ : Fin 1 ↦ d < 0) = ∅ := by
        ext i; simp [not_lt.mpr (le_of_lt hgt)]
      rw [hfilt, Finset.sum_empty, add_zero]; omega
  rw [scalarPartition_of_neg _ hneg, Nat.cast_zero, mul_zero]

private theorem coeff_laurent_mul_eq_sum_Icc {f g : LaurentSeries ℤ} {A B : ℤ}
    (hf : ∀ a < A, f.coeff a = 0) (hg : ∀ b < B, g.coeff b = 0) (s : ℤ) :
    (f * g).coeff s = ∑ a ∈ Finset.Icc A (s - B), f.coeff a * g.coeff (s - a) := by
  classical
  rw [HahnSeries.coeff_mul]
  let anti := Finset.antidiagonal f.isPWO_support g.isPWO_support s
  have hsub : anti.image Prod.fst ⊆ Finset.Icc A (s - B) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨⟨a', b'⟩, hab, rfl⟩
    rcases Finset.mem_antidiagonal.mp hab with ⟨ha_supp, hb_supp, hab_eq⟩
    rw [HahnSeries.mem_support] at ha_supp hb_supp
    have ha_ge : A ≤ a' := le_of_not_gt fun hlt ↦ ha_supp (hf a' hlt)
    have hb_ge : B ≤ b' := le_of_not_gt fun hlt ↦ hb_supp (hg b' hlt)
    exact Finset.mem_Icc.mpr ⟨ha_ge, by omega⟩
  have hconv : ∑ x ∈ anti, f.coeff x.1 * g.coeff x.2 =
      ∑ a ∈ anti.image Prod.fst, f.coeff a * g.coeff (s - a) := by
    refine Finset.sum_nbij Prod.fst (fun x hx ↦ Finset.mem_image_of_mem _ hx) ?_ ?_ ?_
    · intro x hx y hy hxy
      have hx' := Finset.mem_antidiagonal.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_antidiagonal.mp (Finset.mem_coe.mp hy)
      ext <;> [exact hxy; omega]
    · intro a ha; rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · intro x hx
      have hx' := Finset.mem_antidiagonal.mp (Finset.mem_coe.mp hx)
      have hx2 : x.2 = s - x.1 := by omega
      rw [hx2]
  rw [hconv]
  refine Finset.sum_subset hsub fun a _ hnot ↦ ?_
  by_cases ha0 : f.coeff a = 0
  · simp [ha0]
  · by_cases hb0 : g.coeff (s - a) = 0
    · simp [hb0]
    · exact absurd (Finset.mem_image.mpr ⟨(a, s - a), Finset.mem_antidiagonal.mpr
        ⟨(HahnSeries.mem_support f a).mpr ha0, (HahnSeries.mem_support g (s - a)).mpr hb0,
          by omega⟩, rfl⟩) hnot

private theorem linearDenumerant_succ_eq_sum {m : ℕ} {w : Fin (m + 1) → ℕ}
    (hw : ∀ k, 0 < w k) (t : ℤ) {U₁ U₂ : ℤ} (hU₁ : U₁ ≤ 0) (hU₂ : t ≤ U₂) :
    (Nat.linearDenumerant w t : ℤ) =
      ∑ u ∈ Finset.Icc U₁ U₂,
        (Nat.linearDenumerant (fun _ : Fin 1 ↦ w 0) u : ℤ) *
          (Nat.linearDenumerant (Fin.tail w) (t - u) : ℤ) := by
  norm_cast
  rcases lt_or_ge t 0 with ht | ht
  · rw [Nat.linearDenumerant_of_neg w ht]
    refine (Finset.sum_eq_zero fun u _ ↦ ?_).symm
    rcases lt_or_ge u 0 with hu_neg | hu_nn
    · rw [Nat.linearDenumerant_of_neg _ hu_neg, zero_mul]
    · rw [Nat.linearDenumerant_of_neg (Fin.tail w) (b := t - u) (by omega), mul_zero]
  · let B := Fintype.piFinset fun i : Fin (m + 1) ↦ Finset.range (t.toNat / w i + 1)
    let S := B.filter fun x ↦ ∑ i, (w i : ℤ) * (x i : ℤ) = t
    rw [Nat.linearDenumerant_eq_card_filter hw ht]
    change S.card = _
    have hmaps : ∀ x ∈ S, (w 0 : ℤ) * (x 0 : ℤ) ∈ Finset.Icc U₁ U₂ := by
      intro x hx; rw [Finset.mem_filter] at hx; rw [Finset.mem_Icc]
      have hnn : (0 : ℤ) ≤ (w 0 : ℤ) * (x 0 : ℤ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have htail : (0 : ℤ) ≤ ∑ i : Fin m, (w i.succ : ℤ) * (x i.succ : ℤ) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hsum := hx.2; rw [Fin.sum_univ_succ] at hsum
      exact ⟨by omega, by omega⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases lt_or_ge u 0 with hu_neg | hu_nn
    · rw [Nat.linearDenumerant_of_neg _ hu_neg, zero_mul]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ _ ↦ ?_)
      have hnn : (0 : ℤ) ≤ (w 0 : ℤ) * (x 0 : ℤ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      omega
    · rcases lt_or_ge t u with htu | htu
      · rw [Nat.linearDenumerant_of_neg (Fin.tail w) (b := t - u) (by omega), mul_zero]
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx _ ↦ ?_)
        have hsum := (Finset.mem_filter.mp hx).2; rw [Fin.sum_univ_succ] at hsum
        have htail : (0 : ℤ) ≤ ∑ i : Fin m, (w i.succ : ℤ) * (x i.succ : ℤ) :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        omega
      · have hu_le_t : u.toNat ≤ t.toNat := by omega
        have htu_le_t : (t - u).toNat ≤ t.toNat := by omega
        change (S.filter fun x ↦ (w 0 : ℤ) * (x 0 : ℤ) = u).card =
          Nat.linearDenumerant (fun _ : Fin 1 ↦ w 0) u *
            Nat.linearDenumerant (fun i : Fin m ↦ w i.succ) (t - u)
        rw [Nat.linearDenumerant_eq_card_filter (fun _ ↦ hw 0) hu_nn,
          Nat.linearDenumerant_eq_card_filter (fun i ↦ hw i.succ) (by omega),
          ← Finset.card_product]
        refine Finset.card_bij (fun x _ ↦ (fun _ ↦ x 0, Fin.tail x)) ?_ ?_ ?_
        · intro x hx
          simp only [S, B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
            Finset.mem_product, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton] at hx ⊢
          rcases hx with ⟨⟨_, hxsum⟩, hxu⟩
          rw [Fin.sum_univ_succ] at hxsum
          have hw0_le : x 0 * w 0 ≤ u.toNat := by
            have h1 : ((w 0 * x 0 : ℕ) : ℤ) = (u.toNat : ℤ) := by
              push_cast; rw [hxu, Int.toNat_of_nonneg hu_nn]
            have h2 := Nat.cast_inj.mp h1; linarith [mul_comm (w 0) (x 0)]
          refine ⟨⟨fun _ ↦ Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (hw 0)).mpr hw0_le), hxu⟩,
            ⟨fun i ↦ ?_, by dsimp [Fin.tail]; omega⟩⟩
          have hwi_le_z : (w i.succ : ℤ) * (x i.succ : ℤ) ≤ t - u := by
            have hle := Finset.single_le_sum
              (fun j _ ↦ mul_nonneg (Nat.cast_nonneg (α := ℤ) (w j.succ))
                (Nat.cast_nonneg (α := ℤ) (x j.succ))) (Finset.mem_univ i)
            omega
          have hwi_le : x i.succ * w i.succ ≤ (t - u).toNat := by
            have h1 : ((w i.succ * x i.succ : ℕ) : ℤ) ≤ ((t - u).toNat : ℤ) := by
              push_cast; rw [Int.toNat_of_nonneg (by omega)]; exact hwi_le_z
            have h2 := Nat.cast_le.mp h1; linarith [mul_comm (w i.succ) (x i.succ)]
          exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (hw i.succ)).mpr hwi_le)
        · intro x _ y _ hxy
          ext i; refine Fin.cases (congrFun (Prod.mk.inj hxy).1 0)
            (fun j ↦ congrFun (Prod.mk.inj hxy).2 j) i
        · intro ⟨x0, xt⟩ hp
          simp only [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset,
            Finset.mem_range, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton] at hp
          rcases hp with ⟨⟨hx0B, hx0sum⟩, ⟨hxtB, hxtsum⟩⟩
          refine ⟨Fin.cons (x0 0) xt, ?_, Prod.ext (by ext i; fin_cases i; rfl) (by ext j; rfl)⟩
          simp only [S, B, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          refine ⟨⟨fun i ↦ ?_, ?_⟩, by rw [Fin.cons_zero]; exact hx0sum⟩
          · induction i using Fin.cases with
            | zero =>
              rw [Fin.cons_zero]
              exact Nat.lt_of_lt_of_le (hx0B 0)
                (Nat.succ_le_succ (Nat.div_le_div hu_le_t le_rfl (Nat.ne_of_gt (hw 0))))
            | succ j =>
              rw [Fin.cons_succ]
              exact Nat.lt_of_lt_of_le (hxtB j)
                (Nat.succ_le_succ (Nat.div_le_div htu_le_t le_rfl (Nat.ne_of_gt (hw j.succ))))
          · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega

/-- Formal generating series $\prod_{i=1}^m (1 - t^{d_i})^{-1}$ in `LaurentSeries ℤ` for
nonzero integer generators `d : Fin m → ℤ`. -/
noncomputable def signedScalarGF {m : ℕ} (d : Fin m → ℤ) : LaurentSeries ℤ :=
  ∏ i : Fin m, invOneSubLaurent (d i)

/-- Definitional expansion of `signedScalarGF`. -/
theorem signedScalarGF_def {m : ℕ} (d : Fin m → ℤ) :
    signedScalarGF d = ∏ i : Fin m, invOneSubLaurent (d i) := rfl

/-- Formal generating series $\prod_{i=1}^m (1 - t^{d_i})^{-1}$ in `LaurentSeries ℤ` for
natural-number generators `d : Fin m → ℕ`. -/
noncomputable def scalarGF {m : ℕ} (d : Fin m → ℕ) : LaurentSeries ℤ :=
  signedScalarGF (fun i ↦ (d i : ℤ))

private theorem coeff_signedScalarGF_eq_zero_of_lt {m : ℕ} {d : Fin m → ℤ}
    (hd : ∀ i, d i ≠ 0) {s : ℤ} (hs : s < ∑ i : Fin m, min 0 (d i)) :
    (signedScalarGF d).coeff s = 0 := by
  induction m generalizing s with
  | zero =>
    simp only [signedScalarGF, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty] at hs ⊢
    rw [HahnSeries.coeff_one]; split_ifs <;> omega
  | succ m ih =>
    rw [signedScalarGF, Fin.prod_univ_succ]
    change (invOneSubLaurent (d 0) * signedScalarGF (Fin.tail d)).coeff s = 0
    rw [Fin.sum_univ_succ] at hs
    change s < min 0 (d 0) + ∑ i : Fin m, min 0 (Fin.tail d i) at hs
    rw [coeff_laurent_mul_eq_sum_Icc
      (fun a ha ↦ coeff_invOneSubLaurent_eq_zero_of_lt (hd 0) ha)
      (fun b hb ↦ ih (d := Fin.tail d) (fun i ↦ hd i.succ) hb) s]
    have hemp : Finset.Icc (min 0 (d 0)) (s - ∑ i : Fin m, min 0 (Fin.tail d i)) = ∅ := by
      ext a; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]

/-- Coefficient extraction for `signedScalarGF`: for nonzero integer generators `d i ≠ 0`,
the $t^s$-coefficient of $\prod_{i=1}^m (1 - t^{d_i})^{-1}$ equals $W(s, \mathbf{d})$. -/
theorem coeff_signedScalarGF {m : ℕ} {d : Fin m → ℤ} (hd : ∀ i, d i ≠ 0) (s : ℤ) :
    (signedScalarGF d).coeff s = signedScalarPartition d s := by
  induction m generalizing s with
  | zero =>
    simp only [signedScalarGF, Finset.univ_eq_empty, Finset.prod_empty, HahnSeries.coeff_one]
    rw [signedScalarPartition_reflection]
    have hfilt : (Finset.univ.filter fun i : Fin 0 ↦ d i < 0) = ∅ := by ext i; exact Fin.elim0 i
    rw [hfilt, Finset.card_empty, pow_zero, one_mul, Finset.sum_empty, add_zero,
      scalarPartition_def, Nat.linearDenumerant_def]
    split_ifs with hs
    · subst hs
      have hset : Nat.linearDenumerantSet (fun i : Fin 0 ↦ (d i).natAbs) 0 = {0} := by
        ext x; simp only [Nat.mem_linearDenumerantSet_iff, Finset.univ_eq_empty, Finset.sum_empty,
          Set.mem_singleton_iff, true_iff]; ext i; exact Fin.elim0 i
      rw [hset, Set.ncard_singleton, Nat.cast_one]
    · have hset : Nat.linearDenumerantSet (fun i : Fin 0 ↦ (d i).natAbs) s = ∅ := by
        ext x; simp only [Nat.mem_linearDenumerantSet_iff, Finset.univ_eq_empty, Finset.sum_empty,
          Set.mem_empty_iff_false, iff_false]; exact Ne.symm hs
      rw [hset, Set.ncard_empty, Nat.cast_zero]
  | succ m ih =>
    rw [signedScalarGF, Fin.prod_univ_succ]
    change (invOneSubLaurent (d 0) * signedScalarGF (Fin.tail d)).coeff s = _
    let B : ℤ := ∑ i : Fin m, min 0 (Fin.tail d i)
    rw [coeff_laurent_mul_eq_sum_Icc
      (fun a ha ↦ coeff_invOneSubLaurent_eq_zero_of_lt (hd 0) ha)
      (fun b hb ↦ coeff_signedScalarGF_eq_zero_of_lt (d := Fin.tail d) (fun i ↦ hd i.succ) hb) s]
    have ih_tail : ∀ s', (signedScalarGF (Fin.tail d)).coeff s' =
        signedScalarPartition (Fin.tail d) s' := fun s' ↦ ih (fun i ↦ hd i.succ) s'
    simp_rw [coeff_invOneSubLaurent (hd 0), ih_tail]
    rw [signedScalarPartition_reflection]
    let negIdx := Finset.univ.filter fun i : Fin (m + 1) ↦ d i < 0
    let negIdxTail := Finset.univ.filter fun i : Fin m ↦ Fin.tail d i < 0
    let neg0 : ℤ := if d 0 < 0 then d 0 else 0
    let negTail : ℤ := ∑ i ∈ negIdxTail, Fin.tail d i
    have hsum_neg : ∑ i ∈ negIdx, d i = neg0 + negTail := by
      simp only [negIdx, neg0, negTail, negIdxTail, Finset.sum_filter, Fin.sum_univ_succ]; rfl
    have hcard_neg : (-1 : ℤ) ^ negIdx.card =
        (if d 0 < 0 then -1 else 1) * (-1 : ℤ) ^ negIdxTail.card := by
      have hcard_eq : negIdx.card = (if d 0 < 0 then 1 else 0) + negIdxTail.card := by
        simp only [negIdx, negIdxTail, Finset.card_filter, Fin.sum_univ_succ]; rfl
      rw [hcard_eq, pow_add]; split_ifs <;> simp
    have hneg0_eq : min 0 (d 0) = neg0 := by dsimp [neg0]; split_ifs <;> omega
    have hneg0_le : neg0 ≤ 0 := by dsimp [neg0]; split_ifs <;> omega
    have hB_le : B ≤ negTail := by
      dsimp [B, negTail, negIdxTail]; rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ ↦ ?_; split_ifs <;> omega
    have hnegTail_le : negTail ≤ 0 := by
      dsimp [negTail, negIdxTail]
      exact Finset.sum_nonpos fun i hi ↦ le_of_lt (Finset.mem_filter.mp hi).2
    have h0_filt : (Finset.univ.filter fun _ : Fin 1 ↦ d 0 < 0) =
        if d 0 < 0 then Finset.univ else ∅ := by
      split_ifs with h
      · exact Finset.filter_true_of_mem fun _ _ ↦ h
      · exact Finset.filter_false_of_mem fun _ _ ↦ h
    have h0_card : (-1 : ℤ) ^ (Finset.univ.filter fun _ : Fin 1 ↦ d 0 < 0).card =
        if d 0 < 0 then -1 else 1 := by rw [h0_filt]; split_ifs <;> simp
    have h0_sum : ∑ _ ∈ Finset.univ.filter (fun _ : Fin 1 ↦ d 0 < 0), d 0 = neg0 := by
      rw [h0_filt]; dsimp [neg0]; split_ifs <;> simp
    let F : ℤ → ℤ := fun u ↦
      (Nat.linearDenumerant (fun _ : Fin 1 ↦ (d 0).natAbs) u : ℤ) *
        (Nat.linearDenumerant (fun i : Fin m ↦ (Fin.tail d i).natAbs)
          (s + neg0 + negTail - u) : ℤ)
    have hterm : ∀ a : ℤ,
        signedScalarPartition (fun _ : Fin 1 ↦ d 0) a *
            signedScalarPartition (Fin.tail d) (s - a) =
          (if d 0 < 0 then -1 else 1) * (-1 : ℤ) ^ negIdxTail.card * F (a + neg0) := by
      intro a
      rw [signedScalarPartition_reflection (fun _ : Fin 1 ↦ d 0) a,
        signedScalarPartition_reflection (Fin.tail d) (s - a), h0_card, h0_sum,
        scalarPartition_def, scalarPartition_def]
      dsimp only [F]
      have harg : s - a + negTail = s + neg0 + negTail - (a + neg0) := by ring
      rw [harg]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, hcard_neg, hsum_neg, ← add_assoc, scalarPartition_def]
    congr 1
    change ∑ a ∈ Finset.Icc (min 0 (d 0)) (s - B), F (a + neg0) =
      (Nat.linearDenumerant (fun k : Fin (m + 1) ↦ (d k).natAbs) (s + neg0 + negTail) : ℤ)
    have hsub : Finset.Icc (-neg0) (s - B) ⊆ Finset.Icc (min 0 (d 0)) (s - B) := by
      intro a ha; rw [Finset.mem_Icc] at ha ⊢; rw [hneg0_eq]; exact ⟨by omega, ha.2⟩
    have htrim : ∑ a ∈ Finset.Icc (-neg0) (s - B), F (a + neg0) =
        ∑ a ∈ Finset.Icc (min 0 (d 0)) (s - B), F (a + neg0) := by
      refine Finset.sum_subset hsub fun a ha hnot ↦ ?_
      rw [Finset.mem_Icc] at ha hnot
      simp only [F, Nat.linearDenumerant_of_neg _ (by omega : a + neg0 < 0),
        Nat.cast_zero, zero_mul]
    have hshift : ∑ a ∈ Finset.Icc (-neg0) (s - B), F (a + neg0) =
        ∑ u ∈ Finset.Icc 0 (s + neg0 - B), F u := by
      refine Finset.sum_nbij (fun a ↦ a + neg0) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro u hu; have hu' := Finset.mem_Icc.mp (Finset.mem_coe.mp hu)
        exact ⟨u - neg0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; ring⟩
    rw [← htrim, hshift]
    have hw_pos : ∀ k : Fin (m + 1), 0 < (d k).natAbs := fun k ↦ Int.natAbs_pos.mpr (hd k)
    exact (linearDenumerant_succ_eq_sum hw_pos (s + neg0 + negTail) le_rfl (by omega)).symm

/-- Coefficient extraction for `scalarGF`: for strictly positive generators `d i > 0`,
the $t^s$-coefficient of $\prod_{i=1}^m (1 - t^{d_i})^{-1}$ equals $W(s, \mathbf{d})$. -/
theorem coeff_scalarGF {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i) (s : ℤ) :
    (scalarGF d).coeff s = (scalarPartition d s : ℤ) := by
  rw [scalarGF, coeff_signedScalarGF (fun i ↦ Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hd i))),
    signedScalarPartition_of_nonneg (fun i ↦ Nat.cast_nonneg _)]
  rfl

end ScalarGeneratingSeries

/-! ### Section 1.2: Double Partition Generating Series in `PowerSeries (LaurentSeries ℤ)` -/

section DoublePartitionGeneratingSeries

/-- Column factor $(1 - x^b y^\beta)^{-1}$ in `PowerSeries (LaurentSeries ℤ)`. -/
noncomputable def colFactorPS (b β : ℕ) : PowerSeries (LaurentSeries ℤ) :=
  if 0 < β then
    PowerSeries.mk fun n ↦ if β ∣ n then laurentMonomial ((n / β : ℕ) * (b : ℤ)) else 0
  else
    PowerSeries.C (invOneSubLaurent (b : ℤ))

/-- Coefficient of `colFactorPS b β` at `y^n` when `0 < β`. -/
theorem coeff_colFactorPS_of_pos {b β : ℕ} (hβ : 0 < β) (n : ℕ) :
    (colFactorPS b β).coeff n =
      if β ∣ n then laurentMonomial ((n / β : ℕ) * (b : ℤ)) else 0 := by
  rw [colFactorPS, ite_eq_left_iff.mpr fun h ↦ absurd hβ h, PowerSeries.coeff_mk]

/-- Coefficient of `colFactorPS b 0` at `y^n`. -/
theorem coeff_colFactorPS_zero (b n : ℕ) :
    (colFactorPS b 0).coeff n = if n = 0 then invOneSubLaurent (b : ℤ) else 0 := by
  rw [colFactorPS, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl 0), PowerSeries.coeff_C]

private theorem coeff_colFactorPS_eq_zero_of_neg {b β : ℕ} (h : 0 < b ∨ 0 < β) (p : ℕ)
    {a : ℤ} (ha : a < 0) :
    ((colFactorPS b β).coeff p).coeff a = 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le β) with rfl | hβ
  · have hb_ne : (b : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (h.resolve_right (by omega)))
    rw [coeff_colFactorPS_zero]
    split_ifs <;> [exact coeff_invOneSubLaurent_eq_zero_of_lt hb_ne (by omega); simp]
  · rw [coeff_colFactorPS_of_pos hβ p]
    split_ifs <;>
      [rw [coeff_laurentMonomial, ite_eq_right_iff.mpr fun h' ↦ by
        simp only [← Nat.cast_mul] at h'; omega]; simp]

/-- Multiplicative inverse identity $(1 - x^b y^\beta) \cdot (1 - x^b y^\beta)^{-1} = 1$ in
`PowerSeries (LaurentSeries ℤ)` whenever `0 < b ∨ 0 < β`. -/
theorem oneSubColFactorPS_mul_colFactorPS {b β : ℕ} (h : 0 < b ∨ 0 < β) :
    (1 - PowerSeries.C (laurentMonomial (b : ℤ)) * PowerSeries.X ^ β) * colFactorPS b β = 1 := by
  rcases eq_or_lt_of_le (Nat.zero_le β) with rfl | hβ
  · have hb_ne : (b : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (h.resolve_right (Nat.lt_irrefl 0)))
    rw [pow_zero, mul_one, ← map_one PowerSeries.C, ← map_sub PowerSeries.C, colFactorPS,
      ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.lt_irrefl 0), ← map_mul PowerSeries.C,
      ← oneSubLaurent_def, oneSubLaurent_mul_invOneSubLaurent hb_ne, map_one]
  · ext n
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, mul_assoc, PowerSeries.coeff_C_mul]
    by_cases hnβ : β ≤ n
    · have hn_split : n = (n - β) + β := (Nat.sub_add_cancel hnβ).symm
      rw [ite_eq_right_iff.mpr fun h' ↦ by omega]
      have hterm : ((PowerSeries.X ^ β * colFactorPS b β).coeff n) =
          (colFactorPS b β).coeff (n - β) := by
        conv_lhs => rw [hn_split]
        exact PowerSeries.coeff_X_pow_mul _ _ _
      rw [hterm, coeff_colFactorPS_of_pos hβ n, coeff_colFactorPS_of_pos hβ (n - β)]
      have hdvd_iff : β ∣ n ↔ β ∣ (n - β) := by
        conv_lhs => rw [hn_split]
        exact Nat.dvd_add_self_right
      by_cases hdvd : β ∣ n
      · have hdiv : n / β = (n - β) / β + 1 := by
          conv_lhs => rw [hn_split]
          exact Nat.add_div_right (n - β) hβ
        have hexp : (b : ℤ) + (((n - β) / β : ℕ) : ℤ) * (b : ℤ) =
            ((n / β : ℕ) : ℤ) * (b : ℤ) := by rw [hdiv]; push_cast; ring
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd hdvd h',
          ite_eq_left_iff.mpr fun h' ↦ absurd (hdvd_iff.mp hdvd) h', ← laurentMonomial_add,
          hexp, sub_self]
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hdvd,
          ite_eq_right_iff.mpr fun h' ↦ absurd (hdvd_iff.mpr h') hdvd, mul_zero, sub_self]
    · have hzero_mul : ((PowerSeries.X ^ β * colFactorPS b β).coeff n) = 0 := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun p q ↦ (PowerSeries.X ^ β).coeff p * (colFactorPS b β).coeff q)]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_range] at hp
        rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h' ↦ by omega, zero_mul]
      rw [hzero_mul, mul_zero, sub_zero, coeff_colFactorPS_of_pos hβ n]
      by_cases hn0 : n = 0
      · subst hn0
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd rfl h',
          ite_eq_left_iff.mpr fun h' ↦ absurd (dvd_zero β) h',
          Nat.zero_div, Nat.cast_zero, zero_mul, laurentMonomial_zero]
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hn0, ite_eq_right_iff.mpr fun h' ↦
          absurd h' (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn0) (not_le.mp hnβ))]

/-- Formal bivariate generating series $G(\mathbf{t}, \mathbf{D}) = \prod_{i=1}^m
(1 - x^{b_i} y^{\beta_i})^{-1}$ in `PowerSeries (LaurentSeries ℤ)`. -/
noncomputable def doublePartitionGF {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) :
    PowerSeries (LaurentSeries ℤ) :=
  ∏ i : Fin m, colFactorPS (D 0 i) (D 1 i)

/-- Definitional expansion of `doublePartitionGF`. -/
theorem doublePartitionGF_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) :
    doublePartitionGF D = ∏ i : Fin m, colFactorPS (D 0 i) (D 1 i) := rfl

private theorem coeff_doublePartitionGF_eq_zero_of_neg {m : ℕ} {D : Matrix (Fin 2) (Fin m) ℕ}
    (hcol : ∀ i, 0 < D 0 i ∨ 0 < D 1 i) (ρ : ℕ) {r : ℤ} (hr : r < 0) :
    ((doublePartitionGF D).coeff ρ).coeff r = 0 := by
  induction m generalizing ρ r with
  | zero =>
    simp only [doublePartitionGF, Finset.univ_eq_empty, Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> [rw [HahnSeries.coeff_one]; simp]
    split_ifs <;> omega
  | succ m ih =>
    rw [doublePartitionGF, Fin.prod_univ_succ]
    change ((colFactorPS (D 0 0) (D 1 0) *
      doublePartitionGF (Matrix.submatrix D id Fin.succ)).coeff ρ).coeff r = 0
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun p q ↦ (colFactorPS (D 0 0) (D 1 0)).coeff p *
        (doublePartitionGF (Matrix.submatrix D id Fin.succ)).coeff q), HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [coeff_laurent_mul_eq_sum_Icc
      (fun a ha ↦ coeff_colFactorPS_eq_zero_of_neg (hcol 0) p ha)
      (fun b hb ↦ ih (fun i ↦ hcol i.succ) (ρ - p) hb) r,
      Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private theorem coeff_colFactorPS_eq_card_filter {b β : ℕ} (h : 0 < b ∨ 0 < β) (p : ℕ) (u : ℤ)
    (B : ℕ) (hB : p + u.toNat < B) :
    ((colFactorPS b β).coeff p).coeff u =
      (((Finset.range B).filter fun x₀ ↦ β * x₀ = p ∧ (b : ℤ) * (x₀ : ℤ) = u).card : ℤ) := by
  rcases eq_or_lt_of_le (Nat.zero_le β) with rfl | hβ
  · have hb : 0 < b := h.resolve_right (by omega)
    have hb_ne : (b : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
    rw [coeff_colFactorPS_zero]
    by_cases hp0 : p = 0
    · subst hp0
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd rfl h', coeff_invOneSubLaurent hb_ne,
        signedScalarPartition_of_nonneg (fun _ ↦ Nat.cast_nonneg _)]
      rcases lt_or_ge u 0 with hu | hu
      · rw [scalarPartition_of_neg _ hu, Nat.cast_zero]
        refine (Nat.cast_eq_zero.mpr (Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun x₀ _ h' ↦ ?_))).symm
        have hnn : (0 : ℤ) ≤ (b : ℤ) * (x₀ : ℤ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        omega
      · simp only [Int.toNat_natCast]
        rw [scalarPartition_def, Nat.linearDenumerant_eq_card_filter (fun _ ↦ hb) hu]
        congr 1
        refine Finset.card_bij (fun x _ ↦ x 0) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
            Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hx ⊢
          have h1 : b * x 0 = u.toNat := by
            have h2 : ((b * x 0 : ℕ) : ℤ) = (u.toNat : ℤ) := by
              push_cast; rw [hx.2, Int.toNat_of_nonneg hu]
            exact Nat.cast_inj.mp h2
          have hle : x 0 ≤ u.toNat := Nat.le_trans (Nat.le_mul_of_pos_left (x 0) hb) (by omega)
          exact ⟨Nat.lt_of_le_of_lt hle (by omega), zero_mul (x 0), hx.2⟩
        · intro x _ y _ hxy; ext i; fin_cases i; exact hxy
        · intro x₀ hx₀
          simp only [Finset.mem_filter, Finset.mem_range] at hx₀
          refine ⟨fun _ ↦ x₀, ?_, rfl⟩
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
            Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
          have h1 : b * x₀ = u.toNat := by
            have h2 : ((b * x₀ : ℕ) : ℤ) = (u.toNat : ℤ) := by
              push_cast; rw [hx₀.2.2, Int.toNat_of_nonneg hu]
            exact Nat.cast_inj.mp h2
          have h1' : x₀ * b ≤ u.toNat := by linarith [mul_comm b x₀]
          exact ⟨fun _ ↦ Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hb).mpr h1'), hx₀.2.2⟩
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hp0, HahnSeries.coeff_zero]
      refine (Nat.cast_eq_zero.mpr (Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun x₀ _ h' ↦ ?_))).symm
      simp only [zero_mul] at h'; exact hp0 h'.1.symm
  · rw [coeff_colFactorPS_of_pos hβ p]
    by_cases hdvd : β ∣ p
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hdvd h', coeff_laurentMonomial]
      by_cases hexp : u = ((p / β : ℕ) : ℤ) * (b : ℤ)
      · have hsing : ((Finset.range B).filter fun x₀ ↦ β * x₀ = p ∧ (b : ℤ) * (x₀ : ℤ) = u) =
            {p / β} := by
          ext x₀
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          refine ⟨fun ⟨_, hp_eq, _⟩ ↦ Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hβ) hp_eq,
            fun hx ↦ ?_⟩
          subst hx; have hdiv_le : p / β ≤ p := Nat.div_le_self p β
          refine ⟨Nat.lt_of_le_of_lt hdiv_le (by omega), Nat.mul_div_cancel' hdvd, ?_⟩
          linarith [mul_comm (((p / β : ℕ) : ℤ)) (b : ℤ)]
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd hexp h', hsing, Finset.card_singleton, Nat.cast_one]
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hexp]
        refine (Nat.cast_eq_zero.mpr (Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun x₀ _ ⟨hp_eq, hu_eq⟩ ↦ ?_))).symm
        have hx0 : x₀ = p / β := Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hβ) hp_eq
        subst hx0; apply hexp; linarith [mul_comm (((p / β : ℕ) : ℤ)) (b : ℤ)]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hdvd, HahnSeries.coeff_zero]
      refine (Nat.cast_eq_zero.mpr (Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun x₀ _ ⟨hp_eq, _⟩ ↦ hdvd ⟨x₀, hp_eq.symm⟩))).symm

private theorem doublePartition_eq_card_filter {m : ℕ} {D : Matrix (Fin 2) (Fin m) ℕ}
    (hcol : ∀ i, 0 < D 0 i ∨ 0 < D 1 i) {r : ℤ} (hr : 0 ≤ r) (ρ : ℕ) (B : ℕ)
    (hB : r.toNat + ρ < B) :
    doublePartition D ![r, (ρ : ℤ)] =
      ((Fintype.piFinset fun _ : Fin m ↦ Finset.range B).filter
        fun x ↦ ∀ k : Fin 2, ∑ i, (D k i : ℤ) * (x i : ℤ) = ![r, (ρ : ℤ)] k).card := by
  rw [doublePartition_def, vectorPartition_def]
  have heq : vectorPartitionSet D ![r, (ρ : ℤ)] =
      ↑((Fintype.piFinset fun _ : Fin m ↦ Finset.range B).filter
        fun x ↦ ∀ k : Fin 2, ∑ i, (D k i : ℤ) * (x i : ℤ) = ![r, (ρ : ℤ)] k) := by
    ext x
    simp only [mem_vectorPartitionSet_iff, Finset.mem_coe, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun hx ↦ ⟨fun i ↦ ?_, hx⟩, fun h ↦ h.2⟩
    rcases hcol i with h0 | h1
    · have hx0 := hx 0; simp only [Matrix.cons_val_zero] at hx0
      have hle : (D 0 i : ℤ) * (x i : ℤ) ≤ r := hx0 ▸ Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ i)
      have hle_nat : D 0 i * x i ≤ r.toNat := by
        rw [← Int.toNat_of_nonneg hr] at hle; exact_mod_cast hle
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left (x i) h0) hle_nat) (by omega)
    · have hx1 := hx 1; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx1
      have hle : (D 1 i : ℤ) * (x i : ℤ) ≤ (ρ : ℤ) := hx1 ▸ Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ i)
      have hle_nat : D 1 i * x i ≤ ρ := by exact_mod_cast hle
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left (x i) h1) hle_nat) (by omega)
  rw [heq, Set.ncard_coe_finset]

/-- Coefficient extraction for `doublePartitionGF`: the $x^r y^\rho$-coefficient of
$\prod_{i=1}^m (1 - x^{b_i} y^{\beta_i})^{-1}$ equals the double partition function
$W((r, \rho)^T, \mathbf{D})$. -/
theorem coeff_doublePartitionGF {m : ℕ} {D : Matrix (Fin 2) (Fin m) ℕ}
    (hcol : ∀ i, 0 < D 0 i ∨ 0 < D 1 i) (r : ℤ) (ρ : ℕ) :
    ((doublePartitionGF D).coeff ρ).coeff r = (doublePartition D ![r, (ρ : ℤ)] : ℤ) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [coeff_doublePartitionGF_eq_zero_of_neg hcol ρ hr, doublePartition_def,
      vectorPartition_of_neg D (k := 0) hr, Nat.cast_zero]
  · induction m generalizing r ρ with
    | zero =>
      simp only [doublePartitionGF, Finset.univ_eq_empty, Finset.prod_empty, PowerSeries.coeff_one]
      rw [doublePartition_def, vectorPartition_def]
      split_ifs with hρ
      · subst hρ; simp only [Nat.cast_zero]; rw [HahnSeries.coeff_one]
        split_ifs with hr0
        · subst hr0
          have hset : vectorPartitionSet D ![0, 0] = {0} := by
            ext x; simp only [mem_vectorPartitionSet_iff, Finset.univ_eq_empty, Finset.sum_empty,
              Set.mem_singleton_iff]
            exact ⟨fun _ ↦ by ext i; exact Fin.elim0 i, fun _ k ↦ by fin_cases k <;> rfl⟩
          rw [hset, Set.ncard_singleton, Nat.cast_one]
        · have hset : vectorPartitionSet D ![r, 0] = ∅ := by
            ext x; simp only [mem_vectorPartitionSet_iff, Finset.univ_eq_empty, Finset.sum_empty,
              Set.mem_empty_iff_false, iff_false]
            intro h; have h0 := h 0; simp at h0; exact hr0 h0.symm
          rw [hset, Set.ncard_empty, Nat.cast_zero]
      · rw [HahnSeries.coeff_zero]
        have hset : vectorPartitionSet D ![r, (ρ : ℤ)] = ∅ := by
          ext x; simp only [mem_vectorPartitionSet_iff, Finset.univ_eq_empty, Finset.sum_empty,
            Set.mem_empty_iff_false, iff_false]
          intro h; have h1 := h 1; simp only [Matrix.cons_val_one] at h1
          exact hρ (Nat.cast_inj.mp h1.symm)
        rw [hset, Set.ncard_empty, Nat.cast_zero]
    | succ m ih =>
      let b0 : ℕ := D 0 0; let β0 : ℕ := D 1 0
      let D' : Matrix (Fin 2) (Fin m) ℕ := Matrix.submatrix D id Fin.succ
      have hcol' : ∀ i, 0 < D' 0 i ∨ 0 < D' 1 i := fun i ↦ hcol i.succ
      let B : ℕ := r.toNat + ρ + 1
      rw [doublePartitionGF, Fin.prod_univ_succ]
      change ((colFactorPS b0 β0 * doublePartitionGF D').coeff ρ).coeff r =
        (doublePartition D ![r, (ρ : ℤ)] : ℤ)
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun p q ↦ (colFactorPS b0 β0).coeff p * (doublePartitionGF D').coeff q),
        HahnSeries.coeff_sum, Finset.sum_congr rfl fun p _ ↦ coeff_laurent_mul_eq_sum_Icc
          (fun a ha ↦ coeff_colFactorPS_eq_zero_of_neg (hcol 0) _ ha)
          (fun b hb ↦ coeff_doublePartitionGF_eq_zero_of_neg (D := D') hcol' _ hb) r]
      simp only [sub_zero]
      have hterm : ∀ p ∈ Finset.range (ρ + 1), ∀ u ∈ Finset.Icc 0 r,
          ((colFactorPS b0 β0).coeff p).coeff u *
              ((doublePartitionGF D').coeff (ρ - p)).coeff (r - u) =
            ((((Finset.range B).filter fun x₀ ↦ β0 * x₀ = p ∧ (b0 : ℤ) * (x₀ : ℤ) = u).card *
              ((Fintype.piFinset fun _ : Fin m ↦ Finset.range B).filter
                fun xt ↦ ∀ k : Fin 2, ∑ i, (D' k i : ℤ) * (xt i : ℤ) =
                  ![r - u, ((ρ - p : ℕ) : ℤ)] k).card : ℕ) : ℤ) := by
        intro p hp u hu; rw [Finset.mem_range] at hp; rw [Finset.mem_Icc] at hu
        have hu_toNat : u.toNat ≤ r.toNat := by
          have hu2 := hu.2; rw [← Int.toNat_of_nonneg hu.1, ← Int.toNat_of_nonneg hr] at hu2
          exact_mod_cast hu2
        rw [coeff_colFactorPS_eq_card_filter (hcol 0) p u B (by omega),
          ih hcol' (r - u) (ρ - p) (by omega),
          doublePartition_eq_card_filter hcol' (by omega) (ρ - p) B (by omega), Nat.cast_mul]
      let S := (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range B).filter
        fun x ↦ ∀ k : Fin 2, ∑ i, (D k i : ℤ) * (x i : ℤ) = ![r, (ρ : ℤ)] k
      rw [Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl (hterm p hp),
        doublePartition_eq_card_filter hcol hr ρ B (by omega)]
      simp_rw [← Nat.cast_sum]; rw [Nat.cast_inj, ← Finset.sum_product']
      change _ = S.card
      have hmaps : ∀ x ∈ S, (β0 * x 0, (b0 : ℤ) * (x 0 : ℤ)) ∈
          Finset.range (ρ + 1) ×ˢ Finset.Icc 0 r := by
        intro x hx; rw [Finset.mem_filter] at hx
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
        have hx0 := hx.2 0; have hx1 := hx.2 1; rw [Fin.sum_univ_succ] at hx0 hx1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx0 hx1
        have h0_nn : (0 : ℤ) ≤ (b0 : ℤ) * (x 0 : ℤ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h0_tail : (0 : ℤ) ≤ ∑ i : Fin m, (D 0 i.succ : ℤ) * (x i.succ : ℤ) :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h1_tail : (0 : ℤ) ≤ ∑ i : Fin m, (D 1 i.succ : ℤ) * (x i.succ : ℤ) :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        dsimp only [b0, β0]; exact ⟨by omega, h0_nn, by omega⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun ⟨p, u⟩ hpu ↦ ?_
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hpu; rw [← Finset.card_product]
      symm; refine Finset.card_bij (fun x _ ↦ (x 0, Fin.tail x)) ?_ ?_ ?_
      · intro x hx
        simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_product, Prod.mk.injEq] at hx ⊢
        rcases hx with ⟨⟨hxB, hxsum⟩, hp_eq, hu_eq⟩
        refine ⟨⟨hxB 0, hp_eq, hu_eq⟩, ⟨fun i ↦ hxB i.succ, fun k ↦ ?_⟩⟩
        have hxk := hxsum k; rw [Fin.sum_univ_succ] at hxk
        fin_cases k
        · simp only [D', Matrix.submatrix_apply, id_eq] at hxk ⊢
          change ∑ i : Fin m, (D 0 i.succ : ℤ) * (x i.succ : ℤ) = r - u
          change (b0 : ℤ) * (x 0 : ℤ) + ∑ i : Fin m, (D 0 i.succ : ℤ) * (x i.succ : ℤ) = r at hxk
          omega
        · simp only [D', Matrix.submatrix_apply, id_eq] at hxk ⊢
          change ∑ i : Fin m, (D 1 i.succ : ℤ) * (x i.succ : ℤ) = ((ρ - p : ℕ) : ℤ)
          change (β0 : ℤ) * (x 0 : ℤ) +
            ∑ i : Fin m, (D 1 i.succ : ℤ) * (x i.succ : ℤ) = (ρ : ℤ) at hxk
          have hp_le : p ≤ ρ := by omega
          have hsub_cast : ((ρ - p : ℕ) : ℤ) = (ρ : ℤ) - (p : ℤ) := Nat.cast_sub hp_le
          omega
      · intro x _ y _ hxy
        ext i; refine Fin.cases (Prod.mk.inj hxy).1 (fun j ↦ congrFun (Prod.mk.inj hxy).2 j) i
      · intro ⟨x0, xt⟩ hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range,
          Fintype.mem_piFinset] at hp
        rcases hp with ⟨⟨hx0B, hp_eq, hu_eq⟩, ⟨hxtB, hxtsum⟩⟩
        refine ⟨Fin.cons x0 xt, ?_, Prod.ext rfl (by ext j; rfl)⟩
        simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Prod.mk.injEq]
        refine ⟨⟨fun i ↦ ?_, fun k ↦ ?_⟩, by simpa using hp_eq, by simpa using hu_eq⟩
        · induction i using Fin.cases with | zero => exact hx0B | succ j => exact hxtB j
        · rw [Fin.sum_univ_succ]; have hxtk := hxtsum k; fin_cases k
          · simp only [D', Matrix.submatrix_apply, id_eq, Fin.cons_zero, Fin.cons_succ] at hxtk ⊢
            change (b0 : ℤ) * (x0 : ℤ) + ∑ i : Fin m, (D' 0 i : ℤ) * (xt i : ℤ) = r
            change ∑ i : Fin m, (D' 0 i : ℤ) * (xt i : ℤ) = r - u at hxtk
            omega
          · simp only [D', Matrix.submatrix_apply, id_eq, Fin.cons_zero, Fin.cons_succ] at hxtk ⊢
            change (β0 : ℤ) * (x0 : ℤ) + ∑ i : Fin m, (D' 1 i : ℤ) * (xt i : ℤ) = (ρ : ℤ)
            change ∑ i : Fin m, (D' 1 i : ℤ) * (xt i : ℤ) = ((ρ - p : ℕ) : ℤ) at hxtk
            have hp_le : p ≤ ρ := by omega
            have hsub_cast : ((ρ - p : ℕ) : ℤ) = (ρ : ℤ) - (p : ℤ) := Nat.cast_sub hp_le
            omega

end DoublePartitionGeneratingSeries

end Papers.arxiv_2310_00538
