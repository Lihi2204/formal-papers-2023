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
# Monic Reciprocal Polynomials and Duals of Constacyclic Codes (`arXiv:2303.06287v1`, Section 2)

This module formalizes the degree, Hamming weight, and divisibility properties of monic reciprocal
polynomials together with the generator polynomial and constacyclicity of the Euclidean dual of a
constacyclic code, following Section 2 of Weijun Fang, Fang-Wei Fu, Bin Chen, and Shu-Tao Xia,
*Singleton-Optimal LRCs and Perfect LRCs via Cyclic and Constacyclic Codes* (`arXiv:2303.06287v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_06287.natDegree_monicReciprocal_eq`,
  `Papers.arxiv_2303_06287.card_support_monicReciprocal_eq`,
  `Papers.arxiv_2303_06287.hammingNorm_polyToCodeword_monicReciprocal`,
  `Papers.arxiv_2303_06287.dvd_iff_monicReciprocal_dvd`
* `Papers.arxiv_2303_06287.euclideanDual_cyclicCodeOfGenPoly_constacyclic_of_mul_eq`,
  `Papers.arxiv_2303_06287.euclideanDual_cyclicCodeOfGenPoly_constacyclic`,
  `Papers.arxiv_2303_06287.isConstacyclicCode_inv_euclideanDual`

## Source correspondence

* Section 2, Lemma 1 (`\label{lem1}`, lines 146–152):
  `natDegree_monicReciprocal_eq`, `card_support_monicReciprocal_eq`,
  `hammingNorm_polyToCodeword_monicReciprocal`, and `dvd_iff_monicReciprocal_dvd`.
* Section 2, Lemma 2 (`\label{lem2}`, lines 157–159):
  `euclideanDual_cyclicCodeOfGenPoly_constacyclic_of_mul_eq`,
  `euclideanDual_cyclicCodeOfGenPoly_constacyclic`, and `isConstacyclicCode_inv_euclideanDual`.
-/

public section

namespace Papers.arxiv_2303_06287

open Finset Polynomial TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

/-! ### Degree, Weight, and Divisibility of Monic Reciprocal Polynomials -/

section MonicReciprocalProps

variable {F : Type*} [Field F]

/-- Any polynomial `f : F[X]` with nonzero constant coefficient is nonzero. -/
theorem ne_zero_of_coeff_zero_ne_zero {f : F[X]} (hf0 : f.coeff 0 ≠ 0) : f ≠ 0 := by
  rintro rfl
  exact hf0 (coeff_zero 0)

/-- If `f.coeff 0 ≠ 0`, then `f.reverse.natDegree = f.natDegree`. -/
theorem natDegree_reverse_of_coeff_zero_ne_zero {f : F[X]} (hf0 : f.coeff 0 ≠ 0) :
    f.reverse.natDegree = f.natDegree := by
  rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (.inr hf0),
    Nat.sub_zero]

/-- If `f.coeff 0 ≠ 0`, then `f.reverse.reverse = f`. -/
theorem reverse_reverse_of_coeff_zero_ne_zero {f : F[X]} (hf0 : f.coeff 0 ≠ 0) :
    f.reverse.reverse = f := by
  ext k
  rw [coeff_reverse, coeff_reverse, natDegree_reverse_of_coeff_zero_ne_zero hf0, revAt_invol]

/-- For any polynomial `f : F[X]` with `f.coeff 0 ≠ 0`, `(monicReciprocal f).natDegree` equals
`f.natDegree`. -/
@[simp, grind =]
theorem natDegree_monicReciprocal_eq {f : F[X]} (hf0 : f.coeff 0 ≠ 0) :
    (monicReciprocal f).natDegree = f.natDegree := by
  rw [monicReciprocal_def, natDegree_C_mul (inv_ne_zero hf0),
    natDegree_reverse_of_coeff_zero_ne_zero hf0]

/-- For any polynomial `f : F[X]`, `f.reverse.support.card = f.support.card`. -/
theorem card_support_reverse (f : F[X]) :
    f.reverse.support.card = f.support.card := by
  classical
  refine Finset.card_bij (fun i _ ↦ revAt f.natDegree i)
    (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun j hj ↦ ?_)
  · rw [mem_support_iff] at hi ⊢
    rwa [← coeff_reverse]
  · simpa using congrArg (revAt f.natDegree) h
  · refine ⟨revAt f.natDegree j, ?_, revAt_invol⟩
    rw [mem_support_iff, coeff_reverse, revAt_invol]
    exact mem_support_iff.mp hj

/-- For any polynomial `f : F[X]` with `f.coeff 0 ≠ 0`, `monicReciprocal f` has the same number of
nonzero coefficients as `f`. -/
@[simp, grind =]
theorem card_support_monicReciprocal_eq {f : F[X]} (hf0 : f.coeff 0 ≠ 0) :
    (monicReciprocal f).support.card = f.support.card := by
  have hsupp : (monicReciprocal f).support = f.reverse.support := by
    ext i
    rw [mem_support_iff, mem_support_iff, monicReciprocal_def, coeff_C_mul,
      mul_ne_zero_iff_left (inv_ne_zero hf0)]
  rw [hsupp, card_support_reverse]

/-- For any polynomial `p : F[X]` with `p.natDegree < n`, the Hamming weight of
`polyToCodeword n p` equals `p.support.card`. -/
theorem hammingNorm_polyToCodeword_eq_card_support [DecidableEq F] {n : ℕ} {p : F[X]}
    (hp : p.natDegree < n) :
    hammingNorm (polyToCodeword n p) = p.support.card := by
  by_cases hp0 : p = 0
  · subst hp0
    have hpc : polyToCodeword n (0 : F[X]) = 0 := map_zero _
    rw [hpc, support_zero, Finset.card_empty, hammingNorm_zero]
  · have hlt : p.degree < (n : WithBot ℕ) := by
      rw [degree_eq_natDegree hp0]
      exact_mod_cast hp
    have hcp : codewordToPoly (polyToCodeword n p) = p :=
      codewordToPoly_polyToCodeword_of_degree_lt hlt
    conv_rhs => rw [← hcp]
    rw [← card_wordSupport]
    refine Finset.card_bij (fun (i : Fin n) _ ↦ (i : ℕ))
      (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
    · rw [mem_wordSupport] at hi
      rw [mem_support_iff, coeff_codewordToPoly]
      exact hi
    · have hjn : j < n := by
        by_contra! hge
        exact (mem_support_iff.mp hj) (coeff_codewordToPoly_of_ge _ hge)
      refine ⟨⟨j, hjn⟩, ?_, rfl⟩
      rw [mem_wordSupport]
      have hcj := mem_support_iff.mp hj
      rw [coeff_codewordToPoly (polyToCodeword n p) ⟨j, hjn⟩] at hcj
      exact hcj

/-- When `f.coeff 0 ≠ 0` and `f.natDegree < n`, the length-`n` codeword associated to
`monicReciprocal f` has the same Hamming weight as that of `f`. -/
theorem hammingNorm_polyToCodeword_monicReciprocal [DecidableEq F] {n : ℕ} {f : F[X]}
    (hf0 : f.coeff 0 ≠ 0) (hdeg : f.natDegree < n) :
    hammingNorm (polyToCodeword n (monicReciprocal f)) = hammingNorm (polyToCodeword n f) := by
  have hdeg_rev : (monicReciprocal f).natDegree < n := by
    rwa [natDegree_monicReciprocal_eq hf0]
  rw [hammingNorm_polyToCodeword_eq_card_support hdeg_rev,
    hammingNorm_polyToCodeword_eq_card_support hdeg, card_support_monicReciprocal_eq hf0]

private lemma C_inv_mul_dvd_iff {c : F} (hc : c ≠ 0) (a b : F[X]) :
    C c⁻¹ * a ∣ b ↔ a ∣ b := by
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨C c⁻¹ * q, by rw [hq]; ring⟩,
    fun ⟨q, hq⟩ ↦ ⟨C c * q, ?_⟩⟩
  calc
    b = (C c⁻¹ * C c) * (a * q) := by
      rw [← C.map_mul, inv_mul_cancel₀ hc, map_one, one_mul, hq]
    _ = C c⁻¹ * a * (C c * q) := by ring

private lemma dvd_C_inv_mul_iff {c : F} (hc : c ≠ 0) (a b : F[X]) :
    a ∣ C c⁻¹ * b ↔ a ∣ b := by
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨C c * q, ?_⟩,
    fun ⟨q, hq⟩ ↦ ⟨C c⁻¹ * q, by rw [hq]; ring⟩⟩
  calc
    b = C c * (C c⁻¹ * b) := by
      rw [← mul_assoc, ← C.map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    _ = a * (C c * q) := by rw [hq]; ring

/-- For any polynomials `f₁, f : F[X]` with `f₁.coeff 0 ≠ 0` and `f.coeff 0 ≠ 0`, `f₁ ∣ f` holds
if and only if `monicReciprocal f₁ ∣ monicReciprocal f`. -/
theorem dvd_iff_monicReciprocal_dvd {f₁ f : F[X]} (hf₁0 : f₁.coeff 0 ≠ 0) (hf0 : f.coeff 0 ≠ 0) :
    f₁ ∣ f ↔ monicReciprocal f₁ ∣ monicReciprocal f := by
  rw [monicReciprocal_def, monicReciprocal_def, dvd_C_inv_mul_iff hf0, C_inv_mul_dvd_iff hf₁0]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q.reverse, by rw [hq, reverse_mul_of_domain]⟩,
    fun ⟨q, hq⟩ ↦ ⟨q.reverse, ?_⟩⟩
  rw [← reverse_reverse_of_coeff_zero_ne_zero hf0, hq, reverse_mul_of_domain,
    reverse_reverse_of_coeff_zero_ne_zero hf₁0]

end MonicReciprocalProps

/-! ### Euclidean Dual of a Constacyclic Code -/

section ConstacyclicDual

variable {F : Type*} [Field F]

/-- Every divisor of `X ^ n - C (μ : F)` with `μ : Fˣ` and `n ≠ 0` has nonzero constant term. -/
theorem coeff_zero_ne_zero_of_dvd_X_pow_sub_C {n : ℕ} [NeZero n] {μ : Fˣ} {f : F[X]}
    (hf : f ∣ X ^ n - C (μ : F)) : f.coeff 0 ≠ 0 := by
  rcases hf with ⟨g, hg⟩
  intro h0
  have hev := congrArg (fun p : F[X] ↦ p.coeff 0) hg
  have hXn0 : (X ^ n : F[X]).coeff 0 = 0 := by
    rw [coeff_X_pow]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (NeZero.ne n)
  rw [coeff_sub, hXn0, coeff_C_zero, zero_sub, mul_coeff_zero, h0, zero_mul] at hev
  exact μ.ne_zero (neg_eq_zero.mp hev)

/-- Every divisor of `X ^ n - C c` with `n ≠ 0` is nonzero. -/
theorem ne_zero_of_dvd_X_pow_sub_C {n : ℕ} [NeZero n] {c : F} {f : F[X]}
    (hf : f ∣ X ^ n - C c) : f ≠ 0 := by
  rintro rfl
  exact (monic_X_pow_sub_C c (NeZero.ne n)).ne_zero (zero_dvd_iff.mp hf)

/-- Reciprocal identity `(X ^ n - C μ).reverse = -C μ * (X ^ n - C μ⁻¹)` for any unit `μ : Fˣ`. -/
theorem reverse_X_pow_sub_C {n : ℕ} (μ : Fˣ) :
    (X ^ n - C (μ : F) : F[X]).reverse =
      -C (μ : F) * (X ^ n - C ((μ⁻¹ : Fˣ) : F)) := by
  have hsub : (X ^ n - C (μ : F) : F[X]) = X ^ n + C (-(μ : F)) := by
    rw [map_neg, sub_eq_add_neg]
  have hrev_pow : (X ^ n : F[X]).reverse = 1 := by
    rw [← one_mul (X ^ n : F[X]), reverse_mul_X_pow, ← C_1, reverse_C, C_1]
  rw [hsub, reverse_add_C, hrev_pow, natDegree_X_pow, map_neg]
  have hmul : C (μ : F) * C ((μ⁻¹ : Fˣ) : F) = 1 := by
    rw [← C.map_mul, Units.mul_inv, map_one]
  calc
    (1 : F[X]) + -C (μ : F) * X ^ n =
        C (μ : F) * C ((μ⁻¹ : Fˣ) : F) + -C (μ : F) * X ^ n := by
      rw [hmul]
    _ = -C (μ : F) * (X ^ n - C ((μ⁻¹ : Fˣ) : F)) := by ring

/-- If `h * g = X ^ n - C μ` for a unit `μ : Fˣ`, then `h.reverse ∣ X ^ n - C μ⁻¹`. -/
theorem reverse_dvd_X_pow_sub_C_inv {n : ℕ} {μ : Fˣ} {h g : F[X]}
    (hhg : h * g = X ^ n - C (μ : F)) :
    h.reverse ∣ X ^ n - C ((μ⁻¹ : Fˣ) : F) := by
  refine ⟨-C ((μ⁻¹ : Fˣ) : F) * g.reverse, ?_⟩
  have hrev := congrArg Polynomial.reverse hhg
  rw [reverse_mul_of_domain, reverse_X_pow_sub_C] at hrev
  have hmul : C ((μ⁻¹ : Fˣ) : F) * C (μ : F) = 1 := by
    rw [← C.map_mul, Units.inv_mul, map_one]
  calc
    X ^ n - C ((μ⁻¹ : Fˣ) : F) =
        -C ((μ⁻¹ : Fˣ) : F) * (-C (μ : F) * (X ^ n - C ((μ⁻¹ : Fˣ) : F))) := by
      calc
        X ^ n - C ((μ⁻¹ : Fˣ) : F) =
            (C ((μ⁻¹ : Fˣ) : F) * C (μ : F)) * (X ^ n - C ((μ⁻¹ : Fˣ) : F)) := by
          rw [hmul, one_mul]
        _ = -C ((μ⁻¹ : Fˣ) : F) * (-C (μ : F) * (X ^ n - C ((μ⁻¹ : Fˣ) : F))) := by ring
    _ = -C ((μ⁻¹ : Fˣ) : F) * (h.reverse * g.reverse) := by rw [← hrev]
    _ = h.reverse * (-C ((μ⁻¹ : Fˣ) : F) * g.reverse) := by ring

/-- If `h * g = X ^ n - C μ` with `μ : Fˣ` and `n ≠ 0`, then `monicReciprocal h ∣ X ^ n - C μ⁻¹`.
-/
theorem monicReciprocal_dvd_X_pow_sub_C_inv {n : ℕ} [NeZero n] {μ : Fˣ} {h g : F[X]}
    (hhg : h * g = X ^ n - C (μ : F)) :
    monicReciprocal h ∣ X ^ n - C ((μ⁻¹ : Fˣ) : F) := by
  have hh0 : h.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd_X_pow_sub_C ⟨g, hhg.symm⟩
  rw [monicReciprocal_def, C_inv_mul_dvd_iff hh0]
  exact reverse_dvd_X_pow_sub_C_inv hhg

private lemma reflect_eq_reverse_mul_X_pow {N : ℕ} {p : F[X]} (hp : p.natDegree ≤ N) :
    Polynomial.reflect N p = p.reverse * X ^ (N - p.natDegree) := by
  ext m
  rw [coeff_reflect, coeff_mul_X_pow']
  split_ifs with hm
  · rw [coeff_reverse]
    by_cases hmN : m ≤ N
    · rw [revAt_le hmN, revAt_le (by omega)]; congr 1; omega
    · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hmN), revAt_eq_self_of_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · have hmN : m ≤ N := by omega
    rw [revAt_le hmN, coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma coeff_mul_reflect_eq_dotProduct {n : ℕ} [NeZero n] (x y : Fin n → F) :
    (codewordToPoly x * Polynomial.reflect (n - 1) (codewordToPoly y)).coeff (n - 1) = x ⬝ᵥ y := by
  have hsucc : (n - 1).succ = n := Nat.succ_pred_eq_of_pos (NeZero.pos n)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (codewordToPoly x).coeff i *
      (Polynomial.reflect (n - 1) (codewordToPoly y)).coeff j),
    hsucc, dotProduct, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrev : revAt (n - 1) (n - 1 - (i : ℕ)) = (i : ℕ) := by
    rw [revAt_le (Nat.sub_le _ _)]; omega
  rw [coeff_codewordToPoly, coeff_reflect, hrev, coeff_codewordToPoly]

/-- If `μ : Fˣ`, `n ≠ 0`, and `h * g = X ^ n - C μ`, then the Euclidean dual of
`cyclicCodeOfGenPoly n g` equals `cyclicCodeOfGenPoly n (monicReciprocal h)`. -/
theorem euclideanDual_cyclicCodeOfGenPoly_constacyclic_of_mul_eq {n : ℕ} [NeZero n] {μ : Fˣ}
    {h g : F[X]} (hhg : h * g = X ^ n - C (μ : F)) :
    Submodule.euclideanDual (cyclicCodeOfGenPoly n g) =
      cyclicCodeOfGenPoly n (monicReciprocal h) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hh_dvd : h ∣ X ^ n - C (μ : F) := ⟨g, hhg.symm⟩
  have hg_dvd : g ∣ X ^ n - C (μ : F) := ⟨h, by rw [← hhg, mul_comm]⟩
  have hh0 : h.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd_X_pow_sub_C hh_dvd
  have hh_ne : h ≠ 0 := ne_zero_of_coeff_zero_ne_zero hh0
  have hg_ne : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hg_dvd
  have hgen_eq : cyclicCodeOfGenPoly n (monicReciprocal h) = cyclicCodeOfGenPoly n h.reverse := by
    rw [monicReciprocal_def]
    exact cyclicCodeOfGenPoly_C_mul_unit n (Units.mk0 (h.coeff 0)⁻¹ (inv_ne_zero hh0)) h.reverse
  rw [hgen_eq]
  have hhrev_dvd : h.reverse ∣ X ^ n - C ((μ⁻¹ : Fˣ) : F) := reverse_dvd_X_pow_sub_C_inv hhg
  have hle : cyclicCodeOfGenPoly n h.reverse ≤
      Submodule.euclideanDual (cyclicCodeOfGenPoly n g) := by
    intro y hy
    rw [Submodule.mem_euclideanDual]
    intro x hx
    rw [← coeff_mul_reflect_eq_dotProduct x y]
    obtain ⟨q₁, hq₁⟩ := mem_cyclicCodeOfGenPoly.mp hx
    obtain ⟨q₂, hq₂⟩ := mem_cyclicCodeOfGenPoly.mp hy
    set a := codewordToPoly x
    set b := codewordToPoly y
    have ha_deg : a.natDegree ≤ n - 1 := Nat.le_sub_one_of_lt (natDegree_codewordToPoly_lt x)
    have hb_deg : b.natDegree ≤ n - 1 := Nat.le_sub_one_of_lt (natDegree_codewordToPoly_lt y)
    have href := reflect_eq_reverse_mul_X_pow hb_deg
    have hbrev : b.reverse = h * q₂.reverse := by
      rw [hq₂, reverse_mul_of_domain, reverse_reverse_of_coeff_zero_ne_zero hh0]
    obtain ⟨r, hr⟩ : (X ^ n - C (μ : F) : F[X]) ∣ a * Polynomial.reflect (n - 1) b :=
      ⟨q₁ * q₂.reverse * X ^ (n - 1 - b.natDegree), by rw [hq₁, href, hbrev, ← hhg]; ring⟩
    rw [hr]
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hXn0 : (X ^ n - C (μ : F) : F[X]) ≠ 0 :=
        (monic_X_pow_sub_C (μ : F) (NeZero.ne n)).ne_zero
      have hXn_deg : (X ^ n - C (μ : F) : F[X]).natDegree = n := by simp
      have hab_ne : a * Polynomial.reflect (n - 1) b ≠ 0 := hr ▸ mul_ne_zero hXn0 hr0
      have hbref_deg : (Polynomial.reflect (n - 1) b).natDegree ≤ n - 1 := by
        rw [href]
        calc
          (b.reverse * X ^ (n - 1 - b.natDegree)).natDegree
              ≤ b.reverse.natDegree + (X ^ (n - 1 - b.natDegree) : F[X]).natDegree :=
            natDegree_mul_le
          _ ≤ b.natDegree + (n - 1 - b.natDegree) :=
            Nat.add_le_add (reverse_natDegree_le b) (natDegree_X_pow_le _)
          _ = n - 1 := Nat.add_sub_cancel' hb_deg
      have hr_bound : n + r.natDegree ≤ (n - 1) + (n - 1) := by
        calc
          n + r.natDegree = ((X ^ n - C (μ : F)) * r).natDegree := by
            rw [natDegree_mul hXn0 hr0, hXn_deg]
          _ = a.natDegree + (Polynomial.reflect (n - 1) b).natDegree := by
            rw [← hr, natDegree_mul (left_ne_zero_of_mul hab_ne) (right_ne_zero_of_mul hab_ne)]
          _ ≤ (n - 1) + (n - 1) := Nat.add_le_add ha_deg hbref_deg
      have hr_lt : r.natDegree < n - 1 := by omega
      have hnot_le : ¬ n ≤ n - 1 := by omega
      rw [sub_mul, coeff_sub, coeff_X_pow_mul', coeff_C_mul]
      simp [hnot_le, coeff_eq_zero_of_natDegree_lt hr_lt]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hXn_deg : (X ^ n - C (μ : F) : F[X]).natDegree = n := by simp
  have hsum_deg : h.natDegree + g.natDegree = n := by
    rw [← natDegree_mul hh_ne hg_ne, hhg, hXn_deg]
  have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (cyclicCodeOfGenPoly n g)
  rw [finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg_dvd, Fintype.card_fin] at hdual_dim
  rw [finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hhrev_dvd,
    natDegree_reverse_of_coeff_zero_ne_zero hh0]
  omega

/-- For any unit `μ : Fˣ`, `n ≠ 0`, and `g ∣ X ^ n - C μ`, the Euclidean dual of
`cyclicCodeOfGenPoly n g` is generated by `monicReciprocal ((X ^ n - C μ) / g)`. -/
theorem euclideanDual_cyclicCodeOfGenPoly_constacyclic {n : ℕ} [NeZero n] {μ : Fˣ} {g : F[X]}
    (hg : g ∣ X ^ n - C (μ : F)) :
    Submodule.euclideanDual (cyclicCodeOfGenPoly n g) =
      cyclicCodeOfGenPoly n (monicReciprocal ((X ^ n - C (μ : F)) / g)) :=
  euclideanDual_cyclicCodeOfGenPoly_constacyclic_of_mul_eq
    (by rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_C hg) hg)

/-- If `g ∣ X ^ n - C μ` for a unit `μ : Fˣ` and `n ≠ 0`, then the Euclidean dual of
`cyclicCodeOfGenPoly n g` is a `μ⁻¹`-constacyclic code. -/
theorem isConstacyclicCode_inv_euclideanDual {n : ℕ} [NeZero n] {μ : Fˣ} {g : F[X]}
    (hg : g ∣ X ^ n - C (μ : F)) :
    IsConstacyclicCode μ⁻¹ (Submodule.euclideanDual (cyclicCodeOfGenPoly n g)) := by
  have hmul : ((X ^ n - C (μ : F)) / g) * g = X ^ n - C (μ : F) := by
    rw [mul_comm]
    exact EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_C hg) hg
  rw [euclideanDual_cyclicCodeOfGenPoly_constacyclic hg]
  exact isConstacyclicCode_cyclicCodeOfGenPoly (monicReciprocal_dvd_X_pow_sub_C_inv hmul)

end ConstacyclicDual

end Papers.arxiv_2303_06287
