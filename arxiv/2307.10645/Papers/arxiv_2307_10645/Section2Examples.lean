module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfdieter Lang, "Cantor's List of Real
   Algebraic Numbers of Heights 1 to 7", arXiv:2307.10645 (v1), https://arxiv.org/abs/2307.10645.
   Original paper copyright (c) 2023 Wolfdieter Lang, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_10645.Compositions
public import Papers.arxiv_2307_10645.DegreeBounds
public import Papers.arxiv_2307_10645.Descartes

/-!
# Section 2 Examples on Compositions, Excluded Cases, and Signature Omissions

Lean 4 formalization of Section 2, Examples 1--4 of Wolfdieter Lang, *Cantor's List of Real
Algebraic Numbers of Heights 1 to 7* (`arXiv:2307.10645v1`, `https://arxiv.org/abs/2307.10645`,
`CantorAlgNr.tex`), including genuine-carrier counterexamples and
repairs for the three printed errata in Examples 2 and 3.

## Main declarations

* `Papers.arxiv_2307_10645.example1_recordedComposition`: omitted zero parts when `m ≤ 2`.
* `Papers.arxiv_2307_10645.example2_high_degrees_empty`: `k = n` (`n ≥ 2`) and `k = n - 1`
  (`n ≥ 3`) exclusions.
* `Papers.arxiv_2307_10645.example2_flip_const_has_pos_root`: Descartes' rule proof that not
  every signature of a composition can yield only non-real complex roots.
* `Papers.arxiv_2307_10645.example2_height_six_deg_two`,
  `Papers.arxiv_2307_10645.example2_height_seven_deg_two`,
  `Papers.arxiv_2307_10645.example2_printed_231_counterexample`,
  `Papers.arxiv_2307_10645.example2_height_seven_deg_four_pos_const`,
  `Papers.arxiv_2307_10645.example2_height_seven_deg_four_neg_const`: Example 2 cases.
* `Papers.arxiv_2307_10645.example3_quad_binomials`,
  `Papers.arxiv_2307_10645.example3_printed_121_counterexample`,
  `Papers.arxiv_2307_10645.example3_height_six_deg_three_2101`: Example 3 cases.
* `Papers.arxiv_2307_10645.example4_two_X_pow_four_sub_one`: Example 4 (`2 X^4 - 1`).

## Source correspondence

From `CantorAlgNr.tex` (`arXiv:2307.10645v1`), Section 2,
Examples 1--4 (lines 209--232).

## Formalization notes

In `CantorAlgNr.tex` (`arXiv:2307.10645v1`), Section 2:
1. **Example 2 ($n = 7, k = 2$, line 221)**: printed $[2, 3, 1]$ instead of $[2, 1, 3]$;
   $2x^2 \pm 3x + 1 = (2x \pm 1)(x \pm 1)$ is reducible with real roots, while
   $2x^2 \pm 3x - 1 \in \mathrm{cantorPolySet}(7, 2)$ has $2$ real roots
   (`example2_printed_231_counterexample`, `example2_height_seven_deg_two`).
2. **Example 2 ($n = 7, k = 4$, line 223)**: states the six $(+, +)/(-, +)$ compositions yield
   "a pair of complex conjugate $\omega$s"; each is irreducible with $0$ real roots and hence **4**
   distinct non-real complex roots (`≠ 2`, `example2_height_seven_deg_four_pos_const`).
3. **Example 3 ($n = 5, k = 2$, line 228)**: cites $[1, 2, 1]$ with $(-, +), (+, +)$ for a
   complex conjugate pair, whereas $x^2 \mp 2x + 1 = (x \mp 1)^2$ is reducible with real root
   $\pm 1$ (`example3_printed_121_counterexample`).
-/

public section

namespace Papers.arxiv_2307_10645

open Polynomial

section ComplexHelpers

private lemma aeval_eq_eval_map_intCast {K : Type*} [CommRing K] (P : ℤ[X]) (x : K) :
    aeval x P = (P.map (Int.castRingHom K)).eval x := by
  rw [aeval_def, algebraMap_int_eq, ← eval_map]

private lemma complex_aeval_real (P : ℤ[X]) (x : ℝ) :
    aeval (x : ℂ) P = ((aeval x P : ℝ) : ℂ) := by
  rw [aeval_def, aeval_def, ← Complex.ofRealHom_eq_coe,
    show algebraMap ℤ ℂ = Complex.ofRealHom.comp (algebraMap ℤ ℝ) from RingHom.ext_int _ _,
    ← hom_eval₂]
  rfl

private lemma ncard_nonreal_add_card_real_roots_of_irreducible {P : ℤ[X]}
    (hprim : P.IsPrimitive) (hirr : Irreducible P) :
    {z : ℂ | z.im ≠ 0 ∧ aeval z P = 0}.ncard +
      (P.map (Int.castRingHom ℝ)).roots.toFinset.card = P.natDegree := by
  classical
  set PR := P.map (Int.castRingHom ℝ); set PC := P.map (Int.castRingHom ℂ)
  have hPR0 : PR ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hirr.ne_zero
  have hPC0 : PC ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hirr.ne_zero
  have hirrQ := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr
  have hPC_eq : PC = (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)]
  have hcardC : PC.roots.toFinset.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hPC_eq ▸ hirrQ.separable.map)),
      ← (IsAlgClosed.splits PC).natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have hnonreal : {z : ℂ | z.im ≠ 0 ∧ aeval z P = 0} =
      ((PC.roots.toFinset.filter fun z : ℂ ↦ z.im ≠ 0) : Set ℂ) := by
    ext z; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots hPC0, Polynomial.IsRoot.def]
    rw [← aeval_eq_eval_map_intCast]; exact and_comm
  have hreal : (PC.roots.toFinset.filter fun z : ℂ ↦ ¬ z.im ≠ 0) =
      PR.roots.toFinset.image (fun x : ℝ ↦ (x : ℂ)) := by
    ext z; simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hPC0,
      Polynomial.mem_roots hPR0, Polynomial.IsRoot.def, not_not, Finset.mem_image]
    refine ⟨fun ⟨hz, hzim⟩ ↦ ⟨z.re, ?_, Complex.ext rfl hzim.symm⟩, fun ⟨x, hx, hxz⟩ ↦ ?_⟩
    · rw [← aeval_eq_eval_map_intCast]; refine Complex.ofReal_eq_zero.mp ?_
      rw [← complex_aeval_real, show (z.re : ℂ) = z from Complex.ext rfl hzim.symm,
        aeval_eq_eval_map_intCast, hz]
    · subst hxz; rw [← aeval_eq_eval_map_intCast, complex_aeval_real, aeval_eq_eval_map_intCast,
        hx, Complex.ofReal_zero]
      exact ⟨rfl, Complex.ofReal_im x⟩
  rw [hnonreal, Set.ncard_coe_finset,
    ← Finset.card_image_of_injective PR.roots.toFinset Complex.ofReal_injective,
    ← hreal, Finset.card_filter_add_card_filter_not, hcardC]

private lemma ncard_nonreal_of_roots_zero {n k : ℕ} {P : ℤ[X]} (hP : P ∈ cantorPolySet n k)
    (hr : (P.map (Int.castRingHom ℝ)).roots = 0) :
    {z : ℂ | z.im ≠ 0 ∧ aeval z P = 0}.ncard = k := by
  obtain ⟨hprim, _, hirr, hdeg, _⟩ := mem_cantorPolySet.mp hP
  have h := ncard_nonreal_add_card_real_roots_of_irreducible hprim hirr
  rw [hr, Multiset.toFinset_zero, Finset.card_empty, add_zero, hdeg] at h; exact h

private lemma linear_complex_im_zero {a b : ℤ} (ha : a ≠ 0) (z : ℂ)
    (hz : aeval z (C a * X + C b) = 0) : z.im = 0 := by
  rw [map_add, map_mul, aeval_X, aeval_C, aeval_C, eq_intCast, eq_intCast] at hz
  have him : (a : ℝ) * z.im = 0 := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hz
  exact (mul_eq_zero.mp him).resolve_left (Int.cast_ne_zero.mpr ha)

private lemma empty_nonreal_of_linear_mul {P L R : ℤ[X]} {a b c d : ℤ} (hP : P = L * R)
    (ha : a ≠ 0) (hc : c ≠ 0) (hL : L = C a * X + C b) (hR : R = C c * X + C d) :
    ¬ Irreducible P ∧ {z : ℂ | z.im ≠ 0 ∧ aeval z P = 0} = ∅ := by
  refine ⟨not_irreducible_of_mul_linear hP (hL ▸ Polynomial.natDegree_linear ha)
    (by rw [hR, Polynomial.natDegree_linear hc]), ?_⟩
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hzim hz; rw [hP, map_mul, mul_eq_zero] at hz
  exact hzim (hz.elim (fun h ↦ linear_complex_im_zero ha z (hL ▸ h))
    (fun h ↦ linear_complex_im_zero hc z (hR ▸ h)))

private lemma unique_real_root_of_mul_quadratic_no_roots {P L Q : ℤ[X]} {r₀ : ℝ}
    (hP : P = L * Q) (hQ0 : Q ≠ 0) (hQr : (Q.map (Int.castRingHom ℝ)).roots = 0)
    (hL : ∀ x : ℝ, aeval x L = 0 ↔ x = r₀) : {x : ℝ | aeval x P = 0} = {r₀} := by
  ext x; rw [Set.mem_ofPred_eq, hP, map_mul, mul_eq_zero, Set.mem_singleton_iff]
  have hno : aeval x Q ≠ 0 := fun hx ↦ by
    have hm : x ∈ (Q.map (Int.castRingHom ℝ)).roots := by
      rw [Polynomial.mem_roots ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hQ0),
        Polynomial.IsRoot.def, ← aeval_eq_eval_map_intCast]
      exact hx
    rw [hQr] at hm; simp at hm
  exact (or_iff_left hno).trans (hL x)

private lemma ncard_nonreal_of_linear_mul {P L Q : ℤ[X]} {k : ℕ} (hP : P = L * Q)
    (hL : ∀ z : ℂ, aeval z L = 0 → z.im = 0)
    (hQ : {z : ℂ | z.im ≠ 0 ∧ aeval z Q = 0}.ncard = k) :
    {z : ℂ | z.im ≠ 0 ∧ aeval z P = 0}.ncard = k := by
  have hset : {z : ℂ | z.im ≠ 0 ∧ aeval z P = 0} = {z : ℂ | z.im ≠ 0 ∧ aeval z Q = 0} := by
    ext z; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hP, map_mul, mul_eq_zero]
    exact ⟨fun ⟨hzim, hz⟩ ↦ ⟨hzim, hz.resolve_left fun h1 ↦ hzim (hL z h1)⟩,
      fun ⟨hzim, hz⟩ ↦ ⟨hzim, Or.inr hz⟩⟩
  rw [hset, hQ]

private lemma not_irred_intList_deg_ge2 {l : List ℤ} (hgcd : listGcd l = 1)
    (hlc : 0 < l.getLastD 0) (hlen2 : 3 ≤ l.length) (hlen6 : l.length ≤ 6)
    (hhead : l.headD 0 ≠ 0) (hnot : isIrredSmallBool l = false) :
    ¬ Irreducible (intListToPoly l) := fun hirr ↦
  Bool.false_ne_true (hnot.symm.trans
    ((isIrredSmallBool_eq_true_iff hgcd hlc (by omega) hlen6 (fun _ ↦ hhead)).mpr hirr))

end ComplexHelpers

section Section2Examples

/-- Omitted zero parts in `recordedComposition` for `X`, signed quadratic binomials `a X^2 - b`,
and `2 X^2 - 1`. -/
theorem example1_recordedComposition {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    recordedComposition (X : ℤ[X]) = [1] ∧
      cantorHeightPoly (C (a : ℤ) * X ^ 2 - C (b : ℤ)) = a + b + 1 ∧
      recordedComposition (C (a : ℤ) * X ^ 2 - C (b : ℤ)) = [a, b] ∧
      (C 2 * X ^ 2 - 1 : ℤ[X]) ∈ cantorPolySet 4 2 ∧
      recordedComposition (C 2 * X ^ 2 - 1 : ℤ[X]) = [2, 1] := by
  have hX : (X : ℤ[X]) = intListToPoly [0, 1] := by rw [intListToPoly_two]; simp
  have hQ : C (a : ℤ) * X ^ 2 - C (b : ℤ) = intListToPoly [-(b : ℤ), 0, (a : ℤ)] := by
    rw [intListToPoly_three]; simp [sub_eq_add_neg]
  have hlc : 0 < ([-(b : ℤ), 0, (a : ℤ)] : List ℤ).getLastD 0 := by
    simpa [List.getLastD] using Int.natCast_pos.mpr ha
  have hpos : ((fallingAbsCoeffs (C (a : ℤ) * X ^ 2 - C (b : ℤ))).filter (0 < ·)) = [a, b] := by
    rw [hQ, fallingAbsCoeffs_intListToPoly hlc]; simp [show 0 < a by omega, show 0 < b by omega]
  have h21 : (C 2 * X ^ 2 - 1 : ℤ[X]) = intListToPoly [-1, 0, 2] := by
    rw [intListToPoly_three]; simp [sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, h21.symm ▸ intListToPoly_mem_cantorPolySet (by decide) (by decide)
    (by decide) rfl rfl, ?_⟩
  · rw [recordedComposition_def, hX, fallingAbsCoeffs_intListToPoly (by decide)]; rfl
  · have hdeg : (C (a : ℤ) * X ^ 2 - C (b : ℤ)).natDegree = 2 := by
      rw [hQ, natDegree_intListToPoly_of_getLastD_pos hlc]; rfl
    rw [cantorHeightPoly_def, hdeg, ← fallingAbsCoeffs_filter_pos_sum, hpos]; simp
  · rw [recordedComposition_def, hpos]; rfl
  · rw [recordedComposition_def, h21, fallingAbsCoeffs_intListToPoly (by decide)]; rfl

/-- High-degree exclusions: `cantorPolySet n n = ∅` (`2 ≤ n`) and
`cantorRealDegreeSet n (n - 1) = ∅` (`3 ≤ n`). -/
theorem example2_high_degrees_empty :
    (∀ n, 2 ≤ n → cantorPolySet n n = ∅) ∧
      (∀ n, 3 ≤ n → cantorRealDegreeSet n (n - 1) = ∅) :=
  ⟨fun _ hn ↦ cantorPolySet_diag_of_two_le hn,
   fun _ hn ↦ cantorRealDegreeSet_sub_one_of_three_le hn⟩

/-- Negating the positive constant term of an unsigned polynomial `P` preserves `fallingAbsCoeffs`
and yields a unique positive root. -/
theorem example2_flip_const_has_pos_root {P : ℤ[X]} (hdeg : 1 ≤ P.natDegree)
    (hlc : 0 < P.leadingCoeff) (hnonneg : ∀ j, 1 ≤ j → 0 ≤ P.coeff j) (hc0 : 0 < P.coeff 0) :
    fallingAbsCoeffs (P - C (2 * P.coeff 0)) = fallingAbsCoeffs P ∧
      (((P - C (2 * P.coeff 0)).map (Int.castRingHom ℝ)).roots).countP (0 < ·) = 1 ∧
      ∃ x : ℝ, 0 < x ∧ aeval x (P - C (2 * P.coeff 0)) = 0 := by
  set Q := P - C (2 * P.coeff 0); set QR := Q.map (Int.castRingHom ℝ)
  have hQ_deg : Q.natDegree = P.natDegree := by
    have h1 : (C (2 * P.coeff 0)).degree < P.degree := lt_of_le_of_lt Polynomial.degree_C_le
      (by rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hdeg)]
          exact_mod_cast hdeg)
    simpa [Q, sub_eq_add_neg, ← C_neg] using
      Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa using h1)
  have hfall : fallingAbsCoeffs Q = fallingAbsCoeffs P := by
    rw [fallingAbsCoeffs_def, fallingAbsCoeffs_def, hQ_deg]
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Q, coeff_sub, coeff_C]
    split_ifs with hj
    · subst hj; rw [show P.coeff 0 - 2 * P.coeff 0 = -P.coeff 0 by ring, Int.natAbs_neg]
    · rw [sub_zero]
  have hQR_lc : 0 < QR.leadingCoeff := by
    rw [leadingCoeff, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
      coeff_map, Int.coe_castRingHom]
    simp only [Q, coeff_sub, coeff_C, hQ_deg, ite_eq_right (by omega : ¬ P.natDegree = 0),
      sub_zero]
    exact_mod_cast (show 0 < P.coeff P.natDegree from hlc)
  have hQR_nn : ∀ j, 1 ≤ j → 0 ≤ QR.coeff j := fun j hj ↦ by
    rw [coeff_map, Int.coe_castRingHom]
    simp only [Q, coeff_sub, coeff_C, ite_eq_right (by omega : ¬ j = 0), sub_zero]
    exact_mod_cast hnonneg j hj
  have hQR_c0 : QR.coeff 0 < 0 := by
    rw [coeff_map, Int.coe_castRingHom]; simp only [Q, coeff_sub, coeff_C]
    exact_mod_cast (by omega : P.coeff 0 - 2 * P.coeff 0 < 0)
  have hcnt := roots_pos_countP_eq_one_of_leading_pos_eval_zero_neg hQR_lc hQR_nn hQR_c0
  obtain ⟨x, hx_mem, hx_pos⟩ := Multiset.countP_pos.mp (by omega : 0 < QR.roots.countP (0 < ·))
  rw [Polynomial.mem_roots (Polynomial.leadingCoeff_ne_zero.mp hQR_lc.ne'), Polynomial.IsRoot.def,
    ← aeval_eq_eval_map_intCast] at hx_mem
  exact ⟨hfall, hcnt, x, hx_pos, hx_mem⟩

/-- Unrecorded `[4, 1]` and `[1, 4]` at `n = 6, k = 2`: zero real roots and distinct complex
conjugate pairs for `(+)`, reducible for `(-)`. -/
theorem example2_height_six_deg_two :
    ((C 4 * X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom ℝ)).roots = 0 ∧
      ((X ^ 2 + C 4 : ℤ[X]).map (Int.castRingHom ℝ)).roots = 0 ∧
      {z : ℂ | aeval z (C 4 * X ^ 2 + 1 : ℤ[X]) = 0} = {Complex.I / 2, -Complex.I / 2} ∧
      {z : ℂ | aeval z (X ^ 2 + C 4 : ℤ[X]) = 0} = {2 * Complex.I, -2 * Complex.I} ∧
      ({Complex.I / 2, -Complex.I / 2} : Set ℂ) ≠ {2 * Complex.I, -2 * Complex.I} ∧
      (C 4 * X ^ 2 - 1 : ℤ[X]) = (C 2 * X - 1) * (C 2 * X + 1) ∧
      ¬ Irreducible (C 4 * X ^ 2 - 1 : ℤ[X]) ∧
      (X ^ 2 - C 4 : ℤ[X]) = (X - C 2) * (X + C 2) ∧
      ¬ Irreducible (X ^ 2 - C 4 : ℤ[X]) := by
  have hf1 : (C 4 * X ^ 2 - 1 : ℤ[X]) = (C 2 * X - 1) * (C 2 * X + 1) := by
    rw [show (4 : ℤ) = 2 * 2 from rfl, map_mul]; ring
  have hf2 : (X ^ 2 - C 4 : ℤ[X]) = (X - C 2) * (X + C 2) := by
    rw [show (4 : ℤ) = 2 * 2 from rfl, map_mul]; ring
  have hd2m : (C 2 * X - 1 : ℤ[X]).natDegree = 1 := by
    simpa [sub_eq_add_neg, C_1] using
      Polynomial.natDegree_linear (a := (2 : ℤ)) (b := -1) (by decide)
  have hd2p : (C 2 * X + 1 : ℤ[X]).natDegree = 1 := by
    simp
  have hd1m : (X - C 2 : ℤ[X]).natDegree = 1 := by
    simpa [sub_eq_add_neg] using Polynomial.natDegree_linear (a := (1 : ℤ)) (b := -2) one_ne_zero
  have hd1p : (X + C 2 : ℤ[X]).natDegree = 1 := by
    simpa using Polynomial.natDegree_linear (a := (1 : ℤ)) (b := 2) one_ne_zero
  refine ⟨by simpa using roots_C_mul_X_sq_add_C_eq_zero (a := 4) (b := 1) (by omega) one_pos,
    by simpa using roots_C_mul_X_sq_add_C_eq_zero (a := 1) (b := 4) one_pos (by omega),
    ?_, ?_, ?_, hf1, not_irreducible_of_mul_linear hf1 hd2m hd2p.ge,
    hf2, not_irreducible_of_mul_linear hf2 hd1m hd1p.ge⟩
  · ext z
    simp only [Set.mem_ofPred_eq, map_add, map_mul, map_pow, map_one, map_ofNat, aeval_X,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [show ((4 : ℂ) * z ^ 2 + 1 : ℂ) = 4 * (z - Complex.I / 2) * (z + Complex.I / 2) by
        calc (4 : ℂ) * z ^ 2 + 1 = 4 * (z ^ 2 - (Complex.I / 2) ^ 2) := by
              rw [div_pow, Complex.I_sq]; ring
          _ = 4 * (z - Complex.I / 2) * (z + Complex.I / 2) := by ring,
      mul_assoc, mul_eq_zero, or_iff_right (by norm_num : (4 : ℂ) ≠ 0), mul_eq_zero, sub_eq_zero,
      add_eq_zero_iff_eq_neg, neg_div]
  · ext z
    simp only [Set.mem_ofPred_eq, map_add, map_pow, map_ofNat, aeval_X, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rw [show (z ^ 2 + 4 : ℂ) = (z - 2 * Complex.I) * (z + 2 * Complex.I) by
        calc z ^ 2 + 4 = z ^ 2 - (2 * Complex.I) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
          _ = (z - 2 * Complex.I) * (z + 2 * Complex.I) := by ring,
      mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, neg_mul]
  · intro heq; rcases heq ▸ Set.mem_insert (Complex.I / 2) _ with h | h <;>
      have him := congrArg Complex.im h <;> simp at him <;> norm_num at him

/-- Unrecorded quadratic compositions at `n = 7, k = 2`: `[1, 2, 3]`, `[2, 1, 3]` (correcting
printed `[2, 3, 1]`), `[3, 1, 2]`, and `[3, 2, 1]` have zero real roots and `2` non-real roots
for `(s₁, +1)` and factorize over `ℤ` for `(s₁, -1)`. -/
theorem example2_height_seven_deg_two {s₁ : ℤ} (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) :
    (∀ t ∈ ([(1, 2, 3), (2, 1, 3), (3, 1, 2), (3, 2, 1)] : List (ℕ × ℕ × ℕ)),
      quadCandPoly t.1 t.2.1 t.2.2 s₁ 1 ∈ cantorPolySet 7 2 ∧
        ((quadCandPoly t.1 t.2.1 t.2.2 s₁ 1).map (Int.castRingHom ℝ)).roots = 0 ∧
        {z : ℂ | z.im ≠ 0 ∧ aeval z (quadCandPoly t.1 t.2.1 t.2.2 s₁ 1) = 0}.ncard = 2 ∧
        ¬ Irreducible (quadCandPoly t.1 t.2.1 t.2.2 s₁ (-1))) := by
  let ts : List (ℕ × ℕ × ℕ) := [(1, 2, 3), (2, 1, 3), (3, 1, 2), (3, 2, 1)]
  have hok : ∀ s ∈ ([1, -1] : List ℤ), ts.all (fun t ↦
      let posL : List ℤ := [t.2.2, s * t.2.1, t.1]
      let negL : List ℤ := [-(t.2.2 : ℤ), s * t.2.1, t.1]
      listGcd posL == 1 && isIrredSmallBool posL && decide (t.1 + t.2.1 + t.2.2 = 6) &&
        decide (0 < t.1) && decide (0 < t.2.2) &&
        decide (((t.2.1 : ℤ) ^ 2 - 4 * (t.1 : ℤ) * (t.2.2 : ℤ)) < 0) &&
        listGcd negL == 1 && !isIrredSmallBool negL) = true := by decide
  intro t ht
  have hs₁' : s₁ ∈ ([1, -1] : List ℤ) := by simpa using hs₁
  have ht' := List.all_eq_true.mp (hok s₁ hs₁') t ht
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at ht'
  rcases ht' with ⟨⟨⟨⟨⟨⟨⟨hgcd, hirr⟩, hsum⟩, hq⟩, hN⟩, hdisc⟩, hgcd_n⟩, hnot_irr⟩
  have hp : quadCandPoly t.1 t.2.1 t.2.2 s₁ 1 = intListToPoly [t.2.2, s₁ * t.2.1, t.1] := by
    rw [quadCandPoly_def, intListToPoly_three]; simp
  have hn : quadCandPoly t.1 t.2.1 t.2.2 s₁ (-1) =
      intListToPoly [-(t.2.2 : ℤ), s₁ * t.2.1, t.1] := by
    rw [quadCandPoly_def, intListToPoly_three]; simp
  have hs1_abs : (s₁ * (t.2.1 : ℤ)).natAbs = t.2.1 := by rcases hs₁ with rfl | rfl <;> simp
  have hmem : quadCandPoly t.1 t.2.1 t.2.2 s₁ 1 ∈ cantorPolySet 7 2 := by
    rw [hp]
    exact intListToPoly_mem_cantorPolySet (n := 7) (k := 2) hgcd
      (by simpa [List.getLastD] using hq) hirr rfl
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Int.natAbs_natCast, hs1_abs]
          omega)
  have hr0 := quadCandPoly_roots_eq_zero_of_discrim_neg (q := t.1) (a₁ := t.2.1) (N := t.2.2)
    (s₂ := 1) hq hs₁ (by rw [quadDiscrim_def]; simpa using hdisc)
  refine ⟨hmem, hr0, ncard_nonreal_of_roots_zero hmem hr0, ?_⟩
  rw [hn]; exact not_irred_intList_deg_ge2 hgcd_n (by simpa [List.getLastD] using hq) le_rfl
    (by norm_num) (by simp only [List.headD]; omega) hnot_irr

/-- Counterexample refuting printed `[2, 3, 1]` (`n = 7, k = 2`, line 221): `2 X^2 ± 3 X + 1` is
reducible with empty non-real set, while `2 X^2 ± 3 X - 1 ∈ cantorPolySet 7 2` has `2` real
roots. -/
theorem example2_printed_231_counterexample :
    quadCandPoly 2 3 1 1 1 = (C 2 * X + 1) * (X + 1) ∧
      ¬ Irreducible (quadCandPoly 2 3 1 1 1) ∧
      {z : ℂ | z.im ≠ 0 ∧ aeval z (quadCandPoly 2 3 1 1 1) = 0} = ∅ ∧
      quadCandPoly 2 3 1 (-1) 1 = (C 2 * X - 1) * (X - 1) ∧
      ¬ Irreducible (quadCandPoly 2 3 1 (-1) 1) ∧
      {z : ℂ | z.im ≠ 0 ∧ aeval z (quadCandPoly 2 3 1 (-1) 1) = 0} = ∅ ∧
      quadCandPoly 2 3 1 1 (-1) ∈ cantorPolySet 7 2 ∧
      ((quadCandPoly 2 3 1 1 (-1)).map (Int.castRingHom ℝ)).roots.toFinset.card = 2 ∧
      quadCandPoly 2 3 1 (-1) (-1) ∈ cantorPolySet 7 2 ∧
      ((quadCandPoly 2 3 1 (-1) (-1)).map (Int.castRingHom ℝ)).roots.toFinset.card = 2 := by
  have hf1 : quadCandPoly 2 3 1 1 1 = (C 2 * X + 1) * (X + 1) := by
    rw [quadCandPoly_def]; simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, map_ofNat, C_1]; ring
  have hf2 : quadCandPoly 2 3 1 (-1) 1 = (C 2 * X - 1) * (X - 1) := by
    rw [quadCandPoly_def]
    simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, neg_mul, map_neg, map_ofNat, C_1]; ring
  have hm1 : quadCandPoly 2 3 1 1 (-1) = intListToPoly [-1, 3, 2] := by
    rw [quadCandPoly_def, intListToPoly_three]; simp
  have hm2 : quadCandPoly 2 3 1 (-1) (-1) = intListToPoly [-1, -3, 2] := by
    rw [quadCandPoly_def, intListToPoly_three]; simp
  obtain ⟨hni1, he1⟩ := empty_nonreal_of_linear_mul hf1 (a := 2) (b := 1) (c := 1) (d := 1)
    (by decide) one_ne_zero (by simp) (by simp)
  obtain ⟨hni2, he2⟩ := empty_nonreal_of_linear_mul hf2 (a := 2) (b := -1) (c := 1) (d := -1)
    (by decide) one_ne_zero (by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg])
  refine ⟨hf1, hni1, he1, hf2, hni2, he2,
    hm1.symm ▸ intListToPoly_mem_cantorPolySet (by decide) (by decide) (by decide) rfl rfl, ?_,
    hm2.symm ▸ intListToPoly_mem_cantorPolySet (by decide) (by decide) (by decide) rfl rfl, ?_⟩ <;>
    [rw [hm1, ← sturmRootCount_eq_card_roots (intListToPoly_ne_zero_of_getLastD_pos (by decide))];
     rw [hm2, ← sturmRootCount_eq_card_roots (intListToPoly_ne_zero_of_getLastD_pos (by decide))]]
    <;> decide

/-- All `12` degree-`4`, height-`7` polynomials for `(+, +)` and `(-, +)`: each belongs to
`cantorPolySet 7 4`, has zero real roots, and has `4` distinct non-real complex roots (`≠ 2`). -/
theorem example2_height_seven_deg_four_pos_const :
    ∀ l ∈ ([[1, 0, 0, 1, 2], [1, 0, 0, -1, 2], [1, 0, 1, 0, 2], [1, 0, -1, 0, 2],
            [1, 1, 0, 0, 2], [1, -1, 0, 0, 2], [2, 0, 0, 1, 1], [2, 0, 0, -1, 1],
            [2, 0, 1, 0, 1], [2, 0, -1, 0, 1], [2, 1, 0, 0, 1], [2, -1, 0, 0, 1]] : List (List ℤ)),
      intListToPoly l ∈ cantorPolySet 7 4 ∧
        ((intListToPoly l).map (Int.castRingHom ℝ)).roots = 0 ∧
        {z : ℂ | z.im ≠ 0 ∧ aeval z (intListToPoly l) = 0}.ncard = 4 ∧
        {z : ℂ | z.im ≠ 0 ∧ aeval z (intListToPoly l) = 0}.ncard ≠ 2 := by
  let ls : List (List ℤ) := [[1, 0, 0, 1, 2], [1, 0, 0, -1, 2], [1, 0, 1, 0, 2],
    [1, 0, -1, 0, 2], [1, 1, 0, 0, 2], [1, -1, 0, 0, 2], [2, 0, 0, 1, 1], [2, 0, 0, -1, 1],
    [2, 0, 1, 0, 1], [2, 0, -1, 0, 1], [2, 1, 0, 0, 1], [2, -1, 0, 0, 1]]
  have hall : ls.all (fun l ↦ listGcd l == 1 && decide (0 < l.getLastD 0) &&
      isIrredSmallBool l && decide (l.length = 5) && decide ((l.map Int.natAbs).sum + 4 - 1 = 7) &&
      decide (sturmRootCount l = 0)) = true := by decide
  intro l hl; have hok := List.all_eq_true.mp hall l hl
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hgcd, hlc⟩, hirr⟩, hlen⟩, hsum⟩, hst⟩
  have hmem := intListToPoly_mem_cantorPolySet hgcd hlc hirr hlen hsum
  have hroots0 : ((intListToPoly l).map (Int.castRingHom ℝ)).roots = 0 :=
    Multiset.toFinset_eq_empty.mp (Finset.card_eq_zero.mp
      (by rw [← sturmRootCount_eq_card_roots (mem_cantorPolySet.mp hmem).2.2.1.ne_zero, hst]))
  have hnc := ncard_nonreal_of_roots_zero hmem hroots0; exact ⟨hmem, hroots0, hnc, by omega⟩

/-- All `12` degree-`4`, height-`7` polynomials for `(+, -)` and `(-, -)` are primitive and
reducible over `ℤ`. -/
theorem example2_height_seven_deg_four_neg_const :
    ∀ l ∈ ([[-1, 0, 0, 1, 2], [-1, 0, 0, -1, 2], [-1, 0, 1, 0, 2], [-1, 0, -1, 0, 2],
            [-1, 1, 0, 0, 2], [-1, -1, 0, 0, 2], [-2, 0, 0, 1, 1], [-2, 0, 0, -1, 1],
            [-2, 0, 1, 0, 1], [-2, 0, -1, 0, 1], [-2, 1, 0, 0, 1],
            [-2, -1, 0, 0, 1]] : List (List ℤ)),
      (intListToPoly l).IsPrimitive ∧ ¬ Irreducible (intListToPoly l) := by
  let ls : List (List ℤ) := [[-1, 0, 0, 1, 2], [-1, 0, 0, -1, 2], [-1, 0, 1, 0, 2],
    [-1, 0, -1, 0, 2], [-1, 1, 0, 0, 2], [-1, -1, 0, 0, 2], [-2, 0, 0, 1, 1], [-2, 0, 0, -1, 1],
    [-2, 0, 1, 0, 1], [-2, 0, -1, 0, 1], [-2, 1, 0, 0, 1], [-2, -1, 0, 0, 1]]
  have hall : ls.all (fun l ↦ listGcd l == 1 && decide (0 < l.getLastD 0) &&
      decide (l.length = 5) && l.headD 0 != 0 && !isIrredSmallBool l) = true := by decide
  intro l hl; have hok := List.all_eq_true.mp hall l hl
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨⟨⟨hgcd, hlc⟩, hlen⟩, hhead⟩, hnot_irr⟩
  exact ⟨isPrimitive_intListToPoly_of_listGcd hgcd,
    not_irred_intList_deg_ge2 hgcd hlc (by omega) (by omega) hhead hnot_irr⟩

/-- Unrecorded `(+)` signatures on two-part quadratic compositions (`n = 4, 5`): zero real roots
for `(+)`, `cantorPolySet` for `(-)`. -/
theorem example3_quad_binomials :
    ((C 2 * X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom ℝ)).roots = 0 ∧
      ((X ^ 2 + C 2 : ℤ[X]).map (Int.castRingHom ℝ)).roots = 0 ∧
      (C 2 * X ^ 2 - 1 : ℤ[X]) ∈ cantorPolySet 4 2 ∧
      (X ^ 2 - C 2 : ℤ[X]) ∈ cantorPolySet 4 2 ∧
      ((C 3 * X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom ℝ)).roots = 0 ∧
      ((X ^ 2 + C 3 : ℤ[X]).map (Int.castRingHom ℝ)).roots = 0 ∧
      (C 3 * X ^ 2 - 1 : ℤ[X]) ∈ cantorPolySet 5 2 ∧
      (X ^ 2 - C 3 : ℤ[X]) ∈ cantorPolySet 5 2 := by
  have h21 : (C 2 * X ^ 2 - 1 : ℤ[X]) = intListToPoly [-1, 0, 2] := by
    rw [intListToPoly_three]; simp [sub_eq_add_neg]
  have h12 : (X ^ 2 - C 2 : ℤ[X]) = intListToPoly [-2, 0, 1] := by
    rw [intListToPoly_three]; simp [sub_eq_add_neg]
  have h31 : (C 3 * X ^ 2 - 1 : ℤ[X]) = intListToPoly [-1, 0, 3] := by
    rw [intListToPoly_three]; simp [sub_eq_add_neg]
  have h13 : (X ^ 2 - C 3 : ℤ[X]) = intListToPoly [-3, 0, 1] := by
    rw [intListToPoly_three]; simp [sub_eq_add_neg]
  exact ⟨by simpa using roots_C_mul_X_sq_add_C_eq_zero (a := 2) (b := 1) (by omega) one_pos,
    by simpa using roots_C_mul_X_sq_add_C_eq_zero (a := 1) (b := 2) one_pos (by omega),
    h21.symm ▸ intListToPoly_mem_cantorPolySet (by decide) (by decide) (by decide) rfl rfl,
    h12.symm ▸ intListToPoly_mem_cantorPolySet (by decide) (by decide) (by decide) rfl rfl,
    by simpa using roots_C_mul_X_sq_add_C_eq_zero (a := 3) (b := 1) (by omega) one_pos,
    by simpa using roots_C_mul_X_sq_add_C_eq_zero (a := 1) (b := 3) one_pos (by omega),
    h31.symm ▸ intListToPoly_mem_cantorPolySet (by decide) (by decide) (by decide) rfl rfl,
    h13.symm ▸ intListToPoly_mem_cantorPolySet (by decide) (by decide) (by decide) rfl rfl⟩

/-- Counterexample refuting printed `[1, 2, 1]` (`n = 5, k = 2`, line 228):
`X^2 ∓ 2 X + 1 = (X ∓ 1)^2` is reducible with real root `±1`, while `n = 4` `[1, 1, 1]` and
`n = 6` `[3, 1, 1]` yield `2` non-real complex conjugate roots. -/
theorem example3_printed_121_counterexample {s₁ : ℤ} (hs₁ : s₁ ∈ ({1, -1} : Set ℤ)) :
    quadCandPoly 1 2 1 (-1) 1 = (X - 1) * (X - 1) ∧ ¬ Irreducible (quadCandPoly 1 2 1 (-1) 1) ∧
      aeval (1 : ℝ) (quadCandPoly 1 2 1 (-1) 1) = 0 ∧
      {z : ℂ | z.im ≠ 0 ∧ aeval z (quadCandPoly 1 2 1 (-1) 1) = 0} = ∅ ∧
      quadCandPoly 1 2 1 1 1 = (X + 1) * (X + 1) ∧ ¬ Irreducible (quadCandPoly 1 2 1 1 1) ∧
      aeval (-1 : ℝ) (quadCandPoly 1 2 1 1 1) = 0 ∧
      {z : ℂ | z.im ≠ 0 ∧ aeval z (quadCandPoly 1 2 1 1 1) = 0} = ∅ ∧
      ((quadCandPoly 1 1 1 s₁ 1).map (Int.castRingHom ℝ)).roots = 0 ∧
      {z : ℂ | z.im ≠ 0 ∧ aeval z (quadCandPoly 1 1 1 s₁ 1) = 0}.ncard = 2 ∧
      ((quadCandPoly 3 1 1 s₁ 1).map (Int.castRingHom ℝ)).roots = 0 ∧
      {z : ℂ | z.im ≠ 0 ∧ aeval z (quadCandPoly 3 1 1 s₁ 1) = 0}.ncard = 2 := by
  have hf1 : quadCandPoly 1 2 1 (-1) 1 = (X - 1) * (X - 1) := by
    rw [quadCandPoly_def]; simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, neg_mul, C_1,
      show C (-(2 : ℤ)) = -(1 + 1) from by rw [← C_1, ← map_add, ← map_neg]; rfl]; ring
  have hf2 : quadCandPoly 1 2 1 1 1 = (X + 1) * (X + 1) := by
    rw [quadCandPoly_def]; simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, C_1,
      show C (2 : ℤ) = 1 + 1 from by rw [← C_1, ← map_add]; rfl]; ring
  have h111_mem : quadCandPoly 1 1 1 s₁ 1 ∈ cantorPolySet 4 2 := by
    rw [show quadCandPoly 1 1 1 s₁ 1 = intListToPoly [1, s₁, 1] by
      rw [quadCandPoly_def, intListToPoly_three]; simp]
    rcases hs₁ with rfl | rfl <;>
      exact intListToPoly_mem_cantorPolySet (by decide) (by decide) (by decide) rfl rfl
  have h311_mem : quadCandPoly 3 1 1 s₁ 1 ∈ cantorPolySet 6 2 := by
    rw [show quadCandPoly 3 1 1 s₁ 1 = intListToPoly [1, s₁, 3] by
      rw [quadCandPoly_def, intListToPoly_three]; simp]
    rcases hs₁ with rfl | rfl <;>
      exact intListToPoly_mem_cantorPolySet (by decide) (by decide) (by decide) rfl rfl
  have hr111 := (quadCandPoly_one_one_one_pos_roots_eq_zero hs₁).2
  have hr311 : ((quadCandPoly 3 1 1 s₁ 1).map (Int.castRingHom ℝ)).roots = 0 :=
    quadCandPoly_roots_eq_zero_of_discrim_neg (by omega) hs₁ (by rw [quadDiscrim_def]; norm_num)
  obtain ⟨hni1, he1⟩ := empty_nonreal_of_linear_mul hf1 (a := 1) (b := -1) (c := 1) (d := -1)
    one_ne_zero one_ne_zero (by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg])
  obtain ⟨hni2, he2⟩ := empty_nonreal_of_linear_mul hf2 (a := 1) (b := 1) (c := 1) (d := 1)
    one_ne_zero one_ne_zero (by simp) (by simp)
  exact ⟨hf1, hni1, by rw [hf1]; simp, he1, hf2, hni2, by rw [hf2]; simp, he2,
    hr111, ncard_nonreal_of_roots_zero h111_mem hr111,
    hr311, ncard_nonreal_of_roots_zero h311_mem hr311⟩

/-- At `n = 6, k = 3`, `[2, 1, 0, 1]`: `(+, +)` and `(-, -)` factorize with real roots
`∓1 ∈ cantorRealSet 2` and `2` non-real roots, while `(-, +)` and `(+, -)` belong to
`cantorPolySet 6 3`. -/
theorem example3_height_six_deg_three_2101 :
    (C 2 * X ^ 3 + X ^ 2 + 1 : ℤ[X]) = (X + 1) * (C 2 * X ^ 2 - X + 1) ∧
      ¬ Irreducible (C 2 * X ^ 3 + X ^ 2 + 1 : ℤ[X]) ∧
      {x : ℝ | aeval x (C 2 * X ^ 3 + X ^ 2 + 1 : ℤ[X]) = 0} = {-1} ∧
      (-1 : ℝ) ∈ cantorRealSet 2 ∧
      {z : ℂ | z.im ≠ 0 ∧ aeval z (C 2 * X ^ 3 + X ^ 2 + 1 : ℤ[X]) = 0}.ncard = 2 ∧
      (C 2 * X ^ 3 - X ^ 2 - 1 : ℤ[X]) = (X - 1) * (C 2 * X ^ 2 + X + 1) ∧
      ¬ Irreducible (C 2 * X ^ 3 - X ^ 2 - 1 : ℤ[X]) ∧
      {x : ℝ | aeval x (C 2 * X ^ 3 - X ^ 2 - 1 : ℤ[X]) = 0} = {1} ∧
      (1 : ℝ) ∈ cantorRealSet 2 ∧
      {z : ℂ | z.im ≠ 0 ∧ aeval z (C 2 * X ^ 3 - X ^ 2 - 1 : ℤ[X]) = 0}.ncard = 2 ∧
      (C 2 * X ^ 3 - X ^ 2 + 1 : ℤ[X]) ∈ cantorPolySet 6 3 ∧
      (C 2 * X ^ 3 + X ^ 2 - 1 : ℤ[X]) ∈ cantorPolySet 6 3 := by
  have hf1 : (C 2 * X ^ 3 + X ^ 2 + 1 : ℤ[X]) = (X + 1) * (C 2 * X ^ 2 - X + 1) := by
    rw [show (C 2 : ℤ[X]) = 2 by norm_num]; ring
  have hf2 : (C 2 * X ^ 3 - X ^ 2 - 1 : ℤ[X]) = (X - 1) * (C 2 * X ^ 2 + X + 1) := by
    rw [show (C 2 : ℤ[X]) = 2 by norm_num]; ring
  have hq1_r0 :=
    (show (C 2 * X ^ 2 - X + 1 : ℤ[X]) = quadCandPoly 2 1 1 (-1) 1 by
      rw [quadCandPoly_def]; simp [sub_eq_add_neg]) ▸
    quadCandPoly_roots_eq_zero_of_discrim_neg (q := 2) (a₁ := 1) (N := 1) (s₁ := -1) (s₂ := 1)
      (by omega) (by simp) (by rw [quadDiscrim_def]; norm_num)
  have hq2_r0 :=
    (show (C 2 * X ^ 2 + X + 1 : ℤ[X]) = quadCandPoly 2 1 1 1 1 by
      rw [quadCandPoly_def]; simp) ▸
    quadCandPoly_roots_eq_zero_of_discrim_neg (q := 2) (a₁ := 1) (N := 1) (s₁ := 1) (s₂ := 1)
      (by omega) (by simp) (by rw [quadDiscrim_def]; norm_num)
  have hq1_mem : (C 2 * X ^ 2 - X + 1 : ℤ[X]) ∈ cantorPolySet 5 2 := by
    rw [show (C 2 * X ^ 2 - X + 1 : ℤ[X]) = intListToPoly [1, -1, 2] by
      rw [intListToPoly_three]; simp [sub_eq_add_neg]]
    exact intListToPoly_mem_cantorPolySet (by decide) (by decide) (by decide) rfl rfl
  have hq2_mem : (C 2 * X ^ 2 + X + 1 : ℤ[X]) ∈ cantorPolySet 5 2 := by
    rw [show (C 2 * X ^ 2 + X + 1 : ℤ[X]) = intListToPoly [1, 1, 2] by
      rw [intListToPoly_three]; simp]
    exact intListToPoly_mem_cantorPolySet (by decide) (by decide) (by decide) rfl rfl
  have hc1 : (C 2 * X ^ 3 - X ^ 2 + 1 : ℤ[X]) = intListToPoly [1, 0, -1, 2] := by
    rw [intListToPoly_four]; simp [sub_eq_add_neg]
  have hc2 : (C 2 * X ^ 3 + X ^ 2 - 1 : ℤ[X]) = intListToPoly [-1, 0, 1, 2] := by
    rw [intListToPoly_four]; simp [sub_eq_add_neg]
  refine ⟨hf1, not_irreducible_of_mul_linear hf1 (Polynomial.natDegree_X_add_C 1)
      (by rw [(mem_cantorPolySet.mp hq1_mem).2.2.2.1]; omega),
    unique_real_root_of_mul_quadratic_no_roots hf1 (mem_cantorPolySet.mp hq1_mem).2.2.1.ne_zero
      hq1_r0 (fun x ↦ by
        rw [map_add, aeval_X, map_one]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩),
    mem_cantorRealSet.mpr ⟨isAlgebraic_one.neg, cantorHeight_neg_one⟩,
    ncard_nonreal_of_linear_mul hf1
      (fun z hz ↦ linear_complex_im_zero (a := 1) (b := 1) one_ne_zero z (by simpa using hz))
      (ncard_nonreal_of_roots_zero hq1_mem hq1_r0),
    hf2, not_irreducible_of_mul_linear hf2 (Polynomial.natDegree_X_sub_C 1)
      (by rw [(mem_cantorPolySet.mp hq2_mem).2.2.2.1]; omega),
    unique_real_root_of_mul_quadratic_no_roots hf2 (mem_cantorPolySet.mp hq2_mem).2.2.1.ne_zero
      hq2_r0 (fun x ↦ by
        rw [map_sub, aeval_X, map_one]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩),
    mem_cantorRealSet.mpr ⟨isAlgebraic_one, cantorHeight_one⟩,
    ncard_nonreal_of_linear_mul hf2
      (fun z hz ↦ linear_complex_im_zero (a := 1) (b := -1) one_ne_zero z
        (by simpa [sub_eq_add_neg] using hz))
      (ncard_nonreal_of_roots_zero hq2_mem hq2_r0),
    hc1.symm ▸ intListToPoly_mem_cantorPolySet (by decide) (by decide) (by decide) rfl rfl,
    hc2.symm ▸ intListToPoly_mem_cantorPolySet (by decide) (by decide) (by decide) rfl rfl⟩

/-- At `n = 6, k = 4`, `2 X^4 - 1 ∈ cantorPolySet 6 4` has degree `4`,
`recordedComposition = [2, 1]`, `2` real roots `±(1 / 2)^(1 / 4)`, and `2` non-real complex
conjugate roots. -/
theorem example4_two_X_pow_four_sub_one :
    (C 2 * X ^ 4 - 1 : ℤ[X]) ∈ cantorPolySet 6 4 ∧
      recordedComposition (C 2 * X ^ 4 - 1 : ℤ[X]) = [2, 1] ∧
      (C 2 * X ^ 4 - 1 : ℤ[X]).natDegree = 4 ∧
      {x : ℝ | aeval x (C 2 * X ^ 4 - 1 : ℤ[X]) = 0} =
        {-((1 / 2 : ℝ) ^ (1 / 4 : ℝ)), (1 / 2 : ℝ) ^ (1 / 4 : ℝ)} ∧
      ((C 2 * X ^ 4 - 1 : ℤ[X]).map (Int.castRingHom ℝ)).roots.toFinset.card = 2 ∧
      {z : ℂ | z.im ≠ 0 ∧ aeval z (C 2 * X ^ 4 - 1 : ℤ[X]) = 0}.ncard = 2 := by
  have hp : (C 2 * X ^ 4 - 1 : ℤ[X]) = intListToPoly [-1, 0, 0, 0, 2] := by
    rw [intListToPoly_five]; simp [sub_eq_add_neg]
  have hmem : (C 2 * X ^ 4 - 1 : ℤ[X]) ∈ cantorPolySet 6 4 :=
    hp.symm ▸ intListToPoly_mem_cantorPolySet (l := [-1, 0, 0, 0, 2])
      (by decide) (by decide) (by decide) rfl (by decide)
  obtain ⟨hprim, _, hirr, hdeg, _⟩ := mem_cantorPolySet.mp hmem
  have hcard : ((C 2 * X ^ 4 - 1 : ℤ[X]).map (Int.castRingHom ℝ)).roots.toFinset.card = 2 := by
    rw [hp, ← sturmRootCount_eq_card_roots (intListToPoly_ne_zero_of_getLastD_pos (by decide))]
    decide
  have hnc := ncard_nonreal_add_card_real_roots_of_irreducible hprim hirr
  rw [hcard, hdeg] at hnc
  set r : ℝ := (1 / 2 : ℝ) ^ (1 / 4 : ℝ)
  have hr4 : r ^ 4 = 1 / 2 := by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  refine ⟨hmem, ?_, hdeg, ?_, hcard, by omega⟩
  · rw [recordedComposition_def, hp, fallingAbsCoeffs_intListToPoly (by decide)]; rfl
  · ext x; simp only [Set.mem_ofPred_eq, map_sub, map_mul, map_pow, map_one, map_ofNat, aeval_X,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [show ((2 : ℝ) * x ^ 4 - 1 : ℝ) = 2 * (x + r) * (x - r) * (x ^ 2 + r ^ 2) by
        calc (2 : ℝ) * x ^ 4 - 1 = 2 * (x ^ 4 - r ^ 4) := by rw [hr4]; ring
          _ = 2 * (x + r) * (x - r) * (x ^ 2 + r ^ 2) := by ring,
      mul_eq_zero, or_iff_left (by positivity : (0 : ℝ) < x ^ 2 + r ^ 2).ne',
      mul_assoc, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
      mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero]

end Section2Examples

end Papers.arxiv_2307_10645
