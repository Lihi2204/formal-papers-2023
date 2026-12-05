module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Anisimov, G. A. Kameneva, V. V.
   Vershinin, "On the generating function and growth of the positive singular braid monoid",
   arXiv:2311.00881, https://arxiv.org/abs/2311.00881, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107641. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Divisibility.Lcm
public import PaperLib.RingTheory.PowerSeries.SemiringRational
public import Papers.arxiv_2311_00881.ComplementedMonoid
public import Papers.arxiv_2311_00881.CubeCondition
public import Papers.arxiv_2311_00881.Defs

/-!
# Rationality of the Generating Function of $SB_n^+$ for Arbitrary Strand Count

This module proves Theorem 1 of Anisimov, Kameneva, and Vershinin: for every
$n \in \mathbb{N}$, the spherical growth generating function
$f^{[n]}(t) = \sum_{k \ge 0} b_k^{[n]} t^k$ of the positive singular braid monoid $SB_n^+$ is
rational over $\mathbb{Z}$ (and hence over $\mathbb{R}$).

Using Dehornoy's cube condition `sbComplementPresentation_cubeCondition` from `CubeCondition`, we
deduce two-sided cancellativity, conditional right least common multiples, the inclusion–exclusion
denominator polynomial `sbDenomPoly n`, explicit formulas for $n = 1, 2$, and the $n = 4$
overlap witness (`erratum_sec3_four_strands_overlap`) explaining why the Subsection 3.1
predecessor recurrence overcounts $b_2^{[4]} = 29$ as $32$.

## Main declarations

- `Papers.arxiv_2311_00881.instIsLeftCancelMul`, `Papers.arxiv_2311_00881.instIsRightCancelMul`,
  `Papers.arxiv_2311_00881.ofGen_mul_eq_ofGen_mul_iff`,
  `Papers.arxiv_2311_00881.mul_ofGen_eq_mul_ofGen_iff`,
  `Papers.arxiv_2311_00881.exists_isRightLcm_of_common_mul`: two-sided cancellativity, normal-form
  factorization of generator products, and conditional right-LCMs in $SB_n^+$.
- `Papers.arxiv_2311_00881.sbDenomPoly`, `Papers.arxiv_2311_00881.sbDenomPoly_coeff_zero`,
  `Papers.arxiv_2311_00881.sbDenomPoly_mul_sbGeneratingSeries`,
  `Papers.arxiv_2311_00881.sbGeneratingSeries_eq_quasiInv`,
  `Papers.arxiv_2311_00881.isSemiringRational_sbGeneratingSeries`,
  `isSemiringRational_sbGeneratingSeriesReal`: Theorem 1 and explicit inclusion–exclusion
  denominator polynomial for all
  $n \in \mathbb{N}$.
- `Papers.arxiv_2311_00881.sbDenomPoly_one`, `Papers.arxiv_2311_00881.sbDenomPoly_two`,
  `Papers.arxiv_2311_00881.sbCount_two`: exact formulas for $n = 1$ and $n = 2$.
- `Papers.arxiv_2311_00881.sbCount_four_two`, `Papers.arxiv_2311_00881.sec3LengthOnePred4`,
  `Papers.arxiv_2311_00881.erratum_sec3_four_strands_overlap`: exact length-$2$ count
  $b_2^{[4]} = 29$ and counterexample witnessing why the Subsection 3.1 predecessor system
  overcounts $b_2^{[4]}$ as $32$ when $n = 4$.

## Source correspondence

Corresponds to Section 2 and Subsection 3.1 of A. L. Anisimov, G. A. Kameneva, and V. V.
Vershinin, *On the generating function
and growth of the positive singular braid monoid* (`arXiv:2311.00881`).

## Formalization Notes

In Subsection 3.1 of `arXiv:2311.00881`, the partition into right-divisor sets $M_n^j$ and the
predecessor rules `\mathrm{Pred}(g_i)` (equations `\label{sys}`–`\label{sysy}`) assume a unique
maximal right divisor among $\{g_1, \dots, g_m\}$ and treat all $x_j$ as predecessors of $x_k$.
For $n = 4$, far generators commute ($x_1 x_3 = x_3 x_1$, $x_1 \sigma_3 = \sigma_3 x_1$,
$x_3 \sigma_1 = \sigma_1 x_3$), so $x_1 x_3$ admits two incomparable maximal right divisors $x_1$
and $x_3$ and the predecessor formula counts $32$ length-$2$ elements instead of $b_2^{[4]} = 29$
(`Papers.arxiv_2311_00881.erratum_sec3_four_strands_overlap`). Theorem 1 itself remains valid
for all $n \in \mathbb{N}$ via Dehornoy's cube condition and inclusion–exclusion.
-/

@[expose] public section

namespace Papers.arxiv_2311_00881

/-! ### Cancellativity, right-LCMs, and Theorem 1 -/

section Theorem1AndCancellation

/-- `PositiveSingularBraidMonoid n` is left-cancellative for every $n \in \mathbb{N}$. -/
instance instIsLeftCancelMul (n : ℕ) : IsLeftCancelMul (PositiveSingularBraidMonoid n) where
  mul_left_cancel x y z h := by
    have _ := (sbComplementPresentation n).isLeftCancelMul
      (sbComplementPresentation_cubeCondition n)
    apply (sbComplementEquiv n).symm.injective
    have h' : (sbComplementEquiv n).symm x * (sbComplementEquiv n).symm y =
        (sbComplementEquiv n).symm x * (sbComplementEquiv n).symm z := by
      simpa [map_mul] using congrArg (sbComplementEquiv n).symm h
    exact mul_left_cancel h'

/-- `PositiveSingularBraidMonoid n` is right-cancellative for every $n \in \mathbb{N}$
(by left-cancellativity and word-reversal anti-automorphism `reverseSymm`). -/
instance instIsRightCancelMul (n : ℕ) : IsRightCancelMul (PositiveSingularBraidMonoid n) where
  mul_right_cancel x y z h := by
    apply reverseSymm_injective n
    have hr : reverseSymm x * reverseSymm y = reverseSymm x * reverseSymm z := by
      simpa only [reverseSymm_mul] using congrArg (reverseSymm (n := n)) h
    exact mul_left_cancel hr

/-- Characterization of generator-prefix equalities in $SB_n^+$ for arbitrary $n \in \mathbb{N}$. -/
theorem ofGen_mul_eq_ofGen_mul_iff (n : ℕ) (a b : Gen n)
    (u v : PositiveSingularBraidMonoid n) :
    ofGen a * u = ofGen b * v ↔
      ∃ uab uba : List (Gen n), ∃ w : PositiveSingularBraidMonoid n,
        sbComp n a b = some uab ∧ sbComp n b a = some uba ∧
        u = ofWord uab * w ∧ v = ofWord uba * w := by
  constructor
  · intro h
    have hc : (sbComplementPresentation n).gen a * (sbComplementEquiv n).symm u =
        (sbComplementPresentation n).gen b * (sbComplementEquiv n).symm v := by
      apply (sbComplementEquiv n).injective
      simpa [map_mul] using h
    rcases ((sbComplementPresentation n).gen_mul_eq_gen_mul_iff
      (sbComplementPresentation_cubeCondition n) a b _ _).mp hc with
      ⟨uab, uba, w, huab, huba, hu, hv⟩
    refine ⟨uab, uba, sbComplementEquiv n w, huab, huba, ?_, ?_⟩
    · simpa [map_mul] using congrArg (sbComplementEquiv n) hu
    · simpa [map_mul] using congrArg (sbComplementEquiv n) hv
  · rintro ⟨uab, uba, w, huab, huba, rfl, rfl⟩
    have hpos := congrArg (sbComplementEquiv n)
      ((sbComplementPresentation n).gen_mul_ofWord_comp huab huba)
    simp only [map_mul, sbComplementEquiv_gen, sbComplementEquiv_ofWord] at hpos
    rw [← mul_assoc, ← mul_assoc]
    exact congrArg (· * w) hpos

/-- Characterization of generator-suffix equalities in $SB_n^+$ for arbitrary $n \in \mathbb{N}$
(dual to `ofGen_mul_eq_ofGen_mul_iff` via `reverseSymm`). -/
theorem mul_ofGen_eq_mul_ofGen_iff (n : ℕ) (a b : Gen n)
    (u v : PositiveSingularBraidMonoid n) :
    u * ofGen a = v * ofGen b ↔
      ∃ uab uba : List (Gen n), ∃ z : PositiveSingularBraidMonoid n,
        sbComp n a b = some uab ∧ sbComp n b a = some uba ∧
        u = z * ofWord uab.reverse ∧ v = z * ofWord uba.reverse := by
  constructor
  · intro h
    have hrev := congrArg (reverseSymm (n := n)) h
    rw [reverseSymm_mul, reverseSymm_mul, reverseSymm_ofGen, reverseSymm_ofGen] at hrev
    rcases (ofGen_mul_eq_ofGen_mul_iff n a b _ _).mp hrev with
      ⟨uab, uba, w, huab, huba, hu, hv⟩
    refine ⟨uab, uba, reverseSymm w, huab, huba, ?_, ?_⟩
    · have hu' := congrArg (reverseSymm (n := n)) hu
      rwa [reverseSymm_reverseSymm, reverseSymm_mul, reverseSymm_ofWord] at hu'
    · have hv' := congrArg (reverseSymm (n := n)) hv
      rwa [reverseSymm_reverseSymm, reverseSymm_mul, reverseSymm_ofWord] at hv'
  · rintro ⟨uab, uba, z, huab, huba, rfl, rfl⟩
    apply reverseSymm_injective n
    simp only [reverseSymm_mul, reverseSymm_ofGen, reverseSymm_ofWord, List.reverse_reverse]
    exact (ofGen_mul_eq_ofGen_mul_iff n a b _ _).mpr ⟨uab, uba, reverseSymm z, huab, huba, rfl, rfl⟩

/-- Any two elements of $SB_n^+$ admitting a common right multiple admit a right least common
multiple. -/
theorem exists_isRightLcm_of_common_mul (n : ℕ) {x y : PositiveSingularBraidMonoid n}
    (h : ∃ u v : PositiveSingularBraidMonoid n, x * u = y * v) :
    ∃ r : PositiveSingularBraidMonoid n, Monoid.IsRightLcm x y r := by
  rcases h with ⟨u, v, huv⟩
  have hc : ∃ u' v', (sbComplementEquiv n).symm x * u' = (sbComplementEquiv n).symm y * v' :=
    ⟨(sbComplementEquiv n).symm u, (sbComplementEquiv n).symm v, by
      simpa [map_mul] using congrArg (sbComplementEquiv n).symm huv⟩
  rcases (sbComplementPresentation n).exists_isRightLcm_of_common_mul
    (sbComplementPresentation_cubeCondition n) hc with ⟨r, hr1, hr2, hr3⟩
  refine ⟨sbComplementEquiv n r, ?_, ?_, fun z hxz hyz ↦ ?_⟩
  · rcases hr1 with ⟨q, hq⟩
    exact ⟨sbComplementEquiv n q, by simpa [map_mul] using congrArg (sbComplementEquiv n) hq⟩
  · rcases hr2 with ⟨q, hq⟩
    exact ⟨sbComplementEquiv n q, by simpa [map_mul] using congrArg (sbComplementEquiv n) hq⟩
  · have hxz' : Monoid.LeftDvd ((sbComplementEquiv n).symm x) ((sbComplementEquiv n).symm z) := by
      rcases hxz with ⟨q, hq⟩
      exact ⟨(sbComplementEquiv n).symm q, by
        simpa [map_mul] using congrArg (sbComplementEquiv n).symm hq⟩
    have hyz' : Monoid.LeftDvd ((sbComplementEquiv n).symm y) ((sbComplementEquiv n).symm z) := by
      rcases hyz with ⟨q, hq⟩
      exact ⟨(sbComplementEquiv n).symm q, by
        simpa [map_mul] using congrArg (sbComplementEquiv n).symm hq⟩
    rcases hr3 ((sbComplementEquiv n).symm z) hxz' hyz' with ⟨q, hq⟩
    exact ⟨sbComplementEquiv n q, by simpa [map_mul] using congrArg (sbComplementEquiv n) hq⟩

/-- The canonical inclusion–exclusion denominator polynomial $D_n(X) \in \mathbb{Z}[X]$ of the
positive singular braid monoid $SB_n^+$ on $n$ strands. -/
noncomputable def sbDenomPoly (n : ℕ) : Polynomial ℤ :=
  (sbComplementPresentation n).denomPoly

/-- Definitional formula for `sbDenomPoly n`. -/
theorem sbDenomPoly_def (n : ℕ) :
    sbDenomPoly n = (sbComplementPresentation n).denomPoly := rfl

/-- The constant coefficient of `sbDenomPoly n` equals `1` for every $n \in \mathbb{N}$. -/
@[simp]
theorem sbDenomPoly_coeff_zero (n : ℕ) : (sbDenomPoly n).coeff 0 = 1 :=
  (sbComplementPresentation n).denomPoly_coeff_zero (sbComplementPresentation_cubeCondition n)

/-- Polynomial-series inversion identity for $SB_n^+$: $D_n(t) f^{[n]}(t) = 1$ in $\mathbb{Z}[[t]]$
for every $n \in \mathbb{N}$. -/
theorem sbDenomPoly_mul_sbGeneratingSeries (n : ℕ) :
    (sbDenomPoly n : PowerSeries ℤ) * sbGeneratingSeries n = 1 := by
  rw [sbDenomPoly_def, ← growthSeries_sbComplementPresentation n]
  exact (sbComplementPresentation n).denomPoly_mul_growthSeries
    (sbComplementPresentation_cubeCondition n)

/-- Real polynomial-series inversion identity for $SB_n^+$: $D_n(t) f^{[n]}(t) = 1$ in
$\mathbb{R}[[t]]$ for every $n \in \mathbb{N}$. -/
theorem sbDenomPoly_mul_sbGeneratingSeriesReal (n : ℕ) :
    ((sbDenomPoly n).map (Int.castRingHom ℝ) : PowerSeries ℝ) * sbGeneratingSeriesReal n = 1 := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom ℝ))
    (sbDenomPoly_mul_sbGeneratingSeries n)
  simpa [map_mul, map_one, ← sbGeneratingSeriesReal_eq_map] using hmap

/-- Explicit quasi-inverse representation of $f^{[n]}(t)$ over $\mathbb{Z}$ for all
$n \in \mathbb{N}$: $f^{[n]}(t) = (1 - (1 - D_n(t)))^*$. -/
theorem sbGeneratingSeries_eq_quasiInv (n : ℕ) :
    sbGeneratingSeries n =
      PowerSeries.quasiInv ((1 - sbDenomPoly n : Polynomial ℤ) : PowerSeries ℤ) := by
  let q : Polynomial ℤ := 1 - sbDenomPoly n
  have hqprop : PowerSeries.IsProper (q : PowerSeries ℤ) := by
    rw [PowerSeries.isProper_iff_coeff_zero, Polynomial.coeff_coe]
    simp [q, sbDenomPoly_coeff_zero n]
  have h1 : (1 : PowerSeries ℤ) - (q : PowerSeries ℤ) = (sbDenomPoly n : PowerSeries ℤ) := by
    simp [q]
  calc sbGeneratingSeries n
      = 1 * sbGeneratingSeries n := (one_mul _).symm
    _ = (PowerSeries.quasiInv (q : PowerSeries ℤ) * (1 - (q : PowerSeries ℤ))) *
          sbGeneratingSeries n := by rw [PowerSeries.quasiInv_mul_one_sub hqprop]
    _ = PowerSeries.quasiInv (q : PowerSeries ℤ) *
          ((sbDenomPoly n : PowerSeries ℤ) * sbGeneratingSeries n) := by rw [mul_assoc, h1]
    _ = PowerSeries.quasiInv (q : PowerSeries ℤ) := by
          rw [sbDenomPoly_mul_sbGeneratingSeries n, mul_one]

/-- **Theorem 1**: for every $n \in \mathbb{N}$, the generating function
$f^{[n]}(t) = \sum_{k \ge 0} b_k^{[n]} t^k$ of the positive singular braid monoid $SB_n^+$ is
rational over $\mathbb{Z}$. -/
theorem isSemiringRational_sbGeneratingSeries (n : ℕ) :
    PowerSeries.IsSemiringRational (sbGeneratingSeries n) := by
  rw [← growthSeries_sbComplementPresentation n]
  exact (sbComplementPresentation n).isSemiringRational_growthSeries
    (sbComplementPresentation_cubeCondition n)

/-- **Theorem 1 over $\mathbb{R}$**: for every $n \in \mathbb{N}$, the real
generating function $f^{[n]}(t) \in \mathbb{R}[[t]]$ of $SB_n^+$ is rational. -/
theorem isSemiringRational_sbGeneratingSeriesReal (n : ℕ) :
    PowerSeries.IsSemiringRational (sbGeneratingSeriesReal n) := by
  rw [sbGeneratingSeriesReal_eq_map]
  exact (isSemiringRational_sbGeneratingSeries n).map (Int.castRingHom ℝ)

/-- Uniqueness of polynomial reciprocals for $f^{[n]}(t)$: any integer polynomial $p(t)$ with
$p(t) f^{[n]}(t) = 1$ equals `sbDenomPoly n`. -/
theorem sbDenomPoly_eq_of_mul_sbGeneratingSeries_eq_one {n : ℕ} {p : Polynomial ℤ}
    (hp : (p : PowerSeries ℤ) * sbGeneratingSeries n = 1) :
    sbDenomPoly n = p := by
  apply Polynomial.coe_injective
  calc (sbDenomPoly n : PowerSeries ℤ)
      = (sbDenomPoly n : PowerSeries ℤ) * ((p : PowerSeries ℤ) * sbGeneratingSeries n) := by
          rw [hp, mul_one]
    _ = (p : PowerSeries ℤ) * ((sbDenomPoly n : PowerSeries ℤ) * sbGeneratingSeries n) := by
          ring
    _ = (p : PowerSeries ℤ) := by rw [sbDenomPoly_mul_sbGeneratingSeries n, mul_one]

/-- On $1$ strand, $SB_1^+ = \{1\}$, $f^{[1]}(t) = 1$, and `sbDenomPoly 1 = 1`. -/
theorem sbDenomPoly_one : sbDenomPoly 1 = 1 := by
  apply sbDenomPoly_eq_of_mul_sbGeneratingSeries_eq_one
  have hf1 : sbGeneratingSeries 1 = 1 := by
    ext k
    cases k with
    | zero => simp
    | succ k =>
      have hempty : lengthSlice 1 (k + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [mem_lengthSlice_iff] at hx
        obtain ⟨w, rfl⟩ := ofWord_surjective 1 x
        cases w with
        | nil => simp at hx
        | cons g _ =>
          cases g with
          | sigma i => exact Fin.elim0 i
          | sing i => exact Fin.elim0 i
      simp [sbCount_def, hempty]
  rw [hf1, mul_one, Polynomial.coe_one]

private def sb2ToProd : PositiveSingularBraidMonoid 2 →* Multiplicative ℕ × Multiplicative ℕ :=
  lift
    (fun _ ↦ (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0))
    (fun _ ↦ (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1))
    (fun {i j} h ↦ by omega)
    (fun {i j} h ↦ by omega)
    (fun _ ↦ by ext <;> simp)
    (fun {i j} h ↦ by omega)
    (fun {i j} h ↦ by omega)
    (fun {i j} h ↦ by omega)

private def prodToSb2 (p : Multiplicative ℕ × Multiplicative ℕ) : PositiveSingularBraidMonoid 2 :=
  sigma (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd p.1 *
    sing (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd p.2

private lemma prodToSb2_sb2ToProd (x : PositiveSingularBraidMonoid 2) :
    prodToSb2 (sb2ToProd x) = x := by
  induction x using induction_on with
  | one => simp [prodToSb2, sb2ToProd]
  | hsigma i => fin_cases i; simp [prodToSb2, sb2ToProd]
  | hsing i => fin_cases i; simp [prodToSb2, sb2ToProd]
  | hmul a b ha hb =>
    have hcomm : Commute (sigma (n := 2) (0 : Fin 1)) (sing (n := 2) (0 : Fin 1)) :=
      Commute.symm (sing_mul_sigma_self (n := 2) (0 : Fin 1))
    conv_rhs => rw [← ha, ← hb]
    simp only [prodToSb2, map_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul, pow_add]
    calc sigma (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd a).1 *
            sigma (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd b).1 *
            (sing (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd a).2 *
              sing (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd b).2)
        = sigma (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd a).1 *
            (sigma (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd b).1 *
              sing (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd a).2) *
            sing (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd b).2 := by
            simp only [mul_assoc]
      _ = sigma (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd a).1 *
            (sing (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd a).2 *
              sigma (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd b).1) *
            sing (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd b).2 := by
            rw [(hcomm.pow_pow _ _).eq]
      _ = (sigma (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd a).1 *
              sing (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd a).2) *
            (sigma (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd b).1 *
              sing (n := 2) (0 : Fin 1) ^ Multiplicative.toAdd (sb2ToProd b).2) := by
            simp only [mul_assoc]

/-- On $2$ strands, $SB_2^+ \cong \mathbb{N}^2$ is free commutative of rank $2$, so
$b_k^{[2]} = k + 1$ for every $k \in \mathbb{N}$. -/
theorem sbCount_two (k : ℕ) : sbCount 2 k = k + 1 := by
  classical
  rw [sbCount_def]
  have himg : (Finset.range (k + 1)).image
      (fun i ↦ sigma (n := 2) (0 : Fin 1) ^ i * sing (n := 2) (0 : Fin 1) ^ (k - i)) =
      lengthSlice 2 k := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, mem_lengthSlice_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [wordLen_mul, wordLen_pow, wordLen_pow, wordLen_sigma, wordLen_sing]
      omega
    · intro hx
      rw [← prodToSb2_sb2ToProd x] at hx ⊢
      let a := Multiplicative.toAdd (sb2ToProd x).1
      let b := Multiplicative.toAdd (sb2ToProd x).2
      change wordLen (sigma (n := 2) (0 : Fin 1) ^ a * sing (n := 2) (0 : Fin 1) ^ b) = k at hx
      rw [wordLen_mul, wordLen_pow, wordLen_pow, wordLen_sigma, wordLen_sing] at hx
      refine ⟨a, by omega, ?_⟩
      have hb : b = k - a := by omega
      change sigma (n := 2) (0 : Fin 1) ^ a * sing (n := 2) (0 : Fin 1) ^ (k - a) =
        sigma (n := 2) (0 : Fin 1) ^ a * sing (n := 2) (0 : Fin 1) ^ b
      rw [hb]
  rw [← himg, Finset.card_image_of_injOn, Finset.card_range]
  intro i _ j _ hij
  have h1 := congrArg (fun x ↦ Multiplicative.toAdd (sb2ToProd x).1) hij
  simpa [sb2ToProd] using h1

/-- On $2$ strands, `sbDenomPoly 2 = (1 - X)^2`, corresponding to
$f^{[2]}(t) = \frac{1}{(1 - t)^2}$. -/
theorem sbDenomPoly_two : sbDenomPoly 2 = (1 - Polynomial.X) ^ 2 := by
  apply sbDenomPoly_eq_of_mul_sbGeneratingSeries_eq_one
  have hstep : (1 - PowerSeries.X : PowerSeries ℤ) * sbGeneratingSeries 2 =
      PowerSeries.mk fun _ ↦ (1 : ℤ) := by
    ext m
    cases m with
    | zero =>
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
        PowerSeries.coeff_mk, coeff_sbGeneratingSeries, sbCount_two]
      norm_num
    | succ m =>
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        coeff_sbGeneratingSeries, sbCount_two, PowerSeries.coeff_mk]
      push_cast
      ring
  have hstep2 : (1 - PowerSeries.X : PowerSeries ℤ) * (PowerSeries.mk fun _ ↦ (1 : ℤ)) = 1 := by
    ext m
    cases m with
    | zero => simp
    | succ m =>
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, sub_self]
  rw [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sq, mul_assoc,
    hstep, hstep2]

/-! ### Section 3.1 four-strand overlap witness ($n = 4$) -/

private def genOrd4 : Gen 4 → Fin 6
  | .sigma i => ⟨i.val, by omega⟩
  | .sing i => ⟨3 + i.val, by omega⟩

private lemma genOrd4_injective : Function.Injective genOrd4 := by
  intro a b h
  rcases a with i | i <;> rcases b with j | j <;> simp only [genOrd4, Fin.mk.injEq] at h
  · exact congrArg Gen.sigma (Fin.ext h)
  · omega
  · omega
  · exact congrArg Gen.sing (Fin.ext (by omega))

private def canonicalPairs4 : Finset (Gen 4 × Gen 4) :=
  Finset.univ.filter fun p ↦ !(sbComp 4 p.1 p.2 == some [p.2] && genOrd4 p.2 < genOrd4 p.1)

private lemma card_canonicalPairs4 : canonicalPairs4.card = 29 := by decide

/-- On $4$ strands, the exact number of elements of length $2$ in $SB_4^+$ is $b_2^{[4]} = 29$
($6^2 = 36$ length-$2$ words minus the $7$ commuting pairs $\sigma_1 \sigma_3 = \sigma_3 \sigma_1$,
$x_1 x_3 = x_3 x_1$, $x_i \sigma_i = \sigma_i x_i$ for $i \in \{1, 2, 3\}$, and
$x_1 \sigma_3 = \sigma_3 x_1$, $x_3 \sigma_1 = \sigma_1 x_3$). -/
theorem sbCount_four_two : sbCount 4 2 = 29 := by
  classical
  rw [sbCount_def]
  have himg : canonicalPairs4.image (fun p ↦ ofGen p.1 * ofGen p.2) = lengthSlice 4 2 := by
    ext x
    simp only [Finset.mem_image, mem_lengthSlice_iff]
    constructor
    · rintro ⟨⟨a, b⟩, _, rfl⟩
      rw [wordLen_mul, wordLen_ofGen, wordLen_ofGen]
    · intro hx
      obtain ⟨w, rfl⟩ := ofWord_surjective 4 x
      rw [wordLen_ofWord] at hx
      rcases w with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hx
      by_cases hswap : sbComp 4 a b = some [b] ∧ genOrd4 b < genOrd4 a
      · refine ⟨(b, a), ?_, ?_⟩
        · simp only [canonicalPairs4, Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
          exact Or.inr (le_of_lt hswap.2)
        · have hba := (sbComp_singleton_eq hswap.1).2
          have heq := congrArg (sbComplementEquiv 4)
            ((sbComplementPresentation 4).gen_mul_ofWord_comp hswap.1 hba)
          simpa [map_mul, sbComplementEquiv_gen, sbComplementEquiv_ofWord, ofWord_cons] using
            heq.symm
      · refine ⟨(a, b), ?_, by simp⟩
        simp only [canonicalPairs4, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
          not_lt]
        by_cases hc : sbComp 4 a b = some [b]
        · exact Or.inr (not_lt.mp fun hlt ↦ hswap ⟨hc, hlt⟩)
        · exact Or.inl hc
  rw [← himg, Finset.card_image_of_injOn, card_canonicalPairs4]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
  have heq' : ofGen a * ofGen b = ofGen c * ofGen d := heq
  rcases (ofGen_mul_eq_ofGen_mul_iff 4 a c (ofGen b) (ofGen d)).mp heq' with
    ⟨uac, uca, w, huac, huca, hb_eq, hd_eq⟩
  have hlen := congrArg wordLen hb_eq
  rw [wordLen_ofGen, wordLen_mul, wordLen_ofWord] at hlen
  cases uac with
  | nil =>
    have hac : a = c := by
      by_contra hne
      exact (sbComplementPresentation 4).ne_nil_of_ne hne huac rfl
    subst hac
    rw [sbComp_self] at huca; cases huca
    simp only [ofWord_nil, one_mul] at hb_eq hd_eq
    have hbd : b = d := ofGen_injective 4 (hb_eq.trans hd_eq.symm)
    subst hbd
    rfl
  | cons b' uac' =>
    cases uac' with
    | cons _ _ => simp at hlen; omega
    | nil =>
      have hw0 : wordLen w = 0 := by change 1 = 1 + wordLen w at hlen; omega
      rw [wordLen_eq_zero_iff] at hw0
      subst hw0
      simp only [ofWord_singleton, mul_one] at hb_eq
      have hbb' : b' = b := ofGen_injective 4 hb_eq.symm
      subst hbb'
      obtain ⟨rfl, hca_single⟩ := sbComp_singleton_eq huac
      rw [hca_single] at huca
      injection huca with huca_eq
      subst huca_eq
      simp only [ofWord_singleton, mul_one] at hd_eq
      have hda' : a = d := ofGen_injective 4 hd_eq.symm
      subst hda'
      simp only [Finset.mem_coe, canonicalPairs4, Finset.mem_filter, Finset.mem_univ, true_and,
        huac, hca_single, beq_self_eq_true, Bool.true_and, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt] at hab hcd
      have hab_eq : a = b' := genOrd4_injective (le_antisymm hab hcd)
      subst hab_eq
      rfl

/-- The Subsection 3.1 predecessor relation on length-$1$ generators of $SB_4^+$ as stated in
lines 360–364 of `arXiv:2311.00881`:
- For $\sigma_k$, $\mathrm{Pred}(\sigma_k) = \mathrm{Pred}_\Delta(\sigma_k) \cup \{x_1, x_2, x_3\}$
  (among length-$1$ generators, $\sigma_k$ and all $x_j$).
- For $x_k$, $\mathrm{Pred}(x_k)$ consists of all $x_j$ together with all divisors of $\Delta_4$
  not having $\sigma_k$ or $\sigma_k \sigma_{k-1}$ as right divisors (among length-$1$ generators,
  all $x_j$ and all $\sigma_j$ with $j \ne k$). -/
def sec3LengthOnePred4 : Gen 4 → Gen 4 → Bool
  | .sigma k, .sigma j => j == k
  | .sigma _, .sing _ => true
  | .sing k, .sigma j => j != k
  | .sing _, .sing _ => true

/-- **Erratum witness for Subsection 3.1 at $n = 4$**:
1. The Subsection 3.1 predecessor system predicts $5 + 27 = 32$ elements of length $2$ in $SB_4^+$
   ($5$ length-$2$ divisors of $\Delta_4$ plus $27$ length-$1$ predecessor pairs), whereas the true
   count is `sbCount 4 2 = 29` (`32 ≠ 29`).
2. Concretely, $x_1 x_3 = x_3 x_1$ (`sing 0 * sing 2 = sing 2 * sing 0`) admits two distinct
   incomparable maximal right divisors $x_1$ and $x_3$ among the $m = 4! + 3 = 27$ canonical
   elements, and `sec3LengthOnePred4` counts both $(x_1, x_3)$ and $(x_3, x_1)$ (as well as
   $(x_1, \sigma_3)$ vs $(\sigma_3, x_1)$ and $(x_3, \sigma_1)$ vs $(\sigma_1, x_3)$). -/
theorem erratum_sec3_four_strands_overlap :
    5 + ((Finset.univ : Finset (Gen 4 × Gen 4)).filter
      fun p ↦ sec3LengthOnePred4 p.1 p.2 = true).card = 32 ∧
    sbCount 4 2 = 29 ∧
    sing (n := 4) 0 * sing 2 = sing 2 * sing 0 ∧
    Monoid.RightDvd (sing (n := 4) 0 * sing 2) (sing 0) ∧
    Monoid.RightDvd (sing (n := 4) 0 * sing 2) (sing 2) ∧
    sec3LengthOnePred4 (.sing 0) (.sing 2) = true ∧
    sec3LengthOnePred4 (.sing 2) (.sing 0) = true := by
  refine ⟨by decide, sbCount_four_two,
    sing_mul_sing_comm (n := 4) (i := 0) (j := 2) (Or.inl (by decide)),
    ⟨sing 2, sing_mul_sing_comm (n := 4) (i := 0) (j := 2) (Or.inl (by decide))⟩,
    ⟨sing 0, rfl⟩, rfl, rfl⟩

end Theorem1AndCancellation

end Papers.arxiv_2311_00881
