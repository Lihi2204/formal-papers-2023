module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "Meromorphic Continuation Of
   Global Zeta Function For Number Fields", arXiv:2307.12007 (v1),
   https://arxiv.org/abs/2307.12007v1, DOI: https://doi.org/10.51483/IJPAMR.4.1.2024.109-125.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_2307_12007.RestrictedFourier

/-!
# Boundary Counterexample to Unguarded Proposition 1.3.2(iii)

This module formalizes the boundary counterexample for Section 1.3 (Proposition 1.3.2(iii),
`main.tex` lines 248–252) of Subham De, *Meromorphic Continuation Of Global Zeta Function For Number
Fields* (`arXiv:2307.12007v1`):

* On the compact circle group `Circle` with normalized Haar probability measure
  `TauCeti.haarProb Circle` (regarded as a single-factor restricted direct product with $H = \top$),
  we construct an explicit continuous integrable function $f \in C(\mathrm{Circle}) \cap
  L^1(\mathrm{Circle})$ via weighted lacunary Rudin–Shapiro polynomials whose Fourier transform
  `l1FourierTransform (TauCeti.haarProb Circle) f` fails to belong to
  $L^1(\widehat{\mathrm{Circle}}, d\chi)$.
* This demonstrates that Proposition 1.3.2(iii) requires the local ramified Fourier-integrability
  hypotheses $\widehat{f_\nu} \in L^1(\widehat{G_\nu})$ for $\nu \in S_0$.

## Main declarations

* `Papers.arxiv_2307_12007.exists_continuous_integrable_not_integrable_l1FourierTransform_circle`:
  existence of $f \in C(\mathrm{Circle}) \cap L^1(\mathrm{Circle})$ with
  $\hat{f} \notin L^1(\widehat{\mathrm{Circle}})$.

## Source correspondence

* Section 1.3 (`arXiv:2307.12007v1`, lines 248–252):
  - Proposition 1.3.2(iii) boundary counterexample:
    `exists_continuous_integrable_not_integrable_l1FourierTransform_circle`.

## Formalization notes

* In `arXiv:2307.12007v1`, Proposition 1.3.2(iii) (lines 248–252) asserts that
  $\hat{f} \in L^1(\hat{G})$ without assuming $\widehat{f_\nu} \in L^1(\widehat{G_\nu})$ at the
  finitely many ramified places $\nu \in S_0$.
  `exists_continuous_integrable_not_integrable_l1FourierTransform_circle` constructs a continuous
  integrable function on `Circle` whose Fourier coefficients fail to be summable on
  $\widehat{\mathrm{Circle}}$.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory MeasureTheory.Measure PontryaginDual Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2307_12007

section CircleCounterexample

private def circleZpowChar (n : ℤ) : PontryaginDual Circle where
  toFun z := z ^ n
  map_one' := one_zpow n
  map_mul' z₁ z₂ := mul_zpow z₁ z₂ n
  continuous_toFun := continuous_zpow n

@[simp]
private lemma circleZpowChar_apply (n : ℤ) (z : Circle) : circleZpowChar n z = z ^ n := rfl

@[simp]
private lemma circleZpowChar_zero : circleZpowChar 0 = 1 := by
  ext z; simp

private lemma circleZpowChar_injective : Function.Injective circleZpowChar := by
  intro m n hmn
  by_contra hne
  let k : ℤ := m - n
  have hk0 : k ≠ 0 := sub_ne_zero.mpr hne
  let θ : ℝ := 1 / (|(k : ℝ)| + 1)
  have hθ_pos : 0 < θ := by positivity
  have hkθ : |(k : ℝ) * θ| < Real.pi := by
    rw [abs_mul, abs_of_pos hθ_pos]
    have hlt1 : |(k : ℝ)| * (1 / (|(k : ℝ)| + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith [Real.two_le_pi]
  have heq := congrArg (fun χ : PontryaginDual Circle ↦ χ (Circle.exp θ)) hmn
  simp only [circleZpowChar_apply] at heq
  have hzpow : Circle.exp θ ^ k = 1 := by
    dsimp [k]; rw [sub_eq_add_neg, zpow_add, heq, zpow_neg, mul_inv_cancel]
  have hexpC : Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) = 1 := by
    have hval : ((Circle.exp θ ^ k : Circle) : ℂ) = 1 := congrArg Subtype.val hzpow
    rw [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul] at hval
    convert hval using 2; push_cast; ring
  rw [Complex.exp_eq_one_iff] at hexpC
  obtain ⟨r, hr⟩ := hexpC
  have hreal : (k : ℝ) * θ = r * (2 * Real.pi) := by
    apply Complex.ofReal_injective
    refine mul_right_cancel₀ Complex.I_ne_zero ?_
    rw [hr]; push_cast; ring
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [Int.cast_zero, zero_mul, mul_eq_zero] at hreal
    rcases hreal with hk | hθ0
    · exact hk0 (Int.cast_eq_zero.mp hk)
    · linarith
  · have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr0
    have hge : 2 * Real.pi ≤ |(k : ℝ) * θ| := by
      rw [hreal, abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]

private def rudinShapiroPair : ℕ → Circle → ℂ × ℂ
  | 0, _ => (1, 1)
  | k + 1, z =>
    let pq := rudinShapiroPair k z
    (pq.1 + ((z ^ (2 ^ k : ℕ) : Circle) : ℂ) * pq.2,
     pq.1 - ((z ^ (2 ^ k : ℕ) : Circle) : ℂ) * pq.2)

private lemma rudinShapiroPair_continuous (k : ℕ) : Continuous (rudinShapiroPair k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    dsimp only [rudinShapiroPair]
    have hpow : Continuous fun z : Circle ↦ ((z ^ (2 ^ k : ℕ) : Circle) : ℂ) :=
      continuous_subtype_val.comp (continuous_pow (2 ^ k))
    exact ((continuous_fst.comp ih).add (hpow.mul (continuous_snd.comp ih))).prodMk
      ((continuous_fst.comp ih).sub (hpow.mul (continuous_snd.comp ih)))

private lemma complex_parallelogram (u v : ℂ) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

private lemma rudinShapiroPair_norm_sq (k : ℕ) (z : Circle) :
    ‖(rudinShapiroPair k z).1‖ ^ 2 + ‖(rudinShapiroPair k z).2‖ ^ 2 = (2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [rudinShapiroPair, norm_one, one_pow, zero_add, pow_one]
    norm_num
  | succ k ih =>
    dsimp only [rudinShapiroPair]
    rw [complex_parallelogram, norm_mul, Circle.norm_coe, one_mul, ih, pow_succ]
    ring

private lemma rudinShapiroPair_fst_norm_le (m : ℕ) (z : Circle) :
    ‖(rudinShapiroPair (4 * m) z).1‖ ≤ 2 * (4 : ℝ) ^ m := by
  have hsq : ‖(rudinShapiroPair (4 * m) z).1‖ ^ 2 ≤ (2 * (4 : ℝ) ^ m) ^ 2 := by
    have h1 : ‖(rudinShapiroPair (4 * m) z).1‖ ^ 2 ≤ (2 : ℝ) ^ (4 * m + 1) := by
      linarith [rudinShapiroPair_norm_sq (4 * m) z, sq_nonneg ‖(rudinShapiroPair (4 * m) z).2‖]
    have h2 : (2 : ℝ) ^ (4 * m + 1) ≤ (2 * (4 : ℝ) ^ m) ^ 2 := by
      have hp : (2 : ℝ) ^ (4 * m + 1) = 2 * ((4 : ℝ) ^ m) ^ 2 := by
        calc (2 : ℝ) ^ (4 * m + 1) = 2 * (2 : ℝ) ^ (4 * m) := by ring
          _ = 2 * ((2 : ℝ) ^ 4) ^ m := by rw [pow_mul]
          _ = 2 * ((4 : ℝ) ^ 2) ^ m := by norm_num
          _ = 2 * ((4 : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm 2 m, pow_mul]
      nlinarith [sq_nonneg ((4 : ℝ) ^ m)]
    exact h1.trans h2
  nlinarith [norm_nonneg (rudinShapiroPair (4 * m) z).1,
    (show (0 : ℝ) ≤ 2 * (4 : ℝ) ^ m by positivity)]

private lemma integral_circle_zpow_eq_ite (k : ℤ) :
    (∫ z : Circle, ((z ^ k : Circle) : ℂ) ∂(TauCeti.haarProb Circle)) =
      if k = 0 then 1 else 0 := by
  have h1 : (fun z : Circle ↦ ((z ^ k : Circle) : ℂ)) =
      fun z : Circle ↦ ((circleZpowChar k z : Circle) : ℂ) := by
    ext z; rw [circleZpowChar_apply]
  rw [h1, PontryaginDual.integral_haarProb_eq_ite (circleZpowChar k)]
  by_cases hk : k = 0
  · simp [hk]
  · have hne : circleZpowChar k ≠ 1 := fun h ↦
      hk (circleZpowChar_injective (h.trans circleZpowChar_zero.symm))
    simp [hk, hne]

private lemma rudinShapiroPair_coeff (k : ℕ) (n : ℤ) :
    ((0 ≤ n ∧ n < (2 ^ k : ℕ)) →
      ‖∫ z : Circle, (rudinShapiroPair k z).1 * ((z ^ (-n) : Circle) : ℂ)
        ∂(TauCeti.haarProb Circle)‖ = 1 ∧
      ‖∫ z : Circle, (rudinShapiroPair k z).2 * ((z ^ (-n) : Circle) : ℂ)
        ∂(TauCeti.haarProb Circle)‖ = 1) ∧
    (¬(0 ≤ n ∧ n < (2 ^ k : ℕ)) →
      (∫ z : Circle, (rudinShapiroPair k z).1 * ((z ^ (-n) : Circle) : ℂ)
        ∂(TauCeti.haarProb Circle)) = 0 ∧
      (∫ z : Circle, (rudinShapiroPair k z).2 * ((z ^ (-n) : Circle) : ℂ)
        ∂(TauCeti.haarProb Circle)) = 0) := by
  induction k generalizing n with
  | zero =>
    simp only [rudinShapiroPair, pow_zero, Nat.cast_one, one_mul, integral_circle_zpow_eq_ite]
    constructor
    · intro hn
      have hn0 : n = 0 := by omega
      simp [hn0]
    · intro hn
      have hn0 : n ≠ 0 := by omega
      simp [hn0]
  | succ k ih =>
    have hshift : ∀ (q : Circle → ℂ) (z : Circle),
        (((z ^ (2 ^ k : ℕ) : Circle) : ℂ) * q z) * ((z ^ (-n) : Circle) : ℂ) =
          q z * ((z ^ (-(n - (2 ^ k : ℕ))) : Circle) : ℂ) := fun q z ↦ by
      have hz : (z ^ (2 ^ k : ℕ) : Circle) * z ^ (-n) = z ^ (-(n - (2 ^ k : ℕ))) := by
        rw [← zpow_natCast, ← zpow_add]
        congr 1; ring
      calc (((z ^ (2 ^ k : ℕ) : Circle) : ℂ) * q z) * ((z ^ (-n) : Circle) : ℂ)
          = q z * (((z ^ (2 ^ k : ℕ) : Circle) * z ^ (-n) : Circle) : ℂ) := by
            rw [Circle.coe_mul]; ring
        _ = q z * ((z ^ (-(n - (2 ^ k : ℕ))) : Circle) : ℂ) := by rw [hz]
    have hint1 : Integrable
        (fun z : Circle ↦ (rudinShapiroPair k z).1 * ((z ^ (-n) : Circle) : ℂ))
        (TauCeti.haarProb Circle) :=
      ((continuous_fst.comp (rudinShapiroPair_continuous k)).mul
        (continuous_subtype_val.comp (continuous_zpow (-n)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable
        (fun z : Circle ↦ (rudinShapiroPair k z).2 *
          ((z ^ (-(n - (2 ^ k : ℕ))) : Circle) : ℂ))
        (TauCeti.haarProb Circle) :=
      ((continuous_snd.comp (rudinShapiroPair_continuous k)).mul
        (continuous_subtype_val.comp (continuous_zpow _))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hadd_eq :
        (∫ z : Circle, (rudinShapiroPair (k + 1) z).1 * ((z ^ (-n) : Circle) : ℂ)
          ∂(TauCeti.haarProb Circle)) =
        (∫ z : Circle, (rudinShapiroPair k z).1 * ((z ^ (-n) : Circle) : ℂ)
          ∂(TauCeti.haarProb Circle)) +
        (∫ z : Circle, (rudinShapiroPair k z).2 *
          ((z ^ (-(n - (2 ^ k : ℕ))) : Circle) : ℂ) ∂(TauCeti.haarProb Circle)) := by
      have hpt : (fun z : Circle ↦ (rudinShapiroPair (k + 1) z).1 * ((z ^ (-n) : Circle) : ℂ)) =
          fun z ↦ (rudinShapiroPair k z).1 * ((z ^ (-n) : Circle) : ℂ) +
            (rudinShapiroPair k z).2 * ((z ^ (-(n - (2 ^ k : ℕ))) : Circle) : ℂ) := by
        ext z; dsimp only [rudinShapiroPair]; rw [add_mul]
        exact congrArg ((rudinShapiroPair k z).1 * ((z ^ (-n) : Circle) : ℂ) + ·)
          (hshift (fun w ↦ (rudinShapiroPair k w).2) z)
      rw [hpt, integral_add hint1 hint2]
    have hsub_eq :
        (∫ z : Circle, (rudinShapiroPair (k + 1) z).2 * ((z ^ (-n) : Circle) : ℂ)
          ∂(TauCeti.haarProb Circle)) =
        (∫ z : Circle, (rudinShapiroPair k z).1 * ((z ^ (-n) : Circle) : ℂ)
          ∂(TauCeti.haarProb Circle)) -
        (∫ z : Circle, (rudinShapiroPair k z).2 *
          ((z ^ (-(n - (2 ^ k : ℕ))) : Circle) : ℂ) ∂(TauCeti.haarProb Circle)) := by
      have hpt : (fun z : Circle ↦ (rudinShapiroPair (k + 1) z).2 * ((z ^ (-n) : Circle) : ℂ)) =
          fun z ↦ (rudinShapiroPair k z).1 * ((z ^ (-n) : Circle) : ℂ) -
            (rudinShapiroPair k z).2 * ((z ^ (-(n - (2 ^ k : ℕ))) : Circle) : ℂ) := by
        ext z; dsimp only [rudinShapiroPair]; rw [sub_mul]
        exact congrArg ((rudinShapiroPair k z).1 * ((z ^ (-n) : Circle) : ℂ) - ·)
          (hshift (fun w ↦ (rudinShapiroPair k w).2) z)
      rw [hpt, integral_sub hint1 hint2]
    have hpow_succ : ((2 ^ (k + 1) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) + ((2 ^ k : ℕ) : ℤ) := by
      push_cast; rw [pow_succ]; ring
    by_cases hlt : n < ((2 ^ k : ℕ) : ℤ)
    · have hout2 : ¬(0 ≤ n - ((2 ^ k : ℕ) : ℤ) ∧ n - ((2 ^ k : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ)) := by
        omega
      have hz2 : (∫ z : Circle, (rudinShapiroPair k z).2 *
          ((z ^ (-(n - (2 ^ k : ℕ))) : Circle) : ℂ) ∂(TauCeti.haarProb Circle)) = 0 :=
        ((ih (n - ((2 ^ k : ℕ) : ℤ))).2 hout2).2
      rw [hadd_eq, hsub_eq, hz2, add_zero, sub_zero]
      exact ⟨fun hn ↦ ⟨((ih n).1 ⟨hn.1, hlt⟩).1, ((ih n).1 ⟨hn.1, hlt⟩).1⟩,
        fun hn ↦ ⟨((ih n).2 (fun h ↦ hn ⟨h.1, by omega⟩)).1,
          ((ih n).2 (fun h ↦ hn ⟨h.1, by omega⟩)).1⟩⟩
    · have hout1 : ¬(0 ≤ n ∧ n < ((2 ^ k : ℕ) : ℤ)) := by omega
      have hz1 : (∫ z : Circle, (rudinShapiroPair k z).1 * ((z ^ (-n) : Circle) : ℂ)
          ∂(TauCeti.haarProb Circle)) = 0 :=
        ((ih n).2 hout1).1
      rw [hadd_eq, hsub_eq, hz1, zero_add, zero_sub]
      constructor
      · intro hn
        have hmem2 : 0 ≤ n - ((2 ^ k : ℕ) : ℤ) ∧ n - ((2 ^ k : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
          omega
        refine ⟨((ih (n - ((2 ^ k : ℕ) : ℤ))).1 hmem2).2, ?_⟩
        rw [norm_neg]
        exact ((ih (n - ((2 ^ k : ℕ) : ℤ))).1 hmem2).2
      · intro hn
        have hout2 : ¬(0 ≤ n - ((2 ^ k : ℕ) : ℤ) ∧ n - ((2 ^ k : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ)) := by
          omega
        have h0 := ((ih (n - ((2 ^ k : ℕ) : ℤ))).2 hout2).2
        rw [h0, neg_zero]
        exact ⟨rfl, rfl⟩

private def rudinShapiroBlock (m : ℕ) (z : Circle) : ℂ :=
  (((1 / 8 : ℝ) ^ m : ℝ) : ℂ) * ((z ^ (2 ^ (4 * m) : ℕ) : Circle) : ℂ) *
    (rudinShapiroPair (4 * m) z).1

private lemma rudinShapiroBlock_norm_le (m : ℕ) (z : Circle) :
    ‖rudinShapiroBlock m z‖ ≤ 2 * (1 / 2 : ℝ) ^ m := by
  dsimp only [rudinShapiroBlock]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Circle.norm_coe, mul_one]
  calc (1 / 8 : ℝ) ^ m * ‖(rudinShapiroPair (4 * m) z).1‖
      ≤ (1 / 8 : ℝ) ^ m * (2 * (4 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (rudinShapiroPair_fst_norm_le m z) (by positivity)
    _ = 2 * ((1 / 8 : ℝ) * 4) ^ m := by rw [mul_pow]; ring
    _ = 2 * (1 / 2 : ℝ) ^ m := by norm_num

/-- **Boundary counterexample to unguarded Proposition 1.3.2(iii) (`main.tex` lines 248–252)**:
on the compact circle group `Circle` with normalized Haar measure `TauCeti.haarProb Circle`
(regarded as a single-factor restricted direct product with $H = \top$), there exists a continuous
integrable function $f \in C(\mathrm{Circle}) \cap L^1(\mathrm{Circle})$ whose Fourier transform
`l1FourierTransform (TauCeti.haarProb Circle) f` fails to lie in
$L^1(\widehat{\mathrm{Circle}}, d\chi)$. -/
theorem exists_continuous_integrable_not_integrable_l1FourierTransform_circle :
    let _ : MeasurableSpace (PontryaginDual Circle) := borel (PontryaginDual Circle)
    have _ : BorelSpace (PontryaginDual Circle) := ⟨rfl⟩
    ∃ f : Circle → ℂ, Continuous f ∧ Integrable f (TauCeti.haarProb Circle) ∧
      ¬ Integrable (l1FourierTransform (TauCeti.haarProb Circle) f)
        (dualHaarMeasure (TauCeti.haarProb Circle)) := by
  intro _ _
  let f : Circle → ℂ := fun z ↦ ∑' m : ℕ, rudinShapiroBlock m z
  have hsum_bound : Summable (fun m : ℕ ↦ 2 * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  have hblock_cont : ∀ m : ℕ, Continuous (rudinShapiroBlock m) := fun m ↦
    (continuous_const.mul (continuous_subtype_val.comp (continuous_pow (2 ^ (4 * m))))).mul
      (continuous_fst.comp (rudinShapiroPair_continuous (4 * m)))
  have hf_cont : Continuous f :=
    continuous_tsum hblock_cont hsum_bound rudinShapiroBlock_norm_le
  have hf_int : Integrable f (TauCeti.haarProb Circle) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  refine ⟨f, hf_cont, hf_int, fun hf_hat_int ↦ ?_⟩
  let μC : Measure Circle := TauCeti.haarProb Circle
  let μHat : Measure (PontryaginDual Circle) := dualHaarMeasure μC
  have _ : μHat.IsMulLeftInvariant := (isHaarMeasure_dualHaarMeasure μC).toIsMulLeftInvariant
  have hμC_univ : μC (⊤ : Subgroup Circle) = 1 := by
    rw [Subgroup.coe_top]
    exact measure_univ
  have hμHat_one : μHat {(1 : PontryaginDual Circle)} = 1 := by
    have h1 := dualHaarMeasure_pontryaginAnnihilator_eq_one_of_eq_one μC
      isOpen_univ isCompact_univ hμC_univ
    have hann : ((⊤ : Subgroup Circle).pontryaginAnnihilator : Set (PontryaginDual Circle)) =
        {(1 : PontryaginDual Circle)} := by
      ext χ
      simp only [mem_singleton_iff, PontryaginDual.ext_iff, PontryaginDual.one_apply]
      exact ⟨fun h a ↦ h a trivial, fun h a _ ↦ h a⟩
    simpa [μHat, hann] using h1
  have hμHat_singleton : ∀ χ : PontryaginDual Circle, μHat {χ} = 1 := fun χ ↦ by
    have hpre : ((χ⁻¹ * ·) ⁻¹' {(1 : PontryaginDual Circle)}) = {χ} := by
      ext ψ; simp [eq_comm]
    rw [← hpre, measure_preimage_mul, hμHat_one]
  have hcoeff_norm : ∀ (M j : ℕ), j < 2 ^ (4 * M) →
      ‖l1FourierTransform μC f
        (circleZpowChar (((2 ^ (4 * M) : ℕ) : ℤ) + j))‖ = (1 / 8 : ℝ) ^ M := by
    intro M j hj
    let n : ℤ := ((2 ^ (4 * M) : ℕ) : ℤ) + j
    rw [l1FourierTransform_def]
    have hstar_zpow : ∀ z : Circle,
        star (((circleZpowChar n z : Circle) : ℂ)) = ((z ^ (-n) : Circle) : ℂ) := fun z ↦ by
      rw [circleZpowChar_apply, RCLike.star_def, ← Circle.coe_inv_eq_conj, zpow_neg]
    have hintegrand :
        (fun z : Circle ↦ f z * star (((circleZpowChar n z : Circle) : ℂ))) =
          fun z ↦ ∑' m : ℕ, rudinShapiroBlock m z * ((z ^ (-n) : Circle) : ℂ) := by
      ext z; dsimp only [f]; rw [hstar_zpow, ← tsum_mul_right]
    rw [hintegrand, integral_tsum]
    · have hterm_eq : ∀ m : ℕ,
          (∫ z : Circle, rudinShapiroBlock m z * ((z ^ (-n) : Circle) : ℂ) ∂μC) =
            if m = M then
              (((1 / 8 : ℝ) ^ M : ℝ) : ℂ) *
                ∫ z : Circle, (rudinShapiroPair (4 * M) z).1 *
                  ((z ^ (-(j : ℤ)) : Circle) : ℂ) ∂μC
            else 0 := by
        intro m
        have hshift :
            (fun z : Circle ↦ rudinShapiroBlock m z * ((z ^ (-n) : Circle) : ℂ)) =
              fun z ↦ (((1 / 8 : ℝ) ^ m : ℝ) : ℂ) *
                ((rudinShapiroPair (4 * m) z).1 *
                  ((z ^ (-(n - ((2 ^ (4 * m) : ℕ) : ℤ))) : Circle) : ℂ)) := by
          ext z
          dsimp only [rudinShapiroBlock]
          have hz : (z ^ (2 ^ (4 * m) : ℕ) : Circle) * z ^ (-n) =
              z ^ (-(n - ((2 ^ (4 * m) : ℕ) : ℤ))) := by
            rw [← zpow_natCast, ← zpow_add]
            congr 1; ring
          calc ((((1 / 8 : ℝ) ^ m : ℝ) : ℂ) * ((z ^ (2 ^ (4 * m) : ℕ) : Circle) : ℂ) *
                  (rudinShapiroPair (4 * m) z).1) * ((z ^ (-n) : Circle) : ℂ)
              = (((1 / 8 : ℝ) ^ m : ℝ) : ℂ) * ((rudinShapiroPair (4 * m) z).1 *
                  (((z ^ (2 ^ (4 * m) : ℕ) : Circle) * z ^ (-n) : Circle) : ℂ)) := by
                rw [Circle.coe_mul]; ring
            _ = (((1 / 8 : ℝ) ^ m : ℝ) : ℂ) * ((rudinShapiroPair (4 * m) z).1 *
                  ((z ^ (-(n - ((2 ^ (4 * m) : ℕ) : ℤ))) : Circle) : ℂ)) := by rw [hz]
        rw [hshift, integral_const_mul]
        split_ifs with hmM
        · subst hmM
          have hsub_j : n - ((2 ^ (4 * m) : ℕ) : ℤ) = j := by dsimp only [n]; ring
          rw [hsub_j]
        · have hout : ¬(0 ≤ n - ((2 ^ (4 * m) : ℕ) : ℤ) ∧
              n - ((2 ^ (4 * m) : ℕ) : ℤ) < ((2 ^ (4 * m) : ℕ) : ℤ)) := by
            rcases lt_trichotomy m M with hlt | rfl | hgt
            · have hle_exp : 4 * m + 1 ≤ 4 * M := by omega
              have hpow_le : 2 ^ (4 * m + 1) ≤ 2 ^ (4 * M) :=
                Nat.pow_le_pow_right (by norm_num) hle_exp
              have hpow_split : 2 ^ (4 * m + 1) = 2 ^ (4 * m) + 2 ^ (4 * m) := by
                rw [pow_succ]; ring
              dsimp only [n]; omega
            · exact (hmM rfl).elim
            · have hle_exp : 4 * M + 1 ≤ 4 * m := by omega
              have hpow_le : 2 ^ (4 * M + 1) ≤ 2 ^ (4 * m) :=
                Nat.pow_le_pow_right (by norm_num) hle_exp
              have hpow_split : 2 ^ (4 * M + 1) = 2 ^ (4 * M) + 2 ^ (4 * M) := by
                rw [pow_succ]; ring
              dsimp only [n]; omega
          rw [((rudinShapiroPair_coeff (4 * m) _).2 hout).1, mul_zero]
      simp_rw [hterm_eq]
      rw [tsum_ite_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity),
        ((rudinShapiroPair_coeff (4 * M) j).1 ⟨Nat.cast_nonneg j, Int.ofNat_lt.mpr hj⟩).1,
        mul_one]
    · intro m
      exact ((hblock_cont m).mul (continuous_subtype_val.comp
        (continuous_zpow (-n)))).aestronglyMeasurable
    · refine ne_of_lt
        ((tsum_le_tsum (g := fun m : ℕ ↦ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m)) fun m ↦ ?_).trans_lt
          ?_)
      · calc ∫⁻ z : Circle, ‖rudinShapiroBlock m z * ((z ^ (-n) : Circle) : ℂ)‖ₑ ∂μC
            ≤ ∫⁻ _ : Circle, ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m) ∂μC := by
              refine lintegral_mono fun z ↦ ?_
              rw [eNorm_mul, Circle.eNorm_coe, mul_one, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (rudinShapiroBlock_norm_le m z)
          _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m) := by simp
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hsum_bound]
        exact ENNReal.ofReal_lt_top
  have hbound_pow : ∀ M : ℕ, (2 : ℝ) ^ M ≤
      ∫ χ : PontryaginDual Circle, ‖l1FourierTransform μC f χ‖ ∂μHat := by
    intro M
    let emb : ℕ ↪ PontryaginDual Circle :=
      ⟨fun j ↦ circleZpowChar (((2 ^ (4 * M) : ℕ) : ℤ) + j),
       fun j₁ j₂ h ↦ by
         have hinj := circleZpowChar_injective h
         omega⟩
    let sM : Finset (PontryaginDual Circle) := (Finset.range (2 ^ (4 * M))).map emb
    have hsum_val : ∑ χ ∈ sM, ‖l1FourierTransform μC f χ‖ = (2 : ℝ) ^ M := by
      rw [Finset.sum_map]
      have hconst : ∀ j ∈ Finset.range (2 ^ (4 * M)),
          ‖l1FourierTransform μC f (emb j)‖ = (1 / 8 : ℝ) ^ M := fun j hj ↦
        hcoeff_norm M j (Finset.mem_range.mp hj)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      calc ((2 : ℝ) ^ (4 * M)) * (1 / 8 : ℝ) ^ M
          = ((2 : ℝ) ^ 4) ^ M * (1 / 8 : ℝ) ^ M := by rw [pow_mul]
        _ = ((2 : ℝ) ^ 4 * (1 / 8 : ℝ)) ^ M := by rw [← mul_pow]
        _ = (2 : ℝ) ^ M := by norm_num
    have hsum_int : ∑ χ ∈ sM, ‖l1FourierTransform μC f χ‖ =
        ∫ χ in (sM : Set (PontryaginDual Circle)), ‖l1FourierTransform μC f χ‖ ∂μHat := by
      have hbi : (sM : Set (PontryaginDual Circle)) =
          ⋃ χ ∈ sM, ({χ} : Set (PontryaginDual Circle)) := by
        ext χ; simp
      rw [hbi, integral_biUnion_finset sM
        (fun χ _ ↦ measurableSet_singleton χ)
        (fun χ₁ _ χ₂ _ hne ↦ disjoint_singleton.mpr hne)
        (fun χ _ ↦ hf_hat_int.norm.integrableOn)]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [integral_singleton, Measure.real, hμHat_singleton χ, ENNReal.toReal_one, one_smul]
    calc (2 : ℝ) ^ M
        = ∫ χ in (sM : Set (PontryaginDual Circle)), ‖l1FourierTransform μC f χ‖ ∂μHat := by
          rw [← hsum_val, hsum_int]
      _ ≤ ∫ χ : PontryaginDual Circle, ‖l1FourierTransform μC f χ‖ ∂μHat :=
          setIntegral_le_integral hf_hat_int.norm (.of_forall fun _ ↦ norm_nonneg _)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop
      (∫ χ : PontryaginDual Circle, ‖l1FourierTransform μC f χ‖ ∂μHat))
  linarith [hM M le_rfl, hbound_pow M]

end CircleCounterexample

end Papers.arxiv_2307_12007
