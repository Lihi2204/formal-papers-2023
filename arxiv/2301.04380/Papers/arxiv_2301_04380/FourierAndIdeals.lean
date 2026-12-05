module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Magiatis, "Ideals with
   approximate unit in semicrossed products", arXiv:2301.04380,
   https://arxiv.org/abs/2301.04380v1, DOI: https://doi.org/10.4153/s0008439523000711. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04380.SemicrossedProduct

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.Cocompact.Order
import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Fourier Convolution, Cesàro Means, and Associated Ideals

Fourier analysis on `SemicrossedProduct X φ hφ` and closed two-sided ideals associated to
admissible sequences of closed subsets `{Xₙ}` of `X`, formalized in Lean with standard axioms:

1. Fourier multiplication formula (`fourierCoeff_mul`) and degree-`0` / monomial specializations,
   plus `monomial_sub`.
2. Partial Fourier sums `partialSum` and contractive Fejér/Cesàro means `cesaroMean` converging
   in norm to every element (`norm_cesaroMean_le`, `tendsto_cesaroMean`).
3. Admissible closed set sequences `IsAdmissibleSetSeq`, associated closed two-sided ideals
   `idealOfSetSeq`, predicates `IsAssociatedIdeal` and `IsAssociatedConstIdeal`, Urysohn
   separation (`exists_zeroAtInfty_apply_eq_one_eqOn_zero`), superlevel compactness and shifted
   bump estimates (`isCompact_superlevel`, `norm_shiftEndo_mul_sub_le`), sequence uniqueness, and
   nontriviality criteria under `[LocallyCompactSpace X] [T2Space X]`.

## Main declarations
- `Papers.arxiv_2301_04380.SemicrossedProduct.fourierCoeff_mul`
- `Papers.arxiv_2301_04380.SemicrossedProduct.monomial_sub`
- `Papers.arxiv_2301_04380.SemicrossedProduct.partialSum`
- `Papers.arxiv_2301_04380.SemicrossedProduct.cesaroMean`
- `Papers.arxiv_2301_04380.SemicrossedProduct.norm_cesaroMean_le`
- `Papers.arxiv_2301_04380.SemicrossedProduct.tendsto_cesaroMean`
- `Papers.arxiv_2301_04380.SemicrossedProduct.IsAdmissibleSetSeq`
- `Papers.arxiv_2301_04380.SemicrossedProduct.idealOfSetSeq`
- `Papers.arxiv_2301_04380.SemicrossedProduct.IsAssociatedIdeal`
- `Papers.arxiv_2301_04380.SemicrossedProduct.IsAssociatedConstIdeal`
- `Papers.arxiv_2301_04380.SemicrossedProduct.exists_zeroAtInfty_apply_eq_one_eqOn_zero`
- `Papers.arxiv_2301_04380.SemicrossedProduct.isCompact_superlevel`
- `Papers.arxiv_2301_04380.SemicrossedProduct.norm_shiftEndo_mul_sub_le`
- `Papers.arxiv_2301_04380.SemicrossedProduct.setSeq_eq_of_isAssociatedIdeal`
- `Papers.arxiv_2301_04380.SemicrossedProduct.eq_bot_iff_of_isAssociatedIdeal`
- `Papers.arxiv_2301_04380.SemicrossedProduct.ne_bot_iff_of_isAssociatedIdeal`
- `Papers.arxiv_2301_04380.SemicrossedProduct.nonempty_of_isAssociatedIdeal_ne_bot`

## Source correspondence
`main.tex` (`arXiv:2301.04380v1`), Section 1 (`lines 60–72, 253`):
`lines 60–61` (`fourierCoeff_mul`, `partialSum`, `cesaroMean`, `norm_cesaroMean_le`,
`tendsto_cesaroMean`), `lines 62–72, 253` (, `IsAdmissibleSetSeq`, `idealOfSetSeq`,
`IsAssociatedIdeal`, `IsAssociatedConstIdeal`, `setSeq_eq_of_isAssociatedIdeal`,
`eq_bot_iff_of_isAssociatedIdeal`, `ne_bot_iff_of_isAssociatedIdeal`,
`nonempty_of_isAssociatedIdeal_ne_bot`).

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2301_04380

open Filter Set
open scoped Topology ZeroAtInfty ENNReal NNReal

universe u

namespace SemicrossedProduct

/-! ### 1. Fourier convolution and Cesàro means -/

section FourierAndCesaro
variable {X : Type u} [TopologicalSpace X] {φ : X → X}

/-- Multiplication of Fourier coefficients via twisted antidiagonal convolution. -/
theorem fourierCoeff_mul (hφ : IsProperMap φ) (n : ℕ) (A B : SemicrossedProduct X φ hφ) :
    fourierCoeff hφ n (A * B) =
      ∑ pq ∈ Finset.antidiagonal n,
        shiftEndo hφ pq.2 (fourierCoeff hφ pq.1 A) * fourierCoeff hφ pq.2 B := by
  have hshift_cont (m : ℕ) : Continuous (shiftEndo hφ m) :=
    AddMonoidHomClass.continuous_of_bound (shiftEndo hφ m) 1 fun f ↦ by
      simpa only [one_mul] using norm_shiftEndo_le hφ m f
  have h_left (B₀ : SemicrossedL1 X φ hφ) (A' : SemicrossedProduct X φ hφ) :
      fourierCoeff hφ n (A' * ofL1 hφ B₀) = ∑ pq ∈ Finset.antidiagonal n,
        shiftEndo hφ pq.2 (fourierCoeff hφ pq.1 A') * fourierCoeff hφ pq.2 (ofL1 hφ B₀) := by
    have hlhs : Continuous fun C ↦ fourierCoeff hφ n (C * ofL1 hφ B₀) :=
      (fourierCoeff hφ n).continuous.comp
        (continuous_mul.comp (continuous_id.prodMk continuous_const))
    have hrhs : Continuous fun C ↦ ∑ pq ∈ Finset.antidiagonal n,
        shiftEndo hφ pq.2 (fourierCoeff hφ pq.1 C) * fourierCoeff hφ pq.2 (ofL1 hφ B₀) :=
      continuous_finsetSum _ fun pq _ ↦
        ((hshift_cont pq.2).comp (fourierCoeff hφ pq.1).continuous).mul continuous_const
    exact congrFun ((denseRange_ofL1 hφ).equalizer hlhs hrhs <| funext fun A₀ ↦ by
      simp only [Function.comp_apply]
      rw [← map_mul, fourierCoeff_ofL1, SemicrossedL1.toLp_mul_apply]
      simp [fourierCoeff_ofL1]) A'
  have hlhs : Continuous fun C ↦ fourierCoeff hφ n (A * C) :=
    (fourierCoeff hφ n).continuous.comp
      (continuous_mul.comp (continuous_const.prodMk continuous_id))
  have hrhs : Continuous fun C ↦ ∑ pq ∈ Finset.antidiagonal n,
      shiftEndo hφ pq.2 (fourierCoeff hφ pq.1 A) * fourierCoeff hφ pq.2 C :=
    continuous_finsetSum _ fun pq _ ↦ continuous_const.mul (fourierCoeff hφ pq.2).continuous
  exact congrFun ((denseRange_ofL1 hφ).equalizer hlhs hrhs <| funext fun B₀ ↦ h_left B₀ A) B

private lemma fourierCoeff_mul_single (hφ : IsProperMap φ) {n a b : ℕ} (hab : a + b = n)
    (A B : SemicrossedProduct X φ hφ)
    (hzero : ∀ pq ∈ Finset.antidiagonal n, pq ≠ (a, b) →
      shiftEndo hφ pq.2 (fourierCoeff hφ pq.1 A) * fourierCoeff hφ pq.2 B = 0) :
    fourierCoeff hφ n (A * B) = shiftEndo hφ b (fourierCoeff hφ a A) * fourierCoeff hφ b B := by
  rw [fourierCoeff_mul, Finset.sum_eq_single (a, b) hzero
    (fun hm ↦ absurd (Finset.mem_antidiagonal.mpr hab) hm)]

@[simp] theorem fourierCoeff_mul_monomial_zero (hφ : IsProperMap φ) (n : ℕ)
    (A : SemicrossedProduct X φ hφ) (u : C₀(X, ℂ)) :
    fourierCoeff hφ n (A * monomial hφ 0 u) = fourierCoeff hφ n A * u := by
  simpa using fourierCoeff_mul_single hφ (add_zero n) A (monomial hφ 0 u) fun pq hpq hne ↦ by
    rw [Finset.mem_antidiagonal] at hpq
    simp [fourierCoeff_monomial_of_ne hφ (show pq.2 ≠ 0 from fun h ↦ hne (Prod.ext (by omega) h))]

@[simp] theorem fourierCoeff_monomial_zero_mul (hφ : IsProperMap φ) (n : ℕ) (u : C₀(X, ℂ))
    (A : SemicrossedProduct X φ hφ) :
    fourierCoeff hφ n (monomial hφ 0 u * A) = shiftEndo hφ n u * fourierCoeff hφ n A := by
  simpa using fourierCoeff_mul_single hφ (zero_add n) (monomial hφ 0 u) A fun pq hpq hne ↦ by
    rw [Finset.mem_antidiagonal] at hpq
    simp [fourierCoeff_monomial_of_ne hφ (show pq.1 ≠ 0 from fun h ↦ hne (Prod.ext h (by omega)))]

@[simp] theorem fourierCoeff_monomial_mul_self (hφ : IsProperMap φ) (n : ℕ) (f : C₀(X, ℂ))
    (B : SemicrossedProduct X φ hφ) :
    fourierCoeff hφ n (monomial hφ n f * B) = f * fourierCoeff hφ 0 B := by
  simpa using fourierCoeff_mul_single hφ (add_zero n) (monomial hφ n f) B fun pq hpq hne ↦ by
    rw [Finset.mem_antidiagonal] at hpq
    simp [fourierCoeff_monomial_of_ne hφ (show pq.1 ≠ n from fun h ↦ hne (Prod.ext h (by omega)))]

@[simp] theorem fourierCoeff_mul_monomial_self (hφ : IsProperMap φ) (n : ℕ)
    (B : SemicrossedProduct X φ hφ) (f : C₀(X, ℂ)) :
    fourierCoeff hφ n (B * monomial hφ n f) = shiftEndo hφ n (fourierCoeff hφ 0 B) * f := by
  simpa using fourierCoeff_mul_single hφ (zero_add n) B (monomial hφ n f) fun pq hpq hne ↦ by
    rw [Finset.mem_antidiagonal] at hpq
    simp [fourierCoeff_monomial_of_ne hφ (show pq.2 ≠ n from fun h ↦ hne (Prod.ext (by omega) h))]

/-- Subtraction linearity for monomials: `Uⁿ (f - g) = Uⁿ f - Uⁿ g`. -/
theorem monomial_sub (hφ : IsProperMap φ) (n : ℕ) (f g : C₀(X, ℂ)) :
    monomial hφ n (f - g) = monomial hφ n f - monomial hφ n g := by
  rw [sub_eq_add_neg, monomial_add, show -g = (-1 : ℂ) • g by simp, monomial_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- The `l`-th partial Fourier sum `S_l(A) = ∑ n ≤ l, Uⁿ Eₙ(A)`. -/
def partialSum (hφ : IsProperMap φ) (l : ℕ) (A : SemicrossedProduct X φ hφ) :
    SemicrossedProduct X φ hφ := ∑ n ∈ Finset.range (l + 1), monomial hφ n (fourierCoeff hφ n A)

/-- The `k`-th arithmetic (Cesàro) mean `Ā_k = (k + 1)⁻¹ ∑ l ≤ k, S_l(A)`. -/
def cesaroMean (hφ : IsProperMap φ) (k : ℕ) (A : SemicrossedProduct X φ hφ) :
    SemicrossedProduct X φ hφ :=
  (((k : ℝ) + 1)⁻¹ : ℂ) • ∑ l ∈ Finset.range (k + 1), partialSum hφ l A

@[simp, grind =] theorem fourierCoeff_partialSum (hφ : IsProperMap φ) (l m : ℕ)
    (A : SemicrossedProduct X φ hφ) :
    fourierCoeff hφ m (partialSum hφ l A) = if m ≤ l then fourierCoeff hφ m A else 0 := by
  rw [partialSum, map_sum]; split_ifs with hm
  · rw [Finset.sum_eq_single m (fun n _ hne ↦ fourierCoeff_monomial_of_ne hφ hne.symm _)
      (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))))]; simp
  · exact Finset.sum_eq_zero fun n hn ↦
      fourierCoeff_monomial_of_ne hφ (by have := Finset.mem_range.mp hn; omega) _

/-- Explicit Fourier coefficient formula for the `k`-th Cesàro mean `cesaroMean hφ k A`. -/
theorem fourierCoeff_cesaroMean (hφ : IsProperMap φ) (k m : ℕ)
    (A : SemicrossedProduct X φ hφ) :
    fourierCoeff hφ m (cesaroMean hφ k A) =
      if m ≤ k then (((((k + 1 - m : ℕ) : ℝ) / ((k : ℝ) + 1)) : ℂ) • fourierCoeff hφ m A)
      else 0 := by
  rw [cesaroMean, map_smul, map_sum]; simp_rw [fourierCoeff_partialSum]; split_ifs with hm
  · have hs : (Finset.range (k + 1)).filter (fun l ↦ m ≤ l) = Finset.Ico m (k + 1) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    have hcount : (∑ l ∈ Finset.range (k + 1), if m ≤ l then fourierCoeff hφ m A else 0) =
        ((k + 1 - m : ℕ) : ℂ) • fourierCoeff hφ m A := by
      rw [← Finset.sum_filter, hs, Finset.sum_const, Nat.card_Ico, Nat.cast_smul_eq_nsmul]
    rw [hcount, smul_smul]; congr 1; push_cast; ring
  · rw [Finset.sum_eq_zero fun l hl ↦ ite_eq_right fun hml ↦ by
      have := Finset.mem_range.mp hl; omega, smul_zero]

/-- Monomial expansion of `cesaroMean hφ k A`. -/
theorem cesaroMean_eq_sum_monomial (hφ : IsProperMap φ) (k : ℕ) (A : SemicrossedProduct X φ hφ) :
    cesaroMean hφ k A =
      ∑ l ∈ Finset.range (k + 1), monomial hφ l (fourierCoeff hφ l (cesaroMean hφ k A)) := by
  refine ext hφ fun m ↦ ?_; rw [map_sum]; by_cases hm : m ≤ k
  · rw [Finset.sum_eq_single m (fun l _ hne ↦ fourierCoeff_monomial_of_ne hφ hne.symm _)
      (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))))]; simp
  · rw [fourierCoeff_cesaroMean, ite_eq_right fun h ↦ absurd h hm, Finset.sum_eq_zero]
    intro l hl; exact fourierCoeff_monomial_of_ne hφ (by have := Finset.mem_range.mp hl; omega) _

private lemma cesaroMean_add (hφ : IsProperMap φ) (k : ℕ) (A B : SemicrossedProduct X φ hφ) :
    cesaroMean hφ k (A + B) = cesaroMean hφ k A + cesaroMean hφ k B := by
  refine ext hφ fun m ↦ ?_; simp only [map_add, fourierCoeff_cesaroMean]
  split_ifs <;> simp [smul_add]

private lemma cesaroMean_zero (hφ : IsProperMap φ) (k : ℕ) : cesaroMean hφ k 0 = 0 := by
  refine ext hφ fun m ↦ ?_; simp [fourierCoeff_cesaroMean]

private lemma cesaroMean_sum {ι : Type*} (hφ : IsProperMap φ) (k : ℕ) (s : Finset ι)
    (F : ι → SemicrossedProduct X φ hφ) :
    cesaroMean hφ k (∑ i ∈ s, F i) = ∑ i ∈ s, cesaroMean hφ k (F i) :=
  map_sum (⟨⟨cesaroMean hφ k, cesaroMean_zero hφ k⟩, cesaroMean_add hφ k⟩ :
    SemicrossedProduct X φ hφ →+ SemicrossedProduct X φ hφ) F s

private lemma cesaroMean_monomial (hφ : IsProperMap φ) (k n : ℕ) (f : C₀(X, ℂ)) :
    cesaroMean hφ k (monomial hφ n f) =
      (if n ≤ k then (((((k + 1 - n : ℕ) : ℝ) / ((k : ℝ) + 1)) : ℂ)) else 0) •
        monomial hφ n f := by
  refine ext hφ fun m ↦ ?_; rw [fourierCoeff_cesaroMean, map_smul, fourierCoeff_monomial]
  by_cases hm : m = n
  · subst hm; split_ifs <;> simp
  · split_ifs <;> simp

private lemma continuous_cesaroMean (hφ : IsProperMap φ) (k : ℕ) : Continuous (cesaroMean hφ k) :=
  continuous_const_smul _ |>.comp <| continuous_finsetSum _ fun _ _ ↦
    continuous_finsetSum _ fun n _ ↦ (continuous_monomial hφ n).comp (fourierCoeff hφ n).continuous

private def gaugeU (X : Type u) (θ : ℝ) : OrbitHilbert X →L[ℂ] OrbitHilbert X :=
  lp.mapCLM 2 (fun m : ℕ ↦
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) • ContinuousLinearMap.id ℂ (BaseHilbert X))
    zero_le_one fun m ↦ by
      have h1 : ‖Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [show Complex.I * (m : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_smul, h1, one_mul]; exact ContinuousLinearMap.norm_id_le

private lemma gaugeU_conj_monomial (hφ : IsProperMap φ) (θ : ℝ) (n : ℕ) (f : C₀(X, ℂ)) :
    gaugeU X θ ∘L toCLM hφ (monomial hφ n f) ∘L gaugeU X (-θ) =
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) • toCLM hφ (monomial hφ n f) := by
  refine lp.ext_continuousLinearMap (p := (2 : ℝ≥0∞)) (by norm_num) fun j ↦ ?_
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    smul_apply, toCLM_monomial]
  dsimp only [gaugeU]
  rw [lp.mapCLM_single, smul_apply, ContinuousLinearMap.id_apply, lp.single_smul, map_smul,
    monomialCLM_apply_single, map_smul, lp.mapCLM_single, smul_apply, ContinuousLinearMap.id_apply,
    lp.single_smul, smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma sum_exp_int_eq (k M : ℕ) (m : ℤ) (hm1 : -(k : ℤ) ≤ m) (hm2 : m ≤ k + M) :
    let N : ℕ := 2 * (k + M) + 1
    let ω : ℕ → ℂ := fun r ↦
      Complex.exp (Complex.I * ((2 * Real.pi * (r : ℝ) / (N : ℝ) : ℝ) : ℂ))
    ∑ r ∈ Finset.range N, (ω r) ^ m = if m = 0 then (N : ℂ) else 0 := by
  intro N ω; let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hN_eq : (N : ℤ) = 2 * ((k : ℤ) + M) + 1 := by omega
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hω_pow (r : ℕ) : (ω r) ^ m = (ζ ^ m) ^ r := by
    rw [show ω r = Complex.exp ((r : ℕ) * (2 * Real.pi * Complex.I / (N : ℂ))) from by
      simp only [ω]; congr 1; push_cast; ring, Complex.exp_nat_mul, ← zpow_natCast, ← zpow_mul,
      mul_comm (r : ℤ) m, zpow_mul, zpow_natCast]
  simp_rw [hω_pow]; by_cases hm0 : m = 0
  · subst hm0; simp
  · rw [ite_eq_right fun h ↦ absurd h hm0]
    have hζm_ne : ζ ^ m ≠ 1 := by
      intro heq; rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff] at heq; obtain ⟨q, hq⟩ := heq
      have hmul : (m : ℂ) * (2 * Real.pi * Complex.I) / (N : ℂ) =
          q * (2 * Real.pi * Complex.I) := by simpa [ζ, mul_div_assoc] using hq
      have hdiv : (m : ℂ) = (q * N : ℤ) := by
        push_cast; exact (div_eq_iff hN0).mp (mul_right_cancel₀
          (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * Real.pi * Complex.I : ℂ) ≠ 0)
          (by simpa [mul_div_right_comm] using hmul))
      have hmq : m = q * N := Int.cast_injective hdiv
      have hq0 : q = 0 := by
        by_contra hq_ne; rcases lt_or_gt_of_ne hq_ne with _ | _ <;> nlinarith [hN_eq]
      rw [hq0, zero_mul] at hmq; exact hm0 hmq
    have hζm_pow : (ζ ^ m) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm m N, zpow_mul, zpow_natCast, show ζ ^ N = 1 from by
        rw [← Complex.exp_nat_mul, show (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
          ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN0],
          Complex.exp_eq_one_iff]; exact ⟨1, rfl⟩, one_zpow]
    have hgeom := geom_sum_mul (ζ ^ m) N; rw [hζm_pow, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hζm_ne)

private lemma fejer_weights (k M : ℕ) :
    let N : ℕ := 2 * (k + M) + 1
    let ω : ℕ → ℂ := fun r ↦
      Complex.exp (Complex.I * ((2 * Real.pi * (r : ℝ) / (N : ℝ) : ℝ) : ℂ))
    let w : ℕ → ℝ := fun r ↦
      ((N : ℝ) * ((k : ℝ) + 1))⁻¹ * ‖∑ l ∈ Finset.range (k + 1), (ω r) ^ (-(l : ℤ))‖ ^ 2
    (∀ r, 0 ≤ w r) ∧ (∑ r ∈ Finset.range N, w r = 1) ∧
      ∀ n ≤ M, ∑ r ∈ Finset.range N, (w r : ℂ) * (ω r) ^ (n : ℤ) =
        if n ≤ k then (((k + 1 - n : ℕ) : ℝ) / ((k : ℝ) + 1) : ℂ) else 0 := by
  intro N ω w; have hw_nonneg : ∀ r, 0 ≤ w r := fun r ↦ by positivity
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : ((k : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < k + 1).ne'
  have hz (r : ℕ) (a b : ℤ) : ω r ^ a * ω r ^ b = ω r ^ (a + b) :=
    (zpow_add₀ (Complex.exp_ne_zero _) a b).symm
  have hweight (n : ℕ) (hn : n ≤ M) : ∑ r ∈ Finset.range N, (w r : ℂ) * (ω r) ^ (n : ℤ) =
      if n ≤ k then (((k + 1 - n : ℕ) : ℝ) / ((k : ℝ) + 1) : ℂ) else 0 := by
    have hstar (r l : ℕ) : star ((ω r) ^ (-(l : ℤ))) = (ω r) ^ (l : ℤ) := by
      rw [star_zpow₀, show star (ω r) = (ω r)⁻¹ by
        simp only [ω, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal, neg_mul, Complex.exp_neg], inv_zpow, zpow_neg, inv_inv]
    have hnormSq (r : ℕ) : ((‖∑ l ∈ Finset.range (k + 1), (ω r) ^ (-(l : ℤ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ l₁ ∈ Finset.range (k + 1), ∑ l₂ ∈ Finset.range (k + 1), (ω r) ^ ((l₂ : ℤ) - l₁) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
      simp_rw [← RCLike.star_def, hstar, Finset.sum_mul, Finset.mul_sum, hz]
      exact Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ by
        rw [show -(l₁ : ℤ) + (l₂ : ℤ) = (l₂ : ℤ) - l₁ by omega]
    have hexpand_r (r : ℕ) : (w r : ℂ) * (ω r) ^ (n : ℤ) = (((N : ℝ) * ((k : ℝ) + 1))⁻¹ : ℂ) *
        ∑ l₁ ∈ Finset.range (k + 1), ∑ l₂ ∈ Finset.range (k + 1),
          (ω r) ^ ((l₂ : ℤ) - l₁ + n) := by
      dsimp only [w]; push_cast; rw [← Complex.ofReal_pow, hnormSq, mul_assoc]; congr 1
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l₂ _ ↦ hz r _ _
    have hexpand : (∑ r ∈ Finset.range N, (w r : ℂ) * (ω r) ^ (n : ℤ)) =
        (((N : ℝ) * ((k : ℝ) + 1))⁻¹ : ℂ) * ∑ l₂ ∈ Finset.range (k + 1),
          ∑ l₁ ∈ Finset.range (k + 1), if l₁ = l₂ + n then (N : ℂ) else 0 := by
      rw [Finset.sum_congr rfl fun r _ ↦ hexpand_r r, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
      exact Finset.sum_congr rfl fun l₂ hl₂ ↦ Finset.sum_congr rfl fun l₁ hl₁ ↦ by
        have := Finset.mem_range.mp hl₁; have := Finset.mem_range.mp hl₂
        rw [sum_exp_int_eq k M _ (by omega) (by omega)]; split_ifs <;> first | rfl | omega
    rw [hexpand]; simp_rw [Finset.sum_ite_eq', Finset.mem_range]; split_ifs with hnk
    · rw [Finset.sum_congr rfl (fun l₂ _ ↦ show (if l₂ + n < k + 1 then (N : ℂ) else 0) =
          if l₂ ∈ Finset.range (k + 1 - n) then (N : ℂ) else 0 from by
        simp only [Finset.mem_range]; split_ifs <;> first | rfl | omega), ← Finset.sum_filter,
        show (Finset.range (k + 1)).filter (· ∈ Finset.range (k + 1 - n)) = Finset.range (k + 1 - n)
          from by ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp [hN0, hk0]
    · rw [Finset.sum_eq_zero fun l₂ _ ↦ ite_eq_right fun h ↦ by omega, mul_zero]
  refine ⟨hw_nonneg, ?_, hweight⟩
  have h0 := congrArg Complex.re (hweight 0 (Nat.zero_le M))
  simp only [Nat.cast_zero, zpow_zero, mul_one, Complex.re_sum, Complex.ofReal_re, Nat.zero_le,
    ↓reduceIte, Nat.sub_zero, Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one,
    Nat.cast_add, Nat.cast_one] at h0
  have hkc : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < k + 1).ne'
  rw [div_self hkc, Complex.one_re] at h0; exact h0

/-- Contractivity of the Cesàro means: `‖cesaroMean hφ k A‖ ≤ ‖A‖`. -/
theorem norm_cesaroMean_le (hφ : IsProperMap φ) (k : ℕ) (A : SemicrossedProduct X φ hφ) :
    ‖cesaroMean hφ k A‖ ≤ ‖A‖ := by
  let S : Set (SemicrossedProduct X φ hφ) :=
    {P | ∃ (M : ℕ) (f : ℕ → C₀(X, ℂ)), P = ∑ n ∈ Finset.range (M + 1), monomial hφ n (f n)}
  have hS_dense : Dense S := fun C ↦ closure_minimal (by
    rintro _ ⟨B, rfl⟩; refine mem_closure_of_tendsto ((continuous_ofL1 hφ).continuousAt.tendsto.comp
      (SemicrossedL1.tendsto_sum_monomialL1 B)) (Eventually.of_forall fun M ↦ ?_)
    exact ⟨M, fun n ↦ B.toLp n, by rw [Function.comp_apply, map_sum]; simp only [monomial_def]⟩)
    isClosed_closure ((denseRange_ofL1 hφ) C)
  have hP_le : ∀ P ∈ S, ‖cesaroMean hφ k P‖ ≤ ‖P‖ := by
    rintro _ ⟨M, f, rfl⟩; let N : ℕ := 2 * (k + M) + 1
    let θ : ℕ → ℝ := fun r ↦ 2 * Real.pi * (r : ℝ) / (N : ℝ)
    let ω : ℕ → ℂ := fun r ↦ Complex.exp (Complex.I * (θ r : ℂ))
    let w : ℕ → ℝ := fun r ↦
      ((N : ℝ) * ((k : ℝ) + 1))⁻¹ * ‖∑ l ∈ Finset.range (k + 1), (ω r) ^ (-(l : ℤ))‖ ^ 2
    obtain ⟨hw_nonneg, hsum1, hweight⟩ := fejer_weights k M
    let P₀ := ∑ n ∈ Finset.range (M + 1), monomial hφ n (f n)
    have hconj (r : ℕ) : gaugeU X (θ r) ∘L toCLM hφ P₀ ∘L gaugeU X (-(θ r)) =
        ∑ n ∈ Finset.range (M + 1), (ω r) ^ (n : ℤ) • toCLM hφ (monomial hφ n (f n)) := by
      rw [show gaugeU X (θ r) ∘L toCLM hφ P₀ ∘L gaugeU X (-(θ r)) = ∑ n ∈ Finset.range (M + 1),
          gaugeU X (θ r) ∘L toCLM hφ (monomial hφ n (f n)) ∘L gaugeU X (-(θ r)) from by
        ext Ψ m; simp [P₀, map_sum, sum_apply]]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [gaugeU_conj_monomial, show (ω r) ^ (n : ℤ) =
        Complex.exp (Complex.I * (n : ℂ) * (θ r : ℂ)) from by
        simp only [ω, zpow_natCast, ← Complex.exp_nat_mul]; congr 1; ring]
    have hclm_eq : toCLM hφ (cesaroMean hφ k P₀) = ∑ r ∈ Finset.range N,
        (w r : ℂ) • (gaugeU X (θ r) ∘L toCLM hφ P₀ ∘L gaugeU X (-(θ r))) := by
      rw [show cesaroMean hφ k P₀ = ∑ n ∈ Finset.range (M + 1),
          cesaroMean hφ k (monomial hφ n (f n)) from cesaroMean_sum hφ k _ _]
      simp_rw [cesaroMean_monomial, map_sum, map_smul, hconj, Finset.smul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn ↦ ?_; simp_rw [smul_smul, ← Finset.sum_smul]
      rw [hweight n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    rw [← norm_toCLM, hclm_eq]
    calc ‖∑ r ∈ Finset.range N,
            (w r : ℂ) • (gaugeU X (θ r) ∘L toCLM hφ P₀ ∘L gaugeU X (-(θ r)))‖
        ≤ ∑ r ∈ Finset.range N,
            ‖(w r : ℂ) • (gaugeU X (θ r) ∘L toCLM hφ P₀ ∘L gaugeU X (-(θ r)))‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range N, w r * ‖P₀‖ := Finset.sum_le_sum fun r _ ↦ by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg r)]
          refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg r)
          have hg1 : ‖gaugeU X (θ r)‖ ≤ 1 := lp.norm_mapCLM_le 2 _ zero_le_one _
          have hg2 : ‖gaugeU X (-(θ r))‖ ≤ 1 := lp.norm_mapCLM_le 2 _ zero_le_one _
          grw [ContinuousLinearMap.opNorm_comp_le, ContinuousLinearMap.opNorm_comp_le,
            hg1, hg2, norm_toCLM, one_mul, mul_one]
      _ = ‖P₀‖ := by rw [← Finset.sum_mul, hsum1, one_mul]
  exact hS_dense.induction hP_le
    (isClosed_le (continuous_norm.comp (continuous_cesaroMean hφ k)) continuous_norm) A

/-- Norm convergence of the Cesàro means `cesaroMean hφ k A → A`. -/
theorem tendsto_cesaroMean (hφ : IsProperMap φ) (A : SemicrossedProduct X φ hφ) :
    Tendsto (fun k ↦ cesaroMean hφ k A) atTop (𝓝 A) := by
  have hmono (n : ℕ) (f : C₀(X, ℂ)) :
      Tendsto (fun k ↦ cesaroMean hφ k (monomial hφ n f)) atTop (𝓝 (monomial hφ n f)) := by
    have ht : Tendsto (fun k : ℕ ↦ (1 - (n : ℝ) / ((k : ℝ) + 1) : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).atTop_add
          tendsto_const_nhds))
    have hcoeff : Tendsto (fun k : ℕ ↦ if n ≤ k then (((((k + 1 - n : ℕ) : ℝ) /
        ((k : ℝ) + 1)) : ℂ)) else 0) atTop (𝓝 (1 : ℂ)) := by
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).congr'
        ((eventually_ge_atTop n).mono fun k hk ↦ ?_)
      dsimp only; rw [Function.comp_apply]; split_ifs
      · push_cast [Nat.cast_sub (hk.trans (Nat.le_succ k))]
        have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < k + 1).ne'
        field_simp [hk1]
      · contradiction
    simpa only [one_smul] using (hcoeff.smul_const (monomial hφ n f)).congr'
      ((eventually_ge_atTop n).mono fun k hk ↦ (cesaroMean_monomial hφ k n f).symm)
  have hfin (M : ℕ) (f : ℕ → C₀(X, ℂ)) :
      Tendsto (fun k ↦ cesaroMean hφ k (∑ n ∈ Finset.range (M + 1), monomial hφ n (f n)))
        atTop (𝓝 (∑ n ∈ Finset.range (M + 1), monomial hφ n (f n))) := by
    simp_rw [cesaroMean_sum]; exact tendsto_finsetSum _ fun n _ ↦ hmono n (f n)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨B, hB⟩ := Metric.denseRange_iff.mp (denseRange_ofL1 hφ) A (ε / 6) (by linarith)
  obtain ⟨M, hM⟩ := (Metric.tendsto_nhds.mp ((continuous_ofL1 hφ).continuousAt.tendsto.comp
    (SemicrossedL1.tendsto_sum_monomialL1 B)) (ε / 6) (by linarith)).exists
  let P : SemicrossedProduct X φ hφ := ∑ n ∈ Finset.range (M + 1), monomial hφ n (B.toLp n)
  have hAP : ‖A - P‖ < ε / 3 := by
    rw [dist_eq_norm] at hB; rw [dist_comm, dist_eq_norm] at hM
    calc ‖A - P‖ = ‖(A - ofL1 hφ B) + (ofL1 hφ B - P)‖ := by congr 1; abel
      _ ≤ ‖A - ofL1 hφ B‖ + ‖ofL1 hφ B - P‖ := norm_add_le _ _
      _ < ε / 6 + ε / 6 := add_lt_add hB
          (by simpa only [P, Function.comp_apply, map_sum, ← monomial_def] using hM)
      _ = ε / 3 := by ring
  refine (Metric.tendsto_nhds.mp (hfin M (fun n ↦ B.toLp n)) (ε / 3) (by linarith)).mono
    fun k hk ↦ ?_
  have hlin : cesaroMean hφ k A - cesaroMean hφ k P = cesaroMean hφ k (A - P) := by
    refine ext hφ fun m ↦ ?_; simp_rw [map_sub, fourierCoeff_cesaroMean]
    split_ifs <;> simp [← smul_sub]
  calc dist (cesaroMean hφ k A) A
      = ‖(cesaroMean hφ k A - cesaroMean hφ k P) + (cesaroMean hφ k P - P) + (P - A)‖ := by
        rw [dist_eq_norm]; congr 1; abel
    _ ≤ ‖cesaroMean hφ k (A - P)‖ + ‖cesaroMean hφ k P - P‖ + ‖A - P‖ := by
        grw [norm_add_le, norm_add_le, hlin, norm_sub_rev P A]
    _ ≤ ‖A - P‖ + ‖cesaroMean hφ k P - P‖ + ‖A - P‖ := by grw [norm_cesaroMean_le hφ k (A - P)]
    _ < ε / 3 + ε / 3 + ε / 3 :=
        add_lt_add (add_lt_add hAP (by simpa only [dist_eq_norm] using hk)) hAP
    _ = ε := by ring

end FourierAndCesaro

/-! ### 2. Admissible closed set sequences and associated ideals -/

section AdmissibleSetSeqAndIdeals
variable {X : Type u} [TopologicalSpace X] {φ : X → X}

/-- A sequence of closed subsets `{Xₙ}` satisfying `X_{n+1} ∪ φ '' X_{n+1} ⊆ Xₙ` for all `n`. -/
@[expose] def IsAdmissibleSetSeq (φ : X → X) (X_seq : ℕ → Set X) : Prop :=
  (∀ n : ℕ, IsClosed (X_seq n)) ∧ ∀ n : ℕ, X_seq (n + 1) ∪ φ '' X_seq (n + 1) ⊆ X_seq n

namespace IsAdmissibleSetSeq
lemma isClosed {X_seq : ℕ → Set X} (hX : IsAdmissibleSetSeq φ X_seq) (n : ℕ) :
    IsClosed (X_seq n) := hX.1 n

lemma subset_pred {X_seq : ℕ → Set X} (hX : IsAdmissibleSetSeq φ X_seq) (n : ℕ) :
    X_seq (n + 1) ⊆ X_seq n := subset_union_left.trans (hX.2 n)

lemma antitone {X_seq : ℕ → Set X} (hX : IsAdmissibleSetSeq φ X_seq) : Antitone X_seq :=
  antitone_nat_of_succ_le hX.subset_pred

lemma image_subset {X_seq : ℕ → Set X} (hX : IsAdmissibleSetSeq φ X_seq) (n : ℕ) :
    φ '' X_seq (n + 1) ⊆ X_seq n := subset_union_right.trans (hX.2 n)

lemma iterate_image_subset {X_seq : ℕ → Set X} (hX : IsAdmissibleSetSeq φ X_seq) (p q : ℕ) :
    φ^[q] '' X_seq (p + q) ⊆ X_seq p := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ, Set.image_comp]; exact ih.trans' (Set.image_mono (hX.image_subset _))

lemma iterate_image_subset_zero {X_seq : ℕ → Set X} (hX : IsAdmissibleSetSeq φ X_seq) (n : ℕ) :
    φ^[n] '' X_seq n ⊆ X_seq 0 := by simpa only [zero_add] using hX.iterate_image_subset 0 n
end IsAdmissibleSetSeq

/-- Closed two-sided ideal associated to an admissible sequence `{Xₙ}`:
`{A | ∀ n, ∀ x ∈ Xₙ, Eₙ(A) x = 0}`. -/
def idealOfSetSeq (hφ : IsProperMap φ) {X_seq : ℕ → Set X} (hX : IsAdmissibleSetSeq φ X_seq) :
    NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ) where
  carrier := {A | ∀ n : ℕ, ∀ x ∈ X_seq n, fourierCoeff hφ n A x = 0}
  zero_mem' n x _ := by simp
  add_mem' ha hb n x hx := by simp [ha n x hx, hb n x hx]
  smul_mem' c a ha n x hx := by simp [ha n x hx]
  mul_mem' {a b} _ hb n x hx := by
    rw [fourierCoeff_mul, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq; simp [hb pq.2 x (hX.antitone (by omega) hx)]

@[simp, grind =] theorem mem_idealOfSetSeq_iff (hφ : IsProperMap φ) {X_seq : ℕ → Set X}
    (hX : IsAdmissibleSetSeq φ X_seq) (A : SemicrossedProduct X φ hφ) :
    A ∈ idealOfSetSeq hφ hX ↔ ∀ n : ℕ, ∀ x ∈ X_seq n, fourierCoeff hφ n A x = 0 := Iff.rfl

/-- Every associated ideal `idealOfSetSeq hφ hX` is norm-closed. -/
theorem isClosed_idealOfSetSeq (hφ : IsProperMap φ) {X_seq : ℕ → Set X}
    (hX : IsAdmissibleSetSeq φ X_seq) :
    IsClosed (idealOfSetSeq hφ hX : Set (SemicrossedProduct X φ hφ)) := by
  rw [show (idealOfSetSeq hφ hX : Set (SemicrossedProduct X φ hφ)) =
      ⋂ n : ℕ, ⋂ x ∈ X_seq n, {A | fourierCoeff hφ n A x = 0} by ext A; simp]
  refine isClosed_iInter fun n ↦ isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_eq ?_ continuous_const
  simpa only [Function.comp_def, ZeroAtInftyContinuousMap.evalCLM_apply] using
    ((ZeroAtInftyContinuousMap.evalCLM ℂ x).continuous.comp (fourierCoeff hφ n).continuous)

/-- Left ideal closure of `idealOfSetSeq hφ hX`. -/
theorem mul_mem_left_idealOfSetSeq (hφ : IsProperMap φ) {X_seq : ℕ → Set X}
    (hX : IsAdmissibleSetSeq φ X_seq) {A : SemicrossedProduct X φ hφ}
    (hA : A ∈ idealOfSetSeq hφ hX) (B : SemicrossedProduct X φ hφ) :
    B * A ∈ idealOfSetSeq hφ hX := by
  rw [mem_idealOfSetSeq_iff] at hA ⊢; intro n x hx
  rw [fourierCoeff_mul, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  rw [Finset.mem_antidiagonal] at hpq; simp [hA pq.2 x (hX.antitone (by omega) hx)]

/-- Right ideal closure of `idealOfSetSeq hφ hX`. -/
theorem mul_mem_right_idealOfSetSeq (hφ : IsProperMap φ) {X_seq : ℕ → Set X}
    (hX : IsAdmissibleSetSeq φ X_seq) {A : SemicrossedProduct X φ hφ}
    (hA : A ∈ idealOfSetSeq hφ hX) (B : SemicrossedProduct X φ hφ) :
    A * B ∈ idealOfSetSeq hφ hX := by
  rw [mem_idealOfSetSeq_iff] at hA ⊢; intro n x hx
  rw [fourierCoeff_mul, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_; rw [Finset.mem_antidiagonal] at hpq
  simp [hA pq.1 (φ^[pq.2] x) (hX.iterate_image_subset pq.1 pq.2 ⟨x, hpq.symm ▸ hx, rfl⟩)]

theorem monomial_mem_idealOfSetSeq_iff (hφ : IsProperMap φ) {X_seq : ℕ → Set X}
    (hX : IsAdmissibleSetSeq φ X_seq) (n : ℕ) (f : C₀(X, ℂ)) :
    monomial hφ n f ∈ idealOfSetSeq hφ hX ↔ ∀ x ∈ X_seq n, f x = 0 := by
  rw [mem_idealOfSetSeq_iff]; refine ⟨fun h x hx ↦ by simpa using h n x hx, fun h m x hx ↦ ?_⟩
  rw [fourierCoeff_monomial]; split_ifs with hm
  · subst hm; exact h x hx
  · rfl

/-- Invariance of `idealOfSetSeq hφ hX` under Cesàro means. -/
theorem cesaroMean_mem_idealOfSetSeq (hφ : IsProperMap φ) {X_seq : ℕ → Set X}
    (hX : IsAdmissibleSetSeq φ X_seq) {A : SemicrossedProduct X φ hφ}
    (hA : A ∈ idealOfSetSeq hφ hX) (k : ℕ) : cesaroMean hφ k A ∈ idealOfSetSeq hφ hX := by
  rw [mem_idealOfSetSeq_iff] at hA ⊢; intro n x hx; rw [fourierCoeff_cesaroMean]
  split_ifs <;> simp [hA n x hx]

/-- Predicate `I ~ {Xₙ}` stating that `I` is the ideal associated to an admissible sequence
`X_seq`. -/
@[expose] def IsAssociatedIdeal (hφ : IsProperMap φ)
    (I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)) (X_seq : ℕ → Set X) : Prop :=
  ∃ hX : IsAdmissibleSetSeq φ X_seq, I = idealOfSetSeq hφ hX

/-- Predicate `I ~ {X₀}` stating that `I` is associated to the constant sequence `fun _ ↦ X₀`. -/
@[expose] def IsAssociatedConstIdeal (hφ : IsProperMap φ)
    (I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)) (X₀ : Set X) : Prop :=
  IsAssociatedIdeal hφ I (fun _ ↦ X₀)

/-- Superlevel sets `{x : X | δ ≤ ‖g x‖}` for `δ > 0` are compact for `g ∈ C₀(X, ℂ)`. -/
theorem isCompact_superlevel (g : C₀(X, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    IsCompact {x : X | δ ≤ ‖g x‖} := by
  obtain ⟨L, hL, hLball⟩ := mem_cocompact.mp (zero_at_infty g (Metric.ball_mem_nhds 0 hδ))
  refine hL.of_isClosed_subset (isClosed_le continuous_const (map_continuous g).norm) fun x hx ↦ ?_
  by_contra hxL
  have hlt : ‖g x‖ < δ := by
    simpa only [mem_preimage, Metric.mem_ball, dist_zero_right] using hLball hxL
  exact not_lt_of_ge hx hlt

/-- Norm estimate `‖α_l(u) g - g‖ ≤ 2δ` using a bump `w` equal to `1` on `φ^[l]({δ ≤ ‖g‖})`. -/
theorem norm_shiftEndo_mul_sub_le (hφ : IsProperMap φ) {u g w : C₀(X, ℂ)} (l : ℕ)
    (hu_norm : ‖u‖ ≤ 1) {M_norm δ : ℝ} (hM_pos : 0 < M_norm) (hg_norm : ‖g‖ ≤ M_norm)
    (hδ : 0 < δ) (hw_one : ∀ x : X, δ ≤ ‖g x‖ → w (φ^[l] x) = 1)
    (huw : ‖u * w - w‖ < δ / M_norm) :
    ‖shiftEndo hφ l u * g - g‖ ≤ 2 * δ := by
  refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun x ↦ ?_
  have hpt : (shiftEndo hφ l u * g - g) x = (u (φ^[l] x) - 1) * g x := by simp [sub_mul]
  rw [hpt, norm_mul]
  by_cases hx : δ ≤ ‖g x‖
  · have hu1 : u (φ^[l] x) - 1 = (u * w - w) (φ^[l] x) := by simp [hw_one x hx]
    have hu_bd : ‖u (φ^[l] x) - 1‖ ≤ δ / M_norm := by
      rw [hu1]; exact (ZeroAtInftyContinuousMap.norm_coe_le_norm _ _).trans huw.le
    have hg_bd : ‖g x‖ ≤ M_norm :=
      (ZeroAtInftyContinuousMap.norm_coe_le_norm g x).trans hg_norm
    calc ‖u (φ^[l] x) - 1‖ * ‖g x‖
        ≤ (δ / M_norm) * M_norm := mul_le_mul hu_bd hg_bd (norm_nonneg _) (by positivity)
      _ = δ := div_mul_cancel₀ δ hM_pos.ne'
      _ ≤ 2 * δ := by linarith
  · have hg_lt : ‖g x‖ < δ := not_le.mp hx
    have hu_bd : ‖u (φ^[l] x) - 1‖ ≤ 2 := by
      calc ‖u (φ^[l] x) - 1‖ ≤ ‖u (φ^[l] x)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖u‖ + 1 := add_le_add (ZeroAtInftyContinuousMap.norm_coe_le_norm u _) norm_one.le
        _ ≤ 1 + 1 := by linarith
        _ = 2 := by norm_num
    exact mul_le_mul hu_bd hg_lt.le (norm_nonneg _) zero_le_two

section LocallyCompactHausdorff
variable [LocallyCompactSpace X] [T2Space X]

/-- Urysohn norm-`1` separation lemma in `C₀(X, ℂ)`: for a closed set `S` and `x₀ ∉ S`, there
exists `f : C₀(X, ℂ)` with `f x₀ = 1`, `f = 0` on `S`, and `‖f‖ = 1`. -/
theorem exists_zeroAtInfty_apply_eq_one_eqOn_zero {S : Set X} (hS : IsClosed S) {x₀ : X}
    (hx₀ : x₀ ∉ S) : ∃ f : C₀(X, ℂ), f x₀ = 1 ∧ (∀ x ∈ S, f x = 0) ∧ ‖f‖ = 1 := by
  obtain ⟨u, hux, hu_zero, hu_Icc⟩ :=
    ZeroAtInftyContinuousMap.exists_apply_eq_one_of_isOpen hS.isOpen_compl hx₀
  refine ⟨ZeroAtInftyContinuousMap.ofRealLI X ℂ u, by simp [hux],
    fun x hx ↦ by simp [hu_zero x (not_notMem.mpr hx)], ?_⟩
  rw [(ZeroAtInftyContinuousMap.ofRealLI X ℂ).norm_map]
  refine le_antisymm ((ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun x ↦ ?_) ?_
  · rw [Real.norm_of_nonneg (hu_Icc x).1]; exact (hu_Icc x).2
  · simpa [hux] using ZeroAtInftyContinuousMap.norm_coe_le_norm u x₀

theorem mem_setSeq_iff_of_isAssociatedIdeal (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) {n : ℕ} {x : X} :
    x ∈ X_seq n ↔ ∀ A ∈ I, fourierCoeff hφ n A x = 0 := by
  obtain ⟨hX, rfl⟩ := hI
  refine ⟨fun hx A hA ↦ (mem_idealOfSetSeq_iff hφ hX A).mp hA n x hx, fun h ↦ ?_⟩
  by_contra hx
  obtain ⟨f, hfx, hfS, -⟩ := exists_zeroAtInfty_apply_eq_one_eqOn_zero (hX.isClosed n) hx
  have h0 := h (monomial hφ n f) ((monomial_mem_idealOfSetSeq_iff hφ hX n f).mpr hfS)
  rw [fourierCoeff_monomial_self, hfx] at h0; exact one_ne_zero h0

/-- Uniqueness of the admissible closed set sequence representing an associated ideal. -/
theorem setSeq_eq_of_isAssociatedIdeal (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq Y_seq : ℕ → Set X}
    (hIX : IsAssociatedIdeal hφ I X_seq) (hIY : IsAssociatedIdeal hφ I Y_seq) :
    X_seq = Y_seq := by
  funext n; ext x
  rw [mem_setSeq_iff_of_isAssociatedIdeal hφ hIX, mem_setSeq_iff_of_isAssociatedIdeal hφ hIY]

theorem eq_bot_iff_of_isAssociatedIdeal (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) : I = ⊥ ↔ ∀ n : ℕ, X_seq n = Set.univ := by
  constructor
  · intro hbot n; ext x; simp only [Set.mem_univ, iff_true]
    rw [mem_setSeq_iff_of_isAssociatedIdeal hφ hI]
    intro A hA; rw [hbot, NonUnitalAlgebra.mem_bot] at hA; rw [hA, map_zero]; rfl
  · intro huniv; obtain ⟨hX, rfl⟩ := hI; rw [eq_bot_iff]
    intro A hA; rw [NonUnitalAlgebra.mem_bot, eq_zero_iff]
    intro n; ext x; exact (mem_idealOfSetSeq_iff hφ hX A).mp hA n x (by rw [huniv n]; trivial)

theorem ne_bot_iff_of_isAssociatedIdeal (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) : I ≠ ⊥ ↔ ∃ n : ℕ, X_seq n ≠ Set.univ :=
  (not_congr (eq_bot_iff_of_isAssociatedIdeal hφ hI)).trans not_forall

/-- A nonzero associated ideal forces `X` to be nonempty. -/
theorem nonempty_of_isAssociatedIdeal_ne_bot (hφ : IsProperMap φ)
    {I : NonUnitalSubalgebra ℂ (SemicrossedProduct X φ hφ)} {X_seq : ℕ → Set X}
    (hI : IsAssociatedIdeal hφ I X_seq) (hne : I ≠ ⊥) : Nonempty X := by
  obtain ⟨n, hn⟩ := (ne_bot_iff_of_isAssociatedIdeal hφ hI).mp hne
  by_contra hemp; rw [not_nonempty_iff] at hemp
  exact hn (Set.eq_univ_of_forall fun x ↦ False.elim (hemp.false x))

end LocallyCompactHausdorff
end AdmissibleSetSeqAndIdeals
end SemicrossedProduct

end Papers.arxiv_2301_04380
