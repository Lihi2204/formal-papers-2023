module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alves, Jean Lelis, Diego Marques,
   Pavel Trojovský, "On the Exceptional Set of Transcendental Entire Functions in Several
   Variables", arXiv:2306.03281 (v1), https://arxiv.org/abs/2306.03281v1, DOI:
   https://doi.org/10.1017/S0004972723001041. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03281.Defs

import PaperLib.NumberTheory.SiegelShidlovsky.Defs
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.Algebraic.Integral
import Papers.arxiv_2306_03281.AlgebraicEntire
import Papers.arxiv_2306_03281.Theorem2

/-!
# Realization of Exceptional Sets by Rational Power Series (`arXiv:2306.03281v1`)

This module proves the main theorem of Alves--Lelis--Marques--Trojovský
(`main.tex`): for every positive integer $m$ and every subset
$S \subseteq \overline{\mathbb{Q}}^m$ that contains the origin and is closed under coordinatewise
complex conjugation, there exist uncountably many transcendental entire functions
$\psi \in \mathbb{Q}[[z_1, \dots, z_m]]$ whose exceptional set $S_\psi$ equals $S$.

Because symmetrization $f \mapsto (z \mapsto (f(z) + \overline{f(\overline{z})}) / 2)$ from
$(\mathbb{Q}^* + i\mathbb{Q})[[z_1, \dots, z_m]]$ to $\mathbb{Q}[[z_1, \dots, z_m]]$ is not
injective, uncountability is established by diagonalizing against a putative countable solution set
at the transcendental real point $x_0 = (\pi, \dots, \pi)$ and invoking
`Papers.arxiv_2306_03281.teo2_exists_uncountable_transcendentalEntire`.

## Main declarations

* `Papers.arxiv_2306_03281.teo1_exists_uncountable_transcendentalEntire_rat_exceptionalSet`:
  for any `0 < m` and conjugation-invariant `S ⊆ ℚ̄^m` containing `0`, the set of transcendental
  entire power series `ψ ∈ ℚ[[z_1, ..., z_m]]` with `exceptionalSet ψ = S` is uncountable.
* `Papers.arxiv_2306_03281.teo1_nonvacuity_witness`: concrete joint intended-domain non-vacuity
  witness at `m = 2` with `S = {![0, 0], ![Complex.I, 0], ![-Complex.I, 0]}`.

## Source correspondence

In `main.tex`:

* Lines 193--197:
  `Papers.arxiv_2306_03281.teo1_exists_uncountable_transcendentalEntire_rat_exceptionalSet`,
  `Papers.arxiv_2306_03281.teo1_nonvacuity_witness`.
* Lines 210--239 (derivation from `\label{teo2}`): proved using
  `Papers.arxiv_2306_03281.teo2_exists_uncountable_transcendentalEntire` combined with
  diagonalization at $x_0 = (\pi, \dots, \pi)$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_03281

open scoped Polynomial

private lemma dense_homeomorph_image {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (φ : α ≃ₜ β) {s : Set α} (hs : Dense s) : Dense (φ '' s) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨y, hyU⟩
  obtain ⟨x, hxU, hxs⟩ :=
    dense_iff_inter_open.mp hs (φ ⁻¹' U) (hU.preimage φ.continuous) ⟨φ.symm y, by simpa using hyU⟩
  exact ⟨φ x, hxU, ⟨x, hxs, rfl⟩⟩

private lemma dense_mul_ratMul_add_I_mul_rat {c : ℂ} (hc : c ≠ 0) :
    Dense ((fun w : ℂ ↦ w * c) ''
      {z : ℂ | (∃ q : ℚ, q ≠ 0 ∧ (q : ℝ) = z.re) ∧ ∃ r : ℚ, (r : ℝ) = z.im}) := by
  let φ : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ c hc
  have himg : φ '' {z : ℂ | (∃ q : ℚ, q ≠ 0 ∧ (q : ℝ) = z.re) ∧ ∃ r : ℚ, (r : ℝ) = z.im} =
      (fun w : ℂ ↦ w * c) ''
        {z : ℂ | (∃ q : ℚ, q ≠ 0 ∧ (q : ℝ) = z.re) ∧ ∃ r : ℚ, (r : ℝ) = z.im} := by
    ext w
    simp [φ, mul_comm]
  rw [← himg]
  exact dense_homeomorph_image φ dense_ratMul_add_I_mul_rat

private lemma dense_re_notMem_of_countable {A : Set ℝ} (hA : A.Countable) :
    Dense {z : ℂ | z.re ∉ A} := by
  rw [Metric.dense_iff]
  intro z ε hε
  have hIoo_unct : ¬ (Set.Ioo (z.re - ε / 2) (z.re + ε / 2)).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    linarith
  have hnot_sub : ¬ (Set.Ioo (z.re - ε / 2) (z.re + ε / 2) ⊆ A) :=
    fun hsub ↦ hIoo_unct (hA.mono hsub)
  obtain ⟨x, hxIoo, hxA⟩ := Set.not_subset.mp hnot_sub
  refine ⟨⟨x, z.im⟩, ?_, hxA⟩
  rw [Metric.mem_ball, Complex.dist_eq]
  have hre : |x - z.re| < ε / 2 :=
    abs_sub_lt_iff.mpr ⟨by linarith [hxIoo.2], by linarith [hxIoo.1]⟩
  calc
    ‖(⟨x, z.im⟩ : ℂ) - z‖
        ≤ |((⟨x, z.im⟩ : ℂ) - z).re| + |((⟨x, z.im⟩ : ℂ) - z).im| :=
          Complex.norm_le_abs_re_add_abs_im _
    _ = |x - z.re| + 0 := by simp
    _ < ε := by linarith

private lemma ratMul_add_I_mul_rat_props {w : ℂ}
    (hw : (∃ q : ℚ, q ≠ 0 ∧ (q : ℝ) = w.re) ∧ ∃ r : ℚ, (r : ℝ) = w.im) :
    (∃ q : ℚ, q ≠ 0 ∧ (w + star w) / 2 = (q : ℂ)) ∧ IsAlgebraic ℚ w ∧ w ≠ 0 := by
  obtain ⟨⟨q, hq0, hq⟩, ⟨r, hr⟩⟩ := hw
  have hre : (w + star w) / 2 = (q : ℂ) := by
    apply Complex.ext
    · simp [hq]
    · simp
  have hw_eq : w = (q : ℂ) + (r : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hq]
    · simp [hr]
  have hw_alg : IsAlgebraic ℚ w := by
    rw [hw_eq]
    exact (isAlgebraic_algebraMap q).add
      ((isAlgebraic_algebraMap r).mul (Complex.isIntegral_I ℚ).isAlgebraic)
  have hw_ne : w ≠ 0 := by
    intro h0
    have hq_zero : (q : ℝ) = 0 := by simpa [h0] using hq
    exact hq0 (Rat.cast_eq_zero.mp hq_zero)
  exact ⟨⟨q, hq0, hre⟩, hw_alg, hw_ne⟩

private lemma not_isAlgebraic_mul_pow_pi {n : ℕ} (hn : 0 < n) {γ β : ℂ} (hγ0 : γ ≠ 0)
    (hγ : IsAlgebraic ℚ γ) (hβ : IsAlgebraic ℚ β) (heq : γ * (Real.pi : ℂ) ^ n = β) : False := by
  have hpow : (Real.pi : ℂ) ^ n = γ⁻¹ * β := by
    rw [← heq, inv_mul_cancel_left₀ hγ0]
  have hpow_alg : IsAlgebraic ℚ ((Real.pi : ℂ) ^ n) := hpow ▸ hγ.inv.mul hβ
  exact Complex.transcendental_rat_pi (IsAlgebraic.of_pow hn hpow_alg)

private lemma not_isAlgebraic_add_mul_pow_pi_lt {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (h12 : n₁ < n₂)
    {γ₁ γ₂ β : ℂ} (hγ₁ : IsAlgebraic ℚ γ₁) (hγ₂ : IsAlgebraic ℚ γ₂) (hγ₂0 : γ₂ ≠ 0)
    (hβ : IsAlgebraic ℚ β)
    (heq : γ₁ * (Real.pi : ℂ) ^ n₁ + γ₂ * (Real.pi : ℂ) ^ n₂ = β) : False := by
  let A := Subalgebra.algebraicClosure ℚ ℂ
  let a : ℂ := γ₂⁻¹ * γ₁
  let b : ℂ := γ₂⁻¹ * β
  have ha : IsAlgebraic ℚ a := hγ₂.inv.mul hγ₁
  have hb : IsAlgebraic ℚ b := hγ₂.inv.mul hβ
  let aA : A := ⟨a, ha⟩
  let bA : A := ⟨b, hb⟩
  let P : Polynomial A :=
    Polynomial.X ^ n₂ + Polynomial.C aA * Polynomial.X ^ n₁ - Polynomial.C bA
  have hP0 : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff n₂ = 0 := by rw [h0, Polynomial.coeff_zero]
    have hn12 : n₁ ≠ n₂ := h12.ne
    have hn20 : (0 : ℕ) ≠ n₂ := (hn₁.trans h12).ne
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ↓reduceIte, Polynomial.coeff_C_mul_X_pow, hn12.symm, Polynomial.coeff_C, hn20.symm,
      add_zero, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hPval : Polynomial.aeval (Real.pi : ℂ) P = 0 := by
    have haeval : Polynomial.aeval (Real.pi : ℂ) P =
        (Real.pi : ℂ) ^ n₂ + a * (Real.pi : ℂ) ^ n₁ - b := by
      simp [P, aA, bA]
    rw [haeval]
    have hcalc : (Real.pi : ℂ) ^ n₂ + a * (Real.pi : ℂ) ^ n₁ - b =
        γ₂⁻¹ * (γ₁ * (Real.pi : ℂ) ^ n₁ + γ₂ * (Real.pi : ℂ) ^ n₂ - β) := by
      dsimp only [a, b]
      rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hγ₂0, one_mul]
      ring
    rw [hcalc, heq, sub_self, mul_zero]
  have hpi_algA : IsAlgebraic A (Real.pi : ℂ) := ⟨P, hP0, hPval⟩
  exact Complex.transcendental_rat_pi (hpi_algA.restrictScalars ℚ)

private lemma not_isAlgebraic_add_mul_pow_pi {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hne : n₁ ≠ n₂) {γ₁ γ₂ β : ℂ} (hγ₁ : IsAlgebraic ℚ γ₁) (hγ₂ : IsAlgebraic ℚ γ₂)
    (hγ₁0 : γ₁ ≠ 0) (hγ₂0 : γ₂ ≠ 0) (hβ : IsAlgebraic ℚ β)
    (heq : γ₁ * (Real.pi : ℂ) ^ n₁ + γ₂ * (Real.pi : ℂ) ^ n₂ = β) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_isAlgebraic_add_mul_pow_pi_lt hn₁ hlt hγ₁ hγ₂ hγ₂0 hβ heq
  · exact not_isAlgebraic_add_mul_pow_pi_lt hn₂ hgt hγ₂ hγ₁ hγ₁0 hβ (by rwa [add_comm])

private lemma hasSum_symmetrize {m : ℕ} {f : (Fin m → ℂ) → ℂ} {c : (Fin m → ℕ) → ℂ}
    (hc : ∀ z : Fin m → ℂ, HasSum (fun k ↦ c k * ∏ i, z i ^ k i) (f z)) (z : Fin m → ℂ) :
    HasSum (fun k ↦ ((c k + star (c k)) / 2) * ∏ i, z i ^ k i)
      ((f z + star (f (star z))) / 2) := by
  have h1 := hc z
  have h2_raw := hc (star z)
  have h2_conj : HasSum (fun k ↦ star (c k * ∏ i, (star z i) ^ k i)) (star (f (star z))) := by
    simpa only [Complex.star_def] using (Complex.hasSum_conj').mpr h2_raw
  have h2 : HasSum (fun k ↦ star (c k) * ∏ i, z i ^ k i) (star (f (star z))) := by
    refine h2_conj.congr_fun fun k ↦ ?_
    simp only [Complex.star_def, Pi.star_apply, map_mul, map_prod, map_pow,
      starRingEnd_self_apply]
  refine ((h1.add h2).div_const 2).congr_fun fun k ↦ ?_
  ring

private lemma exceptionalSet_symmetrize {m : ℕ}
    {S : Set (Fin m → ℂ)}
    (hS_alg : ∀ u ∈ S, ∀ i, IsAlgebraic ℚ (u i))
    (hS_conj : ∀ u ∈ S, star u ∈ S)
    {idx : ↑({u : Fin m → ℂ | ∀ i, IsAlgebraic ℚ (u i)} \ S) → ℕ}
    (hidx_inj : Function.Injective idx)
    {f : (Fin m → ℂ) → ℂ}
    (hf_S : ∀ u ∈ S, IsAlgebraic ℚ (f u))
    (hf_diff : ∀ (u : Fin m → ℂ) (hu : u ∈ {u : Fin m → ℂ | ∀ i, IsAlgebraic ℚ (u i)} \ S),
      ∃ w : ℂ, ((∃ q : ℚ, q ≠ 0 ∧ (q : ℝ) = w.re) ∧ ∃ r : ℚ, (r : ℝ) = w.im) ∧
        w * (Real.pi : ℂ) ^ (idx ⟨u, hu⟩ + 1) = f u) :
    exceptionalSet (fun z ↦ (f z + star (f (star z))) / 2) = S := by
  let ψ : (Fin m → ℂ) → ℂ := fun z ↦ (f z + star (f (star z))) / 2
  change exceptionalSet ψ = S
  ext u
  rw [mem_exceptionalSet_iff]
  constructor
  · rintro ⟨huX, hψu⟩
    by_contra huS
    have huXS : u ∈ {u : Fin m → ℂ | ∀ i, IsAlgebraic ℚ (u i)} \ S := ⟨huX, huS⟩
    obtain ⟨w₁, hw₁K, hw₁_eq⟩ := hf_diff u huXS
    obtain ⟨⟨q₁, hq₁0, hq₁⟩, hw₁_alg, hw₁_ne⟩ := ratMul_add_I_mul_rat_props hw₁K
    let n₁ : ℕ := idx ⟨u, huXS⟩ + 1
    have hn₁ : 0 < n₁ := Nat.succ_pos _
    by_cases hstar : star u = u
    · have hψu_eq : (q₁ : ℂ) * (Real.pi : ℂ) ^ n₁ = ψ u := by
        have hf_star : star (f (star u)) = star w₁ * (Real.pi : ℂ) ^ n₁ := by
          rw [hstar, ← hw₁_eq]
          dsimp only [n₁]
          simp
        dsimp only [ψ]
        rw [← hq₁, ← hw₁_eq, hf_star]
        ring
      exact not_isAlgebraic_mul_pow_pi hn₁ (Rat.cast_ne_zero.mpr hq₁0)
        (isAlgebraic_algebraMap q₁) hψu hψu_eq
    · have hsuX : ∀ i, IsAlgebraic ℚ (star u i) := isAlgebraic_star_fun_iff.mpr huX
      have hsuS : star u ∉ S := fun hmem ↦ huS (star_star u ▸ hS_conj (star u) hmem)
      have hsuXS : star u ∈ {u : Fin m → ℂ | ∀ i, IsAlgebraic ℚ (u i)} \ S := ⟨hsuX, hsuS⟩
      obtain ⟨w₂, hw₂K, hw₂_eq⟩ := hf_diff (star u) hsuXS
      obtain ⟨-, hw₂_alg, hw₂_ne⟩ := ratMul_add_I_mul_rat_props hw₂K
      let n₂ : ℕ := idx ⟨star u, hsuXS⟩ + 1
      have hn₂ : 0 < n₂ := Nat.succ_pos _
      have hn12 : n₁ ≠ n₂ := fun h ↦ hstar (Subtype.ext_iff.mp (hidx_inj (Nat.succ.inj h))).symm
      have h2ψ_alg : IsAlgebraic ℚ (2 * ψ u) := (isAlgebraic_algebraMap (2 : ℚ)).mul hψu
      have heq : w₁ * (Real.pi : ℂ) ^ n₁ + star w₂ * (Real.pi : ℂ) ^ n₂ = 2 * ψ u := by
        have hf_star : star (f (star u)) = star w₂ * (Real.pi : ℂ) ^ n₂ := by
          rw [← hw₂_eq]
          dsimp only [n₂]
          simp
        dsimp only [ψ]
        rw [← hw₁_eq, hf_star]
        ring
      exact not_isAlgebraic_add_mul_pow_pi hn₁ hn₂ hn12 hw₁_alg (isAlgebraic_star_iff.mpr hw₂_alg)
        hw₁_ne (star_ne_zero.mpr hw₂_ne) h2ψ_alg heq
  · intro huS
    refine ⟨hS_alg u huS, ?_⟩
    have hdiv2 : IsAlgebraic ℚ ((2⁻¹ : ℚ) : ℂ) := isAlgebraic_algebraMap (2⁻¹ : ℚ)
    have hψ_alg : IsAlgebraic ℚ ((f u + star (f (star u))) * ((2⁻¹ : ℚ) : ℂ)) :=
      ((hf_S u huS).add (isAlgebraic_star_iff.mpr (hf_S (star u) (hS_conj u huS)))).mul hdiv2
    simpa [ψ, div_eq_mul_inv] using hψ_alg

/-- Every conjugation-invariant subset `S ⊆ ℚ̄^m` containing `0` (for `0 < m`) is the exceptional
set of uncountably many transcendental entire functions in `ℚ[[z_1, ..., z_m]]`. -/
theorem teo1_exists_uncountable_transcendentalEntire_rat_exceptionalSet
    {m : ℕ} (hm : 0 < m)
    (S : Set (Fin m → ℂ))
    (hS_alg : ∀ u ∈ S, ∀ i, IsAlgebraic ℚ (u i))
    (hS_conj : ∀ u ∈ S, star u ∈ S)
    (hS_zero : (0 : Fin m → ℂ) ∈ S) :
    ¬ ({f : (Fin m → ℂ) → ℂ |
        HasPowerSeriesCoeffIn (Set.range ((↑) : ℚ → ℂ)) f ∧
          IsTranscendentalEntire f ∧
          exceptionalSet f = S}).Countable := by
  classical
  let G : Set ((Fin m → ℂ) → ℂ) :=
    {ψ : (Fin m → ℂ) → ℂ |
      HasPowerSeriesCoeffIn (Set.range ((↑) : ℚ → ℂ)) ψ ∧
        IsTranscendentalEntire ψ ∧
        exceptionalSet ψ = S}
  intro hG
  let x₀ : Fin m → ℂ := fun _ ↦ (Real.pi : ℂ)
  let X : Set (Fin m → ℂ) := {u : Fin m → ℂ | ∀ i, IsAlgebraic ℚ (u i)}
  have hX_cnt : X.Countable := countable_isAlgebraic_fin_complex m
  have hx₀_notMem : x₀ ∉ X := fun hx₀ ↦
    Complex.transcendental_rat_pi (hx₀ ⟨0, hm⟩)
  have hx₀_star : star x₀ = x₀ := by
    ext i
    simp [x₀]
  let A : Set ℝ := (fun ψ : (Fin m → ℂ) → ℂ ↦ (ψ x₀).re) '' G
  have hA_cnt : A.Countable := hG.image _
  let E₀ : Set ℂ := {z : ℂ | z.re ∉ A}
  have hE₀ : Dense E₀ := dense_re_notMem_of_countable hA_cnt
  have hXS_cnt : Countable ↑(X \ S) := (hX_cnt.mono Set.sdiff_subset).to_subtype
  obtain ⟨idx, hidx_inj⟩ := @exists_injective_nat ↑(X \ S) hXS_cnt
  let K : Set ℂ := {z : ℂ | (∃ q : ℚ, q ≠ 0 ∧ (q : ℝ) = z.re) ∧ ∃ r : ℚ, (r : ℝ) = z.im}
  have hK : Dense K := dense_ratMul_add_I_mul_rat
  let E : (Fin m → ℂ) → Set ℂ := fun u ↦
    if u = x₀ then E₀
    else if u ∈ S then {z : ℂ | IsAlgebraic ℚ z}
    else if h : u ∈ X \ S then (fun w : ℂ ↦ w * (Real.pi : ℂ) ^ (idx ⟨u, h⟩ + 1)) '' K
    else Set.univ
  have hE : ∀ u ∈ insert x₀ X, Dense (E u) := by
    intro u hu
    by_cases hux₀ : u = x₀
    · simp only [E, hux₀, ↓reduceIte]
      exact hE₀
    · have huX : u ∈ X := (Set.mem_insert_iff.mp hu).resolve_left hux₀
      by_cases huS : u ∈ S
      · simp only [E, hux₀, ↓reduceIte, huS]
        exact dense_isAlgebraic_complex
      · have huXS : u ∈ X \ S := ⟨huX, huS⟩
        simp only [E, hux₀, ↓reduceIte, huS, huXS]
        have hpi_pow_ne : (Real.pi : ℂ) ^ (idx ⟨u, huXS⟩ + 1) ≠ 0 :=
          pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        exact dense_mul_ratMul_add_I_mul_rat hpi_pow_ne
  have h0_inter : (0 : Fin m → ℂ) ∈ insert x₀ X → (E 0 ∩ K).Nonempty := by
    intro _
    have h0_ne : (0 : Fin m → ℂ) ≠ x₀ := by
      intro h0
      have h0X : (0 : Fin m → ℂ) ∈ X := fun _ ↦ isAlgebraic_zero
      exact hx₀_notMem (h0 ▸ h0X)
    have hE0 : E 0 = {z : ℂ | IsAlgebraic ℚ z} := by
      simp [E, h0_ne, hS_zero]
    rw [hE0]
    exact ⟨1, isAlgebraic_one, ⟨1, one_ne_zero, by simp⟩, ⟨0, by simp⟩⟩
  have hunct := teo2_exists_uncountable_transcendentalEntire hm (insert x₀ X)
    (hX_cnt.insert x₀) K hK E hE h0_inter
  have hne : ({f : (Fin m → ℂ) → ℂ |
      HasPowerSeriesCoeffIn K f ∧ IsTranscendentalEntire f ∧
        ∀ u ∈ insert x₀ X, f u ∈ E u}).Nonempty := by
    by_contra hmt
    exact hunct (Set.not_nonempty_iff_eq_empty.mp hmt ▸ Set.countable_empty)
  obtain ⟨f, hf_pow, -, hf_eval⟩ := hne
  obtain ⟨c, hcK, hc_sum⟩ := hasPowerSeriesCoeffIn_iff.mp hf_pow
  let ψ : (Fin m → ℂ) → ℂ := fun z ↦ (f z + star (f (star z))) / 2
  let d : (Fin m → ℕ) → ℂ := fun k ↦ (c k + star (c k)) / 2
  have hd_props : ∀ k, ∃ q : ℚ, q ≠ 0 ∧ d k = (q : ℂ) :=
    fun k ↦ (ratMul_add_I_mul_rat_props (hcK k)).1
  have hd_sum : ∀ z : Fin m → ℂ, HasSum (fun k ↦ d k * ∏ i, z i ^ k i) (ψ z) :=
    fun z ↦ hasSum_symmetrize hc_sum z
  have hψ_pow : HasPowerSeriesCoeffIn (Set.range ((↑) : ℚ → ℂ)) ψ := by
    refine hasPowerSeriesCoeffIn_iff.mpr ⟨d, fun k ↦ ?_, hd_sum⟩
    obtain ⟨q, -, hq⟩ := hd_props k
    exact ⟨q, hq.symm⟩
  have hψ_trans : IsTranscendentalEntire ψ := by
    refine isTranscendentalEntire_of_hasSum_infinite_support hd_sum ?_
    let ι : ℕ → Fin m → ℕ := fun n _ ↦ n
    have hι_inj : Function.Injective ι := fun n₁ n₂ h ↦ congrFun h ⟨0, hm⟩
    refine Set.infinite_of_injective_forall_mem hι_inj fun n ↦ ?_
    obtain ⟨q, hq0, hq⟩ := hd_props (ι n)
    change d (ι n) ≠ 0
    rw [hq]
    exact Rat.cast_ne_zero.mpr hq0
  have hf_S : ∀ u ∈ S, IsAlgebraic ℚ (f u) := by
    intro u huS
    have huX : u ∈ X := hS_alg u huS
    have hux₀ : u ≠ x₀ := fun h ↦ hx₀_notMem (h ▸ huX)
    have hmem := hf_eval u (Set.mem_insert_of_mem x₀ huX)
    simpa [E, hux₀, huS] using hmem
  have hf_diff : ∀ (u : Fin m → ℂ) (hu : u ∈ X \ S),
      ∃ w ∈ K, w * (Real.pi : ℂ) ^ (idx ⟨u, hu⟩ + 1) = f u := by
    intro u huXS
    have hux₀ : u ≠ x₀ := fun h ↦ hx₀_notMem (h ▸ huXS.1)
    have hmem := hf_eval u (Set.mem_insert_of_mem x₀ huXS.1)
    simp only [E, hux₀, ↓reduceIte, huXS.2, huXS] at hmem
    exact hmem
  have hψ_exc : exceptionalSet ψ = S :=
    exceptionalSet_symmetrize hS_alg hS_conj hidx_inj hf_S hf_diff
  have hψG : ψ ∈ G := ⟨hψ_pow, hψ_trans, hψ_exc⟩
  have hre_mem : (ψ x₀).re ∈ A := ⟨ψ, hψG, rfl⟩
  have hfx₀_mem : f x₀ ∈ E x₀ := hf_eval x₀ (Set.mem_insert x₀ X)
  have hfx₀_notMem : (f x₀).re ∉ A := by
    simpa [E, E₀] using hfx₀_mem
  have hre_eq : (ψ x₀).re = (f x₀).re := by
    dsimp only [ψ]
    rw [hx₀_star]
    simp
  exact hfx₀_notMem (hre_eq ▸ hre_mem)

/-- Concrete joint intended-domain non-vacuity witness at `m = 2`: the set
`S = {![0, 0], ![Complex.I, 0], ![-Complex.I, 0]}` is a proper conjugation-invariant subset of
`ℚ̄^2` containing `0` and non-real algebraic points, and is the exceptional set of uncountably many
transcendental entire functions in `ℚ[[z_1, z_2]]`. -/
theorem teo1_nonvacuity_witness :
    let S : Set (Fin 2 → ℂ) := {![0, 0], ![Complex.I, 0], ![-Complex.I, 0]}
    (0 : ℕ) < 2 ∧
      (∀ u ∈ S, ∀ i, IsAlgebraic ℚ (u i)) ∧
      (∀ u ∈ S, star u ∈ S) ∧
      (0 : Fin 2 → ℂ) ∈ S ∧
      ![(1 : ℂ), 0] ∉ S ∧
      ¬ ({f : (Fin 2 → ℂ) → ℂ |
          HasPowerSeriesCoeffIn (Set.range ((↑) : ℚ → ℂ)) f ∧
            IsTranscendentalEntire f ∧
            exceptionalSet f = S}).Countable := by
  intro S
  have hm : (0 : ℕ) < 2 := by norm_num
  have hS_alg : ∀ u ∈ S, ∀ i, IsAlgebraic ℚ (u i) := by
    rintro u (rfl | rfl | rfl) i <;> fin_cases i
    · exact isAlgebraic_zero
    · exact isAlgebraic_zero
    · exact (Complex.isIntegral_I ℚ).isAlgebraic
    · exact isAlgebraic_zero
    · exact ((Complex.isIntegral_I ℚ).isAlgebraic).neg
    · exact isAlgebraic_zero
  have hS_conj : ∀ u ∈ S, star u ∈ S := by
    rintro u (rfl | rfl | rfl)
    · left
      ext i
      fin_cases i <;> simp
    · right
      right
      ext i
      fin_cases i <;> simp
    · right
      left
      ext i
      fin_cases i <;> simp
  have hS_zero : (0 : Fin 2 → ℂ) ∈ S := by
    left
    ext i
    fin_cases i <;> rfl
  have h1_notMem : ![(1 : ℂ), 0] ∉ S := by
    rintro (h | h | h) <;>
      have h0 := congrArg Complex.re (congrFun h 0) <;>
      simp at h0
  exact ⟨hm, hS_alg, hS_conj, hS_zero, h1_notMem,
    teo1_exists_uncountable_transcendentalEntire_rat_exceptionalSet hm S hS_alg hS_conj hS_zero⟩

end Papers.arxiv_2306_03281
