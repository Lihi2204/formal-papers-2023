module

public import PaperLib.Analysis.BooleanFunction.Influence
public import PaperLib.Combinatorics.BooleanFunction.Poincare
public import Papers.arxiv_2311_11025.Preliminaries

import Mathlib.Algebra.Order.Chebyshev

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "Estimation of function's
   supports under arithmetic constraints", arXiv:2311.11025, https://arxiv.org/abs/2311.11025.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_11025/README.md.
-/

/-!
# Influence, Fourth-Moment Additive Energy, and Discrete Poincaré Bridges

This module formalizes the two Section 3 lemmas and analytic lower-bound bridges in Norbert
Hegyvári, *"Estimation of function's supports under arithmetic constraints"* (`arXiv:2311.11025`):

1. **Spectral total-influence formula**: for every $\{0, 1\}$-valued Boolean function
   $f : \mathbb{F}_2^n \to \mathbb{R}$,
   $$I(f) = 4 \sum_{S \subseteq [n]} |S|\,\widehat{f}(S)^2,$$
   proven via the coordinate-flip difference representation and Plancherel/Parseval orthogonality
   (and bridged to `BooleanFunction.totalInf` via `BooleanFunction.boolVecEquivZMod2`).
2. **Fourth-moment additive energy identity**: for $A \subseteq \mathbb{F}_2^n$ and
   $f = \mathbf{1}_A$,
   $$\frac{1}{2^{3n}} E(A) = \mathbb{E}_{x, y, z}(f(x) f(y) f(z) f(x + y + z)) =
     \sum_{r \in \mathbb{F}_2^n} \widehat{f}(r)^4.$$
3. **Discrete Poincaré and representation Cauchy–Schwarz bounds**:
   $$4 \frac{|A|}{2^n}\left(1 - \frac{|A|}{2^n}\right) \le I(\mathbf{1}_A)$$
   (bridged to `BooleanFunction.pBiasedMeasure_mul_one_sub_le_pBiasedTotalInf`) and
   $$|A|^4 \le 2^n E(A).$$

## Main declarations

- `Papers.arxiv_2311_11025.totalInfZ2_eq_four_mul_sum_fourierCoeff_sq`:
  Section 3 spectral formula $I(f) = 4 \sum_S |S|\,\widehat{f}(S)^2$ on the Boolean cube.
- `Papers.arxiv_2311_11025.totalInfZ2_eq_four_mul_sum_hammingWeight_fourierZ2_sq`:
  $\mathbb{F}_2^n$-indexed version weighted by Hamming weight $|\{i \mid r_i = 1\}|$.
- `Papers.arxiv_2311_11025.addEnergy_div_pow_eq_expect_four`,
  `Papers.arxiv_2311_11025.expect_four_eq_sum_fourierZ2_pow_four`,
  `Papers.arxiv_2311_11025.addEnergy_div_pow_eq_sum_fourierZ2_pow_four`:
  the three-way equality relating $E(A)/2^{3n}$, the $4$-fold expectation, and
  $\sum_r \widehat{f}(r)^4$.
- `Papers.arxiv_2311_11025.four_mul_density_mul_one_sub_le_totalInfZ2`:
  edge-isoperimetric / discrete Poincaré bound for subset indicators.
- `Papers.arxiv_2311_11025.card_pow_four_le_two_pow_mul_addEnergy`:
  Cauchy–Schwarz lower bound $|A|^4 \le 2^n E(A)$.

## Source correspondence

- `main.tex` (Section 3, Lemma 1, lines 202–222):
  `totalInfZ2_eq_four_mul_sum_fourierCoeff_sq`,
  `totalInfZ2_eq_four_mul_sum_hammingWeight_fourierZ2_sq`.
- `main.tex` (Section 3, Lemma 2 / , lines 233–264):
  `addEnergy_div_pow_eq_expect_four`, `expect_four_eq_sum_fourierZ2_pow_four`,
  `addEnergy_div_pow_eq_sum_fourierZ2_pow_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_11025

open Finset
open scoped BigOperators Combinatorics.Additive

/-! ### Section 3, Lemma 1: Spectral Formula for Total Influence -/

section SpectralInfluence

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private lemma zmod2_vec_add_self' {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i
  exact zmod2_add_self (x i)

private lemma boolVecEquivZMod2_flipCoord {n : ℕ} (i : Fin n)
    (x : CommunicationComplexity.Hypercube n) :
    BooleanFunction.boolVecEquivZMod2 n (BooleanFunction.flipCoord i x) =
      BooleanFunction.boolVecEquivZMod2 n x + Pi.single i 1 := by
  ext j
  simp only [BooleanFunction.boolVecEquivZMod2_apply, Pi.add_apply, Pi.single_apply]
  by_cases hj : j = i
  · subst hj
    simp only [BooleanFunction.flipCoord_same, ↓reduceIte]
    cases x j <;> rfl
  · simp [BooleanFunction.flipCoord_of_ne x hj, hj]

/-- Bridge identifying `coordInfZ2 f i` for $\{0, 1\}$-valued $f$ with
`4 * BooleanFunction.coordInf` on `CommunicationComplexity.Hypercube n`. -/
lemma coordInfZ2_eq_four_mul_coordInf {n : ℕ} {f : (Fin n → ZMod 2) → ℝ}
    (hf : IsZeroOneValued f) (i : Fin n) :
    coordInfZ2 f i =
      4 * BooleanFunction.coordInf i (f ∘ BooleanFunction.boolVecEquivZMod2 n) := by
  have h4 : ∀ a : ℝ,
      4 * ((1 / 4 : ℝ) * (a / (2 : ℝ) ^ n)) = ((2 : ℝ) ^ n)⁻¹ * a := fun a ↦ by
    ring
  rw [BooleanFunction.coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq,
    BooleanFunction.cubeExpect_def, Fintype.card_fin, coordInfZ2_def, expectFin2_def, h4]
  congr 1
  have hpi : (@Finset.univ (Fin n → Bool) BooleanFunction.instFintypeBoolCube) =
      (@Finset.univ (Fin n → Bool) Pi.instFintype) := by
    ext x
    simp [@Finset.mem_univ _ Pi.instFintype]
  rw [hpi]
  symm
  refine Fintype.sum_equiv (M := ℝ) (BooleanFunction.boolVecEquivZMod2 n) _ _ fun x ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, boolVecEquivZMod2_flipCoord]
  rcases hf (BooleanFunction.boolVecEquivZMod2 n x) with hx | hx <;>
    rcases hf (BooleanFunction.boolVecEquivZMod2 n x + Pi.single i 1) with hy | hy <;>
    simp [hx, hy]

/-- **Section 3, Lemma 1**: for every $\{0, 1\}$-valued Boolean function
$f : \mathbb{F}_2^n \to \{0, 1\}$,
$$I(f) = 4 \sum_{S \subseteq [n]} |S|\,\widehat{f}(S)^2.$$ -/
theorem totalInfZ2_eq_four_mul_sum_fourierCoeff_sq {n : ℕ} {f : (Fin n → ZMod 2) → ℝ}
    (hf : IsZeroOneValued f) :
    totalInfZ2 f =
      4 * ∑ S : Finset (Fin n),
        (S.card : ℝ) *
          CommunicationComplexity.fourierCoeff
            (f ∘ BooleanFunction.boolVecEquivZMod2 n) S ^ 2 := by
  have hsum : totalInfZ2 f =
      4 * BooleanFunction.totalInf (f ∘ BooleanFunction.boolVecEquivZMod2 n) := by
    rw [totalInfZ2_def, BooleanFunction.totalInf_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ coordInfZ2_eq_four_mul_coordInf hf i
  rw [hsum, BooleanFunction.totalInf_eq_sum_card_mul_fourierCoeff_sq]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [BooleanFunction.fourierCoeff_fin_eq]

/-- Equivalent $\mathbb{F}_2^n$-indexed spectral formula:
$I(f) = 4 \sum_{r \in \mathbb{F}_2^n} |\{i \mid r_i = 1\}|\,\widehat{f}(r)^2$. -/
theorem totalInfZ2_eq_four_mul_sum_hammingWeight_fourierZ2_sq {n : ℕ}
    {f : (Fin n → ZMod 2) → ℝ} (hf : IsZeroOneValued f) :
    totalInfZ2 f =
      4 * ∑ r : Fin n → ZMod 2,
        (#(Finset.univ.filter fun i : Fin n ↦ r i = 1) : ℝ) * fourierZ2 f r ^ 2 := by
  rw [totalInfZ2_eq_four_mul_sum_fourierCoeff_sq hf]
  congr 1
  let e : Finset (Fin n) ≃ (Fin n → ZMod 2) :=
    (BooleanFunction.boolSupportOrderIso (Fin n)).symm.toEquiv.trans
      (BooleanFunction.boolVecEquivZMod2 n)
  refine Fintype.sum_equiv e _ _ fun S ↦ ?_
  have hcard :
      #(Finset.univ.filter fun i : Fin n ↦ e S i = 1) = S.card := by
    congr 1
    ext i
    simp [e, BooleanFunction.boolVecEquivZMod2_apply,
      BooleanFunction.boolSupportOrderIso_symm_apply]
  rw [hcard, fourierCoeff_comp_equiv_eq_fourierZ2]
  rfl

end SpectralInfluence

/-! ### Section 3, Lemma 2: Fourth-Moment Identity for Additive Energy -/

section AdditiveEnergyFourthMoment

private lemma zmod2_four_eq_iff {n : ℕ} (x y z w : Fin n → ZMod 2) :
    w = x + y + z ↔ x + y = w + z := by
  constructor <;> intro h
  · rw [h]
    calc x + y = (x + y) + (z + z) := by rw [zmod2_vec_add_self', add_zero]
      _ = (x + y + z) + z := by abel
  · calc w = w + (z + z) := by rw [zmod2_vec_add_self', add_zero]
      _ = (w + z) + z := by abel
      _ = (x + y) + z := by rw [← h]

/-- First equality of : for $A \subseteq \mathbb{F}_2^n$ and $f = \mathbf{1}_A$,
$$\frac{1}{2^{3n}} E(A) =
  \mathbb{E}_x\bigl(\mathbb{E}_y\bigl(\mathbb{E}_z(f(x) f(y) f(z) f(x + y + z))\bigr)\bigr).$$ -/
theorem addEnergy_div_pow_eq_expect_four {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    (E[A] : ℝ) / (2 : ℝ) ^ (3 * n) =
      expectFin2 (fun x ↦ expectFin2 (fun y ↦ expectFin2 (fun z ↦
        boolInd A x * boolInd A y * boolInd A z * boolInd A (x + y + z)))) := by
  let f := boolInd A
  have hsum_eq : (E[A] : ℝ) = ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2, ∑ z : Fin n → ZMod 2,
      f x * f y * f z * f (x + y + z) := by
    have hcard : E[A] =
        #{t ∈ (Finset.univ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2))) |
          t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 + t.2.1 + t.2.2 ∈ A} := by
      rw [Finset.addEnergy]
      refine Finset.card_bij (fun q _ ↦ (q.1.1, q.2.1, q.2.2)) ?_ ?_ ?_
      · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        rcases hq with ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, hadd⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ha₂' : a₂ = a₁ + b₁ + b₂ := (zmod2_four_eq_iff a₁ b₁ b₂ a₂).mpr hadd
        exact ⟨ha₁, hb₁, hb₂, ha₂' ▸ ha₂⟩
      · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq₁ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ hq₂ heq
        simp only [Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        have ha₂_eq : a₂ = a₂' :=
          ((zmod2_four_eq_iff a₁ b₁ b₂ a₂).mpr hq₁.2).trans
            ((zmod2_four_eq_iff a₁ b₁ b₂ a₂').mpr hq₂.2).symm
        rw [ha₂_eq]
      · rintro ⟨x, y, z⟩ ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rcases ht with ⟨hx, hy, hz, hxyz⟩
        refine ⟨((x, x + y + z), (y, z)), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hx, hxyz⟩, ⟨hy, hz⟩⟩, ((zmod2_four_eq_iff x y z (x + y + z)).mp rfl)⟩
    rw [hcard]
    have hboole :
        (#{t ∈ (Finset.univ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2))) |
            t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 + t.2.1 + t.2.2 ∈ A} : ℝ) =
          ∑ t : (Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2),
            f t.1 * f t.2.1 * f t.2.2 * f (t.1 + t.2.1 + t.2.2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ⟨x, y, z⟩ _ ↦ ?_
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;>
        by_cases hxyz : x + y + z ∈ A <;> simp [f, hx, hy, hz, hxyz]
    rw [hboole, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Fintype.sum_prod_type _
  rw [hsum_eq]
  simp only [expectFin2_def, ← Finset.mul_sum, div_eq_inv_mul]
  have hpow : ((2 : ℝ) ^ (3 * n))⁻¹ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add, show n + n + n = 3 * n by ring]
  rw [hpow]
  ring

/-- Second equality of : for any $f : \mathbb{F}_2^n \to \mathbb{R}$,
$$\mathbb{E}_x\bigl(\mathbb{E}_y\bigl(\mathbb{E}_z(f(x) f(y) f(z) f(x + y + z))\bigr)\bigr) =
  \sum_{r \in \mathbb{F}_2^n} \widehat{f}(r)^4.$$ -/
theorem expect_four_eq_sum_fourierZ2_pow_four {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    expectFin2 (fun x ↦ expectFin2 (fun y ↦ expectFin2 (fun z ↦
      f x * f y * f z * f (x + y + z)))) =
      ∑ r : Fin n → ZMod 2, fourierZ2 f r ^ 4 := by
  have hclean :
      expectFin2 (fun x ↦ expectFin2 (fun y ↦ expectFin2 (fun z ↦
        f x * f y * f z * f (x + y + z)))) =
        innerFin2 f (convZ2 f (convZ2 f f)) := by
    rw [innerFin2_def]
    congr 1
    ext x
    have hinner : ∀ y : Fin n → ZMod 2,
        expectFin2 (fun z ↦ f x * f y * f z * f (x + y + z)) =
          f x * (f y * convZ2 f f (x + y)) := fun y ↦ by
      rw [convZ2_def, ← expectFin2_smul, ← expectFin2_smul]
      congr 1
      ext z
      ring
    simp_rw [hinner]
    rw [expectFin2_smul, ← convZ2_def f (convZ2 f f) x]
  rw [hclean, innerFin2_eq_sum_fourierZ2]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [fourierZ2_convZ2, fourierZ2_convZ2]
  ring

/-- Combined **Section 3, Lemma 2**:
$$\frac{1}{2^{3n}} E(A) = \sum_{r \in \mathbb{F}_2^n} \widehat{\mathbf{1}_A}(r)^4.$$ -/
theorem addEnergy_div_pow_eq_sum_fourierZ2_pow_four {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    (E[A] : ℝ) / (2 : ℝ) ^ (3 * n) =
      ∑ r : Fin n → ZMod 2, fourierZ2 (boolInd A) r ^ 4 :=
  (addEnergy_div_pow_eq_expect_four A).trans
    (expect_four_eq_sum_fourierZ2_pow_four (boolInd A))

end AdditiveEnergyFourthMoment

/-! ### Discrete Poincaré and Representation Cauchy–Schwarz Bridges -/

section AnalyticBridges

private lemma pBiasedMeasure_half_boolSupport {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    BooleanFunction.pBiasedMeasure (1 / 2 : ℝ)
      {S : Finset (Fin n) |
        BooleanFunction.boolVecEquivZMod2 n
          ((BooleanFunction.boolSupportOrderIso (Fin n)).symm S) ∈ A} =
      (#A : ℝ) / (2 : ℝ) ^ n := by
  classical
  rw [BooleanFunction.pBiasedMeasure_half, Fintype.card_fin]
  congr 1
  norm_cast
  let e : Finset (Fin n) ≃ (Fin n → ZMod 2) :=
    (BooleanFunction.boolSupportOrderIso (Fin n)).symm.toEquiv.trans
      (BooleanFunction.boolVecEquivZMod2 n)
  refine Finset.card_bij (fun S _ ↦ e S) (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun x hx ↦ ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change e (e.symm x) ∈ A
      rw [e.apply_symm_apply]
      exact hx⟩, e.apply_symm_apply x⟩)
  simpa [e] using (Finset.mem_filter.mp hS).2

private lemma boolVecEquivZMod2_boolSupport_insert {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    BooleanFunction.boolVecEquivZMod2 n
        ((BooleanFunction.boolSupportOrderIso (Fin n)).symm (insert i S)) =
      if i ∈ S then
        BooleanFunction.boolVecEquivZMod2 n ((BooleanFunction.boolSupportOrderIso (Fin n)).symm S)
      else
        BooleanFunction.boolVecEquivZMod2 n
          ((BooleanFunction.boolSupportOrderIso (Fin n)).symm S) + Pi.single i 1 := by
  by_cases hi : i ∈ S
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    ext j
    simp only [BooleanFunction.boolVecEquivZMod2_apply,
      BooleanFunction.boolSupportOrderIso_symm_apply, Pi.add_apply, Pi.single_apply,
      Finset.mem_insert]
    by_cases hji : j = i
    · subst hji
      simp [hi]
    · simp only [hji, false_or, ↓reduceIte, add_zero]
      rfl

private lemma boolVecEquivZMod2_boolSupport_erase {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    BooleanFunction.boolVecEquivZMod2 n
        ((BooleanFunction.boolSupportOrderIso (Fin n)).symm (S.erase i)) =
      if i ∈ S then
        BooleanFunction.boolVecEquivZMod2 n
          ((BooleanFunction.boolSupportOrderIso (Fin n)).symm S) + Pi.single i 1
      else
        BooleanFunction.boolVecEquivZMod2 n
          ((BooleanFunction.boolSupportOrderIso (Fin n)).symm S) := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    ext j
    simp only [BooleanFunction.boolVecEquivZMod2_apply,
      BooleanFunction.boolSupportOrderIso_symm_apply, Pi.add_apply, Pi.single_apply,
      Finset.mem_erase]
    by_cases hji : j = i
    · subst hji
      simp only [ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
        hi, decide_true]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      exact h11.symm
    · simp only [hji, ne_eq, not_false_eq_true, true_and, ↓reduceIte, add_zero]
      rfl
  · simp [hi]

/-- Bridge from `BooleanFunction.pBiasedMeasure_mul_one_sub_le_pBiasedTotalInf` (at $p = 1/2$)
to `totalInfZ2`: for every $A \subseteq \mathbb{F}_2^n$,
$$4 \frac{|A|}{2^n}\left(1 - \frac{|A|}{2^n}\right) \le I(\mathbf{1}_A).$$ -/
theorem four_mul_density_mul_one_sub_le_totalInfZ2 {n : ℕ}
    (A : Finset (Fin n → ZMod 2)) :
    4 * ((#A : ℝ) / (2 : ℝ) ^ n) * (1 - (#A : ℝ) / (2 : ℝ) ^ n) ≤
      totalInfZ2 (boolInd A) := by
  let e : Finset (Fin n) ≃ (Fin n → ZMod 2) :=
    (BooleanFunction.boolSupportOrderIso (Fin n)).symm.toEquiv.trans
      (BooleanFunction.boolVecEquivZMod2 n)
  let ℱ : Set (Finset (Fin n)) := {S : Finset (Fin n) | e S ∈ A}
  have hpoinc := BooleanFunction.pBiasedMeasure_mul_one_sub_le_pBiasedTotalInf (X := Fin n)
    (p := (1 / 2 : ℝ)) (by norm_num) ℱ
  have hmeas : BooleanFunction.pBiasedMeasure (1 / 2 : ℝ) ℱ = (#A : ℝ) / (2 : ℝ) ^ n := by
    simpa [ℱ, e] using pBiasedMeasure_half_boolSupport A
  rw [hmeas] at hpoinc
  have hinf_eq : BooleanFunction.pBiasedTotalInf (1 / 2 : ℝ) ℱ = totalInfZ2 (boolInd A) := by
    classical
    rw [BooleanFunction.pBiasedTotalInf_def, totalInfZ2_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ∀ S : Finset (Fin n),
        ((insert i S ∈ ℱ) ≠ (S.erase i ∈ ℱ)) ↔
          (boolInd A (e S) ≠ boolInd A (e S + Pi.single i 1)) := fun S ↦ by
      have h1 : e (insert i S) = if i ∈ S then e S else e S + Pi.single i 1 := by
        simpa [e] using boolVecEquivZMod2_boolSupport_insert i S
      have h2 : e (S.erase i) = if i ∈ S then e S + Pi.single i 1 else e S := by
        simpa [e] using boolVecEquivZMod2_boolSupport_erase i S
      have hmem_iff : ∀ u v : Fin n → ZMod 2,
          ((u ∈ A) ≠ (v ∈ A)) ↔ (boolInd A u ≠ boolInd A v) := fun u v ↦ by
        by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv]
      dsimp only [ℱ, Set.mem_ofPred_eq]
      rw [h1, h2]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        exact hmem_iff (e S) (e S + Pi.single i 1)
      · simp only [hi, ↓reduceIte, ne_comm]
        exact hmem_iff (e S) (e S + Pi.single i 1)
    rw [BooleanFunction.pBiasedCoordInf_def, BooleanFunction.pBiasedMeasure_half, Fintype.card_fin,
      coordInfZ2_def, expectFin2_def, div_eq_inv_mul]
    congr 1
    have hsum_boole :
        (∑ x : Fin n → ZMod 2, if boolInd A x ≠ boolInd A (x + Pi.single i 1) then (1 : ℝ) else 0) =
          (#(Finset.univ.filter fun x : Fin n → ZMod 2 ↦
            boolInd A x ≠ boolInd A (x + Pi.single i 1)) : ℝ) := by
      rw [Finset.sum_boole]
    rw [hsum_boole]
    norm_cast
    refine Finset.card_bij (fun S _ ↦ e S) (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun x hx ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      exact (hcoord S).mp hS
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply x⟩
      simp only [Set.mem_ofPred_eq]
      exact (hcoord (e.symm x)).mpr (by simpa using hx)
  rw [hinf_eq] at hpoinc
  linarith

/-- Representation Cauchy–Schwarz lower bound: for every $A \subseteq \mathbb{F}_2^n$,
$|A|^4 \le 2^n E(A)$. -/
theorem card_pow_four_le_two_pow_mul_addEnergy {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    (#A : ℝ) ^ 4 ≤ (2 : ℝ) ^ n * (E[A] : ℝ) := by
  have heq := Finset.addEnergy_eq_sum_sq A A
  let r : (Fin n → ZMod 2) → ℝ := fun s ↦ (#{xy ∈ A ×ˢ A | xy.1 + xy.2 = s} : ℝ)
  have hr_sum : ∑ s : Fin n → ZMod 2, r s = (#A : ℝ) ^ 2 := by
    have hnat : ∑ s : Fin n → ZMod 2, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = s} = #A ^ 2 := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp [Finset.card_product, sq]
    dsimp only [r]
    exact_mod_cast hnat
  have hr_sq : ∑ s : Fin n → ZMod 2, r s ^ 2 = (E[A] : ℝ) := by
    dsimp only [r]
    exact_mod_cast heq.symm
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n → ZMod 2))) (f := r)
  simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at hcs
  rw [hr_sum, hr_sq] at hcs
  calc (#A : ℝ) ^ 4 = ((#A : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (2 : ℝ) ^ n * (E[A] : ℝ) := hcs

end AnalyticBridges

end Papers.arxiv_2311_11025
