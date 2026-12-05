module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyang Xiao, Xiwang Cao, "New
   Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary Code Sets Based
   on Extended Boolean Functions", arXiv:2308.04676 (v1), https://arxiv.org/abs/2308.04676v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod

/-!
# Aperiodic Correlation, Golay Complementary Sets, MOCS, CCC, and ZCCS (`arXiv:2308.04676v1`)

On the cyclic ring $\mathbb{Z}/q\mathbb{Z}$ (`ZMod q`) with $q \ge 1$, a $q$-ary sequence of
length $L$ is represented as `Fin L → ZMod q` and mapped to complex unit-circle phases via the
primitive additive character $\xi^x = e^{2\pi i x / q}$ (`phaseChar`). Building on
`Mathlib.Analysis.Fourier.ZMod`, this module formalizes Section 2 of Hongyang Xiao and Xiwang Cao,
*"New Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary Code Sets Based
on Extended Boolean Functions"* (`arXiv:2308.04676v1`):

1. **Additive root-of-unity phase character**: `phaseChar`, homomorphicity `phaseChar_add`,
   conjugation `star_phaseChar`, unit modulus `norm_phaseChar`, kernel triviality
   `phaseChar_eq_one_iff`, and full character orthogonality `sum_phaseChar_mul_eq_zero` on `ZMod q`.
2. **Aperiodic cross-correlation and autocorrelation**: `aperiodicCrossCorr` and
   `aperiodicAutoCorr`, support vanishing for $|\tau| \ge L$, explicit `Finset.range` formulas for
   non-negative and negative time shifts, conjugate symmetry
   $R_{\mathbf{b}, \mathbf{a}}( -\tau) = \overline{R_{\mathbf{a}, \mathbf{b}}(\tau)}$, zero-lag
   energy $R_{\mathbf{a}}(0) = L$, the full-lag double-sum identity
   $\sum_{\tau = -(L-1)}^{L-1} R_{\mathbf{a}, \mathbf{b}}(\tau) =
   (\sum_i \xi^{a_i})\overline{(\sum_j \xi^{b_j})}$, and the intra-block and inter-block
   correlation decomposition under $K$-block concatenation of length-$Z$ sequences.
3. **Complementary sequence sets and code sets**: sequence-set correlation `setCrossCorr` and
   `setAutoCorr`, Golay complementary sets (`IsGolayComplementarySet`), mutually orthogonal
   complementary sets (`IsMOCS`), complete complementary codes (`IsCCC`), and $Z$-complementary
   code sets (`IsZCCS`), together with `_def`/`_iff` APIs, non-negative lag reduction criteria
   (`IsMOCS.of_pos`, `IsZCCS.of_nonneg`), and the equivalence between $(M, N, L, L)$-ZCCS and
   $(M, N, L)$-MOCS.

## Main declarations

* `Papers.arxiv_2308_04676.phaseChar`, `Papers.arxiv_2308_04676.phaseChar_add`,
  `Papers.arxiv_2308_04676.star_phaseChar`, `Papers.arxiv_2308_04676.norm_phaseChar`,
  `Papers.arxiv_2308_04676.phaseChar_eq_one_iff`,
  `Papers.arxiv_2308_04676.sum_phaseChar_mul_eq_zero`: primitive $q$-ary phase character.
* `Papers.arxiv_2308_04676.aperiodicCrossCorr`,
  `Papers.arxiv_2308_04676.aperiodicAutoCorr`,
  `Papers.arxiv_2308_04676.aperiodicCrossCorr_neg`,
  `Papers.arxiv_2308_04676.aperiodicAutoCorr_zero`,
  `Papers.arxiv_2308_04676.sum_aperiodicCrossCorr_Icc`,
  `Papers.arxiv_2308_04676.aperiodicCrossCorr_blockConcat`: aperiodic correlation functions and
  block-concatenation splitting.
* `Papers.arxiv_2308_04676.setCrossCorr`, `Papers.arxiv_2308_04676.setAutoCorr`,
  `Papers.arxiv_2308_04676.IsGolayComplementarySet`, `Papers.arxiv_2308_04676.IsMOCS`,
  `Papers.arxiv_2308_04676.IsCCC`, `Papers.arxiv_2308_04676.IsZCCS`: complementary
  sequence-set predicates and non-negative lag reduction criteria.

## Source correspondence

* `cc.tex` (`arXiv:2308.04676v1`, Section 2):
  - Section 2.1 (lines 99–109): `phaseChar` and phase-character identities.
  - Section 2.2 (lines 111–120): `aperiodicCrossCorr`, `aperiodicAutoCorr`, and correlation
    identities.
  - Definition 2.1 (lines 120–123): `IsGolayComplementarySet`.
  - Definition 2.2 (lines 126–130): `IsMOCS`.
  - Definition 2.3 (lines 132–142): `IsZCCS`, `IsCCC`, `isZCCS_self_iff_isMOCS`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2308_04676

/-! ### Additive Phase Character on `ZMod q` -/

section PhaseChar

/-- Standard primitive $q$-ary phase character $\xi^x = e^{2\pi i x / q}$ on `ZMod q`
(`q ≥ 1`), defined via `ZMod.stdAddChar`. -/
noncomputable def phaseChar (q : ℕ) [NeZero q] (x : ZMod q) : ℂ :=
  ZMod.stdAddChar x

/-- Bridge equation identifying `phaseChar` with `ZMod.stdAddChar`. -/
theorem phaseChar_eq_stdAddChar (q : ℕ) [NeZero q] (x : ZMod q) :
    phaseChar q x = ZMod.stdAddChar x := by
  unfold phaseChar
  rfl

/-- Definitional exponential formula for `phaseChar`. -/
theorem phaseChar_def (q : ℕ) [NeZero q] (x : ZMod q) :
    phaseChar q x = Complex.exp (2 * Real.pi * Complex.I * (x.val : ℝ) / q) := by
  rw [phaseChar_eq_stdAddChar, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  push_cast
  rfl

/-- Pointwise evaluation equation for `phaseChar`. -/
theorem phaseChar_apply (q : ℕ) [NeZero q] (x : ZMod q) :
    phaseChar q x = Complex.exp (2 * Real.pi * Complex.I * (x.val : ℝ) / q) :=
  phaseChar_def q x

/-- At `0 : ZMod q`, `phaseChar q 0 = 1`. -/
@[simp, grind =]
theorem phaseChar_zero (q : ℕ) [NeZero q] : phaseChar q 0 = 1 :=
  (ZMod.stdAddChar (N := q)).map_zero_eq_one

/-- Multiplicative homomorphism property `phaseChar q (x + y) = phaseChar q x * phaseChar q y`. -/
theorem phaseChar_add {q : ℕ} [NeZero q] (x y : ZMod q) :
    phaseChar q (x + y) = phaseChar q x * phaseChar q y :=
  (ZMod.stdAddChar (N := q)).map_add_eq_mul x y

/-- Every value `phaseChar q x` lies on the unit circle `‖phaseChar q x‖ = 1`. -/
@[simp]
theorem norm_phaseChar (q : ℕ) [NeZero q] (x : ZMod q) : ‖phaseChar q x‖ = 1 :=
  (ZMod.stdAddChar (N := q)).norm_apply x

/-- Pointwise unit-circle identity `phaseChar q x * star (phaseChar q x) = 1`. -/
theorem phaseChar_mul_star_self (q : ℕ) [NeZero q] (x : ZMod q) :
    phaseChar q x * star (phaseChar q x) = 1 := by
  change phaseChar q x * starRingEnd ℂ (phaseChar q x) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phaseChar, one_pow, Complex.ofReal_one]

/-- Complex conjugation inverts the additive argument: `star (phaseChar q x) = phaseChar q (-x)`. -/
@[simp]
theorem star_phaseChar {q : ℕ} [NeZero q] (x : ZMod q) :
    star (phaseChar q x) = phaseChar q (-x) := by
  have hne : phaseChar q x ≠ 0 := by
    intro h0
    have hn := norm_phaseChar q x
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  apply mul_left_cancel₀ hne
  rw [phaseChar_mul_star_self, ← phaseChar_add, add_neg_cancel, phaseChar_zero]

/-- Subtraction formula `phaseChar q (x - y) = phaseChar q x * star (phaseChar q y)`. -/
theorem phaseChar_sub {q : ℕ} [NeZero q] (x y : ZMod q) :
    phaseChar q (x - y) = phaseChar q x * star (phaseChar q y) := by
  rw [sub_eq_add_neg, phaseChar_add, star_phaseChar]

/-- Kernel triviality: `phaseChar q x = 1` if and only if `x = 0`. -/
@[simp]
theorem phaseChar_eq_one_iff {q : ℕ} [NeZero q] (x : ZMod q) :
    phaseChar q x = 1 ↔ x = 0 := by
  rw [phaseChar_eq_stdAddChar]
  constructor
  · intro h
    apply ZMod.injective_stdAddChar
    rwa [(ZMod.stdAddChar (N := q)).map_zero_eq_one]
  · rintro rfl
    exact (ZMod.stdAddChar (N := q)).map_zero_eq_one

/-- Full-period character orthogonality: `∑ t : ZMod q, phaseChar q (a * t) = 0` for `a ≠ 0`. -/
theorem sum_phaseChar_mul_eq_zero {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    ∑ t : ZMod q, phaseChar q (a * t) = 0 := by
  have hprim : (ZMod.stdAddChar (N := q)).mulShift a ≠ 1 :=
    ZMod.isPrimitive_stdAddChar q ha
  have hsum : ∑ t : ZMod q, (ZMod.stdAddChar (N := q)).mulShift a t = 0 :=
    AddChar.sum_eq_zero_of_ne_one hprim
  simpa only [phaseChar_eq_stdAddChar, AddChar.mulShift_apply, mul_comm a] using hsum

/-- Full-period character orthogonality with a unit multiplier `c : ZMod q`. -/
theorem sum_phaseChar_unit_mul_eq_zero {q : ℕ} [NeZero q] {c a : ZMod q}
    (hc : IsUnit c) (ha : a ≠ 0) :
    ∑ t : ZMod q, phaseChar q (c * a * t) = 0 :=
  sum_phaseChar_mul_eq_zero (hc.mul_right_eq_zero.not.mpr ha)

/-- Sum of `phaseChar q t` over all `t : ZMod q` vanishes whenever `2 ≤ q`. -/
theorem sum_phaseChar_eq_zero {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    ∑ t : ZMod q, phaseChar q t = 0 := by
  have h1 : (1 : ZMod q) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega : 1 < q), ZMod.val_zero] at hv
    exact one_ne_zero hv
  simpa using sum_phaseChar_mul_eq_zero h1

/-- For `q = 2`, `phaseChar 2 1 = -1`. -/
@[simp]
theorem phaseChar_two_one : phaseChar 2 1 = -1 := by
  rw [phaseChar_def]
  have hv : (1 : ZMod 2).val = 1 := by decide
  have h : (2 * Real.pi * Complex.I * ((1 : ZMod 2).val : ℝ) / ((2 : ℕ) : ℂ)) =
      Real.pi * Complex.I := by
    rw [hv]
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

/-- For `q = 4`, `phaseChar 4 1 = Complex.I`. -/
@[simp]
theorem phaseChar_four_one : phaseChar 4 1 = Complex.I := by
  rw [phaseChar_def]
  have hv : (1 : ZMod 4).val = 1 := by decide
  have h : (2 * Real.pi * Complex.I * ((1 : ZMod 4).val : ℝ) / ((4 : ℕ) : ℂ)) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    rw [hv]
    push_cast
    ring
  rw [h, Complex.exp_pi_div_two_mul_I]

/-- For `q = 6`, `phaseChar 6 3 = -1`. -/
@[simp]
theorem phaseChar_six_three : phaseChar 6 3 = -1 := by
  rw [phaseChar_def]
  have hv : (3 : ZMod 6).val = 3 := by
    rw [← Nat.cast_ofNat]
    exact ZMod.val_natCast_of_lt (by decide : 3 < 6)
  have h : (2 * Real.pi * Complex.I * ((3 : ZMod 6).val : ℝ) / ((6 : ℕ) : ℂ)) =
      Real.pi * Complex.I := by
    rw [hv]
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

end PhaseChar

/-! ### Aperiodic Cross-Correlation and Autocorrelation -/

section AperiodicCorrelation

/-- Aperiodic cross-correlation $R_{\mathbf{a}, \mathbf{b}}(\tau)$ of two length-$L$ sequences
`a b : Fin L → ZMod q` (`q ≥ 1`) at integer time shift `τ : ℤ`. -/
noncomputable def aperiodicCrossCorr (q L : ℕ) [NeZero q] (a b : Fin L → ZMod q) (τ : ℤ) : ℂ :=
  ∑ p ∈ (Finset.univ : Finset (Fin L × Fin L)).filter (fun p ↦ (p.2 : ℤ) - (p.1 : ℤ) = τ),
    phaseChar q (a p.1 - b p.2)

/-- Aperiodic autocorrelation $R_{\mathbf{a}}(\tau) = R_{\mathbf{a}, \mathbf{a}}(\tau)$ of a
length-$L$ sequence `a : Fin L → ZMod q` (`q ≥ 1`) at integer time shift `τ : ℤ`. -/
noncomputable def aperiodicAutoCorr (q L : ℕ) [NeZero q] (a : Fin L → ZMod q) (τ : ℤ) : ℂ :=
  aperiodicCrossCorr q L a a τ

/-- Definitional unfolding equation for `aperiodicCrossCorr`. -/
theorem aperiodicCrossCorr_def (q L : ℕ) [NeZero q] (a b : Fin L → ZMod q) (τ : ℤ) :
    aperiodicCrossCorr q L a b τ =
      ∑ p ∈ (Finset.univ : Finset (Fin L × Fin L)).filter
        (fun p ↦ (p.2 : ℤ) - (p.1 : ℤ) = τ), phaseChar q (a p.1 - b p.2) := by
  unfold aperiodicCrossCorr
  rfl

/-- Definitional unfolding equation for `aperiodicAutoCorr`. -/
theorem aperiodicAutoCorr_def (q L : ℕ) [NeZero q] (a : Fin L → ZMod q) (τ : ℤ) :
    aperiodicAutoCorr q L a τ = aperiodicCrossCorr q L a a τ := by
  unfold aperiodicAutoCorr
  rfl

/-- Aperiodic cross-correlation vanishes whenever `|τ| ≥ L`. -/
theorem aperiodicCrossCorr_eq_zero_of_abs_ge {q L : ℕ} [NeZero q] (a b : Fin L → ZMod q)
    {τ : ℤ} (hτ : (L : ℤ) ≤ |τ|) :
    aperiodicCrossCorr q L a b τ = 0 := by
  rw [aperiodicCrossCorr_def]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_filter] at hp
  have hi1 : (0 : ℤ) ≤ p.1.val := Int.natCast_nonneg _
  have hi2 : (p.1.val : ℤ) < L := Int.ofNat_lt.mpr p.1.isLt
  have hj1 : (0 : ℤ) ≤ p.2.val := Int.natCast_nonneg _
  have hj2 : (p.2.val : ℤ) < L := Int.ofNat_lt.mpr p.2.isLt
  have habs : |(p.2 : ℤ) - (p.1 : ℤ)| < L := abs_sub_lt_of_nonneg_of_lt hj1 hj2 hi1 hi2
  rw [← hp.2] at hτ
  omega

/-- Conjugate symmetry `aperiodicCrossCorr q L b a (-τ) = star (aperiodicCrossCorr q L a b τ)`. -/
theorem aperiodicCrossCorr_neg {q L : ℕ} [NeZero q] (a b : Fin L → ZMod q) (τ : ℤ) :
    aperiodicCrossCorr q L b a (-τ) = star (aperiodicCrossCorr q L a b τ) := by
  rw [aperiodicCrossCorr_def, aperiodicCrossCorr_def, star_sum]
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    dsimp
    exact ⟨Finset.mem_univ _, by omega⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
  · intro p _
    change phaseChar q (b p.1 - a p.2) = star (phaseChar q (a p.2 - b p.1))
    rw [star_phaseChar, neg_sub]

/-- Conjugate reflection symmetry
`aperiodicAutoCorr q L a (-τ) = star (aperiodicAutoCorr q L a τ)`. -/
theorem aperiodicAutoCorr_neg {q L : ℕ} [NeZero q] (a : Fin L → ZMod q) (τ : ℤ) :
    aperiodicAutoCorr q L a (-τ) = star (aperiodicAutoCorr q L a τ) :=
  aperiodicCrossCorr_neg a a τ

/-- Zero-lag cross-correlation formula
`aperiodicCrossCorr q L a b 0 = ∑ i, phaseChar q (a i - b i)`. -/
@[simp]
theorem aperiodicCrossCorr_zero {q L : ℕ} [NeZero q] (a b : Fin L → ZMod q) :
    aperiodicCrossCorr q L a b 0 = ∑ i : Fin L, phaseChar q (a i - b i) := by
  rw [aperiodicCrossCorr_def]
  refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_filter] at hp₁ hp₂
    have heq1 : p₁.1 = p₁.2 := Fin.ext (by omega)
    have heq2 : p₂.1 = p₂.2 := Fin.ext (by omega)
    exact Prod.ext h (heq1.symm.trans (h.trans heq2))
  · intro i _
    exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_self _⟩, rfl⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    have heq : p.1 = p.2 := Fin.ext (by omega)
    rw [heq]

/-- Zero-lag autocorrelation equals sequence length: `aperiodicAutoCorr q L a 0 = L`. -/
@[simp]
theorem aperiodicAutoCorr_zero {q L : ℕ} [NeZero q] (a : Fin L → ZMod q) :
    aperiodicAutoCorr q L a 0 = L := by
  rw [aperiodicAutoCorr_def, aperiodicCrossCorr_zero]
  simp

/-- Explicit `Finset.range` expression for `aperiodicCrossCorr q L a b τ` when `0 ≤ τ`. -/
theorem aperiodicCrossCorr_of_nonneg {q L : ℕ} [NeZero q] (a b : Fin L → ZMod q)
    {τ : ℤ} (h0 : 0 ≤ τ) :
    aperiodicCrossCorr q L a b τ =
      ∑ i ∈ Finset.range (L - τ.toNat),
        if h : i + τ.toNat < L then
          phaseChar q (a ⟨i, by omega⟩ - b ⟨i + τ.toNat, h⟩)
        else 0 := by
  rw [aperiodicCrossCorr_def]
  refine Finset.sum_bij (fun p _ ↦ p.1.val) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_range]
    have hlt := p.2.isLt
    omega
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨(⟨i, by omega⟩, ⟨i + τ.toNat, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hj : p.2.val = p.1.val + τ.toNat := by omega
    have hlt : p.1.val + τ.toNat < L := hj ▸ p.2.isLt
    rw [dite_eq_left hlt]
    have hp1 : (⟨p.1.val, by omega⟩ : Fin L) = p.1 := Fin.ext rfl
    have hp2 : (⟨p.1.val + τ.toNat, hlt⟩ : Fin L) = p.2 := Fin.ext hj.symm
    rw [hp1, hp2]

/-- Explicit `Finset.range` expression for `aperiodicCrossCorr q L a b τ` when `τ < 0`. -/
theorem aperiodicCrossCorr_of_neg {q L : ℕ} [NeZero q] (a b : Fin L → ZMod q)
    {τ : ℤ} (h0 : τ < 0) :
    aperiodicCrossCorr q L a b τ =
      ∑ i ∈ Finset.range (L - (-τ).toNat),
        if h : i + (-τ).toNat < L then
          phaseChar q (a ⟨i + (-τ).toNat, h⟩ - b ⟨i, by omega⟩)
        else 0 := by
  rw [aperiodicCrossCorr_def]
  refine Finset.sum_bij (fun p _ ↦ p.2.val) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_range]
    have hlt := p.1.isLt
    omega
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext h)
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨(⟨i + (-τ).toNat, by omega⟩, ⟨i, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hi : p.1.val = p.2.val + (-τ).toNat := by omega
    have hlt : p.2.val + (-τ).toNat < L := hi ▸ p.1.isLt
    rw [dite_eq_left hlt]
    have hp1 : (⟨p.2.val + (-τ).toNat, hlt⟩ : Fin L) = p.1 := Fin.ext hi.symm
    have hp2 : (⟨p.2.val, by omega⟩ : Fin L) = p.2 := Fin.ext rfl
    rw [hp1, hp2]

/-- Full-lag double-sum identity over `Finset.Icc (-L) L`:
`∑ τ ∈ Finset.Icc (-L) L, aperiodicCrossCorr q L a b τ` equals
`(∑ i, phaseChar q (a i)) * star (∑ j, phaseChar q (b j))`. -/
theorem sum_aperiodicCrossCorr_Icc {q L : ℕ} [NeZero q] (a b : Fin L → ZMod q) :
    ∑ τ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), aperiodicCrossCorr q L a b τ =
      (∑ i : Fin L, phaseChar q (a i)) * star (∑ j : Fin L, phaseChar q (b j)) := by
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin L × Fin L)),
      ((p.2 : ℤ) - (p.1 : ℤ)) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
    intro p _
    rw [Finset.mem_Icc]
    have hi := p.1.isLt
    have hj := p.2.isLt
    omega
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun p : Fin L × Fin L ↦ phaseChar q (a p.1 - b p.2))
  have hcorr : ∑ τ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), aperiodicCrossCorr q L a b τ =
      ∑ p : Fin L × Fin L, phaseChar q (a p.1 - b p.2) := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rfl
  rw [hcorr, Fintype.sum_prod_type, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact phaseChar_sub (a i) (b j)

/-- Full-lag double-sum identity over `Finset.Icc (-(L - 1)) (L - 1)` for `1 ≤ L`. -/
theorem sum_aperiodicCrossCorr_Ioo {q L : ℕ} [NeZero q] (a b : Fin L → ZMod q) (hL : 1 ≤ L) :
    ∑ τ ∈ Finset.Icc (-(L - 1 : ℤ)) (L - 1 : ℤ), aperiodicCrossCorr q L a b τ =
      (∑ i : Fin L, phaseChar q (a i)) * star (∑ j : Fin L, phaseChar q (b j)) := by
  have hsub : Finset.Icc (-(L - 1 : ℤ)) (L - 1 : ℤ) ⊆ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
    intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega
  have heq : ∑ τ ∈ Finset.Icc (-(L - 1 : ℤ)) (L - 1 : ℤ), aperiodicCrossCorr q L a b τ =
      ∑ τ ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), aperiodicCrossCorr q L a b τ := by
    refine Finset.sum_subset hsub fun τ hτ1 hτ2 ↦ ?_
    rw [Finset.mem_Icc] at hτ1 hτ2
    have hge : (L : ℤ) ≤ |τ| := by
      rcases le_total 0 τ with hnonneg | hnonpos
      · rw [abs_of_nonneg hnonneg]
        omega
      · rw [abs_of_nonpos hnonpos]
        omega
    exact aperiodicCrossCorr_eq_zero_of_abs_ge a b hge
  rw [heq, sum_aperiodicCrossCorr_Icc]

/-- Block-concatenation correlation decomposition for $K$ blocks of length $Z$ shifted by
phase offsets `u, w : Fin K → ZMod q` at lag `0 < τ < Z`. -/
theorem aperiodicCrossCorr_blockConcat {q K Z : ℕ} [NeZero q] (hZ : 1 ≤ Z)
    (a b : Fin (K * Z) → ZMod q) (g h : Fin Z → ZMod q) (u w : Fin K → ZMod q)
    (ha : ∀ (e : Fin K) (r : Fin Z), a ⟨e.val * Z + r.val, by
      have he := e.isLt
      have hr := r.isLt
      nlinarith⟩ = g r + u e)
    (hb : ∀ (e : Fin K) (r : Fin Z), b ⟨e.val * Z + r.val, by
      have he := e.isLt
      have hr := r.isLt
      nlinarith⟩ = h r + w e)
    {τ : ℤ} (hτ0 : 0 < τ) (hτZ : τ < Z) :
    aperiodicCrossCorr q (K * Z) a b τ =
      (∑ e : Fin K, phaseChar q (u e - w e)) * aperiodicCrossCorr q Z g h τ +
      (∑ e ∈ Finset.range (K - 1),
        if he : e + 1 < K then
          phaseChar q (u ⟨e, by omega⟩ - w ⟨e + 1, he⟩)
        else 0) * star (aperiodicCrossCorr q Z h g (Z - τ)) := by
  have hZpos : 0 < Z := by omega
  have hdiv_mod : ∀ n : ℕ, n = (n / Z) * Z + n % Z := fun n ↦
    (Nat.div_add_mod n Z).symm.trans (by ring)
  have hdiv_add : ∀ e r : ℕ, r < Z → (e * Z + r) / Z = e := by
    intro e r hr
    rw [add_comm, Nat.add_mul_div_right _ _ hZpos, Nat.div_eq_of_lt hr, zero_add]
  have hmod_add : ∀ e r : ℕ, r < Z → (e * Z + r) % Z = r := by
    intro e r hr
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [aperiodicCrossCorr_def]
  let S := (Finset.univ : Finset (Fin (K * Z) × Fin (K * Z))).filter
    (fun p ↦ (p.2 : ℤ) - (p.1 : ℤ) = τ)
  let S₁ := S.filter (fun p ↦ p.1.val / Z = p.2.val / Z)
  let S₂ := S.filter (fun p ↦ p.1.val / Z ≠ p.2.val / Z)
  have hsplit : ∑ p ∈ S, phaseChar q (a p.1 - b p.2) =
      (∑ p ∈ S₁, phaseChar q (a p.1 - b p.2)) +
      (∑ p ∈ S₂, phaseChar q (a p.1 - b p.2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1.val / Z = p.2.val / Z)]
  rw [hsplit]
  congr 1
  · rw [aperiodicCrossCorr_def]
    let R₁ := (Finset.univ : Finset (Fin Z × Fin Z)).filter
      (fun r ↦ (r.2 : ℤ) - (r.1 : ℤ) = τ)
    have hprod : ∑ x ∈ (Finset.univ : Finset (Fin K)) ×ˢ R₁,
        phaseChar q (u x.1 - w x.1) * phaseChar q (g x.2.1 - h x.2.2) =
        (∑ e : Fin K, phaseChar q (u e - w e)) *
          ∑ r ∈ R₁, phaseChar q (g r.1 - h r.2) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only
      rw [← Finset.mul_sum]
    rw [← hprod]
    have hlt_ZK : ∀ p : Fin (K * Z) × Fin (K * Z), p.1.val < Z * K :=
      fun p ↦ Nat.lt_of_lt_of_eq p.1.isLt (mul_comm K Z)
    refine Finset.sum_bij
      (fun p _ ↦ (⟨p.1.val / Z, Nat.div_lt_of_lt_mul (hlt_ZK p)⟩,
        (⟨p.1.val % Z, Nat.mod_lt _ hZpos⟩, ⟨p.2.val % Z, Nat.mod_lt _ hZpos⟩)))
      ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      rcases hp with ⟨⟨_, hdiff⟩, hdiv⟩
      rw [Finset.mem_product, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      change ((⟨p.2.val % Z, Nat.mod_lt _ hZpos⟩ : Fin Z) : ℤ) -
        ((⟨p.1.val % Z, Nat.mod_lt _ hZpos⟩ : Fin Z) : ℤ) = τ
      have hm1 : ((⟨p.1.val % Z, Nat.mod_lt _ hZpos⟩ : Fin Z) : ℤ) = (p.1.val % Z : ℕ) := rfl
      have hm2 : ((⟨p.2.val % Z, Nat.mod_lt _ hZpos⟩ : Fin Z) : ℤ) = (p.2.val % Z : ℕ) := rfl
      have h1z : (p.1.val : ℤ) = (p.1.val / Z : ℕ) * Z + (p.1.val % Z : ℕ) := by
        exact_mod_cast hdiv_mod p.1.val
      have h2z : (p.2.val : ℤ) = (p.1.val / Z : ℕ) * Z + (p.2.val % Z : ℕ) := by
        have h2 := hdiv_mod p.2.val
        rw [← hdiv] at h2
        exact_mod_cast h2
      have hp1v : (p.1 : ℤ) = p.1.val := rfl
      have hp2v : (p.2 : ℤ) = p.2.val := rfl
      linarith
    · intro p₁ hp₁ p₂ hp₂ h
      have hdiv₁ : p₁.1.val / Z = p₂.1.val / Z := congrArg (fun x ↦ x.1.val) h
      have hm₁ : p₁.1.val % Z = p₂.1.val % Z := congrArg (fun x ↦ x.2.1.val) h
      have hm₂ : p₁.2.val % Z = p₂.2.val % Z := congrArg (fun x ↦ x.2.2.val) h
      rw [Finset.mem_filter] at hp₁ hp₂
      have hd₁ : p₁.1.val / Z = p₁.2.val / Z := hp₁.2
      have hd₂ : p₂.1.val / Z = p₂.2.val / Z := hp₂.2
      have h1 : p₁.1.val = p₂.1.val := by
        rw [← Nat.div_add_mod p₁.1.val Z, ← Nat.div_add_mod p₂.1.val Z, hdiv₁, hm₁]
      have h2 : p₁.2.val = p₂.2.val := by
        rw [← Nat.div_add_mod p₁.2.val Z, ← Nat.div_add_mod p₂.2.val Z, ← hd₁, ← hd₂, hdiv₁, hm₂]
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro ⟨e, ⟨r₁, r₂⟩⟩ hx
      rw [Finset.mem_product, Finset.mem_filter] at hx
      rcases hx with ⟨_, ⟨_, hr⟩⟩
      dsimp at hr
      let i : Fin (K * Z) := ⟨e.val * Z + r₁.val, by
        have he := e.isLt; have hr1 := r₁.isLt; nlinarith⟩
      let j : Fin (K * Z) := ⟨e.val * Z + r₂.val, by
        have he := e.isLt; have hr2 := r₂.isLt; nlinarith⟩
      refine ⟨(i, j), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_filter]
        have hi_div : i.val / Z = e.val := hdiv_add e.val r₁.val r₁.isLt
        have hj_div : j.val / Z = e.val := hdiv_add e.val r₂.val r₂.isLt
        have hi_val : (i : ℤ) = (e.val : ℤ) * Z + r₁.val := by
          change ((e.val * Z + r₁.val : ℕ) : ℤ) = _
          push_cast; ring
        have hj_val : (j : ℤ) = (e.val : ℤ) * Z + r₂.val := by
          change ((e.val * Z + r₂.val : ℕ) : ℤ) = _
          push_cast; ring
        exact ⟨⟨Finset.mem_univ _, by dsimp; omega⟩, hi_div.trans hj_div.symm⟩
      · exact Prod.ext
          (Fin.ext (hdiv_add e.val r₁.val r₁.isLt))
          (Prod.ext (Fin.ext (hmod_add e.val r₁.val r₁.isLt))
            (Fin.ext (hmod_add e.val r₂.val r₂.isLt)))
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      rcases hp with ⟨⟨_, _⟩, hdiv⟩
      let e : Fin K := ⟨p.1.val / Z, Nat.div_lt_of_lt_mul (hlt_ZK p)⟩
      let r₁ : Fin Z := ⟨p.1.val % Z, Nat.mod_lt _ hZpos⟩
      let r₂ : Fin Z := ⟨p.2.val % Z, Nat.mod_lt _ hZpos⟩
      have hp1 : p.1 = ⟨e.val * Z + r₁.val, by
          have he := e.isLt; have hr1 := r₁.isLt; nlinarith⟩ := by
        apply Fin.ext
        exact hdiv_mod p.1.val
      have hp2 : p.2 = ⟨e.val * Z + r₂.val, by
          have he := e.isLt; have hr2 := r₂.isLt; nlinarith⟩ := by
        apply Fin.ext
        dsimp [e, r₂]
        rw [hdiv]
        exact hdiv_mod p.2.val
      have ha1 : a p.1 = g r₁ + u e := (congrArg a hp1).trans (ha e r₁)
      have hb2 : b p.2 = h r₂ + w e := (congrArg b hp2).trans (hb e r₂)
      dsimp
      rw [ha1, hb2, ← phaseChar_add]
      congr 1
      ring
  · rw [aperiodicCrossCorr_def, star_sum]
    let R := (Finset.univ : Finset (Fin Z × Fin Z)).filter
      (fun r ↦ (r.2 : ℤ) - (r.1 : ℤ) = (Z : ℤ) - τ)
    have hprod : ∑ x ∈ Finset.range (K - 1) ×ˢ R,
        (if he : x.1 + 1 < K then
          phaseChar q (u ⟨x.1, by omega⟩ - w ⟨x.1 + 1, he⟩)
        else 0) * star (phaseChar q (h x.2.1 - g x.2.2)) =
        (∑ e ∈ Finset.range (K - 1),
          if he : e + 1 < K then
            phaseChar q (u ⟨e, by omega⟩ - w ⟨e + 1, he⟩)
          else 0) * ∑ r ∈ R, star (phaseChar q (h r.1 - g r.2)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      change (∑ y ∈ R, (if he : e + 1 < K then
          phaseChar q (u ⟨e, by omega⟩ - w ⟨e + 1, he⟩)
        else 0) * star (phaseChar q (h y.1 - g y.2))) = _
      rw [← Finset.mul_sum]
    rw [← hprod]
    have hstep_aux : ∀ p ∈ S₂, p.2.val / Z = p.1.val / Z + 1 ∧ p.1.val / Z + 1 < K := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      rcases hp with ⟨⟨_, hdiff⟩, hdiv⟩
      have hp2_eq : p.2.val = p.1.val + τ.toNat := by omega
      have h1 : p.1.val = (p.1.val / Z) * Z + p.1.val % Z := hdiv_mod p.1.val
      have hm1 : p.1.val % Z < Z := Nat.mod_lt _ hZpos
      have hge : Z ≤ p.1.val % Z + τ.toNat := by
        by_contra hlt
        have hlt' : p.1.val % Z + τ.toNat < Z := by omega
        have hp2_form : p.2.val = (p.1.val / Z) * Z + (p.1.val % Z + τ.toNat) := by omega
        have hdiv_eq : p.2.val / Z = p.1.val / Z := by rw [hp2_form, hdiv_add _ _ hlt']
        exact hdiv hdiv_eq.symm
      have hrem_lt : p.1.val % Z + τ.toNat - Z < Z := by omega
      have hp2_form : p.2.val = (p.1.val / Z + 1) * Z + (p.1.val % Z + τ.toNat - Z) := by
        rw [add_mul, one_mul]
        omega
      have hstep : p.2.val / Z = p.1.val / Z + 1 := by
        rw [hp2_form, hdiv_add _ _ hrem_lt]
      have heK : p.1.val / Z + 1 < K := by
        have hmul_lt : (p.1.val / Z + 1) * Z < K * Z := by
          have hp2_lt := p.2.isLt
          omega
        exact Nat.lt_of_mul_lt_mul_right hmul_lt
      exact ⟨hstep, heK⟩
    refine Finset.sum_bij
      (fun p _ ↦ (p.1.val / Z,
        (⟨p.2.val % Z, Nat.mod_lt _ hZpos⟩, ⟨p.1.val % Z, Nat.mod_lt _ hZpos⟩)))
      ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hstep, heK⟩ := hstep_aux p hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      rcases hp with ⟨⟨_, hdiff⟩, _⟩
      have h1 := hdiv_mod p.1.val
      have h2 := hdiv_mod p.2.val
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter]
      refine ⟨by omega, Finset.mem_univ _, ?_⟩
      dsimp only
      push_cast
      have h1z : (p.1.val : ℤ) = (p.1.val / Z : ℤ) * Z + (p.1.val % Z : ℤ) := by
        exact_mod_cast h1
      have h2z : (p.2.val : ℤ) = (p.1.val / Z + 1 : ℤ) * Z + (p.2.val % Z : ℤ) := by
        have h2' : p.2.val = (p.1.val / Z + 1) * Z + p.2.val % Z := by
          rw [← hstep]
          exact h2
        exact_mod_cast h2'
      linarith
    · intro p₁ hp₁ p₂ hp₂ h
      have h1_eq : p₁.1.val / Z = p₂.1.val / Z := congrArg Prod.fst h
      have hm2_eq : p₁.2.val % Z = p₂.2.val % Z := congrArg (fun x ↦ x.2.1.val) h
      have hm1_eq : p₁.1.val % Z = p₂.1.val % Z := congrArg (fun x ↦ x.2.2.val) h
      rw [Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
      rcases hp₁ with ⟨⟨_, hd₁⟩, _⟩
      rcases hp₂ with ⟨⟨_, hd₂⟩, _⟩
      have h1 : p₁.1.val = p₂.1.val := by
        rw [← Nat.div_add_mod p₁.1.val Z, ← Nat.div_add_mod p₂.1.val Z, h1_eq, hm1_eq]
      have h2 : p₁.2.val = p₂.2.val := by
        have h1z : (p₁.1.val : ℤ) = (p₂.1.val : ℤ) := by exact_mod_cast h1
        have hp1_1 : (p₁.1 : ℤ) = p₁.1.val := rfl
        have hp1_2 : (p₁.2 : ℤ) = p₁.2.val := rfl
        have hp2_1 : (p₂.1 : ℤ) = p₂.1.val := rfl
        have hp2_2 : (p₂.2 : ℤ) = p₂.2.val := rfl
        have h2z : (p₁.2.val : ℤ) = (p₂.2.val : ℤ) := by linarith
        exact_mod_cast h2z
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro ⟨e, ⟨r₂, r₁⟩⟩ hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hx
      rcases hx with ⟨he_range, ⟨_, hr⟩⟩
      dsimp at hr
      have heK : e + 1 < K := by omega
      let i : Fin (K * Z) := ⟨e * Z + r₁.val, by
        have hr1 := r₁.isLt; nlinarith⟩
      let j : Fin (K * Z) := ⟨(e + 1) * Z + r₂.val, by
        have hr2 := r₂.isLt; nlinarith⟩
      refine ⟨(i, j), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_filter]
        have hi_div : i.val / Z = e := hdiv_add e r₁.val r₁.isLt
        have hj_div : j.val / Z = e + 1 := hdiv_add (e + 1) r₂.val r₂.isLt
        have hi_val : (i : ℤ) = (e : ℤ) * Z + r₁.val := by
          change ((e * Z + r₁.val : ℕ) : ℤ) = _
          push_cast; ring
        have hj_val : (j : ℤ) = ((e : ℤ) + 1) * Z + r₂.val := by
          change (((e + 1) * Z + r₂.val : ℕ) : ℤ) = _
          push_cast; ring
        dsimp
        refine ⟨⟨Finset.mem_univ _, by linarith⟩, by omega⟩
      · exact Prod.ext (hdiv_add e r₁.val r₁.isLt)
          (Prod.ext (Fin.ext (hmod_add (e + 1) r₂.val r₂.isLt))
            (Fin.ext (hmod_add e r₁.val r₁.isLt)))
    · intro p hp
      obtain ⟨hstep, heK⟩ := hstep_aux p hp
      dsimp only
      rw [dite_eq_left heK]
      let e₁ : Fin K := ⟨p.1.val / Z, by omega⟩
      let e₂ : Fin K := ⟨p.1.val / Z + 1, heK⟩
      let r₁ : Fin Z := ⟨p.1.val % Z, Nat.mod_lt _ hZpos⟩
      let r₂ : Fin Z := ⟨p.2.val % Z, Nat.mod_lt _ hZpos⟩
      have hp1 : p.1 = ⟨e₁.val * Z + r₁.val, by
          have he := e₁.isLt; have hr1 := r₁.isLt; nlinarith⟩ := by
        apply Fin.ext
        exact hdiv_mod p.1.val
      have hp2 : p.2 = ⟨e₂.val * Z + r₂.val, by
          have he := e₂.isLt; have hr2 := r₂.isLt; nlinarith⟩ := by
        apply Fin.ext
        dsimp [e₂, r₂]
        rw [← hstep]
        exact hdiv_mod p.2.val
      have ha1 : a p.1 = g r₁ + u e₁ := (congrArg a hp1).trans (ha e₁ r₁)
      have hb2 : b p.2 = h r₂ + w e₂ := (congrArg b hp2).trans (hb e₂ r₂)
      change phaseChar q (a p.1 - b p.2) =
        phaseChar q (u e₁ - w e₂) * star (phaseChar q (h r₂ - g r₁))
      rw [ha1, hb2, star_phaseChar, ← phaseChar_add]
      congr 1
      ring

end AperiodicCorrelation

/-! ### Complementary Sequence Sets and Code Sets -/

section ComplementarySets

/-- Sequence-set cross-correlation $R_{\mathcal{S}_1, \mathcal{S}_2}(\tau) =
\sum_{k=0}^{N-1} R_{\mathbf{a}^1_k, \mathbf{a}^2_k}(\tau)$ (`q ≥ 1`). -/
noncomputable def setCrossCorr (q N L : ℕ) [NeZero q] (S₁ S₂ : Fin N → Fin L → ZMod q)
    (τ : ℤ) : ℂ :=
  ∑ k : Fin N, aperiodicCrossCorr q L (S₁ k) (S₂ k) τ

/-- Sequence-set autocorrelation $R_{\mathcal{S}}(\tau) = R_{\mathcal{S}, \mathcal{S}}(\tau)$
(`q ≥ 1`). -/
noncomputable def setAutoCorr (q N L : ℕ) [NeZero q] (S : Fin N → Fin L → ZMod q) (τ : ℤ) : ℂ :=
  setCrossCorr q N L S S τ

/-- Definitional unfolding equation for `setCrossCorr`. -/
theorem setCrossCorr_def (q N L : ℕ) [NeZero q] (S₁ S₂ : Fin N → Fin L → ZMod q) (τ : ℤ) :
    setCrossCorr q N L S₁ S₂ τ =
      ∑ k : Fin N, aperiodicCrossCorr q L (S₁ k) (S₂ k) τ := by
  unfold setCrossCorr
  rfl

/-- Definitional unfolding equation for `setAutoCorr`. -/
theorem setAutoCorr_def (q N L : ℕ) [NeZero q] (S : Fin N → Fin L → ZMod q) (τ : ℤ) :
    setAutoCorr q N L S τ = setCrossCorr q N L S S τ := by
  unfold setAutoCorr
  rfl

/-- Conjugate symmetry of sequence-set cross-correlation. -/
theorem setCrossCorr_neg {q N L : ℕ} [NeZero q] (S₁ S₂ : Fin N → Fin L → ZMod q) (τ : ℤ) :
    setCrossCorr q N L S₂ S₁ (-τ) = star (setCrossCorr q N L S₁ S₂ τ) := by
  rw [setCrossCorr_def, setCrossCorr_def, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ aperiodicCrossCorr_neg (S₁ k) (S₂ k) τ

/-- Conjugate reflection symmetry of sequence-set autocorrelation. -/
theorem setAutoCorr_neg {q N L : ℕ} [NeZero q] (S : Fin N → Fin L → ZMod q) (τ : ℤ) :
    setAutoCorr q N L S (-τ) = star (setAutoCorr q N L S τ) :=
  setCrossCorr_neg S S τ

/-- Sequence-set cross-correlation vanishes when `|τ| ≥ L`. -/
theorem setCrossCorr_eq_zero_of_abs_ge {q N L : ℕ} [NeZero q] (S₁ S₂ : Fin N → Fin L → ZMod q)
    {τ : ℤ} (hτ : (L : ℤ) ≤ |τ|) :
    setCrossCorr q N L S₁ S₂ τ = 0 := by
  rw [setCrossCorr_def]
  exact Finset.sum_eq_zero fun k _ ↦ aperiodicCrossCorr_eq_zero_of_abs_ge (S₁ k) (S₂ k) hτ

/-- Zero-lag sequence-set cross-correlation formula. -/
@[simp]
theorem setCrossCorr_zero {q N L : ℕ} [NeZero q] (S₁ S₂ : Fin N → Fin L → ZMod q) :
    setCrossCorr q N L S₁ S₂ 0 = ∑ k : Fin N, ∑ i : Fin L, phaseChar q (S₁ k i - S₂ k i) := by
  rw [setCrossCorr_def]
  refine Finset.sum_congr rfl fun k _ ↦ aperiodicCrossCorr_zero (S₁ k) (S₂ k)

/-- Zero-lag sequence-set autocorrelation equals `N * L`. -/
@[simp]
theorem setAutoCorr_zero {q N L : ℕ} [NeZero q] (S : Fin N → Fin L → ZMod q) :
    setAutoCorr q N L S 0 = (N : ℂ) * (L : ℂ) := by
  rw [setAutoCorr_def, setCrossCorr_def]
  simp

/-- A family `S : Fin N → Fin L → ZMod q` (`q ≥ 1`) of $N$ length-$L$ sequences is a Golay
complementary set (GCS) of order $N$ if its sequence-set autocorrelation vanishes for all
`0 < |τ| ≤ L - 1`. -/
def IsGolayComplementarySet (q N L : ℕ) [NeZero q] (S : Fin N → Fin L → ZMod q) : Prop :=
  ∀ τ : ℤ, τ ≠ 0 → |τ| ≤ (L : ℤ) - 1 → setAutoCorr q N L S τ = 0

/-- Definitional unfolding equation for `IsGolayComplementarySet`. -/
theorem isGolayComplementarySet_def (q N L : ℕ) [NeZero q] (S : Fin N → Fin L → ZMod q) :
    IsGolayComplementarySet q N L S =
      ∀ τ : ℤ, τ ≠ 0 → |τ| ≤ (L : ℤ) - 1 → setAutoCorr q N L S τ = 0 := by
  unfold IsGolayComplementarySet
  rfl

/-- Bounded-shift equivalence characterizing `IsGolayComplementarySet`. -/
@[grind =]
theorem isGolayComplementarySet_iff {q N L : ℕ} [NeZero q] {S : Fin N → Fin L → ZMod q} :
    IsGolayComplementarySet q N L S ↔
      ∀ τ : ℤ, τ ≠ 0 → |τ| ≤ (L : ℤ) - 1 → setAutoCorr q N L S τ = 0 := by
  rw [isGolayComplementarySet_def]

/-- Unbounded-shift equivalence for `IsGolayComplementarySet`. -/
theorem isGolayComplementarySet_iff_ne_zero {q N L : ℕ} [NeZero q]
    {S : Fin N → Fin L → ZMod q} :
    IsGolayComplementarySet q N L S ↔ ∀ τ : ℤ, τ ≠ 0 → setAutoCorr q N L S τ = 0 := by
  constructor
  · intro hS τ hτ
    by_cases hlt : |τ| ≤ (L : ℤ) - 1
    · exact hS τ hτ hlt
    · exact setCrossCorr_eq_zero_of_abs_ge S S (by omega)
  · intro hS τ hτ _
    exact hS τ hτ

/-- A collection `S : Fin M → Fin N → Fin L → ZMod q` (`q ≥ 1`) of $M$ sequence sets is an
$(M, N, L)$-MOCS if each `S i` is a GCS and `setCrossCorr q N L (S i) (S j) τ = 0` for all `i ≠ j`
and `|τ| ≤ L - 1`. -/
def IsMOCS (q M N L : ℕ) [NeZero q] (S : Fin M → Fin N → Fin L → ZMod q) : Prop :=
  (∀ i : Fin M, IsGolayComplementarySet q N L (S i)) ∧
    ∀ i j : Fin M, i ≠ j → ∀ τ : ℤ, |τ| ≤ (L : ℤ) - 1 → setCrossCorr q N L (S i) (S j) τ = 0

/-- Definitional unfolding equation for `IsMOCS`. -/
theorem isMOCS_def (q M N L : ℕ) [NeZero q] (S : Fin M → Fin N → Fin L → ZMod q) :
    IsMOCS q M N L S =
      ((∀ i : Fin M, IsGolayComplementarySet q N L (S i)) ∧
        ∀ i j : Fin M, i ≠ j → ∀ τ : ℤ, |τ| ≤ (L : ℤ) - 1 →
          setCrossCorr q N L (S i) (S j) τ = 0) := by
  unfold IsMOCS
  rfl

/-- Bounded-shift equivalence characterizing `IsMOCS`. -/
@[grind =]
theorem isMOCS_iff {q M N L : ℕ} [NeZero q] {S : Fin M → Fin N → Fin L → ZMod q} :
    IsMOCS q M N L S ↔
      (∀ i : Fin M, IsGolayComplementarySet q N L (S i)) ∧
        ∀ i j : Fin M, i ≠ j → ∀ τ : ℤ, |τ| ≤ (L : ℤ) - 1 →
          setCrossCorr q N L (S i) (S j) τ = 0 := by
  rw [isMOCS_def]

/-- Unbounded-shift equivalence characterizing `IsMOCS`. -/
theorem isMOCS_iff_forall_tau {q M N L : ℕ} [NeZero q]
    {S : Fin M → Fin N → Fin L → ZMod q} :
    IsMOCS q M N L S ↔
      (∀ i : Fin M, ∀ τ : ℤ, τ ≠ 0 → setAutoCorr q N L (S i) τ = 0) ∧
        ∀ i j : Fin M, i ≠ j → ∀ τ : ℤ, setCrossCorr q N L (S i) (S j) τ = 0 := by
  rw [isMOCS_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i τ hτ ↦ (isGolayComplementarySet_iff_ne_zero.mp (h1 i)) τ hτ,
      fun i j hij τ ↦ ?_⟩
    by_cases hlt : |τ| ≤ (L : ℤ) - 1
    · exact h2 i j hij τ hlt
    · exact setCrossCorr_eq_zero_of_abs_ge (S i) (S j) (by omega)
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ isGolayComplementarySet_iff_ne_zero.mpr (h1 i),
      fun i j hij τ _ ↦ h2 i j hij τ⟩

/-- Sufficient positive-shift criterion for `IsMOCS`. -/
theorem IsMOCS.of_pos {q M N L : ℕ} [NeZero q] {S : Fin M → Fin N → Fin L → ZMod q}
    (h0 : ∀ i j : Fin M, i ≠ j → setCrossCorr q N L (S i) (S j) 0 = 0)
    (hpos : ∀ i j : Fin M, ∀ τ : ℤ, 0 < τ → τ < L → setCrossCorr q N L (S i) (S j) τ = 0) :
    IsMOCS q M N L S := by
  rw [isMOCS_iff]
  refine ⟨fun i τ hτ hle ↦ ?_, fun i j hij τ hle ↦ ?_⟩
  · rcases lt_trichotomy τ 0 with hneg | rfl | hp
    · rw [abs_of_neg hneg] at hle
      rw [← neg_neg τ, setAutoCorr_neg, setAutoCorr_def, hpos i i (-τ) (by omega) (by omega),
        star_zero]
    · exact absurd rfl hτ
    · rw [abs_of_pos hp] at hle
      rw [setAutoCorr_def]
      exact hpos i i τ hp (by omega)
  · rcases lt_trichotomy τ 0 with hneg | rfl | hp
    · rw [abs_of_neg hneg] at hle
      rw [← neg_neg τ, setCrossCorr_neg, hpos j i (-τ) (by omega) (by omega), star_zero]
    · exact h0 i j hij
    · rw [abs_of_pos hp] at hle
      exact hpos i j τ hp (by omega)

/-- An $(N, N, L)$-MOCS (`q ≥ 1`) is a Complete Complementary Code (CCC). -/
def IsCCC (q N L : ℕ) [NeZero q] (S : Fin N → Fin N → Fin L → ZMod q) : Prop :=
  IsMOCS q N N L S

/-- Definitional unfolding equation for `IsCCC`. -/
theorem isCCC_def (q N L : ℕ) [NeZero q] (S : Fin N → Fin N → Fin L → ZMod q) :
    IsCCC q N L S = IsMOCS q N N L S := by
  unfold IsCCC
  rfl

/-- Characterization of `IsCCC`. -/
@[grind =]
theorem isCCC_iff {q N L : ℕ} [NeZero q] {S : Fin N → Fin N → Fin L → ZMod q} :
    IsCCC q N L S ↔ IsMOCS q N N L S := by
  rw [isCCC_def]

/-- A collection `S : Fin M → Fin N → Fin L → ZMod q` (`q ≥ 1`) of $M$ sequence sets is an
$(M, N, L, Z)$-ZCCS if within the zero-correlation zone `|τ| < Z`, its autocorrelation equals
`N * L` at `τ = 0` and `0` at `0 < |τ| < Z`, and its cross-correlation vanishes for `i ≠ j`. -/
def IsZCCS (q M N L Z : ℕ) [NeZero q] (S : Fin M → Fin N → Fin L → ZMod q) : Prop :=
  (∀ i : Fin M, ∀ τ : ℤ, |τ| < Z →
    (τ = 0 → setAutoCorr q N L (S i) τ = (N : ℂ) * (L : ℂ)) ∧
    (τ ≠ 0 → setAutoCorr q N L (S i) τ = 0)) ∧
  (∀ i j : Fin M, i ≠ j → ∀ τ : ℤ, |τ| < Z → setCrossCorr q N L (S i) (S j) τ = 0)

/-- Definitional unfolding equation for `IsZCCS`. -/
theorem isZCCS_def (q M N L Z : ℕ) [NeZero q] (S : Fin M → Fin N → Fin L → ZMod q) :
    IsZCCS q M N L Z S =
      ((∀ i : Fin M, ∀ τ : ℤ, |τ| < Z →
        (τ = 0 → setAutoCorr q N L (S i) τ = (N : ℂ) * (L : ℂ)) ∧
        (τ ≠ 0 → setAutoCorr q N L (S i) τ = 0)) ∧
      (∀ i j : Fin M, i ≠ j → ∀ τ : ℤ, |τ| < Z →
        setCrossCorr q N L (S i) (S j) τ = 0)) := by
  unfold IsZCCS
  rfl

/-- Equivalence characterizing `IsZCCS`. -/
@[grind =]
theorem isZCCS_iff {q M N L Z : ℕ} [NeZero q] {S : Fin M → Fin N → Fin L → ZMod q} :
    IsZCCS q M N L Z S ↔
      (∀ i : Fin M, ∀ τ : ℤ, |τ| < Z →
        (τ = 0 → setAutoCorr q N L (S i) τ = (N : ℂ) * (L : ℂ)) ∧
        (τ ≠ 0 → setAutoCorr q N L (S i) τ = 0)) ∧
      (∀ i j : Fin M, i ≠ j → ∀ τ : ℤ, |τ| < Z → setCrossCorr q N L (S i) (S j) τ = 0) := by
  rw [isZCCS_def]

/-- Simplified equivalence characterizing `IsZCCS`. -/
theorem isZCCS_iff_of_neZero {q M N L Z : ℕ} [NeZero q]
    {S : Fin M → Fin N → Fin L → ZMod q} :
    IsZCCS q M N L Z S ↔
      (∀ i : Fin M, ∀ τ : ℤ, τ ≠ 0 → |τ| < Z → setAutoCorr q N L (S i) τ = 0) ∧
      (∀ i j : Fin M, i ≠ j → ∀ τ : ℤ, |τ| < Z → setCrossCorr q N L (S i) (S j) τ = 0) := by
  rw [isZCCS_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i τ hne hlt ↦ (h1 i τ hlt).2 hne, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i τ hlt ↦ ⟨?_, fun hne ↦ h1 i τ hne hlt⟩, h2⟩
    rintro rfl
    exact setAutoCorr_zero (S i)

/-- Sufficient non-negative shift criterion for `IsZCCS`. -/
theorem IsZCCS.of_nonneg {q M N L Z : ℕ} [NeZero q] {S : Fin M → Fin N → Fin L → ZMod q}
    (h0 : ∀ i j : Fin M, i ≠ j → setCrossCorr q N L (S i) (S j) 0 = 0)
    (hpos : ∀ i j : Fin M, ∀ τ : ℤ, 0 < τ → τ < Z → setCrossCorr q N L (S i) (S j) τ = 0) :
    IsZCCS q M N L Z S := by
  rw [isZCCS_iff_of_neZero]
  refine ⟨fun i τ hne hlt ↦ ?_, fun i j hij τ hlt ↦ ?_⟩
  · rcases lt_trichotomy τ 0 with hneg | rfl | hp
    · rw [abs_of_neg hneg] at hlt
      rw [← neg_neg τ, setAutoCorr_neg, setAutoCorr_def, hpos i i (-τ) (by omega) (by omega),
        star_zero]
    · exact absurd rfl hne
    · rw [abs_of_pos hp] at hlt
      rw [setAutoCorr_def]
      exact hpos i i τ hp (by omega)
  · rcases lt_trichotomy τ 0 with hneg | rfl | hp
    · rw [abs_of_neg hneg] at hlt
      rw [← neg_neg τ, setCrossCorr_neg, hpos j i (-τ) (by omega) (by omega), star_zero]
    · exact h0 i j hij
    · rw [abs_of_pos hp] at hlt
      exact hpos i j τ hp (by omega)

/-- An `(M, N, L, L)`-ZCCS is equivalent to an `(M, N, L)`-MOCS. -/
theorem isZCCS_self_iff_isMOCS {q M N L : ℕ} [NeZero q]
    {S : Fin M → Fin N → Fin L → ZMod q} :
    IsZCCS q M N L L S ↔ IsMOCS q M N L S := by
  rw [isZCCS_iff_of_neZero, isMOCS_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i τ hne hle ↦ h1 i τ hne (by omega), fun i j hij τ hle ↦ h2 i j hij τ (by omega)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i τ hne hlt ↦ h1 i τ hne (by omega), fun i j hij τ hlt ↦ h2 i j hij τ (by omega)⟩

end ComplementarySets

end Papers.arxiv_2308_04676
