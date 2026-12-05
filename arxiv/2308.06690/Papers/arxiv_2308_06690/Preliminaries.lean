module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, Adrish Banerjee, Udaya
   Parampalli, "Two-Dimensional Z-Complementary Array Quads with Low Column Sequence PMEPRs",
   arXiv:2308.06690 (v1), https://arxiv.org/abs/2308.06690. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06690.GolayCompat
public import PaperLib.InformationTheory.Coding.ComplementaryCode.CrossZComplementary
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Background: 2D $Z$-Complementary Array Quads, Column Sequence PMEPR, and Generating Polynomials

This module formalizes Section II of Shibsankar Das, Adrish Banerjee,
and Udaya Parampalli, *"Two-Dimensional $Z$-Complementary Array Quads with Low Column Sequence
PMEPRs"* (`arXiv:2308.06690v1`), building directly on the canonical 1D sequence carriers in
`PaperLib.InformationTheory.GolayComplementary.Basic` (`aperiodicCrossCorr`,
`aperiodicAutoCorr`, `IsConstantUnitNorm`, `IsQarySequence`, `IsGolayComplementaryPair`,
`ofdmEnvelope`, `pmepr`) and `PaperLib.InformationTheory.ComplementaryCode.CrossZComplementary`
(`InformationTheory.IsZComplementaryPair`).

## Main declarations

- `Papers.arxiv_2308_06690.qpskRoot`, `Papers.arxiv_2308_06690.qpskModulate1D`,
  `Papers.arxiv_2308_06690.qpskModulate2D`, `Papers.arxiv_2308_06690.IsUnimodular2D`,
  `Papers.arxiv_2308_06690.IsQaryArray`: $q$-PSK phase modulation $\xi_q = e^{-2\pi i / q}$,
  equivalence with `InformationTheory.GolayComplementary.IsQarySequence`, and 2D unimodularity /
  $q$-ary array predicates.
- `Papers.arxiv_2308_06690.aperiodicCrossCorr2D`,
  `Papers.arxiv_2308_06690.aperiodicAutoCorr2D`: 2D aperiodic cross-correlation and
  auto-correlation functions (`\label{2D-ACCF}`, eq. (1)).
- `Papers.arxiv_2308_06690.IsBinaryGolayLength`,
  `Papers.arxiv_2308_06690.IsComplexGolayLength`, `Papers.arxiv_2308_06690.Is2DZCAQ`:
  admissible 1D-GCP lengths (line 123) and Definition 3.
- `Papers.arxiv_2308_06690.colSeq`, `Papers.arxiv_2308_06690.iepr`,
  `Papers.arxiv_2308_06690.pmepr_eq_sSup_iepr_Icc`: Subsection II-B column sequence OFDM IEPR
  and PMEPR bridge to `InformationTheory.GolayComplementary.pmepr`.
- `Papers.arxiv_2308_06690.conjRev`, `Papers.arxiv_2308_06690.genPoly1D`,
  `Papers.arxiv_2308_06690.genPoly2D`, `Papers.arxiv_2308_06690.aperiodicAutoCorrPoly1D`,
  `Papers.arxiv_2308_06690.aperiodicAutoCorrPoly2D`,
  `Papers.arxiv_2308_06690.counterexample_zcp_genPoly_neg_exp`: Subsection II-C conjugate-reversal
  $\tilde{\mathbf{x}}$, 1D/2D generating polynomials, $z$-domain
  correlation identities, and counterexample to the literal $z^{-\tau}$ exponent sign in eq. (10).

## Source correspondence

- `2D-ZCAQ.tex`:
  - Section II (`\label{sec:background}`, lines 93–173):
    - Line 97: `qpskRoot`, `qpskModulate1D`, `qpskModulate2D`, `IsQaryArray`.
    - `\label{2D-ACCF}` (eq. (1)) and eq. (2): `aperiodicCrossCorr2D`, `aperiodicAutoCorr2D`,
      and upstream `InformationTheory.GolayComplementary.aperiodicCrossCorr`.
    - Definition 1 (`\label{cond:GCP}`, eq. (3)): upstream `IsGolayComplementaryPair`,
      `IsBinaryGolayLength`, `IsComplexGolayLength`.
    - Definition 2 (`\label{cond:ZCP}`, eq. (4)): upstream `InformationTheory.IsZComplementaryPair`,
      `isZComplementaryPair_iff_golay`, `isZComplementaryPair_self_iff_golay`.
    - Definition 3 (`\label{2D:ZCAQ:cond:definition}`, eq. (5)): `Is2DZCAQ`.
    - Subsection II-B (eqs. (6)–(7)): `colSeq`, `iepr`, `pmepr_eq_sSup_iepr_Icc`,
      `pmepr_eq_pmepr_zero_one`.
    - Subsection II-C (`\label{array:z:domain}`, eqs. (8)–(10)): `conjRev`, `genPoly1D`,
      `genPolyConj1D`, `aperiodicAutoCorrPoly1D`, `genPoly2D`, `genPolyConj2D`,
      `aperiodicAutoCorrPoly2D`, `aperiodicAutoCorrPoly1D_add_of_isZCP`,
      `counterexample_zcp_genPoly_neg_exp`.

## Formalization Notes

See `README.md#formalization-notes` for the $z^{-\tau}$ vs. $z^{+\tau}$ exponent sign
discrepancy in Section II-C eq. (10) (`2D-ZCAQ.tex:171`) and its counterexample
`counterexample_zcp_genPoly_neg_exp` on a four-phase $(4, 2)$-ZCP.
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2308_06690

/-! ### Canonical 1D Correlation and ZCP Bridges -/

section Canonical1DBridges

/-- Exact sign-reversal bridge between `InformationTheory.GolayComplementary.aperiodicCrossCorr`
(matching eq. (2) of `arXiv:2308.06690v1`) and `InformationTheory.aperiodicCrossCorr`. -/
theorem golayAperiodicCrossCorr_eq_neg {N : ℕ} (x y : Fin N → ℂ) (τ : ℤ) :
    aperiodicCrossCorr x y τ = InformationTheory.aperiodicCrossCorr x y (-τ) := by
  rw [aperiodicCrossCorr_eq_sum_ite, InformationTheory.aperiodicCrossCorr_eq_sum_diffPairs,
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hiff : ((v.1 : ℤ) - (u.1 : ℤ) = τ) ↔ ((u.1 : ℤ) - (v.1 : ℤ) = -τ) := by omega
  simp only [hiff]

/-- Exact conjugate bridge between `InformationTheory.GolayComplementary.aperiodicAutoCorr`
and `InformationTheory.aperiodicAutoCorr`. -/
theorem golayAperiodicAutoCorr_eq_star {N : ℕ} (x : Fin N → ℂ) (τ : ℤ) :
    aperiodicAutoCorr x τ = star (InformationTheory.aperiodicAutoCorr x τ) := by
  rw [aperiodicAutoCorr_apply, golayAperiodicCrossCorr_eq_neg,
    ← InformationTheory.aperiodicAutoCorr_apply, InformationTheory.aperiodicAutoCorr_neg]

/-- Equivalence of `InformationTheory.IsZComplementaryPair` with two-sided vanishing in
`InformationTheory.GolayComplementary.aperiodicAutoCorr` (Definition 2). -/
theorem isZComplementaryPair_iff_golay {N Z : ℕ} (x y : Fin N → ℂ) :
    InformationTheory.IsZComplementaryPair N Z x y ↔
      ∀ τ : ℤ, 0 < |τ| → |τ| ≤ (Z : ℤ) - 1 →
        aperiodicAutoCorr x τ + aperiodicAutoCorr y τ = 0 := by
  rw [InformationTheory.isZComplementaryPair_iff]
  constructor
  · intro h τ h0 hle
    have h0' := h τ (by omega) (by omega)
    rw [golayAperiodicAutoCorr_eq_star, golayAperiodicAutoCorr_eq_star, ← star_add, h0', star_zero]
  · intro h τ h1 hlt
    have h0' := h τ (by omega) (by omega)
    rw [golayAperiodicAutoCorr_eq_star, golayAperiodicAutoCorr_eq_star, ← star_add] at h0'
    have hstar := congrArg star h0'
    rwa [star_star, star_zero] at hstar

/-- Constructor for `InformationTheory.IsZComplementaryPair` checking positive lags $0 < \tau < Z$
in `InformationTheory.GolayComplementary.aperiodicAutoCorr`. -/
theorem isZComplementaryPair_of_pos_golay {N Z : ℕ} {x y : Fin N → ℂ}
    (hpos : ∀ τ : ℤ, 0 < τ → τ < (Z : ℤ) →
      aperiodicAutoCorr x τ + aperiodicAutoCorr y τ = 0) :
    InformationTheory.IsZComplementaryPair N Z x y := by
  rw [InformationTheory.isZComplementaryPair_def]
  intro τ h0 hlt
  have h0' := hpos τ h0 hlt
  rw [golayAperiodicAutoCorr_eq_star, golayAperiodicAutoCorr_eq_star, ← star_add] at h0'
  have hstar := congrArg star h0'
  rwa [star_star, star_zero] at hstar

/-- An $(N, N)$-ZCP coincides with a length-$N$ 1D-GCP (Section II-A, line 134). -/
theorem isZComplementaryPair_self_iff_golay (N : ℕ) (x y : Fin N → ℂ) :
    InformationTheory.IsZComplementaryPair N N x y ↔ IsGolayComplementaryPair x y := by
  rw [isZComplementaryPair_iff_golay, isGolayComplementaryPair_iff]
  constructor
  · intro h τ hτ
    by_cases hlt : |τ| < (N : ℤ)
    · exact h τ (abs_pos.mpr hτ) (by omega)
    · have hge : (N : ℤ) ≤ |τ| := not_lt.mp hlt
      rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_zero_of_abs_le x x hge,
        aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_zero_of_abs_le y y hge, add_zero]
  · intro h τ h0 _
    exact h τ (abs_pos.mp h0)

/-- Every 1D-GCP of length $N$ is an $(N, Z)$-ZCP for every $Z \le N$. -/
theorem isZComplementaryPair_of_isGolayComplementaryPair {N Z : ℕ}
    {x y : Fin N → ℂ} (h : IsGolayComplementaryPair x y) :
    InformationTheory.IsZComplementaryPair N Z x y :=
  isZComplementaryPair_of_pos_golay fun τ h0 _ ↦ h τ (ne_of_gt h0)

/-- Bilinearity of `aperiodicCrossCorr` under scalar multiplication. -/
theorem aperiodicCrossCorr_smul {N : ℕ} (c d : ℂ) (x y : Fin N → ℂ) (τ : ℤ) :
    aperiodicCrossCorr (fun j ↦ c * x j) (fun j ↦ d * y j) τ =
      (c * star d) * aperiodicCrossCorr x y τ := by
  rw [aperiodicCrossCorr_eq_sum_ite, aperiodicCrossCorr_eq_sum_ite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs
  · rw [star_mul']
    ring
  · simp

/-- Scaling a 1D sequence by a unimodular scalar preserves its 1D-AACF. -/
theorem aperiodicAutoCorr_smul_of_norm_eq_one {N : ℕ} {c : ℂ} (hc : ‖c‖ = 1)
    (x : Fin N → ℂ) (τ : ℤ) :
    aperiodicAutoCorr (fun j ↦ c * x j) τ = aperiodicAutoCorr x τ := by
  rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_smul]
  have h1 : c * star c = 1 := by
    change c * starRingEnd ℂ c = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  rw [h1, one_mul, ← aperiodicAutoCorr_apply]

/-- Negating a 1D sequence preserves its 1D-AACF. -/
theorem aperiodicAutoCorr_neg_seq {N : ℕ} (x : Fin N → ℂ) (τ : ℤ) :
    aperiodicAutoCorr (fun j ↦ -x j) τ = aperiodicAutoCorr x τ := by
  have h : (fun j ↦ -x j) = (fun j ↦ (-1 : ℂ) * x j) := by
    funext j
    ring
  rw [h]
  exact aperiodicAutoCorr_smul_of_norm_eq_one (by simp) x τ

end Canonical1DBridges

/-! ### $q$-PSK Modulation and 2D Unimodular / $q$-ary Arrays -/

section QPSKAndArrays

/-- The $q$-th root of unity $\xi_q = \exp(-2\pi i / q)$ used for $q$-PSK modulation (Section II,
line 97). -/
noncomputable def qpskRoot (q : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I / (q : ℂ))

/-- Definitional formula for `qpskRoot`. -/
theorem qpskRoot_def (q : ℕ) :
    qpskRoot q = Complex.exp (-2 * Real.pi * Complex.I / (q : ℂ)) := by rfl

/-- The $q$-PSK root of unity $\xi_q$ is unimodular for every $q \in \mathbb{N}$. -/
@[simp]
theorem norm_qpskRoot (q : ℕ) : ‖qpskRoot q‖ = 1 := by
  rw [qpskRoot_def]
  have h : -2 * Real.pi * Complex.I / (q : ℂ) =
      ((-2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-2 * Real.pi / (q : ℝ))

/-- For $q \neq 0$, $\xi_q^q = 1$. -/
@[simp]
theorem qpskRoot_pow_self {q : ℕ} (hq : q ≠ 0) : (qpskRoot q) ^ q = 1 := by
  rw [qpskRoot_def, ← Complex.exp_nat_mul]
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have harg : (q : ℂ) * (-2 * Real.pi * Complex.I / (q : ℂ)) =
      ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hqC]
    push_cast
    ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I (-1)

/-- Bridge between $\xi_q^{\hat{x}}$ and `InformationTheory.GolayComplementary.phaseRoot q (-xHat)`
for $q \neq 0$. -/
theorem qpskRoot_pow_eq_phaseRoot {q : ℕ} [NeZero q] (k : ZMod q) :
    (qpskRoot q) ^ k.val = phaseRoot q (-k) := by
  rw [← star_phaseRoot, qpskRoot_def, phaseRoot_apply, ← Complex.exp_nat_mul]
  change Complex.exp _ = starRingEnd ℂ (Complex.exp _)
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

/-- $q$-PSK modulation of a $q$-ary 1D sequence $\hat{\mathbf{x}} \in \mathbb{Z}_q^N$,
mapping $\hat{x}_j$ to $\xi_q^{\hat{x}_j}$. -/
noncomputable def qpskModulate1D {q N : ℕ} (xHat : Fin N → ZMod q) : Fin N → ℂ :=
  fun j ↦ (qpskRoot q) ^ (xHat j).val

/-- Evaluation of `qpskModulate1D`. -/
@[simp]
theorem qpskModulate1D_apply {q N : ℕ} (xHat : Fin N → ZMod q) (j : Fin N) :
    qpskModulate1D xHat j = (qpskRoot q) ^ (xHat j).val := by rfl

/-- $q$-PSK modulation of a $q$-ary 2D array $\hat{\mathbf{X}} \in \mathbb{Z}_q^{N_1 \times N_2}$,
mapping $\hat{x}_{i,j}$ to $\xi_q^{\hat{x}_{i,j}}$ (Section II, line 97). -/
noncomputable def qpskModulate2D {q N₁ N₂ : ℕ}
    (XHat : Matrix (Fin N₁) (Fin N₂) (ZMod q)) : Matrix (Fin N₁) (Fin N₂) ℂ :=
  Matrix.of fun i j ↦ (qpskRoot q) ^ (XHat i j).val

/-- Evaluation of `qpskModulate2D`. -/
@[simp]
theorem qpskModulate2D_apply {q N₁ N₂ : ℕ}
    (XHat : Matrix (Fin N₁) (Fin N₂) (ZMod q)) (i : Fin N₁) (j : Fin N₂) :
    qpskModulate2D XHat i j = (qpskRoot q) ^ (XHat i j).val := by rfl

/-- For $q \ge 1$, a sequence is $q$-ary (`IsQarySequence q N x`) iff every entry satisfies
$x_j^q = 1$. -/
theorem isQarySequence_iff_pow_eq_one {q N : ℕ} (hq : 1 ≤ q) (x : Fin N → ℂ) :
    IsQarySequence q N x ↔ ∀ j : Fin N, (x j) ^ q = 1 := by
  have hq0 : q ≠ 0 := by omega
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have : NeZero q := ⟨hq0⟩
  rw [isQarySequence_iff]
  constructor
  · intro hx j
    rcases hx j with ⟨k, hk⟩
    rw [hk, phaseRoot_apply, ← Complex.exp_nat_mul]
    have harg : (q : ℂ) * (2 * Real.pi * Complex.I * (k.val : ℂ) / (q : ℂ)) =
        (k.val : ℤ) * (2 * Real.pi * Complex.I) := by
      field_simp [hqC]
      push_cast
      ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (k.val : ℤ)
  · intro hx j
    obtain ⟨m, hm, hpow⟩ := (Complex.isPrimitiveRoot_exp q hq0).eq_pow_of_pow_eq_one (hx j)
    refine ⟨(m : ZMod q), ?_⟩
    rw [← hpow, phaseRoot_apply, ZMod.val_natCast_of_lt hm, ← Complex.exp_nat_mul]
    congr 1
    ring

/-- Every $q$-PSK modulated 1D sequence with $q \ge 1$ is a $q$-ary sequence. -/
theorem isQarySequence_qpskModulate1D {q N : ℕ} (hq : 1 ≤ q) (xHat : Fin N → ZMod q) :
    IsQarySequence q N (qpskModulate1D xHat) := by
  have : NeZero q := ⟨by omega⟩
  rw [isQarySequence_iff]
  intro j
  exact ⟨-(xHat j), qpskRoot_pow_eq_phaseRoot (xHat j)⟩

/-- For $q \ge 1$, a sequence is $q$-ary iff it arises by $q$-PSK modulation from
$\mathbb{Z}_q^N$. -/
theorem isQarySequence_iff_exists_qpskModulate1D {q N : ℕ} (hq : 1 ≤ q) (x : Fin N → ℂ) :
    IsQarySequence q N x ↔ ∃ xHat : Fin N → ZMod q, x = qpskModulate1D xHat := by
  have : NeZero q := ⟨by omega⟩
  constructor
  · intro hx
    rw [isQarySequence_iff] at hx
    choose k hk using hx
    refine ⟨fun j ↦ -k j, ?_⟩
    ext j
    rw [qpskModulate1D_apply, qpskRoot_pow_eq_phaseRoot, neg_neg, hk j]
  · rintro ⟨xHat, rfl⟩
    exact isQarySequence_qpskModulate1D hq xHat

/-- Monotonicity of `IsQarySequence` under divisibility $q_0 \mid q$ when $1 \le q_0, q$. -/
theorem isQarySequence_of_dvd {q₀ q N : ℕ} (hq₀ : 1 ≤ q₀) (hq : 1 ≤ q) (hdvd : q₀ ∣ q)
    {x : Fin N → ℂ} (hx : IsQarySequence q₀ N x) : IsQarySequence q N x := by
  rw [isQarySequence_iff_pow_eq_one hq₀] at hx
  rw [isQarySequence_iff_pow_eq_one hq]
  rcases hdvd with ⟨k, rfl⟩
  intro j
  rw [pow_mul, hx j, one_pow]

/-- A 2D complex array $\mathbf{X} \in \mathbb{C}^{N_1 \times N_2}$ is unimodular if
$\lVert X_{i,j} \rVert = 1$ for all $0 \le i < N_1$ and $0 \le j < N_2$. -/
def IsUnimodular2D {N₁ N₂ : ℕ} (X : Matrix (Fin N₁) (Fin N₂) ℂ) : Prop :=
  ∀ (i : Fin N₁) (j : Fin N₂), ‖X i j‖ = 1

/-- Definitional formula for `IsUnimodular2D`. -/
theorem isUnimodular2D_def {N₁ N₂ : ℕ} (X : Matrix (Fin N₁) (Fin N₂) ℂ) :
    IsUnimodular2D X = ∀ (i : Fin N₁) (j : Fin N₂), ‖X i j‖ = 1 := by rfl

/-- Pointwise characterization of `IsUnimodular2D`. -/
@[simp]
theorem isUnimodular2D_iff {N₁ N₂ : ℕ} (X : Matrix (Fin N₁) (Fin N₂) ℂ) :
    IsUnimodular2D X ↔ ∀ (i : Fin N₁) (j : Fin N₂), ‖X i j‖ = 1 := by rfl

/-- A 2D complex array $\mathbf{X} \in \mathbb{C}^{N_1 \times N_2}$ is a $q$-ary ($q$-phase) array
if every row is a $q$-ary sequence (`IsQarySequence q N₂`). -/
def IsQaryArray (q N₁ N₂ : ℕ) (X : Matrix (Fin N₁) (Fin N₂) ℂ) : Prop :=
  ∀ i : Fin N₁, IsQarySequence q N₂ (X i)

/-- Definitional formula for `IsQaryArray`. -/
theorem isQaryArray_def (q N₁ N₂ : ℕ) (X : Matrix (Fin N₁) (Fin N₂) ℂ) :
    IsQaryArray q N₁ N₂ X = ∀ i : Fin N₁, IsQarySequence q N₂ (X i) := by rfl

/-- Row-wise characterization of `IsQaryArray`. -/
@[simp]
theorem isQaryArray_iff (q N₁ N₂ : ℕ) (X : Matrix (Fin N₁) (Fin N₂) ℂ) :
    IsQaryArray q N₁ N₂ X ↔ ∀ i : Fin N₁, IsQarySequence q N₂ (X i) := by rfl

/-- For $q \ge 1$, a 2D array is $q$-ary iff every entry satisfies $X_{i,j}^q = 1$. -/
theorem isQaryArray_iff_pow_eq_one {q N₁ N₂ : ℕ} (hq : 1 ≤ q) (X : Matrix (Fin N₁) (Fin N₂) ℂ) :
    IsQaryArray q N₁ N₂ X ↔ ∀ (i : Fin N₁) (j : Fin N₂), (X i j) ^ q = 1 := by
  simp [isQaryArray_iff, isQarySequence_iff_pow_eq_one hq]

/-- Every $q$-ary 2D array is unimodular. -/
theorem IsQaryArray.isUnimodular2D {q N₁ N₂ : ℕ} {X : Matrix (Fin N₁) (Fin N₂) ℂ}
    (hX : IsQaryArray q N₁ N₂ X) : IsUnimodular2D X :=
  fun i j ↦ (hX i).isConstantUnitNorm j

/-- Every $q$-PSK modulated 2D array with $q \ge 1$ is a $q$-ary array. -/
theorem isQaryArray_qpskModulate2D {q N₁ N₂ : ℕ} (hq : 1 ≤ q)
    (XHat : Matrix (Fin N₁) (Fin N₂) (ZMod q)) :
    IsQaryArray q N₁ N₂ (qpskModulate2D XHat) :=
  fun i ↦ isQarySequence_qpskModulate1D hq (XHat i)

/-- Every $q$-PSK modulated 2D array is unimodular. -/
theorem isUnimodular2D_qpskModulate2D {q N₁ N₂ : ℕ}
    (XHat : Matrix (Fin N₁) (Fin N₂) (ZMod q)) :
    IsUnimodular2D (qpskModulate2D XHat) := by
  intro i j
  simp [norm_pow]

end QPSKAndArrays

/-! ### 2D Aperiodic Correlation Functions (`\label{2D-ACCF}`, Eq. (1)) -/

section AperiodicCorrelation2D

/-- 2D aperiodic cross-correlation function (2D-ACCF)
$\rho_{\mathbf{X}, \mathbf{Y}}(\tau_1, \tau_2) =
\sum_{i=0}^{N_1-1-\tau_1} \sum_{j=0}^{N_2-1-\tau_2} x_{i,j} y_{i+\tau_1, j+\tau_2}^*$
(`\label{2D-ACCF}`, eq. (1) of `arXiv:2308.06690v1`), defined directly over
`InformationTheory.GolayComplementary.aperiodicCrossCorr`. -/
def aperiodicCrossCorr2D {N₁ N₂ : ℕ} (X Y : Matrix (Fin N₁) (Fin N₂) ℂ) (τ₁ τ₂ : ℤ) : ℂ :=
  if 0 ≤ τ₁ then
    ∑ i : Fin N₁,
      if h : i.val + τ₁.natAbs < N₁ then
        aperiodicCrossCorr (X i) (Y ⟨i.val + τ₁.natAbs, h⟩) τ₂
      else 0
  else
    ∑ i : Fin N₁,
      if h : i.val + τ₁.natAbs < N₁ then
        aperiodicCrossCorr (X ⟨i.val + τ₁.natAbs, h⟩) (Y i) τ₂
      else 0

/-- Definitional formula for `aperiodicCrossCorr2D`. -/
theorem aperiodicCrossCorr2D_def {N₁ N₂ : ℕ} (X Y : Matrix (Fin N₁) (Fin N₂) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D X Y τ₁ τ₂ =
      if 0 ≤ τ₁ then
        ∑ i : Fin N₁,
          if h : i.val + τ₁.natAbs < N₁ then
            aperiodicCrossCorr (X i) (Y ⟨i.val + τ₁.natAbs, h⟩) τ₂
          else 0
      else
        ∑ i : Fin N₁,
          if h : i.val + τ₁.natAbs < N₁ then
            aperiodicCrossCorr (X ⟨i.val + τ₁.natAbs, h⟩) (Y i) τ₂
          else 0 := by rfl

/-- Explicit double-sum formula for `aperiodicCrossCorr2D` at non-negative shifts
$0 \le \tau_1 < N_1, 0 \le \tau_2 < N_2$ (`\label{2D-ACCF}`, eq. (1)). -/
theorem aperiodicCrossCorr2D_of_nonneg {N₁ N₂ : ℕ} (X Y : Matrix (Fin N₁) (Fin N₂) ℂ)
    {τ₁ τ₂ : ℤ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hτ₂lt : τ₂ < (N₂ : ℤ)) :
    aperiodicCrossCorr2D X Y τ₁ τ₂ =
      ∑ i : Fin N₁,
        if h₁ : i.val + τ₁.natAbs < N₁ then
          ∑ j : Fin (N₂ - τ₂.natAbs),
            X i ⟨j.1, by omega⟩ * star (Y ⟨i.val + τ₁.natAbs, h₁⟩ ⟨j.1 + τ₂.natAbs, by omega⟩)
        else 0 := by
  rw [aperiodicCrossCorr2D_def, ite_eq_left hτ₁]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h₁
  · exact aperiodicCrossCorr_of_nonneg (X i) (Y ⟨i.val + τ₁.natAbs, h₁⟩) hτ₂ hτ₂lt
  · rfl

/-- When $N_1 = 1$, the 2D-ACCF at $\tau_1 = 0$ reduces to the 1D-ACCF of the single row
(Section II-A, line 108). -/
@[simp]
theorem aperiodicCrossCorr2D_one_row {N₂ : ℕ} (X Y : Matrix (Fin 1) (Fin N₂) ℂ) (τ₂ : ℤ) :
    aperiodicCrossCorr2D X Y 0 τ₂ = aperiodicCrossCorr (X 0) (Y 0) τ₂ := by
  rw [aperiodicCrossCorr2D_def, ite_eq_left (le_refl 0), Fin.sum_univ_one]
  simp

/-- Double-sum Kronecker representation of `aperiodicCrossCorr2D` over all index pairs with
vertical shift $\tau_1$ and horizontal shift $\tau_2$. -/
theorem aperiodicCrossCorr2D_eq_sum_ite {N₁ N₂ : ℕ} (X Y : Matrix (Fin N₁) (Fin N₂) ℂ)
    (τ₁ τ₂ : ℤ) :
    aperiodicCrossCorr2D X Y τ₁ τ₂ =
      ∑ i₁ : Fin N₁, ∑ i₂ : Fin N₁,
        if (i₂.1 : ℤ) - (i₁.1 : ℤ) = τ₁ then
          aperiodicCrossCorr (X i₁) (Y i₂) τ₂
        else 0 := by
  rw [aperiodicCrossCorr2D_def]
  by_cases hτ₁ : 0 ≤ τ₁
  · rw [ite_eq_left hτ₁]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    by_cases hi : i₁.val + τ₁.natAbs < N₁
    · rw [dite_eq_left hi]
      have hterm : ∀ i₂ : Fin N₁,
          (if (i₂.1 : ℤ) - (i₁.1 : ℤ) = τ₁ then aperiodicCrossCorr (X i₁) (Y i₂) τ₂ else 0) =
          if i₂ = ⟨i₁.val + τ₁.natAbs, hi⟩ then
            aperiodicCrossCorr (X i₁) (Y ⟨i₁.val + τ₁.natAbs, hi⟩) τ₂
          else 0 := by
        intro i₂
        by_cases h : i₂ = ⟨i₁.val + τ₁.natAbs, hi⟩
        · subst h
          have heq : ((⟨i₁.val + τ₁.natAbs, hi⟩ : Fin N₁).1 : ℤ) - (i₁.1 : ℤ) = τ₁ := by
            simp only
            omega
          rw [ite_eq_left heq, ite_eq_left rfl]
        · have hne : (i₂.1 : ℤ) - (i₁.1 : ℤ) ≠ τ₁ := by
            intro heq
            apply h
            ext
            simp only
            omega
          rw [ite_eq_right hne, ite_eq_right h]
      rw [Finset.sum_congr rfl (fun i₂ _ ↦ hterm i₂), Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _)]
    · rw [dite_eq_right hi]
      symm
      refine Finset.sum_eq_zero fun i₂ _ ↦ ?_
      have hi₂ : i₂.val < N₁ := i₂.isLt
      exact ite_eq_right (fun heq ↦ by omega)
  · rw [ite_eq_right hτ₁, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    by_cases hi : i₂.val + τ₁.natAbs < N₁
    · rw [dite_eq_left hi]
      have hterm : ∀ i₁ : Fin N₁,
          (if (i₂.1 : ℤ) - (i₁.1 : ℤ) = τ₁ then aperiodicCrossCorr (X i₁) (Y i₂) τ₂ else 0) =
          if i₁ = ⟨i₂.val + τ₁.natAbs, hi⟩ then
            aperiodicCrossCorr (X ⟨i₂.val + τ₁.natAbs, hi⟩) (Y i₂) τ₂
          else 0 := by
        intro i₁
        by_cases h : i₁ = ⟨i₂.val + τ₁.natAbs, hi⟩
        · subst h
          have heq : (i₂.1 : ℤ) - ((⟨i₂.val + τ₁.natAbs, hi⟩ : Fin N₁).1 : ℤ) = τ₁ := by
            simp only
            omega
          rw [ite_eq_left heq, ite_eq_left rfl]
        · have hne : (i₂.1 : ℤ) - (i₁.1 : ℤ) ≠ τ₁ := by
            intro heq
            apply h
            ext
            simp only
            omega
          rw [ite_eq_right hne, ite_eq_right h]
      rw [Finset.sum_congr rfl (fun i₁ _ ↦ hterm i₁), Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _)]
    · rw [dite_eq_right hi]
      symm
      refine Finset.sum_eq_zero fun i₁ _ ↦ ?_
      have hi₁ : i₁.val < N₁ := i₁.isLt
      exact ite_eq_right (fun heq ↦ by omega)

/-- 2D aperiodic auto-correlation function (2D-AACF)
$\rho_{\mathbf{X}}(\tau_1, \tau_2) := \rho_{\mathbf{X}, \mathbf{X}}(\tau_1, \tau_2)$. -/
def aperiodicAutoCorr2D {N₁ N₂ : ℕ} (X : Matrix (Fin N₁) (Fin N₂) ℂ) (τ₁ τ₂ : ℤ) : ℂ :=
  aperiodicCrossCorr2D X X τ₁ τ₂

/-- Definitional formula for `aperiodicAutoCorr2D`. -/
theorem aperiodicAutoCorr2D_def {N₁ N₂ : ℕ} (X : Matrix (Fin N₁) (Fin N₂) ℂ) (τ₁ τ₂ : ℤ) :
    aperiodicAutoCorr2D X τ₁ τ₂ = aperiodicCrossCorr2D X X τ₁ τ₂ := by rfl

/-- Zero-shift 2D-AACF of a unimodular $N_1 \times N_2$ array equals $N_1 N_2$. -/
theorem aperiodicAutoCorr2D_zero_of_isUnimodular2D {N₁ N₂ : ℕ}
    {X : Matrix (Fin N₁) (Fin N₂) ℂ} (hX : IsUnimodular2D X) :
    aperiodicAutoCorr2D X 0 0 = (N₁ : ℂ) * (N₂ : ℂ) := by
  rw [aperiodicAutoCorr2D_def, aperiodicCrossCorr2D_def, ite_eq_left (le_refl 0)]
  have hrow : ∀ i : Fin N₁,
      (if h : i.val + (0 : ℤ).natAbs < N₁ then
        aperiodicCrossCorr (X i) (X ⟨i.val + (0 : ℤ).natAbs, h⟩) 0
      else 0) = (N₂ : ℂ) := by
    intro i
    simp only [Int.natAbs_zero, add_zero, i.isLt, ↓reduceDIte, Fin.eta]
    exact IsConstantUnitNorm.aperiodicAutoCorr_zero (hX i)
  rw [Finset.sum_congr rfl (fun i _ ↦ hrow i)]
  simp

end AperiodicCorrelation2D

/-! ### Admissible Golay Lengths and Definition 3 (`Is2DZCAQ`) -/

section GolayLengthsAnd2DZCAQ

/-- Admissible binary Golay sequence length $N = 2^\alpha 10^\beta 26^\gamma$ with
$\alpha + \gamma \ge 1 - \beta$ (Section II-A, line 123, and Table I). -/
def IsBinaryGolayLength (N : ℕ) : Prop :=
  ∃ α β γ : ℕ, 1 ≤ α + β + γ ∧ N = 2 ^ α * 10 ^ β * 26 ^ γ

/-- Definitional characterization of `IsBinaryGolayLength`. -/
theorem isBinaryGolayLength_iff (N : ℕ) :
    IsBinaryGolayLength N ↔ ∃ α β γ : ℕ, 1 ≤ α + β + γ ∧ N = 2 ^ α * 10 ^ β * 26 ^ γ := by rfl

/-- Every admissible binary Golay length satisfies $N \ge 2$. -/
theorem IsBinaryGolayLength.two_le {N : ℕ} (h : IsBinaryGolayLength N) : 2 ≤ N := by
  rcases h with ⟨α, β, γ, hsum, rfl⟩
  have h1 : 1 ≤ 2 ^ α := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ 10 ^ β := Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ 26 ^ γ := Nat.one_le_pow _ _ (by omega)
  by_cases hα : 1 ≤ α
  · have h2α : 2 ≤ 2 ^ α :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hα)
    calc
      2 = 2 * 1 * 1 := by norm_num
      _ ≤ 2 ^ α * 10 ^ β * 26 ^ γ := Nat.mul_le_mul (Nat.mul_le_mul h2α h2) h3
  · by_cases hβ : 1 ≤ β
    · have h10β : 10 ≤ 10 ^ β :=
        le_trans (by norm_num : 10 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by omega) hβ)
      calc
        2 ≤ 1 * 10 * 1 := by norm_num
        _ ≤ 2 ^ α * 10 ^ β * 26 ^ γ := Nat.mul_le_mul (Nat.mul_le_mul h1 h10β) h3
    · have hγ : 1 ≤ γ := by omega
      have h26γ : 26 ≤ 26 ^ γ :=
        le_trans (by norm_num : 26 ≤ 26 ^ 1) (Nat.pow_le_pow_right (by omega) hγ)
      calc
        2 ≤ 1 * 1 * 26 := by norm_num
        _ ≤ 2 ^ α * 10 ^ β * 26 ^ γ := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h26γ

/-- Admissible four-phase (complex) Golay sequence length
$N = 2^{a+u} 3^b 5^c 11^d 13^e$ with $u \le c + e$ and $b + d + c + e \le a + 1 + 2u$
(Section II-A, line 123, Craigen–Holzmann–Kharaghani [26], and Table I). -/
def IsComplexGolayLength (N : ℕ) : Prop :=
  ∃ a b c d e u : ℕ,
    u ≤ c + e ∧ b + d + c + e ≤ a + 1 + 2 * u ∧
      N = 2 ^ (a + u) * 3 ^ b * 5 ^ c * 11 ^ d * 13 ^ e

/-- Definitional characterization of `IsComplexGolayLength`. -/
theorem isComplexGolayLength_iff (N : ℕ) :
    IsComplexGolayLength N ↔
      ∃ a b c d e u : ℕ,
        u ≤ c + e ∧ b + d + c + e ≤ a + 1 + 2 * u ∧
          N = 2 ^ (a + u) * 3 ^ b * 5 ^ c * 11 ^ d * 13 ^ e := by rfl

/-- Every admissible binary Golay length $2^\alpha 10^\beta 26^\gamma$ is an admissible complex
Golay length. -/
theorem IsBinaryGolayLength.isComplexGolayLength {N : ℕ} (h : IsBinaryGolayLength N) :
    IsComplexGolayLength N := by
  rcases h with ⟨α, β, γ, _, rfl⟩
  refine ⟨α + β + γ, 0, β, 0, γ, 0, by omega, by omega, ?_⟩
  have h10 : (10 : ℕ) ^ β = 2 ^ β * 5 ^ β := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
  have h26 : (26 : ℕ) ^ γ = 2 ^ γ * 13 ^ γ := by
    rw [show (26 : ℕ) = 2 * 13 by norm_num, mul_pow]
  rw [h10, h26]
  simp only [add_zero, pow_zero, mul_one]
  calc
    2 ^ α * (2 ^ β * 5 ^ β) * (2 ^ γ * 13 ^ γ) =
        (2 ^ α * 2 ^ β * 2 ^ γ) * 5 ^ β * 13 ^ γ := by ring
    _ = 2 ^ (α + β + γ) * 5 ^ β * 13 ^ γ := by rw [← pow_add, ← pow_add]

/-- Definition 3: Four unimodular arrays
$\{\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4\}$ of size $N_1 \times N_2$ form a 2D
$Z$-complementary array quad (2D-ZCAQ) with 2D-ZCZ width $Z_1 \times Z_2$ if their 2D-AACF sum
equals $4 N_1 N_2$ at $(\tau_1, \tau_2) = (0, 0)$ and vanishes for all
$(\tau_1, \tau_2) \neq (0, 0)$ with $\lvert \tau_1 \rvert < Z_1$ and
$\lvert \tau_2 \rvert < Z_2$. -/
def Is2DZCAQ (N₁ N₂ Z₁ Z₂ : ℕ)
    (X₁ X₂ X₃ X₄ : Matrix (Fin N₁) (Fin N₂) ℂ) : Prop :=
  IsUnimodular2D X₁ ∧ IsUnimodular2D X₂ ∧ IsUnimodular2D X₃ ∧ IsUnimodular2D X₄ ∧
    Z₁ ≤ N₁ ∧ Z₂ ≤ N₂ ∧
    aperiodicAutoCorr2D X₁ 0 0 + aperiodicAutoCorr2D X₂ 0 0 +
      aperiodicAutoCorr2D X₃ 0 0 + aperiodicAutoCorr2D X₄ 0 0 =
        4 * (N₁ : ℂ) * (N₂ : ℂ) ∧
    ∀ τ₁ τ₂ : ℤ, |τ₁| < (Z₁ : ℤ) → |τ₂| < (Z₂ : ℤ) → (τ₁, τ₂) ≠ (0, 0) →
      aperiodicAutoCorr2D X₁ τ₁ τ₂ + aperiodicAutoCorr2D X₂ τ₁ τ₂ +
        aperiodicAutoCorr2D X₃ τ₁ τ₂ + aperiodicAutoCorr2D X₄ τ₁ τ₂ = 0

/-- Definitional characterization of `Is2DZCAQ`. -/
theorem is2DZCAQ_iff (N₁ N₂ Z₁ Z₂ : ℕ)
    (X₁ X₂ X₃ X₄ : Matrix (Fin N₁) (Fin N₂) ℂ) :
    Is2DZCAQ N₁ N₂ Z₁ Z₂ X₁ X₂ X₃ X₄ ↔
      IsUnimodular2D X₁ ∧ IsUnimodular2D X₂ ∧ IsUnimodular2D X₃ ∧ IsUnimodular2D X₄ ∧
        Z₁ ≤ N₁ ∧ Z₂ ≤ N₂ ∧
        aperiodicAutoCorr2D X₁ 0 0 + aperiodicAutoCorr2D X₂ 0 0 +
          aperiodicAutoCorr2D X₃ 0 0 + aperiodicAutoCorr2D X₄ 0 0 =
            4 * (N₁ : ℂ) * (N₂ : ℂ) ∧
        ∀ τ₁ τ₂ : ℤ, |τ₁| < (Z₁ : ℤ) → |τ₂| < (Z₂ : ℤ) → (τ₁, τ₂) ≠ (0, 0) →
          aperiodicAutoCorr2D X₁ τ₁ τ₂ + aperiodicAutoCorr2D X₂ τ₁ τ₂ +
            aperiodicAutoCorr2D X₃ τ₁ τ₂ + aperiodicAutoCorr2D X₄ τ₁ τ₂ = 0 := by rfl

end GolayLengthsAnd2DZCAQ

/-! ### Subsection II-B: Column Sequences, IEPR, and Canonical PMEPR -/

section ColumnSequencePMEPR

/-- The $j$-th column sequence $\mathbf{X}_j^T = [X_{0,j}, X_{1,j}, \dots, X_{N_1-1, j}]^T$ of an
$N_1 \times N_2$ array $\mathbf{X}$ (Subsection II-B, line 150). -/
def colSeq {N₁ N₂ : ℕ} (X : Matrix (Fin N₁) (Fin N₂) ℂ) (j : Fin N₂) : Fin N₁ → ℂ :=
  fun i ↦ X i j

/-- Evaluation of `colSeq`. -/
@[simp]
theorem colSeq_apply {N₁ N₂ : ℕ} (X : Matrix (Fin N₁) (Fin N₂) ℂ) (j : Fin N₂) (i : Fin N₁) :
    colSeq X j i = X i j := by rfl

/-- Every column sequence of a unimodular 2D array has constant unit norm. -/
theorem IsUnimodular2D.isConstantUnitNorm_colSeq {N₁ N₂ : ℕ} {X : Matrix (Fin N₁) (Fin N₂) ℂ}
    (hX : IsUnimodular2D X) (j : Fin N₂) : IsConstantUnitNorm (colSeq X j) :=
  fun i ↦ hX i j

/-- Instantaneous envelope power ratio (IEPR)
$P_{\mathbf{c}}(t) = \frac{\lvert S_{\mathbf{c}}(t) \rvert^2}{N_1}$ of a length-$N_1$ sequence
expressed on the canonical `InformationTheory.GolayComplementary.ofdmEnvelope` (Subsection II-B,
eqs. (6)–(7)). -/
noncomputable def iepr {N₁ : ℕ} (f₀ df : ℝ) (c : Fin N₁ → ℂ) (t : ℝ) : ℝ :=
  ‖ofdmEnvelope f₀ df c t‖ ^ 2 / (N₁ : ℝ)

/-- Definitional formula for `iepr`. -/
theorem iepr_def {N₁ : ℕ} (f₀ df : ℝ) (c : Fin N₁ → ℂ) (t : ℝ) :
    iepr f₀ df c t = ‖ofdmEnvelope f₀ df c t‖ ^ 2 / (N₁ : ℝ) := by rfl

/-- For positive subcarrier spacing $\Delta f > 0$, canonical
`InformationTheory.GolayComplementary.pmepr f₀ df c` coincides with the paper's eq. (7) formula
$\sup_{0 \le t \le 1 / \Delta f} P_{\mathbf{c}}(t)$. -/
theorem pmepr_eq_sSup_iepr_Icc {N₁ : ℕ} (f₀ : ℝ) {df : ℝ} (hdf : 0 < df) (c : Fin N₁ → ℂ) :
    pmepr f₀ df c = sSup (iepr f₀ df c '' Set.Icc (0 : ℝ) (1 / df)) := by
  rw [pmepr_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc, iepr_def]
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · exact nonneg_of_mul_nonneg_right ht0 hdf
    · rw [le_div_iff₀ hdf]
      linarith
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨t, mul_nonneg hdf.le ht0, ?_, rfl⟩
    rw [le_div_iff₀ hdf] at ht1
    linarith

/-- Invariance of `iepr` under carrier frequency $f_0$ and rescaling $u = \Delta f \cdot t$. -/
theorem iepr_eq_iepr_zero_one {N₁ : ℕ} (f₀ df : ℝ) (c : Fin N₁ → ℂ) (t : ℝ) :
    iepr f₀ df c t = iepr 0 1 c (df * t) := by
  rw [iepr_def, iepr_def]
  congr 2
  have hfac : ofdmEnvelope f₀ df c t =
      Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (t : ℂ)) *
        ofdmEnvelope 0 1 c (df * t) := by
    rw [ofdmEnvelope_apply, ofdmEnvelope_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have harg : 2 * Real.pi * Complex.I * ((f₀ : ℂ) + ((i.1 : ℝ) : ℂ) * (df : ℂ)) * (t : ℂ) =
        2 * Real.pi * Complex.I * (f₀ : ℂ) * (t : ℂ) +
          2 * Real.pi * Complex.I * ((0 : ℝ) + ((i.1 : ℝ) : ℂ) * (1 : ℝ)) * ((df * t : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, Complex.exp_add]
    ring
  have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * (f₀ : ℂ) * (t : ℂ))‖ = 1 := by
    have h : 2 * Real.pi * Complex.I * (f₀ : ℂ) * (t : ℂ) =
        ((2 * Real.pi * f₀ * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h]
    exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * f₀ * t)
  rw [hfac, norm_mul, hnorm, one_mul]

/-- Carrier-frequency and positive-subcarrier-spacing invariance of
`InformationTheory.GolayComplementary.pmepr`. -/
theorem pmepr_eq_pmepr_zero_one {N₁ : ℕ} (f₀ : ℝ) {df : ℝ} (hdf : 0 < df) (c : Fin N₁ → ℂ) :
    pmepr f₀ df c = pmepr 0 1 c := by
  rw [pmepr_eq_sSup_iepr_Icc f₀ hdf, pmepr_eq_sSup_iepr_Icc 0 zero_lt_one, div_one]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨df * t, ⟨mul_nonneg hdf.le ht0, ?_⟩, (iepr_eq_iepr_zero_one f₀ df c t).symm⟩
    rw [le_div_iff₀ hdf] at ht1
    linarith
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    refine ⟨u / df, ⟨div_nonneg hu0 hdf.le, div_le_div_of_nonneg_right hu1 hdf.le⟩, ?_⟩
    rw [iepr_eq_iepr_zero_one, mul_div_cancel₀ u hdf.ne']

end ColumnSequencePMEPR

/-! ### Subsection II-C: Conjugate-Reversal and Generating Polynomials -/

section GeneratingPolynomials

/-- Conjugate and reverse-ordering $\tilde{\mathbf{x}}$ of a length-$N$ sequence $\mathbf{x}$,
defined by $\tilde{x}_j = \overline{x_{N - 1 - j}}$ (Subsection II-C, line 172). -/
def conjRev {N : ℕ} (x : Fin N → ℂ) : Fin N → ℂ :=
  fun j ↦ star (x ⟨N - 1 - j.val, by omega⟩)

/-- Evaluation of `conjRev`. -/
@[simp]
theorem conjRev_apply {N : ℕ} (x : Fin N → ℂ) (j : Fin N) :
    conjRev x j = star (x ⟨N - 1 - j.val, by omega⟩) := by rfl

/-- Conjugate-reversal is an involution: $\tilde{\tilde{\mathbf{x}}} = \mathbf{x}$. -/
@[simp]
theorem conjRev_conjRev {N : ℕ} (x : Fin N → ℂ) : conjRev (conjRev x) = x := by
  ext j
  simp only [conjRev_apply, star_star]
  congr 1
  ext
  simp only
  omega

/-- Conjugate-reversal preserves constant unit norm. -/
theorem isConstantUnitNorm_conjRev {N : ℕ} {x : Fin N → ℂ} (hx : IsConstantUnitNorm x) :
    IsConstantUnitNorm (conjRev x) := by
  intro j
  rw [conjRev_apply, norm_star]
  exact hx ⟨N - 1 - j.val, by omega⟩

/-- Conjugate-reversal preserves $q$-ary sequence membership for $q \ge 1$. -/
theorem isQarySequence_conjRev {q N : ℕ} (hq : 1 ≤ q) {x : Fin N → ℂ}
    (hx : IsQarySequence q N x) : IsQarySequence q N (conjRev x) := by
  rw [isQarySequence_iff_pow_eq_one hq] at hx ⊢
  intro j
  rw [conjRev_apply, ← star_pow, hx ⟨N - 1 - j.val, by omega⟩, star_one]

/-- Conjugate-reversal preserves the 1D-AACF at every shift $\tau \in \mathbb{Z}$:
$\rho_{\tilde{\mathbf{x}}}(\tau) = \rho_{\mathbf{x}}(\tau)$ (used in Theorem 1, line 193). -/
theorem aperiodicAutoCorr_conjRev {N : ℕ} (x : Fin N → ℂ) (τ : ℤ) :
    aperiodicAutoCorr (conjRev x) τ = aperiodicAutoCorr x τ := by
  rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
    aperiodicCrossCorr_eq_sum_ite, aperiodicCrossCorr_eq_sum_ite]
  let rev : Equiv.Perm (Fin N) :=
    { toFun := fun j ↦ ⟨N - 1 - j.val, by omega⟩
      invFun := fun j ↦ ⟨N - 1 - j.val, by omega⟩
      left_inv := fun j ↦ Fin.ext (by simp only; omega)
      right_inv := fun j ↦ Fin.ext (by simp only; omega) }
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv rev _ _ fun v ↦ ?_
  refine Fintype.sum_equiv rev _ _ fun u ↦ ?_
  have hiff : ((v.1 : ℤ) - (u.1 : ℤ) = τ) ↔ (((rev u).1 : ℤ) - ((rev v).1 : ℤ) = τ) := by
    have hu : u.1 < N := u.isLt
    have hv : v.1 < N := v.isLt
    simp only [rev, Equiv.coe_fn_mk]
    omega
  split_ifs with h1 h2 h2
  · simp only [conjRev_apply, star_star, rev, Equiv.coe_fn_mk]
    exact mul_comm _ _
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- The 1D generating polynomial ($z$-transform)
$x(z) = \sum_{j=0}^{N-1} x_j z^{-j}$ evaluated at $z \in \mathbb{C}$. -/
noncomputable def genPoly1D {N : ℕ} (x : Fin N → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin N, x j * z ^ (-(j.val : ℤ))

/-- Definitional formula for `genPoly1D`. -/
theorem genPoly1D_def {N : ℕ} (x : Fin N → ℂ) (z : ℂ) :
    genPoly1D x z = ∑ j : Fin N, x j * z ^ (-(j.val : ℤ)) := by rfl

/-- The conjugated 1D generating polynomial
$x^*(z) = \sum_{j=0}^{N-1} \overline{x_j} z^{-j}$ evaluated at $z \in \mathbb{C}$. -/
noncomputable def genPolyConj1D {N : ℕ} (x : Fin N → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin N, star (x j) * z ^ (-(j.val : ℤ))

/-- Definitional formula for `genPolyConj1D`. -/
theorem genPolyConj1D_def {N : ℕ} (x : Fin N → ℂ) (z : ℂ) :
    genPolyConj1D x z = ∑ j : Fin N, star (x j) * z ^ (-(j.val : ℤ)) := by rfl

/-- The 1D-AACF generating polynomial
$\rho_{\mathbf{x}}(z) = \sum_{\tau = -(N-1)}^{N-1} \rho_{\mathbf{x}}(\tau) z^{\tau}$
matching $x(z) \cdot x^*(z^{-1})$ (Subsection II-C, line 169). -/
noncomputable def aperiodicAutoCorrPoly1D {N : ℕ} (x : Fin N → ℂ) (z : ℂ) : ℂ :=
  ∑ τ ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
    aperiodicAutoCorr x τ * z ^ τ

/-- Definitional formula for `aperiodicAutoCorrPoly1D`. -/
theorem aperiodicAutoCorrPoly1D_def {N : ℕ} (x : Fin N → ℂ) (z : ℂ) :
    aperiodicAutoCorrPoly1D x z =
      ∑ τ ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
        aperiodicAutoCorr x τ * z ^ τ := by rfl

private lemma sum_aperiodicCrossCorr_zpow_eq_mul {N : ℕ} (x y : Fin N → ℂ) {z : ℂ} (hz : z ≠ 0) :
    (∑ τ ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1), aperiodicCrossCorr x y τ * z ^ τ) =
      genPoly1D x z * genPolyConj1D y z⁻¹ := by
  rw [genPoly1D_def, genPolyConj1D_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hprod :
      (∑ u : Fin N, ∑ v : Fin N,
        x u * z ^ (-(u.val : ℤ)) * (star (y v) * (z⁻¹) ^ (-(v.val : ℤ)))) =
      ∑ uv : Fin N × Fin N,
        x uv.1 * z ^ (-(uv.1.val : ℤ)) * (star (y uv.2) * (z⁻¹) ^ (-(uv.2.val : ℤ))) :=
    (Fintype.sum_prod_type
      (fun uv : Fin N × Fin N ↦
        x uv.1 * z ^ (-(uv.1.val : ℤ)) * (star (y uv.2) * (z⁻¹) ^ (-(uv.2.val : ℤ))))).symm
  rw [hprod]
  have hmaps : ∀ uv ∈ (Finset.univ : Finset (Fin N × Fin N)),
      (uv.2 : ℤ) - (uv.1 : ℤ) ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1) := by
    intro uv _
    simp only [Finset.mem_Icc]
    have h1 : uv.1.val < N := uv.1.isLt
    have h2 : uv.2.val < N := uv.2.isLt
    omega
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin N × Fin N)))
    (t := Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1))
    (g := fun uv : Fin N × Fin N ↦ (uv.2 : ℤ) - (uv.1 : ℤ)) hmaps]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [aperiodicCrossCorr_eq_sum_ite, Finset.sum_mul]
  have hfilter :
      (∑ uv ∈ Finset.univ.filter (fun uv : Fin N × Fin N ↦ (uv.2 : ℤ) - (uv.1 : ℤ) = τ),
        x uv.1 * z ^ (-(uv.1.val : ℤ)) * (star (y uv.2) * (z⁻¹) ^ (-(uv.2.val : ℤ)))) =
      ∑ u : Fin N, ∑ v : Fin N,
        if (v.1 : ℤ) - (u.1 : ℤ) = τ then
          x u * z ^ (-(u.val : ℤ)) * (star (y v) * (z⁻¹) ^ (-(v.val : ℤ)))
        else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [hfilter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with huv
  · have hinv : (z⁻¹) ^ (-(v.val : ℤ)) = z ^ (v.val : ℤ) := by
      rw [inv_zpow, ← zpow_neg, neg_neg]
    have hzpow : z ^ (-(u.val : ℤ)) * z ^ (v.val : ℤ) = z ^ ((v.val : ℤ) - (u.val : ℤ)) := by
      rw [← zpow_add₀ hz]
      congr 1
      omega
    rw [← huv, hinv, ← hzpow]
    ring
  · simp

/-- Generating polynomial identity $\rho_{\mathbf{x}}(z) = x(z) \cdot x^*(z^{-1})$ for $z \neq 0$
(Subsection II-C, line 169). -/
theorem aperiodicAutoCorrPoly1D_eq_mul {N : ℕ} (x : Fin N → ℂ) {z : ℂ} (hz : z ≠ 0) :
    aperiodicAutoCorrPoly1D x z = genPoly1D x z * genPolyConj1D x z⁻¹ :=
  sum_aperiodicCrossCorr_zpow_eq_mul x x hz

/-- Conjugate-reversal leaves the 1D-AACF generating polynomial invariant:
$\rho_{\tilde{\mathbf{x}}}(z) = \rho_{\mathbf{x}}(z)$ (Theorem 1 proof, line 193). -/
@[simp]
theorem aperiodicAutoCorrPoly1D_conjRev {N : ℕ} (x : Fin N → ℂ) (z : ℂ) :
    aperiodicAutoCorrPoly1D (conjRev x) z = aperiodicAutoCorrPoly1D x z := by
  simp only [aperiodicAutoCorrPoly1D_def, aperiodicAutoCorr_conjRev]

/-- Polynomial characterization of a unimodular $(N, Z)$-ZCP with $1 \le Z \le N$ (repaired
positive-exponent form of Section II-C eq. (10), `2D-ZCAQ.tex:171`, and Theorem 1 proof eq. (13),
`2D-ZCAQ.tex:192`):
$\rho_{\mathbf{x}}(z) + \rho_{\mathbf{y}}(z) = 2N + \sum_{Z \le \lvert \tau \rvert < N}
(\rho_{\mathbf{x}}(\tau) + \rho_{\mathbf{y}}(\tau)) z^\tau$. -/
theorem aperiodicAutoCorrPoly1D_add_of_isZCP {N Z : ℕ} (hZ : 1 ≤ Z) (hZN : Z ≤ N)
    {x y : Fin N → ℂ} (hx : IsConstantUnitNorm x) (hy : IsConstantUnitNorm y)
    (hxy : InformationTheory.IsZComplementaryPair N Z x y) (z : ℂ) :
    aperiodicAutoCorrPoly1D x z + aperiodicAutoCorrPoly1D y z =
      2 * (N : ℂ) +
        ∑ τ ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).filter (fun τ : ℤ ↦ (Z : ℤ) ≤ |τ|),
          (aperiodicAutoCorr x τ + aperiodicAutoCorr y τ) * z ^ τ := by
  have hN : 1 ≤ N := le_trans hZ hZN
  have hzcz := (isZComplementaryPair_iff_golay x y).mp hxy
  rw [aperiodicAutoCorrPoly1D_def, aperiodicAutoCorrPoly1D_def, ← Finset.sum_add_distrib]
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [← Finset.add_sum_erase _ _ h0mem]
  have h0 : aperiodicAutoCorr x 0 * z ^ (0 : ℤ) + aperiodicAutoCorr y 0 * z ^ (0 : ℤ) =
      2 * (N : ℂ) := by
    rw [hx.aperiodicAutoCorr_zero, hy.aperiodicAutoCorr_zero, zpow_zero, mul_one, two_mul]
  rw [h0]
  congr 1
  rw [Finset.sum_filter]
  have hterm : ∀ τ ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).erase 0,
      aperiodicAutoCorr x τ * z ^ τ + aperiodicAutoCorr y τ * z ^ τ =
        if (Z : ℤ) ≤ |τ| then
          (aperiodicAutoCorr x τ + aperiodicAutoCorr y τ) * z ^ τ
        else 0 := by
    intro τ hτ
    simp only [Finset.mem_erase, Finset.mem_Icc] at hτ
    rw [← add_mul]
    by_cases hZτ : (Z : ℤ) ≤ |τ|
    · rw [ite_eq_left hZτ]
    · rw [ite_eq_right hZτ, hzcz τ (abs_pos.mpr hτ.1) (by omega), zero_mul]
  rw [Finset.sum_congr rfl hterm]
  have hZ0 : ¬ ((Z : ℤ) ≤ |(0 : ℤ)|) := by
    simp only [abs_zero]
    omega
  rw [← Finset.add_sum_erase (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)) _ h0mem,
    ite_eq_right hZ0, zero_add]

/-- For real-valued $(N, Z)$-ZCPs (such as binary ZCPs), conjugate symmetry gives
$\rho_{\mathbf{x}}(-\tau) = \rho_{\mathbf{x}}(\tau)$, so the literal $z^{-\tau}$ sum in
eq. (10) (`2D-ZCAQ.tex:171`) agrees with the $z^{+\tau}$ sum. -/
theorem aperiodicAutoCorrPoly1D_add_neg_exp_of_real {N Z : ℕ} (hZ : 1 ≤ Z) (hZN : Z ≤ N)
    {x y : Fin N → ℂ} (hx : IsConstantUnitNorm x) (hy : IsConstantUnitNorm y)
    (hxR : ∀ j : Fin N, star (x j) = x j) (hyR : ∀ j : Fin N, star (y j) = y j)
    (hxy : InformationTheory.IsZComplementaryPair N Z x y) (z : ℂ) :
    aperiodicAutoCorrPoly1D x z + aperiodicAutoCorrPoly1D y z =
      2 * (N : ℂ) +
        ∑ τ ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).filter (fun τ : ℤ ↦ (Z : ℤ) ≤ |τ|),
          (aperiodicAutoCorr x τ + aperiodicAutoCorr y τ) * z ^ (-τ) := by
  rw [aperiodicAutoCorrPoly1D_add_of_isZCP hZ hZN hx hy hxy z]
  congr 1
  have hstar_auto : ∀ (u : Fin N → ℂ), (∀ j, star (u j) = u j) →
      ∀ τ : ℤ, aperiodicAutoCorr u (-τ) = aperiodicAutoCorr u τ := by
    intro u huR τ
    rw [aperiodicAutoCorr_neg, aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_ite, star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [star_mul', star_star, huR i, huR j, mul_comm]
    · exact star_zero ℂ
  refine Finset.sum_bij (fun τ _ ↦ -τ)
    (fun τ hτ ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc, abs_neg] at hτ ⊢
      exact ⟨⟨by omega, by omega⟩, hτ.2⟩)
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun τ hτ ↦ ⟨-τ, by
      simp only [Finset.mem_filter, Finset.mem_Icc, abs_neg] at hτ ⊢
      exact ⟨⟨by omega, by omega⟩, hτ.2⟩, neg_neg τ⟩)
    (fun τ _ ↦ ?_)
  rw [hstar_auto x hxR τ, hstar_auto y hyR τ, neg_neg]

/-- Polynomial characterization of a unimodular length-$N$ 1D-GCP with $N \ge 1$ (Theorem 1 proof,
eq. (12), `2D-ZCAQ.tex:191`): $\rho_{\mathbf{x}}(z) + \rho_{\mathbf{y}}(z) = 2N$. -/
theorem aperiodicAutoCorrPoly1D_add_of_isGCP {N : ℕ} (hN : 1 ≤ N)
    {x y : Fin N → ℂ} (hx : IsConstantUnitNorm x) (hy : IsConstantUnitNorm y)
    (hxy : IsGolayComplementaryPair x y) (z : ℂ) :
    aperiodicAutoCorrPoly1D x z + aperiodicAutoCorrPoly1D y z = 2 * (N : ℂ) := by
  have hZCP : InformationTheory.IsZComplementaryPair N N x y :=
    (isZComplementaryPair_self_iff_golay N x y).mpr hxy
  rw [aperiodicAutoCorrPoly1D_add_of_isZCP hN (le_refl N) hx hy hZCP z]
  have hempty :
      ((Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).filter (fun τ : ℤ ↦ (N : ℤ) ≤ |τ|)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro τ hτ
    simp only [Finset.mem_Icc] at hτ
    rcases le_total 0 τ with hpos | hneg
    · rw [abs_of_nonneg hpos]
      omega
    · rw [abs_of_nonpos hneg]
      omega
  rw [hempty, Finset.sum_empty, add_zero]

/-- **Errata counterexample** (`2D-ZCAQ.tex:171, 192`, `arXiv:2308.06690v1`):
On the four-phase $(4, 2)$-ZCP $\mathbf{a} = [1, 1, i, i]$, $\mathbf{b} = [1, -1, i, -i]$ at
$z = 2$, the product $a(z) a^*(z^{-1}) + b(z) b^*(z^{-1}) = 8 - 15i$ disagrees with the literal
$z^{-\tau}$ expression $2 \cdot 4 + \sum_{2 \le |\tau| < 4} (\rho_{\mathbf{a}}(\tau) +
\rho_{\mathbf{b}}(\tau)) z^{-\tau} = 8 + 15i$, confirming that eqs. (10) and (13) require
$z^{+\tau}$ for general complex (non-real) ZCPs. -/
theorem counterexample_zcp_genPoly_neg_exp :
    ∃ (a b : Fin 4 → ℂ),
      IsQarySequence 4 4 a ∧ IsQarySequence 4 4 b ∧
      IsConstantUnitNorm a ∧ IsConstantUnitNorm b ∧
      InformationTheory.IsZComplementaryPair 4 2 a b ∧
      ∃ z : ℂ, z ≠ 0 ∧
        genPoly1D a z * genPolyConj1D a z⁻¹ + genPoly1D b z * genPolyConj1D b z⁻¹ ≠
          2 * (4 : ℂ) +
            ∑ τ ∈ (Finset.Icc (-(4 : ℤ) + 1) ((4 : ℤ) - 1)).filter (fun τ : ℤ ↦ (2 : ℤ) ≤ |τ|),
              (aperiodicAutoCorr a τ + aperiodicAutoCorr b τ) * z ^ (-τ) := by
  let a : Fin 4 → ℂ := ![1, 1, Complex.I, Complex.I]
  let b : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]
    norm_num
  have haQ : IsQarySequence 4 4 a := by
    rw [isQarySequence_iff_pow_eq_one (by omega)]
    intro j
    fin_cases j <;> simp [a, hI4]
  have hbQ : IsQarySequence 4 4 b := by
    rw [isQarySequence_iff_pow_eq_one (by omega)]
    intro j
    fin_cases j
    · simp [b]
    · norm_num [b]
    · simp [b, hI4]
    · change (-Complex.I) ^ 4 = 1
      rw [neg_pow, hI4]
      norm_num
  have habZCP : InformationTheory.IsZComplementaryPair 4 2 a b := by
    refine isZComplementaryPair_of_pos_golay fun τ h0 hlt ↦ ?_
    have hτ : τ = 1 := by omega
    subst hτ
    rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega),
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
    simp [Fin.sum_univ_three, a, b]
    ring
  refine ⟨a, b, haQ, hbQ, haQ.isConstantUnitNorm, hbQ.isConstantUnitNorm, habZCP,
    2, by norm_num, ?_⟩
  rw [← aperiodicAutoCorrPoly1D_eq_mul a (by norm_num),
    ← aperiodicAutoCorrPoly1D_eq_mul b (by norm_num),
    aperiodicAutoCorrPoly1D_add_of_isZCP (by omega) (by omega)
      haQ.isConstantUnitNorm hbQ.isConstantUnitNorm habZCP 2]
  have hfilt :
      ((Finset.Icc (-((4 : ℕ) : ℤ) + 1) (((4 : ℕ) : ℤ) - 1)).filter
        (fun τ : ℤ ↦ ((2 : ℕ) : ℤ) ≤ |τ|)) = {-3, -2, 2, 3} := by decide
  have h2 : aperiodicAutoCorr a 2 + aperiodicAutoCorr b 2 = -4 * Complex.I := by
    rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega),
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
    simp [Fin.sum_univ_two, a, b]
    ring
  have hm2 : aperiodicAutoCorr a (-2) + aperiodicAutoCorr b (-2) = 4 * Complex.I := by
    have h := congrArg star h2
    rw [star_add, ← aperiodicAutoCorr_neg, ← aperiodicAutoCorr_neg] at h
    simpa using h
  have h3 : aperiodicAutoCorr a 3 + aperiodicAutoCorr b 3 = 0 := by
    rw [aperiodicAutoCorr_apply, aperiodicAutoCorr_apply,
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega),
      aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
    simp [a, b]
  have hm3 : aperiodicAutoCorr a (-3) + aperiodicAutoCorr b (-3) = 0 := by
    have h := congrArg star h3
    rw [star_add, ← aperiodicAutoCorr_neg, ← aperiodicAutoCorr_neg] at h
    simpa using h
  have hfilt' :
      ((Finset.Icc (-(4 : ℤ) + 1) ((4 : ℤ) - 1)).filter (fun τ : ℤ ↦ (2 : ℤ) ≤ |τ|)) =
        {-3, -2, 2, 3} := hfilt
  rw [hfilt, hfilt']
  intro heq
  simp only [Finset.sum_insert (by decide : (-3 : ℤ) ∉ ({-2, 2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)),
    Finset.sum_singleton, h2, hm2, h3, hm3] at heq
  have him := congrArg Complex.im heq
  norm_num at him

/-- The 2D generating polynomial (2D $z$-transform)
$X(z_1, z_2) = \sum_{i=0}^{N_1-1} \sum_{j=0}^{N_2-1} x_{i,j} z_1^{-i} z_2^{-j}$
(`\label{array:z:domain}`, eq. (8) of `arXiv:2308.06690v1`). -/
noncomputable def genPoly2D {N₁ N₂ : ℕ} (X : Matrix (Fin N₁) (Fin N₂) ℂ) (z₁ z₂ : ℂ) : ℂ :=
  ∑ i : Fin N₁, ∑ j : Fin N₂, X i j * z₁ ^ (-(i.val : ℤ)) * z₂ ^ (-(j.val : ℤ))

/-- Definitional formula for `genPoly2D`. -/
theorem genPoly2D_def {N₁ N₂ : ℕ} (X : Matrix (Fin N₁) (Fin N₂) ℂ) (z₁ z₂ : ℂ) :
    genPoly2D X z₁ z₂ =
      ∑ i : Fin N₁, ∑ j : Fin N₂, X i j * z₁ ^ (-(i.val : ℤ)) * z₂ ^ (-(j.val : ℤ)) := by rfl

/-- The conjugated 2D generating polynomial
$X^*(z_1, z_2) = \sum_{i=0}^{N_1-1} \sum_{j=0}^{N_2-1} \overline{x_{i,j}} z_1^{-i} z_2^{-j}$. -/
noncomputable def genPolyConj2D {N₁ N₂ : ℕ} (X : Matrix (Fin N₁) (Fin N₂) ℂ) (z₁ z₂ : ℂ) : ℂ :=
  ∑ i : Fin N₁, ∑ j : Fin N₂, star (X i j) * z₁ ^ (-(i.val : ℤ)) * z₂ ^ (-(j.val : ℤ))

/-- Definitional formula for `genPolyConj2D`. -/
theorem genPolyConj2D_def {N₁ N₂ : ℕ} (X : Matrix (Fin N₁) (Fin N₂) ℂ) (z₁ z₂ : ℂ) :
    genPolyConj2D X z₁ z₂ =
      ∑ i : Fin N₁, ∑ j : Fin N₂, star (X i j) * z₁ ^ (-(i.val : ℤ)) * z₂ ^ (-(j.val : ℤ)) := by
  rfl

/-- The 2D-AACF generating polynomial
$\rho_{\mathbf{X}}(z_1, z_2) = \sum_{\tau_1, \tau_2} \rho_{\mathbf{X}}(\tau_1, \tau_2)
z_1^{\tau_1} z_2^{\tau_2}$ matching $X(z_1, z_2) X^*(z_1^{-1}, z_2^{-1})$ (Subsection II-C,
eq. (9)). -/
noncomputable def aperiodicAutoCorrPoly2D {N₁ N₂ : ℕ} (X : Matrix (Fin N₁) (Fin N₂) ℂ)
    (z₁ z₂ : ℂ) : ℂ :=
  ∑ τ₁ ∈ Finset.Icc (-(N₁ : ℤ) + 1) ((N₁ : ℤ) - 1),
    ∑ τ₂ ∈ Finset.Icc (-(N₂ : ℤ) + 1) ((N₂ : ℤ) - 1),
      aperiodicAutoCorr2D X τ₁ τ₂ * z₁ ^ τ₁ * z₂ ^ τ₂

/-- Definitional formula for `aperiodicAutoCorrPoly2D`. -/
theorem aperiodicAutoCorrPoly2D_def {N₁ N₂ : ℕ} (X : Matrix (Fin N₁) (Fin N₂) ℂ)
    (z₁ z₂ : ℂ) :
    aperiodicAutoCorrPoly2D X z₁ z₂ =
      ∑ τ₁ ∈ Finset.Icc (-(N₁ : ℤ) + 1) ((N₁ : ℤ) - 1),
        ∑ τ₂ ∈ Finset.Icc (-(N₂ : ℤ) + 1) ((N₂ : ℤ) - 1),
          aperiodicAutoCorr2D X τ₁ τ₂ * z₁ ^ τ₁ * z₂ ^ τ₂ := by rfl

/-- 2D generating polynomial identity
$\rho_{\mathbf{X}}(z_1, z_2) = X(z_1, z_2) \cdot X^*(z_1^{-1}, z_2^{-1})$ for
$z_1 \neq 0, z_2 \neq 0$ (Subsection II-C, eq. (9)). -/
theorem aperiodicAutoCorrPoly2D_eq_mul {N₁ N₂ : ℕ} (X : Matrix (Fin N₁) (Fin N₂) ℂ)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    aperiodicAutoCorrPoly2D X z₁ z₂ =
      genPoly2D X z₁ z₂ * genPolyConj2D X z₁⁻¹ z₂⁻¹ := by
  rw [aperiodicAutoCorrPoly2D_def]
  have h1 : ∀ τ₁ ∈ Finset.Icc (-(N₁ : ℤ) + 1) ((N₁ : ℤ) - 1),
      (∑ τ₂ ∈ Finset.Icc (-(N₂ : ℤ) + 1) ((N₂ : ℤ) - 1),
        aperiodicAutoCorr2D X τ₁ τ₂ * z₁ ^ τ₁ * z₂ ^ τ₂) =
      ∑ ii ∈ Finset.univ.filter (fun ii : Fin N₁ × Fin N₁ ↦ (ii.2 : ℤ) - (ii.1 : ℤ) = τ₁),
        (genPoly1D (X ii.1) z₂ * z₁ ^ (-(ii.1.val : ℤ))) *
          (genPolyConj1D (X ii.2) z₂⁻¹ * (z₁⁻¹) ^ (-(ii.2.val : ℤ))) := by
    intro τ₁ _
    have hinner : ∀ τ₂ ∈ Finset.Icc (-(N₂ : ℤ) + 1) ((N₂ : ℤ) - 1),
        aperiodicAutoCorr2D X τ₁ τ₂ * z₁ ^ τ₁ * z₂ ^ τ₂ =
        ∑ ii ∈ Finset.univ.filter (fun ii : Fin N₁ × Fin N₁ ↦ (ii.2 : ℤ) - (ii.1 : ℤ) = τ₁),
          (aperiodicCrossCorr (X ii.1) (X ii.2) τ₂ * z₂ ^ τ₂) * z₁ ^ τ₁ := by
      intro τ₂ _
      rw [aperiodicAutoCorr2D_def, aperiodicCrossCorr2D_eq_sum_ite, Finset.sum_filter,
        Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      split_ifs
      · ring
      · simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ii hii ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hii
    have hinv : (z₁⁻¹) ^ (-(ii.2.val : ℤ)) = z₁ ^ (ii.2.val : ℤ) := by
      rw [inv_zpow, ← zpow_neg, neg_neg]
    rw [← Finset.sum_mul, sum_aperiodicCrossCorr_zpow_eq_mul (X ii.1) (X ii.2) hz₂, ← hii, hinv]
    have hzpow : z₁ ^ (-(ii.1.val : ℤ)) * z₁ ^ (ii.2.val : ℤ) =
        z₁ ^ ((ii.2.val : ℤ) - (ii.1.val : ℤ)) := by
      rw [← zpow_add₀ hz₁]
      congr 1
      omega
    rw [← hzpow]
    ring
  rw [Finset.sum_congr rfl h1]
  have hmaps₁ : ∀ ii ∈ (Finset.univ : Finset (Fin N₁ × Fin N₁)),
      (ii.2 : ℤ) - (ii.1 : ℤ) ∈ Finset.Icc (-(N₁ : ℤ) + 1) ((N₁ : ℤ) - 1) := by
    intro ii _
    simp only [Finset.mem_Icc]
    have h1' : ii.1.val < N₁ := ii.1.isLt
    have h2' : ii.2.val < N₁ := ii.2.isLt
    omega
  rw [Finset.sum_fiberwise_of_maps_to hmaps₁, Fintype.sum_prod_type]
  have hgen1 : genPoly2D X z₁ z₂ =
      ∑ i : Fin N₁, genPoly1D (X i) z₂ * z₁ ^ (-(i.val : ℤ)) := by
    rw [genPoly2D_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [genPoly1D_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hgen2 : genPolyConj2D X z₁⁻¹ z₂⁻¹ =
      ∑ i : Fin N₁, genPolyConj1D (X i) z₂⁻¹ * (z₁⁻¹) ^ (-(i.val : ℤ)) := by
    rw [genPolyConj2D_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [genPolyConj1D_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hgen1, hgen2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]

end GeneratingPolynomials

end Papers.arxiv_2308_06690
