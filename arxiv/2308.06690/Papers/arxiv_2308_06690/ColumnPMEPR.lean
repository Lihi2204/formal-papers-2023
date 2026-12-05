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

public import Papers.arxiv_2308_06690.Construction

/-!
# The Column Sequence PMEPR Values of 2D $Z$-Complementary Array Quads

This module formalizes Section IV of Shibsankar Das, Adrish
Banerjee, and Udaya Parampalli, *"Two-Dimensional $Z$-Complementary Array Quads with Low Column
Sequence PMEPRs"* (`arXiv:2308.06690v1`), directly on the canonical carrier
`InformationTheory.GolayComplementary.pmepr f₀ df` for arbitrary carrier frequency
$f_0 \in \mathbb{R}$ and subcarrier spacing $\Delta f \in \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2308_06690.pmepr_any_pair`, `Papers.arxiv_2308_06690.pmepr_any_pair_right`:
  the sequence-pair autocorrelation PMEPR bound
  $\mathrm{PMEPR}(\mathbf{p}) \le 2 + \frac{2}{L} \sum_{\tau=1}^{L-1}
  \lvert \rho_{\mathbf{p}}(\tau) + \rho_{\mathbf{q}}(\tau) \rvert$ (`\label{PMEPR:any:pair}`,
  eq. (15)).
- `Papers.arxiv_2308_06690.colSeq_constructedArray1`,
  `Papers.arxiv_2308_06690.colSeq_constructedArray2`,
  `Papers.arxiv_2308_06690.colSeq_constructedArray3`,
  `Papers.arxiv_2308_06690.colSeq_constructedArray4`,
  `Papers.arxiv_2308_06690.iepr_colSeq_constructedArrays`,
  `Papers.arxiv_2308_06690.pmepr_colSeq_constructedArrays`: explicit column sequence
  representations (eqs. (17)–(18)) and IEPR/PMEPR equality across columns of
  $(\mathbf{X}_1, \mathbf{X}_3)$ and $(\mathbf{X}_2, \mathbf{X}_4)$.
- `Papers.arxiv_2308_06690.th_PMEPR`, `Papers.arxiv_2308_06690.th_PMEPR_zcz`:
  Theorem 2
  and Remark 2, bounding `pmepr f₀ df` of every column sequence of all four constructed arrays by
  $2 + \frac{2}{L} \sum_{\tau=1}^{L-1} \lvert \rho_{\mathbf{a}}(\tau) +
  \rho_{\mathbf{b}}(\tau) \rvert$.
- `Papers.arxiv_2308_06690.IsLiuParampalliGuanZCP`,
  `Papers.arxiv_2308_06690.prop_pmepr_3_33`: Proposition 1, proving column sequence PMEPR
  $\le 2 + \frac{4}{3} = \frac{10}{3}$ ($\approx 3.33$) for Liu–Parampalli–Guan [9, Th. 3] seed
  $(2^{n+1}+2^n, 2^{n+1})$-ZCPs.
- `Papers.arxiv_2308_06690.IsAdhikaryEtAlZCP`,
  `Papers.arxiv_2308_06690.prop_pmepr_4`: Proposition 2, proving
  column sequence PMEPR $< 4$ for Adhikary–Majhi–Liu–Guan [14] seed $(2N_0+2, 3N_0/2+1)$-ZCPs.
- `Papers.arxiv_2308_06690.IsXieSunZCP`,
  `Papers.arxiv_2308_06690.prop_pmepr_3_714`: Proposition 3 (lines 392–410), proving column
  sequence PMEPR $\le 2 + \frac{12}{7} = \frac{26}{7}$ ($\approx 3.714$) for Xie–Sun [13, Th. 1]
  seed $(2^{n+3}+2^{n+2}+2^{n+1}, 2^{n+3})$-ZCPs.

## Source correspondence

- `2D-ZCAQ.tex`:
  - Section IV (`\label{sec:PMEPR:2D-ZCAQs}`, lines 271–425):
    - `\label{PMEPR:any:pair}` (eq. (15)): `pmepr_any_pair`, `pmepr_any_pair_right`.
    - Theorem 2 (`\label{th:PMEPR}`,
      eqs. (16)–(20)) and Remark 2 (line 318): `colSeq_constructedArray1`,
      `colSeq_constructedArray2`, `colSeq_constructedArray3`, `colSeq_constructedArray4`,
      `th_PMEPR`, `th_PMEPR_zcz`.
    - Proposition 1 (`\label{prop:pmepr:3.33}`, eqs. (21)–(22)):
      `IsLiuParampalliGuanZCP`, `IsLiuParampalliGuanZCP.isZCP`, `prop_pmepr_3_33`.
    - Proposition 2 (`\label{prop:pmepr:4}`, eqs. (24)–(25)):
      `IsAdhikaryEtAlZCP`, `IsAdhikaryEtAlZCP.isZCP`, `prop_pmepr_4`.
    - Proposition 3 (lines 392–410, eqs. (27)–(28)):
      `IsXieSunZCP`, `IsXieSunZCP.isZCP`, `prop_pmepr_3_714`.
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2308_06690

/-! ### Pair Autocorrelation PMEPR Bound (`\label{PMEPR:any:pair}`, Eq. (15)) -/

section PairPMEPRBound

/-- Pointwise OFDM envelope-power sum bound for any unimodular sequence pair
$(\mathbf{p}, \mathbf{q})$ of length $L \ge 1$ at arbitrary $(f_0, \Delta f, t)$:
$\lvert S_{\mathbf{p}}(t) \rvert^2 + \lvert S_{\mathbf{q}}(t) \rvert^2 \le
2L + 2 \sum_{\tau=1}^{L-1} \lvert \rho_{\mathbf{p}}(\tau) + \rho_{\mathbf{q}}(\tau) \rvert$. -/
theorem norm_sq_ofdmEnvelope_add_le {L : ℕ} (hL : 1 ≤ L) (f₀ df : ℝ)
    {p q : Fin L → ℂ} (hp : IsConstantUnitNorm p) (hq : IsConstantUnitNorm q) (t : ℝ) :
    ‖ofdmEnvelope f₀ df p t‖ ^ 2 + ‖ofdmEnvelope f₀ df q t‖ ^ 2 ≤
      2 * (L : ℝ) +
        2 * ∑ τ ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - 1),
          ‖aperiodicAutoCorr p τ + aperiodicAutoCorr q τ‖ := by
  have hnonneg : 0 ≤ ‖ofdmEnvelope f₀ df p t‖ ^ 2 + ‖ofdmEnvelope f₀ df q t‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC : ((‖ofdmEnvelope f₀ df p t‖ ^ 2 + ‖ofdmEnvelope f₀ df q t‖ ^ 2 : ℝ) : ℂ) =
      2 * (L : ℂ) +
        ∑ τ ∈ (Finset.Ioo (-(L : ℤ)) (L : ℤ)).erase 0,
          (aperiodicAutoCorr p τ + aperiodicAutoCorr q τ) *
            Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (df : ℂ) * (t : ℂ)) := by
    rw [Complex.ofReal_add, norm_sq_ofdmEnvelope_eq f₀ df p t, norm_sq_ofdmEnvelope_eq f₀ df q t,
      hp.aperiodicAutoCorr_zero, hq.aperiodicAutoCorr_zero]
    have hsum :
        (∑ τ ∈ (Finset.Ioo (-(L : ℤ)) (L : ℤ)).erase 0,
          aperiodicAutoCorr p τ *
            Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (df : ℂ) * (t : ℂ))) +
        (∑ τ ∈ (Finset.Ioo (-(L : ℤ)) (L : ℤ)).erase 0,
          aperiodicAutoCorr q τ *
            Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (df : ℂ) * (t : ℂ))) =
        ∑ τ ∈ (Finset.Ioo (-(L : ℤ)) (L : ℤ)).erase 0,
          (aperiodicAutoCorr p τ + aperiodicAutoCorr q τ) *
            Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (df : ℂ) * (t : ℂ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ by ring
    linear_combination hsum
  have hnorm : ‖ofdmEnvelope f₀ df p t‖ ^ 2 + ‖ofdmEnvelope f₀ df q t‖ ^ 2 =
      ‖((‖ofdmEnvelope f₀ df p t‖ ^ 2 + ‖ofdmEnvelope f₀ df q t‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_of_nonneg hnonneg]
  have hle1 : ‖ofdmEnvelope f₀ df p t‖ ^ 2 + ‖ofdmEnvelope f₀ df q t‖ ^ 2 ≤
      2 * (L : ℝ) +
        ∑ τ ∈ (Finset.Ioo (-(L : ℤ)) (L : ℤ)).erase 0,
          ‖aperiodicAutoCorr p τ + aperiodicAutoCorr q τ‖ := by
    rw [hnorm, hC]
    refine (norm_add_le _ _).trans ?_
    have h2L : ‖2 * (L : ℂ)‖ = 2 * (L : ℝ) := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    rw [h2L]
    gcongr
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
    have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (τ : ℂ) * (df : ℂ) * (t : ℂ))‖ = 1 := by
      have harg : -2 * Real.pi * Complex.I * (τ : ℂ) * (df : ℂ) * (t : ℂ) =
          ((-2 * Real.pi * (τ : ℝ) * df * t : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg]
      exact Complex.norm_exp_ofReal_mul_I (-2 * Real.pi * (τ : ℝ) * df * t)
    rw [norm_mul, hexp, mul_one]
  have hsplit : (Finset.Ioo (-(L : ℤ)) (L : ℤ)).erase 0 =
      Finset.Icc (-(L : ℤ) + 1) (-1) ∪ Finset.Icc (1 : ℤ) ((L : ℤ) - 1) := by
    ext τ
    simp only [Finset.mem_erase, Finset.mem_Ioo, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc (-(L : ℤ) + 1) (-1)) (Finset.Icc (1 : ℤ) ((L : ℤ) - 1)) := by
    rw [Finset.disjoint_left]
    intro τ h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have hnegSum :
      (∑ τ ∈ Finset.Icc (-(L : ℤ) + 1) (-1),
        ‖aperiodicAutoCorr p τ + aperiodicAutoCorr q τ‖) =
      ∑ τ ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - 1),
        ‖aperiodicAutoCorr p τ + aperiodicAutoCorr q τ‖ := by
    refine Finset.sum_bij (fun τ _ ↦ -τ)
      (fun τ hτ ↦ by simp only [Finset.mem_Icc] at hτ ⊢; omega)
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun τ hτ ↦ ⟨-τ, by simp only [Finset.mem_Icc] at hτ ⊢; omega, neg_neg τ⟩)
      (fun τ _ ↦ ?_)
    have hsym : aperiodicAutoCorr p τ + aperiodicAutoCorr q τ =
        star (aperiodicAutoCorr p (-τ) + aperiodicAutoCorr q (-τ)) := by
      rw [star_add, ← aperiodicAutoCorr_neg, ← aperiodicAutoCorr_neg, neg_neg]
    rw [hsym, norm_star]
  rw [hsplit, Finset.sum_union hdisj, hnegSum, ← two_mul] at hle1
  exact hle1

/-- Equation (15) (`\label{PMEPR:any:pair}`, Section IV, line 276):
For any unimodular sequence pair $(\mathbf{p}, \mathbf{q})$ of length $L \ge 1$ and arbitrary
carrier frequency $f_0 \in \mathbb{R}$ and subcarrier spacing $\Delta f \in \mathbb{R}$,
$\mathrm{PMEPR}(\mathbf{p}) \le 2 + \frac{2}{L} \sum_{\tau=1}^{L-1}
\lvert \rho_{\mathbf{p}}(\tau) + \rho_{\mathbf{q}}(\tau) \rvert$. -/
theorem pmepr_any_pair {L : ℕ} (hL : 1 ≤ L) (f₀ df : ℝ) {p q : Fin L → ℂ}
    (hp : IsConstantUnitNorm p) (hq : IsConstantUnitNorm q) :
    pmepr f₀ df p ≤
      2 + 2 / (L : ℝ) *
        ∑ τ ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - 1),
          ‖aperiodicAutoCorr p τ + aperiodicAutoCorr q τ‖ := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  rw [pmepr_def]
  refine csSup_le ⟨‖ofdmEnvelope f₀ df p 0‖ ^ 2 / (L : ℝ), 0, by simp, by simp, rfl⟩ ?_
  rintro _ ⟨t, _, _, rfl⟩
  have hpt := norm_sq_ofdmEnvelope_add_le hL f₀ df hp hq t
  have hle : ‖ofdmEnvelope f₀ df p t‖ ^ 2 ≤
      2 * (L : ℝ) +
        2 * ∑ τ ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - 1),
          ‖aperiodicAutoCorr p τ + aperiodicAutoCorr q τ‖ :=
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) hpt
  rw [div_le_iff₀ hLpos]
  have hmul :
      (2 + 2 / (L : ℝ) *
        ∑ τ ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - 1),
          ‖aperiodicAutoCorr p τ + aperiodicAutoCorr q τ‖) * (L : ℝ) =
      2 * (L : ℝ) +
        2 * ∑ τ ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - 1),
          ‖aperiodicAutoCorr p τ + aperiodicAutoCorr q τ‖ := by
    field_simp [hLne]
  linarith

/-- Symmetric pair PMEPR bound for the second sequence $\mathbf{q}$ in a unimodular pair
$(\mathbf{p}, \mathbf{q})$. -/
theorem pmepr_any_pair_right {L : ℕ} (hL : 1 ≤ L) (f₀ df : ℝ) {p q : Fin L → ℂ}
    (hp : IsConstantUnitNorm p) (hq : IsConstantUnitNorm q) :
    pmepr f₀ df q ≤
      2 + 2 / (L : ℝ) *
        ∑ τ ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - 1),
          ‖aperiodicAutoCorr p τ + aperiodicAutoCorr q τ‖ := by
  have h := pmepr_any_pair hL f₀ df hq hp
  have hcomm :
      (∑ τ ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - 1),
        ‖aperiodicAutoCorr q τ + aperiodicAutoCorr p τ‖) =
      ∑ τ ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - 1),
        ‖aperiodicAutoCorr p τ + aperiodicAutoCorr q τ‖ := by
    refine Finset.sum_congr rfl fun τ _ ↦ by rw [add_comm]
  rw [← hcomm]
  exact h

end PairPMEPRBound

/-! ### Column Sequences of the Constructed 2D-ZCAQ and Theorem 2 -/

section Theorem2ColumnPMEPR

/-- The $j$-th column sequence $X_{1, j}^T$ of $\mathbf{X}_1$ is $x_j \mathbf{a}$
(Theorem 2 proof, eq. (17), line 302). -/
@[simp]
theorem colSeq_constructedArray1 {L N : ℕ} (a : Fin L → ℂ) (x : Fin N → ℂ) (j : Fin N) :
    colSeq (constructedArray1 a x) j = fun i ↦ x j * a i := by
  rw [constructedArray1_def]
  exact colSeq_outerProdArray a x j

/-- The $j$-th column sequence $X_{2, j}^T$ of $\mathbf{X}_2$ is $y_j \mathbf{b}$
(Theorem 2 proof, eq. (18), line 304). -/
@[simp]
theorem colSeq_constructedArray2 {L N : ℕ} (b : Fin L → ℂ) (y : Fin N → ℂ) (j : Fin N) :
    colSeq (constructedArray2 b y) j = fun i ↦ y j * b i := by
  rw [constructedArray2_def]
  exact colSeq_outerProdArray b y j

/-- The $j$-th column sequence $X_{3, j}^T$ of $\mathbf{X}_3$ is $-\overline{y_{N-1-j}} \mathbf{a}$
(Theorem 2 proof, eq. (18), line 304). -/
@[simp]
theorem colSeq_constructedArray3 {L N : ℕ} (a : Fin L → ℂ) (y : Fin N → ℂ) (j : Fin N) :
    colSeq (constructedArray3 a y) j =
      fun i ↦ -star (y ⟨N - 1 - j.val, by omega⟩) * a i := by
  ext i
  simp [colSeq_apply, constructedArray3_apply, conjRev_apply]
  ring

/-- The $j$-th column sequence $X_{4, j}^T$ of $\mathbf{X}_4$ is $\overline{x_{N-1-j}} \mathbf{b}$
(Theorem 2 proof, eq. (18), line 304). -/
@[simp]
theorem colSeq_constructedArray4 {L N : ℕ} (b : Fin L → ℂ) (x : Fin N → ℂ) (j : Fin N) :
    colSeq (constructedArray4 b x) j =
      fun i ↦ star (x ⟨N - 1 - j.val, by omega⟩) * b i := by
  ext i
  simp [colSeq_apply, constructedArray4_apply, conjRev_apply]
  ring

/-- Multiplying a 1D sequence by a unimodular scalar $u \in \mathbb{C}$ ($\lVert u \rVert = 1$)
leaves its IEPR unchanged at every $(f_0, \Delta f, t)$. -/
theorem iepr_smul_of_norm_eq_one {L : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    (f₀ df : ℝ) (c : Fin L → ℂ) (t : ℝ) :
    iepr f₀ df (fun i ↦ u * c i) t = iepr f₀ df c t := by
  rw [iepr_def, iepr_def]
  congr 2
  have hsig : ofdmEnvelope f₀ df (fun i ↦ u * c i) t = u * ofdmEnvelope f₀ df c t := by
    rw [ofdmEnvelope_apply, ofdmEnvelope_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsig, norm_mul, hu, one_mul]

/-- Multiplying a 1D sequence by a unimodular scalar $u \in \mathbb{C}$ ($\lVert u \rVert = 1$)
leaves its PMEPR unchanged for every $(f_0, \Delta f)$. -/
theorem pmepr_smul_of_norm_eq_one {L : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    (f₀ df : ℝ) (c : Fin L → ℂ) :
    pmepr f₀ df (fun i ↦ u * c i) = pmepr f₀ df c := by
  rw [pmepr_def, pmepr_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, h1, h2, rfl⟩
    refine ⟨t, h1, h2, ?_⟩
    simpa [iepr_def] using iepr_smul_of_norm_eq_one hu f₀ df c t
  · rintro ⟨t, h1, h2, rfl⟩
    refine ⟨t, h1, h2, ?_⟩
    simpa [iepr_def] using (iepr_smul_of_norm_eq_one hu f₀ df c t).symm

/-- For unimodular $(\mathbf{x}, \mathbf{y})$, every column sequence of $\mathbf{X}_1$ and
$\mathbf{X}_3$ has the exact same IEPR as $\mathbf{a}$, and every column sequence of $\mathbf{X}_2$
and $\mathbf{X}_4$ has the exact same IEPR as $\mathbf{b}$ (Figs. 3 and 5). -/
theorem iepr_colSeq_constructedArrays {L N : ℕ}
    (a b : Fin L → ℂ) {x y : Fin N → ℂ}
    (hx : IsConstantUnitNorm x) (hy : IsConstantUnitNorm y)
    (j : Fin N) (f₀ df t : ℝ) :
    iepr f₀ df (colSeq (constructedArray1 a x) j) t = iepr f₀ df a t ∧
      iepr f₀ df (colSeq (constructedArray2 b y) j) t = iepr f₀ df b t ∧
      iepr f₀ df (colSeq (constructedArray3 a y) j) t = iepr f₀ df a t ∧
      iepr f₀ df (colSeq (constructedArray4 b x) j) t = iepr f₀ df b t := by
  have hy' : ‖-star (y ⟨N - 1 - j.val, by omega⟩)‖ = 1 := by
    rw [norm_neg, norm_star]
    exact hy ⟨N - 1 - j.val, by omega⟩
  have hx' : ‖star (x ⟨N - 1 - j.val, by omega⟩)‖ = 1 := by
    rw [norm_star]
    exact hx ⟨N - 1 - j.val, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [colSeq_constructedArray1, iepr_smul_of_norm_eq_one (hx j)]
  · rw [colSeq_constructedArray2, iepr_smul_of_norm_eq_one (hy j)]
  · rw [colSeq_constructedArray3, iepr_smul_of_norm_eq_one hy']
  · rw [colSeq_constructedArray4, iepr_smul_of_norm_eq_one hx']

/-- For unimodular $(\mathbf{x}, \mathbf{y})$, every column sequence of $\mathbf{X}_1$ and
$\mathbf{X}_3$ has `pmepr f₀ df` equal to `pmepr f₀ df a`, and every column sequence of
$\mathbf{X}_2$ and $\mathbf{X}_4$ has `pmepr f₀ df` equal to `pmepr f₀ df b`. -/
theorem pmepr_colSeq_constructedArrays {L N : ℕ}
    (a b : Fin L → ℂ) {x y : Fin N → ℂ}
    (hx : IsConstantUnitNorm x) (hy : IsConstantUnitNorm y) (j : Fin N) (f₀ df : ℝ) :
    pmepr f₀ df (colSeq (constructedArray1 a x) j) = pmepr f₀ df a ∧
      pmepr f₀ df (colSeq (constructedArray2 b y) j) = pmepr f₀ df b ∧
      pmepr f₀ df (colSeq (constructedArray3 a y) j) = pmepr f₀ df a ∧
      pmepr f₀ df (colSeq (constructedArray4 b x) j) = pmepr f₀ df b := by
  have hy' : ‖-star (y ⟨N - 1 - j.val, by omega⟩)‖ = 1 := by
    rw [norm_neg, norm_star]
    exact hy ⟨N - 1 - j.val, by omega⟩
  have hx' : ‖star (x ⟨N - 1 - j.val, by omega⟩)‖ = 1 := by
    rw [norm_star]
    exact hx ⟨N - 1 - j.val, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [colSeq_constructedArray1, pmepr_smul_of_norm_eq_one (hx j)]
  · rw [colSeq_constructedArray2, pmepr_smul_of_norm_eq_one (hy j)]
  · rw [colSeq_constructedArray3, pmepr_smul_of_norm_eq_one hy']
  · rw [colSeq_constructedArray4, pmepr_smul_of_norm_eq_one hx']

/-- Theorem 2
and Remark 2 (line 318):
For any unimodular length-$N$ sequences $(\mathbf{x}, \mathbf{y})$ and unimodular length-$L$
sequences $(\mathbf{a}, \mathbf{b})$ with $L \ge 1$ (in particular, the seed 1D-GCP and 1D-ZCP
of Theorem 1), every column sequence $X_{m, j}^T$ ($m = 1, 2, 3, 4$, $0 \le j < N$) satisfies
$\mathrm{PMEPR}(X_{m, j}^T) \le 2 + \frac{2}{L} \sum_{\tau=1}^{L-1}
\lvert \rho_{\mathbf{a}}(\tau) + \rho_{\mathbf{b}}(\tau) \rvert$
for arbitrary carrier frequency $f_0$ and subcarrier spacing $\Delta f$. -/
theorem th_PMEPR {L N : ℕ} (hL : 1 ≤ L) (f₀ df : ℝ)
    {x y : Fin N → ℂ} {a b : Fin L → ℂ}
    (hx : IsConstantUnitNorm x) (hy : IsConstantUnitNorm y)
    (ha : IsConstantUnitNorm a) (hb : IsConstantUnitNorm b) (j : Fin N) :
    (pmepr f₀ df (colSeq (constructedArray1 a x) j) ≤
      2 + 2 / (L : ℝ) *
        ∑ τ ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - 1),
          ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) ∧
    (pmepr f₀ df (colSeq (constructedArray2 b y) j) ≤
      2 + 2 / (L : ℝ) *
        ∑ τ ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - 1),
          ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) ∧
    (pmepr f₀ df (colSeq (constructedArray3 a y) j) ≤
      2 + 2 / (L : ℝ) *
        ∑ τ ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - 1),
          ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) ∧
    (pmepr f₀ df (colSeq (constructedArray4 b x) j) ≤
      2 + 2 / (L : ℝ) *
        ∑ τ ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - 1),
          ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) := by
  have hcol := pmepr_colSeq_constructedArrays a b hx hy j f₀ df
  have hpa := pmepr_any_pair hL f₀ df ha hb
  have hpb := pmepr_any_pair_right hL f₀ df ha hb
  rw [hcol.1, hcol.2.1, hcol.2.2.1, hcol.2.2.2]
  exact ⟨hpa, hpb, hpa, hpb⟩

/-- Reduction of the sum $\sum_{\tau=1}^{L-1} \lvert \rho_{\mathbf{a}}(\tau) +
\rho_{\mathbf{b}}(\tau) \rvert$ to out-of-zone shifts $\sum_{\tau=Z}^{L-1}
\lvert \rho_{\mathbf{a}}(\tau) + \rho_{\mathbf{b}}(\tau) \rvert$ for any $(L, Z)$-ZCP
$(\mathbf{a}, \mathbf{b})$ with $1 \le Z \le L$. -/
theorem sum_Icc_norm_aperiodicAutoCorr_eq_outOfZone {L Z : ℕ} (hZ : 1 ≤ Z) (hZL : Z ≤ L)
    {a b : Fin L → ℂ} (hab : InformationTheory.IsZComplementaryPair L Z a b) :
    (∑ τ ∈ Finset.Icc (1 : ℤ) ((L : ℤ) - 1),
      ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) =
    ∑ τ ∈ Finset.Icc (Z : ℤ) ((L : ℤ) - 1),
      ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖ := by
  have hzcz := (isZComplementaryPair_iff_golay a b).mp hab
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) ((Z : ℤ) - 1))
      (Finset.Icc (Z : ℤ) ((L : ℤ) - 1)) := by
    rw [Finset.disjoint_left]
    intro τ h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have hunion : Finset.Icc (1 : ℤ) ((L : ℤ) - 1) =
      Finset.Icc (1 : ℤ) ((Z : ℤ) - 1) ∪ Finset.Icc (Z : ℤ) ((L : ℤ) - 1) := by
    ext τ
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hzero : (∑ τ ∈ Finset.Icc (1 : ℤ) ((Z : ℤ) - 1),
      ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) = 0 := by
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    simp only [Finset.mem_Icc] at hτ
    have habs : |τ| = τ := abs_of_pos (by omega)
    rw [hzcz τ (by omega) (by omega), norm_zero]
  rw [hunion, Finset.sum_union hdisj, hzero, zero_add]

/-- Corollary of Theorem 2 restricting the autocorrelation sum to the out-of-ZCZ range
$Z \le \tau \le L - 1$. -/
theorem th_PMEPR_zcz {L N Z : ℕ} (hZ : 1 ≤ Z) (hZL : Z ≤ L) (f₀ df : ℝ)
    {x y : Fin N → ℂ} {a b : Fin L → ℂ}
    (hx : IsConstantUnitNorm x) (hy : IsConstantUnitNorm y)
    (ha : IsConstantUnitNorm a) (hb : IsConstantUnitNorm b)
    (hab : InformationTheory.IsZComplementaryPair L Z a b) (j : Fin N) :
    (pmepr f₀ df (colSeq (constructedArray1 a x) j) ≤
      2 + 2 / (L : ℝ) *
        ∑ τ ∈ Finset.Icc (Z : ℤ) ((L : ℤ) - 1),
          ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) ∧
    (pmepr f₀ df (colSeq (constructedArray2 b y) j) ≤
      2 + 2 / (L : ℝ) *
        ∑ τ ∈ Finset.Icc (Z : ℤ) ((L : ℤ) - 1),
          ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) ∧
    (pmepr f₀ df (colSeq (constructedArray3 a y) j) ≤
      2 + 2 / (L : ℝ) *
        ∑ τ ∈ Finset.Icc (Z : ℤ) ((L : ℤ) - 1),
          ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) ∧
    (pmepr f₀ df (colSeq (constructedArray4 b x) j) ≤
      2 + 2 / (L : ℝ) *
        ∑ τ ∈ Finset.Icc (Z : ℤ) ((L : ℤ) - 1),
          ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) := by
  have hL : 1 ≤ L := le_trans hZ hZL
  rw [← sum_Icc_norm_aperiodicAutoCorr_eq_outOfZone hZ hZL hab]
  exact th_PMEPR hL f₀ df hx hy ha hb j

end Theorem2ColumnPMEPR

/-! ### Proposition 1 (`\label{prop:pmepr:3.33}`, Liu–Parampalli–Guan Seed ZCP) -/

section Proposition1

/-- Autocorrelation specification (eq. (21), `2D-ZCAQ.tex:329-333`) for a seed $(L, Z)$-ZCP
$(\mathbf{a}, \mathbf{b})$ from Liu, Parampalli, and Guan [9, Th. 3] (`2014Liu_Z_CCS`) with
$L = 2^{n+1} + 2^n$ and $Z = 2^{n+1}$:
$\rho_{\mathbf{a}}(\tau) + \rho_{\mathbf{b}}(\tau)$ equals $2^{n+2} + 2^{n+1}$ at $\tau = 0$,
$\pm 2^{n+1}$ at $\lvert \tau \rvert = 2^{n+1}$, and $0$ otherwise. -/
def IsLiuParampalliGuanZCP (n : ℕ) (a b : Fin (2 ^ (n + 1) + 2 ^ n) → ℂ) : Prop :=
  IsConstantUnitNorm a ∧ IsConstantUnitNorm b ∧
    (aperiodicAutoCorr a 0 + aperiodicAutoCorr b 0 =
      ((2 ^ (n + 2) + 2 ^ (n + 1) : ℕ) : ℂ)) ∧
    (∀ τ : ℤ, |τ| = ((2 ^ (n + 1) : ℕ) : ℤ) →
      aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = ((2 ^ (n + 1) : ℕ) : ℂ) ∨
        aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = -((2 ^ (n + 1) : ℕ) : ℂ)) ∧
    (∀ τ : ℤ, τ ≠ 0 → |τ| ≠ ((2 ^ (n + 1) : ℕ) : ℤ) →
      aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = 0)

/-- Definitional characterization of `IsLiuParampalliGuanZCP`. -/
theorem isLiuParampalliGuanZCP_iff (n : ℕ) (a b : Fin (2 ^ (n + 1) + 2 ^ n) → ℂ) :
    IsLiuParampalliGuanZCP n a b ↔
      IsConstantUnitNorm a ∧ IsConstantUnitNorm b ∧
        (aperiodicAutoCorr a 0 + aperiodicAutoCorr b 0 =
          ((2 ^ (n + 2) + 2 ^ (n + 1) : ℕ) : ℂ)) ∧
        (∀ τ : ℤ, |τ| = ((2 ^ (n + 1) : ℕ) : ℤ) →
          aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = ((2 ^ (n + 1) : ℕ) : ℂ) ∨
            aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = -((2 ^ (n + 1) : ℕ) : ℂ)) ∧
        (∀ τ : ℤ, τ ≠ 0 → |τ| ≠ ((2 ^ (n + 1) : ℕ) : ℤ) →
          aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = 0) := by rfl

/-- Every seed pair satisfying `IsLiuParampalliGuanZCP n a b` is a
$(2^{n+1} + 2^n, 2^{n+1})$-ZCP. -/
theorem IsLiuParampalliGuanZCP.isZCP {n : ℕ} {a b : Fin (2 ^ (n + 1) + 2 ^ n) → ℂ}
    (h : IsLiuParampalliGuanZCP n a b) :
    InformationTheory.IsZComplementaryPair (2 ^ (n + 1) + 2 ^ n) (2 ^ (n + 1)) a b := by
  rw [isLiuParampalliGuanZCP_iff] at h
  refine isZComplementaryPair_of_pos_golay fun τ h0 hlt ↦ ?_
  have habs : |τ| = τ := abs_of_pos h0
  exact h.2.2.2.2 τ (by omega) (by omega)

/-- Out-of-zone 1D-AACF sum norm of a Liu–Parampalli–Guan seed ZCP equals $2^{n+1}$. -/
theorem IsLiuParampalliGuanZCP.sum_Icc_norm_aperiodicAutoCorr {n : ℕ}
    {a b : Fin (2 ^ (n + 1) + 2 ^ n) → ℂ} (h : IsLiuParampalliGuanZCP n a b) :
    (∑ τ ∈ Finset.Icc (1 : ℤ) (((2 ^ (n + 1) + 2 ^ n : ℕ) : ℤ) - 1),
      ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) =
      ((2 ^ (n + 1) : ℕ) : ℝ) := by
  rw [isLiuParampalliGuanZCP_iff] at h
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h21 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hterm : ∀ τ ∈ Finset.Icc (1 : ℤ) (((2 ^ (n + 1) + 2 ^ n : ℕ) : ℤ) - 1),
      ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖ =
        if τ = ((2 ^ (n + 1) : ℕ) : ℤ) then ((2 ^ (n + 1) : ℕ) : ℝ) else 0 := by
    intro τ hτ
    simp only [Finset.mem_Icc] at hτ
    have habs : |τ| = τ := abs_of_pos (by omega)
    by_cases hτZ : τ = ((2 ^ (n + 1) : ℕ) : ℤ)
    · rw [ite_eq_left hτZ]
      rcases h.2.2.2.1 τ (by omega) with hpos | hneg
      · rw [hpos, Complex.norm_natCast]
      · rw [hneg, norm_neg, Complex.norm_natCast]
    · rw [ite_eq_right hτZ, h.2.2.2.2 τ (by omega) (by omega), norm_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hmem :
      ((2 ^ (n + 1) : ℕ) : ℤ) ∈
        Finset.Icc (1 : ℤ) (((2 ^ (n + 1) + 2 ^ n : ℕ) : ℤ) - 1) := by
    simp only [Finset.mem_Icc]
    omega
  exact ite_eq_left hmem

/-- Proposition 1 (`\label{prop:pmepr:3.33}`, `2D-ZCAQ.tex:322-340`):
When a seed $(L, Z)$-ZCP $(\mathbf{a}, \mathbf{b})$ from [9, Th. 3] (`2014Liu_Z_CCS`) is used with
$L = 2^{n+1} + 2^n$ and $Z = 2^{n+1}$, the column sequence PMEPR of every column of all four
constructed 2D-ZCAQ arrays $\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4$ is upper
bounded by $2 + \frac{4}{3} = \frac{10}{3}$ (approximated as $\approx 3.33$ in the paper text) for
arbitrary $(f_0, \Delta f)$. -/
theorem prop_pmepr_3_33 {n N : ℕ} (f₀ df : ℝ)
    {x y : Fin N → ℂ} {a b : Fin (2 ^ (n + 1) + 2 ^ n) → ℂ}
    (hx : IsConstantUnitNorm x) (hy : IsConstantUnitNorm y)
    (hab : IsLiuParampalliGuanZCP n a b) (j : Fin N) :
    (pmepr f₀ df (colSeq (constructedArray1 a x) j) ≤ 2 + 4 / 3) ∧
      (pmepr f₀ df (colSeq (constructedArray2 b y) j) ≤ 2 + 4 / 3) ∧
      (pmepr f₀ df (colSeq (constructedArray3 a y) j) ≤ 2 + 4 / 3) ∧
      (pmepr f₀ df (colSeq (constructedArray4 b x) j) ≤ 2 + 4 / 3) := by
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h21 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hL : 1 ≤ 2 ^ (n + 1) + 2 ^ n := by omega
  have hab' := (isLiuParampalliGuanZCP_iff n a b).mp hab
  have hth := th_PMEPR hL f₀ df hx hy hab'.1 hab'.2.1 j
  have hsum := hab.sum_Icc_norm_aperiodicAutoCorr
  have hval :
      2 + 2 / ((2 ^ (n + 1) + 2 ^ n : ℕ) : ℝ) * ((2 ^ (n + 1) : ℕ) : ℝ) = 2 + 4 / 3 := by
    have h2nR : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    push_cast
    rw [pow_succ]
    field_simp [h2nR]
    ring
  rw [hsum, hval] at hth
  exact hth

end Proposition1

/-! ### Proposition 2 (`\label{prop:pmepr:4}`, Adhikary–Majhi–Liu–Guan Seed ZCP) -/

section Proposition2

/-- Autocorrelation specification (eq. (24), `2D-ZCAQ.tex:370-375`) for a seed $(L, Z)$-ZCP
$(\mathbf{a}, \mathbf{b})$ from Adhikary, Majhi, Liu, and Guan [14] (`2018AvikSPL`) with
$N_0 = 2M$, $L = 2N_0 + 2 = 4M + 2$, and $Z = 3N_0/2 + 1 = 3M + 1$:
$\rho_{\mathbf{a}}(\tau) + \rho_{\mathbf{b}}(\tau) = 0$ for $0 < \tau \le 3M$ and for
$\tau = 4M + 1$, and $\rho_{\mathbf{a}}(\tau) + \rho_{\mathbf{b}}(\tau) \in \{4, -4\}$ for
$3M < \tau \le 4M$. -/
def IsAdhikaryEtAlZCP (M : ℕ) (a b : Fin (4 * M + 2) → ℂ) : Prop :=
  IsConstantUnitNorm a ∧ IsConstantUnitNorm b ∧
    (∀ τ : ℤ, 0 < τ → τ ≤ 3 * (M : ℤ) →
      aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = 0) ∧
    (∀ τ : ℤ, 3 * (M : ℤ) < τ → τ ≤ 4 * (M : ℤ) →
      aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = 4 ∨
        aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = -4) ∧
    (aperiodicAutoCorr a (4 * (M : ℤ) + 1) +
      aperiodicAutoCorr b (4 * (M : ℤ) + 1) = 0)

/-- Definitional characterization of `IsAdhikaryEtAlZCP`. -/
theorem isAdhikaryEtAlZCP_iff (M : ℕ) (a b : Fin (4 * M + 2) → ℂ) :
    IsAdhikaryEtAlZCP M a b ↔
      IsConstantUnitNorm a ∧ IsConstantUnitNorm b ∧
        (∀ τ : ℤ, 0 < τ → τ ≤ 3 * (M : ℤ) →
          aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = 0) ∧
        (∀ τ : ℤ, 3 * (M : ℤ) < τ → τ ≤ 4 * (M : ℤ) →
          aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = 4 ∨
            aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = -4) ∧
        (aperiodicAutoCorr a (4 * (M : ℤ) + 1) +
          aperiodicAutoCorr b (4 * (M : ℤ) + 1) = 0) := by rfl

/-- Every seed pair satisfying `IsAdhikaryEtAlZCP M a b` is a $(4M + 2, 3M + 1)$-ZCP. -/
theorem IsAdhikaryEtAlZCP.isZCP {M : ℕ} {a b : Fin (4 * M + 2) → ℂ}
    (h : IsAdhikaryEtAlZCP M a b) :
    InformationTheory.IsZComplementaryPair (4 * M + 2) (3 * M + 1) a b := by
  rw [isAdhikaryEtAlZCP_iff] at h
  refine isZComplementaryPair_of_pos_golay fun τ h0 hlt ↦ h.2.2.1 τ h0 (by omega)

/-- Out-of-zone 1D-AACF sum norm of an Adhikary et al. seed ZCP is bounded by $4M$. -/
theorem IsAdhikaryEtAlZCP.sum_Icc_norm_aperiodicAutoCorr_le {M : ℕ}
    {a b : Fin (4 * M + 2) → ℂ} (h : IsAdhikaryEtAlZCP M a b) :
    (∑ τ ∈ Finset.Icc (1 : ℤ) (((4 * M + 2 : ℕ) : ℤ) - 1),
      ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) ≤
      4 * (M : ℝ) := by
  have hzcz := sum_Icc_norm_aperiodicAutoCorr_eq_outOfZone (by omega) (by omega) h.isZCP
  rw [hzcz]
  rw [isAdhikaryEtAlZCP_iff] at h
  have hcast : ((3 * M + 1 : ℕ) : ℤ) = 3 * (M : ℤ) + 1 := by omega
  have hcastL : ((4 * M + 2 : ℕ) : ℤ) - 1 = 4 * (M : ℤ) + 1 := by omega
  rw [hcast, hcastL]
  have hinsert : Finset.Icc (3 * (M : ℤ) + 1) (4 * (M : ℤ) + 1) =
      insert (4 * (M : ℤ) + 1) (Finset.Icc (3 * (M : ℤ) + 1) (4 * (M : ℤ))) := by
    ext τ
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (4 * (M : ℤ) + 1) ∉ Finset.Icc (3 * (M : ℤ) + 1) (4 * (M : ℤ)) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hinsert, Finset.sum_insert hnotmem, h.2.2.2.2, norm_zero, zero_add]
  have hle : ∀ τ ∈ Finset.Icc (3 * (M : ℤ) + 1) (4 * (M : ℤ)),
      ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖ ≤ (4 : ℝ) := by
    intro τ hτ
    simp only [Finset.mem_Icc] at hτ
    rcases h.2.2.2.1 τ (by omega) hτ.2 with hpos | hneg
    · rw [hpos]
      norm_num
    · rw [hneg, norm_neg]
      norm_num
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_const, Int.card_Icc]
  have hcount : ((4 * (M : ℤ) + 1 - (3 * (M : ℤ) + 1)).toNat : ℝ) = (M : ℝ) := by
    have hsub : 4 * (M : ℤ) + 1 - (3 * (M : ℤ) + 1) = (M : ℤ) := by ring
    rw [hsub, Int.toNat_natCast]
  rw [nsmul_eq_mul, hcount, mul_comm]

/-- Proposition 2 (`\label{prop:pmepr:4}`, eq. (25), `2D-ZCAQ.tex:362-380`):
When a seed $(L, Z)$-ZCP $(\mathbf{a}, \mathbf{b})$ from [14] (`2018AvikSPL`) is used with
$N_0 = 2M$, $L = 2N_0 + 2 = 4M + 2$, and $Z = 3N_0/2 + 1 = 3M + 1$, the column sequence PMEPR of
every column of all four constructed 2D-ZCAQ arrays $\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3,
\mathbf{X}_4$ is strictly less than $4$ (and hence upper bounded by $4$) for arbitrary
$(f_0, \Delta f)$. -/
theorem prop_pmepr_4 {M N : ℕ} (f₀ df : ℝ)
    {x y : Fin N → ℂ} {a b : Fin (4 * M + 2) → ℂ}
    (hx : IsConstantUnitNorm x) (hy : IsConstantUnitNorm y)
    (hab : IsAdhikaryEtAlZCP M a b) (j : Fin N) :
    (pmepr f₀ df (colSeq (constructedArray1 a x) j) < 4) ∧
      (pmepr f₀ df (colSeq (constructedArray2 b y) j) < 4) ∧
      (pmepr f₀ df (colSeq (constructedArray3 a y) j) < 4) ∧
      (pmepr f₀ df (colSeq (constructedArray4 b x) j) < 4) := by
  have hL : 1 ≤ 4 * M + 2 := by omega
  have hab' := (isAdhikaryEtAlZCP_iff M a b).mp hab
  have hth := th_PMEPR hL f₀ df hx hy hab'.1 hab'.2.1 j
  have hsum := hab.sum_Icc_norm_aperiodicAutoCorr_le
  have hLpos : (0 : ℝ) < ((4 * M + 2 : ℕ) : ℝ) := by positivity
  have hstrict :
      2 + 2 / ((4 * M + 2 : ℕ) : ℝ) *
        (∑ τ ∈ Finset.Icc (1 : ℤ) (((4 * M + 2 : ℕ) : ℤ) - 1),
          ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) < 4 := by
    have hmul :
        2 / ((4 * M + 2 : ℕ) : ℝ) *
          (∑ τ ∈ Finset.Icc (1 : ℤ) (((4 * M + 2 : ℕ) : ℤ) - 1),
            ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) ≤
        2 / ((4 * M + 2 : ℕ) : ℝ) * (4 * (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have hlt2 : 2 / ((4 * M + 2 : ℕ) : ℝ) * (4 * (M : ℝ)) < 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hLpos]
      push_cast
      linarith
    linarith
  exact ⟨hth.1.trans_lt hstrict, hth.2.1.trans_lt hstrict,
    hth.2.2.1.trans_lt hstrict, hth.2.2.2.trans_lt hstrict⟩

end Proposition2

/-! ### Proposition 3 (Lines 392–410, Xie–Sun Seed ZCP) -/

section Proposition3

/-- Autocorrelation specification (eq. (27), `2D-ZCAQ.tex:398-403`) for a seed $(L, Z)$-ZCP
$(\mathbf{a}, \mathbf{b})$ from Xie and Sun [13, Th. 1] (`2018Xie`) with
$L = 2^{n+3} + 2^{n+2} + 2^{n+1}$ and $Z = 2^{n+3}$:
$\rho_{\mathbf{a}}(\tau) + \rho_{\mathbf{b}}(\tau)$ equals $2^{n+4} + 2^{n+3} + 2^{n+2}$ at
$\tau = 0$, $\pm 2^{n+2}$ at $\lvert \tau \rvert = 2^{n+3} + l \cdot 2^{n+1}$ for
$l \in \{0, 1, 2\}$, and $0$ otherwise. -/
def IsXieSunZCP (n : ℕ) (a b : Fin (2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1)) → ℂ) : Prop :=
  IsConstantUnitNorm a ∧ IsConstantUnitNorm b ∧
    (aperiodicAutoCorr a 0 + aperiodicAutoCorr b 0 =
      ((2 ^ (n + 4) + 2 ^ (n + 3) + 2 ^ (n + 2) : ℕ) : ℂ)) ∧
    (∀ τ : ℤ,
      (|τ| = ((2 ^ (n + 3) : ℕ) : ℤ) ∨
        |τ| = ((2 ^ (n + 3) + 2 ^ (n + 1) : ℕ) : ℤ) ∨
        |τ| = ((2 ^ (n + 3) + 2 * 2 ^ (n + 1) : ℕ) : ℤ)) →
      aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = ((2 ^ (n + 2) : ℕ) : ℂ) ∨
        aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = -((2 ^ (n + 2) : ℕ) : ℂ)) ∧
    (∀ τ : ℤ, τ ≠ 0 →
      |τ| ≠ ((2 ^ (n + 3) : ℕ) : ℤ) →
      |τ| ≠ ((2 ^ (n + 3) + 2 ^ (n + 1) : ℕ) : ℤ) →
      |τ| ≠ ((2 ^ (n + 3) + 2 * 2 ^ (n + 1) : ℕ) : ℤ) →
      aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = 0)

/-- Definitional characterization of `IsXieSunZCP`. -/
theorem isXieSunZCP_iff (n : ℕ)
    (a b : Fin (2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1)) → ℂ) :
    IsXieSunZCP n a b ↔
      IsConstantUnitNorm a ∧ IsConstantUnitNorm b ∧
        (aperiodicAutoCorr a 0 + aperiodicAutoCorr b 0 =
          ((2 ^ (n + 4) + 2 ^ (n + 3) + 2 ^ (n + 2) : ℕ) : ℂ)) ∧
        (∀ τ : ℤ,
          (|τ| = ((2 ^ (n + 3) : ℕ) : ℤ) ∨
            |τ| = ((2 ^ (n + 3) + 2 ^ (n + 1) : ℕ) : ℤ) ∨
            |τ| = ((2 ^ (n + 3) + 2 * 2 ^ (n + 1) : ℕ) : ℤ)) →
          aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = ((2 ^ (n + 2) : ℕ) : ℂ) ∨
            aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = -((2 ^ (n + 2) : ℕ) : ℂ)) ∧
        (∀ τ : ℤ, τ ≠ 0 →
          |τ| ≠ ((2 ^ (n + 3) : ℕ) : ℤ) →
          |τ| ≠ ((2 ^ (n + 3) + 2 ^ (n + 1) : ℕ) : ℤ) →
          |τ| ≠ ((2 ^ (n + 3) + 2 * 2 ^ (n + 1) : ℕ) : ℤ) →
          aperiodicAutoCorr a τ + aperiodicAutoCorr b τ = 0) := by rfl

/-- Every seed pair satisfying `IsXieSunZCP n a b` is a
$(2^{n+3} + 2^{n+2} + 2^{n+1}, 2^{n+3})$-ZCP. -/
theorem IsXieSunZCP.isZCP {n : ℕ}
    {a b : Fin (2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1)) → ℂ}
    (h : IsXieSunZCP n a b) :
    InformationTheory.IsZComplementaryPair
      (2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1)) (2 ^ (n + 3)) a b := by
  rw [isXieSunZCP_iff] at h
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h21 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have h23 : 2 ^ (n + 3) = 8 * 2 ^ n := by ring
  refine isZComplementaryPair_of_pos_golay fun τ h0 hlt ↦ ?_
  have habs : |τ| = τ := abs_of_pos h0
  exact h.2.2.2.2 τ (by omega) (by omega) (by omega) (by omega)

/-- Out-of-zone 1D-AACF sum norm of a Xie–Sun seed ZCP equals $3 \cdot 2^{n+2}$. -/
theorem IsXieSunZCP.sum_Icc_norm_aperiodicAutoCorr {n : ℕ}
    {a b : Fin (2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1)) → ℂ}
    (h : IsXieSunZCP n a b) :
    (∑ τ ∈ Finset.Icc (1 : ℤ) (((2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1) : ℕ) : ℤ) - 1),
      ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖) =
      3 * ((2 ^ (n + 2) : ℕ) : ℝ) := by
  rw [isXieSunZCP_iff] at h
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h21 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have h22 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have h23 : 2 ^ (n + 3) = 8 * 2 ^ n := by ring
  let t₀ : ℤ := ((2 ^ (n + 3) : ℕ) : ℤ)
  let t₁ : ℤ := ((2 ^ (n + 3) + 2 ^ (n + 1) : ℕ) : ℤ)
  let t₂ : ℤ := ((2 ^ (n + 3) + 2 * 2 ^ (n + 1) : ℕ) : ℤ)
  let S : Finset ℤ := {t₀, t₁, t₂}
  have hsub :
      S ⊆ Finset.Icc (1 : ℤ) (((2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1) : ℕ) : ℤ) - 1) := by
    intro τ hτ
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hτ
    simp only [Finset.mem_Icc]
    rcases hτ with rfl | rfl | rfl <;> omega
  have hzero :
      ∀ τ ∈ Finset.Icc (1 : ℤ) (((2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1) : ℕ) : ℤ) - 1),
        τ ∉ S → ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖ = 0 := by
    intro τ hτ hnot
    simp only [Finset.mem_Icc] at hτ
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have habs : |τ| = τ := abs_of_pos (by omega)
    rw [h.2.2.2.2 τ (by omega) (by omega) (by omega) (by omega), norm_zero]
  rw [← Finset.sum_subset hsub hzero]
  have hval : ∀ τ ∈ S,
      ‖aperiodicAutoCorr a τ + aperiodicAutoCorr b τ‖ = ((2 ^ (n + 2) : ℕ) : ℝ) := by
    intro τ hτ
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hτ
    have habs : |τ| = τ := by
      rcases hτ with rfl | rfl | rfl <;> exact abs_of_pos (by omega)
    have hor : |τ| = t₀ ∨ |τ| = t₁ ∨ |τ| = t₂ := by
      rw [habs]
      exact hτ
    rcases h.2.2.2.1 τ hor with hpos | hneg
    · rw [hpos, Complex.norm_natCast]
    · rw [hneg, norm_neg, Complex.norm_natCast]
  rw [Finset.sum_congr rfl hval]
  have h01 : t₀ ≠ t₁ := by omega
  have h02 : t₀ ≠ t₂ := by omega
  have h12 : t₁ ≠ t₂ := by omega
  have hcard : S.card = 3 := by
    simp [S, h01, h02, h12]
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

/-- Proposition 3 (Section IV, `2D-ZCAQ.tex:392-410`, eq. (28)):
When a seed $(L, Z)$-ZCP $(\mathbf{a}, \mathbf{b})$ from [13, Th. 1] (`2018Xie`) is used with
$L = 2^{n+3} + 2^{n+2} + 2^{n+1}$ and $Z = 2^{n+3}$, the column sequence PMEPR of every column of
all four constructed 2D-ZCAQ arrays $\mathbf{X}_1, \mathbf{X}_2, \mathbf{X}_3, \mathbf{X}_4$ is
upper bounded by $2 + \frac{12}{7} = \frac{26}{7}$ (approximated as $\approx 3.714$ in the paper
text, and strictly $< 4$) for arbitrary $(f_0, \Delta f)$. -/
theorem prop_pmepr_3_714 {n N : ℕ} (f₀ df : ℝ)
    {x y : Fin N → ℂ}
    {a b : Fin (2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1)) → ℂ}
    (hx : IsConstantUnitNorm x) (hy : IsConstantUnitNorm y)
    (hab : IsXieSunZCP n a b) (j : Fin N) :
    (pmepr f₀ df (colSeq (constructedArray1 a x) j) ≤ 2 + 12 / 7) ∧
      (pmepr f₀ df (colSeq (constructedArray2 b y) j) ≤ 2 + 12 / 7) ∧
      (pmepr f₀ df (colSeq (constructedArray3 a y) j) ≤ 2 + 12 / 7) ∧
      (pmepr f₀ df (colSeq (constructedArray4 b x) j) ≤ 2 + 12 / 7) := by
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h21 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have h22 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have h23 : 2 ^ (n + 3) = 8 * 2 ^ n := by ring
  have hL : 1 ≤ 2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1) := by omega
  have hab' := (isXieSunZCP_iff n a b).mp hab
  have hth := th_PMEPR hL f₀ df hx hy hab'.1 hab'.2.1 j
  have hsum := hab.sum_Icc_norm_aperiodicAutoCorr
  have hval :
      2 + 2 / ((2 ^ (n + 3) + 2 ^ (n + 2) + 2 ^ (n + 1) : ℕ) : ℝ) *
        (3 * ((2 ^ (n + 2) : ℕ) : ℝ)) = 2 + 12 / 7 := by
    have h2nR : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    push_cast
    have hpow3 : (2 : ℝ) ^ (n + 3) = 8 * (2 : ℝ) ^ n := by ring
    have hpow2 : (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n := by ring
    have hpow1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    rw [hpow3, hpow2, hpow1]
    field_simp [h2nR]
    ring
  rw [hsum, hval] at hth
  exact hth

end Proposition3

end Papers.arxiv_2308_06690
