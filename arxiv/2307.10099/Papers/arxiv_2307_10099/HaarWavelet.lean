module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Matthew Jacobs, Lekha Patel, Anirban
   Bhattacharya, Debdeep Pati, "Memory Efficient And Minimax Distribution Estimation Under
   Wasserstein Distance Using Bayesian Histograms", arXiv:2307.10099,
   https://arxiv.org/abs/2307.10099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2307_10099.BayesianHistogram
public import Papers.arxiv_2307_10099.DyadicPartitions
public import Papers.arxiv_2307_10099.UnitCube
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Haar Wavelet Connection, Bin-Count Comparison, 1D Quantile Function, and Split Density

This module formalizes Appendix C and the mathematical content of Section 5 of
`arXiv:2307.10099v1` under standard Lean axioms:

- **Appendix C (Haar Wavelets and Lemma 3)**: the 1D father and mother Haar wavelets
  `haarFather`, `haarMother`, the $d$-dimensional Haar wavelet basis `haarWavelet` at resolution
  $u$ (with the scale factor $2^{du/2}$), the Niles-Weed & Berthet estimator `nwbDensity`
  ($\hat{f}_{n, J}$), the dyadic histogram density class `dyadicHistDensityClass` ($\mathcal{H}_l$),
  and exact equivalence with the empirical / zero-prior dyadic histogram in arbitrary dimension
  (`nwbLemma_general`) and in $d = 2$ (`nwbLemma`).
- **Appendix C & Section 3.2 (Bin-Count Comparison)**: asymptotic bin counts of the Niles-Weed &
  Berthet estimator ($2^{J(n) d} \asymp n^{d / (d + s)}$) and the Bayesian histogram
  ($b_n^d \asymp n^{d / (2v)}$), together with the polynomial bin-count reduction whenever
  $d + s < 2v$ (and in particular for integer $v \ge 1$ with $d < 2v$ and $0 < s < 1$).
- **Section 5 (1D Histogram CDF, Quantile Function, and Split Density)**: the 1D histogram CDF
  `histCDF1D`, the literal Eq. (5.1) formula `histQuantile1D_paper`, an exact counterexample
  `eq_6_1_quantile_counterexample`, the sharp cumulative-weight repair `histQuantile1D_repaired`
  with right-inverse and generalized-inverse theorems, and the $\mathrm{Split}(a, e)$ density
  `splitDensity` with nonnegativity, zero-mass gap, and unit total mass on $[0, 1]$.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10099

open Function MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 1. Appendix C: Haar Wavelet Basis and Lemma 3 -/

/-- The 1D Haar father wavelet $\phi_F = \mathbf{1}_{[0, 1)}$. -/
def haarFather (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < 1 then 1 else 0

/-- Unapplied definition of `haarFather`. -/
theorem haarFather_def :
    haarFather = fun x ↦ if 0 ≤ x ∧ x < 1 then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `haarFather`. -/
@[simp]
theorem haarFather_apply (x : ℝ) :
    haarFather x = if 0 ≤ x ∧ x < 1 then 1 else 0 := by
  rfl

/-- The 1D Haar mother wavelet $\psi_M = \mathbf{1}_{[0, 1/2)} - \mathbf{1}_{[1/2, 1)}$. -/
def haarMother (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < 1 / 2 then 1 else if 1 / 2 ≤ x ∧ x < 1 then -1 else 0

/-- Unapplied definition of `haarMother`. -/
theorem haarMother_def :
    haarMother = fun x ↦
      if 0 ≤ x ∧ x < 1 / 2 then 1 else if 1 / 2 ≤ x ∧ x < 1 then -1 else 0 := by
  rfl

/-- Pointwise evaluation of `haarMother`. -/
@[simp]
theorem haarMother_apply (x : ℝ) :
    haarMother x =
      if 0 ≤ x ∧ x < 1 / 2 then 1 else if 1 / 2 ≤ x ∧ x < 1 then -1 else 0 := by
  rfl

/-- Coordinate wavelet selector: `false` selects `haarFather` and `true` selects `haarMother`. -/
def haarComponent (g : Bool) (x : ℝ) : ℝ :=
  if g then haarMother x else haarFather x

/-- Unapplied definition of `haarComponent`. -/
theorem haarComponent_def :
    haarComponent = fun g x ↦ if g then haarMother x else haarFather x := by
  rfl

/-- Pointwise evaluation of `haarComponent`. -/
@[simp]
theorem haarComponent_apply (g : Bool) (x : ℝ) :
    haarComponent g x = if g then haarMother x else haarFather x := by
  rfl

/-- Non-all-father Haar pattern set $\{F, M\}^{d*} = \{G : \mathrm{Fin}\,d \to \mathrm{Bool} \mid
G \neq (F, \dots, F)\}$. -/
abbrev HaarPattern (d : ℕ) : Type :=
  {G : Fin d → Bool // G ≠ fun _ ↦ false}

/-- The $d$-dimensional Haar wavelet basis function $\Gamma_{G, m}^u$ at resolution $u$ on
$[0, 1)^d$ (with scale factor $2^{du/2}$). -/
def haarWavelet (d : ℕ) (p : ℝ≥0∞) (u : ℕ) (G : HaarPattern d)
    (m : GridIdx d (2 ^ u)) (x : UnitCube d p) : ℝ :=
  (2 : ℝ) ^ ((d * u : ℝ) / 2) *
    ∏ l : Fin d, haarComponent (G.1 l) ((2 : ℝ) ^ u * x.coord l - (m l : ℝ))

/-- Unapplied definition of `haarWavelet`. -/
theorem haarWavelet_def (d : ℕ) (p : ℝ≥0∞) (u : ℕ) (G : HaarPattern d)
    (m : GridIdx d (2 ^ u)) :
    haarWavelet d p u G m = fun x ↦
      (2 : ℝ) ^ ((d * u : ℝ) / 2) *
        ∏ l : Fin d, haarComponent (G.1 l) ((2 : ℝ) ^ u * x.coord l - (m l : ℝ)) := by
  rfl

/-- Pointwise evaluation of `haarWavelet`. -/
@[simp]
theorem haarWavelet_apply (d : ℕ) (p : ℝ≥0∞) (u : ℕ) (G : HaarPattern d)
    (m : GridIdx d (2 ^ u)) (x : UnitCube d p) :
    haarWavelet d p u G m x =
      (2 : ℝ) ^ ((d * u : ℝ) / 2) *
        ∏ l : Fin d, haarComponent (G.1 l) ((2 : ℝ) ^ u * x.coord l - (m l : ℝ)) := by
  rfl

/-- Empirical Haar wavelet coefficient $\hat{\beta}_{\Gamma, n} = \frac{1}{n} \sum_{i=1}^n
\Gamma_{G, m}^u(Y_i)$ of the Niles-Weed & Berthet estimator. -/
def nwbBeta (d : ℕ) (p : ℝ≥0∞) {n : ℕ} (Y : Fin n → UnitCube d p)
    (u : ℕ) (G : HaarPattern d) (m : GridIdx d (2 ^ u)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, haarWavelet d p u G m (Y i)

/-- Unapplied definition of `nwbBeta`. -/
theorem nwbBeta_def (d : ℕ) (p : ℝ≥0∞) {n : ℕ} (Y : Fin n → UnitCube d p)
    (u : ℕ) (G : HaarPattern d) :
    nwbBeta d p Y u G = fun m ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, haarWavelet d p u G m (Y i) := by
  rfl

/-- Pointwise evaluation of `nwbBeta`. -/
@[simp]
theorem nwbBeta_apply (d : ℕ) (p : ℝ≥0∞) {n : ℕ} (Y : Fin n → UnitCube d p)
    (u : ℕ) (G : HaarPattern d) (m : GridIdx d (2 ^ u)) :
    nwbBeta d p Y u G m = (n : ℝ)⁻¹ * ∑ i : Fin n, haarWavelet d p u G m (Y i) := by
  rfl

/-- The Niles-Weed & Berthet wavelet density estimator
$\hat{f}_{n, J}(x) = 1 + \sum_{u < J} \sum_{G \in \{F, M\}^{d*}} \sum_{m \in [2^u]^d}
\hat{\beta}_{G, m, n}^u \Gamma_{G, m}^u(x)$ on $[0, 1)^d$. -/
def nwbDensity (d : ℕ) (p : ℝ≥0∞) {n : ℕ} (Y : Fin n → UnitCube d p)
    (J : ℕ) (x : UnitCube d p) : ℝ :=
  1 + ∑ u ∈ Finset.range J, ∑ G : HaarPattern d, ∑ m : GridIdx d (2 ^ u),
    nwbBeta d p Y u G m * haarWavelet d p u G m x

/-- Unapplied definition of `nwbDensity`. -/
theorem nwbDensity_def (d : ℕ) (p : ℝ≥0∞) {n : ℕ} (Y : Fin n → UnitCube d p) (J : ℕ) :
    nwbDensity d p Y J = fun x ↦
      1 + ∑ u ∈ Finset.range J, ∑ G : HaarPattern d, ∑ m : GridIdx d (2 ^ u),
        nwbBeta d p Y u G m * haarWavelet d p u G m x := by
  rfl

/-- Pointwise evaluation of `nwbDensity`. -/
@[simp]
theorem nwbDensity_apply (d : ℕ) (p : ℝ≥0∞) {n : ℕ} (Y : Fin n → UnitCube d p)
    (J : ℕ) (x : UnitCube d p) :
    nwbDensity d p Y J x =
      1 + ∑ u ∈ Finset.range J, ∑ G : HaarPattern d, ∑ m : GridIdx d (2 ^ u),
        nwbBeta d p Y u G m * haarWavelet d p u G m x := by
  rfl

/-- The class $\mathcal{H}_l$ of dyadic histogram densities on $[0, 1)^d$ at resolution $2^l$. -/
def dyadicHistDensityClass (d : ℕ) (p : ℝ≥0∞) (l : ℕ) : Set (UnitCube d p → ℝ) :=
  {f | ∃ w : GridIdx d (2 ^ l) → ℝ, IsProbWeights w ∧ f = histogramDensity d p (2 ^ l) w}

/-- Unapplied definition of `dyadicHistDensityClass`. -/
theorem dyadicHistDensityClass_def (d : ℕ) (p : ℝ≥0∞) (l : ℕ) :
    dyadicHistDensityClass d p l =
      {f | ∃ w : GridIdx d (2 ^ l) → ℝ, IsProbWeights w ∧ f = histogramDensity d p (2 ^ l) w} := by
  rfl

/-- Membership characterization of `dyadicHistDensityClass`. -/
@[simp]
theorem mem_dyadicHistDensityClass_iff {d : ℕ} {p : ℝ≥0∞} {l : ℕ} {f : UnitCube d p → ℝ} :
    f ∈ dyadicHistDensityClass d p l ↔
      ∃ w : GridIdx d (2 ^ l) → ℝ, IsProbWeights w ∧ f = histogramDensity d p (2 ^ l) w := by
  rfl

private lemma haarComponent_eq_zero_of_not_mem_Ico (g : Bool) {x : ℝ}
    (hx : ¬ (0 ≤ x ∧ x < 1)) :
    haarComponent g x = 0 := by
  cases g
  · simp [hx]
  · simp only [haarComponent_apply, ite_true, haarMother_apply]
    split_ifs with h1 h2
    · exact absurd ⟨h1.1, by linarith⟩ hx
    · exact absurd ⟨by linarith, h2.2⟩ hx
    · rfl

private lemma shifted_coord_mem_Ico_iff {d : ℕ} {p : ℝ≥0∞} (u : ℕ) (m : GridIdx d (2 ^ u))
    (x : UnitCube d p) (l : Fin d) :
    (0 ≤ (2 : ℝ) ^ u * x.coord l - (m l : ℝ) ∧ (2 : ℝ) ^ u * x.coord l - (m l : ℝ) < 1) ↔
      binIndex d p (2 ^ u) Nat.one_le_two_pow x l = m l := by
  have hnn : 0 ≤ x.coord l * ((2 ^ u : ℕ) : ℝ) :=
    mul_nonneg (x.coord_nonneg l) (Nat.cast_nonneg _)
  have hcast : ((2 ^ u : ℕ) : ℝ) = (2 : ℝ) ^ u := by norm_cast
  rw [Fin.ext_iff, coe_binIndex_apply, Nat.floor_eq_iff hnn, hcast]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

private lemma haarWavelet_eq_zero_of_ne_binIndex {d : ℕ} {p : ℝ≥0∞} (u : ℕ) (G : HaarPattern d)
    (m : GridIdx d (2 ^ u)) (x : UnitCube d p)
    (hm : m ≠ binIndex d p (2 ^ u) Nat.one_le_two_pow x) :
    haarWavelet d p u G m x = 0 := by
  have hex : ∃ l : Fin d, binIndex d p (2 ^ u) Nat.one_le_two_pow x l ≠ m l := by
    by_contra hall
    push Not at hall
    exact hm (funext fun l ↦ (hall l).symm)
  obtain ⟨l, hl⟩ := hex
  have hnot : ¬ (0 ≤ (2 : ℝ) ^ u * x.coord l - (m l : ℝ) ∧
      (2 : ℝ) ^ u * x.coord l - (m l : ℝ) < 1) := by
    rwa [shifted_coord_mem_Ico_iff]
  rw [haarWavelet_apply, Finset.prod_eq_zero (Finset.mem_univ l)
    (haarComponent_eq_zero_of_not_mem_Ico (G.1 l) hnot), mul_zero]

private lemma binIndex_succ_eq_iff_half {d : ℕ} {p : ℝ≥0∞} (u : ℕ) (x y : UnitCube d p)
    (l : Fin d)
    (hparent : binIndex d p (2 ^ u) Nat.one_le_two_pow y l =
      binIndex d p (2 ^ u) Nat.one_le_two_pow x l) :
    binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow y l =
        binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow x l ↔
      ((2 : ℝ) ^ u * y.coord l - (binIndex d p (2 ^ u) Nat.one_le_two_pow x l : ℝ) < 1 / 2 ↔
        (2 : ℝ) ^ u * x.coord l - (binIndex d p (2 ^ u) Nat.one_le_two_pow x l : ℝ) < 1 / 2) := by
  set m := binIndex d p (2 ^ u) Nat.one_le_two_pow x
  have hxm := (shifted_coord_mem_Ico_iff u m x l).mpr rfl
  have hym := (shifted_coord_mem_Ico_iff u m y l).mpr hparent
  have hfloor : ∀ z : UnitCube d p,
      0 ≤ (2 : ℝ) ^ u * z.coord l - (m l : ℝ) →
      (2 : ℝ) ^ u * z.coord l - (m l : ℝ) < 1 →
      (binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow z l : ℕ) =
        2 * (m l : ℕ) + if (2 : ℝ) ^ u * z.coord l - (m l : ℝ) < 1 / 2 then 0 else 1 := by
    intro z hz1 hz2
    have hnn : 0 ≤ z.coord l * ((2 ^ (u + 1) : ℕ) : ℝ) :=
      mul_nonneg (z.coord_nonneg l) (Nat.cast_nonneg _)
    have hpow : z.coord l * ((2 ^ (u + 1) : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ u * z.coord l) := by
      push_cast [pow_succ]
      ring
    rw [coe_binIndex_apply, Nat.floor_eq_iff hnn, hpow]
    split_ifs with hhalf
    · push_cast
      exact ⟨by linarith, by linarith⟩
    · push_cast
      exact ⟨by linarith, by linarith⟩
  rw [Fin.ext_iff, hfloor y hym.1 hym.2, hfloor x hxm.1 hxm.2]
  by_cases hy : (2 : ℝ) ^ u * y.coord l - (m l : ℝ) < 1 / 2 <;>
    by_cases hx : (2 : ℝ) ^ u * x.coord l - (m l : ℝ) < 1 / 2
  · simp only [hy, hx, ↓reduceIte]
  · simp only [hy, hx, ↓reduceIte]
    exact iff_of_false (by omega) (by tauto)
  · simp only [hy, hx, ↓reduceIte]
    exact iff_of_false (by omega) (by tauto)
  · simp only [hy, hx, ↓reduceIte]

private lemma binIndex_eq_of_succ_eq {d : ℕ} {p : ℝ≥0∞} (u : ℕ) {x y : UnitCube d p}
    (h : binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow y =
      binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow x) :
    binIndex d p (2 ^ u) Nat.one_le_two_pow y =
      binIndex d p (2 ^ u) Nat.one_le_two_pow x := by
  have hy : y ∈ dyadicCell d p (u + 1) (binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow x) := by
    rw [← h, dyadicCell_eq_gridCell]
    exact mem_gridCell_binIndex d p Nat.one_le_two_pow y
  have hx : x ∈ dyadicCell d p (u + 1) (binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow x) := by
    rw [dyadicCell_eq_gridCell]
    exact mem_gridCell_binIndex d p Nat.one_le_two_pow x
  have hy' := dyadicCell_subset_dyadicParent d p u _ hy
  have hx' := dyadicCell_subset_dyadicParent d p u _ hx
  rw [dyadicCell_eq_gridCell, mem_gridCell_iff_binIndex_eq d p Nat.one_le_two_pow] at hy' hx'
  exact hy'.trans hx'.symm

private lemma haar_1d_pair_sum {a b : ℝ} (ha : 0 ≤ a ∧ a < 1) (hb : 0 ≤ b ∧ b < 1) :
    haarFather a * haarFather b + haarMother a * haarMother b =
      if (a < 1 / 2 ↔ b < 1 / 2) then 2 else 0 := by
  simp only [haarFather_apply, haarMother_apply]
  by_cases ha' : a < 1 / 2 <;> by_cases hb' : b < 1 / 2
  · have h1 : 0 ≤ a ∧ a < 1 / 2 := ⟨ha.1, ha'⟩
    have h2 : 0 ≤ b ∧ b < 1 / 2 := ⟨hb.1, hb'⟩
    simp only [ha, hb, h1, h2, iff_self, ↓reduceIte]
    norm_num
  · have h1 : 0 ≤ a ∧ a < 1 / 2 := ⟨ha.1, ha'⟩
    have h3 : 1 / 2 ≤ b ∧ b < 1 := ⟨le_of_not_gt hb', hb.2⟩
    simp only [ha, hb, h1, h3, hb', true_iff, ↓reduceIte]
    norm_num
  · have h2 : 1 / 2 ≤ a ∧ a < 1 := ⟨le_of_not_gt ha', ha.2⟩
    have h3 : 0 ≤ b ∧ b < 1 / 2 := ⟨hb.1, hb'⟩
    simp only [ha, hb, h2, h3, ha', false_iff, not_true_eq_false, ↓reduceIte]
    norm_num
  · have h2 : 1 / 2 ≤ a ∧ a < 1 := ⟨le_of_not_gt ha', ha.2⟩
    have h4 : 1 / 2 ≤ b ∧ b < 1 := ⟨le_of_not_gt hb', hb.2⟩
    simp only [ha, hb, h2, h4, ha', hb', iff_self, ↓reduceIte]
    norm_num

/-- Exact one-level Haar reproducing-kernel telescoping identity in arbitrary dimension $d$. -/
theorem sum_haarWavelet_mul (d : ℕ) (p : ℝ≥0∞) (u : ℕ) (y x : UnitCube d p) :
    ∑ G : HaarPattern d, ∑ m : GridIdx d (2 ^ u),
        haarWavelet d p u G m y * haarWavelet d p u G m x =
      (if binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow y =
            binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow x then
          (2 : ℝ) ^ (d * (u + 1)) else 0) -
        (if binIndex d p (2 ^ u) Nat.one_le_two_pow y =
            binIndex d p (2 ^ u) Nat.one_le_two_pow x then
          (2 : ℝ) ^ (d * u) else 0) := by
  set mx := binIndex d p (2 ^ u) Nat.one_le_two_pow x
  set my := binIndex d p (2 ^ u) Nat.one_le_two_pow y
  have hsingle : ∀ G : HaarPattern d,
      ∑ m : GridIdx d (2 ^ u), haarWavelet d p u G m y * haarWavelet d p u G m x =
        haarWavelet d p u G mx y * haarWavelet d p u G mx x := by
    intro G
    refine Finset.sum_eq_single mx ?_ ?_
    · intro m _ hne
      rw [haarWavelet_eq_zero_of_ne_binIndex u G m x hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ mx) h
  simp_rw [hsingle]
  by_cases hpar : my = mx
  · have hscale : (2 : ℝ) ^ ((d * u : ℝ) / 2) * (2 : ℝ) ^ ((d * u : ℝ) / 2) =
        (2 : ℝ) ^ (d * u) := by
      rw [← Real.rpow_add (by positivity), add_halves, ← Nat.cast_mul, Real.rpow_natCast]
    let tx : Fin d → ℝ := fun l ↦ (2 : ℝ) ^ u * x.coord l - (mx l : ℝ)
    let ty : Fin d → ℝ := fun l ↦ (2 : ℝ) ^ u * y.coord l - (mx l : ℝ)
    have htx : ∀ l : Fin d, 0 ≤ tx l ∧ tx l < 1 :=
      fun l ↦ (shifted_coord_mem_Ico_iff u mx x l).mpr rfl
    have hty : ∀ l : Fin d, 0 ≤ ty l ∧ ty l < 1 :=
      fun l ↦ (shifted_coord_mem_Ico_iff u mx y l).mpr (congrFun hpar l)
    let f : (Fin d → Bool) → ℝ :=
      fun G ↦ ∏ l : Fin d, (haarComponent (G l) (ty l) * haarComponent (G l) (tx l))
    have hsum_G :
        ∑ G : HaarPattern d, haarWavelet d p u G mx y * haarWavelet d p u G mx x =
          (2 : ℝ) ^ (d * u) * ∑ G : HaarPattern d, f G.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      simp only [haarWavelet_apply, f, tx, ty, Finset.prod_mul_distrib]
      calc
        (2 : ℝ) ^ ((d * u : ℝ) / 2) * (∏ l, haarComponent (G.1 l) (ty l)) *
            ((2 : ℝ) ^ ((d * u : ℝ) / 2) * (∏ l, haarComponent (G.1 l) (tx l)))
          = ((2 : ℝ) ^ ((d * u : ℝ) / 2) * (2 : ℝ) ^ ((d * u : ℝ) / 2)) *
              ((∏ l, haarComponent (G.1 l) (ty l)) * (∏ l, haarComponent (G.1 l) (tx l))) := by
            ring
        _ = (2 : ℝ) ^ (d * u) *
              ((∏ l, haarComponent (G.1 l) (ty l)) * (∏ l, haarComponent (G.1 l) (tx l))) := by
            rw [hscale]
    have hall :
        ∑ G : Fin d → Bool, f G = f (fun _ ↦ false) + ∑ G : HaarPattern d, f G.1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin d ↦ false))]
      congr 1
      refine Finset.sum_subtype (Finset.univ.erase (fun _ : Fin d ↦ false)) ?_ f
      intro G
      simp [Finset.mem_erase]
    have hf0 : f (fun _ ↦ false) = 1 := by
      simp only [f, haarComponent_apply, Bool.false_eq_true, ↓reduceIte, haarFather_apply]
      refine Finset.prod_eq_one fun l _ ↦ ?_
      simp [htx l, hty l]
    have hall_eval :
        ∑ G : Fin d → Bool, f G =
          if binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow y =
              binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow x then
            (2 : ℝ) ^ d else 0 := by
      have hps : ∑ G : Fin d → Bool, f G =
          ∏ l : Fin d, ∑ b : Bool, (haarComponent b (ty l) * haarComponent b (tx l)) :=
        (Fintype.prod_sum fun l b ↦ haarComponent b (ty l) * haarComponent b (tx l)).symm
      rw [hps]
      have hcoord : ∀ l : Fin d,
          ∑ b : Bool, (haarComponent b (ty l) * haarComponent b (tx l)) =
            if binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow y l =
                binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow x l then
              (2 : ℝ) else 0 := by
        intro l
        rw [Fintype.sum_bool, add_comm]
        simp only [haarComponent_apply, Bool.false_eq_true, ↓reduceIte]
        rw [haar_1d_pair_sum (hty l) (htx l)]
        have hiff := binIndex_succ_eq_iff_half u x y l (congrFun hpar l)
        by_cases h : binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow y l =
            binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow x l
        · simp only [h, ↓reduceIte]
          dsimp only [ty, tx]
          exact ite_eq_left_iff.mpr fun h' ↦ absurd (hiff.mp h) h'
        · simp only [h, ↓reduceIte]
          dsimp only [ty, tx]
          exact ite_eq_right_iff.mpr fun h' ↦ absurd (hiff.mpr h') h
      simp_rw [hcoord]
      split_ifs with hsucc
      · have hconst : ∀ l : Fin d,
            (if binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow y l =
                binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow x l then (2 : ℝ) else 0) = 2 :=
          fun l ↦ by simp [congrFun hsucc l]
        simp [hconst]
      · have hex : ∃ l : Fin d,
            binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow y l ≠
              binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow x l := by
          by_contra hall'
          push Not at hall'
          exact hsucc (funext hall')
        obtain ⟨l, hl⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])
    rw [hsum_G, show ∑ G : HaarPattern d, f G.1 = (∑ G : Fin d → Bool, f G) - 1 by linarith,
      hall_eval, ite_eq_left_iff.mpr fun h ↦ absurd hpar h]
    split_ifs with hsucc
    · rw [mul_sub, mul_one, ← pow_add, show d * u + d = d * (u + 1) by ring]
    · ring
  · have hsucc_ne : binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow y ≠
        binIndex d p (2 ^ (u + 1)) Nat.one_le_two_pow x :=
      fun h ↦ hpar (binIndex_eq_of_succ_eq u h)
    have hzero : ∀ G : HaarPattern d,
        haarWavelet d p u G mx y * haarWavelet d p u G mx x = 0 := by
      intro G
      rw [haarWavelet_eq_zero_of_ne_binIndex u G mx y (Ne.symm hpar), zero_mul]
    simp_rw [hzero]
    simp [hpar, hsucc_ne]

/-- General-dimension **Lemma 3** (Appendix C): for every dimension $d \in \mathbb{N}$, sample
size $n \ge 1$, and resolution $J \in \mathbb{N}$, the Niles-Weed & Berthet Haar wavelet estimator
$\hat{f}_{n, J}$ equals the empirical dyadic histogram density at resolution $2^J$ (equivalently
the zero-prior posterior mean histogram density) and belongs to $\mathcal{H}_J$. -/
theorem nwbLemma_general (d : ℕ) (p : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n)
    (Y : Fin n → UnitCube d p) (J : ℕ) :
    nwbDensity d p Y J =
      histogramDensity d p (2 ^ J)
        (fun j ↦ (binCount d p Nat.one_le_two_pow Y j : ℝ) / (n : ℝ)) ∧
      nwbDensity d p Y J ∈ dyadicHistDensityClass d p J := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w : GridIdx d (2 ^ J) → ℝ :=
    fun j ↦ (binCount d p Nat.one_le_two_pow Y j : ℝ) / (n : ℝ)
  have heq : nwbDensity d p Y J = histogramDensity d p (2 ^ J) w := by
    ext x
    rw [nwbDensity_apply]
    have hswap :
        ∑ u ∈ Finset.range J, ∑ G : HaarPattern d, ∑ m : GridIdx d (2 ^ u),
            nwbBeta d p Y u G m * haarWavelet d p u G m x =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ u ∈ Finset.range J, ∑ G : HaarPattern d,
            ∑ m : GridIdx d (2 ^ u),
              haarWavelet d p u G m (Y i) * haarWavelet d p u G m x := by
      calc
        ∑ u ∈ Finset.range J, ∑ G : HaarPattern d, ∑ m : GridIdx d (2 ^ u),
            nwbBeta d p Y u G m * haarWavelet d p u G m x
          = ∑ u ∈ Finset.range J, ∑ G : HaarPattern d, ∑ m : GridIdx d (2 ^ u),
              (n : ℝ)⁻¹ * ∑ i : Fin n,
                haarWavelet d p u G m (Y i) * haarWavelet d p u G m x := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun G _ ↦
              Finset.sum_congr rfl fun m _ ↦ ?_
            rw [nwbBeta_apply, mul_assoc, Finset.sum_mul]
        _ = (n : ℝ)⁻¹ * ∑ u ∈ Finset.range J, ∑ G : HaarPattern d, ∑ m : GridIdx d (2 ^ u),
              ∑ i : Fin n, haarWavelet d p u G m (Y i) * haarWavelet d p u G m x := by
            simp_rw [← Finset.mul_sum]
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ u ∈ Finset.range J, ∑ G : HaarPattern d,
              ∑ m : GridIdx d (2 ^ u),
                haarWavelet d p u G m (Y i) * haarWavelet d p u G m x := by
            congr 1
            trans ∑ u ∈ Finset.range J, ∑ i : Fin n, ∑ G : HaarPattern d,
                ∑ m : GridIdx d (2 ^ u),
                  haarWavelet d p u G m (Y i) * haarWavelet d p u G m x
            · refine Finset.sum_congr rfl fun u _ ↦ ?_
              trans ∑ G : HaarPattern d, ∑ i : Fin n, ∑ m : GridIdx d (2 ^ u),
                  haarWavelet d p u G m (Y i) * haarWavelet d p u G m x
              · refine Finset.sum_congr rfl fun G _ ↦ Finset.sum_comm
              · exact Finset.sum_comm
            · exact Finset.sum_comm
    rw [hswap]
    have htel : ∀ i : Fin n,
        ∑ u ∈ Finset.range J, ∑ G : HaarPattern d, ∑ m : GridIdx d (2 ^ u),
            haarWavelet d p u G m (Y i) * haarWavelet d p u G m x =
          (if binIndex d p (2 ^ J) Nat.one_le_two_pow (Y i) =
                binIndex d p (2 ^ J) Nat.one_le_two_pow x then
              (2 : ℝ) ^ (d * J) else 0) - 1 := by
      intro i
      let g : ℕ → ℝ := fun u ↦
        if binIndex d p (2 ^ u) Nat.one_le_two_pow (Y i) =
            binIndex d p (2 ^ u) Nat.one_le_two_pow x then
          (2 : ℝ) ^ (d * u) else 0
      have hterm : ∀ u : ℕ,
          ∑ G : HaarPattern d, ∑ m : GridIdx d (2 ^ u),
              haarWavelet d p u G m (Y i) * haarWavelet d p u G m x = g (u + 1) - g u :=
        fun u ↦ sum_haarWavelet_mul d p u (Y i) x
      simp_rw [hterm]
      rw [Finset.sum_range_sub g J]
      have hg0 : g 0 = 1 := by
        have h0 : binIndex d p (2 ^ 0) Nat.one_le_two_pow (Y i) =
            binIndex d p (2 ^ 0) Nat.one_le_two_pow x := by
          ext l
          have h1 := (binIndex d p (2 ^ 0) Nat.one_le_two_pow (Y i) l).isLt
          have h2 := (binIndex d p (2 ^ 0) Nat.one_le_two_pow x l).isLt
          omega
        simp [g, h0]
      rw [hg0]
    simp_rw [htel]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      mul_sub, inv_mul_cancel₀ hn_ne, add_sub_cancel]
    have hcount :
        ∑ i : Fin n,
            (if binIndex d p (2 ^ J) Nat.one_le_two_pow (Y i) =
                binIndex d p (2 ^ J) Nat.one_le_two_pow x then (2 : ℝ) ^ (d * J) else 0) =
          (2 : ℝ) ^ (d * J) *
            (binCount d p Nat.one_le_two_pow Y
              (binIndex d p (2 ^ J) Nat.one_le_two_pow x) : ℝ) := by
      rw [binCount_apply, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hcount, histogramDensity_apply_binIndex d p Nat.one_le_two_pow]
    simp only [w, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm J d]
    ring
  have hw : IsProbWeights w := by
    rw [isProbWeights_iff]
    refine ⟨fun j ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    simp only [w, ← Finset.sum_div, ← Nat.cast_sum, sum_binCount d p Nat.one_le_two_pow Y,
      div_self hn_ne]
  exact ⟨heq, ⟨w, hw, heq⟩⟩

/-- Equality between the Niles-Weed & Berthet density and the zero-prior posterior mean histogram
density in general dimension $d$. -/
theorem nwbDensity_eq_zeroPrior_posteriorMean (d : ℕ) (p : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n)
    (Y : Fin n → UnitCube d p) (J : ℕ) :
    nwbDensity d p Y J =
      histogramDensity d p (2 ^ J)
        (fun j ↦ posteriorMeanWeights d p Nat.one_le_two_pow (fun _ ↦ 0) Y j) := by
  rw [(nwbLemma_general d p hn Y J).1]
  congr 1
  ext j
  rw [posteriorMeanWeights_apply, alphaStar_apply, sum_alphaStar]
  simp

/-- Measure-level equality between the Niles-Weed & Berthet estimator and the zero-prior posterior
mean histogram $\bar{P}_n$ at resolution $2^J$. -/
theorem nwbMeasure_eq_zeroPrior_posteriorMeanHistogram (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {n : ℕ} (hn : 1 ≤ n) (Y : Fin n → UnitCube d p) (J : ℕ) :
    (unitCubeVolume d p : Measure (UnitCube d p)).withDensity
        (fun x ↦ ENNReal.ofReal (nwbDensity d p Y J x)) =
      (posteriorMeanHistogram d p (b := 2 ^ J) Nat.one_le_two_pow (fun _ ↦ 0) Y :
        Measure (UnitCube d p)) := by
  have hprob := isProbWeights_posteriorMeanWeights d p (b := 2 ^ J) Nat.one_le_two_pow
    (α := fun _ ↦ 0) (fun _ ↦ le_rfl) hn Y
  rw [nwbDensity_eq_zeroPrior_posteriorMean d p hn Y J, posteriorMeanHistogram_def,
    psiMap_toMeasure_of_isProbWeights d p (2 ^ J) Nat.one_le_two_pow hprob, histogramMeasure_def]

/-- **Lemma 3** (Appendix C, $d = 2$): for every sample size $n \ge 1$ and resolution $J \in
\mathbb{N}$, the 2D Niles-Weed & Berthet estimator $\hat{f}_{n, J}$ lies in $\mathcal{H}_J$ with
empirical bin probabilities $\pi_{J, \mathbf{j}} = \frac{1}{n} \sum_{i=1}^n \mathbb{I}(Y_i \in
A_{\mathbf{j}, 2^J})$. -/
theorem nwbLemma (p : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n) (Y : Fin n → UnitCube 2 p) (J : ℕ) :
    nwbDensity 2 p Y J =
      histogramDensity 2 p (2 ^ J)
        (fun j ↦ (binCount 2 p Nat.one_le_two_pow Y j : ℝ) / (n : ℝ)) ∧
      nwbDensity 2 p Y J ∈ dyadicHistDensityClass 2 p J :=
  nwbLemma_general 2 p hn Y J

/-! ### 2. NWB vs. Bayesian Histogram Bin-Count Comparison -/

/-- If $2^{J(n)(d + s)} \asymp n$ with $d \ge 1$ and $0 < s$, then the Niles-Weed & Berthet bin
count satisfies $2^{J(n) d} \asymp n^{d / (d + s)}$. -/
theorem nwbBinCount_asymptoticEquiv {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) {J : ℕ → ℕ}
    (hJ : AsymptoticEquiv (fun n ↦ (2 : ℝ) ^ ((J n : ℝ) * ((d : ℝ) + s))) (fun n ↦ (n : ℝ))) :
    AsymptoticEquiv (fun n ↦ (((2 ^ J n) ^ d : ℕ) : ℝ))
      (fun n ↦ (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + s))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hds_pos : 0 < (d : ℝ) + s := by linarith
  have hexp_pos : 0 < (d : ℝ) / ((d : ℝ) + s) := div_pos hd_pos hds_pos
  have hbase : ∀ n : ℕ,
      (((2 ^ J n) ^ d : ℕ) : ℝ) =
        ((2 : ℝ) ^ ((J n : ℝ) * ((d : ℝ) + s))) ^ ((d : ℝ) / ((d : ℝ) + s)) := by
    intro n
    rw [← Real.rpow_mul (by norm_num), mul_assoc, mul_div_cancel₀ _ hds_pos.ne',
      ← Nat.cast_mul, Real.rpow_natCast, pow_mul]
    norm_cast
  have hnn1 : ∀ n : ℕ, 0 ≤ (2 : ℝ) ^ ((J n : ℝ) * ((d : ℝ) + s)) := fun _ ↦ by positivity
  have hnn2 : ∀ n : ℕ, 0 ≤ (n : ℝ) := fun n ↦ Nat.cast_nonneg n
  have hJ' := asymptoticEquiv_iff.mp hJ
  simp_rw [hbase]
  exact asymptoticEquiv_iff.mpr
    ⟨hJ'.1.rpow hexp_pos hnn1 hnn2, hJ'.2.rpow hexp_pos hnn2 hnn1⟩

/-- In the memory-efficient regime $d \le 2v$, the Bayesian histogram bin count satisfies
$b_n^d \asymp n^{d / (2v)}$. -/
theorem bayesHist_binCount_asymptoticEquiv {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 1 ≤ v)
    (hdv : (d : ℝ) ≤ 2 * v) :
    AsymptoticEquiv (fun n ↦ (((bnSeq (knSeq d v) n) ^ d : ℕ) : ℝ))
      (fun n ↦ (n : ℝ) ^ ((d : ℝ) / (2 * v))) := by
  have hk_pow : ∀ n : ℕ, 1 ≤ n →
      (knSeq d v n) ^ d = (n : ℝ) ^ ((d : ℝ) / (2 * v)) := by
    intro n hn
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [knSeq_apply, ite_eq_left_iff.mpr fun h ↦ absurd hdv h,
      ← Real.rpow_natCast, ← Real.rpow_mul hn_nn]
    congr 1
    ring
  rw [asymptoticEquiv_iff]
  refine ⟨?_, ?_⟩
  · rw [asymptoticLe_iff]
    refine ⟨(2 : ℝ) ^ d, by positivity, 1, fun n hn ↦ ?_⟩
    have hle : (bnSeq (knSeq d v) n : ℝ) ≤ 2 * knSeq d v n :=
      bnSeq_le_two_mul_knSeq hd hv hn
    have hpow : ((bnSeq (knSeq d v) n : ℝ)) ^ d ≤ (2 * knSeq d v n) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hle d
    rw [mul_pow, hk_pow n hn] at hpow
    rw [Nat.cast_pow]
    exact hpow
  · rw [asymptoticLe_iff]
    refine ⟨1, zero_lt_one, 1, fun n hn ↦ ?_⟩
    have hle : knSeq d v n ≤ (bnSeq (knSeq d v) n : ℝ) := knSeq_le_bnSeq hd hv hn
    have hk_nn : 0 ≤ knSeq d v n := le_trans zero_le_one (one_le_knSeq hd hv hn)
    have hpow : (knSeq d v n) ^ d ≤ ((bnSeq (knSeq d v) n : ℝ)) ^ d :=
      pow_le_pow_left₀ hk_nn hle d
    rw [one_mul, Nat.cast_pow, ← hk_pow n hn]
    exact hpow

/-- Polynomial bin-count reduction of the Bayesian histogram over the Niles-Weed & Berthet
estimator whenever $d + s < 2v$: the bin-count ratio $b_n^d / 2^{J(n) d}$ is
$\lesssim n^{d / (2v) - d / (d + s)}$ with strictly negative exponent. -/
theorem bayesHist_vs_nwb_binCount_ratio {d : ℕ} (hd : 1 ≤ d) {v s : ℝ} (hv : 1 ≤ v) (hs : 0 < s)
    (hds : (d : ℝ) + s < 2 * v) {J : ℕ → ℕ}
    (hJ : AsymptoticEquiv (fun n ↦ (2 : ℝ) ^ ((J n : ℝ) * ((d : ℝ) + s))) (fun n ↦ (n : ℝ))) :
    AsymptoticLe
        (fun n ↦ (((bnSeq (knSeq d v) n) ^ d : ℕ) : ℝ) / (((2 ^ J n) ^ d : ℕ) : ℝ))
        (fun n ↦ (n : ℝ) ^ ((d : ℝ) / (2 * v) - (d : ℝ) / ((d : ℝ) + s))) ∧
      (d : ℝ) / (2 * v) - (d : ℝ) / ((d : ℝ) + s) < 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hds_pos : 0 < (d : ℝ) + s := by linarith
  have h2v_pos : 0 < 2 * v := by linarith
  have hexp_neg : (d : ℝ) / (2 * v) - (d : ℝ) / ((d : ℝ) + s) < 0 := by
    rw [sub_lt_zero]
    exact div_lt_div_of_pos_left hd_pos hds_pos hds
  have hB := (asymptoticEquiv_iff.mp (bayesHist_binCount_asymptoticEquiv hd hv (by linarith))).1
  have hN := (asymptoticEquiv_iff.mp (nwbBinCount_asymptoticEquiv hd hs hJ)).2
  rcases asymptoticLe_iff.mp hB with ⟨C₁, hC₁, N₁, hB⟩
  rcases asymptoticLe_iff.mp hN with ⟨C₂, hC₂, N₂, hN⟩
  refine ⟨asymptoticLe_iff.mpr ⟨C₁ * C₂, mul_pos hC₁ hC₂, max (max N₁ N₂) 1, fun n hn ↦ ?_⟩,
    hexp_neg⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hN2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hbn_le := hB n hN1
  have hnwb_ge := hN n hN2
  have hden_pos : (0 : ℝ) < (((2 ^ J n) ^ d : ℕ) : ℝ) := by positivity
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + s)) :=
    Real.rpow_pos_of_pos hn_pos _
  rw [Real.rpow_sub hn_pos, div_le_iff₀ hden_pos]
  calc
    (((bnSeq (knSeq d v) n) ^ d : ℕ) : ℝ)
      ≤ C₁ * (n : ℝ) ^ ((d : ℝ) / (2 * v)) := hbn_le
    _ = C₁ * ((n : ℝ) ^ ((d : ℝ) / (2 * v)) / (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + s))) *
          (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + s)) := by
        field_simp [hrpow_pos.ne']
    _ ≤ C₁ * ((n : ℝ) ^ ((d : ℝ) / (2 * v)) / (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + s))) *
          (C₂ * (((2 ^ J n) ^ d : ℕ) : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hnwb_ge (by positivity)
    _ = C₁ * C₂ * ((n : ℝ) ^ ((d : ℝ) / (2 * v)) / (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + s))) *
          (((2 ^ J n) ^ d : ℕ) : ℝ) := by
        ring

/-- Integer-$v$ corollary of `bayesHist_vs_nwb_binCount_ratio`: for integer $v \ge 1$ with
$d < 2v$ and $0 < s < 1$, we automatically have $d + s < 2v$, giving a polynomial bin-count
reduction over the Niles-Weed & Berthet estimator. -/
theorem bayesHist_vs_nwb_binCount_ratio_nat {d v : ℕ} (hd : 1 ≤ d) (hv : 1 ≤ v) (hdv : d < 2 * v)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {J : ℕ → ℕ}
    (hJ : AsymptoticEquiv (fun n ↦ (2 : ℝ) ^ ((J n : ℝ) * ((d : ℝ) + s))) (fun n ↦ (n : ℝ))) :
    AsymptoticLe
        (fun n ↦ (((bnSeq (knSeq d (v : ℝ)) n) ^ d : ℕ) : ℝ) / (((2 ^ J n) ^ d : ℕ) : ℝ))
        (fun n ↦ (n : ℝ) ^ ((d : ℝ) / (2 * (v : ℝ)) - (d : ℝ) / ((d : ℝ) + s))) ∧
      (d : ℝ) / (2 * (v : ℝ)) - (d : ℝ) / ((d : ℝ) + s) < 0 := by
  have hds : (d : ℝ) + s < 2 * (v : ℝ) := by
    have hnat : (d : ℝ) + 1 ≤ 2 * (v : ℝ) := by exact_mod_cast (show d + 1 ≤ 2 * v by omega)
    linarith
  exact bayesHist_vs_nwb_binCount_ratio hd (by exact_mod_cast hv) hs0 hds hJ

/-! ### 3. Section 5: 1D Histogram CDF, Quantile Function, Counterexample, and Sharp Repair -/

/-- Prefix cumulative probability $\sum_{t < k} \pi_t$ of a 1D histogram weight vector
$\pi : \mathrm{Fin}\,b \to \mathbb{R}$. -/
def histCumWeight (b : ℕ) (π : Fin b → ℝ) (k : ℕ) : ℝ :=
  ∑ t : Fin b, if (t : ℕ) < k then π t else 0

/-- Unapplied definition of `histCumWeight`. -/
theorem histCumWeight_def (b : ℕ) (π : Fin b → ℝ) :
    histCumWeight b π = fun k ↦ ∑ t : Fin b, if (t : ℕ) < k then π t else 0 := by
  rfl

/-- Pointwise evaluation of `histCumWeight`. -/
@[simp]
theorem histCumWeight_apply (b : ℕ) (π : Fin b → ℝ) (k : ℕ) :
    histCumWeight b π k = ∑ t : Fin b, if (t : ℕ) < k then π t else 0 := by
  rfl

/-- The empty prefix cumulative weight is `0`. -/
theorem histCumWeight_zero (b : ℕ) (π : Fin b → ℝ) :
    histCumWeight b π 0 = 0 := by
  simp [histCumWeight_apply]

/-- The full prefix cumulative weight equals $\sum_t \pi_t$. -/
theorem histCumWeight_self (b : ℕ) (π : Fin b → ℝ) :
    histCumWeight b π b = ∑ t : Fin b, π t := by
  rw [histCumWeight_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [t.isLt]

/-- One-step increment of `histCumWeight` at bin index `j`. -/
theorem histCumWeight_succ (b : ℕ) (π : Fin b → ℝ) (j : Fin b) :
    histCumWeight b π (j.1 + 1) = histCumWeight b π j.1 + π j := by
  simp only [histCumWeight_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hlt : ¬ (j : ℕ) < (j : ℕ) := lt_irrefl _
  have hlt' : (j : ℕ) < (j : ℕ) + 1 := Nat.lt_succ_self _
  simp only [hlt, hlt', ↓reduceIte, zero_add]
  rw [add_comm (π j)]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hne : (t : ℕ) ≠ (j : ℕ) := fun h ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h)
  have hiff : (t : ℕ) < (j : ℕ) + 1 ↔ (t : ℕ) < (j : ℕ) := by omega
  simp [hiff]

private lemma histCumWeight_mono {b : ℕ} {π : Fin b → ℝ} (hπ : ∀ t, 0 ≤ π t)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    histCumWeight b π k₁ ≤ histCumWeight b π k₂ := by
  simp only [histCumWeight_apply]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hk) h2
  · exact hπ t
  · exact le_rfl

/-- Exact 1D histogram cumulative distribution function
$\bar{F}(x) = \int_0^x \sum_{j=0}^{b-1} b \pi_j \mathbf{1}_{[j/b, (j+1)/b)}(t)\,dt$ on $[0, 1]$,
extended continuously by $0$ on $(-\infty, 0]$ and $\sum_j \pi_j$ on $[1, \infty)$. -/
def histCDF1D (b : ℕ) (π : Fin b → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin b, π j * max 0 (min 1 ((b : ℝ) * x - (j : ℝ)))

/-- Unapplied definition of `histCDF1D`. -/
theorem histCDF1D_def (b : ℕ) (π : Fin b → ℝ) :
    histCDF1D b π = fun x ↦ ∑ j : Fin b, π j * max 0 (min 1 ((b : ℝ) * x - (j : ℝ))) := by
  rfl

/-- Pointwise evaluation of `histCDF1D`. -/
@[simp]
theorem histCDF1D_apply (b : ℕ) (π : Fin b → ℝ) (x : ℝ) :
    histCDF1D b π x = ∑ j : Fin b, π j * max 0 (min 1 ((b : ℝ) * x - (j : ℝ))) := by
  rfl

/-- Exact affine formula for `histCDF1D` on the $k$-th bin $[k / b, (k + 1) / b]$. -/
theorem histCDF1D_apply_of_mem_bin {b : ℕ} (hb : 1 ≤ b) (π : Fin b → ℝ) (k : Fin b) {x : ℝ}
    (hx1 : (k : ℝ) / (b : ℝ) ≤ x) (hx2 : x ≤ ((k : ℝ) + 1) / (b : ℝ)) :
    histCDF1D b π x = histCumWeight b π k.1 + π k * ((b : ℝ) * x - (k : ℝ)) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hbx1 : (k : ℝ) ≤ (b : ℝ) * x := by
    have := (div_le_iff₀ hb_pos).mp hx1; linarith
  have hbx2 : (b : ℝ) * x ≤ (k : ℝ) + 1 := by
    have := (le_div_iff₀ hb_pos).mp hx2; linarith
  rw [histCDF1D_apply, histCumWeight_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hk_term : max 0 (min 1 ((b : ℝ) * x - (k : ℝ))) = (b : ℝ) * x - (k : ℝ) := by
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hnot : ¬ (k : ℕ) < (k : ℕ) := lt_irrefl _
  simp only [hk_term, hnot, ↓reduceIte, zero_add]
  rw [add_comm (π k * ((b : ℝ) * x - (k : ℝ)))]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
  split_ifs with hlt
  · have hjle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · have hkle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show (k : ℕ) + 1 ≤ (j : ℕ) by omega)
    rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]

/-- For every $x \in \mathbb{R}$, `histCDF1D` equals the Lebesgue integral of the 1D histogram
density over $[0, x)$. -/
theorem histCDF1D_eq_integral {b : ℕ} (hb : 1 ≤ b) (π : Fin b → ℝ) (x : ℝ) :
    histCDF1D b π x =
      ∫ t in Set.Ico (0 : ℝ) x,
        ∑ j : Fin b,
          (b : ℝ) * π j *
            Set.indicator (Set.Ico ((j : ℝ) / (b : ℝ)) (((j : ℝ) + 1) / (b : ℝ))) 1 t := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hint : ∀ j : Fin b,
      IntegrableOn
        (fun t : ℝ ↦ (b : ℝ) * π j *
          Set.indicator (Set.Ico ((j : ℝ) / (b : ℝ)) (((j : ℝ) + 1) / (b : ℝ))) 1 t)
        (Set.Ico (0 : ℝ) x) := by
    intro j
    have hconst : IntegrableOn (fun _ : ℝ ↦ (b : ℝ) * π j) (Set.Ico (0 : ℝ) x) :=
      integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    have hind : IntegrableOn
        (Set.indicator (Set.Ico ((j : ℝ) / (b : ℝ)) (((j : ℝ) + 1) / (b : ℝ)))
          (fun _ : ℝ ↦ (b : ℝ) * π j)) (Set.Ico (0 : ℝ) x) :=
      hconst.indicator measurableSet_Ico
    refine hind.congr_fun (fun t _ ↦ ?_) measurableSet_Ico
    by_cases ht : t ∈ Set.Ico ((j : ℝ) / (b : ℝ)) (((j : ℝ) + 1) / (b : ℝ)) <;> simp [ht]
  rw [integral_finsetSum _ fun j _ ↦ hint j, histCDF1D_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq_fn :
      (fun t : ℝ ↦ (b : ℝ) * π j *
        Set.indicator (Set.Ico ((j : ℝ) / (b : ℝ)) (((j : ℝ) + 1) / (b : ℝ))) 1 t) =
      Set.indicator (Set.Ico ((j : ℝ) / (b : ℝ)) (((j : ℝ) + 1) / (b : ℝ)))
        (fun _ ↦ (b : ℝ) * π j) := by
    ext t
    by_cases ht : t ∈ Set.Ico ((j : ℝ) / (b : ℝ)) (((j : ℝ) + 1) / (b : ℝ)) <;> simp [ht]
  rw [heq_fn, setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
    Set.Ico_inter_Ico, max_eq_right (div_nonneg (Nat.cast_nonneg _) hb_pos.le),
    Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal']
  have hmul : (b : ℝ) * max (min x (((j : ℝ) + 1) / (b : ℝ)) - (j : ℝ) / (b : ℝ)) 0 =
      max 0 (min 1 ((b : ℝ) * x - (j : ℝ))) := by
    rw [max_comm, mul_max_of_nonneg _ _ hb_pos.le, mul_zero, mul_sub,
      mul_min_of_nonneg _ _ hb_pos.le, mul_div_cancel₀ _ hb_pos.ne',
      mul_div_cancel₀ _ hb_pos.ne', ← min_sub_sub_right]
    congr 1
    rw [min_comm]
    congr 1
    ring
  calc
    π j * max 0 (min 1 ((b : ℝ) * x - (j : ℝ)))
      = π j * ((b : ℝ) * max (min x (((j : ℝ) + 1) / (b : ℝ)) - (j : ℝ) / (b : ℝ)) 0) := by
        rw [hmul]
    _ = max (min x (((j : ℝ) + 1) / (b : ℝ)) - (j : ℝ) / (b : ℝ)) 0 * ((b : ℝ) * π j) := by
        ring

/-- Strict monotonicity of `histCDF1D` on $[0, 1]$ when all bin weights are strictly positive. -/
theorem histCDF1D_strictMonoOn {b : ℕ} (hb : 1 ≤ b) {π : Fin b → ℝ} (hπ : ∀ j, 0 < π j) :
    StrictMonoOn (histCDF1D b π) (Set.Icc (0 : ℝ) 1) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hx₁_lt : x₁ < 1 := lt_of_lt_of_le hlt hx₂.2
  have hk_lt : ⌊(b : ℝ) * x₁⌋₊ < b :=
    (Nat.floor_lt (mul_nonneg hb_pos.le hx₁.1)).mpr (by nlinarith)
  let k : Fin b := ⟨⌊(b : ℝ) * x₁⌋₊, hk_lt⟩
  have hbx₁_lo : (k : ℝ) ≤ (b : ℝ) * x₁ := Nat.floor_le (mul_nonneg hb_pos.le hx₁.1)
  have hbx₁_hi : (b : ℝ) * x₁ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [histCDF1D_apply, histCDF1D_apply]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (hπ j).le
    exact max_le_max_left 0 (min_le_min_left 1 (by nlinarith))
  · refine mul_lt_mul_of_pos_left ?_ (hπ k)
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have hlt' : (b : ℝ) * x₁ - (k : ℝ) < min 1 ((b : ℝ) * x₂ - (k : ℝ)) :=
      lt_min (by linarith) (by nlinarith)
    exact lt_of_lt_of_le hlt' (le_max_right _ _)

/-- Literal Equation (5.1) from Section 5.1 of the paper, which uses uniform bin indicators
$\mathbb{I}((j-1)/b \le z < j/b)$ in place of cumulative-probability indicators. -/
def histQuantile1D_paper (b : ℕ) (π : Fin b → ℝ) (z : ℝ) : ℝ :=
  ∑ j : Fin b,
    (if (j : ℝ) / (b : ℝ) ≤ z ∧ z < ((j : ℝ) + 1) / (b : ℝ) then (1 : ℝ) else 0) *
      ((j : ℝ) / (b : ℝ) + (z - histCumWeight b π j.1) / ((b : ℝ) * π j))

/-- Unapplied definition of `histQuantile1D_paper`. -/
theorem histQuantile1D_paper_def (b : ℕ) (π : Fin b → ℝ) :
    histQuantile1D_paper b π = fun z ↦
      ∑ j : Fin b,
        (if (j : ℝ) / (b : ℝ) ≤ z ∧ z < ((j : ℝ) + 1) / (b : ℝ) then (1 : ℝ) else 0) *
          ((j : ℝ) / (b : ℝ) + (z - histCumWeight b π j.1) / ((b : ℝ) * π j)) := by
  rfl

/-- Pointwise evaluation of `histQuantile1D_paper`. -/
@[simp]
theorem histQuantile1D_paper_apply (b : ℕ) (π : Fin b → ℝ) (z : ℝ) :
    histQuantile1D_paper b π z =
      ∑ j : Fin b,
        (if (j : ℝ) / (b : ℝ) ≤ z ∧ z < ((j : ℝ) + 1) / (b : ℝ) then (1 : ℝ) else 0) *
          ((j : ℝ) / (b : ℝ) + (z - histCumWeight b π j.1) / ((b : ℝ) * π j)) := by
  rfl

/-- Sharp repair of Equation (5.1): the true 1D histogram quantile function on $[0, 1)$, using
cumulative-probability indicators $\mathbb{I}(\sum_{t < j} \pi_t \le z < \sum_{t \le j} \pi_t)$. -/
def histQuantile1D_repaired (b : ℕ) (π : Fin b → ℝ) (z : ℝ) : ℝ :=
  ∑ j : Fin b,
    (if histCumWeight b π j.1 ≤ z ∧ z < histCumWeight b π (j.1 + 1) then (1 : ℝ) else 0) *
      ((j : ℝ) / (b : ℝ) + (z - histCumWeight b π j.1) / ((b : ℝ) * π j))

/-- Unapplied definition of `histQuantile1D_repaired`. -/
theorem histQuantile1D_repaired_def (b : ℕ) (π : Fin b → ℝ) :
    histQuantile1D_repaired b π = fun z ↦
      ∑ j : Fin b,
        (if histCumWeight b π j.1 ≤ z ∧ z < histCumWeight b π (j.1 + 1) then (1 : ℝ) else 0) *
          ((j : ℝ) / (b : ℝ) + (z - histCumWeight b π j.1) / ((b : ℝ) * π j)) := by
  rfl

/-- Pointwise evaluation of `histQuantile1D_repaired`. -/
@[simp]
theorem histQuantile1D_repaired_apply (b : ℕ) (π : Fin b → ℝ) (z : ℝ) :
    histQuantile1D_repaired b π z =
      ∑ j : Fin b,
        (if histCumWeight b π j.1 ≤ z ∧ z < histCumWeight b π (j.1 + 1) then (1 : ℝ) else 0) *
          ((j : ℝ) / (b : ℝ) + (z - histCumWeight b π j.1) / ((b : ℝ) * π j)) := by
  rfl

/-- Counterexample refuting the literal Equation (5.1) formula: for $b = 2$, strictly positive
probability weights $\pi = (1/4, 3/4)$, and $z = 3/8 \in (0, 1)$, `histQuantile1D_paper` returns
$3/4$ with CDF value $5/8 \neq 3/8$ (whereas the true quantile is $7/12$). -/
theorem eq_6_1_quantile_counterexample :
    let π : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    IsProbWeights π ∧ (∀ j, 0 < π j) ∧
      histQuantile1D_paper 2 π (3 / 8) = 3 / 4 ∧
      histCDF1D 2 π (histQuantile1D_paper 2 π (3 / 8)) = 5 / 8 ∧
      histCDF1D 2 π (histQuantile1D_paper 2 π (3 / 8)) ≠ 3 / 8 := by
  intro π
  have hprob : IsProbWeights π := by
    rw [isProbWeights_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j <;> norm_num [π]
    · simp [π, Fin.sum_univ_two]; norm_num
  have hpos : ∀ j, 0 < π j := fun j ↦ by fin_cases j <;> norm_num [π]
  have hq : histQuantile1D_paper 2 π (3 / 8) = 3 / 4 := by
    simp only [histQuantile1D_paper_apply, Fin.sum_univ_two, histCumWeight_apply,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, π]
    norm_num
  have hcdf : histCDF1D 2 π (histQuantile1D_paper 2 π (3 / 8)) = 5 / 8 := by
    rw [hq]
    simp only [histCDF1D_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, π]
    norm_num
  exact ⟨hprob, hpos, hq, hcdf, by rw [hcdf]; norm_num⟩

private lemma existsUnique_histCumWeight_bin {b : ℕ} {π : Fin b → ℝ}
    (hprob : IsProbWeights π) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∃! j : Fin b, histCumWeight b π j.1 ≤ z ∧ z < histCumWeight b π (j.1 + 1) := by
  let S : Finset (Fin (b + 1)) :=
    Finset.univ.filter fun k : Fin (b + 1) ↦ histCumWeight b π k.1 ≤ z
  have h0_mem : (⟨0, Nat.zero_lt_succ b⟩ : Fin (b + 1)) ∈ S := by
    simp [S, hz0]
  have hS_ne : S.Nonempty := ⟨⟨0, Nat.zero_lt_succ b⟩, h0_mem⟩
  let kmax : Fin (b + 1) := S.max' hS_ne
  have hkmax_mem : kmax ∈ S := Finset.max'_mem S hS_ne
  have hkmax_le : histCumWeight b π kmax.1 ≤ z := (Finset.mem_filter.mp hkmax_mem).2
  have hprob' := (isProbWeights_iff π).mp hprob
  have hkmax_lt : kmax.1 < b := by
    by_contra hge
    have heq : kmax.1 = b := by omega
    rw [heq, histCumWeight_self, hprob'.2] at hkmax_le
    linarith
  let j₀ : Fin b := ⟨kmax.1, hkmax_lt⟩
  have hj₀_hi : z < histCumWeight b π (j₀.1 + 1) := by
    by_contra hnot
    push Not at hnot
    have hnext_mem : (⟨j₀.1 + 1, Nat.succ_lt_succ hkmax_lt⟩ : Fin (b + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    have hle : (⟨j₀.1 + 1, Nat.succ_lt_succ hkmax_lt⟩ : Fin (b + 1)) ≤ kmax :=
      Finset.le_max' S _ hnext_mem
    have hval : j₀.1 + 1 ≤ kmax.1 := Fin.le_def.mp hle
    dsimp only [j₀] at hval
    omega
  refine ⟨j₀, ⟨hkmax_le, hj₀_hi⟩, fun j hj ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hmono := histCumWeight_mono hprob'.1 (Nat.succ_le_of_lt hlt)
    linarith [hj.2, hkmax_le]
  · have hmono := histCumWeight_mono hprob'.1 (Nat.succ_le_of_lt hgt)
    linarith [hj₀_hi, hj.1]

/-- Sharp repair theorem for Equation (5.1): for any $b \ge 1$ and strictly positive probability
weights $\pi : \mathrm{Fin}\,b \to \mathbb{R}$, `histQuantile1D_repaired b π` maps $[0, 1)$ into
$[0, 1)$ and is an exact right inverse of `histCDF1D b π`. -/
theorem histCDF1D_histQuantile1D_repaired {b : ℕ} (hb : 1 ≤ b) {π : Fin b → ℝ}
    (hprob : IsProbWeights π) (hpos : ∀ j, 0 < π j) {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    histQuantile1D_repaired b π z ∈ Set.Ico (0 : ℝ) 1 ∧
      histCDF1D b π (histQuantile1D_repaired b π z) = z := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  obtain ⟨j, hj, hj_uniq⟩ := existsUnique_histCumWeight_bin hprob hz.1 hz.2
  have hq : histQuantile1D_repaired b π z =
      (j : ℝ) / (b : ℝ) + (z - histCumWeight b π j.1) / ((b : ℝ) * π j) := by
    rw [histQuantile1D_repaired_apply, Finset.sum_eq_single j]
    · simp only [hj, and_self, ↓reduceIte, one_mul]
    · intro k _ hkj
      have hnot : ¬ (histCumWeight b π k.1 ≤ z ∧ z < histCumWeight b π (k.1 + 1)) :=
        fun hk ↦ hkj (hj_uniq k hk)
      simp only [hnot, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hdiff_nn : 0 ≤ z - histCumWeight b π j.1 := sub_nonneg.mpr hj.1
  have hdiff_lt : z - histCumWeight b π j.1 < π j := by
    have := hj.2
    rw [histCumWeight_succ] at this
    linarith
  have hfrac_nn : 0 ≤ (z - histCumWeight b π j.1) / ((b : ℝ) * π j) :=
    div_nonneg hdiff_nn (mul_pos hb_pos (hpos j)).le
  have hfrac_lt : (z - histCumWeight b π j.1) / ((b : ℝ) * π j) < 1 / (b : ℝ) := by
    rw [div_lt_div_iff₀ (mul_pos hb_pos (hpos j)) hb_pos]
    nlinarith
  have hq_lo : (j : ℝ) / (b : ℝ) ≤ histQuantile1D_repaired b π z := by linarith
  have hq_hi : histQuantile1D_repaired b π z < ((j : ℝ) + 1) / (b : ℝ) := by
    have hsplit : ((j : ℝ) + 1) / (b : ℝ) = (j : ℝ) / (b : ℝ) + 1 / (b : ℝ) := by ring
    linarith
  have hj_le : ((j : ℝ) + 1) / (b : ℝ) ≤ 1 := by
    rw [div_le_one hb_pos]
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hmem : histQuantile1D_repaired b π z ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hb_pos.le) hq_lo, lt_of_lt_of_le hq_hi hj_le⟩
  have hcdf : histCDF1D b π (histQuantile1D_repaired b π z) = z := by
    rw [histCDF1D_apply_of_mem_bin hb π j hq_lo hq_hi.le, hq]
    have hπj : π j ≠ 0 := (hpos j).ne'
    field_simp [hb_pos.ne', hπj]
    ring
  exact ⟨hmem, hcdf⟩

/-- Generalized-inverse characterization: under the same hypotheses, `histQuantile1D_repaired b π z`
coincides with $\inf \{x \in [0, 1] \mid \bar{F}(x) \ge z\}$. -/
theorem histQuantile1D_repaired_eq_sInf {b : ℕ} (hb : 1 ≤ b) {π : Fin b → ℝ}
    (hprob : IsProbWeights π) (hpos : ∀ j, 0 < π j) {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    histQuantile1D_repaired b π z =
      sInf {x ∈ Set.Icc (0 : ℝ) 1 | z ≤ histCDF1D b π x} := by
  obtain ⟨hmem, hcdf⟩ := histCDF1D_histQuantile1D_repaired hb hprob hpos hz
  have hleast : IsLeast {x ∈ Set.Icc (0 : ℝ) 1 | z ≤ histCDF1D b π x}
      (histQuantile1D_repaired b π z) := by
    refine ⟨⟨⟨hmem.1, hmem.2.le⟩, hcdf.ge⟩, fun x hx ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hstrict := histCDF1D_strictMonoOn hb hpos hx.1 ⟨hmem.1, hmem.2.le⟩ hlt
    linarith [hx.2, hcdf]
  exact hleast.csInf_eq.symm

/-! ### 4. Section 5: The $\mathrm{Split}(a, e)$ Probability Density -/

/-- The $\mathrm{Split}(a, e)$ density on $[0, 1]$ from Section 5.1 (Simulation 2), with
disconnected support $[0, e) \cup [1 - e, 1)$ and intercept $b = (1 - a e^2) / (2 e)$. -/
def splitDensity (a e x : ℝ) : ℝ :=
  let b := (1 - a * e ^ 2) / (2 * e)
  (if 0 ≤ x ∧ x < e then a * x + b else 0) +
    (if 1 - e ≤ x ∧ x < 1 then a * x + b - (1 - e) * a else 0)

/-- Unapplied definition of `splitDensity`. -/
theorem splitDensity_def (a e : ℝ) :
    splitDensity a e = fun x ↦
      let b := (1 - a * e ^ 2) / (2 * e)
      (if 0 ≤ x ∧ x < e then a * x + b else 0) +
        (if 1 - e ≤ x ∧ x < 1 then a * x + b - (1 - e) * a else 0) := by
  rfl

/-- Pointwise evaluation of `splitDensity`. -/
@[simp]
theorem splitDensity_apply (a e x : ℝ) :
    splitDensity a e x =
      (if 0 ≤ x ∧ x < e then a * x + (1 - a * e ^ 2) / (2 * e) else 0) +
        (if 1 - e ≤ x ∧ x < 1 then
          a * x + (1 - a * e ^ 2) / (2 * e) - (1 - e) * a else 0) := by
  rfl

/-- Nonnegativity of `splitDensity a e` on $\mathbb{R}$ for $0 < e < 1/2$ and
$0 < a < 1 / e^2$. -/
theorem splitDensity_nonneg {a e : ℝ} (he0 : 0 < e) (_he1 : e < 1 / 2)
    (ha0 : 0 < a) (ha1 : a < 1 / e ^ 2) (x : ℝ) :
    0 ≤ splitDensity a e x := by
  have hae : a * e ^ 2 < 1 := by
    have := (lt_div_iff₀ (sq_pos_of_pos he0)).mp ha1
    linarith
  have hb_pos : 0 < (1 - a * e ^ 2) / (2 * e) := div_pos (by linarith) (by linarith)
  rw [splitDensity_apply]
  refine add_nonneg ?_ ?_
  · split_ifs with h1
    · nlinarith [h1.1]
    · exact le_rfl
  · split_ifs with h2
    · have : a * x + (1 - a * e ^ 2) / (2 * e) - (1 - e) * a =
          a * (x - (1 - e)) + (1 - a * e ^ 2) / (2 * e) := by ring
      rw [this]
      nlinarith [h2.1]
    · exact le_rfl

/-- The $\mathrm{Split}(a, e)$ density vanishes identically on the middle gap $[e, 1 - e)$ of
Lebesgue measure $1 - 2e > 0$. -/
theorem splitDensity_zero_gap {a e x : ℝ} (hx : x ∈ Set.Ico e (1 - e)) :
    splitDensity a e x = 0 := by
  rw [splitDensity_apply]
  have h1 : ¬ (0 ≤ x ∧ x < e) := fun h ↦ not_lt_of_ge hx.1 h.2
  have h2 : ¬ (1 - e ≤ x ∧ x < 1) := fun h ↦ not_le_of_gt hx.2 h.1
  simp only [h1, h2, ↓reduceIte, add_zero]

private lemma intervalIntegral_affine (c₁ c₂ u v : ℝ) :
    ∫ x in u..v, (c₁ * x + c₂) = c₁ * ((v ^ 2 - u ^ 2) / 2) + c₂ * (v - u) := by
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ c₁ * x) volume u v :=
    (continuous_const.mul continuous_id).intervalIntegrable u v
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ c₂) volume u v :=
    continuous_const.intervalIntegrable u v
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul, mul_comm (v - u) c₂]

/-- Normalization: for $0 < e < 1/2$ and $0 < a < 1 / e^2$, `splitDensity a e` integrates to $1$
on $[0, 1]$. -/
theorem integral_splitDensity_eq_one {a e : ℝ} (he0 : 0 < e) (he1 : e < 1 / 2)
    (_ha0 : 0 < a) (_ha1 : a < 1 / e ^ 2) :
    ∫ x in Set.Icc (0 : ℝ) 1, splitDensity a e x = 1 := by
  set b := (1 - a * e ^ 2) / (2 * e)
  let f₁ : ℝ → ℝ := Set.indicator (Set.Ico 0 e) (fun x ↦ a * x + b)
  let f₂ : ℝ → ℝ := Set.indicator (Set.Ico (1 - e) 1) (fun x ↦ a * x + (b - (1 - e) * a))
  have hsplit : splitDensity a e = fun x ↦ f₁ x + f₂ x := by
    ext x
    simp only [splitDensity_apply, f₁, f₂, b, Set.indicator, Set.mem_Ico]
    congr 1
    split_ifs <;> ring
  have hint1 : IntegrableOn f₁ (Set.Icc (0 : ℝ) 1) :=
    ((continuous_const.mul continuous_id).add continuous_const).integrableOn_Icc.indicator
      measurableSet_Ico
  have hint2 : IntegrableOn f₂ (Set.Icc (0 : ℝ) 1) :=
    ((continuous_const.mul continuous_id).add continuous_const).integrableOn_Icc.indicator
      measurableSet_Ico
  have hsub1 : Set.Icc (0 : ℝ) 1 ∩ Set.Ico 0 e = Set.Ico 0 e :=
    Set.inter_eq_right.mpr fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hsub2 : Set.Icc (0 : ℝ) 1 ∩ Set.Ico (1 - e) 1 = Set.Ico (1 - e) 1 :=
    Set.inter_eq_right.mpr fun x hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
  have hI1 : ∫ x in Set.Icc (0 : ℝ) 1, f₁ x = a * (e ^ 2 / 2) + b * e := by
    rw [setIntegral_indicator measurableSet_Ico, hsub1, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le he0.le, intervalIntegral_affine]
    ring
  have hI2 : ∫ x in Set.Icc (0 : ℝ) 1, f₂ x = a * (e ^ 2 / 2) + b * e := by
    rw [setIntegral_indicator measurableSet_Ico, hsub2, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : 1 - e ≤ 1), intervalIntegral_affine]
    ring
  rw [hsplit, integral_add hint1 hint2, hI1, hI2]
  simp only [b]
  field_simp [he0.ne']
  ring

end Papers.arxiv_2307_10099
