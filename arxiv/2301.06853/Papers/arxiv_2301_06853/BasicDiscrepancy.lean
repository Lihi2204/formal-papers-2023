module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "The
   BMO-discrepancy suffers from the curse of dimensionality", arXiv:2301.06853,
   https://arxiv.org/abs/2301.06853v1, DOI: https://doi.org/10.1016/j.jco.2023.101739. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06853.Defs
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Basic Discrepancy, Minimal Discrepancy, and Dyadic Index Properties

Elementary properties of normalized local, star $L_p$, and extreme $L_p$ discrepancies,
$N$-th minimal and inverse discrepancies, and dyadic interval and Haar index bridges on $[0, 1)^d$.

## Main declarations

* `Papers.arxiv_2301_06853.normalizedLocalDiscrepancy_zero_pts`,
  `Papers.arxiv_2301_06853.normalizedLocalDiscrepancy_of_pos`,
  `Papers.arxiv_2301_06853.abs_normalizedLocalDiscrepancy_le_one`,
  `Papers.arxiv_2301_06853.abs_anchoredDiscrepancyFun_le_one`:
  basic identities and unit bounds for normalized local and anchored discrepancies.
* `Papers.arxiv_2301_06853.lpStarDiscrepancy_two_eq`,
  `Papers.arxiv_2301_06853.lpExtremeDiscrepancy_two_eq`,
  `Papers.arxiv_2301_06853.normL2StarDiscrepancy_of_pos`,
  `Papers.arxiv_2301_06853.normL2ExtremeDiscrepancy_of_pos`,
  `Papers.arxiv_2301_06853.normLinfStarDiscrepancy_of_pos`:
  $p = 2$ specializations and bridges to unnormalized discrepancies.
* `Papers.arxiv_2301_06853.nthMinimalDiscrepancy_zero`,
  `Papers.arxiv_2301_06853.nthMinimalDiscrepancy_le`,
  `Papers.arxiv_2301_06853.le_nthMinimalDiscrepancy_iff`,
  `Papers.arxiv_2301_06853.nthMinimalDiscrepancy_le_injective`,
  `Papers.arxiv_2301_06853.discAttainmentSet_eq_of_initialDiscrepancy_pos`,
  `Papers.arxiv_2301_06853.inverseDiscrepancy_mem`,
  `Papers.arxiv_2301_06853.inverseDiscrepancy_le_of_mem`,
  `Papers.arxiv_2301_06853.suffersCurseOfDimensionality_iff_of_nonempty`:
  order and attainment properties for $\mathrm{disc}_\bullet(N, d)$ and $N_\bullet(\varepsilon, d)$.
* `Papers.arxiv_2301_06853.card_dyadicPosFinset`,
  `Papers.arxiv_2301_06853.volume_real_dyadicIntervalBox`,
  `Papers.arxiv_2301_06853.dyadicHaar1D_natCast`,
  `Papers.arxiv_2301_06853.toHaarIndex_inUnitCube_iff`,
  `Papers.arxiv_2301_06853.haarNormSq_toHaarIndex`:
  combinatorial, measure-theoretic, and $L^2$-norm identities for dyadic boxes and Haar wavelets.

## Source correspondence

* `main.tex` (`arXiv:2301.06853v1`), lines 84–166.

## Formalization notes

None in this module; see `Papers/arxiv_2301_06853/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_06853

open MeasureTheory PaperLib.MeasureTheory Set NumberTheory.Discrepancy
open scoped BigOperators ENNReal

/-! ### 1. Basic Properties of Normalized Discrepancies -/

@[simp] theorem normalizedLocalDiscrepancy_zero_pts {d : ℕ}
    (P : Fin 0 → Fin d → ℝ) (B : Set (Fin d → ℝ)) :
    normalizedLocalDiscrepancy P B = -volume.real B := rfl

/-- For $N \ge 1$, `normalizedLocalDiscrepancy P B` equals `localDiscrepancy P B / N`. -/
theorem normalizedLocalDiscrepancy_of_pos {d N : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Fin d → ℝ) (B : Set (Fin d → ℝ)) :
    normalizedLocalDiscrepancy P B = localDiscrepancy P B / (N : ℝ) := by
  have hN0 : N ≠ 0 := by omega
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  rw [normalizedLocalDiscrepancy_def, ite_eq_right hN0, localDiscrepancy_def]
  field_simp [hNr]

/-- Explicit difference formula for `normalizedLocalDiscrepancy` when $N \ge 1$. -/
theorem normalizedLocalDiscrepancy_eq_div_sub {d N : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Fin d → ℝ) (B : Set (Fin d → ℝ)) :
    normalizedLocalDiscrepancy P B = (pointCount P B : ℝ) / (N : ℝ) - volume.real B := by
  rw [normalizedLocalDiscrepancy_def, ite_eq_right (by omega)]

@[simp] theorem normalizedLocalDiscrepancy_empty_set {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normalizedLocalDiscrepancy P (∅ : Set (Fin d → ℝ)) = 0 := by
  rw [normalizedLocalDiscrepancy_def]; split_ifs <;> simp

/-- If $\lambda_d(B) \le 1$, then $|\Delta_{\mathcal{P}}(B)| \le 1$. -/
theorem abs_normalizedLocalDiscrepancy_le_one {d N : ℕ}
    (P : Fin N → Fin d → ℝ) {B : Set (Fin d → ℝ)} (hvol : volume.real B ≤ 1) :
    |normalizedLocalDiscrepancy P B| ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [normalizedLocalDiscrepancy_zero_pts, abs_neg, abs_of_nonneg measureReal_nonneg]
    exact hvol
  · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [normalizedLocalDiscrepancy_of_pos hN, abs_div, abs_of_pos hNr, div_le_one hNr]
    exact abs_localDiscrepancy_le P hvol

/-- For $N = 0$ and $t \ge 0$, $\Delta_\emptyset([0, t)) = -\prod_{i=1}^d t_i$. -/
theorem anchoredDiscrepancyFun_zero_pts {d : ℕ} (P : Fin 0 → Fin d → ℝ)
    {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i) :
    anchoredDiscrepancyFun P t = -∏ i : Fin d, t i := by
  rw [anchoredDiscrepancyFun_apply, normalizedLocalDiscrepancy_zero_pts,
    volume_real_axisBox_zero ht]

/-- For $N \ge 1$, `anchoredDiscrepancyFun P t` equals `localDiscrepancy P (axisBox 0 t) / N`. -/
theorem anchoredDiscrepancyFun_of_pos {d N : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Fin d → ℝ) (t : Fin d → ℝ) :
    anchoredDiscrepancyFun P t = localDiscrepancy P (axisBox 0 t) / (N : ℝ) :=
  normalizedLocalDiscrepancy_of_pos hN P (axisBox 0 t)

/-- On $[0, 1]^d$, $|\Delta_{\mathcal{P}}([0, t))| \le 1$. -/
theorem abs_anchoredDiscrepancyFun_le_one {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {t : Fin d → ℝ} (ht : t ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    |anchoredDiscrepancyFun P t| ≤ 1 := by
  refine abs_normalizedLocalDiscrepancy_le_one P ?_
  rw [volume_real_axisBox_zero fun i ↦ ht.1 i]
  exact Finset.prod_le_one₀ (fun i _ ↦ ht.1 i) (fun i _ ↦ ht.2 i)

/-- Nonnegativity of `normL2StarDiscrepancySq`. -/
theorem normL2StarDiscrepancySq_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ normL2StarDiscrepancySq P :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `normL2ExtremeDiscrepancySq`. -/
theorem normL2ExtremeDiscrepancySq_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ normL2ExtremeDiscrepancySq P :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `normL2StarDiscrepancy`. -/
theorem normL2StarDiscrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ normL2StarDiscrepancy P := Real.sqrt_nonneg _

/-- Nonnegativity of `normL2ExtremeDiscrepancy`. -/
theorem normL2ExtremeDiscrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ normL2ExtremeDiscrepancy P := Real.sqrt_nonneg _

@[simp] theorem normL2StarDiscrepancy_sq {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normL2StarDiscrepancy P ^ 2 = normL2StarDiscrepancySq P :=
  Real.sq_sqrt (normL2StarDiscrepancySq_nonneg P)

@[simp] theorem normL2ExtremeDiscrepancy_sq {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normL2ExtremeDiscrepancy P ^ 2 = normL2ExtremeDiscrepancySq P :=
  Real.sq_sqrt (normL2ExtremeDiscrepancySq_nonneg P)

private lemma unitCube_ae_eq_Icc (d : ℕ) :
    unitCube d =ᵐ[volume] Set.Icc (0 : Fin d → ℝ) 1 := by
  rw [unitCube_def, volume_pi]
  exact Measure.univ_pi_Ico_ae_eq_Icc (f := (0 : Fin d → ℝ)) (g := (1 : Fin d → ℝ))

/-- Specialization of `lpStarDiscrepancy` at $p = 2$. -/
@[simp] theorem lpStarDiscrepancy_two_eq {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    lpStarDiscrepancy 2 P = normL2StarDiscrepancy P := by
  rw [lpStarDiscrepancy_def, ite_eq_right (by simp : (2 : ℝ≥0∞) ≠ ⊤), ENNReal.toReal_ofNat,
    normL2StarDiscrepancy_def, Real.sqrt_eq_rpow]
  congr 1
  rw [normL2StarDiscrepancySq_def, setIntegral_congr_set (unitCube_ae_eq_Icc d)]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [Real.rpow_two, sq_abs]

/-- Specialization of `lpExtremeDiscrepancy` at $p = 2$. -/
@[simp] theorem lpExtremeDiscrepancy_two_eq {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    lpExtremeDiscrepancy 2 P = normL2ExtremeDiscrepancy P := by
  rw [lpExtremeDiscrepancy_def, ite_eq_right (by simp : (2 : ℝ≥0∞) ≠ ⊤), ENNReal.toReal_ofNat,
    normL2ExtremeDiscrepancy_def, Real.sqrt_eq_rpow, normL2ExtremeDiscrepancySq_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦
    setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  rw [Real.rpow_two, sq_abs]

/-- Integral representation of `normL2ExtremeDiscrepancySq` over $[0, 1)^d$ and $\prod (x_i, 1)$. -/
theorem normL2ExtremeDiscrepancySq_eq_unitCube {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normL2ExtremeDiscrepancySq P =
      ∫ x in unitCube d, ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
        (normalizedLocalDiscrepancy P (axisBox x y)) ^ 2 := by
  rw [normL2ExtremeDiscrepancySq_def, ← setIntegral_congr_set (unitCube_ae_eq_Icc d)]
  refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
  have hae : Set.pi Set.univ (fun i : Fin d ↦ Set.Ioo (x i) 1) =ᵐ[volume] Set.Icc x 1 := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc (f := x) (g := (1 : Fin d → ℝ))
  exact (setIntegral_congr_set hae).symm

/-- For $N \ge 1$, `normL2StarDiscrepancySq P` equals `l2StarDiscrepancySq P / N^2`. -/
theorem normL2StarDiscrepancySq_of_pos {d N : ℕ} (hN : 1 ≤ N) (P : Fin N → Fin d → ℝ) :
    normL2StarDiscrepancySq P = l2StarDiscrepancySq P / (N : ℝ) ^ 2 := by
  rw [normL2StarDiscrepancySq_def, l2StarDiscrepancySq_def, div_eq_mul_inv, mul_comm,
    ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_unitCube d) fun t _ ↦ ?_
  rw [anchoredDiscrepancyFun_of_pos hN]; ring

/-- For $N \ge 1$, `normL2StarDiscrepancy P` equals `l2StarDiscrepancy P / N`. -/
theorem normL2StarDiscrepancy_of_pos {d N : ℕ} (hN : 1 ≤ N) (P : Fin N → Fin d → ℝ) :
    normL2StarDiscrepancy P = l2StarDiscrepancy P / (N : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [normL2StarDiscrepancy_def, l2StarDiscrepancy_def, normL2StarDiscrepancySq_of_pos hN,
    Real.sqrt_div (l2StarDiscrepancySq_nonneg P), Real.sqrt_sq hNr.le]

/-- For $N \ge 1$, `normL2ExtremeDiscrepancySq P` equals `l2ExtremeDiscrepancySq P / N^2`. -/
theorem normL2ExtremeDiscrepancySq_of_pos {d N : ℕ} (hN : 1 ≤ N) (P : Fin N → Fin d → ℝ) :
    normL2ExtremeDiscrepancySq P = l2ExtremeDiscrepancySq P / (N : ℝ) ^ 2 := by
  rw [normL2ExtremeDiscrepancySq_eq_unitCube, l2ExtremeDiscrepancySq_def, div_eq_mul_inv,
    mul_comm, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun y _ ↦ ?_
  rw [normalizedLocalDiscrepancy_of_pos hN]; ring

/-- For $N \ge 1$, `normL2ExtremeDiscrepancy P` equals `l2ExtremeDiscrepancy P / N`. -/
theorem normL2ExtremeDiscrepancy_of_pos {d N : ℕ} (hN : 1 ≤ N) (P : Fin N → Fin d → ℝ) :
    normL2ExtremeDiscrepancy P = l2ExtremeDiscrepancy P / (N : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [normL2ExtremeDiscrepancy_def, l2ExtremeDiscrepancy_def,
    normL2ExtremeDiscrepancySq_of_pos hN, Real.sqrt_div (l2ExtremeDiscrepancySq_nonneg P),
    Real.sqrt_sq hNr.le]

/-- Pointwise bound $|\Delta_{\mathcal{P}}([0, t))| \le D_N^*(\mathcal{P})$ on $[0, 1]^d$. -/
theorem abs_anchoredDiscrepancyFun_le_normLinfStarDiscrepancy {d N : ℕ}
    (P : Fin N → Fin d → ℝ) {t : Fin d → ℝ} (ht : t ∈ Set.Icc (0 : Fin d → ℝ) 1) :
    |anchoredDiscrepancyFun P t| ≤ normLinfStarDiscrepancy P := by
  refine le_csSup ⟨1, ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact abs_anchoredDiscrepancyFun_le_one P hu

/-- Upper bound $D_N^*(\mathcal{P}) \le 1$. -/
theorem normLinfStarDiscrepancy_le_one {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normLinfStarDiscrepancy P ≤ 1 := by
  rw [normLinfStarDiscrepancy_def]
  refine csSup_le ⟨|anchoredDiscrepancyFun P 0|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact abs_anchoredDiscrepancyFun_le_one P ht

/-- Nonnegativity of `normLinfStarDiscrepancy`. -/
theorem normLinfStarDiscrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ normLinfStarDiscrepancy P :=
  (abs_nonneg _).trans
    (abs_anchoredDiscrepancyFun_le_normLinfStarDiscrepancy P ⟨le_rfl, fun _ ↦ zero_le_one⟩)

/-- For $N \ge 1$, `normLinfStarDiscrepancy P` equals `linfStarDiscrepancy P / N`. -/
theorem normLinfStarDiscrepancy_of_pos {d N : ℕ} (hN : 1 ≤ N) (P : Fin N → Fin d → ℝ) :
    normLinfStarDiscrepancy P = linfStarDiscrepancy P / (N : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hne :
      ((fun t ↦ |localDiscrepancy P (axisBox 0 t)|) '' Set.Icc (0 : Fin d → ℝ) 1).Nonempty :=
    ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [normLinfStarDiscrepancy_def]
    refine csSup_le ⟨|anchoredDiscrepancyFun P 0|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [anchoredDiscrepancyFun_of_pos hN, abs_div, abs_of_pos hNr]
    exact div_le_div_of_nonneg_right (abs_localDiscrepancy_le_linfStarDiscrepancy P ht) hNr.le
  · rw [div_le_iff₀ hNr, linfStarDiscrepancy_def]
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    have hle := abs_anchoredDiscrepancyFun_le_normLinfStarDiscrepancy P ht
    rwa [anchoredDiscrepancyFun_of_pos hN, abs_div, abs_of_pos hNr, div_le_iff₀ hNr] at hle

/-! ### 2. Minimal Discrepancy and Inverse Discrepancy Properties -/

@[simp] theorem nthMinimalDiscrepancy_zero
    (disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ) (d : ℕ) :
    nthMinimalDiscrepancy disc 0 d = initialDiscrepancy disc d := by
  rw [nthMinimalDiscrepancy_def, initialDiscrepancy_def]
  have hEq : {r : ℝ | ∃ P : Fin 0 → Fin d → ℝ, (∀ k, P k ∈ unitCube d) ∧ r = disc P} =
      {disc (Fin.elim0 : Fin 0 → Fin d → ℝ)} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨P, _, hr⟩ ↦ hr.trans (congrArg disc (Subsingleton.elim P Fin.elim0)),
      fun hr ↦ ⟨Fin.elim0, fun k ↦ k.elim0, hr⟩⟩
  rw [hEq, csInf_singleton]

/-- Upper bound $\mathrm{disc}_\bullet(N, d) \le \|\Delta_{\mathcal{P}}\|_\bullet$ for any
nonnegative discrepancy and point set $\mathcal{P} \subset [0, 1)^d$. -/
theorem nthMinimalDiscrepancy_le {disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ}
    (hnn : ∀ {d N : ℕ} (P : Fin N → Fin d → ℝ), (∀ k, P k ∈ unitCube d) → 0 ≤ disc P)
    {d N : ℕ} {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d) :
    nthMinimalDiscrepancy disc N d ≤ disc P :=
  csInf_le ⟨0, fun _ ⟨Q, hQ, hr⟩ ↦ hr ▸ hnn Q hQ⟩ ⟨P, hP, rfl⟩

/-- Lower-bound characterization of $\mathrm{disc}_\bullet(N, d)$ for any nonnegative
discrepancy. -/
theorem le_nthMinimalDiscrepancy_iff {disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ}
    (hnn : ∀ {d N : ℕ} (P : Fin N → Fin d → ℝ), (∀ k, P k ∈ unitCube d) → 0 ≤ disc P)
    {d N : ℕ} {b : ℝ} :
    b ≤ nthMinimalDiscrepancy disc N d ↔
      ∀ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ unitCube d) → b ≤ disc P := by
  refine ⟨fun hb P hP ↦ hb.trans (nthMinimalDiscrepancy_le hnn hP), fun h ↦ ?_⟩
  rw [nthMinimalDiscrepancy_def]
  exact le_csInf ⟨disc (fun _ ↦ 0), (fun _ ↦ 0), fun _ ↦ zero_mem_unitCube d, rfl⟩
    fun _ ⟨P, hP, hr⟩ ↦ hr ▸ h P hP

/-- The infimum over all $N$-tuples in $[0, 1)^d$ is bounded above by the infimum over pairwise
distinct $N$-element point sets in $[0, 1)^d$. -/
theorem nthMinimalDiscrepancy_le_injective {disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ}
    (hnn : ∀ {d N : ℕ} (P : Fin N → Fin d → ℝ), (∀ k, P k ∈ unitCube d) → 0 ≤ disc P)
    {N d : ℕ}
    (hne : {r : ℝ | ∃ P : Fin N → Fin d → ℝ,
      Function.Injective P ∧ (∀ k, P k ∈ unitCube d) ∧ r = disc P}.Nonempty) :
    nthMinimalDiscrepancy disc N d ≤
      sInf {r : ℝ | ∃ P : Fin N → Fin d → ℝ,
        Function.Injective P ∧ (∀ k, P k ∈ unitCube d) ∧ r = disc P} :=
  le_csInf hne fun _ ⟨_, _, hP, hr⟩ ↦ hr ▸ nthMinimalDiscrepancy_le hnn hP

/-- When $\|\Delta_\emptyset\|_\bullet > 0$ and $\varepsilon < 1$, $N = 0$ cannot satisfy
$\mathrm{disc}_\bullet(0, d) \le \varepsilon \|\Delta_\emptyset\|_\bullet$, so requiring $1 \le N$
coincides with ranging over all $N \in \mathbb{N}_0$. -/
theorem discAttainmentSet_eq_of_initialDiscrepancy_pos
    {disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ} {ε : ℝ} {d : ℕ}
    (hinit : 0 < initialDiscrepancy disc d) (hε : ε < 1) :
    discAttainmentSet disc ε d =
      {N : ℕ | nthMinimalDiscrepancy disc N d ≤ ε * initialDiscrepancy disc d} := by
  ext N; simp only [mem_discAttainmentSet_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro hle
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · rw [nthMinimalDiscrepancy_zero] at hle; nlinarith
  · exact hpos

/-- Membership of `inverseDiscrepancy` in `discAttainmentSet` when the attainment set is
nonempty. -/
theorem inverseDiscrepancy_mem {disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ}
    {ε : ℝ} {d : ℕ} (hne : (discAttainmentSet disc ε d).Nonempty) :
    inverseDiscrepancy disc ε d ∈ discAttainmentSet disc ε d :=
  Nat.sInf_mem hne

/-- Minimality of `inverseDiscrepancy` among elements of `discAttainmentSet`. -/
theorem inverseDiscrepancy_le_of_mem {disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ}
    {ε : ℝ} {d N : ℕ} (hN : N ∈ discAttainmentSet disc ε d) :
    inverseDiscrepancy disc ε d ≤ N :=
  Nat.sInf_le hN

/-- When `discAttainmentSet disc ε d` is nonempty for all $\varepsilon \in (0, 1)$ and $d \ge 1$,
`SuffersCurseOfDimensionality disc` reduces to exponential growth of `inverseDiscrepancy`. -/
theorem suffersCurseOfDimensionality_iff_of_nonempty
    {disc : ∀ {d N : ℕ}, (Fin N → Fin d → ℝ) → ℝ}
    (hne : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ d : ℕ, 1 ≤ d → (discAttainmentSet disc ε d).Nonempty) :
    SuffersCurseOfDimensionality disc ↔
      ∃ C > (0 : ℝ), ∃ τ > (0 : ℝ), ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
          {d : ℕ | 1 ≤ d ∧ C * (1 + τ) ^ d ≤ (inverseDiscrepancy disc ε d : ℝ)}.Infinite := by
  rw [suffersCurseOfDimensionality_def]
  refine or_iff_right ?_
  rintro ⟨ε, hε, d, hd, hemp⟩
  exact (hne ε hε d hd).ne_empty hemp

/-! ### 3. Dyadic Index, Box, and Seminorm Basic Properties -/

@[simp] theorem haarPosBound_levelToShape (j : ℤ) :
    haarPosBound (levelToShape j) = dyadicLevelBound j := by
  cases j with
  | ofNat k => exact haarPosBound_succ k
  | negSucc _ => exact haarPosBound_zero

/-- Integer cast of `coordOrder j` equals $\max(j, 0)$. -/
theorem cast_coordOrder_eq_max (j : ℤ) : (coordOrder j : ℤ) = max j 0 := by
  cases j with
  | ofNat k => simp
  | negSucc k =>
    simp only [coordOrder_negSucc, Nat.cast_zero]
    exact (max_eq_right (Int.le_of_lt (Int.negSucc_lt_zero k))).symm

@[simp] theorem haarLevelOrder_natCast {d : ℕ} (j : Fin d → ℕ) :
    haarLevelOrder (fun i ↦ (j i : ℤ)) = ∑ i : Fin d, j i := by
  simp [haarLevelOrder_def]

/-- Integer cast of `haarLevelOrder j` equals $\sum_{i=1}^d \max(j_i, 0)$. -/
theorem cast_haarLevelOrder_eq_sum_max {d : ℕ} (j : Fin d → ℤ) :
    (haarLevelOrder j : ℤ) = ∑ i : Fin d, max (j i) 0 := by
  rw [haarLevelOrder_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ cast_coordOrder_eq_max (j i)

@[simp] theorem card_dyadicPosFinset {d : ℕ} (j : Fin d → ℤ) :
    (dyadicPosFinset j).card = 2 ^ haarLevelOrder j := by
  rw [dyadicPosFinset_def, Fintype.card_piFinset]
  have hterm (i : Fin d) :
      (Finset.range (dyadicLevelBound (j i))).card = 2 ^ coordOrder (j i) := by
    cases hji : j i <;> simp
  simp_rw [hterm, Finset.prod_pow_eq_pow_sum, haarLevelOrder_def]

/-- Bridge between `dyadicIntervalLeft` and `dyadicInterval1DEven`. -/
theorem dyadicIntervalLeft_eq_even (j m : ℕ) :
    dyadicIntervalLeft j m = dyadicInterval1DEven (j : ℤ) (m : ℤ) := by
  rw [dyadicIntervalLeft_def, dyadicInterval1DPair_natCast, dyadicInterval1DEven_def]
  push_cast; rfl

/-- Bridge between `dyadicIntervalRight` and `dyadicInterval1DOdd`. -/
theorem dyadicIntervalRight_eq_odd (j m : ℕ) :
    dyadicIntervalRight j m = dyadicInterval1DOdd (j : ℤ) (m : ℤ) := by
  rw [dyadicIntervalRight_def, dyadicInterval1DPair_natCast, dyadicInterval1DOdd_def]
  push_cast; rfl

/-- Measurability of the dyadic interval $I_{\mathbf{j}, \mathbf{m}}$. -/
@[measurability] theorem measurableSet_dyadicIntervalBox {d : ℕ}
    (j : Fin d → ℤ) (m : Fin d → ℕ) :
    MeasurableSet (dyadicIntervalBox j m) := by
  refine MeasurableSet.univ_pi fun i ↦ ?_
  cases j i <;> simp [measurableSet_dyadicInterval1D]

/-- The volume of $I_{\mathbf{j}, \mathbf{m}}$ equals $2^{-|\mathbf{j}|}$. -/
theorem volume_real_dyadicIntervalBox {d : ℕ} (j : Fin d → ℤ) (m : Fin d → ℕ) :
    volume.real (dyadicIntervalBox j m) = (2 : ℝ) ^ (-(haarLevelOrder j : ℤ)) := by
  rw [measureReal_def, dyadicIntervalBox_def, volume_pi_pi, ENNReal.toReal_prod]
  have h1d (i : Fin d) :
      (volume (dyadicInterval1DPair (j i) (m i))).toReal =
        (2 : ℝ) ^ (-(coordOrder (j i) : ℤ)) := by
    cases hji : j i with
    | ofNat k =>
      simpa [measureReal_def] using
        volume_real_dyadicInterval1D (k : ℤ) (m i : ℤ)
    | negSucc k =>
      simp [Real.volume_Ico]
  simp_rw [h1d, zpow_neg, zpow_natCast]
  rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, haarLevelOrder_def]

@[simp] theorem dyadicHaar1D_natCast (j m : ℕ) (x : ℝ) :
    dyadicHaar1D (j : ℤ) m x =
      (dyadicIntervalLeft j m).indicator 1 x - (dyadicIntervalRight j m).indicator 1 x := by
  rw [dyadicHaar1D_def, levelToShape_natCast, haar1D_succ, dyadicIntervalLeft_eq_even,
    dyadicIntervalRight_eq_odd, dyadicInterval1DEven_def, dyadicInterval1DOdd_def]

theorem toHaarIndex_inUnitCube_iff {d : ℕ} {j : Fin d → ℤ} {m : Fin d → ℕ} :
    (toHaarIndex j m).InUnitCube ↔ m ∈ dyadicPosFinset j := by
  simp [HaarIndex.inUnitCube_iff, mem_dyadicPosFinset]

/-- Squared $L_2$-norm of $h_{\mathbf{j}, \mathbf{m}}$ equals $2^{-|\mathbf{j}|}$ for
$\mathbf{m} \in \mathbb{D}_{\mathbf{j}}$. -/
theorem haarNormSq_toHaarIndex {d : ℕ} {j : Fin d → ℤ} {m : Fin d → ℕ}
    (hm : m ∈ dyadicPosFinset j) :
    haarNormSq (toHaarIndex j m) = ((2 : ℝ) ^ haarLevelOrder j)⁻¹ := by
  rw [haarNormSq_eq_prod]
  have h1d (i : Fin d) :
      ∫ t in Set.Ico (0 : ℝ) 1,
        haar1D (levelToShape (j i)) (m i) t * haar1D (levelToShape (j i)) (m i) t =
        ((2 : ℝ) ^ coordOrder (j i))⁻¹ := by
    have hmi : m i < haarPosBound (levelToShape (j i)) := by
      simpa using mem_dyadicPosFinset.mp hm i
    rw [setIntegral_Ico_haar1D_mul_haar1D_self hmi]
    cases j i <;> simp [zpow_neg, zpow_natCast]
  simp_rw [toHaarIndex_def, h1d, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
    haarLevelOrder_def]

/-- Nonnegativity of `bmoSeminorm`. -/
theorem bmoSeminorm_nonneg {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    0 ≤ bmoSeminorm f := ENNReal.toReal_nonneg

@[simp] theorem bmoSeminorm_sq {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    bmoSeminorm f ^ 2 = (eBMOSeminormSq f).toReal := by
  rw [bmoSeminorm_def, eBMOSeminorm_def, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-- Nonnegativity of `bmoDiscrepancy`. -/
theorem bmoDiscrepancy_nonneg {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ bmoDiscrepancy P := bmoSeminorm_nonneg _

end Papers.arxiv_2301_06853
