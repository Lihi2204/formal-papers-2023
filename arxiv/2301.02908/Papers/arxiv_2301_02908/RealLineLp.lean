module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ivkovic, Serap Oztop, Seyyed
   Mohammad Tabatabaie, "Dynamical properties and some classes of non-porous subsets",
   arXiv:2301.02908, https://arxiv.org/abs/2301.02908, DOI: https://doi.org/10.11650/tjm/231204.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_02908/README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2301_02908.LebesgueSpaces
public import Papers.arxiv_2301_02908.Porosity

/-!
# Non-$\sigma$-Porous Unit-Interval Envelope Sets in $L^p(\mathbb{R})$

This module formalizes Theorem 2.9 from Section 2 of Ivković, Öztop, and
Tabatabaie, *Dynamical Properties and Some Classes of Non-porous Subsets of Lebesgue Spaces*
(`arXiv:2301.02908v1`). The Section 3 applications of Theorem 2.9 to weighted shift operators on
$L^p(\mathbb{R}, \tau)$ (Theorem 3.19 and the two concluding shift theorems) are formalized in
`Papers.arxiv_2301_02908.RealLineShifts`.

## Main declarations

* `Papers.arxiv_2301_02908.unitIntervalSet`, `Papers.arxiv_2301_02908.unitIntervalIco`:
  the closed and half-open unit intervals $[m, m+1]$ and $[m, m+1)$ ($m \in \mathbb{Z}$).
* `Papers.arxiv_2301_02908.thetaSetRealLp`:
  the unit-interval $L^p$-norm envelope set
  $\Theta_g := \{f \in L^p(\mathbb{R}, \tau) :
    \|f\chi_{[m,m+1]}\|_p \ge \|g\chi_{[m,m+1]}\|_p \text{ for all } m \in \mathbb{Z}\}$.
* `Papers.arxiv_2301_02908.not_isSigmaLambdaPorous_thetaSetRealLp`,
  `Papers.arxiv_2301_02908.not_isSigmaPorous_thetaSetRealLp`: Theorem 2.9.

## Source correspondence

* `main.tex`:
  * Theorem 2.9 (`\label{thm3}`, lines 260–335)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02908

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Unit-Interval Decomposition and $\Theta_g$ (Theorem 2.9) -/

section UnitIntervalTheta

private lemma toReal_enorm_ofReal {c : ℝ} (hc : 0 ≤ c) :
    (‖(c : ℂ)‖ₑ).toReal = c := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc, ENNReal.toReal_ofReal hc]

private lemma memLp_finset_sum_pi {ι : Type*} (s : Finset ι) {p : ℝ≥0∞}
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, MemLp (f i) p (volume : Measure ℝ)) :
    MemLp (∑ i ∈ s, f i) p (volume : Measure ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lintegral_finset_sum_pi_ae {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) (volume : Measure ℝ)) :
    (∫⁻ x, (∑ i ∈ s, f i) x ∂(volume : Measure ℝ)) =
      ∑ i ∈ s, ∫⁻ x, f i x ∂(volume : Measure ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have heq : (fun x ↦ (∑ i ∈ Finset.cons a s ha, f i) x) =
        fun x ↦ f a x + (∑ i ∈ s, f i) x := by
      ext x
      rw [Finset.sum_cons, Pi.add_apply]
    rw [heq, Finset.sum_cons, lintegral_add_left' (hf a (Finset.mem_cons_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- The closed unit interval $[m, m+1] \subset \mathbb{R}$ for $m \in \mathbb{Z}$. -/
def unitIntervalSet (m : ℤ) : Set ℝ :=
  Set.Icc (m : ℝ) ((m : ℝ) + 1)

/-- Defining formula for `unitIntervalSet`. -/
theorem unitIntervalSet_def (m : ℤ) :
    unitIntervalSet m = Set.Icc (m : ℝ) ((m : ℝ) + 1) :=
  rfl

/-- Each unit interval $[m, m+1]$ is measurable. -/
@[simp]
theorem measurableSet_unitIntervalSet (m : ℤ) :
    MeasurableSet (unitIntervalSet m) :=
  measurableSet_Icc

/-- The half-open unit interval $[m, m+1) \subset \mathbb{R}$ for $m \in \mathbb{Z}$. -/
def unitIntervalIco (m : ℤ) : Set ℝ :=
  Set.Ico (m : ℝ) ((m : ℝ) + 1)

/-- Defining formula for `unitIntervalIco`. -/
theorem unitIntervalIco_def (m : ℤ) :
    unitIntervalIco m = Set.Ico (m : ℝ) ((m : ℝ) + 1) :=
  rfl

/-- Each half-open unit interval $[m, m+1)$ is measurable. -/
@[simp]
theorem measurableSet_unitIntervalIco (m : ℤ) :
    MeasurableSet (unitIntervalIco m) :=
  measurableSet_Ico

/-- The closed unit interval $[m, m+1]$ and half-open unit interval $[m, m+1)$ are equal almost
everywhere with respect to Lebesgue measure on $\mathbb{R}$. -/
theorem unitIntervalSet_ae_eq_unitIntervalIco (m : ℤ) :
    (unitIntervalSet m : Set ℝ) =ᵐ[volume] unitIntervalIco m :=
  Ico_ae_eq_Icc.symm

/-- Every unit interval $[m, m+1]$ has Lebesgue measure $1$. -/
@[simp]
theorem volume_unitIntervalSet (m : ℤ) :
    volume (unitIntervalSet m) = 1 := by
  rw [unitIntervalSet_def, Real.volume_Icc]
  simp

/-- Every half-open unit interval $[m, m+1)$ has Lebesgue measure $1$. -/
@[simp]
theorem volume_unitIntervalIco (m : ℤ) :
    volume (unitIntervalIco m) = 1 := by
  rw [unitIntervalIco_def, Real.volume_Ico]
  simp

/-- The half-open unit intervals $[m, m+1)$ are pairwise disjoint for distinct
$m \in \mathbb{Z}$. -/
theorem pairwise_disjoint_unitIntervalIco :
    Pairwise (Disjoint on unitIntervalIco) := by
  intro m₁ m₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  rw [unitIntervalIco_def, mem_Ico] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith
  · have hle : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hgt
    linarith

/-- For any function $f : \mathbb{R} \to \mathbb{C}$, the indicators of $[m, m+1]$ and
$[m, m+1)$ have identical $L^p$-seminorm under Lebesgue measure. -/
theorem eLpNorm_indicator_unitIntervalSet_eq_Ico (p : ℝ≥0∞) (f : ℝ → ℂ) (m : ℤ) :
    eLpNorm ((unitIntervalSet m).indicator f) p (volume : Measure ℝ) =
      eLpNorm ((unitIntervalIco m).indicator f) p (volume : Measure ℝ) := by
  refine eLpNorm_congr_ae ?_
  filter_upwards [unitIntervalSet_ae_eq_unitIntervalIco m] with x hx
  have hmem : x ∈ unitIntervalSet m ↔ x ∈ unitIntervalIco m := by
    simpa [ eq_iff_iff] using hx
  by_cases h : x ∈ unitIntervalSet m
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mpr h)]

/-- The subset
$\Theta_g := \{f \in L^p(\mathbb{R}, \tau) :
  \|f\chi_{[m,m+1]}\|_p \ge \|g\chi_{[m,m+1]}\|_p \text{ for all } m \in \mathbb{Z}\}$
from **Theorem 2.9**. -/
def thetaSetRealLp (p : ℝ≥0∞) (g : Lp ℂ p (volume : Measure ℝ)) :
    Set (Lp ℂ p (volume : Measure ℝ)) :=
  {f : Lp ℂ p (volume : Measure ℝ) |
    ∀ m : ℤ,
      eLpNorm ((unitIntervalSet m).indicator (⇑g)) p (volume : Measure ℝ) ≤
        eLpNorm ((unitIntervalSet m).indicator (⇑f)) p (volume : Measure ℝ)}

/-- Defining formula for `thetaSetRealLp`. -/
theorem thetaSetRealLp_def (p : ℝ≥0∞) (g : Lp ℂ p (volume : Measure ℝ)) :
    thetaSetRealLp p g =
      {f : Lp ℂ p (volume : Measure ℝ) |
        ∀ m : ℤ,
          eLpNorm ((unitIntervalSet m).indicator (⇑g)) p (volume : Measure ℝ) ≤
            eLpNorm ((unitIntervalSet m).indicator (⇑f)) p (volume : Measure ℝ)} :=
  rfl

/-- Membership characterization for `thetaSetRealLp`. -/
@[simp, grind =]
theorem mem_thetaSetRealLp_iff {p : ℝ≥0∞} {g f : Lp ℂ p (volume : Measure ℝ)} :
    f ∈ thetaSetRealLp p g ↔
      ∀ m : ℤ,
        eLpNorm ((unitIntervalSet m).indicator (⇑g)) p (volume : Measure ℝ) ≤
          eLpNorm ((unitIntervalSet m).indicator (⇑f)) p (volume : Measure ℝ) :=
  Iff.rfl

/-- Real-valued norm characterization of `thetaSetRealLp`. -/
theorem mem_thetaSetRealLp_iff_toReal {p : ℝ≥0∞} {g f : Lp ℂ p (volume : Measure ℝ)} :
    f ∈ thetaSetRealLp p g ↔
      ∀ m : ℤ,
        (eLpNorm ((unitIntervalSet m).indicator (⇑g)) p (volume : Measure ℝ)).toReal ≤
          (eLpNorm ((unitIntervalSet m).indicator (⇑f)) p (volume : Measure ℝ)).toReal := by
  rw [mem_thetaSetRealLp_iff]
  refine forall_congr' fun m ↦ ?_
  have hg_fin : eLpNorm ((unitIntervalSet m).indicator (⇑g)) p volume ≠ ⊤ :=
    ((Lp.memLp g).indicator (measurableSet_unitIntervalSet m).nullMeasurableSet).eLpNorm_lt_top.ne
  have hf_fin : eLpNorm ((unitIntervalSet m).indicator (⇑f)) p volume ≠ ⊤ :=
    ((Lp.memLp f).indicator (measurableSet_unitIntervalSet m).nullMeasurableSet).eLpNorm_lt_top.ne
  exact (ENNReal.toReal_le_toReal hg_fin hf_fin).symm

/-- Every $g \in L^p(\mathbb{R}, \tau)$ belongs to $\Theta_g$. -/
theorem self_mem_thetaSetRealLp (p : ℝ≥0∞) (g : Lp ℂ p (volume : Measure ℝ)) :
    g ∈ thetaSetRealLp p g :=
  fun _ ↦ le_rfl

/-- Triangle inequality for the $L^p$-norm restricted to a measurable set
$S \subseteq \mathbb{R}$. -/
private lemma abs_eLpNorm_indicator_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : Lp ℂ p (volume : Measure ℝ)) (S : Set ℝ) (hS : MeasurableSet S) :
    |(eLpNorm (S.indicator (⇑u)) p volume).toReal -
        (eLpNorm (S.indicator (⇑v)) p volume).toReal| ≤
      (eLpNorm (S.indicator (fun x ↦ u x - v x)) p volume).toReal ∧
      (eLpNorm (S.indicator (fun x ↦ u x - v x)) p volume).toReal ≤ ‖u - v‖ := by
  have hu_mem : MemLp (S.indicator (⇑u)) p volume := (Lp.memLp u).indicator hS.nullMeasurableSet
  have hv_mem : MemLp (S.indicator (⇑v)) p volume := (Lp.memLp v).indicator hS.nullMeasurableSet
  have huv_mem : MemLp (S.indicator (fun x ↦ u x - v x)) p volume :=
    ((Lp.memLp u).sub (Lp.memLp v)).indicator hS.nullMeasurableSet
  have h1 : eLpNorm (S.indicator (⇑u)) p volume ≤
      eLpNorm (S.indicator (fun x ↦ u x - v x)) p volume + eLpNorm (S.indicator (⇑v)) p volume := by
    have heq : S.indicator (⇑u) =
        S.indicator (fun y ↦ u y - v y) + S.indicator (⇑v) := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
    rw [heq]
    exact eLpNorm_add_le (Fact.out : 1 ≤ p)
  have h2 : eLpNorm (S.indicator (⇑v)) p volume ≤
      eLpNorm (S.indicator (fun x ↦ u x - v x)) p volume + eLpNorm (S.indicator (⇑u)) p volume := by
    have heq : S.indicator (⇑v) =
        S.indicator (⇑u) - S.indicator (fun y ↦ u y - v y) := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
    rw [heq, add_comm]
    exact eLpNorm_sub_le (Fact.out : 1 ≤ p)
  have h1_real : (eLpNorm (S.indicator (⇑u)) p volume).toReal ≤
      (eLpNorm (S.indicator (fun x ↦ u x - v x)) p volume).toReal +
        (eLpNorm (S.indicator (⇑v)) p volume).toReal :=
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨huv_mem.eLpNorm_lt_top.ne,
      hv_mem.eLpNorm_lt_top.ne⟩) h1).trans_eq
      (ENNReal.toReal_add huv_mem.eLpNorm_lt_top.ne hv_mem.eLpNorm_lt_top.ne)
  have h2_real : (eLpNorm (S.indicator (⇑v)) p volume).toReal ≤
      (eLpNorm (S.indicator (fun x ↦ u x - v x)) p volume).toReal +
        (eLpNorm (S.indicator (⇑u)) p volume).toReal :=
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨huv_mem.eLpNorm_lt_top.ne,
      hu_mem.eLpNorm_lt_top.ne⟩) h2).trans_eq
      (ENNReal.toReal_add huv_mem.eLpNorm_lt_top.ne hu_mem.eLpNorm_lt_top.ne)
  have hle_norm : (eLpNorm (S.indicator (fun x ↦ u x - v x)) p volume).toReal ≤ ‖u - v‖ := by
    rw [Lp.norm_def]
    have hcoe : (⇑(u - v) : ℝ → ℂ) =ᵐ[volume] fun x ↦ u x - v x := Lp.coeFn_sub u v
    rw [eLpNorm_congr_ae hcoe]
    exact ENNReal.toReal_mono (((Lp.memLp u).sub (Lp.memLp v)).eLpNorm_lt_top.ne)
      (eLpNorm_indicator_le _ hS.nullMeasurableSet)
  exact ⟨abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩, hle_norm⟩

/-- For every $g \in L^p(\mathbb{R}, \tau)$ ($1 \le p \le \infty$), $\Theta_g$ is a closed subset of
$L^p(\mathbb{R}, \tau)$. -/
theorem isClosed_thetaSetRealLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Lp ℂ p (volume : Measure ℝ)) :
    IsClosed (thetaSetRealLp p g) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu huf
  rw [mem_thetaSetRealLp_iff_toReal]
  intro m
  have hnorm_tendsto : Tendsto (fun n : ℕ ↦ ‖u n - f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp huf
  have hpiece_tendsto :
      Tendsto (fun n : ℕ ↦ (eLpNorm ((unitIntervalSet m).indicator (⇑(u n))) p volume).toReal)
        atTop (𝓝 (eLpNorm ((unitIntervalSet m).indicator (⇑f)) p volume).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hnorm_tendsto
    have h := abs_eLpNorm_indicator_sub_le (u n) f (unitIntervalSet m)
      (measurableSet_unitIntervalSet m)
    exact h.1.trans h.2
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hpiece_tendsto
    (Eventually.of_forall fun n ↦ (mem_thetaSetRealLp_iff_toReal.mp (hu n)) m)

/-- Exhaustion lemma on $\mathbb{R}$ for Theorem 2.9 (line 270): for any
$\Psi \in L^p(\mathbb{R}, \tau)$ ($1 \le p < \infty$) and $\eta > 0$, there exists an integer
$N \ge 1$ such that the $L^p$-norm of $\Psi$ outside $[-N, N)$ is strictly less than $\eta$. -/
private lemma exists_nat_eLpNorm_Ico_compl_lt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {Ψ : ℝ → ℂ} (hΨ : MemLp Ψ p (volume : Measure ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧
      (eLpNorm ((Set.Ico (-(N : ℝ)) (N : ℝ))ᶜ.indicator Ψ) p volume).toReal < η := by
  obtain ⟨D, hD_comp, hD_meas, _, hD_lt⟩ :=
    exists_compact_eLpNorm_compl_lt (volume : Measure ℝ) hp hΨ hη
  rcases hD_comp.isBounded.subset_ball (0 : ℝ) with ⟨R, hDR⟩
  let N : ℕ := max 1 (Nat.ceil (max R 1) + 1)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hD_sub : D ⊆ Set.Ico (-(N : ℝ)) (N : ℝ) := by
    intro x hx
    have hxb : x ∈ ball (0 : ℝ) R := hDR hx
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hxb
    have hRN : R < (N : ℝ) := by
      have h1 : R ≤ max R 1 := le_max_left _ _
      have h2 : max R 1 ≤ (Nat.ceil (max R 1) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (max R 1) + 1 : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_max_right 1 (Nat.ceil (max R 1) + 1)
      linarith
    exact ⟨by linarith [hxb.1], by linarith [hxb.2]⟩
  refine ⟨N, hN1, ?_⟩
  have hle : eLpNorm ((Set.Ico (-(N : ℝ)) (N : ℝ))ᶜ.indicator Ψ) p volume ≤
      eLpNorm (Dᶜ.indicator Ψ) p volume := by
    refine eLpNorm_mono
      (hΨ.indicator measurableSet_Ico.compl.nullMeasurableSet).aestronglyMeasurable fun x ↦ ?_
    by_cases hx : x ∈ (Set.Ico (-(N : ℝ)) (N : ℝ))ᶜ
    · have hxD : x ∈ Dᶜ := compl_subset_compl.mpr hD_sub hx
      simp [hx, hxD]
    · simp [hx]
  exact (ENNReal.toReal_mono
    (hΨ.indicator hD_meas.compl.nullMeasurableSet).eLpNorm_lt_top.ne hle).trans_lt hD_lt

/-- Internal combined form of **Theorem 2.9**. -/
private theorem not_isSigmaPorous_and_lambda_thetaSetRealLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : Lp ℂ p (volume : Measure ℝ)) :
    (∀ lam : ℝ, 0 < lam → ¬ IsSigmaLambdaPorous lam (thetaSetRealLp p g)) ∧
      ¬ IsSigmaPorous (thetaSetRealLp p g) := by
  classical
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  let ℱ : Set (Set (Lp ℂ p (volume : Measure ℝ))) := Set.range (thetaSetRealLp p)
  have hne : ∀ F ∈ ℱ, F.Nonempty := by
    rintro _ ⟨h, rfl⟩
    exact ⟨h, self_mem_thetaSetRealLp p h⟩
  have hcl : ∀ F ∈ ℱ, IsClosed F := by
    rintro _ ⟨h, rfl⟩
    exact isClosed_thetaSetRealLp p h
  have hstep : ∀ lam' : ℝ, 0 < lam' → lam' ≤ 1 / 2 →
      ∀ F ∈ ℱ, ∀ f : Lp ℂ p (volume : Measure ℝ), ∀ r > 0, (ball f r ∩ F).Nonempty →
        ∃ J ∈ ℱ, (J ∩ ball f r).Nonempty ∧ J ∩ ball f r ⊆ F ∩ ball f r ∧
          ∀ u ∈ J ∩ ball f r, ¬ IsLambdaPorousAt lam' (F ∩ ball f r) u := by
    rintro lam' hlam'0 _ _ ⟨g₀, rfl⟩ f r hr ⟨k, hk_ball, hk_theta⟩
    let β : ℝ := lam' / 2
    have hβ_pos : 0 < β := half_pos hlam'0
    have hβ_lt : β < lam' := half_lt_self hlam'0
    have hkf : ‖k - f‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hk_ball
    have hkf_pow : ‖k - f‖ ^ p.toReal < r ^ p.toReal :=
      Real.rpow_lt_rpow (norm_nonneg _) hkf hp_pos
    let ε : ℝ := (‖k - f‖ ^ p.toReal / r ^ p.toReal + 1) / 2
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      positivity
    have hε_lt_one : ε < 1 := by
      dsimp only [ε]
      have : ‖k - f‖ ^ p.toReal / r ^ p.toReal < 1 :=
        (div_lt_one (Real.rpow_pos_of_pos hr _)).mpr hkf_pow
      linarith
    have hkf_lt_εr : ‖k - f‖ < ε ^ (1 / p.toReal) * r := by
      have h1 : ‖k - f‖ ^ p.toReal < ε * r ^ p.toReal := by
        dsimp only [ε]
        have hrp : 0 < r ^ p.toReal := Real.rpow_pos_of_pos hr _
        exact (div_lt_iff₀ hrp).mp (by
          have : ‖k - f‖ ^ p.toReal / r ^ p.toReal < 1 := (div_lt_one hrp).mpr hkf_pow
          linarith)
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1
        (one_div_pos.mpr hp_pos)
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        Real.mul_rpow hε_pos.le (Real.rpow_nonneg hr.le _),
        ← Real.rpow_mul hr.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h2
      exact h2
    let Ψ : ℝ → ℂ := fun x ↦ ((‖f x‖ + β⁻¹ * ‖g₀ x‖ : ℝ) : ℂ)
    have hΨ_mem : MemLp Ψ p volume := by
      have h1 : MemLp (fun x : ℝ ↦ ((‖f x‖ : ℝ) : ℂ)) p volume :=
        (Lp.memLp f).congr_norm
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm)
          (Eventually.of_forall fun x ↦ by simp)
      have h2 : MemLp (fun x : ℝ ↦ ((‖g₀ x‖ : ℝ) : ℂ)) p volume :=
        (Lp.memLp g₀).congr_norm
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g₀).norm)
          (Eventually.of_forall fun x ↦ by simp)
      have h3 := h1.add (h2.const_smul (β⁻¹ : ℂ))
      convert h3 using 1
      ext x
      simp [Ψ]
    have hη_pos : 0 < (1 - ε) ^ (1 / p.toReal) * r :=
      mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hε_lt_one) _) hr
    obtain ⟨N, _, hN_tail⟩ := exists_nat_eLpNorm_Ico_compl_lt hp hΨ_mem hη_pos
    let D : Set ℝ := Set.Ico (-(N : ℝ)) (N : ℝ)
    have hD_meas : MeasurableSet D := measurableSet_Ico
    have h2N_pos : 0 < (2 * (N : ℝ)) := by positivity
    have h2N_rpow_pos : 0 < (2 * (N : ℝ)) ^ (1 / p.toReal) := Real.rpow_pos_of_pos h2N_pos _
    let α : ℝ := (‖k - f‖ + ε ^ (1 / p.toReal) * r) / 2
    have hkf_lt_α : ‖k - f‖ < α := by
      dsimp only [α]
      linarith
    have hα_lt_εr : α < ε ^ (1 / p.toReal) * r := by
      dsimp only [α]
      linarith
    let δ : ℝ := (ε ^ (1 / p.toReal) * r - α) / (2 * (2 * (N : ℝ)) ^ (1 / p.toReal))
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hα_lt_εr) (mul_pos two_pos h2N_rpow_pos)
    let g_norm (m : ℤ) : ℝ := (eLpNorm ((unitIntervalIco m).indicator (⇑g₀)) p volume).toReal
    let k_norm (m : ℤ) : ℝ := (eLpNorm ((unitIntervalIco m).indicator (⇑k)) p volume).toReal
    let ρ_piece (m : ℤ) : ℝ → ℂ :=
      if g_norm m = 0 then (unitIntervalIco m).indicator (fun _ ↦ (1 : ℂ))
      else (unitIntervalIco m).indicator ((((g_norm m)⁻¹ : ℝ) : ℂ) • ⇑g₀)
    let η_piece (m : ℤ) : ℝ → ℂ :=
      if k_norm m = 0 then (unitIntervalIco m).indicator (fun _ ↦ (1 : ℂ))
      else (unitIntervalIco m).indicator ((((k_norm m)⁻¹ : ℝ) : ℂ) • ⇑k)
    let box : Finset ℤ := Finset.Ico (-(N : ℤ)) (N : ℤ)
    have hD_eq_biUnion : D = ⋃ m ∈ box, unitIntervalIco m := by
      ext x
      simp only [D, mem_Ico, mem_iUnion, box, Finset.mem_Ico, unitIntervalIco]
      constructor
      · intro ⟨hx1, hx2⟩
        refine ⟨⌊x⌋, ⟨?_, ?_⟩, Int.floor_le x, Int.lt_floor_add_one x⟩
        · exact Int.le_floor.mpr (by exact_mod_cast hx1)
        · exact Int.floor_lt.mpr (by exact_mod_cast hx2)
      · rintro ⟨m, ⟨hm1, hm2⟩, hmx1, hmx2⟩
        have h1 : (-(N : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hm1
        have h2 : (m : ℝ) + 1 ≤ (N : ℝ) := by
          exact_mod_cast Int.add_one_le_iff.mpr hm2
        exact ⟨h1.trans hmx1, hmx2.trans_le h2⟩
    let ρ_fn : ℝ → ℂ := ∑ m ∈ box, ρ_piece m
    let η_fn : ℝ → ℂ := ∑ m ∈ box, η_piece m
    have hρ_piece_mem (m : ℤ) : MemLp (ρ_piece m) p volume := by
      dsimp only [ρ_piece]
      split_ifs
      · exact memLp_indicator_const p (measurableSet_unitIntervalIco m).nullMeasurableSet (1 : ℂ)
          (Or.inr (by simp))
      · exact ((Lp.memLp g₀).const_smul (((g_norm m)⁻¹ : ℝ) : ℂ)).indicator
          (measurableSet_unitIntervalIco m).nullMeasurableSet
    have hη_piece_mem (m : ℤ) : MemLp (η_piece m) p volume := by
      dsimp only [η_piece]
      split_ifs
      · exact memLp_indicator_const p (measurableSet_unitIntervalIco m).nullMeasurableSet (1 : ℂ)
          (Or.inr (by simp))
      · exact ((Lp.memLp k).const_smul (((k_norm m)⁻¹ : ℝ) : ℂ)).indicator
          (measurableSet_unitIntervalIco m).nullMeasurableSet
    have hρ_mem : MemLp ρ_fn p volume := memLp_finset_sum_pi box fun m _ ↦ hρ_piece_mem m
    have hη_mem : MemLp η_fn p volume := memLp_finset_sum_pi box fun m _ ↦ hη_piece_mem m
    let h_fn : ℝ → ℂ :=
      D.indicator (⇑g₀) + (δ : ℂ) • ρ_fn + Dᶜ.indicator (fun x ↦ (β⁻¹ : ℂ) * g₀ x)
    have hh_mem : MemLp h_fn p volume :=
      (((Lp.memLp g₀).indicator hD_meas.nullMeasurableSet).add (hρ_mem.const_smul (δ : ℂ))).add
        (((Lp.memLp g₀).const_smul (β⁻¹ : ℂ)).indicator hD_meas.compl.nullMeasurableSet)
    let h' : Lp ℂ p volume := hh_mem.toLp h_fn
    let ξ_fn : ℝ → ℂ :=
      D.indicator (⇑k) + (δ : ℂ) • η_fn + Dᶜ.indicator (fun x ↦ (β⁻¹ : ℂ) * g₀ x)
    have hξ_mem : MemLp ξ_fn p volume :=
      (((Lp.memLp k).indicator hD_meas.nullMeasurableSet).add (hη_mem.const_smul (δ : ℂ))).add
        (((Lp.memLp g₀).const_smul (β⁻¹ : ℂ)).indicator hD_meas.compl.nullMeasurableSet)
    let ξ : Lp ℂ p volume := hξ_mem.toLp ξ_fn
    have hpiece_disj : ∀ {m₁ m₂ : ℤ}, m₁ ≠ m₂ → ∀ x ∈ unitIntervalIco m₁,
        x ∉ unitIntervalIco m₂ :=
      fun hne _ hx₁ hx₂ ↦ Set.disjoint_left.mp (pairwise_disjoint_unitIntervalIco hne) hx₁ hx₂
    have hρ_ind_mem (m : ℤ) (hm : m ∈ box) :
        (unitIntervalIco m).indicator ρ_fn = ρ_piece m := by
      ext x
      by_cases hx : x ∈ unitIntervalIco m
      · rw [Set.indicator_of_mem hx]
        dsimp only [ρ_fn]
        rw [Finset.sum_apply, Finset.sum_eq_single m]
        · intro m' _ hm'
          have hnot : x ∉ unitIntervalIco m' := hpiece_disj (Ne.symm hm') x hx
          dsimp only [ρ_piece]
          split_ifs <;> simp [hnot]
        · intro hnot
          exact (hnot hm).elim
      · have hnot : ρ_piece m x = 0 := by
          dsimp only [ρ_piece]
          split_ifs <;> simp [hx]
        rw [Set.indicator_of_notMem hx, hnot]
    have hη_ind_mem (m : ℤ) (hm : m ∈ box) :
        (unitIntervalIco m).indicator η_fn = η_piece m := by
      ext x
      by_cases hx : x ∈ unitIntervalIco m
      · rw [Set.indicator_of_mem hx]
        dsimp only [η_fn]
        rw [Finset.sum_apply, Finset.sum_eq_single m]
        · intro m' _ hm'
          have hnot : x ∉ unitIntervalIco m' := hpiece_disj (Ne.symm hm') x hx
          dsimp only [η_piece]
          split_ifs <;> simp [hnot]
        · intro hnot
          exact (hnot hm).elim
      · have hnot : η_piece m x = 0 := by
          dsimp only [η_piece]
          split_ifs <;> simp [hx]
        rw [Set.indicator_of_notMem hx, hnot]
    have hη_piece_norm (m : ℤ) : (eLpNorm (η_piece m) p volume).toReal = 1 := by
      dsimp only [η_piece]
      split_ifs with hk0
      · rw [eLpNorm_indicator_const (measurableSet_unitIntervalIco m).nullMeasurableSet hp0 hp]
        simp
      · have hk_pos : 0 < k_norm m :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hk0)
        have heq : (unitIntervalIco m).indicator ((((k_norm m)⁻¹ : ℝ) : ℂ) • ⇑k) =
            (((k_norm m)⁻¹ : ℝ) : ℂ) • (unitIntervalIco m).indicator (⇑k) := by
          ext x
          by_cases hx : x ∈ unitIntervalIco m <;> simp [hx]
        rw [heq, eLpNorm_const_smul, ENNReal.toReal_mul,
          toReal_enorm_ofReal (inv_nonneg.mpr hk_pos.le)]
        exact inv_mul_cancel₀ hk0
    have hη_support : D.indicator η_fn = η_fn := by
      ext x
      by_cases hx : x ∈ D
      · simp [hx]
      · rw [Set.indicator_of_notMem hx]
        dsimp only [η_fn]
        rw [Finset.sum_apply]
        refine (Finset.sum_eq_zero fun m hm ↦ ?_).symm
        have hnot : x ∉ unitIntervalIco m := fun hxm ↦ hx (by
          rw [hD_eq_biUnion, mem_iUnion₂]
          exact ⟨m, hm, hxm⟩)
        dsimp only [η_piece]
        split_ifs <;> simp [hnot]
    have hη_norm : (eLpNorm η_fn p volume).toReal = (2 * (N : ℝ)) ^ (1 / p.toReal) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hη_mem.aestronglyMeasurable,
        ← ENNReal.toReal_rpow]
      congr 1
      have hpoint : (fun x : ℝ ↦ ‖η_fn x‖ₑ ^ p.toReal) =
          ∑ m ∈ box, fun x : ℝ ↦ ‖η_piece m x‖ₑ ^ p.toReal := by
        ext x
        rw [Finset.sum_apply]
        by_cases hx : x ∈ D
        · rw [hD_eq_biUnion, mem_iUnion₂] at hx
          rcases hx with ⟨m₀, hm₀, hxm₀⟩
          have h1 : η_fn x = η_piece m₀ x := by
            rw [← Set.indicator_of_mem hxm₀ η_fn, hη_ind_mem m₀ hm₀]
          rw [h1, Finset.sum_eq_single m₀]
          · intro m _ hm
            have hnot : x ∉ unitIntervalIco m := hpiece_disj (Ne.symm hm) x hxm₀
            have h0 : η_piece m x = 0 := by
              dsimp only [η_piece]
              split_ifs <;> simp [hnot]
            simp [h0, hp_pos]
          · intro hnot
            exact (hnot hm₀).elim
        · have h0 : η_fn x = 0 := by
            rw [← hη_support, Set.indicator_of_notMem hx]
          rw [h0, Finset.sum_eq_zero]
          · simp [hp_pos]
          · intro m hm
            have hnot : x ∉ unitIntervalIco m := fun hxm ↦ hx (by
              rw [hD_eq_biUnion, mem_iUnion₂]
              exact ⟨m, hm, hxm⟩)
            have h0m : η_piece m x = 0 := by
              dsimp only [η_piece]
              split_ifs <;> simp [hnot]
            simp [h0m, hp_pos]
      rw [hpoint, lintegral_finset_sum_pi_ae _ (fun m _ ↦
        ((hη_piece_mem m).aestronglyMeasurable.eNorm).pow_const p.toReal)]
      have hterm : ∀ m ∈ box, ∫⁻ x, ‖η_piece m x‖ₑ ^ p.toReal ∂volume = 1 := by
        intro m _
        have h1 := hη_piece_norm m
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hη_piece_mem m).aestronglyMeasurable,
          ← ENNReal.toReal_rpow] at h1
        have h2 := congrArg (fun t : ℝ ↦ t ^ p.toReal) h1
        rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp_pos.ne',
          Real.rpow_one, Real.one_rpow] at h2
        have hfin : (∫⁻ x, ‖η_piece m x‖ₑ ^ p.toReal ∂volume) ≠ ⊤ := by
          have hlt := (hη_piece_mem m).eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
            (hη_piece_mem m).aestronglyMeasurable] at hlt
          intro heq
          rw [heq, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hlt
          exact lt_irrefl ⊤ hlt
        rw [← ENNReal.ofReal_toReal hfin, h2, ENNReal.ofReal_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Ico, sub_neg_eq_add,
        ← two_mul]
      have htoNat : ((2 * (N : ℤ)).toNat : ℝ) = 2 * (N : ℝ) := by
        have hnonneg : (0 : ℤ) ≤ 2 * (N : ℤ) := by positivity
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      simp [htoNat]
    have heLp_split : ∀ (φ : ℝ → ℂ), MemLp φ p volume →
        (eLpNorm φ p volume).toReal ^ p.toReal =
          (eLpNorm (D.indicator φ) p volume).toReal ^ p.toReal +
            (eLpNorm (Dᶜ.indicator φ) p volume).toReal ^ p.toReal := by
      intro φ hφ
      have hφ_D : MemLp (D.indicator φ) p volume := hφ.indicator hD_meas.nullMeasurableSet
      have hφ_Dc : MemLp (Dᶜ.indicator φ) p volume := hφ.indicator hD_meas.compl.nullMeasurableSet
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hφ.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hφ_D.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hφ_Dc.aestronglyMeasurable,
        ENNReal.toReal_rpow, ENNReal.toReal_rpow, ENNReal.toReal_rpow,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_one]
      have hlint_D : (∫⁻ x, ‖D.indicator φ x‖ₑ ^ p.toReal ∂volume) =
          ∫⁻ x in D, ‖φ x‖ₑ ^ p.toReal ∂volume := by
        rw [← lintegral_indicator hD_meas]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ D <;> simp [hx, hp_pos]
      have hlint_Dc : (∫⁻ x, ‖Dᶜ.indicator φ x‖ₑ ^ p.toReal ∂volume) =
          ∫⁻ x in Dᶜ, ‖φ x‖ₑ ^ p.toReal ∂volume := by
        rw [← lintegral_indicator hD_meas.compl]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ Dᶜ <;> simp [hx, hp_pos]
      rw [hlint_D, hlint_Dc]
      have hadd := lintegral_add_compl (μ := volume) (fun x ↦ ‖φ x‖ₑ ^ p.toReal) hD_meas
      have hfin : (∫⁻ x, ‖φ x‖ₑ ^ p.toReal ∂volume) ≠ ⊤ := by
        have hlt := hφ.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hφ.aestronglyMeasurable] at hlt
        intro heq
        rw [heq, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hlt
        exact lt_irrefl ⊤ hlt
      have hfin_D : (∫⁻ x in D, ‖φ x‖ₑ ^ p.toReal ∂volume) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral D _)
      have hfin_Dc : (∫⁻ x in Dᶜ, ‖φ x‖ₑ ^ p.toReal ∂volume) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral Dᶜ _)
      rw [← hadd, ENNReal.toReal_add hfin_D hfin_Dc]
    have hξ_ball : ξ ∈ ball f r := by
      rw [mem_ball, dist_eq_norm, Lp.norm_def]
      have hcoe_sub : (⇑(ξ - f) : ℝ → ℂ) =ᵐ[volume] fun x ↦ ξ_fn x - f x :=
        (Lp.coeFn_sub ξ f).trans (hξ_mem.coeFn_toLp.sub (Eventually.of_forall fun _ ↦ rfl))
      rw [eLpNorm_congr_ae hcoe_sub]
      have hmem_sub : MemLp (fun x ↦ ξ_fn x - f x) p volume := hξ_mem.sub (Lp.memLp f)
      have hsplit := heLp_split (fun x ↦ ξ_fn x - f x) hmem_sub
      have hD_eq : D.indicator (fun x ↦ ξ_fn x - f x) =
          (δ : ℂ) • η_fn + D.indicator (fun y ↦ k y - f y) := by
        ext x
        by_cases hx : x ∈ D
        · have hxDc : x ∉ Dᶜ := by simp [hx]
          have hηx : D.indicator η_fn x = η_fn x := by rw [hη_support]
          rw [Set.indicator_of_mem hx] at hηx
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hx, ξ_fn,
            Set.indicator_of_notMem hxDc, add_zero]
          ring
        · have hηx : η_fn x = 0 := by rw [← hη_support, Set.indicator_of_notMem hx]
          simp [ξ_fn, hx, hηx]
      have hδη_norm : (eLpNorm ((δ : ℂ) • η_fn) p volume).toReal =
          (ε ^ (1 / p.toReal) * r - α) / 2 := by
        rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm_ofReal hδ_pos.le, hη_norm]
        dsimp only [δ]
        field_simp [h2N_rpow_pos.ne']
      have hkfD_le : (eLpNorm (D.indicator (fun y ↦ k y - f y)) p volume).toReal ≤ ‖k - f‖ := by
        rw [Lp.norm_def]
        have hcoe_kf : (⇑(k - f) : ℝ → ℂ) =ᵐ[volume] fun y ↦ k y - f y := Lp.coeFn_sub k f
        rw [eLpNorm_congr_ae hcoe_kf]
        exact ENNReal.toReal_mono (((Lp.memLp k).sub (Lp.memLp f)).eLpNorm_lt_top.ne)
          (eLpNorm_indicator_le _ hD_meas.nullMeasurableSet)
      have hD_tri : (eLpNorm (D.indicator (fun x ↦ ξ_fn x - f x)) p volume).toReal ≤
          (eLpNorm ((δ : ℂ) • η_fn) p volume).toReal +
            (eLpNorm (D.indicator (fun y ↦ k y - f y)) p volume).toReal := by
        rw [hD_eq]
        have hm1 := hη_mem.const_smul (δ : ℂ)
        have hm2 := ((Lp.memLp k).sub (Lp.memLp f)).indicator hD_meas.nullMeasurableSet
        have hle := eLpNorm_add_le (f := (δ : ℂ) • η_fn)
          (g := D.indicator (fun y ↦ k y - f y)) (μ := volume) (Fact.out : 1 ≤ p)
        exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨hm1.eLpNorm_lt_top.ne, hm2.eLpNorm_lt_top.ne⟩) hle).trans_eq
          (ENNReal.toReal_add hm1.eLpNorm_lt_top.ne hm2.eLpNorm_lt_top.ne)
      have hD_lt : (eLpNorm (D.indicator (fun x ↦ ξ_fn x - f x)) p volume).toReal <
          ε ^ (1 / p.toReal) * r := by linarith
      have hD_pow_lt : (eLpNorm (D.indicator (fun x ↦ ξ_fn x - f x)) p volume).toReal ^ p.toReal <
          ε * r ^ p.toReal := by
        have h1 := Real.rpow_lt_rpow ENNReal.toReal_nonneg hD_lt hp_pos
        rwa [Real.mul_rpow (Real.rpow_nonneg hε_pos.le _) hr.le,
          ← Real.rpow_mul hε_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
      have hDc_le : (eLpNorm (Dᶜ.indicator (fun x ↦ ξ_fn x - f x)) p volume).toReal ≤
          (eLpNorm (Dᶜ.indicator Ψ) p volume).toReal := by
        refine ENNReal.toReal_mono
          (hΨ_mem.indicator hD_meas.compl.nullMeasurableSet).eLpNorm_lt_top.ne
          (eLpNorm_mono (hmem_sub.indicator hD_meas.compl.nullMeasurableSet).aestronglyMeasurable
            fun x ↦ ?_)
        by_cases hx : x ∈ Dᶜ
        · have hxD : x ∉ D := hx
          have hηx : η_fn x = 0 := by rw [← hη_support, Set.indicator_of_notMem hxD]
          simp only [Set.indicator_of_mem hx, ξ_fn, Pi.add_apply, Set.indicator_of_notMem hxD,
            Pi.smul_apply, hηx, smul_zero, add_zero, zero_add]
          have h1 := norm_sub_le ((β⁻¹ : ℂ) * g₀ x) (f x)
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le] at h1
          have hnonneg : 0 ≤ ‖f x‖ + β⁻¹ * ‖g₀ x‖ := by positivity
          have hΨx : ‖Ψ x‖ = ‖f x‖ + β⁻¹ * ‖g₀ x‖ := by
            dsimp only [Ψ]
            rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
          rw [hΨx]
          linarith
        · simp [Set.indicator_of_notMem hx]
      have hDc_pow_lt :
          (eLpNorm (Dᶜ.indicator (fun x ↦ ξ_fn x - f x)) p volume).toReal ^ p.toReal <
            (1 - ε) * r ^ p.toReal := by
        have hlt := hDc_le.trans_lt hN_tail
        have h1 := Real.rpow_lt_rpow ENNReal.toReal_nonneg hlt hp_pos
        rwa [Real.mul_rpow (Real.rpow_nonneg (sub_pos.mpr hε_lt_one).le _) hr.le,
          ← Real.rpow_mul (sub_pos.mpr hε_lt_one).le,
          one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
      have hsum_pow :
          (eLpNorm (fun x ↦ ξ_fn x - f x) p volume).toReal ^ p.toReal < r ^ p.toReal := by
        linarith
      have hpow_inv := Real.rpow_lt_rpow
        (Real.rpow_nonneg ENNReal.toReal_nonneg _) hsum_pow (one_div_pos.mpr hp_pos)
      rwa [← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul hr.le,
        mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one] at hpow_inv
    have hh'_piece_in (m : ℤ) (hm : m ∈ box) :
        (eLpNorm ((unitIntervalSet m).indicator (⇑h')) p volume).toReal = g_norm m + δ := by
      rw [eLpNorm_indicator_unitIntervalSet_eq_Ico]
      have hcoe : (unitIntervalIco m).indicator (⇑h') =ᵐ[volume]
          (unitIntervalIco m).indicator h_fn :=
        hh_mem.coeFn_toLp.mono fun x hx ↦ by
          by_cases hxm : x ∈ unitIntervalIco m
          · simp only [Set.indicator_of_mem hxm]
            exact hx
          · simp only [Set.indicator_of_notMem hxm]
      rw [eLpNorm_congr_ae hcoe]
      have hsubD : unitIntervalIco m ⊆ D := by
        intro x hx
        rw [hD_eq_biUnion, mem_iUnion₂]
        exact ⟨m, hm, hx⟩
      have hind_eq : (unitIntervalIco m).indicator h_fn =
          fun x ↦ (unitIntervalIco m).indicator (⇑g₀) x + (δ : ℂ) * ρ_piece m x := by
        ext x
        by_cases hx : x ∈ unitIntervalIco m
        · have hxD : x ∈ D := hsubD hx
          have hρx : ρ_fn x = ρ_piece m x := by
            rw [← Set.indicator_of_mem hx ρ_fn, hρ_ind_mem m hm]
          simp [h_fn, hx, hxD, hρx]
        · have hρx : ρ_piece m x = 0 := by
            dsimp only [ρ_piece]
            split_ifs <;> simp [hx]
          simp [hx, hρx]
      rw [hind_eq]
      dsimp only [ρ_piece]
      split_ifs with hg0_eq
      · have hg0_ae : (unitIntervalIco m).indicator (⇑g₀) =ᵐ[volume] 0 := by
          rw [← eLpNorm_eq_zero_iff (p := p) hp0]
          exact (ENNReal.toReal_eq_zero_iff _).mp hg0_eq |>.resolve_right
            ((Lp.memLp g₀).indicator
              (measurableSet_unitIntervalIco m).nullMeasurableSet).eLpNorm_lt_top.ne
        have hae_add : (fun x ↦ (unitIntervalIco m).indicator (⇑g₀) x +
            (δ : ℂ) * (unitIntervalIco m).indicator (fun _ ↦ (1 : ℂ)) x) =ᵐ[volume]
            (δ : ℂ) • (unitIntervalIco m).indicator (fun _ ↦ (1 : ℂ)) := by
          filter_upwards [hg0_ae] with x hx
          rw [Pi.zero_apply] at hx
          simp [hx]
        rw [eLpNorm_congr_ae hae_add, eLpNorm_const_smul,
          eLpNorm_indicator_const (measurableSet_unitIntervalIco m).nullMeasurableSet hp0 hp,
          ENNReal.toReal_mul, toReal_enorm_ofReal hδ_pos.le]
        simp [hg0_eq]
      · have hg_pos : 0 < g_norm m :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hg0_eq)
        have hprop : (fun x ↦ (unitIntervalIco m).indicator (⇑g₀) x +
            (δ : ℂ) * (unitIntervalIco m).indicator ((((g_norm m)⁻¹ : ℝ) : ℂ) • ⇑g₀) x) =
            ((1 + δ * (g_norm m)⁻¹ : ℝ) : ℂ) • (unitIntervalIco m).indicator (⇑g₀) := by
          ext x
          by_cases hx : x ∈ unitIntervalIco m
          · simp only [Set.indicator_of_mem hx, Pi.smul_apply, smul_eq_mul]
            push_cast
            ring
          · simp [hx]
        have hpos_c : 0 ≤ 1 + δ * (g_norm m)⁻¹ := by positivity
        rw [hprop, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm_ofReal hpos_c]
        change (1 + δ * (g_norm m)⁻¹) * g_norm m = g_norm m + δ
        rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hg0_eq, mul_one]
    have hξ_piece_in (m : ℤ) (hm : m ∈ box) :
        (eLpNorm ((unitIntervalSet m).indicator (⇑ξ)) p volume).toReal = k_norm m + δ := by
      rw [eLpNorm_indicator_unitIntervalSet_eq_Ico]
      have hcoe : (unitIntervalIco m).indicator (⇑ξ) =ᵐ[volume]
          (unitIntervalIco m).indicator ξ_fn :=
        hξ_mem.coeFn_toLp.mono fun x hx ↦ by
          by_cases hxm : x ∈ unitIntervalIco m
          · simp only [Set.indicator_of_mem hxm]
            exact hx
          · simp only [Set.indicator_of_notMem hxm]
      rw [eLpNorm_congr_ae hcoe]
      have hsubD : unitIntervalIco m ⊆ D := by
        intro x hx
        rw [hD_eq_biUnion, mem_iUnion₂]
        exact ⟨m, hm, hx⟩
      have hind_eq : (unitIntervalIco m).indicator ξ_fn =
          fun x ↦ (unitIntervalIco m).indicator (⇑k) x + (δ : ℂ) * η_piece m x := by
        ext x
        by_cases hx : x ∈ unitIntervalIco m
        · have hxD : x ∈ D := hsubD hx
          have hηx : η_fn x = η_piece m x := by
            rw [← Set.indicator_of_mem hx η_fn, hη_ind_mem m hm]
          simp [ξ_fn, hx, hxD, hηx]
        · have hηx : η_piece m x = 0 := by
            dsimp only [η_piece]
            split_ifs <;> simp [hx]
          simp [hx, hηx]
      rw [hind_eq]
      dsimp only [η_piece]
      split_ifs with hk0_eq
      · have hk0_ae : (unitIntervalIco m).indicator (⇑k) =ᵐ[volume] 0 := by
          rw [← eLpNorm_eq_zero_iff (p := p) hp0]
          exact (ENNReal.toReal_eq_zero_iff _).mp hk0_eq |>.resolve_right
            ((Lp.memLp k).indicator
              (measurableSet_unitIntervalIco m).nullMeasurableSet).eLpNorm_lt_top.ne
        have hae_add : (fun x ↦ (unitIntervalIco m).indicator (⇑k) x +
            (δ : ℂ) * (unitIntervalIco m).indicator (fun _ ↦ (1 : ℂ)) x) =ᵐ[volume]
            (δ : ℂ) • (unitIntervalIco m).indicator (fun _ ↦ (1 : ℂ)) := by
          filter_upwards [hk0_ae] with x hx
          rw [Pi.zero_apply] at hx
          simp [hx]
        rw [eLpNorm_congr_ae hae_add, eLpNorm_const_smul,
          eLpNorm_indicator_const (measurableSet_unitIntervalIco m).nullMeasurableSet hp0 hp,
          ENNReal.toReal_mul, toReal_enorm_ofReal hδ_pos.le]
        simp [hk0_eq]
      · have hk_pos : 0 < k_norm m :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hk0_eq)
        have hprop : (fun x ↦ (unitIntervalIco m).indicator (⇑k) x +
            (δ : ℂ) * (unitIntervalIco m).indicator ((((k_norm m)⁻¹ : ℝ) : ℂ) • ⇑k) x) =
            ((1 + δ * (k_norm m)⁻¹ : ℝ) : ℂ) • (unitIntervalIco m).indicator (⇑k) := by
          ext x
          by_cases hx : x ∈ unitIntervalIco m
          · simp only [Set.indicator_of_mem hx, Pi.smul_apply, smul_eq_mul]
            push_cast
            ring
          · simp [hx]
        have hpos_c : 0 ≤ 1 + δ * (k_norm m)⁻¹ := by positivity
        rw [hprop, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm_ofReal hpos_c]
        change (1 + δ * (k_norm m)⁻¹) * k_norm m = k_norm m + δ
        rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hk0_eq, mul_one]
    have hh'_piece_out (m : ℤ) (hm : m ∉ box) :
        (eLpNorm ((unitIntervalSet m).indicator (⇑h')) p volume).toReal = β⁻¹ * g_norm m := by
      rw [eLpNorm_indicator_unitIntervalSet_eq_Ico]
      have hcoe : (unitIntervalIco m).indicator (⇑h') =ᵐ[volume]
          (unitIntervalIco m).indicator h_fn :=
        hh_mem.coeFn_toLp.mono fun x hx ↦ by
          by_cases hxm : x ∈ unitIntervalIco m
          · simp only [Set.indicator_of_mem hxm]
            exact hx
          · simp only [Set.indicator_of_notMem hxm]
      rw [eLpNorm_congr_ae hcoe]
      have hdisjD : Disjoint (unitIntervalIco m) D := by
        rw [hD_eq_biUnion, Set.disjoint_iUnion₂_right]
        intro m' hm'
        exact pairwise_disjoint_unitIntervalIco (fun (heq : m = m') ↦ hm (heq.symm ▸ hm'))
      have hind_eq : (unitIntervalIco m).indicator h_fn =
          (((β⁻¹ : ℝ) : ℂ) • (unitIntervalIco m).indicator (⇑g₀)) := by
        ext x
        by_cases hx : x ∈ unitIntervalIco m
        · have hxD : x ∉ D := Set.disjoint_left.mp hdisjD hx
          have hρx : ρ_fn x = 0 := by
            dsimp only [ρ_fn]
            rw [Finset.sum_apply]
            refine Finset.sum_eq_zero fun m' hm' ↦ ?_
            have hnot : x ∉ unitIntervalIco m' :=
              hpiece_disj (fun (heq : m = m') ↦ hm (heq.symm ▸ hm')) x hx
            dsimp only [ρ_piece]
            split_ifs <;> simp [hnot]
          simp [h_fn, hx, hxD, hρx]
        · simp [hx]
      rw [hind_eq, eLpNorm_const_smul, ENNReal.toReal_mul,
        toReal_enorm_ofReal (inv_nonneg.mpr hβ_pos.le)]
    have hξ_piece_out (m : ℤ) (hm : m ∉ box) :
        (eLpNorm ((unitIntervalSet m).indicator (⇑ξ)) p volume).toReal = β⁻¹ * g_norm m := by
      rw [eLpNorm_indicator_unitIntervalSet_eq_Ico]
      have hcoe : (unitIntervalIco m).indicator (⇑ξ) =ᵐ[volume]
          (unitIntervalIco m).indicator ξ_fn :=
        hξ_mem.coeFn_toLp.mono fun x hx ↦ by
          by_cases hxm : x ∈ unitIntervalIco m
          · simp only [Set.indicator_of_mem hxm]
            exact hx
          · simp only [Set.indicator_of_notMem hxm]
      rw [eLpNorm_congr_ae hcoe]
      have hdisjD : Disjoint (unitIntervalIco m) D := by
        rw [hD_eq_biUnion, Set.disjoint_iUnion₂_right]
        intro m' hm'
        exact pairwise_disjoint_unitIntervalIco (fun (heq : m = m') ↦ hm (heq.symm ▸ hm'))
      have hind_eq : (unitIntervalIco m).indicator ξ_fn =
          (((β⁻¹ : ℝ) : ℂ) • (unitIntervalIco m).indicator (⇑g₀)) := by
        ext x
        by_cases hx : x ∈ unitIntervalIco m
        · have hxD : x ∉ D := Set.disjoint_left.mp hdisjD hx
          have hηx : η_fn x = 0 := by rw [← hη_support, Set.indicator_of_notMem hxD]
          simp [ξ_fn, hx, hxD, hηx]
        · simp [hx]
      rw [hind_eq, eLpNorm_const_smul, ENNReal.toReal_mul,
        toReal_enorm_ofReal (inv_nonneg.mpr hβ_pos.le)]
    have hξ_theta : ξ ∈ thetaSetRealLp p h' := by
      rw [mem_thetaSetRealLp_iff_toReal]
      intro m
      by_cases hm : m ∈ box
      · rw [hh'_piece_in m hm, hξ_piece_in m hm]
        have hk_ge_g : g_norm m ≤ k_norm m := by
          simpa [g_norm, k_norm, ← eLpNorm_indicator_unitIntervalSet_eq_Ico] using
            (mem_thetaSetRealLp_iff_toReal.mp hk_theta) m
        linarith
      · rw [hh'_piece_out m hm, hξ_piece_out m hm]
    have hsub : thetaSetRealLp p h' ∩ ball f r ⊆ thetaSetRealLp p g₀ ∩ ball f r := by
      rintro u ⟨hu_theta, hu_ball⟩
      refine ⟨mem_thetaSetRealLp_iff_toReal.mpr fun m ↦ ?_, hu_ball⟩
      have hu_m := (mem_thetaSetRealLp_iff_toReal.mp hu_theta) m
      have hg_m : (eLpNorm ((unitIntervalSet m).indicator (⇑g₀)) p volume).toReal = g_norm m := by
        simp [g_norm, eLpNorm_indicator_unitIntervalSet_eq_Ico]
      rw [hg_m]
      by_cases hm : m ∈ box
      · rw [hh'_piece_in m hm] at hu_m
        linarith
      · rw [hh'_piece_out m hm] at hu_m
        have h1_le_inv : 1 ≤ β⁻¹ := one_le_inv₀ hβ_pos |>.mpr (by linarith)
        have hle : 1 * g_norm m ≤ β⁻¹ * g_norm m :=
          mul_le_mul_of_nonneg_right h1_le_inv ENNReal.toReal_nonneg
        linarith
    refine ⟨thetaSetRealLp p h', ⟨h', rfl⟩, ⟨ξ, hξ_theta, hξ_ball⟩, hsub, ?_⟩
    rintro u ⟨hu_theta, hu_ball⟩
    have huf : ‖u - f‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hu_ball
    let r' : ℝ := min δ (lam' * (r - ‖u - f‖))
    have hr'_pos : 0 < r' := lt_min hδ_pos (mul_pos hlam'0 (sub_pos.mpr huf))
    refine not_isLambdaPorousAt_of_exists_pos ⟨r', hr'_pos, fun v hv_ball hvu ↦ ?_⟩
    have hvu_lt : ‖v - u‖ < r' := by simpa [dist_eq_norm] using mem_ball.mp hv_ball
    have hvu_le_δ : ‖v - u‖ ≤ δ := hvu_lt.le.trans (min_le_left _ _)
    have hvu_lt_lam : ‖v - u‖ < lam' * (r - ‖u - f‖) := hvu_lt.trans_le (min_le_right _ _)
    let γ_fn : ℝ → ℂ :=
      D.indicator (⇑v) +
        Dᶜ.indicator (fun x ↦ ((‖v x‖ + β * ‖u x - v x‖ : ℝ) : ℂ) * unitPhase (v x))
    have hγ_sub_v_eq : (fun x ↦ γ_fn x - v x) =
        Dᶜ.indicator (fun x ↦ ((β * ‖u x - v x‖ : ℝ) : ℂ) * unitPhase (v x)) := by
      ext x
      by_cases hxD : x ∈ D
      · simp [γ_fn, hxD]
      · simp only [γ_fn, Pi.add_apply, Set.indicator_of_notMem hxD, Set.mem_compl_iff, hxD,
          not_false_eq_true, Set.indicator_of_mem, zero_add,
          add_mul_unitPhase_sub_self (v x) (β * ‖u x - v x‖)]
    have hdiff_mem : MemLp (fun x ↦ u x - v x) p volume := (Lp.memLp u).sub (Lp.memLp v)
    have hγ_diff_meas : AEStronglyMeasurable (fun x ↦ γ_fn x - v x) volume := by
      rw [hγ_sub_v_eq]
      exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.mul hdiff_mem.aestronglyMeasurable.norm)).mul
        (aestronglyMeasurable_unitPhase_comp
          (Lp.aestronglyMeasurable v))).indicator hD_meas.compl
    have hγ_diff_mem : MemLp (fun x ↦ γ_fn x - v x) p volume := by
      refine MemLp.mono'
        ((hdiff_mem.const_smul (β : ℂ)).indicator hD_meas.compl.nullMeasurableSet).norm
        hγ_diff_meas (Eventually.of_forall fun x ↦ ?_)
      rw [congr_fun hγ_sub_v_eq x]
      by_cases hxD : x ∈ D
      · simp [hxD]
      · simp [hxD, Real.norm_of_nonneg hβ_pos.le]
    have hγ_mem : MemLp γ_fn p volume := by
      convert hγ_diff_mem.add (Lp.memLp v) using 1
      ext x
      simp
    let γ : Lp ℂ p volume := hγ_mem.toLp γ_fn
    have hγ_v_norm : ‖γ - v‖ < lam' * dist u v := by
      rw [Lp.norm_def, dist_eq_norm]
      have hcoe : (⇑(γ - v) : ℝ → ℂ) =ᵐ[volume] fun x ↦ γ_fn x - v x :=
        (Lp.coeFn_sub γ v).trans (hγ_mem.coeFn_toLp.sub (Eventually.of_forall fun _ ↦ rfl))
      rw [eLpNorm_congr_ae hcoe]
      have hle : eLpNorm (fun x ↦ γ_fn x - v x) p volume ≤
          eLpNorm ((β : ℂ) • fun x ↦ u x - v x) p volume := by
        refine eLpNorm_mono hγ_diff_meas fun x ↦ ?_
        rw [congr_fun hγ_sub_v_eq x]
        by_cases hxD : x ∈ D
        · simp [hxD, mul_nonneg hβ_pos.le (norm_nonneg _), Real.norm_of_nonneg hβ_pos.le]
        · simp [hxD, Real.norm_of_nonneg hβ_pos.le]
      have h1 : (eLpNorm ((β : ℂ) • fun x ↦ u x - v x) p volume).toReal = β * ‖u - v‖ := by
        have hcoe_uv : (⇑(u - v) : ℝ → ℂ) =ᵐ[volume] fun x ↦ u x - v x := Lp.coeFn_sub u v
        rw [← eLpNorm_congr_ae (hcoe_uv.const_smul (β : ℂ)),
          eLpNorm_const_smul (β : ℂ) (⇑(u - v)), ENNReal.toReal_mul,
          toReal_enorm_ofReal hβ_pos.le, Lp.norm_def]
      have h2 : (eLpNorm (fun x ↦ γ_fn x - v x) p volume).toReal ≤ β * ‖u - v‖ := by
        rw [← h1]
        exact ENNReal.toReal_mono (hdiff_mem.const_smul (β : ℂ)).eLpNorm_lt_top.ne hle
      have huv_pos : 0 < ‖u - v‖ := norm_sub_pos_iff.mpr (Ne.symm hvu)
      nlinarith
    have hγ_ball_v : γ ∈ ball v (lam' * dist u v) := by
      simpa [mem_ball, dist_eq_norm] using hγ_v_norm
    have hγ_ball_f : γ ∈ ball f r := by
      rw [mem_ball, dist_eq_norm]
      have htri : ‖γ - f‖ ≤ ‖γ - v‖ + ‖v - u‖ + ‖u - f‖ := by
        simpa [dist_eq_norm] using dist_triangle4 γ v u f
      have huv_eq : dist u v = ‖v - u‖ := by rw [dist_comm, dist_eq_norm]
      rw [huv_eq] at hγ_v_norm
      have hlam'_le : lam' ≤ 1 / 2 := by assumption
      have hvu_pos : 0 ≤ ‖v - u‖ := norm_nonneg _
      nlinarith
    have hγ_theta : γ ∈ thetaSetRealLp p g₀ := by
      rw [mem_thetaSetRealLp_iff_toReal]
      intro m
      have hu_m := (mem_thetaSetRealLp_iff_toReal.mp hu_theta) m
      have hg_m : (eLpNorm ((unitIntervalSet m).indicator (⇑g₀)) p volume).toReal = g_norm m := by
        simp [g_norm, eLpNorm_indicator_unitIntervalSet_eq_Ico]
      rw [hg_m, eLpNorm_indicator_unitIntervalSet_eq_Ico]
      have hcoe_γ : (unitIntervalIco m).indicator (⇑γ) =ᵐ[volume]
          (unitIntervalIco m).indicator γ_fn :=
        hγ_mem.coeFn_toLp.mono fun x hx ↦ by
          by_cases hxm : x ∈ unitIntervalIco m
          · simp only [Set.indicator_of_mem hxm]
            exact hx
          · simp only [Set.indicator_of_notMem hxm]
      rw [eLpNorm_congr_ae hcoe_γ]
      by_cases hm : m ∈ box
      · rw [hh'_piece_in m hm] at hu_m
        have hsubD : unitIntervalIco m ⊆ D := by
          intro x hx
          rw [hD_eq_biUnion, mem_iUnion₂]
          exact ⟨m, hm, hx⟩
        have hind_eq :
            (unitIntervalIco m).indicator γ_fn = (unitIntervalIco m).indicator (⇑v) := by
          ext x
          by_cases hx : x ∈ unitIntervalIco m
          · have hxD : x ∈ D := hsubD hx
            simp [γ_fn, hx, hxD]
          · simp [hx]
        rw [hind_eq, ← eLpNorm_indicator_unitIntervalSet_eq_Ico]
        have hdiff := abs_eLpNorm_indicator_sub_le u v (unitIntervalSet m)
          (measurableSet_unitIntervalSet m)
        have huv_eq : ‖u - v‖ = ‖v - u‖ := norm_sub_rev u v
        have hsub_le : (eLpNorm ((unitIntervalSet m).indicator (⇑u)) p volume).toReal -
            (eLpNorm ((unitIntervalSet m).indicator (⇑v)) p volume).toReal ≤ δ :=
          (le_abs_self _).trans (hdiff.1.trans (hdiff.2.trans (by linarith)))
        linarith
      · rw [hh'_piece_out m hm] at hu_m
        have hdisjD : Disjoint (unitIntervalIco m) D := by
          rw [hD_eq_biUnion, Set.disjoint_iUnion₂_right]
          intro m' hm'
          exact pairwise_disjoint_unitIntervalIco (fun (heq : m = m') ↦ hm (heq.symm ▸ hm'))
        have hbu_meas : AEStronglyMeasurable
            ((unitIntervalIco m).indicator (fun x ↦ (β : ℂ) * u x)) volume :=
          (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable u)).indicator
            (measurableSet_unitIntervalIco m)
        have hle_u : eLpNorm ((unitIntervalIco m).indicator (fun x ↦ (β : ℂ) * u x)) p volume ≤
            eLpNorm ((unitIntervalIco m).indicator γ_fn) p volume := by
          refine eLpNorm_mono hbu_meas fun x ↦ ?_
          by_cases hx : x ∈ unitIntervalIco m
          · have hxD : x ∉ D := Set.disjoint_left.mp hdisjD hx
            simp only [Set.indicator_of_mem hx, γ_fn, Pi.add_apply, Set.indicator_of_notMem hxD,
              Set.mem_compl_iff, hxD, not_false_eq_true, Set.indicator_of_mem, zero_add,
              norm_add_mul_unitPhase (v x) (mul_nonneg hβ_pos.le (norm_nonneg _)),
              norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ_pos.le]
            have htri : ‖u x‖ ≤ ‖v x‖ + ‖u x - v x‖ := by
              simpa using norm_add_le (v x) (u x - v x)
            have hβ_le_one : β ≤ 1 := by linarith
            have : β * ‖v x‖ ≤ 1 * ‖v x‖ :=
              mul_le_mul_of_nonneg_right hβ_le_one (norm_nonneg _)
            nlinarith
          · simp [hx]
        have hsmul_u :
            (eLpNorm ((unitIntervalIco m).indicator (fun x ↦ (β : ℂ) * u x)) p volume).toReal =
              β * (eLpNorm ((unitIntervalSet m).indicator (⇑u)) p volume).toReal := by
          rw [eLpNorm_indicator_unitIntervalSet_eq_Ico]
          have heq : (unitIntervalIco m).indicator (fun x ↦ (β : ℂ) * u x) =
              (β : ℂ) • (unitIntervalIco m).indicator (⇑u) := by
            ext x
            by_cases hx : x ∈ unitIntervalIco m <;> simp [hx]
          rw [heq, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm_ofReal hβ_pos.le]
        have hγ_ge : β * (eLpNorm ((unitIntervalSet m).indicator (⇑u)) p volume).toReal ≤
            (eLpNorm ((unitIntervalIco m).indicator γ_fn) p volume).toReal := by
          rw [← hsmul_u]
          exact ENNReal.toReal_mono
            (hγ_mem.indicator
              (measurableSet_unitIntervalIco m).nullMeasurableSet).eLpNorm_lt_top.ne
            hle_u
        have h1 :
            g_norm m ≤ β * (eLpNorm ((unitIntervalSet m).indicator (⇑u)) p volume).toReal := by
          have := mul_le_mul_of_nonneg_left hu_m hβ_pos.le
          rwa [mul_inv_cancel_left₀ hβ_pos.ne'] at this
        linarith
    exact ⟨γ, hγ_ball_v, hγ_theta, hγ_ball_f⟩
  exact not_isSigmaPorous_of_family_le_half hne hcl hstep ⟨g, rfl⟩

/-- **Theorem 2.9**: Let $1 \le p < \infty$ and $\tau$ be Lebesgue measure on
$\mathbb{R}$. For each $g \in L^p(\mathbb{R}, \tau)$, the set
$\Theta_g := \{f \in L^p(\mathbb{R}, \tau) :
  \|f\chi_{[m,m+1]}\|_p \ge \|g\chi_{[m,m+1]}\|_p \text{ for all } m \in \mathbb{Z}\}$
is not $\sigma$-$\lambda$-porous for any $\lambda > 0$. -/
theorem not_isSigmaLambdaPorous_thetaSetRealLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : Lp ℂ p (volume : Measure ℝ)) {lam : ℝ} (hlam : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam (thetaSetRealLp p g) :=
  (not_isSigmaPorous_and_lambda_thetaSetRealLp p hp g).1 lam hlam

/-- **Theorem 2.9**: $\Theta_g$ is not $\sigma$-porous in
$L^p(\mathbb{R}, \tau)$. -/
theorem not_isSigmaPorous_thetaSetRealLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : Lp ℂ p (volume : Measure ℝ)) :
    ¬ IsSigmaPorous (thetaSetRealLp p g) :=
  (not_isSigmaPorous_and_lambda_thetaSetRealLp p hp g).2

end UnitIntervalTheta

end Papers.arxiv_2301_02908
