module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.KallenbergSimple.PoissonLimit
public import Papers.arxiv_2301_10113.ClusterDefinitions
public import Papers.arxiv_2301_10113.ExtremalFunctional

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Cluster Counting Process Convergence (Sections 4 and 6, Theorem 2)

Formalizes index-set transfer lemmas for `SatisfiesSVFieldAssumptions`, Jordan-set expectation and
void-probability limits for box-cluster counting processes (`N_n`), asymptotic absence of adjacent
box exceedances, countable rational box-union sandwiching, and Theorem 2
(`\label{thm:clusterconvergence}`, Eqs. `\eqref{eq:clusterconv1}` and `\eqref{eq:clusterconv2}`) of
Mads Stehr and Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*
(`arXiv:2301.10113v1`), under standard Lean axioms.

## Main declarations
* **Transfer helpers**: `IsRegularLatticeSeq.shift`, `IsBoxApproxGeometry.shift`,
  `SatisfiesSVFieldAssumptions.shift`, `SatisfiesSVFieldAssumptions.of_card_ratio`.
* **Jordan-set limits**: `tendsto_maxAndBoxSums_jordan`,
  `tendsto_lintegral_boxClusterMeasure_jordan`, `tendsto_integral_boxClusterSetCount_jordan`,
  `tendsto_void_boxClusterMeasure_jordan`, `tendsto_prob_not_noAdjacentBoxExceedance`.
* **Theorem 2 (`thm:clusterconvergence`)**: `thm_clusterConvergence_box`,
  `thm_clusterConvergence_prox`, `thm_clusterConvergence_box_ergodic`,
  `thm_clusterConvergence_prox_ergodic`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2301_10113

/-! ### 1. Index-Shift and Cardinality-Ratio Transfer Helpers -/

section TransferHelpers

variable {d : ℕ}

/-- Shifting a regular lattice sequence by `N` preserves `IsRegularLatticeSeq`. -/
theorem IsRegularLatticeSeq.shift {D : ℕ → Finset (Fin d → ℤ)}
    (hD : IsRegularLatticeSeq D) (N : ℕ) : IsRegularLatticeSeq (fun n ↦ D (n + N)) := by
  rcases isRegularLatticeSeq_iff.mp hD with ⟨a, b, c, hc_pos, hab, hmono, hsub, hreg, huniv⟩
  refine isRegularLatticeSeq_iff.mpr ⟨fun n ↦ a (n + N), fun n ↦ b (n + N), c, hc_pos,
    fun n ↦ hab (n + N), fun m n hmn ↦ hmono (Nat.add_le_add_right hmn N),
    fun n ↦ hsub (n + N), fun n ↦ hreg (n + N), ?_⟩
  refine Set.Subset.antisymm (Set.subset_univ _) fun z _ ↦ ?_
  have hz : z ∈ ⋃ n, (Finset.Icc (a n) (b n) : Set (Fin d → ℤ)) := huniv ▸ Set.mem_univ z
  rcases Set.mem_iUnion.mp hz with ⟨n, hzn⟩
  exact Set.mem_iUnion.mpr ⟨n, hmono (Nat.le_add_right n N) hzn⟩

/-- Shifting `(D, t_seq, x_seq)` by `N` preserves `IsBoxApproxGeometry`. -/
theorem IsBoxApproxGeometry.shift {D : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ}
    {x_seq : ℕ → Fin d → ℝ} (hgeom : IsBoxApproxGeometry D t_seq x_seq) (N : ℕ) :
    IsBoxApproxGeometry (fun n ↦ D (n + N)) (fun n ↦ t_seq (n + N)) (fun n ↦ x_seq (n + N)) := by
  rcases isBoxApproxGeometry_iff.mp hgeom with ⟨hreg, ht_pos, hx, ht_top, ht_div, hdiff⟩
  exact isBoxApproxGeometry_iff.mpr ⟨hreg.shift N, fun n l ↦ ht_pos (n + N) l,
    fun n l ↦ hx (n + N) l,
    tendstoCoordAtTop_iff.mpr fun l ↦ (tendstoCoordAtTop_iff.mp ht_top l).comp
      (tendsto_add_atTop_nat N),
    ht_div.comp (tendsto_add_atTop_nat N), hdiff.comp (tendsto_add_atTop_nat N)⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Shifting `(D, t_seq)` by `N` preserves `SatisfiesSVFieldAssumptions`. -/
theorem SatisfiesSVFieldAssumptions.shift {P : Measure Ω} {D : ℕ → Finset (Fin d → ℤ)}
    {t_seq : ℕ → Fin d → ℕ} {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ}
    {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ} {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)}
    {Cplus Cminus : ℕ → ℝ}
    (h : SatisfiesSVFieldAssumptions P D t_seq lo Y Z Zt α p Θt Cplus Cminus) (N : ℕ) :
    SatisfiesSVFieldAssumptions P (fun n ↦ D (n + N)) (fun n ↦ t_seq (n + N)) lo Y Z Zt α p
      Θt Cplus Cminus where
  stationary_Z := h.stationary_Z
  tailBalance_Z := h.tailBalance_Z
  stationary_Zt := h.stationary_Zt
  identDistrib_pair := h.identDistrib_pair
  regularlyVarying_Zt := h.regularlyVarying_Zt
  mixing_Zt := fun t ↦ by
    obtain ⟨αMix, γ, hmix, hγ_top, hγ_o, hα_lim⟩ := h.mixing_Zt t
    exact ⟨αMix, fun n ↦ γ (n + N), hmix,
      tendstoCoordAtTop_iff.mpr fun l ↦
        (tendstoCoordAtTop_iff.mp hγ_top l).comp (tendsto_add_atTop_nat N),
      isLittleOCoord_iff.mpr fun l ↦
        (isLittleOCoord_iff.mp hγ_o l).comp (tendsto_add_atTop_nat N),
      hα_lim.comp (tendsto_add_atTop_nat N)⟩
  antiClustering_Zt := fun t ↦ by
    obtain ⟨a_t, ha_t, hanti⟩ := h.antiClustering_Zt t
    refine ⟨fun n ↦ a_t (n + N), ha_t.comp (tendsto_add_atTop_nat N), ?_⟩
    rw [satisfiesAntiClustering_iff_forall_eps] at hanti ⊢
    intro s hs ε hε
    obtain ⟨M, hM⟩ := hanti s hs ε hε
    refine ⟨M, fun m hm ↦ ?_⟩
    obtain ⟨N₀, hN₀⟩ := hM m hm
    exact ⟨N₀, fun n hn ↦ hN₀ (n + N) (hn.trans (Nat.le_add_right n N))⟩
  pos_Cplus := h.pos_Cplus
  pos_Cminus := h.pos_Cminus
  tendsto_rightTail_ratio := h.tendsto_rightTail_ratio
  tendsto_leftTail_ratio_of_lt_one := h.tendsto_leftTail_ratio_of_lt_one
  tendsto_leftTail_ratio_of_eq_one := h.tendsto_leftTail_ratio_of_eq_one
  tendsto_Cplus := h.tendsto_Cplus
  tendsto_Cminus := h.tendsto_Cminus
  liminf_joint_rightTail := h.liminf_joint_rightTail
  liminf_joint_leftTail := h.liminf_joint_leftTail
  stationary_Y := h.stationary_Y
  indep_Y := h.indep_Y
  exists_moment_Y := h.exists_moment_Y

/-- Transfer `SatisfiesSVFieldAssumptions` from `D` to `D'` whenever `|D n| → ∞` and
`|D' n| / |D n| → ρ > 0`, by scaling `a_t n ↦ a_t n * ρ ^ (1 / α)` via regular variation of
`Zt t 0`. -/
theorem SatisfiesSVFieldAssumptions.of_card_ratio {P : Measure Ω} [IsProbabilityMeasure P]
    {D D' : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ} {lo : LinearOrder (Fin d → ℤ)}
    {Y Z : (Fin d → ℤ) → Ω → ℝ} {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ}
    {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)} {Cplus Cminus : ℕ → ℝ}
    (h : SatisfiesSVFieldAssumptions P D t_seq lo Y Z Zt α p Θt Cplus Cminus)
    (hD_top : Tendsto (fun n ↦ ((D n).card : ℝ)) atTop atTop) {ρ : ℝ} (hρ : 0 < ρ)
    (hratio : Tendsto (fun n ↦ ((D' n).card : ℝ) / ((D n).card : ℝ)) atTop (𝓝 ρ)) :
    SatisfiesSVFieldAssumptions P D' t_seq lo Y Z Zt α p Θt Cplus Cminus where
  stationary_Z := h.stationary_Z
  tailBalance_Z := h.tailBalance_Z
  stationary_Zt := h.stationary_Zt
  identDistrib_pair := h.identDistrib_pair
  regularlyVarying_Zt := h.regularlyVarying_Zt
  mixing_Zt := fun t ↦ by
    obtain ⟨αMix, γ, hmix, hγ_top, hγ_o, hα_lim⟩ := h.mixing_Zt t
    refine ⟨αMix, γ, hmix, hγ_top, hγ_o, ?_⟩
    have hmul : Tendsto (fun n ↦ (((D' n).card : ℝ) / ((D n).card : ℝ)) *
        (αMix (γ n) * ((D n).card : ℝ) / (coordProdNat (t_seq n) : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hratio.mul hα_lim
    refine hmul.congr' (hD_top.eventually_gt_atTop 0 |>.mono fun n hDn ↦ ?_)
    dsimp only; field_simp [hDn.ne']
  antiClustering_Zt := fun t ↦ by
    obtain ⟨a_t, ha_t, hanti⟩ := h.antiClustering_Zt t
    have hα := h.pos_alpha
    let r : ℝ := ρ ^ (1 / α)
    have hr : 0 < r := Real.rpow_pos_of_pos hρ _
    have hr_pow : r ^ (-α) = ρ⁻¹ := by
      dsimp [r]; rw [← Real.rpow_mul hρ.le, show 1 / α * -α = -1 by field_simp, Real.rpow_neg_one]
    have hrv_t := tendsto_mul_tail_of_isRegularlyVarying
      (fun _ _ hxy ↦ measureReal_mono (fun _ hlt ↦ hxy.trans_lt hlt) (measure_ne_top P _))
      (h.isRegularlyVarying_rightTail_Zt t) hD_top ha_t
    refine ⟨fun n ↦ a_t n * r, ?_, ?_⟩
    · have hmul : Tendsto (fun n ↦ (((D' n).card : ℝ) / ((D n).card : ℝ)) *
          (((D n).card : ℝ) * P.real {ω | a_t n * r < Zt t 0 ω})) atTop (𝓝 1) := by
        simpa only [hr_pow, mul_inv_cancel₀ hρ.ne'] using hratio.mul (hrv_t.2 r hr)
      refine hmul.congr' (hD_top.eventually_gt_atTop 0 |>.mono fun n hDn ↦ ?_)
      dsimp only; field_simp [hDn.ne']
    · rw [satisfiesAntiClustering_iff] at hanti ⊢
      intro s hs
      have hsc := hanti (s * r) (mul_pos hs hr)
      exact hsc.congr fun m ↦ congrArg (fun f ↦ limsup f atTop) (funext fun n ↦ by
        simp only [mul_assoc, mul_comm (a_t n) r])
  pos_Cplus := h.pos_Cplus
  pos_Cminus := h.pos_Cminus
  tendsto_rightTail_ratio := h.tendsto_rightTail_ratio
  tendsto_leftTail_ratio_of_lt_one := h.tendsto_leftTail_ratio_of_lt_one
  tendsto_leftTail_ratio_of_eq_one := h.tendsto_leftTail_ratio_of_eq_one
  tendsto_Cplus := h.tendsto_Cplus
  tendsto_Cminus := h.tendsto_Cminus
  liminf_joint_rightTail := h.liminf_joint_rightTail
  liminf_joint_leftTail := h.liminf_joint_leftTail
  stationary_Y := h.stationary_Y
  indep_Y := h.indep_Y
  exists_moment_Y := h.exists_moment_Y

end TransferHelpers

/-! ### 2. Jordan-Set Expectation, Void-Probability, and Adjacent-Exceedance Limits -/

section JordanLimits

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} [NeZero d] {P : Measure Ω}
  [IsProbabilityMeasure P] {C : Set (Fin d → ℝ)} {c k x_seq : ℕ → Fin d → ℝ}
  {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ}
  {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ}
  {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)} {Cplus Cminus a : ℕ → ℝ}

omit [NeZero d] in
private lemma volume_real_pos_of_jordan' {S : Set (Fin d → ℝ)}
    (hSb : Bornology.IsBounded S) (hSint : (interior S).Nonempty)
    (hSfr : volume (frontier S) = 0) : 0 < volume.real S := by
  have hcl : volume (closure S) ≤ volume (interior S) := calc
    volume (closure S) ≤ volume (interior S ∪ frontier S) := measure_mono fun x hx ↦ by
      by_cases hi : x ∈ interior S <;> [exact Or.inl hi; exact Or.inr ⟨hx, hi⟩]
    _ ≤ volume (interior S) + volume (frontier S) := measure_union_le _ _
    _ = volume (interior S) := by rw [hSfr, add_zero]
  have hint_eq : volume (interior S) = volume S :=
    le_antisymm (measure_mono interior_subset) ((measure_mono subset_closure).trans hcl)
  exact ENNReal.toReal_pos (hint_eq ▸ isOpen_interior.measure_pos volume hSint).ne'
    ((measure_mono subset_closure).trans_lt hSb.closure.measure_lt_top).ne

lemma exists_shift_boxApprox (hCb : Bornology.IsBounded C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ)) :
    ∃ N : ℕ, (∀ n l, 0 < c (n + N) l) ∧
      IsBoxApproxGeometry (fun n ↦ scaledLatticeFinset (c (n + N)) C)
        (fun n l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (fun n ↦ x_seq (n + N)) := by
  have hc_ev : ∀ᶠ n in atTop, ∀ l, 0 < c n l :=
    eventually_all.mpr fun l ↦ (tendstoCoordAtTop_iff.mp hc_top l).eventually_gt_atTop 0
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hc_ev.and hx_seq)
  obtain ⟨N₂, hN₂⟩ := exists_shift_isBoxApproxGeometry_scaledLatticeFinset hCb hCint hCfr
    (c := fun n ↦ c (n + N₁)) (k := fun n ↦ k (n + N₁))
    (fun l m₁ m₂ hm ↦ hc_mono l (Nat.add_le_add_right hm N₁))
    (tendstoCoordAtTop_iff.mpr fun l ↦
      (tendstoCoordAtTop_iff.mp hc_top l).comp (tendsto_add_atTop_nat N₁))
    (tendstoCoordAtTop_iff.mpr fun l ↦
      (tendstoCoordAtTop_iff.mp hk_top l).comp (tendsto_add_atTop_nat N₁))
    (isLittleOCoord_iff.mpr fun l ↦
      (isLittleOCoord_iff.mp hk_o l).comp (tendsto_add_atTop_nat N₁))
  refine ⟨N₂ + N₁, fun n l ↦ (hN₁ (n + (N₂ + N₁)) (by omega)).1 l, ?_⟩
  simpa only [Nat.add_assoc] using
    hN₂ (fun n ↦ x_seq (n + N₂ + N₁)) fun n l ↦ (hN₁ (n + N₂ + N₁) (by omega)).2 l

private lemma exists_pair_shift_boxApprox {S : Set (Fin d → ℝ)}
    (hCb : Bornology.IsBounded C) (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0)
    (hSb : Bornology.IsBounded S) (hSint : (interior S).Nonempty) (hSfr : volume (frontier S) = 0)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ)) :
    ∃ N : ℕ, (∀ n l, 0 < c (n + N) l) ∧
      IsBoxApproxGeometry (fun n ↦ scaledLatticeFinset (c (n + N)) C)
        (fun n l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (fun n ↦ x_seq (n + N)) ∧
      IsBoxApproxGeometry (fun n ↦ scaledLatticeFinset (c (n + N)) S)
        (fun n l ↦ Nat.floor (c (n + N) l / k (n + N) l)) (fun n ↦ x_seq (n + N)) := by
  obtain ⟨N₁, hc₁, hgeom₁⟩ :=
    exists_shift_boxApprox hCb hCint hCfr hc_mono hc_top hk_top hk_o hx_seq
  obtain ⟨N₂, hc₂, hgeom₂⟩ := exists_shift_boxApprox (c := fun n ↦ c (n + N₁))
    (k := fun n ↦ k (n + N₁)) (x_seq := fun n ↦ x_seq (n + N₁)) hSb hSint hSfr
    (fun l m₁ m₂ hm ↦ hc_mono l (Nat.add_le_add_right hm N₁))
    (tendstoCoordAtTop_iff.mpr fun l ↦
      (tendstoCoordAtTop_iff.mp hc_top l).comp (tendsto_add_atTop_nat N₁))
    (tendstoCoordAtTop_iff.mpr fun l ↦
      (tendstoCoordAtTop_iff.mp hk_top l).comp (tendsto_add_atTop_nat N₁))
    (isLittleOCoord_iff.mpr fun l ↦
      (isLittleOCoord_iff.mp hk_o l).comp (tendsto_add_atTop_nat N₁))
    (Eventually.of_forall fun n l ↦ (isBoxApproxGeometry_iff.mp hgeom₁).2.2.1 n l)
  refine ⟨N₂ + N₁, fun n l ↦ by simpa [Nat.add_assoc] using hc₂ n l,
    by simpa only [Nat.add_assoc] using hgeom₁.shift N₂,
    by simpa only [Nat.add_assoc] using hgeom₂⟩

omit [NeZero d] [IsProbabilityMeasure P] in
private lemma nullMeasurableSet_fieldMaxGt {R : (Fin d → ℤ) → Ω → ℝ}
    (hR : IsStationaryField P R) (y : (Fin d → ℤ) → ℝ) (A : Finset (Fin d → ℤ)) (r : ℝ) :
    NullMeasurableSet (fieldMaxGt (fun v ω ↦ y v * R v ω) A r) P :=
  (show fieldMaxGt (fun v ω ↦ y v * R v ω) A r = ⋃ v ∈ A, {ω | r < y v * R v ω} by
    ext; simp [fieldMaxGt_def]) ▸ Finset.nullMeasurableSet_biUnion A fun v _ ↦
      nullMeasurableSet_lt aemeasurable_const (aemeasurable_const.mul (hR.aemeasurable v))

/-- For any bounded Jordan-measurable subset `S ⊆ C` with nonempty interior, both the conditional
maximum probability on `c_n S ∩ ℤ^d` and the inner/outer box-exceedance sums converge a.s. in `y`
for all `x > 0` to the `vol(S)`-scaled Theorem 1 / Corollary 1 limits. -/
theorem tendsto_maxAndBoxSums_jordan (hCb : Bornology.IsBounded C) (hCint : (interior C).Nonempty)
    (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (hlo : IsTranslationInvariantLinearOrder lo)
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
    {S : Set (Fin d → ℝ)} (hSb : Bornology.IsBounded S) (hSint : (interior S).Nonempty)
    (hSfr : volume (frontier S) = 0) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω)
        (scaledLatticeFinset (c n) S) (a n * x))) atTop
        (𝓝 (Real.exp (-(volume.real S * x ^ (-α) * etaLimit P Y lo α Θt y)))) ∧
      Tendsto (fun n ↦ ∑ z ∈ innerBoxIndices (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n)
          (scaledLatticeFinset (c n) S),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω)
          (gridBox (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n) z) (a n * x))) atTop
        (𝓝 (volume.real S * x ^ (-α) * etaLimit P Y lo α Θt y)) ∧
      Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n)
          (scaledLatticeFinset (c n) S),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω)
          (gridBox (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n) z) (a n * x))) atTop
        (𝓝 (volume.real S * x ^ (-α) * etaLimit P Y lo α Θt y)) := by
  obtain ⟨N, hcN, hgeomC, hgeomS⟩ := exists_pair_shift_boxApprox hCb hCint hCfr hSb hSint hSfr
    hc_mono hc_top hk_top hk_o hx_seq
  have hSpos : 0 < volume.real S := volume_real_pos_of_jordan' hSb hSint hSfr
  have hα := h.pos_alpha
  let ρ : ℝ := volume.real S
  let r : ℝ := ρ ^ (1 / α)
  have hr : 0 < r := Real.rpow_pos_of_pos hSpos _
  have hr_neg : r ^ (-α) = ρ⁻¹ := by
    dsimp [r]; rw [← Real.rpow_mul hSpos.le, show 1 / α * -α = -1 by field_simp, Real.rpow_neg_one]
  have hr_pos : r ^ α = ρ := by
    dsimp [r]; rw [← Real.rpow_mul hSpos.le, show 1 / α * α = 1 by field_simp, Real.rpow_one]
  have hcard_ratio : Tendsto (fun n ↦ ((scaledLatticeFinset (c (n + N)) S).card : ℝ) /
      ((scaledLatticeFinset (c (n + N)) C).card : ℝ)) atTop (𝓝 ρ) := by
    have h1 := (tendsto_card_scaledLatticeFinset_div hSb hSfr hc_top).comp (tendsto_add_atTop_nat N)
    have h2 := (tendsto_card_scaledLatticeFinset_div hCb hCfr hc_top).comp (tendsto_add_atTop_nat N)
    rw [hCvol] at h2
    have hdiv := h1.div h2 one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr fun n ↦ ?_
    dsimp [Pi.div_apply]; rw [div_div_div_cancel_right₀ (coordProd_pos (hcN n)).ne']
  have hN := h.shift N
  have haN : Tendsto (fun n ↦ ((scaledLatticeFinset (c (n + N)) C).card : ℝ) *
      P.real {ω | a (n + N) < Z 0 ω}) atTop (𝓝 1) := ha.comp (tendsto_add_atTop_nat N)
  have hS := hN.of_card_ratio hgeomC.tendsto_card_atTop hSpos hcard_ratio
  have haS : Tendsto (fun n ↦ ((scaledLatticeFinset (c (n + N)) S).card : ℝ) *
      P.real {ω | a (n + N) * r < Z 0 ω}) atTop (𝓝 1) := by
    have hmul : Tendsto (fun n ↦ (((scaledLatticeFinset (c (n + N)) S).card : ℝ) /
        ((scaledLatticeFinset (c (n + N)) C).card : ℝ)) *
        (((scaledLatticeFinset (c (n + N)) C).card : ℝ) *
          P.real {ω | a (n + N) * r < Z 0 ω})) atTop (𝓝 1) := by
      have hnorm : Tendsto (fun n ↦ ((scaledLatticeFinset (c (n + N)) C).card : ℝ) *
          P.real {ω | a (n + N) * r < Z 0 ω}) atTop (𝓝 (r ^ (-α))) := by
        simpa only [mul_comm] using (hN.tendsto_normingSeq hgeomC haN).2 r hr
      have hmul_lim : ρ * r ^ (-α) = 1 := by rw [hr_neg, mul_inv_cancel₀ hSpos.ne']
      rw [← hmul_lim]; exact hcard_ratio.mul hnorm
    refine hmul.congr' (hgeomC.tendsto_card_atTop.eventually_gt_atTop 0 |>.mono fun n hDn ↦ ?_)
    dsimp only; field_simp [hDn.ne']
  filter_upwards [thm_maxTail hS hgeomS hlo haS, cor_maxTail2_scaled hS hgeomS hlo haS]
    with y hy_max hy_cor x hx
  have hx_div : 0 < x / r := div_pos hx hr
  have hmul_eq (n : ℕ) : a (n + N) * r * (x / r) = a (n + N) * x := by
    rw [mul_assoc, mul_div_cancel₀ x hr.ne']
  have hpow_eq : (x / r) ^ (-α) = ρ * x ^ (-α) := by
    rw [Real.div_rpow hx.le hr.le, div_eq_mul_inv, ← Real.rpow_neg hr.le, neg_neg, hr_pos, mul_comm]
  refine ⟨(tendsto_add_atTop_iff_nat N).mp ?_, (tendsto_add_atTop_iff_nat N).mp ?_,
    (tendsto_add_atTop_iff_nat N).mp ?_⟩
  · simpa only [hmul_eq, hpow_eq, neg_mul, mul_assoc] using hy_max.2.2.2.2 (x / r) hx_div
  · simpa only [hmul_eq, hpow_eq, mul_assoc] using (hy_cor (x / r) hx_div).1
  · simpa only [hmul_eq, hpow_eq, mul_assoc] using (hy_cor (x / r) hx_div).2.1

private lemma jordan_boxApprox_setup (hCb : Bornology.IsBounded C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (hlo : IsTranslationInvariantLinearOrder lo)
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
    {S : Set (Fin d → ℝ)} (hSC : S ⊆ C) (hSint : (interior S).Nonempty)
    (hSfr : volume (frontier S) = 0)
    (Q : ((Fin d → ℤ) → ℝ) → ℝ → Prop)
    (hQ : ∀ (y : (Fin d → ℤ) → ℝ) {x : ℝ}, 0 < x → Bornology.IsBounded S →
      ∀ (N : ℕ), (∀ m l, 0 < c (m + N) l) →
        IsBoxApproxGeometry (fun m ↦ scaledLatticeFinset (c (m + N)) S)
          (fun m l ↦ Nat.floor (c (m + N) l / k (m + N) l)) (fun m ↦ x_seq (m + N)) →
        Tendsto (fun n ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω)
          (scaledLatticeFinset (c n) S) (a n * x))) atTop
          (𝓝 (Real.exp (-(volume.real S * x ^ (-α) * etaLimit P Y lo α Θt y)))) →
        Tendsto (fun n ↦ ∑ z ∈ innerBoxIndices (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n)
          (scaledLatticeFinset (c n) S), P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω)
          (gridBox (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n) z) (a n * x))) atTop
          (𝓝 (volume.real S * x ^ (-α) * etaLimit P Y lo α Θt y)) →
        Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n)
          (scaledLatticeFinset (c n) S), P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω)
          (gridBox (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n) z) (a n * x))) atTop
          (𝓝 (volume.real S * x ^ (-α) * etaLimit P Y lo α Θt y)) →
        Q y x) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, Q y x := by
  have hSb : Bornology.IsBounded S := hCb.subset hSC
  obtain ⟨N, hcN, _, hgeomS⟩ := exists_pair_shift_boxApprox hCb hCint hCfr hSb hSint hSfr
    hc_mono hc_top hk_top hk_o hx_seq
  filter_upwards [tendsto_maxAndBoxSums_jordan hCb hCint hCfr hCvol hc_mono hc_top hk_top hk_o
    hx_seq hlo h ha hSb hSint hSfr] with y hy x hx
  exact hQ y hx hSb N hcN hgeomS (hy x hx).1 (hy x hx).2.1 (hy x hx).2.2

/-- Section 6 Jordan-set mean convergence in `ℝ≥0∞` for `boxClusterMeasure`:
`𝔼[N_n(S; y)] → vol(S) · x^(-α) · η(y)` for `fieldLaw P Y`-a.e. `y` and all `x > 0`. -/
theorem tendsto_lintegral_boxClusterMeasure_jordan (hCb : Bornology.IsBounded C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (hlo : IsTranslationInvariantLinearOrder lo)
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
    {S : Set (Fin d → ℝ)} (hSC : S ⊆ C) (hSint : (interior S).Nonempty)
    (hSfr : volume (frontier S) = 0) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ ∫⁻ ω, (boxClusterMeasure (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n)
        (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ y v * Z v ω) (a n * x))
        (c n) : Measure (Fin d → ℝ)) S ∂P) atTop
        (𝓝 (ENNReal.ofReal (volume.real S * x ^ (-α) * etaLimit P Y lo α Θt y))) := by
  refine jordan_boxApprox_setup hCb hCint hCfr hCvol hc_mono hc_top hk_top hk_o hx_seq hlo h ha hSC
    hSint hSfr _ fun y x _ hSb N hcN hgeomS _ hinner houter ↦ ?_
  let t (n : ℕ) (l : Fin d) := Nat.floor (c n l / k n l)
  let D (n : ℕ) := scaledLatticeFinset (c n) C
  let DS (n : ℕ) := scaledLatticeFinset (c n) S
  have hlow_lim : Tendsto (fun n ↦ ∑ z ∈ innerBoxIndices (t n) (x_seq n) (DS n),
      P (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t n) (x_seq n) z) (a n * x))) atTop
      (𝓝 (ENNReal.ofReal (volume.real S * x ^ (-α) * etaLimit P Y lo α Θt y))) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hinner).congr fun n ↦ by
      dsimp only [Function.comp_apply, t, DS]
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
      exact Finset.sum_congr rfl fun _ _ ↦ ofReal_measureReal
  have hhi_lim : Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t n) (x_seq n) (DS n),
      P (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t n) (x_seq n) z) (a n * x))) atTop
      (𝓝 (ENNReal.ofReal (volume.real S * x ^ (-α) * etaLimit P Y lo α Θt y))) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp houter).congr fun n ↦ by
      dsimp only [Function.comp_apply, t, DS]
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
      exact Finset.sum_congr rfl fun _ _ ↦ ofReal_measureReal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhi_lim
    (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have ht_pos : ∀ l, 0 < t (m + N) l := (isBoxApproxGeometry_iff.mp hgeomS).2.1 m
    have hc_ne : ∀ l, c (m + N) l ≠ 0 := fun l ↦ (hcN m l).ne'
    have hDS_sub : DS (m + N) ⊆ D (m + N) := fun v hv ↦
      (mem_scaledLatticeFinset_iff hCb).mpr (coordScale_mono hSC
        ((mem_scaledLatticeFinset_iff hSb).mp hv))
    have hsum_eq : ∑ z ∈ innerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
        P (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
          (a (m + N) * x)) =
        ∫⁻ ω, ∑ z ∈ innerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
          (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
            (a (m + N) * x)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P := by
      symm
      rw [lintegral_finsetSum' _ fun z _ ↦
        aemeasurable_const.indicator₀ (nullMeasurableSet_fieldMaxGt h.stationary_Z y _ _)]
      exact Finset.sum_congr rfl fun z _ ↦
        lintegral_indicator_one₀ (nullMeasurableSet_fieldMaxGt h.stationary_Z y _ _)
    rw [hsum_eq]; refine lintegral_mono fun ω ↦ ?_
    refine le_trans ?_ (boxClusterMeasure_sandwich_ennreal ht_pos (x_seq (m + N))
      (exceedanceSet (D (m + N)) (fun v ↦ y v * Z v ω) (a (m + N) * x)) hc_ne hSb).1
    classical
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have hz_sub : gridBox (t (m + N)) (x_seq (m + N)) z ⊆ D (m + N) :=
      ((mem_innerBoxIndices_iff ht_pos).mp hz).trans hDS_sub
    by_cases hgt : ω ∈ fieldMaxGt (fun v ω ↦ y v * Z v ω)
        (gridBox (t (m + N)) (x_seq (m + N)) z) (a (m + N) * x)
    · rcases mem_fieldMaxGt_iff.mp hgt with ⟨v, hvJ, hlt⟩
      have hne : (gridBox (t (m + N)) (x_seq (m + N)) z ∩
          exceedanceSet (D (m + N)) (fun v ↦ y v * Z v ω) (a (m + N) * x)).Nonempty :=
        ⟨v, Finset.mem_inter.mpr ⟨hvJ, mem_exceedanceSet_iff.mpr ⟨hz_sub hvJ, hlt⟩⟩⟩
      simp [Set.indicator_of_mem hgt, hne]
    · simp [Set.indicator_of_notMem hgt]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have ht_pos : ∀ l, 0 < t (m + N) l := (isBoxApproxGeometry_iff.mp hgeomS).2.1 m
    have hc_ne : ∀ l, c (m + N) l ≠ 0 := fun l ↦ (hcN m l).ne'
    have hsum_eq : ∑ z ∈ outerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
        P (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
          (a (m + N) * x)) =
        ∫⁻ ω, ∑ z ∈ outerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
          (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
            (a (m + N) * x)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P := by
      symm
      rw [lintegral_finsetSum' _ fun z _ ↦
        aemeasurable_const.indicator₀ (nullMeasurableSet_fieldMaxGt h.stationary_Z y _ _)]
      exact Finset.sum_congr rfl fun z _ ↦
        lintegral_indicator_one₀ (nullMeasurableSet_fieldMaxGt h.stationary_Z y _ _)
    rw [hsum_eq]; refine lintegral_mono fun ω ↦ ?_
    refine le_trans (boxClusterMeasure_sandwich_ennreal ht_pos (x_seq (m + N))
      (exceedanceSet (D (m + N)) (fun v ↦ y v * Z v ω) (a (m + N) * x)) hc_ne hSb).2 ?_
    classical
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    by_cases hne : (gridBox (t (m + N)) (x_seq (m + N)) z ∩
        exceedanceSet (D (m + N)) (fun v ↦ y v * Z v ω) (a (m + N) * x)).Nonempty
    · have ⟨v, hv⟩ := hne
      have hgt : ω ∈ fieldMaxGt (fun v ω ↦ y v * Z v ω)
          (gridBox (t (m + N)) (x_seq (m + N)) z) (a (m + N) * x) :=
        mem_fieldMaxGt_iff.mpr ⟨v, (Finset.mem_inter.mp hv).1,
          (mem_exceedanceSet_iff.mp (Finset.mem_inter.mp hv).2).2⟩
      simp [Set.indicator_of_mem hgt, hne]
    · simp [hne]

/-- Section 6 Jordan-set expectation convergence in `ℝ` for the literal set count
`boxClusterSetCount`: `𝔼[N_n(S; y)] → vol(S) · x^(-α) · η(y)` for `fieldLaw P Y`-a.e. `y` and all
`x > 0`. -/
theorem tendsto_integral_boxClusterSetCount_jordan (hCb : Bornology.IsBounded C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (hlo : IsTranslationInvariantLinearOrder lo)
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
    {S : Set (Fin d → ℝ)} (hSC : S ⊆ C) (hSint : (interior S).Nonempty)
    (hSfr : volume (frontier S) = 0) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ ∫ ω, (boxClusterSetCount (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n)
        (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ y v * Z v ω) (a n * x))
        (c n) S : ℝ) ∂P) atTop (𝓝 (volume.real S * x ^ (-α) * etaLimit P Y lo α Θt y)) := by
  refine jordan_boxApprox_setup hCb hCint hCfr hCvol hc_mono hc_top hk_top hk_o hx_seq hlo h ha hSC
    hSint hSfr _ fun y x _ hSb N _ hgeomS _ hinner houter ↦ ?_
  let t (n : ℕ) (l : Fin d) := Nat.floor (c n l / k n l)
  let D (n : ℕ) := scaledLatticeFinset (c n) C
  let DS (n : ℕ) := scaledLatticeFinset (c n) S
  have hint_ind (n : ℕ) (z : Fin d → ℤ) : Integrable (fun ω ↦ (fieldMaxGt (fun v ω ↦ y v * Z v ω)
      (gridBox (t n) (x_seq n) z) (a n * x)).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    Integrable.of_bound
      ((aemeasurable_const (b := (1 : ℝ))).indicator₀
        (nullMeasurableSet_fieldMaxGt h.stationary_Z y _ _)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ fieldMaxGt (fun v ω ↦ y v * Z v ω)
          (gridBox (t n) (x_seq n) z) (a n * x) <;> simp [hω])
  have hint_ind_eq (n : ℕ) (z : Fin d → ℤ) :
      ∫ ω, (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t n) (x_seq n) z)
        (a n * x)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t n) (x_seq n) z) (a n * x)) := by
    obtain ⟨B, hBm, hBae⟩ := nullMeasurableSet_fieldMaxGt h.stationary_Z y
      (gridBox (t n) (x_seq n) z) (a n * x)
    have hae : (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t n) (x_seq n) z)
        (a n * x)).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] B.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hBae] with ω hω
      have hiff : ω ∈ fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t n) (x_seq n) z)
          (a n * x) ↔ ω ∈ B := hω
      by_cases h1 : ω ∈ B
      · rw [Set.indicator_of_mem (hiff.mpr h1), Set.indicator_of_mem h1]
      · rw [Set.indicator_of_notMem (mt hiff.mp h1), Set.indicator_of_notMem h1]
    rw [integral_congr_ae hae, integral_indicator_const _ hBm,
      smul_eq_mul, mul_one, Measure.real, Measure.real, measure_congr hBae]
  have hint_cnt (n : ℕ) : Integrable (fun ω ↦ (boxClusterSetCount (t n) (x_seq n)
      (exceedanceSet (D n) (fun v ↦ y v * Z v ω) (a n * x)) (c n) S : ℝ)) P := by
    let g : ((Fin d → ℤ) → ℝ) → ℝ := fun z ↦ (boxClusterSetCount (t n) (x_seq n)
      (exceedanceSet (D n) (fun v ↦ y v * z v) (a n * x)) (c n) S : ℝ)
    have hg_meas : Measurable g := measurable_comp_exceedanceSet
      (fun v _ ↦ measurable_const.mul (measurable_pi_apply v)) (a n * x)
      fun Φ ↦ (boxClusterSetCount (t n) (x_seq n) Φ (c n) S : ℝ)
    have haesm : AEStronglyMeasurable (fun ω ↦ (boxClusterSetCount (t n) (x_seq n)
        (exceedanceSet (D n) (fun v ↦ y v * Z v ω) (a n * x)) (c n) S : ℝ)) P :=
      (hg_meas.comp_aemeasurable h.stationary_Z.aemeasurable_fieldMap).aestronglyMeasurable.congr
        (ae_of_all _ fun ω ↦ by simp only [g, Function.comp_apply, fieldMap_apply])
    refine Integrable.of_bound haesm
      ((outerBoxIndices (t n) (x_seq n) (D n)).card : ℝ) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (show boxClusterSetCount (t n) (x_seq n)
        (exceedanceSet (D n) (fun v ↦ y v * Z v ω) (a n * x)) (c n) S ≤
        (outerBoxIndices (t n) (x_seq n) (D n)).card from by
      classical
      rw [boxClusterSetCount_def]
      exact (Finset.card_filter_le _ _).trans (Finset.card_le_card fun z hz ↦
        let ⟨v, hv⟩ := mem_outerBoxIndices_iff.mp hz
        mem_outerBoxIndices_iff.mpr ⟨v, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hv).1, exceedanceSet_subset _ _ _ (Finset.mem_inter.mp hv).2⟩⟩))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinner houter
    (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have ht_pos : ∀ l, 0 < t (m + N) l := (isBoxApproxGeometry_iff.mp hgeomS).2.1 m
    have hDS_sub : DS (m + N) ⊆ D (m + N) := fun v hv ↦
      (mem_scaledLatticeFinset_iff hCb).mpr (coordScale_mono hSC
        ((mem_scaledLatticeFinset_iff hSb).mp hv))
    have hsum_eq : ∑ z ∈ innerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
          (a (m + N) * x)) =
        ∫ ω, ∑ z ∈ innerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
          (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
            (a (m + N) * x)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [integral_finsetSum _ fun z _ ↦ hint_ind (m + N) z]
      exact Finset.sum_congr rfl fun z _ ↦ (hint_ind_eq (m + N) z).symm
    rw [hsum_eq]
    refine integral_mono (integrable_finsetSum _ fun z _ ↦ hint_ind (m + N) z) (hint_cnt (m + N))
      fun ω ↦ ?_
    refine le_trans ?_ (Nat.cast_le.mpr (boxClusterSetCount_sandwich ht_pos (x_seq (m + N))
      (exceedanceSet (D (m + N)) (fun v ↦ y v * Z v ω) (a (m + N) * x)) (c (m + N)) hSb).1)
    classical
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have hz_sub : gridBox (t (m + N)) (x_seq (m + N)) z ⊆ D (m + N) :=
      ((mem_innerBoxIndices_iff ht_pos).mp hz).trans hDS_sub
    by_cases hgt : ω ∈ fieldMaxGt (fun v ω ↦ y v * Z v ω)
        (gridBox (t (m + N)) (x_seq (m + N)) z) (a (m + N) * x)
    · rcases mem_fieldMaxGt_iff.mp hgt with ⟨v, hvJ, hlt⟩
      have hne : (gridBox (t (m + N)) (x_seq (m + N)) z ∩
          exceedanceSet (D (m + N)) (fun v ↦ y v * Z v ω) (a (m + N) * x)).Nonempty :=
        ⟨v, Finset.mem_inter.mpr ⟨hvJ, mem_exceedanceSet_iff.mpr ⟨hz_sub hvJ, hlt⟩⟩⟩
      simp [Set.indicator_of_mem hgt, hne]
    · simp only [Set.indicator_of_notMem hgt]; split_ifs <;> norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have ht_pos : ∀ l, 0 < t (m + N) l := (isBoxApproxGeometry_iff.mp hgeomS).2.1 m
    have hsum_eq : ∑ z ∈ outerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
          (a (m + N) * x)) =
        ∫ ω, ∑ z ∈ outerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
          (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
            (a (m + N) * x)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
      rw [integral_finsetSum _ fun z _ ↦ hint_ind (m + N) z]
      exact Finset.sum_congr rfl fun z _ ↦ (hint_ind_eq (m + N) z).symm
    rw [hsum_eq]
    refine integral_mono (hint_cnt (m + N)) (integrable_finsetSum _ fun z _ ↦ hint_ind (m + N) z)
      fun ω ↦ ?_
    refine le_trans (Nat.cast_le.mpr (boxClusterSetCount_sandwich ht_pos (x_seq (m + N))
      (exceedanceSet (D (m + N)) (fun v ↦ y v * Z v ω) (a (m + N) * x)) (c (m + N)) hSb).2) ?_
    classical
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    by_cases hne : (gridBox (t (m + N)) (x_seq (m + N)) z ∩
        exceedanceSet (D (m + N)) (fun v ↦ y v * Z v ω) (a (m + N) * x)).Nonempty
    · have ⟨v, hv⟩ := hne
      have hgt : ω ∈ fieldMaxGt (fun v ω ↦ y v * Z v ω)
          (gridBox (t (m + N)) (x_seq (m + N)) z) (a (m + N) * x) :=
        mem_fieldMaxGt_iff.mpr ⟨v, (Finset.mem_inter.mp hv).1,
          (mem_exceedanceSet_iff.mp (Finset.mem_inter.mp hv).2).2⟩
      simp [Set.indicator_of_mem hgt, hne]
    · simp only [hne, ↓reduceIte, Nat.cast_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

/-- Section 6 Jordan-set void-probability convergence for `boxClusterMeasure`:
`P(N_n(S; y) = 0) → exp(-(vol(S) · x^(-α) · η(y)))` for `fieldLaw P Y`-a.e. `y` and all `x > 0`. -/
theorem tendsto_void_boxClusterMeasure_jordan (hCb : Bornology.IsBounded C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0) (hCvol : volume.real C = 1)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (hlo : IsTranslationInvariantLinearOrder lo)
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
    {S : Set (Fin d → ℝ)} (hSC : S ⊆ C) (hSint : (interior S).Nonempty)
    (hSfr : volume (frontier S) = 0) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ P.real {ω | (boxClusterMeasure (fun l ↦ Nat.floor (c n l / k n l))
        (x_seq n) (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ y v * Z v ω) (a n * x))
        (c n) : Measure (Fin d → ℝ)) S = 0}) atTop
        (𝓝 (Real.exp (-(volume.real S * x ^ (-α) * etaLimit P Y lo α Θt y)))) := by
  refine jordan_boxApprox_setup hCb hCint hCfr hCvol hc_mono hc_top hk_top hk_o hx_seq hlo h ha hSC
    hSint hSfr _ fun y x _ hSb N hcN hgeomS hmax hinner houter ↦ ?_
  let t (n : ℕ) (l : Fin d) := Nat.floor (c n l / k n l)
  let D (n : ℕ) := scaledLatticeFinset (c n) C
  let DS (n : ℕ) := scaledLatticeFinset (c n) S
  have hdiff0 : Tendsto (fun n ↦
      (∑ z ∈ outerBoxIndices (t n) (x_seq n) (DS n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t n) (x_seq n) z) (a n * x))) -
      (∑ z ∈ innerBoxIndices (t n) (x_seq n) (DS n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t n) (x_seq n) z) (a n * x))))
      atTop (𝓝 0) := by
    simpa only [sub_self] using houter.sub hinner
  have hsub_ev : ∀ᶠ n in atTop,
      |P.real {ω | (boxClusterMeasure (t n) (x_seq n)
          (exceedanceSet (D n) (fun v ↦ y v * Z v ω) (a n * x)) (c n) : Measure (Fin d → ℝ)) S = 0}
        - P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (DS n) (a n * x))| ≤
      (∑ z ∈ outerBoxIndices (t n) (x_seq n) (DS n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t n) (x_seq n) z) (a n * x))) -
      (∑ z ∈ innerBoxIndices (t n) (x_seq n) (DS n),
        P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t n) (x_seq n) z) (a n * x))) := by
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have ht_pos : ∀ l, 0 < t (m + N) l := (isBoxApproxGeometry_iff.mp hgeomS).2.1 m
    have hc_ne : ∀ l, c (m + N) l ≠ 0 := fun l ↦ (hcN m l).ne'
    have hDS_sub : DS (m + N) ⊆ D (m + N) := fun v hv ↦
      (mem_scaledLatticeFinset_iff hCb).mpr (coordScale_mono hSC
        ((mem_scaledLatticeFinset_iff hSb).mp hv))
    let Ain := innerApprox (t (m + N)) (x_seq (m + N)) (DS (m + N))
    let Aout := outerApprox (t (m + N)) (x_seq (m + N)) (DS (m + N))
    have hlo_void : P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) Aout (a (m + N) * x)) ≤
        P.real {ω | (boxClusterMeasure (t (m + N)) (x_seq (m + N))
          (exceedanceSet (D (m + N)) (fun v ↦ y v * Z v ω) (a (m + N) * x))
          (c (m + N)) : Measure (Fin d → ℝ)) S = 0} :=
      measureReal_mono (fun ω hω ↦ boxClusterMeasure_eq_zero_of_forall_outerBox_empty ht_pos _ _
        hc_ne hSb fun z hz ↦ Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
          not_lt.mpr (mem_fieldMaxLe_iff.mp hω v (mem_outerApprox_iff.mpr
            ⟨z, hz, (Finset.mem_inter.mp hv).1⟩))
          (mem_exceedanceSet_iff.mp (Finset.mem_inter.mp hv).2).2) (measure_ne_top P _)
    have hhi_void : P.real {ω | (boxClusterMeasure (t (m + N)) (x_seq (m + N))
          (exceedanceSet (D (m + N)) (fun v ↦ y v * Z v ω) (a (m + N) * x))
          (c (m + N)) : Measure (Fin d → ℝ)) S = 0} ≤
        P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) Ain (a (m + N) * x)) :=
      measureReal_mono (fun ω hω ↦ mem_fieldMaxLe_iff.mpr fun v hv ↦ by
        rcases mem_innerApprox_iff.mp hv with ⟨z, hz, hvJ⟩
        have hempty := forall_innerBox_empty_of_boxClusterMeasure_eq_zero ht_pos _ _ hc_ne hSb hω z
          hz
        by_contra hlt; push Not at hlt
        have hvD : v ∈ D (m + N) := hDS_sub ((mem_innerBoxIndices_iff ht_pos).mp hz hvJ)
        exact Finset.notMem_empty v (hempty ▸ Finset.mem_inter.mpr
          ⟨hvJ, mem_exceedanceSet_iff.mpr ⟨hvD, hlt⟩⟩)) (measure_ne_top P _)
    have hlo_DS : P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) Aout (a (m + N) * x)) ≤
        P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (DS (m + N)) (a (m + N) * x)) :=
      measureReal_mono (fieldMaxLe_anti (subset_outerApprox ht_pos _ _) _) (measure_ne_top P _)
    have hhi_DS : P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (DS (m + N)) (a (m + N) * x)) ≤
        P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) Ain (a (m + N) * x)) :=
      measureReal_mono (fieldMaxLe_anti (innerApprox_subset _ _ _) _) (measure_ne_top P _)
    have hgap : P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) Ain (a (m + N) * x)) -
        P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) Aout (a (m + N) * x)) ≤
        (∑ z ∈ outerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
          P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
            (a (m + N) * x))) -
        (∑ z ∈ innerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
          P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
            (a (m + N) * x))) := by
      have hcov : fieldMaxLe (fun v ω ↦ y v * Z v ω) Ain (a (m + N) * x) ⊆
          fieldMaxLe (fun v ω ↦ y v * Z v ω) Aout (a (m + N) * x) ∪
          ⋃ z ∈ outerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)) \
              innerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
            fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
              (a (m + N) * x) := by
        intro ω hω; by_cases hA : ω ∈ fieldMaxLe (fun v ω ↦ y v * Z v ω) Aout (a (m + N) * x)
        · exact Or.inl hA
        · right; simp only [mem_fieldMaxLe_iff, not_forall, not_le] at hA
          rcases hA with ⟨v, hv_out, hlt⟩
          have hv_not_in : v ∉ Ain := fun hv_in ↦ not_lt.mpr (mem_fieldMaxLe_iff.mp hω v hv_in) hlt
          have hv_sd : v ∈ Aout \ Ain := Finset.mem_sdiff.mpr ⟨hv_out, hv_not_in⟩
          rw [outerApprox_sdiff_innerApprox, Finset.mem_biUnion] at hv_sd
          rcases hv_sd with ⟨z, hz, hvJ⟩
          exact Set.mem_iUnion₂.mpr ⟨z, hz, mem_fieldMaxGt_iff.mpr ⟨v, hvJ, hlt⟩⟩
      have hbi : P.real (⋃ z ∈ outerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)) \
              innerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
            fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
              (a (m + N) * x)) ≤
          ∑ z ∈ outerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)) \
              innerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
            P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
              (a (m + N) * x)) := by
        refine (ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top P _).ne
          (measure_biUnion_finset_le _ _)).trans_eq
          (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _)
      have hsdiff_sum : ∑ z ∈ outerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)) \
              innerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
            P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
              (a (m + N) * x)) =
          (∑ z ∈ outerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
            P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
              (a (m + N) * x))) -
          (∑ z ∈ innerBoxIndices (t (m + N)) (x_seq (m + N)) (DS (m + N)),
            P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox (t (m + N)) (x_seq (m + N)) z)
              (a (m + N) * x))) := by
        rw [Finset.sum_sdiff_eq_sub (innerBoxIndices_subset_outerBoxIndices _ _ _)]
      have hmon := (measureReal_mono hcov (measure_ne_top P _)).trans (measureReal_union_le _ _)
      linarith
    rw [abs_le]; constructor <;> linarith
  have hdiff_lim : Tendsto (fun n ↦
      P.real {ω | (boxClusterMeasure (t n) (x_seq n)
          (exceedanceSet (D n) (fun v ↦ y v * Z v ω) (a n * x)) (c n) : Measure (Fin d → ℝ)) S = 0}
        - P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (DS n) (a n * x))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff0
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hsub_ev.mono fun _ hn ↦ by simpa only [Real.norm_eq_abs] using hn)
  have hsum := hdiff_lim.add hmax
  rw [zero_add] at hsum
  exact hsum.congr fun n ↦ by dsimp only [t, D, DS]; ring

/-- Asymptotic absence of adjacent-box exceedances: for `fieldLaw P Y`-a.e. `y` and all `x > 0`,
`P(¬ NoAdjacentBoxExceedance t_n x_n Φ_n(y)) → 0`. -/
theorem tendsto_prob_not_noAdjacentBoxExceedance (hCb : Bornology.IsBounded C)
    (hCint : (interior C).Nonempty) (hCfr : volume (frontier C) = 0)
    (hc_mono : ∀ l, Monotone (fun n ↦ c n l)) (hc_top : TendstoCoordAtTop c)
    (hk_top : TendstoCoordAtTop k) (hk_o : IsLittleOCoord k c)
    (hx_seq : ∀ᶠ n in atTop, ∀ l, 0 < x_seq n l ∧ x_seq n l ≤ (Nat.floor (c n l / k n l) : ℝ))
    (h : SatisfiesSVFieldAssumptions P (fun n ↦ scaledLatticeFinset (c n) C)
      (fun n l ↦ Nat.floor (c n l / k n l)) lo Y Z Zt α p Θt Cplus Cminus)
    (ha : Tendsto (fun n ↦ ((scaledLatticeFinset (c n) C).card : ℝ) *
      P.real {ω | a n < Z 0 ω}) atTop (𝓝 1)) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      Tendsto (fun n ↦ P.real {ω | ¬ NoAdjacentBoxExceedance
        (fun l ↦ Nat.floor (c n l / k n l)) (x_seq n)
        (exceedanceSet (scaledLatticeFinset (c n) C) (fun v ↦ y v * Z v ω) (a n * x))})
        atTop (𝓝 0) := by
  obtain ⟨N, _, hgeomC⟩ := exists_shift_boxApprox hCb hCint hCfr hc_mono hc_top hk_top hk_o hx_seq
  have hnb := lem_neighborExceedance_tendsto_zero_Z (h.shift N) hgeomC
    (ha.comp (tendsto_add_atTop_nat N))
  refine hnb.mono fun y hy x hx ↦ (tendsto_add_atTop_iff_nat N).mp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hy x hx)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  let t := fun l ↦ Nat.floor (c (n + N) l / k (n + N) l)
  let D := scaledLatticeFinset (c (n + N)) C
  have hsub : {ω | ¬ NoAdjacentBoxExceedance t (x_seq (n + N))
      (exceedanceSet D (fun v ↦ y v * Z v ω) (a (n + N) * x))} ⊆
      ⋃ z ∈ outerBoxIndices t (x_seq (n + N)) D,
        (fieldMaxGt (fun v ω ↦ y v * Z v ω) (gridBox t (x_seq (n + N)) z) (a (n + N) * x) ∩
         fieldMaxGt (fun v ω ↦ y v * Z v ω) (neighborBoxUnion t (x_seq (n + N)) z)
           (a (n + N) * x)) := by
    intro ω hω; rw [Set.mem_ofPred_eq, noAdjacentBoxExceedance_iff] at hω; push Not at hω
    rcases hω with ⟨z, hzΦ, ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
    have hv₁J := (Finset.mem_inter.mp hv₁).1
    have hv₁Φ := mem_exceedanceSet_iff.mp (Finset.mem_inter.mp hv₁).2
    have hv₂N := (Finset.mem_inter.mp hv₂).1
    have hv₂Φ := mem_exceedanceSet_iff.mp (Finset.mem_inter.mp hv₂).2
    exact Set.mem_iUnion₂.mpr ⟨z, mem_outerBoxIndices_iff.mpr ⟨v₁, Finset.mem_inter.mpr
      ⟨hv₁J, hv₁Φ.1⟩⟩, mem_fieldMaxGt_iff.mpr ⟨v₁, hv₁J, hv₁Φ.2⟩,
      mem_fieldMaxGt_iff.mpr ⟨v₂, hv₂N, hv₂Φ.2⟩⟩
  exact (measureReal_mono hsub (measure_ne_top P _)).trans <|
    (ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top P _).ne
      (measure_biUnion_finset_le _ _)).trans_eq (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _)

end JordanLimits


end Papers.arxiv_2301_10113
