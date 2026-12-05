module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Chmara, "Generalized version of
   the Lions-type lemma", arXiv:2301.04389, https://arxiv.org/abs/2301.04389. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04389.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Level-Set Estimates and Euclidean Ball Coverings

Level-set integral estimates for small (`A_k`), intermediate (`B_k`), and large (`C_k`) norms,
local uniform vanishing of intermediate level-set measure, finite ball coverings of closed balls,
and bounded-overlap lattice ball coverings of `ℝ^N`.

## Main declarations

- `integral_smallLevelSet_le`: uniform `\varepsilon / 3` bound on `A_k` from `(\Psi_1)`.
- `integral_largeLevelSet_le`: uniform `\varepsilon / 3` bound on `C_k` from `(\Psi_2)`.
- `measureReal_subset_midLevelSet_le`, `integral_midLevelSet_le`: annulus bounds on `B_k`.
- `tendsto_sup_ball_measureReal_midLevelSet`: uniform local vanishing of `|B_k \cap B_r(y)|`.
- `exists_finite_ball_cover_closedBall`: finite subcover of `closedBall 0 R` by `r`-balls.
- `gridCenter`, `integral_le_tsum_ball_gridCenter`, `tsum_ball_gridCenter_le`: countable
  covering of `ℝ^N` by `r`-balls with bounded overlap multiplicity `(2 * N + 4) ^ N`, and
  global-to-local integral bounds.

## Source correspondence

- `GenVerLioLe.tex`, proof of Theorem `thm:lions` (lines 265–335).
-/

public section

namespace Papers.arxiv_2301_04389

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

section LevelBounds

variable {N n : ℕ}

/-- Small-level estimate (`GenVerLioLe.tex`, equations `eq:psiphieps` and line 288):
under `(\Psi_1)`, `\Psi(0) = 0`, and uniform bound `\int \Phi_1(u_k) \le M_1`, for every
`\varepsilon > 0` there exists `\delta > 0` with `\int_{A_k} \Psi(u_k) \le \varepsilon / 3` for all
`k`. -/
theorem integral_smallLevelSet_le
    {Φ₁ Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {M₁ : ℝ}
    (hu : ∀ k, Measurable (u k))
    (hsub0 : IsSubcriticalAtZero Φ₁ Ψ) (hΦ₁_zero : IsVanishingOnlyAtZero Φ₁)
    (hΨ0 : Ψ 0 = 0) (hΨ_nonneg : ∀ v, 0 ≤ Ψ v) (hM₁ : 0 ≤ M₁)
    (hΦ₁_int : ∀ k, Integrable (fun x ↦ Φ₁ (u k x)))
    (hΨ_int : ∀ k, Integrable (fun x ↦ Ψ (u k x)))
    (hΦ₁_bound : ∀ k, ∫ x, Φ₁ (u k x) ≤ M₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ k : ℕ, ∫ x in smallLevelSet (u k) δ, Ψ (u k x) ≤ ε / 3 := by
  let η : ℝ := ε / (3 * (M₁ + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  rw [isSubcriticalAtZero_def, Metric.tendsto_nhdsWithin_nhds] at hsub0
  obtain ⟨δ₀, hδ₀, hlim⟩ := hsub0 η hη
  refine ⟨δ₀ / 2, half_pos hδ₀, fun k ↦ ?_⟩
  have hpt : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ δ₀ / 2 → Ψ v ≤ η * Φ₁ v := by
    intro v hv
    by_cases hv0 : v = 0
    · simp [hv0, hΨ0, hΦ₁_zero.apply_zero]
    · have hdist : dist v 0 < δ₀ := by
        rw [dist_zero_right]
        linarith
      have hdiv : dist (Ψ v / Φ₁ v) 0 < η := hlim hv0 hdist
      have hΦpos : 0 < Φ₁ v := hΦ₁_zero.pos_of_ne_zero hv0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hΨ_nonneg v) hΦpos.le)] at hdiv
      exact (div_le_iff₀ hΦpos).mp hdiv.le
  have hint_le :
      ∫ x in smallLevelSet (u k) (δ₀ / 2), Ψ (u k x) ≤
        ∫ x in smallLevelSet (u k) (δ₀ / 2), η * Φ₁ (u k x) := by
    refine setIntegral_mono_on (hΨ_int k).integrableOn ((hΦ₁_int k).const_mul η).integrableOn
      (measurableSet_smallLevelSet (hu k) (δ₀ / 2)) fun x hx ↦ ?_
    exact hpt (u k x) (mem_smallLevelSet.mp hx)
  have hconst :
      ∫ x in smallLevelSet (u k) (δ₀ / 2), η * Φ₁ (u k x) =
        η * ∫ x in smallLevelSet (u k) (δ₀ / 2), Φ₁ (u k x) :=
    integral_const_mul η _
  have hset_le :
      ∫ x in smallLevelSet (u k) (δ₀ / 2), Φ₁ (u k x) ≤ ∫ x, Φ₁ (u k x) :=
    setIntegral_le_integral (hΦ₁_int k) (Eventually.of_forall fun x ↦ hΦ₁_zero.nonneg (u k x))
  have hM_le : η * M₁ ≤ ε / 3 := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc
    ∫ x in smallLevelSet (u k) (δ₀ / 2), Ψ (u k x)
        ≤ η * ∫ x in smallLevelSet (u k) (δ₀ / 2), Φ₁ (u k x) := hint_le.trans_eq hconst
    _ ≤ η * ∫ x, Φ₁ (u k x) := mul_le_mul_of_nonneg_left hset_le hη.le
    _ ≤ η * M₁ := mul_le_mul_of_nonneg_left (hΦ₁_bound k) hη.le
    _ ≤ ε / 3 := hM_le

/-- Large-level estimate (`GenVerLioLe.tex`, equations `eq:psiphineps` and line 292):
under `(\Psi_2)` and uniform bound `\int \Phi_2(u_k) \le M_2`, for every `\varepsilon > 0` there
exists `T > 0` with `\int_{C_k} \Psi(u_k) \le \varepsilon / 3` for all `k`. -/
theorem integral_largeLevelSet_le
    {Φ₂ Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {M₂ : ℝ}
    (hu : ∀ k, Measurable (u k))
    (hsubInf : IsSubcriticalAtInfty Φ₂ Ψ) (hΦ₂_zero : IsVanishingOnlyAtZero Φ₂)
    (hM₂ : 0 ≤ M₂)
    (hΦ₂_int : ∀ k, Integrable (fun x ↦ Φ₂ (u k x)))
    (hΨ_int : ∀ k, Integrable (fun x ↦ Ψ (u k x)))
    (hΦ₂_bound : ∀ k, ∫ x, Φ₂ (u k x) ≤ M₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∀ k : ℕ, ∫ x in largeLevelSet (u k) T, Ψ (u k x) ≤ ε / 3 := by
  let η : ℝ := ε / (3 * (M₂ + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  rw [isSubcriticalAtInfty_def, Metric.cobounded_eq_cocompact] at hsubInf
  obtain ⟨s, hs_comp, hs_sub⟩ := Filter.mem_cocompact.mp (hsubInf (Iio_mem_nhds hη))
  obtain ⟨R, hR⟩ := hs_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let T : ℝ := max R 1 + 1
  have hT : 0 < T := by
    have : (1 : ℝ) ≤ max R 1 := le_max_right R 1
    linarith
  refine ⟨T, hT, fun k ↦ ?_⟩
  have hpt : ∀ v : EuclideanSpace ℝ (Fin n), T ≤ ‖v‖ → Ψ v ≤ η * Φ₂ v := by
    intro v hv
    have hv_not_ball : v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le]
      have hRT : R < T := by
        have : R ≤ max R 1 := le_max_left R 1
        linarith
      linarith
    have hv_not_s : v ∉ s := fun hvs ↦ hv_not_ball (hR hvs)
    have hdiv : Ψ v / Φ₂ v < η := hs_sub hv_not_s
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv
      linarith
    have hΦpos : 0 < Φ₂ v := hΦ₂_zero.pos_of_ne_zero hv_ne
    exact (div_le_iff₀ hΦpos).mp hdiv.le
  have hint_le :
      ∫ x in largeLevelSet (u k) T, Ψ (u k x) ≤
        ∫ x in largeLevelSet (u k) T, η * Φ₂ (u k x) := by
    refine setIntegral_mono_on (hΨ_int k).integrableOn ((hΦ₂_int k).const_mul η).integrableOn
      (measurableSet_largeLevelSet (hu k) T) fun x hx ↦ ?_
    exact hpt (u k x) (mem_largeLevelSet.mp hx)
  have hconst :
      ∫ x in largeLevelSet (u k) T, η * Φ₂ (u k x) =
        η * ∫ x in largeLevelSet (u k) T, Φ₂ (u k x) :=
    integral_const_mul η _
  have hset_le :
      ∫ x in largeLevelSet (u k) T, Φ₂ (u k x) ≤ ∫ x, Φ₂ (u k x) :=
    setIntegral_le_integral (hΦ₂_int k) (Eventually.of_forall fun x ↦ hΦ₂_zero.nonneg (u k x))
  have hM_le : η * M₂ ≤ ε / 3 := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc
    ∫ x in largeLevelSet (u k) T, Ψ (u k x)
        ≤ η * ∫ x in largeLevelSet (u k) T, Φ₂ (u k x) := hint_le.trans_eq hconst
    _ ≤ η * ∫ x, Φ₂ (u k x) := mul_le_mul_of_nonneg_left hset_le hη.le
    _ ≤ η * M₂ := mul_le_mul_of_nonneg_left (hΦ₂_bound k) hη.le
    _ ≤ ε / 3 := hM_le

/-- Finite-measure and Chebyshev bound on any measurable subset `S \subseteq B_k` from a positive
lower bound `c \le \Phi_1` on the annulus `\{\delta \le \|v\| \le T\}`. -/
lemma measureReal_subset_midLevelSet_le
    {Φ₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    (hΦ₁_nonneg : ∀ v, 0 ≤ Φ₁ v) (hΦ₁_int : Integrable (fun x ↦ Φ₁ (u x)))
    {δ T c : ℝ} (hc : 0 < c)
    (hc_ann : ∀ v : EuclideanSpace ℝ (Fin n), δ ≤ ‖v‖ → ‖v‖ ≤ T → c ≤ Φ₁ v)
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS_meas : MeasurableSet S)
    (hS : S ⊆ midLevelSet u δ T) :
    volume S < ⊤ ∧ volume.real S ≤ c⁻¹ * ∫ x in S, Φ₁ (u x) := by
  have hS_fin : volume S < ⊤ := by
    have hmul : ENNReal.ofReal c * volume S ≤ ∫⁻ x, ENNReal.ofReal (Φ₁ (u x)) := by
      calc
        ENNReal.ofReal c * volume S = ∫⁻ _x in S, ENNReal.ofReal c := by
          rw [setLIntegral_const]
        _ ≤ ∫⁻ x in S, ENNReal.ofReal (Φ₁ (u x)) := by
          refine setLIntegral_mono' hS_meas fun x hx ↦ ?_
          have hmem := mem_midLevelSet.mp (hS hx)
          exact ENNReal.ofReal_le_ofReal (hc_ann (u x) hmem.1.le hmem.2.le)
        _ ≤ ∫⁻ x, ENNReal.ofReal (Φ₁ (u x)) := setLIntegral_le_lintegral S _
    have hfin_int : ∫⁻ x, ENNReal.ofReal (Φ₁ (u x)) < ⊤ := by
      have heq : (fun x ↦ ENNReal.ofReal (Φ₁ (u x))) = fun x ↦ ‖Φ₁ (u x)‖ₑ := by
        ext x
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hΦ₁_nonneg (u x))]
      rw [heq]
      exact hΦ₁_int.2
    have hlt : ENNReal.ofReal c * volume S < ⊤ := lt_of_le_of_lt hmul hfin_int
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hlt
    exact lt_irrefl ⊤ hlt
  refine ⟨hS_fin, ?_⟩
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) S :=
    integrableOn_const hS_fin.ne
  have hint_le :
      ∫ _x in S, c ≤ ∫ x in S, Φ₁ (u x) := by
    refine setIntegral_mono_on hconst_int hΦ₁_int.integrableOn hS_meas fun x hx ↦ ?_
    have hmem := mem_midLevelSet.mp (hS hx)
    exact hc_ann (u x) hmem.1.le hmem.2.le
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hint_le
  exact (le_inv_mul_iff₀ hc).mpr hint_le

/-- Intermediate-level estimate (`GenVerLioLe.tex`, line 333):
`\int_{B_k} \Psi(u_k) \le C_\Psi \cdot |B_k|`. -/
lemma integral_midLevelSet_le
    {Φ₁ Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    (hu : Measurable u)
    (hΦ₁_nonneg : ∀ v, 0 ≤ Φ₁ v) (hΦ₁_int : Integrable (fun x ↦ Φ₁ (u x)))
    (hΨ_int : Integrable (fun x ↦ Ψ (u x)))
    {δ T c C : ℝ} (hc : 0 < c)
    (hc_ann : ∀ v : EuclideanSpace ℝ (Fin n), δ ≤ ‖v‖ → ‖v‖ ≤ T → c ≤ Φ₁ v)
    (hC_ann : ∀ v : EuclideanSpace ℝ (Fin n), δ ≤ ‖v‖ → ‖v‖ ≤ T → Ψ v ≤ C) :
    ∫ x in midLevelSet u δ T, Ψ (u x) ≤ C * volume.real (midLevelSet u δ T) := by
  have hB_meas : MeasurableSet (midLevelSet u δ T) := measurableSet_midLevelSet hu δ T
  have hB_fin : volume (midLevelSet u δ T) < ⊤ :=
    (measureReal_subset_midLevelSet_le hΦ₁_nonneg hΦ₁_int hc hc_ann hB_meas Subset.rfl).1
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ C) (midLevelSet u δ T) :=
    integrableOn_const hB_fin.ne
  have hint_le :
      ∫ x in midLevelSet u δ T, Ψ (u x) ≤ ∫ _x in midLevelSet u δ T, C := by
    refine setIntegral_mono_on hΨ_int.integrableOn hconst_int hB_meas fun x hx ↦ ?_
    have hmem := mem_midLevelSet.mp hx
    exact hC_ann (u x) hmem.1.le hmem.2.le
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at hint_le

/-- Uniform local vanishing of the measure of `B_k \cap B_r(y)` (`GenVerLioLe.tex`, lines
309–314): `\lim_{k\to\infty} \sup_{y \in ℝ^N} |B_k \cap B_r(y)| = 0`. -/
theorem tendsto_sup_ball_measureReal_midLevelSet
    {Φ₁ Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hu : ∀ k, Measurable (u k))
    (hΦ₁_nonneg : ∀ v, 0 ≤ Φ₁ v) (hΦ₁_int : ∀ k, Integrable (fun x ↦ Φ₁ (u k x)))
    (hann : HasAnnulusBounds Φ₁ Ψ)
    (hvan : IsLocallyVanishing Φ₁ u r)
    {δ T : ℝ} (hδ : 0 < δ) (hδT : δ < T) :
    Tendsto
      (fun k ↦ ⨆ y : EuclideanSpace ℝ (Fin N),
        volume.real (midLevelSet (u k) δ T ∩ Metric.ball y r))
      atTop (𝓝 0) := by
  rw [hasAnnulusBounds_def] at hann
  rw [isLocallyVanishing_def] at hvan
  obtain ⟨⟨c, hc, hc_ann⟩, _⟩ := hann hδ hδT.le
  have hlow : ∀ k : ℕ, 0 ≤ ⨆ y : EuclideanSpace ℝ (Fin N),
      volume.real (midLevelSet (u k) δ T ∩ Metric.ball y r) := by
    intro k
    have hbdd : BddAbove (range fun y : EuclideanSpace ℝ (Fin N) ↦
        volume.real (midLevelSet (u k) δ T ∩ Metric.ball y r)) := by
      refine ⟨c⁻¹ * ∫ x, Φ₁ (u k x), ?_⟩
      rintro _ ⟨y, rfl⟩
      have hmeas : MeasurableSet (midLevelSet (u k) δ T ∩ Metric.ball y r) :=
        (measurableSet_midLevelSet (hu k) δ T).inter Metric.isOpen_ball.measurableSet
      have h1 := (measureReal_subset_midLevelSet_le hΦ₁_nonneg (hΦ₁_int k) hc hc_ann
        hmeas inter_subset_left).2
      have h2 : ∫ x in midLevelSet (u k) δ T ∩ Metric.ball y r, Φ₁ (u k x) ≤
          ∫ x, Φ₁ (u k x) :=
        setIntegral_le_integral (hΦ₁_int k) (Eventually.of_forall fun x ↦ hΦ₁_nonneg (u k x))
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc.le))
    exact le_ciSup_of_le hbdd 0 measureReal_nonneg
  have hhigh : ∀ k : ℕ,
      (⨆ y : EuclideanSpace ℝ (Fin N),
        volume.real (midLevelSet (u k) δ T ∩ Metric.ball y r)) ≤
      c⁻¹ * ⨆ y : EuclideanSpace ℝ (Fin N), ∫ x in Metric.ball y r, Φ₁ (u k x) := by
    intro k
    have hbdd_int : BddAbove (range fun y : EuclideanSpace ℝ (Fin N) ↦
        ∫ x in Metric.ball y r, Φ₁ (u k x)) := by
      refine ⟨∫ x, Φ₁ (u k x), ?_⟩
      rintro _ ⟨y, rfl⟩
      exact setIntegral_le_integral (hΦ₁_int k) (Eventually.of_forall fun x ↦ hΦ₁_nonneg (u k x))
    refine ciSup_le fun y ↦ ?_
    have hmeas : MeasurableSet (midLevelSet (u k) δ T ∩ Metric.ball y r) :=
      (measurableSet_midLevelSet (hu k) δ T).inter Metric.isOpen_ball.measurableSet
    have h1 := (measureReal_subset_midLevelSet_le hΦ₁_nonneg (hΦ₁_int k) hc hc_ann
      hmeas inter_subset_left).2
    have h2 : ∫ x in midLevelSet (u k) δ T ∩ Metric.ball y r, Φ₁ (u k x) ≤
        ∫ x in Metric.ball y r, Φ₁ (u k x) :=
      setIntegral_mono_set (hΦ₁_int k).integrableOn
        (Eventually.of_forall fun x ↦ hΦ₁_nonneg (u k x))
        (Eventually.of_forall fun _ hx ↦ hx.2)
    have h3 : ∫ x in Metric.ball y r, Φ₁ (u k x) ≤
        ⨆ y' : EuclideanSpace ℝ (Fin N), ∫ x in Metric.ball y' r, Φ₁ (u k x) :=
      le_ciSup hbdd_int y
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (inv_nonneg.mpr hc.le))
  have hlim_rhs :
      Tendsto
        (fun k ↦ c⁻¹ * ⨆ y : EuclideanSpace ℝ (Fin N), ∫ x in Metric.ball y r, Φ₁ (u k x))
        atTop (𝓝 0) := by
    simpa using hvan.const_mul c⁻¹
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs hlow hhigh

/-- Any closed ball in `ℝ^N` is covered by finitely many open balls of radius `r > 0`. -/
lemma exists_finite_ball_cover_closedBall (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin N)),
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R ⊆ ⋃ y ∈ s, Metric.ball y r :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).elim_finite_subcover
    (fun y ↦ Metric.ball y r) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)

/-- Lattice step size `r / (N + 1)` for covering `ℝ^N` by balls of radius `r`. -/
noncomputable def gridStep (N : ℕ) (r : ℝ) : ℝ :=
  r / ((N : ℝ) + 1)

/-- Lattice center `(z_1 h, ..., z_N h) \in ℝ^N` for `z : Fin N → ℤ` and `h = r / (N + 1)`. -/
noncomputable def gridCenter (N : ℕ) (r : ℝ) (z : Fin N → ℤ) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm (fun i ↦ (z i : ℝ) * gridStep N r)

lemma gridStep_pos {r : ℝ} (hr : 0 < r) : 0 < gridStep N r :=
  div_pos hr (by positivity)

lemma gridCenter_apply (r : ℝ) (z : Fin N → ℤ) (i : Fin N) :
    (gridCenter N r z).ofLp i = (z i : ℝ) * gridStep N r := by
  simp [gridCenter]

/-- Every point `x \in ℝ^N` lies in the open ball `B_r(gridCenter N r z)` for
`z i = \lfloor x_i / h \rfloor`. -/
lemma mem_ball_gridCenter_floor {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ Metric.ball (gridCenter N r (fun i ↦ ⌊x.ofLp i / gridStep N r⌋)) r := by
  rw [Metric.mem_ball, dist_eq_norm]
  by_cases hN : N = 0
  · subst hN
    have h0 : x - gridCenter 0 r (fun i ↦ ⌊x.ofLp i / gridStep 0 r⌋) = 0 :=
      Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact hr
  · have hh : 0 < gridStep N r := gridStep_pos hr
    have hcoord : ∀ i : Fin N,
        ‖(x - gridCenter N r (fun j ↦ ⌊x.ofLp j / gridStep N r⌋)).ofLp i‖ ≤ gridStep N r := by
      intro i
      rw [PiLp.sub_apply, gridCenter_apply, Real.norm_eq_abs, abs_le]
      have hfl1 : ((⌊x.ofLp i / gridStep N r⌋ : ℤ) : ℝ) ≤ x.ofLp i / gridStep N r :=
        Int.floor_le _
      have hfl2 : x.ofLp i / gridStep N r < ((⌊x.ofLp i / gridStep N r⌋ : ℤ) : ℝ) + 1 :=
        Int.lt_floor_add_one _
      constructor
      · have hmul : (⌊x.ofLp i / gridStep N r⌋ : ℝ) * gridStep N r ≤ x.ofLp i :=
          (le_div_iff₀ hh).mp hfl1
        linarith
      · have hmul : x.ofLp i < ((⌊x.ofLp i / gridStep N r⌋ : ℝ) + 1) * gridStep N r :=
          (div_lt_iff₀ hh).mp hfl2
        linarith
    have hsq :
        ‖x - gridCenter N r (fun i ↦ ⌊x.ofLp i / gridStep N r⌋)‖ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum :
          ∑ i : Fin N, ‖(x - gridCenter N r (fun j ↦ ⌊x.ofLp j / gridStep N r⌋)).ofLp i‖ ^ 2 ≤
            ∑ _i : Fin N, (gridStep N r) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact sq_le_sq.mpr
          (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hh.le]; exact hcoord i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hN)
      have hNh : (N : ℝ) * gridStep N r < r := by
        dsimp [gridStep]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      have hstep1 : (N : ℝ) * (gridStep N r) ^ 2 ≤ ((N : ℝ) * gridStep N r) ^ 2 := by
        nlinarith [sq_nonneg (gridStep N r)]
      have hstep2 : ((N : ℝ) * gridStep N r) ^ 2 < r ^ 2 := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ N) hh.le]
      linarith
    nlinarith [norm_nonneg (x - gridCenter N r (fun i ↦ ⌊x.ofLp i / gridStep N r⌋))]

/-- Finite coordinate box of lattice indices `z : Fin N → ℤ` whose balls `B_r(gridCenter N r z)`
can contain `x`. -/
noncomputable def gridCoordBox (N : ℕ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) : Finset ℤ :=
  Finset.Icc
    ⌈x.ofLp i / gridStep N r - ((N : ℝ) + 1)⌉
    ⌊x.ofLp i / gridStep N r + ((N : ℝ) + 1)⌋

lemma mem_piFinset_gridCoordBox_of_mem_ball {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin N)} {z : Fin N → ℤ}
    (hx : x ∈ Metric.ball (gridCenter N r z) r) :
    z ∈ Fintype.piFinset (gridCoordBox N r x) := by
  rw [Fintype.mem_piFinset]
  intro i
  rw [gridCoordBox, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  have hh : 0 < gridStep N r := gridStep_pos hr
  have hdist : dist x (gridCenter N r z) < r := Metric.mem_ball.mp hx
  have hcoord : |x.ofLp i - (z i : ℝ) * gridStep N r| < r := by
    have hle : ‖(x - gridCenter N r z).ofLp i‖ ≤ ‖x - gridCenter N r z‖ :=
      PiLp.norm_apply_le (x - gridCenter N r z) i
    rw [PiLp.sub_apply, gridCenter_apply, Real.norm_eq_abs] at hle
    rw [dist_eq_norm] at hdist
    linarith
  have hr_eq : r = ((N : ℝ) + 1) * gridStep N r := by
    dsimp [gridStep]
    field_simp
  rw [abs_lt] at hcoord
  have hlo : x.ofLp i - ((N : ℝ) + 1) * gridStep N r ≤ (z i : ℝ) * gridStep N r := by linarith
  have hhi : (z i : ℝ) * gridStep N r ≤ x.ofLp i + ((N : ℝ) + 1) * gridStep N r := by linarith
  constructor
  · rw [← mul_le_mul_iff_of_pos_right hh, sub_mul, div_mul_cancel₀ _ hh.ne']
    exact hlo
  · rw [← mul_le_mul_iff_of_pos_right hh, add_mul, div_mul_cancel₀ _ hh.ne']
    exact hhi

lemma card_piFinset_gridCoordBox_le (N : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    (Fintype.piFinset (gridCoordBox N r x)).card ≤ (2 * N + 4) ^ N := by
  rw [Fintype.card_piFinset]
  have hterm : ∀ i : Fin N, (gridCoordBox N r x i).card ≤ 2 * N + 4 := by
    intro i
    dsimp [gridCoordBox]
    rw [Int.card_Icc]
    have h1 : (⌊x.ofLp i / gridStep N r + ((N : ℝ) + 1)⌋ : ℝ) ≤
        x.ofLp i / gridStep N r + ((N : ℝ) + 1) := Int.floor_le _
    have h2 : x.ofLp i / gridStep N r - ((N : ℝ) + 1) ≤
        (⌈x.ofLp i / gridStep N r - ((N : ℝ) + 1)⌉ : ℝ) := Int.le_ceil _
    have hreal :
        (⌊x.ofLp i / gridStep N r + ((N : ℝ) + 1)⌋ : ℝ) + 1 -
          (⌈x.ofLp i / gridStep N r - ((N : ℝ) + 1)⌉ : ℝ) ≤ 2 * (N : ℝ) + 4 := by
      linarith
    have hdiff :
        ⌊x.ofLp i / gridStep N r + ((N : ℝ) + 1)⌋ + 1 -
          ⌈x.ofLp i / gridStep N r - ((N : ℝ) + 1)⌉ ≤ (2 * (N : ℤ) + 4) := by
      exact_mod_cast hreal
    omega
  calc
    ∏ i : Fin N, (gridCoordBox N r x i).card ≤ ∏ _i : Fin N, (2 * N + 4) :=
      Finset.prod_le_prod fun i _ ↦ hterm i
    _ = (2 * N + 4) ^ N := by simp

/-- `ℝ≥0∞` lattice ball sum bound with multiplicity `(2 * N + 4) ^ N`. -/
lemma lintegral_tsum_ball_gridCenter_le
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_int : Integrable f) :
    (∑' z : Fin N → ℤ, ∫⁻ x in Metric.ball (gridCenter N r z) r, ENNReal.ofReal (f x)) ≤
      ((2 * N + 4 : ℝ≥0∞) ^ N) * ∫⁻ x, ENNReal.ofReal (f x) := by
  have hrew :
      (∑' z : Fin N → ℤ, ∫⁻ x in Metric.ball (gridCenter N r z) r, ENNReal.ofReal (f x)) =
        ∫⁻ x, ∑' z : Fin N → ℤ,
          (Metric.ball (gridCenter N r z) r).indicator (fun y ↦ ENNReal.ofReal (f y)) x := by
    simp_rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
    rw [lintegral_tsum]
    intro z
    exact hf_int.aemeasurable.ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet
  have hpow_ne_top : ((2 * N + 4 : ℝ≥0∞) ^ N) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top N), by simp⟩)
  rw [hrew, ← lintegral_const_mul' _ _ hpow_ne_top]
  refine lintegral_mono fun x ↦ ?_
  have hsupp : ∀ z : Fin N → ℤ, z ∉ Fintype.piFinset (gridCoordBox N r x) →
      (Metric.ball (gridCenter N r z) r).indicator (fun y ↦ ENNReal.ofReal (f y)) x = 0 := by
    intro z hz
    apply indicator_of_notMem
    exact fun hmem ↦ hz (mem_piFinset_gridCoordBox_of_mem_ball hr hmem)
  rw [tsum_eq_sum hsupp]
  have hsum_le :
      (∑ z ∈ Fintype.piFinset (gridCoordBox N r x),
        (Metric.ball (gridCenter N r z) r).indicator (fun y ↦ ENNReal.ofReal (f y)) x) ≤
        ∑ _z ∈ Fintype.piFinset (gridCoordBox N r x), ENNReal.ofReal (f x) :=
    Finset.sum_le_sum fun z _ ↦ indicator_le_self _ _ x
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hcard :
      ((Fintype.piFinset (gridCoordBox N r x)).card : ℝ≥0∞) ≤ (2 * N + 4 : ℝ≥0∞) ^ N := by
    exact_mod_cast card_piFinset_gridCoordBox_le N r x
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hcard (zero_le : 0 ≤ ENNReal.ofReal (f x)))

/-- Summability of integrals over the lattice balls `B_r(gridCenter N r z)`. -/
lemma summable_integral_ball_gridCenter
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f) :
    Summable fun z : Fin N → ℤ ↦ ∫ x in Metric.ball (gridCenter N r z) r, f x := by
  have hne_top :
      (∑' z : Fin N → ℤ, ENNReal.ofReal (∫ x in Metric.ball (gridCenter N r z) r, f x)) ≠ ⊤ := by
    have heq : ∀ z : Fin N → ℤ,
        ENNReal.ofReal (∫ x in Metric.ball (gridCenter N r z) r, f x) =
          ∫⁻ x in Metric.ball (gridCenter N r z) r, ENNReal.ofReal (f x) := fun z ↦
      ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (Eventually.of_forall hf_nonneg)
    simp_rw [heq]
    have hfin_f : ∫⁻ x, ENNReal.ofReal (f x) < ⊤ := by
      have hfn : (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ‖f x‖ₑ := by
        ext x
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg x)]
      rw [hfn]
      exact hf_int.2
    have hpow_lt : ((2 * N + 4 : ℝ≥0∞) ^ N) < ⊤ :=
      ENNReal.pow_lt_top (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by simp) (ENNReal.natCast_lt_top N), by simp⟩)
    exact (lt_of_le_of_lt (lintegral_tsum_ball_gridCenter_le hr hf_int)
      (ENNReal.mul_lt_top hpow_lt hfin_f)).ne
  have hsumm_nnreal :
      Summable fun z : Fin N → ℤ ↦
        (ENNReal.ofReal (∫ x in Metric.ball (gridCenter N r z) r, f x)).toNNReal :=
    ENNReal.summable_toNNReal_of_tsum_ne_top hne_top
  have hnn :
      (fun z : Fin N → ℤ ↦ ∫ x in Metric.ball (gridCenter N r z) r, f x) =
        fun z ↦ ((ENNReal.ofReal (∫ x in Metric.ball (gridCenter N r z) r, f x)).toNNReal : ℝ) := by
    ext z
    rw [ENNReal.ofReal, ENNReal.toNNReal_coe,
      Real.coe_toNNReal _ (integral_nonneg fun x ↦ hf_nonneg x)]
  rw [hnn]
  exact NNReal.summable_coe.mpr hsumm_nnreal

/-- Local-to-global multiplicity upper bound for nonnegative integrable functions on `ℝ^N`. -/
theorem tsum_ball_gridCenter_le
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f) :
    (∑' z : Fin N → ℤ, ∫ x in Metric.ball (gridCenter N r z) r, f x) ≤
      ((2 * N + 4 : ℝ) ^ N) * ∫ x, f x := by
  have hsumm := summable_integral_ball_gridCenter hr hf_nonneg hf_int
  have hnonneg_rhs : 0 ≤ ((2 * N + 4 : ℝ) ^ N) * ∫ x, f x :=
    mul_nonneg (by positivity) (integral_nonneg hf_nonneg)
  rw [← ENNReal.ofReal_le_ofReal_iff hnonneg_rhs,
    ENNReal.ofReal_tsum_of_nonneg (fun z ↦ integral_nonneg fun x ↦ hf_nonneg x) hsumm,
    ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity),
    ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nonneg)]
  have hterm_eq : ∀ z : Fin N → ℤ,
      ENNReal.ofReal (∫ x in Metric.ball (gridCenter N r z) r, f x) =
        ∫⁻ x in Metric.ball (gridCenter N r z) r, ENNReal.ofReal (f x) := fun z ↦
    ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (Eventually.of_forall hf_nonneg)
  simp_rw [hterm_eq]
  have hbase : ENNReal.ofReal (2 * (N : ℝ) + 4) = (2 * N + 4 : ℝ≥0∞) := by
    norm_cast
  rw [hbase]
  exact lintegral_tsum_ball_gridCenter_le hr hf_int

/-- Global integral upper bound by the lattice ball sum on `ℝ^N`. -/
theorem integral_le_tsum_ball_gridCenter
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f) :
    ∫ x, f x ≤ ∑' z : Fin N → ℤ, ∫ x in Metric.ball (gridCenter N r z) r, f x := by
  have hsumm := summable_integral_ball_gridCenter hr hf_nonneg hf_int
  have huniv : (⋃ z : Fin N → ℤ, Metric.ball (gridCenter N r z) r) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨fun i ↦ ⌊x.ofLp i / gridStep N r⌋, mem_ball_gridCenter_floor hr x⟩
  have hle_enn :
      ∫⁻ x, ENNReal.ofReal (f x) ≤
        ∑' z : Fin N → ℤ, ∫⁻ x in Metric.ball (gridCenter N r z) r, ENNReal.ofReal (f x) := by
    calc
      ∫⁻ x, ENNReal.ofReal (f x)
          = ∫⁻ x in ⋃ z : Fin N → ℤ, Metric.ball (gridCenter N r z) r, ENNReal.ofReal (f x) := by
            rw [huniv, setLIntegral_univ]
      _ ≤ ∑' z : Fin N → ℤ, ∫⁻ x in Metric.ball (gridCenter N r z) r, ENNReal.ofReal (f x) :=
            lintegral_iUnion_le _ _
  have hterm_eq : ∀ z : Fin N → ℤ,
      ENNReal.ofReal (∫ x in Metric.ball (gridCenter N r z) r, f x) =
        ∫⁻ x in Metric.ball (gridCenter N r z) r, ENNReal.ofReal (f x) := fun z ↦
    ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (Eventually.of_forall hf_nonneg)
  have hnonneg_sum : 0 ≤ ∑' z : Fin N → ℤ, ∫ x in Metric.ball (gridCenter N r z) r, f x :=
    tsum_nonneg fun z ↦ integral_nonneg fun x ↦ hf_nonneg x
  rw [← ENNReal.ofReal_le_ofReal_iff hnonneg_sum,
    ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nonneg),
    ENNReal.ofReal_tsum_of_nonneg (fun z ↦ integral_nonneg fun x ↦ hf_nonneg x) hsumm]
  simp_rw [hterm_eq]
  exact hle_enn

end LevelBounds

end Papers.arxiv_2301_04389
