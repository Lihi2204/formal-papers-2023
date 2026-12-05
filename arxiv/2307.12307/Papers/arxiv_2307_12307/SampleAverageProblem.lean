module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojiang Li, Wen Chen, Zhendong Li, Qingqing
   Wu, Nan Cheng, Changle Li, Linglong Dai, "Robust Weighted Sum-Rate Maximization for
   Transmissive RIS Transmitter Enabled RSMA Networks", arXiv:2307.12307 (v1),
   https://arxiv.org/abs/2307.12307v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_12307/README.md.
-/

public import Papers.arxiv_2307_12307.ImperfectCSIBridge
public import TauCeti.Probability.StrongLaw
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Sample Average Approximation (SAA) and Problem (P2)

Formalization of the sample average approximation (SAA) of conditional average achievable rates,
almost-sure convergence via the strong law of large numbers as `M → ∞`, and the deterministic SAA
optimization problem `(P2)` from `arXiv:2307.12307v1` (Section III.A, Eqs. (8a)–(9d)):

- **Sample-average rates and objective (`saaCommonRate`, `saaPrivateRate`, `saaWASR`)**:
  empirical averages of the common-stream and private-stream rates over `M` channel realizations
  (Eq. (8a)), equivalence `saaWASR_eq_avg_weightedSumRate` with the empirical mean of instantaneous
  weighted sum rates for `M > 0`, nonnegativity (`saaCommonRate_nonneg`,
  `saaPrivateRate_nonneg`), and logarithmic upper bounds (`saaCommonRate_le_upperBound`,
  `saaPrivateRate_le_upperBound`, `saaWASR_le_upperBound`).
- **Strong law of large numbers convergence (`M → ∞`, Eq. (8b))**: for pairwise independent,
  identically distributed channel ensembles `H : ℕ → Ω → ChannelEnsemble N K`, almost-sure
  convergence of `saaCommonRate`, `saaPrivateRate`, and `saaWASR` to `condAvgCommonRate`,
  `condAvgPrivateRate`, and `wasr` (`saaCommonRate_tendsto_ae`, `saaPrivateRate_tendsto_ae`,
  `saaWASR_tendsto_ae`), canonical countable-product formulation
  `saaWASR_tendsto_infinitePi_ae`, second-moment corollaries, and imperfect-CSI bridges
  (`saaCommonRate_tendsto_condChannelLaw_ae`, `saaPrivateRate_tendsto_condChannelLaw_ae`,
  `saaWASR_tendsto_condChannelLaw_ae`, `saaWASR_tendsto_cscg_ae`,
  `saaWASR_tendsto_condExp_ofProd_ae`).
- **Deterministic SAA Problem `(P2)` and global optimum attainment (Eqs. (9a)–(9d))**:
  feasibility `IsP2Feasible`, feasible set `p2FeasibleSet`, optimal value `p2OptimalValue`,
  continuity on the nonnegative power orthant (`continuousOn_saaCommonRate`,
  `continuousOn_saaPrivateRate`, `continuousOn_saaWASR`), closedness and compactness of the
  feasible set (`isClosed_p2FeasibleSet`, `isCompact_p2FeasibleSet`), extreme-value global
  maximum attainment (`exists_isMaxOn_p2FeasibleSet`, `p2OptimalValue_eq_saaWASR_of_isMaxOn`),
  and non-vacuity on multi-user channels (`exists_nondegenerate_p2Feasible`).

## Main declarations

- `saaCommonRate`, `saaCommonRate_def`, `saaPrivateRate`, `saaPrivateRate_def`, `saaWASR`,
  `saaWASR_def`, `saaWASR_eq_avg_weightedSumRate`, `saaCommonRate_nonneg`,
  `saaPrivateRate_nonneg`, `saaCommonRate_le_upperBound`, `saaPrivateRate_le_upperBound`,
  `saaWASR_le_upperBound`.
- `saaCommonRate_tendsto_ae`, `saaPrivateRate_tendsto_ae`, `saaWASR_tendsto_ae`,
  `saaWASR_tendsto_infinitePi_ae`, `saaWASR_tendsto_infinitePi_pi_ae`,
  `saaCommonRate_tendsto_ae_of_secondMoment`, `saaPrivateRate_tendsto_ae_of_secondMoment`,
  `saaWASR_tendsto_ae_of_secondMoment`, `saaWASR_tendsto_infinitePi_ae_of_secondMoment`,
  `saaCommonRate_tendsto_condChannelLaw_ae`, `saaPrivateRate_tendsto_condChannelLaw_ae`,
  `saaWASR_tendsto_condChannelLaw_ae`, `saaWASR_tendsto_cscg_ae`,
  `saaWASR_tendsto_condExp_ofProd_ae`.
- `IsP2Feasible`, `isP2Feasible_def`, `isP2Feasible_iff`, `p2FeasibleSet`,
  `mem_p2FeasibleSet_iff`, `p2OptimalValue`, `p2OptimalValue_def`,
  `bddAbove_saaWASR_on_p2FeasibleSet`, `saaWASR_le_p2OptimalValue`,
  `continuousOn_saaCommonRate`, `continuousOn_saaPrivateRate`, `continuousOn_saaWASR`,
  `isClosed_p2FeasibleSet`, `isCompact_p2FeasibleSet`, `exists_isMaxOn_p2FeasibleSet`,
  `p2OptimalValue_eq_saaWASR_of_isMaxOn`, `exists_nondegenerate_p2Feasible`.

## Source correspondence

- `arXiv:2307.12307v1`, Section III.A, Eq. (8a): `saaCommonRate`, `saaPrivateRate`.
- `arXiv:2307.12307v1`, Section III.A, Eq. (8b): `saaCommonRate_tendsto_ae`,
  `saaPrivateRate_tendsto_ae`, `saaWASR_tendsto_ae`, `saaWASR_tendsto_infinitePi_ae`,
  `saaWASR_tendsto_condChannelLaw_ae`, `saaWASR_tendsto_cscg_ae`,
  `saaWASR_tendsto_condExp_ofProd_ae`.
- `arXiv:2307.12307v1`, Section III.A, Eqs. (9a)–(9d): `saaWASR`, `IsP2Feasible`,
  `p2FeasibleSet`, `p2OptimalValue`, `isCompact_p2FeasibleSet`, `exists_isMaxOn_p2FeasibleSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_12307

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Topology

/-! ### Sample-Average Rates and Weighted Average Sum Rate -/

/-- Sample-average approximation of the common-stream achievable rate at user `k` across `M`
channel realizations. -/
def saaCommonRate {N K M : ℕ} (σ2 : ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : ℝ :=
  (∑ m : Fin M, commonRate σ2 (h m k) p F) / M

/-- Definitional equality for `saaCommonRate`. -/
theorem saaCommonRate_def {N K M : ℕ} (σ2 : ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    saaCommonRate σ2 h p F k = (∑ m : Fin M, commonRate σ2 (h m k) p F) / M := rfl

/-- Sample-average approximation of the private-stream achievable rate at user `k` across `M`
channel realizations. -/
def saaPrivateRate {N K M : ℕ} (σ2 : ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) : ℝ :=
  (∑ m : Fin M, privateRate σ2 (h m k) p F k) / M

/-- Definitional equality for `saaPrivateRate`. -/
theorem saaPrivateRate_def {N K M : ℕ} (σ2 : ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    saaPrivateRate σ2 h p F k = (∑ m : Fin M, privateRate σ2 (h m k) p F k) / M := rfl

/-- Sample-average weighted average sum rate (WASR) objective across all `K` users over `M`
channel realizations. -/
def saaWASR {N K M : ℕ} (σ2 : ℝ) (u : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) : ℝ :=
  ∑ k : Fin K, u k * (saaPrivateRate σ2 h p F k + c.rate k)

/-- Definitional equality for `saaWASR`. -/
theorem saaWASR_def {N K M : ℕ} (σ2 : ℝ) (u : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    saaWASR σ2 u h p F c = ∑ k : Fin K, u k * (saaPrivateRate σ2 h p F k + c.rate k) := rfl

/-- For positive sample count `M > 0`, the sample-average WASR equals the empirical average of the
instantaneous weighted sum rates across the `M` channel realizations. -/
theorem saaWASR_eq_avg_weightedSumRate {N K M : ℕ} (hM : 0 < M) (σ2 : ℝ) (u : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K)
    (c : CommonRateAllocation K) :
    saaWASR σ2 u h p F c = (∑ m : Fin M, weightedSumRate σ2 u (h m) p F c) / M := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [saaWASR_def]
  have hterm : ∀ k : Fin K,
      u k * (saaPrivateRate σ2 h p F k + c.rate k) =
        (∑ m : Fin M, u k * userSumRate σ2 (h m k) p F c k) / M := by
    intro k
    have hconst : (∑ _m : Fin M, c.rate k) / (M : ℝ) = c.rate k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hMpos.ne']
    rw [saaPrivateRate_def]
    conv_lhs =>
      arg 2
      arg 2
      rw [← hconst]
    rw [← add_div, ← Finset.sum_add_distrib]
    have hsum : (∑ m : Fin M, (privateRate σ2 (h m k) p F k + c.rate k)) =
        ∑ m : Fin M, userSumRate σ2 (h m k) p F c k := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [userSumRate_def, add_comm]
    rw [hsum, mul_div_assoc', Finset.mul_sum]
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => (weightedSumRate_def σ2 u (h m) p F c).symm

/-- Nonnegativity of `saaCommonRate` under nonnegative noise variance and nonnegative powers. -/
theorem saaCommonRate_nonneg {N K M : ℕ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (h : Fin M → ChannelEnsemble N K) {p : PowerAllocation K}
    (hp_c : 0 ≤ p.common) (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) :
    0 ≤ saaCommonRate σ2 h p F k := by
  rw [saaCommonRate_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ => commonRate_nonneg hσ (h m k) hp_c hp F)
    (Nat.cast_nonneg M)

/-- Nonnegativity of `saaPrivateRate` under nonnegative noise variance and nonnegative private
powers. -/
theorem saaPrivateRate_nonneg {N K M : ℕ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (h : Fin M → ChannelEnsemble N K) {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (k : Fin K) :
    0 ≤ saaPrivateRate σ2 h p F k := by
  rw [saaPrivateRate_def]
  exact div_nonneg (Finset.sum_nonneg fun m _ => privateRate_nonneg hσ (h m k) hp F k)
    (Nat.cast_nonneg M)

/-- Sample-average logarithmic upper bound on `saaCommonRate` for feasible power allocations
and unit-modulus RIS precoders. -/
theorem saaCommonRate_le_upperBound {N K M : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (h : Fin M → ChannelEnsemble N K) {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K) :
    saaCommonRate σ2 h p F k ≤
      (∑ m : Fin M, Real.logb 2 (1 + P_t * N * ‖h m k‖ ^ 2 / σ2)) / M := by
  rw [saaCommonRate_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun m _ => commonRate_le_logb_bound hσ (h m k) hp hF)
    (Nat.cast_nonneg M)

/-- Sample-average logarithmic upper bound on `saaPrivateRate` for feasible power allocations
and unit-modulus RIS precoders. -/
theorem saaPrivateRate_le_upperBound {N K M : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (h : Fin M → ChannelEnsemble N K) {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K) :
    saaPrivateRate σ2 h p F k ≤
      (∑ m : Fin M, Real.logb 2 (1 + P_t * N * ‖h m k‖ ^ 2 / σ2)) / M := by
  rw [saaPrivateRate_def]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun m _ => privateRate_le_logb_bound hσ (h m k) hp hF k)
    (Nat.cast_nonneg M)

/-- Sample-average logarithmic upper bound on `saaWASR` when `u_k ≥ 0`, `c` is nonnegative and
bounded above by each user's sample-average common rate, `p` is feasible, and `F` is
unit-modulus. -/
theorem saaWASR_le_upperBound {N K M : ℕ} {σ2 P_t : ℝ} {u : Fin K → ℝ}
    (hσ : 0 < σ2) (hu : ∀ k, 0 ≤ u k) (h : Fin M → ChannelEnsemble N K)
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus)
    {c : CommonRateAllocation K} (hc_nonneg : c.IsNonneg)
    (hc_comm : ∀ k, c.total ≤ saaCommonRate σ2 h p F k) :
    saaWASR σ2 u h p F c ≤
      ∑ k : Fin K, 2 * u k *
        ((∑ m : Fin M, Real.logb 2 (1 + P_t * N * ‖h m k‖ ^ 2 / σ2)) / M) := by
  rw [saaWASR_def]
  refine Finset.sum_le_sum fun k _ => ?_
  have hc_le_tot : c.rate k ≤ c.total := by
    rw [CommonRateAllocation.total_def]
    exact Finset.single_le_sum (fun j _ => hc_nonneg j) (Finset.mem_univ k)
  have hc_le : c.rate k ≤
      (∑ m : Fin M, Real.logb 2 (1 + P_t * N * ‖h m k‖ ^ 2 / σ2)) / M :=
    hc_le_tot.trans ((hc_comm k).trans (saaCommonRate_le_upperBound hσ h hp hF k))
  have hpriv_le : saaPrivateRate σ2 h p F k ≤
      (∑ m : Fin M, Real.logb 2 (1 + P_t * N * ‖h m k‖ ^ 2 / σ2)) / M :=
    saaPrivateRate_le_upperBound hσ h hp hF k
  have hsum_le : saaPrivateRate σ2 h p F k + c.rate k ≤
      2 * ((∑ m : Fin M, Real.logb 2 (1 + P_t * N * ‖h m k‖ ^ 2 / σ2)) / M) := by linarith
  calc u k * (saaPrivateRate σ2 h p F k + c.rate k)
      ≤ u k * (2 * ((∑ m : Fin M, Real.logb 2 (1 + P_t * N * ‖h m k‖ ^ 2 / σ2)) / M)) :=
        mul_le_mul_of_nonneg_left hsum_le (hu k)
    _ = 2 * u k * ((∑ m : Fin M, Real.logb 2 (1 + P_t * N * ‖h m k‖ ^ 2 / σ2)) / M) := by ring

/-! ### Strong Law of Large Numbers Convergence as `M → ∞` -/

private lemma avg_range_eq_saaCommonRate {N K : ℕ} (σ2 : ℝ)
    (H : ℕ → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K)
    (M : ℕ) :
    (M : ℝ)⁻¹ • ∑ m ∈ Finset.range M, commonRate σ2 (H m k) p F =
      saaCommonRate σ2 (fun m : Fin M => H m) p F k := by
  rw [smul_eq_mul, inv_mul_eq_div, ← Fin.sum_univ_eq_sum_range, saaCommonRate_def]

private lemma avg_range_eq_saaPrivateRate {N K : ℕ} (σ2 : ℝ)
    (H : ℕ → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K)
    (M : ℕ) :
    (M : ℝ)⁻¹ • ∑ m ∈ Finset.range M, privateRate σ2 (H m k) p F k =
      saaPrivateRate σ2 (fun m : Fin M => H m) p F k := by
  rw [smul_eq_mul, inv_mul_eq_div, ← Fin.sum_univ_eq_sum_range, saaPrivateRate_def]

private lemma tendsto_finset_sum_local {α ι : Type*} (s : Finset ι)
    (f : ι → α → ℝ) (l : Filter α) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_saaWASR_of_forall_tendsto {N K : ℕ} (σ2 : ℝ) (u : Fin K → ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    (H : ℕ → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K)
    (c : CommonRateAllocation K)
    (hpriv : ∀ k, Tendsto (fun M : ℕ => saaPrivateRate σ2 (fun m : Fin M => H m) p F k)
      atTop (𝓝 (condAvgPrivateRate σ2 condLaw p F k))) :
    Tendsto (fun M : ℕ => saaWASR σ2 u (fun m : Fin M => H m) p F c)
      atTop (𝓝 (wasr σ2 u condLaw p F c)) := by
  simp_rw [saaWASR_def, wasr_def]
  exact tendsto_finset_sum_local Finset.univ _ atTop _ fun k _ =>
    ((hpriv k).add tendsto_const_nhds).const_mul (u k)

/-- Almost-sure convergence of the sample-average common rate `saaCommonRate` to the conditional
average common rate `condAvgCommonRate` as `M → ∞` for i.i.d. channel ensembles. -/
theorem saaCommonRate_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N K : ℕ} (σ2 : ℝ)
    (H : ℕ → Ω → ChannelEnsemble N K)
    (hindep : Pairwise fun m₁ m₂ => IndepFun (H m₁) (H m₂) μ)
    (hid : ∀ m, IdentDistrib (H m) (H 0) μ μ)
    (hmeas : ∀ m, Measurable (H m))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K)
    (hint : Integrable (fun ω => commonRate σ2 (H 0 ω k) p F) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ => saaCommonRate σ2 (fun m : Fin M => H m ω) p F k)
      atTop (𝓝 (condAvgCommonRate σ2 (fun j => μ.map fun ω => H 0 ω j) p F k)) := by
  let φ : ChannelEnsemble N K → ℝ := fun h => commonRate σ2 (h k) p F
  have hφ : Measurable φ := (measurable_commonRate σ2 p F).comp (measurable_pi_apply k)
  let X : ℕ → Ω → ℝ := fun m ω => φ (H m ω)
  have hsl : ∀ᵐ ω ∂μ,
      Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ Finset.range M, X m ω) atTop (𝓝 (∫ ω, X 0 ω ∂μ)) :=
    strong_law_ae X hint (fun m₁ m₂ hm => (hindep hm).comp hφ hφ) (fun m => (hid m).comp hφ)
  have hlim : ∫ ω, X 0 ω ∂μ =
      condAvgCommonRate σ2 (fun j => μ.map fun ω => H 0 ω j) p F k := by
    rw [condAvgCommonRate_def,
      integral_map (φ := fun ω => H 0 ω k) ((measurable_pi_apply k).comp (hmeas 0)).aemeasurable
        (measurable_commonRate σ2 p F).aestronglyMeasurable]
  filter_upwards [hsl] with ω hω
  rw [hlim] at hω
  simpa only [X, φ, avg_range_eq_saaCommonRate] using hω

/-- Almost-sure convergence of the sample-average private rate `saaPrivateRate` to the conditional
average private rate `condAvgPrivateRate` as `M → ∞` for i.i.d. channel ensembles. -/
theorem saaPrivateRate_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N K : ℕ} (σ2 : ℝ)
    (H : ℕ → Ω → ChannelEnsemble N K)
    (hindep : Pairwise fun m₁ m₂ => IndepFun (H m₁) (H m₂) μ)
    (hid : ∀ m, IdentDistrib (H m) (H 0) μ μ)
    (hmeas : ∀ m, Measurable (H m))
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K)
    (hint : Integrable (fun ω => privateRate σ2 (H 0 ω k) p F k) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ => saaPrivateRate σ2 (fun m : Fin M => H m ω) p F k)
      atTop (𝓝 (condAvgPrivateRate σ2 (fun j => μ.map fun ω => H 0 ω j) p F k)) := by
  let φ : ChannelEnsemble N K → ℝ := fun h => privateRate σ2 (h k) p F k
  have hφ : Measurable φ := (measurable_privateRate σ2 p F k).comp (measurable_pi_apply k)
  let X : ℕ → Ω → ℝ := fun m ω => φ (H m ω)
  have hsl : ∀ᵐ ω ∂μ,
      Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ m ∈ Finset.range M, X m ω) atTop (𝓝 (∫ ω, X 0 ω ∂μ)) :=
    strong_law_ae X hint (fun m₁ m₂ hm => (hindep hm).comp hφ hφ) (fun m => (hid m).comp hφ)
  have hlim : ∫ ω, X 0 ω ∂μ =
      condAvgPrivateRate σ2 (fun j => μ.map fun ω => H 0 ω j) p F k := by
    rw [condAvgPrivateRate_def,
      integral_map (φ := fun ω => H 0 ω k) ((measurable_pi_apply k).comp (hmeas 0)).aemeasurable
        (measurable_privateRate σ2 p F k).aestronglyMeasurable]
  filter_upwards [hsl] with ω hω
  rw [hlim] at hω
  simpa only [X, φ, avg_range_eq_saaPrivateRate] using hω

/-- Simultaneous almost-sure convergence of the sample-average WASR `saaWASR` across all `K` users
to `wasr` as `M → ∞` for i.i.d. channel ensembles. -/
theorem saaWASR_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N K : ℕ} (σ2 : ℝ) (u : Fin K → ℝ)
    (H : ℕ → Ω → ChannelEnsemble N K)
    (hindep : Pairwise fun m₁ m₂ => IndepFun (H m₁) (H m₂) μ)
    (hid : ∀ m, IdentDistrib (H m) (H 0) μ μ)
    (hmeas : ∀ m, Measurable (H m))
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K)
    (hint : ∀ k, Integrable (fun ω => privateRate σ2 (H 0 ω k) p F k) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ => saaWASR σ2 u (fun m : Fin M => H m ω) p F c)
      atTop (𝓝 (wasr σ2 u (fun j => μ.map fun ω => H 0 ω j) p F c)) := by
  have hall : ∀ᵐ ω ∂μ, ∀ k : Fin K,
      Tendsto (fun M : ℕ => saaPrivateRate σ2 (fun m : Fin M => H m ω) p F k)
        atTop (𝓝 (condAvgPrivateRate σ2 (fun j => μ.map fun ω => H 0 ω j) p F k)) :=
    ae_all_iff.2 fun k => saaPrivateRate_tendsto_ae σ2 H hindep hid hmeas p F k (hint k)
  filter_upwards [hall] with ω hω
  exact tendsto_saaWASR_of_forall_tendsto σ2 u (fun j => μ.map fun ω => H 0 ω j)
    (fun m => H m ω) p F c hω

/-- Canonical i.i.d. product-measure almost-sure convergence of `saaWASR` to `wasr` over
`Measure.infinitePi fun _ : ℕ => Q`. -/
theorem saaWASR_tendsto_infinitePi_ae {N K : ℕ} (σ2 : ℝ) (u : Fin K → ℝ)
    (Q : Measure (ChannelEnsemble N K)) [IsProbabilityMeasure Q]
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K)
    (hint : ∀ k, Integrable (fun h : ChannelEnsemble N K => privateRate σ2 (h k) p F k) Q) :
    ∀ᵐ H ∂(Measure.infinitePi fun _ : ℕ => Q),
      Tendsto (fun M : ℕ => saaWASR σ2 u (fun m : Fin M => H m) p F c)
        atTop (𝓝 (wasr σ2 u (fun j => Q.map fun h => h j) p F c)) := by
  have hk : ∀ k : Fin K, ∀ᵐ H ∂(Measure.infinitePi fun _ : ℕ => Q),
      Tendsto (fun M : ℕ => saaPrivateRate σ2 (fun m : Fin M => H m) p F k)
        atTop (𝓝 (condAvgPrivateRate σ2 (fun j => Q.map fun h => h j) p F k)) := by
    intro k
    have hsl := TauCeti.Probability.strong_law_ae_infinitePi Q (hint k)
    have hlim : ∫ h : ChannelEnsemble N K, privateRate σ2 (h k) p F k ∂Q =
        condAvgPrivateRate σ2 (fun j => Q.map fun h => h j) p F k := by
      rw [condAvgPrivateRate_def,
        integral_map (φ := fun h : ChannelEnsemble N K => h k)
          (measurable_pi_apply k).aemeasurable
          (measurable_privateRate σ2 p F k).aestronglyMeasurable]
    filter_upwards [hsl] with H hH
    rw [hlim] at hH
    simpa only [avg_range_eq_saaPrivateRate] using hH
  filter_upwards [ae_all_iff.2 hk] with H hH
  exact tendsto_saaWASR_of_forall_tendsto σ2 u (fun j => Q.map fun h => h j) H p F c hH

/-- Product-law specialization of `saaWASR_tendsto_infinitePi_ae` when `Q = Measure.pi condLaw`
is the independent product of user channel laws `condLaw`. -/
theorem saaWASR_tendsto_infinitePi_pi_ae {N K : ℕ} (σ2 : ℝ) (u : Fin K → ℝ)
    (condLaw : Fin K → Measure (EuclideanSpace ℂ (Fin N)))
    [∀ k, IsProbabilityMeasure (condLaw k)]
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K)
    (hint : ∀ k, Integrable (fun h : ChannelEnsemble N K => privateRate σ2 (h k) p F k)
      (Measure.pi condLaw)) :
    ∀ᵐ H ∂(Measure.infinitePi fun _ : ℕ => Measure.pi condLaw),
      Tendsto (fun M : ℕ => saaWASR σ2 u (fun m : Fin M => H m) p F c)
        atTop (𝓝 (wasr σ2 u condLaw p F c)) := by
  have hmap : (fun j : Fin K => (Measure.pi condLaw).map fun h : ChannelEnsemble N K => h j) =
      condLaw := funext fun j => (measurePreserving_eval condLaw j).map_eq
  simpa only [hmap] using
    saaWASR_tendsto_infinitePi_ae σ2 u (Measure.pi condLaw) p F c hint

/-- Second-moment corollary of `saaCommonRate_tendsto_ae` under finite second moments
`𝔼[‖H_k‖^2] < ∞`, positive noise variance `σ2 > 0`, feasible power allocation `p`, and
unit-modulus RIS precoder `F`. -/
theorem saaCommonRate_tendsto_ae_of_secondMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (H : ℕ → Ω → ChannelEnsemble N K)
    (hindep : Pairwise fun m₁ m₂ => IndepFun (H m₁) (H m₂) μ)
    (hid : ∀ m, IdentDistrib (H m) (H 0) μ μ)
    (hmeas : ∀ m, Measurable (H m))
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K)
    (hmom : Integrable (fun ω => ‖H 0 ω k‖ ^ 2) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ => saaCommonRate σ2 (fun m : Fin M => H m ω) p F k)
      atTop (𝓝 (condAvgCommonRate σ2 (fun j => μ.map fun ω => H 0 ω j) p F k)) :=
  saaCommonRate_tendsto_ae σ2 H hindep hid hmeas p F k
    (integrable_commonRate_of_secondMoment hσ hp hF
      ((measurable_pi_apply k).comp (hmeas 0)).aemeasurable hmom)

/-- Second-moment corollary of `saaPrivateRate_tendsto_ae` under finite second moments
`𝔼[‖H_k‖^2] < ∞`, positive noise variance `σ2 > 0`, feasible power allocation `p`, and
unit-modulus RIS precoder `F`. -/
theorem saaPrivateRate_tendsto_ae_of_secondMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (H : ℕ → Ω → ChannelEnsemble N K)
    (hindep : Pairwise fun m₁ m₂ => IndepFun (H m₁) (H m₂) μ)
    (hid : ∀ m, IdentDistrib (H m) (H 0) μ μ)
    (hmeas : ∀ m, Measurable (H m))
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K)
    (hmom : Integrable (fun ω => ‖H 0 ω k‖ ^ 2) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ => saaPrivateRate σ2 (fun m : Fin M => H m ω) p F k)
      atTop (𝓝 (condAvgPrivateRate σ2 (fun j => μ.map fun ω => H 0 ω j) p F k)) :=
  saaPrivateRate_tendsto_ae σ2 H hindep hid hmeas p F k
    (integrable_privateRate_of_secondMoment hσ hp hF
      ((measurable_pi_apply k).comp (hmeas 0)).aemeasurable hmom k)

/-- Second-moment corollary of `saaWASR_tendsto_ae` under finite second moments `𝔼[‖H_k‖^2] < ∞`
for all users, positive noise variance `σ2 > 0`, feasible power allocation `p`, and unit-modulus
RIS precoder `F`. -/
theorem saaWASR_tendsto_ae_of_secondMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2) (u : Fin K → ℝ)
    (H : ℕ → Ω → ChannelEnsemble N K)
    (hindep : Pairwise fun m₁ m₂ => IndepFun (H m₁) (H m₂) μ)
    (hid : ∀ m, IdentDistrib (H m) (H 0) μ μ)
    (hmeas : ∀ m, Measurable (H m))
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (c : CommonRateAllocation K)
    (hmom : ∀ k, Integrable (fun ω => ‖H 0 ω k‖ ^ 2) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ => saaWASR σ2 u (fun m : Fin M => H m ω) p F c)
      atTop (𝓝 (wasr σ2 u (fun j => μ.map fun ω => H 0 ω j) p F c)) :=
  saaWASR_tendsto_ae σ2 u H hindep hid hmeas p F c fun k =>
    integrable_privateRate_of_secondMoment hσ hp hF
      ((measurable_pi_apply k).comp (hmeas 0)).aemeasurable (hmom k) k

/-- Second-moment corollary of `saaWASR_tendsto_infinitePi_ae` under finite second moments
`𝔼[‖h_k‖^2] < ∞` for all users, positive noise variance `σ2 > 0`, feasible power allocation `p`,
and unit-modulus RIS precoder `F`. -/
theorem saaWASR_tendsto_infinitePi_ae_of_secondMoment {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (u : Fin K → ℝ) (Q : Measure (ChannelEnsemble N K)) [IsProbabilityMeasure Q]
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (c : CommonRateAllocation K)
    (hmom : ∀ k, Integrable (fun h : ChannelEnsemble N K => ‖h k‖ ^ 2) Q) :
    ∀ᵐ H ∂(Measure.infinitePi fun _ : ℕ => Q),
      Tendsto (fun M : ℕ => saaWASR σ2 u (fun m : Fin M => H m) p F c)
        atTop (𝓝 (wasr σ2 u (fun j => Q.map fun h => h j) p F c)) :=
  saaWASR_tendsto_infinitePi_ae σ2 u Q p F c fun k =>
    integrable_privateRate_of_secondMoment hσ hp hF (measurable_pi_apply k).aemeasurable
      (hmom k) k

/-- Almost-sure SAA convergence of `saaCommonRate` over i.i.d. estimation error draws `E` to
`condAvgCommonRate` under `condChannelLaw errLaw hHat`. -/
theorem saaCommonRate_tendsto_condChannelLaw_ae {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (errLaw : Measure (ChannelEnsemble N K)) [IsProbabilityMeasure errLaw]
    (herr_mom : ∀ k, Integrable (fun e : ChannelEnsemble N K => ‖e k‖ ^ 2) errLaw)
    (hHat : ChannelEnsemble N K) {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K) :
    ∀ᵐ E ∂(Measure.infinitePi fun _ : ℕ => errLaw),
      Tendsto
        (fun M : ℕ => saaCommonRate σ2 (fun m : Fin M => fun j => hHat j + E m j) p F k)
        atTop (𝓝 (condAvgCommonRate σ2 (condChannelLaw errLaw hHat) p F k)) := by
  have hmeas : Measurable (fun e : ChannelEnsemble N K => hHat k + e k) :=
    (measurable_const_add (hHat k)).comp (measurable_pi_apply k)
  have hint_cond : Integrable (fun h_k => commonRate σ2 h_k p F) (condChannelLaw errLaw hHat k) :=
    integrable_commonRate_of_secondMoment hσ hp hF aemeasurable_id
      (integrable_sq_condChannelLaw errLaw herr_mom hHat k)
  have hint_err : Integrable (fun e : ChannelEnsemble N K => commonRate σ2 (hHat k + e k) p F)
      errLaw := by
    rw [condChannelLaw_def] at hint_cond
    exact (integrable_map_measure (measurable_commonRate σ2 p F).aestronglyMeasurable
      hmeas.aemeasurable).mp hint_cond
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi errLaw hint_err
  filter_upwards [hsl] with E hE
  rw [← condAvgCommonRate_condChannelLaw_eq] at hE
  simpa only [avg_range_eq_saaCommonRate σ2 (fun m j => hHat j + E m j) p F k] using hE

/-- Almost-sure SAA convergence of `saaPrivateRate` over i.i.d. estimation error draws `E` to
`condAvgPrivateRate` under `condChannelLaw errLaw hHat`. -/
theorem saaPrivateRate_tendsto_condChannelLaw_ae {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (errLaw : Measure (ChannelEnsemble N K)) [IsProbabilityMeasure errLaw]
    (herr_mom : ∀ k, Integrable (fun e : ChannelEnsemble N K => ‖e k‖ ^ 2) errLaw)
    (hHat : ChannelEnsemble N K) {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K) :
    ∀ᵐ E ∂(Measure.infinitePi fun _ : ℕ => errLaw),
      Tendsto
        (fun M : ℕ => saaPrivateRate σ2 (fun m : Fin M => fun j => hHat j + E m j) p F k)
        atTop (𝓝 (condAvgPrivateRate σ2 (condChannelLaw errLaw hHat) p F k)) := by
  have hmeas : Measurable (fun e : ChannelEnsemble N K => hHat k + e k) :=
    (measurable_const_add (hHat k)).comp (measurable_pi_apply k)
  have hint_cond :
      Integrable (fun h_k => privateRate σ2 h_k p F k) (condChannelLaw errLaw hHat k) :=
    integrable_privateRate_of_secondMoment hσ hp hF aemeasurable_id
      (integrable_sq_condChannelLaw errLaw herr_mom hHat k) k
  have hint_err :
      Integrable (fun e : ChannelEnsemble N K => privateRate σ2 (hHat k + e k) p F k) errLaw := by
    rw [condChannelLaw_def] at hint_cond
    exact (integrable_map_measure (measurable_privateRate σ2 p F k).aestronglyMeasurable
      hmeas.aemeasurable).mp hint_cond
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi errLaw hint_err
  filter_upwards [hsl] with E hE
  rw [← condAvgPrivateRate_condChannelLaw_eq] at hE
  simpa only [avg_range_eq_saaPrivateRate σ2 (fun m j => hHat j + E m j) p F k] using hE

/-- Almost-sure SAA convergence of `saaWASR` over i.i.d. estimation error draws `E` to the Problem
`(P1)` objective `wasr` under `condChannelLaw errLaw hHat`. -/
theorem saaWASR_tendsto_condChannelLaw_ae {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (u : Fin K → ℝ) (errLaw : Measure (ChannelEnsemble N K)) [IsProbabilityMeasure errLaw]
    (herr_mom : ∀ k, Integrable (fun e : ChannelEnsemble N K => ‖e k‖ ^ 2) errLaw)
    (hHat : ChannelEnsemble N K) {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (c : CommonRateAllocation K) :
    ∀ᵐ E ∂(Measure.infinitePi fun _ : ℕ => errLaw),
      Tendsto
        (fun M : ℕ => saaWASR σ2 u (fun m : Fin M => fun j => hHat j + E m j) p F c)
        atTop (𝓝 (wasr σ2 u (condChannelLaw errLaw hHat) p F c)) := by
  have hall : ∀ᵐ E ∂(Measure.infinitePi fun _ : ℕ => errLaw), ∀ k : Fin K,
      Tendsto
        (fun M : ℕ => saaPrivateRate σ2 (fun m : Fin M => fun j => hHat j + E m j) p F k)
        atTop (𝓝 (condAvgPrivateRate σ2 (condChannelLaw errLaw hHat) p F k)) :=
    ae_all_iff.2 fun k => saaPrivateRate_tendsto_condChannelLaw_ae hσ errLaw herr_mom hHat hp hF k
  filter_upwards [hall] with E hE
  exact tendsto_saaWASR_of_forall_tendsto σ2 u (condChannelLaw errLaw hHat)
    (fun m j => hHat j + E m j) p F c hE

/-- CSCG specialization of `saaWASR_tendsto_condChannelLaw_ae` under
`errLaw = cscgChannelLaw N σ_err2`. -/
theorem saaWASR_tendsto_cscg_ae {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2) (u : Fin K → ℝ)
    (σ_err2 : Fin K → ℝ) (hHat : ChannelEnsemble N K)
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (c : CommonRateAllocation K) :
    let : IsProbabilityMeasure (cscgChannelLaw N σ_err2) :=
      isProbabilityMeasure_cscgChannelLaw N σ_err2
    ∀ᵐ E ∂(Measure.infinitePi fun _ : ℕ => cscgChannelLaw N σ_err2),
      Tendsto
        (fun M : ℕ => saaWASR σ2 u (fun m : Fin M => fun j => hHat j + E m j) p F c)
        atTop (𝓝 (wasr σ2 u (condChannelLaw (cscgChannelLaw N σ_err2) hHat) p F c)) := by
  have : IsProbabilityMeasure (cscgChannelLaw N σ_err2) :=
    isProbabilityMeasure_cscgChannelLaw N σ_err2
  exact saaWASR_tendsto_condChannelLaw_ae hσ u (cscgChannelLaw N σ_err2)
    (integrable_cscgChannelLaw_sq N σ_err2) hHat hp hF c

/-- Product-space imperfect-CSI bridge: for `(ImperfectCSIModel.ofProd N K estLaw errLaw).measure`
almost every realization `ω`, the empirical `saaWASR` over i.i.d. error draws `E` converges almost
surely to `∑ k, u k * (avgPrivateRate csi σ2 p F k ω + c.rate k)`. -/
theorem saaWASR_tendsto_condExp_ofProd_ae {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (u : Fin K → ℝ) (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    (herr_mom : ∀ k, Integrable (fun e => ‖e k‖ ^ 2) errLaw)
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (c : CommonRateAllocation K) :
    ∀ᵐ ω ∂(ImperfectCSIModel.ofProd N K estLaw errLaw).measure,
      ∀ᵐ E ∂(Measure.infinitePi fun _ : ℕ => errLaw),
        Tendsto
          (fun M : ℕ => saaWASR σ2 u (fun m : Fin M => fun j => ω.1 j + E m j) p F c)
          atTop
          (𝓝 (∑ k : Fin K, u k *
            (avgPrivateRate (ImperfectCSIModel.ofProd N K estLaw errLaw) σ2 p F k ω +
              c.rate k))) := by
  have hpriv : ∀ k : Fin K,
      avgPrivateRate (ImperfectCSIModel.ofProd N K estLaw errLaw) σ2 p F k
        =ᵐ[(ImperfectCSIModel.ofProd N K estLaw errLaw).measure]
        fun ω => condAvgPrivateRate σ2 (condChannelLaw errLaw ω.1) p F k :=
    fun k => avgPrivateRate_ofProd_ae hσ estLaw errLaw hest_mom herr_mom hp hF k
  filter_upwards [ae_all_iff.2 hpriv] with ω hω
  have heq : (∑ k : Fin K, u k *
      (avgPrivateRate (ImperfectCSIModel.ofProd N K estLaw errLaw) σ2 p F k ω + c.rate k)) =
      wasr σ2 u (condChannelLaw errLaw ω.1) p F c := by
    rw [wasr_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hω k]
  rw [heq]
  exact saaWASR_tendsto_condChannelLaw_ae hσ u errLaw herr_mom ω.1 hp hF c

/-! ### Deterministic SAA Problem (P2), Continuity, Compactness, and Global Attainment -/

/-- Feasibility predicate for the deterministic SAA optimization problem `(P2)` over `M`
channel realizations:
- common-stream decoding constraint `c.total ≤ saaCommonRate σ2 h p F k` for every user `k`;
- per-user QoS rate constraint `R_th k ≤ c.rate k + saaPrivateRate σ2 h p F k` for every `k`;
- nonnegativity `c.IsNonneg`;
- transmit power budget feasibility `p.IsFeasible P_t`;
- elementwise unit-modulus RIS precoder constraint `F.IsUnitModulus`. -/
def IsP2Feasible {N K M : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K)
    (c : CommonRateAllocation K) : Prop :=
  (∀ k : Fin K, c.total ≤ saaCommonRate σ2 h p F k) ∧
  (∀ k : Fin K, R_th k ≤ c.rate k + saaPrivateRate σ2 h p F k) ∧
  c.IsNonneg ∧
  p.IsFeasible P_t ∧
  F.IsUnitModulus

/-- Definitional equality for `IsP2Feasible`. -/
theorem isP2Feasible_def {N K M : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K)
    (c : CommonRateAllocation K) :
    IsP2Feasible σ2 P_t R_th h p F c =
      ((∀ k : Fin K, c.total ≤ saaCommonRate σ2 h p F k) ∧
       (∀ k : Fin K, R_th k ≤ c.rate k + saaPrivateRate σ2 h p F k) ∧
       c.IsNonneg ∧
       p.IsFeasible P_t ∧
       F.IsUnitModulus) := rfl

/-- Logical equivalence unfolding `IsP2Feasible`. -/
@[simp]
theorem isP2Feasible_iff {N K M : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) (p : PowerAllocation K) (F : RISPrecoder N K)
    (c : CommonRateAllocation K) :
    IsP2Feasible σ2 P_t R_th h p F c ↔
      (∀ k : Fin K, c.total ≤ saaCommonRate σ2 h p F k) ∧
      (∀ k : Fin K, R_th k ≤ c.rate k + saaPrivateRate σ2 h p F k) ∧
      c.IsNonneg ∧
      p.IsFeasible P_t ∧
      F.IsUnitModulus := Iff.rfl

/-- Feasible decision-variable set `{(p, F, c) | IsP2Feasible σ2 P_t R_th h p F c}` for Problem
`(P2)`. -/
def p2FeasibleSet {N K M : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) :
    Set (PowerAllocation K × RISPrecoder N K × CommonRateAllocation K) :=
  {q | IsP2Feasible σ2 P_t R_th h q.1 q.2.1 q.2.2}

/-- Membership characterization of `p2FeasibleSet`. -/
@[simp]
theorem mem_p2FeasibleSet_iff {N K M : ℕ} (σ2 P_t : ℝ) (R_th : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K)
    (q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K) :
    q ∈ p2FeasibleSet σ2 P_t R_th h ↔
      IsP2Feasible σ2 P_t R_th h q.1 q.2.1 q.2.2 := Iff.rfl

/-- Optimal value `sup_{(p, F, c) ∈ p2FeasibleSet} saaWASR σ2 u h p F c` of Problem `(P2)`. -/
def p2OptimalValue {N K M : ℕ} (σ2 P_t : ℝ) (u R_th : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) : ℝ :=
  sSup ((fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
    saaWASR σ2 u h q.1 q.2.1 q.2.2) '' p2FeasibleSet σ2 P_t R_th h)

/-- Definitional equality for `p2OptimalValue`. -/
theorem p2OptimalValue_def {N K M : ℕ} (σ2 P_t : ℝ) (u R_th : Fin K → ℝ)
    (h : Fin M → ChannelEnsemble N K) :
    p2OptimalValue σ2 P_t u R_th h =
      sSup ((fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
        saaWASR σ2 u h q.1 q.2.1 q.2.2) '' p2FeasibleSet σ2 P_t R_th h) := rfl

/-- Boundedness above of the sample-average WASR objective image on `p2FeasibleSet`. -/
theorem bddAbove_saaWASR_on_p2FeasibleSet {N K M : ℕ} {σ2 P_t : ℝ} {u R_th : Fin K → ℝ}
    (hσ : 0 < σ2) (hu : ∀ k, 0 ≤ u k) (h : Fin M → ChannelEnsemble N K) :
    BddAbove ((fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
      saaWASR σ2 u h q.1 q.2.1 q.2.2) '' p2FeasibleSet σ2 P_t R_th h) := by
  refine ⟨∑ k : Fin K, 2 * u k *
    ((∑ m : Fin M, Real.logb 2 (1 + P_t * N * ‖h m k‖ ^ 2 / σ2)) / M), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [mem_p2FeasibleSet_iff, isP2Feasible_iff] at hq
  exact saaWASR_le_upperBound hσ hu h hq.2.2.2.1 hq.2.2.2.2 hq.2.2.1 hq.1

/-- Every feasible point `(p, F, c) ∈ p2FeasibleSet` achieves sample-average WASR at most
`p2OptimalValue`. -/
theorem saaWASR_le_p2OptimalValue {N K M : ℕ} {σ2 P_t : ℝ} {u R_th : Fin K → ℝ}
    (hσ : 0 < σ2) (hu : ∀ k, 0 ≤ u k) (h : Fin M → ChannelEnsemble N K)
    {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K}
    (hq : q ∈ p2FeasibleSet σ2 P_t R_th h) :
    saaWASR σ2 u h q.1 q.2.1 q.2.2 ≤ p2OptimalValue σ2 P_t u R_th h := by
  rw [p2OptimalValue_def]
  exact le_csSup (bddAbove_saaWASR_on_p2FeasibleSet hσ hu h) ⟨q, hq, rfl⟩

private lemma continuous_finset_sum_local {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_finset_sum_local {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (t : Set α)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `(p, F) ↦ saaCommonRate σ2 h p F k` on the nonnegative power orthant of
`PowerAllocation K × RISPrecoder N K`. -/
theorem continuousOn_saaCommonRate {N K M : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h : Fin M → ChannelEnsemble N K) (k : Fin K) :
    ContinuousOn
      (fun q : PowerAllocation K × RISPrecoder N K => saaCommonRate σ2 h q.1 q.2 k)
      {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} := by
  simp_rw [saaCommonRate_def]
  exact (continuousOn_finset_sum_local Finset.univ
    (fun m (q : PowerAllocation K × RISPrecoder N K) => commonRate σ2 (h m k) q.1 q.2)
    {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j}
    fun m _ => continuous_commonRate hσ (h m k)).div_const (M : ℝ)

/-- Continuity of `(p, F) ↦ saaPrivateRate σ2 h p F k` on the nonnegative power orthant of
`PowerAllocation K × RISPrecoder N K`. -/
theorem continuousOn_saaPrivateRate {N K M : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (h : Fin M → ChannelEnsemble N K) (k : Fin K) :
    ContinuousOn
      (fun q : PowerAllocation K × RISPrecoder N K => saaPrivateRate σ2 h q.1 q.2 k)
      {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} := by
  simp_rw [saaPrivateRate_def]
  exact (continuousOn_finset_sum_local Finset.univ
    (fun m (q : PowerAllocation K × RISPrecoder N K) => privateRate σ2 (h m k) q.1 q.2 k)
    {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j}
    fun m _ => continuous_privateRate hσ (h m k) k).div_const (M : ℝ)

private lemma continuous_fst_fst {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] : Continuous (fun q : A × B × C => q.1) :=
  continuous_fst

private lemma continuous_snd_snd {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] : Continuous (fun q : A × B × C => q.2.2) :=
  continuous_snd.comp continuous_snd

private lemma continuousOn_proj12_comp {N K : ℕ}
    {g : PowerAllocation K × RISPrecoder N K → ℝ}
    (hg : ContinuousOn g {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j}) :
    ContinuousOn
      (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
        g (q.1, q.2.1))
      {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} :=
  hg.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
    fun _ hq => hq

private lemma continuousOn_saaWASR_term {N K M : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (u : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K) (k : Fin K) :
    ContinuousOn
      (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
        u k * (saaPrivateRate σ2 h q.1 q.2.1 k + q.2.2.rate k))
      {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} := by
  have hpriv : ContinuousOn
      (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
        saaPrivateRate σ2 h q.1 q.2.1 k)
      {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} :=
    continuousOn_proj12_comp (continuousOn_saaPrivateRate hσ h k)
  have hrate : ContinuousOn
      (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K => q.2.2.rate k)
      {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} :=
    ((CommonRateAllocation.continuous_rate k).comp continuous_snd_snd).continuousOn
  exact (hpriv.add hrate).const_mul (u k)

/-- Continuity of `(p, F, c) ↦ saaWASR σ2 u h p F c` on the nonnegative power orthant of
`PowerAllocation K × RISPrecoder N K × CommonRateAllocation K`. -/
theorem continuousOn_saaWASR {N K M : ℕ} {σ2 : ℝ} (hσ : 0 < σ2)
    (u : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K) :
    ContinuousOn
      (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
        saaWASR σ2 u h q.1 q.2.1 q.2.2)
      {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} := by
  simp_rw [saaWASR_def]
  exact continuousOn_finset_sum_local Finset.univ
    (fun k (q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K) =>
      u k * (saaPrivateRate σ2 h q.1 q.2.1 k + q.2.2.rate k))
    {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j}
    fun k _ => continuousOn_saaWASR_term hσ u h k

private lemma isClosed_nonnegPower_inter_le {N K : ℕ}
    {f g : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K → ℝ}
    (hf : ContinuousOn f {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j})
    (hg : ContinuousOn g {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j}) :
    IsClosed
      ({q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K |
        0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} ∩ {q | f q ≤ g q}) := by
  have hp_comm : Continuous
      (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K => q.1.common) :=
    PowerAllocation.continuous_common.comp continuous_fst_fst
  have hp_priv : ∀ j : Fin K, Continuous
      (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K => q.1.priv j) :=
    fun j => (PowerAllocation.continuous_priv j).comp continuous_fst_fst
  have hS : IsClosed
      {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K |
        0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} := by
    have hEq :
        {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K |
          0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} =
        {q | 0 ≤ q.1.common} ∩ ⋂ j : Fin K, {q | 0 ≤ q.1.priv j} := by
      ext q
      simp
    rw [hEq]
    exact (isClosed_le continuous_const hp_comm).inter
      (isClosed_iInter fun j => isClosed_le continuous_const (hp_priv j))
  have hsub_eq :
      ({q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K |
        0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} ∩ {q | f q ≤ g q}) =
      ({q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K |
        0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} ∩
       (fun q => g q - f q) ⁻¹' Set.Ici 0) := by
    ext q
    simp [sub_nonneg]
  rw [hsub_eq]
  exact (hg.sub hf).preimage_isClosed_of_isClosed hS isClosed_Ici

/-- Closedness of the Problem `(P2)` feasible set `p2FeasibleSet σ2 P_t R_th h` for positive
noise variance `σ2 > 0`. -/
theorem isClosed_p2FeasibleSet {N K M : ℕ} {σ2 : ℝ} (hσ : 0 < σ2) (P_t : ℝ)
    (R_th : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K) :
    IsClosed (p2FeasibleSet σ2 P_t R_th h) := by
  have hp_comm : Continuous
      (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K => q.1.common) :=
    PowerAllocation.continuous_common.comp continuous_fst_fst
  have hp_priv : ∀ j : Fin K, Continuous
      (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K => q.1.priv j) :=
    fun j => (PowerAllocation.continuous_priv j).comp continuous_fst_fst
  have hc_rate : ∀ k : Fin K, Continuous
      (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K => q.2.2.rate k) :=
    fun k => (CommonRateAllocation.continuous_rate k).comp continuous_snd_snd
  have hc_tot : Continuous
      (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K => q.2.2.total) :=
    CommonRateAllocation.continuous_total.comp continuous_snd_snd
  have hC₁ : ∀ k : Fin K, IsClosed
      ({q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K |
        0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} ∩
       {q | q.2.2.total ≤ saaCommonRate σ2 h q.1 q.2.1 k}) := fun k =>
    isClosed_nonnegPower_inter_le hc_tot.continuousOn
      (continuousOn_proj12_comp (continuousOn_saaCommonRate hσ h k))
  have hC₂ : ∀ k : Fin K, IsClosed
      ({q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K |
        0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} ∩
       {q | R_th k ≤ q.2.2.rate k + saaPrivateRate σ2 h q.1 q.2.1 k}) := by
    intro k
    have hpriv : ContinuousOn
        (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
          saaPrivateRate σ2 h q.1 q.2.1 k)
        {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} :=
      continuousOn_proj12_comp (continuousOn_saaPrivateRate hσ h k)
    exact isClosed_nonnegPower_inter_le continuous_const.continuousOn
      ((hc_rate k).continuousOn.add hpriv)
  have hCc : IsClosed
      {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K | q.2.2.IsNonneg} := by
    have hEq :
        {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K | q.2.2.IsNonneg} =
        ⋂ k : Fin K, {q | 0 ≤ q.2.2.rate k} := by
      ext q
      simp [CommonRateAllocation.isNonneg_iff]
    rw [hEq]
    exact isClosed_iInter fun k => isClosed_le continuous_const (hc_rate k)
  have hCp : IsClosed
      {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K | q.1.IsFeasible P_t} := by
    have hEq :
        {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K | q.1.IsFeasible P_t} =
        {q | 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} ∩
          {q | q.1.common + ∑ k : Fin K, q.1.priv k ≤ P_t} := by
      ext q
      simp only [PowerAllocation.isFeasible_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [hEq]
    exact isClosed_nonnegPower_inter_le
      (hp_comm.add (continuous_finset_sum_local Finset.univ
        (fun k (q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K) => q.1.priv k)
        fun k _ => hp_priv k)).continuousOn
      continuous_const.continuousOn
  have hCF : IsClosed
      {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K | q.2.1.IsUnitModulus} := by
    have hF_pi : Continuous
        (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
          RISPrecoder.homeomorphPi N K q.2.1) :=
      (RISPrecoder.homeomorphPi N K).continuous.comp (continuous_fst.comp continuous_snd)
    have hEq :
        {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K |
          q.2.1.IsUnitModulus} =
        (⋂ n : Fin N, {q | ‖(RISPrecoder.homeomorphPi N K q.2.1).1 n‖ ≤ 1}) ∩
          (⋂ k : Fin K, ⋂ n : Fin N, {q | ‖(RISPrecoder.homeomorphPi N K q.2.1).2 k n‖ ≤ 1}) := by
      ext q
      simp [RISPrecoder.isUnitModulus_iff]
    rw [hEq]
    refine (isClosed_iInter fun n => isClosed_le ?_ continuous_const).inter
      (isClosed_iInter fun k => isClosed_iInter fun n => isClosed_le ?_ continuous_const)
    · exact continuous_norm.comp ((continuous_apply n).comp (continuous_fst.comp hF_pi))
    · exact continuous_norm.comp
        ((continuous_apply n).comp ((continuous_apply k).comp (continuous_snd.comp hF_pi)))
  have hdecomp : p2FeasibleSet σ2 P_t R_th h =
      (⋂ k : Fin K,
        {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K |
          0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} ∩
        {q | q.2.2.total ≤ saaCommonRate σ2 h q.1 q.2.1 k}) ∩
      (⋂ k : Fin K,
        {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K |
          0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} ∩
        {q | R_th k ≤ q.2.2.rate k + saaPrivateRate σ2 h q.1 q.2.1 k}) ∩
      {q | q.2.2.IsNonneg} ∩ {q | q.1.IsFeasible P_t} ∩ {q | q.2.1.IsUnitModulus} := by
    ext q
    simp only [p2FeasibleSet, isP2Feasible_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      have hS_mem : 0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j := by
        rw [PowerAllocation.isFeasible_iff] at h4
        exact ⟨h4.1, h4.2.1⟩
      exact ⟨⟨⟨⟨fun k => ⟨hS_mem, h1 k⟩, fun k => ⟨hS_mem, h2 k⟩⟩, h3⟩, h4⟩, h5⟩
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      exact ⟨fun k => (h1 k).2, fun k => (h2 k).2, h3, h4, h5⟩
  rw [hdecomp]
  exact (((isClosed_iInter hC₁).inter (isClosed_iInter hC₂)).inter hCc).inter hCp |>.inter hCF

/-- Compactness of the Problem `(P2)` feasible set `p2FeasibleSet σ2 P_t R_th h` for positive
noise variance `σ2 > 0` and nonnegative power budget `P_t ≥ 0`. -/
theorem isCompact_p2FeasibleSet {N K M : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2) (hPt : 0 ≤ P_t)
    (R_th : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K) :
    IsCompact (p2FeasibleSet σ2 P_t R_th h) := by
  have hKc : ∃ Kc : Set (CommonRateAllocation K), IsCompact Kc ∧
      ∀ q ∈ p2FeasibleSet σ2 P_t R_th h, q.2.2 ∈ Kc := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · refine ⟨Set.univ, ?_, fun _ _ => Set.mem_univ _⟩
      exact Set.Subsingleton.isCompact fun a _ b _ =>
        CommonRateAllocation.ext (Subsingleton.elim a.rate b.rate)
    · let k₀ : Fin K := ⟨0, hK⟩
      let B : ℝ := (∑ m : Fin M, Real.logb 2 (1 + P_t * N * ‖h m k₀‖ ^ 2 / σ2)) / M
      have hB_nonneg : 0 ≤ B := by
        refine div_nonneg (Finset.sum_nonneg fun m _ => ?_) (Nat.cast_nonneg M)
        refine Real.logb_nonneg (by norm_num) ?_
        have hterm : 0 ≤ P_t * N * ‖h m k₀‖ ^ 2 / σ2 :=
          div_nonneg (mul_nonneg (mul_nonneg hPt (Nat.cast_nonneg N)) (sq_nonneg _)) hσ.le
        linarith
      let Kc : Set (CommonRateAllocation K) :=
        (CommonRateAllocation.homeomorphFun K) ⁻¹'
          (Set.univ.pi fun _ => Metric.closedBall (0 : ℝ) B)
      refine ⟨Kc, (CommonRateAllocation.homeomorphFun K).isCompact_preimage.mpr
        (isCompact_univ_pi fun _ => isCompact_closedBall 0 B), ?_⟩
      rintro ⟨p, F, c⟩ hq
      rw [mem_p2FeasibleSet_iff, isP2Feasible_iff] at hq
      rcases hq with ⟨hcomm, _hqos, hc_nonneg, hp_feas, hF_unit⟩
      simp only [Kc, Set.mem_preimage, CommonRateAllocation.coe_homeomorphFun,
        CommonRateAllocation.equivFun_apply, Set.mem_pi, Set.mem_univ,
        mem_closedBall_zero_iff, Real.norm_eq_abs, forall_true_left]
      intro k
      have hc_le_tot : c.rate k ≤ c.total := by
        rw [CommonRateAllocation.total_def]
        exact Finset.single_le_sum (fun j _ => hc_nonneg j) (Finset.mem_univ k)
      have hc_le_B : c.rate k ≤ B :=
        hc_le_tot.trans ((hcomm k₀).trans (saaCommonRate_le_upperBound hσ h hp_feas hF_unit k₀))
      exact abs_le.mpr ⟨by linarith [hc_nonneg k], hc_le_B⟩
  rcases hKc with ⟨Kc, hKc_compact, hKc_mem⟩
  let Kbox : Set (PowerAllocation K × RISPrecoder N K × CommonRateAllocation K) :=
    {p : PowerAllocation K | p.IsFeasible P_t} ×ˢ
      {F : RISPrecoder N K | F.IsUnitModulus} ×ˢ Kc
  have hKbox : IsCompact Kbox :=
    (isCompact_powerFeasibleSet P_t).prod ((isCompact_unitModulusSet N K).prod hKc_compact)
  have hsub : p2FeasibleSet σ2 P_t R_th h ⊆ Kbox := by
    intro q hq
    have hq' := hq
    rw [mem_p2FeasibleSet_iff, isP2Feasible_iff] at hq'
    exact ⟨hq'.2.2.2.1, hq'.2.2.2.2, hKc_mem q hq⟩
  exact hKbox.of_isClosed_subset (isClosed_p2FeasibleSet hσ P_t R_th h) hsub

/-- Global maximum attainment for Problem `(P2)`: whenever `p2FeasibleSet σ2 P_t R_th h` is
nonempty, `σ2 > 0`, and `P_t ≥ 0`, there exists a feasible triple `(p*, F*, c*)` maximizing
`saaWASR σ2 u h` over `p2FeasibleSet σ2 P_t R_th h`. -/
theorem exists_isMaxOn_p2FeasibleSet {N K M : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2) (hPt : 0 ≤ P_t)
    (u R_th : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K)
    (hne : (p2FeasibleSet σ2 P_t R_th h).Nonempty) :
    ∃ q ∈ p2FeasibleSet σ2 P_t R_th h,
      IsMaxOn (fun x : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
        saaWASR σ2 u h x.1 x.2.1 x.2.2) (p2FeasibleSet σ2 P_t R_th h) q := by
  have hsub : p2FeasibleSet σ2 P_t R_th h ⊆
      {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K |
        0 ≤ q.1.common ∧ ∀ j, 0 ≤ q.1.priv j} := by
    intro q hq
    rw [mem_p2FeasibleSet_iff, isP2Feasible_iff] at hq
    exact ⟨hq.2.2.2.1.1, hq.2.2.2.1.2.1⟩
  exact (isCompact_p2FeasibleSet hσ hPt R_th h).exists_isMaxOn hne
    ((continuousOn_saaWASR hσ u h).mono hsub)

/-- Attainment of `p2OptimalValue` at any global maximizer on `p2FeasibleSet`. -/
theorem p2OptimalValue_eq_saaWASR_of_isMaxOn {N K M : ℕ} (σ2 P_t : ℝ)
    (u R_th : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K)
    {q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K}
    (hq_mem : q ∈ p2FeasibleSet σ2 P_t R_th h)
    (hq_max : IsMaxOn (fun x : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
      saaWASR σ2 u h x.1 x.2.1 x.2.2) (p2FeasibleSet σ2 P_t R_th h) q) :
    p2OptimalValue σ2 P_t u R_th h = saaWASR σ2 u h q.1 q.2.1 q.2.2 := by
  rw [p2OptimalValue_def]
  refine IsGreatest.csSup_eq ⟨⟨q, hq_mem, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hq_max hx

private def basisVec2 (k : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm (fun n => if n = k then 1 else 0)

private lemma basisVec2_apply (k n : Fin 2) :
    basisVec2 k n = if n = k then 1 else 0 := rfl

private lemma basisVec2_inner (j k : Fin 2) :
    ⟪basisVec2 j, basisVec2 k⟫_ℂ = if j = k then 1 else 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [basisVec2_apply]
  fin_cases j <;> fin_cases k <;> norm_num

private lemma nondegenerate_p2_witness :
    ∃ (h : Fin 1 → ChannelEnsemble 2 2)
      (q : PowerAllocation 2 × RISPrecoder 2 2 × CommonRateAllocation 2),
      q ∈ p2FeasibleSet (1 : ℝ) (2 : ℝ) (fun _ => (1 / 2 : ℝ)) h ∧
      0 < saaWASR (1 : ℝ) (fun _ => (1 : ℝ)) h q.1 q.2.1 q.2.2 := by
  let h : Fin 1 → ChannelEnsemble 2 2 := fun _ => basisVec2
  let p : PowerAllocation 2 := ⟨0, fun _ => 1⟩
  let F : RISPrecoder 2 2 := ⟨basisVec2 0, basisVec2⟩
  let c : CommonRateAllocation 2 := ⟨fun _ => 0⟩
  have hpriv : ∀ k : Fin 2, saaPrivateRate (1 : ℝ) h p F k = 1 := by
    intro k
    rw [saaPrivateRate_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Nat.cast_one, div_one, privateRate_def, privateSINR_def, privateSignalPower_def,
      interfPrivatePower_def]
    have hself : ⟪h 0 k, F.priv k⟫_ℂ = 1 := by
      change ⟪basisVec2 k, basisVec2 k⟫_ℂ = 1
      rw [basisVec2_inner]
      simp
    have herase : ∑ j ∈ Finset.univ.erase k,
        p.priv j * Complex.normSq ⟪h 0 k, F.priv j⟫_ℂ = 0 := by
      change ∑ j ∈ Finset.univ.erase k,
        (1 : ℝ) * Complex.normSq ⟪basisVec2 k, basisVec2 j⟫_ℂ = 0
      fin_cases k <;> simp [basisVec2_inner]
    have hp1 : p.priv k = 1 := rfl
    rw [hself, herase, hp1, Complex.normSq_one]
    norm_num
  have hfeas : (p, F, c) ∈ p2FeasibleSet (1 : ℝ) (2 : ℝ) (fun _ => (1 / 2 : ℝ)) h := by
    rw [mem_p2FeasibleSet_iff, isP2Feasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k
      rw [CommonRateAllocation.total_def]
      simp only [c, Finset.sum_const_zero]
      exact saaCommonRate_nonneg zero_le_one h le_rfl (fun _ => zero_le_one) F k
    · intro k
      simp only [c, hpriv]
      norm_num
    · intro k
      simp [c]
    · refine ⟨le_rfl, fun _ => zero_le_one, ?_⟩
      simp [p]
    · refine ⟨fun n => ?_, fun k n => ?_⟩
      · change ‖basisVec2 0 n‖ ≤ 1
        rw [basisVec2_apply]
        fin_cases n <;> norm_num
      · change ‖basisVec2 k n‖ ≤ 1
        rw [basisVec2_apply]
        fin_cases k <;> fin_cases n <;> norm_num
  refine ⟨h, (p, F, c), hfeas, ?_⟩
  rw [saaWASR_def]
  simp [c, hpriv]

/-- Non-vacuity of Problem `(P2)` on a non-degenerate `2`-subarray, `2`-user, `1`-sample system
(`N = 2`, `K = 2`, `M = 1`, `σ^2 = 1`, `P_t = 2`, `u_k = 1`, `R_k^{th} = 1/2`): the feasible set
is nonempty, strictly positive WASR is achieved, and the global maximum is attained. -/
theorem exists_nondegenerate_p2Feasible :
    ∃ (h : Fin 1 → ChannelEnsemble 2 2)
      (q : PowerAllocation 2 × RISPrecoder 2 2 × CommonRateAllocation 2),
      q ∈ p2FeasibleSet (1 : ℝ) (2 : ℝ) (fun _ => (1 / 2 : ℝ)) h ∧
      0 < saaWASR (1 : ℝ) (fun _ => (1 : ℝ)) h q.1 q.2.1 q.2.2 ∧
      IsMaxOn (fun x : PowerAllocation 2 × RISPrecoder 2 2 × CommonRateAllocation 2 =>
        saaWASR (1 : ℝ) (fun _ => (1 : ℝ)) h x.1 x.2.1 x.2.2)
        (p2FeasibleSet (1 : ℝ) (2 : ℝ) (fun _ => (1 / 2 : ℝ)) h) q := by
  obtain ⟨h, q₀, hq₀_mem, hq₀_pos⟩ := nondegenerate_p2_witness
  obtain ⟨q, hq_mem, hq_max⟩ := exists_isMaxOn_p2FeasibleSet zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
    (fun _ => (1 : ℝ)) (fun _ => (1 / 2 : ℝ)) h ⟨q₀, hq₀_mem⟩
  exact ⟨h, q, hq_mem, hq₀_pos.trans_le (hq_max hq₀_mem), hq_max⟩

end

end Papers.arxiv_2307_12307
