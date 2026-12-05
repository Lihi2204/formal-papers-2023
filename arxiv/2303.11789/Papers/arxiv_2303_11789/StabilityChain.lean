module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Zhang, Tao Li, Yan Chen, Qianyuan
   Long, "Decentralized Online Learning for Random Inverse Problems Over Graphs",
   arXiv:2303.11789 (v12), https://arxiv.org/abs/2303.11789v12. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11789.DiffEqStability
public import Papers.arxiv_2303_11789.KeyLemmas
public import Papers.arxiv_2303_11789.RandomElements

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Operator-Product Stability Chain (`arXiv:2303.11789v12`, Appendices C–D)

Formalizes `lemma_henandelemma` (, App. D.9) and `lemma_yibanxingdejieguo`
(, App. C.1).
-/

public section

namespace Papers.arxiv_2303_11789

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right comp_apply id_apply
  isSelfAdjoint_iff' isSelfAdjoint_iff_isSymmetric le_opNorm norm_id_le opNorm_le_bound)
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Measurability, `L²` inner-product, and conditional-expectation helpers -/

section MeasL2
variable {Ω E E₁ E₂ ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma inL0Sub_const {G : MeasurableSpace Ω} [TopologicalSpace E] (hG : G ≤ mΩ) (c : E) :
    InL0Sub P G (fun _ ↦ c) := inL0Sub_iff.mpr ⟨hG, aestronglyMeasurable_const⟩
private lemma inL0Sub_add {G : MeasurableSpace Ω} [NormedAddCommGroup E] {f g : Ω → E}
    (hf : InL0Sub P G f) (hg : InL0Sub P G g) : InL0Sub P G (fun ω ↦ f ω + g ω) :=
  inL0Sub_iff.mpr ⟨hf.hm, (inL0Sub_iff.mp hf).2.add (inL0Sub_iff.mp hg).2⟩
private lemma inL0Sub_sub {G : MeasurableSpace Ω} [NormedAddCommGroup E] {f g : Ω → E}
    (hf : InL0Sub P G f) (hg : InL0Sub P G g) : InL0Sub P G (fun ω ↦ f ω - g ω) :=
  inL0Sub_iff.mpr ⟨hf.hm, (inL0Sub_iff.mp hf).2.sub (inL0Sub_iff.mp hg).2⟩
private lemma inL0Sub_smul {G : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : Ω → E} (hf : InL0Sub P G f) : InL0Sub P G (fun ω ↦ c • f ω) :=
  inL0Sub_iff.mpr ⟨hf.hm, (inL0Sub_iff.mp hf).2.const_smul c⟩
private lemma inL0Sub_mul {G : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : InL0Sub P G f)
    (hg : InL0Sub P G g) : InL0Sub P G (fun ω ↦ f ω * g ω) :=
  inL0Sub_iff.mpr ⟨hf.hm, (inL0Sub_iff.mp hf).2.mul (inL0Sub_iff.mp hg).2⟩
private lemma inL0Sub_sq_norm {G : MeasurableSpace Ω} [NormedAddCommGroup E] {f : Ω → E}
    (hf : InL0Sub P G f) : InL0Sub P G (fun ω ↦ ‖f ω‖ ^ 2) :=
  inL0Sub_iff.mpr ⟨hf.hm, (inL0Sub_iff.mp hf).2.norm.pow 2⟩
private lemma inL0Sub_sum {G : MeasurableSpace Ω} [NormedAddCommGroup E] (hG : G ≤ mΩ)
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, InL0Sub P G (f i)) :
    InL0Sub P G (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  exact inL0Sub_iff.mpr
    ⟨hG, Finset.aestronglyMeasurable_fun_sum s fun i hi ↦ (inL0Sub_iff.mp (hf i hi)).2⟩

/-- Squared-norm integrability extracted from `MemLp f 2 P`. -/
lemma memLp_sq [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
private lemma memLp_of_sq [NormedAddCommGroup E] {f : Ω → E} (hm : AEStronglyMeasurable f P)
    (hs : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P) : MemLp f 2 P :=
  (memLp_two_iff_integrable_sq_norm hm).mpr hs
/-- Composition of an `L²` random vector with a continuous linear map remains in `L²`. -/
lemma clm_memLp [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] (L : E₁ →L[ℝ] E₂) {z : Ω → E₁} (hz : MemLp z 2 P) :
    MemLp (fun ω ↦ L (z ω)) 2 P :=
  hz.of_le_mul (L.continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ L.le_opNorm (z ω))
/-- Uniform `L²`-boundedness from pointwise `MemLp · 2 P` and an integral bound. -/
lemma isLpBounded_two_of_memLp [NormedAddCommGroup E] {f : ℕ → Ω → E}
    (hm : ∀ k, MemLp (f k) 2 P) {C : ℝ} (hb : ∀ k, ∫ ω, ‖f k ω‖ ^ 2 ∂P ≤ C) : IsLpBounded P 2 f :=
  isLpBounded_iff.mpr ⟨zero_lt_two, fun k ↦ by simpa only [Real.rpow_two] using memLp_sq (hm k),
    C, fun k ↦ by simpa only [Real.rpow_two] using hb k⟩
/-- Membership in `L²` for each term of an adaptive `L²`-bounded sequence. -/
lemma memLp_of_isAdaptive_isLpBounded [NormedAddCommGroup E] {F : ℕ → MeasurableSpace Ω}
    {y : ℕ → Ω → E} (hy_ad : IsAdaptiveSeq P F y) (hy_bdd : IsLpBounded P 2 y) (k : ℕ) :
    MemLp (y k) 2 P := memLp_of_sq ((isAdaptiveSeq_iff.mp hy_ad).2 k).aestronglyMeasurable
  (by simpa using (isLpBounded_iff.mp hy_bdd).2.1 k)
/-- Elementary triangle/AM-GM inequality `‖u + v‖^2 ≤ 2 ‖u‖^2 + 2 ‖v‖^2`. -/
lemma norm_add_sq_le [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2; nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
private lemma norm_sub_sq_le [NormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le u (-v)
private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx]; norm_num
private lemma sq_rpow_half {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx]; norm_num
/-- Finite sums of `L²` random vectors belong to `L²`. -/
lemma memLp_two_sum [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (MemLp.zero (p := 2) (μ := P)).ae_eq (ae_of_all _ fun _ ↦ by simp)
  | @insert a t ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a t, f i ω) = f a + fun ω ↦ ∑ i ∈ t, f i ω from
      funext fun ω ↦ Finset.sum_insert ha]
    exact (hf a (mem_insert_self a t)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
private lemma integral_sq_eq_norm_toLp_sq [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : Ω → E} (hf : MemLp f 2 P) : ∫ ω, ‖f ω‖ ^ 2 ∂P = ‖hf.toLp f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hω ↦ by
    dsimp; rw [hω, real_inner_self_eq_norm_sq])

private lemma integral_sum_sq_le_sq_sum_sqrt [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    ∫ ω, ‖∑ i ∈ s, f i ω‖ ^ 2 ∂P ≤ (∑ i ∈ s, (∫ ω, ‖f i ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)) ^ 2 := by
  classical
  have hnorm (g : Ω → E) (hg : MemLp g 2 P) : ‖hg.toLp g‖ = (∫ ω, ‖g ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
    rw [integral_sq_eq_norm_toLp_sq hg, sq_rpow_half (norm_nonneg _)]
  have hsum_e : eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) 2 P ≤ ∑ i ∈ s, eLpNorm (f i) 2 P := by
    rw [show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i from
      funext fun ω ↦ (Finset.sum_apply ω s f).symm]
    exact eLpNorm_sum_le one_le_two
  have hle := ENNReal.toReal_mono
    (ENNReal.sum_lt_top.mpr fun i hi ↦ (hf i hi).eLpNorm_lt_top).ne hsum_e
  rw [ENNReal.toReal_sum fun i hi ↦ (hf i hi).eLpNorm_lt_top.ne] at hle
  have hnorm_sum : (∫ ω, ‖∑ i ∈ s, f i ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤
      ∑ i ∈ s, (∫ ω, ‖f i ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
    rw [← hnorm _ (memLp_two_sum s hf), Lp.norm_toLp]
    exact hle.trans_eq (Finset.sum_congr rfl fun i hi ↦ by
      rw [← Lp.norm_toLp _ (hf i hi), hnorm _ (hf i hi)])
  exact (rpow_half_sq (integral_nonneg fun _ ↦ sq_nonneg _)).symm.trans_le
    (pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _) hnorm_sum 2)

private lemma integral_inner_eq_zero_of_condExp_eq_zero [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {G : MeasurableSpace Ω}
    (hG : G ≤ mΩ) {z v : Ω → E} (hzG : InL0Sub P G z) (hz : MemLp z 2 P) (hv : MemLp v 2 P)
    (hv0 : P[v | G] =ᵐ[P] 0) : ∫ ω, ⟪z ω, v ω⟫_ℝ ∂P = 0 := by
  have h1 : ∫ ω, ⟪(hv.toLp v) ω, (hz.toLp z) ω⟫_ℝ ∂P = 0 := by
    rw [← L2.inner_def, ← inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hG (hv.toLp v) (hz.toLp z)
      (hzG.aestronglyMeasurable_of_le.congr hz.coeFn_toLp.symm), L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hv.condExpL2_ae_eq_condExp (𝕜 := ℝ) hG, hv0] with ω h1 h2; simp [h1, h2]
  rw [← h1]; refine integral_congr_ae ?_
  filter_upwards [hz.coeFn_toLp, hv.coeFn_toLp] with ω h1 h2; rw [h1, h2, real_inner_comm]

private lemma integral_sum_sq_eq_sum_of_orthog [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, MemLp (f i) 2 P)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, ⟪f i ω, f j ω⟫_ℝ ∂P = 0) :
    ∫ ω, ‖∑ i ∈ s, f i ω‖ ^ 2 ∂P = ∑ i ∈ s, ∫ ω, ‖f i ω‖ ^ 2 ∂P := by
  classical
  induction s using Finset.induction_on with | empty => simp | @insert a t ha ih =>
    have ha_m := hf a (mem_insert_self a t); have ht_m i hi := hf i (mem_insert_of_mem hi)
    have hin i (hi : i ∈ t) : Integrable (fun ω ↦ ⟪f a ω, f i ω⟫_ℝ) P :=
      (L2.integrable_inner (ha_m.toLp (f a)) ((ht_m i hi).toLp (f i))).congr
        (by filter_upwards [ha_m.coeFn_toLp, (ht_m i hi).coeFn_toLp] with ω h1 h2; simp [h1, h2])
    have hci : Integrable (fun ω ↦ 2 * ⟪f a ω, ∑ i ∈ t, f i ω⟫_ℝ) P := by
      simpa only [inner_sum, Finset.mul_sum] using
        integrable_finsetSum t fun i hi ↦ (hin i hi).const_mul 2
    have hcross : ∫ ω, 2 * ⟪f a ω, ∑ i ∈ t, f i ω⟫_ℝ ∂P = 0 := by
      simp_rw [inner_sum, Finset.mul_sum, integral_finsetSum t fun i hi ↦ (hin i hi).const_mul 2,
        integral_const_mul]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [horth a (mem_insert_self a t) i (mem_insert_of_mem hi) fun h ↦ ha (h ▸ hi), mul_zero]
    have hsplit : ∫ ω, (‖f a ω‖ ^ 2 + 2 * ⟪f a ω, ∑ i ∈ t, f i ω⟫_ℝ) + ‖∑ i ∈ t, f i ω‖ ^ 2 ∂P =
        (∫ ω, ‖f a ω‖ ^ 2 ∂P + ∫ ω, 2 * ⟪f a ω, ∑ i ∈ t, f i ω⟫_ℝ ∂P) +
          ∫ ω, ‖∑ i ∈ t, f i ω‖ ^ 2 ∂P := by
      simpa only [Pi.add_apply] using
        (integral_add ((memLp_sq ha_m).add hci) (memLp_sq (memLp_two_sum t ht_m))).trans
          (congrArg (· + _) (integral_add (memLp_sq ha_m) hci))
    rw [integral_congr_ae (ae_of_all _ fun ω ↦ by rw [Finset.sum_insert ha, norm_add_sq_real]),
      hsplit, hcross, add_zero, Finset.sum_insert ha,
      ih ht_m fun i hi j hj hij ↦ horth i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij]

private lemma tendsto_integral_add_sq_zero [NormedAddCommGroup E] {g f₁ f₂ : ℕ → Ω → E}
    {m : ℕ} (hg_int : ∀ k ≥ m, Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P) (hf₁ : ∀ k, MemLp (f₁ k) 2 P)
    (hf₂ : ∀ k, MemLp (f₂ k) 2 P) (heq : ∀ k ≥ m, ∀ ω, g k ω = f₁ k ω + f₂ k ω)
    (ht₁ : Tendsto (fun k ↦ ∫ ω, ‖f₁ k ω‖ ^ 2 ∂P) atTop (𝓝 0))
    (ht₂ : Tendsto (fun k ↦ ∫ ω, ‖f₂ k ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω, ‖g k ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    (by simpa using (ht₁.const_mul 2).add (ht₂.const_mul 2))
  filter_upwards [eventually_ge_atTop m] with k hk
  have hi1 := (memLp_sq (hf₁ k)).const_mul 2; have hi2 := (memLp_sq (hf₂ k)).const_mul 2
  refine (integral_mono (hg_int k hk) (hi1.add hi2) fun ω ↦ by
    rw [heq k hk ω]; exact norm_add_sq_le _ _).trans_eq ?_
  simp only [Pi.add_apply]; rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]

private lemma isFilterSeq_prevSigma_blk (ℱ : Filtration ℕ mΩ) (h : ℕ) :
    IsFilterSeq mΩ (fun k ↦ prevSigma ℱ ((k + 1) * h)) :=
  isFilterSeq_iff.mpr ⟨fun k ↦ prevSigma_le_ambient ℱ ((k + 1) * h),
    fun _ _ hnm ↦ prevSigma_mono ℱ (Nat.mul_le_mul_right h (Nat.succ_le_succ hnm))⟩

private lemma opProd_duhamel [NormedAddCommGroup E] [NormedSpace ℝ E] (B C : ℕ → E →L[ℝ] E)
    {m k : ℕ} (hmk : m ≤ k) (w : ℕ → E) (hw : ∀ i, m ≤ i → w (i + 1) = (B i + C i) (w i)) :
    w (k + 1) =
      opProd B k m (w m) + ∑ i ∈ Finset.Ico m (k + 1), opProd B k (i + 1) (C i (w i)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk; clear hmk
  have hstep r j (hjr : j ≤ r + 1) x : B (r + 1) (opProd B r j x) = opProd B (r + 1) j x := by
    rw [opProd_def, opProd_def, opProdIco_succ_right _ hjr, comp_apply]
  induction d with | zero => simp [opProd_self, hw m le_rfl] | succ r ih =>
    rw [← Nat.add_assoc m r 1, hw (m + r + 1) (by omega), add_apply, ih, map_add, map_sum,
      hstep (m + r) m (by omega), Finset.sum_congr rfl fun i hi ↦ hstep (m + r) (i + 1)
        (Finset.mem_Ico.mp hi).2 (C i (w i)), add_assoc,
      show m + r + 1 + 1 = (m + r + 1) + 1 from rfl,
      Finset.sum_Ico_succ_top (by omega : m ≤ m + r + 1),
      opProd_of_lt _ (by omega : m + r + 1 < m + r + 1 + 1), id_apply, ← ih]

private lemma inL0Sub_opProdIco [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℕ → MeasurableSpace Ω} (hG_le : ∀ j, G j ≤ mΩ) (hG_mono : Monotone G)
    {T : ℕ → Ω → E →L[ℝ] E} (hT : ∀ j (u : E), InL0Sub P (G (j + 1)) (fun ω ↦ T j ω u))
    {s t : ℕ} (hst : s ≤ t) {z : Ω → E} (hz : InL0Sub P (G s) z) :
    InL0Sub P (G t) (fun ω ↦ opProdIco (fun j ↦ T j ω) s t (z ω)) := by
  obtain ⟨len, rfl⟩ := Nat.exists_eq_add_of_le hst; clear hst
  induction len with | zero => simpa [opProdIco_of_le] using hz | succ l ih =>
    simp_rw [show ∀ ω, opProdIco (fun j ↦ T j ω) s (s + (l + 1)) (z ω) = T (s + l) ω
      (opProdIco (fun j ↦ T j ω) s (s + l) (z ω)) from fun ω ↦ by
        rw [← Nat.add_assoc, opProdIco_succ_right _ (Nat.le_add_right s l), comp_apply],
      ← Nat.add_assoc]
    exact InL0Sub.clm_apply (ih.mono (hG_mono (Nat.le_succ (s + l))) (hG_le (s + l + 1))) (hT _)

/-- Conditional expectation contraction in `L²` (`MemLp` preservation and norm inequality). -/
lemma integral_condExp_sq_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (G : MeasurableSpace Ω) {φ : Ω → E} (hφ : MemLp φ 2 P) :
    MemLp (P[φ | G]) 2 P ∧ ∫ ω, ‖P[φ | G] ω‖ ^ 2 ∂P ≤ ∫ ω, ‖φ ω‖ ^ 2 ∂P := by
  have hc := hφ.condExp (m := G) one_le_two; refine ⟨hc, ?_⟩
  rw [integral_sq_eq_norm_toLp_sq hc, integral_sq_eq_norm_toLp_sq hφ, Lp.norm_toLp, Lp.norm_toLp]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hφ.eLpNorm_lt_top.ne (eLpNorm_condExp_le_eLpNorm (m := G) φ one_le_two)) 2

private lemma integral_le_mul_of_condExp_le [IsProbabilityMeasure P] {G : MeasurableSpace Ω}
    (hG : G ≤ mΩ) {f g : Ω → ℝ} {c : ℝ} (hg_int : Integrable g P)
    (hce : P[f | G] ≤ᵐ[P] fun ω ↦ c * g ω) : ∫ ω, f ω ∂P ≤ c * ∫ ω, g ω ∂P := by
  have : SigmaFinite (P.trim hG) := inferInstance
  rw [← integral_condExp hG, ← integral_const_mul]
  exact integral_mono_ae integrable_condExp (hg_int.const_mul c) hce

end MeasL2

/-! ### 2. Remainder recurrence helpers -/

section RemProj
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def driftRem (D : ℕ → E →L[ℝ] E) (a n : ℕ) : E →L[ℝ] E :=
  opProdRange (fun s ↦ ContinuousLinearMap.id ℝ E - D s) a n -
    (ContinuousLinearMap.id ℝ E - ∑ t ∈ Finset.range n, D (a + t))
private noncomputable def driftNormSum (D : ℕ → E →L[ℝ] E) (a n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, ‖D (a + t)‖
private noncomputable def driftRemBound (D : ℕ → E →L[ℝ] E) (a : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ‖ContinuousLinearMap.id ℝ E - D (a + n)‖ * driftRemBound D a n +
      ‖D (a + n)‖ * driftNormSum D a n

private lemma norm_driftRem_apply_le (D : ℕ → E →L[ℝ] E) (a n : ℕ) (z : E) :
    ‖driftRem D a n z‖ ≤ driftRemBound D a n * ‖z‖ := by
  induction n with
  | zero => simp [driftRem, driftRemBound]
  | succ n ih =>
    have hsum : ‖(∑ t ∈ Finset.range n, D (a + t)) z‖ ≤ driftNormSum D a n * ‖z‖ := by
      rw [sum_apply, driftNormSum, Finset.sum_mul]; exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun t _ ↦ (D (a + t)).le_opNorm z)
    have hrem : driftRem D a (n + 1) =
        (ContinuousLinearMap.id ℝ E - D (a + n)) ∘L driftRem D a n +
          D (a + n) ∘L (∑ t ∈ Finset.range n, D (a + t)) := by
      ext x
      simp only [driftRem, opProdRange_succ, Finset.sum_range_succ, comp_apply, sub_apply,
        add_apply, id_apply, map_sub]
      abel
    rw [hrem, add_apply, comp_apply, comp_apply, driftRemBound, add_mul, mul_assoc]
    exact (norm_add_le _ _).trans (add_le_add (((ContinuousLinearMap.id ℝ E - D (a + n)).le_opNorm
      _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))) (((D (a + n)).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)))

end RemProj

/-- Operator SOT-measurability and filtration adaptedness for `{diagOp (H k)}`. -/
abbrev HasHAdapt {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω} {Y : V → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j) : Prop :=
  (∀ k, IsSOTRandomElement P (fun ω ↦ diagOp fun j ↦ H k j ω)) ∧ ∀ k, genSigma
    (strongOpTopology (NodeSpace V X) (PiLp 2 Y)) (fun ω ↦ diagOp fun j ↦ H k j ω) ≤ ℱ k

/-- Conditional `2 ^ max h 2`-th moment bound for `‖(diagOp (H k))^* (diagOp (H k))‖`. -/
abbrev HasHMom {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω} {Y : V → Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j)
    (h : ℕ) (ρ₀ : ℝ) : Prop :=
  (∀ k, Integrable
    (fun ω ↦ ‖(diagOp fun j ↦ H k j ω).adjoint ∘L diagOp fun j ↦ H k j ω‖ ^ (2 ^ max h 2)) P) ∧
    ∀ k, (fun ω ↦ (P[fun ω' ↦ ‖(diagOp fun j ↦ H k j ω').adjoint ∘L
      diagOp fun j ↦ H k j ω'‖ ^ (2 ^ max h 2) | prevSigma ℱ k] ω) ^
        ((1 : ℝ) / (2 ^ max h 2 : ℕ))) ≤ᵐ[P] fun _ ↦ ρ₀

/-! ### 3. Internal drift, block, and excitation helpers -/

section Helpers
variable {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω} {Y : V → Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]
  {P : Measure Ω} {ℱ : Filtration ℕ mΩ}

private lemma condExp_tower_le [IsProbabilityMeasure P] {G₀ G : MeasurableSpace Ω}
    (hG₀G : G₀ ≤ G) (hG : G ≤ mΩ) {f : Ω → ℝ} {C : ℝ} (hC : P[f | G] ≤ᵐ[P] fun _ ↦ C) :
    P[f | G₀] ≤ᵐ[P] fun _ ↦ C := by
  have : SigmaFinite (P.trim hG) := inferInstance
  filter_upwards [condExp_condExp_of_le hG₀G hG (f := f), condExp_mono (m := G₀)
    integrable_condExp (integrable_const C) hC] with ω ht hc
  rwa [ht, condExp_const (hG₀G.trans hG)] at hc

private lemma condExp_le_of_le_mul_add_mul [IsProbabilityMeasure P] {G : MeasurableSpace Ω}
    (hG : G ≤ mΩ) {h f₁ f₂ : Ω → ℝ} {c₁ c₂ C₁ C₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hh_int : Integrable h P) (hf₁ : Integrable f₁ P) (hf₂ : Integrable f₂ P)
    (hpt : ∀ ω, h ω ≤ c₁ * f₁ ω + c₂ * f₂ ω) (h1 : P[f₁ | G] ≤ᵐ[P] fun _ ↦ C₁)
    (h2 : P[f₂ | G] ≤ᵐ[P] fun _ ↦ C₂) : P[h | G] ≤ᵐ[P] fun _ ↦ c₁ * C₁ + c₂ * C₂ := by
  have : SigmaFinite (P.trim hG) := inferInstance
  filter_upwards [condExp_mono (m := G) hh_int ((hf₁.smul c₁).add (hf₂.smul c₂))
    (ae_of_all _ hpt), condExp_add (hf₁.smul c₁) (hf₂.smul c₂) G, condExp_smul c₁ f₁ G,
    condExp_smul c₂ f₂ G, h1, h2] with ω hm ha hs1 hs2 hc1 hc2
  refine hm.trans ?_; change P[c₁ • f₁ + c₂ • f₂ | G] ω ≤ _; rw [ha, Pi.add_apply, hs1, hs2,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hc1 hc₁) (mul_le_mul_of_nonneg_left hc2 hc₂)

private lemma hasHAdapt_drift_apply [IsProbabilityMeasure P] {A : Matrix V V ℝ} {a b : ℕ → ℝ}
    {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H) (k : ℕ) (u : NodeSpace V X) :
    InL0Sub P (ℱ k) (fun ω ↦ algDriftOp A a b H k ω u) :=
  (inL0Sub_algDriftOp_apply A a b k (hHa.1 k) u).mono (hHa.2 k) (ℱ.le k)

private lemma inL0Sub_algDriftOp_norm_zero {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A)
    {a b : ℕ → ℝ} {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H) (k : ℕ) :
    InL0Sub P (prevSigma ℱ (k + 1)) (fun ω ↦ ‖algDriftOp A a b H k ω‖) := by
  have hm : @Measurable Ω ℝ (ℱ k) (@borel ℝ inferInstance)
      (fun ω ↦ ‖algDriftOp A a b H k ω‖) := by
    simp_rw [algDriftOp_apply]
    exact (measurable_strongOp_algDriftOp_norm (V := V) (X := X) (Y := Y) hA (a k) (b k)).comp
      fun s hs ↦ hHa.2 k _ (by rw [genSigma_def, ← strongOpBorel_def]; exact ⟨s, hs, rfl⟩)
  let : MeasurableSpace Ω := ℱ k
  rw [prevSigma_succ]
  exact inL0Sub_iff.mpr
    ⟨ℱ.le k, (BorelSpace.measurable_eq (α := ℝ) ▸ hm).stronglyMeasurable.aestronglyMeasurable⟩

private lemma inL0Sub_id_sub_algDriftOp_norm_step {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A)
    {a b : ℕ → ℝ} {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H) (k : ℕ) :
    InL0Sub P (prevSigma ℱ (k + 1))
      (fun ω ↦ ‖ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H k ω‖) :=
  prevSigma_succ ℱ k ▸
    (inL0Sub_id_sub_algDriftOp_norm hA a b k (hHa.1 k)).mono (hHa.2 k) (ℱ.le k)

private lemma inL0Sub_opProdIco_apply [IsProbabilityMeasure P] {A : Matrix V V ℝ} {a b : ℕ → ℝ}
    {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H) {s t : ℕ} (hst : s ≤ t)
    {z : Ω → NodeSpace V X} (hz : InL0Sub P (prevSigma ℱ s) z) : InL0Sub P (prevSigma ℱ t)
    (fun ω ↦ opProdIco (fun j ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H j ω)
      s t (z ω)) :=
  inL0Sub_opProdIco (prevSigma_le_ambient ℱ) (fun _ _ h ↦ prevSigma_mono ℱ h) (fun j u ↦
    inL0Sub_sub (inL0Sub_const (prevSigma_le_ambient ℱ (j + 1)) u)
      (by rw [prevSigma_succ]; exact hasHAdapt_drift_apply hHa j u)) hst hz

private lemma diagOp_sq_condExp_le [IsProbabilityMeasure P] {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j}
    {h : ℕ} (hh : 0 < h) {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hHm : HasHMom P ℱ H h ρ₀) (k : ℕ) :
    Integrable (fun ω ↦ ‖(diagOp fun j ↦ H k j ω).adjoint ∘L diagOp fun j ↦ H k j ω‖ ^ 2) P ∧
      P[fun ω ↦ ‖(diagOp fun j ↦ H k j ω).adjoint ∘L diagOp fun j ↦ H k j ω‖ ^ 2 |
        prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ ρ₀ ^ 2 := by
  let U ω := ‖(diagOp fun j ↦ H k j ω).adjoint ∘L diagOp fun j ↦ H k j ω‖
  set r : ℕ := 2 ^ (max h 2 - 1); have hr : 1 ≤ r := Nat.one_le_pow _ 2 two_pos
  have hq : 2 ^ max h 2 = 2 * r := by
    conv_lhs => rw [← Nat.sub_add_cancel (hh.trans_le (le_max_left h 2)), pow_succ']
  have hU_int : Integrable (fun ω ↦ U ω ^ (2 * r)) P := hq ▸ hHm.1 k
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h2r_pos : (0 : ℝ) < (2 * r : ℕ) := by exact_mod_cast Nat.mul_pos two_pos hr
  have hrpow : (fun ω ↦ ‖U ω ^ 2‖ ^ (r : ℝ)) = fun ω ↦ U ω ^ (2 * r) := funext fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_natCast, ← pow_mul]
  have hjensen := hrpow ▸ Integrable.norm_condExp_rpow_le (m := prevSigma ℱ k) (p := (r : ℝ))
    (by exact_mod_cast hr) (f := fun ω ↦ U ω ^ 2) (by rwa [hrpow])
  have haesm : AEStronglyMeasurable (fun ω ↦ U ω ^ 2) P :=
    ((Real.continuous_rpow_const (inv_nonneg.mpr hr_pos.le)).comp_aestronglyMeasurable
      hU_int.aestronglyMeasurable).congr (ae_of_all _ fun ω ↦ by
        dsimp
        rw [pow_mul, ← Real.rpow_natCast (U ω ^ 2) r, ← Real.rpow_mul (sq_nonneg _),
          mul_inv_cancel₀ hr_pos.ne', Real.rpow_one])
  have hbnd : ∀ᵐ ω ∂P, ‖U ω ^ 2‖ ≤ (1 : ℝ) + U ω ^ (2 * r) := ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases h1 : U ω ≤ 1
    · linarith [pow_le_one₀ (n := 2) (norm_nonneg _) h1, pow_nonneg (norm_nonneg _ : 0 ≤ U ω)
        (2 * r)]
    · have hpow := pow_le_pow_right₀ (by nlinarith : 1 ≤ U ω ^ 2) hr
      rw [pow_one, ← pow_mul] at hpow; linarith
  refine ⟨((integrable_const (1 : ℝ)).add hU_int).mono' haesm hbnd, ?_⟩
  filter_upwards [condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (U ω)), condExp_nonneg
    (ae_of_all _ fun ω ↦ pow_nonneg (norm_nonneg _ : 0 ≤ U ω) (2 * r)), hjensen,
    (hq ▸ hHm.2 k)] with ω h0_2 h0_2r hj hm
  have hmp := Real.rpow_le_rpow (Real.rpow_nonneg h0_2r _) hm h2r_pos.le
  rw [← Real.rpow_mul h0_2r, one_div_mul_cancel h2r_pos.ne', Real.rpow_one, Real.rpow_natCast,
    pow_mul, ← Real.rpow_natCast (ρ₀ ^ 2) r] at hmp; rw [Real.norm_of_nonneg h0_2] at hj
  exact (Real.rpow_le_rpow_iff h0_2 (pow_nonneg hρ.le 2) hr_pos).mp (hj.trans hmp)

/-- `L²` norm and measurability bounds for `(diagOp (H s))^* (diagOp (H s)) (z _)`. -/
lemma diagOp_self_apply_memLp [IsProbabilityMeasure P]
    {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H) {h : ℕ} (hh : 0 < h) {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (hHm : HasHMom P ℱ H h ρ₀) {G : MeasurableSpace Ω} {s : ℕ}
    (hGs : G ≤ prevSigma ℱ s) {z : Ω → NodeSpace V X} (hzG : InL0Sub P G z) (hz : MemLp z 2 P) :
    InL0Sub P (prevSigma ℱ (s + 1)) (fun ω ↦ ((diagOp fun j ↦ H s j ω).adjoint ∘L
        diagOp fun j ↦ H s j ω) (z ω)) ∧ MemLp (fun ω ↦ ((diagOp fun j ↦ H s j ω).adjoint ∘L
        diagOp fun j ↦ H s j ω) (z ω)) 2 P ∧ (∫ ω, ‖((diagOp fun j ↦ H s j ω).adjoint ∘L
        diagOp fun j ↦ H s j ω) (z ω)‖ ^ 2 ∂P ≤ ρ₀ ^ 2 * ∫ ω, ‖z ω‖ ^ 2 ∂P) := by
  let φ ω := ((diagOp fun j ↦ H s j ω).adjoint ∘L diagOp fun j ↦ H s j ω) (z ω)
  have hφ_sub : InL0Sub P (prevSigma ℱ (s + 1)) φ := InL0Sub.clm_apply (hzG.mono (hGs.trans
    (prevSigma_mono ℱ (Nat.le_succ s))) (prevSigma_le_ambient ℱ (s + 1))) fun u ↦ prevSigma_succ
    ℱ s ▸ (inL0Sub_adjoint_comp_self_apply_of_isSOTRandomElement (hHa.1 s) u).mono (hHa.2 s)
    (ℱ.le s)
  have hU := diagOp_sq_condExp_le hh hρ hHm s
  obtain ⟨hprod_int, hprod_cond⟩ := integrable_mul_condExp_le le_rfl
    (prevSigma_le_ambient ℱ s) (fun _ ↦ sq_nonneg _) hU.1 hU.2 (sq_nonneg ρ₀)
    (fun _ ↦ sq_nonneg _) (inL0Sub_sq_norm (hzG.mono hGs (prevSigma_le_ambient ℱ s))) (memLp_sq hz)
  have hpt ω : ‖φ ω‖ ^ 2 ≤ ‖(diagOp fun j ↦ H s j ω).adjoint ∘L diagOp fun j ↦ H s j ω‖ ^ 2 *
      ‖z ω‖ ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (le_opNorm _ _) 2
  have hφ_sq_int : Integrable (fun ω ↦ ‖φ ω‖ ^ 2) P := hprod_int.mono'
    (hφ_sub.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hφ_sub, memLp_of_sq hφ_sub.aestronglyMeasurable hφ_sq_int,
    (integral_mono hφ_sq_int hprod_int hpt).trans ?_⟩
  rw [← integral_condExp (prevSigma_le_ambient ℱ s)]; exact (integral_mono_ae integrable_condExp
    (integrable_condExp.const_mul _) hprod_cond).trans_eq (by rw [integral_const_mul,
    integral_condExp (prevSigma_le_ambient ℱ s)])

/-- `L²`-membership of the centered conditional block drift discrepancy `w₁(i)`. -/
lemma block_cond_drift_memLp [IsProbabilityMeasure P] {A : Matrix V V ℝ}
    {a b : ℕ → ℝ} {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H)
    {h : ℕ} (hh : 0 < h) {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hHm : HasHMom P ℱ H h ρ₀)
    (HH : NodeSpace V X →L[ℝ] NodeSpace V X) (c : ℝ) {i : ℕ} {x : Ω → NodeSpace V X}
    (hx_sub : InL0Sub P (prevSigma ℱ (i * h)) x) (hx_mem : MemLp x 2 P) :
    MemLp (fun ω ↦ c • HH (x ω) - ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h),
      (a s • P[fun ω' ↦ ((diagOp fun j ↦ H s j ω').adjoint ∘L
          diagOp fun j ↦ H s j ω') (x ω') | prevSigma ℱ (i * h)] ω +
        b s • kroneckerId (lapMatrix A) (x ω))) 2 P :=
  ((clm_memLp HH hx_mem).const_smul c).sub (memLp_two_sum _ fun s hs ↦
    (((diagOp_self_apply_memLp hHa hh hρ hHm (prevSigma_mono ℱ (Finset.mem_Ico.mp hs).1)
      hx_sub hx_mem).2.1.condExp (m := prevSigma ℱ (i * h)) one_le_two).const_smul (a s)).add
      ((clm_memLp (kroneckerId (X := X) (lapMatrix A)) hx_mem).const_smul (b s)))

private lemma algDriftOp_sq_condExp_le [IsProbabilityMeasure P] {A : Matrix V V ℝ}
    (hA : IsWeightedAdjMatrix A) {a b : ℕ → ℝ} (hc1 : Condition1 a b)
    {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H) {h : ℕ} (hh : 0 < h)
    {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hHm : HasHMom P ℱ H h ρ₀) (k : ℕ) :
    Integrable (fun ω ↦ ‖algDriftOp A a b H k ω‖ ^ 2) P ∧
      P[fun ω ↦ ‖algDriftOp A a b H k ω‖ ^ 2 | prevSigma ℱ k] ≤ᵐ[P] fun _ ↦
        (2 * ρ₀ ^ 2) * a k ^ 2 + (2 * ‖kroneckerId (X := X) (lapMatrix A)‖ ^ 2) * b k ^ 2 := by
  obtain ⟨ha_pos, hb_pos, _, _⟩ := condition1_iff.mp hc1
  let cL := ‖kroneckerId (X := X) (lapMatrix A)‖
  let U ω := ‖(diagOp fun j ↦ H k j ω).adjoint ∘L diagOp fun j ↦ H k j ω‖
  have hU := diagOp_sq_condExp_le hh hρ hHm k
  have hnorm (ω) : ‖algDriftOp A a b H k ω‖ ≤ a k * U ω + b k * cL := by
    rw [algDriftOp_apply]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_smul, Real.norm_of_nonneg (ha_pos k).le])
      (by rw [norm_smul, Real.norm_of_nonneg (hb_pos k).le]))
  have hpt ω : ‖algDriftOp A a b H k ω‖ ^ 2 ≤ 2 * a k ^ 2 * U ω ^ 2 + 2 * b k ^ 2 * cL ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnorm ω) 2
    nlinarith [sq_nonneg (a k * U ω - b k * cL)]
  have hD_int : Integrable (fun ω ↦ ‖algDriftOp A a b H k ω‖ ^ 2) P :=
    ((hU.1.const_mul (2 * a k ^ 2)).add (integrable_const (2 * b k ^ 2 * cL ^ 2))).mono'
      ((inL0Sub_algDriftOp_norm_zero hA hHa k).aestronglyMeasurable.pow 2) (ae_of_all _ fun ω ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hD_int, (condExp_le_of_le_mul_add_mul (prevSigma_le_ambient ℱ k) (c₁ := 2 * a k ^ 2)
    (c₂ := 2 * b k ^ 2 * cL ^ 2) (C₁ := ρ₀ ^ 2) (C₂ := (1 : ℝ)) (by positivity) (by positivity)
    hD_int hU.1 (integrable_const (1 : ℝ)) (fun ω ↦ by simpa only [mul_one] using hpt ω) hU.2
    (Eventually.of_forall (condExp_const (μ := P) (prevSigma_le_ambient ℱ k) (1 : ℝ)).le)).mono
    fun _ hω ↦ hω.trans_eq (by ring)⟩

private lemma henandelemma_ht3 [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {HH : E →L[ℝ] E} (hHH : IsStrictlyPositive HH)
    {c a : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_zero : Tendsto c atTop (𝓝 0)) (hc_div : ¬Summable c)
    (ha_pos : ∀ k, 0 < a k) (ha_sum : Summable fun k ↦ a k ^ 2) {h : ℕ} {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    {w₂ : ℕ → Ω → E} (hw₂_sub : ∀ i, InL0Sub P (prevSigma ℱ ((i + 1) * h)) (w₂ i))
    (hw₂_mem : ∀ i, MemLp (w₂ i) 2 P) (hw₂_ce0 : ∀ i, P[w₂ i | prevSigma ℱ (i * h)] =ᵐ[P] 0)
    (hw₂_sq : ∀ i, ∫ ω, ‖w₂ i ω‖ ^ 2 ∂P ≤ C₂ * a i ^ 2) (m : ℕ) :
    Tendsto (fun k ↦ ∫ ω, ‖∑ i ∈ Finset.Ico m (k + 1),
      opProd (fun j ↦ ContinuousLinearMap.id ℝ E - c j • HH) k (i + 1) (w₂ i ω)‖ ^ 2 ∂P)
      atTop (𝓝 0) := by
  let B j := ContinuousLinearMap.id ℝ E - c j • HH
  obtain ⟨⟨M, _, d, _, hMd⟩, _⟩ := lemmaA7_general hHH hc_nn hc_zero hc_div
  let η i ω := (a i)⁻¹ • w₂ i ω; have hη_mem i : MemLp (η i) 2 P := (hw₂_mem i).const_smul (a i)⁻¹
  have hη_bound i : ∫ ω, ‖η i ω‖ ^ 2 ∂P ≤ C₂ := by
    rw [show (fun ω ↦ ‖η i ω‖ ^ 2) = fun ω ↦ ((a i)⁻¹) ^ 2 * ‖w₂ i ω‖ ^ 2 from funext fun ω ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ha_pos i).le), mul_pow],
      integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hw₂_sq i) (sq_nonneg _)).trans_eq (by
      field_simp [(ha_pos i).ne'])
  have ha8 := lemmaA8_general hHH (fun i ↦ (hη_mem i).aestronglyMeasurable)
    (isLpBounded_two_of_memLp hη_mem hη_bound) hc_nn hc_zero hc_div (fun i ↦ sq_nonneg (a i))
    ha_sum
  let Cη : ℝ := M ^ d * C₂ ^ (1 / 2 : ℝ); refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
    sq_nonneg _) (fun k ↦ ?_) (by simpa [mul_zero] using ha8.const_mul Cη)
  have hop_mem i := clm_memLp (opProd B k (i + 1)) (hw₂_mem i)
  have horth s t (hst : s < t) :
      ∫ ω, ⟪opProd B k (s + 1) (w₂ s ω), opProd B k (t + 1) (w₂ t ω)⟫_ℝ ∂P = 0 := by
    refine integral_inner_eq_zero_of_condExp_eq_zero (prevSigma_le_ambient ℱ (t * h))
      (InL0Sub.clm_apply ((hw₂_sub s).mono (prevSigma_mono ℱ (Nat.mul_le_mul_right h hst))
        (prevSigma_le_ambient ℱ (t * h))) fun u ↦ inL0Sub_const (prevSigma_le_ambient ℱ (t * h))
        (opProd B k (s + 1) u)) (hop_mem s) (hop_mem t) ?_
    filter_upwards [((opProd B k (t + 1)).comp_condExp_comm (m := prevSigma ℱ (t * h))
      ((hw₂_mem t).integrable one_le_two)).symm, hw₂_ce0 t] with ω h1 h2
    change P[opProd B k (t + 1) ∘ w₂ t | prevSigma ℱ (t * h)] ω = 0
    rw [h1, Function.comp_apply, show P[w₂ t | prevSigma ℱ (t * h)] ω = 0 from h2, map_zero]
  rw [integral_sum_sq_eq_sum_of_orthog (Finset.Ico m (k + 1)) (fun i _ ↦ hop_mem i) fun s _ t _
    hne ↦ hne.lt_or_gt.elim (horth s t) fun h ↦ by simpa only [real_inner_comm] using horth t s h]
  have hterm_le i : ∫ ω, ‖opProd B k (i + 1) (w₂ i ω)‖ ^ 2 ∂P ≤
      Cη * (a i ^ 2 * (∫ ω, ‖opProd B k (i + 1) (η i ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)) := by
    have hi_nn : 0 ≤ ∫ ω, ‖opProd B k (i + 1) (η i ω)‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h1_le : (∫ ω, ‖opProd B k (i + 1) (η i ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ Cη := by
      have hint : ∫ ω, ‖opProd B k (i + 1) (η i ω)‖ ^ 2 ∂P ≤ (M ^ d) ^ 2 * C₂ :=
        (integral_mono (memLp_sq (clm_memLp (opProd B k (i + 1)) (hη_mem i)))
          ((memLp_sq (hη_mem i)).const_mul ((M ^ d) ^ 2)) fun ω ↦ by
            rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hMd (i + 1) k (η i ω)) 2).trans
          (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hη_bound i) (sq_nonneg _))
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt hint).trans_eq (by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow])
    have hw_sq : ∫ ω, ‖opProd B k (i + 1) (w₂ i ω)‖ ^ 2 ∂P =
        a i ^ 2 * ∫ ω, ‖opProd B k (i + 1) (η i ω)‖ ^ 2 ∂P := by
      simp_rw [show ∀ ω, w₂ i ω = a i • η i ω from fun ω ↦ by
        dsimp [η]; rw [smul_smul, mul_inv_cancel₀ (ha_pos i).ne', one_smul], map_smul,
        norm_smul, Real.norm_of_nonneg (ha_pos i).le, mul_pow, integral_const_mul]
    rw [hw_sq]; nth_rw 1 [← Real.mul_self_sqrt hi_nn]; rw [Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le
      (Real.rpow_nonneg hi_nn _)) (sq_nonneg _)).trans_eq (by ring)
  refine (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans ?_; rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i ↦ a i ^ 2 * (∫ ω, ‖opProd B k (i + 1) (η i ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ))
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
    fun _ _ _ ↦ by positivity) (by positivity)).trans_eq (by simp only [one_div]; rfl)

private lemma henandelemma_build_w [IsProbabilityMeasure P] {A : Matrix V V ℝ}
    (hA : IsWeightedAdjMatrix A) {a b : ℕ → ℝ} (hc1 : Condition1 a b) (hc2 : Condition2 a b)
    {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H) {h : ℕ} (hh : 0 < h)
    {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hHm : HasHMom P ℱ H h ρ₀) {y : ℕ → Ω → NodeSpace V X}
    (hy_ad : IsAdaptiveSeq P (fun k ↦ prevSigma ℱ ((k + 1) * h)) y)
    (hy_bdd : IsLpBounded P 2 y) (n₀ : ℕ) :
    ∃ w : ℕ → Ω → NodeSpace V X, IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) w ∧
      IsLpBounded P 2 w ∧ (∀ k, InL0Sub P (prevSigma ℱ (k * h)) (w k)) ∧ (∀ k, MemLp (w k) 2 P) ∧
      (∀ ω, w (n₀ + 1) ω = y n₀ ω) ∧ (∀ i, n₀ + 1 ≤ i → ∀ ω, w (i + 1) ω =
        (ContinuousLinearMap.id ℝ (NodeSpace V X) -
          ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h), algDriftOp A a b H s ω) (w i ω)) ∧
      (∀ k, n₀ + 1 ≤ k → ∀ ω, opProd (fun j ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) -
        ∑ s ∈ Finset.Ico (j * h) ((j + 1) * h), algDriftOp A a b H s ω) k (n₀ + 1) (y n₀ ω) =
        w (k + 1) ω) := by
  obtain ⟨_, _, Cy, hCy⟩ := isLpBounded_iff.mp hy_bdd
  have hy_n₀_sub := (isAdaptiveSeq_iff.mp hy_ad).2 n₀
  have hy_n₀_mem := memLp_of_isAdaptive_isLpBounded hy_ad hy_bdd n₀
  obtain ⟨d₃, hd₃, hblk_bnd⟩ := hhhlemma_block_bound hA hc1 hc2
    (fun k u ↦ hasHAdapt_drift_apply hHa k u) hh hρ hHm.1 hHm.2
  let Tblk j ω := ContinuousLinearMap.id ℝ (NodeSpace V X) -
    ∑ s ∈ Finset.Ico (j * h) ((j + 1) * h), algDriftOp A a b H s ω
  let m := n₀ + 1; let w k ω := if m ≤ k then opProdIco (fun j ↦ Tblk j ω) m k (y n₀ ω) else 0
  have hw_sub k : InL0Sub P (prevSigma ℱ (k * h)) (w k) := by
    by_cases hmk : m ≤ k <;> simp only [w, hmk, ↓reduceIte]
    · refine inL0Sub_opProdIco (fun j ↦ prevSigma_le_ambient ℱ (j * h)) (fun _ _ hij ↦
        prevSigma_mono ℱ (Nat.mul_le_mul_right h hij)) (fun j u ↦ ?_) hmk hy_n₀_sub
      simp only [Tblk, sub_apply, id_apply, sum_apply]; exact inL0Sub_sub (inL0Sub_const
        (prevSigma_le_ambient ℱ ((j + 1) * h)) u) (inL0Sub_sum (prevSigma_le_ambient ℱ
        ((j + 1) * h)) _ fun r hr ↦ (hasHAdapt_drift_apply hHa r u).mono
        (prevSigma_succ ℱ r ▸ prevSigma_mono ℱ (Finset.mem_Ico.mp hr).2)
        (prevSigma_le_ambient ℱ ((j + 1) * h)))
    · exact inL0Sub_const (prevSigma_le_ambient ℱ (k * h)) 0
  have hw_mem k : MemLp (w k) 2 P ∧ ∫ ω, ‖w k ω‖ ^ 2 ∂P ≤ d₃ * max Cy 0 := by
    by_cases hmk : m ≤ k
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hblk := hblk_bnd n₀ r (y n₀) hy_n₀_sub hy_n₀_mem
      rw [show w (r + 1) = fun ω ↦ opProd (fun j ↦ Tblk j ω) r (n₀ + 1) (y n₀ ω) from
        funext fun ω ↦ by simp only [w, hmk, ↓reduceIte, opProd_def, m]]
      have hyn : ∫ ω, ‖y n₀ ω‖ ^ 2 ∂P ≤ Cy := by simpa using hCy n₀
      exact ⟨hblk.1, hblk.2.trans (mul_le_mul_of_nonneg_left (hyn.trans (le_max_left Cy 0))
        hd₃.le)⟩
    · exact ⟨(MemLp.zero (p := 2) (μ := P)).ae_eq (ae_of_all _ fun ω ↦ by simp [w, hmk]),
        by simp [w, hmk, mul_nonneg hd₃.le (le_max_right Cy 0)]⟩
  exact ⟨w, isAdaptiveSeq_iff.mpr ⟨isFilterSeq_iff.mpr ⟨fun k ↦ prevSigma_le_ambient ℱ (k * h),
    fun _ _ hnm ↦ prevSigma_mono ℱ (Nat.mul_le_mul_right h hnm)⟩, hw_sub⟩,
    isLpBounded_two_of_memLp (fun k ↦ (hw_mem k).1) (fun k ↦ (hw_mem k).2), hw_sub,
    fun k ↦ (hw_mem k).1, fun ω ↦ by simp [w, m], fun i hi ω ↦ by
      dsimp only [w, m]
      simp only [hi, Nat.le_succ_of_le hi, ↓reduceIte,
        opProdIco_succ_right (fun j ↦ Tblk j ω) hi, comp_apply]; rfl,
    fun k hk ω ↦ by simp only [w, Nat.le_succ_of_le hk, ↓reduceIte, opProd_def, m]; rfl⟩

private lemma henandelemma_w2_prop [IsProbabilityMeasure P] {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_anti : Antitone a) {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H)
    {h : ℕ} (hh : 0 < h) {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hHm : HasHMom P ℱ H h ρ₀)
    {w : ℕ → Ω → NodeSpace V X} (hw_sub : ∀ k, InL0Sub P (prevSigma ℱ (k * h)) (w k))
    (hw_mem : ∀ k, MemLp (w k) 2 P) (i : ℕ) :
    let w₂ : Ω → NodeSpace V X := fun ω ↦ ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h), a s •
      (P[fun ω' ↦ ((diagOp fun j ↦ H s j ω').adjoint ∘L
          diagOp fun j ↦ H s j ω') (w i ω') | prevSigma ℱ (i * h)] ω -
        ((diagOp fun j ↦ H s j ω).adjoint ∘L diagOp fun j ↦ H s j ω) (w i ω))
    InL0Sub P (prevSigma ℱ ((i + 1) * h)) w₂ ∧ MemLp w₂ 2 P ∧
      P[w₂ | prevSigma ℱ (i * h)] =ᵐ[P] 0 ∧
      ∫ ω, ‖w₂ ω‖ ^ 2 ∂P ≤ 4 * (h : ℝ) ^ 2 * ρ₀ ^ 2 * a i ^ 2 * ∫ ω, ‖w i ω‖ ^ 2 ∂P := by
  intro w₂; let G := prevSigma ℱ (i * h); have hG := prevSigma_le_ambient ℱ (i * h)
  have : SigmaFinite (P.trim hG) := inferInstance; let I := Finset.Ico (i * h) ((i + 1) * h)
  let φ s ω := ((diagOp fun j ↦ H s j ω).adjoint ∘L diagOp fun j ↦ H s j ω) (w i ω)
  have hφ s (his : i * h ≤ s) : InL0Sub P (prevSigma ℱ (s + 1)) (φ s) ∧ MemLp (φ s) 2 P ∧
      MemLp (P[φ s | G]) 2 P ∧ ∫ ω, ‖φ s ω‖ ^ 2 ∂P ≤ ρ₀ ^ 2 * ∫ ω, ‖w i ω‖ ^ 2 ∂P ∧
      ∫ ω, ‖P[φ s | G] ω‖ ^ 2 ∂P ≤ ρ₀ ^ 2 * ∫ ω, ‖w i ω‖ ^ 2 ∂P := by
    obtain ⟨hs_sub, hs_mem, hs_int⟩ :=
      diagOp_self_apply_memLp hHa hh hρ hHm (prevSigma_mono ℱ his) (hw_sub i) (hw_mem i)
    obtain ⟨hc_mem, hc_int⟩ := integral_condExp_sq_le G hs_mem
    exact ⟨hs_sub, hs_mem, hc_mem, hs_int, hc_int.trans hs_int⟩
  have hS_mem : MemLp w₂ 2 P := memLp_two_sum I fun s hs ↦
    have hp := hφ s (Finset.mem_Ico.mp hs).1; (hp.2.2.1.sub hp.2.1).const_smul (a s)
  have hcard : (I.card : ℝ) = h := by rw [Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left]
  have hterm_int s (hs : s ∈ I) : Integrable (fun ω ↦ ‖P[φ s | G] ω‖ ^ 2 + ‖φ s ω‖ ^ 2) P :=
    have hp := hφ s (Finset.mem_Ico.mp hs).1; (memLp_sq hp.2.2.1).add (memLp_sq hp.2.1)
  refine ⟨inL0Sub_sum (prevSigma_le_ambient ℱ ((i + 1) * h)) I fun s hs ↦ inL0Sub_smul (a s)
    (inL0Sub_sub ((inL0Sub_iff.mpr ⟨hG, (stronglyMeasurable_condExp (m := G)).aestronglyMeasurable
      ⟩ : InL0Sub P G (P[φ s | G])).mono (prevSigma_mono ℱ (Nat.mul_le_mul_right h (Nat.le_succ
      i))) (prevSigma_le_ambient ℱ ((i + 1) * h))) ((hφ s (Finset.mem_Ico.mp hs).1).1.mono
      (prevSigma_mono ℱ (Finset.mem_Ico.mp hs).2) (prevSigma_le_ambient ℱ ((i + 1) * h)))),
    hS_mem, ?_, ?_⟩
  · have h0_s s (hs : s ∈ I) : P[a s • (P[φ s | G] - φ s) | G] =ᵐ[P] 0 := by
      filter_upwards [condExp_smul (a s) (P[φ s | G] - φ s) G, condExp_sub (integrable_condExp :
          Integrable (P[φ s | G]) P) ((hφ s (Finset.mem_Ico.mp hs).1).2.1.integrable one_le_two)
          G, condExp_condExp_of_le le_rfl hG (f := φ s)] with ω hsm hsb hce
      rw [hsm, Pi.smul_apply, hsb, Pi.sub_apply, hce, sub_self, smul_zero, Pi.zero_apply]
    filter_upwards [condExp_congr_ae (ae_of_all _ fun ω ↦ (Finset.sum_apply ω I fun s ω' ↦ a s •
        (P[φ s | G] ω' - φ s ω')).symm), condExp_finsetSum (s := I) (fun s hs ↦ ((hφ s
        (Finset.mem_Ico.mp hs).1).2.2.1.sub (hφ s (Finset.mem_Ico.mp hs).1).2.1).const_smul (a s)
        |>.integrable one_le_two) G, I.eventually_all.mpr h0_s] with ω hc hsum h0
    rw [hc]; change P[∑ s ∈ I, a s • (P[φ s | G] - φ s) | G] ω = (0 : NodeSpace V X)
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun s hs ↦ (h0 s hs).trans (Pi.zero_apply ω)
  · refine (integral_mono (memLp_sq hS_mem) ((integrable_finsetSum I hterm_int).const_mul
      (2 * (h : ℝ) * a i ^ 2)) fun ω ↦ ?_).trans ?_
    · have h1 : ‖w₂ ω‖ ≤ a i * ∑ s ∈ I, ‖P[φ s | G] ω - φ s ω‖ := by
        rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (ha_pos s).le]; exact mul_le_mul_of_nonneg_right
          (ha_anti ((Nat.le_mul_of_pos_right i hh).trans (Finset.mem_Ico.mp hs).1)) (norm_nonneg _)
      have hcs := (sq_sum_le_card_mul_sum_sq (s := I)
        (f := fun s ↦ ‖P[φ s | G] ω - φ s ω‖)).trans_eq (by rw [hcard])
      have h3 : ∑ s ∈ I, ‖P[φ s | G] ω - φ s ω‖ ^ 2 ≤ 2 * ∑ s ∈ I, (‖P[φ s | G] ω‖ ^ 2 +
          ‖φ s ω‖ ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ ↦ (norm_sub_sq_le _ _).trans_eq (by ring)
      exact ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)).trans
        ((mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left h3
          (Nat.cast_nonneg h))) (sq_nonneg _)).trans_eq (by ring))
    · rw [integral_const_mul, integral_finsetSum I hterm_int]
      have hsum_le : ∑ s ∈ I, ∫ ω, (‖P[φ s | G] ω‖ ^ 2 + ‖φ s ω‖ ^ 2) ∂P ≤
          2 * (h : ℝ) * ρ₀ ^ 2 * ∫ ω, ‖w i ω‖ ^ 2 ∂P :=
        (Finset.sum_le_sum (g := fun _ ↦ 2 * ρ₀ ^ 2 * ∫ ω, ‖w i ω‖ ^ 2 ∂P) fun s hs ↦ by
          have hp := hφ s (Finset.mem_Ico.mp hs).1
          rw [integral_add (memLp_sq hp.2.2.1) (memLp_sq hp.2.1)]
          linarith [hp.2.2.2.1, hp.2.2.2.2]).trans_eq (by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring)
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)

private lemma inL0Sub_driftNormSum_and_bound {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A)
    {a b : ℕ → ℝ} {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H) (h i n : ℕ) :
    InL0Sub P (prevSigma ℱ (i * h + n))
        (fun ω ↦ driftNormSum (fun s ↦ algDriftOp A a b H s ω) (i * h) n) ∧
      InL0Sub P (prevSigma ℱ (i * h + n))
        (fun ω ↦ driftRemBound (fun s ↦ algDriftOp A a b H s ω) (i * h) n) := by
  have h0 k : InL0Sub P (prevSigma ℱ (k + 1)) (fun ω ↦ ‖algDriftOp A a b H k ω‖) :=
    inL0Sub_algDriftOp_norm_zero hA hHa k
  have hS m := inL0Sub_sum (prevSigma_le_ambient ℱ (i * h + m)) (Finset.range m) fun t ht ↦
    (h0 (i * h + t)).mono (prevSigma_mono ℱ (by have := Finset.mem_range.mp ht; omega))
      (prevSigma_le_ambient ℱ (i * h + m))
  refine ⟨hS n, ?_⟩; induction n with
  | zero => exact inL0Sub_const (prevSigma_le_ambient ℱ (i * h + 0)) 0
  | succ n ih =>
    have hle := prevSigma_mono ℱ (Nat.le_succ (i * h + n))
    have hm := prevSigma_le_ambient ℱ (i * h + (n + 1))
    rw [show i * h + (n + 1) = (i * h + n) + 1 from rfl] at hm ⊢
    exact inL0Sub_add (inL0Sub_mul
      (inL0Sub_id_sub_algDriftOp_norm_step hA hHa (i * h + n)) (ih.mono hle hm))
      (inL0Sub_mul (h0 (i * h + n)) ((hS n).mono hle hm))

private noncomputable def driftRemSqConst (KB M₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 * KB * driftRemSqConst KB M₀ n + 2 * (n : ℝ) ^ 2 * M₀ ^ 2

private lemma driftRemBound_sq_condExp_le [IsProbabilityMeasure P] {A : Matrix V V ℝ}
    (hA : IsWeightedAdjMatrix A) {a b : ℕ → ℝ} (hc1 : Condition1 a b)
    {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H) {h : ℕ} (hh : 0 < h)
    {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hHm : HasHMom P ℱ H h ρ₀) :
    ∃ C_rem : ℕ → ℝ, (∀ n, 0 ≤ C_rem n) ∧ ∀ i n : ℕ,
      Integrable (fun ω ↦ driftRemBound (fun s ↦ algDriftOp A a b H s ω) (i * h) n ^ 2) P ∧
      P[fun ω ↦ driftRemBound (fun s ↦ algDriftOp A a b H s ω) (i * h) n ^ 2 |
        prevSigma ℱ (i * h)] ≤ᵐ[P] fun _ ↦ C_rem n * (a i ^ 2 + b i ^ 2) ^ 2 := by
  obtain ⟨ha_pos, hb_pos, ha_anti, hb_anti⟩ := condition1_iff.mp hc1
  let idV := ContinuousLinearMap.id ℝ (NodeSpace V X); let D s ω := algDriftOp A a b H s ω
  let cL := ‖kroneckerId (X := X) (lapMatrix A)‖; let M₀ : ℝ := 2 * ρ₀ ^ 2 + 2 * cL ^ 2
  let KB : ℝ := 2 + 2 * M₀ * (a 0 ^ 2 + b 0 ^ 2); have hKB : 0 ≤ KB := by positivity
  have hC_nn n : 0 ≤ driftRemSqConst KB M₀ n := by
    induction n with | zero => exact le_rfl | succ _ _ => dsimp [driftRemSqConst]; positivity
  have hD_bnd k : Integrable (fun ω ↦ ‖D k ω‖ ^ 2) P ∧ ∀ j ≤ k,
      P[fun ω ↦ ‖D k ω‖ ^ 2 | prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ M₀ * (a j ^ 2 + b j ^ 2) := by
    obtain ⟨hi, hc⟩ := algDriftOp_sq_condExp_le hA hc1 hHa hh hρ hHm k
    refine ⟨hi, fun j hjk ↦ hc.mono fun _ hω ↦ hω.trans ?_⟩
    have := pow_le_pow_left₀ (ha_pos k).le (ha_anti hjk) 2
    have := pow_le_pow_left₀ (hb_pos k).le (hb_anti hjk) 2; dsimp [M₀, cL]; nlinarith
  have hB_bnd k : Integrable (fun ω ↦ ‖idV - D k ω‖ ^ 2) P ∧
      P[fun ω ↦ ‖idV - D k ω‖ ^ 2 | prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ KB := by
    have hpt ω : ‖idV - D k ω‖ ^ 2 ≤ 2 * (1 : ℝ) + 2 * ‖D k ω‖ ^ 2 := by
      have : ‖idV‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg idV) norm_id_le
      linarith [norm_sub_sq_le idV (D k ω)]
    have hBi := ((integrable_const (2 : ℝ)).add ((hD_bnd k).1.smul (2 : ℝ))).mono'
      ((inL0Sub_id_sub_algDriftOp_norm_step hA hHa k).aestronglyMeasurable.pow 2)
      (ae_of_all _ fun ω ↦ by
        simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        linarith [hpt ω])
    refine ⟨hBi, (condExp_le_of_le_mul_add_mul (prevSigma_le_ambient ℱ k) zero_le_two zero_le_two
      hBi (integrable_const (1 : ℝ)) (hD_bnd k).1 hpt (C₁ := (1 : ℝ))
      (C₂ := M₀ * (a 0 ^ 2 + b 0 ^ 2)) (Eventually.of_forall (condExp_const (μ := P)
      (prevSigma_le_ambient ℱ k) (1 : ℝ)).le) ((hD_bnd k).2 0 (Nat.zero_le k))).mono
      fun _ hω ↦ hω.trans_eq (by dsimp [KB]; ring)⟩
  refine ⟨driftRemSqConst KB M₀, hC_nn, fun i n ↦ ?_⟩
  have hS m : Integrable (fun ω ↦ driftNormSum (fun s ↦ D s ω) (i * h) m ^ 2) P ∧
      P[fun ω ↦ driftNormSum (fun s ↦ D s ω) (i * h) m ^ 2 | prevSigma ℱ (i * h)] ≤ᵐ[P]
        fun _ ↦ (m : ℝ) ^ 2 * M₀ * (a i ^ 2 + b i ^ 2) := by
    let G₀ := prevSigma ℱ (i * h)
    have : SigmaFinite (P.trim (prevSigma_le_ambient ℱ (i * h))) := inferInstance
    have hpt ω : driftNormSum (fun s ↦ D s ω) (i * h) m ^ 2 ≤
        (m : ℝ) * ∑ t ∈ Finset.range m, ‖D (i * h + t) ω‖ ^ 2 := by
      simpa [driftNormSum, Finset.card_range] using sq_sum_le_card_mul_sum_sq
        (s := Finset.range m) (f := fun t ↦ ‖D (i * h + t) ω‖)
    have hdom := (integrable_finsetSum (Finset.range m) fun t _ ↦
      (hD_bnd (i * h + t)).1).smul (m : ℝ)
    have hSi := hdom.mono' ((inL0Sub_driftNormSum_and_bound (P := P) (a := a) (b := b)
      hA hHa h i m).1.aestronglyMeasurable.pow 2) (ae_of_all _ fun ω ↦ by
        simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
    refine ⟨hSi, ?_⟩; filter_upwards [condExp_mono (m := G₀) hSi hdom (ae_of_all _ hpt),
      condExp_smul (m : ℝ) (fun ω ↦ ∑ t ∈ Finset.range m, ‖D (i * h + t) ω‖ ^ 2) G₀,
      condExp_congr_ae (ae_of_all _ fun ω ↦ (Finset.sum_apply ω (Finset.range m)
        fun t ω' ↦ ‖D (i * h + t) ω'‖ ^ 2).symm),
      condExp_finsetSum (fun t _ ↦ (hD_bnd (i * h + t)).1) G₀, (Finset.range m).eventually_all.mpr
      fun t _ ↦ condExp_tower_le (prevSigma_mono ℱ (Nat.le_add_right _ _))
        (prevSigma_le_ambient ℱ (i * h + t)) ((hD_bnd (i * h + t)).2 i
          ((Nat.le_mul_of_pos_right i hh).trans (Nat.le_add_right _ _)))] with ω hcm hcs hc hs hf
    exact (hcm.trans_eq (by rw [hcs, Pi.smul_apply, smul_eq_mul, hc, hs, Finset.sum_apply])).trans
      ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hf).trans_eq (by rw [Finset.sum_const,
        Finset.card_range, nsmul_eq_mul])) (Nat.cast_nonneg m)).trans_eq (by ring))
  induction n with
  | zero =>
    refine ⟨(integrable_zero _ _ _).congr (ae_of_all _ fun _ ↦ by simp [driftRemBound]), ?_⟩
    simp only [driftRemBound, zero_pow two_ne_zero, condExp_const
      (prevSigma_le_ambient ℱ (i * h)), driftRemSqConst, zero_mul]; exact ae_of_all _ fun _ ↦ le_rfl
  | succ n ih =>
    let G := prevSigma ℱ (i * h + n); have hG := prevSigma_le_ambient ℱ (i * h + n)
    have hsub := inL0Sub_driftNormSum_and_bound (P := P) (a := a) (b := b) hA hHa h i n
    let f₁ ω := ‖idV - D (i * h + n) ω‖ ^ 2 * driftRemBound (fun s ↦ D s ω) (i * h) n ^ 2
    let f₂ ω := ‖D (i * h + n) ω‖ ^ 2 * driftNormSum (fun s ↦ D s ω) (i * h) n ^ 2
    obtain ⟨hp1_int, hp1_ce⟩ := integrable_mul_condExp_le
      (prevSigma_mono ℱ (Nat.le_add_right _ _)) hG (fun _ ↦ sq_nonneg _) (hB_bnd (i * h + n)).1
      (hB_bnd (i * h + n)).2 hKB (fun _ ↦ sq_nonneg _)
      (inL0Sub_iff.mpr ⟨hG, (inL0Sub_iff.mp hsub.2).2.pow 2⟩) ih.1
    obtain ⟨hp2_int, hp2_ce⟩ := integrable_mul_condExp_le
      (prevSigma_mono ℱ (Nat.le_add_right _ _)) hG (fun _ ↦ sq_nonneg _) (hD_bnd (i * h + n)).1
      ((hD_bnd (i * h + n)).2 i ((Nat.le_mul_of_pos_right i hh).trans (Nat.le_add_right _ _)))
      (by positivity) (fun _ ↦ sq_nonneg _) (inL0Sub_iff.mpr ⟨hG, (inL0Sub_iff.mp
      hsub.1).2.pow 2⟩) (hS n).1
    have hpt ω : driftRemBound (fun s ↦ D s ω) (i * h) (n + 1) ^ 2 ≤ 2 * f₁ ω + 2 * f₂ ω := by
      dsimp [driftRemBound, f₁, f₂]; nlinarith [sq_nonneg (‖idV - D (i * h + n) ω‖ *
        driftRemBound (fun s ↦ D s ω) (i * h) n - ‖D (i * h + n) ω‖ *
          driftNormSum (fun s ↦ D s ω) (i * h) n)]
    have hRi := ((hp1_int.smul (2 : ℝ)).add (hp2_int.smul (2 : ℝ))).mono'
      ((inL0Sub_driftNormSum_and_bound (P := P) (a := a) (b := b)
        hA hHa h i (n + 1)).2.aestronglyMeasurable.pow 2) (ae_of_all _ fun ω ↦ by
        simp only [Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt ω)
    refine ⟨hRi, (condExp_le_of_le_mul_add_mul (prevSigma_le_ambient ℱ (i * h)) zero_le_two
      zero_le_two hRi hp1_int hp2_int hpt (hp1_ce.trans (ih.2.mono fun _ hω ↦
        mul_le_mul_of_nonneg_left hω hKB)) (hp2_ce.trans ((hS n).2.mono fun _ hω ↦
        mul_le_mul_of_nonneg_left hω (by positivity)))).mono fun _ hω ↦ hω.trans_eq (by
        dsimp [driftRemSqConst]; ring)⟩

private noncomputable def yibanRemVec (A : Matrix V V ℝ) (a b : ℕ → ℝ)
    (H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j) (h : ℕ) (u : ℕ → Ω → NodeSpace V X)
    (i : ℕ) (ω : Ω) : NodeSpace V X :=
  (a i ^ 2 + b i ^ 2)⁻¹ • driftRem (fun s ↦ algDriftOp A a b H s ω) (i * h) h (u i ω)

private lemma yiban_rem_isLpBounded [IsProbabilityMeasure P] {A : Matrix V V ℝ}
    (hA : IsWeightedAdjMatrix A) {a b : ℕ → ℝ} (hc1 : Condition1 a b)
    {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H) {h : ℕ} (hh : 0 < h)
    {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hHm : HasHMom P ℱ H h ρ₀) (u : ℕ → Ω → NodeSpace V X)
    (hu_sub : ∀ j, InL0Sub P (prevSigma ℱ (j * h)) (u j)) (hu_mem : ∀ j, MemLp (u j) 2 P)
    {Cu : ℝ} (hu_bnd : ∀ j, ∫ ω, ‖u j ω‖ ^ 2 ∂P ≤ Cu) :
    ∃ C_rem : ℝ, 0 ≤ C_rem ∧
      IsAdaptiveSeq P (fun k ↦ prevSigma ℱ ((k + 1) * h)) (yibanRemVec A a b H h u) ∧
      (∀ i, MemLp (yibanRemVec A a b H h u i) 2 P ∧
        ∫ ω, ‖yibanRemVec A a b H h u i ω‖ ^ 2 ∂P ≤ C_rem * Cu) ∧
      IsLpBounded P 2 (yibanRemVec A a b H h u) := by
  obtain ⟨ha_pos, hb_pos, _, _⟩ := condition1_iff.mp hc1
  obtain ⟨C_r, hC_r_nn, hrem_bnd⟩ := driftRemBound_sq_condExp_le hA hc1 hHa hh hρ hHm
  let γ i := a i ^ 2 + b i ^ 2
  have hγ_pos i : 0 < γ i := add_pos (pow_pos (ha_pos i) 2) (pow_pos (hb_pos i) 2)
  have hR_ad : IsAdaptiveSeq P (fun k ↦ prevSigma ℱ ((k + 1) * h)) (yibanRemVec A a b H h u) := by
    refine isAdaptiveSeq_iff.mpr ⟨isFilterSeq_prevSigma_blk ℱ h, fun i ↦ ?_⟩
    have hm1 := prevSigma_le_ambient ℱ ((i + 1) * h)
    have hui := (hu_sub i).mono (prevSigma_mono ℱ (Nat.mul_le_mul_right h (Nat.le_succ i))) hm1
    rw [show yibanRemVec A a b H h u i = fun ω ↦ (γ i)⁻¹ • (opProdIco (fun s ↦
        ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H s ω) (i * h) ((i + 1) * h)
        (u i ω) - (u i ω - ∑ t ∈ Finset.range h, algDriftOp A a b H (i * h + t) ω (u i ω))) from
      funext fun ω ↦ by dsimp only [yibanRemVec, γ, driftRem]; rw [sub_apply, sub_apply, id_apply,
        sum_apply, opProdIco_def, Nat.succ_mul, Nat.add_sub_cancel_left]]
    exact inL0Sub_smul (γ i)⁻¹ (inL0Sub_sub (inL0Sub_opProdIco_apply (A := A) (a := a) (b := b)
      hHa (Nat.mul_le_mul_right h (Nat.le_succ i)) (hu_sub i)) (inL0Sub_sub hui (inL0Sub_sum hm1
      (Finset.range h) fun t ht ↦ InL0Sub.clm_apply hui fun v ↦ (prevSigma_succ ℱ (i * h + t) ▸
        hasHAdapt_drift_apply hHa (i * h + t) v).mono (prevSigma_mono ℱ (by
          have := Finset.mem_range.mp ht; rw [Nat.succ_mul]; omega)) hm1)))
  have hR_mem i : MemLp (yibanRemVec A a b H h u i) 2 P ∧
      ∫ ω, ‖yibanRemVec A a b H h u i ω‖ ^ 2 ∂P ≤ C_r h * Cu := by
    have hR_sub := (isAdaptiveSeq_iff.mp hR_ad).2 i; have hG := prevSigma_le_ambient ℱ (i * h)
    obtain ⟨hprod_int, hprod_ce⟩ := integrable_mul_condExp_le le_rfl hG (fun _ ↦ sq_nonneg _)
      (hrem_bnd i h).1 (hrem_bnd i h).2 (mul_nonneg (hC_r_nn h) (sq_nonneg _))
      (fun _ ↦ sq_nonneg _) (inL0Sub_sq_norm (hu_sub i)) (memLp_sq (hu_mem i))
    have hpt ω : ‖yibanRemVec A a b H h u i ω‖ ^ 2 ≤ (γ i)⁻¹ ^ 2 *
        (driftRemBound (fun s ↦ algDriftOp A a b H s ω) (i * h) h ^ 2 * ‖u i ω‖ ^ 2) := by
      dsimp only [yibanRemVec]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hγ_pos i).le), mul_pow]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
        (norm_driftRem_apply_le _ _ _ _) 2).trans_eq (mul_pow _ _ _)) (sq_nonneg _)
    have hRi_sq_int : Integrable (fun ω ↦ ‖yibanRemVec A a b H h u i ω‖ ^ 2) P :=
      (hprod_int.const_mul ((γ i)⁻¹ ^ 2)).mono' (hR_sub.aestronglyMeasurable.norm.pow 2)
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
    refine ⟨memLp_of_sq hR_sub.aestronglyMeasurable hRi_sq_int, ?_⟩
    have h1 : ∫ ω, ‖yibanRemVec A a b H h u i ω‖ ^ 2 ∂P ≤
        (γ i)⁻¹ ^ 2 * ∫ ω, driftRemBound (fun s ↦ algDriftOp A a b H s ω) (i * h) h ^ 2 *
          ‖u i ω‖ ^ 2 ∂P := by
      rw [← integral_const_mul]; exact integral_mono hRi_sq_int (hprod_int.const_mul _) hpt
    have h2 : ∫ ω, driftRemBound (fun s ↦ algDriftOp A a b H s ω) (i * h) h ^ 2 * ‖u i ω‖ ^ 2 ∂P
        ≤ C_r h * γ i ^ 2 * ∫ ω, ‖u i ω‖ ^ 2 ∂P := by
      rw [← integral_condExp hG, ← integral_condExp hG (f := fun ω ↦ ‖u i ω‖ ^ 2),
        ← integral_const_mul]
      exact integral_mono_ae integrable_condExp (integrable_condExp.const_mul _) hprod_ce
    have h3 : (γ i)⁻¹ ^ 2 * (C_r h * γ i ^ 2 * ∫ ω, ‖u i ω‖ ^ 2 ∂P) =
        C_r h * ∫ ω, ‖u i ω‖ ^ 2 ∂P := by field_simp [(hγ_pos i).ne']
    exact (h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq h3)).trans
      (mul_le_mul_of_nonneg_left (hu_bnd i) (hC_r_nn h))
  exact ⟨C_r h, hC_r_nn h, hR_ad, hR_mem,
    isLpBounded_two_of_memLp (fun i ↦ (hR_mem i).1) (fun i ↦ (hR_mem i).2)⟩

private lemma yiban_block_decay [IsProbabilityMeasure P] {A : Matrix V V ℝ}
    (hA : IsWeightedAdjMatrix A) {a b : ℕ → ℝ} (hc1 : Condition1 a b) (hc2 : Condition2 a b)
    {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H) {h : ℕ} (hh : 0 < h)
    {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hHm : HasHMom P ℱ H h ρ₀)
    (h_blk : IsLpqStable P 2 2 (fun k ↦ prevSigma ℱ ((k + 1) * h))
      (fun k ω ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) -
        ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h), algDriftOp A a b H s ω))
    (q' : ℕ) {z : Ω → NodeSpace V X} (hz_sub : InL0Sub P (prevSigma ℱ ((q' + 1) * h)) z)
    (hz_mem : MemLp z 2 P) :
    Tendsto (fun r ↦ ∫ ω, ‖opProdIco (fun s ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) -
      algDriftOp A a b H s ω) ((q' + 1) * h) ((r + 1) * h) (z ω)‖ ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨ha_pos, hb_pos, _, _⟩ := condition1_iff.mp hc1
  obtain ⟨ha_sum, hb_sum⟩ := condition2_iff.mp hc2
  have hH_adap k u := hasHAdapt_drift_apply (A := A) (a := a) (b := b) hHa k u
  obtain ⟨d₁, hd₁, h1_bnd⟩ := (lemma1_condExp_bounds hA hc1 hc2 hH_adap hh hρ hHm.1 hHm.2).1
  obtain ⟨d₃, hd₃, hblk_bnd⟩ := hhhlemma_block_bound hA hc1 hc2 hH_adap hh hρ hHm.1 hHm.2
  let m := q' + 1; let B s ω := ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H s ω
  let Bblk j ω := ContinuousLinearMap.id ℝ (NodeSpace V X) -
    ∑ s ∈ Finset.Ico (j * h) ((j + 1) * h), algDriftOp A a b H s ω
  let u j ω := if m ≤ j then opProdIco (fun s ↦ B s ω) (m * h) (j * h) (z ω) else 0
  have hu_sub j : InL0Sub P (prevSigma ℱ (j * h)) (u j) := by
    by_cases hmj : m ≤ j <;> simp only [u, hmj, ↓reduceIte]
    exacts [inL0Sub_opProdIco_apply hHa (Nat.mul_le_mul_right h hmj) hz_sub,
      inL0Sub_const (prevSigma_le_ambient ℱ (j * h)) 0]
  have hu_mem j : MemLp (u j) 2 P ∧ ∫ ω, ‖u j ω‖ ^ 2 ∂P ≤ d₁ * ∫ ω, ‖z ω‖ ^ 2 ∂P := by
    by_cases hmj : m ≤ j
    · obtain ⟨hlp, hce⟩ := h1_bnd m j z hz_sub hz_mem
      have hu_eq : u j = fun ω ↦ opProdIco (fun s ↦ B s ω) (m * h) (j * h) (z ω) :=
        funext fun ω ↦ by simp only [u, hmj, ↓reduceIte]
      exact ⟨hlp.ae_eq (ae_of_all _ fun ω ↦ by rw [hu_eq]), hu_eq ▸
        integral_le_mul_of_condExp_le (prevSigma_le_ambient ℱ (m * h)) (memLp_sq hz_mem) hce⟩
    · exact ⟨MemLp.zero.ae_eq (ae_of_all _ fun ω ↦ by simp [u, hmj]), by
        simp [u, hmj, mul_nonneg hd₁.le (integral_nonneg fun _ ↦ sq_nonneg _)]⟩
  let γ i := a i ^ 2 + b i ^ 2
  have hγ_pos i : 0 < γ i := add_pos (pow_pos (ha_pos i) 2) (pow_pos (hb_pos i) 2)
  obtain ⟨C_r, _, hR_ad, hR_mem, hR_bdd⟩ := yiban_rem_isLpBounded hA hc1 hHa hh hρ hHm u
    hu_sub (fun j ↦ (hu_mem j).1) (fun j ↦ (hu_mem j).2)
  let R_vec := yibanRemVec A a b H h u; let x_seq k ω := if q' ≤ k then z ω else 0
  have hx_ad : IsAdaptiveSeq P (fun k ↦ prevSigma ℱ ((k + 1) * h)) x_seq :=
    isAdaptiveSeq_iff.mpr ⟨(isAdaptiveSeq_iff.mp hR_ad).1, fun k ↦ by
      by_cases hqk : q' ≤ k <;> simp only [x_seq, hqk, ↓reduceIte]
      exacts [hz_sub.mono (prevSigma_mono ℱ (Nat.mul_le_mul_right h (Nat.succ_le_succ hqk)))
        (prevSigma_le_ambient ℱ ((k + 1) * h)),
        inL0Sub_const (prevSigma_le_ambient ℱ ((k + 1) * h)) 0]⟩
  have hx_bdd : IsLpBounded P 2 x_seq := isLpBounded_two_of_memLp (fun k ↦ by
      by_cases hqk : q' ≤ k
      · rw [show x_seq k = z from funext fun ω ↦ by simp [x_seq, hqk]]; exact hz_mem
      · rw [show x_seq k = 0 from funext fun ω ↦ by simp [x_seq, hqk]]; exact MemLp.zero)
    (C := ∫ ω, ‖z ω‖ ^ 2 ∂P) fun k ↦ by
      by_cases hqk : q' ≤ k
      · simp [x_seq, hqk]
      · simpa [x_seq, hqk] using integral_nonneg fun _ ↦ sq_nonneg _
  have ht1 : Tendsto (fun r ↦ ∫ ω, ‖opProd (fun j ↦ Bblk j ω) r m (z ω)‖ ^ 2 ∂P) atTop (𝓝 0) := by
    simpa only [m, x_seq, le_rfl, ↓reduceIte, Real.rpow_two] using
      ((isLpqStable_iff.mp h_blk).2.2.2 x_seq hx_ad hx_bdd q').2
  have hrem_eq i ω : driftRem (fun s ↦ algDriftOp A a b H s ω) (i * h) h (u i ω) = γ i • R_vec i ω
      := by dsimp only [R_vec, yibanRemVec, γ]; rw [smul_smul, mul_inv_cancel₀ (hγ_pos i).ne',
    one_smul]
  have hmem_term r i : MemLp (fun ω ↦ opProd (fun j ↦ Bblk j ω) r (i + 1)
      (driftRem (fun s ↦ algDriftOp A a b H s ω) (i * h) h (u i ω))) 2 P := by
    simp_rw [hrem_eq i, map_smul]; exact (hblk_bnd i r (R_vec i)
      ((isAdaptiveSeq_iff.mp hR_ad).2 i) (hR_mem i).1).1.const_smul (γ i)
  let b_t r i := (∫ ω, ‖opProd (fun j ↦ Bblk j ω) r (i + 1) (R_vec i ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)
  have ht2 : Tendsto (fun r ↦ ∫ ω, ‖∑ i ∈ Finset.Ico m (r + 1), opProd (fun j ↦ Bblk j ω) r
      (i + 1) (driftRem (fun s ↦ algDriftOp A a b H s ω) (i * h) h (u i ω))‖ ^ 2 ∂P)
      atTop (𝓝 0) := by
    let C_b : ℝ := (d₃ * (C_r * (d₁ * ∫ ω, ‖z ω‖ ^ 2 ∂P))) ^ (1 / 2 : ℝ)
    have hbt_lim i : Tendsto (fun k ↦ b_t k i) atTop (𝓝 0) := by
      simpa only [b_t, Real.rpow_two, Function.comp_def,
        show (0 : ℝ) ^ (1 / 2 : ℝ) = 0 from Real.zero_rpow (by norm_num)] using
        ((Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 2)).continuousAt
          (x := 0)).tendsto.comp ((isLpqStable_iff.mp h_blk).2.2.2 R_vec hR_ad hR_bdd i).2
    have hbt_bnd r i : |b_t r i| ≤ C_b := by
      have hnn : 0 ≤ ∫ ω, ‖opProd (fun j ↦ Bblk j ω) r (i + 1) (R_vec i ω)‖ ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      rw [abs_of_nonneg (Real.rpow_nonneg hnn _)]
      exact Real.rpow_le_rpow hnn ((hblk_bnd i r (R_vec i) ((isAdaptiveSeq_iff.mp hR_ad).2 i)
        (hR_mem i).1).2.trans (mul_le_mul_of_nonneg_left (hR_mem i).2 hd₃.le)) (by positivity)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun r ↦ ?_) (by
      simpa only [zero_pow two_ne_zero] using (tendsto_sum_Ico_mul_of_bdd_tendsto_zero (c := C_b) m
        (fun i ↦ (hγ_pos i).le) (ha_sum.add hb_sum) hbt_lim hbt_bnd).pow 2)
    have hsq := integral_sum_sq_le_sq_sum_sqrt (Finset.Ico m (r + 1)) fun i _ ↦ hmem_term r i
    rwa [show ∑ i ∈ Finset.Ico m (r + 1), (∫ ω, ‖opProd (fun j ↦ Bblk j ω) r (i + 1)
        (driftRem (fun s ↦ algDriftOp A a b H s ω) (i * h) h (u i ω))‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) =
        ∑ i ∈ Finset.Ico m (r + 1), γ i * b_t r i from Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [hrem_eq i, map_smul, norm_smul, Real.norm_of_nonneg (hγ_pos i).le, mul_pow,
        integral_const_mul, Real.mul_rpow (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _),
        sq_rpow_half (hγ_pos i).le]; dsimp only [b_t]] at hsq
  have heq_du r (hr : m ≤ r) ω : opProdIco (fun s ↦ B s ω) (m * h) ((r + 1) * h) (z ω) =
      opProd (fun j ↦ Bblk j ω) r m (z ω) + ∑ i ∈ Finset.Ico m (r + 1), opProd (fun j ↦ Bblk j ω)
        r (i + 1) (driftRem (fun s ↦ algDriftOp A a b H s ω) (i * h) h (u i ω)) := by
    have hdu := opProd_duhamel (fun j ↦ Bblk j ω)
      (fun j ↦ driftRem (fun s ↦ algDriftOp A a b H s ω) (j * h) h) hr (fun i ↦ u i ω)
      fun i hi ↦ by
        have hsub : (i + 1) * h - i * h = h := by rw [Nat.succ_mul, Nat.add_sub_cancel_left]
        have hsum_blk : ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h), algDriftOp A a b H s ω =
            ∑ t ∈ Finset.range h, algDriftOp A a b H (i * h + t) ω := by
          rw [Finset.sum_Ico_eq_sum_range, hsub]
        have hblk_eq : Bblk i ω + driftRem (fun s ↦ algDriftOp A a b H s ω) (i * h) h =
            opProdIco (fun s ↦ B s ω) (i * h) ((i + 1) * h) := by
          dsimp only [Bblk, B, driftRem]; rw [opProdIco_def, hsub, hsum_blk, add_sub_cancel]
        rw [hblk_eq]; simp only [u, hi, Nat.le_succ_of_le hi, ↓reduceIte, ← comp_apply,
          opProdIco_comp _ (Nat.mul_le_mul_right h hi) (Nat.mul_le_mul_right h (Nat.le_succ i))]
    have hur : u (r + 1) ω = opProdIco (fun s ↦ B s ω) (m * h) ((r + 1) * h) (z ω) := by
      simp only [u, show m ≤ r + 1 by omega, ↓reduceIte]
    have hum : u m ω = z ω := by simp only [u, le_rfl, ↓reduceIte, opProdIco_of_le, id_apply]
    rwa [hur, hum] at hdu
  change Tendsto (fun r ↦ ∫ ω, ‖opProdIco (fun s ↦ B s ω) (m * h) ((r + 1) * h) (z ω)‖ ^ 2 ∂P)
    atTop (𝓝 0)
  exact tendsto_integral_add_sq_zero (m := m) (fun r _ ↦ (memLp_sq (hu_mem (r + 1)).1).congr
      (ae_of_all _ fun ω ↦ by simp only [u, show m ≤ r + 1 by omega, ↓reduceIte]))
    (fun r ↦ (hblk_bnd q' r z hz_sub hz_mem).1)
    (fun r ↦ memLp_two_sum _ fun i _ ↦ hmem_term r i) heq_du ht1 ht2

private lemma henandelemma_hc_zero [IsProbabilityMeasure P] [Nontrivial (NodeSpace V X)]
    {A : Matrix V V ℝ} {a b : ℕ → ℝ} (hc1 : Condition1 a b) (hc2 : Condition2 a b)
    {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j} (hHa : HasHAdapt P ℱ H) {h : ℕ} (hh : 0 < h)
    {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hHm : HasHMom P ℱ H h ρ₀)
    {HH : NodeSpace V X →L[ℝ] NodeSpace V X} (hHH : IsStrictlyPositive HH) {c : ℕ → ℝ}
    (hc_nn : ∀ k, 0 ≤ c k)
    (h_cond : ∀ x : ℕ → Ω → NodeSpace V X,
      IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) x → IsLpBounded P 2 x →
        ∀ m : ℕ, Tendsto (fun k ↦ ∑ i ∈ Finset.Ico m (k + 1),
          (∫ ω, ‖opProd (fun j ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) - c j • HH) k
            (i + 1) (c i • HH (x i ω) - ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h),
              (a s • P[fun ω' ↦ ((diagOp fun j ↦ H s j ω').adjoint ∘L
                  diagOp fun j ↦ H s j ω') (x i ω') | prevSigma ℱ (i * h)] ω +
                b s • kroneckerId (lapMatrix A) (x i ω)))‖ ^ 2 ∂P) ^ (1 / 2 : ℝ))
          atTop (𝓝 0)) : Tendsto c atTop (𝓝 0) := by
  obtain ⟨z, hz⟩ := exists_ne (0 : NodeSpace V X)
  have hHHz_pos : 0 < ‖HH z‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hp := (isStrictlyPositive_iff.mp hHH).2 z hz
    rw [h0, inner_zero_left] at hp; exact hp.false
  obtain ⟨ha_pos, hb_pos, ha_anti, hb_anti⟩ := condition1_iff.mp hc1
  obtain ⟨ha_sum, hb_sum⟩ := condition2_iff.mp hc2
  let x₀ : ℕ → Ω → NodeSpace V X := fun _ _ ↦ z
  have hx_ad : IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) x₀ :=
    isAdaptiveSeq_iff.mpr ⟨isFilterSeq_iff.mpr ⟨fun k ↦ prevSigma_le_ambient ℱ (k * h),
      fun _ _ hnm ↦ prevSigma_mono ℱ (Nat.mul_le_mul_right h hnm)⟩,
      fun k ↦ inL0Sub_const (prevSigma_le_ambient ℱ (k * h)) z⟩
  have hx_bdd : IsLpBounded P 2 x₀ := isLpBounded_two_of_memLp (fun _ ↦ memLp_const z)
    (C := ‖z‖ ^ 2) fun _ ↦ by dsimp only [x₀]; rw [integral_const, probReal_univ, one_smul]
  let L := kroneckerId (X := X) (lapMatrix A)
  let S k ω := ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h),
    (a s • P[fun ω' ↦ ((diagOp fun j ↦ H s j ω').adjoint ∘L
        diagOp fun j ↦ H s j ω') z | prevSigma ℱ (k * h)] ω + b s • L z)
  let w₁ k ω := c k • HH z - S k ω
  have hw1_tend : Tendsto (fun k ↦ ∫ ω, ‖w₁ k ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have hk_le k : (∫ ω, ‖w₁ k ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.Ico 0 (k + 1),
        (∫ ω, ‖opProd (fun j ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) - c j • HH) k
          (i + 1) (w₁ i ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
      have hterm : (∫ ω, ‖w₁ k ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) =
          (∫ ω, ‖opProd (fun j ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) - c j • HH) k
            (k + 1) (w₁ k ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
        simp only [opProd_of_lt _ (Nat.lt_succ_self k), id_apply]
      rw [hterm]
      exact Finset.single_le_sum (f := fun i ↦ (∫ ω, ‖opProd (fun j ↦
        ContinuousLinearMap.id ℝ (NodeSpace V X) - c j • HH) k (i + 1) (w₁ i ω)‖ ^ 2 ∂P) ^
        (1 / 2 : ℝ)) (fun i _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)
        (Finset.mem_Ico.mpr ⟨Nat.zero_le k, Nat.lt_succ_self k⟩)
    have hsq : Tendsto (fun k ↦ ((∫ ω, ‖w₁ k ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero] using (squeeze_zero
        (fun _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _) hk_le
        (h_cond x₀ hx_ad hx_bdd 0)).pow 2
    exact hsq.congr fun k ↦ rpow_half_sq (integral_nonneg fun _ ↦ sq_nonneg _)
  have hS_mem k : MemLp (S k) 2 P := memLp_two_sum _ fun s hs ↦
    (((diagOp_self_apply_memLp hHa hh hρ hHm (prevSigma_mono ℱ (Finset.mem_Ico.mp hs).1)
      (inL0Sub_const (prevSigma_le_ambient ℱ (k * h)) z) (memLp_const z)).2.1.condExp
      (m := prevSigma ℱ (k * h)) one_le_two).const_smul (a s)).add
      ((memLp_const (L z)).const_smul (b s))
  have hw1_mem k : MemLp (w₁ k) 2 P := (memLp_const (c k • HH z)).sub (hS_mem k)
  have hS_tend : Tendsto (fun k ↦ ∫ ω, ‖S k ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have hcard k : ((Finset.Ico (k * h) ((k + 1) * h)).card : ℝ) = h := by
      rw [Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left]
    have hbd k : ∫ ω, ‖S k ω‖ ^ 2 ∂P ≤
        2 * (h : ℝ) ^ 2 * (ρ₀ ^ 2 * ‖z‖ ^ 2 * a k ^ 2 + ‖L z‖ ^ 2 * b k ^ 2) := by
      have hint s (hs : s ∈ Finset.Ico (k * h) ((k + 1) * h)) :
          Integrable (fun ω ↦ 2 * a s ^ 2 * ‖P[fun ω' ↦ ((diagOp fun j ↦ H s j ω').adjoint ∘L
            diagOp fun j ↦ H s j ω') z | prevSigma ℱ (k * h)] ω‖ ^ 2 +
            2 * b s ^ 2 * ‖L z‖ ^ 2) P := by
        have hp := (diagOp_self_apply_memLp hHa hh hρ hHm
          (prevSigma_mono ℱ (Finset.mem_Ico.mp hs).1)
          (inL0Sub_const (prevSigma_le_ambient ℱ (k * h)) z) (memLp_const z)).2.1
        exact ((memLp_sq (hp.condExp (m := prevSigma ℱ (k * h)) one_le_two)).const_mul _).add
          (integrable_const _)
      have hmono := integral_mono (memLp_sq (hS_mem k)) ((integrable_finsetSum _ hint).const_mul
        (h : ℝ)) fun ω ↦ by
        have hcs := (sq_sum_le_card_mul_sum_sq (s := Finset.Ico (k * h) ((k + 1) * h)) (f := fun s ↦
          ‖a s • P[fun ω' ↦ ((diagOp fun j ↦ H s j ω').adjoint ∘L diagOp fun j ↦ H s j ω') z |
            prevSigma ℱ (k * h)] ω + b s • L z‖)).trans_eq (by rw [hcard k])
        refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs).trans ?_
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ (norm_add_sq_le _ _).trans ?_)
          (Nat.cast_nonneg h)
        rw [norm_smul, Real.norm_of_nonneg (ha_pos s).le, mul_pow,
          norm_smul, Real.norm_of_nonneg (hb_pos s).le, mul_pow]; ring_nf; exact le_rfl
      refine hmono.trans ?_; rw [integral_const_mul, integral_finsetSum _ hint]
      have hsum : ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h), ∫ ω, (2 * a s ^ 2 *
          ‖P[fun ω' ↦ ((diagOp fun j ↦ H s j ω').adjoint ∘L diagOp fun j ↦ H s j ω') z |
            prevSigma ℱ (k * h)] ω‖ ^ 2 + 2 * b s ^ 2 * ‖L z‖ ^ 2) ∂P ≤
          (h : ℝ) * (2 * (ρ₀ ^ 2 * ‖z‖ ^ 2 * a k ^ 2 + ‖L z‖ ^ 2 * b k ^ 2)) := by
        refine (Finset.sum_le_sum fun s hs ↦ ?_).trans_eq (by
          rw [Finset.sum_const, nsmul_eq_mul, hcard k])
        have hp := diagOp_self_apply_memLp hHa hh hρ hHm (prevSigma_mono ℱ (Finset.mem_Ico.mp hs).1)
          (inL0Sub_const (prevSigma_le_ambient ℱ (k * h)) z) (memLp_const z)
        have hce := (integral_condExp_sq_le (prevSigma ℱ (k * h)) hp.2.1).2.trans hp.2.2
        simp only [integral_const, probReal_univ, one_smul] at hce
        have hks : k ≤ s := (Nat.le_mul_of_pos_right k hh).trans (Finset.mem_Ico.mp hs).1
        have ha_sq := pow_le_pow_left₀ (ha_pos s).le (ha_anti hks) 2
        have hb_sq := pow_le_pow_left₀ (hb_pos s).le (hb_anti hks) 2
        rw [integral_add ((memLp_sq (hp.2.1.condExp one_le_two)).const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
        have h1 : a s ^ 2 * ∫ ω, ‖P[fun ω' ↦ ((diagOp fun j ↦ H s j ω').adjoint ∘L
            diagOp fun j ↦ H s j ω') z | prevSigma ℱ (k * h)] ω‖ ^ 2 ∂P ≤
            a k ^ 2 * (ρ₀ ^ 2 * ‖z‖ ^ 2) :=
          (mul_le_mul_of_nonneg_left hce (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_right ha_sq (by positivity))
        have h2 : b s ^ 2 * ‖L z‖ ^ 2 ≤ b k ^ 2 * ‖L z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hb_sq (sq_nonneg _)
        linarith
      exact (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg h)).trans_eq (by ring)
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbd
      (by simpa using ((ha_sum.tendsto_atTop_zero.const_mul (ρ₀ ^ 2 * ‖z‖ ^ 2)).add
        (hb_sum.tendsto_atTop_zero.const_mul (‖L z‖ ^ 2))).const_mul (2 * (h : ℝ) ^ 2))
  have hc_sq : Tendsto (fun k ↦ c k ^ 2 * ‖HH z‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
      (by simpa [add_zero] using (hw1_tend.const_mul 2).add (hS_tend.const_mul 2))
    have h1 : c k ^ 2 * ‖HH z‖ ^ 2 = ∫ ω, ‖w₁ k ω + S k ω‖ ^ 2 ∂P := by
      simp_rw [show ∀ ω, w₁ k ω + S k ω = c k • HH z from fun ω ↦ sub_add_cancel _ _]
      rw [integral_const, probReal_univ, one_smul, norm_smul,
        Real.norm_of_nonneg (hc_nn k), mul_pow]
    rw [h1, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((memLp_sq (hw1_mem k)).const_mul 2) ((memLp_sq (hS_mem k)).const_mul 2)]
    exact integral_mono (memLp_sq ((hw1_mem k).add (hS_mem k)))
      (((memLp_sq (hw1_mem k)).const_mul 2).add ((memLp_sq (hS_mem k)).const_mul 2))
      fun ω ↦ norm_add_sq_le _ _
  have hcsq0 : Tendsto (fun k ↦ c k ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using (hc_sq.div_const (‖HH z‖ ^ 2)).congr fun k ↦
      mul_div_cancel_right₀ _ (sq_pos_of_pos hHHz_pos).ne'
  simpa only [Function.comp_def, Real.sqrt_zero] using
    ((Real.continuous_sqrt.tendsto 0).comp hcsq0).congr fun k ↦ Real.sqrt_sq (hc_nn k)

end Helpers

/-! ### 4. Main stability-chain theorems (`henandelemma` → `yibanxingdejieguo`) -/

/-- Appendix D.9 (, `ZLCL-arXiv-2026-3-30.tex` L3758–3767): `L_2^2`-stability
of `{I_{X^V} - ∑_{s=kh}^{(k+1)h-1} D(s)}` w.r.t. `{ℱ((k+1)h-1)}`. **GENERALIZES**: arbitrary `ℱ`
satisfying `hH_elem`/`hH_le` (no `Assumption1`/`Assumption2`) and `hH_int` guard. -/
theorem lemma_henandelemma {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A)
    {a b : ℕ → ℝ} (hc1 : Condition1 a b) (hc2 : Condition2 a b)
    {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j}
    (hH_elem : ∀ k, IsSOTRandomElement P (fun ω ↦ diagOp fun j ↦ H k j ω))
    (hH_le : ∀ k, genSigma (strongOpTopology (NodeSpace V X) (PiLp 2 Y))
      (fun ω ↦ diagOp fun j ↦ H k j ω) ≤ ℱ k)
    {h : ℕ} (hh : 0 < h) {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    {HH : NodeSpace V X →L[ℝ] NodeSpace V X} (hHH : IsStrictlyPositive HH)
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_div : ¬Summable c)
    (h_cond : ∀ x : ℕ → Ω → NodeSpace V X,
      IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * h)) x → IsLpBounded P 2 x →
        ∀ m : ℕ, Tendsto (fun k ↦ ∑ i ∈ Finset.Ico m (k + 1),
          (∫ ω, ‖opProd (fun j ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) - c j • HH) k (i + 1)
            (c i • HH (x i ω) - ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h),
              (a s • P[fun ω' ↦ ((diagOp fun j ↦ H s j ω').adjoint ∘L
                  diagOp fun j ↦ H s j ω') (x i ω') | prevSigma ℱ (i * h)] ω +
                b s • kroneckerId (lapMatrix A) (x i ω)))‖ ^ 2 ∂P) ^ (1 / 2 : ℝ))
          atTop (𝓝 0))
    (hH_int : ∀ k, Integrable
      (fun ω ↦ ‖(diagOp fun j ↦ H k j ω).adjoint ∘L diagOp fun j ↦ H k j ω‖ ^ (2 ^ max h 2)) P)
    (hH_mom : ∀ k, (fun ω ↦ (P[fun ω' ↦ ‖(diagOp fun j ↦ H k j ω').adjoint ∘L
      diagOp fun j ↦ H k j ω'‖ ^ (2 ^ max h 2) | prevSigma ℱ k] ω) ^
        ((1 : ℝ) / (2 ^ max h 2 : ℕ))) ≤ᵐ[P] fun _ ↦ ρ₀) :
    IsLpqStable P 2 2 (fun k ↦ prevSigma ℱ ((k + 1) * h))
      (fun k ω ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) -
        ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h), algDriftOp A a b H s ω) := by
  by_cases hsub : Subsingleton (NodeSpace V X)
  · refine isLpqStable_iff.mpr ⟨zero_lt_two, zero_lt_two, isFilterSeq_prevSigma_blk ℱ h,
      fun y _ _ n₀ ↦ ?_⟩
    have hz_op (m : ℕ) (ω : Ω) : opProd (fun k ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) -
        ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h), algDriftOp A a b H s ω) m (n₀ + 1) (y n₀ ω) =
        0 := Subsingleton.elim _ 0
    refine ⟨fun m _ ↦ (integrable_zero _ _ _).congr (ae_of_all _ fun ω ↦ by
        simp only [Pi.zero_apply]; rw [hz_op m ω, norm_zero, Real.zero_rpow two_ne_zero]),
      tendsto_const_nhds.congr fun m ↦ by
        simp_rw [hz_op m, norm_zero, Real.zero_rpow two_ne_zero, integral_zero]⟩
  have : Nontrivial (NodeSpace V X) := not_subsingleton_iff_nontrivial.mp hsub
  have hc_zero := henandelemma_hc_zero hc1 hc2 ⟨hH_elem, hH_le⟩ hh hρ ⟨hH_int, hH_mom⟩ hHH hc_nn
    h_cond
  refine isLpqStable_iff.mpr ⟨zero_lt_two, zero_lt_two, isFilterSeq_prevSigma_blk ℱ h,
    fun y hy_ad hy_bdd n₀ ↦ ?_⟩
  obtain ⟨ha_pos, _, _, _⟩ := condition1_iff.mp hc1; obtain ⟨ha_sum, _⟩ := condition2_iff.mp hc2
  have hy_n₀_mem := memLp_of_isAdaptive_isLpBounded hy_ad hy_bdd n₀
  obtain ⟨w, hw_ad, hw_bdd, hw_sub, hw_mem, hw_m, hw_rec, hw_prod⟩ := henandelemma_build_w
    hA hc1 hc2 ⟨hH_elem, hH_le⟩ hh hρ ⟨hH_int, hH_mom⟩ hy_ad hy_bdd n₀
  obtain ⟨_, _, Cw, hCw⟩ := isLpBounded_iff.mp hw_bdd
  let m := n₀ + 1; let idV := ContinuousLinearMap.id ℝ (NodeSpace V X); let B j := idV - c j • HH
  let w₁ i ω := c i • HH (w i ω) - ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h),
    (a s • P[fun ω' ↦ ((diagOp fun j ↦ H s j ω').adjoint ∘L diagOp fun j ↦ H s j ω') (w i ω') |
      prevSigma ℱ (i * h)] ω + b s • kroneckerId (lapMatrix A) (w i ω))
  let w₂ i ω := ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h), a s •
    (P[fun ω' ↦ ((diagOp fun j ↦ H s j ω').adjoint ∘L diagOp fun j ↦ H s j ω') (w i ω') |
      prevSigma ℱ (i * h)] ω - ((diagOp fun j ↦ H s j ω).adjoint ∘L diagOp fun j ↦ H s j ω)
        (w i ω))
  have hw₂_prop i := henandelemma_w2_prop ha_pos (condition1_iff.mp hc1).2.2.1 ⟨hH_elem, hH_le⟩
    hh hρ ⟨hH_int, hH_mom⟩ hw_sub hw_mem i
  have hw₁_mem i : MemLp (w₁ i) 2 P :=
    block_cond_drift_memLp ⟨hH_elem, hH_le⟩ hh hρ ⟨hH_int, hH_mom⟩ HH (c i) (hw_sub i) (hw_mem i)
  have hduh k (hmk : m ≤ k) ω : opProd (fun j ↦ idV -
      ∑ s ∈ Finset.Ico (j * h) ((j + 1) * h), algDriftOp A a b H s ω) k m (y n₀ ω) =
      (opProd B k m (y n₀ ω) + ∑ i ∈ Finset.Ico m (k + 1), opProd B k (i + 1) (w₁ i ω)) +
        ∑ i ∈ Finset.Ico m (k + 1), opProd B k (i + 1) (w₂ i ω) := by
    let C j := c j • HH - ∑ s ∈ Finset.Ico (j * h) ((j + 1) * h), algDriftOp A a b H s ω
    have hdu := opProd_duhamel B C hmk (fun i ↦ w i ω) fun i hi ↦ by
      rw [show B i + C i = idV - ∑ s ∈ Finset.Ico (i * h) ((i + 1) * h), algDriftOp A a b H s ω
        from by ext z; simp only [B, C, sub_apply, sub_add_sub_cancel]]; exact hw_rec i hi ω
    rw [hw_prod k hmk ω, hdu, hw_m ω]; simp_rw [show ∀ i, C i (w i ω) = w₁ i ω + w₂ i ω from
      fun i ↦ by simp only [C, sub_apply, smul_apply, sum_apply, algDriftOp_apply, add_apply, w₁,
        w₂, Finset.sum_add_distrib, smul_sub, Finset.sum_sub_distrib]; abel, map_add,
      Finset.sum_add_distrib, add_assoc]
  have ht₁ : Tendsto (fun k ↦ ∫ ω, ‖opProd B k m (y n₀ ω)‖ ^ 2 ∂P) atTop (𝓝 0) := by
    obtain ⟨⟨M, _, d, _, hMd⟩, hconv⟩ := lemmaA7_general hHH hc_nn hc_zero hc_div
    have hlim := tendsto_integral_of_dominated_convergence (fun ω ↦ (M ^ d) ^ 2 * ‖y n₀ ω‖ ^ 2)
      (fun k ↦ (((opProd B k m).continuous.comp_aestronglyMeasurable
        hy_n₀_mem.aestronglyMeasurable).norm).pow 2) ((memLp_sq hy_n₀_mem).const_mul ((M ^ d) ^ 2))
      (fun k ↦ ae_of_all _ fun ω ↦ by
        dsimp only [Pi.pow_apply]; rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hMd m k (y n₀ ω)) 2)
      (ae_of_all _ fun ω ↦ by simpa only [Pi.pow_apply, norm_zero, zero_pow two_ne_zero] using
        ((hconv m (y n₀ ω)).norm).pow 2)
    simpa only [integral_const, smul_zero, Pi.pow_apply] using hlim
  have hf₁_m k := clm_memLp (opProd B k m) hy_n₀_mem
  have hf₂_m k := memLp_two_sum (Finset.Ico m (k + 1)) fun i _ ↦
    clm_memLp (opProd B k (i + 1)) (hw₁_mem i)
  have ht₂ : Tendsto (fun k ↦ ∫ ω,
      ‖∑ i ∈ Finset.Ico m (k + 1), opProd B k (i + 1) (w₁ i ω)‖ ^ 2 ∂P) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ integral_sum_sq_le_sq_sum_sqrt _ fun i _ ↦ clm_memLp _ (hw₁_mem i))
      (by simpa only [Pi.pow_apply, zero_pow two_ne_zero] using (h_cond w hw_ad hw_bdd m).pow 2)
  refine ⟨fun k hk ↦ (memLp_sq (hw_mem (k + 1))).congr (ae_of_all _ fun ω ↦ by
      simp only [Real.rpow_two, hw_prod k hk ω]), ?_⟩
  simpa only [Real.rpow_two] using tendsto_integral_add_sq_zero (m := m)
    (fun k hk ↦ (memLp_sq (hw_mem (k + 1))).congr (ae_of_all _ fun ω ↦ by
      dsimp only [m] at hk ⊢; rw [hw_prod k hk ω]))
    (fun k ↦ (hf₁_m k).add (hf₂_m k)) (fun k ↦ memLp_two_sum _ fun i _ ↦
      clm_memLp _ (hw₂_prop i).2.1) hduh (tendsto_integral_add_sq_zero (m := 0)
      (fun k _ ↦ memLp_sq ((hf₁_m k).add (hf₂_m k))) hf₁_m hf₂_m (fun _ _ _ ↦ rfl) ht₁ ht₂)
    (henandelemma_ht3 hHH hc_nn hc_zero hc_div ha_pos ha_sum
      (by positivity : 0 ≤ 4 * (h : ℝ) ^ 2 * ρ₀ ^ 2 * max Cw 0) (fun i ↦ (hw₂_prop i).1)
      (fun i ↦ (hw₂_prop i).2.1) (fun i ↦ (hw₂_prop i).2.2.1)
      (fun i ↦ ((hw₂_prop i).2.2.2.trans (mul_le_mul_of_nonneg_left
        ((by simpa using hCw i : ∫ ω, ‖w i ω‖ ^ 2 ∂P ≤ Cw).trans (le_max_left _ _))
        (by positivity))).trans_eq (by ring)) m)

/-- Appendix C.1 (, `ZLCL-arXiv-2026-3-30.tex` L2868–2876): lifting
block `L_2^2`-stability to `{I_{X^V} - D(k)}` w.r.t. `{ℱ(k)}`. -/
theorem lemma_yibanxingdejieguo {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) {a b : ℕ → ℝ} (hc1 : Condition1 a b)
    (hc2 : Condition2 a b) {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j}
    (hH_elem : ∀ k, IsSOTRandomElement P (fun ω ↦ diagOp fun j ↦ H k j ω))
    (hH_le : ∀ k, genSigma (strongOpTopology (NodeSpace V X) (PiLp 2 Y))
      (fun ω ↦ diagOp fun j ↦ H k j ω) ≤ ℱ k)
    {h : ℕ} (hh : 0 < h) {ρ₀ : ℝ} (hρ : 0 < ρ₀) (hH_int : ∀ k, Integrable
      (fun ω ↦ ‖(diagOp fun j ↦ H k j ω).adjoint ∘L diagOp fun j ↦ H k j ω‖ ^ (2 ^ max h 2)) P)
    (hH_mom : ∀ k, (fun ω ↦ (P[fun ω' ↦ ‖(diagOp fun j ↦ H k j ω').adjoint ∘L
      diagOp fun j ↦ H k j ω'‖ ^ (2 ^ max h 2) | prevSigma ℱ k] ω) ^
        ((1 : ℝ) / (2 ^ max h 2 : ℕ))) ≤ᵐ[P] fun _ ↦ ρ₀)
    (h_blk : IsLpqStable P 2 2 (fun k ↦ prevSigma ℱ ((k + 1) * h))
      (fun k ω ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) -
        ∑ s ∈ Finset.Ico (k * h) ((k + 1) * h), algDriftOp A a b H s ω)) :
    IsLpqStable P 2 2 ℱ (fun k ω ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) -
      algDriftOp A a b H k ω) := by
  refine isLpqStable_iff.mpr ⟨zero_lt_two, zero_lt_two,
    isFilterSeq_iff.mpr ⟨ℱ.le, fun _ _ hnm ↦ ℱ.mono hnm⟩, fun y hy_ad hy_bdd i₀ ↦ ?_⟩
  have hy_sub : InL0Sub P (prevSigma ℱ (i₀ + 1)) (y i₀) :=
    prevSigma_succ ℱ i₀ ▸ (isAdaptiveSeq_iff.mp hy_ad).2 i₀
  have hy_mem := memLp_of_isAdaptive_isLpBounded hy_ad hy_bdd i₀
  obtain ⟨⟨d₁, _, h1_bnd⟩, ⟨d₂, _, h2_bnd⟩⟩ := lemma1_condExp_bounds hA hc1 hc2
    (fun k u ↦ hasHAdapt_drift_apply ⟨hH_elem, hH_le⟩ k u) hh hρ hH_int hH_mom
  let q' := i₀ / h
  let B s ω := ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H s ω
  have hq_lo : i₀ + 1 ≤ (q' + 1) * h := mul_comm h (q' + 1) ▸ Nat.lt_mul_div_succ i₀ hh
  have hq_hi : (q' + 1) * h - 1 ≤ (i₀ + 1) + h := by
    have := Nat.div_mul_le_self i₀ h; dsimp only [q']; rw [Nat.succ_mul]; omega
  let z ω := opProdIco (fun s ↦ B s ω) (i₀ + 1) ((q' + 1) * h) (y i₀ ω)
  have hz_sub := inL0Sub_opProdIco_apply (A := A) (a := a) (b := b) ⟨hH_elem, hH_le⟩ hq_lo hy_sub
  have hz_mem : MemLp z 2 P := by
    rw [show z = fun ω ↦ opProd (fun s ↦ B s ω) ((q' + 1) * h - 1) (i₀ + 1) (y i₀ ω) from
      funext fun ω ↦ by dsimp only [z]; rw [opProd_def, Nat.sub_add_cancel (by omega)]]
    exact (h2_bnd (i₀ + 1) ((q' + 1) * h - 1) hq_hi (y i₀) hy_sub hy_mem).1
  have htail_mem (k : ℕ) (hk : (q' + 1) * h ≤ k + 1) :
      MemLp (fun ω ↦ opProd (fun s ↦ B s ω) k (i₀ + 1) (y i₀ ω)) 2 P ∧
        ∫ ω, ‖opProd (fun s ↦ B s ω) k (i₀ + 1) (y i₀ ω)‖ ^ 2 ∂P ≤ d₂ * ∫ ω,
          ‖opProdIco (fun s ↦ B s ω) ((q' + 1) * h) (((k + 1) / h) * h) (z ω)‖ ^ 2 ∂P := by
    let p := (k + 1) / h; have hqp : q' + 1 ≤ p := (Nat.le_div_iff_mul_le hh).mpr hk
    have hp_mul : p * h ≤ k + 1 := Nat.div_mul_le_self (k + 1) h
    have hk_le_ph : k ≤ p * h + h := by
      have : k + 1 < (p + 1) * h := mul_comm h (p + 1) ▸ Nat.lt_mul_div_succ (k + 1) hh
      rw [Nat.succ_mul] at this; omega
    let mid ω := opProdIco (fun s ↦ B s ω) ((q' + 1) * h) (p * h) (z ω)
    have hcomp ω : opProd (fun s ↦ B s ω) k (i₀ + 1) (y i₀ ω) =
        opProd (fun s ↦ B s ω) k (p * h) (mid ω) := by
      rw [opProd_def, opProd_def, ← comp_apply, opProdIco_comp _ (Nat.mul_le_mul_right h hqp)
        hp_mul, ← comp_apply, opProdIco_comp _ hq_lo (hp_mul.trans' (Nat.mul_le_mul_right h hqp))]
    have htail := h2_bnd (p * h) k hk_le_ph mid (inL0Sub_opProdIco_apply (A := A) (a := a)
      (b := b) ⟨hH_elem, hH_le⟩ (Nat.mul_le_mul_right h hqp) hz_sub)
      (h1_bnd (q' + 1) p z hz_sub hz_mem).1
    refine ⟨htail.1.ae_eq (ae_of_all _ fun ω ↦ (hcomp ω).symm), ?_⟩
    simp_rw [hcomp]
    exact integral_le_mul_of_condExp_le (prevSigma_le_ambient ℱ (p * h))
      (memLp_sq (h1_bnd (q' + 1) p z hz_sub hz_mem).1) htail.2
  have hr_top : Tendsto (fun k ↦ (k + 1) / h - 1) atTop atTop := tendsto_atTop_atTop.mpr fun N ↦
    ⟨(N + 1) * h, fun k hk ↦ by
      have := (Nat.le_div_iff_mul_le hh).mpr (by omega : (N + 1) * h ≤ k + 1); omega⟩
  refine ⟨fun k _ ↦ ?_, ?_⟩
  · by_cases hle : k ≤ (i₀ + 1) + h
    · simpa only [Real.rpow_two] using memLp_sq (h2_bnd (i₀ + 1) k hle (y i₀) hy_sub hy_mem).1
    · have hqh_pos : 0 < (q' + 1) * h := Nat.mul_pos (Nat.succ_pos q') hh
      simpa only [Real.rpow_two] using memLp_sq (htail_mem k (by omega)).1
  simp only [Real.rpow_two]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    (by simpa only [mul_zero, Function.comp_def] using ((yiban_block_decay hA hc1 hc2
      ⟨hH_elem, hH_le⟩ hh hρ ⟨hH_int, hH_mom⟩ h_blk q' hz_sub hz_mem).comp hr_top).const_mul d₂)
  filter_upwards [eventually_ge_atTop ((q' + 2) * h)] with k hk
  have hk1 : (q' + 2) * h ≤ k + 1 := hk.trans (Nat.le_succ k)
  have hp_ge : q' + 2 ≤ (k + 1) / h := (Nat.le_div_iff_mul_le hh).mpr hk1
  have hsub_eq : (((k + 1) / h - 1) + 1) * h = ((k + 1) / h) * h :=
    congrArg (· * h) (Nat.sub_add_cancel (le_trans (Nat.le_add_left 1 (q' + 1)) hp_ge))
  exact hsub_eq ▸ (htail_mem k ((Nat.mul_le_mul_right h (Nat.le_succ (q' + 1))).trans hk1)).2
end Papers.arxiv_2303_11789
