module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.LMOLogFunctions
public import Papers.arxiv_2308_10887.CalderonZygmundTilde

/-!
# The $T(L)$ Theorem, Constant-$T(1)$ Bound, and Normed $\mathrm{BMO}$ Operator

This module formalizes the local integrability and cube oscillation bridge for the localized
Calderón–Zygmund operators $T_Q$ and the global representative $\widetilde{T}$, defines the
operator $\mathrm{LMO}$ seminorm `opLMOSeminorm`, proves the $T(L)$ characterization of
Calderón–Zygmund operators bounded from normed $\mathrm{BMO}(\mathbb{R}^d)$ to homogeneous
$\mathrm{BMO}(\mathbb{R}^d)$, derives the homogeneous $\mathrm{BMO}$ bound when
$\widetilde{T} 1$ is constant, and constructs the continuous linear operator
`tildeCZOpCLM : NormedBMO d →L[ℝ] NormedBMO d`, in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2308_10887.integrableOn_localCZBounded_of_memLp_top`,
  `Papers.arxiv_2308_10887.integrableOn_localCZBMO_cube`,
  `Papers.arxiv_2308_10887.locallyIntegrable_tildeCZOp`,
  `Papers.arxiv_2308_10887.cubeOsc_tildeCZOp_eq_localCZBMO`,
  `Papers.arxiv_2308_10887.memCubeBMO_tildeCZOp_iff`: local integrability and oscillation
  bridge between `localCZBMO` and `tildeCZOp`.
* `Papers.arxiv_2308_10887.opLMOSeminorm`,
  `Papers.arxiv_2308_10887.lmoSeminorm_tildeCZOp_eq_opLMOSeminorm`,
  `Papers.arxiv_2308_10887.memLMO_tildeCZOp_one_iff`,
  `Papers.arxiv_2308_10887.opBMOSeminorm_const_one_lt_top`: operator $\mathrm{LMO}$ condition and
  uniform $L^\infty \to \mathrm{BMO}$ finiteness for $T 1$.
* `Papers.arxiv_2308_10887.tlTheorem_tfae`, `Papers.arxiv_2308_10887.tlTheorem_i_iff_ii`,
  `Papers.arxiv_2308_10887.tlTheorem_ii_iff_iii`,
  `Papers.arxiv_2308_10887.tlTheorem_i_iff_iii`: the $T(L)$ equivalence.
* `Papers.arxiv_2308_10887.exists_opBMOSeminorm_le_of_lmoSeminorm_zero`: homogeneous
  $\mathrm{BMO}$ bound when $\widetilde{T} 1$ is constant.
* `Papers.arxiv_2308_10887.tildeCZOpCLM`, `Papers.arxiv_2308_10887.corollary_2_2_tfae`:
  bounded linear operator realization of $\widetilde{T}$ on `NormedBMO d`.

## Source correspondence

* `main.tex`: §1.4, §2.3 (lines 389–398), and §3.1–3.2 (lines 408–570).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10887

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

local notation "RSpace" d:arg => EuclideanSpace ℝ (Fin d)
local notation "L2Space" d:arg => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-! ### 1. Local integrability, exhaustion gluing, and cube oscillation bridge -/

section LocalIntegrabilityAndOsc

private lemma exhaustCube_eq (d k : ℕ) :
    exhaustCube d k = (unitCube d).dilate ((2 : ℝ) ^ k) (by positivity) := rfl

private lemma cocycleShift_zero_eq {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (f : RSpace d → ℝ) :
    cocycleShift T K f 0 = 0 := rfl

private lemma cocycleShift_succ_eq {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (f : RSpace d → ℝ) (k : ℕ) :
    cocycleShift T K f (k + 1) = cocycleShift T K f k + cocycleStep T K f k := rfl

private lemma exhaustCube_mono {d : ℕ} {k m : ℕ} (hkm : k ≤ m) :
    (exhaustCube d k).toSet ⊆ (exhaustCube d m).toSet :=
  (unitCube d).dilate_mono (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two hkm)

private lemma ae_cocycleStep {d : ℕ} {T : L2Space d →L[ℝ] L2Space d}
    {K : RSpace d → RSpace d → ℝ} (hT : IsVasinCZOperator T K)
    {f : RSpace d → ℝ} (hf : MemCubeBMO f) (k : ℕ) :
    ∀ᵐ x ∂volume.restrict (exhaustCube d k).toSet,
      localCZBMO T K (exhaustCube d (k + 1)) f x -
        localCZBMO T K (exhaustCube d k) f x = cocycleStep T K f k := by
  classical
  have hex := ae_localCZBMO_sub_eq_const hT (exhaustCube d (k + 1)) (exhaustCube d k) hf
  rw [inter_eq_right.2 (exhaustCube_mono (Nat.le_succ k))] at hex
  exact Classical.epsilon_spec hex

private lemma ae_exhaustCube_cocycle {d : ℕ} {T : L2Space d →L[ℝ] L2Space d}
    {K : RSpace d → RSpace d → ℝ} (hT : IsVasinCZOperator T K)
    {f : RSpace d → ℝ} (hf : MemCubeBMO f) {k m : ℕ} (hkm : k ≤ m) :
    ∀ᵐ x ∂volume.restrict (exhaustCube d k).toSet,
      localCZBMO T K (exhaustCube d m) f x - cocycleShift T K f m =
        localCZBMO T K (exhaustCube d k) f x - cocycleShift T K f k := by
  induction m, hkm using Nat.le_induction with
  | base => exact .of_forall fun _ ↦ rfl
  | succ m hkm ih =>
    filter_upwards [ih, ae_restrict_of_ae_restrict_of_subset (exhaustCube_mono hkm)
      (ae_cocycleStep hT hf m)] with x h1 h2
    rw [cocycleShift_succ_eq]; linarith

private lemma ae_tildeCZOp_eq_exhaustCube {d : ℕ} {T : L2Space d →L[ℝ] L2Space d}
    {K : RSpace d → RSpace d → ℝ} (hT : IsVasinCZOperator T K)
    {f : RSpace d → ℝ} (hf : MemCubeBMO f) (N : ℕ) :
    ∀ᵐ x ∂volume.restrict (exhaustCube d N).toSet,
      tildeCZOp T K f x = localCZBMO T K (exhaustCube d N) f x - cocycleShift T K f N := by
  classical
  have hall : ∀ k ∈ Finset.range (N + 1),
      ∀ᵐ x ∂volume.restrict (exhaustCube d N).toSet,
        x ∈ (exhaustCube d k).toSet →
          localCZBMO T K (exhaustCube d N) f x - cocycleShift T K f N =
            localCZBMO T K (exhaustCube d k) f x - cocycleShift T K f k := fun k hk ↦ by
    have hres := ae_exhaustCube_cocycle hT hf (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [ae_restrict_iff' (exhaustCube d k).measurableSet_toSet] at hres
    exact ae_restrict_of_ae hres
  filter_upwards [ae_restrict_mem (exhaustCube d N).measurableSet_toSet,
    (ae_ball_iff (Finset.countable_toSet _)).2 hall] with x hxN hall_x
  have hhex := mem_iUnion.1 (eq_univ_iff_forall.1 (unitCube d).iUnion_dilate_two_pow_toSet x)
  have hidx_le : exhaustIndex d x ≤ N := Nat.find_min' hhex hxN
  have hidx_mem : x ∈ (exhaustCube d (exhaustIndex d x)).toSet := Nat.find_spec hhex
  rw [tildeCZOp_def,
    ← hall_x (exhaustIndex d x) (Finset.mem_range.2 (Nat.lt_succ_of_le hidx_le)) hidx_mem]

private lemma subset_exhaustCube_of_isCompact {d : ℕ} {s : Set (RSpace d)} (hs : IsCompact s) :
    ∃ N : ℕ, s ⊆ (exhaustCube d N).toSet := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, empty_subset _⟩
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : RSpace d)
  refine ⟨⌈2 * max R 0⌉₊, hR.trans fun x hx i ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx
  have h1 : |x i| ≤ R := (abs_apply_le_norm x i).trans hx
  have h2 : 2 * R ≤ (⌈2 * max R 0⌉₊ : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left R 0) zero_le_two).trans (Nat.le_ceil _)
  have h3 : (⌈2 * max R 0⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈2 * max R 0⌉₊ := by
    exact_mod_cast Nat.lt_two_pow_self.le
  rw [exhaustCube_eq]
  simp only [Cube.dilate_c, Cube.dilate_ℓ, unitCube_c, unitCube_ℓ,
    PiLp.zero_apply, sub_zero, mul_one]
  linarith

/-- Strong measurability of `localCZTail K Q g` on `ℝ^d` whenever `K` is a Vasin Calderón–Zygmund
kernel and `g` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_localCZTail {d : ℕ}
    {K : RSpace d → RSpace d → ℝ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsVasinCZKernel K C₀ C δ)
    (Q : Cube d) {g : RSpace d → ℝ} (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (localCZTail K Q g) volume := by
  have hk_meas : AEStronglyMeasurable
      (fun p : RSpace d × RSpace d ↦ K p.1 p.2 - K Q.c p.2)
      (volume.prod (volume.restrict (Q.dilate 2 two_pos).toSetᶜ)) :=
    (hK.stronglyMeasurable.sub
      ((hK.stronglyMeasurable_left Q.c).comp_measurable measurable_snd)).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (fun p : RSpace d × RSpace d ↦ g p.2)
      (volume.prod (volume.restrict (Q.dilate 2 two_pos).toSetᶜ)) :=
    (hg.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hint := (hk_meas.mul hg_meas).integral_prod_right'
  exact hint.congr (.of_forall fun x ↦ by rw [localCZTail_def]; rfl)

/-- Cube integrability of `localCZBounded T K Q g` on `Q` for `g ∈ L^∞(ℝ^d)`. -/
theorem integrableOn_localCZBounded_of_memLp_top {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (Q : Cube d) {g : RSpace d → ℝ} (hg : MemLp g ∞ volume) :
    IntegrableOn (localCZBounded T K Q g) Q.toSet volume := by
  rcases hT with ⟨⟨C₀, C₁, δ, hK⟩, _⟩
  obtain ⟨M_tail, _, htail_bound⟩ := exists_setLIntegral_enorm_sub_center_compl_le hK
  set Q₂ := Q.dilate 2 two_pos
  have hg2 : MemLp g 2 (volume.restrict Q₂.toSet) := by
    have : IsFiniteMeasure (volume.restrict Q₂.toSet) :=
      isFiniteMeasure_restrict.2 Q₂.volume_toSet_ne_top
    exact (hg.restrict Q₂.toSet).mono_exponent le_top
  have hmeas : AEStronglyMeasurable (localCZBounded T K Q g) (volume.restrict Q.toSet) := by
    refine ((Lp.aestronglyMeasurable (T (indicatorTwoCubeLp Q g))).add
      (aestronglyMeasurable_localCZTail hK Q hg.aestronglyMeasurable)).restrict.congr
      (.of_forall fun x ↦ ?_)
    rw [localCZBounded_def]; rfl
  have htail_pt : ∀ x ∈ Q.toSet, ‖localCZTail K Q g x‖ₑ ≤ M_tail * eLpNorm g ∞ volume :=
    fun x hx ↦ by
      calc ‖localCZTail K Q g x‖ₑ
          ≤ ∫⁻ y in Q₂.toSetᶜ, ‖K x y - K Q.c y‖ₑ * eLpNorm g ∞ volume ∂volume := by
            refine ((eNorm_integral_le_lintegral_eNorm _).trans_eq
              (lintegral_congr fun y ↦ eNorm_mul _ _)).trans (lintegral_mono_ae ?_)
            filter_upwards [ae_restrict_of_ae (ae_le_eLpNormEssSup (f := g))] with y hy
            exact mul_le_mul_right (hy.trans eLpNormEssSup_le_eLpNorm_top) _
        _ ≤ M_tail * eLpNorm g ∞ volume := by
            rw [lintegral_mul_const' _ _ hg.eLpNorm_ne_top]; gcongr; exact htail_bound Q hx
  have havg_tail :
      ⨍⁻ x in Q.toSet, ‖localCZTail K Q g x‖ₑ ∂volume ≤ M_tail * eLpNorm g ∞ volume := by
    rw [setLAverage_eq, ENNReal.div_le_iff Q.volume_toSet_ne_zero Q.volume_toSet_ne_top]
    exact (setLIntegral_mono' Q.measurableSet_toSet htail_pt).trans_eq (setLIntegral_const _ _)
  have hlavg_lt : ⨍⁻ x in Q.toSet, ‖localCZBounded T K Q g x‖ₑ ∂volume < ∞ := by
    refine (setLAverage_localCZBounded_le T K Q hg2).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · have hpow_lt : (volume Q.toSet) ^ (-(1 : ℝ) / 2) < ∞ :=
        lt_top_iff_ne_top.2 (by simp [ENNReal.rpow_eq_top_iff, Q.volume_toSet_ne_zero])
      exact ENNReal.mul_lt_top hpow_lt (ENNReal.mul_lt_top eNorm_lt_top hg2.eLpNorm_lt_top)
    · exact havg_tail.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← measure_mul_setLAverage _ Q.volume_toSet_ne_top]
  exact ENNReal.mul_lt_top Q.volume_toSet_lt_top hlavg_lt

/-- Local integrability of `localCZBounded T K Q g` on `Q.toSet` for `g ∈ L^∞(ℝ^d)`. -/
theorem locallyIntegrableOn_localCZBounded_of_memLp_top {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (Q : Cube d) {g : RSpace d → ℝ} (hg : MemLp g ∞ volume) :
    LocallyIntegrableOn (localCZBounded T K Q g) Q.toSet volume :=
  (integrableOn_localCZBounded_of_memLp_top hT Q hg).locallyIntegrableOn

/-- Cube integrability of `localCZBoundedSubAvg T K Q f` on `Q` for `f ∈ BMO(ℝ^d)`. -/
theorem integrableOn_localCZBoundedSubAvg_cube {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (Q : Cube d) {f : RSpace d → ℝ} (hf : MemCubeBMO f) :
    IntegrableOn (localCZBoundedSubAvg T K Q f) Q.toSet volume := by
  rcases hT with ⟨⟨C₀, C₁, δ, hK⟩, _⟩
  have hT' : IsVasinCZOperator T K := ⟨⟨C₀, C₁, δ, hK⟩, ‹_›⟩
  obtain ⟨C, _, havg⟩ := exists_setLAverage_localCZBoundedSubAvg_le hT'
  have hmeas : AEStronglyMeasurable (localCZBoundedSubAvg T K Q f) (volume.restrict Q.toSet) := by
    have hg_meas : AEStronglyMeasurable
        (fun y ↦ f y - cubeAvg f (Q.dilate 2 two_pos)) volume :=
      hf.1.aestronglyMeasurable.sub aestronglyMeasurable_const
    refine ((Lp.aestronglyMeasurable
      (T (indicatorTwoCubeLp Q (fun y ↦ f y - cubeAvg f (Q.dilate 2 two_pos))))).add
      (aestronglyMeasurable_localCZTail hK Q hg_meas)).restrict.congr
      (.of_forall fun x ↦ ?_)
    rw [localCZBoundedSubAvg_def, localCZBounded_def]; rfl
  have hlavg_lt : ⨍⁻ x in Q.toSet, ‖localCZBoundedSubAvg T K Q f x‖ₑ ∂volume < ∞ :=
    (havg hf Q).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← measure_mul_setLAverage _ Q.volume_toSet_ne_top]
  exact ENNReal.mul_lt_top Q.volume_toSet_lt_top hlavg_lt

private lemma memLp_top_const_one {d : ℕ} :
    MemLp (fun _ : RSpace d ↦ (1 : ℝ)) ∞ volume :=
  memLp_top_of_bound aestronglyMeasurable_const 1 (.of_forall fun _ ↦ by norm_num)

/-- Cube integrability of `localCZBMO T K Q f` on `Q` for `f ∈ BMO(ℝ^d)`. -/
theorem integrableOn_localCZBMO_cube {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (Q : Cube d) {f : RSpace d → ℝ} (hf : MemCubeBMO f) :
    IntegrableOn (localCZBMO T K Q f) Q.toSet volume := by
  have h1 := (integrableOn_localCZBounded_of_memLp_top hT Q memLp_top_const_one).const_mul
    (cubeAvg f (Q.dilate 2 two_pos))
  have h2 := integrableOn_localCZBoundedSubAvg_cube hT Q hf
  exact (h1.add h2).congr (.of_forall fun x ↦ by rw [localCZBMO_def]; rfl)

/-- Local integrability of the global representative `tildeCZOp T K f` for `f ∈ BMO(ℝ^d)`. -/
theorem locallyIntegrable_tildeCZOp {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) {f : RSpace d → ℝ} (hf : MemCubeBMO f) :
    LocallyIntegrable (tildeCZOp T K f) volume := by
  refine locallyIntegrable_iff.2 fun s hs ↦ ?_
  obtain ⟨N, hsub⟩ := subset_exhaustCube_of_isCompact hs
  have hint_N : IntegrableOn
      (fun x ↦ localCZBMO T K (exhaustCube d N) f x - cocycleShift T K f N)
      (exhaustCube d N).toSet volume :=
    (integrableOn_localCZBMO_cube hT (exhaustCube d N) hf).sub
      (integrableOn_const (exhaustCube d N).volume_toSet_ne_top)
  exact (hint_N.congr_fun_ae
    ((ae_tildeCZOp_eq_exhaustCube hT hf N).mono fun _ h ↦ h.symm)).mono_set hsub

/-- Cube oscillation compatibility between `tildeCZOp T K f` and `localCZBMO T K Q f` on `Q`. -/
theorem cubeOsc_tildeCZOp_eq_localCZBMO {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (Q : Cube d) {f : RSpace d → ℝ} (hf : MemCubeBMO f) :
    cubeOsc (tildeCZOp T K f) Q = cubeOsc (localCZBMO T K Q f) Q := by
  obtain ⟨N, hsub⟩ := subset_exhaustCube_of_isCompact Q.isCompact_toSet
  have hosc_N : cubeOsc (tildeCZOp T K f) Q =
      cubeOsc (localCZBMO T K (exhaustCube d N) f) Q := by
    refine cubeOsc_congr_add_const_ae (c := -cocycleShift T K f N) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (ae_tildeCZOp_eq_exhaustCube hT hf N)] with x hx
    linarith
  rw [hosc_N, cubeOsc_localCZBMO_eq_of_subset hT hsub hf]

/-- Pointwise vanishing of `localCZBounded T K Q 0`. -/
@[simp]
theorem localCZBounded_zero {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (Q : Cube d) :
    localCZBounded T K Q 0 = 0 := by
  have hind0 : indicatorTwoCubeLp Q (0 : RSpace d → ℝ) = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_indicatorTwoCubeLp (memCubeBMO_zero.memLp_two_restrict _),
      Lp.coeFn_zero ℝ 2 (volume : Measure (RSpace d))] with x hx hz
    rw [hx, hz]; simp
  ext x
  rw [localCZBounded_def, hind0, map_zero, localCZTail_def]
  simp

/-- Exact identity `localCZBMO T K Q (fun _ ↦ 1) = localCZBounded T K Q (fun _ ↦ 1)`. -/
@[simp]
theorem localCZBMO_const_one {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (Q : Cube d) :
    localCZBMO T K Q (fun _ ↦ 1) = localCZBounded T K Q (fun _ ↦ 1) := by
  ext x
  rw [localCZBMO_def, cubeAvg_const, one_mul, localCZBoundedSubAvg_def, cubeAvg_const]
  have hz : (fun _ : RSpace d ↦ (1 : ℝ) - 1) = 0 := by ext _; simp
  rw [hz, localCZBounded_zero, Pi.zero_apply, add_zero]

/-- Membership of `tildeCZOp T K f` in `MemCubeBMO` is equivalent to finiteness of
`opBMOSeminorm T K f`. -/
theorem memCubeBMO_tildeCZOp_iff {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) {f : RSpace d → ℝ} (hf : MemCubeBMO f) :
    MemCubeBMO (tildeCZOp T K f) ↔ opBMOSeminorm T K f < ∞ := by
  rw [memCubeBMO_iff, cubeBMOSeminorm_tildeCZOp_eq_opBMOSeminorm hT hf]
  exact and_iff_right (locallyIntegrable_tildeCZOp hT hf)

end LocalIntegrabilityAndOsc

/-! ### 2. Operator $\mathrm{LMO}$ seminorm and $T 1 \in \mathrm{LMO}$ characterization -/

section OpLMOSeminorm

/-- The operator $\mathrm{LMO}$ seminorm
$\|T f\|_{\mathrm{LMO}} = \sup_Q L(Q) \|T_Q f\|_Q$, valued in `ℝ≥0∞`. -/
@[expose]
noncomputable def opLMOSeminorm {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (f : RSpace d → ℝ) : ℝ≥0∞ :=
  ⨆ Q : Cube d, ENNReal.ofReal (cubeLogDist Q) * cubeOsc (localCZBMO T K Q f) Q

/-- Definitional unfolding of `opLMOSeminorm`. -/
theorem opLMOSeminorm_def {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) (f : RSpace d → ℝ) :
    opLMOSeminorm T K f =
      ⨆ Q : Cube d, ENNReal.ofReal (cubeLogDist Q) * cubeOsc (localCZBMO T K Q f) Q := rfl

/-- Upper-bound characterization of `opLMOSeminorm`. -/
theorem opLMOSeminorm_le_iff {d : ℕ} {T : L2Space d →L[ℝ] L2Space d}
    {K : RSpace d → RSpace d → ℝ} {f : RSpace d → ℝ} {a : ℝ≥0∞} :
    opLMOSeminorm T K f ≤ a ↔
      ∀ Q : Cube d, ENNReal.ofReal (cubeLogDist Q) * cubeOsc (localCZBMO T K Q f) Q ≤ a :=
  iSup_le_iff

/-- Each weighted local cube oscillation `L(Q) · ‖T_Q f‖_Q` is bounded by `opLMOSeminorm T K f`. -/
theorem ofReal_cubeLogDist_mul_cubeOsc_localCZBMO_le {d : ℕ}
    (T : L2Space d →L[ℝ] L2Space d) (K : RSpace d → RSpace d → ℝ) (f : RSpace d → ℝ)
    (Q : Cube d) :
    ENNReal.ofReal (cubeLogDist Q) * cubeOsc (localCZBMO T K Q f) Q ≤ opLMOSeminorm T K f :=
  le_iSup (fun R : Cube d ↦ ENNReal.ofReal (cubeLogDist R) * cubeOsc (localCZBMO T K R f) R) Q

/-- Equality of `lmoSeminorm (tildeCZOp T K f)` and `opLMOSeminorm T K f` for `f ∈ BMO(ℝ^d)`. -/
theorem lmoSeminorm_tildeCZOp_eq_opLMOSeminorm {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) {f : RSpace d → ℝ} (hf : MemCubeBMO f) :
    lmoSeminorm (tildeCZOp T K f) = opLMOSeminorm T K f := by
  rw [lmoSeminorm_def, opLMOSeminorm_def]
  exact iSup_congr fun Q ↦ by rw [cubeOsc_tildeCZOp_eq_localCZBMO hT Q hf]

/-- Formula for `opLMOSeminorm T K (fun _ ↦ 1)` via `localCZBounded T K Q (fun _ ↦ 1)`. -/
theorem opLMOSeminorm_const_one_eq {d : ℕ} (T : L2Space d →L[ℝ] L2Space d)
    (K : RSpace d → RSpace d → ℝ) :
    opLMOSeminorm T K (fun _ ↦ 1) =
      ⨆ Q : Cube d, ENNReal.ofReal (cubeLogDist Q) * cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q :=
  iSup_congr fun Q ↦ by rw [localCZBMO_const_one]

/-- Formula for `lmoSeminorm (tildeCZOp T K (fun _ ↦ 1))`. -/
theorem lmoSeminorm_tildeCZOp_one_eq {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    lmoSeminorm (tildeCZOp T K (fun _ ↦ 1)) =
      ⨆ Q : Cube d, ENNReal.ofReal (cubeLogDist Q) * cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q :=
  (lmoSeminorm_tildeCZOp_eq_opLMOSeminorm hT (memCubeBMO_const 1)).trans
    (opLMOSeminorm_const_one_eq T K)

/-- Characterization of `MemLMO (tildeCZOp T K (fun _ ↦ 1))` by finiteness of the weighted
local cube oscillation supremum. -/
theorem memLMO_tildeCZOp_one_iff {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    MemLMO (tildeCZOp T K (fun _ ↦ 1)) ↔
      ⨆ Q : Cube d,
        ENNReal.ofReal (cubeLogDist Q) * cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q < ∞ := by
  rw [memLMO_iff, lmoSeminorm_tildeCZOp_one_eq hT]
  exact and_iff_right (locallyIntegrable_tildeCZOp hT (memCubeBMO_const 1))

/-- Characterization of `MemLMO (tildeCZOp T K (fun _ ↦ 1))` by finiteness of
`opLMOSeminorm T K (fun _ ↦ 1)`. -/
theorem memLMO_tildeCZOp_one_iff_opLMOSeminorm {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    MemLMO (tildeCZOp T K (fun _ ↦ 1)) ↔ opLMOSeminorm T K (fun _ ↦ 1) < ∞ := by
  rw [memLMO_tildeCZOp_one_iff hT, opLMOSeminorm_const_one_eq]

/-- Finiteness of `opBMOSeminorm T K (fun _ ↦ 1)` from the uniform $L^\infty \to \mathrm{BMO}$
bound for $T_Q$. -/
theorem opBMOSeminorm_const_one_lt_top {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    opBMOSeminorm T K (fun _ ↦ 1) < ∞ := by
  obtain ⟨C, _, hC⟩ := exists_cubeOsc_localCZBounded_le_eLpNorm_top hT
  have hnorm1 : eLpNorm (fun _ : RSpace d ↦ (1 : ℝ)) ∞ volume ≤ 1 :=
    (eLpNorm_le_of_ae_bound aestronglyMeasurable_const
      (.of_forall fun _ ↦ by norm_num : ∀ᵐ _ : RSpace d, ‖(1 : ℝ)‖ ≤ 1)).trans (by simp)
  have hsup : opBMOSeminorm T K (fun _ ↦ 1) ≤ (C : ℝ≥0∞) := by
    rw [opBMOSeminorm_def]
    refine iSup_le fun Q ↦ ?_
    rw [localCZBMO_const_one]
    exact (hC Q _ memLp_top_const_one).trans (by simpa using mul_le_mul_right hnorm1 (C : ℝ≥0∞))
  exact hsup.trans_lt ENNReal.coe_lt_top

/-- The global representative `tildeCZOp T K (fun _ ↦ 1)` always belongs to `MemCubeBMO`. -/
theorem memCubeBMO_tildeCZOp_const_one {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    MemCubeBMO (tildeCZOp T K (fun _ ↦ 1)) :=
  (memCubeBMO_tildeCZOp_iff hT (memCubeBMO_const 1)).2 (opBMOSeminorm_const_one_lt_top hT)

end OpLMOSeminorm

/-! ### 3. The $T(L)$ Theorem and Constant-$T(1)$ Bound -/

section TLTheorem

private lemma exists_opBMOSeminorm_le_of_memLMO {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (h1 : MemLMO (tildeCZOp T K (fun _ ↦ 1))) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
      opBMOSeminorm T K f ≤ C * cubeBMONorm f := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨1, zero_lt_one, fun {f} hf ↦ ?_⟩
    have h0 : cubeBMOSeminorm (tildeCZOp T K f) = 0 := by
      refine nonpos_iff_eq_zero.1 (cubeBMOSeminorm_le_iff.2 fun Q ↦
        (cubeOsc_le _ Q (tildeCZOp T K f 0)).trans ?_)
      have hae : (fun x ↦ ‖tildeCZOp T K f x - tildeCZOp T K f 0‖ₑ) =ᵐ[volume.restrict Q.toSet]
          fun _ ↦ 0 :=
        .of_forall fun x ↦ by simp [Subsingleton.elim x 0]
      rw [laverage_congr hae]; simp
    rw [← cubeBMOSeminorm_tildeCZOp_eq_opBMOSeminorm hT hf, h0]
    exact zero_le
  have : NeZero d := ⟨hd⟩
  obtain ⟨C₂₁, _, hsub_osc⟩ := exists_cubeOsc_localCZBoundedSubAvg_le hT
  obtain ⟨Cdir, _, hdir⟩ := exists_enorm_cubeAvg_dilate_two_le_cubeLogDist (d := d)
  set L1 : ℝ≥0 := (lmoSeminorm (tildeCZOp T K (fun _ ↦ 1))).toNNReal
  have hL1_eq : (L1 : ℝ≥0∞) = lmoSeminorm (tildeCZOp T K (fun _ ↦ 1)) :=
    ENNReal.coe_toNNReal h1.lmoSeminorm_ne_top
  set M1 : ℝ≥0 := (opBMOSeminorm T K (fun _ ↦ 1)).toNNReal
  have hM1_eq : (M1 : ℝ≥0∞) = opBMOSeminorm T K (fun _ ↦ 1) :=
    ENNReal.coe_toNNReal (opBMOSeminorm_const_one_lt_top hT).ne
  set C : ℝ≥0 := Cdir * L1 + M1 + C₂₁ + 1
  refine ⟨C, by positivity, fun {f} hf ↦ ?_⟩
  rw [opBMOSeminorm_def]
  refine iSup_le fun Q ↦ ?_
  set t := cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q
  have ht_lmo : ENNReal.ofReal (cubeLogDist Q) * t ≤ L1 := by
    rw [hL1_eq, lmoSeminorm_tildeCZOp_one_eq hT]
    exact le_iSup (fun R : Cube d ↦
      ENNReal.ofReal (cubeLogDist R) * cubeOsc (localCZBounded T K R (fun _ ↦ 1)) R) Q
  have ht_bmo : t ≤ M1 := by
    rw [hM1_eq, opBMOSeminorm_def]
    calc t = cubeOsc (localCZBMO T K Q (fun _ ↦ 1)) Q := by rw [localCZBMO_const_one]
      _ ≤ _ := le_iSup (fun R : Cube d ↦ cubeOsc (localCZBMO T K R (fun _ ↦ 1)) R) Q
  have hmeas_smul : AEStronglyMeasurable
      (cubeAvg f (Q.dilate 2 two_pos) • localCZBounded T K Q (fun _ ↦ 1))
      (volume.restrict Q.toSet) :=
    (integrableOn_localCZBounded_of_memLp_top hT Q
      memLp_top_const_one).aestronglyMeasurable.const_smul _
  have hosc_split : cubeOsc (localCZBMO T K Q f) Q ≤
      ‖cubeAvg f (Q.dilate 2 two_pos)‖ₑ * t + cubeOsc (localCZBoundedSubAvg T K Q f) Q := by
    have heq : localCZBMO T K Q f =
        cubeAvg f (Q.dilate 2 two_pos) • localCZBounded T K Q (fun _ ↦ 1) +
          localCZBoundedSubAvg T K Q f := by
      ext x; simp [localCZBMO_def]
    rw [heq]
    refine (cubeOsc_add_le hmeas_smul _).trans ?_
    rw [cubeOsc_const_smul]
  have havg_bound : ‖cubeAvg f (Q.dilate 2 two_pos)‖ₑ * t ≤
      (Cdir * L1 : ℝ≥0) * cubeBMOSeminorm f + (M1 : ℝ≥0∞) * ‖cubeAvg f (unitCube d)‖ₑ := by
    calc ‖cubeAvg f (Q.dilate 2 two_pos)‖ₑ * t
        ≤ (Cdir * ENNReal.ofReal (cubeLogDist Q) * cubeBMOSeminorm f +
            ‖cubeAvg f (unitCube d)‖ₑ) * t := mul_le_mul_of_nonneg_right (hdir hf.1 Q) zero_le
      _ = Cdir * cubeBMOSeminorm f * (ENNReal.ofReal (cubeLogDist Q) * t) +
            ‖cubeAvg f (unitCube d)‖ₑ * t := by ring
      _ ≤ Cdir * cubeBMOSeminorm f * L1 + ‖cubeAvg f (unitCube d)‖ₑ * M1 := by gcongr
      _ = (Cdir * L1 : ℝ≥0) * cubeBMOSeminorm f + (M1 : ℝ≥0∞) * ‖cubeAvg f (unitCube d)‖ₑ := by
          push_cast; ring
  have hC1 : Cdir * L1 + C₂₁ ≤ C := by
    dsimp only [C]
    exact (add_le_add le_self_add le_rfl).trans le_self_add
  have hC2 : M1 ≤ C := by
    dsimp only [C]
    exact le_add_self.trans (le_self_add.trans le_self_add)
  calc cubeOsc (localCZBMO T K Q f) Q
      ≤ ‖cubeAvg f (Q.dilate 2 two_pos)‖ₑ * t + cubeOsc (localCZBoundedSubAvg T K Q f) Q :=
        hosc_split
    _ ≤ ((Cdir * L1 : ℝ≥0) * cubeBMOSeminorm f + (M1 : ℝ≥0∞) * ‖cubeAvg f (unitCube d)‖ₑ) +
          C₂₁ * cubeBMOSeminorm f := add_le_add havg_bound (hsub_osc hf Q)
    _ = (Cdir * L1 + C₂₁ : ℝ≥0) * cubeBMOSeminorm f + M1 * ‖cubeAvg f (unitCube d)‖ₑ := by
        push_cast; ring
    _ ≤ (C : ℝ≥0∞) * cubeBMOSeminorm f + (C : ℝ≥0∞) * ‖cubeAvg f (unitCube d)‖ₑ := by
        gcongr
    _ = (C : ℝ≥0∞) * cubeBMONorm f := by rw [← mul_add, cubeBMONorm_def]

private lemma tlTheorem_i_implies_iii {d : ℕ} [NeZero d]
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (h1 : ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
      opBMOSeminorm T K f ≤ C * cubeBMONorm f) :
    opBMOSeminorm T K (logNormFun d) < ∞ ∧
      ∃ C : ℝ≥0, 0 < C ∧ ∀ s : RSpace d,
        opBMOSeminorm T K (logDiffFun d s) ≤ C * cubeBMONorm (logDiffFun d s) := by
  obtain ⟨C, hC, hbound⟩ := h1
  refine ⟨?_, C, hC, fun s ↦ hbound (memCubeBMO_logDiffFun s)⟩
  exact (hbound memCubeBMO_logNormFun).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top memCubeBMO_logNormFun.cubeBMONorm_lt_top)

private lemma enorm_cubeAvg_dilate_two_mul_cubeOsc_one_le {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f → ∀ Q : Cube d,
      ‖cubeAvg f (Q.dilate 2 two_pos)‖ₑ * cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q ≤
        opBMOSeminorm T K f + C * cubeBMOSeminorm f := by
  obtain ⟨C₂₁, hC₂₁, hsub⟩ := exists_cubeOsc_localCZBoundedSubAvg_le hT
  refine ⟨C₂₁, hC₂₁, fun {f} hf Q ↦ ?_⟩
  have heq : cubeAvg f (Q.dilate 2 two_pos) • localCZBounded T K Q (fun _ ↦ 1) =
      localCZBMO T K Q f - localCZBoundedSubAvg T K Q f := by
    ext x; simp [localCZBMO_def]
  have hmeas : AEStronglyMeasurable (localCZBMO T K Q f) (volume.restrict Q.toSet) :=
    (integrableOn_localCZBMO_cube hT Q hf).aestronglyMeasurable
  calc ‖cubeAvg f (Q.dilate 2 two_pos)‖ₑ * cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q
      = cubeOsc (cubeAvg f (Q.dilate 2 two_pos) • localCZBounded T K Q (fun _ ↦ 1)) Q :=
        (cubeOsc_const_smul _ _ _).symm
    _ = cubeOsc (localCZBMO T K Q f - localCZBoundedSubAvg T K Q f) Q := by rw [heq]
    _ ≤ cubeOsc (localCZBMO T K Q f) Q + cubeOsc (localCZBoundedSubAvg T K Q f) Q :=
        cubeOsc_sub_le hmeas _
    _ ≤ opBMOSeminorm T K f + C₂₁ * cubeBMOSeminorm f :=
        add_le_add (le_iSup (fun R : Cube d ↦ cubeOsc (localCZBMO T K R f) R) Q) (hsub hf Q)

private lemma abs_log_max_dilate_two_sub_le {d : ℕ} (Q : Cube d) :
    |Real.log (max ‖Q.c‖ (2 * Q.ℓ)) - Real.log (max ‖Q.c‖ Q.ℓ)| ≤ Real.log 2 := by
  set M := max ‖Q.c‖ Q.ℓ
  set M₂ := max ‖Q.c‖ (2 * Q.ℓ)
  have hM_pos : 0 < M := lt_of_lt_of_le Q.ℓ_pos (le_max_right _ _)
  have hM_le : M ≤ M₂ := max_le (le_max_left _ _) ((by linarith [Q.ℓ_pos] : Q.ℓ ≤ 2 * Q.ℓ).trans
    (le_max_right _ _))
  have hM₂_le : M₂ ≤ 2 * M := max_le
    ((by linarith [norm_nonneg Q.c] : ‖Q.c‖ ≤ 2 * ‖Q.c‖).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
  have hM₂_pos : 0 < M₂ := hM_pos.trans_le hM_le
  rw [← Real.log_div hM₂_pos.ne' hM_pos.ne',
    abs_of_nonneg (Real.log_nonneg ((one_le_div hM_pos).2 hM_le))]
  exact Real.log_le_log (div_pos hM₂_pos hM_pos) ((div_le_iff₀ hM_pos).2 (by linarith))

private lemma tlTheorem_iii_implies_ii {d : ℕ} [NeZero d]
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K)
    (h3 : opBMOSeminorm T K (logNormFun d) < ∞ ∧
      ∃ C : ℝ≥0, 0 < C ∧ ∀ s : RSpace d,
        opBMOSeminorm T K (logDiffFun d s) ≤ C * cubeBMONorm (logDiffFun d s)) :
    MemLMO (tildeCZOp T K (fun _ ↦ 1)) := by
  rcases h3 with ⟨hlog_fin, C₃, _, hdiff_bound⟩
  obtain ⟨C₂₁, _, hmul_osc⟩ := enorm_cubeAvg_dilate_two_mul_cubeOsc_one_le hT
  obtain ⟨C₃₁, hC₃₁, hlog_avg⟩ := exists_abs_cubeAvg_logNormFun_sub_le (d := d)
  obtain ⟨Cdiff, hCdiff, hdiff_avg⟩ := exists_abs_cubeAvg_logDiffFun_sub_le (d := d)
  obtain ⟨C₃₂, _, hdiff_norm⟩ := exists_cubeBMONorm_logDiffFun_le (d := d)
  set M₁ := opBMOSeminorm T K (fun _ ↦ 1)
  have hM₁_fin : M₁ < ∞ := opBMOSeminorm_const_one_lt_top hT
  set B₁ : ℝ≥0∞ := opBMOSeminorm T K (logNormFun d) +
    C₂₁ * cubeBMOSeminorm (logNormFun d) + ENNReal.ofReal (C₃₁ + Real.log 2) * M₁
  have hB₁_fin : B₁ < ∞ := ENNReal.add_lt_top.2
    ⟨ENNReal.add_lt_top.2 ⟨hlog_fin,
      ENNReal.mul_lt_top ENNReal.coe_lt_top cubeBMOSeminorm_logNormFun_lt_top⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM₁_fin⟩
  set B₂ : ℝ≥0∞ := (C₃ + C₂₁) * C₃₂ + ENNReal.ofReal Cdiff * M₁
  have hB₂_fin : B₂ < ∞ := ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM₁_fin⟩
  set B₃ : ℝ≥0∞ := ENNReal.ofReal (Real.log (2 * Real.sqrt d + 3) + 1) * M₁
  have hB₃_fin : B₃ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM₁_fin
  rw [memLMO_tildeCZOp_one_iff hT]
  refine (iSup_le fun Q ↦ ?_).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
    ⟨hB₁_fin, hB₂_fin⟩, hB₃_fin⟩)
  set D := Q.dilate 2 two_pos
  set t := cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q
  have ht_le : t ≤ M₁ := by
    dsimp only [M₁]; rw [opBMOSeminorm_def]
    calc t = cubeOsc (localCZBMO T K Q (fun _ ↦ 1)) Q := by rw [localCZBMO_const_one]
      _ ≤ _ := le_iSup (fun R : Cube d ↦ cubeOsc (localCZBMO T K R (fun _ ↦ 1)) R) Q
  have hterm1 : ENNReal.ofReal |Real.log (max ‖Q.c‖ Q.ℓ)| * t ≤ B₁ := by
    have hD_avg : |cubeAvg (logNormFun d) D - Real.log (max ‖Q.c‖ (2 * Q.ℓ))| ≤ C₃₁ := by
      simpa [D] using hlog_avg D
    have hlog_le : |Real.log (max ‖Q.c‖ Q.ℓ)| ≤
        |cubeAvg (logNormFun d) D| + (C₃₁ + Real.log 2) := by
      have h1 := abs_sub_abs_le_abs_sub (Real.log (max ‖Q.c‖ Q.ℓ)) (Real.log (max ‖Q.c‖ (2 * Q.ℓ)))
      have h2 := abs_sub_abs_le_abs_sub (Real.log (max ‖Q.c‖ (2 * Q.ℓ))) (cubeAvg (logNormFun d) D)
      rw [abs_sub_comm (Real.log (max ‖Q.c‖ Q.ℓ))] at h1
      rw [abs_sub_comm (Real.log (max ‖Q.c‖ (2 * Q.ℓ)))] at h2
      linarith [abs_log_max_dilate_two_sub_le Q]
    have henn : ENNReal.ofReal |Real.log (max ‖Q.c‖ Q.ℓ)| ≤
        ‖cubeAvg (logNormFun d) D‖ₑ + ENNReal.ofReal (C₃₁ + Real.log 2) := by
      calc ENNReal.ofReal |Real.log (max ‖Q.c‖ Q.ℓ)|
          ≤ ENNReal.ofReal (|cubeAvg (logNormFun d) D| + (C₃₁ + Real.log 2)) :=
            ENNReal.ofReal_le_ofReal hlog_le
        _ = ‖cubeAvg (logNormFun d) D‖ₑ + ENNReal.ofReal (C₃₁ + Real.log 2) := by
            rw [ENNReal.ofReal_add (abs_nonneg _)
              (add_nonneg hC₃₁.le (Real.log_nonneg one_le_two)), Real.eNorm_eq_ofReal_abs]
    calc ENNReal.ofReal |Real.log (max ‖Q.c‖ Q.ℓ)| * t
        ≤ (‖cubeAvg (logNormFun d) D‖ₑ + ENNReal.ofReal (C₃₁ + Real.log 2)) * t :=
          mul_le_mul_of_nonneg_right henn zero_le
      _ = ‖cubeAvg (logNormFun d) D‖ₑ * t + ENNReal.ofReal (C₃₁ + Real.log 2) * t :=
          add_mul _ _ _
      _ ≤ (opBMOSeminorm T K (logNormFun d) + C₂₁ * cubeBMOSeminorm (logNormFun d)) +
            ENNReal.ofReal (C₃₁ + Real.log 2) * M₁ :=
          add_le_add (hmul_osc memCubeBMO_logNormFun Q) (mul_le_mul_of_nonneg_left ht_le zero_le)
  have hterm2 : ENNReal.ofReal (Real.log (max (‖Q.c‖ / Q.ℓ) 1)) * t ≤ B₂ := by
    set s := -Q.c
    have hmax_div : max ‖Q.c‖ Q.ℓ / Q.ℓ = max (‖Q.c‖ / Q.ℓ) 1 := by
      rcases le_total ‖Q.c‖ Q.ℓ with h | h
      · rw [max_eq_right h, div_self Q.ℓ_ne_zero, max_eq_right ((div_le_one Q.ℓ_pos).2 h)]
      · rw [max_eq_left h, max_eq_left ((one_le_div Q.ℓ_pos).2 h)]
    have hratio_eq : Real.log (max ‖D.c - s‖ D.ℓ) - Real.log (max ‖D.c + s‖ D.ℓ) =
        Real.log (max (‖Q.c‖ / Q.ℓ) 1) := by
      have hc1 : D.c - s = (2 : ℝ) • Q.c := by
        simp only [D, Cube.dilate_c, s, sub_neg_eq_add, two_smul]
      have hc2 : D.c + s = 0 := by simp only [D, Cube.dilate_c, s, add_neg_cancel]
      have hmax1 : max ‖(2 : ℝ) • Q.c‖ (2 * Q.ℓ) = 2 * max ‖Q.c‖ Q.ℓ := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two, mul_max_of_nonneg _ _ zero_le_two]
      have hmax2 : max (0 : ℝ) (2 * Q.ℓ) = 2 * Q.ℓ := max_eq_right (by linarith [Q.ℓ_pos])
      have hmax_pos : 0 < max ‖Q.c‖ Q.ℓ := lt_of_lt_of_le Q.ℓ_pos (le_max_right _ _)
      rw [hc1, hc2, norm_zero, Cube.dilate_ℓ, hmax1, hmax2,
        ← Real.log_div (mul_pos two_pos hmax_pos).ne' (mul_pos two_pos Q.ℓ_pos).ne',
        mul_div_mul_left _ _ two_ne_zero, hmax_div]
    have hD_diff := hdiff_avg s D
    rw [hratio_eq] at hD_diff
    have hlog_le : Real.log (max (‖Q.c‖ / Q.ℓ) 1) ≤ |cubeAvg (logDiffFun d s) D| + Cdiff := by
      have := (abs_le.1 hD_diff).1
      linarith [le_abs_self (cubeAvg (logDiffFun d s) D),
        neg_le_abs (cubeAvg (logDiffFun d s) D)]
    have henn : ENNReal.ofReal (Real.log (max (‖Q.c‖ / Q.ℓ) 1)) ≤
        ‖cubeAvg (logDiffFun d s) D‖ₑ + ENNReal.ofReal Cdiff := by
      calc ENNReal.ofReal (Real.log (max (‖Q.c‖ / Q.ℓ) 1))
          ≤ ENNReal.ofReal (|cubeAvg (logDiffFun d s) D| + Cdiff) :=
            ENNReal.ofReal_le_ofReal hlog_le
        _ = ‖cubeAvg (logDiffFun d s) D‖ₑ + ENNReal.ofReal Cdiff := by
            rw [ENNReal.ofReal_add (abs_nonneg _) hCdiff.le, Real.eNorm_eq_ofReal_abs]
    have hs_bmo : opBMOSeminorm T K (logDiffFun d s) + C₂₁ * cubeBMOSeminorm (logDiffFun d s) ≤
        ((C₃ : ℝ≥0∞) + C₂₁) * C₃₂ := by
      have hb1 : opBMOSeminorm T K (logDiffFun d s) ≤ (C₃ : ℝ≥0∞) * C₃₂ :=
        (hdiff_bound s).trans (mul_le_mul_of_nonneg_left (hdiff_norm s) zero_le)
      have hb2 : C₂₁ * cubeBMOSeminorm (logDiffFun d s) ≤ (C₂₁ : ℝ≥0∞) * C₃₂ :=
        mul_le_mul_of_nonneg_left
          ((cubeBMOSeminorm_le_cubeBMONorm _).trans (hdiff_norm s)) zero_le
      calc opBMOSeminorm T K (logDiffFun d s) + C₂₁ * cubeBMOSeminorm (logDiffFun d s)
          ≤ (C₃ : ℝ≥0∞) * C₃₂ + (C₂₁ : ℝ≥0∞) * C₃₂ := add_le_add hb1 hb2
        _ = ((C₃ : ℝ≥0∞) + C₂₁) * C₃₂ := by ring
    calc ENNReal.ofReal (Real.log (max (‖Q.c‖ / Q.ℓ) 1)) * t
        ≤ (‖cubeAvg (logDiffFun d s) D‖ₑ + ENNReal.ofReal Cdiff) * t :=
          mul_le_mul_of_nonneg_right henn zero_le
      _ = ‖cubeAvg (logDiffFun d s) D‖ₑ * t + ENNReal.ofReal Cdiff * t := add_mul _ _ _
      _ ≤ (opBMOSeminorm T K (logDiffFun d s) + C₂₁ * cubeBMOSeminorm (logDiffFun d s)) +
            ENNReal.ofReal Cdiff * M₁ :=
          add_le_add (hmul_osc (memCubeBMO_logDiffFun s) Q)
            (mul_le_mul_of_nonneg_left ht_le zero_le)
      _ ≤ B₂ := by dsimp only [B₂]; gcongr
  have hterm3 : ENNReal.ofReal (Real.log (2 * Real.sqrt d + 3) + 1) * t ≤ B₃ :=
    mul_le_mul_of_nonneg_left ht_le zero_le
  have hlogdist_nn1 : 0 ≤ Real.log (max (‖Q.c‖ / Q.ℓ) 1) := Real.log_nonneg (le_max_right _ _)
  have hlogdist_nn2 : 0 ≤ Real.log (2 * Real.sqrt d + 3) + 1 := by
    linarith [Real.log_nonneg (by linarith [Real.sqrt_nonneg d] : (1 : ℝ) ≤ 2 * Real.sqrt d + 3)]
  have hL_enn : ENNReal.ofReal (cubeLogDist Q) ≤
      ENNReal.ofReal |Real.log (max ‖Q.c‖ Q.ℓ)| +
        ENNReal.ofReal (Real.log (max (‖Q.c‖ / Q.ℓ) 1)) +
        ENNReal.ofReal (Real.log (2 * Real.sqrt d + 3) + 1) := by
    rw [← ENNReal.ofReal_add (abs_nonneg _) hlogdist_nn1,
      ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) hlogdist_nn1) hlogdist_nn2]
    exact ENNReal.ofReal_le_ofReal (by linarith [cubeLogDist_le_add_log Q])
  calc ENNReal.ofReal (cubeLogDist Q) * t
      ≤ (ENNReal.ofReal |Real.log (max ‖Q.c‖ Q.ℓ)| +
          ENNReal.ofReal (Real.log (max (‖Q.c‖ / Q.ℓ) 1)) +
          ENNReal.ofReal (Real.log (2 * Real.sqrt d + 3) + 1)) * t :=
        mul_le_mul_of_nonneg_right hL_enn zero_le
    _ = ENNReal.ofReal |Real.log (max ‖Q.c‖ Q.ℓ)| * t +
          ENNReal.ofReal (Real.log (max (‖Q.c‖ / Q.ℓ) 1)) * t +
          ENNReal.ofReal (Real.log (2 * Real.sqrt d + 3) + 1) * t := by ring
    _ ≤ B₁ + B₂ + B₃ := add_le_add (add_le_add hterm1 hterm2) hterm3

/-- **The $T(L)$ Theorem**: for a Calderón–Zygmund operator `T`
on $\mathbb{R}^d$ ($d \ge 1$), boundedness from normed $\mathrm{BMO}(\mathbb{R}^d)$ to
homogeneous $\mathrm{BMO}(\mathbb{R}^d)$, membership
$\widetilde{T} 1 \in \mathrm{LMO}(\mathbb{R}^d)$, and the uniform logarithmic test bounds on
$\log \|x\|$ and $\log_{s,-s}(x)$ are equivalent. -/
theorem tlTheorem_tfae {d : ℕ} [NeZero d]
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    List.TFAE
      [∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
          opBMOSeminorm T K f ≤ C * cubeBMONorm f,
        MemLMO (tildeCZOp T K (fun _ ↦ 1)),
        opBMOSeminorm T K (logNormFun d) < ∞ ∧
          ∃ C : ℝ≥0, 0 < C ∧ ∀ s : RSpace d,
            opBMOSeminorm T K (logDiffFun d s) ≤ C * cubeBMONorm (logDiffFun d s)] := by
  tfae_have 1 → 3 := tlTheorem_i_implies_iii
  tfae_have 3 → 2 := tlTheorem_iii_implies_ii hT
  tfae_have 2 → 1 := exists_opBMOSeminorm_le_of_memLMO hT
  tfae_finish

/-- Equivalence between `(i)` boundedness `normedBMO -> BMO` and `(ii)` `T 1 ∈ LMO(ℝ^d)`. -/
theorem tlTheorem_i_iff_ii {d : ℕ} [NeZero d]
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    (∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
        opBMOSeminorm T K f ≤ C * cubeBMONorm f) ↔
      MemLMO (tildeCZOp T K (fun _ ↦ 1)) :=
  (tlTheorem_tfae hT).out 1 2

/-- Equivalence between `(ii)` `T 1 ∈ LMO(ℝ^d)` and `(iii)` the logarithmic testing condition. -/
theorem tlTheorem_ii_iff_iii {d : ℕ} [NeZero d]
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    MemLMO (tildeCZOp T K (fun _ ↦ 1)) ↔
      (opBMOSeminorm T K (logNormFun d) < ∞ ∧
        ∃ C : ℝ≥0, 0 < C ∧ ∀ s : RSpace d,
          opBMOSeminorm T K (logDiffFun d s) ≤ C * cubeBMONorm (logDiffFun d s)) :=
  (tlTheorem_tfae hT).out 2 3

/-- Equivalence between `(i)` boundedness `normedBMO -> BMO` and `(iii)` the logarithmic testing
condition. -/
theorem tlTheorem_i_iff_iii {d : ℕ} [NeZero d]
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    (∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
        opBMOSeminorm T K f ≤ C * cubeBMONorm f) ↔
      (opBMOSeminorm T K (logNormFun d) < ∞ ∧
        ∃ C : ℝ≥0, 0 < C ∧ ∀ s : RSpace d,
          opBMOSeminorm T K (logDiffFun d s) ≤ C * cubeBMONorm (logDiffFun d s)) :=
  (tlTheorem_tfae hT).out 1 3

/-- **Homogeneous $\mathrm{BMO}$ bound when $\widetilde{T} 1$ is constant**:
if `lmoSeminorm (tildeCZOp T K (fun _ ↦ 1)) = 0`, then `opBMOSeminorm T K f ≤ C * cubeBMOSeminorm f`
uniformly on `MemCubeBMO`. -/
theorem exists_opBMOSeminorm_le_of_lmoSeminorm_zero {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (hlmo : lmoSeminorm (tildeCZOp T K (fun _ ↦ 1)) = 0) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
      opBMOSeminorm T K f ≤ C * cubeBMOSeminorm f := by
  obtain ⟨C₂₁, hC₂₁, hsub_osc⟩ := exists_cubeOsc_localCZBoundedSubAvg_le hT
  refine ⟨C₂₁, hC₂₁, fun {f} hf ↦ ?_⟩
  rw [opBMOSeminorm_def]
  refine iSup_le fun Q ↦ ?_
  have ht0 : cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q = 0 := by
    have hle1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (cubeLogDist Q) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_cubeLogDist Q)
    have h0 : cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q ≤ 0 := by
      calc cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q
          = 1 * cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q := (one_mul _).symm
        _ ≤ ENNReal.ofReal (cubeLogDist Q) * cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q :=
            mul_le_mul_of_nonneg_right hle1 zero_le
        _ ≤ lmoSeminorm (tildeCZOp T K (fun _ ↦ 1)) := by
            rw [lmoSeminorm_tildeCZOp_one_eq hT]
            exact le_iSup (fun R : Cube d ↦
              ENNReal.ofReal (cubeLogDist R) * cubeOsc (localCZBounded T K R (fun _ ↦ 1)) R) Q
        _ = 0 := hlmo
    exact nonpos_iff_eq_zero.1 h0
  have hmeas_smul : AEStronglyMeasurable
      (cubeAvg f (Q.dilate 2 two_pos) • localCZBounded T K Q (fun _ ↦ 1))
      (volume.restrict Q.toSet) :=
    (integrableOn_localCZBounded_of_memLp_top hT Q
      memLp_top_const_one).aestronglyMeasurable.const_smul _
  have heq : localCZBMO T K Q f =
      cubeAvg f (Q.dilate 2 two_pos) • localCZBounded T K Q (fun _ ↦ 1) +
        localCZBoundedSubAvg T K Q f := by
    ext x; simp [localCZBMO_def]
  calc cubeOsc (localCZBMO T K Q f) Q
      ≤ cubeOsc (cubeAvg f (Q.dilate 2 two_pos) • localCZBounded T K Q (fun _ ↦ 1)) Q +
          cubeOsc (localCZBoundedSubAvg T K Q f) Q := by rw [heq]; exact cubeOsc_add_le hmeas_smul _
    _ = ‖cubeAvg f (Q.dilate 2 two_pos)‖ₑ * cubeOsc (localCZBounded T K Q (fun _ ↦ 1)) Q +
          cubeOsc (localCZBoundedSubAvg T K Q f) Q := by rw [cubeOsc_const_smul]
    _ = cubeOsc (localCZBoundedSubAvg T K Q f) Q := by rw [ht0, mul_zero, zero_add]
    _ ≤ C₂₁ * cubeBMOSeminorm f := hsub_osc hf Q

/-- **Homogeneous $\mathrm{BMO}$ bound when $\widetilde{T} 1$ is a.e. constant**: if `tildeCZOp
T K (fun _ ↦ 1)` agrees almost everywhere with a constant,
then `opBMOSeminorm T K f ≤ C * cubeBMOSeminorm f` uniformly on `MemCubeBMO`. -/
theorem exists_opBMOSeminorm_le_of_tildeCZOp_one_ae_const {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K)
    (hconst : ∃ b : ℝ, tildeCZOp T K (fun _ ↦ 1) =ᵐ[volume] fun _ ↦ b) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
      opBMOSeminorm T K f ≤ C * cubeBMOSeminorm f := by
  obtain ⟨b, hb⟩ := hconst
  refine exists_opBMOSeminorm_le_of_lmoSeminorm_zero hT ?_
  rw [lmoSeminorm_congr_ae hb, lmoSeminorm_const]

/-- Homogeneous $\mathrm{BMO}$ seminorm bound for $\widetilde{T}$ when
`cubeBMOSeminorm (tildeCZOp T K (fun _ ↦ 1)) = 0`. -/
theorem exists_cubeBMOSeminorm_tildeCZOp_le_of_cubeBMOSeminorm_one_zero {d : ℕ} [NeZero d]
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (h0 : cubeBMOSeminorm (tildeCZOp T K (fun _ ↦ 1)) = 0) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
      cubeBMOSeminorm (tildeCZOp T K f) ≤ C * cubeBMOSeminorm f := by
  have hconst :=
    (cubeBMOSeminorm_eq_zero_iff (locallyIntegrable_tildeCZOp hT (memCubeBMO_const 1))).1 h0
  obtain ⟨C, hC, hb⟩ := exists_opBMOSeminorm_le_of_tildeCZOp_one_ae_const hT hconst
  exact ⟨C, hC, fun hf ↦ (cubeBMOSeminorm_tildeCZOp_eq_opBMOSeminorm hT hf).symm ▸ hb hf⟩

end TLTheorem

/-! ### 4. Linearity of $\widetilde{T}$, `tildeCZOpCLM`, and normed $\mathrm{BMO}$ boundedness -/

section TildeCZOpCLM

private lemma eq_of_ae_restrict_eq_const {d : ℕ} (Q : Cube d) {F : RSpace d → ℝ} {c₁ c₂ : ℝ}
    (h₁ : ∀ᵐ x ∂volume.restrict Q.toSet, F x = c₁)
    (h₂ : ∀ᵐ x ∂volume.restrict Q.toSet, F x = c₂) : c₁ = c₂ := by
  have h12 : ∀ᵐ _ ∂volume.restrict Q.toSet, c₁ = c₂ := by
    filter_upwards [h₁, h₂] with x hx1 hx2
    linarith
  by_contra hne
  have hzero : volume.restrict Q.toSet {x | ¬ (c₁ = c₂)} = volume Q.toSet := by
    simp [hne]
  rw [ae_iff.1 h12] at hzero
  exact Q.volume_toSet_ne_zero hzero.symm

private lemma localCZBounded_congr_ae {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (Q : Cube d) {f g : RSpace d → ℝ} (hf : MemCubeBMO f) (hg : MemCubeBMO g)
    (hfg : f =ᵐ[volume] g) :
    localCZBounded T K Q f = localCZBounded T K Q g := by
  have hind : indicatorTwoCubeLp Q f = indicatorTwoCubeLp Q g := by
    apply Lp.ext
    filter_upwards [coeFn_indicatorTwoCubeLp (hf.memLp_two_restrict (Q.dilate 2 two_pos)),
      coeFn_indicatorTwoCubeLp (hg.memLp_two_restrict (Q.dilate 2 two_pos)), hfg] with x hx1 hx2 hxy
    rw [hx1, hx2]
    by_cases hx : x ∈ (Q.dilate 2 two_pos).toSet <;> simp [hx, hxy]
  ext x
  rw [localCZBounded_def, localCZBounded_def, hind]
  congr 1
  refine setIntegral_congr_ae (Q.dilate 2 two_pos).measurableSet_toSet.compl ?_
  filter_upwards [hfg] with y hy _
  rw [hy]

private lemma localCZBMO_congr_ae {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (Q : Cube d) {f g : RSpace d → ℝ} (hf : MemCubeBMO f) (hg : MemCubeBMO g)
    (hfg : f =ᵐ[volume] g) :
    localCZBMO T K Q f = localCZBMO T K Q g := by
  set D := Q.dilate 2 two_pos
  have havg : cubeAvg f D = cubeAvg g D := cubeAvg_congr_ae hfg D
  have hsub_ae : (fun y ↦ f y - cubeAvg f D) =ᵐ[volume] fun y ↦ g y - cubeAvg g D := by
    filter_upwards [hfg] with y hy
    rw [hy, havg]
  have hbdd := localCZBounded_congr_ae (T := T) (K := K) Q
    (hf.sub (memCubeBMO_const _)) (hg.sub (memCubeBMO_const _)) hsub_ae
  ext x
  rw [localCZBMO_def, localCZBMO_def, havg]
  congr 1
  exact congrFun hbdd x

/-- Compatibility of `tildeCZOp T K` with Lebesgue almost-everywhere equality on `MemCubeBMO`. -/
theorem tildeCZOp_congr_ae {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) {f g : RSpace d → ℝ}
    (hf : MemCubeBMO f) (hg : MemCubeBMO g) (hfg : f =ᵐ[volume] g) :
    tildeCZOp T K f =ᵐ[volume] tildeCZOp T K g := by
  have hloc : ∀ Q : Cube d, localCZBMO T K Q f = localCZBMO T K Q g :=
    fun Q ↦ localCZBMO_congr_ae Q hf hg hfg
  have hstep : ∀ k : ℕ, cocycleStep T K f k = cocycleStep T K g k := fun k ↦ by
    have h1 := ae_cocycleStep hT hf k
    have h2 : ∀ᵐ x ∂volume.restrict (exhaustCube d k).toSet,
        localCZBMO T K (exhaustCube d (k + 1)) f x -
          localCZBMO T K (exhaustCube d k) f x = cocycleStep T K g k := by
      filter_upwards [ae_cocycleStep hT hg k] with x hx
      rw [hloc (exhaustCube d (k + 1)), hloc (exhaustCube d k)]
      exact hx
    exact eq_of_ae_restrict_eq_const (exhaustCube d k) h1 h2
  have hshift : ∀ k : ℕ, cocycleShift T K f k = cocycleShift T K g k := fun k ↦ by
    induction k with
    | zero => rw [cocycleShift_zero_eq, cocycleShift_zero_eq]
    | succ k ih => rw [cocycleShift_succ_eq, cocycleShift_succ_eq, ih, hstep k]
  exact .of_forall fun x ↦ by rw [tildeCZOp_def, tildeCZOp_def, hloc, hshift]

private lemma ae_localCZBounded_add {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (Q : Cube d) {f g : RSpace d → ℝ}
    (hf : MemCubeBMO f) (hg : MemCubeBMO g) :
    ∀ᵐ x ∂volume.restrict Q.toSet,
      localCZBounded T K Q (f + g) x =
        localCZBounded T K Q f x + localCZBounded T K Q g x := by
  rcases hT with ⟨⟨C₀, C₁, δ, hK⟩, _⟩
  have hLp : indicatorTwoCubeLp Q (f + g) = indicatorTwoCubeLp Q f + indicatorTwoCubeLp Q g :=
    indicatorTwoCubeLp_add (hf.memLp_two_restrict _) (hg.memLp_two_restrict _)
  have hT_ae : ∀ᵐ x ∂volume,
      (T (indicatorTwoCubeLp Q (f + g)) : RSpace d → ℝ) x =
        (T (indicatorTwoCubeLp Q f) : RSpace d → ℝ) x +
          (T (indicatorTwoCubeLp Q g) : RSpace d → ℝ) x := by
    rw [hLp, map_add]
    filter_upwards [Lp.coeFn_add (T (indicatorTwoCubeLp Q f)) (T (indicatorTwoCubeLp Q g))]
      with x hx
    exact hx
  filter_upwards [ae_restrict_mem Q.measurableSet_toSet, ae_restrict_of_ae hT_ae] with x hx hxT
  have htail : localCZTail K Q (f + g) x = localCZTail K Q f x + localCZTail K Q g x := by
    rw [localCZTail_def, localCZTail_def, localCZTail_def,
      ← integral_add (integrableOn_sub_center_mul_of_memCubeBMO hK hf Q hx)
        (integrableOn_sub_center_mul_of_memCubeBMO hK hg Q hx)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  rw [localCZBounded_def, localCZBounded_def, localCZBounded_def, hxT, htail]; ring

private lemma ae_localCZBMO_add {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (Q : Cube d) {f g : RSpace d → ℝ}
    (hf : MemCubeBMO f) (hg : MemCubeBMO g) :
    ∀ᵐ x ∂volume.restrict Q.toSet,
      localCZBMO T K Q (f + g) x = localCZBMO T K Q f x + localCZBMO T K Q g x := by
  set D := Q.dilate 2 two_pos
  have havg : cubeAvg (f + g) D = cubeAvg f D + cubeAvg g D :=
    cubeAvg_add (hf.integrableOn_cube D) (hg.integrableOn_cube D)
  have hsub : (fun y ↦ (f + g) y - cubeAvg (f + g) D) =
      (fun y ↦ f y - cubeAvg f D) + (fun y ↦ g y - cubeAvg g D) := by
    ext y; simp only [Pi.add_apply, havg]; ring
  have hf_sub : MemCubeBMO (fun y ↦ f y - cubeAvg f D) := hf.sub (memCubeBMO_const (cubeAvg f D))
  have hg_sub : MemCubeBMO (fun y ↦ g y - cubeAvg g D) := hg.sub (memCubeBMO_const (cubeAvg g D))
  have hbdd := ae_localCZBounded_add hT Q hf_sub hg_sub
  filter_upwards [hbdd] with x hx
  rw [localCZBMO_def, localCZBMO_def, localCZBMO_def, localCZBoundedSubAvg_def,
    localCZBoundedSubAvg_def, localCZBoundedSubAvg_def, hsub, hx, havg]
  ring

/-- Almost-everywhere additivity of `tildeCZOp T K` on `MemCubeBMO`. -/
theorem tildeCZOp_add_ae {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) {f g : RSpace d → ℝ}
    (hf : MemCubeBMO f) (hg : MemCubeBMO g) :
    tildeCZOp T K (f + g) =ᵐ[volume] tildeCZOp T K f + tildeCZOp T K g := by
  have hstep : ∀ k : ℕ, cocycleStep T K (f + g) k = cocycleStep T K f k + cocycleStep T K g k := by
    intro k
    have h1 := ae_cocycleStep hT (hf.add hg) k
    have h2 : ∀ᵐ x ∂volume.restrict (exhaustCube d k).toSet,
        localCZBMO T K (exhaustCube d (k + 1)) (f + g) x -
          localCZBMO T K (exhaustCube d k) (f + g) x =
          cocycleStep T K f k + cocycleStep T K g k := by
      have ha1 := ae_restrict_of_ae_restrict_of_subset (exhaustCube_mono (Nat.le_succ k))
        (ae_localCZBMO_add hT (exhaustCube d (k + 1)) hf hg)
      have ha0 := ae_localCZBMO_add hT (exhaustCube d k) hf hg
      filter_upwards [ha1, ha0, ae_cocycleStep hT hf k, ae_cocycleStep hT hg k]
        with x hx1 hx0 hsf hsg
      rw [hx1, hx0]; linarith
    exact eq_of_ae_restrict_eq_const (exhaustCube d k) h1 h2
  have hshift : ∀ k : ℕ,
      cocycleShift T K (f + g) k = cocycleShift T K f k + cocycleShift T K g k := fun k ↦ by
    induction k with
    | zero => rw [cocycleShift_zero_eq, cocycleShift_zero_eq, cocycleShift_zero_eq, add_zero]
    | succ k ih =>
      rw [cocycleShift_succ_eq, cocycleShift_succ_eq, cocycleShift_succ_eq, ih, hstep k]; ring
  have hN : ∀ N : ℕ, ∀ᵐ x ∂volume.restrict (exhaustCube d N).toSet,
      tildeCZOp T K (f + g) x = tildeCZOp T K f x + tildeCZOp T K g x := fun N ↦ by
    filter_upwards [ae_tildeCZOp_eq_exhaustCube hT (hf.add hg) N,
      ae_tildeCZOp_eq_exhaustCube hT hf N, ae_tildeCZOp_eq_exhaustCube hT hg N,
      ae_localCZBMO_add hT (exhaustCube d N) hf hg] with x hfg' hf' hg' hloc
    rw [hfg', hf', hg', hloc, hshift N]; ring
  have hnull : ∀ N : ℕ, volume ((exhaustCube d N).toSet ∩
      {x | ¬ (tildeCZOp T K (f + g) x = tildeCZOp T K f x + tildeCZOp T K g x)}) = 0 := fun N ↦ by
    have hae := hN N
    rw [ae_restrict_iff' (exhaustCube d N).measurableSet_toSet, ae_iff] at hae
    convert hae using 2; ext x; simp
  have hmem_union : ∀ x : RSpace d, ∃ N : ℕ, x ∈ (exhaustCube d N).toSet := fun x ↦
    mem_iUnion.1 (eq_univ_iff_forall.1 (unitCube d).iUnion_dilate_two_pow_toSet x)
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hnull)
  obtain ⟨N, hNx⟩ := hmem_union x
  exact mem_iUnion.2 ⟨N, hNx, hx⟩

private lemma ae_localCZBounded_const_smul {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (Q : Cube d) (c : ℝ) {f : RSpace d → ℝ} (hf : MemCubeBMO f) :
    ∀ᵐ x ∂volume, localCZBounded T K Q (c • f) x = c * localCZBounded T K Q f x := by
  have hLp : indicatorTwoCubeLp Q (c • f) = c • indicatorTwoCubeLp Q f :=
    indicatorTwoCubeLp_const_smul c (hf.memLp_two_restrict _)
  have hT_ae : ∀ᵐ x ∂volume,
      (T (indicatorTwoCubeLp Q (c • f)) : RSpace d → ℝ) x =
        c * (T (indicatorTwoCubeLp Q f) : RSpace d → ℝ) x := by
    rw [hLp, map_smul]
    filter_upwards [Lp.coeFn_smul c (T (indicatorTwoCubeLp Q f))] with x hx
    simpa [smul_eq_mul] using hx
  filter_upwards [hT_ae] with x hxT
  have htail : localCZTail K Q (c • f) x = c * localCZTail K Q f x := by
    rw [localCZTail_def, localCZTail_def, ← smul_eq_mul, ← integral_smul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [localCZBounded_def, localCZBounded_def, hxT, htail]; ring

private lemma ae_localCZBMO_const_smul {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (Q : Cube d) (c : ℝ) {f : RSpace d → ℝ} (hf : MemCubeBMO f) :
    ∀ᵐ x ∂volume, localCZBMO T K Q (c • f) x = c * localCZBMO T K Q f x := by
  set D := Q.dilate 2 two_pos
  have havg : cubeAvg (c • f) D = c * cubeAvg f D := cubeAvg_const_smul c f D
  have hsub : (fun y ↦ (c • f) y - cubeAvg (c • f) D) =
      c • fun y ↦ f y - cubeAvg f D := by
    ext y; simp only [Pi.smul_apply, smul_eq_mul, havg]; ring
  have hf_sub : MemCubeBMO (fun y ↦ f y - cubeAvg f D) := hf.sub (memCubeBMO_const (cubeAvg f D))
  filter_upwards [ae_localCZBounded_const_smul (T := T) (K := K) Q c hf_sub] with x hx
  rw [localCZBMO_def, localCZBMO_def, localCZBoundedSubAvg_def, localCZBoundedSubAvg_def,
    hsub, hx, havg]
  ring

/-- Almost-everywhere scalar homogeneity of `tildeCZOp T K` on `MemCubeBMO`. -/
theorem tildeCZOp_smul_ae {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (c : ℝ) {f : RSpace d → ℝ} (hf : MemCubeBMO f) :
    tildeCZOp T K (c • f) =ᵐ[volume] c • tildeCZOp T K f := by
  have hstep : ∀ k : ℕ, cocycleStep T K (c • f) k = c * cocycleStep T K f k := fun k ↦ by
    have h1 := ae_cocycleStep hT (hf.const_smul c) k
    have h2 : ∀ᵐ x ∂volume.restrict (exhaustCube d k).toSet,
        localCZBMO T K (exhaustCube d (k + 1)) (c • f) x -
          localCZBMO T K (exhaustCube d k) (c • f) x = c * cocycleStep T K f k := by
      filter_upwards [ae_restrict_of_ae (ae_localCZBMO_const_smul (exhaustCube d (k + 1)) c hf),
        ae_restrict_of_ae (ae_localCZBMO_const_smul (exhaustCube d k) c hf),
        ae_cocycleStep hT hf k] with x hx1 hx0 hs
      rw [hx1, hx0, ← mul_sub, hs]
    exact eq_of_ae_restrict_eq_const (exhaustCube d k) h1 h2
  have hshift : ∀ k : ℕ, cocycleShift T K (c • f) k = c * cocycleShift T K f k := fun k ↦ by
    induction k with
    | zero => rw [cocycleShift_zero_eq, cocycleShift_zero_eq, mul_zero]
    | succ k ih => rw [cocycleShift_succ_eq, cocycleShift_succ_eq, ih, hstep k]; ring
  have hN : ∀ N : ℕ, ∀ᵐ x ∂volume.restrict (exhaustCube d N).toSet,
      tildeCZOp T K (c • f) x = c * tildeCZOp T K f x := fun N ↦ by
    filter_upwards [ae_tildeCZOp_eq_exhaustCube hT (hf.const_smul c) N,
      ae_tildeCZOp_eq_exhaustCube hT hf N,
      ae_restrict_of_ae (ae_localCZBMO_const_smul (exhaustCube d N) c hf)] with x hcf' hf' hloc
    rw [hcf', hf', hloc, hshift N]; ring
  have hnull : ∀ N : ℕ,
      volume ((exhaustCube d N).toSet ∩
        {x | ¬ (tildeCZOp T K (c • f) x = c * tildeCZOp T K f x)}) = 0 := fun N ↦ by
    have hae := hN N
    rw [ae_restrict_iff' (exhaustCube d N).measurableSet_toSet, ae_iff] at hae
    convert hae using 2; ext x; simp
  have hmem_union : ∀ x : RSpace d, ∃ N : ℕ, x ∈ (exhaustCube d N).toSet := fun x ↦
    mem_iUnion.1 (eq_univ_iff_forall.1 (unitCube d).iUnion_dilate_two_pow_toSet x)
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hnull)
  obtain ⟨N, hNx⟩ := hmem_union x
  exact mem_iUnion.2 ⟨N, hNx, hx⟩

/-- Boundedness of $\widetilde{T}$ on normed $\mathrm{BMO}(\mathbb{R}^d)$ when
$\widetilde{T} 1 \in \mathrm{LMO}(\mathbb{R}^d)$. -/
theorem exists_cubeBMONorm_tildeCZOp_le_of_memLMO {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (h1 : MemLMO (tildeCZOp T K (fun _ ↦ 1))) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
      MemCubeBMO (tildeCZOp T K f) ∧ cubeBMONorm (tildeCZOp T K f) ≤ C * cubeBMONorm f := by
  obtain ⟨C₁, _, hsemi⟩ := exists_opBMOSeminorm_le_of_memLMO hT h1
  obtain ⟨C₀, _, havg⟩ := exists_enorm_cubeAvg_tildeCZOp_unitCube_le hT
  refine ⟨C₁ + C₀, by positivity, fun {f} hf ↦ ?_⟩
  have hop_fin : opBMOSeminorm T K f < ∞ :=
    (hsemi hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.cubeBMONorm_lt_top)
  refine ⟨(memCubeBMO_tildeCZOp_iff hT hf).2 hop_fin, ?_⟩
  rw [cubeBMONorm_def, cubeBMOSeminorm_tildeCZOp_eq_opBMOSeminorm hT hf]
  calc opBMOSeminorm T K f + ‖cubeAvg (tildeCZOp T K f) (unitCube d)‖ₑ
      ≤ C₁ * cubeBMONorm f + C₀ * cubeBMONorm f := add_le_add (hsemi hf) (havg hf)
    _ = ((C₁ + C₀ : ℝ≥0) : ℝ≥0∞) * cubeBMONorm f := by push_cast; ring

/-- Preservation of `MemCubeBMO` under `tildeCZOp T K` when
$\widetilde{T} 1 \in \mathrm{LMO}(\mathbb{R}^d)$. -/
theorem memCubeBMO_tildeCZOp_of_memLMO {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (h1 : MemLMO (tildeCZOp T K (fun _ ↦ 1)))
    {f : RSpace d → ℝ} (hf : MemCubeBMO f) :
    MemCubeBMO (tildeCZOp T K f) :=
  ((exists_cubeBMONorm_tildeCZOp_le_of_memLMO hT h1).choose_spec.2 hf).1

/-- Continuous linear extension $\widetilde{T} : \mathrm{BMO}(\mathbb{R}^d) \to
\mathrm{BMO}(\mathbb{R}^d)$ on the quotient Banach space `NormedBMO d` whenever
$\widetilde{T} 1 \in \mathrm{LMO}(\mathbb{R}^d)$. -/
@[expose]
noncomputable def tildeCZOpCLM {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (h1 : MemLMO (tildeCZOp T K (fun _ ↦ 1))) :
    NormedBMO d →L[ℝ] NormedBMO d :=
  NormedBMO.liftCLM
    (fun f _ ↦ tildeCZOp T K f)
    (fun _ hf ↦ memCubeBMO_tildeCZOp_of_memLMO hT h1 hf)
    (fun hf hg hfg ↦ tildeCZOp_congr_ae hT hf hg hfg)
    (fun hf hg ↦ tildeCZOp_add_ae hT hf hg)
    (fun c _ hf ↦ tildeCZOp_smul_ae hT c hf)
    (fun _ hf ↦ ((exists_cubeBMONorm_tildeCZOp_le_of_memLMO hT h1).choose_spec.2 hf).2)

/-- Action of `tildeCZOpCLM` on quotient classes `NormedBMO.mk f hf`. -/
@[simp]
theorem tildeCZOpCLM_mk {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) (h1 : MemLMO (tildeCZOp T K (fun _ ↦ 1)))
    (f : RSpace d → ℝ) (hf : MemCubeBMO f) :
    tildeCZOpCLM hT h1 (NormedBMO.mk f hf) =
      NormedBMO.mk (tildeCZOp T K f) (memCubeBMO_tildeCZOp_of_memLMO hT h1 hf) :=
  NormedBMO.liftCLM_mk _ _ _ _ _ _ f hf

/-- **Normed $\mathrm{BMO}(\mathbb{R}^d)$ equivalence** (`main.tex` §2.3, lines 389–398): in
positive dimension, the three conditions of the $T(L)$ characterization are also equivalent to
boundedness of $\widetilde{T}$ on normed $\mathrm{BMO}(\mathbb{R}^d)$. -/
theorem corollary_2_2_tfae {d : ℕ} [NeZero d]
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ}
    (hT : IsVasinCZOperator T K) :
    List.TFAE
      [∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
          opBMOSeminorm T K f ≤ C * cubeBMONorm f,
        MemLMO (tildeCZOp T K (fun _ ↦ 1)),
        opBMOSeminorm T K (logNormFun d) < ∞ ∧
          ∃ C : ℝ≥0, 0 < C ∧ ∀ s : RSpace d,
            opBMOSeminorm T K (logDiffFun d s) ≤ C * cubeBMONorm (logDiffFun d s),
        ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
          MemCubeBMO (tildeCZOp T K f) ∧
            cubeBMONorm (tildeCZOp T K f) ≤ C * cubeBMONorm f] := by
  have h123 := tlTheorem_tfae hT
  have h24 : MemLMO (tildeCZOp T K (fun _ ↦ 1)) →
      ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
        MemCubeBMO (tildeCZOp T K f) ∧ cubeBMONorm (tildeCZOp T K f) ≤ C * cubeBMONorm f :=
    exists_cubeBMONorm_tildeCZOp_le_of_memLMO hT
  have h41 : (∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
      MemCubeBMO (tildeCZOp T K f) ∧ cubeBMONorm (tildeCZOp T K f) ≤ C * cubeBMONorm f) →
      ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace d → ℝ}, MemCubeBMO f →
        opBMOSeminorm T K f ≤ C * cubeBMONorm f := by
    rintro ⟨C, hC, hb⟩
    refine ⟨C, hC, fun {f} hf ↦ ?_⟩
    rw [← cubeBMOSeminorm_tildeCZOp_eq_opBMOSeminorm hT hf]
    exact (cubeBMOSeminorm_le_cubeBMONorm _).trans (hb hf).2
  tfae_have 1 → 3 := (h123.out 1 3).1
  tfae_have 3 → 2 := (h123.out 3 2).1
  tfae_have 2 → 4 := h24
  tfae_have 4 → 1 := h41
  tfae_finish

end TildeCZOpCLM

end Papers.arxiv_2308_10887

end
