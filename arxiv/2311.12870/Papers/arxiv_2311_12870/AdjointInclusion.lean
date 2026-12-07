module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v4),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.AdjointPairing

/-!
# Adjoint Domain Inclusion $\mathrm{Dom}(\hat H_\mathrm{I}^*) \subseteq \mathrm{Dom}$

This module completes Section 8 of Mads J. Damgaard, *Self-adjointness of a simplified Dirac
interaction operator without any cutoffs* (`arXiv:2311.12870v4`), proved under standard Lean
axioms, by combining `norm_sum_inner_adjoint_candidate_le` (`AdjointPairing`) with ball-box
exhaustion to prove $\mathrm{Dom}(\hat H_\mathrm{I}^*) \subseteq V$,
$\mathrm{Dom}(\hat H_\mathrm{I}^*) \subseteq U$, and hence
$\mathrm{Dom}(\hat H_\mathrm{I}^*) \le \mathrm{Dom}(\hat H_\mathrm{I})$.

## Main declarations and source correspondence

* Section 8 (`\label{functional_calc_v4}`): `adjoint_domain_le_inDomainV`.
* Section 8 (`\label{functional_calc_v1}`–`\label{functional_calc_v3}`):
  `memLp_ballBox_aOpFockFn_of_inDomainV`, `adjoint_domain_le_inDomainU`,
  `adjoint_domain_le_domain`.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2311_12870

/-! ### 1. Monotone Ball-Box $L^2$ Exhaustion Helpers -/

private theorem enorm_sq_eq_ofReal_ai (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnNorm]

private theorem lintegral_enorm_sq_eq_eLpNorm_sq_ai {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf, ENNReal.toReal_ofNat,
    eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_natCast, Nat.cast_ofNat, one_div,
    ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]

private theorem lintegral_enorm_sq_eq_ofReal_norm_sq_ai {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : Lp ℂ 2 μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [lintegral_enorm_sq_eq_eLpNorm_sq_ai (Lp.aestronglyMeasurable f), Lp.norm_def,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]

private theorem memLp_two_of_lintegral_le_ai {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ) {B : ℝ}
    (hle : (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal B) : MemLp f 2 μ := by
  have hsq : eLpNorm f 2 μ ^ 2 < ⊤ :=
    (lintegral_enorm_sq_eq_eLpNorm_sq_ai hf).symm ▸ hle.trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat] at hsq
  have h1 := ENNReal.rpow_lt_top_of_nonneg (show (0 : ℝ) ≤ 2⁻¹ by positivity) hsq.ne
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h1

private theorem sq_le_const_sqrt_imp_sq_le {S C : ℝ} (hS : 0 ≤ S)
    (h : S ≤ C * Real.sqrt S) : S ≤ C ^ 2 := by
  by_cases hS0 : S = 0
  · rw [hS0]; exact sq_nonneg C
  · have hpos : 0 < Real.sqrt S := Real.sqrt_pos.mpr (lt_of_le_of_ne hS (Ne.symm hS0))
    have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS
    have hsqrt : Real.sqrt S ≤ C := by nlinarith
    calc S = Real.sqrt S ^ 2 := (Real.sq_sqrt hS).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ hpos.le hsqrt 2

private theorem ballBox_mono_ai {n : ℕ} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    ballBox n R₁ ⊆ ballBox n R₂ := fun _ hk ↦
  (mem_ballBox_iff n R₂ _).mpr fun j ↦ lt_of_lt_of_le ((mem_ballBox_iff n R₁ _).mp hk j) hR

private theorem tendsto_finset_sum_ai {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {b : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | cons a t hat ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem tendsto_lintegral_indicator_ballBox_sq {m : ℕ} {f : ConfigSpace m → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    Tendsto (fun K : ℕ ↦
        ∫⁻ x : ConfigSpace m,
          ‖(ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator f x‖ₑ ^ 2)
      atTop (𝓝 (∫⁻ x : ConfigSpace m, ‖f x‖ₑ ^ 2)) := by
  have hm : ∀ K : ℕ,
      AEMeasurable (fun x : ConfigSpace m ↦
        ‖(ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator f x‖ₑ ^ 2) volume :=
    fun K ↦ ((hf.indicator ((measurableSet_ballBox m _).prod MeasurableSet.univ)).eNorm).pow_const 2
  have hmono : ∀ x : ConfigSpace m, Monotone (fun K ↦
      ‖(ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator f x‖ₑ ^ 2) := by
    intro x K₁ K₂ hK
    dsimp only
    by_cases hx1 : x ∈ ballBox m ((K₁ + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)
    · have hx2 : x ∈ ballBox m ((K₂ + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3) :=
        ⟨ballBox_mono_ai (Nat.cast_le.mpr (Nat.add_le_add_right hK 1)) hx1.1, trivial⟩
      rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]
    · rw [Set.indicator_of_notMem hx1, eNorm_zero, zero_pow two_ne_zero]; exact zero_le
  have htend : ∀ x : ConfigSpace m,
      Tendsto (fun K : ℕ ↦
        ‖(ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator f x‖ₑ ^ 2)
        atTop (𝓝 (‖f x‖ₑ ^ 2)) := fun x ↦ by
    let K₀ : ℕ := ⌈‖x.1‖⌉₊
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with K hK
    have hxK : x ∈ ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3) := by
      refine ⟨(mem_ballBox_iff m _ _).mpr fun j ↦ ?_, trivial⟩
      have h1 : ‖x.1 j‖ ≤ ‖x.1‖ := norm_le_pi_norm x.1 j
      have h2 : ‖x.1‖ ≤ (K₀ : ℝ) := Nat.le_ceil ‖x.1‖
      have h3 : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
      push_cast; linarith
    rw [Set.indicator_of_mem hxK]
  exact lintegral_tendsto_of_tendsto_of_monotone hm (Eventually.of_forall hmono)
    (Eventually.of_forall htend)

private theorem memLp_and_tendsto_norm_sq_indicator_ballBox {m : ℕ} {f : ConfigSpace m → ℂ}
    (hf : AEStronglyMeasurable f volume) {C : ℝ}
    (hbound : ∀ K : ℕ, ∃ hK : MemLp ((ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ
        (Set.univ : Set Vec3)).indicator f) 2 volume,
      ‖hK.toLp ((ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator f)‖ ^ 2 ≤ C ^ 2) :
    MemLp f 2 volume ∧
      Tendsto (fun K : ℕ ↦
        (eLpNorm ((ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator f)
          2 volume).toReal ^ 2)
        atTop (𝓝 ((eLpNorm f 2 volume).toReal ^ 2)) := by
  have hlim := tendsto_lintegral_indicator_ballBox_sq hf
  have hle_K : ∀ K : ℕ,
      (∫⁻ x : ConfigSpace m,
        ‖(ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator f x‖ₑ ^ 2) ≤
        ENNReal.ofReal (C ^ 2) := fun K ↦ by
    obtain ⟨hK, hKb⟩ := hbound K
    have h1 := lintegral_enorm_sq_eq_ofReal_norm_sq_ai
      (hK.toLp ((ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator f))
    have hcongr : (∫⁻ x : ConfigSpace m,
        ‖hK.toLp ((ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator f) x‖ₑ ^ 2) =
        ∫⁻ x : ConfigSpace m,
          ‖(ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator f x‖ₑ ^ 2 :=
      lintegral_congr_ae (hK.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [← hcongr, h1]
    exact ENNReal.ofReal_le_ofReal hKb
  have hlin_le : (∫⁻ x : ConfigSpace m, ‖f x‖ₑ ^ 2) ≤ ENNReal.ofReal (C ^ 2) :=
    le_of_tendsto hlim (Eventually.of_forall hle_K)
  have hf_lp : MemLp f 2 volume := memLp_two_of_lintegral_le_ai hf hlin_le
  refine ⟨hf_lp, ?_⟩
  have htop : (∫⁻ x : ConfigSpace m, ‖f x‖ₑ ^ 2) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin_le
  have hreal := (ENNReal.tendsto_toReal htop).comp hlim
  rw [lintegral_enorm_sq_eq_eLpNorm_sq_ai hf, ENNReal.toReal_pow] at hreal
  refine hreal.congr fun K ↦ ?_
  dsimp only [Function.comp_apply]
  obtain ⟨hK, _⟩ := hbound K
  rw [lintegral_enorm_sq_eq_eLpNorm_sq_ai hK.aestronglyMeasurable, ENNReal.toReal_pow]

/-! ### 2. Section 8 Inclusion $\mathrm{Dom}(\hat H_\mathrm{I}^*) \subseteq V$ -/

private theorem inner_projTSector_right {n : ℕ} (f g : SectorHilbert n) :
    inner ℂ f (projTSector n g) = inner ℂ (projTSector n f) (projTSector n g) := by
  rw [sector_inner_eq_integral, sector_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_projTSector n f, coeFn_projTSector n g] with x hfx hgx
  rw [hfx, hgx, indicatorT_apply, indicatorT_apply]
  by_cases hx : x ∈ setF n ×ˢ (Set.univ : Set Vec3) <;> simp [hx]

private theorem projTSector_cutoffAPlusLp_ae {φ : FockHilbert} (n : ℕ) (R : ℝ) :
    (projTSector (n + 1) (cutoffAPlusLp n 0 R (projTComplSector n (φ n))) :
        ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
      (ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)).indicator (vSectorFn φ n) := by
  have hae1 : (cutoffAPlusLp n 0 R (projTComplSector n (φ n)) :
        ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
      (ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)).indicator
        (aPlusSector n (indicatorTCompl n (φ n))) := by
    refine (coeFn_cutoffAPlusLp n 0 R _).trans ?_
    have h2 : cutoffAPlusFn n 0 R (projTComplSector n (φ n)) =ᵐ[volume]
        cutoffAPlusFn n 0 R (indicatorTCompl n (φ n)) :=
      cutoffAPlusFn_congr_ae 0 R (coeFn_projTComplSector n (φ n))
    refine h2.trans (Eventually.of_forall fun x ↦ ?_)
    rw [cutoffAPlusFn_apply, annulusBox_eq_ballBox_of_nonpos (n + 1) le_rfl R]
  filter_upwards [coeFn_projTSector (n + 1)
    (cutoffAPlusLp n 0 R (projTComplSector n (φ n))), hae1] with x hx1 hx2
  rw [hx1, indicatorT_apply]
  by_cases hxF : x ∈ setF (n + 1) ×ˢ (Set.univ : Set Vec3)
  · rw [Set.indicator_of_mem hxF, hx2]
    by_cases hxB : x ∈ ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)
    · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB, vSectorFn_def, indicatorT_apply,
        Set.indicator_of_mem hxF]
    · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB]
  · rw [Set.indicator_of_notMem hxF]
    by_cases hxB : x ∈ ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)
    · rw [Set.indicator_of_mem hxB, vSectorFn_def, indicatorT_apply, Set.indicator_of_notMem hxF]
    · rw [Set.indicator_of_notMem hxB]

private theorem projTSector_cutoffAPlusLp_eq {φ : FockHilbert} (n : ℕ) (R : ℝ) :
    projTSector (n + 1) (cutoffAPlusLp n 0 R (φ n)) =
      projTSector (n + 1) (cutoffAPlusLp n 0 R (projTComplSector n (φ n))) := by
  let φn : SectorHilbert n := φ n
  have hae_L :
      (projTSector (n + 1) (cutoffAPlusLp n 0 R φn) : ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
        (ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)).indicator
          (indicatorT (n + 1) (aPlusSector n φn)) := by
    have hae : (cutoffAPlusLp n 0 R φn : ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
        cutoffAPlusFn n 0 R φn := coeFn_cutoffAPlusLp n 0 R φn
    filter_upwards [coeFn_projTSector (n + 1) (cutoffAPlusLp n 0 R φn), hae] with x hx1 hx_cut
    rw [hx1, indicatorT_apply]
    by_cases hxF : x ∈ setF (n + 1) ×ˢ (Set.univ : Set Vec3)
    · rw [Set.indicator_of_mem hxF, hx_cut, cutoffAPlusFn_apply,
        annulusBox_eq_ballBox_of_nonpos (n + 1) le_rfl R]
      by_cases hxB : x ∈ ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)
      · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB, indicatorT_apply,
          Set.indicator_of_mem hxF]
      · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB]
    · rw [Set.indicator_of_notMem hxF]
      by_cases hxB : x ∈ ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)
      · rw [Set.indicator_of_mem hxB, indicatorT_apply, Set.indicator_of_notMem hxF]
      · rw [Set.indicator_of_notMem hxB]
  have hae_R := projTSector_cutoffAPlusLp_ae (φ := φ) n R
  rw [vSectorFn_eq_indicatorT_aPlusSector] at hae_R
  exact Lp.ext (hae_L.trans hae_R.symm)

/-- **Section 8 Adjoint-to-$V$ Inclusion** (`main.tex` Eq. `\label{functional_calc_v4}`):
every vector in $\mathrm{Dom}(\hat H_\mathrm{I}^*)$ lies in $V$. -/
theorem adjoint_domain_le_inDomainV {φ : FockHilbert}
    (hφ : φ ∈ diracInteractionOp.adjoint.domain) : inDomainV φ := by
  let C_φ : ℝ := (6 / 5 : ℝ) * ‖diracInteractionOp.adjoint ⟨φ, hφ⟩‖ + (1 / 2 : ℝ) * ‖φ‖
  let g : ∀ n : ℕ, ℕ → SectorHilbert (n + 1) := fun n K ↦
    projTSector (n + 1) (cutoffAPlusLp n 0 ((K + 1 : ℕ) : ℝ) (projTComplSector n (φ n)))
  have hsum_bound : ∀ M K : ℕ, ∑ n ∈ Finset.range M, ‖g n K‖ ^ 2 ≤ C_φ ^ 2 := fun M K ↦ by
    let R : ℝ := ((K + 1 : ℕ) : ℝ)
    let D_nat : ∀ k : ℕ, Set (PhotonMomenta (k + 1)) := fun k ↦ setF (k + 1)
    have hD_nat : ∀ k, MeasurableSet (D_nat k) := fun k ↦ MeasurableSet.setF (k + 1)
    let χ_nat : ∀ k : ℕ, SectorHilbert k := fun k ↦
      match k with
      | 0 => 0
      | n + 1 => g n K
    have hMinus_nat : ∀ k : ℕ, aMinusBaseMemLp k (χ_nat k) := fun k ↦ by
      cases k with
      | zero => simp [χ_nat, aMinusBaseMemLp_zero]
      | succ n =>
        rw [aMinusBaseMemLp_succ]
        have hsupp : (annulusBox (n + 1) 0 R ×ˢ (Set.univ : Set Vec3)).indicator
            (χ_nat (n + 1) : ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
            (χ_nat (n + 1) : ConfigSpace (n + 1) → ℂ) := by
          have hae : (χ_nat (n + 1) : ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
              (ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)).indicator (vSectorFn φ n) :=
            projTSector_cutoffAPlusLp_ae (φ := φ) n R
          rw [annulusBox_eq_ballBox_of_nonpos (n + 1) le_rfl R]
          filter_upwards [hae] with x hx
          by_cases hxB : x ∈ ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)
          · exact Set.indicator_of_mem hxB _
          · rw [Set.indicator_of_notMem hxB, hx, Set.indicator_of_notMem hxB]
        have heq := cutoffAMinusLp_apply_ae_eq_aMinusSector (r := 0) (r' := 0)
          (R := R) (R' := R) le_rfl le_rfl hsupp
        exact (Lp.memLp (cutoffAMinusLp n 0 R (χ_nat (n + 1)))).ae_eq heq
    have hPlus_nat : ∀ k : ℕ,
        MemLp ((D_nat k ×ˢ Set.univ).indicator (aPlusSector k (χ_nat k))) 2 volume := fun k ↦ by
      cases k with
      | zero =>
        have hae : (D_nat 0 ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector 0 (χ_nat 0)) =ᵐ[volume]
            0 := by
          have h0 : (χ_nat 0 : ConfigSpace 0 → ℂ) =ᵐ[volume] 0 := by
            change ((0 : SectorHilbert 0) : ConfigSpace 0 → ℂ) =ᵐ[volume] 0
            exact Lp.coeFn_zero ℂ 2 volume
          refine (aPlusSector_congr_ae h0).indicator.trans ?_
          rw [aPlusSector_zero]; exact Eventually.of_forall fun _ ↦ by simp
        exact MemLp.zero.ae_eq hae.symm
      | succ n =>
        have hT : (χ_nat (n + 1) : ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
            (setF (n + 1) ×ˢ Set.univ).indicator
              (cutoffAPlusLp n 0 R (projTComplSector n (φ n))) := by
          rw [← indicatorT_def]
          exact coeFn_projTSector (n + 1) (cutoffAPlusLp n 0 R (projTComplSector n (φ n)))
        have hae : (D_nat (n + 1) ×ˢ (Set.univ : Set Vec3)).indicator
            (aPlusSector (n + 1) (χ_nat (n + 1))) =ᵐ[volume] 0 := by
          have h1 := (aPlusSector_congr_ae hT).indicator
            (s := D_nat (n + 1) ×ˢ (Set.univ : Set Vec3))
          have h0 := indicator_setF_aPlusSector_indicator_setF_eq_zero (n + 1)
            (cutoffAPlusLp n 0 R (projTComplSector n (φ n)))
          dsimp only [D_nat]
          exact h1.trans (EventuallyEq.of_eq h0)
        exact MemLp.zero.ae_eq hae.symm
    let D : ∀ m : Fin (M + 1), Set (PhotonMomenta (m.1 + 1)) := fun m ↦ D_nat m.1
    have hD : ∀ m, MeasurableSet (D m) := fun m ↦ hD_nat m.1
    have hFD : ∀ m, setF (m.1 + 1) ⊆ D m := fun _ ↦ Subset.rfl
    let χ : ∀ m : Fin (M + 1), SectorHilbert m.1 := fun m ↦ χ_nat m.1
    let hMinus : ∀ m, aMinusBaseMemLp m.1 (χ m) := fun m ↦ hMinus_nat m.1
    let hPlus : ∀ m, MemLp ((D m ×ˢ Set.univ).indicator (aPlusSector m.1 (χ m))) 2 volume :=
      fun m ↦ hPlus_nat m.1
    have hpair := norm_sum_inner_adjoint_candidate_le hφ M D hD hFD χ hMinus hPlus
    have hterm_val_nat : ∀ k : ℕ,
        inner ℂ φ (aMinusBaseKet k (χ_nat k) (hMinus_nat k)) +
          inner ℂ φ (ketSector (k + 1)
            ((hPlus_nat k).toLp ((D_nat k ×ˢ Set.univ).indicator (aPlusSector k (χ_nat k))))) =
          ((‖χ_nat k‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
      have hplus0 :
          (hPlus_nat k).toLp ((D_nat k ×ˢ Set.univ).indicator (aPlusSector k (χ_nat k))) = 0 := by
        apply Lp.ext
        cases k with
        | zero =>
          have h0 : (χ_nat 0 : ConfigSpace 0 → ℂ) =ᵐ[volume] 0 := by
            change ((0 : SectorHilbert 0) : ConfigSpace 0 → ℂ) =ᵐ[volume] 0
            exact Lp.coeFn_zero ℂ 2 volume
          refine (MemLp.coeFn_toLp (hPlus_nat 0)).trans
            ((aPlusSector_congr_ae h0).indicator.trans ?_)
          rw [aPlusSector_zero]
          have hz : ((D_nat 0 ×ˢ (Set.univ : Set Vec3)).indicator
              (0 : ConfigSpace 1 → ℂ)) =ᵐ[volume] 0 :=
            Eventually.of_forall fun _ ↦ by simp
          exact hz.trans (Lp.coeFn_zero ℂ 2 volume).symm
        | succ n =>
          have hT : (χ_nat (n + 1) : ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
              (setF (n + 1) ×ˢ Set.univ).indicator
                (cutoffAPlusLp n 0 R (projTComplSector n (φ n))) := by
            rw [← indicatorT_def]
            exact coeFn_projTSector (n + 1) (cutoffAPlusLp n 0 R (projTComplSector n (φ n)))
          refine (MemLp.coeFn_toLp (hPlus_nat (n + 1))).trans ?_
          have h1 := (aPlusSector_congr_ae hT).indicator
            (s := D_nat (n + 1) ×ˢ (Set.univ : Set Vec3))
          have h0 := indicator_setF_aPlusSector_indicator_setF_eq_zero (n + 1)
            (cutoffAPlusLp n 0 R (projTComplSector n (φ n)))
          have hdz : (D_nat (n + 1) ×ˢ (Set.univ : Set Vec3)).indicator
              (aPlusSector (n + 1) (χ_nat (n + 1))) =ᵐ[volume] 0 := by
            dsimp only [D_nat]; exact h1.trans (EventuallyEq.of_eq h0)
          exact hdz.trans (Lp.coeFn_zero ℂ 2 volume).symm
      rw [hplus0, ketSector_zero, inner_zero_right, add_zero]
      cases k with
      | zero =>
        rw [aMinusBaseKet_zero, inner_zero_right]
        change (0 : ℂ) = ((‖(0 : SectorHilbert 0)‖ ^ 2 : ℝ) : ℂ)
        rw [norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero]
      | succ n =>
        have hsupp : (annulusBox (n + 1) 0 R ×ˢ (Set.univ : Set Vec3)).indicator
            (χ_nat (n + 1) : ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
            (χ_nat (n + 1) : ConfigSpace (n + 1) → ℂ) := by
          have hae : (χ_nat (n + 1) : ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
              (ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)).indicator (vSectorFn φ n) :=
            projTSector_cutoffAPlusLp_ae (φ := φ) n R
          rw [annulusBox_eq_ballBox_of_nonpos (n + 1) le_rfl R]
          filter_upwards [hae] with x hx
          by_cases hxB : x ∈ ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)
          · exact Set.indicator_of_mem hxB _
          · rw [Set.indicator_of_notMem hxB, hx, Set.indicator_of_notMem hxB]
        have hcut_eq :
            ((aMinusBaseMemLp_succ n (χ_nat (n + 1))).mp (hMinus_nat (n + 1))).toLp
              (aMinusSector n (χ_nat (n + 1))) =
            cutoffAMinusLp n 0 R (χ_nat (n + 1)) := by
          apply Lp.ext
          exact (MemLp.coeFn_toLp _).trans
            ((cutoffAMinusLp_apply_ae_eq_aMinusSector (r := 0) (r' := 0)
              (R := R) (R' := R) le_rfl le_rfl hsupp).symm)
        rw [aMinusBaseKet_succ, hcut_eq, inner_ketSector_right,
          ← inner_cutoffAPlusLp_eq_inner_cutoffAMinusLp, inner_projTSector_right,
          projTSector_cutoffAPlusLp_eq]
        have hproj_eq :
            projTSector (n + 1) (cutoffAPlusLp n 0 R (projTComplSector n (φ n))) =
              χ_nat (n + 1) := rfl
        rw [hproj_eq, inner_self_eq_norm_sq_to_K]
        exact_mod_cast rfl
    have hterm_val : ∀ m : Fin (M + 1),
        inner ℂ φ (aMinusBaseKet m.1 (χ m) (hMinus m)) +
          inner ℂ φ (ketSector (m.1 + 1)
            ((hPlus m).toLp ((D m ×ˢ Set.univ).indicator (aPlusSector m.1 (χ m))))) =
          ((‖χ m‖ ^ 2 : ℝ) : ℂ) := fun m ↦ hterm_val_nat m.1
    simp_rw [hterm_val] at hpair
    let S : ℝ := ∑ m : Fin (M + 1), ‖χ m‖ ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_cast : (∑ m : Fin (M + 1), ((‖χ m‖ ^ 2 : ℝ) : ℂ)) = (S : ℂ) := by
      dsimp only [S]; rw [← Complex.ofReal_sum]
    rw [hsum_cast, Complex.norm_real, Real.norm_of_nonneg hS_nn] at hpair
    have hS_le : S ≤ C_φ ^ 2 := sq_le_const_sqrt_imp_sq_le hS_nn hpair
    have hS_eq : S = ∑ n ∈ Finset.range M, ‖g n K‖ ^ 2 := by
      dsimp only [S]
      rw [Fin.sum_univ_succ]
      have h0 : ‖χ 0‖ ^ 2 = 0 := by
        change ‖χ_nat (0 : Fin (M + 1)).1‖ ^ 2 = 0
        rw [Fin.val_zero]
        change ‖(0 : SectorHilbert 0)‖ ^ 2 = 0
        rw [norm_zero, zero_pow two_ne_zero]
      have hsucc : ∀ i : Fin M, ‖χ i.succ‖ ^ 2 = ‖g i.1 K‖ ^ 2 := fun i ↦ by
        change ‖χ_nat i.succ.1‖ ^ 2 = ‖g i.1 K‖ ^ 2
        rw [Fin.val_succ]
      rw [h0, zero_add]
      simp_rw [hsucc]
      exact Fin.sum_univ_eq_sum_range (fun n ↦ ‖g n K‖ ^ 2) M
    rwa [← hS_eq]
  have hmem_lim : ∀ n : ℕ, MemLp (vSectorFn φ n) 2 volume ∧
      Tendsto (fun K : ℕ ↦
        (eLpNorm ((ballBox (n + 1) ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator
          (vSectorFn φ n)) 2 volume).toReal ^ 2)
        atTop (𝓝 ((eLpNorm (vSectorFn φ n) 2 volume).toReal ^ 2)) := fun n ↦ by
    have hasm : AEStronglyMeasurable (vSectorFn φ n) volume := by
      rw [vSectorFn_eq_indicatorT_aPlusSector, indicatorT_def]
      exact (AEStronglyMeasurable.aPlusSector (Lp.aestronglyMeasurable (φ n))).indicator
        ((MeasurableSet.setF (n + 1)).prod MeasurableSet.univ)
    refine memLp_and_tendsto_norm_sq_indicator_ballBox (C := C_φ) hasm fun K ↦ ?_
    have hlp : MemLp ((ballBox (n + 1) ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator
        (vSectorFn φ n)) 2 volume :=
      (Lp.memLp (g n K)).ae_eq (projTSector_cutoffAPlusLp_ae (φ := φ) n ((K + 1 : ℕ) : ℝ))
    refine ⟨hlp, ?_⟩
    have hnorm_eq : hlp.toLp ((ballBox (n + 1) ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator
        (vSectorFn φ n)) = g n K :=
      Lp.ext ((MemLp.coeFn_toLp hlp).trans
        (projTSector_cutoffAPlusLp_ae (φ := φ) n ((K + 1 : ℕ) : ℝ)).symm)
    rw [hnorm_eq]
    have hsingle := Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖g m K‖)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact hsingle.trans (hsum_bound (n + 1) K)
  rw [inDomainV_iff]
  refine ⟨fun n ↦ (hmem_lim n).1,
    summable_of_sum_range_le (c := C_φ ^ 2) (fun _ ↦ sq_nonneg _) fun M ↦ ?_⟩
  have hsum_lim : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range M,
      (eLpNorm ((ballBox (n + 1) ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator
        (vSectorFn φ n)) 2 volume).toReal ^ 2)
      atTop (𝓝 (∑ n ∈ Finset.range M, (eLpNorm (vSectorFn φ n) 2 volume).toReal ^ 2)) :=
    tendsto_finset_sum_ai (Finset.range M) fun n _ ↦ (hmem_lim n).2
  refine le_of_tendsto hsum_lim (Eventually.of_forall fun K ↦ ?_)
  have heq : (∑ n ∈ Finset.range M,
      (eLpNorm ((ballBox (n + 1) ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator
        (vSectorFn φ n)) 2 volume).toReal ^ 2) =
      ∑ n ∈ Finset.range M, ‖g n K‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Lp.norm_def (g n K),
      eLpNorm_congr_ae (projTSector_cutoffAPlusLp_ae (φ := φ) n ((K + 1 : ℕ) : ℝ))]
  rw [heq]
  exact hsum_bound M K

/-! ### 3. Section 8 Inclusion $\mathrm{Dom}(\hat H_\mathrm{I}^*) \subseteq U$ -/

/-- For every $\phi \in V$, $m \in \mathbb{N}$, and $R \in \mathbb{R}$, the localized action
$1_{B_{R,3}^m \times \mathbb{R}^3} (\hat A \phi)_m$ belongs to $L^2(\mathrm{ConfigSpace}\, m)$. -/
theorem memLp_ballBox_aOpFockFn_of_inDomainV {φ : FockHilbert} (hφ : inDomainV φ)
    (m : ℕ) (R : ℝ) :
    MemLp ((ballBox m R ×ˢ (Set.univ : Set Vec3)).indicator (aOpFockFn φ m)) 2 volume := by
  rw [aOpFockFn_def]
  cases m with
  | zero =>
    rw [aOpSector_zero]
    exact memLp_indicator_ballBox_aMinusSector_of_inDomainV hφ 0 R
  | succ n =>
    have hfun : (ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)).indicator
          (aOpSector (fun k ↦ (φ k : ConfigSpace k → ℂ)) (n + 1)) =
        (ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector n (φ n)) +
          (ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)).indicator
            (aMinusSector (n + 1) (φ (n + 2))) := by
      ext x
      by_cases hx : x ∈ ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3) <;>
        simp [hx, aOpSector_succ]
    rw [hfun]
    exact (memLp_indicator_ballBox_aPlusSector n R (φ n)).add
      (memLp_indicator_ballBox_aMinusSector_of_inDomainV hφ (n + 1) R)

/-- **Section 8 Adjoint-to-$U$ Inclusion** (`main.tex` Eqs. `\label{functional_calc_v1}`–
`\label{functional_calc_v3}`): every vector in $\mathrm{Dom}(\hat H_\mathrm{I}^*)$ lies in $U$. -/
theorem adjoint_domain_le_inDomainU {φ : FockHilbert}
    (hφ : φ ∈ diracInteractionOp.adjoint.domain) : inDomainU φ := by
  have hφV : inDomainV φ := adjoint_domain_le_inDomainV hφ
  let C_φ : ℝ := (6 / 5 : ℝ) * ‖diracInteractionOp.adjoint ⟨φ, hφ⟩‖ + (1 / 2 : ℝ) * ‖φ‖
  have hsum_bound : ∀ M K : ℕ,
      ∑ m ∈ Finset.range (M + 1),
        ‖(memLp_ballBox_aOpFockFn_of_inDomainV hφV m ((K + 1 : ℕ) : ℝ)).toLp
          ((ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator
            (aOpFockFn φ m))‖ ^ 2 ≤ C_φ ^ 2 := by
    intro M K
    let R : ℝ := ((K + 1 : ℕ) : ℝ)
    have hR : 0 < R := by positivity
    let χ_nat : ∀ k : ℕ, SectorHilbert k := fun k ↦
      (memLp_ballBox_aOpFockFn_of_inDomainV hφV k R).toLp
        ((ballBox k R ×ˢ (Set.univ : Set Vec3)).indicator (aOpFockFn φ k))
    have hχ_supp_nat : ∀ k : ℕ,
        (ballBox k R ×ˢ (Set.univ : Set Vec3)).indicator
            (χ_nat k : ConfigSpace k → ℂ) =ᵐ[volume]
          (χ_nat k : ConfigSpace k → ℂ) := fun k ↦ by
      filter_upwards [MemLp.coeFn_toLp (memLp_ballBox_aOpFockFn_of_inDomainV hφV k R)] with x hx
      by_cases hxB : x ∈ ballBox k R ×ˢ (Set.univ : Set Vec3)
      · exact Set.indicator_of_mem hxB _
      · rw [Set.indicator_of_notMem hxB, hx, Set.indicator_of_notMem hxB]
    have hMinus_nat : ∀ k : ℕ, aMinusBaseMemLp k (χ_nat k) := fun k ↦ by
      cases k with
      | zero => simp [aMinusBaseMemLp_zero]
      | succ n =>
        rw [aMinusBaseMemLp_succ]
        have hsupp_ann :
            (annulusBox (n + 1) 0 R ×ˢ (Set.univ : Set Vec3)).indicator
              (χ_nat (n + 1) : ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
              (χ_nat (n + 1) : ConfigSpace (n + 1) → ℂ) := by
          rw [annulusBox_eq_ballBox_of_nonpos (n + 1) le_rfl R]
          exact hχ_supp_nat (n + 1)
        exact (Lp.memLp (cutoffAMinusLp n 0 R (χ_nat (n + 1)))).ae_eq
          (cutoffAMinusLp_apply_ae_eq_aMinusSector (r := 0) (r' := 0) (R := R) (R' := R)
            le_rfl le_rfl hsupp_ann)
    let χ : ∀ m : Fin (M + 1), SectorHilbert m.1 := fun m ↦ χ_nat m.1
    let hMinus : ∀ m, aMinusBaseMemLp m.1 (χ m) := fun m ↦ hMinus_nat m.1
    let radBound : Fin (M + 1) → ℝ := fun m ↦
      Real.exp (Real.exp ((m.1 : ℝ) + 1) * (R ^ 2 + 1) ^ (2 * m.1))
    let T₀ : ℝ := max R (Finset.univ.sup' Finset.univ_nonempty radBound)
    have hPlus : ∀ T : ℝ, T₀ ≤ T → ∀ m : Fin (M + 1),
        MemLp ((repairedSetD m.1 T ×ˢ Set.univ).indicator (aPlusSector m.1 (χ m))) 2 volume := by
      intro T hT m
      have hTm : Real.exp (Real.exp ((m.1 : ℝ) + 1) * (R ^ 2 + 1) ^ (2 * m.1)) ≤ T :=
        (Finset.le_sup' radBound (Finset.mem_univ m)).trans ((le_max_right _ _).trans hT)
      let g_m : ConfigSpace m.1 → ℂ :=
        (ballBox m.1 R ×ˢ (Set.univ : Set Vec3)).indicator (χ m : ConfigSpace m.1 → ℂ)
      have hg_van : ∀ x : ConfigSpace m.1, (∃ j : Fin m.1, R ≤ ‖x.1 j‖) → g_m x = 0 :=
        fun x ⟨j, hj⟩ ↦ Set.indicator_of_notMem
          (fun h ↦ not_lt.mpr hj ((mem_ballBox_iff m.1 R _).mp (Set.mem_prod.mp h).1 j)) _
      have h1 := (aPlusSector_congr_ae (hχ_supp_nat m.1).symm).indicator
        (s := repairedSetD m.1 T ×ˢ (Set.univ : Set Vec3))
      have hpt := indicator_repairedSetD_aPlusSector_eq_ballBox hR hTm hg_van
      rw [← repairedSetD_def] at hpt
      have h2 := (aPlusSector_congr_ae (hχ_supp_nat m.1)).indicator
        (s := ballBox (m.1 + 1) T ×ˢ (Set.univ : Set Vec3))
      exact (memLp_indicator_ballBox_aPlusSector m.1 T (χ m)).ae_eq
        ((h1.trans ((EventuallyEq.of_eq hpt).trans h2)).symm)
    let f_nat : ℕ → ℝ → ℂ := fun k T ↦
      inner ℂ φ (aMinusBaseKet k (χ_nat k) (hMinus_nat k)) +
        inner ℂ φ (ketSector (k + 1) (cutoffAPlusLp k 0 T (χ_nat k)))
    have hlim_nat : ∀ k : ℕ,
        Tendsto (f_nat k) atTop (𝓝 ((‖χ_nat k‖ ^ 2 : ℝ) : ℂ)) := fun k ↦ by
      have h1_const : inner ℂ φ (aMinusBaseKet k (χ_nat k) (hMinus_nat k)) =
          match k with
          | 0 => 0
          | n + 1 => inner ℂ ((memLp_indicator_ballBox_aPlusSector n R (φ n)).toLp
              ((ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector n (φ n))))
              (χ_nat (n + 1)) := by
        cases k with
        | zero => rw [aMinusBaseKet_zero, inner_zero_right]
        | succ n =>
          have hsupp_ann :
              (annulusBox (n + 1) 0 R ×ˢ (Set.univ : Set Vec3)).indicator
                (χ_nat (n + 1) : ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
                (χ_nat (n + 1) : ConfigSpace (n + 1) → ℂ) := by
            rw [annulusBox_eq_ballBox_of_nonpos (n + 1) le_rfl R]
            exact hχ_supp_nat (n + 1)
          have hcut_eq :
              ((aMinusBaseMemLp_succ n (χ_nat (n + 1))).mp (hMinus_nat (n + 1))).toLp
                (aMinusSector n (χ_nat (n + 1))) =
              cutoffAMinusLp n 0 R (χ_nat (n + 1)) := by
            apply Lp.ext
            exact (MemLp.coeFn_toLp _).trans
              ((cutoffAMinusLp_apply_ae_eq_aMinusSector (r := 0) (r' := 0) (R := R) (R' := R)
                le_rfl le_rfl hsupp_ann).symm)
          have hplus_eq : cutoffAPlusLp n 0 R (φ n) =
              (memLp_indicator_ballBox_aPlusSector n R (φ n)).toLp
                ((ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)).indicator
                  (aPlusSector n (φ n))) := by
            apply Lp.ext
            filter_upwards [coeFn_cutoffAPlusLp n 0 R (φ n),
              MemLp.coeFn_toLp (memLp_indicator_ballBox_aPlusSector n R (φ n))] with x hx1 hx2
            rw [hx1, hx2, cutoffAPlusFn_apply, annulusBox_eq_ballBox_of_nonpos (n + 1) le_rfl R]
          rw [aMinusBaseKet_succ, hcut_eq, inner_ketSector_right,
            ← inner_cutoffAPlusLp_eq_inner_cutoffAMinusLp, hplus_eq]
      have h2_lim : Tendsto (fun T : ℝ ↦
            inner ℂ φ (ketSector (k + 1) (cutoffAPlusLp k 0 T (χ_nat k)))) atTop
          (𝓝 (inner ℂ ((memLp_indicator_ballBox_aMinusSector_of_inDomainV hφV k R).toLp
              ((ballBox k R ×ˢ (Set.univ : Set Vec3)).indicator
                (aMinusSector k (φ (k + 1))))) (χ_nat k))) := by
        have ht := tendsto_inner_cutoffAMinusLp_ballBox_of_inDomainV hφV k R (hχ_supp_nat k)
        refine ht.congr fun T ↦ ?_
        rw [inner_ketSector_right, inner_cutoffAMinusLp_eq_inner_cutoffAPlusLp]
      have hsum_lim := (tendsto_const_nhds (x :=
          inner ℂ φ (aMinusBaseKet k (χ_nat k) (hMinus_nat k)))).add h2_lim
      have htarg : inner ℂ φ (aMinusBaseKet k (χ_nat k) (hMinus_nat k)) +
          inner ℂ ((memLp_indicator_ballBox_aMinusSector_of_inDomainV hφV k R).toLp
            ((ballBox k R ×ˢ (Set.univ : Set Vec3)).indicator
              (aMinusSector k (φ (k + 1))))) (χ_nat k) = ((‖χ_nat k‖ ^ 2 : ℝ) : ℂ) := by
        rw [h1_const]
        cases k with
        | zero =>
          rw [zero_add]
          have hχ0 : (memLp_indicator_ballBox_aMinusSector_of_inDomainV hφV 0 R).toLp
              ((ballBox 0 R ×ˢ (Set.univ : Set Vec3)).indicator
                (aMinusSector 0 (φ 1))) = χ_nat 0 := by
            apply Lp.ext
            filter_upwards [MemLp.coeFn_toLp
              (memLp_indicator_ballBox_aMinusSector_of_inDomainV hφV 0 R),
              MemLp.coeFn_toLp (memLp_ballBox_aOpFockFn_of_inDomainV hφV 0 R)] with x h1 h2
            rw [h1, h2]
            simp [aOpFockFn_def, aOpSector_zero]
          rw [hχ0, inner_self_eq_norm_sq_to_K]
          exact_mod_cast rfl
        | succ n =>
          rw [← inner_add_left]
          have hχ_sum :
              (memLp_indicator_ballBox_aPlusSector n R (φ n)).toLp
                ((ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)).indicator
                  (aPlusSector n (φ n))) +
              (memLp_indicator_ballBox_aMinusSector_of_inDomainV hφV (n + 1) R).toLp
                ((ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)).indicator
                  (aMinusSector (n + 1) (φ (n + 2)))) = χ_nat (n + 1) := by
            apply Lp.ext
            have hadd := Lp.coeFn_add
              ((memLp_indicator_ballBox_aPlusSector n R (φ n)).toLp
                ((ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)).indicator
                  (aPlusSector n (φ n))))
              ((memLp_indicator_ballBox_aMinusSector_of_inDomainV hφV (n + 1) R).toLp
                ((ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)).indicator
                  (aMinusSector (n + 1) (φ (n + 2)))))
            filter_upwards [hadd,
              MemLp.coeFn_toLp (memLp_indicator_ballBox_aPlusSector n R (φ n)),
              MemLp.coeFn_toLp (memLp_indicator_ballBox_aMinusSector_of_inDomainV hφV (n + 1) R),
              MemLp.coeFn_toLp (memLp_ballBox_aOpFockFn_of_inDomainV hφV (n + 1) R)]
              with x hx h1 h2 h3
            rw [hx, Pi.add_apply, h1, h2, h3]
            by_cases hxB : x ∈ ballBox (n + 1) R ×ˢ (Set.univ : Set Vec3)
            · simp [hxB, aOpFockFn_def, aOpSector_succ]
            · simp [hxB]
          rw [hχ_sum, inner_self_eq_norm_sq_to_K]
          exact_mod_cast rfl
      rw [htarg] at hsum_lim
      exact hsum_lim
    let S : ℝ := ∑ m : Fin (M + 1), ‖χ m‖ ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_lim : Tendsto (fun T : ℝ ↦ ∑ m : Fin (M + 1), f_nat m.1 T) atTop (𝓝 (S : ℂ)) := by
      have hsum := tendsto_finset_sum_ai (Finset.univ : Finset (Fin (M + 1))) fun m _ ↦
        hlim_nat m.1
      have hcast : (∑ m : Fin (M + 1), ((‖χ m‖ ^ 2 : ℝ) : ℂ)) = (S : ℂ) := by
        dsimp only [S]; rw [← Complex.ofReal_sum]
      rwa [hcast] at hsum
    have hnorm_lim : Tendsto (fun T : ℝ ↦ ‖∑ m : Fin (M + 1), f_nat m.1 T‖) atTop (𝓝 S) := by
      have h1 := hsum_lim.norm
      rwa [Complex.norm_real, Real.norm_of_nonneg hS_nn] at h1
    have hev_bd : ∀ᶠ T : ℝ in atTop,
        ‖∑ m : Fin (M + 1), f_nat m.1 T‖ ≤ C_φ * Real.sqrt S := by
      filter_upwards [eventually_ge_atTop T₀] with T hT
      have hpair := norm_sum_inner_adjoint_candidate_le hφ M
        (fun m ↦ repairedSetD m.1 T) (fun m ↦ measurableSet_repairedSetD m.1 T)
        (fun m ↦ setF_subset_repairedSetD m.1 T) χ hMinus (hPlus T hT)
      have hcut_eq : ∀ m : Fin (M + 1),
          cutoffAPlusLp m.1 0 T (χ m) = (hPlus T hT m).toLp
            ((repairedSetD m.1 T ×ˢ (Set.univ : Set Vec3)).indicator
              (aPlusSector m.1 (χ m))) := fun m ↦ by
        have hTm : Real.exp (Real.exp ((m.1 : ℝ) + 1) * (R ^ 2 + 1) ^ (2 * m.1)) ≤ T :=
          (Finset.le_sup' radBound (Finset.mem_univ m)).trans ((le_max_right _ _).trans hT)
        let g_m : ConfigSpace m.1 → ℂ :=
          (ballBox m.1 R ×ˢ (Set.univ : Set Vec3)).indicator (χ m : ConfigSpace m.1 → ℂ)
        have hg_van : ∀ x : ConfigSpace m.1, (∃ j : Fin m.1, R ≤ ‖x.1 j‖) → g_m x = 0 :=
          fun x ⟨j, hj⟩ ↦ Set.indicator_of_notMem
            (fun h ↦ not_lt.mpr hj ((mem_ballBox_iff m.1 R _).mp (Set.mem_prod.mp h).1 j)) _
        apply Lp.ext
        have hae1 := (aPlusSector_congr_ae (hχ_supp_nat m.1).symm).indicator
          (s := repairedSetD m.1 T ×ˢ (Set.univ : Set Vec3))
        have hpt := indicator_repairedSetD_aPlusSector_eq_ballBox hR hTm hg_van
        rw [← repairedSetD_def] at hpt
        have hae2 := (aPlusSector_congr_ae (hχ_supp_nat m.1)).indicator
          (s := ballBox (m.1 + 1) T ×ˢ (Set.univ : Set Vec3))
        filter_upwards [coeFn_cutoffAPlusLp m.1 0 T (χ m),
          MemLp.coeFn_toLp (hPlus T hT m), hae1, hae2] with x h1 h2 h3 h4
        rw [h1, cutoffAPlusFn_apply, annulusBox_eq_ballBox_of_nonpos (m.1 + 1) le_rfl T,
          h2, h3, hpt, h4]
      have heq_f : (∑ m : Fin (M + 1), f_nat m.1 T) = ∑ m : Fin (M + 1),
          (inner ℂ φ (aMinusBaseKet m.1 (χ m) (hMinus m)) +
            inner ℂ φ (ketSector (m.1 + 1) ((hPlus T hT m).toLp
              ((repairedSetD m.1 T ×ˢ Set.univ).indicator (aPlusSector m.1 (χ m)))))) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [f_nat]
        change inner ℂ φ (aMinusBaseKet m.1 (χ m) (hMinus m)) +
            inner ℂ φ (ketSector (m.1 + 1) (cutoffAPlusLp m.1 0 T (χ m))) = _
        rw [hcut_eq m]
      rw [heq_f]
      exact hpair
    have hS_le_prod : S ≤ C_φ * Real.sqrt S := le_of_tendsto hnorm_lim hev_bd
    have hS_le : S ≤ C_φ ^ 2 := sq_le_const_sqrt_imp_sq_le hS_nn hS_le_prod
    have hS_eq : S = ∑ m ∈ Finset.range (M + 1), ‖χ_nat m‖ ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun k ↦ ‖χ_nat k‖ ^ 2) (M + 1)
    rwa [hS_eq] at hS_le
  have hmem_lim : ∀ m : ℕ, MemLp (aOpFockFn φ m) 2 volume ∧
      Tendsto (fun K : ℕ ↦
        (eLpNorm ((ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator
          (aOpFockFn φ m)) 2 volume).toReal ^ 2)
        atTop (𝓝 ((eLpNorm (aOpFockFn φ m) 2 volume).toReal ^ 2)) := fun m ↦ by
    have hasm : AEStronglyMeasurable (aOpFockFn φ m) volume := by
      rw [aOpFockFn_def]
      cases m with
      | zero =>
        rw [aOpSector_zero]
        exact AEStronglyMeasurable.aMinusSector (Lp.aestronglyMeasurable (φ 1))
      | succ n =>
        have hfun : aOpSector (fun k ↦ (φ k : ConfigSpace k → ℂ)) (n + 1) =
            aPlusSector n (φ n) + aMinusSector (n + 1) (φ (n + 2)) :=
          funext (aOpSector_succ _ n)
        rw [hfun]
        exact (AEStronglyMeasurable.aPlusSector (Lp.aestronglyMeasurable (φ n))).add
          (AEStronglyMeasurable.aMinusSector (Lp.aestronglyMeasurable (φ (n + 2))))
    refine memLp_and_tendsto_norm_sq_indicator_ballBox (C := C_φ) hasm fun K ↦ ?_
    refine ⟨memLp_ballBox_aOpFockFn_of_inDomainV hφV m _, ?_⟩
    have hsingle := Finset.single_le_sum (fun j _ ↦
      sq_nonneg ‖(memLp_ballBox_aOpFockFn_of_inDomainV hφV j ((K + 1 : ℕ) : ℝ)).toLp
        ((ballBox j ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator (aOpFockFn φ j))‖)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
    exact hsingle.trans (hsum_bound m K)
  rw [inDomainU_iff]
  refine ⟨fun m ↦ (hmem_lim m).1,
    summable_of_sum_range_le (c := C_φ ^ 2) (fun _ ↦ sq_nonneg _) fun M ↦ ?_⟩
  cases M with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ M' =>
    have hsum_lim : Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.range (M' + 1),
        (eLpNorm ((ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator
          (aOpFockFn φ m)) 2 volume).toReal ^ 2)
        atTop (𝓝 (∑ m ∈ Finset.range (M' + 1), (eLpNorm (aOpFockFn φ m) 2 volume).toReal ^ 2)) :=
      tendsto_finset_sum_ai (Finset.range (M' + 1)) fun m _ ↦ (hmem_lim m).2
    refine le_of_tendsto hsum_lim (Eventually.of_forall fun K ↦ ?_)
    have heq : (∑ m ∈ Finset.range (M' + 1),
        (eLpNorm ((ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator
          (aOpFockFn φ m)) 2 volume).toReal ^ 2) =
        ∑ m ∈ Finset.range (M' + 1),
          ‖(memLp_ballBox_aOpFockFn_of_inDomainV hφV m ((K + 1 : ℕ) : ℝ)).toLp
            ((ballBox m ((K + 1 : ℕ) : ℝ) ×ˢ (Set.univ : Set Vec3)).indicator
              (aOpFockFn φ m))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Lp.norm_toLp]
    rw [heq]
    exact hsum_bound M' K

/-- **Section 8 Adjoint-to-Domain Inclusion** (`main.tex` line 2761):
$\mathrm{Dom}(\hat H_\mathrm{I}^*) \le \mathrm{Dom}(\hat H_\mathrm{I})$. -/
theorem adjoint_domain_le_domain :
    diracInteractionOp.adjoint.domain ≤ diracInteractionOp.domain := fun φ hφ ↦ by
  rw [mem_diracInteractionOp_domain_iff, inDomainH_iff]
  exact ⟨adjoint_domain_le_inDomainV hφ, adjoint_domain_le_inDomainU hφ⟩

end Papers.arxiv_2311_12870
end
end
