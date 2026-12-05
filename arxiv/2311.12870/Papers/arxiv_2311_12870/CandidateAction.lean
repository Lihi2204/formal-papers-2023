module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v1),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.AnnihilationCancellation

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Three-Vector Candidate Action, $W \subseteq U$, and Quantitative $R' \to \infty$ Tail Limit

This module formalizes the three-vector Fock decomposition of $\ket{\hat A \chi}$ and the
inclusions $W \subseteq U$ and $W \subseteq \mathrm{Dom}(\hat H_\mathrm{I})$ (Section 5), together
with the quantitative $R' \to \infty$ multi-photon tail vanishing for `repairedSetD` (Section 6) of
Mads J. Damgaard, *Self-adjointness of a simplified Dirac interaction operator without any cutoffs*
(`arXiv:2311.12870v1`), proved under standard Lean axioms.

## Main declarations and source correspondence

* Section 5, Eq. `\label{hat_A_chi_v1}` & Section 8, Eq. `\label{hat_A_chi_v2}`:
  `aOpCandidateKet`, `aOpFockFn_mkCandidateChi_ae`, `inDomainU_mkCandidateChi`,
  `inDomainH_mkCandidateChi`, `candidateSetW_subset_inDomainU`, `candidateSetW_subset_inDomainH`.
* Section 6, lines 1477–1480: `norm_chiStepLp_repairedSetD_sq_le`,
  `norm_mkCandidateChi_sub_ketSector_le_two_mul_chiStepLp`, `tendsto_mkCandidateChi_repairedSetD`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_12870

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology

private theorem enorm_sq_eq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnNorm]

/-! ### 1. Three-Vector Decomposition and $W \subseteq U, \mathrm{Dom}(\hat H_\mathrm{I})$ -/

/-- The three-vector Fock decomposition of $\ket{\hat A \chi}$ matching Section 5, Eq.
`\label{hat_A_chi_v1}` and Section 8, Eq. `\label{hat_A_chi_v2}`. -/
def aOpCandidateKet (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m) (hMinus : aMinusBaseMemLp m χm)
    (hPlus : MemLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume) : FockHilbert :=
  aMinusBaseKet m χm hMinus +
    ketSector (m + 1) (hPlus.toLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm))) +
    offLastAMinusKet m D hD χm

theorem aOpCandidateKet_def (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m) (hMinus : aMinusBaseMemLp m χm)
    (hPlus : MemLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume) :
    aOpCandidateKet m D hD χm hMinus hPlus =
      aMinusBaseKet m χm hMinus +
        ketSector (m + 1) (hPlus.toLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm))) +
        offLastAMinusKet m D hD χm := by rfl

@[simp]
theorem aOpCandidateKet_apply (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m) (hMinus : aMinusBaseMemLp m χm)
    (hPlus : MemLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume) (s : ℕ) :
    aOpCandidateKet m D hD χm hMinus hPlus s =
      aMinusBaseKet m χm hMinus s +
        ketSector (m + 1) (hPlus.toLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm))) s +
        offLastAMinusKet m D hD χm s := by rfl

private theorem aMinusBaseKet_apply_eq_zero {m s : ℕ} (hms : m ≠ s + 1)
    (χm : SectorHilbert m) (hMinus : aMinusBaseMemLp m χm) :
    aMinusBaseKet m χm hMinus s = 0 := by
  cases m with
  | zero => simp [aMinusBaseKet_zero]
  | succ m' => rw [aMinusBaseKet_succ, ketSector_apply_of_ne _ (by omega)]

private theorem aOpSector_mkCandidateChi_of_eq_succ (s : ℕ)
    (D : Set (PhotonMomenta (s + 2))) (hD : MeasurableSet D) (χm : SectorHilbert (s + 1)) :
    aOpFockFn (mkCandidateChi (s + 1) D hD χm) s =ᵐ[volume] aMinusSector s χm := by
  rw [aOpFockFn_def]
  cases s with
  | zero =>
    have h1 : mkCandidateChi 1 D hD χm 1 = χm := by
      change mkCandidateChi 1 D hD χm (1 + 2 * 0) = χm
      rw [mkCandidateChi_apply_even, chiTowerLp_zero]
    rw [aOpSector_zero, h1]
  | succ r =>
    have hr0 : mkCandidateChi (r + 1 + 1) D hD χm r = 0 :=
      mkCandidateChi_apply_of_forall_ne (r + 1 + 1) D hD χm fun _ ↦ by omega
    have hr2 : mkCandidateChi (r + 1 + 1) D hD χm (r + 2) = χm := by
      change mkCandidateChi (r + 1 + 1) D hD χm ((r + 1 + 1) + 2 * 0) = χm
      rw [mkCandidateChi_apply_even, chiTowerLp_zero]
    have ha0 : aPlusSector r (mkCandidateChi (r + 1 + 1) D hD χm r) =ᵐ[volume] 0 := by
      rw [hr0]; refine (aPlusSector_congr_ae (Lp.coeFn_zero ℂ 2 volume)).trans ?_
      rw [aPlusSector_zero]
    filter_upwards [ha0] with x hx
    rw [aOpSector_succ, hx, Pi.zero_apply, zero_add, hr2]

/-- Exact sectorwise $L^2$ identification $\hat A\chi = \ket{\hat A \chi}$ for every sector
$s \in \mathbb{N}$. -/
theorem aOpFockFn_mkCandidateChi_ae (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) (hMinus : aMinusBaseMemLp m χm)
    (hPlus : MemLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume) :
    ∀ s : ℕ, aOpFockFn (mkCandidateChi m D hD χm) s =ᵐ[volume]
      aOpCandidateKet m D hD χm hMinus hPlus s := by
  intro s
  let χ := mkCandidateChi m D hD χm
  let hPlusLp := hPlus.toLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm))
  have hrhs : (aOpCandidateKet m D hD χm hMinus hPlus s : ConfigSpace s → ℂ) =ᵐ[volume]
      (aMinusBaseKet m χm hMinus s : ConfigSpace s → ℂ) +
        (ketSector (m + 1) hPlusLp s : ConfigSpace s → ℂ) +
        (offLastAMinusKet m D hD χm s : ConfigSpace s → ℂ) := by
    rw [aOpCandidateKet_apply]
    filter_upwards [Lp.coeFn_add (aMinusBaseKet m χm hMinus s + ketSector (m + 1) hPlusLp s)
        (offLastAMinusKet m D hD χm s),
      Lp.coeFn_add (aMinusBaseKet m χm hMinus s) (ketSector (m + 1) hPlusLp s)] with x h1 h2
    rw [h1, Pi.add_apply, h2]; rfl
  by_cases hs1 : m = s + 1
  · subst hs1
    have h_lhs := aOpSector_mkCandidateChi_of_eq_succ s D hD χm
    have hbase : (aMinusBaseKet (s + 1) χm hMinus s : ConfigSpace s → ℂ) =ᵐ[volume]
        aMinusSector s χm := by
      rw [aMinusBaseKet_succ, ketSector_apply_self]; exact MemLp.coeFn_toLp _
    have hp0 : ketSector (s + 2) hPlusLp s = 0 := ketSector_apply_of_ne _ (by omega)
    have ho0 : offLastAMinusKet (s + 1) D hD χm s = 0 :=
      offLastAMinusKet_apply_of_forall_ne (s + 1) D hD χm fun _ ↦ by omega
    filter_upwards [h_lhs, hrhs, hbase, Lp.coeFn_zero ℂ 2 (volume : Measure (ConfigSpace s))]
      with x hx_l hx_r hxb h0
    rw [hx_l, hx_r, Pi.add_apply, Pi.add_apply, hxb, hp0, ho0, h0]; simp
  · by_cases hs2 : ∃ k : ℕ, s = m + 2 * k + 1
    · rcases hs2 with ⟨k, rfl⟩
      have h_cancel : aPlusSector (m + 2 * k) (χ (m + 2 * k)) +
          aMinusTerm (m + 2 * k + 1) (Fin.last (m + 2 * k + 1)) (χ (m + 2 * k + 2)) =ᵐ[volume]
          (ketSector (m + 1) hPlusLp (m + 2 * k + 1) : ConfigSpace (m + 2 * k + 1) → ℂ) := by
        have h1 : χ (m + 2 * k) = chiTowerLp m D hD χm k := mkCandidateChi_apply_even m D hD χm k
        have h2 : χ (m + 2 * k + 2) = chiTowerLp m D hD χm (k + 1) := by
          change χ (m + 2 * (k + 1)) = chiTowerLp m D hD χm (k + 1)
          exact mkCandidateChi_apply_even m D hD χm (k + 1)
        rw [h1, h2]
        cases k with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero, chiTowerLp_zero, ketSector_apply_self]
          filter_upwards [aMinusTerm_last_chiTowerLp_one_add_aPlusSector_ae m D hD χm,
            hPlus.coeFn_toLp] with x hc hp
          rw [Pi.add_apply, add_comm, ← Pi.add_apply, hc, hp]
        | succ k' =>
          rw [ketSector_apply_of_ne _ (by omega)]
          filter_upwards [aMinusTerm_last_chiTowerLp_succ_add_aPlusSector_ae m D hD χm k',
            Lp.coeFn_zero ℂ 2 (volume : Measure (ConfigSpace (m + 2 * (k' + 1) + 1)))]
            with x hc hz
          rw [Pi.add_apply, add_comm, ← Pi.add_apply, hc, hz, Pi.zero_apply]
      have h_off : (fun x ↦ ∑ l : Fin (m + 2 * k + 1),
          aMinusTerm (m + 2 * k + 1) l.castSucc (χ (m + 2 * k + 2)) x) =ᵐ[volume]
          (offLastAMinusKet m D hD χm (m + 2 * k + 1) : ConfigSpace (m + 2 * k + 1) → ℂ) := by
        have h2 : χ (m + 2 * k + 2) = chiTowerLp m D hD χm (k + 1) := by
          change χ (m + 2 * (k + 1)) = chiTowerLp m D hD χm (k + 1)
          exact mkCandidateChi_apply_even m D hD χm (k + 1)
        have hae_step : (χ (m + 2 * k + 2) : ConfigSpace (m + 2 * k + 2) → ℂ) =ᵐ[volume]
            chiStep (m + 2 * k) (chiTruncSet m D k) (chiTowerLp m D hD χm k) := by
          rw [h2, chiTowerLp_succ]; exact coeFn_chiStepLp _ _ _ _
        rw [offLastAMinusKet_apply_odd]
        filter_upwards [eventually_all.mpr fun l : Fin (m + 2 * k + 1) ↦
            aMinusTerm_congr_ae l.castSucc hae_step,
          coeFn_offLastAMinusTowerLp m D hD χm k] with x hx_sum hx_off
        rw [hx_off, offLastAMinusStepFn_apply]
        exact Finset.sum_congr rfl fun l _ ↦ hx_sum l
      have hbase0 := aMinusBaseKet_apply_eq_zero (s := m + 2 * k + 1) (by omega) χm hMinus
      filter_upwards [hrhs, h_cancel, h_off,
        Lp.coeFn_zero ℂ 2 (volume : Measure (ConfigSpace (m + 2 * k + 1)))] with x hxr hxc hxo h0
      rw [aOpFockFn_apply, aOpSector_succ, aMinusSector_apply, Fin.sum_univ_castSucc]
      rw [hxr, Pi.add_apply, Pi.add_apply, hbase0, h0, Pi.zero_apply, zero_add,
        ← hxc, ← hxo, Pi.add_apply]
      ring
    · have ha_zero : aOpFockFn χ s =ᵐ[volume] 0 := by
        rw [aOpFockFn_def]
        cases s with
        | zero =>
          have hχ1 : χ 1 = 0 := mkCandidateChi_apply_of_forall_ne m D hD χm fun k ↦ by omega
          rw [aOpSector_zero, hχ1]
          exact (aMinusSector_congr_ae (Lp.coeFn_zero ℂ 2 volume)).trans (by rw [aMinusSector_zero])
        | succ r =>
          have hχr : χ r = 0 :=
            mkCandidateChi_apply_of_forall_ne m D hD χm fun k hk ↦ hs2 ⟨k, by omega⟩
          have hχr2 : χ (r + 2) = 0 := mkCandidateChi_apply_of_forall_ne m D hD χm fun k hk ↦ by
            cases k with
            | zero => exact hs1 (by omega)
            | succ k' => exact hs2 ⟨k', by omega⟩
          have h1 : aPlusSector r (χ r) =ᵐ[volume] 0 := by
            rw [hχr]; exact (aPlusSector_congr_ae (Lp.coeFn_zero ℂ 2 volume)).trans
              (by rw [aPlusSector_zero])
          have h2 : aMinusSector (r + 1) (χ (r + 2)) =ᵐ[volume] 0 := by
            rw [hχr2]; exact (aMinusSector_congr_ae (Lp.coeFn_zero ℂ 2 volume)).trans
              (by rw [aMinusSector_zero])
          filter_upwards [h1, h2] with x hx1 hx2; rw [aOpSector_succ, hx1, hx2]; simp
      have hbase0 := aMinusBaseKet_apply_eq_zero hs1 χm hMinus
      have hplus0 : ketSector (m + 1) hPlusLp s = 0 :=
        ketSector_apply_of_ne _ fun h ↦ hs2 ⟨0, by omega⟩
      have hoff0 : offLastAMinusKet m D hD χm s = 0 :=
        offLastAMinusKet_apply_of_forall_ne m D hD χm fun k hk ↦ hs2 ⟨k, hk⟩
      filter_upwards [ha_zero, hrhs, Lp.coeFn_zero ℂ 2 (volume : Measure (ConfigSpace s))]
        with x hxl hxr h0
      rw [hxl, hxr, Pi.add_apply, Pi.add_apply, hbase0, hplus0, hoff0, h0]; simp

/-- Every candidate state constructed with $\hat A^-_m\chi_m \in L^2$ and
$1_{D \times \mathbb{R}^3}\hat A^+_m \chi_m \in L^2$ belongs to $U$. -/
theorem inDomainU_mkCandidateChi {m : ℕ} {D : Set (PhotonMomenta (m + 1))}
    (hD : MeasurableSet D) {χm : SectorHilbert m} (hMinus : aMinusBaseMemLp m χm)
    (hPlus : MemLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume) :
    inDomainU (mkCandidateChi m D hD χm) := by
  rw [inDomainU_iff]
  have hae := aOpFockFn_mkCandidateChi_ae m D hD χm hMinus hPlus
  refine ⟨fun s ↦ (Lp.memLp _).ae_eq (hae s).symm, ?_⟩
  have heq : (fun s : ℕ ↦ (eLpNorm (aOpFockFn (mkCandidateChi m D hD χm) s) 2 volume).toReal ^ 2) =
      fun s : ℕ ↦ ‖aOpCandidateKet m D hD χm hMinus hPlus s‖ ^ 2 := by
    ext s; rw [eLpNorm_congr_ae (hae s), Lp.norm_def]
  rw [heq]; exact summable_fock_norm_sq _

/-- Every candidate state constructed from $F_{m+1} \subseteq D$ with
$\hat A^-_m\chi_m \in L^2$ and $1_{D \times \mathbb{R}^3}\hat A^+_m \chi_m \in L^2$ belongs to
$\mathrm{Dom}(\hat H_\mathrm{I})$. -/
theorem inDomainH_mkCandidateChi {m : ℕ} {D : Set (PhotonMomenta (m + 1))}
    (hD : MeasurableSet D) (hFD : setF (m + 1) ⊆ D) {χm : SectorHilbert m}
    (hMinus : aMinusBaseMemLp m χm)
    (hPlus : MemLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume) :
    inDomainH (mkCandidateChi m D hD χm) := by
  rw [inDomainH_iff]
  exact ⟨inDomainV_mkCandidateChi hD hFD hPlus, inDomainU_mkCandidateChi hD hMinus hPlus⟩

/-- Section 5 main theorem: $W \subseteq U$. -/
theorem candidateSetW_subset_inDomainU : candidateSetW ⊆ {ψ | inDomainU ψ} := by
  intro _ hχ
  obtain ⟨_, _, hD, _, _, _, hMinus, hPlus, rfl⟩ := (mem_candidateSetW_iff _).mp hχ
  exact inDomainU_mkCandidateChi hD hMinus hPlus

/-- Combined Sections 4–5 theorem: $W \subseteq \mathrm{Dom}(\hat H_\mathrm{I}) = V \cap U$. -/
theorem candidateSetW_subset_inDomainH : candidateSetW ⊆ {ψ | inDomainH ψ} := by
  intro ψ hχ
  rw [Set.mem_ofPred_eq, inDomainH_iff]
  exact ⟨candidateSetW_subset_inDomainV hχ, candidateSetW_subset_inDomainU hχ⟩

/-! ### 2. Section 6 Quantitative $R' \to \infty$ Multi-Photon Tail Vanishing -/

private theorem lintegral_compl_ball3_weight_inv_norm {R' : ℝ} (hR' : 0 ≤ R') :
    (∫⁻ q : Vec3, ENNReal.ofReal
        ((ball3 R')ᶜ.indicator (fun v ↦ ((‖v‖ ^ 2 + 1) ^ 4 * ‖v‖)⁻¹) q)) =
      ENNReal.ofReal (2 * Real.pi / (3 * (R' ^ 2 + 1) ^ 3)) := by
  have hint := (integrable_weight_inv_norm.integrableOn).integrable_indicator
    (measurableSet_ball3 R').compl
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun q ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) q),
    MeasureTheory.integral_indicator (measurableSet_ball3 R').compl,
    integral_compl_ball3_weight_inv_norm R' hR']

private theorem chiStepTerm_repairedSetD_lintegral_sq_le (m : ℕ) {R' : ℝ} (hR' : 0 ≤ R')
    (j : Fin (m + 1)) {g : ConfigSpace m → ℂ} (hg : AEStronglyMeasurable g volume) :
    (∫⁻ x : ConfigSpace (m + 2), ‖chiStepTerm m (repairedSetD m R') j g x‖ₑ ^ 2) ≤
      ENNReal.ofReal (2 / ((m + 1 : ℕ) : ℝ) / (R' ^ 2 + 1) ^ 3) *
        ∫⁻ z : ConfigSpace m, ‖g z‖ₑ ^ 2 := by
  let c0 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-2 * ((m + 2 : ℕ) : ℝ)) *
    (((m + 2 : ℕ) : ℝ) / (4 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ))))
  let wKn : Vec3 → ℝ≥0∞ := fun q ↦ ENNReal.ofReal ((ball3 1)ᶜ.indicator (fun v ↦ (‖v‖ ^ 5)⁻¹) q)
  let wKj : Vec3 → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (((‖q‖ ^ 2 + 1) ^ 4 * ‖q‖)⁻¹)
  let wKjTail : Vec3 → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal ((ball3 R')ᶜ.indicator (fun v ↦ ((‖v‖ ^ 2 + 1) ^ 4 * ‖v‖)⁻¹) q)
  let wKjTot : Vec3 → ℝ≥0∞ := fun q ↦ wKjTail q + ENNReal.ofReal (((R' ^ 2 + 1) ^ 3)⁻¹) * wKj q
  have hmKn : Measurable wKn := ENNReal.measurable_ofReal.comp
    (((continuous_norm.pow 5).measurable.inv).indicator (measurableSet_ball3 1).compl)
  have hmKj : Measurable wKj := ENNReal.measurable_ofReal.comp
    ((((continuous_norm.pow 2).add continuous_const).pow 4).mul continuous_norm).measurable.inv
  have hmKjTail : Measurable wKjTail := ENNReal.measurable_ofReal.comp
    (((((continuous_norm.pow 2).add continuous_const).pow 4).mul
      continuous_norm).measurable.inv.indicator (measurableSet_ball3 R').compl)
  have hmKjTot : Measurable wKjTot := hmKjTail.add (measurable_const.mul hmKj)
  have hpt : ∀ x : ConfigSpace (m + 2), ‖chiStepTerm m (repairedSetD m R') j g x‖ₑ ^ 2 ≤
      c0 * (wKn (x.1 (Fin.last (m + 1))) * (wKjTot (x.1 j.castSucc) *
        ‖g (removeCoord j (Fin.init x.1), x.2 + x.1 j.castSucc + x.1 (Fin.last (m + 1)))‖ₑ ^ 2)) :=
    fun x ↦ by
    by_cases hx : x.1 ∈ shellE (m + 1) ∩ extendPhotonSet (repairedSetD m R')ᶜ
    · have h1mem : x.1 (Fin.last (m + 1)) ∈ (ball3 1)ᶜ := by
        rw [mem_compl_iff, mem_ball3_iff, not_lt]; exact (one_lt_norm_last_of_mem_shellE hx.1).le
      have hnotD : Fin.init x.1 ∉ repairedSetD m R' := by simpa [mem_extendPhotonSet] using hx.2
      have hnotB : Fin.init x.1 ∉ ballBox (m + 1) R' :=
        fun hb ↦ hnotD (repairedSetD_def m R' ▸ Or.inr hb)
      have hEx : ∃ i₀ : Fin (m + 1), R' ≤ ‖x.1 i₀.castSucc‖ := by
        rw [mem_ballBox_iff] at hnotB; push Not at hnotB; exact hnotB
      obtain ⟨i₀, hi₀⟩ := hEx
      rw [chiStepTerm_eq_factored, Set.indicator_of_mem h1mem, eNorm_mul, mul_pow,
        ← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hj_sq : ((((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 2) * Real.sqrt ‖x.1 j.castSucc‖)⁻¹) ^ 2 =
          ((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 4 * ‖x.1 j.castSucc‖)⁻¹ := by
        rw [inv_pow, mul_pow, Real.sq_sqrt (norm_nonneg _)]; ring_nf
      have hkn_sq : ((Real.sqrt (‖x.1 (Fin.last (m + 1))‖ ^ 5))⁻¹) ^ 2 =
          (‖x.1 (Fin.last (m + 1))‖ ^ 5)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]
      have hprod_ge : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2 :=
        one_le_prod_finset _ _ fun i _ ↦ by nlinarith [sq_nonneg ‖x.1 i.castSucc‖]
      have hbase_le :
          ‖(((-Real.exp (-((m + 2 : ℕ) : ℝ)) * (Real.sqrt (‖x.1 (Fin.last (m + 1))‖ ^ 5))⁻¹ *
            (chiWeightF m (repairedSetD m R') x.1 /
              (((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 2) * Real.sqrt ‖x.1 j.castSucc‖)) *
            (∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹) : ℝ) : ℂ)‖ ^ 2 ≤
          (Real.exp (-2 * ((m + 2 : ℕ) : ℝ)) *
            (((m + 2 : ℕ) : ℝ) / (4 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ)))) *
            (‖x.1 (Fin.last (m + 1))‖ ^ 5)⁻¹ *
            (((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 4 * ‖x.1 j.castSucc‖)⁻¹ *
              ((∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹) ^ 2) := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hf_sq := sq_chiWeightF_le m (repairedSetD m R') x.1
        have hexp_sq : (-Real.exp (-((m + 2 : ℕ) : ℝ))) ^ 2 =
            Real.exp (-2 * ((m + 2 : ℕ) : ℝ)) := by rw [neg_sq, sq, ← Real.exp_add]; ring_nf
        calc (-Real.exp (-((m + 2 : ℕ) : ℝ)) * (Real.sqrt (‖x.1 (Fin.last (m + 1))‖ ^ 5))⁻¹ *
              (chiWeightF m (repairedSetD m R') x.1 /
                (((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 2) * Real.sqrt ‖x.1 j.castSucc‖)) *
              (∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹) ^ 2
          _ = (-Real.exp (-((m + 2 : ℕ) : ℝ))) ^ 2 *
                (chiWeightF m (repairedSetD m R') x.1 ^ 2) *
                ((Real.sqrt (‖x.1 (Fin.last (m + 1))‖ ^ 5))⁻¹) ^ 2 *
                ((((((‖x.1 j.castSucc‖ ^ 2 + 1) ^ 2) * Real.sqrt ‖x.1 j.castSucc‖)⁻¹) ^ 2) *
                  ((∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹) ^ 2) := by ring
          _ ≤ _ := by rw [hexp_sq, hkn_sq, hj_sq]; gcongr
      rw [enorm_sq_eq]
      refine (ENNReal.ofReal_le_ofReal hbase_le).trans ?_
      dsimp only [c0, wKn]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        Set.indicator_of_mem h1mem, mul_assoc (ENNReal.ofReal (Real.exp (-2 * ((m + 2 : ℕ) : ℝ))))]
      simp only [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)) (by positivity)
      by_cases hij : i₀ = j
      · have hj_compl : x.1 j.castSucc ∈ (ball3 R')ᶜ := by
          rw [mem_compl_iff, mem_ball3_iff, not_lt]; exact hij ▸ hi₀
        have h1 : ((∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹) ^ 2 ≤ 1 := by
          have : (∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ hprod_ge
          nlinarith [show 0 ≤ (∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹ by
            positivity]
        refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal h1) (by positivity)).trans ?_
        rw [ENNReal.ofReal_one, mul_one]
        exact le_self_add.trans_eq' (by dsimp [wKjTail]; rw [Set.indicator_of_mem hj_compl])
      · have hi_mem : i₀ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩
        have hi_le : (R' ^ 2 + 1) ^ 2 ≤
            ∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2 := by
          rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hi_mem]
          have hi_ge : (R' ^ 2 + 1) ^ 2 ≤ (‖x.1 i₀.castSucc‖ ^ 2 + 1) ^ 2 := by gcongr
          exact hi_ge.trans (le_mul_of_one_le_right (by positivity)
            (one_le_prod_finset _ _ fun i _ ↦ by nlinarith [sq_nonneg ‖x.1 i.castSucc‖]))
        have hinv_le : ((∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹) ^ 2 ≤
            ((R' ^ 2 + 1) ^ 3)⁻¹ := by
          have h4 : ((∏ i ∈ Finset.univ.erase j, (‖x.1 i.castSucc‖ ^ 2 + 1) ^ 2)⁻¹) ^ 2 ≤
              ((R' ^ 2 + 1) ^ 4)⁻¹ := by
            have := inv_anti₀ (by positivity) hi_le
            calc _ ≤ (((R' ^ 2 + 1) ^ 2)⁻¹) ^ 2 := by gcongr
              _ = ((R' ^ 2 + 1) ^ 4)⁻¹ := by rw [inv_pow]; congr 1; ring
          exact h4.trans (inv_anti₀ (by positivity) (by
            have h1 : (1 : ℝ) ≤ R' ^ 2 + 1 := by nlinarith [sq_nonneg R']
            calc (R' ^ 2 + 1) ^ 3 = (R' ^ 2 + 1) ^ 3 * 1 := by ring
              _ ≤ (R' ^ 2 + 1) ^ 3 * (R' ^ 2 + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = (R' ^ 2 + 1) ^ 4 := by ring))
        refine (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hinv_le)
          (by positivity)).trans ?_
        rw [mul_comm]; exact le_add_self
    · have hzero : chiStepTerm m (repairedSetD m R') j g x = 0 := by
        rw [chiStepTerm_apply, Set.indicator_of_notMem hx]; simp
      simp [hzero]
  have hKn_val : ∫⁻ kn : Vec3, wKn kn = ENNReal.ofReal (2 * Real.pi) := by
    have hint := (integrableOn_inv_norm_fifth_compl_ball3 zero_lt_one).integrable_indicator
      (measurableSet_ball3 1).compl
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun q ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) q),
      integral_indicator_compl_ball3_one_inv_norm_fifth]
  have hKj_val :
      ∫⁻ kj : Vec3, wKjTot kj = ENNReal.ofReal (4 * Real.pi / (3 * (R' ^ 2 + 1) ^ 3)) := by
    dsimp [wKjTot]
    rw [lintegral_add_left hmKjTail, lintegral_compl_ball3_weight_inv_norm hR',
      lintegral_const_mul'' _ hmKj.aemeasurable, lintegral_weight_inv_norm_eq,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hR1 : (R' ^ 2 + 1) ^ 3 ≠ 0 := by positivity
    field_simp; ring
  refine (lintegral_le_chiStepSplit j c0 hmKn.aemeasurable hmKjTot.aemeasurable
    (hg.eNorm.pow_const 2) hpt).trans ?_
  rw [hKn_val, hKj_val, ← mul_assoc]; dsimp [c0]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hR1 : (R' ^ 2 + 1) ^ 3 ≠ 0 := by positivity
  have hexp_m : Real.exp (-2 * ((m + 2 : ℕ) : ℝ)) * ((m + 2 : ℕ) : ℝ) ≤ 1 := by
    rw [neg_mul, Real.exp_neg, inv_mul_eq_div, div_le_one (Real.exp_pos _)]
    have h1 := Real.add_one_le_exp ((m + 2 : ℕ) : ℝ)
    have h2 : Real.exp ((m + 2 : ℕ) : ℝ) ≤ Real.exp (2 * ((m + 2 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) by positivity])
    linarith
  have h3_le : (2 / (3 * ((m + 1 : ℕ) : ℝ) * (R' ^ 2 + 1) ^ 3)) ≤
      2 / ((m + 1 : ℕ) : ℝ) / (R' ^ 2 + 1) ^ 3 := by
    rw [div_div]
    refine div_le_div_of_nonneg_left zero_le_two (by positivity) ?_
    nlinarith [show 0 ≤ ((m + 1 : ℕ) : ℝ) * (R' ^ 2 + 1) ^ 3 by positivity]
  calc
    Real.exp (-2 * ((m + 2 : ℕ) : ℝ)) *
        (((m + 2 : ℕ) : ℝ) / (4 * Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ))) *
        (2 * Real.pi) * (4 * Real.pi / (3 * (R' ^ 2 + 1) ^ 3))
      = (Real.exp (-2 * ((m + 2 : ℕ) : ℝ)) * ((m + 2 : ℕ) : ℝ)) *
          (2 / (3 * ((m + 1 : ℕ) : ℝ) * (R' ^ 2 + 1) ^ 3)) := by field_simp
    _ ≤ 1 * (2 / (3 * ((m + 1 : ℕ) : ℝ) * (R' ^ 2 + 1) ^ 3)) := by gcongr
    _ ≤ 2 / ((m + 1 : ℕ) : ℝ) / (R' ^ 2 + 1) ^ 3 := by rwa [one_mul]

/-- Quantitative $R' \to \infty$ decay for `chiStepLp` on `repairedSetD m R'`. -/
theorem norm_chiStepLp_repairedSetD_sq_le (m : ℕ) {R' : ℝ} (hR' : 0 ≤ R') (g : SectorHilbert m) :
    ‖chiStepLp m (repairedSetD m R') (measurableSet_repairedSetD m R') g‖ ^ 2 ≤
      2 * ((m + 1 : ℕ) : ℝ) / (R' ^ 2 + 1) ^ 3 * ‖g‖ ^ 2 := by
  rw [chiStepLp_eq_sum]
  refine (norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ _).trans ?_
  have hterm : ∀ j : Fin (m + 1),
      ‖chiStepTermLp m (repairedSetD m R') (measurableSet_repairedSetD m R') j g‖ ^ 2 ≤
        2 / ((m + 1 : ℕ) : ℝ) / (R' ^ 2 + 1) ^ 3 * ‖g‖ ^ 2 := fun j ↦ by
    have hb := (memLp_two_and_norm_sq_le_of_lintegral
      (AEStronglyMeasurable.chiStepTerm (measurableSet_repairedSetD m R') j
        (Lp.aestronglyMeasurable g))
      (B := 2 / ((m + 1 : ℕ) : ℝ) / (R' ^ 2 + 1) ^ 3 * ‖g‖ ^ 2) (by positivity) (by
        rw [ENNReal.ofReal_mul (by positivity), ← lintegral_enorm_sq_eq_ofReal_norm_sq g]
        exact chiStepTerm_repairedSetD_lintegral_sq_le m hR' j (Lp.aestronglyMeasurable g))).2
    rw [Lp.norm_def, eLpNorm_congr_ae
      (coeFn_chiStepTermLp m (repairedSetD m R') (measurableSet_repairedSetD m R') j g)]
    exact hb
  have hcard : ((Finset.univ : Finset (Fin (m + 1))).card : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp
  have hsum := (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
  rw [hcard]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private theorem norm_chiTowerLp_succ_le_geom_chiStep (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) :
    ∀ k : ℕ, ‖chiTowerLp m D hD χm (k + 1)‖ ≤ (1 / 2 : ℝ) ^ k * ‖chiStepLp m D hD χm‖
  | 0 => by rw [chiTowerLp_succ]; simp [chiTowerLp_zero, chiTruncSet_zero]
  | k + 1 => by
    rw [chiTowerLp_succ]
    refine (norm_chiStepLp_le_half _ _ _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (norm_chiTowerLp_succ_le_geom_chiStep m D hD χm k)
      (by positivity)).trans_eq ?_
    rw [pow_succ]; ring

/-- Tail bound $\|\ket{\chi} - \ket{\chi_m}\| \le 2 \|\chi_{m+2, \mathrm{step}}\|$ in terms of the
first step `chiStepLp m D hD χm`. -/
theorem norm_mkCandidateChi_sub_ketSector_le_two_mul_chiStepLp (m : ℕ)
    (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D) (χm : SectorHilbert m) :
    ‖mkCandidateChi m D hD χm - ketSector m χm‖ ≤ 2 * ‖chiStepLp m D hD χm‖ := by
  have hsub : mkCandidateChi m D hD χm - ketSector m χm =
      ∑' k : ℕ, ketSector (m + 2 * (k + 1)) (chiTowerLp m D hD χm (k + 1)) := by
    rw [mkCandidateChi_def, (summable_ketSector_chiTowerLp m D hD χm).tsum_eq_zero_add]; simp
  rw [hsub]
  have hs : Summable (fun k : ℕ ↦
      ‖ketSector (m + 2 * (k + 1)) (chiTowerLp m D hD χm (k + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_ketSector]; exact norm_chiTowerLp_succ_le_geom_chiStep m D hD χm k)
      (summable_geometric_two.mul_right _)
  refine ((norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k ↦ by
      rw [norm_ketSector]; exact norm_chiTowerLp_succ_le_geom_chiStep m D hD χm k)
      (summable_geometric_two.mul_right _))).trans_eq ?_
  rw [tsum_mul_right, tsum_geometric_two]

/-- Quantitative Section 6 tail convergence: for any base state $\chi_m \in L^2(\mathbb{R}^{3m+3})$,
$\ket{\chi(R')} \to \ket{\chi_m}$ in $\mathbf{H}$ as $R' \to \infty$ with
$D_{m+1}(R') = F_{m+1} \cup B_{R',3}^{m+1}$. -/
theorem tendsto_mkCandidateChi_repairedSetD (m : ℕ) (χm : SectorHilbert m) :
    Tendsto (fun R' : ℝ ↦
        mkCandidateChi m (repairedSetD m R') (measurableSet_repairedSetD m R') χm)
      atTop (𝓝 (ketSector m χm)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun R' : ℝ ↦
      2 * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) * ‖χm‖ ^ 2 / (R' ^ 2 + 1) ^ 3)) atTop (𝓝 0) := by
    have hrad : Tendsto (fun R' : ℝ ↦ (R' ^ 2 + 1) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
        ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).atTop_add tendsto_const_nhds)
    have hdiv : Tendsto (fun R' : ℝ ↦
        2 * ((m + 1 : ℕ) : ℝ) * ‖χm‖ ^ 2 / (R' ^ 2 + 1) ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hrad
    simpa using tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R' hR'
  refine (norm_mkCandidateChi_sub_ketSector_le_two_mul_chiStepLp m (repairedSetD m R')
    (measurableSet_repairedSetD m R') χm).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ((norm_chiStepLp_repairedSetD_sq_le m hR' χm).trans_eq (by ring))

end Papers.arxiv_2311_12870
end
end
