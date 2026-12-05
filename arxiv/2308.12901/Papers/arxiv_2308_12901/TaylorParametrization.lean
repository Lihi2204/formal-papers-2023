module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy and Antonio Carlos Fernandes,
   "A limit of nonplanar 5-body central configurations is nonplanar", arXiv:2308.12901 (v2),
   https://arxiv.org/abs/2308.12901 (DOI: https://doi.org/10.1007/s00205-023-01949-7). Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12901.PuiseuxCurveSelection

import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Connected
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Convergent Taylor Parametrization and Constructive Vertical Degeneracy

Formalizes convergent complex Taylor parametrizations of higher-dimensional central configurations
approaching a lower-dimensional limit and the resulting constructive nontrivial vertical degeneracy
from Section 3 of Albouy–Fernandes (`arXiv:2308.12901`).

## Main declarations

- `Dynamics.exists_taylor_centralConfig_parametrization`: convergent complex Taylor
  parametrization `mC, qC, SC` on a complex disk `Metric.ball 0 R`, real and central on `(-R, R)`,
  keeping the first `d + 1` bodies horizontal and `qC ⟨N - 1, _⟩ c₀ ε = ε ^ k`.
- `Dynamics.exists_nontrivial_vertical_degeneracy_constructive`: explicit nonzero non-affine left
  kernel vector `ζ` of `shiftedWintnerConley mLim qLim lamLim` and nontrivial vertical vector `u`
  annihilating the amended Hessian, extracted from the lowest nonzero vertical Taylor coefficient.

## Source correspondence

From `AlbouyFernandes_5bodies_v2.tex` (Section 3, lines 238–249):
- Proposition 3.2 (line 242): `Dynamics.exists_taylor_centralConfig_parametrization`.
- Constructive proof of Proposition 1.4 (lines 246–249):
  `Dynamics.exists_nontrivial_vertical_degeneracy_constructive`.
-/

public section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace Matrix

namespace Papers.«arxiv_2308_12901»

open _root_.Dynamics

/-! ### 1. Convergent Taylor Parametrization of Central Configurations -/

section TaylorParametrizationHelpers

private lemma eventually_nhdsGT_pos_iff {P : ℝ → Prop} :
    (∀ᶠ t : ℝ in 𝓝[>] 0, P t) ↔ ∃ δ > 0, ∀ ⦃t : ℝ⦄, 0 < t → t < δ → P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  exact ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun t ht0 htd ↦ h (by simpa [Real.dist_eq, abs_of_pos ht0]) ht0⟩,
    fun ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun t htd ht0 ↦
      h ht0 (by simpa [Real.dist_eq, abs_of_pos (Set.mem_Ioi.mp ht0)] using htd)⟩⟩

private lemma tendsto_pow_nhdsGT_pos {k : ℕ} (hk : 0 < k) :
    Tendsto (fun ε : ℝ ↦ ε ^ k) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_pow k).tendsto' 0 0 (zero_pow hk.ne')).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hε ↦ pow_pos hε k)

private lemma vanish_ball_of_eventually_nhdsGT {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
    (hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 R)) (hF_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, F (t : ℂ) = 0)
    {ε : ℂ} (hε : ε ∈ Metric.ball (0 : ℂ) R) : F ε = 0 :=
  hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 R).isPreconnected
    (Metric.mem_ball_self hR) ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht ↦
        Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne')).frequently hF_ev.frequently) hε

private lemma eventually_nhdsGT_of_frequently_semialgebraic {S : Set (Unit → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) (hfreq : ∀ ε > (0 : ℝ), ∃ t ∈ Set.Ioo 0 ε, (fun _ ↦ t) ∈ S) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (fun _ ↦ t) ∈ S := by
  obtain ⟨𝒞, h𝒞_fin, _, h𝒞_conn, h𝒞_un⟩ := hS.exists_finite_isConnected_partition
  choose tSeq ht_mem using fun n : ℕ ↦ hfreq (1 / ((n : ℝ) + 1)) (by positivity)
  choose CSeq hC_mem ht_C using fun n : ℕ ↦ (by simpa [← h𝒞_un] using (ht_mem n).2 : ∃ C ∈ 𝒞, _ ∈ C)
  have : Finite 𝒞 := h𝒞_fin; obtain ⟨⟨C₀, hC₀⟩, hinf⟩ :=
    Finite.exists_infinite_fiber (fun n ↦ (⟨CSeq n, hC_mem n⟩ : 𝒞))
  have hC₀_ord : IsPreconnected ((fun x : Unit → ℝ ↦ x ()) '' C₀) :=
    (h𝒞_conn C₀ hC₀).1.isPreconnected.image _ (continuous_apply ()).continuousOn
  obtain ⟨n₀, hn₀⟩ := (Set.infinite_coe_iff.mp hinf).nonempty
  have ht₀_mem : tSeq n₀ ∈ (fun x : Unit → ℝ ↦ x ()) '' C₀ :=
    ⟨_, (show CSeq n₀ = C₀ from congrArg Subtype.val hn₀) ▸ ht_C n₀, rfl⟩
  rw [eventually_nhdsGT_pos_iff]
  refine ⟨tSeq n₀, (ht_mem n₀).1.1, fun t ht_pos ht_lt ↦ (h𝒞_un ▸ Set.subset_sUnion_of_mem hC₀) ?_⟩
  obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt ht_pos
  obtain ⟨k, hk_eq, hk_gt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt n₁
  have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk_gt.le)
  obtain ⟨x, hxC, hx_eq⟩ := hC₀_ord.ordConnected.out
    ⟨_, (show CSeq k = C₀ from congrArg Subtype.val hk_eq) ▸ ht_C k, rfl⟩ ht₀_mem
    ⟨(by linarith [(ht_mem k).1.2] : tSeq k < t).le, ht_lt.le⟩
  convert hxC using 1; ext _; exact hx_eq.symm

private lemma exists_analyticAt_of_isPuiseuxWith_seq {k : ℕ} {g : ℝ → ℝ} {εSeq : ℕ → ℝ} {c : ℝ}
    (hg : Real.IsPuiseuxWith k g) (hε : Tendsto εSeq atTop (𝓝[>] 0))
    (htend : Tendsto (fun κ ↦ g (εSeq κ ^ k)) atTop (𝓝 c)) :
    ∃ u : ℝ → ℝ, AnalyticAt ℝ u 0 ∧ u 0 = c ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, g (ε ^ k) = u ε := by
  have hε_nhds : Tendsto εSeq atTop (𝓝 0) := hε.mono_right nhdsWithin_le_nhds
  rcases Real.exists_normalized_of_isPuiseuxWith hg with h0 | ⟨m, h, hh, hh0, hev⟩
  · have h0_ev := (tendsto_pow_nhdsGT_pos hg.1).eventually h0
    exact ⟨fun _ ↦ 0, analyticAt_const, (tendsto_nhds_unique htend ((tendsto_const_nhds
      (f := atTop)).congr' ((hε.eventually h0_ev).mono fun _ h ↦ h.symm))).symm, h0_ev⟩
  · have hm0 : 0 ≤ m := by
      by_contra hm_neg; push Not at hm_neg
      let d : ℕ := (-m).toNat; have hd_eq : (d : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have hpow0 : Tendsto (fun κ ↦ εSeq κ ^ d) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : d ≠ 0), Function.comp_def] using
          ((continuous_pow d : Continuous fun t : ℝ ↦ t ^ d).tendsto 0).comp hε_nhds
      have h2 : Tendsto (fun κ ↦ εSeq κ ^ d * g (εSeq κ ^ k)) atTop (𝓝 (h 0)) :=
        (hh.continuousAt.tendsto.comp hε_nhds).congr' (by
          filter_upwards [hε.eventually hev, hε.eventually self_mem_nhdsWithin] with κ hκ hκ0
          dsimp; rw [hκ, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ (Set.mem_Ioi.mp hκ0).ne',
            hd_eq, neg_add_cancel, zpow_zero, one_mul])
      exact hh0 (tendsto_nhds_unique h2 (by simpa using hpow0.mul htend))
    let d : ℕ := m.toNat; let u : ℝ → ℝ := fun t ↦ t ^ d * h t
    have hu_an : AnalyticAt ℝ u 0 := (analyticAt_id.pow d).mul hh
    have hu_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, g (t ^ k) = u t := hev.mono fun t ht ↦ by
      rw [ht]; simp only [u, d, ← zpow_natCast, Int.toNat_of_nonneg hm0]
    exact ⟨u, hu_an, tendsto_nhds_unique (hu_an.continuousAt.tendsto.comp hε_nhds)
      (htend.congr' (hε.eventually hu_ev)), hu_ev⟩

end TaylorParametrizationHelpers

namespace Dynamics
open TauCeti

private abbrev ccIdx (N p : ℕ) := (Fin N × Fin p) ⊕ Fin N ⊕ (Fin N × Fin N)
private abbrev ccEqIdx (N p : ℕ) :=
  ((Fin N × Fin p) ⊕ Unit ⊕ Fin N) ⊕ ((Fin N × Fin N) ⊕ (Fin N × Fin p))

private noncomputable def ccEqPoly {N p : ℕ} (d : ℕ) (hN2 : 2 ≤ N) (c₀ : Fin p) :
    ccEqIdx N p → MvPolynomial (Unit ⊕ ccIdx N p) ℝ :=
  let XR : Unit ⊕ ccIdx N p → MvPolynomial (Unit ⊕ ccIdx N p) ℝ := MvPolynomial.X
  let qX : Fin N → Fin p → MvPolynomial (Unit ⊕ ccIdx N p) ℝ := fun j c ↦ XR (.inr (.inl (j, c)))
  let mX : Fin N → MvPolynomial (Unit ⊕ ccIdx N p) ℝ := fun j ↦ XR (.inr (.inr (.inl j)))
  let SX : Fin N → Fin N → MvPolynomial (Unit ⊕ ccIdx N p) ℝ :=
    fun i j ↦ XR (.inr (.inr (.inr (i, j))))
  Sum.elim
    (Sum.elim (fun ic ↦ if ic.1.1 < d + 1 ∧ d ≤ ic.2.1 then qX ic.1 ic.2 else 0)
      (Sum.elim (fun _ ↦ qX ⟨N - 1, by omega⟩ c₀ - XR (.inl ())) fun i ↦ SX i i))
    (Sum.elim (fun ij ↦ if ij.1 ≠ ij.2 then
        SX ij.1 ij.2 ^ 2 * (∑ c : Fin p, (qX ij.1 c - qX ij.2 c) ^ 2) ^ 3 - 1 else 0)
      fun ic ↦ ∑ j ∈ Finset.univ.erase ic.1, mX j * (SX ic.1 j - 1) * (qX ic.1 ic.2 - qX j ic.2))

private def ccSolClosed {N p : ℕ} (d : ℕ) (hN2 : 2 ≤ N) (c₀ : Fin p) (wLim : ccIdx N p → ℝ)
    (δ₀ : ℝ) : Set ((Unit ⊕ ccIdx N p) → ℝ) :=
  (⋂ α : ccIdx N p, {z | (z (.inr α) - wLim α) ^ 2 ≤ δ₀ ^ 2}) ∩
    ⋂ e : ccEqIdx N p, {z | MvPolynomial.eval z (ccEqPoly d hN2 c₀ e) = 0}

private def ccSol {N p : ℕ} (d : ℕ) (hN2 : 2 ≤ N) (c₀ : Fin p) (wLim : ccIdx N p → ℝ) (δ₀ : ℝ) :
    Set ((Unit ⊕ ccIdx N p) → ℝ) :=
  {z | 0 < z (.inl ())} ∩ ccSolClosed d hN2 c₀ wLim δ₀

private def ccSolMin {N p : ℕ} (d : ℕ) (hN2 : 2 ≤ N) (c₀ : Fin p) (wLim : ccIdx N p → ℝ)
    (δ₀ : ℝ) : Set ((Unit ⊕ ccIdx N p) → ℝ) :=
  ccSol d hN2 c₀ wLim δ₀ ∩ {z | ∀ w : ccIdx N p → ℝ,
    Sum.elim (fun _ ↦ z (.inl ())) w ∈ ccSol d hN2 c₀ wLim δ₀ →
      ∑ α : ccIdx N p, (z (.inr α) - wLim α) ^ 2 ≤ ∑ α : ccIdx N p, (w α - wLim α) ^ 2}

private lemma ccSol_isClosed_and_isSemialgebraic {N p : ℕ} (d : ℕ) (hN2 : 2 ≤ N) (c₀ : Fin p)
    (wLim : ccIdx N p → ℝ) (δ₀ : ℝ) :
    IsClosed (ccSolClosed d hN2 c₀ wLim δ₀) ∧
    IsSemialgebraic (ccSol d hN2 c₀ wLim δ₀) ∧
    IsSemialgebraic (ccSolMin d hN2 c₀ wLim δ₀) := by
  let XR : Unit ⊕ ccIdx N p → MvPolynomial (Unit ⊕ ccIdx N p) ℝ := MvPolynomial.X
  have hClosed : IsClosed (ccSolClosed d hN2 c₀ wLim δ₀) :=
    (isClosed_iInter fun α ↦ isClosed_le (((continuous_apply (Sum.inr α)).sub
      continuous_const).pow 2) continuous_const).inter
      (isClosed_iInter fun e ↦ isClosed_eq (by
        simp_rw [MvPolynomial.eval_eq]; exact continuous_finsetSum _ fun _ _ ↦
          continuous_const.mul (continuous_finsetProd _ fun s _ ↦ (continuous_apply s).pow _))
        continuous_const)
  have hSol_sa : IsSemialgebraic (ccSol d hN2 c₀ wLim δ₀) :=
    (by convert isSemialgebraic_eval_pos (XR (.inl ())) using 1; ext z; simp [XR] :
      IsSemialgebraic {z : (Unit ⊕ ccIdx N p) → ℝ | 0 < z (.inl ())}).inter
      ((IsSemialgebraic.iInter fun α ↦ by
        convert isSemialgebraic_eval_le ((XR (.inr α) - MvPolynomial.C (wLim α)) ^ 2)
          (MvPolynomial.C (δ₀ ^ 2)) using 1; ext z; simp [XR]).inter
        (IsSemialgebraic.iInter fun e ↦ isSemialgebraic_eval_eq_zero (ccEqPoly d hN2 c₀ e)))
  let T_min : Set (((Unit ⊕ ccIdx N p) ⊕ ccIdx N p) → ℝ) :=
    {u | Sum.elim (fun _ ↦ u (.inl (.inl ()))) (u ∘ .inr) ∈ ccSol d hN2 c₀ wLim δ₀ →
      ∑ α : ccIdx N p, (u (.inl (.inr α)) - wLim α) ^ 2 ≤
        ∑ α : ccIdx N p, (u (.inr α) - wLim α) ^ 2}
  have hT_min_sa : IsSemialgebraic T_min := by
    have h1 : IsSemialgebraic {u : ((Unit ⊕ ccIdx N p) ⊕ ccIdx N p) → ℝ |
        Sum.elim (fun _ ↦ u (.inl (.inl ()))) (u ∘ .inr) ∈ ccSol d hN2 c₀ wLim δ₀} := by
      convert hSol_sa.preimage_comp
        (Sum.elim (fun _ : Unit ↦ (.inl (.inl ()) : (Unit ⊕ ccIdx N p) ⊕ ccIdx N p)) .inr) using 1
      congr 1; funext u; congr 1; funext x; cases x <;> rfl
    have h2 : IsSemialgebraic {u : ((Unit ⊕ ccIdx N p) ⊕ ccIdx N p) → ℝ |
        ∑ α : ccIdx N p, (u (.inl (.inr α)) - wLim α) ^ 2 ≤
          ∑ α : ccIdx N p, (u (.inr α) - wLim α) ^ 2} := by
      convert isSemialgebraic_eval_le
        (∑ α : ccIdx N p, (MvPolynomial.X (.inl (.inr α)) - MvPolynomial.C (wLim α)) ^ 2)
        (∑ α : ccIdx N p, (MvPolynomial.X (.inr α) - MvPolynomial.C (wLim α)) ^ 2 :
          MvPolynomial ((Unit ⊕ ccIdx N p) ⊕ ccIdx N p) ℝ) using 1; ext u; simp
    convert h1.compl.union h2 using 1; ext u; simp [T_min, imp_iff_not_or]
  refine ⟨hClosed, hSol_sa, hSol_sa.inter ?_⟩
  convert hT_min_sa.setOf_forall_sumElim using 1; ext z
  simp only [Set.mem_ofPred_eq, T_min, Function.comp_def, Sum.elim_inl, Sum.elim_inr]

private lemma sol_seq_eventually_mem {N p d : ℕ} (hN2 : 2 ≤ N) (c₀ : Fin p)
    {wLim : ccIdx N p → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {mSeq : ℕ → Fin N → ℝ}
    {qSeq : ℕ → Fin N → EuclideanSpace ℝ (Fin p)} {wSeq : ℕ → ccIdx N p → ℝ}
    (hwSeq_def : ∀ κ, wSeq κ = Sum.elim (fun jc ↦ qSeq κ jc.1 jc.2)
      (Sum.elim (mSeq κ) fun ij ↦ if ij.1 = ij.2 then 0 else ‖qSeq κ ij.1 - qSeq κ ij.2‖⁻¹ ^ 3))
    (hwSeq_tend : Tendsto wSeq atTop (nhds wLim)) (hmSeq_pos : ∀ κ i, 0 < mSeq κ i)
    (hcc_seq : ∀ κ, IsCentralConfigWith (mSeq κ) (qSeq κ) (totalMass (mSeq κ)))
    (hseq_horiz : ∀ κ (i : Fin N) (c : Fin p), i.1 < d + 1 → d ≤ c.1 → qSeq κ i c = 0)
    (hlast_pos : ∀ κ, 0 < qSeq κ ⟨N - 1, by omega⟩ c₀) :
    ∀ᶠ κ in atTop,
      Sum.elim (fun _ ↦ qSeq κ ⟨N - 1, by omega⟩ c₀) (wSeq κ) ∈ ccSol d hN2 c₀ wLim δ₀ := by
  filter_upwards [Filter.eventually_all.mpr fun α ↦ ((tendsto_iff_norm_sub_tendsto_zero.mp
    ((continuous_apply α).continuousAt.tendsto.comp hwSeq_tend)).eventually
    (Iic_mem_nhds hδ₀))] with κ hκ_cube
  refine ⟨hlast_pos κ, Set.mem_iInter.mpr fun α ↦ ?_, Set.mem_iInter.mpr ?_⟩
  · simpa [Real.norm_eq_abs, sq_le_sq, abs_of_pos hδ₀] using hκ_cube α
  rintro ((⟨i, c⟩ | ⟨⟩ | i) | (⟨i, j⟩ | ⟨i, c⟩))
  · dsimp only [ccEqPoly, Sum.elim_inl]; split_ifs with h
    exacts [by simp [hwSeq_def κ, hseq_horiz κ i c h.1 h.2], by simp]
  · simp [ccEqPoly, hwSeq_def κ]
  · simp [ccEqPoly, hwSeq_def κ]
  · dsimp only [ccEqPoly, Sum.elim_inr, Sum.elim_inl]; split_ifs with hij
    · simp only [hwSeq_def κ, Set.mem_ofPred_eq, map_sub, map_mul, map_pow, map_one, map_sum,
        MvPolynomial.eval_X, Sum.elim_inr, Sum.elim_inl, hij, ↓reduceIte, sub_eq_zero]
      have hne : ‖qSeq κ i - qSeq κ j‖ ≠ 0 :=
        norm_ne_zero_iff.mpr ((hcc_seq κ).isCollisionFree.sub_ne_zero hij)
      rw [show (∑ c : Fin p, (qSeq κ i c - qSeq κ j c) ^ 2) = ‖qSeq κ i - qSeq κ j‖ ^ 2 by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun c _ ↦ by simp [Real.norm_eq_abs, sq_abs]]; field_simp [hne]
    · simp
  · have hM_ne : totalMass (mSeq κ) ≠ 0 := (totalMass_pos (by omega) (hmSeq_pos κ)).ne'
    have hpw := congr_arg (fun v : EuclideanSpace ℝ (Fin p) ↦ v c)
      (((isCentralConfigWith_iff_pairwise hM_ne).mp (hcc_seq κ)).2 i)
    simp only [ccEqPoly, hwSeq_def κ, Set.mem_ofPred_eq, map_sum, map_mul, map_sub, map_one,
      MvPolynomial.eval_X, Sum.elim_inr, Sum.elim_inl, PiLp.zero_apply] at hpw ⊢
    rw [show ∑ x ∈ Finset.univ.erase i, mSeq κ x *
          ((if i = x then 0 else ‖qSeq κ i - qSeq κ x‖⁻¹ ^ 3) - 1) * (qSeq κ i c - qSeq κ x c) =
        -(∑ j ∈ Finset.univ.erase i, (mSeq κ j * (1 / ‖qSeq κ i - qSeq κ j‖ ^ 3 -
          totalMass (mSeq κ) / totalMass (mSeq κ))) * (qSeq κ j c - qSeq κ i c)) from by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [(Finset.mem_erase.mp hj).1.symm, ↓reduceIte, div_self hM_ne, one_div, inv_pow]
      ring]; simpa using hpw

private lemma eventually_min_semialgebraic {N p d : ℕ} (hN2 : 2 ≤ N) (c₀ : Fin p)
    {wLim : ccIdx N p → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hClosed : IsClosed (ccSolClosed d hN2 c₀ wLim δ₀))
    (hSol_sa : IsSemialgebraic (ccSol d hN2 c₀ wLim δ₀)) {τSeq : ℕ → ℝ} {wSeq : ℕ → ccIdx N p → ℝ}
    (hτ_pos : ∀ κ, 0 < τSeq κ) (hτ_tend : Tendsto τSeq atTop (nhds 0))
    (hev_sol_seq : ∀ᶠ κ in atTop, Sum.elim (fun _ ↦ τSeq κ) (wSeq κ) ∈ ccSol d hN2 c₀ wLim δ₀) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∃ w : ccIdx N p → ℝ, Sum.elim (fun _ ↦ τ) w ∈ ccSolMin d hN2 c₀ wLim δ₀ := by
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hev_sol_seq
  filter_upwards [eventually_nhdsGT_of_frequently_semialgebraic hSol_sa.setOf_exists_sumElim
    fun ε hε ↦ let ⟨κ, hκ_ge, hκ_lt⟩ := ((eventually_ge_atTop K₁).and
      (hτ_tend.eventually (Iio_mem_nhds hε))).exists
      ⟨τSeq κ, ⟨hτ_pos κ, hκ_lt⟩, wSeq κ, hK₁ κ hκ_ge⟩, self_mem_nhdsWithin] with τ ⟨w₀, hw₀⟩ hτ0
  let F_τ : Set (ccIdx N p → ℝ) := {w | Sum.elim (fun _ ↦ τ) w ∈ ccSol d hN2 c₀ wLim δ₀}
  have hF_closed : IsClosed F_τ := (by ext w; simp [F_τ, ccSol, Set.mem_Ioi.mp hτ0] :
    F_τ = (fun w : ccIdx N p → ℝ ↦ Sum.elim (fun _ ↦ τ) w) ⁻¹' ccSolClosed d hN2 c₀ wLim δ₀) ▸
      hClosed.preimage
        (continuous_pi fun | .inl _ => continuous_const | .inr α => continuous_apply α)
  have hF_compact : IsCompact F_τ := (isCompact_univ_pi fun α ↦
    isCompact_Icc (a := wLim α - δ₀) (b := wLim α + δ₀)).of_isClosed_subset hF_closed
      fun w hw α _ ↦ by
        have hsq : (w α - wLim α) ^ 2 ≤ δ₀ ^ 2 := by simpa using Set.mem_iInter.mp hw.2.1 α
        have habs := abs_le.mp (show |w α - wLim α| ≤ δ₀ by
          nlinarith [abs_nonneg (w α - wLim α), sq_abs (w α - wLim α)])
        exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  obtain ⟨w_min, hw_min_mem, hw_min⟩ := hF_compact.exists_isMinOn ⟨w₀, hw₀⟩
    (continuous_finsetSum _ fun α _ ↦
      ((continuous_apply α).sub continuous_const).pow 2).continuousOn
  exact ⟨w_min, hw_min_mem, fun _ hw' ↦ hw_min hw'⟩

private lemma complexify_centralConfig_equations {N p d k : ℕ} (hN2 : 2 ≤ N) (c₀ : Fin p)
    {wLim : ccIdx N p → ℝ} {δ₀ R R₀ : ℝ} (hR_pos : 0 < R)
    {uReal : ccIdx N p → ℝ → ℝ} {U : ccIdx N p → ℂ → ℂ}
    (hU_anR : ∀ α, AnalyticOnNhd ℂ (U α) (Metric.ball 0 R))
    (hU_real : ∀ α (x : ℝ), |x| < R₀ → U α x = uReal α x)
    (hev_Sol : ∀ᶠ t : ℝ in 𝓝[>] 0,
      Sum.elim (fun _ ↦ t ^ k) (fun α ↦ uReal α t) ∈ ccSol d hN2 c₀ wLim δ₀ ∧ |t| < R₀) :
    let mC : Fin N → ℂ → ℂ := fun i ↦ U (.inr (.inl i))
    let qC : Fin N → Fin p → ℂ → ℂ := fun j c ↦ U (.inl (j, c))
    let SC : Fin N → Fin N → ℂ → ℂ := fun i j ↦ U (.inr (.inr (i, j)))
    (∀ ε ∈ Metric.ball (0 : ℂ) R, ∀ i c, i.1 < d + 1 → d ≤ c.1 → qC i c ε = 0) ∧
    (∀ ε ∈ Metric.ball (0 : ℂ) R, qC ⟨N - 1, by omega⟩ c₀ ε = ε ^ k) ∧
    (∀ ε ∈ Metric.ball (0 : ℂ) R, ∀ i c,
      ∑ j ∈ Finset.univ.erase i, mC j ε * (SC i j ε - 1) * (qC i c ε - qC j c ε) = 0) ∧
    (∀ ε ∈ Metric.ball (0 : ℂ) R, ∀ i j, i ≠ j →
      SC i j ε ^ 2 * (∑ c, (qC i c ε - qC j c ε) ^ 2) ^ 3 = 1) := by
  intro mC qC SC
  have hvan : ∀ {F : ℂ → ℂ}, AnalyticOnNhd ℂ F (Metric.ball 0 R) →
      (∀ᶠ t : ℝ in 𝓝[>] 0, F (t : ℂ) = 0) → ∀ ε ∈ Metric.ball (0 : ℂ) R, F ε = 0 :=
    fun hF hEv _ hε ↦ vanish_ball_of_eventually_nhdsGT hR_pos hF hEv hε
  refine ⟨fun ε hε i c hi hc ↦ hvan (hU_anR (.inl (i, c))) (hev_Sol.mono fun t ⟨ht_sol, ht_R₀⟩ ↦ by
      have h0 := Set.mem_iInter.mp ht_sol.2.2 (.inl (.inl (i, c)))
      simp only [ccEqPoly, Sum.elim_inl, hi, hc, and_self, ↓reduceIte, Set.mem_ofPred_eq,
        MvPolynomial.eval_X, Sum.elim_inr] at h0
      rw [hU_real (.inl (i, c)) t ht_R₀, h0, Complex.ofReal_zero]) ε hε,
    fun ε hε ↦ sub_eq_zero.mp <| hvan ((hU_anR (.inl (⟨N - 1, by omega⟩, c₀))).sub
      (fun _ _ ↦ analyticAt_id.pow k)) (hev_Sol.mono fun t ⟨ht_sol, ht_R₀⟩ ↦ by
      have h0 := Set.mem_iInter.mp ht_sol.2.2 (.inl (.inr (.inl ())))
      simp only [ccEqPoly, Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq, map_sub,
        MvPolynomial.eval_X, Pi.sub_apply, Pi.pow_apply, id_eq] at h0 ⊢
      rw [hU_real (.inl (⟨N - 1, by omega⟩, c₀)) t ht_R₀, sub_eq_zero.mp h0]
      push_cast; exact sub_self _) ε hε,
    fun ε hε i c ↦ hvan (fun z hz ↦ Finset.analyticAt_fun_sum _ fun j _ ↦
      ((hU_anR (.inr (.inl j)) z hz).mul
        ((hU_anR (.inr (.inr (i, j))) z hz).sub analyticAt_const)).mul
        ((hU_anR (.inl (i, c)) z hz).sub (hU_anR (.inl (j, c)) z hz)))
      (hev_Sol.mono fun t ⟨ht_sol, ht_R₀⟩ ↦ by
        have h0 := Set.mem_iInter.mp ht_sol.2.2 (.inr (.inr (i, c)))
        simp only [ccEqPoly, Set.mem_ofPred_eq, Sum.elim_inr, map_sum, map_mul, map_sub, map_one,
          MvPolynomial.eval_X, Pi.mul_apply, Pi.sub_apply] at h0 ⊢
        simp_rw [fun α ↦ hU_real α t ht_R₀]; exact_mod_cast h0) ε hε,
    fun ε hε i j hij ↦ sub_eq_zero.mp <| hvan (fun z hz ↦ (((hU_anR (.inr (.inr (i, j))) z hz).pow
      2).mul ((Finset.analyticAt_fun_sum _ fun c _ ↦ ((hU_anR (.inl (i, c)) z hz).sub
        (hU_anR (.inl (j, c)) z hz)).pow 2).pow 3)).sub analyticAt_const)
      (hev_Sol.mono fun t ⟨ht_sol, ht_R₀⟩ ↦ by
        have h0 := Set.mem_iInter.mp ht_sol.2.2 (.inr (.inl (i, j)))
        simp only [ccEqPoly, Sum.elim_inr, Sum.elim_inl, hij, ne_eq, not_false_eq_true, ↓reduceIte,
          Set.mem_ofPred_eq, map_sub, map_mul, map_pow, map_one, map_sum, MvPolynomial.eval_X,
          Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at h0 ⊢
        simp_rw [fun α ↦ hU_real α t ht_R₀]; exact_mod_cast h0) ε hε⟩

private lemma real_centralConfig_on_interval {N p : ℕ} (hN : 1 ≤ N) {R R₀ δg : ℝ}
    (hR_def : R = min R₀ δg) {uReal : ccIdx N p → ℝ → ℝ} {U : ccIdx N p → ℂ → ℂ}
    (hU_real : ∀ α (x : ℝ), |x| < R₀ → U α x = uReal α x)
    (hmem_good : ∀ ⦃y : ℝ⦄, dist y 0 < δg →
      (∀ i, 0 < uReal (.inr (.inl i)) y) ∧
        ∀ ij : Fin N × Fin N, ij.1 ≠ ij.2 → 0 < uReal (.inr (.inr ij)) y)
    (hC_sum_ball : ∀ ε ∈ Metric.ball (0 : ℂ) R, ∀ i c,
      ∑ j ∈ Finset.univ.erase i, U (.inr (.inl j)) ε * (U (.inr (.inr (i, j))) ε - 1) *
        (U (.inl (i, c)) ε - U (.inl (j, c)) ε) = 0)
    (hC_S_ball : ∀ ε ∈ Metric.ball (0 : ℂ) R, ∀ i j, i ≠ j →
      U (.inr (.inr (i, j))) ε ^ 2 * (∑ c, (U (.inl (i, c)) ε - U (.inl (j, c)) ε) ^ 2) ^ 3 = 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (-R) R) :
    let mR : Fin N → ℝ := fun i ↦ uReal (.inr (.inl i)) t
    let qR : Fin N → EuclideanSpace ℝ (Fin p) := fun j ↦ WithLp.toLp 2 fun c ↦ uReal (.inl (j, c)) t
    (∀ i, U (.inr (.inl i)) t = mR i) ∧ (∀ j c, U (.inl (j, c)) t = qR j c) ∧ (∀ i, 0 < mR i) ∧
      IsCentralConfigWith mR qR (totalMass mR) := by
  intro mR qR
  have ht_R₀ : |t| < R₀ := (abs_lt.mpr ht).trans_le (hR_def ▸ min_le_left _ _)
  have ht_good := hmem_good (y := t)
    (by simpa [Real.dist_eq] using (abs_lt.mpr ht).trans_le (hR_def ▸ min_le_right R₀ δg))
  have hM_ne_t : totalMass mR ≠ 0 := (totalMass_pos hN ht_good.1).ne'
  have hball : (t : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_lt] using ht
  have hR_S : ∀ i j, i ≠ j → uReal (.inr (.inr (i, j))) t ^ 2 * (‖qR i - qR j‖ ^ 2) ^ 3 = 1 :=
    fun i j hij ↦ by
      have hC_eq := hC_S_ball (t : ℂ) hball i j hij
      simp only [hU_real _ t ht_R₀] at hC_eq; rw [EuclideanSpace.norm_sq_eq]
      convert (show uReal (.inr (.inr (i, j))) t ^ 2 *
        (∑ c' : Fin p, (uReal (.inl (i, c')) t - uReal (.inl (j, c')) t) ^ 2) ^ 3 = 1 from by
          exact_mod_cast hC_eq) using 3
      exact Finset.sum_congr rfl fun c' _ ↦ by simp [qR, Real.norm_eq_abs, sq_abs]
  have hcol_t : IsCollisionFree qR := isCollisionFree_iff.mpr fun i j hij heq ↦ by
    have := hR_S i j hij; simp [heq] at this
  refine ⟨fun i ↦ hU_real (.inr (.inl i)) t ht_R₀, fun j c ↦ hU_real (.inl (j, c)) t ht_R₀,
    ht_good.1, ?_⟩
  rw [isCentralConfigWith_iff_pairwise hM_ne_t]; refine ⟨hcol_t, fun i ↦ PiLp.ext fun c ↦ ?_⟩
  have hS_eq : ∀ j, j ≠ i → uReal (.inr (.inr (i, j))) t = 1 / ‖qR i - qR j‖ ^ 3 := fun j hij ↦ by
    have hR_eq := hR_S i j hij.symm
    rw [show (‖qR i - qR j‖ ^ 2) ^ 3 = (‖qR i - qR j‖ ^ 3) ^ 2 by ring, ← mul_pow,
      sq_eq_one_iff] at hR_eq
    have hpos := mul_pos (ht_good.2 (i, j) hij.symm)
      (pow_pos (norm_pos_iff.mpr (hcol_t.sub_ne_zero hij.symm)) 3)
    exact eq_one_div_of_mul_eq_one_left (hR_eq.resolve_right (by linarith))
  have hC_sum_t := hC_sum_ball (t : ℂ) hball i c
  simp only [hU_real _ t ht_R₀] at hC_sum_t
  have hR_sum : ∑ j ∈ Finset.univ.erase i, uReal (.inr (.inl j)) t *
      (uReal (.inr (.inr (i, j))) t - 1) * (uReal (.inl (i, c)) t - uReal (.inl (j, c)) t) = 0 :=
    by exact_mod_cast hC_sum_t
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib] at hR_sum
  rw [PiLp.zero_apply, show (∑ j ∈ Finset.univ.erase i, (mR j * (1 / ‖qR i - qR j‖ ^ 3 -
      totalMass mR / totalMass mR)) • (qR j - qR i)).ofLp c =
      ∑ j ∈ Finset.univ.erase i, uReal (.inr (.inl j)) t * (1 / ‖qR i - qR j‖ ^ 3 - 1) *
        (uReal (.inl (j, c)) t - uReal (.inl (i, c)) t) from by
    simp [mR, qR, div_self hM_ne_t], ← hR_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hS_eq j (Finset.mem_erase.mp hj).1]; ring

/-- **Convergent complex Taylor parametrization**: if a collision-free $d$-dimensional central
configuration `(mLim, qLim, lamLim)` with positive masses is the limit of central configurations
`(m κ, q κ, lam κ)` of dimension strictly greater than `d`, then after renumbering, rotating,
translating, and rescaling to `λ = M`, there exists a convergent complex Taylor parametrization
`mC, qC, SC` on `Metric.ball 0 R` around `(mLim', qLim', SLim')`, real and central on `(-R, R)`,
keeping the first `d + 1` bodies horizontal and `qC ⟨N - 1, _⟩ c₀ ε = ε ^ k` (`k ≥ 1`). -/
theorem exists_taylor_centralConfig_parametrization {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hN : 1 ≤ N) {m : ℕ → Fin N → ℝ}
    {lam : ℕ → ℝ} {q : ℕ → Fin N → E} {mLim : Fin N → ℝ} {lamLim : ℝ} {qLim : Fin N → E}
    (hm_pos : ∀ κ i, 0 < m κ i) (hmLim_pos : ∀ i, 0 < mLim i) (hm : Tendsto m atTop (nhds mLim))
    (hlam : Tendsto lam atTop (nhds lamLim)) (hq : Tendsto q atTop (nhds qLim))
    (hcc : ∀ κ, IsCentralConfigWith (m κ) (q κ) (lam κ)) (hcolLim : IsCollisionFree qLim)
    (hdim_lt : ∀ κ, configDim qLim < configDim (q κ)) :
    ∃ (σ : Fin N ≃ Fin N) (Φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (rLim : ℝ)
      (cLim : E) (mLim' : Fin N → ℝ) (qLim' : Fin N → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (c₀ : Fin (Module.finrank ℝ E)) (k : ℕ) (R : ℝ) (mC : Fin N → ℂ → ℂ)
      (qC : Fin N → Fin (Module.finrank ℝ E) → ℂ → ℂ) (SC : Fin N → Fin N → ℂ → ℂ)
      (mR : ℝ → Fin N → ℝ) (qR : ℝ → Fin N → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      configDim qLim + 2 ≤ N ∧ configDim qLim < Module.finrank ℝ E ∧ 0 < rLim ∧
      configDim qLim ≤ c₀.1 ∧ 1 ≤ k ∧ 0 < R ∧ mLim' = mLim ∘ σ ∧
      (∀ j, qLim' j = Φ (rLim • (qLim (σ j) - cLim))) ∧ (∀ i, 0 < mLim' i) ∧
      IsCentralConfigWith mLim' qLim' (totalMass mLim') ∧ (∀ hd1 : configDim qLim + 1 ≤ N,
        AffineIndependent ℝ (fun i : Fin (configDim qLim + 1) ↦ qLim' (Fin.castLE hd1 i)) ∧
        affineSpan ℝ (Set.range (fun i : Fin (configDim qLim + 1) ↦ qLim' (Fin.castLE hd1 i))) =
          affineSpan ℝ (Set.range qLim')) ∧ (∀ j c, configDim qLim ≤ c.1 → qLim' j c = 0) ∧
      (∀ i, AnalyticOnNhd ℂ (mC i) (Metric.ball 0 R)) ∧
      (∀ j c, AnalyticOnNhd ℂ (qC j c) (Metric.ball 0 R)) ∧
      (∀ i j, AnalyticOnNhd ℂ (SC i j) (Metric.ball 0 R)) ∧ (∀ i, mC i 0 = mLim' i) ∧
      (∀ j c, qC j c 0 = qLim' j c) ∧
      (∀ i j, SC i j 0 = if i = j then 0 else ‖qLim' i - qLim' j‖⁻¹ ^ 3) ∧
      (∀ ε ∈ Metric.ball (0 : ℂ) R, ∀ i c,
        i.1 < configDim qLim + 1 → configDim qLim ≤ c.1 → qC i c ε = 0) ∧
      (∀ ε ∈ Metric.ball (0 : ℂ) R, ∀ hN2 : 2 ≤ N, qC ⟨N - 1, by omega⟩ c₀ ε = ε ^ k) ∧
      (∀ ε ∈ Metric.ball (0 : ℂ) R, ∀ i c,
        ∑ j ∈ Finset.univ.erase i, mC j ε * (SC i j ε - 1) * (qC i c ε - qC j c ε) = 0) ∧
      (∀ ε ∈ Metric.ball (0 : ℂ) R, ∀ i j, i ≠ j →
        SC i j ε ^ 2 * (∑ c, (qC i c ε - qC j c ε) ^ 2) ^ 3 = 1) ∧ mR 0 = mLim' ∧ qR 0 = qLim' ∧
      (∀ t ∈ Set.Ioo (-R) R, (∀ i, mC i t = mR t i) ∧ (∀ j c, qC j c t = qR t j c) ∧
        (∀ i, 0 < mR t i) ∧ IsCentralConfigWith (mR t) (qR t) (totalMass (mR t))) := by classical
  set d := configDim qLim; set p := Module.finrank ℝ E
  obtain ⟨σ, Φ, rLim, cLim, mSeq, qSeq, mLim', qLim', c₀, hd2, hdp, hrLim_pos, hc₀_ge,
    hmLim'_eq, hqLim'_eq, hmLim'_pos, hmSeq_pos, hmSeq_tend, hqSeq_tend, hcc_seq, hcc_lim',
    haff', hseq_horiz, hlim_horiz, hlast_pos⟩ :=
    exists_normalized_centralConfig_seq hN hm_pos hmLim_pos hm hlam hq hcc hcolLim hdim_lt
  have hN2 := Nat.le_of_add_left_le hd2; have hcol' := hcc_lim'.isCollisionFree
  let wLim : ccIdx N p → ℝ := Sum.elim (fun jc ↦ qLim' jc.1 jc.2)
    (Sum.elim mLim' fun ij ↦ if ij.1 = ij.2 then 0 else ‖qLim' ij.1 - qLim' ij.2‖⁻¹ ^ 3)
  let δm := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ mLim'
  let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun ij ↦ ij.1 ≠ ij.2
  have hpairs_ne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs, Fin.ext_iff]⟩
  let δS := pairs.inf' hpairs_ne fun ij ↦ ‖qLim' ij.1 - qLim' ij.2‖⁻¹ ^ 3
  have hδm : 0 < δm := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hmLim'_pos i
  have hδS : 0 < δS := (Finset.lt_inf'_iff _).mpr fun ij hij ↦
    pow_pos (inv_pos.mpr (norm_pos_iff.mpr (hcol'.sub_ne_zero (Finset.mem_filter.mp hij).2))) 3
  let δ₀ : ℝ := min δm δS / 2; have hδ₀ : 0 < δ₀ := by positivity
  obtain ⟨hSolClosed_closed, hSol_sa, hS_min_sa⟩ :=
    ccSol_isClosed_and_isSemialgebraic d hN2 c₀ wLim δ₀
  let wSeq : ℕ → ccIdx N p → ℝ := fun κ ↦ Sum.elim (fun jc ↦ qSeq κ jc.1 jc.2)
    (Sum.elim (mSeq κ) fun ij ↦ if ij.1 = ij.2 then 0 else ‖qSeq κ ij.1 - qSeq κ ij.2‖⁻¹ ^ 3)
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  let τSeq := fun κ ↦ qSeq κ lastIdx c₀
  have hτ_pos : ∀ κ, 0 < τSeq κ := fun κ ↦ hlast_pos κ hN2
  have hτ_tend : Tendsto τSeq atTop (nhds 0) := by
    rw [← hlim_horiz lastIdx c₀ hc₀_ge]
    exact (EuclideanSpace.proj c₀).continuous.continuousAt.tendsto.comp
      ((continuous_apply lastIdx).continuousAt.tendsto.comp hqSeq_tend)
  have hwSeq_tend : Tendsto wSeq atTop (nhds wLim) := tendsto_pi_nhds.mpr fun α ↦ by
    rcases α with ⟨j, c⟩ | i | ⟨i, j⟩
    · exact (EuclideanSpace.proj c).continuous.continuousAt.tendsto.comp
        ((continuous_apply j).continuousAt.tendsto.comp hqSeq_tend)
    · exact (continuous_apply i).continuousAt.tendsto.comp hmSeq_tend
    · by_cases hij : i = j
      exacts [by simp [wSeq, wLim, hij], by
        simp only [wSeq, wLim, Sum.elim_inr, hij, ↓reduceIte]
        exact (((((continuous_apply i).continuousAt.tendsto.comp hqSeq_tend).sub
          ((continuous_apply j).continuousAt.tendsto.comp hqSeq_tend)).norm.inv₀
            (norm_ne_zero_iff.mpr (hcol'.sub_ne_zero hij))).pow 3)]
  have hev_sol_seq := sol_seq_eventually_mem hN2 c₀ hδ₀ (fun _ ↦ rfl) hwSeq_tend hmSeq_pos hcc_seq
    hseq_horiz (fun κ ↦ hlast_pos κ hN2)
  have hev_min := eventually_min_semialgebraic hN2 c₀ hδ₀ hSolClosed_closed hSol_sa hτ_pos hτ_tend
    hev_sol_seq
  obtain ⟨wFn, hwFn_pui, hwFn_ev⟩ := exists_puiseux_pi_of_semialgebraic hS_min_sa hev_min
  obtain ⟨k, hk_pos, m₀, h₀, hh₀, hev₀⟩ := Real.exists_common_ramification wFn hwFn_pui
  let εSeq : ℕ → ℝ := fun κ ↦ (τSeq κ) ^ ((k : ℝ)⁻¹)
  have hεSeq_pow : ∀ κ, εSeq κ ^ k = τSeq κ := fun κ ↦ by
    dsimp [εSeq]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hτ_pos κ).le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk_pos.ne'), Real.rpow_one]
  have hεSeq_tend : Tendsto εSeq atTop (𝓝[>] 0) := by
    have hk_inv : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hk_pos)
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun κ ↦ Real.rpow_pos_of_pos (hτ_pos κ) _)
    simpa [εSeq, Real.zero_rpow hk_inv.ne', Function.comp_def] using
      ((continuousAt_id : ContinuousAt (fun x : ℝ ↦ x) 0).rpow_const
        (Or.inr hk_inv.le)).tendsto.comp hτ_tend
  have hτSeq_gt : Tendsto τSeq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_tend (Eventually.of_forall hτ_pos)
  have hwFn_seq : ∀ α : ccIdx N p, Tendsto (fun κ ↦ wFn α (εSeq κ ^ k)) atTop (𝓝 (wLim α)) :=
    fun α ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsum_tend : Tendsto (fun κ ↦ ∑ β : ccIdx N p, (wSeq κ β - wLim β) ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun β _ ↦
          (((continuous_apply β).continuousAt.tendsto.comp hwSeq_tend).sub
            (tendsto_const_nhds (x := wLim β))).pow 2
      have hsq_tend : Tendsto (fun κ ↦ (wFn α (εSeq κ ^ k) - wLim α) ^ 2) atTop (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
          ((hev_sol_seq.and (hτSeq_gt.eventually hwFn_ev)).mono fun κ ⟨hκ_sol, _, hκ_min⟩ ↦ by
            rw [hεSeq_pow κ]
            exact (Finset.single_le_sum (f := fun β ↦ (wFn β (τSeq κ) - wLim β) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)).trans (hκ_min (wSeq κ) hκ_sol)) hsum_tend
      simpa [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  choose uReal huReal_an huReal_0 huReal_ev using fun α ↦
    exists_analyticAt_of_isPuiseuxWith_seq ⟨hk_pos, m₀ α, h₀ α, hh₀ α, hev₀ α⟩
      hεSeq_tend (hwFn_seq α)
  obtain ⟨R₀, hR₀_pos, U, hU_an, hU_real⟩ := exists_complexification_pi huReal_an
  have hS_ev : ∀ ij : Fin N × Fin N, ∀ᶠ t in 𝓝 (0 : ℝ),
      ij.1 ≠ ij.2 → 0 < uReal (.inr (.inr ij)) t := fun ij ↦ by
    by_cases hij : ij.1 = ij.2
    exacts [Eventually.of_forall fun _ h ↦ absurd hij h,
      ((huReal_an (.inr (.inr ij))).continuousAt.eventually (Ioi_mem_nhds (by
        simpa [huReal_0, wLim, hij] using
          pow_pos (inv_pos.mpr (norm_pos_iff.mpr (hcol'.sub_ne_zero hij))) 3))).mono fun _ h _ ↦ h]
  obtain ⟨δg, hδg, hmem_good⟩ := Metric.eventually_nhds_iff.mp
    ((Filter.eventually_all.mpr fun i ↦ (huReal_an (.inr (.inl i))).continuousAt.eventually
      (Ioi_mem_nhds (by simpa [huReal_0, wLim] using hmLim'_pos i))).and
      (Filter.eventually_all.mpr hS_ev))
  let R := min R₀ δg; have hR_pos := lt_min hR₀_pos hδg; have hR_le₀ : R ≤ R₀ := min_le_left _ _
  have hU_anR : ∀ α, AnalyticOnNhd ℂ (U α) (Metric.ball 0 R) := fun α ↦
    (hU_an α).mono (Metric.ball_subset_ball hR_le₀)
  have hev_Sol_R₀ : ∀ᶠ t : ℝ in 𝓝[>] 0,
      Sum.elim (fun _ ↦ t ^ k) (fun α ↦ uReal α t) ∈ ccSol d hN2 c₀ wLim δ₀ ∧ |t| < R₀ :=
    ((tendsto_pow_nhdsGT_pos hk_pos).eventually hwFn_ev |>.and
      (Filter.eventually_all.mpr huReal_ev)).and (eventually_nhdsGT_pos_iff.mpr
        ⟨R₀, hR₀_pos, fun t ht0 htR ↦ by simpa [abs_of_pos ht0] using htR⟩) |>.mono
      fun t ⟨⟨ht_ev, ht_eq⟩, htR⟩ ↦ ⟨by convert ht_ev.1 using 2; ext α; exact (ht_eq α).symm, htR⟩
  obtain ⟨hC_horiz, hC_last, hC_sum_ball, hC_S_ball⟩ :=
    complexify_centralConfig_equations hN2 c₀ hR_pos hU_anR hU_real hev_Sol_R₀
  let mC : Fin N → ℂ → ℂ := fun i ↦ U (.inr (.inl i))
  let qC : Fin N → Fin p → ℂ → ℂ := fun j c ↦ U (.inl (j, c))
  let SC : Fin N → Fin N → ℂ → ℂ := fun i j ↦ U (.inr (.inr (i, j)))
  let mR : ℝ → Fin N → ℝ := fun t i ↦ uReal (.inr (.inl i)) t
  let qR : ℝ → Fin N → EuclideanSpace ℝ (Fin p) :=
    fun t j ↦ WithLp.toLp 2 fun c ↦ uReal (.inl (j, c)) t
  have hU0 : ∀ α, U α 0 = wLim α := fun α ↦ by
    rw [← Complex.ofReal_zero, hU_real α 0 (by simpa), huReal_0]
  refine ⟨σ, Φ, rLim, cLim, mLim', qLim', c₀, k, R, mC, qC, SC, mR, qR, hd2, hdp, hrLim_pos,
    hc₀_ge, hk_pos, hR_pos, hmLim'_eq, hqLim'_eq, hmLim'_pos, hcc_lim', haff', hlim_horiz,
    fun i ↦ hU_anR (.inr (.inl i)), fun j c ↦ hU_anR (.inl (j, c)),
    fun i j ↦ hU_anR (.inr (.inr (i, j))), fun i ↦ hU0 (.inr (.inl i)),
    fun j c ↦ hU0 (.inl (j, c)), fun i j ↦ by simpa [wLim] using hU0 (.inr (.inr (i, j))),
    hC_horiz, fun ε hε _ ↦ hC_last ε hε, hC_sum_ball, hC_S_ball,
    funext fun i ↦ huReal_0 (.inr (.inl i)), funext fun j ↦ PiLp.ext fun c ↦ huReal_0 (.inl (j, c)),
    fun t ht ↦ real_centralConfig_on_interval hN rfl hU_real hmem_good hC_sum_ball hC_S_ball ht⟩

/-! ### 2. Constructive Vertical Degeneracy from Taylor Parametrization -/

private lemma taylor_leftKer_complex {N p : ℕ} {mLim' : Fin N → ℝ}
    {qLim' : Fin N → EuclideanSpace ℝ (Fin p)} (hM'_ne : totalMass mLim' ≠ 0) {R : ℝ}
    (hR_pos : 0 < R) {mC : Fin N → ℂ → ℂ} {qC : Fin N → ℂ → ℂ} {SC : Fin N → Fin N → ℂ → ℂ}
    (hmC_an : ∀ i, AnalyticOnNhd ℂ (mC i) (Metric.ball 0 R))
    (hqC_an : ∀ j, AnalyticOnNhd ℂ (qC j) (Metric.ball 0 R))
    (hSC_an : ∀ i j, AnalyticOnNhd ℂ (SC i j) (Metric.ball 0 R))
    (hmC_0 : ∀ i, mC i 0 = mLim' i)
    (hSC_0 : ∀ i j, SC i j 0 = if i = j then 0 else ‖qLim' i - qLim' j‖⁻¹ ^ 3)
    {ord : ℕ} (h_lower_zero : ∀ i < ord, ∀ j : Fin N, iteratedDeriv i (qC j) 0 = 0)
    (hC_sum : ∀ ε ∈ Metric.ball (0 : ℂ) R, ∀ l : Fin N,
      ∑ j ∈ Finset.univ.erase l, mC j ε * (SC l j ε - 1) * (qC l ε - qC j ε) = 0) (l : Fin N) :
    ∑ j : Fin N, iteratedDeriv ord (qC j) 0 *
      (shiftedWintnerConley mLim' qLim' (totalMass mLim') j l : ℂ) = 0 := by
  let mem0 : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hR_pos
  have hnhds := Metric.ball_mem_nhds (0 : ℂ) hR_pos
  let A : Fin N → ℂ → ℂ := fun j ε ↦ if j = l then
    ∑ s ∈ Finset.univ.erase l, mC s ε * (SC l s ε - 1) else -(mC j ε * (SC l j ε - 1))
  have hA_an : ∀ j : Fin N, AnalyticAt ℂ (A j) 0 := fun j ↦ by
    by_cases hjl : j = l <;> simp only [A, hjl, ↓reduceIte]
    exacts [Finset.analyticAt_fun_sum _ fun s _ ↦
      (hmC_an s 0 mem0).mul ((hSC_an l s 0 mem0).sub analyticAt_const),
      ((hmC_an j 0 mem0).mul ((hSC_an l j 0 mem0).sub analyticAt_const)).neg]
  have hdiff : iteratedDeriv ord (fun ε ↦ ∑ j : Fin N, qC j ε * A j ε) 0 = 0 := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq ord (Filter.eventually_of_mem hnhds fun ε hε ↦
      show ∑ j : Fin N, qC j ε * A j ε = 0 from by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
        simp only [A, ↓reduceIte, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        convert hC_sum ε hε l using 1; exact Finset.sum_congr rfl fun j hj ↦ by
          simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]; ring)]; simp
  rw [iteratedDeriv_fun_sum fun j _ ↦
    (((hqC_an j 0 mem0).fun_mul (hA_an j)).contDiffAt.of_le le_top)] at hdiff
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hdiff
  rw [iteratedDeriv_fun_mul ((hqC_an j 0 mem0).contDiffAt.of_le le_top)
    ((hA_an j).contDiffAt.of_le le_top), Finset.sum_eq_single ord]
  · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero]
    congr 1; by_cases hjl : j = l
    · subst hjl; simp only [A, ↓reduceIte, hmC_0, hSC_0]
      rw [shiftedWintnerConley_apply_self_eq_sum hM'_ne qLim' (totalMass mLim') j,
        div_self hM'_ne]; push_cast
      exact Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_erase.mp hs).1.symm, one_div]
    · simp only [A, hjl, ↓reduceIte, hmC_0, hSC_0, Ne.symm hjl]
      rw [shiftedWintnerConley_apply_ne mLim' qLim' (totalMass mLim') hjl, div_self hM'_ne,
        norm_sub_rev]; push_cast; simp [one_div]
  · exact fun i hi hi_ne ↦ by simp [h_lower_zero i
      (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hi_ne) j]
  · exact fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self ord)) hm

private lemma transport_leftKer_unnormalized {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : Fin N ≃ Fin N)
    (Φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) {rLim : ℝ} (hrLim_pos : 0 < rLim)
    (cLim : E) {mLim mLim' : Fin N → ℝ} {qLim : Fin N → E}
    {qLim' : Fin N → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {lamLim : ℝ}
    (hmLim'_eq : mLim' = mLim ∘ σ) (hqLim'_eq : ∀ j, qLim' j = Φ (rLim • (qLim (σ j) - cLim)))
    (hlamLim_eq : lamLim = rLim ^ 3 * totalMass mLim') (hMLim_ne : totalMass mLim ≠ 0)
    (hM'_ne : totalMass mLim' ≠ 0) (hcolLim : IsCollisionFree qLim) {ζ' : Fin N → ℝ}
    (hζ'_ker : ζ' ᵥ* shiftedWintnerConley mLim' qLim' (totalMass mLim') = 0) :
    (ζ' ∘ σ.symm) ᵥ* shiftedWintnerConley mLim qLim lamLim = 0 := by
  ext k; have hM_eq : totalMass mLim = totalMass mLim' := by rw [hmLim'_eq, totalMass_comp_equiv]
  have hl := congr_fun hζ'_ker (σ.symm k)
  rw [Pi.zero_apply, vecMul_shiftedWintnerConley_apply hM'_ne] at hl
  rw [vecMul_shiftedWintnerConley_apply hMLim_ne, show ∑ i ∈ Finset.univ.erase k,
      mLim i * (1 / ‖qLim k - qLim i‖ ^ 3 - lamLim / totalMass mLim) *
        ((ζ' ∘ σ.symm) k - (ζ' ∘ σ.symm) i) =
      rLim ^ 3 * ∑ s ∈ Finset.univ.erase (σ.symm k), mLim' s *
        (1 / ‖qLim' (σ.symm k) - qLim' s‖ ^ 3 - totalMass mLim' / totalMass mLim') *
        (ζ' (σ.symm k) - ζ' s) from by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun i _ ↦ σ.symm i)
      (fun i hi ↦ Finset.mem_erase.mpr
        ⟨σ.symm.injective.ne (Finset.mem_erase.mp hi).1, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ σ.symm.injective h) (fun s hs ↦ ⟨σ s, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hs).1 (by rw [← h, σ.symm_apply_apply]), Finset.mem_univ _⟩,
        σ.symm_apply_apply s⟩) fun i hi ↦ by
      have hne := norm_ne_zero_iff.mpr (hcolLim.sub_ne_zero (Finset.mem_erase.mp hi).1.symm)
      rw [show ‖qLim' (σ.symm k) - qLim' (σ.symm i)‖ = rLim * ‖qLim k - qLim i‖ by
          simp only [hqLim'_eq, σ.apply_symm_apply, ← map_sub, Φ.norm_map, ← smul_sub,
            norm_smul, Real.norm_of_nonneg hrLim_pos.le, sub_sub_sub_cancel_right],
        show mLim' (σ.symm i) = mLim i by simp [hmLim'_eq], mul_pow, hlamLim_eq,
        hM_eq, mul_div_assoc, div_self hM'_ne, mul_one]
      dsimp only [Function.comp_apply]; field_simp [hrLim_pos.ne', hne], hl, mul_zero]; rfl

private lemma not_affine_of_prefix_zero {N d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hd1 : d + 1 ≤ N) (σ : Fin N ≃ Fin N)
    (Φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) {rLim : ℝ} (hrLim_pos : 0 < rLim)
    (cLim : E) {qLim : Fin N → E} {qLim' : Fin N → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hqLim'_eq : ∀ j, qLim' j = Φ (rLim • (qLim (σ j) - cLim)))
    (haff_span : affineSpan ℝ (Set.range (fun i : Fin (d + 1) ↦ qLim' (Fin.castLE hd1 i))) =
      affineSpan ℝ (Set.range qLim'))
    {ζ' : Fin N → ℝ} {j₁ : Fin N} (hζ'_nz : ζ' j₁ ≠ 0)
    (hζ'_prefix : ∀ i : Fin N, i.1 < d + 1 → ζ' i = 0) :
    ¬ ∃ (c : ℝ) (φ : E →ₗ[ℝ] ℝ), ζ' ∘ σ.symm = fun i ↦ c + φ (qLim i) := by
  rintro ⟨c, φ, hφ⟩
  let φ' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →ₗ[ℝ] ℝ :=
    φ.comp ((rLim⁻¹ • LinearMap.id).comp Φ.symm.toLinearMap)
  have hζ'_aff : ∀ j : Fin N, ζ' j = (c + φ cLim) + φ' (qLim' j) := fun j ↦ by
    have hj := congr_fun hφ (σ j); dsimp only [Function.comp_apply] at hj
    rw [σ.symm_apply_apply] at hj; rw [hj, show qLim (σ j) = cLim + rLim⁻¹ • Φ.symm (qLim' j) by
      simp [hqLim'_eq j, inv_smul_smul₀ hrLim_pos.ne'], map_add, map_smul]
    simp [φ', LinearMap.comp_apply, LinearMap.smul_apply]; ring
  have hker : vectorSpan ℝ (Set.range qLim') ≤ LinearMap.ker φ' := by
    have hdir := congr_arg AffineSubspace.direction haff_span
    simp only [direction_affineSpan] at hdir; rw [← hdir, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    dsimp only; rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero]
    have ha := hζ'_prefix (Fin.castLE hd1 a) a.2; have hb := hζ'_prefix (Fin.castLE hd1 b) b.2
    rw [hζ'_aff] at ha hb; linarith
  let z0 : Fin N := ⟨0, by omega⟩; have hj₁_mem := LinearMap.mem_ker.mp
    (hker (vsub_mem_vectorSpan ℝ (Set.mem_range_self j₁) (Set.mem_range_self z0)))
  rw [vsub_eq_sub, map_sub, sub_eq_zero] at hj₁_mem
  have h0_val := hζ'_prefix z0 (by dsimp [z0]; omega); rw [hζ'_aff z0] at h0_val
  have hj₁_val := hζ'_aff j₁; exact hζ'_nz (by linarith)

private lemma vertical_hessian_eq_zero_of_leftKer {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {mLim : Fin N → ℝ} (hMLim_ne : totalMass mLim ≠ 0) (qLim : Fin N → E)
    (lamLim : ℝ) {ζ : Fin N → ℝ} (hζ_ker : ζ ᵥ* shiftedWintnerConley mLim qLim lamLim = 0)
    {w : E} {u : Fin N → E} (hu_eq : u = fun j ↦ ζ j • w)
    (hu_vert : ∀ k i j, ⟪qLim i - qLim j, u k⟫_ℝ = 0) (v : Fin N → E) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      mLim p.1 * mLim p.2 * (-(1 / ‖qLim p.1 - qLim p.2‖ ^ 3 - lamLim / totalMass mLim) *
        ⟪u p.1 - u p.2, v p.1 - v p.2⟫_ℝ + 3 / ‖qLim p.1 - qLim p.2‖ ^ 5 *
          ⟪qLim p.1 - qLim p.2, u p.1 - u p.2⟫_ℝ *
            ⟪qLim p.1 - qLim p.2, v p.1 - v p.2⟫_ℝ) = 0 := by
  let η : Fin N → ℝ := fun k ↦ ⟪w, v k⟫_ℝ; let F : Fin N → Fin N → ℝ := fun i j ↦ mLim i * mLim j *
    (1 / ‖qLim i - qLim j‖ ^ 3 - lamLim / totalMass mLim) * (ζ i - ζ j) * (η i - η j)
  rw [show ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), mLim p.1 * mLim p.2 *
      (-(1 / ‖qLim p.1 - qLim p.2‖ ^ 3 - lamLim / totalMass mLim) *
        ⟪u p.1 - u p.2, v p.1 - v p.2⟫_ℝ + 3 / ‖qLim p.1 - qLim p.2‖ ^ 5 *
          ⟪qLim p.1 - qLim p.2, u p.1 - u p.2⟫_ℝ * ⟪qLim p.1 - qLim p.2, v p.1 - v p.2⟫_ℝ) =
      -(∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), F p.1 p.2) from by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show ⟪qLim p.1 - qLim p.2, u p.1 - u p.2⟫_ℝ = 0 by
        rw [inner_sub_right, hu_vert p.1 p.1 p.2, hu_vert p.2 p.1 p.2, sub_zero],
      show ⟪u p.1 - u p.2, v p.1 - v p.2⟫_ℝ = (ζ p.1 - ζ p.2) * (η p.1 - η p.2) by
        rw [show u p.1 - u p.2 = (ζ p.1 - ζ p.2) • w from by rw [hu_eq, ← sub_smul],
          real_inner_smul_left, inner_sub_right]]; dsimp only [F]; ring, neg_eq_zero]
  have hdouble : 2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), F p.1 p.2 =
      ∑ i : Fin N, ∑ j : Fin N, F i j := by
    rw [two_mul, Finset.sum_filter]; conv_rhs => rw [← Fintype.sum_prod_type', show
      (∑ p : Fin N × Fin N, F p.1 p.2) = (∑ p : Fin N × Fin N, if p.1 < p.2 then F p.1 p.2 else 0) +
      (∑ p : Fin N × Fin N, if p.2 < p.1 then F p.1 p.2 else 0) from by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rcases lt_trichotomy p.1 p.2 with h | h | h <;> simp [h, h.not_gt, F]]
    congr 1; exact (Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N))
      (fun p : Fin N × Fin N ↦ if p.1 < p.2 then F p.1 p.2 else 0)).symm.trans
      (Finset.sum_congr rfl fun p _ ↦ by
        dsimp; by_cases h : p.2 < p.1 <;> simp only [h, ↓reduceIte, F]
        rw [norm_sub_rev (qLim p.2)]; ring)
  have hdot := dotProduct_vecMul_shiftedWintnerConley_mul hMLim_ne qLim lamLim ζ η
  have hsum0 : ∑ j : Fin N, mLim j * (ζ ᵥ* shiftedWintnerConley mLim qLim lamLim) j * η j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [congr_fun hζ_ker j]; simp
  calc ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), F p.1 p.2
      = 2⁻¹ * (2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), F p.1 p.2) := by
        ring
    _ = 2⁻¹ * ∑ i : Fin N, ∑ j : Fin N, F i j := by rw [hdouble]
    _ = ∑ j : Fin N, mLim j * (ζ ᵥ* shiftedWintnerConley mLim qLim lamLim) j * η j := hdot.symm
    _ = 0 := hsum0

/-- **Constructive vertical degeneracy from Taylor parametrization**: given a sequence of central
configurations `(m κ, q κ, lam κ)` of dimension strictly greater than `configDim qLim` converging
to a collision-free central configuration `(mLim, qLim, lamLim)` with positive masses, extracting
the smallest Taylor order `ord ≥ 1` where the complex parametrization has a nonzero vertical
component yields an explicit nonzero `ζ : Fin N → ℝ` in the left kernel of
`shiftedWintnerConley mLim qLim lamLim` not affine in `qLim`, and an explicit nontrivial vertical
`u : Fin N → E` annihilating the amended Hessian. -/
theorem exists_nontrivial_vertical_degeneracy_constructive {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hN : 1 ≤ N)
    {m : ℕ → Fin N → ℝ} {lam : ℕ → ℝ} {q : ℕ → Fin N → E} {mLim : Fin N → ℝ} {lamLim : ℝ}
    {qLim : Fin N → E} (hm_pos : ∀ κ i, 0 < m κ i) (hmLim_pos : ∀ i, 0 < mLim i)
    (hm : Tendsto m atTop (nhds mLim)) (hlam : Tendsto lam atTop (nhds lamLim))
    (hq : Tendsto q atTop (nhds qLim)) (hcc : ∀ κ, IsCentralConfigWith (m κ) (q κ) (lam κ))
    (hcolLim : IsCollisionFree qLim) (hdim_lt : ∀ κ, configDim qLim < configDim (q κ)) :
    IsCentralConfigWith mLim qLim lamLim ∧ ∃ (ζ : Fin N → ℝ) (u : Fin N → E),
      ζ ≠ 0 ∧ u ≠ 0 ∧ ζ ᵥ* shiftedWintnerConley mLim qLim lamLim = 0 ∧
      (¬ ∃ (c : ℝ) (φ : E →ₗ[ℝ] ℝ), ζ = fun i ↦ c + φ (qLim i)) ∧
      (∀ k i j, ⟪qLim i - qLim j, u k⟫_ℝ = 0) ∧
      (¬ ∃ (c : E) (L : E →ₗ[ℝ] E), u = fun i ↦ c + L (qLim i)) ∧
      ∀ v : Fin N → E, ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        mLim p.1 * mLim p.2 * (-(1 / ‖qLim p.1 - qLim p.2‖ ^ 3 - lamLim / totalMass mLim) *
          ⟪u p.1 - u p.2, v p.1 - v p.2⟫_ℝ + 3 / ‖qLim p.1 - qLim p.2‖ ^ 5 *
            ⟪qLim p.1 - qLim p.2, u p.1 - u p.2⟫_ℝ *
              ⟪qLim p.1 - qLim p.2, v p.1 - v p.2⟫_ℝ) = 0 := by classical
  set d := configDim qLim; set p := Module.finrank ℝ E
  obtain ⟨σ, Φ, rLim, cLim, mLim', qLim', c₀, k, R, mC, qC, SC, _, _, hd2, hdp, hrLim_pos, hc₀_ge,
    hk_pos, hR_pos, hmLim'_eq, hqLim'_eq, hmLim'_pos, hcc_lim', haff', hlim_horiz, hmC_an, hqC_an,
    hSC_an, hmC_0, hqC_0, hSC_0, hqC_horiz, hqC_last, hC_sum, _⟩ :=
    exists_taylor_centralConfig_parametrization hN hm_pos hmLim_pos hm hlam hq hcc hcolLim hdim_lt
  have hMLim_pos := totalMass_pos hN hmLim_pos; have hM'_ne := (totalMass_pos hN hmLim'_pos).ne'
  have hN2 := Nat.le_of_add_left_le hd2; have hnhds := Metric.ball_mem_nhds (0 : ℂ) hR_pos
  have hcc_lim : IsCentralConfigWith mLim qLim lamLim := isCentralConfigWith_of_tendsto hm hq hlam
    (fun κ ↦ (totalMass_pos hN (hm_pos κ)).ne') hMLim_pos.ne' hcolLim hcc
  have hlamLim_eq : lamLim = rLim ^ 3 * totalMass mLim' := hcc_lim.unique_lam hN2 <| by
    have hq_eq : qLim' = Φ.toLinearIsometry ∘ (rLim • fun j ↦ qLim (σ j) + (-cLim)) :=
      funext fun j ↦ by simp [hqLim'_eq j, sub_eq_add_neg]
    exact (isCentralConfigWith_comp_equiv_iff σ).mp (hmLim'_eq ▸
      (isCentralConfigWith_add_const_iff hM'_ne (-cLim)).mp ((isCentralConfigWith_smul_iff
        hrLim_pos).mp ((isCentralConfigWith_comp_linearIsometry_iff Φ.toLinearIsometry).mp
          (hq_eq ▸ hcc_lim'))))
  have hex_ord : ∃ n : ℕ, 1 ≤ n ∧ ∃ (j : Fin N) (c : Fin p),
      d ≤ c.1 ∧ iteratedDeriv n (qC j c) 0 ≠ 0 := ⟨k, hk_pos, ⟨N - 1, by omega⟩, c₀, hc₀_ge, by
    rw [Filter.EventuallyEq.iteratedDeriv_eq k
      (Filter.eventually_of_mem hnhds fun ε hε ↦ hqC_last ε hε hN2),
      iteratedDeriv_fun_pow_zero]; simp [Nat.factorial_ne_zero k]⟩
  let ord := Nat.find hex_ord; obtain ⟨j₁, c₁, hc₁_ge, hj₁_nz⟩ := (Nat.find_spec hex_ord).2
  have h_lower_zero : ∀ i < ord, ∀ j : Fin N, iteratedDeriv i (qC j c₁) 0 = 0 := fun i hi j ↦
    (Nat.eq_zero_or_pos i).elim (fun h0 ↦ by
      simpa [h0, iteratedDeriv_zero, hqC_0 j c₁] using hlim_horiz j c₁ hc₁_ge)
      fun hi_pos ↦ by_contra fun hnz ↦ Nat.find_min hex_ord hi ⟨hi_pos, j, c₁, hc₁_ge, hnz⟩
  let zC : Fin N → ℂ := fun j ↦ iteratedDeriv ord (qC j c₁) 0
  have hzC_ker : ∀ l : Fin N, ∑ j : Fin N,
      zC j * (shiftedWintnerConley mLim' qLim' (totalMass mLim') j l : ℂ) = 0 :=
    taylor_leftKer_complex hM'_ne hR_pos hmC_an (fun j ↦ hqC_an j c₁) hSC_an hmC_0 hSC_0
      h_lower_zero fun ε hε l ↦ hC_sum ε hε l c₁
  let ζ' : Fin N → ℝ := if (zC j₁).re ≠ 0 then fun j ↦ (zC j).re else fun j ↦ (zC j).im
  have hζ'_nz : ζ' j₁ ≠ 0 := by
    dsimp only [ζ']; split_ifs with h; exacts [h, fun him ↦ hj₁_nz (Complex.ext (not_not.mp h) him)]
  have hζ'_ker : ζ' ᵥ* shiftedWintnerConley mLim' qLim' (totalMass mLim') = 0 := by
    ext l; simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Pi.zero_apply]
    dsimp only [ζ']; split_ifs <;> [simpa using congr_arg Complex.re (hzC_ker l);
      simpa using congr_arg Complex.im (hzC_ker l)]
  have hζ'_prefix : ∀ i : Fin N, i.1 < d + 1 → ζ' i = 0 := fun i hi ↦ by
    dsimp only [ζ']; split_ifs <;> simp [show zC i = 0 from by dsimp only [zC]; rw [
      Filter.EventuallyEq.iteratedDeriv_eq ord
        (Filter.eventually_of_mem hnhds fun ε hε ↦ hqC_horiz ε hε i c₁ hi hc₁_ge)]; simp]
  let ζ : Fin N → ℝ := ζ' ∘ σ.symm
  have hζ_nz : ζ ≠ 0 := fun h0 ↦ hζ'_nz (by simpa [ζ] using congr_fun h0 (σ j₁))
  have hζ_ker : ζ ᵥ* shiftedWintnerConley mLim qLim lamLim = 0 :=
    transport_leftKer_unnormalized σ Φ hrLim_pos cLim hmLim'_eq hqLim'_eq hlamLim_eq
      hMLim_pos.ne' hM'_ne hcolLim hζ'_ker
  have hζ_not_aff : ¬ ∃ (c : ℝ) (φ : E →ₗ[ℝ] ℝ), ζ = fun i ↦ c + φ (qLim i) :=
    not_affine_of_prefix_zero (by omega) σ Φ hrLim_pos cLim hqLim'_eq (haff' (by omega)).2
      hζ'_nz hζ'_prefix
  have horth_ne : (vectorSpan ℝ (Set.range qLim))ᗮ ≠ ⊥ := fun hbot ↦ hdp.ne <| by
    have hfin := congr_arg (fun S : Submodule ℝ E ↦ Module.finrank ℝ S) (show
      vectorSpan ℝ (Set.range qLim) = ⊤ by rw [← (vectorSpan ℝ (Set.range qLim)
        ).orthogonal_orthogonal, hbot, Submodule.bot_orthogonal_eq_top])
    rwa [finrank_top, ← configDim_def] at hfin
  obtain ⟨w, hw_mem, hw_nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  let u : Fin N → E := fun j ↦ ζ j • w
  have hu_nz : u ≠ 0 := fun h0 ↦ let ⟨j₀, hj₀⟩ := Function.ne_iff.mp hζ_nz
    hw_nz ((smul_eq_zero.mp (congr_fun h0 j₀)).resolve_left hj₀)
  have hu_vert : ∀ k i j, ⟪qLim i - qLim j, u k⟫_ℝ = 0 := fun k i j ↦ by
    have hv := vsub_mem_vectorSpan ℝ (Set.mem_range_self (f := qLim) i) (Set.mem_range_self j)
    rw [show u k = ζ k • w from rfl, real_inner_smul_right,
      (Submodule.mem_orthogonal _ _).mp hw_mem _ (by simpa [vsub_eq_sub] using hv), mul_zero]
  have hu_not_aff : ¬ ∃ (c : E) (L : E →ₗ[ℝ] E), u = fun i ↦ c + L (qLim i) := by
    rintro ⟨c, L, hL⟩; have hwn2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_nz)
    refine hζ_not_aff ⟨(‖w‖ ^ 2)⁻¹ * ⟪w, c⟫_ℝ,
      ((‖w‖ ^ 2)⁻¹ • (innerSL ℝ w).toLinearMap).comp L, funext fun i ↦ ?_⟩
    have hi := congr_arg (⟪w, ·⟫_ℝ) (congr_fun hL i)
    rw [show u i = ζ i • w from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq,
      inner_add_right] at hi; simp only [LinearMap.comp_apply, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul]; field_simp [hwn2]; linarith
  exact ⟨hcc_lim, ζ, u, hζ_nz, hu_nz, hζ_ker, hζ_not_aff, hu_vert, hu_not_aff,
    vertical_hessian_eq_zero_of_leftKer hMLim_pos.ne' qLim lamLim hζ_ker rfl hu_vert⟩

end Dynamics

end Papers.«arxiv_2308_12901»
