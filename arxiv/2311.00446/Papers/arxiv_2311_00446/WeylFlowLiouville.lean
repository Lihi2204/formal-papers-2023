module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Wilkinson, "Weyl Group Representation
   of Billiard Trajectories for One-dimensional Hard Sphere Dynamics", arXiv:2311.00446 (v1),
   https://arxiv.org/abs/2311.00446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2311_00446.HardSphereRepresentation

/-!
# Weyl Billiard Flow and Liouville Invariance on $T\mathcal{Q}$ (`arXiv:2311.00446v1`, Section 4)

Formalizes the first half of Section 4 (`\label{louy}`, Eqs. (51)--(60)) of Mark
Wilkinson's preprint
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
(`arXiv:2311.00446v1`).

## Main declarations

* `weylFlow`, `weylFlow_eq_blockMatrix`: the Weyl billiard flow $\{T^t\}_{t \in \mathbb{R}}$ on
  $T\mathcal{Q}$ (Eq. (51)) and its block-diagonal matrix decomposition.
* `weylFlow_isBilliardFlow`, `billiardFlow_ae_eq_weylFlow`: $\{T^t\}_{t \in \mathbb{R}}$ is a
  momentum- and energy-conserving local billiard flow on $T\mathcal{Q}$ and agrees $\Lambda$-a.e.
  with any other such flow $\{S^t\}_{t \in \mathbb{R}}$.
* `map_weylFlow_liouvilleMeasure`, `lintegral_weylFlow_liouvilleMeasure`,
  `integral_weylFlow_liouvilleMeasure`: Theorem 4.1 ($T^t \# \Lambda = \Lambda$, Eq. (53))
  and the $C^0 \cap L^1$ duality identity (Eqs. (54)--(60)).

## Source correspondence

* Section 4, Eq. (51): `weylFlow`, `weylFlow_eq_blockMatrix`.
* Section 4, Theorem 4.1 (Eqs. (53)--(60)): `map_weylFlow_liouvilleMeasure`,
  `lintegral_weylFlow_liouvilleMeasure`, `integral_weylFlow_liouvilleMeasure`.

## Formalization Notes

* Avoids the translation-action typo in Eqs. (57)--(58) ($g(c + tV)$ vs $g c + t g V$), and
  includes contact locality (`IsLocalCollision`) and collision-time exceptional-set coherence;
  see `Papers/arxiv_2311_00446/Errata.lean` and `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2311_00446

open scoped Topology ENNReal
open MeasureTheory

public section

/-- The Weyl billiard flow $\{T^t\}_{t \in \mathbb{R}}$ on $T\mathcal{Q}$. -/
noncomputable def weylFlow (N : ℕ) (t : ℝ) (Z : ConfigSpace N × ConfigSpace N) :
    ConfigSpace N × ConfigSpace N :=
  ∑ g : weylGroupA N,
    Set.indicator ((weylAction N g).symm '' fundamentalChamber N)
      (fun _ => (weylAction N g (Z.1 + t • Z.2), weylAction N g Z.2))
      (Z.1 + t • Z.2)

/-- Block-diagonal matrix decomposition of `weylFlow`: $T^t(Z)$ applies the shear
$I_{2N} + t \sum_{i=1}^N e_i^{2N} \otimes e_{i+N}^{2N}$ followed by $\mathrm{diag}(g, g)$
on the Weyl chamber containing $X + tV$. -/
theorem weylFlow_eq_blockMatrix (N : ℕ) (t : ℝ) (Z : ConfigSpace N × ConfigSpace N) :
    weylFlow N t Z =
      ∑ g : weylGroupA N,
        Set.indicator ((weylAction N g).symm '' fundamentalChamber N)
          (fun _ =>
            let sheared : ConfigSpace N × ConfigSpace N := (Z.1 + t • Z.2, Z.2)
            (WithLp.toLp 2 (Matrix.mulVec (g.1 : Matrix (Fin N) (Fin N) ℝ) sheared.1.ofLp),
             WithLp.toLp 2 (Matrix.mulVec (g.1 : Matrix (Fin N) (Fin N) ℝ) sheared.2.ofLp)))
          (Z.1 + t • Z.2) := by
  simp [weylFlow, weylAction_apply]

private theorem measurableSet_chamberPreimage {N : ℕ} (g : weylGroupA N) :
    MeasurableSet ((weylAction N g).symm '' fundamentalChamber N) := by
  have heq : (weylAction N g).symm '' fundamentalChamber N =
      (weylAction N g) ⁻¹' fundamentalChamber N :=
    (weylAction N g).toEquiv.image_symm_eq_preimage _
  rw [heq, fundamentalChamber_eq_interior]
  exact isOpen_interior.measurableSet.preimage (weylAction N g).continuous.measurable

/-- `weylFlow N t` is Borel measurable for every $t \in \mathbb{R}$. -/
theorem measurable_weylFlow (N : ℕ) (t : ℝ) : Measurable (weylFlow N t) := by
  unfold weylFlow
  refine Finset.measurable_sum Finset.univ fun g _ => ?_
  have hmeas_pre : MeasurableSet {Z : ConfigSpace N × ConfigSpace N |
      Z.1 + t • Z.2 ∈ (weylAction N g).symm '' fundamentalChamber N} :=
    (measurableSet_chamberPreimage g).preimage
      (measurable_fst.add (measurable_snd.const_smul t))
  have hpiece :
      (fun Z : ConfigSpace N × ConfigSpace N =>
        Set.indicator ((weylAction N g).symm '' fundamentalChamber N)
          (fun _ => (weylAction N g (Z.1 + t • Z.2), weylAction N g Z.2))
          (Z.1 + t • Z.2)) =
        Set.indicator {Z : ConfigSpace N × ConfigSpace N |
          Z.1 + t • Z.2 ∈ (weylAction N g).symm '' fundamentalChamber N}
          (fun Z => (weylAction N g (Z.1 + t • Z.2), weylAction N g Z.2)) := by
    funext Z
    by_cases hZ : Z.1 + t • Z.2 ∈ (weylAction N g).symm '' fundamentalChamber N
    · have hZ' : Z ∈ {Z : ConfigSpace N × ConfigSpace N |
          Z.1 + t • Z.2 ∈ (weylAction N g).symm '' fundamentalChamber N} := hZ
      rw [Set.indicator_of_mem hZ, Set.indicator_of_mem hZ']
    · have hZ' : Z ∉ {Z : ConfigSpace N × ConfigSpace N |
          Z.1 + t • Z.2 ∈ (weylAction N g).symm '' fundamentalChamber N} := hZ
      rw [Set.indicator_of_notMem hZ, Set.indicator_of_notMem hZ']
  rw [hpiece]
  refine Measurable.indicator ?_ hmeas_pre
  exact ((weylAction N g).continuous.measurable.comp
      (measurable_fst.add (measurable_snd.const_smul t))).prodMk
    ((weylAction N g).continuous.measurable.comp measurable_snd)

private theorem weylFlow_eq_of_notMem_discontinuity {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    {t : ℝ} (ht : t ∉ discontinuitySet N Z₀) :
    weylFlow N t Z₀ =
      (weylTrajectory N Z₀ t,
        ∑ g : weylGroupA N,
          Set.indicator ((weylAction N g).symm '' fundamentalChamber N)
            (fun _ => weylAction N g Z₀.2) (Z₀.1 + t • Z₀.2)) := by
  ext1
  · dsimp only
    rw [weylTrajectory_eq_raw_of_notMem ht, weylRawTrajectory_def, weylFlow]
    by_cases hex : ∃ g : weylGroupA N,
        Z₀.1 + t • Z₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N
    · obtain ⟨g, hg⟩ := hex
      have h1 : (∑ c : weylGroupA N,
          Set.indicator ((weylAction N c).symm '' fundamentalChamber N)
            (fun _ => (weylAction N c (Z₀.1 + t • Z₀.2), weylAction N c Z₀.2))
            (Z₀.1 + t • Z₀.2)).1 =
          weylAction N g (Z₀.1 + t • Z₀.2) := by
        have hsum : (∑ c : weylGroupA N,
            Set.indicator ((weylAction N c).symm '' fundamentalChamber N)
              (fun _ => (weylAction N c (Z₀.1 + t • Z₀.2), weylAction N c Z₀.2))
              (Z₀.1 + t • Z₀.2)) =
            (weylAction N g (Z₀.1 + t • Z₀.2), weylAction N g Z₀.2) := by
          refine (Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun h _ hne => ?_).trans ?_
          · have hnot : Z₀.1 + t • Z₀.2 ∉ (weylAction N h).symm '' fundamentalChamber N :=
              Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hg
            exact Set.indicator_of_notMem hnot _
          · rw [Set.indicator_of_mem hg]
        exact congrArg Prod.fst hsum
      have h2 : (∑ c : weylGroupA N,
          Set.indicator ((weylAction N c).symm '' fundamentalChamber N) (weylAction N c)
            (Z₀.1 + t • Z₀.2)) =
          weylAction N g (Z₀.1 + t • Z₀.2) := by
        refine (Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun h _ hne => ?_).trans ?_
        · have hnot : Z₀.1 + t • Z₀.2 ∉ (weylAction N h).symm '' fundamentalChamber N :=
            Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hg
          exact Set.indicator_of_notMem hnot _
        · rw [Set.indicator_of_mem hg]
      exact h1.trans h2.symm
    · push Not at hex
      exfalso
      have ht' : Z₀.1 + t • Z₀.2 ∉ hyperplanePencil N := by
        simpa [discontinuitySet_def] using ht
      obtain ⟨g, hg, _⟩ := existsUnique_weyl_chamber ht'
      exact hex g hg
  · dsimp only
    rw [weylFlow]
    by_cases hex : ∃ g : weylGroupA N,
        Z₀.1 + t • Z₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N
    · obtain ⟨g, hg⟩ := hex
      have h1 : (∑ c : weylGroupA N,
          Set.indicator ((weylAction N c).symm '' fundamentalChamber N)
            (fun _ => (weylAction N c (Z₀.1 + t • Z₀.2), weylAction N c Z₀.2))
            (Z₀.1 + t • Z₀.2)).2 =
          weylAction N g Z₀.2 := by
        have hsum : (∑ c : weylGroupA N,
            Set.indicator ((weylAction N c).symm '' fundamentalChamber N)
              (fun _ => (weylAction N c (Z₀.1 + t • Z₀.2), weylAction N c Z₀.2))
              (Z₀.1 + t • Z₀.2)) =
            (weylAction N g (Z₀.1 + t • Z₀.2), weylAction N g Z₀.2) := by
          refine (Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun h _ hne => ?_).trans ?_
          · have hnot : Z₀.1 + t • Z₀.2 ∉ (weylAction N h).symm '' fundamentalChamber N :=
              Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hg
            exact Set.indicator_of_notMem hnot _
          · rw [Set.indicator_of_mem hg]
        exact congrArg Prod.snd hsum
      have h2 : (∑ c : weylGroupA N,
          Set.indicator ((weylAction N c).symm '' fundamentalChamber N)
            (fun _ => weylAction N c Z₀.2) (Z₀.1 + t • Z₀.2)) =
          weylAction N g Z₀.2 := by
        refine (Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun h _ hne => ?_).trans ?_
        · have hnot : Z₀.1 + t • Z₀.2 ∉ (weylAction N h).symm '' fundamentalChamber N :=
            Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hg
          exact Set.indicator_of_notMem hnot _
        · rw [Set.indicator_of_mem hg]
      exact h1.trans h2.symm
    · push Not at hex
      exfalso
      have ht' : Z₀.1 + t • Z₀.2 ∉ hyperplanePencil N := by
        simpa [discontinuitySet_def] using ht
      obtain ⟨g, hg, _⟩ := existsUnique_weyl_chamber ht'
      exact hex g hg

/-- Off the discontinuity set $\mathcal{D}(Z_0)$, `weylFlow N t Z₀` equals the pair of position
and left velocity of `weylTrajectory N Z₀`. -/
theorem weylFlow_eq_of_notMem {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hZ₀ : Z₀ ∈ goodInitialData N) {t : ℝ} (ht : t ∉ discontinuitySet N Z₀) :
    weylFlow N t Z₀ = (weylTrajectory N Z₀ t, velocityMap (weylTrajectory N Z₀) t) := by
  rw [weylFlow_eq_of_notMem_discontinuity ht, velocityMap_weylTrajectory_of_notMem hZ₀ ht]

/-- `weylFlow N t` maps every point of $\mathbb{R}^{2N}$ into $T\mathcal{Q}$. -/
theorem weylFlow_mem_tableTangentBundle (N : ℕ) (t : ℝ)
    (Z : ConfigSpace N × ConfigSpace N) :
    weylFlow N t Z ∈ tableTangentBundle N := by
  by_cases hex : ∃ g : weylGroupA N,
      Z.1 + t • Z.2 ∈ (weylAction N g).symm '' fundamentalChamber N
  · obtain ⟨g, hg⟩ := hex
    have hval : weylFlow N t Z = (weylAction N g (Z.1 + t • Z.2), weylAction N g Z.2) := by
      rw [weylFlow]
      refine (Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun h _ hne => ?_).trans ?_
      · have hnot : Z.1 + t • Z.2 ∉ (weylAction N h).symm '' fundamentalChamber N :=
          Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hg
        exact Set.indicator_of_notMem hnot _
      · rw [Set.indicator_of_mem hg]
    rw [hval]
    have hint : weylAction N g (Z.1 + t • Z.2) ∈ interior (fundamentalTable N) := by
      rcases hg with ⟨Y, hY, hEq⟩
      have h1 : weylAction N g (Z.1 + t • Z.2) = Y := by
        rw [← hEq, LinearIsometryEquiv.apply_symm_apply]
      rw [h1, ← fundamentalChamber_eq_interior]
      exact hY
    exact interior_prod_subset_tableTangentBundle N ⟨hint, Set.mem_univ _⟩
  · push Not at hex
    have hval : weylFlow N t Z = (0, 0) := by
      rw [weylFlow]
      refine Finset.sum_eq_zero fun g _ => ?_
      exact Set.indicator_of_notMem (hex g) _
    rw [hval, mem_tableTangentBundle_iff, mem_tangentFiber_iff]
    refine ⟨mem_fundamentalTable_iff.mpr fun _ _ _ => le_rfl,
      mem_fundamentalTable_iff.mpr fun _ _ _ => le_rfl, fun _ _ _ => by simp⟩

private theorem weyl_chamber_open_time {N : ℕ} (Z₀ : ConfigSpace N × ConfigSpace N)
    (g : weylGroupA N) :
    IsOpen {s : ℝ | Z₀.1 + s • Z₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N} := by
  have heq : (weylAction N g).symm '' fundamentalChamber N =
      (weylAction N g) ⁻¹' fundamentalChamber N :=
    (weylAction N g).toEquiv.image_symm_eq_preimage (fundamentalChamber N)
  rw [heq, fundamentalChamber_eq_interior]
  exact (isOpen_interior.preimage (weylAction N g).continuous).preimage
    (continuous_const.add (continuous_id.smul continuous_const))

private theorem weylFlow_isBilliardFlow_of_finite {N : ℕ} {Z₀ : ConfigSpace N × ConfigSpace N}
    (hfin : (discontinuitySet N Z₀).Finite) :
    ∃ X : ℝ → ConfigSpace N,
      IsBilliardTrajectory N X ∧
        ConservesMomentumAndEnergy X ∧
        IsLocalCollision N X ∧
        (Z₀ ∈ goodInitialData N → X 0 = Z₀.1 ∧ velocityMap X 0 = Z₀.2) ∧
        ∃ F : Set ℝ, F.Finite ∧ F ⊆ collisionTimes N X ∧
          ∀ t ∉ F, weylFlow N t Z₀ = (X t, velocityMap X t) := by
  refine ⟨weylTrajectory N Z₀, ?_, ?_, ?_, fun hG => weylTrajectory_initial hG,
    discontinuitySet N Z₀, hfin, ?_, fun t ht => ?_⟩
  · rw [isBilliardTrajectory_def, isPiecewiseAffine_def]
    refine ⟨⟨continuous_weylTrajectory hfin, hfin.toFinset, fun t ht => ?_⟩, ?_, ?_, ?_⟩
    · have ht_not : t ∉ discontinuitySet N Z₀ := fun hm => ht (hfin.mem_toFinset.mpr hm)
      rw [discontinuitySet_def, Set.mem_ofPred_eq] at ht_not
      obtain ⟨g, hg, _⟩ := existsUnique_weyl_chamber ht_not
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (weyl_chamber_open_time Z₀ g) t hg
      refine ⟨ε, hε, weylAction N g Z₀.1, weylAction N g Z₀.2, fun s hs => ?_⟩
      have hsm : s ∈ Metric.ball t ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsg : Z₀.1 + s • Z₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N := hball hsm
      have hs_not : s ∉ discontinuitySet N Z₀ := by
        rw [discontinuitySet_def, Set.mem_ofPred_eq]
        exact notMem_hyperplanePencil_of_mem_chamber hsg
      rw [weylTrajectory_eq_raw_of_notMem hs_not, weylRawTrajectory_eq_of_mem_chamber hsg,
        map_add, map_smul]
    · rw [isLeftRightDiff_def]
      intro τ
      obtain ⟨η, hη, gL, gR, hIccL, hIccR, _, _⟩ := weylTrajectory_local_affine hfin τ
      have hd_aff : ∀ g : weylGroupA N,
          HasDerivAt (fun s : ℝ => weylAction N g (Z₀.1 + s • Z₀.2)) (weylAction N g Z₀.2) τ := by
        intro g
        have heq : (fun s : ℝ => weylAction N g (Z₀.1 + s • Z₀.2)) =
            fun s : ℝ => weylAction N g Z₀.1 + s • weylAction N g Z₀.2 := by
          funext s; simp [map_add, map_smul]
        rw [heq]
        let c := weylAction N g Z₀.1
        simpa [c] using
          (hasDerivAt_const τ c).fun_add ((hasDerivAt_id τ).smul_const (weylAction N g Z₀.2))
      refine ⟨⟨weylAction N gL Z₀.2, ?_⟩, ⟨weylAction N gR Z₀.2, ?_⟩⟩
      · refine (hd_aff gL).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
          (Set.mem_Iic.mpr le_rfl)
        filter_upwards [inter_mem_nhdsWithin (Set.Iic τ) (Ioi_mem_nhds (by linarith : τ - η < τ))]
          with s hs
        exact hIccL s ⟨le_of_lt hs.2, hs.1⟩
      · refine (hd_aff gR).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
          (Set.mem_Ici.mpr le_rfl)
        filter_upwards [inter_mem_nhdsWithin (Set.Ici τ) (Iio_mem_nhds (by linarith : τ < τ + η))]
          with s hs
        exact hIccR s ⟨hs.1, le_of_lt hs.2⟩
    · intro t
      rw [weylTrajectory_eq_sortConfig hfin t]
      exact sortConfig_mem_fundamentalTable _
    · intro τ hnotdiff
      have hτ_mem : τ ∈ discontinuitySet N Z₀ := by
        by_contra hnot
        have hnot' : Z₀.1 + τ • Z₀.2 ∉ hyperplanePencil N := by
          simpa [discontinuitySet_def] using hnot
        let g := (existsUnique_weyl_chamber hnot').choose
        have hg := (existsUnique_weyl_chamber hnot').choose_spec.1
        have hev : (fun s => weylAction N g Z₀.1 + s • weylAction N g Z₀.2) =ᶠ[𝓝 τ]
            weylTrajectory N Z₀ := by
          filter_upwards [(weyl_chamber_open_time Z₀ g).mem_nhds hg] with s hs
          have hsnot : s ∉ discontinuitySet N Z₀ := by
            rw [discontinuitySet_def, Set.mem_ofPred_eq]
            exact notMem_hyperplanePencil_of_mem_chamber hs
          rw [weylTrajectory_eq_raw_of_notMem hsnot, weylRawTrajectory_eq_of_mem_chamber hs,
            map_add, map_smul]
        let c := weylAction N g Z₀.1
        have hd : HasDerivAt (fun s => weylAction N g Z₀.1 + s • weylAction N g Z₀.2)
            (weylAction N g Z₀.2) τ := by
          simpa [c] using
            (hasDerivAt_const τ c).fun_add ((hasDerivAt_id τ).smul_const (weylAction N g Z₀.2))
        exact hnotdiff (hd.congr_of_eventuallyEq hev.symm).differentiableAt
      obtain ⟨i, j, hij, heq⟩ := mem_discontinuitySet_iff.mp hτ_mem
      refine mem_tableBoundary_iff.mpr ⟨weylTrajectory_eq_sortConfig hfin τ ▸
        sortConfig_mem_fundamentalTable _, fun hint => ?_⟩
      rw [interior_fundamentalTable, Set.mem_ofPred_eq, weylTrajectory_eq_sortConfig hfin τ] at hint
      let σ : Equiv.Perm (Fin N) := Tuple.sort fun k => (Z₀.1 + τ • Z₀.2) k
      have hinj : Function.Injective (fun k => (Z₀.1 + τ • Z₀.2) (σ k)) := by
        have hinj0 : Function.Injective (fun k => sortConfig (Z₀.1 + τ • Z₀.2) k) := hint.injective
        intro a b hab
        apply hinj0
        simpa [sortConfig_apply, σ] using hab
      have heq' : (Z₀.1 + τ • Z₀.2) (σ (σ.symm i)) = (Z₀.1 + τ • Z₀.2) (σ (σ.symm j)) := by
        simpa using heq
      exact ne_of_lt hij (σ.symm.injective (hinj heq'))
  · rw [conservesMomentumAndEnergy_def]
    intro t
    obtain ⟨_, _, gL, _, _, _, hvL, _⟩ := weylTrajectory_local_affine hfin t
    obtain ⟨_, _, g0, _, _, _, hv0, _⟩ := weylTrajectory_local_affine hfin 0
    rw [hvL, hv0]
    refine ⟨?_, ?_⟩
    · obtain ⟨σL, rfl⟩ := (permMulEquivWeylGroupA N).surjective gL
      obtain ⟨σ0, rfl⟩ := (permMulEquivWeylGroupA N).surjective g0
      rw [weylAction_perm, weylAction_perm, inner_onesVec_eq_sum, inner_onesVec_eq_sum]
      simp only [permAction_apply]
      exact (Equiv.sum_comp σL.symm (fun k => Z₀.2 k)).trans
        (Equiv.sum_comp σ0.symm (fun k => Z₀.2 k)).symm
    · simp [(weylAction N gL).norm_map, (weylAction N g0).norm_map]
  · rw [isLocalCollision_def]
    intro τ k hk
    obtain ⟨_, _, gL, gR, hIccL, hIccR, hvL, hvR⟩ := weylTrajectory_local_affine hfin τ
    rw [hvL, hvR]
    obtain ⟨σL, rfl⟩ := (permMulEquivWeylGroupA N).surjective gL
    obtain ⟨σR, rfl⟩ := (permMulEquivWeylGroupA N).surjective gR
    rw [weylAction_perm, weylAction_perm, permAction_apply, permAction_apply]
    have hLτ := hIccL τ ⟨by linarith, le_rfl⟩
    have hRτ := hIccR τ ⟨le_rfl, by linarith⟩
    have heq_coords : (Z₀.1 + τ • Z₀.2) (σL.symm k) = (Z₀.1 + τ • Z₀.2) (σR.symm k) := by
      have hL : weylTrajectory N Z₀ τ k = (Z₀.1 + τ • Z₀.2) (σL.symm k) := by
        simpa [weylAction_perm, permAction_apply] using congrArg (fun v : ConfigSpace N => v k) hLτ
      have hR : weylTrajectory N Z₀ τ k = (Z₀.1 + τ • Z₀.2) (σR.symm k) := by
        simpa [weylAction_perm, permAction_apply] using congrArg (fun v : ConfigSpace N => v k) hRτ
      exact hL.symm.trans hR
    have hidx_eq : σL.symm k = σR.symm k := by
      by_contra hne
      let j : Fin N := σL (σR.symm k)
      have hjk : j ≠ k := by
        intro hj
        apply hne
        calc
          σL.symm k = σL.symm (σL (σR.symm k)) := congrArg σL.symm hj.symm
          _ = σR.symm k := Equiv.symm_apply_apply σL _
      have hjval : weylTrajectory N Z₀ τ j = weylTrajectory N Z₀ τ k := by
        have hLj : weylTrajectory N Z₀ τ j = (Z₀.1 + τ • Z₀.2) (σL.symm j) := by
          simpa [weylAction_perm, permAction_apply] using
            congrArg (fun v : ConfigSpace N => v j) hLτ
        have hLk : weylTrajectory N Z₀ τ k = (Z₀.1 + τ • Z₀.2) (σL.symm k) := by
          simpa [weylAction_perm, permAction_apply] using
            congrArg (fun v : ConfigSpace N => v k) hLτ
        rw [hLj, hLk]
        simp only [j, Equiv.symm_apply_apply]
        exact heq_coords.symm
      exact hk j hjk hjval
    rw [hidx_eq]
  · intro τ hd
    rw [mem_collisionTimes_iff]
    obtain ⟨i, j, hij, heq⟩ := mem_discontinuitySet_iff.mp hd
    refine mem_tableBoundary_iff.mpr ⟨weylTrajectory_eq_sortConfig hfin τ ▸
      sortConfig_mem_fundamentalTable _, fun hint => ?_⟩
    rw [interior_fundamentalTable, Set.mem_ofPred_eq, weylTrajectory_eq_sortConfig hfin τ] at hint
    let σ : Equiv.Perm (Fin N) := Tuple.sort fun k => (Z₀.1 + τ • Z₀.2) k
    have hinj : Function.Injective (fun k => (Z₀.1 + τ • Z₀.2) (σ k)) := by
      have hinj0 : Function.Injective (fun k => sortConfig (Z₀.1 + τ • Z₀.2) k) := hint.injective
      intro a b hab
      apply hinj0
      simpa [sortConfig_apply, σ] using hab
    have heq' : (Z₀.1 + τ • Z₀.2) (σ (σ.symm i)) = (Z₀.1 + τ • Z₀.2) (σ (σ.symm j)) := by
      simpa using heq
    exact ne_of_lt hij (σ.symm.injective (hinj heq'))
  · have ht' : Z₀.1 + t • Z₀.2 ∉ hyperplanePencil N := by
      simpa [discontinuitySet_def] using ht
    obtain ⟨g, hg, _⟩ := existsUnique_weyl_chamber ht'
    obtain ⟨η, hη, gL, _, hIccL, _, hvL, _⟩ := weylTrajectory_local_affine hfin t
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (weyl_chamber_open_time Z₀ g) t hg
    let δ := min η ε / 2
    have hmin : 0 < min η ε := lt_min hη hε
    have hδ : 0 < δ := half_pos hmin
    let s := t - δ
    have hs_ball : s ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by dsimp only [s, δ]; linarith [min_le_right η ε], by dsimp only [s, δ]; linarith⟩
    have hsg : Z₀.1 + s • Z₀.2 ∈ (weylAction N g).symm '' fundamentalChamber N := hball hs_ball
    have hs_not : s ∉ discontinuitySet N Z₀ := by
      rw [discontinuitySet_def, Set.mem_ofPred_eq]
      exact notMem_hyperplanePencil_of_mem_chamber hsg
    have hs_not' : Z₀.1 + s • Z₀.2 ∉ hyperplanePencil N :=
      notMem_hyperplanePencil_of_mem_chamber hsg
    have hs_Icc : s ∈ Set.Icc (t - η) t :=
      ⟨by dsimp only [s, δ]; linarith [min_le_left η ε], by dsimp only [s, δ]; linarith⟩
    have hraw := hIccL s hs_Icc
    rw [weylTrajectory_eq_raw_of_notMem hs_not, weylRawTrajectory_eq_of_mem_chamber hsg] at hraw
    have hmem_gL : Z₀.1 + s • Z₀.2 ∈ (weylAction N gL).symm '' fundamentalChamber N := by
      refine ⟨weylAction N g (Z₀.1 + s • Z₀.2), ?_, ?_⟩
      · obtain ⟨W, hW, hEq⟩ := hsg
        have h1 : weylAction N g (Z₀.1 + s • Z₀.2) = W := by
          rw [← hEq, LinearIsometryEquiv.apply_symm_apply]
        exact h1 ▸ hW
      · rw [hraw, LinearIsometryEquiv.symm_apply_apply]
    have hgL : gL = g := (existsUnique_weyl_chamber hs_not').unique hmem_gL hsg
    rw [weylFlow_eq_of_notMem_discontinuity ht, hvL, hgL]
    congr 1
    symm
    have hsum_vel :
        (∑ c : weylGroupA N,
          Set.indicator ((weylAction N c).symm '' fundamentalChamber N)
            (fun _ => weylAction N c Z₀.2) (Z₀.1 + t • Z₀.2)) =
          weylAction N g Z₀.2 := by
      refine (Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun h _ hne => ?_).trans ?_
      · have hnot : Z₀.1 + t • Z₀.2 ∉ (weylAction N h).symm '' fundamentalChamber N :=
          Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hg
        exact Set.indicator_of_notMem hnot _
      · rw [Set.indicator_of_mem hg]
    exact hsum_vel.symm

/-- `{weylFlow N t}` is a momentum- and energy-conserving local billiard flow on $T\mathcal{Q}$. -/
theorem weylFlow_isBilliardFlow (N : ℕ) : IsBilliardFlow N (weylFlow N) := by
  rw [isBilliardFlow_def]
  refine ⟨fun t Z _ => weylFlow_mem_tableTangentBundle N t Z, fun Z₀ _ => ?_⟩
  by_cases hcoinc : ∃ i j : Fin N, i < j ∧ Z₀.1 i = Z₀.1 j ∧ Z₀.2 i = Z₀.2 j
  · rcases hcoinc with ⟨i, j, hij, hXij, hVij⟩
    have hnotG : Z₀ ∉ goodInitialData N := fun hG => by
      have huniv : discontinuitySet N Z₀ = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun t =>
          mem_discontinuitySet_iff.mpr ⟨i, j, hij, by simp [hXij, hVij]⟩
      have hfin := finite_discontinuitySet_of_mem_goodInitialData hG
      rw [huniv] at hfin
      exact Set.infinite_univ hfin
    refine ⟨fun _ => (0 : ConfigSpace N), ?_, ?_, ?_, fun h => absurd h hnotG, ∅,
      Set.finite_empty, Set.empty_subset _, fun t _ => ?_⟩
    · rw [isBilliardTrajectory_def]
      refine ⟨?_, ?_, fun _ => mem_fundamentalTable_iff.mpr fun _ _ _ => le_rfl,
        fun τ hnd => absurd (differentiableAt_const (0 : ConfigSpace N)) hnd⟩
      · rw [isPiecewiseAffine_def]
        refine ⟨continuous_const, ∅, fun t _ => ⟨1, one_pos, 0, 0, fun s _ => by simp⟩⟩
      · rw [isLeftRightDiff_def]
        intro t
        exact ⟨⟨0, hasDerivWithinAt_const t (Set.Iic t) 0⟩,
          ⟨0, hasDerivWithinAt_const t (Set.Ici t) 0⟩⟩
    · rw [conservesMomentumAndEnergy_def]
      intro t
      have hv : velocityMap (fun _ : ℝ => (0 : ConfigSpace N)) t = 0 :=
        velocityMap_eq_of_hasDerivWithinAt (hasDerivWithinAt_const t (Set.Iic t) 0)
      have hv0 : velocityMap (fun _ : ℝ => (0 : ConfigSpace N)) 0 = 0 :=
        velocityMap_eq_of_hasDerivWithinAt (hasDerivWithinAt_const 0 (Set.Iic 0) 0)
      simp [hv, hv0]
    · rw [isLocalCollision_def]
      intro t k _
      have hvL : velocityMap (fun _ : ℝ => (0 : ConfigSpace N)) t = 0 :=
        velocityMap_eq_of_hasDerivWithinAt (hasDerivWithinAt_const t (Set.Iic t) 0)
      have hvR : rightVelocityMap (fun _ : ℝ => (0 : ConfigSpace N)) t = 0 :=
        rightVelocityMap_eq_of_hasDerivWithinAt (hasDerivWithinAt_const t (Set.Ici t) 0)
      simp [hvL, hvR]
    · have hv : velocityMap (fun _ : ℝ => (0 : ConfigSpace N)) t = 0 :=
        velocityMap_eq_of_hasDerivWithinAt (hasDerivWithinAt_const t (Set.Iic t) 0)
      rw [hv, weylFlow]
      refine Finset.sum_eq_zero fun g _ => ?_
      refine Set.indicator_of_notMem (fun hmem => ?_) _
      have hpen : Z₀.1 + t • Z₀.2 ∈ hyperplanePencil N :=
        (mem_hyperplanePencil_iff_not_injective _).2 fun hinj =>
          ne_of_lt hij (hinj (by simp [hXij, hVij]))
      exact notMem_hyperplanePencil_of_mem_chamber hmem hpen
  · push Not at hcoinc
    have hfin : (discontinuitySet N Z₀).Finite := by
      have hsub : discontinuitySet N Z₀ ⊆
          ⋃ (i : Fin N) (j : Fin N) (_ : i < j),
            {t : ℝ | (Z₀.1 + t • Z₀.2) i = (Z₀.1 + t • Z₀.2) j} := by
        intro t ht
        obtain ⟨i, j, hij, heq⟩ := mem_discontinuitySet_iff.mp ht
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨i, j, hij, heq⟩
      refine Set.Finite.subset (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
        Set.finite_iUnion fun hij => ?_) hsub
      by_cases hVeq : Z₀.2 i = Z₀.2 j
      · have hempty : {t : ℝ | (Z₀.1 + t • Z₀.2) i = (Z₀.1 + t • Z₀.2) j} = ∅ := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul, hVeq]
          intro h1
          exact hcoinc i j hij (by linarith) hVeq
        rw [hempty]
        exact Set.finite_empty
      · have hsub1 : {t : ℝ | (Z₀.1 + t • Z₀.2) i = (Z₀.1 + t • Z₀.2) j} ⊆
            {(Z₀.1 j - Z₀.1 i) / (Z₀.2 i - Z₀.2 j)} := by
          intro t ht
          simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Set.mem_singleton_iff] at ht ⊢
          have hne : Z₀.2 i - Z₀.2 j ≠ 0 := sub_ne_zero.mpr hVeq
          rw [eq_div_iff hne]
          linarith
        exact (Set.finite_singleton _).subset hsub1
    exact weylFlow_isBilliardFlow_of_finite hfin

/-- For any fixed $t \in \mathbb{R}$, the hyperplane collision slice
$\{Z \in \mathbb{R}^{2N} \mid t \in \mathcal{D}(Z)\}$ has zero Liouville measure. -/
theorem liouvilleMeasure_collisionSlice_eq_zero (N : ℕ) (t : ℝ) :
    liouvilleMeasure N {Z : ConfigSpace N × ConfigSpace N | t ∈ discontinuitySet N Z} = 0 := by
  rw [liouvilleMeasure_def, Measure.restrict_apply' (measurableSet_tableTangentBundle N)]
  have hsub : {Z : ConfigSpace N × ConfigSpace N | t ∈ discontinuitySet N Z} ∩
      tableTangentBundle N ⊆
      (fun Z : ConfigSpace N × ConfigSpace N => (Z.1 + t • Z.2, Z.2)) ⁻¹'
        (hyperplanePencil N ×ˢ Set.univ) := by
    intro Z ⟨ht, _⟩
    exact ⟨by simpa [discontinuitySet_def] using ht, Set.mem_univ _⟩
  refine measure_mono_null hsub ?_
  rw [(measurePreserving_shear N t).measure_preimage
    ((measurableSet_hyperplanePencil N).prod MeasurableSet.univ).nullMeasurableSet]
  simp [Measure.prod_prod, volume_hyperplanePencil N]

/-- Any momentum- and energy-conserving local billiard flow $\{S^t\}_{t \in \mathbb{R}}$ on
$T\mathcal{Q}$ agrees $\Lambda$-a.e. with `weylFlow N t` for every $t \in \mathbb{R}$. -/
theorem billiardFlow_ae_eq_weylFlow {N : ℕ}
    {S : ℝ → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N}
    (hS : IsBilliardFlow N S) (t : ℝ) :
    S t =ᵐ[liouvilleMeasure N] weylFlow N t := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {Z | ¬ S t Z = weylFlow N t Z} ⊆
      (goodInitialData N)ᶜ ∪ {Z | t ∈ discontinuitySet N Z} := by
    intro Z hne
    by_cases hG : Z ∈ goodInitialData N
    · right
      by_contra ht_not_D
      apply hne
      obtain ⟨X, hX, hmom, hloc, hinit, F, _, hFsub, hSF⟩ := ((isBilliardFlow_def N S).mp hS).2 Z
        (goodInitialData_subset_tableTangentBundle N hG)
      obtain ⟨hX0, hV0⟩ := hinit hG
      have hXeq : X = weylTrajectory N Z :=
        billiardTrajectory_eq_weylTrajectory hG hX hmom hloc hX0 hV0
      have ht_not_F : t ∉ F := by
        intro htF
        have htC := hFsub htF
        rw [hXeq, collisionTimes_weylTrajectory_eq hG] at htC
        exact ht_not_D htC
      rw [hSF t ht_not_F, hXeq, weylFlow_eq_of_notMem hG ht_not_D]
    · exact Or.inl hG
  refine measure_mono_null hsub ?_
  exact measure_union_null (liouvilleMeasure_compl_goodInitialData N)
    (liouvilleMeasure_collisionSlice_eq_zero N t)

private theorem measure_inter_eq_of_compl_null {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (A U : Set α) (hU : μ Uᶜ = 0) :
    μ (A ∩ U) = μ A := by
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  have hsub : A ⊆ (A ∩ U) ∪ Uᶜ := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl ⟨hx, hxU⟩
    · exact Or.inr hxU
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hU]))

/-- The Liouville measure $\Lambda = \mathscr{L} \mres T\mathcal{Q}$ is invariant under
`weylFlow N t` for every $t \in \mathbb{R}$. -/
theorem map_weylFlow_liouvilleMeasure (N : ℕ) (t : ℝ) :
    Measure.map (weylFlow N t) (liouvilleMeasure N) = liouvilleMeasure N := by
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply (measurable_weylFlow N t) hE, liouvilleMeasure_def,
    Measure.restrict_apply ((measurable_weylFlow N t) hE), Measure.restrict_apply hE]
  let μ₀ : Measure (ConfigSpace N × ConfigSpace N) := volume.prod volume
  let B : weylGroupA N → Set (ConfigSpace N × ConfigSpace N) := fun g =>
    {Z | Z.1 + t • Z.2 ∈ (weylAction N g).symm '' fundamentalChamber N}
  have hB_meas : ∀ g, MeasurableSet (B g) := fun g =>
    (measurableSet_chamberPreimage g).preimage
      (measurable_fst.add (measurable_snd.const_smul t))
  have hB_disj : Pairwise fun g₁ g₂ : weylGroupA N => Disjoint (B g₁) (B g₂) := by
    intro g₁ g₂ hne
    rw [Set.disjoint_left]
    intro Z h1 h2
    exact Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne) h1 h2
  let shear : ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N :=
    fun Z => (Z.1 + t • Z.2, Z.2)
  have hshear_mp : MeasurePreserving shear μ₀ μ₀ := measurePreserving_shear N t
  have hB_compl_null : μ₀ (⋃ g : weylGroupA N, B g)ᶜ = 0 := by
    have hsub : (⋃ g : weylGroupA N, B g)ᶜ ⊆ shear ⁻¹' (hyperplanePencil N ×ˢ Set.univ) := by
      intro Z hZ
      simp only [Set.mem_compl_iff, Set.mem_iUnion, B, Set.mem_ofPred_eq] at hZ
      push Not at hZ
      rw [Set.mem_preimage, Set.mem_prod]
      refine ⟨?_, Set.mem_univ _⟩
      by_contra hnot
      obtain ⟨g, hg, _⟩ := existsUnique_weyl_chamber hnot
      exact hZ g hg
    refine measure_mono_null hsub ?_
    rw [hshear_mp.measure_preimage
      ((measurableSet_hyperplanePencil N).prod MeasurableSet.univ).nullMeasurableSet]
    simp [μ₀, Measure.prod_prod, volume_hyperplanePencil N]
  have hLHS_split : μ₀ (weylFlow N t ⁻¹' E ∩ tableTangentBundle N) =
      ∑ g : weylGroupA N, μ₀ ((weylFlow N t ⁻¹' E ∩ tableTangentBundle N) ∩ B g) := by
    rw [← measure_inter_eq_of_compl_null μ₀ _ _ hB_compl_null, Set.inter_iUnion,
      measure_iUnion (fun g₁ g₂ hne => (hB_disj hne).mono Set.inter_subset_right
        Set.inter_subset_right) (fun g =>
          (((measurable_weylFlow N t) hE).inter (measurableSet_tableTangentBundle N)).inter
            (hB_meas g)),
      tsum_eq_sum (s := Finset.univ) fun g hg => absurd (Finset.mem_univ g) hg]
  let Φ : weylGroupA N → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N :=
    fun g Z => (weylAction N g (Z.1 + t • Z.2), weylAction N g Z.2)
  let Φinv : weylGroupA N → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N :=
    fun g W => ((weylAction N g).symm W.1 - t • (weylAction N g).symm W.2,
      (weylAction N g).symm W.2)
  have hΦ_mp : ∀ g, MeasurePreserving (Φ g) μ₀ μ₀ := fun g =>
    ((measurePreserving_weylAction N g).prod (measurePreserving_weylAction N g)).comp hshear_mp
  let C : weylGroupA N → Set (ConfigSpace N × ConfigSpace N) := fun g =>
    (E ∩ (fundamentalChamber N ×ˢ Set.univ)) ∩ Φinv g ⁻¹' tableTangentBundle N
  have hC_meas : ∀ g, MeasurableSet (C g) := fun g => by
    have hch_m : MeasurableSet (fundamentalChamber N) := by
      rw [fundamentalChamber_eq_interior]; exact isOpen_interior.measurableSet
    refine (hE.inter (hch_m.prod MeasurableSet.univ)).inter ?_
    exact (measurableSet_tableTangentBundle N).preimage
      ((((weylAction N g).symm.continuous.measurable.comp measurable_fst).sub
        ((weylAction N g).symm.continuous.measurable.comp measurable_snd |>.const_smul t)).prodMk
        ((weylAction N g).symm.continuous.measurable.comp measurable_snd))
  have hterm : ∀ g : weylGroupA N,
      μ₀ ((weylFlow N t ⁻¹' E ∩ tableTangentBundle N) ∩ B g) = μ₀ (C g) := by
    intro g
    have hpre_eq : (weylFlow N t ⁻¹' E ∩ tableTangentBundle N) ∩ B g = Φ g ⁻¹' C g := by
      ext Z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
        B, C, Φ, Φinv, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hZE, hZT⟩, hZB⟩
        have hflow : weylFlow N t Z = (weylAction N g (Z.1 + t • Z.2), weylAction N g Z.2) := by
          rw [weylFlow]
          refine (Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun h _ hne => ?_).trans ?_
          · have hnot : Z.1 + t • Z.2 ∉ (weylAction N h).symm '' fundamentalChamber N :=
              Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hZB
            exact Set.indicator_of_notMem hnot _
          · rw [Set.indicator_of_mem hZB]
        rw [hflow] at hZE
        have hch : weylAction N g (Z.1 + t • Z.2) ∈ fundamentalChamber N := by
          rcases hZB with ⟨Y, hY, hEq⟩
          have h1 : weylAction N g (Z.1 + t • Z.2) = Y := by
            rw [← hEq, LinearIsometryEquiv.apply_symm_apply]
          rwa [h1]
        have hinv : ((weylAction N g).symm (weylAction N g (Z.1 + t • Z.2)) -
            t • (weylAction N g).symm (weylAction N g Z.2),
            (weylAction N g).symm (weylAction N g Z.2)) = Z := by
          simp
        rw [hinv]
        exact ⟨⟨hZE, hch⟩, hZT⟩
      · rintro ⟨⟨hΦE, hΦch⟩, hΦT⟩
        have hZB : Z.1 + t • Z.2 ∈ (weylAction N g).symm '' fundamentalChamber N :=
          ⟨weylAction N g (Z.1 + t • Z.2), hΦch, LinearIsometryEquiv.symm_apply_apply _ _⟩
        have hflow : weylFlow N t Z = (weylAction N g (Z.1 + t • Z.2), weylAction N g Z.2) := by
          rw [weylFlow]
          refine (Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun h _ hne => ?_).trans ?_
          · have hnot : Z.1 + t • Z.2 ∉ (weylAction N h).symm '' fundamentalChamber N :=
              Set.disjoint_left.mp (pairwiseDisjoint_weylChambers N hne.symm) hZB
            exact Set.indicator_of_notMem hnot _
          · rw [Set.indicator_of_mem hZB]
        have hinv : ((weylAction N g).symm (weylAction N g (Z.1 + t • Z.2)) -
            t • (weylAction N g).symm (weylAction N g Z.2),
            (weylAction N g).symm (weylAction N g Z.2)) = Z := by
          simp
        rw [hinv] at hΦT
        rw [hflow]
        exact ⟨⟨hΦE, hΦT⟩, hZB⟩
    rw [hpre_eq, (hΦ_mp g).measure_preimage (hC_meas g).nullMeasurableSet]
  let D : weylGroupA N → Set (ConfigSpace N × ConfigSpace N) := fun g =>
    {W | W.1 - t • W.2 ∈ weylAction N g '' fundamentalChamber N}
  have hD_meas : ∀ g, MeasurableSet (D g) := fun g => by
    have himg : weylAction N g '' fundamentalChamber N =
        (weylAction N g).symm ⁻¹' fundamentalChamber N :=
      (weylAction N g).toEquiv.image_eq_preimage_symm _
    have hm : MeasurableSet (weylAction N g '' fundamentalChamber N) := by
      rw [himg, fundamentalChamber_eq_interior]
      exact isOpen_interior.measurableSet.preimage (weylAction N g).symm.continuous.measurable
    exact hm.preimage (measurable_fst.sub (measurable_snd.const_smul t))
  have hD_disj : Pairwise fun g₁ g₂ : weylGroupA N => Disjoint (D g₁) (D g₂) := by
    intro g₁ g₂ hne
    rw [Set.disjoint_left]
    intro W h1 h2
    rcases h1 with ⟨Y₁, hY₁, hEq₁⟩
    rcases h2 with ⟨Y₂, hY₂, hEq₂⟩
    have h1' : W.1 - t • W.2 ∈ (weylAction N g₁⁻¹).symm '' fundamentalChamber N :=
      ⟨Y₁, hY₁, by simpa using hEq₁⟩
    have h2' : W.1 - t • W.2 ∈ (weylAction N g₂⁻¹).symm '' fundamentalChamber N :=
      ⟨Y₂, hY₂, by simpa using hEq₂⟩
    exact Set.disjoint_left.mp
      (pairwiseDisjoint_weylChambers N (fun hinv => hne (inv_injective hinv))) h1' h2'
  have hC_eq_D : ∀ g : weylGroupA N,
      μ₀ (C g) = μ₀ ((E ∩ (fundamentalChamber N ×ˢ Set.univ)) ∩ D g) := by
    intro g
    have hsub1 : D g ⊆ Φinv g ⁻¹' tableTangentBundle N := by
      intro W hW
      rcases hW with ⟨Y, hY, hEq⟩
      have h1 : (weylAction N g).symm W.1 - t • (weylAction N g).symm W.2 = Y := by
        rw [← map_smul, ← map_sub, ← hEq, LinearIsometryEquiv.symm_apply_apply]
      rw [Set.mem_preimage]
      dsimp only [Φinv]
      rw [h1]
      refine interior_prod_subset_tableTangentBundle N ⟨?_, Set.mem_univ _⟩
      rw [← fundamentalChamber_eq_interior]
      exact hY
    have hdiff_null : μ₀ (Φinv g ⁻¹' tableTangentBundle N \ D g) = 0 := by
      have hsub2 : Φinv g ⁻¹' tableTangentBundle N \ D g ⊆
          (fun W : ConfigSpace N × ConfigSpace N => (W.1 + (-t) • W.2, W.2)) ⁻¹'
            ((weylAction N g '' tableBoundary N) ×ˢ Set.univ) := by
        rintro W ⟨hT, hnotD⟩
        have hQ : (weylAction N g).symm (W.1 - t • W.2) ∈ fundamentalTable N := by
          rw [map_sub, map_smul]
          exact (mem_tableTangentBundle_iff.mp hT).1
        have hnot_ch : (weylAction N g).symm (W.1 - t • W.2) ∉ fundamentalChamber N := fun hch =>
          hnotD ⟨_, hch, LinearIsometryEquiv.apply_symm_apply _ _⟩
        rw [Set.mem_preimage, Set.mem_prod]
        refine ⟨⟨(weylAction N g).symm (W.1 - t • W.2), ?_, ?_⟩, Set.mem_univ _⟩
        · rw [fundamentalChamber_eq_interior] at hnot_ch
          rw [mem_tableBoundary_iff]
          exact ⟨hQ, hnot_ch⟩
        · simp [sub_eq_add_neg, neg_smul]
      refine measure_mono_null hsub2 ?_
      have himg_bd : weylAction N g '' tableBoundary N =
          (weylAction N g).symm ⁻¹' tableBoundary N :=
        (weylAction N g).toEquiv.image_eq_preimage_symm _
      have hbd_meas : MeasurableSet (weylAction N g '' tableBoundary N) := by
        rw [himg_bd]
        exact (measurableSet_tableBoundary N).preimage (weylAction N g).symm.continuous.measurable
      rw [(measurePreserving_shear N (-t)).measure_preimage
        (hbd_meas.prod MeasurableSet.univ).nullMeasurableSet]
      have hvol_bd : volume (weylAction N g '' tableBoundary N) = 0 := by
        rw [himg_bd, ← weylAction_inv_eq_symm,
          (measurePreserving_weylAction N g⁻¹).measure_preimage
            (measurableSet_tableBoundary N).nullMeasurableSet]
        exact volume_tableBoundary N
      simp [Measure.prod_prod, hvol_bd]
    refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right _ hsub1))
    have hsplit : C g ⊆ ((E ∩ (fundamentalChamber N ×ˢ Set.univ)) ∩ D g) ∪
        (Φinv g ⁻¹' tableTangentBundle N \ D g) := by
      rintro W ⟨hW1, hW2⟩
      by_cases hWD : W ∈ D g
      · exact Or.inl ⟨hW1, hWD⟩
      · exact Or.inr ⟨hW2, hWD⟩
    exact (measure_mono hsplit).trans
      ((measure_union_le _ _).trans (by rw [hdiff_null, add_zero]))
  have hD_compl_null : μ₀ (⋃ g : weylGroupA N, D g)ᶜ = 0 := by
    have hsub : (⋃ g : weylGroupA N, D g)ᶜ ⊆
        (fun W : ConfigSpace N × ConfigSpace N => (W.1 + (-t) • W.2, W.2)) ⁻¹'
          (hyperplanePencil N ×ˢ Set.univ) := by
      intro W hW
      simp only [Set.mem_compl_iff, Set.mem_iUnion, D, Set.mem_ofPred_eq] at hW
      push Not at hW
      rw [Set.mem_preimage, Set.mem_prod]
      refine ⟨?_, Set.mem_univ _⟩
      by_contra hnot
      obtain ⟨g, hg, _⟩ := existsUnique_weyl_chamber hnot
      have hg' : W.1 - t • W.2 ∈ weylAction N g⁻¹ '' fundamentalChamber N := by
        simpa [sub_eq_add_neg, neg_smul] using hg
      exact hW g⁻¹ hg'
    refine measure_mono_null hsub ?_
    rw [(measurePreserving_shear N (-t)).measure_preimage
      ((measurableSet_hyperplanePencil N).prod MeasurableSet.univ).nullMeasurableSet]
    simp [Measure.prod_prod, volume_hyperplanePencil N]
  rw [hLHS_split]
  simp_rw [hterm, hC_eq_D]
  have hch_m : MeasurableSet (fundamentalChamber N) := by
    rw [fundamentalChamber_eq_interior]; exact isOpen_interior.measurableSet
  have htsum :
      (∑' g : weylGroupA N, μ₀ ((E ∩ (fundamentalChamber N ×ˢ Set.univ)) ∩ D g)) =
        ∑ g : weylGroupA N, μ₀ ((E ∩ (fundamentalChamber N ×ˢ Set.univ)) ∩ D g) :=
    tsum_eq_sum fun g hg => absurd (Finset.mem_univ g) hg
  rw [← htsum, ← measure_iUnion (fun g₁ g₂ hne => (hD_disj hne).mono Set.inter_subset_right
    Set.inter_subset_right) (fun g =>
      (hE.inter (hch_m.prod MeasurableSet.univ)).inter (hD_meas g)), ← Set.inter_iUnion,
    measure_inter_eq_of_compl_null μ₀ _ _ hD_compl_null]
  have hch_sub_T : fundamentalChamber N ×ˢ (Set.univ : Set (ConfigSpace N)) ⊆
      tableTangentBundle N := by
    rw [fundamentalChamber_eq_interior]
    exact interior_prod_subset_tableTangentBundle N
  have hT_diff_null : μ₀ (tableTangentBundle N \
      (fundamentalChamber N ×ˢ (Set.univ : Set (ConfigSpace N)))) = 0 := by
    have hsub : tableTangentBundle N \
        (fundamentalChamber N ×ˢ (Set.univ : Set (ConfigSpace N))) ⊆
        tableBoundary N ×ˢ (Set.univ : Set (ConfigSpace N)) := by
      rintro ⟨X, V⟩ ⟨hT, hnot⟩
      simp only [Set.mem_prod, Set.mem_univ, and_true, fundamentalChamber_eq_interior] at hnot
      exact ⟨mem_tableBoundary_iff.mpr ⟨(mem_tableTangentBundle_iff.mp hT).1, hnot⟩, trivial⟩
    refine measure_mono_null hsub ?_
    simp only [μ₀, Measure.prod_prod, volume_tableBoundary N, zero_mul]
  refine le_antisymm (measure_mono (Set.inter_subset_inter_right _ hch_sub_T)) ?_
  have hsplit_T : E ∩ tableTangentBundle N ⊆
      (E ∩ (fundamentalChamber N ×ˢ Set.univ)) ∪
        (tableTangentBundle N \ (fundamentalChamber N ×ˢ Set.univ)) := by
    rintro W ⟨hWE, hWT⟩
    by_cases hWc : W ∈ fundamentalChamber N ×ˢ (Set.univ : Set (ConfigSpace N))
    · exact Or.inl ⟨hWE, hWc⟩
    · exact Or.inr ⟨hWT, hWc⟩
  exact (measure_mono hsplit_T).trans
    ((measure_union_le _ _).trans (by simp only [μ₀, hT_diff_null, add_zero]; exact le_rfl))

/-- Nonnegative duality identity:
$\int_{T\mathcal{Q}} \Phi \, d(T^t \# \Lambda) = \int_{T\mathcal{Q}} \Phi \, d\Lambda$. -/
theorem lintegral_weylFlow_liouvilleMeasure (N : ℕ) (t : ℝ)
    (Φ : ConfigSpace N × ConfigSpace N → ℝ≥0∞) :
    ∫⁻ Z, Φ Z ∂(Measure.map (weylFlow N t) (liouvilleMeasure N)) =
      ∫⁻ Z, Φ Z ∂(liouvilleMeasure N) := by
  rw [map_weylFlow_liouvilleMeasure N t]

/-- Real-valued duality identity:
$\langle T^t \# \Lambda, \Phi \rangle = \langle \Lambda, \Phi \rangle$. -/
theorem integral_weylFlow_liouvilleMeasure (N : ℕ) (t : ℝ)
    (Φ : ConfigSpace N × ConfigSpace N → ℝ) :
    ∫ Z, Φ Z ∂(Measure.map (weylFlow N t) (liouvilleMeasure N)) =
      ∫ Z, Φ Z ∂(liouvilleMeasure N) := by
  rw [map_weylFlow_liouvilleMeasure N t]

end

end Papers.arxiv_2311_00446
