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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2311_00446.WeylFlowLiouville

/-!
# Liouville and Canonical Ensemble Invariance on $T\mathcal{P}_r$ (`arXiv:2311.00446v1`, Section 4)

Formalizes the second half of Section 4, Theorem 1.2 (`\label{liouv}`, Eq. (8)),
and the unnormalized canonical ensemble invariance (Eq. (61)) of Mark Wilkinson's preprint
*Weyl Group Representation of Billiard Trajectories for One-dimensional Hard Sphere Dynamics*
(`arXiv:2311.00446v1`).

## Main declarations

* `hardSphereWeylFlow`, `hardSphereWeylFlow_eq_of_mem`,
  `hardSphereWeylFlow_isHardSphereBilliardFlow`: the conjugated Weyl billiard flow
  $\{T_r^t\}_{t \in \mathbb{R}}$ on $T\mathcal{P}_r$, proved to satisfy
  `IsHardSphereBilliardFlow N r`.
* `hardSphereBilliardFlow_ae_eq_weylFlow`: any momentum- and energy-conserving local billiard
  flow $\{S^t\}_{t \in \mathbb{R}}$ on $T\mathcal{P}_r$ ($r > 0$) agrees $\Lambda_r$-a.e. with
  `hardSphereWeylFlow N r t`.
* `map_hardSphereWeylFlow_liouvilleMeasure`, `map_hardSphereBilliardFlow_liouvilleMeasure`:
  Theorem 1.2 (`\label{liouv}`, Eq. (8): $S^t \# \Lambda_r = \Lambda_r$ on $T\mathcal{P}_r$ for
  $r > 0$).
* `canonicalDensity`, `canonicalEnsemble`, `map_hardSphereBilliardFlow_canonicalEnsemble`:
  invariance of the unnormalized canonical ensemble $\mu := E_\beta \Lambda_r$ (Eq. (61)).

## Source correspondence

* Section 4 / Section 1.1, Theorem 1.2 (`\label{liouv}`, Eq. (8)):
  `hardSphereWeylFlow_isHardSphereBilliardFlow`, `map_hardSphereWeylFlow_liouvilleMeasure`,
  `map_hardSphereBilliardFlow_liouvilleMeasure`.
* Section 4, Eq. (61): `canonicalDensity`, `canonicalEnsemble`,
  `map_hardSphereBilliardFlow_canonicalEnsemble`.

## Formalization Notes

* Uses the repaired shift $S_{2r}$ and bundle decomposition
  $T\mathcal{P}_r = \bigsqcup_{\pi \in \mathfrak{s}(N)} (\pi \circ S_{2r}, \pi)(T\mathcal{Q})$,
  and includes contact locality (`hardSphereIsLocalCollision`) required for $N \ge 3$ and flow
  collision-time coherence; see `Papers/arxiv_2311_00446/Errata.lean` and
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2311_00446

open scoped Topology ENNReal
open MeasureTheory

public section

/-- Full hard-sphere Weyl billiard flow $T_r^t : T\mathcal{P}_r \to T\mathcal{P}_r$ induced
by conjugating `weylFlow N t` across the $\mathfrak{s}(N)$ components
$(\pi \circ S_{2r}, \pi)(T\mathcal{Q})$. -/
noncomputable def hardSphereWeylFlow (N : ℕ) (r t : ℝ)
    (Z : ConfigSpace N × ConfigSpace N) : ConfigSpace N × ConfigSpace N :=
  ∑ π : Equiv.Perm (Fin N),
    Set.indicator
      ((fun W : ConfigSpace N × ConfigSpace N =>
        (permAction π (shiftMap N (2 * r) W.1), permAction π W.2)) '' tableTangentBundle N)
      (fun _ =>
        let W' := weylFlow N t
          (shiftMap N (-(2 * r)) (permAction π.symm Z.1), permAction π.symm Z.2)
        (permAction π (shiftMap N (2 * r) W'.1), permAction π W'.2))
      Z

/-- On the $\pi$-component of $T\mathcal{P}_r$ (for $r > 0$), `hardSphereWeylFlow N r t`
conjugates `weylFlow N t` by $(\pi \circ S_{2r}, \pi)$. -/
theorem hardSphereWeylFlow_eq_of_mem {N : ℕ} {r : ℝ} (hr : 0 < r) (t : ℝ)
    {π : Equiv.Perm (Fin N)} {W : ConfigSpace N × ConfigSpace N}
    (hW : W ∈ tableTangentBundle N) :
    hardSphereWeylFlow N r t (permAction π (shiftMap N (2 * r) W.1), permAction π W.2) =
      (permAction π (shiftMap N (2 * r) (weylFlow N t W).1),
       permAction π (weylFlow N t W).2) := by
  let Z := (permAction π (shiftMap N (2 * r) W.1), permAction π W.2)
  have hmemπ : Z ∈ (fun U : ConfigSpace N × ConfigSpace N =>
      (permAction π (shiftMap N (2 * r) U.1), permAction π U.2)) '' tableTangentBundle N :=
    ⟨W, hW, rfl⟩
  rw [hardSphereWeylFlow]
  refine (Finset.sum_eq_single_of_mem π (Finset.mem_univ π) fun σ _ hne => ?_).trans ?_
  · have hnot : Z ∉ (fun U : ConfigSpace N × ConfigSpace N =>
        (permAction σ (shiftMap N (2 * r) U.1), permAction σ U.2)) '' tableTangentBundle N := by
      rintro ⟨U₁, hU₁, hEq⟩
      have hX : permAction σ (shiftMap N (2 * r) U₁.1) = permAction π (shiftMap N (2 * r) W.1) :=
        congrArg Prod.fst hEq
      have hdisj := pairwiseDisjoint_perm_shift_fundamentalTable hr hne
      have hx1 : permAction σ (shiftMap N (2 * r) U₁.1) ∈
          (permAction σ ∘ shiftMap N (2 * r)) '' fundamentalTable N :=
        ⟨U₁.1, (mem_tableTangentBundle_iff.mp hU₁).1, rfl⟩
      have hx0 : permAction π (shiftMap N (2 * r) W.1) ∈
          (permAction π ∘ shiftMap N (2 * r)) '' fundamentalTable N :=
        ⟨W.1, (mem_tableTangentBundle_iff.mp hW).1, rfl⟩
      rw [hX] at hx1
      exact Set.disjoint_left.mp hdisj hx1 hx0
    exact Set.indicator_of_notMem hnot _
  · rw [Set.indicator_of_mem hmemπ]
    have hZ_simp : (shiftMap N (-(2 * r)) (permAction π.symm Z.1), permAction π.symm Z.2) = W := by
      ext k <;> simp [Z]
    dsimp only
    rw [hZ_simp]

/-- For $r > 0$, `{hardSphereWeylFlow N r t}` is a momentum- and energy-conserving local billiard
flow on $T\mathcal{P}_r$. -/
theorem hardSphereWeylFlow_isHardSphereBilliardFlow {N : ℕ} {r : ℝ} (hr : 0 < r) :
    IsHardSphereBilliardFlow N r (hardSphereWeylFlow N r) := by
  have hWFlow := (isBilliardFlow_def N (weylFlow N)).mp (weylFlow_isBilliardFlow N)
  rw [isHardSphereBilliardFlow_def]
  refine ⟨fun t Z hZ => ?_, fun Z₀ hZ₀ => ?_⟩
  · rw [hardSphereTangentBundle_eq_iUnion_perm hr, Set.mem_iUnion] at hZ ⊢
    rcases hZ with ⟨π, W, hW, rfl⟩
    refine ⟨π, weylFlow N t W, hWFlow.1 t W hW, ?_⟩
    exact (hardSphereWeylFlow_eq_of_mem hr t hW).symm
  · rw [hardSphereTangentBundle_eq_iUnion_perm hr, Set.mem_iUnion] at hZ₀
    rcases hZ₀ with ⟨π, W₀, hW₀, rfl⟩
    obtain ⟨X, hX, hmom, hloc, hinit, F, hFfin, hFsub, hWF⟩ := hWFlow.2 W₀ hW₀
    have hLR := ((isBilliardTrajectory_def N X).mp hX).2.1
    have hQ := ((isBilliardTrajectory_def N X).mp hX).2.2.1
    let Y : ℝ → ConfigSpace N := fun s => permAction π (shiftMap N (2 * r) (X s))
    refine ⟨Y, perm_shift_isBilliardTrajectory hr π hX,
      perm_shift_conservesMomentumAndEnergy r π hLR hmom,
      perm_shift_isLocalCollision hr π hX hloc, ?_, F, hFfin, ?_, ?_⟩
    · intro hG
      rcases mem_hardSphereGoodInitialData_iff.mp hG with ⟨σ, W₁, hW₁, hEq⟩
      have hσ : σ = π := by
        by_contra hne
        have hdisj := pairwiseDisjoint_perm_shift_fundamentalTable hr hne
        have hx1 : permAction σ (shiftMap N (2 * r) W₁.1) ∈
            (permAction σ ∘ shiftMap N (2 * r)) '' fundamentalTable N :=
          ⟨W₁.1, (mem_tableTangentBundle_iff.mp
            (goodInitialData_subset_tableTangentBundle N hW₁)).1, rfl⟩
        have hx0 : permAction π (shiftMap N (2 * r) W₀.1) ∈
            (permAction π ∘ shiftMap N (2 * r)) '' fundamentalTable N :=
          ⟨W₀.1, (mem_tableTangentBundle_iff.mp hW₀).1, rfl⟩
        have hX_eq : permAction σ (shiftMap N (2 * r) W₁.1) =
            permAction π (shiftMap N (2 * r) W₀.1) := congrArg Prod.fst hEq
        rw [hX_eq] at hx1
        exact Set.disjoint_left.mp hdisj hx1 hx0
      subst hσ
      have hW_eq : W₁ = W₀ := by
        ext k
        · have h1 := congrArg (fun p : ConfigSpace N × ConfigSpace N =>
            shiftMap N (-(2 * r)) (permAction σ.symm p.1) k) hEq
          simpa using h1
        · have h2 := congrArg (fun p : ConfigSpace N × ConfigSpace N =>
            permAction σ.symm p.2 k) hEq
          simpa using h2
      subst hW_eq
      obtain ⟨hX0, hV0⟩ := hinit hW₁
      exact ⟨by simp [Y, hX0], by rw [perm_shift_velocityMap r σ hLR 0, hV0]⟩
    · rw [perm_shift_hardSphereCollisionTimes_eq hr π hQ]
      exact hFsub
    · intro t htF
      rw [hardSphereWeylFlow_eq_of_mem hr t hW₀, hWF t htF, perm_shift_velocityMap r π hLR t]

private theorem measurable_hardSphereWeylFlow (N : ℕ) (r t : ℝ) :
    Measurable (hardSphereWeylFlow N r t) := by
  let ψ : Equiv.Perm (Fin N) → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N :=
    fun π W => (permAction π (shiftMap N (2 * r) W.1), permAction π W.2)
  let ψinv : Equiv.Perm (Fin N) → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N :=
    fun π Z => (shiftMap N (-(2 * r)) (permAction π.symm Z.1), permAction π.symm Z.2)
  have hψ_meas : ∀ π, Measurable (ψ π) := fun π =>
    (((continuous_permAction π).measurable.comp
      ((continuous_shiftMap N _).measurable.comp measurable_fst)).prodMk
      ((continuous_permAction π).measurable.comp measurable_snd))
  have hψinv_meas : ∀ π, Measurable (ψinv π) := fun π =>
    (((continuous_shiftMap N _).measurable.comp
      ((continuous_permAction π.symm).measurable.comp measurable_fst)).prodMk
      ((continuous_permAction π.symm).measurable.comp measurable_snd))
  have hpiece_meas : ∀ π : Equiv.Perm (Fin N),
      MeasurableSet (ψ π '' tableTangentBundle N) := by
    intro π
    have heq : ψ π '' tableTangentBundle N = ψinv π ⁻¹' tableTangentBundle N := by
      ext Z
      simp only [Set.mem_image, Set.mem_preimage, ψ, ψinv]
      constructor
      · rintro ⟨W, hW, rfl⟩
        have h1 :
            (shiftMap N (-(2 * r)) (permAction π.symm (permAction π (shiftMap N (2 * r) W.1))),
              permAction π.symm (permAction π W.2)) = W := by ext k <;> simp
        rwa [h1]
      · intro hZ
        refine ⟨ψinv π Z, hZ, ?_⟩
        ext k <;> simp [ψinv]
    rw [heq]
    exact (measurableSet_tableTangentBundle N).preimage (hψinv_meas π)
  unfold hardSphereWeylFlow
  refine Finset.measurable_sum Finset.univ fun π _ => ?_
  refine Measurable.indicator ?_ (hpiece_meas π)
  exact (hψ_meas π).comp ((measurable_weylFlow N t).comp (hψinv_meas π))

private def hardSphereCollisionSlice (N : ℕ) (r t : ℝ) :
    Set (ConfigSpace N × ConfigSpace N) :=
  ⋃ π : Equiv.Perm (Fin N),
    {Z | t ∈ discontinuitySet N
      (shiftMap N (-(2 * r)) (permAction π.symm Z.1), permAction π.symm Z.2)}

private theorem hardSphereLiouvilleMeasure_collisionSlice_eq_zero
    (N : ℕ) (r t : ℝ) :
    hardSphereLiouvilleMeasure N r (hardSphereCollisionSlice N r t) = 0 := by
  rw [hardSphereLiouvilleMeasure_def,
    Measure.restrict_apply' (measurableSet_hardSphereTangentBundle N r)]
  have hsub : hardSphereCollisionSlice N r t ∩ hardSphereTangentBundle N r ⊆
      hardSphereCollisionSlice N r t := Set.inter_subset_left
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun π => ?_
  let f : ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N :=
    fun Z => (shiftMap N (-(2 * r)) (permAction π.symm Z.1) + t • permAction π.symm Z.2,
      permAction π.symm Z.2)
  have hf_eq : f = (fun W : ConfigSpace N × ConfigSpace N => (W.1 + t • W.2, W.2)) ∘
      (fun Z : ConfigSpace N × ConfigSpace N =>
        (shiftMap N (-(2 * r)) (permAction π.symm Z.1), permAction π.symm Z.2)) := by
    funext Z; rfl
  have hf_mp : MeasurePreserving f (volume.prod volume) (volume.prod volume) := by
    rw [hf_eq]
    exact (measurePreserving_shear N t).comp
      (((measurePreserving_shiftMap N (-(2 * r))).comp
        (measurePreserving_permAction π.symm)).prod (measurePreserving_permAction π.symm))
  have hpre : {Z | t ∈ discontinuitySet N
      (shiftMap N (-(2 * r)) (permAction π.symm Z.1), permAction π.symm Z.2)} =
      f ⁻¹' (hyperplanePencil N ×ˢ Set.univ) := by
    ext Z
    simp [f, discontinuitySet_def]
  rw [hpre, hf_mp.measure_preimage
    ((measurableSet_hyperplanePencil N).prod MeasurableSet.univ).nullMeasurableSet]
  simp [Measure.prod_prod, volume_hyperplanePencil N]

/-- Any momentum- and energy-conserving local billiard flow $\{S^t\}_{t \in \mathbb{R}}$ on
$T\mathcal{P}_r$ ($r > 0$) agrees $\Lambda_r$-a.e. with `hardSphereWeylFlow N r t`. -/
theorem hardSphereBilliardFlow_ae_eq_weylFlow {N : ℕ} {r : ℝ} (hr : 0 < r)
    {S : ℝ → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N}
    (hS : IsHardSphereBilliardFlow N r S) (t : ℝ) :
    S t =ᵐ[hardSphereLiouvilleMeasure N r] hardSphereWeylFlow N r t := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {Z | ¬ S t Z = hardSphereWeylFlow N r t Z} ⊆
      (hardSphereGoodInitialData N r)ᶜ ∪ hardSphereCollisionSlice N r t := by
    intro Z hne
    by_cases hG : Z ∈ hardSphereGoodInitialData N r
    · right
      have hG' := mem_hardSphereGoodInitialData_iff.mp hG
      rcases hG' with ⟨π, W₀, hW₀, rfl⟩
      have hW₀_eq : (shiftMap N (-(2 * r)) (permAction π.symm
          (permAction π (shiftMap N (2 * r) W₀.1))),
          permAction π.symm (permAction π W₀.2)) = W₀ := by
        ext k <;> simp
      by_contra hnot_slice
      have ht_not_D : t ∉ discontinuitySet N W₀ := by
        intro htD
        apply hnot_slice
        rw [hardSphereCollisionSlice, Set.mem_iUnion]
        refine ⟨π, ?_⟩
        dsimp only [Set.mem_ofPred_eq]
        rwa [hW₀_eq]
      apply hne
      obtain ⟨X, hX, hmom, hloc, hinit, F, _, hFsub, hSF⟩ :=
        ((isHardSphereBilliardFlow_def N r S).mp hS).2 _
          (hardSphereGoodInitialData_subset_hardSphereTangentBundle hr hG)
      obtain ⟨hX0, hV0⟩ := hinit hG
      have hXeq : X = hardSphereWeylTrajectory N r
          (permAction π (shiftMap N (2 * r) W₀.1), permAction π W₀.2) :=
        hardSphereBilliardTrajectory_unique hr hG hX hmom hloc hX0 hV0
      have hT := goodInitialData_subset_tableTangentBundle N hW₀
      have hX_formula : ∀ s : ℝ,
          X s = permAction π (shiftMap N (2 * r) (weylTrajectory N W₀ s)) := fun s => by
        rw [hXeq, hardSphereWeylTrajectory_eq_of_mem hr hT s]
      have ht_not_F : t ∉ F := by
        intro htF
        have htC := hFsub htF
        rw [mem_hardSphereCollisionTimes_iff] at htC
        rcases mem_hardSphereBoundary_iff.mp htC with ⟨_, a, b, hab, heq2r⟩
        rw [hX_formula t] at heq2r
        simp only [permAction_apply, shiftMap_apply] at heq2r
        let ia := π.symm a
        let ib := π.symm b
        have hiab : ia ≠ ib := π.symm.injective.ne hab
        have hmon := mem_fundamentalTable_iff.mp
          (((isBilliardTrajectory_def N (weylTrajectory N W₀)).mp
            (weylTrajectory_isBilliardTrajectory hW₀)).2.2.1 t)
        have hpair : ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧
            weylTrajectory N W₀ t j₁ = weylTrajectory N W₀ t j₂ := by
          have hadj : ∀ x y : Fin N, x < y →
              |weylTrajectory N W₀ t x + ((x : ℕ) + 1 : ℝ) * (2 * r) -
                (weylTrajectory N W₀ t y + ((y : ℕ) + 1 : ℝ) * (2 * r))| = 2 * r →
              weylTrajectory N W₀ t x = weylTrajectory N W₀ t y := by
            intro x y hxy hdist
            have hle := hmon (le_of_lt hxy)
            have hx_succ : (x : ℕ) + 1 = (y : ℕ) := by
              by_contra hne_s
              have hgt2 : (x : ℕ) + 1 < (y : ℕ) := by omega
              have hgt_r : ((x : ℕ) + 2 : ℝ) ≤ (y : ℕ) := by exact_mod_cast hgt2
              have habs := neg_le_of_abs_le hdist.le
              nlinarith [hr]
            have hy_r : ((y : ℕ) : ℝ) = (x : ℕ) + 1 := by exact_mod_cast hx_succ.symm
            have hneg :
                weylTrajectory N W₀ t x + ((x : ℕ) + 1 : ℝ) * (2 * r) -
                  (weylTrajectory N W₀ t y + ((y : ℕ) + 1 : ℝ) * (2 * r)) < 0 := by
              nlinarith [hr]
            rw [abs_of_neg hneg, hy_r] at hdist
            linarith
          rcases lt_or_gt_of_ne hiab with hlt | hgt
          · exact ⟨ia, ib, hiab, hadj ia ib hlt heq2r⟩
          · refine ⟨ib, ia, hiab.symm, hadj ib ia hgt ?_⟩
            rwa [abs_sub_comm]
        rcases hpair with ⟨j₁, j₂, hjne, hweyl_eq⟩
        have htc : t ∈ collisionTimes N (weylTrajectory N W₀) := by
          rw [mem_collisionTimes_iff]
          refine mem_tableBoundary_iff.mpr ⟨((isBilliardTrajectory_def N (weylTrajectory N W₀)).mp
            (weylTrajectory_isBilliardTrajectory hW₀)).2.2.1 t, fun hint => ?_⟩
          rw [interior_fundamentalTable, Set.mem_ofPred_eq] at hint
          exact hjne (hint.injective hweyl_eq)
        rw [collisionTimes_weylTrajectory_eq hW₀] at htc
        exact ht_not_D htc
      rw [hSF t ht_not_F, hardSphereWeylFlow_eq_of_mem hr t hT,
        weylFlow_eq_of_notMem hW₀ ht_not_D]
      ext1
      · dsimp only
        exact hX_formula t
      · dsimp only
        let gπ : ConfigSpace N ≃ₗᵢ[ℝ] ConfigSpace N :=
          weylAction N (permMulEquivWeylGroupA N π)
        have hgπ_eq : ∀ Y : ConfigSpace N, permAction π Y = gπ Y := fun Y => by
          simp [gπ, weylAction_perm]
        let cShift : ConfigSpace N := (2 * r) • (∑ i : Fin N, ((i : ℝ) + 1) • basisVec N i)
        have hX_lin : X = fun s => gπ (weylTrajectory N W₀ s + cShift) := by
          funext s
          rw [hX_formula s, hgπ_eq]
          congr 1
          ext k
          simp [cShift, shiftMap_apply]
          ring
        have hLR := ((isLeftRightDiff_def (weylTrajectory N W₀)).mp
          ((isBilliardTrajectory_def N (weylTrajectory N W₀)).mp
            (weylTrajectory_isBilliardTrajectory hW₀)).2.1 t).1
        rcases hLR with ⟨vL, hvL⟩
        have hvL_eq : velocityMap (weylTrajectory N W₀) t = vL :=
          velocityMap_eq_of_hasDerivWithinAt hvL
        have hvL1 :
            HasDerivWithinAt (fun s => weylTrajectory N W₀ s + cShift) vL (Set.Iic t) t := by
          simpa using hvL.add_const cShift
        have hvL2 : HasDerivWithinAt X (gπ vL) (Set.Iic t) t := by
          rw [hX_lin]
          exact HasFDerivAt.comp_hasDerivWithinAt t gπ.toContinuousLinearMap.hasFDerivAt hvL1
        rw [velocityMap_eq_of_hasDerivWithinAt hvL2, hvL_eq, ← hgπ_eq]
    · exact Or.inl hG
  refine measure_mono_null hsub ?_
  exact measure_union_null (hardSphereLiouvilleMeasure_compl_hardSphereGoodInitialData hr)
    (hardSphereLiouvilleMeasure_collisionSlice_eq_zero N r t)

/-- Invariance of $\Lambda_r = \mathscr{L} \mres T\mathcal{P}_r$ under `hardSphereWeylFlow N r t`
for $r > 0$. -/
theorem map_hardSphereWeylFlow_liouvilleMeasure {N : ℕ} {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Measure.map (hardSphereWeylFlow N r t) (hardSphereLiouvilleMeasure N r) =
      hardSphereLiouvilleMeasure N r := by
  let ψ : Equiv.Perm (Fin N) → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N :=
    fun π W => (permAction π (shiftMap N (2 * r) W.1), permAction π W.2)
  let ψinv : Equiv.Perm (Fin N) → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N :=
    fun π Z => (shiftMap N (-(2 * r)) (permAction π.symm Z.1), permAction π.symm Z.2)
  let μ₀ : Measure (ConfigSpace N × ConfigSpace N) := volume.prod volume
  have hψinv_mp : ∀ π, MeasurePreserving (ψinv π) μ₀ μ₀ := fun π =>
    ((measurePreserving_shiftMap N (-(2 * r))).comp
      (measurePreserving_permAction π.symm)).prod (measurePreserving_permAction π.symm)
  have hψ_meas : ∀ π, Measurable (ψ π) := fun π =>
    (((continuous_permAction π).measurable.comp
      ((continuous_shiftMap N _).measurable.comp measurable_fst)).prodMk
      ((continuous_permAction π).measurable.comp measurable_snd))
  have hψinv_meas : ∀ π, Measurable (ψinv π) := fun π =>
    (((continuous_shiftMap N _).measurable.comp
      ((continuous_permAction π.symm).measurable.comp measurable_fst)).prodMk
      ((continuous_permAction π.symm).measurable.comp measurable_snd))
  have hpiece_eq : ∀ π : Equiv.Perm (Fin N),
      ψ π '' tableTangentBundle N = ψinv π ⁻¹' tableTangentBundle N := by
    intro π
    ext Z
    simp only [Set.mem_image, Set.mem_preimage, ψ, ψinv]
    constructor
    · rintro ⟨W, hW, rfl⟩
      have h1 : (shiftMap N (-(2 * r)) (permAction π.symm (permAction π (shiftMap N (2 * r) W.1))),
          permAction π.symm (permAction π W.2)) = W := by
        ext k <;> simp
      rwa [h1]
    · intro hZ
      refine ⟨ψinv π Z, hZ, ?_⟩
      ext k <;> simp [ψinv]
  have hpiece_meas : ∀ π : Equiv.Perm (Fin N), MeasurableSet (ψ π '' tableTangentBundle N) := by
    intro π
    rw [hpiece_eq π]
    exact (measurableSet_tableTangentBundle N).preimage (hψinv_meas π)
  have hpiece_disj : Pairwise fun π₁ π₂ : Equiv.Perm (Fin N) =>
      Disjoint (ψ π₁ '' tableTangentBundle N) (ψ π₂ '' tableTangentBundle N) := by
    intro π₁ π₂ hne
    rw [Set.disjoint_left]
    rintro Z ⟨W₁, hW₁, rfl⟩ ⟨W₂, hW₂, hEq⟩
    have hX : permAction π₁ (shiftMap N (2 * r) W₁.1) = permAction π₂ (shiftMap N (2 * r) W₂.1) :=
      congrArg Prod.fst hEq.symm
    have hdisj := pairwiseDisjoint_perm_shift_fundamentalTable hr hne
    have hx1 : permAction π₁ (shiftMap N (2 * r) W₁.1) ∈
        (permAction π₁ ∘ shiftMap N (2 * r)) '' fundamentalTable N :=
      ⟨W₁.1, (mem_tableTangentBundle_iff.mp hW₁).1, rfl⟩
    have hx2 : permAction π₂ (shiftMap N (2 * r) W₂.1) ∈
        (permAction π₂ ∘ shiftMap N (2 * r)) '' fundamentalTable N :=
      ⟨W₂.1, (mem_tableTangentBundle_iff.mp hW₂).1, rfl⟩
    rw [hX] at hx1
    exact Set.disjoint_left.mp hdisj hx1 hx2
  have hsum_meas : hardSphereLiouvilleMeasure N r =
      Measure.sum fun π : Equiv.Perm (Fin N) => Measure.map (ψ π) (liouvilleMeasure N) := by
    refine Measure.ext fun E hE => ?_
    rw [hardSphereLiouvilleMeasure_def, Measure.restrict_apply hE,
      hardSphereTangentBundle_eq_iUnion_perm hr, Set.inter_iUnion,
      measure_iUnion (fun π₁ π₂ hne => (hpiece_disj hne).mono Set.inter_subset_right
        Set.inter_subset_right) (fun π => hE.inter (hpiece_meas π)),
      Measure.sum_apply _ hE]
    refine tsum_congr fun π => ?_
    rw [Measure.map_apply (hψ_meas π) hE, liouvilleMeasure_def,
      Measure.restrict_apply ((hψ_meas π) hE)]
    have hpre_eq : ψinv π ⁻¹' (ψ π ⁻¹' E ∩ tableTangentBundle N) =
        E ∩ (ψ π '' tableTangentBundle N) := by
      ext W
      simp only [Set.mem_inter_iff, Set.mem_preimage, hpiece_eq π]
      have h2 : ψ π (ψinv π W) = W := by ext k <;> simp [ψ, ψinv]
      rw [h2]
    rw [← (hψinv_mp π).measure_preimage
      ((hψ_meas π hE).inter (measurableSet_tableTangentBundle N)).nullMeasurableSet, hpre_eq]
  have hflow_meas := measurable_hardSphereWeylFlow N r t
  rw [hsum_meas, Measure.map_sum hflow_meas.aemeasurable]
  congr 1
  funext π
  rw [Measure.map_map hflow_meas (hψ_meas π)]
  have hae : hardSphereWeylFlow N r t ∘ ψ π =ᵐ[liouvilleMeasure N] ψ π ∘ weylFlow N t := by
    rw [Filter.EventuallyEq, liouvilleMeasure_def,
      ae_restrict_iff' (measurableSet_tableTangentBundle N)]
    exact Filter.Eventually.of_forall fun W hW => hardSphereWeylFlow_eq_of_mem hr t hW
  rw [Measure.map_congr hae, ← Measure.map_map (hψ_meas π) (measurable_weylFlow N t),
    map_weylFlow_liouvilleMeasure N t]

/-- For $r > 0$, any momentum- and energy-conserving local billiard flow
$\{S^t\}_{t \in \mathbb{R}}$ on $T\mathcal{P}_r$ admits the Liouville measure
$\Lambda_r = \mathscr{L} \mres T\mathcal{P}_r$ as an invariant measure:
$S^t \# \Lambda_r = \Lambda_r$ for all $t \in \mathbb{R}$. -/
theorem map_hardSphereBilliardFlow_liouvilleMeasure {N : ℕ} {r : ℝ} (hr : 0 < r)
    {S : ℝ → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N}
    (hS : IsHardSphereBilliardFlow N r S) (t : ℝ) :
    Measure.map (S t) (hardSphereLiouvilleMeasure N r) = hardSphereLiouvilleMeasure N r := by
  rw [Measure.map_congr (hardSphereBilliardFlow_ae_eq_weylFlow hr hS t),
    map_hardSphereWeylFlow_liouvilleMeasure hr t]

/-- The unnormalized canonical ensemble density
$E_\beta(X, V) := \exp(-\beta \sum_{i=1}^N |v_i|^2)$. -/
noncomputable def canonicalDensity (N : ℕ) (β : ℝ)
    (Z : ConfigSpace N × ConfigSpace N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * ‖Z.2‖ ^ 2))

theorem canonicalDensity_def (N : ℕ) (β : ℝ) (Z : ConfigSpace N × ConfigSpace N) :
    canonicalDensity N β Z = ENNReal.ofReal (Real.exp (-β * ‖Z.2‖ ^ 2)) := by
  rfl

theorem measurable_canonicalDensity (N : ℕ) (β : ℝ) : Measurable (canonicalDensity N β) := by
  unfold canonicalDensity
  exact ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp
      (measurable_const.mul ((continuous_norm.comp continuous_snd).measurable.pow_const 2)))

/-- The unnormalized canonical ensemble $\mu := E_\beta \Lambda_r$ on $T\mathcal{P}_r$. -/
noncomputable def canonicalEnsemble (N : ℕ) (r β : ℝ) :
    Measure (ConfigSpace N × ConfigSpace N) :=
  (hardSphereLiouvilleMeasure N r).withDensity (canonicalDensity N β)

theorem canonicalEnsemble_def (N : ℕ) (r β : ℝ) :
    canonicalEnsemble N r β =
      (hardSphereLiouvilleMeasure N r).withDensity (canonicalDensity N β) := by
  rfl

/-- For $r > 0$ and $\beta \in \mathbb{R}$, the canonical ensemble $\mu = E_\beta \Lambda_r$ is
invariant under any momentum- and energy-conserving local billiard flow $\{S^t\}_{t \in \mathbb{R}}$
on $T\mathcal{P}_r$. -/
theorem map_hardSphereBilliardFlow_canonicalEnsemble {N : ℕ} {r : ℝ} (hr : 0 < r) (β : ℝ)
    {S : ℝ → ConfigSpace N × ConfigSpace N → ConfigSpace N × ConfigSpace N}
    (hS : IsHardSphereBilliardFlow N r S) (t : ℝ) :
    Measure.map (S t) (canonicalEnsemble N r β) = canonicalEnsemble N r β := by
  have hae_flow : S t =ᵐ[canonicalEnsemble N r β] hardSphereWeylFlow N r t :=
    (withDensity_absolutelyContinuous _ _).ae_eq (hardSphereBilliardFlow_ae_eq_weylFlow hr hS t)
  rw [Measure.map_congr hae_flow]
  have hnorm_ae :
      (fun Z => canonicalDensity N β (hardSphereWeylFlow N r t Z))
        =ᵐ[hardSphereLiouvilleMeasure N r] canonicalDensity N β := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub :
        {Z | ¬ canonicalDensity N β (hardSphereWeylFlow N r t Z) = canonicalDensity N β Z} ⊆
          (hardSphereGoodInitialData N r)ᶜ ∪ hardSphereCollisionSlice N r t := by
      intro Z hne
      by_cases hG : Z ∈ hardSphereGoodInitialData N r
      · right
        have hG' := mem_hardSphereGoodInitialData_iff.mp hG
        rcases hG' with ⟨π, W₀, hW₀, rfl⟩
        have hW₀_eq : (shiftMap N (-(2 * r)) (permAction π.symm
            (permAction π (shiftMap N (2 * r) W₀.1))),
            permAction π.symm (permAction π W₀.2)) = W₀ := by
          ext k <;> simp
        by_contra hnot_slice
        have ht_not_D : t ∉ discontinuitySet N W₀ := by
          intro htD
          apply hnot_slice
          rw [hardSphereCollisionSlice, Set.mem_iUnion]
          refine ⟨π, ?_⟩
          dsimp only [Set.mem_ofPred_eq]
          rwa [hW₀_eq]
        apply hne
        have hT := goodInitialData_subset_tableTangentBundle N hW₀
        rw [hardSphereWeylFlow_eq_of_mem hr t hT, weylFlow_eq_of_notMem hW₀ ht_not_D]
        have hmom := weylTrajectory_conservesMomentumAndEnergy hW₀
        rw [conservesMomentumAndEnergy_def] at hmom
        have hev : ‖velocityMap (weylTrajectory N W₀) t‖ ^ 2 = ‖W₀.2‖ ^ 2 := by
          simpa [(weylTrajectory_initial hW₀).2] using (hmom t).2
        let gπ : ConfigSpace N ≃ₗᵢ[ℝ] ConfigSpace N :=
          weylAction N (permMulEquivWeylGroupA N π)
        have hgπ_eq : ∀ Y : ConfigSpace N, permAction π Y = gπ Y := fun Y => by
          simp [gπ, weylAction_perm]
        simp only [canonicalDensity, hgπ_eq, gπ.norm_map, hev]
      · exact Or.inl hG
    refine measure_mono_null hsub ?_
    exact measure_union_null (hardSphereLiouvilleMeasure_compl_hardSphereGoodInitialData hr)
      (hardSphereLiouvilleMeasure_collisionSlice_eq_zero N r t)
  have hflow_meas := measurable_hardSphereWeylFlow N r t
  refine Measure.ext fun E hE => ?_
  rw [canonicalEnsemble_def, Measure.map_apply hflow_meas hE,
    withDensity_apply _ (hflow_meas hE), withDensity_apply _ hE,
    ← lintegral_indicator (hflow_meas hE), ← lintegral_indicator hE]
  have hind_ae :
      (hardSphereWeylFlow N r t ⁻¹' E).indicator (canonicalDensity N β)
        =ᵐ[hardSphereLiouvilleMeasure N r]
          fun Z => E.indicator (canonicalDensity N β) (hardSphereWeylFlow N r t Z) := by
    filter_upwards [hnorm_ae] with Z hZ
    by_cases hZE : hardSphereWeylFlow N r t Z ∈ E
    · simp [hZE, hZ]
    · simp [hZE]
  rw [lintegral_congr_ae hind_ae,
    ← lintegral_map (Measurable.indicator (measurable_canonicalDensity N β) hE) hflow_meas,
    map_hardSphereWeylFlow_liouvilleMeasure hr t]

end

end Papers.arxiv_2311_00446
