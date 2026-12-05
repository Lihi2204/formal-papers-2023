module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.PartitionOfUnity
public import PaperLib.Topology.FixedPoint.EquivariantRetract.ArensEells
public import PaperLib.Topology.FixedPoint.EquivariantRetract.RightShift
public import Papers.arxiv_2307_06012.EquivariantRetractDefs

/-!
# Dugundji Extension, Antonian–Mardešić Characterization, and Equivariant Homotopy Extension

Self-contained proofs for `arXiv:2307.06012` replacing the removed
`PaperLib.Topology.EquivariantRetract.Extension` module:

* `dugundji_extension_space`: Dugundji's extension theorem for continuous maps from closed subsets
  of metrizable spaces into real normed spaces.
* `isEquivariantAE_rightShiftSpace`, `isEquivariantANR_rightShiftSpace_open`: every right-shift
  space `RightShiftSpace G E` (for compact `G` and real normed space `E`) is a `G`-AE, and every
  open `G`-invariant subset of `RightShiftSpace G E` is a `G`-ANR.
* `TopologicalSpace.IsEquivariantANR.isEquivariantANE`,
  `TopologicalSpace.IsEquivariantANR.exists_extension`: Antonian–Mardešić characterization
  (every `G`-ANR for a compact group `G` is a `G`-ANE).
* `IsOpen.isEquivariantANR_subMulAction`, `TopologicalSpace.IsEquivariantANR.of_equivariantRetract`:
  stability of `G`-ANR under open invariant subspaces and equivariant retracts.
* `TopologicalSpace.IsEquivariantANR.exists_equivariantHomotopy_restrict`: equivariant homotopy
  extension to an open invariant neighborhood (Theorem 1).
-/

@[expose] public section

open Filter Metric MulAction OptimalTransport PaperLib PaperLib.MulAction
  PaperLib.OptimalTransport PaperLib.TopologicalSpace Set TopologicalSpace Topology
open scoped BigOperators

noncomputable section

universe u v

/-! ### 1. Dugundji Extension Theorem for Metrizable Spaces -/

section Dugundji

variable {Z E : Type*} [TopologicalSpace Z] [MetrizableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dugundji's extension theorem: any continuous map `f : s → E` from a closed subset `s` of a
metrizable space `Z` into a real normed space `E` extends to a continuous map `F : Z → E` whose
values lie in `convexHull ℝ (Set.range f)` whenever `s` is nonempty. -/
theorem dugundji_extension_space {s : Set Z} (hs : IsClosed s) (f : C(s, E)) :
    ∃ F : C(Z, E),
      F.comp ⟨Subtype.val, continuous_subtype_val⟩ = f ∧
      (s.Nonempty → Set.range F ⊆ convexHull ℝ (Set.range f)) := by
  classical
  by_cases hne : s.Nonempty
  · let _ : MetricSpace Z := metrizableSpaceMetric Z
    -- Cover the open complement `W = sᶜ` by balls of radius `infDist x s / 3`.
    let W : Set Z := sᶜ
    have hW_open : IsOpen W := hs.isOpen_compl
    have hpos : ∀ x : W, 0 < Metric.infDist x.1 s := fun x ↦
      (hs.notMem_iff_infDist_pos hne).mp x.2
    let U : W → Set W := fun x ↦
      Subtype.val ⁻¹' Metric.ball x.1 (Metric.infDist x.1 s / 3)
    have hU_open : ∀ x : W, IsOpen (U x) := fun x ↦
      Metric.isOpen_ball.preimage continuous_subtype_val
    have hU_cover : (Set.univ : Set W) ⊆ ⋃ x : W, U x := by
      intro w _
      exact Set.mem_iUnion.mpr ⟨w, Metric.mem_ball_self (by linarith [hpos w])⟩
    obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU_open hU_cover
    -- Choose an approximate nearest point `a x ∈ s` for each `x : W`.
    have happrox : ∀ x : W, ∃ a : s, dist x.1 a.1 < 2 * Metric.infDist x.1 s := fun x ↦ by
      have hlt : Metric.infDist x.1 s < 2 * Metric.infDist x.1 s := by linarith [hpos x]
      obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).mp hlt
      exact ⟨⟨y, hy⟩, hxy⟩
    choose a ha using happrox
    -- Define the Dugundji extension `Ffun : Z → E`.
    let Ffun : Z → E := fun z ↦
      if hz : z ∈ s then f ⟨z, hz⟩ else ∑ᶠ x : W, ρ x ⟨z, hz⟩ • f (a x)
    have hF_mem : ∀ z : Z, Ffun z ∈ convexHull ℝ (Set.range f) := by
      intro z
      by_cases hz : z ∈ s
      · simp only [Ffun, dite_eq_left hz]
        exact subset_convexHull ℝ (Set.range f) ⟨⟨z, hz⟩, rfl⟩
      · simp only [Ffun, dite_eq_right hz]
        let w : W := ⟨z, hz⟩
        rw [← ρ.sum_finsupport_smul_eq_finsum (x₀ := w) (fun x _ ↦ f (a x))]
        exact convex_convexHull ℝ (Set.range f) |>.sum_mem
          (fun x _ ↦ ρ.nonneg x w)
          (ρ.sum_finsupport (Set.mem_univ w))
          (fun x _ ↦ subset_convexHull ℝ (Set.range f) ⟨a x, rfl⟩)
    have hF_cont : Continuous Ffun := by
      rw [continuous_iff_continuousAt]
      intro z₀
      by_cases hz₀ : z₀ ∈ s
      · -- Continuity at a point `z₀ ∈ s`.
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hf_cont : ContinuousAt f ⟨z₀, hz₀⟩ := f.continuous.continuousAt
        rw [Metric.continuousAt_iff] at hf_cont
        obtain ⟨δ, hδ, hδf⟩ := hf_cont ε hε
        refine ⟨δ / 5, by linarith, fun z hz ↦ ?_⟩
        by_cases hz_mem : z ∈ s
        · simp only [Ffun, dite_eq_left hz_mem, dite_eq_left hz₀]
          have hdist : dist (⟨z, hz_mem⟩ : s) ⟨z₀, hz₀⟩ < δ := by
            change dist z z₀ < δ
            linarith
          exact hδf hdist
        · simp only [Ffun, dite_eq_right hz_mem, dite_eq_left hz₀]
          let w : W := ⟨z, hz_mem⟩
          rw [← ρ.sum_finsupport_smul_eq_finsum (x₀ := w) (fun x _ ↦ f (a x))]
          have hsum1 : ∑ x ∈ ρ.finsupport w, ρ x w = 1 := ρ.sum_finsupport (Set.mem_univ w)
          rw [dist_eq_norm, ← one_smul ℝ (f ⟨z₀, hz₀⟩), ← hsum1, Finset.sum_smul,
            ← Finset.sum_sub_distrib]
          have hsub : ∀ x ∈ ρ.finsupport w,
              ‖ρ x w • f (a x) - ρ x w • f ⟨z₀, hz₀⟩‖ < ρ x w * ε := by
            intro x hx
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg (ρ.nonneg x w)]
            have hρpos : 0 < ρ x w :=
              lt_of_le_of_ne (ρ.nonneg x w) (Ne.symm (ρ.mem_finsupport w |>.mp hx))
            have hwU : w ∈ U x := hρ_sub x (subset_tsupport _ (ρ.mem_finsupport w |>.mp hx))
            have hzx : dist z x.1 < Metric.infDist x.1 s / 3 := hwU
            have hinf_le : Metric.infDist x.1 s ≤ dist x.1 z₀ := Metric.infDist_le_dist_of_mem hz₀
            have hxz₀ : dist x.1 z₀ ≤ dist x.1 z + dist z z₀ := dist_triangle _ _ _
            have hinf_bound : Metric.infDist x.1 s < (3 / 2 : ℝ) * dist z z₀ := by
              rw [dist_comm x.1 z] at hxz₀
              linarith
            have hax_z₀ : dist (a x).1 z₀ < δ := by
              calc dist (a x).1 z₀
                  ≤ dist (a x).1 x.1 + dist x.1 z₀ := dist_triangle _ _ _
                _ ≤ dist (a x).1 x.1 + (dist x.1 z + dist z z₀) := by
                  linarith [dist_triangle x.1 z z₀]
                _ = dist x.1 (a x).1 + dist z x.1 + dist z z₀ := by
                  rw [dist_comm (a x).1 x.1, dist_comm x.1 z]; ring
                _ < 2 * Metric.infDist x.1 s + Metric.infDist x.1 s / 3 + dist z z₀ := by
                  linarith [ha x]
                _ < 2 * ((3 / 2 : ℝ) * dist z z₀) + ((3 / 2 : ℝ) * dist z z₀) / 3 + dist z z₀ := by
                  linarith
                _ = (9 / 2 : ℝ) * dist z z₀ := by ring
                _ < δ := by linarith
            have hfa : ‖f (a x) - f ⟨z₀, hz₀⟩‖ < ε := by
              rw [← dist_eq_norm]
              exact hδf hax_z₀
            exact mul_lt_mul_of_pos_left hfa hρpos
          have hfin_ne : (ρ.finsupport w).Nonempty := by
            obtain ⟨x, hx⟩ := ρ.exists_pos (Set.mem_univ w)
            exact ⟨x, (ρ.mem_finsupport w).mpr hx.ne'⟩
          calc ‖∑ x ∈ ρ.finsupport w, (ρ x w • f (a x) - ρ x w • f ⟨z₀, hz₀⟩)‖
              ≤ ∑ x ∈ ρ.finsupport w, ‖ρ x w • f (a x) - ρ x w • f ⟨z₀, hz₀⟩‖ :=
                norm_sum_le _ _
            _ < ∑ x ∈ ρ.finsupport w, ρ x w * ε := Finset.sum_lt_sum_of_nonempty hfin_ne hsub
            _ = (∑ x ∈ ρ.finsupport w, ρ x w) * ε := (Finset.sum_mul _ _ _).symm
            _ = ε := by rw [hsum1, one_mul]
      · -- Continuity at a point `z₀ ∉ s` (open set `W = sᶜ`).
        have hcontW : Continuous (fun w : W ↦ ∑ᶠ x : W, ρ x w • f (a x)) :=
          ρ.continuous_finsum_smul (fun _ _ _ ↦ continuousAt_const)
        have hcontOn : ContinuousOn Ffun W := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine hcontW.congr fun w ↦ ?_
          simp only [Set.domRestrict_apply, Ffun, dite_eq_right w.2]
        exact hcontOn.continuousAt (hW_open.mem_nhds hz₀)
    refine ⟨⟨Ffun, hF_cont⟩, ?_, fun _ _ hy ↦ ?_⟩
    · ext ⟨z, hz⟩
      exact dite_eq_left hz
    · obtain ⟨z, rfl⟩ := hy
      exact hF_mem z
  · -- Empty closed set `s = ∅`: extend by `0`.
    refine ⟨ContinuousMap.const Z (0 : E), ?_, fun h ↦ absurd h hne⟩
    ext ⟨z, hz⟩
    exact absurd ⟨z, hz⟩ hne

end Dugundji

/-! ### 2. `RightShiftSpace G E` is a `G`-AE and Open Invariant Subsets Are `G`-ANR -/

section RightShiftAE

variable (G : Type v) (E : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every right-shift space `RightShiftSpace G E` over a compact topological group `G` and real
normed space `E` is a `G`-equivariant absolute extensor (`G`-AE). -/
theorem isEquivariantAE_rightShiftSpace : IsEquivariantAE G (RightShiftSpace G E) where
  continuousSMul := inferInstance
  exists_extension Z _ _ _ _ A hA f := by
    let evalOneC : C(RightShiftSpace G E, E) :=
      ⟨RightShiftSpace.evalOne, RightShiftSpace.evalOne.continuous⟩
    let f₀ : C(A, E) := evalOneC.comp f.toContinuousMap
    obtain ⟨F₀, hF₀, -⟩ := dugundji_extension_space hA f₀
    let Ffun : Z → RightShiftSpace G E := fun z ↦
      ⟨⟨fun g ↦ F₀ (g • z), F₀.continuous.comp (continuous_smul.comp
        (continuous_id.prodMk continuous_const))⟩⟩
    have hF_cont : Continuous Ffun := by
      rw [continuous_iff_continuousAt]
      intro z₀
      rw [Metric.continuousAt_iff']
      intro ε hε
      have hcont_pair : Continuous (fun p : G × Z ↦ ‖F₀ (p.1 • p.2) - F₀ (p.1 • z₀)‖) :=
        ((F₀.continuous.comp continuous_smul).sub
          (F₀.continuous.comp (continuous_smul.comp
            (continuous_fst.prodMk continuous_const)))).norm
      have hopen : IsOpen {p : G × Z | ‖F₀ (p.1 • p.2) - F₀ (p.1 • z₀)‖ < ε / 2} :=
        isOpen_lt hcont_pair continuous_const
      have hsub : (Set.univ : Set G) ×ˢ ({z₀} : Set Z) ⊆
          {p : G × Z | ‖F₀ (p.1 • p.2) - F₀ (p.1 • z₀)‖ < ε / 2} := by
        rintro ⟨g, z⟩ ⟨-, rfl⟩
        simp [half_pos hε]
      obtain ⟨U, V, _, hV_open, hGU, hz₀V, hUV⟩ :=
        generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
      filter_upwards [hV_open.mem_nhds (hz₀V rfl)] with z hzV
      have hle : dist (Ffun z) (Ffun z₀) ≤ ε / 2 := by
        rw [RightShiftSpace.dist_le_iff (by linarith)]
        intro g
        rw [dist_eq_norm]
        have hlt : ‖F₀ (g • z) - F₀ (g • z₀)‖ < ε / 2 :=
          hUV (Set.mk_mem_prod (hGU (Set.mem_univ g)) hzV)
        exact hlt.le
      linarith
    have hF_smul : ∀ (h : G) (z : Z), Ffun (h • z) = h • Ffun z := fun h z ↦ by
      refine RightShiftSpace.ext fun g ↦ ?_
      change F₀ (g • (h • z)) = F₀ ((g * h) • z)
      rw [mul_smul]
    refine ⟨⟨⟨Ffun, hF_cont⟩, hF_smul⟩, fun a ↦ ?_⟩
    refine RightShiftSpace.ext fun g ↦ ?_
    change F₀ (g • a.1) = f a g
    have hga : F₀ (g • a).1 = f₀ (g • a) := congrArg (fun φ : C(A, E) ↦ φ (g • a)) hF₀
    change F₀ (g • a).1 = (f (g • a)) 1 at hga
    rw [show g • a.1 = (g • a).1 from rfl, hga, f.map_smul]
    change (f a) (1 * g) = (f a) g
    rw [one_mul]

end RightShiftAE

/-! ### 3. Antonian–Mardešić Characterization (`G`-ANR ⟺ `G`-ANE) and Stability -/

section AntonianMardesic

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

omit [CompactSpace G] [IsTopologicalGroup G] in
/-- An open `G`-invariant subset of a `G`-ANE is a `G`-ANE. -/
theorem _root_.IsOpen.isEquivariantANE_subMulAction {Y : Type u} [TopologicalSpace Y]
    [MulAction G Y] {U : SubMulAction G Y} (hU : IsOpen (U : Set Y))
    (hY : IsEquivariantANE G Y) : IsEquivariantANE G U where
  continuousSMul := by
    have := hY.continuousSMul
    infer_instance
  exists_extension {Z _ _ _ _ A} hA f := by
    obtain ⟨W, hW_open, hAW, F, hF⟩ :=
      hY.exists_extension hA ((EquivariantMap.subtypeVal G U).comp f)
    let V_set : Set Z := Subtype.val '' (F ⁻¹' (U : Set Y))
    have hV_open : IsOpen V_set := hW_open.isOpenMap_subtype_val _ (hU.preimage F.continuous)
    have hV_inv : ∀ (g : G) (z : Z), z ∈ V_set → g • z ∈ V_set := by
      rintro g _ ⟨w, hw, rfl⟩
      refine ⟨g • w, ?_, rfl⟩
      change F (g • w) ∈ (U : Set Y)
      rw [F.map_smul]
      exact U.smul_mem g hw
    let V : SubMulAction G Z := ⟨V_set, hV_inv⟩
    have hAV : (A : Set Z) ⊆ (V : Set Z) := fun z hz ↦ by
      refine ⟨⟨z, hAW hz⟩, ?_, rfl⟩
      change F ⟨z, hAW hz⟩ ∈ (U : Set Y)
      rw [hF ⟨z, hz⟩]
      exact (f ⟨z, hz⟩).2
    have hVW : ∀ v : V, v.1 ∈ (W : Set Z) := fun v ↦ by
      obtain ⟨w, -, hwv⟩ := v.2
      exact hwv ▸ w.2
    have hFV : ∀ v : V, F ⟨v.1, hVW v⟩ ∈ (U : Set Y) := fun v ↦ by
      obtain ⟨w, hw, hwv⟩ := v.2
      have hweq : (⟨v.1, hVW v⟩ : W) = w := Subtype.ext hwv.symm
      exact hweq ▸ hw
    let F' : EquivariantMap G V U :=
      { toContinuousMap :=
          ⟨fun v ↦ ⟨F ⟨v.1, hVW v⟩, hFV v⟩,
            (F.continuous.comp (continuous_subtype_val.subtype_mk hVW)).subtype_mk hFV⟩
        map_smul' := fun g v ↦ Subtype.ext (F.map_smul g ⟨v.1, hVW v⟩) }
    refine ⟨V, hV_open, hAV, F', fun a ↦ Subtype.ext ?_⟩
    exact hF a

/-- Every open `G`-invariant subset of `RightShiftSpace G E` is a `G`-ANR. -/
theorem isEquivariantANR_rightShiftSpace_open {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : SubMulAction G (RightShiftSpace G E)}
    (hU : IsOpen (U : Set (RightShiftSpace G E))) :
    IsEquivariantANR G U := by
  have : MetrizableSpace U := IsEmbedding.subtypeVal.metrizableSpace
  exact isEquivariantANR_of_metrizableSpace_of_ane
    (hU.isEquivariantANE_subMulAction (isEquivariantAE_rightShiftSpace G E).isEquivariantANE)

/-- **Antonian–Mardešić characterization**: for a compact topological group `G`, every `G`-ANR
space is a `G`-ANE. -/
theorem TopologicalSpace.IsEquivariantANR.isEquivariantANE {Y : Type u} [TopologicalSpace Y]
    [MulAction G Y] (hY : IsEquivariantANR G Y) : IsEquivariantANE G Y where
  continuousSMul := hY.continuousSMul
  exists_extension {Z _ _ _ _ A} hA f := by
    have : MetrizableSpace Y := hY.metrizableSpace
    have : ContinuousSMul G Y := hY.continuousSMul
    by_cases hne : Nonempty Y
    · let mY₀ : MetricSpace Y := metrizableSpaceMetric Y
      let _ : MetricSpace Y := @MulAction.supDistMetricSpace G Y _ _ _ mY₀ _ hY.continuousSMul
      have : IsIsometricSMul G Y :=
        @MulAction.isIsometricSMul_supDist G Y _ _ _ mY₀.toPseudoMetricSpace _ hY.continuousSMul
      let y₁ : Y := Classical.choice hne
      let instFB : MetricSpace (FixedBasepoint Y) := FixedBasepoint.orbitMetricSpace G y₁
      let _ : MetricSpace (FixedBasepoint Y) := instFB
      have : IsIsometricSMul G (FixedBasepoint Y) :=
        FixedBasepoint.isIsometricSMul_orbitMetricSpace y₁
      have : ContinuousSMul G (FixedBasepoint Y) :=
        FixedBasepoint.continuousSMul_orbitMetricSpace y₁
      let E := RightShiftSpace G (ZeroMassSignedMeasure (FixedBasepoint Y))
      let e : EquivariantMap G Y E :=
        { toContinuousMap :=
            ⟨RightShiftSpace.embed (G := G) instFB
                (FixedBasepoint.isometry_of_orbitMetricSpace y₁).continuous,
              (RightShiftSpace.isometry_embed (G := G) instFB
                (FixedBasepoint.isometry_of_orbitMetricSpace y₁)).continuous⟩
          map_smul' :=
            RightShiftSpace.embed_smul (G := G) instFB
              (FixedBasepoint.isometry_of_orbitMetricSpace y₁).continuous }
      have he_cl : IsClosedEmbedding e :=
        RightShiftSpace.isClosedEmbedding_embed (G := G) instFB
          (FixedBasepoint.isometry_of_orbitMetricSpace y₁)
          (FixedBasepoint.isClosed_range_of_orbitMetricSpace y₁)
      obtain ⟨W, hW_open, hW_range, r, hr⟩ := hY.exists_nbhd_retraction E e he_cl
      obtain ⟨F, hF⟩ := (isEquivariantAE_rightShiftSpace G
        (ZeroMassSignedMeasure (FixedBasepoint Y))).exists_extension Z A hA (e.comp f)
      let U : SubMulAction G Z :=
        { carrier := F ⁻¹' (W : Set E)
          smul_mem' := fun g z hz ↦ by
            change F (g • z) ∈ (W : Set E)
            rw [F.map_smul]
            exact W.smul_mem g hz }
      have hU_open : IsOpen (U : Set Z) := hW_open.preimage F.continuous
      have hAU : (A : Set Z) ⊆ (U : Set Z) := fun z hz ↦ by
        change F z ∈ (W : Set E)
        rw [hF ⟨z, hz⟩]
        exact hW_range ⟨f ⟨z, hz⟩, rfl⟩
      let FU : EquivariantMap G U W :=
        { toContinuousMap :=
            ⟨fun u ↦ ⟨F u.1, u.2⟩,
              (F.continuous.comp continuous_subtype_val).subtype_mk fun u ↦ u.2⟩
          map_smul' := fun g u ↦ Subtype.ext (F.map_smul g u.1) }
      refine ⟨U, hU_open, hAU, r.comp FU, fun a ↦ ?_⟩
      change r ⟨F a.1, hAU a.2⟩ = f a
      have hFa : (⟨F a.1, hAU a.2⟩ : W) = ⟨e (f a), hW_range ⟨f a, rfl⟩⟩ :=
        Subtype.ext (hF a)
      rw [hFa]
      exact hr (f a)
    · -- Empty target `Y`: `A` must also be empty.
      have : IsEmpty Y := not_nonempty_iff.mp hne
      have hA_empty : (A : Set Z) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
        IsEmpty.false (f ⟨z, hz⟩)
      let U : SubMulAction G Z :=
        { carrier := ∅
          smul_mem' := fun _ _ h ↦ h.elim }
      have : IsEmpty U := ⟨fun u ↦ u.2⟩
      refine ⟨U, isOpen_empty, by rw [hA_empty]; exact Set.empty_subset _,
        EquivariantMap.ofIsEmpty G U Y, fun a ↦ ?_⟩
      exact (IsEmpty.false (f a)).elim

/-- Direct `G`-ANE extension property of a `G`-ANR space for a compact topological group `G`. -/
theorem TopologicalSpace.IsEquivariantANR.exists_extension {Y : Type u} [TopologicalSpace Y]
    [MulAction G Y] (hY : IsEquivariantANR G Y)
    {Z : Type (max u v)} [TopologicalSpace Z] [MetrizableSpace Z]
    [MulAction G Z] [ContinuousSMul G Z] {A : SubMulAction G Z}
    (hA : IsClosed (A : Set Z)) (f : EquivariantMap G A Y) :
    ∃ (U : SubMulAction G Z) (_ : IsOpen (U : Set Z)) (hAU : (A : Set Z) ⊆ (U : Set Z))
      (F : EquivariantMap G U Y), ∀ a : A, F ⟨a.1, hAU a.2⟩ = f a :=
  hY.isEquivariantANE.exists_extension hA f

/-- An open `G`-invariant subset of a `G`-ANR is a `G`-ANR. -/
theorem _root_.IsOpen.isEquivariantANR_subMulAction {Y : Type u} [TopologicalSpace Y]
    [MulAction G Y] {U : SubMulAction G Y} (hU : IsOpen (U : Set Y))
    (hY : IsEquivariantANR G Y) : IsEquivariantANR G U := by
  have : MetrizableSpace Y := hY.metrizableSpace
  have : MetrizableSpace U := IsEmbedding.subtypeVal.metrizableSpace
  exact isEquivariantANR_of_metrizableSpace_of_ane
    (hU.isEquivariantANE_subMulAction hY.isEquivariantANE)

/-- A `G`-equivariant retract of a `G`-ANR is a `G`-ANR. -/
theorem TopologicalSpace.IsEquivariantANR.of_equivariantRetract {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    (hY : IsEquivariantANR G Y) (hret : IsEquivariantRetract G X Y) :
    IsEquivariantANR G X := by
  have : MetrizableSpace Y := hY.metrizableSpace
  have : ContinuousSMul G Y := hY.continuousSMul
  obtain ⟨incl, retract, hret_eq⟩ := hret
  have hleft : Function.LeftInverse retract incl := fun x ↦
    congrArg (fun φ : EquivariantMap G X X ↦ φ x) hret_eq
  have hemb : IsEmbedding incl :=
    hleft.isEmbedding retract.continuous incl.continuous
  have : MetrizableSpace X := hemb.metrizableSpace
  have hcontX : ContinuousSMul G X := by
    refine ⟨?_⟩
    have heq : (fun p : G × X ↦ p.1 • p.2) =
        fun p ↦ retract (p.1 • incl p.2) := by
      funext ⟨g, x⟩
      rw [← incl.map_smul]
      exact (hleft (g • x)).symm
    rw [heq]
    exact retract.continuous.comp
      (continuous_smul.comp (continuous_fst.prodMk (incl.continuous.comp continuous_snd)))
  refine isEquivariantANR_of_metrizableSpace_of_ane ⟨hcontX, fun {Z _ _ _ _ A} hA f ↦ ?_⟩
  obtain ⟨U, hU_open, hAU, F, hF⟩ := hY.exists_extension hA (incl.comp f)
  refine ⟨U, hU_open, hAU, retract.comp F, fun a ↦ ?_⟩
  change retract (F ⟨a.1, hAU a.2⟩) = f a
  rw [hF a]
  exact hleft (f a)

/-! ### 4. Equivariant Homotopy Extension on an Open Invariant Neighborhood (Theorem 1) -/

/-- **Theorem 1 (equivariant homotopy extension to a neighborhood)**: if `Q` is a `G`-ANR,
`A ⊆ Z` is a closed invariant subset of a metrizable `G`-space `Z`, `f, g : Z → Q` are
equivariant maps, and `H : f|_A ≃_G g|_A` is an equivariant homotopy, then `H` extends to an
equivariant homotopy between `f|_V` and `g|_V` on some open invariant neighborhood `V ⊇ A`. -/
theorem TopologicalSpace.IsEquivariantANR.exists_equivariantHomotopy_restrict {Q : Type u}
    [TopologicalSpace Q] [MulAction G Q] (hQ : IsEquivariantANR G Q)
    {Z : Type (max u v)} [TopologicalSpace Z] [MetrizableSpace Z]
    [MulAction G Z] [ContinuousSMul G Z] {A : SubMulAction G Z}
    (hA : IsClosed (A : Set Z)) (f g : EquivariantMap G Z Q)
    (H : EquivariantHomotopy (f.comp (EquivariantMap.subtypeVal G A))
      (g.comp (EquivariantMap.subtypeVal G A))) :
    ∃ (V : SubMulAction G Z) (_ : IsOpen (V : Set Z)) (hAV : (A : Set Z) ⊆ (V : Set Z))
      (Htilde : EquivariantHomotopy (f.comp (EquivariantMap.subtypeVal G V))
        (g.comp (EquivariantMap.subtypeVal G V))),
      ∀ (t : unitInterval) (a : A), Htilde (t, ⟨a.1, hAV a.2⟩) = H (t, a) := by
  classical
  let actIZ : MulAction G (unitInterval × Z) :=
    { smul := fun γ p ↦ (p.1, γ • p.2)
      one_smul := fun p ↦ Prod.ext rfl (one_smul G p.2)
      mul_smul := fun γ₁ γ₂ p ↦ Prod.ext rfl (mul_smul γ₁ γ₂ p.2) }
  let _ : MulAction G (unitInterval × Z) := actIZ
  have : ContinuousSMul G (unitInterval × Z) :=
    ⟨(continuous_fst.comp continuous_snd).prodMk
      (continuous_smul.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
  -- Closed `G`-invariant subset `K = ({0} × Z) ∪ ({1} × Z) ∪ (I × A) ⊆ I × Z`.
  let K0 : Set (unitInterval × Z) := {p | p.1 = 0}
  let K1 : Set (unitInterval × Z) := {p | p.1 = 1}
  let KA : Set (unitInterval × Z) := {p | p.2 ∈ (A : Set Z)}
  let K : SubMulAction G (unitInterval × Z) :=
    { carrier := K0 ∪ K1 ∪ KA
      smul_mem' := fun γ p hp ↦ by
        rcases hp with (h0 | h1) | ha
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (A.smul_mem γ ha) }
  have hK0_cl : IsClosed K0 := isClosed_eq continuous_fst continuous_const
  have hK1_cl : IsClosed K1 := isClosed_eq continuous_fst continuous_const
  have hKA_cl : IsClosed KA := hA.preimage continuous_snd
  have hK_cl : IsClosed (K : Set (unitInterval × Z)) := (hK0_cl.union hK1_cl).union hKA_cl
  -- Glued map `Φ : K → Q` agreeing with `f` at `t = 0`, `g` at `t = 1`, and `H` on `I × A`.
  let Φfun : K → Q := fun p ↦
    if _ : p.1.1 = 0 then f p.1.2
    else if _ : p.1.1 = 1 then g p.1.2
    else if ha : p.1.2 ∈ (A : Set Z) then H (p.1.1, ⟨p.1.2, ha⟩)
    else f p.1.2
  have hΦ_K0 : ∀ (p : K), p.1.1 = 0 → Φfun p = f p.1.2 := fun p h0 ↦ dite_eq_left h0
  have hΦ_K1 : ∀ (p : K), p.1.1 = 1 → Φfun p = g p.1.2 := fun p h1 ↦ by
    have h0 : p.1.1 ≠ 0 := by rw [h1]; exact one_ne_zero
    simp only [Φfun, dite_eq_right h0, dite_eq_left h1]
  have hΦ_KA : ∀ (p : K) (ha : p.1.2 ∈ (A : Set Z)), Φfun p = H (p.1.1, ⟨p.1.2, ha⟩) := by
    intro p ha
    by_cases h0 : p.1.1 = 0
    · rw [hΦ_K0 p h0, h0, H.apply_zero ⟨p.1.2, ha⟩]; rfl
    · by_cases h1 : p.1.1 = 1
      · rw [hΦ_K1 p h1, h1, H.apply_one ⟨p.1.2, ha⟩]; rfl
      · simp only [Φfun, dite_eq_right h0, dite_eq_right h1, dite_eq_left ha]
  have hΦ_cont : Continuous Φfun := by
    let S0 : Set K := Subtype.val ⁻¹' K0
    let S1 : Set K := Subtype.val ⁻¹' K1
    let SA : Set K := Subtype.val ⁻¹' KA
    have hS0_cl : IsClosed S0 := hK0_cl.preimage continuous_subtype_val
    have hS1_cl : IsClosed S1 := hK1_cl.preimage continuous_subtype_val
    have hSA_cl : IsClosed SA := hKA_cl.preimage continuous_subtype_val
    have hcov : S0 ∪ S1 ∪ SA = Set.univ := by
      ext p
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true, S0, S1, SA]
      exact p.2
    have hcont0 : ContinuousOn Φfun S0 :=
      (f.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
        fun p hp ↦ hΦ_K0 p hp
    have hcont1 : ContinuousOn Φfun S1 :=
      (g.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
        fun p hp ↦ hΦ_K1 p hp
    have hcontA : ContinuousOn Φfun SA := by
      rw [continuousOn_iff_continuous_domRestrict]
      let toIA : SA → unitInterval × A := fun p ↦ (p.1.1.1, ⟨p.1.1.2, p.2⟩)
      have htoIA : Continuous toIA :=
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
            fun p ↦ p.2)
      exact (H.continuous.comp htoIA).congr fun p ↦ (hΦ_KA p.1 p.2).symm
    have hcont_univ : ContinuousOn Φfun Set.univ := by
      rw [← hcov]
      exact (hcont0.union_of_isClosed hcont1 hS0_cl hS1_cl).union_of_isClosed hcontA
        (hS0_cl.union hS1_cl) hSA_cl
    exact continuousOn_univ.mp hcont_univ
  have hΦ_smul : ∀ (γ : G) (p : K), Φfun (γ • p) = γ • Φfun p := by
    intro γ p
    rcases p.2 with (h0 | h1) | ha
    · rw [hΦ_K0 (γ • p) h0, hΦ_K0 p h0]
      exact f.map_smul γ p.1.2
    · rw [hΦ_K1 (γ • p) h1, hΦ_K1 p h1]
      exact g.map_smul γ p.1.2
    · rw [hΦ_KA (γ • p) (A.smul_mem γ ha), hΦ_KA p ha]
      exact H.map_smul p.1.1 γ ⟨p.1.2, ha⟩
  let Φ : EquivariantMap G K Q := ⟨⟨Φfun, hΦ_cont⟩, hΦ_smul⟩
  obtain ⟨W, hW_open, hKW, Ψ, hΨ⟩ := hQ.exists_extension hK_cl Φ
  -- Tube lemma produces an open `G`-invariant neighborhood `V ⊇ A` with `I × V ⊆ W`.
  let V : SubMulAction G Z :=
    { carrier := {z : Z | ∀ t : unitInterval, (t, z) ∈ (W : Set (unitInterval × Z))}
      smul_mem' := fun γ z hz t ↦ W.smul_mem γ (hz t) }
  have hV_open : IsOpen (V : Set Z) := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    have hsub : (Set.univ : Set unitInterval) ×ˢ ({z} : Set Z) ⊆ (W : Set (unitInterval × Z)) := by
      rintro ⟨t, z'⟩ ⟨-, rfl⟩
      exact hz t
    obtain ⟨U₁, U₀, _, hU₀_open, hIU₁, hzU₀, hIU₀⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hW_open hsub
    exact ⟨U₀, fun z' hz' t ↦ hIU₀ ⟨hIU₁ (Set.mem_univ t), hz'⟩, hU₀_open, hzU₀ rfl⟩
  have hAV : (A : Set Z) ⊆ (V : Set Z) := fun z hz t ↦ hKW (Or.inr hz)
  let Htilde : EquivariantHomotopy (f.comp (EquivariantMap.subtypeVal G V))
      (g.comp (EquivariantMap.subtypeVal G V)) :=
    { toFun := fun (p : unitInterval × V) ↦ Ψ ⟨(p.1, p.2.1), p.2.2 p.1⟩
      continuous_toFun := Ψ.continuous.comp
        ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk
          fun (p : unitInterval × V) ↦ p.2.2 p.1)
      map_zero_left := fun v ↦ by
        let k0 : K := ⟨(0, v.1), Or.inl (Or.inl rfl)⟩
        have h := hΨ k0
        change Ψ ⟨(0, v.1), hKW k0.2⟩ = Φ k0 at h
        have hsub : (⟨(0, v.1), v.2 0⟩ : W) = ⟨(0, v.1), hKW k0.2⟩ := rfl
        rw [hsub, h]
        exact hΦ_K0 k0 rfl
      map_one_left := fun v ↦ by
        let k1 : K := ⟨(1, v.1), Or.inl (Or.inr rfl)⟩
        have h := hΨ k1
        change Ψ ⟨(1, v.1), hKW k1.2⟩ = Φ k1 at h
        have hsub : (⟨(1, v.1), v.2 1⟩ : W) = ⟨(1, v.1), hKW k1.2⟩ := rfl
        rw [hsub, h]
        exact hΦ_K1 k1 rfl
      prop' := fun t γ v ↦ Ψ.map_smul γ ⟨(t, v.1), v.2 t⟩ }
  refine ⟨V, hV_open, hAV, Htilde, fun t a ↦ ?_⟩
  let ka : K := ⟨(t, a.1), Or.inr a.2⟩
  have h := hΨ ka
  change Ψ ⟨(t, a.1), hKW ka.2⟩ = Φ ka at h
  have hsub : (⟨(t, a.1), hAV a.2 t⟩ : W) = ⟨(t, a.1), hKW ka.2⟩ := rfl
  change Ψ ⟨(t, a.1), hAV a.2 t⟩ = H (t, a)
  rw [hsub, h]
  exact hΦ_KA ka a.2

end AntonianMardesic
