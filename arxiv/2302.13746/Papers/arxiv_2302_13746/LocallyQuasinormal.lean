module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynal Pashaei, Necat Gorentas, Roghayeh
   Abdi, "Topologized standard construction and locally quasinormal subgroups",
   arXiv:2302.13746, https://arxiv.org/abs/2302.13746. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13746.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Topologized Standard Construction and Locally Quasinormal Subgroups: Main Results

This module formalizes the main theorems of Zeynal Pashaei, Necat Gorentas, and Roghayeh Abdi,
*"Topologized standard construction and locally quasinormal subgroups"* (`arXiv:2302.13746`),
under standard Lean axioms. It establishes the equivalence of relative homotopically Hausdorff
and homotopically path-Hausdorff conditions for locally quasinormal subgroups in `H`-small loop
transfer spaces, characterizes closedness in the whisker fundamental group topology, proves the
coincidence of the lasso and whisker topologies on the standard construction for strong `H`-SLT
spaces, and proves the equality of the small-loop and Spanier subgroups.

## Main declarations

* `Papers.arxiv_2302_13746.isHomotopicallyPathHausdorffRel_of_isHomotopicallyHausdorffRel`,
  `isHomotopicallyPathHausdorffRel_iff_isHomotopicallyHausdorffRel`,
  `isHomotopicallyPathHausdorffRel_basepointChange`,
  `isHomotopicallyPathHausdorffRel_basepointChange_iff`,
  `isHomotopicallyPathHausdorffRel_iff_of_isSLT`: upgrade from relative homotopically Hausdorff to
  relative homotopically path-Hausdorff under `H`-SLT and local quasinormality, together with
  basepoint-change and `SLT` equivalences.
* `Papers.arxiv_2302_13746.isClosed_whisker_of_isHomotopicallyHausdorffRel`,
  `isHomotopicallyHausdorffRel_of_isClosed_whisker`,
  `isHomotopicallyHausdorffRel_basepointChange_iff_isClosed_whisker`,
  `isHomotopicallyHausdorffRel_iff_isClosed_whisker`: equivalence between relative homotopically
  Hausdorffness and closedness in `π₁^{wh}(X, x)`.
* `Papers.arxiv_2302_13746.isStrongHSLT_of_lassoTopology_eq_whiskerTopology`,
  `isStrongHSLT_iff_lassoTopology_eq_whiskerTopology`,
  `induced_fiber_whiskerTopology_eq_lassoTopology`,
  `whiskerGroupTopology_eq_lassoGroupTopology_of_isStrongSLT`: characterization of strong `H`-SLT
  spaces via coincidence of the lasso and whisker topologies on `X̃_{H_α}` and induced fiber
  topologies.
* `Papers.arxiv_2302_13746.smallLoopGroup_eq_spanierGroup_of_isStrongHSLTAt`,
  `smallLoopGroup_eq_spanierGroup_of_isStrongSLTAt`: coincidence of `π₁^s(X, x₀)` and
  `π₁^{sp}(X, x₀)` under strong `H`-SLT at `x₀` for a locally quasinormal subgroup
  `H ≤ π₁^s(X, x₀)`.

## Source correspondence

* Section 3 (`main.tex` lines 368–396):
  `isHomotopicallyPathHausdorffRel_of_isHomotopicallyHausdorffRel` (Theorem 3.4),
  `isHomotopicallyPathHausdorffRel_basepointChange` (Corollary 3.5),
  `isHomotopicallyPathHausdorffRel_basepointChange_iff` and
  `isHomotopicallyPathHausdorffRel_iff_of_isSLT` (Remark 3.6), and
  `isHomotopicallyHausdorffRel_basepointChange_iff_isClosed_whisker` (Theorem 3.7).
* Section 3 (`main.tex` lines 426–466):
  `isStrongHSLT_of_lassoTopology_eq_whiskerTopology` and
  `isStrongHSLT_iff_lassoTopology_eq_whiskerTopology` (Theorem 3.10),
  `induced_fiber_whiskerTopology_eq_lassoTopology` and
  `whiskerGroupTopology_eq_lassoGroupTopology_of_isStrongSLT` (Corollary 3.11),
  `smallLoopGroup_eq_spanierGroup_of_isStrongHSLTAt` (Proposition 3.12), and
  `smallLoopGroup_eq_spanierGroup_of_isStrongSLTAt` (Corollary 3.13).

## Formalization Notes

* Under Definition 2.12 (`main.tex` line 337) and the standing path-connectedness assumption on
  `(X, x₀)` (`main.tex` line 239), the forward implication of Theorem 3.10, Corollary 3.11,
  Proposition 3.12, and Corollary 3.13 implicitly assume local path connectedness of `X`: in the
  proofs (`main.tex` lines 431 and 458), open neighborhoods `W` chosen at each point `y ∈ X` via
  strong `H`-SLT control loops in `W` based at `y`, whereas Spanier generators for the cover of all
  such `W` involve loops in `W` based at arbitrary endpoints `z' ∈ W`. Adding
  `[LocallyPathConnectedSpace X]` allows shrinking each `W` to `pathComponentIn W y` so that loops
  based at any `z' ∈ W` can be conjugated inside `W` back to `y` (while the reverse implication
  `isStrongHSLT_of_lassoTopology_eq_whiskerTopology` of Theorem 3.10 requires no local
  path-connectedness hypothesis).
-/

public section
noncomputable section

open scoped Pointwise unitInterval
open Set Filter Topology TauCeti

namespace Papers.arxiv_2302_13746

/-! ### Private path-quotient and path-component helpers -/

private theorem quot_trans_symm_cancel {X : Type*} [TopologicalSpace X] {a b c : X}
    (q : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient a c) :
    q.trans (q.symm.trans r) = r := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

private theorem quot_symm_trans_cancel {X : Type*} [TopologicalSpace X] {a b c : X}
    (q : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient b c) :
    q.symm.trans (q.trans r) = r := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

private theorem quot_trans_symm {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).symm = q.symm.trans p.symm := by
  obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep p
  obtain ⟨q₀, hq₀⟩ := Quotient.exists_rep q
  have hp : Path.Homotopic.Quotient.mk p₀ = p := hp₀
  have hq : Path.Homotopic.Quotient.mk q₀ = q := hq₀
  rw [← hp, ← hq, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_symm]

private theorem basepointChangeSubgroup_bot {X : Type*} [TopologicalSpace X] {x₀ x : X}
    (α : Path x₀ x) :
    FundamentalGroup.basepointChangeSubgroup α ⊥ = ⊥ := by
  ext g
  rw [FundamentalGroup.mem_basepointChangeSubgroup_iff, Subgroup.mem_bot, Subgroup.mem_bot]
  exact MulEquiv.map_eq_one_iff _

private theorem convexComb_mem_ball_right {a s : I} {ε : ℝ} (ha : a ∈ Metric.ball s ε) (u : I) :
    Icc.convexComb a s u ∈ Metric.ball s ε := by
  change ((Icc.convexComb a s u : I) : ℝ) ∈ Metric.ball (s : ℝ) ε
  rw [Icc.coe_convexComb, Metric.mem_ball, Real.dist_eq]
  have hlt : |(a : ℝ) - s| < ε := ha
  have hu0 : (0 : ℝ) ≤ 1 - u := sub_nonneg.mpr u.2.2
  have hu1 : (1 : ℝ) - u ≤ 1 := sub_le_self 1 u.2.1
  have hdiff : ((1 - (u : ℝ)) * a + u * s) - s = (1 - u) * (a - s) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg hu0]
  nlinarith [abs_nonneg ((a : ℝ) - s)]

private theorem pathLoopSubgroup_pathComponentIn_le
    {X : Type*} [TopologicalSpace X] {x₀ z : X} {W : Set X} (hzW : z ∈ W)
    {M : Subgroup (FundamentalGroup X x₀)}
    (hM : ∀ η : Path x₀ z, pathLoopSubgroup η W hzW ≤ M)
    {x : X} (hx : x ∈ pathComponentIn W z) (α : Path x₀ x) :
    pathLoopSubgroup α (pathComponentIn W z) hx ≤ M := by
  obtain ⟨p, hp⟩ :=
    (isPathConnected_pathComponentIn hzW).joinedIn x hx z (mem_pathComponentIn_self hzW)
  intro g hg
  obtain ⟨ℓ, hℓ, rfl⟩ := mem_pathLoopSubgroup_iff.mp hg
  let η : Path x₀ z := α.trans p
  let ℓ' : Path z z := (p.symm.trans ℓ).trans p
  have hℓ'_mem : ∀ t, ℓ' t ∈ W := by
    intro t
    dsimp only [ℓ']
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply]
      split_ifs
      · rw [Path.symm_apply]
        exact pathComponentIn_subset (hp _)
      · exact pathComponentIn_subset (hℓ _)
    · exact pathComponentIn_subset (hp _)
  have hhom : Path.Homotopic.Quotient.mk ((α.trans ℓ).trans α.symm) =
      Path.Homotopic.Quotient.mk ((η.trans ℓ').trans η.symm) := by
    simp only [η, ℓ', Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      quot_trans_symm_cancel]
  rw [hhom]
  exact hM η (mem_pathLoopSubgroup_iff.mpr ⟨ℓ', hℓ'_mem, rfl⟩)

/-! ### Homotopically Hausdorff vs. homotopically path-Hausdorff -/

/-- If `X` is `H`-small loop transfer at `x₀`, `H ≤ π₁(X, x₀)` is locally quasinormal, and `X` is
homotopically Hausdorff relative to `H`, then `X` is homotopically path-Hausdorff relative to
`H`. -/
theorem isHomotopicallyPathHausdorffRel_of_isHomotopicallyHausdorffRel
    {X : Type*} [TopologicalSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hSLT : IsHSLTAt X x₀ H) (hQN : IsLocallyQuasinormal H)
    (hhH : IsHomotopicallyHausdorffRel X x₀ H) :
    IsHomotopicallyPathHausdorffRel X x₀ H := by
  rw [isHomotopicallyPathHausdorffRel_iff_partition]
  intro x α β hαβ
  let g₀ : FundamentalGroup X x₀ :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.trans β.symm))
  have hg₀_inv : g₀⁻¹ ∉ H := fun hmem ↦ hαβ (by
    have h := H.inv_mem hmem
    rw [inv_inv] at h
    exact h)
  obtain ⟨U, hU, hx₀, hdisj₀⟩ :=
    isHomotopicallyHausdorffRel_iff_forall_mul_notMem.mp hhH (Path.refl x₀) hg₀_inv
  rw [pathLoopSubgroup_refl] at hdisj₀
  obtain ⟨V, hV, hx₀V, hVU, hcomm⟩ := hQN.exists_openLoopSubgroup_mul_comm_base hU hx₀
  let KH : Subgroup (FundamentalGroup X x₀) :=
    mul_subgroup_of_comm H (openLoopSubgroup V hx₀V) hcomm
  let α_pre : (s : I) → Path x₀ (α s) :=
    fun s ↦ (α.subpath 0 s).cast α.source.symm rfl
  choose W hW_open hαsW hW_sub using fun s : I ↦ hSLT (α_pre s) hV hx₀V
  have hball_ex : ∀ s : I, ∃ ε > 0, Metric.ball s ε ⊆ α ⁻¹' W s := fun s ↦
    Metric.mem_nhds_iff.mp (((hW_open s).preimage α.continuous).mem_nhds (hαsW s))
  choose ε hε_pos hball using hball_ex
  obtain ⟨t_seq, ht0, ht_mono, ⟨n, hn⟩, ht_cov⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun s : I ↦ Metric.ball s (ε s))
      (fun s ↦ Metric.isOpen_ball)
      (fun s _ ↦ mem_iUnion.mpr ⟨s, Metric.mem_ball_self (hε_pos s)⟩)
  let part : unitInterval.Partition n :=
    { t := fun j ↦ t_seq j
      mono := fun _ _ hij ↦ ht_mono hij
      t_zero := ht0
      t_last := hn n le_rfl }
  choose s_mid hs_mid using fun i : Fin n ↦ ht_cov i
  let U_seg : Fin n → Set X := fun i ↦ W (s_mid i)
  have hα_maps : ∀ i : Fin n, MapsTo α (Icc (part.t i.castSucc) (part.t i.succ)) (U_seg i) :=
    fun i _ hu ↦ hball (s_mid i) (hs_mid i hu)
  refine ⟨n, part, U_seg, fun i ↦ hW_open (s_mid i), hα_maps, ?_⟩
  intro γ hγ_maps hγ_pts
  let γ_pre : (j : Fin (n + 1)) → Path x₀ (α (part.t j)) :=
    fun j ↦ (γ.subpath 0 (part.t j)).cast γ.source.symm (hγ_pts j).symm
  let L : Fin (n + 1) → Path x₀ x₀ :=
    fun j ↦ (γ_pre j).trans (α_pre (part.t j)).symm
  have hL_mem : ∀ j : Fin (n + 1),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (L j)) ∈ KH := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have hL0 : L 0 = Path.refl x₀ := by
        ext u
        simp only [L, γ_pre, α_pre]
        rw [Path.trans_apply]
        split_ifs
        · simp [part.t_zero]
        · simp [part.t_zero]
      rw [hL0, fromPath_mk_refl]
      exact KH.one_mem
    | succ i ih =>
      let a : I := part.t i.castSucc
      let b : I := part.t i.succ
      let s : I := s_mid i
      let γ_seg : Path (α a) (α b) :=
        (γ.subpath a b).cast (hγ_pts i.castSucc).symm (hγ_pts i.succ).symm
      let α_seg : Path (α a) (α b) := α.subpath a b
      let θ : Path x₀ x₀ := ((α_pre a).trans (γ_seg.trans α_seg.symm)).trans (α_pre a).symm
      have hγ_split : Path.Homotopic.Quotient.mk (γ_pre i.succ) =
          (Path.Homotopic.Quotient.mk (γ_pre i.castSucc)).trans
            (Path.Homotopic.Quotient.mk γ_seg) :=
        (Path.Homotopic.Quotient.subpath_cast_trans γ 0 a b γ.source.symm
          (hγ_pts i.castSucc).symm (hγ_pts i.succ).symm).symm
      have hα_split : Path.Homotopic.Quotient.mk (α_pre b) =
          (Path.Homotopic.Quotient.mk (α_pre a)).trans (Path.Homotopic.Quotient.mk α_seg) :=
        (Path.Homotopic.Quotient.subpath_cast_trans α 0 a b α.source.symm rfl rfl).symm
      have hL_step : Path.Homotopic.Quotient.mk (L i.succ) =
          (Path.Homotopic.Quotient.mk (L i.castSucc)).trans
            (Path.Homotopic.Quotient.mk θ) := by
        change (Path.Homotopic.Quotient.mk (γ_pre i.succ)).trans
            (Path.Homotopic.Quotient.mk (α_pre b)).symm = _
        rw [hγ_split, hα_split, quot_trans_symm]
        simp only [L, θ, a, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc, quot_symm_trans_cancel]
      have hθ_mem : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk θ) ∈ KH := by
        let η : Path (α a) (α s) := α.subpath a s
        have ha_ball : a ∈ Metric.ball s (ε s) :=
          hs_mid i ⟨le_rfl, part.t_castSucc_le_succ i⟩
        have hη_W : ∀ u : I, η u ∈ W s :=
          fun u ↦ hball s (convexComb_mem_ball_right ha_ball u)
        have hγ_seg_W : ∀ u : I, γ_seg u ∈ W s := fun u ↦ by
          simp only [γ_seg, Path.cast_coe]
          exact Path.subpath_apply_mem (hγ_maps i) ⟨le_rfl, part.t_castSucc_le_succ i⟩
            ⟨part.t_castSucc_le_succ i, le_rfl⟩ u
        have hα_seg_W : ∀ u : I, α_seg u ∈ W s := fun u ↦
          Path.subpath_apply_mem (hα_maps i) ⟨le_rfl, part.t_castSucc_le_succ i⟩
            ⟨part.t_castSucc_le_succ i, le_rfl⟩ u
        let loop_s : Path (α s) (α s) := η.symm.trans ((γ_seg.trans α_seg.symm).trans η)
        have hloop_W : ∀ u : I, loop_s u ∈ W s := by
          intro u
          dsimp only [loop_s]
          rw [Path.trans_apply]
          split_ifs
          · rw [Path.symm_apply]
            exact hη_W _
          · rw [Path.trans_apply]
            split_ifs
            · rw [Path.trans_apply]
              split_ifs
              · exact hγ_seg_W _
              · rw [Path.symm_apply]
                exact hα_seg_W _
            · exact hη_W _
        have hαs_split : Path.Homotopic.Quotient.mk (α_pre s) =
            (Path.Homotopic.Quotient.mk (α_pre a)).trans (Path.Homotopic.Quotient.mk η) :=
          (Path.Homotopic.Quotient.subpath_cast_trans α 0 a s α.source.symm rfl rfl).symm
        have hθ_eq : Path.Homotopic.Quotient.mk θ =
            Path.Homotopic.Quotient.mk (((α_pre s).trans loop_s).trans (α_pre s).symm) := by
          simp only [θ, loop_s, Path.Homotopic.Quotient.mk_trans,
            Path.Homotopic.Quotient.mk_symm]
          rw [hαs_split, quot_trans_symm]
          simp only [Path.Homotopic.Quotient.trans_assoc, quot_trans_symm_cancel]
        have hmem_pls : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk θ) ∈
            pathLoopSubgroup (α_pre s) (W s) (hαsW s) := by
          rw [hθ_eq]
          exact mem_pathLoopSubgroup_iff.mpr ⟨loop_s, hloop_W, rfl⟩
        exact hW_sub s hmem_pls
      rw [hL_step, fromPath_trans]
      exact KH.mul_mem hθ_mem ih
  have hL_last : L (Fin.last n) = γ.trans α.symm := by
    have htlast : part.t (Fin.last n) = 1 := part.t_last
    ext u
    simp only [L, γ_pre, α_pre]
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · simp only [Path.cast_coe, Path.coe_subpath, Function.comp_apply]
      exact congrArg γ (Subtype.ext (by simp [htlast]))
    · simp only [Path.symm_apply, Path.cast_coe, Path.coe_subpath, Function.comp_apply]
      exact congrArg α (Subtype.ext (by simp [htlast]))
  have hγα_KH : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans α.symm)) ∈ KH := by
    rw [← hL_last]
    exact hL_mem (Fin.last n)
  obtain ⟨d, hd, h, hh, hdh⟩ := (mem_mul_subgroup_of_comm_iff H _ hcomm).mp hγα_KH
  intro hγβ_mem
  have hγβ_eq : Path.Homotopic.Quotient.mk (γ.trans β.symm) =
      (Path.Homotopic.Quotient.mk (γ.trans α.symm)).trans
        (Path.Homotopic.Quotient.mk (α.trans β.symm)) := by
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, quot_symm_trans_cancel]
  have hprod : g₀ * (d * h) ∈ H := by
    have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans β.symm)) =
        g₀ * FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans α.symm)) := by
      rw [hγβ_eq, fromPath_trans]
    rwa [h1, ← hdh] at hγβ_mem
  have hg₀d : g₀ * d ∈ H := by
    have hmul : (g₀ * d) * h ∈ H := by simpa [mul_assoc] using hprod
    simpa [mul_assoc] using H.mul_mem hmul (H.inv_mem hh)
  have hdinv_U : d⁻¹ ∈ openLoopSubgroup U hx₀ :=
    openLoopSubgroup_mono hVU hx₀V hx₀ ((openLoopSubgroup V hx₀V).inv_mem hd)
  refine hdisj₀ d⁻¹ hdinv_U ?_
  simpa [mul_inv_rev] using H.inv_mem hg₀d

/-- Equivalence of relative homotopically path-Hausdorffness and relative homotopically
Hausdorffness at `x₀` for locally quasinormal `H` when `X` is `H`-SLT at `x₀`. -/
theorem isHomotopicallyPathHausdorffRel_iff_isHomotopicallyHausdorffRel
    {X : Type*} [TopologicalSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hSLT : IsHSLTAt X x₀ H) (hQN : IsLocallyQuasinormal H) :
    IsHomotopicallyPathHausdorffRel X x₀ H ↔ IsHomotopicallyHausdorffRel X x₀ H :=
  ⟨IsHomotopicallyPathHausdorffRel.isHomotopicallyHausdorffRel,
    isHomotopicallyPathHausdorffRel_of_isHomotopicallyHausdorffRel hSLT hQN⟩

/-- Basepoint-change form of relative homotopically path-Hausdorffness: if `H` is locally
quasinormal and `X` is `H`-SLT, then relative homotopically Hausdorffness with respect to `H_α`
implies relative homotopically path-Hausdorffness with respect to `H_α` for every path
`α : Path x₀ x`. -/
theorem isHomotopicallyPathHausdorffRel_basepointChange
    {X : Type*} [TopologicalSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hQN : IsLocallyQuasinormal H) (hSLT : IsHSLT X x₀ H)
    {x : X} (α : Path x₀ x)
    (hhH : IsHomotopicallyHausdorffRel X x (FundamentalGroup.basepointChangeSubgroup α H)) :
    IsHomotopicallyPathHausdorffRel X x (FundamentalGroup.basepointChangeSubgroup α H) :=
  isHomotopicallyPathHausdorffRel_of_isHomotopicallyHausdorffRel (hSLT α)
    (hQN.basepointChange α) hhH

/-- Under `IsLocallyQuasinormal H` and `IsHSLT X x₀ H`, relative homotopically path-Hausdorffness
and relative homotopically Hausdorffness with respect to `H_α` coincide along every path
`α : Path x₀ x`. -/
theorem isHomotopicallyPathHausdorffRel_basepointChange_iff
    {X : Type*} [TopologicalSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hQN : IsLocallyQuasinormal H) (hSLT : IsHSLT X x₀ H)
    {x : X} (α : Path x₀ x) :
    IsHomotopicallyPathHausdorffRel X x (FundamentalGroup.basepointChangeSubgroup α H) ↔
      IsHomotopicallyHausdorffRel X x (FundamentalGroup.basepointChangeSubgroup α H) :=
  ⟨IsHomotopicallyPathHausdorffRel.isHomotopicallyHausdorffRel,
    isHomotopicallyPathHausdorffRel_basepointChange hQN hSLT α⟩

/-- In a small loop transfer (`SLT`) space `(X, x₀)`, homotopically path-Hausdorffness and
homotopically Hausdorffness (relative to the trivial subgroup `⊥`) coincide at every point `x`
reachable from `x₀` by a path. -/
theorem isHomotopicallyPathHausdorffRel_iff_of_isSLT
    {X : Type*} [TopologicalSpace X] {x₀ : X} (hSLT : IsSLT X x₀)
    {x : X} (α : Path x₀ x) :
    IsHomotopicallyPathHausdorffRel X x ⊥ ↔ IsHomotopicallyHausdorffRel X x ⊥ := by
  simpa only [basepointChangeSubgroup_bot] using
    isHomotopicallyPathHausdorffRel_basepointChange_iff (isLocallyQuasinormal_bot x₀) hSLT α

/-! ### Closedness in the whisker topology on the fundamental group -/

/-- If `X` is homotopically Hausdorff relative to `K ≤ π₁(X, x)`, then `K` is closed in
`π₁^{wh}(X, x)`. -/
theorem isClosed_whisker_of_isHomotopicallyHausdorffRel
    {X : Type*} [TopologicalSpace X] {x : X} {K : Subgroup (FundamentalGroup X x)}
    (hhH : IsHomotopicallyHausdorffRel X x K) :
    IsClosed[whiskerGroupTopology x] (K : Set (FundamentalGroup X x)) := by
  rw [isClosed_whiskerGroupTopology_iff_disjoint_coset]
  intro g hg
  obtain ⟨U, hU, hx, hdisj⟩ := hhH (Path.refl x) hg
  rw [pathLoopSubgroup_refl] at hdisj
  exact ⟨U, hU, hx, hdisj⟩

/-- If `X` is `K`-SLT at `x` and `K ≤ π₁(X, x)` is closed in `π₁^{wh}(X, x)`, then `X` is
homotopically Hausdorff relative to `K`. -/
theorem isHomotopicallyHausdorffRel_of_isClosed_whisker
    {X : Type*} [TopologicalSpace X] {x : X} {K : Subgroup (FundamentalGroup X x)}
    (hSLT : IsHSLTAt X x K)
    (hClosed : IsClosed[whiskerGroupTopology x] (K : Set (FundamentalGroup X x))) :
    IsHomotopicallyHausdorffRel X x K := by
  rw [isHomotopicallyHausdorffRel_iff]
  intro y β g hg
  obtain ⟨U, hU, hx, hdisj⟩ :=
    (isClosed_whiskerGroupTopology_iff_disjoint_coset K).mp hClosed g hg
  obtain ⟨V, hV, hy, hsub⟩ := hSLT β hU hx
  refine ⟨V, hV, hy, disjoint_left.mpr fun p hp hcoset ↦ ?_⟩
  obtain ⟨d, hd, k₂, hk₂, rfl⟩ := Set.mem_mul.mp (hsub hp)
  obtain ⟨k₁, hk₁, heq⟩ := Set.mem_smul_set.mp hcoset
  have heq' : g * k₁ = d * k₂ := heq
  refine disjoint_left.mp hdisj hd ?_
  rw [Set.mem_smul_set]
  refine ⟨k₁ * k₂⁻¹, K.mul_mem hk₁ (K.inv_mem hk₂), ?_⟩
  change g * (k₁ * k₂⁻¹) = d
  calc
    g * (k₁ * k₂⁻¹) = (g * k₁) * k₂⁻¹ := by group
    _ = (d * k₂) * k₂⁻¹ := by rw [heq']
    _ = d := by group

/-- In an `H`-SLT space, `X` is homotopically Hausdorff relative to `H_α` if and only if `H_α` is
closed in `π₁^{wh}(X, x)` for every path `α : Path x₀ x`. -/
theorem isHomotopicallyHausdorffRel_basepointChange_iff_isClosed_whisker
    {X : Type*} [TopologicalSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hSLT : IsHSLT X x₀ H) {x : X} (α : Path x₀ x) :
    IsHomotopicallyHausdorffRel X x (FundamentalGroup.basepointChangeSubgroup α H) ↔
      IsClosed[whiskerGroupTopology x]
        (FundamentalGroup.basepointChangeSubgroup α H : Set (FundamentalGroup X x)) :=
  ⟨isClosed_whisker_of_isHomotopicallyHausdorffRel,
    isHomotopicallyHausdorffRel_of_isClosed_whisker (hSLT α)⟩

/-- Basepoint specialization: if `X` is `H`-SLT at `x₀`, then `X` is homotopically Hausdorff
relative to `H` if and only if `H` is closed in `π₁^{wh}(X, x₀)`. -/
theorem isHomotopicallyHausdorffRel_iff_isClosed_whisker
    {X : Type*} [TopologicalSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hSLT : IsHSLTAt X x₀ H) :
    IsHomotopicallyHausdorffRel X x₀ H ↔
      IsClosed[whiskerGroupTopology x₀] (H : Set (FundamentalGroup X x₀)) :=
  ⟨isClosed_whisker_of_isHomotopicallyHausdorffRel,
    isHomotopicallyHausdorffRel_of_isClosed_whisker hSLT⟩

/-! ### Coincidence of lasso and whisker topologies under strong H-SLT -/

/-- If the lasso and whisker topologies coincide on `X̃_{H_α}` for every path `α : Path x₀ x`, then
`X` is a strong `H`-SLT space (holding unconditionally for every topological space `X` and subgroup
`H`). -/
theorem isStrongHSLT_of_lassoTopology_eq_whiskerTopology
    {X : Type*} [TopologicalSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (heq : ∀ ⦃x : X⦄ (α : Path x₀ x),
      lassoTopology x (FundamentalGroup.basepointChangeSubgroup α H) =
        whiskerTopology x (FundamentalGroup.basepointChangeSubgroup α H)) :
    IsStrongHSLT X x₀ H := by
  intro x δ y U hU hx
  let K : Subgroup (FundamentalGroup X x) := FundamentalGroup.basepointChangeSubgroup δ H
  have hopen_wh : IsOpen[whiskerTopology x K]
      (whiskerBasicOpen K (mkQuotient K (Path.refl x)) U) :=
    isOpen_whiskerBasicOpen K (mkQuotient K (Path.refl x)) hU (by simpa using hx)
  have hopen_l : IsOpen[lassoTopology x K]
      (whiskerBasicOpen K (mkQuotient K (Path.refl x)) U) := by
    rwa [heq δ]
  obtain ⟨𝒲, U₀, h𝒲, _, _, hsub⟩ := isOpen_lassoTopology_iff.mp hopen_l
    (mkQuotient K (Path.refl x)) (mem_whiskerBasicOpen_self (by simpa using hx))
  obtain ⟨V, hV𝒲, hyV⟩ := mem_sUnion.mp (h𝒲.2 ▸ mem_univ y)
  refine ⟨V, h𝒲.1 V hV𝒲, hyV, fun η g hg ↦ ?_⟩
  have hg_sp : g ∈ spanierSubgroup 𝒲 x :=
    pathLoopSubgroup_le_spanierSubgroup hV𝒲 η hyV hg
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep g.toPath
  have hfrom_γ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
    congrArg CategoryTheory.End.of hγ
  rw [← hfrom_γ] at hg_sp ⊢
  have hmem_l : mkQuotient K γ ∈ lassoBasicOpen K (mkQuotient K (Path.refl x)) 𝒲 U₀ := by
    rw [mem_lassoBasicOpen_mkQuotient_iff]
    refine ⟨x, γ, Path.refl x, hg_sp, ?_, ?_⟩
    · intro _
      have hxU₀ : x ∈ U₀ := by
        simpa using ‹TauCeti.UniversalCover.subgroupQuotientProj x K
          (mkQuotient K (Path.refl x)) ∈ U₀›
      exact hxU₀
    · refine (mkQuotient_eq_of_homotopic K ?_).symm
      exact ((Path.Homotopic.refl_trans γ).hcomp (.refl (Path.refl x))).trans
        (Path.Homotopic.trans_refl γ)
  have hmem_wh : mkQuotient K γ ∈ whiskerBasicOpen K (mkQuotient K (Path.refl x)) U :=
    hsub hmem_l
  obtain ⟨z, θ, hθU, hmk_eq⟩ := mem_whiskerBasicOpen_mkQuotient_iff.mp hmem_wh
  have hxz : x = z := by
    simpa using congrArg (TauCeti.UniversalCover.subgroupQuotientProj x K) hmk_eq
  subst hxz
  have hmk_eq' : mkQuotient K γ = mkQuotient K θ :=
    hmk_eq.trans (mkQuotient_eq_of_homotopic K (Path.Homotopic.refl_trans θ))
  have hk : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans θ.symm)) ∈ K :=
    (mkQuotient_eq_iff K).mp hmk_eq'
  rw [fromPath_mk_trans, fromPath_mk_symm] at hk
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk θ),
    fromPath_mem_openLoopSubgroup hx hθU,
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk θ))⁻¹ *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ),
    hk, ?_⟩
  group

private theorem lassoTopology_eq_whiskerTopology_of_isStrongHSLT
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] {x : X}
    {K : Subgroup (FundamentalGroup X x)} (hQN : IsLocallyQuasinormal K)
    (hSLT : IsStrongHSLT X x K) :
    lassoTopology x K = whiskerTopology x K := by
  classical
  apply le_antisymm _ (whiskerTopology_le_lassoTopology x K)
  rw [whiskerTopology_def, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨q₀, U, hU, _, rfl⟩
  rw [Set.mem_ofPred_eq, isOpen_lassoTopology_iff]
  intro q hq
  have hyU : TauCeti.UniversalCover.subgroupQuotientProj x K q ∈ U :=
    subgroupQuotientProj_mem_of_mem_whiskerBasicOpen hq
  rw [← whiskerBasicOpen_eq_of_mem hq]
  set y := TauCeti.UniversalCover.subgroupQuotientProj x K q
  obtain ⟨β, hqβ⟩ := exists_rep_mkQuotient K q
  obtain ⟨V, hV, hyV, hVU, hcomm⟩ := hQN.exists_openLoopSubgroup_mul_comm β hU hyU
  let K_β : Subgroup (FundamentalGroup X y) := FundamentalGroup.basepointChangeSubgroup β K
  let MK : Subgroup (FundamentalGroup X y) :=
    mul_subgroup_of_comm K_β (openLoopSubgroup V hyV) hcomm
  choose W₀ hW₀_open hzW₀ hW₀_sub using fun z : X ↦ (hSLT β) z hV hyV
  let W_raw : X → Set X := fun z ↦ if z = y then W₀ y ∩ V else W₀ z
  have hW_raw_open : ∀ z, IsOpen (W_raw z) := by
    intro z
    dsimp only [W_raw]
    split_ifs with hz
    · exact (hW₀_open y).inter hV
    · exact hW₀_open z
  have hzW_raw : ∀ z, z ∈ W_raw z := by
    intro z
    dsimp only [W_raw]
    split_ifs with hz
    · subst hz
      exact ⟨hzW₀ y, hyV⟩
    · exact hzW₀ z
  have hW_raw_sub : ∀ z, W_raw z ⊆ W₀ z := by
    intro z
    dsimp only [W_raw]
    split_ifs with hz
    · subst hz
      exact inter_subset_left
    · exact Subset.rfl
  let W : X → Set X := fun z ↦ pathComponentIn (W_raw z) z
  have hW_open : ∀ z, IsOpen (W z) := fun z ↦ (hW_raw_open z).pathComponentIn z
  have hzW : ∀ z, z ∈ W z := fun z ↦ mem_pathComponentIn_self (hzW_raw z)
  let 𝒲 : Set (Set X) := Set.range W
  have h𝒲_cov : IsOpenCover 𝒲 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact hW_open z
    · rw [sUnion_eq_univ_iff]
      exact fun z ↦ ⟨W z, ⟨z, rfl⟩, hzW z⟩
  have hWy_sub_U : W y ⊆ U := by
    refine pathComponentIn_subset.trans ?_
    have hWy : W_raw y = W₀ y ∩ V := by simp [W_raw]
    rw [hWy]
    exact inter_subset_right.trans hVU
  have hsp_le : spanierSubgroup 𝒲 y ≤ MK := by
    rw [spanierSubgroup_le_iff]
    rintro _ ⟨z, rfl⟩ z' hz' α_z'
    refine pathLoopSubgroup_pathComponentIn_le (hzW_raw z) (fun η ↦ ?_) hz' α_z'
    exact (pathLoopSubgroup_mono η (hW_raw_sub z) (hzW_raw z) (hzW₀ z)).trans (hW₀_sub z η)
  refine ⟨𝒲, W y, h𝒲_cov, ⟨y, rfl⟩, hzW y, ?_⟩
  rw [hqβ]
  intro r hr
  obtain ⟨z, γ, δ, hγ_sp, hδ_Wy, rfl⟩ := mem_lassoBasicOpen_mkQuotient_iff.mp hr
  have hγ_MK : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∈ MK := hsp_le hγ_sp
  obtain ⟨d, hd, k', hk', hdk'⟩ := (mem_mul_subgroup_of_comm_iff K_β _ hcomm).mp hγ_MK
  obtain ⟨θ, hθV, rfl⟩ := mem_openLoopSubgroup_iff.mp hd
  obtain ⟨k, hkK, hk_eq⟩ := (FundamentalGroup.mem_basepointChangeSubgroup β K k').mp hk'
  obtain ⟨κ, hκ⟩ := Quotient.exists_rep k.toPath
  have hfrom_κ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk κ) = k :=
    congrArg CategoryTheory.End.of hκ
  rw [← hfrom_κ] at hkK
  have hk'_from : k' =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((β.symm.trans κ).trans β)) := by
    rw [← hk_eq, ← hfrom_κ, mulEquivOfPath_fromPath]
  have hfg_eq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((β.symm.trans κ).trans β).trans θ)) := by
    rw [fromPath_mk_trans, ← hk'_from]
    exact hdk'.symm
  have hγ_eq : Path.Homotopic.Quotient.mk γ =
      Path.Homotopic.Quotient.mk (((β.symm.trans κ).trans β).trans θ) :=
    congrArg FundamentalGroup.toPath hfg_eq
  rw [mem_whiskerBasicOpen_mkQuotient_iff]
  refine ⟨z, θ.trans δ, ?_, ?_⟩
  · intro t
    rw [Path.trans_apply]
    split_ifs
    · exact hVU (hθV _)
    · exact hWy_sub_U (hδ_Wy _)
  · rw [mkQuotient_eq_iff]
    have hloop : Path.Homotopic.Quotient.mk
        (((β.trans γ).trans δ).trans (β.trans (θ.trans δ)).symm) =
        Path.Homotopic.Quotient.mk κ := by
      simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm]
      rw [hγ_eq]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc, quot_trans_symm_cancel,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
    rwa [hloop]

/-- In a locally path-connected space `X` with locally quasinormal subgroup `H ≤ π₁(X, x₀)`, `X` is
a strong `H`-SLT space if and only if the lasso and whisker topologies on `X̃_{H_α}` coincide for
every path `α : Path x₀ x`. -/
theorem isStrongHSLT_iff_lassoTopology_eq_whiskerTopology
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} (hQN : IsLocallyQuasinormal H) :
    IsStrongHSLT X x₀ H ↔
      ∀ ⦃x : X⦄ (α : Path x₀ x),
        lassoTopology x (FundamentalGroup.basepointChangeSubgroup α H) =
          whiskerTopology x (FundamentalGroup.basepointChangeSubgroup α H) :=
  ⟨fun hSLT _ α ↦
    lassoTopology_eq_whiskerTopology_of_isStrongHSLT (hQN.basepointChange α)
      (hSLT.basepointChange α),
    isStrongHSLT_of_lassoTopology_eq_whiskerTopology⟩

/-- Under `IsLocallyQuasinormal H` and `IsStrongHSLT X x₀ H` in a locally path-connected space `X`,
the subspace topologies induced on the fiber `p_{H_α}⁻¹({x})` by the whisker and lasso topologies on
`X̃_{H_α}` coincide for every path `α : Path x₀ x`. -/
theorem induced_fiber_whiskerTopology_eq_lassoTopology
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hQN : IsLocallyQuasinormal H) (hSLT : IsStrongHSLT X x₀ H)
    {x : X} (α : Path x₀ x) :
    TopologicalSpace.induced
      (Subtype.val : (TauCeti.UniversalCover.subgroupQuotientProj x
        (FundamentalGroup.basepointChangeSubgroup α H) ⁻¹' {x}) → _)
      (whiskerTopology x (FundamentalGroup.basepointChangeSubgroup α H)) =
    TopologicalSpace.induced
      (Subtype.val : (TauCeti.UniversalCover.subgroupQuotientProj x
        (FundamentalGroup.basepointChangeSubgroup α H) ⁻¹' {x}) → _)
      (lassoTopology x (FundamentalGroup.basepointChangeSubgroup α H)) := by
  rw [(isStrongHSLT_iff_lassoTopology_eq_whiskerTopology hQN).mp hSLT α]

/-- In a locally path-connected strong SLT space `(X, x₀)`, the whisker and lasso topologies on
`π₁(X, x₀)` coincide (`π₁^{wh}(X, x₀) = π₁^l(X, x₀)`). -/
theorem whiskerGroupTopology_eq_lassoGroupTopology_of_isStrongSLT
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {x₀ : X} (hSLT : IsStrongSLT X x₀) :
    whiskerGroupTopology x₀ = lassoGroupTopology x₀ := by
  have heq := (isStrongHSLT_iff_lassoTopology_eq_whiskerTopology
    (isLocallyQuasinormal_bot x₀)).mp hSLT (Path.refl x₀)
  rw [basepointChangeSubgroup_refl] at heq
  rw [whiskerGroupTopology_def, lassoGroupTopology_def, heq]

/-! ### Equality of small-loop and Spanier subgroups -/

/-- If `X` is locally path-connected and strong `H`-SLT at `x₀` for a locally quasinormal subgroup
`H ≤ π₁^s(X, x₀)`, then the small-loop subgroup and Spanier group at `x₀` coincide:
`π₁^s(X, x₀) = π₁^{sp}(X, x₀)`. -/
theorem smallLoopGroup_eq_spanierGroup_of_isStrongHSLTAt
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hQN : IsLocallyQuasinormal H) (hH_small : H ≤ smallLoopGroup X x₀)
    (hSLT : IsStrongHSLTAt X x₀ H) :
    smallLoopGroup X x₀ = spanierGroup X x₀ := by
  apply le_antisymm (smallLoopGroup_le_spanierGroup X x₀)
  intro g hg
  rw [mem_smallLoopGroup_iff]
  intro U hU hx₀
  obtain ⟨V, hV, hx₀V, hVU, hcomm⟩ := hQN.exists_openLoopSubgroup_mul_comm_base hU hx₀
  let MH : Subgroup (FundamentalGroup X x₀) :=
    mul_subgroup_of_comm H (openLoopSubgroup V hx₀V) hcomm
  choose W₀ hW₀_open hzW₀ hW₀_sub using fun z : X ↦ hSLT z hV hx₀V
  let W : X → Set X := fun z ↦ pathComponentIn (W₀ z) z
  let 𝒲 : Set (Set X) := Set.range W
  have h𝒲_cov : IsOpenCover 𝒲 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact (hW₀_open z).pathComponentIn z
    · rw [sUnion_eq_univ_iff]
      exact fun z ↦ ⟨W z, ⟨z, rfl⟩, mem_pathComponentIn_self (hzW₀ z)⟩
  have hsp_le : spanierSubgroup 𝒲 x₀ ≤ MH := by
    rw [spanierSubgroup_le_iff]
    rintro _ ⟨z, rfl⟩ x hx α
    exact pathLoopSubgroup_pathComponentIn_le (hzW₀ z) (hW₀_sub z) hx α
  have hg_MH : g ∈ MH := hsp_le (mem_spanierGroup_iff.mp hg 𝒲 h𝒲_cov)
  obtain ⟨d, hd, h, hh, rfl⟩ := (mem_mul_subgroup_of_comm_iff H _ hcomm).mp hg_MH
  have hhV : h ∈ openLoopSubgroup V hx₀V :=
    mem_smallLoopGroup_iff.mp (hH_small hh) V hV hx₀V
  exact openLoopSubgroup_mono hVU hx₀V hx₀ ((openLoopSubgroup V hx₀V).mul_mem hd hhV)

/-- If `X` is locally path-connected and strong SLT at `x₀`, then `π₁^s(X, x₀) = π₁^{sp}(X, x₀)`. -/
theorem smallLoopGroup_eq_spanierGroup_of_isStrongSLTAt
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {x₀ : X} (hSLT : IsStrongSLTAt X x₀) :
    smallLoopGroup X x₀ = spanierGroup X x₀ :=
  smallLoopGroup_eq_spanierGroup_of_isStrongHSLTAt (isLocallyQuasinormal_bot x₀) bot_le hSLT

end Papers.arxiv_2302_13746
