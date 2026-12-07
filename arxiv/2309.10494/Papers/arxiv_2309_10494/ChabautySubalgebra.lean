module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tattwamasi Amrutam, Yair Hartman, Hanna
   Oppelmayer, "On the amenable subalgebras of group von Neumann algebras", arXiv:2309.10494v3,
   https://arxiv.org/abs/2309.10494v2, DOI: https://doi.org/10.1016/j.jfa.2024.110718. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.Chabauty
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2309_10494.Defs

import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.ZMod.Basic
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Chabauty Subalgebras, IRSs, and an IRA Not Coming From an IRS (`arXiv:2309.10494`, Section 4.1)

Formalization of Section 4.1 of Amrutam, Hartman, and Oppelmayer (*J. Funct. Anal.* 2025) under
standard Lean axioms:

* **Proposition 4.1 (`ex:IRAfromIRS`)**: `subgroupToSubVNA G : ChabautySubgroups G →
  SubVonNeumannAlgebra L(G)` (`H ↦ L(H)`) is `G`-equivariant and continuous for countable discrete
  `G`.
* **Example 4.2**: pushing forward an Invariant Random Subgroup (`IsIRS G μ`) yields an
  Invariant Random Subalgebra (`IsIRA G L(G)`).
* **Example 4.3 (`Ex: IRAs not coming from IRSs`)**: on `Lamplighter3 = ℤ ⋊ (ℤ →₀ ZMod 3)`,
  `lamplighterAlg S` (`M_S`) is nontrivial and non-subgroup for nonempty `S ⊆ ℤ`, satisfies
  `M_S = M_ℤ ⊓ L(Λ_S)` and `g • M_S = M_{gS}`, and pushing forward the product Bernoulli measure
  yields `bernoulliIRA` assigning measure `0` to the range of `subgroupToSubVNA Lamplighter3`.
* **Counterexamples (`README.md#formalization-notes`)**: `M_∅ = ⊥ = L(⊥)` and
  `(1, 0) • M_{0} ≠ M_{0}`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2309_10494

open VonNeumannAlgebra

/-! ### Section 1: Chabauty-to-Subalgebra Map and IRAs from IRSs (Proposition 4.1 & Example 4.2)
-/

section Proposition41

/-- Scoped Borel measurable space structure on `TopologicalGroup.ChabautySubgroups G`. -/
noncomputable scoped instance instMeasurableSpaceChabautySubgroups (G : Type*)
    [Group G] [TopologicalSpace G] :
    MeasurableSpace (TopologicalGroup.ChabautySubgroups G) :=
  borel (TopologicalGroup.ChabautySubgroups G)

/-- Scoped Borel space witness for `TopologicalGroup.ChabautySubgroups G`. -/
scoped instance instBorelSpaceChabautySubgroups (G : Type*) [Group G] [TopologicalSpace G] :
    BorelSpace (TopologicalGroup.ChabautySubgroups G) :=
  ⟨rfl⟩

/-- The canonical inclusion `H ↦ L(H)` from the Chabauty space of closed subgroups of `G` into
`SubVonNeumannAlgebra (groupVonNeumannAlgebra G)`. -/
noncomputable def subgroupToSubVNA (G : Type*) [Group G] [TopologicalSpace G] :
    TopologicalGroup.ChabautySubgroups G → SubVonNeumannAlgebra (groupVonNeumannAlgebra G) :=
  fun H ↦ ⟨EffrosMarechal.ofVNA (subgroupVonNeumannAlgebra G H.toClosedSubgroup.toSubgroup),
    subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra _⟩

/-- Definitional unfolding of `subgroupToSubVNA`. -/
theorem subgroupToSubVNA_def (G : Type*) [Group G] [TopologicalSpace G] :
    subgroupToSubVNA G = fun H ↦
      ⟨EffrosMarechal.ofVNA (subgroupVonNeumannAlgebra G H.toClosedSubgroup.toSubgroup),
        subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra _⟩ := by rfl

/-- Underlying `EffrosMarechal` element of `subgroupToSubVNA G H`. -/
@[simp, grind =]
theorem subgroupToSubVNA_coe (G : Type*) [Group G] [TopologicalSpace G]
    (H : TopologicalGroup.ChabautySubgroups G) :
    (subgroupToSubVNA G H).1 =
      EffrosMarechal.ofVNA (subgroupVonNeumannAlgebra G H.toClosedSubgroup.toSubgroup) := by rfl

/-- Underlying von Neumann algebra of `subgroupToSubVNA G H`. -/
@[grind =]
theorem subgroupToSubVNA_toVNA (G : Type*) [Group G] [TopologicalSpace G]
    (H : TopologicalGroup.ChabautySubgroups G) :
    (subgroupToSubVNA G H).1.toVNA =
      subgroupVonNeumannAlgebra G H.toClosedSubgroup.toSubgroup := by rfl

/-- A left regular unitary `λ_g` lies in `L(H)` if and only if `g ∈ H`. -/
theorem leftRegularCLM_mem_subgroupVonNeumannAlgebra_iff {G : Type*} [Group G]
    {H : Subgroup G} {g : G} :
    leftRegularCLM G g ∈ subgroupVonNeumannAlgebra G H ↔ g ∈ H := by
  refine ⟨fun hmem ↦ ?_, fun hg ↦ leftRegularCLM_mem_subgroupVonNeumannAlgebra hg⟩
  by_contra hgH
  have htr := (mem_subgroupVonNeumannAlgebra_iff_fourier H).mp hmem
  have hzero := htr.2 g hgH
  have hmul : (⟨leftRegularCLM G g, htr.1⟩ : groupVonNeumannAlgebra G) *
      star (leftRegularElem G g) = 1 := Subtype.ext <| by
    change leftRegularCLM G g * star (leftRegularCLM G g) = 1
    exact (Unitary.mem_iff.mp (leftRegularCLM_mem_unitary g)).2
  rw [hmul, (isTracialState_groupTrace G).map_one] at hzero; exact one_ne_zero hzero

/-- `subgroupToSubVNA G` is injective. -/
theorem subgroupToSubVNA_injective (G : Type*) [Group G] [TopologicalSpace G] :
    Function.Injective (subgroupToSubVNA G) := by
  intro H₁ H₂ hEq
  have hVNA : subgroupVonNeumannAlgebra G H₁.toClosedSubgroup.toSubgroup =
      subgroupVonNeumannAlgebra G H₂.toClosedSubgroup.toSubgroup :=
    congrArg (fun N ↦ N.1.toVNA) hEq
  ext g; change g ∈ H₁.toClosedSubgroup.toSubgroup ↔ g ∈ H₂.toClosedSubgroup.toSubgroup
  rw [← leftRegularCLM_mem_subgroupVonNeumannAlgebra_iff (G := G),
    ← leftRegularCLM_mem_subgroupVonNeumannAlgebra_iff (G := G), hVNA]

/-- Equivariance of `subgroupToSubVNA G` under the conjugation action of `G`. -/
theorem subgroupToSubVNA_smul (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G) (H : TopologicalGroup.ChabautySubgroups G) :
    subgroupToSubVNA G (g • H) = g • subgroupToSubVNA G H := by
  apply Subtype.ext; apply EffrosMarechal.ext
  rw [subgroupToSubVNA_toVNA, subGroupVN_smul_toVNA, subgroupToSubVNA_toVNA,
    subgroupVonNeumannAlgebra_conj]
  congr 1; ext x
  change g⁻¹ * x * g ∈ H.toClosedSubgroup.toSubgroup ↔
    x ∈ Subgroup.map (MulAut.conj g).toMonoidHom H.toClosedSubgroup.toSubgroup
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun hx ↦ ⟨g⁻¹ * x * g, hx, by group⟩, fun ⟨y, hy, hyEq⟩ ↦ by
    rw [← hyEq]; simpa [mul_assoc] using hy⟩

private lemma tendsto_sot_of_norm_bdd_of_tendsto_delta_one {G : Type*} [Group G]
    {b : ℕ → groupVonNeumannAlgebra G} {x : groupVonNeumannAlgebra G} {C : ℝ}
    (hb_norm : ∀ n, ‖(b n).1‖ ≤ C)
    (hb_orb : Tendsto (fun n ↦ (b n).1 (groupDelta (1 : G))) atTop
      (𝓝 (x.1 (groupDelta (1 : G))))) :
    Tendsto (fun n ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
        (lp (fun _ : G ↦ ℂ) 2) (lp (fun _ : G ↦ ℂ) 2) (b n).1) atTop
      (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
        (lp (fun _ : G ↦ ℂ) 2) (lp (fun _ : G ↦ ℂ) 2) x.1)) := by
  let δ₁ := groupDelta (1 : G)
  have hcyc := (isTracialCyclicVector_groupDelta_one G).isCyclic_commutant
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr fun ξ ↦ ?_
  change Tendsto (fun n ↦ (b n).1 ξ) atTop (𝓝 (x.1 ξ))
  have hcomm_orb (T : (groupVonNeumannAlgebra G).commutant) :
      Tendsto (fun n ↦ (b n).1 (T.1 δ₁)) atTop (𝓝 (x.1 (T.1 δ₁))) := by
    have hbn : (fun n ↦ (b n).1 (T.1 δ₁)) = (fun n ↦ T.1 ((b n).1 δ₁)) := funext fun n ↦ by
      simpa only [mul_apply_eq_comp] using
        DFunLike.congr_fun (mem_commutant_iff.mp T.2 (b n).1 (b n).2) δ₁
    have hx : x.1 (T.1 δ₁) = T.1 (x.1 δ₁) := by
      simpa only [mul_apply_eq_comp] using
        DFunLike.congr_fun (mem_commutant_iff.mp T.2 x.1 x.2) δ₁
    rw [hbn, hx]; exact (T.1.continuous.tendsto (x.1 δ₁)).comp hb_orb
  let R : ℝ := max C ‖x.1‖ + 1
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg x.1) (by linarith [le_max_right C ‖x.1‖])
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, hT_ball, T, rfl⟩ := hcyc.denseRange_orbit.inter_open_nonempty
    (Metric.ball ξ (ε / (3 * R))) Metric.isOpen_ball ⟨ξ, Metric.mem_ball_self (by positivity)⟩
  have hT_dist : ‖T.1 δ₁ - ξ‖ < ε / (3 * R) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hT_ball
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hcomm_orb T) (ε / 3) (by positivity)
  have hstep : ∀ (A : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)
      (v : lp (fun _ : G ↦ ℂ) 2), ‖A‖ ≤ R → ‖v‖ < ε / (3 * R) → ‖A v‖ < ε / 3 :=
    fun A v hA hv ↦ by
      calc ‖A v‖ ≤ R * ‖v‖ := A.le_of_opNorm_le hA v
        _ < R * (ε / (3 * R)) := mul_lt_mul_of_pos_left hv hR_pos
        _ = ε / 3 := by field_simp
  refine ⟨N₀, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  have hdecomp : (b n).1 ξ - x.1 ξ =
      (b n).1 (ξ - T.1 δ₁) + ((b n).1 (T.1 δ₁) - x.1 (T.1 δ₁)) + x.1 (T.1 δ₁ - ξ) := by
    simp only [map_sub]; abel
  have h1 := hstep (b n).1 (ξ - T.1 δ₁) ((hb_norm n).trans (by linarith [le_max_left C ‖x.1‖]))
    (by simpa [norm_sub_rev] using hT_dist)
  have h2 : ‖(b n).1 (T.1 δ₁) - x.1 (T.1 δ₁)‖ < ε / 3 := by simpa [dist_eq_norm] using hN₀ n hn
  have h3 := hstep x.1 (T.1 δ₁ - ξ) (by linarith [le_max_right C ‖x.1‖]) hT_dist
  rw [hdecomp]
  linarith [norm_add_le ((b n).1 (ξ - T.1 δ₁) + ((b n).1 (T.1 δ₁) - x.1 (T.1 δ₁)))
    (x.1 (T.1 δ₁ - ξ)), norm_add_le ((b n).1 (ξ - T.1 δ₁)) ((b n).1 (T.1 δ₁) - x.1 (T.1 δ₁))]

private lemma eventually_mem_subgroupVNA_of_mem_adjoin {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {H : ℕ → TopologicalGroup.ChabautySubgroups G}
    {H₀ : TopologicalGroup.ChabautySubgroups G} (hH : Tendsto H atTop (𝓝 H₀))
    {t : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2}
    (ht : t ∈ StarAlgebra.adjoin ℂ (leftRegularCLM G '' (H₀ : Set G))) :
    ∀ᶠ n in atTop, t ∈ subgroupVonNeumannAlgebra G (H n).toClosedSubgroup.toSubgroup := by
  induction ht using StarAlgebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨h, hhH₀, rfl⟩
    have hhit : ∀ᶠ n in atTop, ((H n : Set G) ∩ {h}).Nonempty :=
      (TopologicalSpace.ChabautyCloseds.tendsto_nhds_iff.mp
        (TopologicalGroup.ChabautySubgroups.continuous_toChabautyCloseds.tendsto H₀ |>.comp hH)).2
        {h} (isOpen_discrete _) ⟨h, hhH₀, rfl⟩
    exact hhit.mono fun n ⟨y, hyHn, hyh⟩ ↦
      leftRegularCLM_mem_subgroupVonNeumannAlgebra ((mem_singleton_iff.mp hyh) ▸ hyHn)
  | algebraMap c => exact Eventually.of_forall fun n ↦ algebraMap_mem _ c
  | add _ _ _ _ iha ihb => exact (iha.and ihb).mono fun _ ⟨ha, hb⟩ ↦ add_mem ha hb
  | mul _ _ _ _ iha ihb => exact (iha.and ihb).mono fun _ ⟨ha, hb⟩ ↦ mul_mem ha hb
  | star _ _ iha => exact iha.mono fun _ ha ↦ star_mem ha

/-- **Proposition 4.1 (`ex:IRAfromIRS`)**: for a countable discrete group `G`, the map
`subgroupToSubVNA G : ChabautySubgroups G → SubVonNeumannAlgebra (groupVonNeumannAlgebra G)`
is continuous. -/
theorem continuous_subgroupToSubVNA (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Countable G] : Continuous (subgroupToSubVNA G) := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : G ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  rw [continuous_iff_seqContinuous]; intro H H₀ hH; rw [tendsto_subtype_rng]
  let H2 := lp (fun _ : G ↦ ℂ) 2
  let LH : ℕ → VonNeumannAlgebra H2 :=
    fun n ↦ subgroupVonNeumannAlgebra G (H n).toClosedSubgroup.toSubgroup
  let LH₀ : VonNeumannAlgebra H2 := subgroupVonNeumannAlgebra G H₀.toClosedSubgroup.toSubgroup
  change Tendsto (fun n ↦ EffrosMarechal.ofVNA (LH n)) atTop (𝓝 (EffrosMarechal.ofVNA LH₀))
  rw [EffrosMarechal.tendsto_atTop_iff_isEffrosMarechalLimit]; dsimp only
  have hsot_liminf : (LH₀ : Set (H2 →L[ℂ] H2)) ⊆
      sotStarLimInf (fun n ↦ (LH n : Set (H2 →L[ℂ] H2))) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨fun _ ↦ 0, fun _ ↦ zero_mem _, tendsto_const_nhds, tendsto_const_nhds⟩
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let x₁ : H2 →L[ℂ] H2 := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    let S : StarSubalgebra ℂ (H2 →L[ℂ] H2) :=
      StarAlgebra.adjoin ℂ (leftRegularCLM G '' (H₀ : Set G))
    have hS_cc : (S : Set (H2 →L[ℂ] H2)).centralizer.centralizer = (LH₀ : Set (H2 →L[ℂ] H2)) := by
      dsimp only [LH₀]
      rw [← coe_adjoin_of_star_subset (StarMemClass.star_coe_eq S).subset,
        adjoin_starAlgebraAdjoin, subgroupVonNeumannAlgebra_def]; rfl
    let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H2 H2
    have hx₁_cl : q x₁ ∈ closure (q '' ((S : Set _) ∩ Metric.closedBall 0 1)) := by
      rw [S.closure_image_toPointwiseConvergenceCLM_inter_closedBall, hS_cc]
      refine ⟨x₁, ⟨SMulMemClass.smul_mem _ hx, ?_⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_of_pos hxn, inv_mul_cancel₀ hxn.ne']
    have happrox : ∀ k : ℕ, ∃ t ∈ S, ‖t‖ ≤ 1 ∧
        ‖t (groupDelta 1) - x₁ (groupDelta 1)‖ < ((k + 1 : ℕ) : ℝ)⁻¹ := fun k ↦ by
      let U : Set (H2 →Lₚₜ[ℂ] H2) := (fun T ↦ T (groupDelta (1 : G))) ⁻¹'
        Metric.ball (x₁ (groupDelta 1)) ((k + 1 : ℕ) : ℝ)⁻¹
      obtain ⟨_, htU, ⟨t, ⟨htS, htball⟩, rfl⟩⟩ := mem_closure_iff_nhds.mp hx₁_cl U
        ((Metric.isOpen_ball.preimage (continuous_eval_const (groupDelta 1))).mem_nhds
          (Metric.mem_ball_self (by positivity)))
      rw [Metric.mem_closedBall, dist_zero_right] at htball
      rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at htU; exact ⟨t, htS, htball, htU⟩
    choose t htS htnorm htclose using happrox
    choose idx hidx using fun k : ℕ ↦
      Filter.eventually_atTop.mp (eventually_mem_subgroupVNA_of_mem_adjoin hH (htS k))
    let active : ℕ → Finset ℕ := fun n ↦ (Finset.range (n + 1)).filter (fun k ↦ idx k ≤ n)
    classical
    let z : ℕ → H2 →L[ℂ] H2 := fun n ↦
      if h : (active n).Nonempty then t ((active n).max' h) else 0
    let y : ℕ → H2 →L[ℂ] H2 := fun n ↦ ((‖x‖ : ℝ) : ℂ) • z n
    have hy_mem : ∀ n, y n ∈ LH n := fun n ↦ by
      dsimp only [y, z]; split_ifs with hne
      · exact SMulMemClass.smul_mem _ (hidx _ n (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2)
      · rw [smul_zero]; exact zero_mem _
    have hy_norm : ∀ n, ‖y n‖ ≤ ‖x‖ := fun n ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxn]
      dsimp only [z]; split_ifs
      · exact mul_le_of_le_one_right hxn.le (htnorm _)
      · simp [hxn.le]
    have hz_orb : Tendsto (fun n ↦ z n (groupDelta (1 : G))) atTop
        (𝓝 (x₁ (groupDelta (1 : G)))) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hε
      refine ⟨max k₀ (idx k₀), fun n hn ↦ ?_⟩
      have hk₀_mem : k₀ ∈ active n := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left _ _).trans hn)),
          (le_max_right _ _).trans hn⟩
      have hne : (active n).Nonempty := ⟨k₀, hk₀_mem⟩
      rw [show z n = t ((active n).max' hne) from by dsimp only [z]; split_ifs; rfl, dist_eq_norm]
      have hle : ((k₀ + 1 : ℕ) : ℝ) ≤ (((active n).max' hne + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Finset.le_max' (active n) k₀ hk₀_mem)
      exact (htclose ((active n).max' hne)).trans
        ((inv_anti₀ (by positivity) hle).trans_lt (by simpa [one_div] using hk₀))
    have hx_eq : ((‖x‖ : ℝ) : ℂ) • x₁ = x := by
      simp only [x₁, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hxn.ne',
        Complex.ofReal_one, one_smul]
    have hy_orb : Tendsto (fun n ↦ y n (groupDelta (1 : G))) atTop
        (𝓝 (x (groupDelta (1 : G)))) := by
      change Tendsto (fun n ↦ ((‖x‖ : ℝ) : ℂ) • z n (groupDelta (1 : G))) atTop _
      conv_rhs => rw [← hx_eq, smul_apply]
      exact hz_orb.const_smul ((‖x‖ : ℝ) : ℂ)
    have hx_G := subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra _ hx
    have hy_G : ∀ n, y n ∈ groupVonNeumannAlgebra G := fun n ↦
      subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra _ (hy_mem n)
    have hy_sot := tendsto_sot_of_norm_bdd_of_tendsto_delta_one
      (b := fun n ↦ (⟨y n, hy_G n⟩ : groupVonNeumannAlgebra G)) (x := ⟨x, hx_G⟩) hy_norm hy_orb
    have hy_star_orb : Tendsto (fun n ↦ (star (y n)) (groupDelta (1 : G))) atTop
        (𝓝 ((star x) (groupDelta (1 : G)))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have heq : (fun n ↦ ‖(star (y n)) (groupDelta (1 : G)) - (star x) (groupDelta (1 : G))‖) =
          fun n ↦ ‖y n (groupDelta (1 : G)) - x (groupDelta (1 : G))‖ := funext fun n ↦ by
        simpa [star_sub, sub_apply] using (isTracialCyclicVector_groupDelta_one G).norm_star_apply
          ⟨y n - x, sub_mem (hy_G n) hx_G⟩
      rw [heq]; exact tendsto_iff_norm_sub_tendsto_zero.mp hy_orb
    exact ⟨y, hy_mem, hy_sot, tendsto_sot_of_norm_bdd_of_tendsto_delta_one
      (b := fun n ↦ (⟨star (y n), star_mem (hy_G n)⟩ : groupVonNeumannAlgebra G))
      (x := ⟨star x, star_mem hx_G⟩) (fun n ↦ by simpa using hy_norm n) hy_star_orb⟩
  have hsot_sub_wot : sotStarLimInf (fun n ↦ (LH n : Set (H2 →L[ℂ] H2))) ⊆
      wotLimSup (fun n ↦ (LH n : Set (H2 →L[ℂ] H2))) := by
    rintro T ⟨g, hgM, hg_sot, -⟩
    obtain ⟨C, hC⟩ := ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise
      (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hg_sot)
    exact mem_wotLimSup_of_tendsto_subnet tendsto_id hgM hC
      (ContinuousLinearMapWOT.continuous_ofPointwiseConvergenceCLM.continuousAt.tendsto.comp
        hg_sot)
  have hwot_limsup : wotLimSup (fun n ↦ (LH n : Set (H2 →L[ℂ] H2))) ⊆
      (LH₀ : Set (H2 →L[ℂ] H2)) := by
    intro x hx_wot
    have hx_G : x ∈ groupVonNeumannAlgebra G :=
      wotLimSup_subset_of_subset_isWOTClosed
        (fun n ↦ subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra _)
        (groupVonNeumannAlgebra G).isClosed_image_ofCLM hx_wot
    rw [SetLike.mem_coe, mem_subgroupVonNeumannAlgebra_iff_fourier]
    refine ⟨hx_G, fun g hg ↦ ?_⟩
    rw [groupTrace_mul_star_leftRegularElem]; change (x (groupDelta (1 : G))) g = 0
    rw [← inner_groupDelta_left g (x (groupDelta (1 : G)))]
    obtain ⟨C, hC⟩ := hx_wot
    have hdisj : ∀ᶠ n in atTop, g ∉ (H n).toClosedSubgroup.toSubgroup :=
      ((TopologicalSpace.ChabautyCloseds.tendsto_nhds_iff.mp
        (TopologicalGroup.ChabautySubgroups.continuous_toChabautyCloseds.tendsto H₀ |>.comp hH)).1
        {g} isCompact_singleton (disjoint_singleton_right.mpr hg)).mono
        fun _ hn ↦ disjoint_singleton_right.mp hn
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
    let U : Set (H2 →WOT[ℂ] H2) := (fun A ↦ ⟪groupDelta g, A (groupDelta (1 : G))⟫_ℂ) ⁻¹'
      Metric.ball ⟪groupDelta g, x (groupDelta (1 : G))⟫_ℂ ε
    have hU_open : IsOpen U := Metric.isOpen_ball.preimage
      (ContinuousLinearMapWOT.continuous_inner_apply continuous_id (groupDelta 1) (groupDelta g))
    obtain ⟨n, ⟨A, hAM, -, hAU⟩, hng⟩ :=
      ((hC U (hU_open.mem_nhds (Metric.mem_ball_self hε))).and_eventually hdisj).exists
    have hA_zero : ⟪groupDelta g, A (groupDelta (1 : G))⟫_ℂ = 0 := by
      rw [inner_groupDelta_left]
      have hfourier := ((mem_subgroupVonNeumannAlgebra_iff_fourier
        (H n).toClosedSubgroup.toSubgroup).mp hAM).2 g hng
      rwa [groupTrace_mul_star_leftRegularElem] at hfourier
    rw [mem_preimage, Metric.mem_ball, dist_comm, dist_eq_norm,
      ContinuousLinearMapWOT.ofCLM_apply, hA_zero, sub_zero] at hAU
    exact hAU.le
  refine ⟨Subset.antisymm hsot_liminf (hsot_sub_wot.trans hwot_limsup), Subset.antisymm ?_ ?_⟩
  · rw [← LH₀.centralizer_centralizer]
    exact Set.centralizer_subset (Set.centralizer_subset (hsot_liminf.trans hsot_sub_wot))
  · rw [← LH₀.centralizer_centralizer]
    exact Set.centralizer_subset (Set.centralizer_subset hwot_limsup)

end Proposition41

section Example42

/-- **Invariant Random Subgroup (IRS)**: a Borel probability measure on `ChabautySubgroups G` that
is invariant under the conjugation action of `G`. -/
def IsIRS (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (μ : Measure (TopologicalGroup.ChabautySubgroups G)) : Prop :=
  IsProbabilityMeasure μ ∧ SMulInvariantMeasure G (TopologicalGroup.ChabautySubgroups G) μ

/-- Definitional unfolding of `IsIRS`. -/
theorem isIRS_def (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (μ : Measure (TopologicalGroup.ChabautySubgroups G)) :
    IsIRS G μ = (IsProbabilityMeasure μ ∧
      SMulInvariantMeasure G (TopologicalGroup.ChabautySubgroups G) μ) := by rfl

/-- Characterization of `IsIRS` as a conjugation-invariant probability measure on
`ChabautySubgroups G`. -/
@[simp, grind =]
theorem isIRS_iff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {μ : Measure (TopologicalGroup.ChabautySubgroups G)} :
    IsIRS G μ ↔ IsProbabilityMeasure μ ∧
      SMulInvariantMeasure G (TopologicalGroup.ChabautySubgroups G) μ := Iff.rfl

/-- **Example 4.2**: for a countable discrete group `G`, pushing forward an IRS `μ` on
`ChabautySubgroups G` along `subgroupToSubVNA G` produces an IRA on
`SubVonNeumannAlgebra (groupVonNeumannAlgebra G)`. -/
theorem ira_of_irs (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
    {μ : Measure (TopologicalGroup.ChabautySubgroups G)} (hμ : IsIRS G μ) :
    IsIRA G (groupVonNeumannAlgebra G) (μ.map (subgroupToSubVNA G)) := by
  have _ : IsProbabilityMeasure μ := hμ.1
  have _ : SMulInvariantMeasure G (TopologicalGroup.ChabautySubgroups G) μ := hμ.2
  have hmeas : Measurable (subgroupToSubVNA G) := (continuous_subgroupToSubVNA G).measurable
  exact isIRA_iff.mpr ⟨(Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hμ.1,
    MeasureTheory.smulInvariantMeasure_map μ (subgroupToSubVNA G) (subgroupToSubVNA_smul G) hmeas⟩

end Example42

/-! ### Section 2: Example 4.3 — Lamplighter Group `ℤ ⋊ (ℤ →₀ ℤ/3ℤ)` and Symmetric Subalgebras
-/

section LamplighterGroup

/-- Shift automorphism of `ℤ →₀ ZMod 3` by `m : ℤ`, sending `f` to `k ↦ f (k + m)` (shifting
supports to the left by `m`). -/
noncomputable def lamplighterShiftAddEquiv (m : ℤ) : (ℤ →₀ ZMod 3) ≃+ (ℤ →₀ ZMod 3) where
  toFun f := f.mapDomain (fun k ↦ k - m)
  invFun f := f.mapDomain (fun k ↦ k + m)
  left_inv f := by
    dsimp only; rw [← Finsupp.mapDomain_comp]
    have hcomp : (fun k ↦ k + m) ∘ (fun k ↦ k - m) = id := funext fun k ↦ sub_add_cancel k m
    rw [hcomp, Finsupp.mapDomain_id]
  right_inv f := by
    dsimp only; rw [← Finsupp.mapDomain_comp]
    have hcomp : (fun k ↦ k - m) ∘ (fun k ↦ k + m) = id := funext fun k ↦ add_sub_cancel_right k m
    rw [hcomp, Finsupp.mapDomain_id]
  map_add' _ _ := Finsupp.mapDomain_add

/-- Coordinate evaluation formula for `lamplighterShiftAddEquiv`. -/
@[simp, grind =]
theorem lamplighterShiftAddEquiv_apply (m : ℤ) (f : ℤ →₀ ZMod 3) (k : ℤ) :
    lamplighterShiftAddEquiv m f k = f (k + m) := by
  change (f.mapDomain (Equiv.subRight m)) k = f ((Equiv.subRight m).symm k)
  exact Finsupp.mapDomain_equiv_apply (f := Equiv.subRight m) f k

/-- Inverse of `lamplighterShiftAddEquiv m` is `lamplighterShiftAddEquiv (-m)`. -/
@[simp]
theorem lamplighterShiftAddEquiv_symm (m : ℤ) :
    (lamplighterShiftAddEquiv m).symm = lamplighterShiftAddEquiv (-m) := by
  ext f k; rw [lamplighterShiftAddEquiv_apply]
  have h : (lamplighterShiftAddEquiv m).symm f = f.mapDomain (Equiv.addRight m) := rfl
  rw [h, Finsupp.mapDomain_equiv_apply (f := Equiv.addRight m) f k]; simp

/-- Action of `Multiplicative ℤ` on `Multiplicative (ℤ →₀ ZMod 3)` by shift automorphisms. -/
noncomputable def lamplighterShiftAut :
    Multiplicative ℤ →* MulAut (Multiplicative (ℤ →₀ ZMod 3)) where
  toFun m := (lamplighterShiftAddEquiv (Multiplicative.toAdd m)).toMultiplicative
  map_one' := MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective (Finsupp.ext fun k ↦ by
    change lamplighterShiftAddEquiv 0 (Multiplicative.toAdd x) k = Multiplicative.toAdd x k; simp)
  map_mul' m₁ m₂ := MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective (Finsupp.ext fun k ↦ by
    change lamplighterShiftAddEquiv (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)
        (Multiplicative.toAdd x) k =
      lamplighterShiftAddEquiv (Multiplicative.toAdd m₁)
        (lamplighterShiftAddEquiv (Multiplicative.toAdd m₂) (Multiplicative.toAdd x)) k
    simp [add_assoc])

/-- Evaluation formula for `lamplighterShiftAut`. -/
@[simp, grind =]
theorem lamplighterShiftAut_apply (m : Multiplicative ℤ) (x : Multiplicative (ℤ →₀ ZMod 3)) :
    lamplighterShiftAut m x =
      Multiplicative.ofAdd (lamplighterShiftAddEquiv (Multiplicative.toAdd m)
        (Multiplicative.toAdd x)) := by rfl

/-- The lamplighter group `Γ = ℤ ⋊ (ℤ →₀ ℤ/3ℤ)`. -/
abbrev Lamplighter3 : Type :=
  SemidirectProduct (Multiplicative (ℤ →₀ ZMod 3)) (Multiplicative ℤ) lamplighterShiftAut

/-- Scoped countability instance for `Lamplighter3`. -/
scoped instance instCountableLamplighter3 : Countable Lamplighter3 :=
  Function.Injective.countable
    (f := fun g : Lamplighter3 ↦ (Multiplicative.toAdd g.left, Multiplicative.toAdd g.right))
    fun _ _ h ↦ by
      rcases Prod.ext_iff.mp h with ⟨hl, hr⟩
      exact SemidirectProduct.ext (Multiplicative.toAdd.injective hl)
        (Multiplicative.toAdd.injective hr)

/-- Scoped discrete topology on `Lamplighter3`. -/
scoped instance instTopologicalSpaceLamplighter3 : TopologicalSpace Lamplighter3 := ⊥

/-- Scoped discrete-topology witness on `Lamplighter3`. -/
scoped instance instDiscreteTopologyLamplighter3 : DiscreteTopology Lamplighter3 := ⟨rfl⟩

/-- The additive subgroup `Lamps_S = {f : ℤ →₀ ZMod 3 | supp(f) ⊆ S}`. -/
def lampsS (S : Set ℤ) : AddSubgroup (ℤ →₀ ZMod 3) where
  carrier := {f : ℤ →₀ ZMod 3 | (f.support : Set ℤ) ⊆ S}
  zero_mem' := by simp
  add_mem' {a b} ha hb :=
    Subset.trans (by exact_mod_cast Finsupp.support_add) (Set.union_subset ha hb)
  neg_mem' {a} ha := by simpa using ha

/-- Definitional unfolding of `lampsS`. -/
theorem lampsS_def (S : Set ℤ) :
    (lampsS S : Set (ℤ →₀ ZMod 3)) = {f : ℤ →₀ ZMod 3 | (f.support : Set ℤ) ⊆ S} := by rfl

/-- Membership characterization for `lampsS S`. -/
@[simp, grind =]
theorem mem_lampsS_iff {S : Set ℤ} {f : ℤ →₀ ZMod 3} :
    f ∈ lampsS S ↔ (f.support : Set ℤ) ⊆ S := Iff.rfl

/-- Monotonicity of `lampsS`. -/
theorem lampsS_mono {S T : Set ℤ} (h : S ⊆ T) : lampsS S ≤ lampsS T :=
  fun _ hf ↦ Subset.trans hf h

/-- `lampsS ∅` is trivial. -/
@[simp]
theorem lampsS_empty : lampsS ∅ = ⊥ := by ext f; simp [Finsupp.support_eq_empty]

/-- The subgroup `Λ_S = {0} ⋉ Lamps_S` of `Lamplighter3`. -/
def lampSubgroup (S : Set ℤ) : Subgroup Lamplighter3 where
  carrier := {x : Lamplighter3 | x.right = 1 ∧ Multiplicative.toAdd x.left ∈ lampsS S}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    refine ⟨by simp [hx.1, hy.1], ?_⟩
    simp only [SemidirectProduct.mul_left, hx.1, map_one, MulAut.one_apply, toAdd_mul]
    exact add_mem hx.2 hy.2
  inv_mem' {x} hx := by
    refine ⟨by simp [hx.1], ?_⟩
    simp only [SemidirectProduct.inv_left, hx.1, inv_one, map_one, MulAut.one_apply, toAdd_inv]
    exact neg_mem hx.2

/-- Definitional unfolding of `lampSubgroup`. -/
theorem lampSubgroup_def (S : Set ℤ) :
    (lampSubgroup S : Set Lamplighter3) =
      {x : Lamplighter3 | x.right = 1 ∧ Multiplicative.toAdd x.left ∈ lampsS S} := by rfl

/-- Membership characterization for `lampSubgroup S`. -/
@[simp, grind =]
theorem mem_lampSubgroup_iff {S : Set ℤ} {x : Lamplighter3} :
    x ∈ lampSubgroup S ↔ x.right = 1 ∧ Multiplicative.toAdd x.left ∈ lampsS S := Iff.rfl

/-- Membership characterization in `lampSubgroup S` for lamp elements `inl (ofAdd f)`. -/
@[grind =]
theorem mem_lampSubgroup_inl_iff {S : Set ℤ} {f : ℤ →₀ ZMod 3} :
    SemidirectProduct.inl (Multiplicative.ofAdd f) ∈ lampSubgroup S ↔ f ∈ lampsS S := by
  simp [mem_lampSubgroup_iff]

/-- Monotonicity of `lampSubgroup`. -/
theorem lampSubgroup_mono {S T : Set ℤ} (h : S ⊆ T) : lampSubgroup S ≤ lampSubgroup T :=
  fun _ hx ↦ ⟨hx.1, lampsS_mono h hx.2⟩

/-- `lampSubgroup ∅` is trivial. -/
@[simp]
theorem lampSubgroup_empty : lampSubgroup ∅ = ⊥ := by
  ext x; rw [mem_lampSubgroup_iff, Subgroup.mem_bot, lampsS_empty, AddSubgroup.mem_bot]
  exact ⟨fun ⟨hr, hl⟩ ↦ by ext <;> simp [hr, hl], fun h ↦ by subst h; simp⟩

/-- The symmetric von Neumann subalgebra `M_S ≤ L(Λ_S)` generated by
`λ(0, f) + λ(0, -f)` for `f ∈ Lamps_S`. -/
noncomputable def lamplighterAlg (S : Set ℤ) :
    VonNeumannAlgebra (lp (fun _ : Lamplighter3 ↦ ℂ) 2) :=
  adjoin {T | ∃ f ∈ lampsS S,
    T = leftRegularCLM Lamplighter3 (SemidirectProduct.inl (Multiplicative.ofAdd f)) +
      leftRegularCLM Lamplighter3 (SemidirectProduct.inl (Multiplicative.ofAdd (-f)))}

/-- Definitional unfolding of `lamplighterAlg`. -/
theorem lamplighterAlg_def (S : Set ℤ) :
    lamplighterAlg S = adjoin {T | ∃ f ∈ lampsS S,
      T = leftRegularCLM Lamplighter3 (SemidirectProduct.inl (Multiplicative.ofAdd f)) +
        leftRegularCLM Lamplighter3 (SemidirectProduct.inl (Multiplicative.ofAdd (-f)))} := by
  rfl

/-- Symmetric generators `λ(0, f) + λ(0, -f)` belong to `lamplighterAlg S`. -/
theorem symmLeftRegular_mem_lamplighterAlg {S : Set ℤ} {f : ℤ →₀ ZMod 3} (hf : f ∈ lampsS S) :
    leftRegularCLM Lamplighter3 (SemidirectProduct.inl (Multiplicative.ofAdd f)) +
        leftRegularCLM Lamplighter3 (SemidirectProduct.inl (Multiplicative.ofAdd (-f))) ∈
      lamplighterAlg S :=
  subset_adjoin _ ⟨f, hf, rfl⟩

/-- Inclusion `lamplighterAlg S ≤ L(lampSubgroup S)`. -/
theorem lamplighterAlg_le_lampSubgroup (S : Set ℤ) :
    lamplighterAlg S ≤ subgroupVonNeumannAlgebra Lamplighter3 (lampSubgroup S) := by
  rw [lamplighterAlg_def, adjoin_le_iff]; rintro _ ⟨f, hf, rfl⟩
  exact add_mem
    (leftRegularCLM_mem_subgroupVonNeumannAlgebra (mem_lampSubgroup_inl_iff.mpr hf))
    (leftRegularCLM_mem_subgroupVonNeumannAlgebra (mem_lampSubgroup_inl_iff.mpr (neg_mem hf)))

/-- Inclusion `lamplighterAlg S ≤ L(Lamplighter3)`. -/
theorem lamplighterAlg_le_groupVonNeumannAlgebra (S : Set ℤ) :
    lamplighterAlg S ≤ groupVonNeumannAlgebra Lamplighter3 :=
  (lamplighterAlg_le_lampSubgroup S).trans (subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra _)

/-- Monotonicity of `lamplighterAlg`. -/
theorem lamplighterAlg_mono {S T : Set ℤ} (h : S ⊆ T) : lamplighterAlg S ≤ lamplighterAlg T := by
  rw [lamplighterAlg_def, lamplighterAlg_def]
  exact adjoin_mono fun _ ⟨f, hf, hEq⟩ ↦ ⟨f, lampsS_mono h hf, hEq⟩

/-- `lamplighterAlg S` viewed as an element of `SubVonNeumannAlgebra (L(Lamplighter3))`. -/
noncomputable def lamplighterAlgSubVNA (S : Set ℤ) :
    SubVonNeumannAlgebra (groupVonNeumannAlgebra Lamplighter3) :=
  ⟨EffrosMarechal.ofVNA (lamplighterAlg S), lamplighterAlg_le_groupVonNeumannAlgebra S⟩

/-- Definitional unfolding of `lamplighterAlgSubVNA`. -/
theorem lamplighterAlgSubVNA_def (S : Set ℤ) :
    lamplighterAlgSubVNA S =
      ⟨EffrosMarechal.ofVNA (lamplighterAlg S), lamplighterAlg_le_groupVonNeumannAlgebra S⟩ := by
  rfl

/-- Underlying `EffrosMarechal` element of `lamplighterAlgSubVNA S`. -/
@[simp, grind =]
theorem lamplighterAlgSubVNA_coe (S : Set ℤ) :
    (lamplighterAlgSubVNA S).1 = EffrosMarechal.ofVNA (lamplighterAlg S) := by rfl

/-- Underlying von Neumann algebra of `lamplighterAlgSubVNA S`. -/
@[grind =]
theorem lamplighterAlgSubVNA_toVNA (S : Set ℤ) :
    (lamplighterAlgSubVNA S).1.toVNA = lamplighterAlg S := by rfl

private lemma zmod3_eq_zero_of_eq_neg {a : ZMod 3} (h : a = -a) : a = 0 := by revert a h; decide

private lemma finsupp_zmod3_ne_neg_of_ne_zero {f : ℤ →₀ ZMod 3} (hf : f ≠ 0) : f ≠ -f := by
  intro h; apply hf; ext k; exact zmod3_eq_zero_of_eq_neg (DFunLike.congr_fun h k)

private lemma groupDelta_apply_self (g : Lamplighter3) : (groupDelta g) g = 1 := by
  rw [groupDelta_eq_single, lp.single_apply_self]

private lemma groupDelta_apply_ne {g h : Lamplighter3} (hne : h ≠ g) : (groupDelta g) h = 0 := by
  rw [groupDelta_eq_single]
  exact lp.single_apply_ne (E := fun _ : Lamplighter3 ↦ ℂ) 2 g (1 : ℂ) hne

private lemma mem_subL2_lamplighterAlg_iff (S : Set ℤ)
    (ξ : lp (fun _ : Lamplighter3 ↦ ℂ) 2) :
    ξ ∈ (lamplighterAlg S).cyclicSubspace (groupDelta (1 : Lamplighter3)) ↔
      (∀ g : Lamplighter3, g ∉ lampSubgroup S → ξ g = 0) ∧
        ∀ f : ℤ →₀ ZMod 3,
          ξ (SemidirectProduct.inl (Multiplicative.ofAdd f)) =
            ξ (SemidirectProduct.inl (Multiplicative.ofAdd (-f))) := by
  let δ₁ := groupDelta (1 : Lamplighter3)
  let inlL : (ℤ →₀ ZMod 3) → Lamplighter3 :=
    fun f ↦ SemidirectProduct.inl (Multiplicative.ofAdd f)
  let K_sub : Submodule ℂ (lp (fun _ : Lamplighter3 ↦ ℂ) 2) :=
    { carrier := {η | (∀ g : Lamplighter3, g ∉ lampSubgroup S → η g = 0) ∧
        ∀ f : ℤ →₀ ZMod 3, η (inlL f) = η (inlL (-f))}
      add_mem' := fun {a b} ha hb ↦
        ⟨fun g hg ↦ by simp only [lp.coeFn_add, Pi.add_apply, ha.1 g hg, hb.1 g hg, add_zero],
          fun f ↦ by simp only [lp.coeFn_add, Pi.add_apply, ha.2 f, hb.2 f]⟩
      zero_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
      smul_mem' := fun c {a} ha ↦
        ⟨fun g hg ↦ by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ha.1 g hg, mul_zero],
          fun f ↦ by simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ha.2 f]⟩ }
  have hK_closed : IsClosed (K_sub : Set (lp (fun _ : Lamplighter3 ↦ ℂ) 2)) := by
    have hEq : (K_sub : Set (lp (fun _ : Lamplighter3 ↦ ℂ) 2)) =
        (⋂ g : Lamplighter3, ⋂ (_ : g ∉ lampSubgroup S),
          {η : lp (fun _ : Lamplighter3 ↦ ℂ) 2 | ⟪groupDelta g, η⟫_ℂ = 0}) ∩
        ⋂ f : ℤ →₀ ZMod 3, {η : lp (fun _ : Lamplighter3 ↦ ℂ) 2 |
          ⟪groupDelta (inlL f), η⟫_ℂ = ⟪groupDelta (inlL (-f)), η⟫_ℂ} := by
      ext η; simp only [SetLike.mem_coe, mem_inter_iff, mem_iInter, mem_ofPred_eq,
        inner_groupDelta_left]; rfl
    rw [hEq]
    refine (isClosed_iInter fun g ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
      (isClosed_iInter fun f ↦
        isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
  let _ : CompleteSpace K_sub := hK_closed.completeSpace_coe
  have hinv_gen : ∀ h ∈ lampsS S, ∀ η ∈ K_sub,
      (leftRegularCLM Lamplighter3 (inlL h) +
        leftRegularCLM Lamplighter3 (inlL (-h))) η ∈ K_sub := by
    intro h hh η hη; refine ⟨fun g hg ↦ ?_, fun f ↦ ?_⟩
    · have hnot : ∀ u ∈ lampsS S, (inlL u)⁻¹ * g ∉ lampSubgroup S := fun u hu hm ↦ by
        have hm' := (lampSubgroup S).mul_mem (mem_lampSubgroup_inl_iff.mpr hu) hm
        rw [mul_inv_cancel_left] at hm'; exact hg hm'
      change (leftRegularCLM Lamplighter3 (inlL h) η +
        leftRegularCLM Lamplighter3 (inlL (-h)) η) g = 0
      simp only [lp.coeFn_add, Pi.add_apply, leftRegularCLM_apply,
        hη.1 _ (hnot h hh), hη.1 _ (hnot (-h) (neg_mem hh)), add_zero]
    · have hid : ∀ a b : ℤ →₀ ZMod 3, (inlL a)⁻¹ * inlL b = inlL (-a + b) := fun a b ↦ by
        simp only [inlL, ← SemidirectProduct.inl.map_inv, ← SemidirectProduct.inl.map_mul,
          ← ofAdd_neg, ← ofAdd_add]
      change (leftRegularCLM Lamplighter3 (inlL h) η +
          leftRegularCLM Lamplighter3 (inlL (-h)) η) (inlL f) =
        (leftRegularCLM Lamplighter3 (inlL h) η +
          leftRegularCLM Lamplighter3 (inlL (-h)) η) (inlL (-f))
      simp only [lp.coeFn_add, Pi.add_apply, leftRegularCLM_apply, hid, neg_neg]
      have heq1 : η (inlL (-h + f)) = η (inlL (h + -f)) := by
        rw [hη.2 (-h + f)]; exact congrArg (fun u ↦ η (inlL u)) (by abel)
      have heq2 : η (inlL (h + f)) = η (inlL (-h + -f)) := by
        rw [hη.2 (h + f)]; exact congrArg (fun u ↦ η (inlL u)) (by abel)
      rw [heq1, heq2, add_comm]
  have hProj_comm : K_sub.starProjection ∈ (lamplighterAlg S).commutant := by
    rw [lamplighterAlg_def, ← SetLike.mem_coe, coe_commutant_adjoin]
    have hgen_comm : ∀ T : lp (fun _ : Lamplighter3 ↦ ℂ) 2 →L[ℂ] lp (fun _ : Lamplighter3 ↦ ℂ) 2,
        (∀ η ∈ K_sub, T η ∈ K_sub) → (∀ η ∈ K_sub, (star T) η ∈ K_sub) →
        T * K_sub.starProjection = K_sub.starProjection * T := fun T h1 h2 ↦
      (Submodule.isReducing_coe_iff_commute_starProjection.mp
        (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr
          ⟨by rw [Module.End.mem_invtSubmodule]; exact h1,
           by rw [Module.End.mem_invtSubmodule]; intro η hη
              rw [← ContinuousLinearMap.star_eq_adjoint]; exact h2 η hη⟩)).eq.symm
    have hstar_self : ∀ h : ℤ →₀ ZMod 3,
        star (leftRegularCLM Lamplighter3 (inlL h) + leftRegularCLM Lamplighter3 (inlL (-h))) =
          leftRegularCLM Lamplighter3 (inlL h) + leftRegularCLM Lamplighter3 (inlL (-h)) :=
      fun h ↦ by simp only [inlL, star_add, star_leftRegularCLM, ← map_inv, ← ofAdd_neg, neg_neg,
        add_comm]
    have hsymm_comm (f : ℤ →₀ ZMod 3) (hf : f ∈ lampsS S) :=
      hgen_comm _ (hinv_gen f hf) (by rw [hstar_self f]; exact hinv_gen f hf)
    rintro T (⟨f, hf, rfl⟩ | hT)
    · exact hsymm_comm f hf
    · obtain ⟨f, hf, hEq⟩ := Set.mem_star.mp hT
      have hTeq : T = leftRegularCLM Lamplighter3 (inlL f) +
          leftRegularCLM Lamplighter3 (inlL (-f)) := by rw [← star_star T, hEq, hstar_self f]
      rw [hTeq]; exact hsymm_comm f hf
  constructor
  · intro hξ
    have hδ₁ : δ₁ ∈ K_sub := by
      refine ⟨fun g hg ↦ groupDelta_apply_ne (fun h1 ↦ hg (h1 ▸ one_mem _)), fun f ↦ ?_⟩
      have hiff : inlL f = 1 ↔ inlL (-f) = 1 := by
        simp only [inlL, ← SemidirectProduct.inl.map_one, SemidirectProduct.inl_inj,
          ofAdd_eq_one, neg_eq_zero]
      by_cases hf0 : inlL f = 1
      · rw [hf0, hiff.mp hf0]
      · rw [groupDelta_apply_ne hf0, groupDelta_apply_ne (mt hiff.mpr hf0)]
    have hclos : ((lamplighterAlg S).cyclicSubspace δ₁ :
        Set (lp (fun _ : Lamplighter3 ↦ ℂ) 2)) ⊆
        (K_sub : Set (lp (fun _ : Lamplighter3 ↦ ℂ) 2)) := by
      rw [coe_cyclicSubspace]; refine closure_minimal ?_ hK_closed
      rintro _ ⟨T, hT, rfl⟩
      have hc := DFunLike.congr_fun (mem_commutant_iff.mp hProj_comm T hT) δ₁
      change T (K_sub.starProjection δ₁) = K_sub.starProjection (T δ₁) at hc
      rw [Submodule.starProjection_eq_self_iff.mpr hδ₁] at hc
      change T δ₁ ∈ K_sub; rw [hc]; exact Submodule.starProjection_apply_mem K_sub _
    exact hclos hξ
  · intro hξ
    rw [← Submodule.orthogonal_orthogonal (K := (lamplighterAlg S).cyclicSubspace δ₁)]
    intro η hη
    have hsum : Summable fun g : Lamplighter3 ↦ ⟪η g, ξ g⟫_ℂ := (lp.hasSum_inner η ξ).summable
    have hpair : ∀ h ∈ lampsS S,
        ⟪η (inlL h), ξ (inlL h)⟫_ℂ + ⟪η (inlL (-h)), ξ (inlL (-h))⟫_ℂ = 0 := fun h hh ↦ by
      have happly := apply_mem_cyclicSubspace (symmLeftRegular_mem_lamplighterAlg hh) δ₁
      change (leftRegularCLM Lamplighter3 (inlL h) δ₁ +
        leftRegularCLM Lamplighter3 (inlL (-h)) δ₁) ∈ _ at happly
      have horth := hη _ (by simpa only [δ₁, leftRegularCLM_groupDelta, mul_one] using happly)
      rw [inner_add_left, inner_groupDelta_left, inner_groupDelta_left] at horth
      have hconj : star (η (inlL h)) + star (η (inlL (-h))) = 0 := by
        simpa [map_add, map_zero] using congrArg (starRingEnd ℂ) horth
      rw [hξ.2 h, RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, starRingEnd_apply,
        ← mul_add, hconj, mul_zero]
    let ι : Equiv.Perm Lamplighter3 :=
      { toFun := fun g ↦ ⟨g.left⁻¹, g.right⟩, invFun := fun g ↦ ⟨g.left⁻¹, g.right⟩,
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp, right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
    have hterm_zero : ∀ g : Lamplighter3, ⟪η g, ξ g⟫_ℂ + ⟪η (ι g), ξ (ι g)⟫_ℂ = 0 := fun g ↦ by
      by_cases hg : g ∈ lampSubgroup S
      · obtain ⟨hr, hl⟩ := hg; let f : ℤ →₀ ZMod 3 := Multiplicative.toAdd g.left
        have hg_eq : g = inlL f := by ext <;> simp [inlL, f, hr]
        have hιg_eq : ι g = inlL (-f) := by ext <;> simp [ι, inlL, f, hr]
        rw [hιg_eq, hg_eq]; exact hpair f hl
      · have hιg : ι g ∉ lampSubgroup S := fun hm ↦ hg ⟨hm.1, by
          have : Multiplicative.toAdd g.left = -Multiplicative.toAdd (ι g).left := by simp [ι]
          exact this ▸ neg_mem hm.2⟩
        rw [hξ.1 g hg, hξ.1 (ι g) hιg, inner_zero_right, inner_zero_right, add_zero]
    have hdouble : (2 : ℂ) * ⟪η, ξ⟫_ℂ = 0 := by
      have h1 : (∑' g, ⟪η g, ξ g⟫_ℂ) = ∑' g, ⟪η (ι g), ξ (ι g)⟫_ℂ :=
        (Equiv.tsum_eq ι (fun g ↦ ⟪η g, ξ g⟫_ℂ)).symm
      have hadd : (∑' g, ⟪η g, ξ g⟫_ℂ) + (∑' g, ⟪η (ι g), ξ (ι g)⟫_ℂ) =
          ∑' g, (⟪η g, ξ g⟫_ℂ + ⟪η (ι g), ξ (ι g)⟫_ℂ) :=
        (hsum.tsum_add (hsum.comp_injective ι.injective)).symm
      rw [lp.inner_eq_tsum, two_mul]; conv_lhs => rhs; rw [h1]
      rw [hadd, tsum_congr hterm_zero, tsum_zero]
    exact (mul_eq_zero.mp hdouble).resolve_left two_ne_zero

/-- Vector-coordinate characterization of `lamplighterAlg S`: an operator `x` lies in
`lamplighterAlg S` iff `x ∈ L(lampSubgroup S)` and `(x δ_1)(0, f) = (x δ_1)(0, -f)` for all
`f : ℤ →₀ ZMod 3`. -/
theorem mem_lamplighterAlg_iff_delta (S : Set ℤ)
    {x : lp (fun _ : Lamplighter3 ↦ ℂ) 2 →L[ℂ] lp (fun _ : Lamplighter3 ↦ ℂ) 2} :
    x ∈ lamplighterAlg S ↔
      x ∈ subgroupVonNeumannAlgebra Lamplighter3 (lampSubgroup S) ∧
        ∀ f : ℤ →₀ ZMod 3,
          (x (groupDelta (1 : Lamplighter3))) (SemidirectProduct.inl (Multiplicative.ofAdd f)) =
            (x (groupDelta (1 : Lamplighter3)))
              (SemidirectProduct.inl (Multiplicative.ofAdd (-f))) := by
  constructor
  · intro hx
    exact ⟨lamplighterAlg_le_lampSubgroup S hx, ((mem_subL2_lamplighterAlg_iff S _).mp
      (apply_mem_cyclicSubspace hx (groupDelta (1 : Lamplighter3)))).2⟩
  · rintro ⟨hxSub, hsymm⟩
    have hxG := subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra _ hxSub
    have hmem : x (groupDelta (1 : Lamplighter3)) ∈
        (lamplighterAlg S).cyclicSubspace (groupDelta (1 : Lamplighter3)) :=
      (mem_subL2_lamplighterAlg_iff S _).mpr ⟨fun g hg ↦ by
        simpa [groupTrace_mul_star_leftRegularElem] using
          ((mem_subgroupVonNeumannAlgebra_iff_fourier (lampSubgroup S)).mp hxSub).2 g hg, hsymm⟩
    have hΩ := isTracialCyclicVector_groupDelta_one Lamplighter3
    let y := tracialCondExp hΩ (lamplighterAlg_le_groupVonNeumannAlgebra S) ⟨x, hxG⟩
    have hdiff : (y.1 - x) (groupDelta (1 : Lamplighter3)) = 0 := by
      rw [sub_apply, tracialCondExp_apply_vec, Submodule.starProjection_eq_self_iff.mpr hmem,
        sub_self]
    exact (sub_eq_zero.mp <| hΩ.isSeparatingVector
      (sub_mem (lamplighterAlg_le_groupVonNeumannAlgebra S y.2) hxG) hdiff) ▸ y.2

/-- **Fourier characterization of `lamplighterAlg S`**: `x ∈ lamplighterAlg S` iff
`x ∈ L(lampSubgroup S)` and `τ_0(x λ(0, f)^*) = τ_0(x λ(0, -f)^*)` for all
`f : ℤ →₀ ZMod 3`. -/
theorem mem_lamplighterAlg_iff_fourier (S : Set ℤ)
    {x : lp (fun _ : Lamplighter3 ↦ ℂ) 2 →L[ℂ] lp (fun _ : Lamplighter3 ↦ ℂ) 2} :
    x ∈ lamplighterAlg S ↔
      ∃ hx : x ∈ subgroupVonNeumannAlgebra Lamplighter3 (lampSubgroup S),
        ∀ f : ℤ →₀ ZMod 3,
          groupTrace Lamplighter3
              (⟨x, subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra _ hx⟩ *
                star (leftRegularElem Lamplighter3
                  (SemidirectProduct.inl (Multiplicative.ofAdd f)))) =
            groupTrace Lamplighter3
              (⟨x, subgroupVonNeumannAlgebra_le_groupVonNeumannAlgebra _ hx⟩ *
                star (leftRegularElem Lamplighter3
                  (SemidirectProduct.inl (Multiplicative.ofAdd (-f))))) := by
  rw [mem_lamplighterAlg_iff_delta]; constructor
  · rintro ⟨hx, hsymm⟩; exact ⟨hx, fun f ↦ by
      rw [groupTrace_mul_star_leftRegularElem, groupTrace_mul_star_leftRegularElem]
      exact hsymm f⟩
  · rintro ⟨hx, hsymm⟩; refine ⟨hx, fun f ↦ ?_⟩
    have h := hsymm f
    rwa [groupTrace_mul_star_leftRegularElem, groupTrace_mul_star_leftRegularElem] at h

/-- For every nonempty `S ⊆ ℤ`, `lamplighterAlg S` is nontrivial (`lamplighterAlg S ≠ ⊥`). -/
theorem lamplighterAlg_nontrivial_of_nonempty {S : Set ℤ} (hS : S.Nonempty) :
    lamplighterAlg S ≠ ⊥ := by
  intro hbot; obtain ⟨k, hk⟩ := hS
  let f : ℤ →₀ ZMod 3 := Finsupp.single k (1 : ZMod 3)
  have hf_mem : f ∈ lampsS S :=
    Subset.trans (Finset.coe_subset.mpr Finsupp.support_single_subset) (by simpa using hk)
  have hf0 : f ≠ 0 := fun h ↦ by have h1 := DFunLike.congr_fun h k; simp [f] at h1
  let g₁ : Lamplighter3 := SemidirectProduct.inl (Multiplicative.ofAdd f)
  let g₂ : Lamplighter3 := SemidirectProduct.inl (Multiplicative.ofAdd (-f))
  have hg₁_ne1 : g₁ ≠ 1 := fun h ↦
    hf0 (Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h))
  have hg₁₂ : g₁ ≠ g₂ := fun h ↦
    finsupp_zmod3_ne_neg_of_ne_zero hf0
      (Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h))
  let H2 := lp (fun _ : Lamplighter3 ↦ ℂ) 2
  let T : H2 →L[ℂ] H2 := leftRegularCLM Lamplighter3 g₁ + leftRegularCLM Lamplighter3 g₂
  have hT_mem : T ∈ (⊥ : VonNeumannAlgebra H2) := hbot ▸ symmLeftRegular_mem_lamplighterAlg hf_mem
  rw [VonNeumannAlgebra.mem_bot] at hT_mem; obtain ⟨c, hc⟩ := hT_mem
  have hval := congrArg (fun A : H2 →L[ℂ] H2 ↦ (A (groupDelta (1 : Lamplighter3))) g₁) hc
  have hlhs : (algebraMap ℂ (H2 →L[ℂ] H2) c (groupDelta (1 : Lamplighter3))) g₁ = 0 := by
    change c * (groupDelta (1 : Lamplighter3)) g₁ = 0; rw [groupDelta_apply_ne hg₁_ne1, mul_zero]
  have hrhs : (T (groupDelta (1 : Lamplighter3))) g₁ = 1 := by
    change (leftRegularCLM Lamplighter3 g₁ (groupDelta (1 : Lamplighter3))) g₁ +
      (leftRegularCLM Lamplighter3 g₂ (groupDelta (1 : Lamplighter3))) g₁ = 1
    rw [leftRegularCLM_groupDelta, leftRegularCLM_groupDelta, mul_one, mul_one,
      groupDelta_apply_self, groupDelta_apply_ne hg₁₂, add_zero]
  rw [hlhs, hrhs] at hval; exact zero_ne_one hval

/-- For every nonempty `S ⊆ ℤ`, `lamplighterAlg S` is never of the form `L(K)` for any subgroup
`K ≤ Lamplighter3`. -/
theorem lamplighterAlg_ne_subgroupVonNeumannAlgebra {S : Set ℤ} (hS : S.Nonempty) :
    ∀ K : Subgroup Lamplighter3, lamplighterAlg S ≠ subgroupVonNeumannAlgebra Lamplighter3 K := by
  intro K hEq
  by_cases hK : K = ⊥
  · rw [hK, subgroupVonNeumannAlgebra_bot] at hEq
    exact lamplighterAlg_nontrivial_of_nonempty hS hEq
  · have hex : ∃ g ∈ K, g ≠ 1 := by
      by_contra hall; push Not at hall
      exact hK (Subgroup.ext fun g ↦ ⟨fun hg ↦ hall g hg, fun hg ↦ hg ▸ K.one_mem⟩)
    obtain ⟨g, hgK, hg1⟩ := hex
    have hg_sub : g ∈ lampSubgroup S := leftRegularCLM_mem_subgroupVonNeumannAlgebra_iff.mp
      (lamplighterAlg_le_lampSubgroup S (hEq ▸ leftRegularCLM_mem_subgroupVonNeumannAlgebra hgK))
    let f : ℤ →₀ ZMod 3 := Multiplicative.toAdd g.left
    have hg_eq : g = SemidirectProduct.inl (Multiplicative.ofAdd f) := by
      ext <;> simp [f, hg_sub.1]
    have hf0 : f ≠ 0 := fun h0 ↦ hg1 (by rw [hg_eq, h0]; simp)
    let g_neg : Lamplighter3 := SemidirectProduct.inl (Multiplicative.ofAdd (-f))
    have hg_neg_K : g_neg ∈ K := by
      have hg_neg_eq : g⁻¹ = g_neg := by rw [hg_eq, ← SemidirectProduct.inl.map_inv, ← ofAdd_neg]
      exact hg_neg_eq ▸ K.inv_mem hgK
    have hg_ne_neg : g ≠ g_neg := fun h ↦ finsupp_zmod3_ne_neg_of_ne_zero hf0
      (Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective (hg_eq ▸ h)))
    let T : lp (fun _ : Lamplighter3 ↦ ℂ) 2 →L[ℂ] lp (fun _ : Lamplighter3 ↦ ℂ) 2 :=
      (5 : ℂ) • leftRegularCLM Lamplighter3 g_neg + leftRegularCLM Lamplighter3 g
    have hT_mem : T ∈ lamplighterAlg S := hEq ▸ add_mem
      (SMulMemClass.smul_mem _ (leftRegularCLM_mem_subgroupVonNeumannAlgebra hg_neg_K))
      (leftRegularCLM_mem_subgroupVonNeumannAlgebra hgK)
    have hsymm := ((mem_lamplighterAlg_iff_delta S).mp hT_mem).2 f
    have hval1 : (T (groupDelta (1 : Lamplighter3)))
        (SemidirectProduct.inl (Multiplicative.ofAdd f)) = 1 := by
      rw [← hg_eq]
      change (5 : ℂ) * (leftRegularCLM Lamplighter3 g_neg (groupDelta (1 : Lamplighter3))) g +
        (leftRegularCLM Lamplighter3 g (groupDelta (1 : Lamplighter3))) g = 1
      rw [leftRegularCLM_groupDelta, leftRegularCLM_groupDelta, mul_one, mul_one,
        groupDelta_apply_ne hg_ne_neg, groupDelta_apply_self]; norm_num
    have hval2 : (T (groupDelta (1 : Lamplighter3)))
        (SemidirectProduct.inl (Multiplicative.ofAdd (-f))) = 5 := by
      change (5 : ℂ) * (leftRegularCLM Lamplighter3 g_neg (groupDelta (1 : Lamplighter3))) g_neg +
        (leftRegularCLM Lamplighter3 g (groupDelta (1 : Lamplighter3))) g_neg = 5
      rw [leftRegularCLM_groupDelta, leftRegularCLM_groupDelta, mul_one, mul_one,
        groupDelta_apply_self, groupDelta_apply_ne hg_ne_neg.symm]; norm_num
    rw [hval1, hval2] at hsymm; norm_num at hsymm

/-- **Intersection identity**: `M_S = M_ℤ ⊓ L(Λ_S)` for every `S ⊆ ℤ`. -/
theorem lamplighterAlg_eq_inf (S : Set ℤ) :
    lamplighterAlg S = lamplighterAlg Set.univ ⊓
      subgroupVonNeumannAlgebra Lamplighter3 (lampSubgroup S) := by
  ext x; rw [mem_inf, mem_lamplighterAlg_iff_delta, mem_lamplighterAlg_iff_delta]
  exact ⟨fun ⟨hxS, hs⟩ ↦ ⟨⟨subgroupVonNeumannAlgebra_mono (lampSubgroup_mono (subset_univ S)) hxS,
    hs⟩, hxS⟩, fun ⟨⟨_, hs⟩, hxS⟩ ↦ ⟨hxS, hs⟩⟩

/-- Shift action of `g : Lamplighter3` on subsets `S ⊆ ℤ`:
`k ∈ shiftSet g S ↔ k + toAdd g.right ∈ S` (shifting `S` to the left by `toAdd g.right`). -/
def shiftSet (g : Lamplighter3) (S : Set ℤ) : Set ℤ :=
  {k : ℤ | k + Multiplicative.toAdd g.right ∈ S}

/-- Definitional unfolding of `shiftSet`. -/
theorem shiftSet_def (g : Lamplighter3) (S : Set ℤ) :
    shiftSet g S = {k : ℤ | k + Multiplicative.toAdd g.right ∈ S} := by rfl

/-- Membership characterization for `shiftSet`. -/
@[simp, grind =]
theorem mem_shiftSet_iff {g : Lamplighter3} {S : Set ℤ} {k : ℤ} :
    k ∈ shiftSet g S ↔ k + Multiplicative.toAdd g.right ∈ S := Iff.rfl

/-- `shiftSet 1 S = S`. -/
@[simp]
theorem shiftSet_one (S : Set ℤ) : shiftSet (1 : Lamplighter3) S = S := by ext k; simp

/-- `shiftSet` is a left action of `Lamplighter3` on `Set ℤ`. -/
theorem shiftSet_mul (g h : Lamplighter3) (S : Set ℤ) :
    shiftSet (g * h) S = shiftSet g (shiftSet h S) := by ext k; simp [mem_shiftSet_iff, add_assoc]

/-- `shiftSet g Set.univ = Set.univ`. -/
@[simp]
theorem shiftSet_univ (g : Lamplighter3) : shiftSet g Set.univ = Set.univ := by ext k; simp

private lemma lamplighterShiftAddEquiv_mem_lampsS_iff (g : Lamplighter3) (S : Set ℤ)
    (f : ℤ →₀ ZMod 3) :
    lamplighterShiftAddEquiv (Multiplicative.toAdd g.right) f ∈ lampsS (shiftSet g S) ↔
      f ∈ lampsS S := by
  simp only [mem_lampsS_iff, Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff,
    lamplighterShiftAddEquiv_apply, mem_shiftSet_iff]
  exact ⟨fun h k hk ↦ by simpa using h (k - Multiplicative.toAdd g.right) (by simpa using hk),
    fun h k hk ↦ h (k + Multiplicative.toAdd g.right) hk⟩

private lemma conj_inl_lamplighter (g : Lamplighter3) (f : ℤ →₀ ZMod 3) :
    g * SemidirectProduct.inl (Multiplicative.ofAdd f) * g⁻¹ =
      SemidirectProduct.inl
        (Multiplicative.ofAdd (lamplighterShiftAddEquiv (Multiplicative.toAdd g.right) f)) := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
  have hconj1 : (SemidirectProduct.inr g.right : Lamplighter3) *
      SemidirectProduct.inl (Multiplicative.ofAdd f) *
      (SemidirectProduct.inr g.right : Lamplighter3)⁻¹ =
      SemidirectProduct.inl (lamplighterShiftAut g.right (Multiplicative.ofAdd f)) := by
    rw [← map_inv, SemidirectProduct.inl_aut]
  rw [mul_inv_rev, ← mul_assoc _ _ (SemidirectProduct.inl g.left)⁻¹,
    mul_assoc (SemidirectProduct.inl g.left), mul_assoc (SemidirectProduct.inl g.left), hconj1,
    ← SemidirectProduct.inl.map_inv, ← SemidirectProduct.inl.map_mul,
    ← SemidirectProduct.inl.map_mul, mul_comm g.left, mul_inv_cancel_right]; simp

/-- Equivariance of `lampSubgroup` under conjugation in `Lamplighter3`. -/
theorem lampSubgroup_smul (g : Lamplighter3) (S : Set ℤ) :
    Subgroup.map (MulAut.conj g).toMonoidHom (lampSubgroup S) = lampSubgroup (shiftSet g S) := by
  ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    mem_lampSubgroup_iff]
  constructor
  · rintro ⟨y, ⟨hyr, hyl⟩, rfl⟩
    let f : ℤ →₀ ZMod 3 := Multiplicative.toAdd y.left
    have hy_eq : y = SemidirectProduct.inl (Multiplicative.ofAdd f) := by ext <;> simp [f, hyr]
    rw [hy_eq, conj_inl_lamplighter]
    exact ⟨rfl, (lamplighterShiftAddEquiv_mem_lampsS_iff g S f).mpr hyl⟩
  · rintro ⟨hxr, hxl⟩
    let f : ℤ →₀ ZMod 3 := Multiplicative.toAdd x.left
    have hx_eq : x = SemidirectProduct.inl (Multiplicative.ofAdd f) := by ext <;> simp [f, hxr]
    let f₀ : ℤ →₀ ZMod 3 := lamplighterShiftAddEquiv (-Multiplicative.toAdd g.right) f
    have hf₀ : lamplighterShiftAddEquiv (Multiplicative.toAdd g.right) f₀ = f := by
      ext k; simp [f₀]
    refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd f₀),
      ⟨rfl, (lamplighterShiftAddEquiv_mem_lampsS_iff g S f₀).mp (hf₀ ▸ hxl)⟩, ?_⟩
    rw [conj_inl_lamplighter, hf₀, ← hx_eq]

/-- Equivariance of `lamplighterAlgSubVNA`: `g • lamplighterAlgSubVNA S = lamplighterAlgSubVNA
(shiftSet g S)`. -/
theorem lamplighterAlg_smul (g : Lamplighter3) (S : Set ℤ) :
    g • lamplighterAlgSubVNA S = lamplighterAlgSubVNA (shiftSet g S) := by
  apply Subtype.ext; apply EffrosMarechal.ext
  rw [subGroupVN_smul_toVNA, lamplighterAlgSubVNA_toVNA, lamplighterAlgSubVNA_toVNA,
    lamplighterAlg_def, mapLinearIsometryEquiv_adjoin, lamplighterAlg_def]
  congr 1
  have hconj : ∀ h : Lamplighter3,
      (lpReindexEquiv (Equiv.mulLeft g⁻¹)).conjStarAlgEquiv (leftRegularCLM Lamplighter3 h) =
        leftRegularCLM Lamplighter3 (g * h * g⁻¹) := fun h ↦ by
    ext ξ x
    have hsymm : (lpReindexEquiv (Equiv.mulLeft g⁻¹)).symm ξ =
        leftRegularCLM Lamplighter3 g⁻¹ ξ := by
      have hinv : (lpReindexEquiv (Equiv.mulLeft g⁻¹)).symm =
          lpReindexEquiv (Equiv.mulLeft g⁻¹).symm := by ext η z; rfl
      rw [hinv]; ext y; simp [leftRegularCLM_apply]
    simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, leftRegularCLM_apply, hsymm,
      mul_assoc]
  ext T; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨lamplighterShiftAddEquiv (Multiplicative.toAdd g.right) f,
      (lamplighterShiftAddEquiv_mem_lampsS_iff g S f).mpr hf, ?_⟩
    rw [map_add, hconj, hconj, conj_inl_lamplighter, conj_inl_lamplighter, map_neg]
  · rintro ⟨f, hf, rfl⟩
    let f₀ : ℤ →₀ ZMod 3 := lamplighterShiftAddEquiv (-Multiplicative.toAdd g.right) f
    have hf₀_eq : lamplighterShiftAddEquiv (Multiplicative.toAdd g.right) f₀ = f := by
      ext k; simp [f₀]
    refine ⟨leftRegularCLM Lamplighter3 (SemidirectProduct.inl (Multiplicative.ofAdd f₀)) +
        leftRegularCLM Lamplighter3 (SemidirectProduct.inl (Multiplicative.ofAdd (-f₀))),
      ⟨f₀, (lamplighterShiftAddEquiv_mem_lampsS_iff g S f₀).mp (hf₀_eq ▸ hf), rfl⟩, ?_⟩
    rw [map_add, hconj, hconj, conj_inl_lamplighter, conj_inl_lamplighter, map_neg, hf₀_eq]

end LamplighterGroup

/-! ### Section 3: Genuine-Carrier Counterexamples (`README.md#formalization-notes`) -/

section Counterexamples

/-- **Counterexample 1 (`README.md#formalization-notes`)**: for `S = ∅`,
`lamplighterAlg ∅ = ⊥ = L(⊥)`, refuting the
unqualified Example 4.3 claims that `M_S` is nontrivial and not of the form `L(K)` when the
`S.Nonempty` hypothesis is omitted. -/
theorem lamplighterAlg_empty_eq_bot :
    lamplighterAlg ∅ = ⊥ ∧ lamplighterAlg ∅ = subgroupVonNeumannAlgebra Lamplighter3 ⊥ := by
  have hbot : lamplighterAlg ∅ = ⊥ := by
    refine le_antisymm ?_ bot_le; rw [lamplighterAlg_def, adjoin_le_iff]
    rintro _ ⟨f, hf, rfl⟩; rw [lampsS_empty, AddSubgroup.mem_bot] at hf; subst hf
    simp only [neg_zero, ofAdd_zero, map_one, leftRegularCLM_one]
    exact add_mem (one_mem ⊥) (one_mem ⊥)
  exact ⟨hbot, hbot.trans subgroupVonNeumannAlgebra_bot.symm⟩

/-- **Counterexample 2 (`README.md#formalization-notes`)**: for `S = {0}`,
`(1, 0) • lamplighterAlgSubVNA {0} ≠
lamplighterAlgSubVNA {0}`, refuting the unqualified Example 4.3 claim that `M_S` is `Γ`-invariant
for arbitrary `S`. -/
theorem lamplighterAlg_singleton_zero_not_invariant :
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) : Lamplighter3) •
        lamplighterAlgSubVNA {0} ≠ lamplighterAlgSubVNA {0} := by
  intro hEq
  let g : Lamplighter3 := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
  have hshift : shiftSet g {0} = {-1} := by ext k; simp [shiftSet, g]; omega
  have hVNA : lamplighterAlg {-1} = lamplighterAlg {0} := by
    have h := congrArg (fun N : SubVonNeumannAlgebra (groupVonNeumannAlgebra Lamplighter3) ↦
      N.1.toVNA) hEq
    rwa [lamplighterAlg_smul, lamplighterAlgSubVNA_toVNA, lamplighterAlgSubVNA_toVNA, hshift] at h
  let f : ℤ →₀ ZMod 3 := Finsupp.single (0 : ℤ) (1 : ZMod 3)
  have hf_mem0 : f ∈ lampsS {0} :=
    Subset.trans (Finset.coe_subset.mpr Finsupp.support_single_subset) (by simp)
  have hf_not_neg1 : f ∉ lampsS {-1} := fun hm ↦ by
    have h0 : (0 : ℤ) ∈ ({-1} : Set ℤ) := hm (by simp [f]); simp at h0
  let g₁ : Lamplighter3 := SemidirectProduct.inl (Multiplicative.ofAdd f)
  let g₂ : Lamplighter3 := SemidirectProduct.inl (Multiplicative.ofAdd (-f))
  let x : lp (fun _ : Lamplighter3 ↦ ℂ) 2 →L[ℂ] lp (fun _ : Lamplighter3 ↦ ℂ) 2 :=
    leftRegularCLM Lamplighter3 g₁ + leftRegularCLM Lamplighter3 g₂
  have hx_mem : x ∈ lamplighterAlg {-1} := hVNA ▸ symmLeftRegular_mem_lamplighterAlg hf_mem0
  have hfourier := ((mem_subgroupVonNeumannAlgebra_iff_fourier (lampSubgroup {-1})).mp
    (lamplighterAlg_le_lampSubgroup {-1} hx_mem)).2 g₁ (by simpa [g₁] using hf_not_neg1)
  rw [groupTrace_mul_star_leftRegularElem] at hfourier
  have hf0 : f ≠ 0 := fun h0 ↦ by have h := DFunLike.congr_fun h0 0; simp [f] at h
  have hne : g₁ ≠ g₂ := fun h ↦ finsupp_zmod3_ne_neg_of_ne_zero hf0
    (Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h))
  change (x (groupDelta (1 : Lamplighter3))) g₁ = 0 at hfourier
  have hval : (x (groupDelta (1 : Lamplighter3))) g₁ = 1 := by
    change (leftRegularCLM Lamplighter3 g₁ (groupDelta (1 : Lamplighter3))) g₁ +
      (leftRegularCLM Lamplighter3 g₂ (groupDelta (1 : Lamplighter3))) g₁ = 1
    rw [leftRegularCLM_groupDelta, leftRegularCLM_groupDelta, mul_one, mul_one,
      groupDelta_apply_self, groupDelta_apply_ne hne, add_zero]
  rw [hval] at hfourier; exact one_ne_zero hfourier

end Counterexamples

/-! ### Section 4: Bernoulli Shift IRA Not Supported on Subgroup Algebras (Example 4.3) -/

section BernoulliIRA

/-- Scoped left shift action of `Lamplighter3` on `ℤ → Bool`, where `g • ω` shifts coordinates
by `toAdd g.right`. -/
scoped instance instMulActionLamplighterBool : MulAction Lamplighter3 (ℤ → Bool) where
  smul g ω i := ω (i + Multiplicative.toAdd g.right)
  one_smul ω := by ext i; change ω (i + Multiplicative.toAdd (1 : Lamplighter3).right) = ω i; simp
  mul_smul g h ω := by ext i; change ω (i + (Multiplicative.toAdd g.right +
    Multiplicative.toAdd h.right)) = ω (i + Multiplicative.toAdd g.right +
      Multiplicative.toAdd h.right); rw [add_assoc]

/-- Evaluation formula for the `Lamplighter3`-action on `ℤ → Bool`. -/
@[simp, grind =]
theorem bernoulliShift_smul_apply (g : Lamplighter3) (ω : ℤ → Bool) (i : ℤ) :
    (g • ω) i = ω (i + Multiplicative.toAdd g.right) := by rfl

/-- Scoped continuity of constant scalar multiplication of `Lamplighter3` on `ℤ → Bool`. -/
scoped instance instContinuousConstSMulLamplighterBool :
    ContinuousConstSMul Lamplighter3 (ℤ → Bool) where
  continuous_const_smul g :=
    continuous_pi fun i ↦ continuous_apply (i + Multiplicative.toAdd g.right)

/-- Support subset `{i : ℤ | ω i = true}` associated with `ω : ℤ → Bool`. -/
def bernoulliSupport (ω : ℤ → Bool) : Set ℤ := {i : ℤ | ω i = true}

/-- Membership characterization for `bernoulliSupport`. -/
@[simp, grind =]
theorem mem_bernoulliSupport_iff {ω : ℤ → Bool} {i : ℤ} :
    i ∈ bernoulliSupport ω ↔ ω i = true := Iff.rfl

/-- `bernoulliSupport` is `Lamplighter3`-equivariant (`bernoulliSupport (g • ω) = shiftSet g
(bernoulliSupport ω)`). -/
theorem bernoulliSupport_smul (g : Lamplighter3) (ω : ℤ → Bool) :
    bernoulliSupport (g • ω) = shiftSet g (bernoulliSupport ω) := by ext i; rfl

/-- The map `ψ : (ℤ → Bool) → SubVonNeumannAlgebra (groupVonNeumannAlgebra Lamplighter3)` sending
`ω` to `lamplighterAlgSubVNA {i | ω i = true}`. -/
noncomputable def lamplighterPsi :
    (ℤ → Bool) → SubVonNeumannAlgebra (groupVonNeumannAlgebra Lamplighter3) :=
  fun ω ↦ lamplighterAlgSubVNA (bernoulliSupport ω)

/-- Definitional unfolding of `lamplighterPsi`. -/
theorem lamplighterPsi_def :
    lamplighterPsi = fun ω ↦ lamplighterAlgSubVNA (bernoulliSupport ω) := by rfl

/-- Underlying von Neumann algebra of `lamplighterPsi ω`. -/
@[simp, grind =]
theorem lamplighterPsi_toVNA (ω : ℤ → Bool) :
    (lamplighterPsi ω).1.toVNA = lamplighterAlg (bernoulliSupport ω) := by rfl

/-- `lamplighterPsi` is `Lamplighter3`-equivariant. -/
theorem lamplighterPsi_smul (g : Lamplighter3) (ω : ℤ → Bool) :
    lamplighterPsi (g • ω) = g • lamplighterPsi ω := by
  change lamplighterAlgSubVNA (bernoulliSupport (g • ω)) =
    g • lamplighterAlgSubVNA (bernoulliSupport ω)
  rw [bernoulliSupport_smul, lamplighterAlg_smul]

private noncomputable def boolSubgroup (ω : ℤ → Bool) :
    TopologicalGroup.ChabautySubgroups Lamplighter3 :=
  ⟨⟨lampSubgroup (bernoulliSupport ω), isClosed_discrete _⟩⟩

private lemma continuous_boolSubgroup : Continuous boolSubgroup := by
  rw [TopologicalGroup.ChabautySubgroups.isInducing_toChabautyCloseds.continuous_iff,
    continuous_generateFrom_iff]
  have hclopen : ∀ g : Lamplighter3,
      IsClopen {ω : ℤ → Bool | g ∈ lampSubgroup (bernoulliSupport ω)} := fun g ↦ by
    by_cases hr : g.right = 1
    · have hEq : {ω : ℤ → Bool | g ∈ lampSubgroup (bernoulliSupport ω)} =
          ⋂ i ∈ (Multiplicative.toAdd g.left).support, (Function.eval i) ⁻¹' {true} := by
        ext ω; simp [mem_lampSubgroup_iff, hr, mem_lampsS_iff, Set.subset_def]
      rw [hEq]
      exact ⟨isClosed_biInter fun i _ ↦ (isClosed_discrete _).preimage (continuous_apply i),
        (Finset.finite_toSet _).isOpen_biInter fun i _ ↦
          (isOpen_discrete _).preimage (continuous_apply i)⟩
    · have hEq : {ω : ℤ → Bool | g ∈ lampSubgroup (bernoulliSupport ω)} = ∅ := by
        ext ω; simp [mem_lampSubgroup_iff, hr]
      rw [hEq]; exact isClopen_empty
  rintro S (⟨K, hK, rfl⟩ | ⟨U, _, rfl⟩)
  · have hEq : (TopologicalGroup.ChabautySubgroups.toChabautyCloseds ∘ boolSubgroup) ⁻¹'
        TopologicalSpace.ChabautyCloseds.chabautyMiss K =
        ⋂ g ∈ K, {ω : ℤ → Bool | g ∉ lampSubgroup (bernoulliSupport ω)} := by
      ext ω; simp only [mem_preimage, Function.comp_apply,
        TopologicalSpace.ChabautyCloseds.mem_chabautyMiss,
        TopologicalGroup.ChabautySubgroups.coe_toChabautyCloseds,
        mem_iInter, mem_ofPred_eq, Set.disjoint_left]
      exact ⟨fun h g hg hmem ↦ h hmem hg, fun h g hmem hg ↦ h g hg hmem⟩
    rw [hEq]; exact hK.finite_of_discrete.isOpen_biInter fun g _ ↦ (hclopen g).compl.isOpen
  · have hEq : (TopologicalGroup.ChabautySubgroups.toChabautyCloseds ∘ boolSubgroup) ⁻¹'
        TopologicalSpace.ChabautyCloseds.chabautyHit U =
        ⋃ g ∈ U, {ω : ℤ → Bool | g ∈ lampSubgroup (bernoulliSupport ω)} := by
      ext ω; simp only [mem_preimage, Function.comp_apply,
        TopologicalSpace.ChabautyCloseds.mem_chabautyHit,
        TopologicalGroup.ChabautySubgroups.coe_toChabautyCloseds,
        mem_iUnion, mem_ofPred_eq, Set.Nonempty, mem_inter_iff]
      exact ⟨fun ⟨g, hg1, hg2⟩ ↦ ⟨g, hg2, hg1⟩, fun ⟨g, hg1, hg2⟩ ↦ ⟨g, hg2, hg1⟩⟩
    rw [hEq]; exact isOpen_biUnion fun g _ ↦ (hclopen g).isOpen

/-- Borel measurability of `lamplighterPsi`. -/
theorem measurable_lamplighterPsi : Measurable lamplighterPsi := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : Lamplighter3 ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  have hcomp : (fun ω : ℤ → Bool ↦ (lamplighterPsi ω).1) =
      (fun p : EffrosMarechal (lp (fun _ : Lamplighter3 ↦ ℂ) 2) ×
          EffrosMarechal (lp (fun _ : Lamplighter3 ↦ ℂ) 2) ↦
        EffrosMarechal.ofVNA (p.1.toVNA ⊓ p.2.toVNA)) ∘
      (fun ω ↦ ((lamplighterAlgSubVNA Set.univ).1,
        (subgroupToSubVNA Lamplighter3 (boolSubgroup ω)).1)) := by
    ext ω : 1; apply EffrosMarechal.ext; rw [lamplighterPsi_toVNA, lamplighterAlg_eq_inf]; rfl
  have hpair : Measurable (fun ω : ℤ → Bool ↦ ((lamplighterAlgSubVNA Set.univ).1,
      (subgroupToSubVNA Lamplighter3 (boolSubgroup ω)).1)) :=
    measurable_const.prodMk (continuous_subtype_val.comp
      ((continuous_subgroupToSubVNA Lamplighter3).comp continuous_boolSubgroup)).measurable
  have hm : Measurable (fun ω : ℤ → Bool ↦ (lamplighterPsi ω).1) := by
    rw [hcomp]; exact EffrosMarechal.measurable_inf.comp hpair
  exact Measurable.subtype_mk hm

/-- Fair Bernoulli product measure on `ℤ → Bool`. -/
noncomputable def bernoulliShiftMeasure : Measure (ℤ → Bool) :=
  Measure.infinitePi (fun _ : ℤ ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)

/-- Definitional unfolding of `bernoulliShiftMeasure`. -/
theorem bernoulliShiftMeasure_def :
    bernoulliShiftMeasure = Measure.infinitePi (fun _ : ℤ ↦
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) := by rfl

/-- `bernoulliShiftMeasure` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliShiftMeasure :
    IsProbabilityMeasure bernoulliShiftMeasure := by
  rw [bernoulliShiftMeasure_def]; infer_instance

/-- `bernoulliShiftMeasure` is invariant under the `Lamplighter3`-shift action on `ℤ → Bool`. -/
theorem smulInvariantMeasure_bernoulliShiftMeasure :
    SMulInvariantMeasure Lamplighter3 (ℤ → Bool) bernoulliShiftMeasure := by
  refine ⟨fun g s hs ↦ ?_⟩
  let m : ℤ := Multiplicative.toAdd g.right
  let e : ℤ ≃ ℤ := Equiv.addRight (-m)
  have he_app (ω : ℤ → Bool) (i : ℤ) :
      (MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Bool) e) ω i = ω (e.symm i) := by
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have he : (fun ω : ℤ → Bool ↦ g • ω) = MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ Bool) e := by
    ext ω i; rw [he_app]; simp [bernoulliShift_smul_apply, e, m]
  have hmap : bernoulliShiftMeasure.map (fun ω : ℤ → Bool ↦ g • ω) = bernoulliShiftMeasure := by
    rw [he, bernoulliShiftMeasure_def]
    exact Measure.infinitePi_map_piCongrLeft (fun _ : ℤ ↦
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) e
  rw [← Measure.map_apply (continuous_const_smul g).measurable hs, hmap]

/-- The pushforward IRA `bernoulliIRA = lamplighterPsi_* bernoulliShiftMeasure` on
`SubVonNeumannAlgebra (groupVonNeumannAlgebra Lamplighter3)`. -/
noncomputable def bernoulliIRA :
    Measure (SubVonNeumannAlgebra (groupVonNeumannAlgebra Lamplighter3)) :=
  bernoulliShiftMeasure.map lamplighterPsi

/-- Definitional unfolding of `bernoulliIRA`. -/
theorem bernoulliIRA_def :
    bernoulliIRA = bernoulliShiftMeasure.map lamplighterPsi := by rfl

/-- `bernoulliIRA` is an IRA on `L(Lamplighter3)`. -/
theorem isIRA_bernoulliIRA :
    IsIRA Lamplighter3 (groupVonNeumannAlgebra Lamplighter3) bernoulliIRA := by
  have _ : IsProbabilityMeasure bernoulliShiftMeasure :=
    isProbabilityMeasure_bernoulliShiftMeasure
  have _ : SMulInvariantMeasure Lamplighter3 (ℤ → Bool) bernoulliShiftMeasure :=
    smulInvariantMeasure_bernoulliShiftMeasure
  refine isIRA_iff.mpr ⟨(Measure.isProbabilityMeasure_map_iff
    measurable_lamplighterPsi.aemeasurable).mpr inferInstance, ?_⟩
  exact MeasureTheory.smulInvariantMeasure_map bernoulliShiftMeasure lamplighterPsi
    lamplighterPsi_smul measurable_lamplighterPsi

/-- `bernoulliIRA` gives measure `0` to the set of all subgroup von Neumann algebras `L(K)`:
it is an IRA not coming from an IRS. -/
theorem bernoulliIRA_subgroups_measure_zero :
    bernoulliIRA (Set.range (subgroupToSubVNA Lamplighter3)) = 0 := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : Lamplighter3 ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  have hrange_meas : MeasurableSet (Set.range (subgroupToSubVNA Lamplighter3)) :=
    (isCompact_range (continuous_subgroupToSubVNA Lamplighter3)).isClosed.measurableSet
  rw [bernoulliIRA_def, Measure.map_apply measurable_lamplighterPsi hrange_meas]
  have hpre_sub : lamplighterPsi ⁻¹' Set.range (subgroupToSubVNA Lamplighter3) ⊆
      ({fun _ : ℤ ↦ false} : Set (ℤ → Bool)) := by
    rintro ω ⟨K, hK⟩; rw [mem_singleton_iff]; by_contra hne
    have hnonempty : (bernoulliSupport ω).Nonempty := by
      by_contra hempty; apply hne; ext i; by_contra hbi
      exact hempty ⟨i, by cases h : ω i <;> simp_all⟩
    have hVNA : lamplighterAlg (bernoulliSupport ω) =
        subgroupVonNeumannAlgebra Lamplighter3 K.toClosedSubgroup.toSubgroup := by
      simpa using (congrArg (fun N : SubVonNeumannAlgebra (groupVonNeumannAlgebra Lamplighter3) ↦
        N.1.toVNA) hK).symm
    exact lamplighterAlg_ne_subgroupVonNeumannAlgebra hnonempty K.toClosedSubgroup.toSubgroup hVNA
  refine measure_mono_null hpre_sub ?_
  have hcoin : (ProbabilityTheory.bernoulliMeasure true false
      ⟨1 / 2, by norm_num, by norm_num⟩ : Measure Bool) {false} = (1 / 2 : ℝ≥0∞) := by
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by simp) rfl]
    have hnn : unitInterval.toNNReal (unitInterval.symm ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩) =
        (2⁻¹ : ℝ≥0) := by apply NNReal.coe_injective; simp [unitInterval.coe_symm_eq]; norm_num
    rw [hnn, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, one_div]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) (bot_le : (0 : ℝ≥0∞) ≤ _)
  rw [zero_add]
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0∞))
    (by norm_num)).eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))).exists
  let s : Finset ℤ := (Finset.range n).image Int.ofNat
  have hsub : ({fun _ : ℤ ↦ false} : Set (ℤ → Bool)) ⊆ (s : Set ℤ).pi (fun _ ↦ {false}) :=
    fun ω hω i _ ↦ by rw [mem_singleton_iff] at hω; simp [hω]
  refine (measure_mono hsub).trans (le_trans (le_of_eq ?_) hn.le)
  rw [bernoulliShiftMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton false), Finset.prod_const, hcoin,
    Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range]

end BernoulliIRA

end Papers.arxiv_2309_10494
