module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tattwamasi Amrutam, Yair Hartman, Hanna
   Oppelmayer, "On the amenable subalgebras of group von Neumann algebras", arXiv:2309.10494v2,
   https://arxiv.org/abs/2309.10494v2, DOI: https://doi.org/10.1016/j.jfa.2024.110718. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2309_10494.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Closedness and Upper Semicontinuity of Amenable Subalgebras (`arXiv:2309.10494`, Sections 4.4–4.5)

Formalization of Sections 4.4 and 4.5 of Tattwamasi Amrutam, Yair Hartman, and Hanna Oppelmayer,
*"On the amenable subalgebras of group von Neumann algebras"* (`arXiv:2309.10494`,
*J. Funct. Anal.* 2025), under standard Lean axioms.

## Main declarations

* **Proposition 4.7 (`closedamenablecollection`)**:
  `isClosed_isAmenableTracial` (Effros–Maréchal closedness of amenable subalgebras of a concrete
  tracial von Neumann algebra `(M, Ω)` on a separable Hilbert space),
  `isClosed_isAmenableTracial_gns` (GNS form), `isClosed_amenableSubalgebrasL`, and
  `measurableSet_amenableSubalgebrasL`.
* **Action and Equivariance on `amenableSubalgebrasL G` and `extHypertraceSet` (Lemma 4.8)**:
  `stateConjAct_mem_extHypertraceSet_smul`, `extHypertraceSet_smul_eq`,
  `smul_mem_amenableSubalgebrasL`, `instMulActionAmenableSubalgebrasL`,
  `instContinuousConstSMulAmenableSubalgebrasL`, `instMeasurableConstSMulAmenableSubalgebrasL`.
* **Hyperspace Map `hypMap`, Embedding, and Upper Semicontinuity (Section 4.5, Proposition 4.9)**:
  `hypMap`, `hypSpace`, `hypMap_smul`, `abs_supportFun_sub_le`, `supportFun_injective`,
  `isInducing_supportFun_dense`, `isEmbedding_supportFun_dense`,
  `secondCountableTopology_compactConvexProbStates`,
  `exists_countable_isEmbedding_compactConvexProbStates`, `exists_countable_isEmbedding_hypSpace`,
  `upperSemicontinuous_hypMap_supportFun`, `measurable_hypMap`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexOrder ENNReal InnerProductSpace lp

namespace Papers.arxiv_2309_10494

open VonNeumannAlgebra ContinuousMap
open scoped Papers.arxiv_2309_10494

/-! ### Section 1: Weak-* Cluster Points of Extended Hypertraces -/

section ClusterPointHypertrace

/-- Any weak-$*$ cluster point of a sequence of extended hypertraces `φ n` for converging
subalgebras `N n → N₀` in `SubVonNeumannAlgebra M` is an extended hypertrace for `N₀`. -/
private lemma mapClusterPt_mem_extHypertraceSet {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {M : VonNeumannAlgebra H} {Ω : H}
    {N : ℕ → SubVonNeumannAlgebra M}
    {N₀ : SubVonNeumannAlgebra M} (hlim : Tendsto N atTop (𝓝 N₀))
    {φ : ℕ → WeakDual ℂ (H →L[ℂ] H)}
    (hφ : ∀ n, φ n ∈ extHypertraceSet M (N n).1.toVNA (vectorTrace M Ω))
    {φ₀ : WeakDual ℂ (H →L[ℂ] H)} (hφ₀_state : φ₀ ∈ TauCeti.stateSpace (H →L[ℂ] H))
    (hφ₀_cl : MapClusterPt φ₀ atTop φ) :
    φ₀ ∈ extHypertraceSet M N₀.1.toVNA (vectorTrace M Ω) := by
  rw [mem_extHypertraceSet_iff]
  refine ⟨hφ₀_state, fun x ↦ ?_, fun x hx T ↦ ?_⟩
  · have hcl_x : MapClusterPt (φ₀ x.1) atTop (fun n ↦ φ n x.1) :=
      (WeakDual.eval_continuous x.1).continuousAt.mapClusterPt hφ₀_cl
    have hmap_le : Filter.map (fun n ↦ φ n x.1) atTop ≤ 𝓟 ({vectorTrace M Ω x} : Set ℂ) :=
      Filter.tendsto_principal.mpr <| Filter.Eventually.of_forall fun n ↦ by
        rw [Set.mem_singleton_iff]
        exact (mem_extHypertraceSet_iff.mp (hφ n)).2.1 x
    have hmem_cl : φ₀ x.1 ∈ closure ({vectorTrace M Ω x} : Set ℂ) :=
      mem_closure_iff_clusterPt.mpr (ClusterPt.mono hcl_x hmap_le)
    rwa [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hmem_cl
  · refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [dist_eq_norm]
    obtain ⟨y, hy_mem, hy_lim⟩ := EffrosMarechal.exists_norm_le_tendsto_sotStar_of_tendsto
      (continuous_subtype_val.continuousAt.tendsto.comp hlim) hx
    obtain ⟨hy_sot, hy_star_sot⟩ := VonNeumannAlgebra.tendsto_sotStarMap_iff.mp hy_lim
    have hy_orb : Tendsto (fun n ↦ y n Ω) atTop (𝓝 (x Ω)) :=
      (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hy_sot) Ω
    have hy_star_orb : Tendsto (fun n ↦ (star (y n)) Ω) atTop (𝓝 ((star x) Ω)) :=
      (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hy_star_sot) Ω
    let δ : ℝ := ε / (5 * (‖T‖ + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hy_orb δ hδ
    obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp hy_star_orb δ hδ
    let n₀ : ℕ := max n₁ n₂
    let U : Set (WeakDual ℂ (H →L[ℂ] H)) :=
      {ψ | ‖ψ (x * T) - φ₀ (x * T)‖ < ε / 5 ∧ ‖ψ (T * x) - φ₀ (T * x)‖ < ε / 5}
    have hU_open : IsOpen U :=
      (isOpen_lt ((WeakDual.eval_continuous (x * T)).sub continuous_const).norm
        continuous_const).inter
        (isOpen_lt ((WeakDual.eval_continuous (T * x)).sub continuous_const).norm
          continuous_const)
    have hφ₀_U : φ₀ ∈ U := by
      simp only [U, Set.mem_ofPred_eq, sub_self, norm_zero]
      exact ⟨by linarith, by linarith⟩
    have hV_mem : φ '' Set.Ici n₀ ∈ Filter.map φ atTop :=
      Filter.mem_map.mpr ((Filter.eventually_ge_atTop n₀).mono fun n hn ↦ ⟨n, hn, rfl⟩)
    obtain ⟨_, hψU, j, hj, rfl⟩ :=
      clusterPt_iff_nonempty.mp hφ₀_cl (hU_open.mem_nhds hφ₀_U) hV_mem
    have hφj := mem_extHypertraceSet_iff.mp (hφ j)
    let d : M := ⟨x - y j, sub_mem (N₀.2 hx) ((N j).2 (hy_mem j).1)⟩
    have hdn_orb : ‖d.1 Ω‖ < δ := by
      have h1 := hn₁ j ((le_max_left n₁ n₂).trans hj)
      rw [dist_comm, dist_eq_norm] at h1
      simpa [d, _root_.sub_apply] using h1
    have hdn_star : ‖(star d.1) Ω‖ < δ := by
      have h2 := hn₂ j ((le_max_right n₁ n₂).trans hj)
      rw [dist_comm, dist_eq_norm] at h2
      simpa [d, star_sub, _root_.sub_apply] using h2
    have hds_re : (φ j (d.1 * star d.1)).re = ‖(star d.1) Ω‖ ^ 2 := by
      have hv := hφj.2.1 (d * star d)
      rw [vectorTrace_apply] at hv
      change φ j (d.1 * star d.1) = ⟪Ω, (d.1 * star d.1) Ω⟫_ℂ at hv
      have hinner : ⟪Ω, (d.1 * star d.1) Ω⟫_ℂ = ((‖(star d.1) Ω‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, Complex.ofReal_pow,
          inner_self_eq_norm_sq_to_K]
        rfl
      rw [hv, hinner, Complex.ofReal_re]
    have hsd_re : (φ j (star d.1 * d.1)).re = ‖d.1 Ω‖ ^ 2 := by
      have hv := hφj.2.1 (star d * d)
      rw [vectorTrace_apply] at hv
      change φ j (star d.1 * d.1) = ⟪Ω, (star d.1 * d.1) Ω⟫_ℂ at hv
      have hinner : ⟪Ω, (star d.1 * d.1) Ω⟫_ℂ = ((‖d.1 Ω‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, Complex.ofReal_pow,
          inner_self_eq_norm_sq_to_K]
        rfl
      rw [hv, hinner, Complex.ofReal_re]
    have hb1 : ‖φ j ((x - y j) * T)‖ ≤ δ * ‖T‖ := by
      refine (state_norm_mul_le_sqrt hφj.1 d.1 T).trans ?_
      rw [hds_re, Real.sqrt_sq (norm_nonneg _)]
      exact mul_le_mul hdn_star.le (state_sqrt_star_mul_self_le_norm hφj.1 T)
        (Real.sqrt_nonneg _) hδ.le
    have hb2 : ‖φ j (T * (y j - x))‖ ≤ ‖T‖ * δ := by
      have hst : ‖φ j (T * (-d.1))‖ ≤
          Real.sqrt (φ j (T * star T)).re * Real.sqrt (φ j (star (-d.1) * (-d.1))).re :=
        state_norm_mul_le_sqrt hφj.1 T (-d.1)
      have hT : Real.sqrt (φ j (T * star T)).re ≤ ‖T‖ := by
        simpa [star_star, norm_star] using state_sqrt_star_mul_self_le_norm hφj.1 (star T)
      have hnd : -d.1 = y j - x := by simp [d]
      rw [star_neg, neg_mul_neg, hsd_re, Real.sqrt_sq (norm_nonneg _), hnd] at hst
      exact hst.trans (mul_le_mul hT hdn_orb.le (norm_nonneg _) (norm_nonneg T))
    have hcent_j : φ j (y j * T) = φ j (T * y j) := hφj.2.2 (y j) (hy_mem j).1 T
    have hdecomp : φ₀ (x * T) - φ₀ (T * x) =
        (φ₀ (x * T) - φ j (x * T)) + φ j ((x - y j) * T) +
          (φ j (T * (y j - x)) + (φ j (T * x) - φ₀ (T * x))) := by
      rw [sub_mul, mul_sub, map_sub, map_sub, hcent_j]
      ring
    have hU1 : ‖φ₀ (x * T) - φ j (x * T)‖ < ε / 5 := by
      rw [norm_sub_rev]
      exact hψU.1
    have hU2 : ‖φ j (T * x) - φ₀ (T * x)‖ < ε / 5 := hψU.2
    have hdiv : ‖T‖ / (5 * (‖T‖ + 1)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hδT : δ * ‖T‖ ≤ ε / 5 := by
      calc
        δ * ‖T‖ = ε * (‖T‖ / (5 * (‖T‖ + 1))) := by dsimp [δ]; ring
        _ ≤ ε * (1 / 5) := mul_le_mul_of_nonneg_left hdiv hε.le
        _ = ε / 5 := by ring
    calc
      ‖φ₀ (x * T) - φ₀ (T * x)‖
          ≤ ‖φ₀ (x * T) - φ j (x * T)‖ + ‖φ j ((x - y j) * T)‖ +
              (‖φ j (T * (y j - x))‖ + ‖φ j (T * x) - φ₀ (T * x)‖) := by
            rw [hdecomp]
            exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ ε / 5 + δ * ‖T‖ + (‖T‖ * δ + ε / 5) := by
            gcongr
      _ ≤ ε := by linarith

end ClusterPointHypertrace

/-! ### Section 2: Closedness of Amenable Subalgebras (Proposition 4.7) -/

section Proposition47

/-- **Proposition 4.7 (`closedamenablecollection`):** For a concrete tracial von Neumann algebra
`(M, Ω)` on a separable Hilbert space `H`, the collection of amenable subalgebras
`N ∈ SubVonNeumannAlgebra M` is closed in the Effros–Maréchal topology. -/
theorem isClosed_isAmenableTracial {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : IsTracialCyclicVector M Ω) :
    IsClosed {N : SubVonNeumannAlgebra M |
      IsAmenableTracial N.1.toVNA (restrictTrace N.2 (vectorTrace M Ω))} := by
  rw [← isSeqClosed_iff_isClosed]
  intro N N₀ hN hlim
  have hex : ∀ n, ∃ φ ∈ extHypertraceSet M (N n).1.toVNA (vectorTrace M Ω), True := fun n ↦
    let ⟨φ, hφ⟩ := exists_extHypertrace_of_isAmenableTracial hΩ (N n).2 (hN n)
    ⟨φ, hφ, trivial⟩
  choose φ hφ _ using hex
  have hmap_le : Filter.map φ atTop ≤ 𝓟 (TauCeti.stateSpace (H →L[ℂ] H)) :=
    Filter.tendsto_principal.mpr <|
      Filter.Eventually.of_forall fun n ↦ (mem_extHypertraceSet_iff.mp (hφ n)).1
  obtain ⟨φ₀, hφ₀_state, hφ₀_cl⟩ := TauCeti.isCompact_stateSpace.exists_mapClusterPt hmap_le
  have hne : (extHypertraceSet M N₀.1.toVNA (vectorTrace M Ω)).Nonempty :=
    ⟨φ₀, mapClusterPt_mem_extHypertraceSet hlim hφ hφ₀_state hφ₀_cl⟩
  exact ((isAmenableTracial_tfae hΩ N₀.2).out 3 2).mp hne

/-- **Proposition 4.7 (`closedamenablecollection`, GNS form):** For a concrete von Neumann algebra
`M` with a faithful vector-approximable tracial state `τ` such that `τ.GNS` is separable, the
collection of amenable subalgebras of `gnsVonNeumannAlgebra hfaith happrox` is closed in the
Effros–Maréchal topology. -/
theorem isClosed_isAmenableTracial_gns {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η : Fin n → H),
      ∀ x : M, ‖τ x - ∑ j : Fin n, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    [TopologicalSpace.SeparableSpace τ.GNS] :
    IsClosed {N : SubVonNeumannAlgebra (gnsVonNeumannAlgebra hfaith happrox) |
      IsAmenableTracial N.1.toVNA
        (restrictTrace N.2
          (vectorTrace (gnsVonNeumannAlgebra hfaith happrox) τ.gnsVector))} :=
  isClosed_isAmenableTracial (isTracialCyclicVector_gnsVector hτ hfaith happrox)

/-- **Proposition 4.7 (`closedamenablecollection`, `L(G)` form):** For a countable discrete
group `G`, the set `amenableSubalgebrasL G` of amenable von Neumann subalgebras of `L(G)` is
closed in the Effros–Maréchal topology. -/
theorem isClosed_amenableSubalgebrasL (G : Type*) [Group G] [Countable G] :
    IsClosed (amenableSubalgebrasL G) := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : G ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  have heq : amenableSubalgebrasL G = {N : SubVonNeumannAlgebra (groupVonNeumannAlgebra G) |
      IsAmenableTracial N.1.toVNA
        (restrictTrace N.2 (vectorTrace (groupVonNeumannAlgebra G) (groupDelta (1 : G))))} := by
    refine Set.ext fun N ↦ ?_
    rw [mem_amenableSubalgebrasL_iff, Set.mem_ofPred_eq, isAmenableSubgroupVN_def,
      vectorTrace_groupDelta_one]
  rw [heq]
  exact isClosed_isAmenableTracial (isTracialCyclicVector_groupDelta_one G)

/-- For a countable discrete group `G`, `amenableSubalgebrasL G` is Borel measurable in
`SubVonNeumannAlgebra (groupVonNeumannAlgebra G)`. -/
theorem measurableSet_amenableSubalgebrasL (G : Type*) [Group G] [Countable G]
    [MeasurableSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))]
    [OpensMeasurableSpace (SubVonNeumannAlgebra (groupVonNeumannAlgebra G))] :
    MeasurableSet (amenableSubalgebrasL G) :=
  (isClosed_amenableSubalgebrasL G).measurableSet

end Proposition47

/-! ### Section 3: Conjugation Action and Equivariance on Hypertrace Sets (Lemma 4.8) -/

section EquivarianceAndAction

/-- Conjugation by `λ(g)` carries extended hypertraces for `M` to extended hypertraces for
`g • M`. -/
theorem stateConjAct_mem_extHypertraceSet_smul (G : Type*) [Group G] (g : G)
    (M : SubVonNeumannAlgebra (groupVonNeumannAlgebra G))
    {φ : WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)}
    (hφ : φ ∈ extHypertraceSet (groupVonNeumannAlgebra G) M.1.toVNA (groupTrace G)) :
    stateConjAct G g φ ∈
      extHypertraceSet (groupVonNeumannAlgebra G) (g • M).1.toVNA (groupTrace G) := by
  rw [mem_extHypertraceSet_iff] at hφ ⊢
  refine ⟨stateConjAct_mem_stateSpace G g hφ.1, fun x ↦ ?_, fun a ha T ↦ ?_⟩
  · rw [stateConjAct_apply]
    let y : groupVonNeumannAlgebra G :=
      star (leftRegularElem G g) * x * leftRegularElem G g
    change φ y.1 = groupTrace G x
    rw [hφ.2.1 y]
    dsimp [y]
    rw [(isTracialState_groupTrace G).map_mul_comm, ← mul_assoc]
    have hunit : leftRegularElem G g * star (leftRegularElem G g) = 1 := Subtype.ext <| by
      change leftRegularCLM G g * star (leftRegularCLM G g) = 1
      exact (Unitary.mem_iff.mp (leftRegularCLM_mem_unitary g)).2
    rw [hunit, one_mul]
  · rw [mem_subGroupVN_smul_iff] at ha
    let u := leftRegularCLM G g
    have hu1 : u * star u = 1 := (Unitary.mem_iff.mp (leftRegularCLM_mem_unitary g)).2
    rw [stateConjAct_apply, stateConjAct_apply]
    have h1 : star u * (a * T) * u = (star u * a * u) * (star u * T * u) := by
      calc
        star u * (a * T) * u = star u * (a * (u * star u) * T) * u := by rw [hu1, mul_one]
        _ = (star u * a * u) * (star u * T * u) := by simp only [mul_assoc]
    have h2 : star u * (T * a) * u = (star u * T * u) * (star u * a * u) := by
      calc
        star u * (T * a) * u = star u * (T * (u * star u) * a) * u := by rw [hu1, mul_one]
        _ = (star u * T * u) * (star u * a * u) := by simp only [mul_assoc]
    rw [h1, h2]
    exact hφ.2.2 (star u * a * u) ha (star u * T * u)

/-- **Lemma 4.8 (hypertrace-set form):** `stateConjAct G g` maps
`extHypertraceSet (L(G)) M τ₀` bijectively onto `extHypertraceSet (L(G)) (g • M) τ₀`. -/
theorem extHypertraceSet_smul_eq (G : Type*) [Group G] (g : G)
    (M : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)) :
    stateConjAct G g '' extHypertraceSet (groupVonNeumannAlgebra G) M.1.toVNA (groupTrace G) =
      extHypertraceSet (groupVonNeumannAlgebra G) (g • M).1.toVNA (groupTrace G) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    exact stateConjAct_mem_extHypertraceSet_smul G g M hφ
  · intro ψ hψ
    refine ⟨stateConjAct G g⁻¹ ψ, ?_, ?_⟩
    · have hmem := stateConjAct_mem_extHypertraceSet_smul G g⁻¹ (g • M) hψ
      rwa [inv_smul_smul] at hmem
    · rw [← stateConjAct_mul, mul_inv_cancel, stateConjAct_one]

/-- Conjugation by `λ(g)` preserves `amenableSubalgebrasL G`. -/
theorem smul_mem_amenableSubalgebrasL {G : Type*} [Group G] (g : G)
    {M : SubVonNeumannAlgebra (groupVonNeumannAlgebra G)} (hM : M ∈ amenableSubalgebrasL G) :
    g • M ∈ amenableSubalgebrasL G := by
  rw [mem_amenableSubalgebrasL_iff, isAmenableSubgroupVN_iff_extHypertraceSet_nonempty] at hM ⊢
  obtain ⟨φ, hφ⟩ := hM
  exact ⟨stateConjAct G g φ, stateConjAct_mem_extHypertraceSet_smul G g M hφ⟩

/-- Scoped left conjugation action of `G` on `amenableSubalgebrasL G`. -/
noncomputable scoped instance instMulActionAmenableSubalgebrasL (G : Type*) [Group G] :
    MulAction G (amenableSubalgebrasL G) where
  smul g M := ⟨g • M.1, smul_mem_amenableSubalgebrasL g M.2⟩
  one_smul M := Subtype.ext (one_smul G M.1)
  mul_smul g h M := Subtype.ext (mul_smul g h M.1)

/-- Coercion of `g • M` from `amenableSubalgebrasL G` to `SubVonNeumannAlgebra (L(G))`. -/
@[simp, grind =]
theorem coe_smul_amenableSubalgebrasL {G : Type*} [Group G]
    (g : G) (M : amenableSubalgebrasL G) : (g • M).1 = g • M.1 := rfl

/-- Scoped continuity of left translation by each `g : G` on `amenableSubalgebrasL G`. -/
scoped instance instContinuousConstSMulAmenableSubalgebrasL (G : Type*) [Group G] :
    ContinuousConstSMul G (amenableSubalgebrasL G) where
  continuous_const_smul g :=
    continuous_induced_rng.2
      ((EffrosMarechal.subGroupVonNeumannConjHomeomorph G g).continuous.comp continuous_subtype_val)

/-- Scoped measurability of left translation by each `g : G` on `amenableSubalgebrasL G` when `G`
is countable. -/
scoped instance instMeasurableConstSMulAmenableSubalgebrasL (G : Type*) [Group G] [Countable G] :
    MeasurableConstSMul G (amenableSubalgebrasL G) := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : G ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  exact ⟨fun g ↦ (continuous_const_smul g).measurable⟩

end EquivarianceAndAction

/-! ### Section 4: Hyperspace Map `hypMap`, Embedding, and Upper Semicontinuity (Prop 4.9) -/

section HyperspaceMapAndProp49

private lemma bddAbove_apply_image {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (K : CompactConvexProbStates X) (f : C(X, ℝ)) :
    BddAbove ((fun Λ : WeakDual ℝ C(X, ℝ) ↦ Λ f) '' K.carrier) := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨Λ, hΛ, rfl⟩
  exact (le_abs_self _).trans (probStateSet_abs_apply_le_norm (K.subset_probStateSet hΛ) f)

private lemma convex_image_restrictMulEmbedReal (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [CompactSpace X] [MulAction G X] (x₀ : X)
    (M : amenableSubalgebrasL G) :
    Convex ℝ (restrictMulEmbedReal G X x₀ ''
      extHypertraceSet (groupVonNeumannAlgebra G) M.1.1.toVNA (groupTrace G)) := by
  rintro _ ⟨ψ₁, hψ₁, rfl⟩ _ ⟨ψ₂, hψ₂, rfl⟩ a b ha hb hab
  refine ⟨a • ψ₁ + b • ψ₂,
    convex_extHypertraceSet (groupVonNeumannAlgebra G) M.1.1.toVNA (groupTrace G)
      hψ₁ hψ₂ ha hb hab, ?_⟩
  refine DFunLike.ext _ _ fun f ↦ ?_
  rw [restrictMulEmbedReal_apply]
  change (a • (ψ₁ (mulEmbed G X x₀ (f.realToRCLike ℂ))) +
      b • (ψ₂ (mulEmbed G X x₀ (f.realToRCLike ℂ)))).re =
    a * restrictMulEmbedReal G X x₀ ψ₁ f + b * restrictMulEmbedReal G X x₀ ψ₂ f
  rw [restrictMulEmbedReal_apply, restrictMulEmbedReal_apply]
  simp [Complex.real_smul]

/-- **Hyperspace map (`hyp`):** sends an amenable subalgebra `M ∈ amenableSubalgebrasL G` to the
compact convex set of real probability states on `X` obtained by restricting `extHypertraceSet
(L(G)) M τ₀` along `mulEmbed G X x₀`. -/
noncomputable def hypMap (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] (x₀ : X) (M : amenableSubalgebrasL G) : CompactConvexProbStates X where
  carrier :=
    restrictMulEmbedReal G X x₀ ''
      extHypertraceSet (groupVonNeumannAlgebra G) M.1.1.toVNA (groupTrace G)
  subset_probStateSet := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact restrictMulEmbedReal_mem_probStateSet G X x₀ (mem_extHypertraceSet_iff.mp hψ).1
  nonempty :=
    (exists_extHypertrace_group_of_isAmenable M.1 (mem_amenableSubalgebrasL_iff.mp M.2)).image _
  isClosed :=
    ((isCompact_extHypertraceSet (groupVonNeumannAlgebra G) M.1.1.toVNA (groupTrace G)).image
      (continuous_restrictMulEmbedReal G X x₀)).isClosed
  convex := convex_image_restrictMulEmbedReal G X x₀ M

/-- Definitional unfolding of `hypMap`. -/
theorem hypMap_def (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] (x₀ : X) (M : amenableSubalgebrasL G) :
    hypMap G X x₀ M =
      { carrier := restrictMulEmbedReal G X x₀ ''
          extHypertraceSet (groupVonNeumannAlgebra G) M.1.1.toVNA (groupTrace G)
        subset_probStateSet := fun _ ⟨_, hψ, heq⟩ ↦
          heq ▸ restrictMulEmbedReal_mem_probStateSet G X x₀ (mem_extHypertraceSet_iff.mp hψ).1
        nonempty :=
          (exists_extHypertrace_group_of_isAmenable M.1
            (mem_amenableSubalgebrasL_iff.mp M.2)).image _
        isClosed :=
          ((isCompact_extHypertraceSet (groupVonNeumannAlgebra G) M.1.1.toVNA
            (groupTrace G)).image (continuous_restrictMulEmbedReal G X x₀)).isClosed
        convex := by
          rintro _ ⟨ψ₁, hψ₁, rfl⟩ _ ⟨ψ₂, hψ₂, rfl⟩ a b ha hb hab
          refine ⟨a • ψ₁ + b • ψ₂,
            convex_extHypertraceSet (groupVonNeumannAlgebra G) M.1.1.toVNA (groupTrace G)
              hψ₁ hψ₂ ha hb hab, ?_⟩
          refine DFunLike.ext _ _ fun f ↦ ?_
          rw [restrictMulEmbedReal_apply]
          change (a • (ψ₁ (mulEmbed G X x₀ (f.realToRCLike ℂ))) +
              b • (ψ₂ (mulEmbed G X x₀ (f.realToRCLike ℂ)))).re =
            a * restrictMulEmbedReal G X x₀ ψ₁ f + b * restrictMulEmbedReal G X x₀ ψ₂ f
          rw [restrictMulEmbedReal_apply, restrictMulEmbedReal_apply]
          simp [Complex.real_smul] } := by
  rfl

/-- Carrier set of `hypMap G X x₀ M`. -/
@[simp, grind =]
theorem hypMap_carrier (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] (x₀ : X) (M : amenableSubalgebrasL G) :
    (hypMap G X x₀ M).carrier =
      restrictMulEmbedReal G X x₀ ''
        extHypertraceSet (groupVonNeumannAlgebra G) M.1.1.toVNA (groupTrace G) := by
  rfl

/-- The image collection `Hyp_X = {hypMap G X x₀ M | M ∈ amenableSubalgebrasL G}` inside
`CompactConvexProbStates X`. -/
noncomputable def hypSpace (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] (x₀ : X) : Set (CompactConvexProbStates X) :=
  Set.range (hypMap G X x₀)

/-- Definitional unfolding of `hypSpace`. -/
theorem hypSpace_def (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] (x₀ : X) :
    hypSpace G X x₀ = Set.range (hypMap G X x₀) := by
  rfl

/-- Membership characterization for `hypSpace`. -/
@[simp, grind =]
theorem mem_hypSpace_iff {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] {x₀ : X} {K : CompactConvexProbStates X} :
    K ∈ hypSpace G X x₀ ↔ ∃ M : amenableSubalgebrasL G, hypMap G X x₀ M = K :=
  Iff.rfl

/-- **Lemma 4.8 (`hyp eq`):** The hyperspace map `hypMap G X x₀` is `G`-equivariant. -/
theorem hypMap_smul (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (x₀ : X) (g : G) (M : amenableSubalgebrasL G) :
    hypMap G X x₀ (g • M) = g • hypMap G X x₀ M := by
  refine CompactConvexProbStates.ext ?_
  change (hypMap G X x₀ (g • M)).carrier = weakDualSMul g '' (hypMap G X x₀ M).carrier
  rw [hypMap_carrier, hypMap_carrier, coe_smul_amenableSubalgebrasL,
    ← extHypertraceSet_smul_eq G g M.1, Set.image_image, Set.image_image]
  ext Λ
  simp only [Set.mem_image, restrictMulEmbedReal_stateConjAct]

/-- Support functions on `CompactConvexProbStates X` are `1`-Lipschitz in `f : C(X, ℝ)`. -/
theorem abs_supportFun_sub_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (K : CompactConvexProbStates X) (f g : C(X, ℝ)) :
    |K.supportFun f - K.supportFun g| ≤ ‖f - g‖ := by
  have hle : ∀ u v : C(X, ℝ), K.supportFun u ≤ K.supportFun v + ‖u - v‖ := fun u v ↦ by
    refine csSup_le (K.nonempty.image _) ?_
    rintro _ ⟨Λ, hΛ, rfl⟩
    have hΛv : Λ v ≤ K.supportFun v := le_csSup (bddAbove_apply_image K v) ⟨Λ, hΛ, rfl⟩
    have hdiff : Λ (u - v) ≤ ‖u - v‖ :=
      (le_abs_self _).trans (probStateSet_abs_apply_le_norm (K.subset_probStateSet hΛ) (u - v))
    have hadd : Λ u = Λ v + Λ (u - v) := by rw [map_sub]; ring
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith [hle f g], by linarith [hle g f, norm_sub_rev f g]⟩

/-- Support functions on `CompactConvexProbStates X` lie in `[-‖f‖, ‖f‖]`. -/
theorem supportFun_mem_Icc_norm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (K : CompactConvexProbStates X) (f : C(X, ℝ)) :
    K.supportFun f ∈ Set.Icc (-‖f‖) ‖f‖ := by
  obtain ⟨Λ₀, hΛ₀⟩ := K.nonempty
  refine ⟨?_, ?_⟩
  · have h1 : -‖f‖ ≤ Λ₀ f := neg_le_of_abs_le (probStateSet_abs_apply_le_norm
      (K.subset_probStateSet hΛ₀) f)
    exact h1.trans (le_csSup (bddAbove_apply_image K f) ⟨Λ₀, hΛ₀, rfl⟩)
  · refine csSup_le (K.nonempty.image _) ?_
    rintro _ ⟨Λ, hΛ, rfl⟩
    exact (le_abs_self _).trans (probStateSet_abs_apply_le_norm (K.subset_probStateSet hΛ) f)

/-- On a compact space `X`, the support-function map `CompactConvexProbStates.supportFun` is
injective (by Hahn–Banach separation). -/
theorem supportFun_injective {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    Function.Injective (CompactConvexProbStates.supportFun (X := X)) := by
  have hsub : ∀ K₁ K₂ : CompactConvexProbStates X,
      K₁.supportFun = K₂.supportFun → K₁.carrier ⊆ K₂.carrier := by
    intro K₁ K₂ heq Λ hΛ
    by_contra hnot
    obtain ⟨ℓ, u, hKlt, hΛu⟩ := geometric_hahn_banach_closed_point K₂.convex K₂.isClosed hnot
    obtain ⟨f, hf⟩ := WeakDual.exists_forall_apply_eq_apply ℓ
    have hsup₂ : K₂.supportFun f ≤ u := by
      refine csSup_le (K₂.nonempty.image _) ?_
      rintro _ ⟨φ, hφ, rfl⟩
      exact (hf φ ▸ hKlt φ hφ).le
    have hΛle : Λ f ≤ K₁.supportFun f := le_csSup (bddAbove_apply_image K₁ f) ⟨Λ, hΛ, rfl⟩
    have heqf : K₁.supportFun f = K₂.supportFun f := congrFun heq f
    rw [hf Λ] at hΛu
    linarith
  intro K₁ K₂ heq
  exact CompactConvexProbStates.ext (Set.Subset.antisymm (hsub K₁ K₂ heq) (hsub K₂ K₁ heq.symm))

/-- Restriction of `CompactConvexProbStates.supportFun` to any dense subset `D ⊆ C(X, ℝ)` is
topologically inducing into `D → ℝ`. -/
theorem isInducing_supportFun_dense {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {D : Set C(X, ℝ)} (hD : Dense D) :
    IsInducing (fun K : CompactConvexProbStates X ↦ fun f : D ↦ K.supportFun f.1) := by
  let Φ : CompactConvexProbStates X → (D → ℝ) := fun K f ↦ K.supportFun f.1
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun f ↦ CompactConvexProbStates.continuous_supportFun f.1
  rw [isInducing_iff_nhds]
  intro K₀
  refine le_antisymm hΦ_cont.continuousAt.tendsto.le_comap fun s hs ↦ ?_
  rw [nhds_induced, Filter.mem_comap] at hs
  obtain ⟨V, hV_nhds, hV_sub⟩ := hs
  rw [nhds_pi, Filter.mem_pi] at hV_nhds
  obtain ⟨I, hIfin, t, ht_nhds, ht_sub⟩ := hV_nhds
  choose ε hε hball using fun f : hIfin.toFinset ↦
    Metric.mem_nhds_iff.mp (ht_nhds f.1)
  classical
  let ε₀ : ℝ := if h : hIfin.toFinset.Nonempty then
    (hIfin.toFinset.attach.inf' (Finset.Nonempty.attach h) ε) else 1
  have hε₀ : 0 < ε₀ := by
    dsimp only [ε₀]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro f _
      exact hε f
    · exact zero_lt_one
  have hε₀_le : ∀ f : hIfin.toFinset, ε₀ ≤ ε f := fun f ↦ by
    dsimp only [ε₀]
    split_ifs with hne
    · exact Finset.inf'_le ε (Finset.mem_attach _ f)
    · exact absurd ⟨f, f.2⟩ hne
  have hchoose : ∀ f : hIfin.toFinset, ∃ g ∈ D, ‖f.1 - g‖ < ε₀ / 3 := fun f ↦ by
    obtain ⟨g, hgD, hg⟩ := Metric.mem_closure_iff.mp (hD f.1) (ε₀ / 3) (by positivity)
    exact ⟨g, hgD, by simpa [dist_eq_norm, norm_sub_rev] using hg⟩
  choose g hgD hg_dist using hchoose
  let J : Finset D := Finset.univ.image fun f : hIfin.toFinset ↦ ⟨g f, hgD f⟩
  let W : Set (D → ℝ) := {y | ∀ d ∈ J, |y d - Φ K₀ d| < ε₀ / 3}
  have hW_nhds : W ∈ 𝓝 (Φ K₀) := by
    have hW_eq : W = Set.pi (J : Set D) fun d ↦ Metric.ball (Φ K₀ d) (ε₀ / 3) := by
      ext y
      simp [W, Metric.mem_ball, Real.dist_eq]
    rw [hW_eq]
    exact set_pi_mem_nhds J.finite_toSet fun d _ ↦ Metric.ball_mem_nhds _ (by positivity)
  refine Filter.mem_comap.mpr ⟨W, hW_nhds, fun K hKW ↦ hV_sub (ht_sub fun f hfI ↦ ?_)⟩
  let f' : hIfin.toFinset := ⟨f, hIfin.mem_toFinset.mpr hfI⟩
  let d : D := ⟨g f', hgD f'⟩
  have hdJ : d ∈ J := Finset.mem_image_of_mem _ (Finset.mem_univ f')
  have hKd : |K.supportFun d.1 - K₀.supportFun d.1| < ε₀ / 3 := hKW d hdJ
  have h1 : |K.supportFun f - K.supportFun d.1| ≤ ‖f - d.1‖ := abs_supportFun_sub_le K f d.1
  have h2 : |K₀.supportFun d.1 - K₀.supportFun f| ≤ ‖d.1 - f‖ := abs_supportFun_sub_le K₀ d.1 f
  have h3 : ‖f - d.1‖ < ε₀ / 3 := hg_dist f'
  have h4 : ‖d.1 - f‖ < ε₀ / 3 := by rwa [norm_sub_rev]
  have hdist : dist (K.supportFun f) (K₀.supportFun f) < ε f' := by
    rw [Real.dist_eq]
    have htri : |K.supportFun f - K₀.supportFun f| ≤
        |K.supportFun f - K.supportFun d.1| + |K.supportFun d.1 - K₀.supportFun d.1| +
          |K₀.supportFun d.1 - K₀.supportFun f| := by
      have t1 := abs_add_le (K.supportFun f - K.supportFun d.1)
        (K.supportFun d.1 - K₀.supportFun f)
      have t2 := abs_add_le (K.supportFun d.1 - K₀.supportFun d.1)
        (K₀.supportFun d.1 - K₀.supportFun f)
      have e1 : K.supportFun f - K₀.supportFun f =
          (K.supportFun f - K.supportFun d.1) + (K.supportFun d.1 - K₀.supportFun f) := by ring
      have e2 : K.supportFun d.1 - K₀.supportFun f =
          (K.supportFun d.1 - K₀.supportFun d.1) + (K₀.supportFun d.1 - K₀.supportFun f) := by ring
      linarith [e1 ▸ t1, e2 ▸ t2]
    exact lt_of_lt_of_le (by linarith) (hε₀_le f')
  exact hball f' (Metric.mem_ball.mpr hdist)

/-- Restriction of `CompactConvexProbStates.supportFun` to any dense subset `D ⊆ C(X, ℝ)` is a
topological embedding into `D → ℝ`. -/
theorem isEmbedding_supportFun_dense {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {D : Set C(X, ℝ)} (hD : Dense D) :
    IsEmbedding (fun K : CompactConvexProbStates X ↦ fun f : D ↦ K.supportFun f.1) := by
  refine ⟨isInducing_supportFun_dense hD, fun K₁ K₂ hK ↦ supportFun_injective (funext fun g ↦ ?_)⟩
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq]
  obtain ⟨f, hfD, hfg⟩ := Metric.mem_closure_iff.mp (hD g) (ε / 2) (by positivity)
  rw [dist_eq_norm] at hfg
  have h1 : |K₁.supportFun g - K₁.supportFun f| ≤ ‖g - f‖ := abs_supportFun_sub_le K₁ g f
  have h2 : |K₂.supportFun f - K₂.supportFun g| ≤ ‖g - f‖ := by
    simpa only [norm_sub_rev] using abs_supportFun_sub_le K₂ f g
  have hEqf : K₁.supportFun f = K₂.supportFun f := congrFun hK ⟨f, hfD⟩
  have htri : |K₁.supportFun g - K₂.supportFun g| ≤
      |K₁.supportFun g - K₁.supportFun f| + |K₂.supportFun f - K₂.supportFun g| := by
    have t := abs_add_le (K₁.supportFun g - K₁.supportFun f) (K₂.supportFun f - K₂.supportFun g)
    have e : K₁.supportFun g - K₂.supportFun g =
        (K₁.supportFun g - K₁.supportFun f) + (K₂.supportFun f - K₂.supportFun g) := by
      rw [hEqf]; ring
    linarith [e ▸ t]
  linarith

/-- When `X` is compact Hausdorff and second countable, `CompactConvexProbStates X` is second
countable. -/
theorem secondCountableTopology_compactConvexProbStates {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] :
    SecondCountableTopology (CompactConvexProbStates X) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(X, ℝ)
  have _ : Countable D := hD_count.to_subtype
  exact (isEmbedding_supportFun_dense hD_dense).isInducing.secondCountableTopology

/-- **Countable product embedding (Eq. `(emb)`):** When `X` is compact Hausdorff and second
countable, there exists a countable dense subset `D ⊆ C(X, ℝ)` such that `K ↦ (f ↦ K.supportFun
f)` embeds `CompactConvexProbStates X` (and its subspace `hypSpace G X x₀`) into the countable
product `∀ f : D, Set.Icc (-‖f.1‖) ‖f.1‖` (and into `D → ℝ`). -/
theorem exists_countable_isEmbedding_compactConvexProbStates {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] :
    ∃ D : Set C(X, ℝ), D.Countable ∧ Dense D ∧
      IsEmbedding (fun K : CompactConvexProbStates X ↦ fun f : D ↦ K.supportFun f.1) ∧
      IsEmbedding (fun K : CompactConvexProbStates X ↦
        fun f : D ↦ (⟨K.supportFun f.1, supportFun_mem_Icc_norm K f.1⟩ :
          Set.Icc (-‖f.1‖) ‖f.1‖)) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(X, ℝ)
  have hEmb := isEmbedding_supportFun_dense hD_dense
  let incl : (∀ f : D, Set.Icc (-‖f.1‖) ‖f.1‖) → (D → ℝ) := fun y f ↦ (y f).1
  have hincl : IsEmbedding incl :=
    IsEmbedding.piMap (f := fun f : D ↦ (Subtype.val : Set.Icc (-‖f.1‖) ‖f.1‖ → ℝ))
      fun _ ↦ IsEmbedding.subtypeVal
  refine ⟨D, hD_count, hD_dense, hEmb, ?_⟩
  exact hincl.of_comp_iff.mp hEmb

/-- **Countable product embedding on `hypSpace G X x₀` (Eq. `(emb)`):** Restriction of the
countable support-function embedding to `hypSpace G X x₀ ⊆ CompactConvexProbStates X`. -/
theorem exists_countable_isEmbedding_hypSpace (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MulAction G X] (x₀ : X) :
    ∃ D : Set C(X, ℝ), D.Countable ∧ Dense D ∧
      IsEmbedding (fun K : hypSpace G X x₀ ↦ fun f : D ↦ K.1.supportFun f.1) := by
  obtain ⟨D, hD_count, hD_dense, hEmb, -⟩ :=
    exists_countable_isEmbedding_compactConvexProbStates (X := X)
  exact ⟨D, hD_count, hD_dense, hEmb.comp IsEmbedding.subtypeVal⟩

/-- **Proposition 4.9 (`measurable`, upper semicontinuity):** For a countable discrete group `G`,
a compact `G`-space `X`, basepoint `x₀ : X`, and test function `f : C(X, ℝ)`, the support-function
composition `M ↦ (hypMap G X x₀ M).supportFun f` is upper semicontinuous on
`amenableSubalgebrasL G`. -/
theorem upperSemicontinuous_hypMap_supportFun (G : Type*) [Group G] [Countable G]
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [MulAction G X] (x₀ : X) (f : C(X, ℝ)) :
    UpperSemicontinuous (fun M : amenableSubalgebrasL G ↦ (hypMap G X x₀ M).supportFun f) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro c
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : G ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  rw [← isSeqClosed_iff_isClosed]
  intro M M₀ hM hlim
  have hmax : ∀ n : ℕ, ∃ φ ∈ extHypertraceSet (groupVonNeumannAlgebra G) (M n).1.1.toVNA
      (groupTrace G),
      (hypMap G X x₀ (M n)).supportFun f = (restrictMulEmbedReal G X x₀ φ) f := by
    intro n
    let K := hypMap G X x₀ (M n)
    have hK_comp : IsCompact K.carrier :=
      isCompact_probStateSet.of_isClosed_subset K.isClosed K.subset_probStateSet
    obtain ⟨Λ, hΛK, hΛmax⟩ :=
      hK_comp.exists_isMaxOn K.nonempty (WeakDual.eval_continuous f).continuousOn
    obtain ⟨φ, hφ, rfl⟩ := hΛK
    refine ⟨φ, hφ, le_antisymm (csSup_le (K.nonempty.image _) ?_)
      (le_csSup (bddAbove_apply_image K f) ⟨restrictMulEmbedReal G X x₀ φ,
        ⟨φ, hφ, rfl⟩, rfl⟩)⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hΛmax hψ
  choose φ hφ hφ_max using hmax
  have hmap_le : Filter.map φ atTop ≤
      𝓟 (TauCeti.stateSpace (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :=
    Filter.tendsto_principal.mpr <|
      Filter.Eventually.of_forall fun n ↦ (mem_extHypertraceSet_iff.mp (hφ n)).1
  obtain ⟨φ₀, hφ₀_state, hφ₀_cl⟩ := TauCeti.isCompact_stateSpace.exists_mapClusterPt hmap_le
  have hφ_ext : ∀ n, φ n ∈ extHypertraceSet (groupVonNeumannAlgebra G) (M n).1.1.toVNA
      (vectorTrace (groupVonNeumannAlgebra G) (groupDelta (1 : G))) := by
    simpa only [vectorTrace_groupDelta_one] using hφ
  have hφ₀_ext : φ₀ ∈ extHypertraceSet (groupVonNeumannAlgebra G) M₀.1.1.toVNA (groupTrace G) := by
    simpa only [vectorTrace_groupDelta_one] using
      mapClusterPt_mem_extHypertraceSet
        (continuous_subtype_val.tendsto M₀ |>.comp hlim) hφ_ext hφ₀_state hφ₀_cl
  have hcont_eval : Continuous
      (fun ψ : WeakDual ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) ↦
        (restrictMulEmbedReal G X x₀ ψ) f) :=
    (WeakDual.eval_continuous f).comp (continuous_restrictMulEmbedReal G X x₀)
  have hcl_eval : MapClusterPt ((restrictMulEmbedReal G X x₀ φ₀) f) atTop
      (fun n ↦ (restrictMulEmbedReal G X x₀ (φ n)) f) :=
    hcont_eval.continuousAt.mapClusterPt hφ₀_cl
  have hmap_Ici : Filter.map (fun n ↦ (restrictMulEmbedReal G X x₀ (φ n)) f) atTop ≤
      𝓟 (Set.Ici c) :=
    Filter.tendsto_principal.mpr <| Filter.Eventually.of_forall fun n ↦ by
      rw [Set.mem_Ici, ← hφ_max n]
      exact hM n
  have hφ₀_ge : c ≤ (restrictMulEmbedReal G X x₀ φ₀) f := by
    have hmem_cl : (restrictMulEmbedReal G X x₀ φ₀) f ∈ closure (Set.Ici c) :=
      mem_closure_iff_clusterPt.mpr (ClusterPt.mono hcl_eval hmap_Ici)
    rwa [isClosed_Ici.closure_eq, Set.mem_Ici] at hmem_cl
  have hφ₀_le : (restrictMulEmbedReal G X x₀ φ₀) f ≤ (hypMap G X x₀ M₀).supportFun f :=
    le_csSup (bddAbove_apply_image (hypMap G X x₀ M₀) f)
      ⟨restrictMulEmbedReal G X x₀ φ₀, ⟨φ₀, hφ₀_ext, rfl⟩, rfl⟩
  exact hφ₀_ge.trans hφ₀_le

/-- **Proposition 4.9 (`measurable`):** For a countable discrete group `G` and a compact
metrizable (second countable Hausdorff) `G`-space `X`, the hyperspace map
`hypMap G X x₀ : amenableSubalgebrasL G → CompactConvexProbStates X` is Borel measurable. -/
theorem measurable_hypMap (G : Type*) [Group G] [Countable G]
    (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MulAction G X] (x₀ : X)
    [MeasurableSpace (amenableSubalgebrasL G)] [OpensMeasurableSpace (amenableSubalgebrasL G)]
    [MeasurableSpace (CompactConvexProbStates X)] [BorelSpace (CompactConvexProbStates X)] :
    Measurable (hypMap G X x₀) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(X, ℝ)
  have _ : Countable D := hD_count.to_subtype
  let Φ : CompactConvexProbStates X → (D → ℝ) := fun K f ↦ K.supportFun f.1
  have hΦ_ind : IsInducing Φ := (isEmbedding_supportFun_dense hD_dense).isInducing
  have hm : (‹MeasurableSpace (CompactConvexProbStates X)›) =
      MeasurableSpace.comap Φ MeasurableSpace.pi := by
    rw [BorelSpace.measurable_eq (α := CompactConvexProbStates X), hΦ_ind.eq_induced, borel_comap,
      ← BorelSpace.measurable_eq (α := D → ℝ)]
  rw [measurable_iff_comap_le, hm, MeasurableSpace.comap_comp, ← measurable_iff_comap_le,
    measurable_pi_iff]
  intro f
  exact (upperSemicontinuous_hypMap_supportFun G X x₀ f.1).measurable

end HyperspaceMapAndProp49

end Papers.arxiv_2309_10494
