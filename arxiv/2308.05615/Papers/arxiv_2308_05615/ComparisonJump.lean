module

public import Papers.arxiv_2308_05615.CommutatorContour
public import Papers.arxiv_2308_05615.ImpulsiveSystems

import Mathlib.Analysis.Normed.Operator.Banach

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Bivziuk, Sergey Dashkovskiy,
   Vitalii Slynko, "Comparison theorem for infinite-dimensional linear impulsive systems",
   arXiv:2308.05615, https://arxiv.org/abs/2308.05615. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Hadamard Jump Operators and Convergence Criterion `\eqref{convergence}`

Formalizes the Section 4 preliminaries (`revision.tex:367-439`) of Bivziuk–Dashkovskiy–Slynko
(`arXiv:2308.05615`) under standard Lean axioms:
- Closed-graph boundedness of `{B, A^m} T_t` for `t > 0` (`nestedCommutatorSemigroupOp`).
- Global boundedness of `{B, A^m}` (`D({B, A^m}) = ⊤`) from `\eqref{ComIneq}` via the resolvent
  commutator identity `nestedCommutatorResolvent_sub_apply` as `r → +∞`.
- Root-test convergence condition `\eqref{convergence}` (`comparisonConvergenceCond`) and
  summability of the comparison majorant `μ`.
- Well-posedness (`HadamardSeriesWellPosed`), domain preservation, and definition of the
  comparison jump operators `hadamardSeriesOp`, `comparisonJumpSeq`, and `comparisonPlusJumpSeq`.

All declarations live strictly in `namespace Papers.arxiv_2308_05615`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_05615

open Filter Topology TauCeti.Semigroups
open scoped ENNReal

section ClosedComp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private def closedCompCLM (Q : X →ₗ.[ℂ] X) (hQ : Q.IsClosed) (T : X →L[ℂ] X)
    (hT : ∀ y : X, T y ∈ Q.domain) : X →L[ℂ] X :=
  let g : X →ₗ[ℂ] X :=
    { toFun := fun y ↦ Q ⟨T y, hT y⟩
      map_add' := fun y z ↦ by
        rw [show (⟨T (y + z), hT (y + z)⟩ : Q.domain) = ⟨T y, hT y⟩ + ⟨T z, hT z⟩ from
            Subtype.ext (T.map_add y z), Q.map_add]
      map_smul' := fun c y ↦ by
        rw [RingHom.id_apply, show (⟨T (c • y), hT (c • y)⟩ : Q.domain) = c • ⟨T y, hT y⟩ from
            Subtype.ext (T.map_smul c y), Q.map_smul] }
  ContinuousLinearMap.ofIsClosedGraph <| by
    let phi : X × X → X × X := fun p ↦ (T p.1, p.2)
    rw [show (g.graph : Set (X × X)) = phi ⁻¹' (Q.graph : Set (X × X)) from by
      ext ⟨y, z⟩
      simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_graph_iff,
        LinearPMap.mem_graph_iff, phi, g, LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun hyz ↦ ⟨⟨T y, hT y⟩, rfl, hyz.symm⟩, fun ⟨w, hw1, hw2⟩ ↦ by
        rw [show w = ⟨T y, hT y⟩ from Subtype.ext hw1] at hw2; exact hw2.symm⟩]
    exact hQ.preimage ((T.continuous.comp continuous_fst).prodMk continuous_snd)

private lemma closedCompCLM_apply (Q : X →ₗ.[ℂ] X) (hQ : Q.IsClosed) (T : X →L[ℂ] X)
    (hT : ∀ y : X, T y ∈ Q.domain) (y : X) :
    closedCompCLM Q hQ T hT y = Q ⟨T y, hT y⟩ := rfl

end ClosedComp

/-! ### Section 1: `{B, A^m} T_t`, Global Commutator Bound, and `\eqref{convergence}` -/

section ConvergenceCondition

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Bounded linear operator `{B, A^m} T_t ∈ L(X)` for `t > 0`, obtained by the closed graph
theorem from `{B, A^m}` closed and `T_t(X) ⊆ D(A) ⊆ D({B, A^m})`. -/
def nestedCommutatorSemigroupOp (A B : X →ₗ.[ℂ] X) {a φ K : ℝ} (hA : IsPazySectorial A a φ K)
    (hAB : HasNestedCommutators A B) (t : ℝ) (ht : 0 < t) (m : ℕ) : X →L[ℂ] X :=
  closedCompCLM (nestedCommutator A B m) (hAB.isClosed m)
    ((semigroupOfPazy A hA).complexLinearOperator (isComplexLinear_semigroupOfPazy A hA) t.toNNReal)
    (fun y ↦ hAB.domain_le m <| by
      simpa [StronglyContinuousSemigroup.complexLinearOperator_apply,
        ← StronglyContinuousSemigroup.realOperator_def, Real.coe_toNNReal t ht.le] using
        semigroupOfPazy_apply_mem_domain A hA ht y)

@[simp]
theorem nestedCommutatorSemigroupOp_apply (A B : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) (hAB : HasNestedCommutators A B) {t : ℝ} (ht : 0 < t) (m : ℕ)
    (y : X) :
    nestedCommutatorSemigroupOp A B hA hAB t ht m y =
      nestedCommutator A B m ⟨(semigroupOfPazy A hA).realOperator t y,
        hAB.domain_le m (semigroupOfPazy_apply_mem_domain A hA ht y)⟩ := by
  rw [nestedCommutatorSemigroupOp, closedCompCLM_apply]
  exact congrArg (nestedCommutator A B m) (Subtype.ext <| by
    dsimp only
    rw [StronglyContinuousSemigroup.complexLinearOperator_apply,
      ← StronglyContinuousSemigroup.realOperator_def])

private lemma add_ofReal_mem_pazySector {a φ r : ℝ} (hφ : Real.pi / 2 < φ) (hr : 0 < r) :
    (a : ℂ) + (r : ℂ) ∈ pazySector a φ := by
  rw [mem_pazySector_iff, add_sub_cancel_left]
  refine ⟨by intro h; simp [hr.ne'] at h, ?_⟩
  rw [Complex.arg_ofReal_of_nonneg hr.le, abs_zero]
  linarith [Real.pi_pos]

/-- Under `IsPazySectorial`, `HasNestedCommutators`, and `\eqref{ComIneq}`, letting `λ = a + r`
as `r → +∞` in `nestedCommutatorResolvent_sub_apply` yields `‖{B, A^m} x‖ ≤ K₁ η^m ‖x‖`
for all `x ∈ D(A)`. -/
theorem norm_nestedCommutator_le_const_mul {A B : X →ₗ.[ℂ] X} {hAB : HasNestedCommutators A B}
    {a φ K K₁ η : ℝ} (hA : IsPazySectorial A a φ K)
    (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) (m : ℕ) (x : A.domain) :
    ‖nestedCommutator A B m ⟨(x : X), hAB.domain_le m x.2⟩‖ ≤ K₁ * η ^ m * ‖(x : X)‖ := by
  let w : A.domain := ⟨nestedCommutator A B m ⟨(x : X), hAB.domain_le m x.2⟩,
    hAB.maps_domain m x.2⟩
  have hK := hA.k_pos
  have hK₁ := hB.k1_pos
  have hη := hB.eta_pos
  have hres_eq (r : ℝ) (hr : 0 < r) :
      ((r : ℂ) • A.resolvent ((a : ℂ) + r) (w : X) - (w : X)) =
        A.resolvent ((a : ℂ) + r) (A w - (a : ℂ) • (w : X)) := by
    have hlam := hA.pazySector_subset (add_ofReal_mem_pazySector hA.pi_div_two_lt hr)
    have h1 := LinearPMap.resolvent_smul_sub_apply hlam w
    have h2 : (((a : ℂ) + r) • (w : X) - A w) =
        (r : ℂ) • (w : X) - (A w - (a : ℂ) • (w : X)) := by rw [add_smul]; abel
    rw [h2, (A.resolvent ((a : ℂ) + r)).map_sub, (A.resolvent ((a : ℂ) + r)).map_smul] at h1
    exact sub_eq_iff_eq_add.mpr ((eq_add_of_sub_eq h1).trans (add_comm _ _))
  have htend : Tendsto (fun r : ℝ ↦ (r : ℂ) • A.resolvent ((a : ℂ) + r) (w : X)) atTop
      (𝓝 (w : X)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun r : ℝ ↦ K * ‖A w - (a : ℂ) • (w : X)‖ / r)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hmem := add_ofReal_mem_pazySector (a := a) hA.pi_div_two_lt hr
      rw [hres_eq r hr]
      have hnr : ‖A.resolvent ((a : ℂ) + r)‖ ≤ K / r := by
        simpa [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le] using
          hA.norm_resolvent_le hmem
      exact ((A.resolvent ((a : ℂ) + r)).le_opNorm _).trans <|
        (mul_le_mul_of_nonneg_right hnr (norm_nonneg _)).trans_eq (by ring)
    · simpa only [div_eq_mul_inv, mul_zero] using
        tendsto_inv_atTop_zero.const_mul (K * ‖A w - (a : ℂ) • (w : X)‖)
  have hbd : ∀ᶠ r : ℝ in atTop,
      ‖(r : ℂ) • A.resolvent ((a : ℂ) + r) (w : X)‖ ≤
        K₁ * η ^ m * ‖(x : X)‖ + (K * K₁ * η ^ (m + 1) * ‖(x : X)‖) / r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hmem := add_ofReal_mem_pazySector (a := a) hA.pi_div_two_lt hr
    have hlam := hA.pazySector_subset hmem
    have hsub := nestedCommutatorResolvent_sub_apply A B hAB m hlam x.2
    have hrw : (r : ℂ) • A.resolvent ((a : ℂ) + r) (w : X) =
        (r : ℂ) • nestedCommutatorResolvent A B hAB m hlam (x : X) -
          (r : ℂ) • A.resolvent ((a : ℂ) + r)
            (nestedCommutatorResolvent A B hAB (m + 1) hlam (x : X)) := by
      have hsub' : A.resolvent ((a : ℂ) + r) (w : X) =
          nestedCommutatorResolvent A B hAB m hlam (x : X) -
            A.resolvent ((a : ℂ) + r)
              (nestedCommutatorResolvent A B hAB (m + 1) hlam (x : X)) :=
        (sub_eq_iff_eq_add'.mpr (eq_add_of_sub_eq hsub)).symm
      rw [hsub', smul_sub]
    have h1 : ‖(r : ℂ) • nestedCommutatorResolvent A B hAB m hlam (x : X)‖ ≤
        K₁ * η ^ m * ‖(x : X)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have hle : ‖nestedCommutatorResolvent A B hAB m hlam‖ ≤ K₁ * η ^ m / r := by
        simpa [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le] using
          hB.norm_le m hmem hlam
      calc r * ‖nestedCommutatorResolvent A B hAB m hlam (x : X)‖
          ≤ r * (‖nestedCommutatorResolvent A B hAB m hlam‖ * ‖(x : X)‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hr.le
        _ ≤ r * ((K₁ * η ^ m / r) * ‖(x : X)‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) hr.le
        _ = K₁ * η ^ m * ‖(x : X)‖ := by field_simp
    have h2 : ‖(r : ℂ) • A.resolvent ((a : ℂ) + r)
        (nestedCommutatorResolvent A B hAB (m + 1) hlam (x : X))‖ ≤
        (K * K₁ * η ^ (m + 1) * ‖(x : X)‖) / r := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have hres_le : ‖A.resolvent ((a : ℂ) + r)‖ ≤ K / r := by
        simpa [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le] using
          hA.norm_resolvent_le hmem
      have hq_le : ‖nestedCommutatorResolvent A B hAB (m + 1) hlam‖ ≤ K₁ * η ^ (m + 1) / r := by
        simpa [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le] using
          hB.norm_le (m + 1) hmem hlam
      calc r * ‖A.resolvent ((a : ℂ) + r)
              (nestedCommutatorResolvent A B hAB (m + 1) hlam (x : X))‖
          ≤ r * (‖A.resolvent ((a : ℂ) + r)‖ *
              (‖nestedCommutatorResolvent A B hAB (m + 1) hlam‖ * ‖(x : X)‖)) :=
              mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
                hr.le
        _ ≤ r * ((K / r) * ((K₁ * η ^ (m + 1) / r) * ‖(x : X)‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hres_le
                (mul_le_mul_of_nonneg_right hq_le (norm_nonneg _)) (by positivity) (by positivity))
                hr.le
        _ = (K * K₁ * η ^ (m + 1) * ‖(x : X)‖) / r := by field_simp
    rw [hrw]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have htend_rhs : Tendsto (fun r : ℝ ↦
      K₁ * η ^ m * ‖(x : X)‖ + (K * K₁ * η ^ (m + 1) * ‖(x : X)‖) / r)
      atTop (𝓝 (K₁ * η ^ m * ‖(x : X)‖)) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (K * K₁ * η ^ (m + 1) * ‖(x : X)‖))
  exact le_of_tendsto_of_tendsto htend.norm htend_rhs hbd

omit [CompleteSpace X] in
private lemma exists_seq_tendsto_of_dense {A : X →ₗ.[ℂ] X} (hdense : Dense (A.domain : Set X))
    (y : X) : ∃ s : ℕ → A.domain, Tendsto (fun n : ℕ ↦ (s n : X)) atTop (𝓝 y) := by
  have hchoose (n : ℕ) : ∃ x : A.domain, dist (x : X) y < (n + 1 : ℝ)⁻¹ := by
    obtain ⟨z, hz_ball, hz_mem⟩ :=
      Metric.dense_iff.mp hdense y ((n + 1 : ℝ)⁻¹) (inv_pos.mpr (by positivity))
    exact ⟨⟨z, hz_mem⟩, Metric.mem_ball.mp hz_ball⟩
  choose s hs using hchoose
  refine ⟨s, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ (hs n).trans_le ?_⟩
  rw [one_div] at hN
  exact (inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le

/-- By density of `D(A)` and closedness of `{B, A^m}`, `\eqref{ComIneq}` implies
`D({B, A^m}) = ⊤`. -/
theorem nestedCommutator_domain_eq_top_of_bound {A B : X →ₗ.[ℂ] X}
    {hAB : HasNestedCommutators A B} {a φ K K₁ η : ℝ} (hA : IsPazySectorial A a φ K)
    (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) (m : ℕ) :
    (nestedCommutator A B m).domain = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨s, hs_tend⟩ := exists_seq_tendsto_of_dense hA.dense_domain y
  let v : ℕ → X := fun n ↦ nestedCommutator A B m ⟨(s n : X), hAB.domain_le m (s n).2⟩
  have hK₁ := hB.k1_pos
  have hη := hB.eta_pos
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let M : ℝ := K₁ * η ^ m + 1
    have hM : 0 < M := by positivity
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hs_tend.cauchySeq) (ε / M) (div_pos hε hM)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hdiff : v p - v q = nestedCommutator A B m ⟨((s p - s q : A.domain) : X),
        hAB.domain_le m (s p - s q).2⟩ := by
      dsimp only [v]; rw [← (nestedCommutator A B m).map_sub]; rfl
    rw [dist_eq_norm, hdiff]
    have hle := (norm_nestedCommutator_le_const_mul hA hB m (s p - s q)).trans_eq
      (by rw [Submodule.coe_sub, ← dist_eq_norm])
    exact hle.trans_lt <| (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith)
      dist_nonneg).trans_lt <| (mul_lt_mul_of_pos_left (hN p hp q hq) hM).trans_eq
        (mul_div_cancel₀ ε hM.ne')
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have hgraph : (y, z) ∈ ((nestedCommutator A B m).graph : Set (X × X)) :=
    (hAB.isClosed m).mem_of_tendsto (hs_tend.prodMk_nhds hz)
      (Eventually.of_forall fun n ↦ (LinearPMap.mem_graph_iff _).mpr
        ⟨⟨(s n : X), hAB.domain_le m (s n).2⟩, rfl, rfl⟩)
  exact LinearPMap.mem_domain_of_mem_graph hgraph

theorem norm_nestedCommutator_le_of_domain_top {A B : X →ₗ.[ℂ] X}
    {hAB : HasNestedCommutators A B} {a φ K K₁ η : ℝ} (hA : IsPazySectorial A a φ K)
    (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) (m : ℕ) (y : X) :
    ‖nestedCommutator A B m ⟨y, (nestedCommutator_domain_eq_top_of_bound hA hB m).symm ▸
      Submodule.mem_top⟩‖ ≤ K₁ * η ^ m * ‖y‖ := by
  have hK₁ := hB.k1_pos
  have hη := hB.eta_pos
  obtain ⟨s, hs_tend⟩ := exists_seq_tendsto_of_dense hA.dense_domain y
  have htop : ∀ u : X, u ∈ (nestedCommutator A B m).domain := fun _ ↦
    (nestedCommutator_domain_eq_top_of_bound hA hB m).symm ▸ Submodule.mem_top
  let C : X →L[ℂ] X := closedCompCLM (nestedCommutator A B m) (hAB.isClosed m)
    (ContinuousLinearMap.id ℂ X) (fun u ↦ htop u)
  have hv_tend : Tendsto (fun n : ℕ ↦ nestedCommutator A B m ⟨(s n : X), hAB.domain_le m (s n).2⟩)
      atTop (𝓝 (nestedCommutator A B m ⟨y, htop y⟩)) := by
    have ht : Tendsto (fun n : ℕ ↦ C (s n : X)) atTop (𝓝 (C y)) :=
      C.continuous.continuousAt.tendsto.comp hs_tend
    refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
    exact closedCompCLM_apply (nestedCommutator A B m) (hAB.isClosed m)
      (ContinuousLinearMap.id ℂ X) _ (s n : X)
  exact le_of_tendsto_of_tendsto hv_tend.norm (hs_tend.norm.const_mul (K₁ * η ^ m))
    (Eventually.of_forall fun n ↦ norm_nestedCommutator_le_const_mul hA hB m (s n))

theorem norm_nestedCommutatorSemigroupOp_le_of_bound (A B : X →ₗ.[ℂ] X) {a φ K K₁ η : ℝ}
    (hA : IsPazySectorial A a φ K) (hAB : HasNestedCommutators A B)
    (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ‖nestedCommutatorSemigroupOp A B hA hAB t ht m‖ ≤
      K₁ * ‖(semigroupOfPazy A hA).realOperator t‖ * η ^ m := by
  have hK₁ := hB.k1_pos
  have hη := hB.eta_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [nestedCommutatorSemigroupOp_apply]
  have h1 := norm_nestedCommutator_le_const_mul hA hB m
    ⟨(semigroupOfPazy A hA).realOperator t y, semigroupOfPazy_apply_mem_domain A hA ht y⟩
  have h2 := ((semigroupOfPazy A hA).realOperator t).le_opNorm y
  exact h1.trans <| (mul_le_mul_of_nonneg_left h2 (mul_nonneg hK₁.le (pow_nonneg hη.le m))).trans_eq
    (by ring)

/-- Root-test convergence hypothesis `\eqref{convergence}` (`revision.tex:381-385`) in `ℝ≥0∞`:
`2 e χmax limsup_{m → ∞} (‖{B, A^m} T_{θ - χmax}‖^{1/m} / m) < 1`. -/
def comparisonConvergenceCond (A B : X →ₗ.[ℂ] X) {a φ K : ℝ} (hA : IsPazySectorial A a φ K)
    (hAB : HasNestedCommutators A B) (θ χmax : ℝ) (hθχ : 0 < θ - χmax) : Prop :=
  ENNReal.ofReal (2 * Real.exp 1 * χmax) *
    Filter.limsup (fun m : ℕ ↦
      ENNReal.ofReal (‖nestedCommutatorSemigroupOp A B hA hAB (θ - χmax) hθχ m‖ ^
        ((m : ℝ)⁻¹) / (m : ℝ))) atTop < 1

lemma comparisonConvergenceCond_iff (A B : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) (hAB : HasNestedCommutators A B)
    (θ χmax : ℝ) (hθχ : 0 < θ - χmax) :
    comparisonConvergenceCond A B hA hAB θ χmax hθχ ↔
      ENNReal.ofReal (2 * Real.exp 1 * χmax) *
        Filter.limsup (fun m : ℕ ↦
          ENNReal.ofReal (‖nestedCommutatorSemigroupOp A B hA hAB (θ - χmax) hθχ m‖ ^
            ((m : ℝ)⁻¹) / (m : ℝ))) atTop < 1 := by rfl

private lemma pow_div_factorial_le_exp_pow (m : ℕ) :
    (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1) ^ m := by
  have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
      ∑ k ∈ Finset.range (m + 1), (m : ℝ) ^ k / (k.factorial : ℝ) :=
    Finset.single_le_sum (f := fun k : ℕ ↦ (m : ℝ) ^ k / (k.factorial : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have h2 := h1.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1))
  rwa [show Real.exp (m : ℝ) = (Real.exp 1) ^ m by
    simp [← Real.exp_nat_mul 1 m, mul_one]] at h2

/-- Under `\eqref{convergence}`, the majorant series
`μ := ∑' m, ((2 χmax)^m / m!) ‖{B, A^m} T_{θ - χmax}‖` from `revision.tex:436-439` converges. -/
theorem summable_comparisonMajorant_of_convergence (A B : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) (hAB : HasNestedCommutators A B)
    {θ χmax : ℝ} (hχ0 : 0 ≤ χmax) (hθχ : 0 < θ - χmax)
    (hconv : comparisonConvergenceCond A B hA hAB θ χmax hθχ) :
    Summable (fun m : ℕ ↦ ((2 * χmax) ^ m / (m.factorial : ℝ)) *
      ‖nestedCommutatorSemigroupOp A B hA hAB (θ - χmax) hθχ m‖) := by
  let op := nestedCommutatorSemigroupOp A B hA hAB (θ - χmax) hθχ
  rcases hχ0.eq_or_lt with rfl | hχpos
  · exact summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      have hm0 : m ≠ 0 := by simpa using hm
      simp [hm0]
  · set c : ℝ := 2 * Real.exp 1 * χmax
    have hc_pos : 0 < c := by positivity
    set L : ℝ≥0∞ := Filter.limsup (fun m : ℕ ↦
      ENNReal.ofReal (‖op m‖ ^ ((m : ℝ)⁻¹) / (m : ℝ))) atTop
    have hL_lt : L < ENNReal.ofReal c⁻¹ := by
      by_contra! hle
      have h1 : ENNReal.ofReal c * ENNReal.ofReal c⁻¹ ≤ ENNReal.ofReal c * L :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      rw [← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one] at h1
      exact absurd h1 (not_le_of_gt hconv)
    have hL_netop : L ≠ ⊤ := ne_top_of_lt (hL_lt.trans ENNReal.ofReal_lt_top)
    have hL_re : L.toReal < c⁻¹ := by
      rw [← ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hc_pos), ENNReal.ofReal_toReal hL_netop]
      exact hL_lt
    set q : ℝ := (L.toReal + c⁻¹) / 2
    have hq_pos : 0 < q := by
      dsimp only [q]
      linarith [ENNReal.toReal_nonneg (a := L), inv_pos.mpr hc_pos]
    have hq_lt : q < c⁻¹ := by dsimp only [q]; linarith
    have hL_lt_q : L < ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_toReal hL_netop, ENNReal.ofReal_lt_ofReal_iff hq_pos]
      dsimp only [q]; linarith
    have hev : ∀ᶠ m : ℕ in atTop,
        ENNReal.ofReal (‖op m‖ ^ ((m : ℝ)⁻¹) / (m : ℝ)) < ENNReal.ofReal q :=
      eventually_lt_of_limsup_lt hL_lt_q
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    let N := max N₀ 1
    have hcq_lt : c * q < 1 :=
      (mul_lt_mul_of_pos_left hq_lt hc_pos).trans_eq (mul_inv_cancel₀ hc_pos.ne')
    have htail : Summable (fun k : ℕ ↦
        ((2 * χmax) ^ (k + N) / ((k + N).factorial : ℝ)) * ‖op (k + N)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity : 0 ≤ c * q) hcq_lt).comp_injective
          (add_left_injective N))
      have hm1 : 1 ≤ k + N := le_trans (le_max_right N₀ 1) (Nat.le_add_left N k)
      have hmN₀ : N₀ ≤ k + N := le_trans (le_max_left N₀ 1) (Nat.le_add_left N k)
      have hlt_r : ‖op (k + N)‖ ^ (((k + N : ℕ) : ℝ)⁻¹) / ((k + N : ℕ) : ℝ) < q :=
        (ENNReal.ofReal_lt_ofReal_iff hq_pos).mp (hN₀ (k + N) hmN₀)
      have hm_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hroot : ‖op (k + N)‖ ^ (((k + N : ℕ) : ℝ)⁻¹) ≤ q * ((k + N : ℕ) : ℝ) :=
        ((div_lt_iff₀ hm_pos).mp hlt_r).le
      have hpow : ‖op (k + N)‖ ≤ (q * ((k + N : ℕ) : ℝ)) ^ (k + N) := by
        have h1 := Real.rpow_le_rpow (by positivity) hroot (Nat.cast_nonneg (k + N))
        rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hm_pos.ne', Real.rpow_one,
          Real.rpow_natCast] at h1
        exact h1
      calc ((2 * χmax) ^ (k + N) / ((k + N).factorial : ℝ)) * ‖op (k + N)‖
          ≤ ((2 * χmax) ^ (k + N) / ((k + N).factorial : ℝ)) *
              (q * ((k + N : ℕ) : ℝ)) ^ (k + N) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 * χmax * q) ^ (k + N) *
              (((k + N : ℕ) : ℝ) ^ (k + N) / ((k + N).factorial : ℝ)) := by
            simp only [mul_pow]; ring
        _ ≤ (2 * χmax * q) ^ (k + N) * (Real.exp 1) ^ (k + N) :=
            mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp_pow (k + N)) (by positivity)
        _ = (c * q) ^ (k + N) := by rw [← mul_pow]; dsimp only [c]; ring_nf
    exact (summable_nat_add_iff N).mp htail

theorem summable_comparisonMajorant_of_bound (A B : X →ₗ.[ℂ] X) {a φ K K₁ η : ℝ}
    (hA : IsPazySectorial A a φ K) (hAB : HasNestedCommutators A B)
    (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    Summable (fun m : ℕ ↦ (|s| ^ m / (m.factorial : ℝ)) *
      ‖nestedCommutatorSemigroupOp A B hA hAB t ht m‖) := by
  let C : ℝ := K₁ * ‖(semigroupOfPazy A hA).realOperator t‖
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((Real.summable_pow_div_factorial (|s| * η)).mul_left C)
  calc (|s| ^ m / (m.factorial : ℝ)) * ‖nestedCommutatorSemigroupOp A B hA hAB t ht m‖
      ≤ (|s| ^ m / (m.factorial : ℝ)) * (C * η ^ m) :=
          mul_le_mul_of_nonneg_left
            (norm_nestedCommutatorSemigroupOp_le_of_bound A B hA hAB hB ht m) (by positivity)
    _ = C * ((|s| * η) ^ m / (m.factorial : ℝ)) := by rw [mul_pow]; ring

end ConvergenceCondition

/-! ### Section 2: Comparison Jump Operators `\eqref{CS}` and `\eqref{CSbis}` -/

section ComparisonJump

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

lemma mem_semigroupOfPazy_domain_iff (A : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) (x : X) :
    x ∈ (semigroupOfPazy A hA).domain ↔ x ∈ A.domain := by
  rw [← (semigroupOfPazy A hA).generator_domain, generator_semigroupOfPazy,
    LinearPMap.mem_restrictScalars_domain]

lemma jumpPreservesDomain_of_hasNestedCommutators {A B : X →ₗ.[ℂ] X} {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) (hAB : HasNestedCommutators A B) :
    ∀ x ∈ (semigroupOfPazy A hA).domain,
      ∃ hx : x ∈ (B.restrictScalars ℝ).domain,
        (B.restrictScalars ℝ) ⟨x, hx⟩ ∈ (semigroupOfPazy A hA).domain := by
  intro x hx
  rw [mem_semigroupOfPazy_domain_iff] at hx
  refine ⟨?_, ?_⟩
  · rw [LinearPMap.mem_restrictScalars_domain]
    exact nestedCommutator_zero A B ▸ hAB.domain_le 0 hx
  · rw [mem_semigroupOfPazy_domain_iff, LinearPMap.restrictScalars_apply]
    have hm := hAB.maps_domain 0 hx
    rwa [(LinearPMap.dExt_iff.mp (nestedCommutator_zero A B)).2
      (x := ⟨x, hAB.domain_le 0 hx⟩)
      (y := ⟨x, nestedCommutator_zero A B ▸ hAB.domain_le 0 hx⟩) rfl] at hm

/-- Well-posedness predicate for the comparison jump series `∑' m, (s^m / m!) {B, A^m} x` on
`D(A)`: summability and invariance of `D(A)`. -/
def HadamardSeriesWellPosed (A B : X →ₗ.[ℂ] X) (hAB : HasNestedCommutators A B) (s : ℝ) : Prop :=
  (∀ x : A.domain, Summable (fun m : ℕ ↦
    (s ^ m / (m.factorial : ℝ)) • nestedCommutator A B m ⟨(x : X), hAB.domain_le m x.2⟩)) ∧
  (∀ x : A.domain, (∑' m : ℕ, (s ^ m / (m.factorial : ℝ)) •
    nestedCommutator A B m ⟨(x : X), hAB.domain_le m x.2⟩) ∈ A.domain)

omit [CompleteSpace X] in
lemma hadamardSeriesWellPosed_iff (A B : X →ₗ.[ℂ] X) (hAB : HasNestedCommutators A B) (s : ℝ) :
    HadamardSeriesWellPosed A B hAB s ↔
      (∀ x : A.domain, Summable (fun m : ℕ ↦
        (s ^ m / (m.factorial : ℝ)) • nestedCommutator A B m ⟨(x : X), hAB.domain_le m x.2⟩)) ∧
      (∀ x : A.domain, (∑' m : ℕ, (s ^ m / (m.factorial : ℝ)) •
        nestedCommutator A B m ⟨(x : X), hAB.domain_le m x.2⟩) ∈ A.domain) := by rfl

theorem hadamardSeriesWellPosed_of_bound {A B : X →ₗ.[ℂ] X} {hAB : HasNestedCommutators A B}
    {a φ K K₁ η : ℝ} (hA : IsPazySectorial A a φ K)
    (hB : HasNestedCommutatorBound A B hAB a φ K₁ η) (s : ℝ) :
    HadamardSeriesWellPosed A B hAB s := by
  refine ⟨fun x ↦ summable_nestedCommutator_series hA hB s x, fun x ↦ ?_⟩
  let f : ℕ → X := fun m ↦ (s ^ m / (m.factorial : ℝ)) •
    nestedCommutator A B m ⟨(x : X), hAB.domain_le m x.2⟩
  let g : ℕ → X := fun m ↦ (s ^ m / (m.factorial : ℝ)) •
    A ⟨nestedCommutator A B m ⟨(x : X), hAB.domain_le m x.2⟩, hAB.maps_domain m x.2⟩
  have hK₁ := hB.k1_pos
  have hη := hB.eta_pos
  have hf : Summable f := summable_nestedCommutator_series hA hB s x
  have hg : Summable g := by
    let C : ℝ := K₁ * (‖A x‖ + η * ‖(x : X)‖)
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|s| * η)).mul_left C)
      fun m ↦ ?_
    dsimp only [g]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, hAB.comm_apply m x.2]
    have h1 := norm_nestedCommutator_le_of_domain_top hA hB m (A x)
    have h2 := norm_nestedCommutator_le_const_mul hA hB (m + 1) x
    have hsub : ‖nestedCommutator A B m ⟨A x, hAB.a_maps_to_domain m x.2⟩ -
        nestedCommutator A B (m + 1) ⟨(x : X), hAB.domain_le (m + 1) x.2⟩‖ ≤ C * η ^ m :=
      (norm_sub_le _ _).trans <| (add_le_add h1 h2).trans_eq (by
        dsimp only [C]; rw [pow_succ]; ring)
    calc (|s| ^ m / (m.factorial : ℝ)) * ‖nestedCommutator A B m ⟨A x, hAB.a_maps_to_domain m x.2⟩ -
            nestedCommutator A B (m + 1) ⟨(x : X), hAB.domain_le (m + 1) x.2⟩‖
        ≤ (|s| ^ m / (m.factorial : ℝ)) * (C * η ^ m) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = C * ((|s| * η) ^ m / (m.factorial : ℝ)) := by rw [mul_pow]; ring
  have hmem (N : ℕ) : (∑ m ∈ Finset.range N, f m, ∑ m ∈ Finset.range N, g m) ∈
      (A.graph : Set (X × X)) := by
    have hprod : (∑ m ∈ Finset.range N, f m, ∑ m ∈ Finset.range N, g m) =
        ∑ m ∈ Finset.range N, (f m, g m) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
        rfl
    rw [hprod]
    refine (A.graph.restrictScalars ℝ).sum_mem fun m _ ↦ ?_
    change (s ^ m / (m.factorial : ℝ)) • (nestedCommutator A B m ⟨(x : X), hAB.domain_le m x.2⟩,
      A ⟨nestedCommutator A B m ⟨(x : X), hAB.domain_le m x.2⟩, hAB.maps_domain m x.2⟩) ∈
      (A.graph.restrictScalars ℝ)
    exact (A.graph.restrictScalars ℝ).smul_mem _
      ((LinearPMap.mem_graph_iff _).mpr ⟨⟨_, hAB.maps_domain m x.2⟩, rfl, rfl⟩)
  have htend : Tendsto (fun N : ℕ ↦ (∑ m ∈ Finset.range N, f m, ∑ m ∈ Finset.range N, g m))
      atTop (𝓝 (∑' m : ℕ, f m, ∑' m : ℕ, g m)) :=
    hf.hasSum.tendsto_sum_nat.prodMk_nhds hg.hasSum.tendsto_sum_nat
  exact LinearPMap.mem_domain_of_mem_graph (hA.isClosed.mem_of_tendsto htend
    (Eventually.of_forall hmem))

omit [CompleteSpace X] in
private lemma real_smul_comm_of_complex {c : ℝ} {x : X} :
    c • x = (c : ℂ) • x := (RCLike.real_smul_eq_coe_smul c x).symm

/-- The comparison jump operator `z ↦ ∑' m, (s^m / m!) {B, A^m} z` on
`(semigroupOfPazy A hA).domain` (`revision.tex:372`, `\eqref{CS}` and `\eqref{CSbis}`). -/
def hadamardSeriesOp (A B : X →ₗ.[ℂ] X) {a φ K : ℝ} (hA : IsPazySectorial A a φ K)
    (hAB : HasNestedCommutators A B) (s : ℝ) (hs : HadamardSeriesWellPosed A B hAB s) :
    X →ₗ.[ℝ] X where
  domain := (semigroupOfPazy A hA).domain
  toFun :=
    { toFun := fun x ↦ ∑' m : ℕ, (s ^ m / (m.factorial : ℝ)) •
        nestedCommutator A B m ⟨(x : X), hAB.domain_le m
          ((mem_semigroupOfPazy_domain_iff A hA (x : X)).mp x.2)⟩
      map_add' := fun x y ↦ by
        have hx : (x : X) ∈ A.domain := (mem_semigroupOfPazy_domain_iff A hA (x : X)).mp x.2
        have hy : (y : X) ∈ A.domain := (mem_semigroupOfPazy_domain_iff A hA (y : X)).mp y.2
        rw [← (hs.1 ⟨(x : X), hx⟩).tsum_add (hs.1 ⟨(y : X), hy⟩)]
        refine tsum_congr fun m ↦ ?_
        rw [← smul_add, ← (nestedCommutator A B m).map_add]
        rfl
      map_smul' := fun c x ↦ by
        have hx : (x : X) ∈ A.domain := (mem_semigroupOfPazy_domain_iff A hA (x : X)).mp x.2
        rw [RingHom.id_apply, ← (hs.1 ⟨(x : X), hx⟩).tsum_const_smul c]
        refine tsum_congr fun m ↦ ?_
        rw [smul_comm]
        congr 1
        rw [real_smul_comm_of_complex (c := c), ← (nestedCommutator A B m).map_smul]
        exact congrArg (nestedCommutator A B m)
          (Subtype.ext (real_smul_comm_of_complex (c := c))) }

@[simp]
theorem hadamardSeriesOp_domain (A B : X →ₗ.[ℂ] X) {a φ K : ℝ} (hA : IsPazySectorial A a φ K)
    (hAB : HasNestedCommutators A B) (s : ℝ) (hs : HadamardSeriesWellPosed A B hAB s) :
    (hadamardSeriesOp A B hA hAB s hs).domain = (semigroupOfPazy A hA).domain := by rfl

theorem hadamardSeriesOp_apply (A B : X →ₗ.[ℂ] X) {a φ K : ℝ} (hA : IsPazySectorial A a φ K)
    (hAB : HasNestedCommutators A B) (s : ℝ) (hs : HadamardSeriesWellPosed A B hAB s)
    (x : (hadamardSeriesOp A B hA hAB s hs).domain) :
    hadamardSeriesOp A B hA hAB s hs x = ∑' m : ℕ, (s ^ m / (m.factorial : ℝ)) •
      nestedCommutator A B m ⟨(x : X), hAB.domain_le m
        ((mem_semigroupOfPazy_domain_iff A hA (x : X)).mp
          ((hadamardSeriesOp_domain A B hA hAB s hs) ▸ x.2))⟩ := by rfl

/-- Explicit expansion matching `\eqref{CS}` (`revision.tex:372`):
`hadamardSeriesOp ... s x = B x + ∑' m, (s^{m+1} / (m+1)!) • {B, A^{m+1}} x`. -/
theorem hadamardSeriesOp_apply_eq_add_tsum (A B : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) (hAB : HasNestedCommutators A B) (s : ℝ)
    (hs : HadamardSeriesWellPosed A B hAB s) (x : A.domain) :
    hadamardSeriesOp A B hA hAB s hs
        ⟨(x : X), (hadamardSeriesOp_domain A B hA hAB s hs).symm ▸
          (mem_semigroupOfPazy_domain_iff A hA (x : X)).mpr x.2⟩ =
      B ⟨(x : X), nestedCommutator_zero A B ▸ hAB.domain_le 0 x.2⟩ +
        ∑' m : ℕ, (s ^ (m + 1) / ((m + 1).factorial : ℝ)) •
          nestedCommutator A B (m + 1) ⟨(x : X), hAB.domain_le (m + 1) x.2⟩ := by
  rw [hadamardSeriesOp_apply, (hs.1 x).tsum_eq_zero_add]
  congr 1
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  exact (LinearPMap.dExt_iff.mp (nestedCommutator_zero A B)).2 rfl

lemma hadamardSeriesOp_maps_domain (A B : X →ₗ.[ℂ] X) {a φ K : ℝ} (hA : IsPazySectorial A a φ K)
    (hAB : HasNestedCommutators A B) (s : ℝ) (hs : HadamardSeriesWellPosed A B hAB s)
    {x : X} (hx : x ∈ (semigroupOfPazy A hA).domain) :
    ∃ h : x ∈ (hadamardSeriesOp A B hA hAB s hs).domain,
      hadamardSeriesOp A B hA hAB s hs ⟨x, h⟩ ∈ (semigroupOfPazy A hA).domain := by
  refine ⟨(hadamardSeriesOp_domain A B hA hAB s hs).symm ▸ hx, ?_⟩
  rw [mem_semigroupOfPazy_domain_iff] at hx ⊢
  exact hs.2 ⟨x, hx⟩

/-- Constant dwell-time comparison schedule `k ↦ k * θ`. -/
def periodicSchedule (θ : ℝ) (k : ℕ) : ℝ := (k : ℝ) * θ

lemma periodicSchedule_def (θ : ℝ) (k : ℕ) : periodicSchedule θ k = (k : ℝ) * θ := by rfl

@[simp] lemma periodicSchedule_zero (θ : ℝ) : periodicSchedule θ 0 = 0 := by simp [periodicSchedule]

lemma periodicSchedule_step (θ : ℝ) (k : ℕ) :
    periodicSchedule θ (k + 1) - periodicSchedule θ k = θ := by
  simp [periodicSchedule]; ring

lemma strictMono_periodicSchedule {θ : ℝ} (hθ : 0 < θ) : StrictMono (periodicSchedule θ) :=
  fun _ _ h ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hθ

lemma tendsto_periodicSchedule {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (periodicSchedule θ) atTop atTop :=
  (tendsto_natCast_atTop_atTop).atTop_mul_const hθ

/-- Jump operator sequence `J_CS j` for comparison system `\eqref{CS}` (`revision.tex:372`):
at `t = (j + 1) * θ`, uses parameter `χmax + χ_{j+2}`. -/
def comparisonJumpSeq (A B : X →ₗ.[ℂ] X) {a φ K : ℝ} (hA : IsPazySectorial A a φ K)
    (hAB : HasNestedCommutators A B)
    (hwp : ∀ s : ℝ, HadamardSeriesWellPosed A B hAB s) (τ : ℕ → ℝ) (θ χmax : ℝ) (j : ℕ) :
    X →ₗ.[ℝ] X :=
  hadamardSeriesOp A B hA hAB (χmax + chiSeq τ θ (j + 2)) (hwp _)

lemma comparisonJumpSeq_def (A B : X →ₗ.[ℂ] X) {a φ K : ℝ} (hA : IsPazySectorial A a φ K)
    (hAB : HasNestedCommutators A B)
    (hwp : ∀ s : ℝ, HadamardSeriesWellPosed A B hAB s) (τ : ℕ → ℝ) (θ χmax : ℝ) (j : ℕ) :
    comparisonJumpSeq A B hA hAB hwp τ θ χmax j =
      hadamardSeriesOp A B hA hAB (χmax + chiSeq τ θ (j + 2)) (hwp _) := by rfl

/-- Jump operator sequence `J_CSbis j` for comparison system `\eqref{CSbis}` (`revision.tex:475`):
uses parameter `χ_{j+2}`. -/
def comparisonPlusJumpSeq (A B : X →ₗ.[ℂ] X) {a φ K : ℝ} (hA : IsPazySectorial A a φ K)
    (hAB : HasNestedCommutators A B)
    (hwp : ∀ s : ℝ, HadamardSeriesWellPosed A B hAB s) (τ : ℕ → ℝ) (θ : ℝ) (j : ℕ) :
    X →ₗ.[ℝ] X :=
  hadamardSeriesOp A B hA hAB (chiSeq τ θ (j + 2)) (hwp _)

lemma comparisonPlusJumpSeq_def (A B : X →ₗ.[ℂ] X) {a φ K : ℝ} (hA : IsPazySectorial A a φ K)
    (hAB : HasNestedCommutators A B)
    (hwp : ∀ s : ℝ, HadamardSeriesWellPosed A B hAB s) (τ : ℕ → ℝ) (θ : ℝ) (j : ℕ) :
    comparisonPlusJumpSeq A B hA hAB hwp τ θ j =
      hadamardSeriesOp A B hA hAB (chiSeq τ θ (j + 2)) (hwp _) := by rfl

lemma jumpPreservesDomain_comparisonJumpSeq (A B : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) (hAB : HasNestedCommutators A B)
    (hwp : ∀ s : ℝ, HadamardSeriesWellPosed A B hAB s) (τ : ℕ → ℝ) (θ χmax : ℝ) :
    JumpPreservesDomain (semigroupOfPazy A hA)
      (comparisonJumpSeq A B hA hAB hwp τ θ χmax) := by
  rw [jumpPreservesDomain_iff]
  intro _ _ hx
  exact hadamardSeriesOp_maps_domain A B hA hAB _ (hwp _) hx

lemma jumpPreservesDomain_comparisonPlusJumpSeq (A B : X →ₗ.[ℂ] X) {a φ K : ℝ}
    (hA : IsPazySectorial A a φ K) (hAB : HasNestedCommutators A B)
    (hwp : ∀ s : ℝ, HadamardSeriesWellPosed A B hAB s) (τ : ℕ → ℝ) (θ : ℝ) :
    JumpPreservesDomain (semigroupOfPazy A hA)
      (comparisonPlusJumpSeq A B hA hAB hwp τ θ) := by
  rw [jumpPreservesDomain_iff]
  intro _ _ hx
  exact hadamardSeriesOp_maps_domain A B hA hAB _ (hwp _) hx

end ComparisonJump

end Papers.arxiv_2308_05615
end
