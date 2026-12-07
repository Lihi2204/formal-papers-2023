module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06515.Complexity
public import PaperLib.NumericalAnalysis.Approximation.Kernel
import Papers.arxiv_2303_06515.NonvacuityWitnesses
import PaperLib.Analysis.PositiveDefinite.Aronszajn
import TauCeti.Analysis.PositiveDefinite.Kernel.Universal

/-!
# Refutation of the Section 6 Dictionary-Size Covering Bound

Provides compiling, zero-`sorry`, standard-Lean-axioms disproofs of the Section 6
(`kernels.tex:438–440`, `arXiv:2303.06515v1`) claim that the SMOK/KOMP dictionary size $M_n$ is
uniformly bounded across iterations by the covering number of the kernel feature range at radius
$r_0 = \frac{P_2 \eta}{C}$, together with a non-degenerate standing-hypothesis non-vacuity witness
on a two-stage compact Gaussian RKHS.

## Main declarations

* `Papers.arxiv_2303_06515.erratum_pairwise_separated_exceeds_coveringNumber`: witnesses on a
  compact 3-point universal RKHS that even a pairwise $r_0$-separated dictionary can exceed
  `Metric.coveringNumber r₀ (kernelFeatureRange H)` ($2 > 1$).
* `Papers.arxiv_2303_06515.refuted_section6_covering_bound`: refutes `kernels.tex:438` for
  arbitrary parameters $P_2 > 0$, $\eta > 0$, $C > 0$ under **all** standing and local hypotheses
  (`CompactSpace`, `Assumption1`, `Assumption2`, `Assumption3`, $0 < \lambda$, $\eta \lambda \le 1$,
  $\varepsilon = P_2 \eta^2$). On a compact 4-point universal RKHS whose feature range has covering
  and packing numbers at most $2$ at both $r_0 = \frac{P_2 \eta}{C}$ and $\frac{r_0}{2}$, a
  7-step SMOK trajectory breaks pairwise separation at step 5 and reaches dictionary size $3 > 2$ at
  step 7, exceeding `coveringNumber r₀`, `packingNumber r₀`, `externalCoveringNumber (r₀ / 2)`, and
  `coveringNumber (r₀ / 2)`.
* `Papers.arxiv_2303_06515.section6_standing_hypotheses_nonvacuity`: verifies that all standing
  and local hypotheses of Section 6 hold jointly on a genuine two-stage compact Gaussian RKHS over
  $[0, 1]$ with finite nonzero covering number.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open scoped BigOperators Topology NNReal ENNReal Matrix

namespace Papers.arxiv_2303_06515

/-! ### Private Helpers for 1-Stage Finite Inner-Product Universal RKHSs -/

section FiniteFeatureHelpers

private abbrev oneW : Fin 1 → Type := fun _ ↦ Unit
private abbrev oneR : Fin 1 → ℕ := fun _ ↦ 1

private def oneData {X : Type*} (x : X) : FullData X oneW := (x, fun _ ↦ ())

private def oneVec (a : ℝ) : DecisionVec 1 oneR :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ a

private lemma oneVec_apply (a : ℝ) (t : Fin 1) (i : Fin 1) : oneVec a t i = a := rfl

private lemma decisionVec_oneR_norm_eq_abs (v : DecisionVec 1 oneR) : ‖v‖ = |v 0 0| := by
  have hsq : ‖v‖ ^ 2 = (v 0 0) ^ 2 := by rw [decisionVec_norm_sq]; simp
  nlinarith [norm_nonneg v, abs_nonneg (v 0 0), sq_abs (v 0 0)]

private lemma hasGradientAt_neg_mul_coord00 (C : ℝ) (v₀ : DecisionVec 1 oneR) :
    HasGradientAt (fun v : DecisionVec 1 oneR ↦ -C * v 0 0) (oneVec (-C)) v₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (fun v : DecisionVec 1 oneR ↦ -C * v 0 0) =
      fun v ↦ (toDual ℝ (DecisionVec 1 oneR) (oneVec (-C))) v := by
    funext v
    rw [toDual_apply_apply, PiLp.inner_apply]
    simp [PiLp.inner_apply, oneVec_apply, mul_comm]
  rw [heq]
  exact ContinuousLinearMap.hasFDerivAt _

private lemma fullGradAtom_oneVec {X : Type*}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X oneW t) ℝ]
    (a : ℝ) (z : FullData X oneW) :
    fullGradAtom H (oneVec a) z =
      a • productAtom H oneR 0 0 (prefixDataProj 0 z) := by
  rw [fullGradAtom_def, Fin.sum_univ_one, stageGradAtom_def, Fin.sum_univ_one, oneVec_apply]

private lemma assumption2_neg_mul {X : Type*} {C : ℝ} (hC : 0 ≤ C) :
    Assumption2 (fun (v : DecisionVec 1 oneR) (_ : FullData X oneW) ↦ -C * v 0 0) C := by
  rw [assumption2_iff]
  refine ⟨hC, fun _ v₁ v₂ ↦ ?_⟩
  rw [decisionVec_oneR_norm_eq_abs]
  have h : -C * v₁ 0 0 - -C * v₂ 0 0 = -C * ((v₁ - v₂) 0 0) := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
  rw [h, abs_mul, abs_neg, abs_of_nonneg hC]

private lemma assumption3_neg_mul {X : Type*} (C : ℝ) :
    Assumption3 (fun (v : DecisionVec 1 oneR) (_ : FullData X oneW) ↦ -C * v 0 0) := by
  rw [assumption3_iff]
  intro _
  refine ⟨⟨convex_univ, fun v₁ _ v₂ _ a b _ _ _ ↦ ?_⟩, fun v ↦
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_neg_mul_coord00 C v)).differentiableAt⟩
  simp only [smul_eq_mul, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply]
  linarith

private lemma prefixData0_injective {X : Type*} (t : Fin 1) :
    Function.Injective (Prod.fst : PrefixData X oneW t → X) := by
  intro p q hp
  exact Prod.ext hp (funext fun j ↦ (Fin.eq_zero t ▸ j).elim0)

private lemma prefixData0_surjective {X : Type*} (t : Fin 1) :
    Function.Surjective (Prod.fst : PrefixData X oneW t → X) := by
  intro x
  refine ⟨(x, fun j ↦ ()), rfl⟩

private lemma posDef_inner_prefix {X : Type*} [Fintype X]
    {d : ℕ} (vec : X → EuclideanSpace ℝ (Fin d))
    (hlin : ∀ c : X → ℝ, (∑ i : X, c i • vec i) = 0 → c = 0)
    (t : Fin 1) :
    Matrix.PosDef (fun p q : PrefixData X oneW t ↦ ⟪vec p.1, vec q.1⟫_ℝ) := by
  let _ : Fintype (PrefixData X oneW t) :=
    Fintype.ofEquiv X (Equiv.ofBijective Prod.fst
      ⟨prefixData0_injective t, prefixData0_surjective t⟩).symm
  change Matrix.PosDef (Matrix.of fun p q : PrefixData X oneW t ↦ ⟪vec p.1, vec q.1⟫_ℝ)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext p q
    simp [Matrix.conjTranspose_apply, real_inner_comm]
  · have hquad : star x ⬝ᵥ
        (Matrix.of fun p q : PrefixData X oneW t ↦ ⟪vec p.1, vec q.1⟫_ℝ).mulVec x =
        ‖∑ p : PrefixData X oneW t, x p • vec p.1‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum,
        inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hquad]
    refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun hzero ↦ hx ?_)
    let e : PrefixData X oneW t ≃ X :=
      Equiv.ofBijective Prod.fst ⟨prefixData0_injective t, prefixData0_surjective t⟩
    have hsum : (∑ i : X, x (e.symm i) • vec i) = 0 := by
      have heq : (∑ i : X, x (e.symm i) • vec i) =
          ∑ p : PrefixData X oneW t, x p • vec p.1 :=
        Fintype.sum_equiv e.symm _ _ fun i ↦ by
          have : (e.symm i).1 = i := e.apply_symm_apply i
          rw [this]
      rw [heq, hzero]
    have hc0 := hlin (fun i ↦ x (e.symm i)) hsum
    ext p
    have hp := congrFun hc0 (e p)
    simpa [e] using hp

private lemma dist_kernelFeatureMap_eq_dist_vec {X : Type*}
    {d : ℕ} (vec : X → EuclideanSpace ℝ (Fin d))
    (hk : ∀ t : Fin 1,
      Matrix.PosSemidef (fun p q : PrefixData X oneW t ↦ ⟪vec p.1, vec q.1⟫_ℝ))
    (i j : X) :
    let H : Fin 1 → Type _ := fun t ↦ (hk t).KolmogorovSpace
    let _ : ∀ t : Fin 1, RKHS ℝ (H t) (PrefixData X oneW t) ℝ := fun t ↦ (hk t).rkhs
    dist (kernelFeatureMap H (oneData i)) (kernelFeatureMap H (oneData j)) =
      ‖vec i - vec j‖ := by
  intro H _
  have hsq : dist (kernelFeatureMap H (oneData i)) (kernelFeatureMap H (oneData j)) ^ 2 =
      ‖vec i - vec j‖ ^ 2 := by
    rw [dist_kernelFeatureMap_sq, Fin.sum_univ_one, norm_scalarKer_sub_sq]
    simp only [stageKernel_def, prefixDataProj_def, oneData]
    dsimp only [H]
    rw [Matrix.PosSemidef.rkhs_kernel_one (hk 0), Matrix.PosSemidef.rkhs_kernel_one (hk 0),
      Matrix.PosSemidef.rkhs_kernel_one (hk 0), norm_sub_sq_real, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  have hd_nn :
      0 ≤ dist (kernelFeatureMap H (oneData i)) (kernelFeatureMap H (oneData j)) := dist_nonneg
  nlinarith [hd_nn, norm_nonneg (vec i - vec j)]

private lemma productAtom_mem_dictListSpan {X : Type*}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X oneW t) ℝ]
    {D : List (FullData X oneW)} {d : FullData X oneW} (hd : d ∈ D) :
    productAtom H oneR 0 0 (prefixDataProj 0 d) ∈ dictListSpan (r := oneR) H D := by
  obtain ⟨m, rfl⟩ := List.mem_iff_get.mp hd
  rw [dictListSpan_def, multistageSampleSubspace_def]
  exact Submodule.subset_span ⟨⟨0, 0, m⟩, rfl⟩

private lemma dictListSpan_dup {X : Type*}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X oneW t) ℝ]
    (z : FullData X oneW) :
    dictListSpan (r := oneR) H [z, z] = dictListSpan (r := oneR) H [z] := by
  refine le_antisymm ?_ ?_
  · rw [dictListSpan_def, multistageSampleSubspace_def, Submodule.span_le]
    rintro _ ⟨⟨t, i, m⟩, rfl⟩
    rw [Fin.eq_zero t, Fin.eq_zero i]
    have hm : ([z, z] : List _).get m = z := by fin_cases m <;> rfl
    dsimp only
    rw [SetLike.mem_coe, hm]
    exact productAtom_mem_dictListSpan H (List.mem_singleton.mpr rfl)
  · rw [dictListSpan_def, multistageSampleSubspace_def, Submodule.span_le]
    rintro _ ⟨⟨t, i, m⟩, rfl⟩
    rw [Fin.eq_zero t, Fin.eq_zero i, Fin.eq_zero m]
    exact SetLike.mem_coe.mpr (productAtom_mem_dictListSpan H (by simp))

private lemma smokStep_eq {X : Type*} {T : ℕ} {W : Fin T → Type*}
    (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}
    (L : DecisionVec T r → FullData X W → ℝ) (lam η ε : ℝ)
    (it : SMOKIterate X W H r) (z : FullData X W) :
    smokStep H L lam η ε it z =
      ⟨kompDict H (fsgdStep H L lam η it.u z) ε (it.dict ++ [z]),
       komp H (fsgdStep H L lam η it.u z) ε (it.dict ++ [z])⟩ :=
  SMOKIterate.ext (smokStep_dict_eq_kompDict H L lam η ε it z)
    (smokStep_u_eq_komp H L lam η ε it z)

private lemma dictProj_eq_of_mem_of_orth {X : Type*}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X oneW t) ℝ]
    (D : List (FullData X oneW)) {u w : ProductRKHS H oneR}
    (hw : w ∈ dictListSpan (r := oneR) H D)
    (horth : ∀ d ∈ D, ⟪u - w, productAtom H oneR 0 0 (prefixDataProj 0 d)⟫_ℝ = 0) :
    dictProj H D u = w := by
  have horth_sub : u - w ∈ (dictListSpan (r := oneR) H D)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [dictListSpan_def, mem_multistageSampleSubspace_iff] at hv
    rcases hv with ⟨A, rfl⟩
    have hv_eq : multistageKernelExpansion H (fun m : Fin D.length ↦ D.get m) A =
        ∑ m : Fin D.length, (A 0 0 m) • productAtom H oneR 0 0 (prefixDataProj 0 (D.get m)) := by
      refine PiLp.ext fun t ↦ PiLp.ext fun i ↦ ?_
      rw [Fin.eq_zero t, Fin.eq_zero i, multistageKernelExpansion_def]
      change singleKernelExpansion (H := H 0) (fun m : Fin D.length ↦ prefixDataProj 0 (D.get m))
        (fun m ↦ A 0 0 m) = _
      rw [singleKernelExpansion_def]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        productAtom_def, coordEmbed_apply_same]
    rw [hv_eq, real_inner_comm, inner_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [inner_smul_right, horth (D.get m) (List.get_mem D m), mul_zero]
  have hsplit : u = w + (u - w) := (add_sub_cancel w u).symm
  conv_lhs => rw [hsplit]
  rw [dictProj_def, map_add, Submodule.starProjection_eq_self_iff.mpr hw,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr horth_sub, add_zero]

private lemma argminFin_eq_of_strict_min {k : ℕ} {γ : Fin (k + 1) → ℝ} {j₀ : Fin (k + 1)}
    (h : ∀ j : Fin (k + 1), j ≠ j₀ → γ j₀ < γ j) :
    argminFin γ = j₀ := by
  by_contra hne
  exact not_lt.mpr (argminFin_le γ j₀) (h (argminFin γ) hne)

private lemma kompDict_eq_self_of_forall_gt {X : Type*}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X oneW t) ℝ]
    {u_tilde : ProductRKHS H oneR} {ε : ℝ} {d : FullData X oneW} {ds : List (FullData X oneW)}
    (hgt : ∀ j : Fin (ds.length + 1),
      ε < ‖u_tilde - dictProj H ((d :: ds).eraseIdx j.1) u_tilde‖) :
    kompDict H u_tilde ε (d :: ds) = d :: ds := by
  rw [kompDict_cons]
  dsimp only
  rw [ite_eq_right (not_le.mpr (hgt _))]

private lemma assumption1_of_posDef_bound {X : Type*} [Fintype X]
    [TopologicalSpace X] [DiscreteTopology X]
    {d : ℕ} (vec : X → EuclideanSpace ℝ (Fin d))
    (hlin : ∀ c : X → ℝ, (∑ i : X, c i • vec i) = 0 → c = 0)
    {κ : ℝ} (hκ : 0 ≤ κ) (hnorm : ∀ i : X, ‖vec i‖ ^ 2 ≤ κ ^ 2) :
    let hk : ∀ t : Fin 1,
      Matrix.PosSemidef (fun p q : PrefixData X oneW t ↦ ⟪vec p.1, vec q.1⟫_ℝ) :=
      fun t ↦ (posDef_inner_prefix vec hlin t).posSemidef
    let H : Fin 1 → Type _ := fun t ↦ (hk t).KolmogorovSpace
    let _ : ∀ t : Fin 1, RKHS ℝ (H t) (PrefixData X oneW t) ℝ := fun t ↦ (hk t).rkhs
    Assumption1 (X := X) (W := oneW) H κ := by
  intro hk H _
  rw [assumption1_iff]
  refine ⟨hκ, fun t ↦ continuous_of_discreteTopology, fun t ↦ ?_, fun t z ↦ ?_⟩
  · have hkeq : stageKernel H t = fun p q : PrefixData X oneW t ↦ ⟪vec p.1, vec q.1⟫_ℝ :=
      funext fun p ↦ funext fun q ↦ by
        rw [stageKernel_def]
        exact Matrix.PosSemidef.rkhs_kernel_one (hk t) p q
    rw [hkeq]
    let _ : Finite (PrefixData X oneW t) :=
      Finite.of_equiv X (Equiv.ofBijective Prod.fst
        ⟨prefixData0_injective t, prefixData0_surjective t⟩).symm
    exact (posDef_inner_prefix vec hlin t).isUniversalKernel
  · rw [stageKernel_def, prefixDataProj_def]
    dsimp only [H]
    rw [Matrix.PosSemidef.rkhs_kernel_one, real_inner_self_eq_norm_sq]
    exact hnorm z.1

end FiniteFeatureHelpers

/-! ### Part 1: Pairwise Separation vs. Covering Number at the Same Radius -/

section PairwiseVsCovering

private def vec3 : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![-3 / 4, 0, 1 / 2],
    WithLp.toLp 2 ![0, 1 / 2, 1 / 2],
    WithLp.toLp 2 ![3 / 4, 0, 1 / 2]]

private lemma vec3_linIndep : ∀ c : Fin 3 → ℝ, (∑ i : Fin 3, c i • vec3 i) = 0 → c = 0 := by
  intro c hc
  have h0 : (∑ i : Fin 3, c i • vec3 i) 0 = 0 := by rw [hc]; rfl
  have h1 : (∑ i : Fin 3, c i • vec3 i) 1 = 0 := by rw [hc]; rfl
  have h2 : (∑ i : Fin 3, c i • vec3 i) 2 = 0 := by rw [hc]; rfl
  simp only [Fin.sum_univ_three, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, vec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  ext i; fin_cases i <;> dsimp <;> linarith

/-- **Section 6 Erratum (`kernels.tex:438`, `arXiv:2303.06515v1`)**:
even when a dictionary `D` is pairwise $r_0$-separated in feature space, its length need not be
bounded by `Metric.coveringNumber r₀ (kernelFeatureRange H)` at the same radius $r_0$ (one needs
`Metric.packingNumber r₀` or `Metric.coveringNumber (r₀ / 2)`). On a 3-point compact universal RKHS
satisfying `Assumption1 H 1`, `{φ(z₁)}` is a 1-cover of `kernelFeatureRange H`, while `D = [z₀, z₂]`
is pairwise `1`-separated (`dist = 3 / 2 > 1`) with length `2 > 1`. -/
theorem erratum_pairwise_separated_exceeds_coveringNumber :
    let v : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![-3 / 4, 0, 1 / 2],
        WithLp.toLp 2 ![0, 1 / 2, 1 / 2],
        WithLp.toLp 2 ![3 / 4, 0, 1 / 2]]
    let K : (t : Fin 1) → PrefixData (Fin 3) (fun _ : Fin 1 ↦ Unit) t →
        PrefixData (Fin 3) (fun _ : Fin 1 ↦ Unit) t → ℝ :=
      fun _ p q ↦ ⟪v p.1, v q.1⟫_ℝ
    ∃ hk : ∀ t : Fin 1, Matrix.PosSemidef (K t),
      let H : Fin 1 → Type := fun t ↦ (hk t).KolmogorovSpace
      let _ : ∀ t : Fin 1, RKHS ℝ (H t) (PrefixData (Fin 3) (fun _ : Fin 1 ↦ Unit) t) ℝ :=
        fun t ↦ (hk t).rkhs
      let D : List (FullData (Fin 3) (fun _ : Fin 1 ↦ Unit)) :=
        [(0, fun _ ↦ ()), (2, fun _ ↦ ())]
      Assumption1 (X := Fin 3) (W := fun _ : Fin 1 ↦ Unit) H 1 ∧
      D.Pairwise (fun z₁ z₂ ↦
        (1 : ℝ) < dist (kernelFeatureMap H z₁) (kernelFeatureMap H z₂)) ∧
      Metric.coveringNumber 1 (kernelFeatureRange (X := Fin 3) (W := fun _ : Fin 1 ↦ Unit) H) ≤ 1 ∧
      Metric.coveringNumber 1 (kernelFeatureRange (X := Fin 3) (W := fun _ : Fin 1 ↦ Unit) H) <
        (D.length : ℕ∞) := by
  let hk : ∀ t : Fin 1,
      Matrix.PosSemidef (fun p q : PrefixData (Fin 3) oneW t ↦ ⟪vec3 p.1, vec3 q.1⟫_ℝ) :=
    fun t ↦ (posDef_inner_prefix vec3 vec3_linIndep t).posSemidef
  let H : Fin 1 → Type := fun t ↦ (hk t).KolmogorovSpace
  let _ : ∀ t : Fin 1, RKHS ℝ (H t) (PrefixData (Fin 3) oneW t) ℝ := fun t ↦ (hk t).rkhs
  have hA1 : Assumption1 (X := Fin 3) (W := oneW) H 1 := by
    refine assumption1_of_posDef_bound vec3 vec3_linIndep zero_le_one fun i ↦ ?_
    fin_cases i <;>
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, vec3, Real.norm_eq_abs, sq_abs] <;>
      norm_num
  have hd02 : dist (kernelFeatureMap H (oneData (0 : Fin 3)))
      (kernelFeatureMap H (oneData (2 : Fin 3))) = 3 / 2 := by
    rw [dist_kernelFeatureMap_eq_dist_vec vec3 hk 0 2]
    have hsq : ‖vec3 0 - vec3 2‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, vec3, Real.norm_eq_abs, sq_abs]
      norm_num
    nlinarith [norm_nonneg (vec3 0 - vec3 2)]
  have hpair : ([oneData (0 : Fin 3), oneData (2 : Fin 3)]).Pairwise
      (fun z₁ z₂ ↦ (1 : ℝ) < dist (kernelFeatureMap H z₁) (kernelFeatureMap H z₂)) := by
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
    rw [hd02]; norm_num
  have hcov : Metric.coveringNumber 1 (kernelFeatureRange (X := Fin 3) (W := oneW) H) ≤ 1 := by
    let Cset : Set (PiLp 2 H) := {kernelFeatureMap H (oneData (1 : Fin 3))}
    have hsub : Cset ⊆ kernelFeatureRange (X := Fin 3) (W := oneW) H := by
      rintro _ rfl; rw [kernelFeatureRange_def]; exact ⟨oneData 1, rfl⟩
    have hisCov : Metric.IsCover (1 : ℝ≥0)
        (kernelFeatureRange (X := Fin 3) (W := oneW) H) Cset := by
      intro x hx
      rw [kernelFeatureRange_def] at hx
      rcases hx with ⟨z, rfl⟩
      refine ⟨kernelFeatureMap H (oneData 1), rfl, ?_⟩
      change edist (kernelFeatureMap H z) (kernelFeatureMap H (oneData 1)) ≤ ((1 : ℝ≥0) : ℝ≥0∞)
      rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
      rcases z with ⟨i, w⟩
      have hz : (i, w) = oneData i := Prod.ext rfl (funext fun _ ↦ rfl)
      rw [hz, dist_kernelFeatureMap_eq_dist_vec vec3 hk i 1]
      have hsq : ‖vec3 i - vec3 1‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
        fin_cases i <;>
          simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, vec3, Real.norm_eq_abs, sq_abs] <;>
          norm_num
      rw [NNReal.coe_one]
      nlinarith [norm_nonneg (vec3 i - vec3 1)]
    calc Metric.coveringNumber 1 (kernelFeatureRange (X := Fin 3) (W := oneW) H)
        ≤ Cset.encard := hisCov.coveringNumber_le_encard hsub
      _ = 1 := Set.encard_singleton _
  have hlt : Metric.coveringNumber 1 (kernelFeatureRange (X := Fin 3) (W := oneW) H) <
      (([oneData (0 : Fin 3), oneData (2 : Fin 3)]).length : ℕ∞) :=
    hcov.trans_lt (by norm_num : (1 : ℕ∞) < (2 : ℕ∞))
  exact ⟨hk, hA1, hpair, hcov, hlt⟩

end PairwiseVsCovering

/-! ### Part 2: Refutation of Section 6 Dictionary-Size Covering Bound (`kernels.tex:438`) -/

section Section6Refutation

private def vec4Unit : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
  ![WithLp.toLp 2 ![3, 0, 0, 0],
    WithLp.toLp 2 ![3, 9 / 20, 0, 1 / 5],
    WithLp.toLp 2 ![3, 9 / 10, 0, 0],
    WithLp.toLp 2 ![0, 0, 21 / 20, 0]]

private def vec4 (s : ℝ) (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := s • vec4Unit i

private lemma vec4_linIndep {s : ℝ} (hs : s ≠ 0) :
    ∀ c : Fin 4 → ℝ, (∑ i : Fin 4, c i • vec4 s i) = 0 → c = 0 := by
  intro c hc
  have h0 : (∑ i : Fin 4, c i • vec4 s i) 0 = 0 := by rw [hc]; rfl
  have h1 : (∑ i : Fin 4, c i • vec4 s i) 1 = 0 := by rw [hc]; rfl
  have h2 : (∑ i : Fin 4, c i • vec4 s i) 2 = 0 := by rw [hc]; rfl
  have h3 : (∑ i : Fin 4, c i • vec4 s i) 3 = 0 := by rw [hc]; rfl
  simp only [Fin.isValue, vec4, vec4Unit, one_div, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_zero,
    add_zero, zero_add, mul_eq_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_self, or_false,
    inv_eq_zero] at h0 h1 h2 h3
  have hc3 : c 1 = 0 := h3.resolve_right hs
  have hc2 : c 3 = 0 := h2.resolve_right hs
  have hc1 : c 2 = 0 := by
    have : s * (9 / 10) * c 2 = 0 := by rw [hc3] at h1; linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hs (by norm_num))
  have hc0 : c 0 = 0 := by
    have : s * 3 * c 0 = 0 := by rw [hc3, hc1] at h0; linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hs (by norm_num))
  ext i; fin_cases i <;> [exact hc0; exact hc3; exact hc1; exact hc2]

private lemma inner_vec4Unit_00 : ⟪vec4Unit 0, vec4Unit 0⟫_ℝ = 9 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, vec4Unit,
    Real.norm_eq_abs, sq_abs]; norm_num

private lemma inner_vec4Unit_02 : ⟪vec4Unit 0, vec4Unit 2⟫_ℝ = 9 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, vec4Unit]; norm_num

private lemma inner_vec4Unit_20 : ⟪vec4Unit 2, vec4Unit 0⟫_ℝ = 9 := by
  rw [real_inner_comm]; exact inner_vec4Unit_02

private lemma inner_vec4Unit_22 : ⟪vec4Unit 2, vec4Unit 2⟫_ℝ = 981 / 100 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, vec4Unit,
    Real.norm_eq_abs, sq_abs]; norm_num

private lemma inner_vec4Unit_33 : ⟪vec4Unit 3, vec4Unit 3⟫_ℝ = 441 / 400 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, vec4Unit,
    Real.norm_eq_abs, sq_abs]; norm_num

private lemma inner_vec4Unit_03 : ⟪vec4Unit 0, vec4Unit 3⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, vec4Unit]

private lemma inner_vec4Unit_30 : ⟪vec4Unit 3, vec4Unit 0⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact inner_vec4Unit_03

private lemma inner_vec4Unit_23 : ⟪vec4Unit 2, vec4Unit 3⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, vec4Unit]

private lemma inner_vec4Unit_32 : ⟪vec4Unit 3, vec4Unit 2⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact inner_vec4Unit_23

private def fin4Atom
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (α : ℝ) (i : Fin 4) : ProductRKHS H oneR :=
  α • productAtom H oneR 0 0 (prefixDataProj 0 (oneData i))

private lemma fin4Atom_def
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (α : ℝ) (i : Fin 4) :
    fin4Atom H α i = α • productAtom H oneR 0 0 (prefixDataProj 0 (oneData i)) := rfl

private lemma norm_sq_comb_fin4 {s : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (α a b c : ℝ) :
    ‖a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3‖ ^ 2 =
      (α * s) ^ 2 * (9 * (a + b) ^ 2 + (81 / 100) * b ^ 2 + (441 / 400) * c ^ 2) := by
  have hinner : ∀ i j : Fin 4,
      ⟪fin4Atom H α i, fin4Atom H α j⟫_ℝ = (α * s) ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ := by
    intro i j
    simp only [fin4Atom_def, inner_smul_left, inner_smul_right, conj_trivial,
      inner_productAtom_same, hK]
    ring
  have h00 := hinner 0 0; rw [inner_vec4Unit_00] at h00
  have h02 := hinner 0 2; rw [inner_vec4Unit_02] at h02
  have h20 := hinner 2 0; rw [inner_vec4Unit_20] at h20
  have h22 := hinner 2 2; rw [inner_vec4Unit_22] at h22
  have h33 := hinner 3 3; rw [inner_vec4Unit_33] at h33
  have h03 := hinner 0 3; rw [inner_vec4Unit_03] at h03
  have h30 := hinner 3 0; rw [inner_vec4Unit_30] at h30
  have h23 := hinner 2 3; rw [inner_vec4Unit_23] at h23
  have h32 := hinner 3 2; rw [inner_vec4Unit_32] at h32
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    h00, h02, h20, h22, h33, h03, h30, h23, h32]
  ring

private lemma inner_comb_atom_fin4 {s : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (α a b c : ℝ) (j : Fin 4) :
    ⟪a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3,
      productAtom H oneR 0 0 (prefixDataProj 0 (oneData j))⟫_ℝ =
      α * s ^ 2 * (a * ⟪vec4Unit 0, vec4Unit j⟫_ℝ + b * ⟪vec4Unit 2, vec4Unit j⟫_ℝ +
        c * ⟪vec4Unit 3, vec4Unit j⟫_ℝ) := by
  have hinner : ∀ i : Fin 4,
      ⟪fin4Atom H α i, productAtom H oneR 0 0 (prefixDataProj 0 (oneData j))⟫_ℝ =
        α * s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ := fun i ↦ by
    simp only [fin4Atom_def, inner_smul_left, conj_trivial, inner_productAtom_same, hK]
    ring
  simp only [inner_add_left, inner_smul_left, conj_trivial, hinner]
  ring

private lemma fin4_proj_sq {s : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (α a b c w0 w2 w3 resSq : ℝ) (D : List (Fin 4))
    (hw0 : w0 = 0 ∨ (0 : Fin 4) ∈ D) (hw2 : w2 = 0 ∨ (2 : Fin 4) ∈ D)
    (hw3 : w3 = 0 ∨ (3 : Fin 4) ∈ D)
    (horth : ∀ j ∈ D,
      (a - w0) * ⟪vec4Unit 0, vec4Unit j⟫_ℝ +
      (b - w2) * ⟪vec4Unit 2, vec4Unit j⟫_ℝ +
      (c - w3) * ⟪vec4Unit 3, vec4Unit j⟫_ℝ = 0)
    (hres : 9 * ((a - w0) + (b - w2)) ^ 2 +
      (81 / 100) * (b - w2) ^ 2 + (441 / 400) * (c - w3) ^ 2 = resSq) :
    let u := a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3
    let w := w0 • fin4Atom H α 0 + w2 • fin4Atom H α 2 + w3 • fin4Atom H α 3
    dictProj H (D.map oneData) u = w ∧
    ‖u - dictProj H (D.map oneData) u‖ ^ 2 = (α * s) ^ 2 * resSq := by
  intro u w
  have hterm_mem : ∀ {k : Fin 4} {wk : ℝ}, (wk = 0 ∨ k ∈ D) →
      wk • fin4Atom H α k ∈ dictListSpan (r := oneR) H (D.map oneData) := by
    intro k wk hwk
    rcases hwk with rfl | hkD
    · simpa only [zero_smul] using Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (productAtom_mem_dictListSpan H (List.mem_map_of_mem hkD)))
  have hw_mem : w ∈ dictListSpan (r := oneR) H (D.map oneData) :=
    Submodule.add_mem _ (Submodule.add_mem _ (hterm_mem hw0) (hterm_mem hw2)) (hterm_mem hw3)
  have hdiff : u - w =
      (a - w0) • fin4Atom H α 0 + (b - w2) • fin4Atom H α 2 + (c - w3) • fin4Atom H α 3 := by
    dsimp only [u, w]; module
  have hproj : dictProj H (D.map oneData) u = w := by
    refine dictProj_eq_of_mem_of_orth H (D.map oneData) hw_mem fun d hd ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    rw [hdiff, inner_comb_atom_fin4 H hK α (a - w0) (b - w2) (c - w3) j, horth j hj, mul_zero]
  refine ⟨hproj, ?_⟩
  rw [hproj, hdiff, norm_sq_comb_fin4 H hK α (a - w0) (b - w2) (c - w3), hres]

private lemma lt_norm_of_sq_lt {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) (hsq : ε ^ 2 < r ^ 2) :
    ε < r := by
  nlinarith

private lemma norm_le_of_sq_le {ε r : ℝ} (hε : 0 ≤ ε) (_hr : 0 ≤ r) (hsq : r ^ 2 ≤ ε ^ 2) :
    r ≤ ε := by
  nlinarith

private lemma norm_lt_norm_of_sq_lt {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hsq : r₁ ^ 2 < r₂ ^ 2) : r₁ < r₂ := by
  nlinarith

private lemma fin4_komp_z0 {s α ε : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (hαs : α * s = ε) (hε : 0 < ε) {c : ℝ} (hc : 1 < 9 * c ^ 2) :
    kompDict H (c • fin4Atom H α 0) ε [oneData 0] = [oneData 0] := by
  refine kompDict_eq_self_of_forall_gt H fun j ↦ ?_
  rw [Fin.eq_zero j]
  refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
  have hr := norm_sq_comb_fin4 H hK α c 0 0
  simp only [zero_smul, add_zero] at hr
  change ε ^ 2 < ‖c • fin4Atom H α 0 - dictProj H [] (c • fin4Atom H α 0)‖ ^ 2
  rw [dictProj_nil, zero_apply, sub_zero, hr, hαs]
  nlinarith [sq_pos_of_pos hε]

private lemma kompDict_pair_same {X : Type*}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X oneW t) ℝ]
    (u : ProductRKHS H oneR) {ε : ℝ} (hε : 0 ≤ ε) (z : FullData X oneW)
    (hp : dictProj H [z] u = u) (h1 : kompDict H u ε [z] = [z]) :
    kompDict H u ε [z, z] = [z] := by
  rw [kompDict_cons]; dsimp only
  have herase : ∀ j : Fin ([z].length + 1), ([z, z] : List _).eraseIdx j.1 = [z] := by
    rintro ⟨j, hj⟩
    simp only [List.length_cons, List.length_nil] at hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl <;> rfl
  split_ifs with h
  · rw [herase]; exact h1
  · exact absurd (by rw [herase, hp, sub_self, norm_zero]; exact hε) h

private lemma fin4_komp_z0_pair {s α ε : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (hαs : α * s = ε) (hε : 0 < ε) {c : ℝ} (hc : 1 < 9 * c ^ 2) :
    kompDict H (c • fin4Atom H α 0) ε [oneData 0, oneData 0] = [oneData 0] ∧
    dictProj H [oneData 0] (c • fin4Atom H α 0) = c • fin4Atom H α 0 := by
  have hp : dictProj H [oneData 0] (c • fin4Atom H α 0) = c • fin4Atom H α 0 := by
    have h := (fin4_proj_sq H hK α c 0 0 c 0 0 0 [0]
      (Or.inr (by simp)) (Or.inl rfl) (Or.inl rfl)
      (fun j hj ↦ by
        rw [List.mem_singleton.mp hj, inner_vec4Unit_00, inner_vec4Unit_20, inner_vec4Unit_30]
        ring) (by ring)).1
    simpa only [zero_smul, add_zero, List.map_cons, List.map_nil] using h
  exact ⟨kompDict_pair_same H _ hε.le (oneData 0) hp (fin4_komp_z0 H hK hαs hε hc), hp⟩

private lemma fin4_komp_pair02 {s α ε : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (hαs : α * s = ε) (hε : 0 < ε) {a b c : ℝ}
    (ha : 1 < (81 / 109) * a ^ 2 + (441 / 400) * c ^ 2)
    (hb : 1 < (81 / 100) * b ^ 2 + (441 / 400) * c ^ 2) :
    kompDict H (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) ε
      [oneData 0, oneData 2] = [oneData 0, oneData 2] := by
  refine kompDict_eq_self_of_forall_gt H fun j ↦ ?_
  fin_cases j
  · refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
    have hr := (fin4_proj_sq H hK α a b c 0 ((100 / 109) * a + b) 0
      ((81 / 109) * a ^ 2 + (441 / 400) * c ^ 2) [2]
      (Or.inl rfl) (Or.inr (by simp)) (Or.inl rfl)
      (fun k hk ↦ by
        rw [List.mem_singleton.mp hk, inner_vec4Unit_02, inner_vec4Unit_22, inner_vec4Unit_32]
        ring) (by ring)).2
    change ε ^ 2 < ‖(a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) -
      dictProj H [oneData 2] (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3)‖ ^ 2
    rw [List.map_cons, List.map_nil] at hr
    rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]
  · refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
    have hr := (fin4_proj_sq H hK α a b c (a + b) 0 0
      ((81 / 100) * b ^ 2 + (441 / 400) * c ^ 2) [0]
      (Or.inr (by simp)) (Or.inl rfl) (Or.inl rfl)
      (fun k hk ↦ by
        rw [List.mem_singleton.mp hk, inner_vec4Unit_00, inner_vec4Unit_20, inner_vec4Unit_30]
        ring) (by ring)).2
    change ε ^ 2 < ‖(a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) -
      dictProj H [oneData 0] (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3)‖ ^ 2
    rw [List.map_cons, List.map_nil] at hr
    rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]

private lemma proj_res_sq_nil {s : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (α a b c : ℝ) :
    ‖(a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) -
      dictProj H [] (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3)‖ ^ 2 =
      (α * s) ^ 2 * (9 * (a + b) ^ 2 + (81 / 100) * b ^ 2 + (441 / 400) * c ^ 2) := by
  rw [dictProj_nil, zero_apply, sub_zero]
  exact norm_sq_comb_fin4 H hK α a b c

private lemma proj_res_sq_z0 {s : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (α a b c : ℝ) :
    dictProj H [oneData 0] (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) =
      (a + b) • fin4Atom H α 0 ∧
    ‖(a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) -
      dictProj H [oneData 0] (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3)‖ ^ 2 =
      (α * s) ^ 2 * ((81 / 100) * b ^ 2 + (441 / 400) * c ^ 2) := by
  have h := fin4_proj_sq H hK α a b c (a + b) 0 0
    ((81 / 100) * b ^ 2 + (441 / 400) * c ^ 2) [0] (Or.inr (by simp)) (Or.inl rfl) (Or.inl rfl)
    (fun k hk0 ↦ by
      rw [List.mem_singleton.mp hk0, inner_vec4Unit_00, inner_vec4Unit_20, inner_vec4Unit_30]
      ring)
    (by ring)
  simpa only [zero_smul, add_zero, List.map_cons, List.map_nil] using h

private lemma proj_res_sq_z2 {s : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (α a b c : ℝ) :
    dictProj H [oneData 2] (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) =
      ((100 / 109) * a + b) • fin4Atom H α 2 ∧
    ‖(a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) -
      dictProj H [oneData 2] (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3)‖ ^ 2 =
      (α * s) ^ 2 * ((81 / 109) * a ^ 2 + (441 / 400) * c ^ 2) := by
  have h := fin4_proj_sq H hK α a b c 0 ((100 / 109) * a + b) 0
    ((81 / 109) * a ^ 2 + (441 / 400) * c ^ 2) [2] (Or.inl rfl) (Or.inr (by simp)) (Or.inl rfl)
    (fun k hk2 ↦ by
      rw [List.mem_singleton.mp hk2, inner_vec4Unit_02, inner_vec4Unit_22, inner_vec4Unit_32]
      ring)
    (by ring)
  simpa only [zero_smul, zero_add, add_zero, List.map_cons, List.map_nil] using h

private lemma proj_res_sq_z3 {s : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (α a b c : ℝ) :
    dictProj H [oneData 3] (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) =
      c • fin4Atom H α 3 ∧
    ‖(a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) -
      dictProj H [oneData 3] (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3)‖ ^ 2 =
      (α * s) ^ 2 * (9 * (a + b) ^ 2 + (81 / 100) * b ^ 2) := by
  have h := fin4_proj_sq H hK α a b c 0 0 c
    (9 * (a + b) ^ 2 + (81 / 100) * b ^ 2) [3] (Or.inl rfl) (Or.inl rfl) (Or.inr (by simp))
    (fun k hk3 ↦ by
      rw [List.mem_singleton.mp hk3, inner_vec4Unit_03, inner_vec4Unit_23, inner_vec4Unit_33]
      ring)
    (by ring)
  simpa only [zero_smul, zero_add, List.map_cons, List.map_nil] using h

private lemma proj_res_sq_z0_z3 {s : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (α a b c : ℝ) :
    dictProj H [oneData 0, oneData 3]
        (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) =
      (a + b) • fin4Atom H α 0 + c • fin4Atom H α 3 ∧
    ‖(a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) -
      dictProj H [oneData 0, oneData 3]
        (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3)‖ ^ 2 =
      (α * s) ^ 2 * ((81 / 100) * b ^ 2) := by
  have h := fin4_proj_sq H hK α a b c (a + b) 0 c
    ((81 / 100) * b ^ 2) [0, 3] (Or.inr (by simp)) (Or.inl rfl) (Or.inr (by simp))
    (fun k hk03 ↦ by
      rcases List.mem_cons.mp hk03 with rfl | hk3
      · rw [inner_vec4Unit_00, inner_vec4Unit_20, inner_vec4Unit_30]; ring
      · rw [List.mem_singleton.mp hk3, inner_vec4Unit_03, inner_vec4Unit_23, inner_vec4Unit_33]
        ring)
    (by ring)
  simpa only [zero_smul, add_zero, List.map_cons, List.map_nil] using h

private lemma proj_res_sq_z0_z2 {s : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (α a b c : ℝ) :
    dictProj H [oneData 0, oneData 2]
        (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) =
      a • fin4Atom H α 0 + b • fin4Atom H α 2 ∧
    ‖(a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) -
      dictProj H [oneData 0, oneData 2]
        (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3)‖ ^ 2 =
      (α * s) ^ 2 * ((441 / 400) * c ^ 2) := by
  have h := fin4_proj_sq H hK α a b c a b 0
    ((441 / 400) * c ^ 2) [0, 2] (Or.inr (by simp)) (Or.inr (by simp)) (Or.inl rfl)
    (fun k hk02 ↦ by
      rcases List.mem_cons.mp hk02 with rfl | hk2
      · rw [inner_vec4Unit_00, inner_vec4Unit_20, inner_vec4Unit_30]; ring
      · rw [List.mem_singleton.mp hk2, inner_vec4Unit_02, inner_vec4Unit_22, inner_vec4Unit_32]
        ring)
    (by ring)
  simpa only [zero_smul, add_zero, List.map_cons, List.map_nil] using h

private lemma proj_res_sq_z2_z3 {s : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (α a b c : ℝ) (D : List (FullData (Fin 4) oneW))
    (hD : D = [oneData 2, oneData 3] ∨ D = [oneData 3, oneData 2]) :
    dictProj H D (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) =
      ((100 / 109) * a + b) • fin4Atom H α 2 + c • fin4Atom H α 3 ∧
    ‖(a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3) -
      dictProj H D (a • fin4Atom H α 0 + b • fin4Atom H α 2 + c • fin4Atom H α 3)‖ ^ 2 =
      (α * s) ^ 2 * ((81 / 109) * a ^ 2) := by
  rcases hD with rfl | rfl
  · have h := fin4_proj_sq H hK α a b c 0 ((100 / 109) * a + b) c
      ((81 / 109) * a ^ 2) [2, 3] (Or.inl rfl) (Or.inr (by simp)) (Or.inr (by simp))
      (fun k hk23 ↦ by
        rcases List.mem_cons.mp hk23 with rfl | hk3
        · rw [inner_vec4Unit_02, inner_vec4Unit_22, inner_vec4Unit_32]; ring
        · rw [List.mem_singleton.mp hk3, inner_vec4Unit_03, inner_vec4Unit_23, inner_vec4Unit_33]
          ring)
      (by ring)
    simpa only [zero_smul, zero_add, List.map_cons, List.map_nil] using h
  · have h := fin4_proj_sq H hK α a b c 0 ((100 / 109) * a + b) c
      ((81 / 109) * a ^ 2) [3, 2] (Or.inl rfl) (Or.inr (by simp)) (Or.inr (by simp))
      (fun k hk32 ↦ by
        rcases List.mem_cons.mp hk32 with rfl | hk2
        · rw [inner_vec4Unit_03, inner_vec4Unit_23, inner_vec4Unit_33]; ring
        · rw [List.mem_singleton.mp hk2, inner_vec4Unit_02, inner_vec4Unit_22, inner_vec4Unit_32]
          ring)
      (by ring)
    simpa only [zero_smul, zero_add, List.map_cons, List.map_nil] using h

private lemma fin4_fsgdStep_eq {lam η : ℝ} (C : ℝ)
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hηlam : η * lam = 1 / 6) (u : ProductRKHS H oneR) (i : Fin 4) :
    fsgdStep H (fun (v : DecisionVec 1 oneR) (_ : FullData (Fin 4) oneW) ↦ -C * v 0 0)
        lam η u (oneData i) =
      (5 / 6 : ℝ) • u + fin4Atom H (η * C) i := by
  rw [fsgdStep_def, lossFuncGrad_def, (hasGradientAt_neg_mul_coord00 C _).gradient,
    fullGradAtom_oneVec, hηlam]
  dsimp only [fin4Atom]
  rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, neg_smul, smul_neg, sub_neg_eq_add, smul_smul]

private lemma fin4_smok_step4 {s lam η ε C : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (hηlam : η * lam = 1 / 6) (hαs : (η * C) * s = ε) (hε : 0 < ε) :
    let L : DecisionVec 1 oneR → FullData (Fin 4) oneW → ℝ := fun v _ ↦ -C * v 0 0
    let S : Fin 7 → FullData (Fin 4) oneW :=
      ![oneData 0, oneData 0, oneData 0, oneData 3, oneData 2, oneData 2, oneData 3]
    smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S ⟨4, by omega⟩ =
      ⟨[oneData 0, oneData 3], (455 / 216 : ℝ) • fin4Atom H (η * C) 0 + fin4Atom H (η * C) 3⟩ :=
  by
  intro L S
  let f : Fin 4 → ProductRKHS H oneR := fin4Atom H (η * C)
  have hfsgd_eq := fin4_fsgdStep_eq C H hηlam
  have hstep1 : smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S ⟨1, by omega⟩ =
      ⟨[oneData 0], f 0⟩ := by
    change smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (0 : Fin 7).succ = _
    rw [smokIterateSeq_succ, Fin.castSucc_zero, smokIterateSeq_zero]
    change smokStep H L lam η ε (smokZeroInit H) (oneData 0) = _
    have hu : fsgdStep H L lam η 0 (oneData 0) = f 0 := by rw [hfsgd_eq, smul_zero, zero_add]
    have hD : kompDict H (f 0) ε [oneData 0] = [oneData 0] := by
      refine kompDict_eq_self_of_forall_gt H fun j ↦ ?_
      rw [Fin.eq_zero j]
      refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
      have hr := proj_res_sq_nil H hK (η * C) 1 0 0
      simp only [one_smul, zero_smul, add_zero] at hr
      dsimp only [f]
      simp only [Fin.val_zero, List.eraseIdx_cons_zero]
      rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]
    rw [smokStep_eq, smokZeroInit_u, smokZeroInit_dict, List.nil_append, hu, komp_def, hD]
    have hp := (proj_res_sq_z0 H hK (η * C) 1 0 0).1
    simp only [one_smul, zero_smul, add_zero] at hp
    dsimp only [f]; rw [hp]
  have hstep2 : smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S ⟨2, by omega⟩ =
      ⟨[oneData 0], (11 / 6 : ℝ) • f 0⟩ := by
    change smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (1 : Fin 7).succ = _
    rw [smokIterateSeq_succ]
    change smokStep H L lam η ε
      (smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S ⟨1, by omega⟩)
      (oneData 0) = _
    rw [hstep1, smokStep_eq]; dsimp only
    have hu : fsgdStep H L lam η (f 0) (oneData 0) = (11 / 6 : ℝ) • f 0 := by
      rw [hfsgd_eq]; module
    rw [hu, komp_def]
    have hp1 := proj_res_sq_z0 H hK (η * C) (11 / 6) 0 0
    simp only [zero_smul, add_zero] at hp1
    have hD1 : kompDict H ((11 / 6 : ℝ) • f 0) ε [oneData 0] = [oneData 0] := by
      refine kompDict_eq_self_of_forall_gt H fun j ↦ ?_
      rw [Fin.eq_zero j]
      refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
      have hr := proj_res_sq_nil H hK (η * C) (11 / 6) 0 0
      simp only [zero_smul, add_zero] at hr
      dsimp only [f]
      simp only [Fin.val_zero, List.eraseIdx_cons_zero]
      rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]
    have hD : kompDict H ((11 / 6 : ℝ) • f 0) ε [oneData 0, oneData 0] = [oneData 0] := by
      dsimp only [f] at hp1 ⊢
      exact kompDict_pair_same H _ hε.le (oneData 0) hp1.1 hD1
    change (⟨kompDict H ((11 / 6 : ℝ) • f 0) ε [oneData 0, oneData 0],
      dictProj H (kompDict H ((11 / 6 : ℝ) • f 0) ε [oneData 0, oneData 0])
        ((11 / 6 : ℝ) • f 0)⟩ : SMOKIterate _ _ _ _) = _
    dsimp only [f] at hp1 ⊢
    rw [hD, hp1.1]
  have hstep3 : smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S ⟨3, by omega⟩ =
      ⟨[oneData 0], (91 / 36 : ℝ) • f 0⟩ := by
    change smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (2 : Fin 7).succ = _
    rw [smokIterateSeq_succ]
    change smokStep H L lam η ε
      (smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S ⟨2, by omega⟩)
      (oneData 0) = _
    rw [hstep2, smokStep_eq]; dsimp only
    have hu : fsgdStep H L lam η ((11 / 6 : ℝ) • f 0) (oneData 0) = (91 / 36 : ℝ) • f 0 := by
      rw [hfsgd_eq]; module
    rw [hu, komp_def]
    have hp1 := proj_res_sq_z0 H hK (η * C) (91 / 36) 0 0
    simp only [zero_smul, add_zero] at hp1
    have hD1 : kompDict H ((91 / 36 : ℝ) • f 0) ε [oneData 0] = [oneData 0] := by
      refine kompDict_eq_self_of_forall_gt H fun j ↦ ?_
      rw [Fin.eq_zero j]
      refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
      have hr := proj_res_sq_nil H hK (η * C) (91 / 36) 0 0
      simp only [zero_smul, add_zero] at hr
      dsimp only [f]
      simp only [Fin.val_zero, List.eraseIdx_cons_zero]
      rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]
    have hD : kompDict H ((91 / 36 : ℝ) • f 0) ε [oneData 0, oneData 0] = [oneData 0] := by
      dsimp only [f] at hp1 ⊢
      exact kompDict_pair_same H _ hε.le (oneData 0) hp1.1 hD1
    change (⟨kompDict H ((91 / 36 : ℝ) • f 0) ε [oneData 0, oneData 0],
      dictProj H (kompDict H ((91 / 36 : ℝ) • f 0) ε [oneData 0, oneData 0])
        ((91 / 36 : ℝ) • f 0)⟩ : SMOKIterate _ _ _ _) = _
    dsimp only [f] at hp1 ⊢
    rw [hD, hp1.1]
  change smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (3 : Fin 7).succ = _
  rw [smokIterateSeq_succ]
  change smokStep H L lam η ε
    (smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S ⟨3, by omega⟩)
    (oneData 3) = _
  rw [hstep3, smokStep_eq]; dsimp only
  let u4 : ProductRKHS H oneR := (455 / 216 : ℝ) • f 0 + (0 : ℝ) • f 2 + (1 : ℝ) • f 3
  have hu : fsgdStep H L lam η ((91 / 36 : ℝ) • f 0) (oneData 3) = u4 := by
    rw [hfsgd_eq]; dsimp only [u4]; module
  rw [hu, komp_def]
  have hD : kompDict H u4 ε [oneData 0, oneData 3] = [oneData 0, oneData 3] := by
    refine kompDict_eq_self_of_forall_gt H fun j ↦ ?_
    fin_cases j
    · refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
      have hr := (proj_res_sq_z3 H hK (η * C) (455 / 216) 0 1).2
      dsimp only [u4, f]
      simp only [List.eraseIdx_cons_zero]
      rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]
    · refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
      have hr := (proj_res_sq_z0 H hK (η * C) (455 / 216) 0 1).2
      dsimp only [u4, f]
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
      rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]
  change (⟨kompDict H u4 ε [oneData 0, oneData 3],
    dictProj H (kompDict H u4 ε [oneData 0, oneData 3]) u4⟩ : SMOKIterate _ _ _ _) = _
  rw [hD]
  dsimp only [u4, f]
  rw [(proj_res_sq_z0_z3 H hK (η * C) (455 / 216) 0 1).1]
  congr 1; module

private lemma fin4_smok_step5 {s lam η ε C : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (hηlam : η * lam = 1 / 6) (hαs : (η * C) * s = ε) (hε : 0 < ε) :
    let L : DecisionVec 1 oneR → FullData (Fin 4) oneW → ℝ := fun v _ ↦ -C * v 0 0
    let S : Fin 7 → FullData (Fin 4) oneW :=
      ![oneData 0, oneData 0, oneData 0, oneData 3, oneData 2, oneData 2, oneData 3]
    smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S ⟨5, by omega⟩ =
      ⟨[oneData 0, oneData 2],
        (2275 / 1296 : ℝ) • fin4Atom H (η * C) 0 + fin4Atom H (η * C) 2⟩ := by
  intro L S
  let f : Fin 4 → ProductRKHS H oneR := fin4Atom H (η * C)
  have hfsgd_eq := fin4_fsgdStep_eq C H hηlam
  have hstep4 := fin4_smok_step4 H hK hηlam hαs hε
  change smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (4 : Fin 7).succ = _
  rw [smokIterateSeq_succ]
  change smokStep H L lam η ε
    (smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S ⟨4, by omega⟩)
    (oneData 2) = _
  rw [hstep4, smokStep_eq]; dsimp only
  let u5 : ProductRKHS H oneR := (2275 / 1296 : ℝ) • f 0 + (1 : ℝ) • f 2 + (5 / 6 : ℝ) • f 3
  have hu : fsgdStep H L lam η ((455 / 216 : ℝ) • f 0 + f 3) (oneData 2) = u5 := by
    rw [hfsgd_eq]; dsimp only [u5]; module
  rw [hu, komp_def]
  have hr0 := (proj_res_sq_z2_z3 H hK (η * C) (2275 / 1296) 1 (5 / 6)
    [oneData 3, oneData 2] (Or.inr rfl)).2
  have hr1 := (proj_res_sq_z0_z2 H hK (η * C) (2275 / 1296) 1 (5 / 6)).2
  have hr2 := (proj_res_sq_z0_z3 H hK (η * C) (2275 / 1296) 1 (5 / 6)).2
  have hD2 : kompDict H u5 ε [oneData 0, oneData 2] = [oneData 0, oneData 2] := by
    refine kompDict_eq_self_of_forall_gt H fun j ↦ ?_
    fin_cases j
    · refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
      have hr := (proj_res_sq_z2 H hK (η * C) (2275 / 1296) 1 (5 / 6)).2
      dsimp only [u5, f]
      simp only [List.eraseIdx_cons_zero]
      rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]
    · refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
      have hr := (proj_res_sq_z0 H hK (η * C) (2275 / 1296) 1 (5 / 6)).2
      dsimp only [u5, f]
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
      rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]
  have hD : kompDict H u5 ε [oneData 0, oneData 3, oneData 2] = [oneData 0, oneData 2] := by
    rw [kompDict_cons]; dsimp only
    let γ : Fin ([oneData 3, oneData 2].length + 1) → ℝ := fun j ↦
      ‖u5 - dictProj H ([oneData 0, oneData 3, oneData 2].eraseIdx j.1) u5‖
    have harg : argminFin γ = ⟨1, by simp⟩ := by
      refine argminFin_eq_of_strict_min fun ⟨j, hj⟩ hne ↦ ?_
      simp only [List.length_cons, List.length_nil] at hj
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj' with rfl | rfl | rfl
      · refine norm_lt_norm_of_sq_lt (norm_nonneg _) (norm_nonneg _) ?_
        dsimp only [γ, u5, f]
        simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
        rw [hr1, hr0, hαs]; nlinarith [sq_pos_of_pos hε]
      · exact (hne rfl).elim
      · refine norm_lt_norm_of_sq_lt (norm_nonneg _) (norm_nonneg _) ?_
        dsimp only [γ, u5, f]
        simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
        rw [hr1, hr2, hαs]; nlinarith [sq_pos_of_pos hε]
    have hle1 : γ (argminFin γ) ≤ ε := by
      rw [harg]
      refine norm_le_of_sq_le hε.le (norm_nonneg _) ?_
      dsimp only [γ, u5, f]
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
      rw [hr1, hαs]; nlinarith [sq_pos_of_pos hε]
    change (if γ (argminFin γ) ≤ ε then
      kompDict H u5 ε ([oneData 0, oneData 3, oneData 2].eraseIdx (argminFin γ).1)
      else [oneData 0, oneData 3, oneData 2]) = [oneData 0, oneData 2]
    rw [ite_eq_left hle1, harg]
    exact hD2
  change (⟨kompDict H u5 ε [oneData 0, oneData 3, oneData 2],
    dictProj H (kompDict H u5 ε [oneData 0, oneData 3, oneData 2]) u5⟩ : SMOKIterate _ _ _ _) = _
  rw [hD]
  dsimp only [u5, f]
  rw [(proj_res_sq_z0_z2 H hK (η * C) (2275 / 1296) 1 (5 / 6)).1]
  congr 1; module

private lemma fin4_smok_step6 {s lam η ε C : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (hηlam : η * lam = 1 / 6) (hαs : (η * C) * s = ε) (hε : 0 < ε) :
    let L : DecisionVec 1 oneR → FullData (Fin 4) oneW → ℝ := fun v _ ↦ -C * v 0 0
    let S : Fin 7 → FullData (Fin 4) oneW :=
      ![oneData 0, oneData 0, oneData 0, oneData 3, oneData 2, oneData 2, oneData 3]
    smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S ⟨6, by omega⟩ =
      ⟨[oneData 0, oneData 2],
        (11375 / 7776 : ℝ) • fin4Atom H (η * C) 0 + (11 / 6 : ℝ) • fin4Atom H (η * C) 2⟩ := by
  intro L S
  let f : Fin 4 → ProductRKHS H oneR := fin4Atom H (η * C)
  have hfsgd_eq := fin4_fsgdStep_eq C H hηlam
  have hstep5 := fin4_smok_step5 H hK hηlam hαs hε
  change smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (5 : Fin 7).succ = _
  rw [smokIterateSeq_succ]
  change smokStep H L lam η ε
    (smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S ⟨5, by omega⟩)
    (oneData 2) = _
  rw [hstep5, smokStep_eq]; dsimp only
  let u6 : ProductRKHS H oneR := (11375 / 7776 : ℝ) • f 0 + (11 / 6 : ℝ) • f 2 + (0 : ℝ) • f 3
  have hu : fsgdStep H L lam η ((2275 / 1296 : ℝ) • f 0 + f 2) (oneData 2) = u6 := by
    rw [hfsgd_eq]; dsimp only [u6]; module
  rw [hu, komp_def]
  have hp02 := proj_res_sq_z0_z2 H hK (η * C) (11375 / 7776) (11 / 6) 0
  have hD2 : kompDict H u6 ε [oneData 0, oneData 2] = [oneData 0, oneData 2] := by
    refine kompDict_eq_self_of_forall_gt H fun j ↦ ?_
    fin_cases j
    · refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
      have hr := (proj_res_sq_z2 H hK (η * C) (11375 / 7776) (11 / 6) 0).2
      dsimp only [u6, f]
      simp only [List.eraseIdx_cons_zero]
      rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]
    · refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
      have hr := (proj_res_sq_z0 H hK (η * C) (11375 / 7776) (11 / 6) 0).2
      dsimp only [u6, f]
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
      rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]
  have hD : kompDict H u6 ε [oneData 0, oneData 2, oneData 2] = [oneData 0, oneData 2] := by
    rw [kompDict_cons]; dsimp only
    let γ : Fin ([oneData 2, oneData 2].length + 1) → ℝ := fun j ↦
      ‖u6 - dictProj H ([oneData 0, oneData 2, oneData 2].eraseIdx j.1) u6‖
    have hγ1 : γ ⟨1, by simp⟩ = 0 := by
      dsimp only [γ, u6, f]
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
      have hsq : ‖(11375 / 7776 : ℝ) • fin4Atom H (η * C) 0 +
            (11 / 6 : ℝ) • fin4Atom H (η * C) 2 + (0 : ℝ) • fin4Atom H (η * C) 3 -
          dictProj H [oneData 0, oneData 2]
            ((11375 / 7776 : ℝ) • fin4Atom H (η * C) 0 +
              (11 / 6 : ℝ) • fin4Atom H (η * C) 2 +
              (0 : ℝ) • fin4Atom H (η * C) 3)‖ ^ 2 = 0 := by
        rw [hp02.2]; ring
      exact sq_eq_zero_iff.mp hsq
    have hγ0_pos : ε < γ ⟨0, by simp⟩ := by
      dsimp only [γ]
      simp only [List.eraseIdx_cons_zero]
      have heq_proj : dictProj H [oneData 2, oneData 2] u6 = dictProj H [oneData 2] u6 := by
        refine dictProj_eq_of_mem_of_orth H [oneData 2, oneData 2] ?_ fun d hd ↦ ?_
        · rw [dictListSpan_dup H (oneData 2)]
          exact dictProj_mem H [oneData 2] u6
        · have hd2 : d = oneData 2 := by simpa using hd
          rw [hd2, dictProj_def]
          exact (dictListSpan (r := oneR) H [oneData 2]).starProjection_inner_eq_zero u6 _
            (productAtom_mem_dictListSpan H (List.mem_singleton.mpr rfl))
      rw [heq_proj]
      refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
      have hr := (proj_res_sq_z2 H hK (η * C) (11375 / 7776) (11 / 6) 0).2
      dsimp only [u6, f]
      rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]
    have hne0 : (argminFin γ).1 ≠ 0 := fun h0 ↦ by
      have hle := argminFin_le γ ⟨1, by simp⟩
      have heq0 : argminFin γ = ⟨0, by simp⟩ := Fin.ext h0
      rw [heq0, hγ1] at hle; linarith
    have herase : ([oneData (0 : Fin 4), oneData 2, oneData 2] :
        List (FullData (Fin 4) oneW)).eraseIdx (argminFin γ).1 = [oneData 0, oneData 2] := by
      rcases harg_eq : argminFin γ with ⟨j, hj⟩
      have hj_lt : j < 3 := hj
      have hne' : j ≠ 0 := by simpa [harg_eq] using hne0
      have hj' : j = 1 ∨ j = 2 := by omega
      rcases hj' with rfl | rfl <;> rfl
    have hle_min : γ (argminFin γ) ≤ ε :=
      (argminFin_le γ ⟨1, by simp⟩).trans (by rw [hγ1]; exact hε.le)
    change (if γ (argminFin γ) ≤ ε then
      kompDict H u6 ε ([oneData 0, oneData 2, oneData 2].eraseIdx (argminFin γ).1)
      else [oneData 0, oneData 2, oneData 2]) = [oneData 0, oneData 2]
    rw [ite_eq_left hle_min]
    exact (congrArg (kompDict H u6 ε) herase).trans hD2
  change (⟨kompDict H u6 ε [oneData 0, oneData 2, oneData 2],
    dictProj H (kompDict H u6 ε [oneData 0, oneData 2, oneData 2]) u6⟩ : SMOKIterate _ _ _ _) = _
  rw [hD]
  dsimp only [u6, f]
  rw [hp02.1]

private lemma fin4_smok_step5_and_7 {s lam η ε C : ℝ}
    (H : Fin 1 → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
    [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ]
    (hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ)
    (hηlam : η * lam = 1 / 6) (hαs : (η * C) * s = ε) (hε : 0 < ε) :
    let L : DecisionVec 1 oneR → FullData (Fin 4) oneW → ℝ := fun v _ ↦ -C * v 0 0
    let S : Fin 7 → FullData (Fin 4) oneW :=
      ![oneData 0, oneData 0, oneData 0, oneData 3, oneData 2, oneData 2, oneData 3]
    smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S ⟨5, by omega⟩ =
      ⟨[oneData 0, oneData 2],
        (2275 / 1296 : ℝ) • fin4Atom H (η * C) 0 + fin4Atom H (η * C) 2⟩ ∧
    (smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (Fin.last 7)).dict =
      [oneData 0, oneData 2, oneData 3] := by
  intro L S
  refine ⟨fin4_smok_step5 H hK hηlam hαs hε, ?_⟩
  let f : Fin 4 → ProductRKHS H oneR := fin4Atom H (η * C)
  have hfsgd_eq := fin4_fsgdStep_eq C H hηlam
  have hstep6 := fin4_smok_step6 H hK hηlam hαs hε
  change (smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S
    (6 : Fin 7).succ).dict = _
  rw [smokIterateSeq_succ]
  change (smokStep H L lam η ε
    (smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S ⟨6, by omega⟩)
    (oneData 3)).dict = _
  rw [hstep6, smokStep_dict_eq_kompDict]
  let u7 : ProductRKHS H oneR :=
    (56875 / 46656 : ℝ) • f 0 + (55 / 36 : ℝ) • f 2 + (1 : ℝ) • f 3
  have hu : fsgdStep H L lam η ((11375 / 7776 : ℝ) • f 0 + (11 / 6 : ℝ) • f 2) (oneData 3) =
      u7 := by
    rw [hfsgd_eq]; dsimp only [u7]; module
  rw [hu]
  change kompDict H u7 ε [oneData 0, oneData 2, oneData 3] = [oneData 0, oneData 2, oneData 3]
  refine kompDict_eq_self_of_forall_gt H fun j ↦ ?_
  fin_cases j
  · refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
    have hr := (proj_res_sq_z2_z3 H hK (η * C) (56875 / 46656) (55 / 36) 1
      [oneData 2, oneData 3] (Or.inl rfl)).2
    dsimp only [u7, f]
    simp only [List.eraseIdx_cons_zero]
    rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]
  · refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
    have hr := (proj_res_sq_z0_z3 H hK (η * C) (56875 / 46656) (55 / 36) 1).2
    dsimp only [u7, f]
    simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
    rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]
  · refine lt_norm_of_sq_lt hε (norm_nonneg _) ?_
    have hr := (proj_res_sq_z0_z2 H hK (η * C) (56875 / 46656) (55 / 36) 1).2
    dsimp only [u7, f]
    simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
    rw [hr, hαs]; nlinarith [sq_pos_of_pos hε]

/-- **Refutation of the Section 6 Dictionary-Size Covering Bound (`kernels.tex:438`,
`arXiv:2303.06515v1`)**:
for **arbitrary** parameters $P_2 > 0$, $\eta > 0$, $C > 0$, setting $\lambda = \frac{1}{6\eta}$
(so $\eta \lambda = \frac{1}{6} \le 1$), $\varepsilon = P_2 \eta^2$, $r_0 = \frac{P_2 \eta}{C}$,
and $\kappa = 4 r_0$, there exist a compact discrete domain `Fin 4`, a positive-definite universal
kernel $K$ satisfying `Assumption1 H κ`, a convex $C$-Lipschitz differentiable loss $L$ satisfying
`Assumption2 L C` and `Assumption3 L`, and a 7-sample stream `S : Fin 7 → FullData (Fin 4) W`
such that:
1. the feature range has covering and packing numbers at most $2$ at both $r_0$ and $r_0 / 2$
   (`coveringNumber (r₀ / 2) ≤ 2`, `externalCoveringNumber (r₀ / 2) ≤ 2`, `packingNumber r₀ ≤ 2`,
   `coveringNumber r₀ ≤ 2`);
2. at step 5, KOMP drops the orthogonal atom $z_3$ rather than the closer pair $\{z_0, z_2\}$,
   breaking pairwise $r_0$-separation; and
3. at step 7, `smokDictSize` reaches $3 > 2$, strictly exceeding all four covering/packing bounds.
-/
theorem refuted_section6_covering_bound {P₂ η C : ℝ} (hP₂ : 0 < P₂) (hη : 0 < η) (hC : 0 < C) :
    let W : Fin 1 → Type := fun _ ↦ Unit
    let r : Fin 1 → ℕ := fun _ ↦ 1
    let lam : ℝ := 1 / (6 * η)
    let ε : ℝ := P₂ * η ^ 2
    let s : ℝ := P₂ * η / C
    let κ : ℝ := 4 * s
    let v : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
      fun i ↦ s • (![WithLp.toLp 2 ![3, 0, 0, 0],
        WithLp.toLp 2 ![3, 9 / 20, 0, 1 / 5],
        WithLp.toLp 2 ![3, 9 / 10, 0, 0],
        WithLp.toLp 2 ![0, 0, 21 / 20, 0]] i)
    let K : (t : Fin 1) → PrefixData (Fin 4) W t → PrefixData (Fin 4) W t → ℝ :=
      fun _ p q ↦ ⟪v p.1, v q.1⟫_ℝ
    let L : DecisionVec 1 r → FullData (Fin 4) W → ℝ := fun v _ ↦ -C * v 0 0
    let S : Fin 7 → FullData (Fin 4) W :=
      ![(0, fun _ ↦ ()), (0, fun _ ↦ ()), (0, fun _ ↦ ()), (3, fun _ ↦ ()),
        (2, fun _ ↦ ()), (2, fun _ ↦ ()), (3, fun _ ↦ ())]
    ∃ hk : ∀ t : Fin 1, Matrix.PosSemidef (K t),
      let H : Fin 1 → Type := fun t ↦ (hk t).KolmogorovSpace
      let _ : ∀ t : Fin 1, RKHS ℝ (H t) (PrefixData (Fin 4) W t) ℝ := fun t ↦ (hk t).rkhs
      let r₀ : ℝ≥0 := pruningCoverRadius P₂ η C
      Assumption1 (X := Fin 4) (W := W) H κ ∧
      Assumption2 L C ∧
      Assumption3 L ∧
      0 < lam ∧
      η * lam ≤ 1 ∧
      ε = P₂ * η ^ 2 ∧
      Metric.coveringNumber (r₀ / 2) (kernelFeatureRange (X := Fin 4) (W := W) H) ≤ 2 ∧
      Metric.externalCoveringNumber (r₀ / 2) (kernelFeatureRange (X := Fin 4) (W := W) H) ≤ 2 ∧
      Metric.packingNumber r₀ (kernelFeatureRange (X := Fin 4) (W := W) H) ≤ 2 ∧
      Metric.coveringNumber r₀ (kernelFeatureRange (X := Fin 4) (W := W) H) ≤ 2 ∧
      ¬ (smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S
            ⟨5, by omega⟩).dict.Pairwise
          (fun z₁ z₂ ↦ (r₀ : ℝ) < dist (kernelFeatureMap H z₁) (kernelFeatureMap H z₂)) ∧
      smokDictSize H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (Fin.last 7) = 3 ∧
      Metric.coveringNumber r₀ (kernelFeatureRange (X := Fin 4) (W := W) H) <
        (smokDictSize H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (Fin.last 7) : ℕ∞) ∧
      Metric.packingNumber r₀ (kernelFeatureRange (X := Fin 4) (W := W) H) <
        (smokDictSize H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (Fin.last 7) : ℕ∞) ∧
      Metric.coveringNumber (r₀ / 2) (kernelFeatureRange (X := Fin 4) (W := W) H) <
        (smokDictSize H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (Fin.last 7) : ℕ∞) := by
  let lam : ℝ := 1 / (6 * η)
  let ε : ℝ := P₂ * η ^ 2
  let s : ℝ := P₂ * η / C
  let κ : ℝ := 4 * s
  have hs : 0 < s := by positivity
  have hε : 0 < ε := by positivity
  have hlam : 0 < lam := by positivity
  have hηlam : η * lam = 1 / 6 := by
    dsimp only [lam]; field_simp [hη.ne']
  have hαs : (η * C) * s = ε := by
    dsimp only [s, ε]; field_simp [hC.ne']
  let hk : ∀ t : Fin 1,
      Matrix.PosSemidef (fun p q : PrefixData (Fin 4) oneW t ↦ ⟪vec4 s p.1, vec4 s q.1⟫_ℝ) :=
    fun t ↦ (posDef_inner_prefix (vec4 s) (vec4_linIndep hs.ne') t).posSemidef
  let H : Fin 1 → Type := fun t ↦ (hk t).KolmogorovSpace
  let _ : ∀ t : Fin 1, RKHS ℝ (H t) (PrefixData (Fin 4) oneW t) ℝ := fun t ↦ (hk t).rkhs
  let L : DecisionVec 1 oneR → FullData (Fin 4) oneW → ℝ := fun v _ ↦ -C * v 0 0
  let S : Fin 7 → FullData (Fin 4) oneW :=
    ![oneData 0, oneData 0, oneData 0, oneData 3, oneData 2, oneData 2, oneData 3]
  let r₀ : ℝ≥0 := pruningCoverRadius P₂ η C
  have hr₀_coe : (r₀ : ℝ) = s := coe_pruningCoverRadius_of_nonneg hP₂.le hη.le hC.le
  have hA1 : Assumption1 (X := Fin 4) (W := oneW) H κ := by
    refine assumption1_of_posDef_bound (vec4 s) (vec4_linIndep hs.ne') (by positivity) fun i ↦ ?_
    have hnorm_u : ‖vec4Unit i‖ ^ 2 ≤ 16 := by
      fin_cases i <;>
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, vec4Unit, Real.norm_eq_abs, sq_abs] <;>
        norm_num
    rw [vec4, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
    dsimp only [κ]; nlinarith
  have hcov_half :
      Metric.coveringNumber (r₀ / 2) (kernelFeatureRange (X := Fin 4) (W := oneW) H) ≤ 2 := by
    let Cset : Set (PiLp 2 H) :=
      {kernelFeatureMap H (oneData (1 : Fin 4)), kernelFeatureMap H (oneData (3 : Fin 4))}
    have hsub : Cset ⊆ kernelFeatureRange (X := Fin 4) (W := oneW) H := by
      rintro x (rfl | rfl) <;> rw [kernelFeatureRange_def]
      · exact ⟨oneData 1, rfl⟩
      · exact ⟨oneData 3, rfl⟩
    have hisCov : Metric.IsCover (r₀ / 2)
        (kernelFeatureRange (X := Fin 4) (W := oneW) H) Cset := by
      intro x hx
      rw [kernelFeatureRange_def] at hx
      rcases hx with ⟨⟨i, w⟩, rfl⟩
      have hz : (i, w) = oneData i := Prod.ext rfl (funext fun _ ↦ rfl)
      rw [hz]
      have hr_half : ((r₀ / 2 : ℝ≥0) : ℝ) = s / 2 := by simp [hr₀_coe]
      fin_cases i
      · refine ⟨kernelFeatureMap H (oneData 1), Or.inl rfl, ?_⟩
        change edist (kernelFeatureMap H (oneData 0)) (kernelFeatureMap H (oneData 1)) ≤
          ((r₀ / 2 : ℝ≥0) : ℝ≥0∞)
        rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal,
          hr_half, dist_kernelFeatureMap_eq_dist_vec (vec4 s) hk 0 1]
        have hsq : ‖vec4 s 0 - vec4 s 1‖ ^ 2 ≤ (s / 2) ^ 2 := by
          rw [vec4, vec4, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
          have h01 : ‖vec4Unit 0 - vec4Unit 1‖ ^ 2 = 97 / 400 := by
            simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, vec4Unit, Real.norm_eq_abs, sq_abs]
            norm_num
          rw [h01]; nlinarith [sq_nonneg s]
        nlinarith [norm_nonneg (vec4 s 0 - vec4 s 1)]
      · refine ⟨kernelFeatureMap H (oneData 1), Or.inl rfl, ?_⟩
        change edist (kernelFeatureMap H (oneData 1)) (kernelFeatureMap H (oneData 1)) ≤
          ((r₀ / 2 : ℝ≥0) : ℝ≥0∞)
        rw [edist_self]; positivity
      · refine ⟨kernelFeatureMap H (oneData 1), Or.inl rfl, ?_⟩
        change edist (kernelFeatureMap H (oneData 2)) (kernelFeatureMap H (oneData 1)) ≤
          ((r₀ / 2 : ℝ≥0) : ℝ≥0∞)
        rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal,
          hr_half, dist_kernelFeatureMap_eq_dist_vec (vec4 s) hk 2 1]
        have hsq : ‖vec4 s 2 - vec4 s 1‖ ^ 2 ≤ (s / 2) ^ 2 := by
          rw [vec4, vec4, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
          have h21 : ‖vec4Unit 2 - vec4Unit 1‖ ^ 2 = 97 / 400 := by
            simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, vec4Unit, Real.norm_eq_abs, sq_abs]
            norm_num
          rw [h21]; nlinarith [sq_nonneg s]
        nlinarith [norm_nonneg (vec4 s 2 - vec4 s 1)]
      · refine ⟨kernelFeatureMap H (oneData 3), Or.inr rfl, ?_⟩
        change edist (kernelFeatureMap H (oneData 3)) (kernelFeatureMap H (oneData 3)) ≤
          ((r₀ / 2 : ℝ≥0) : ℝ≥0∞)
        rw [edist_self]; positivity
    calc Metric.coveringNumber (r₀ / 2) (kernelFeatureRange (X := Fin 4) (W := oneW) H)
        ≤ Cset.encard := hisCov.coveringNumber_le_encard hsub
      _ ≤ 2 := by
        simpa [Cset] using (Set.encard_insert_le _ _).trans
          (by rw [Set.encard_singleton]; norm_num : ({kernelFeatureMap H (oneData (3 : Fin 4))} :
            Set (PiLp 2 H)).encard + 1 ≤ 2)
  have hext_half :
      Metric.externalCoveringNumber (r₀ / 2)
        (kernelFeatureRange (X := Fin 4) (W := oneW) H) ≤ 2 :=
    (Metric.externalCoveringNumber_le_coveringNumber (r₀ / 2) _).trans hcov_half
  have hpack : Metric.packingNumber r₀ (kernelFeatureRange (X := Fin 4) (W := oneW) H) ≤ 2 := by
    have h2 : 2 * (r₀ / 2) = r₀ := mul_div_cancel₀ r₀ two_ne_zero
    calc Metric.packingNumber r₀ (kernelFeatureRange (X := Fin 4) (W := oneW) H)
        = Metric.packingNumber (2 * (r₀ / 2)) (kernelFeatureRange (X := Fin 4) (W := oneW) H) := by
          rw [h2]
      _ ≤ Metric.externalCoveringNumber (r₀ / 2)
            (kernelFeatureRange (X := Fin 4) (W := oneW) H) :=
          Metric.packingNumber_two_mul_le_externalCoveringNumber (r₀ / 2) _
      _ ≤ 2 := hext_half
  have hcov : Metric.coveringNumber r₀ (kernelFeatureRange (X := Fin 4) (W := oneW) H) ≤ 2 :=
    (Metric.coveringNumber_le_packingNumber r₀ _).trans hpack
  -- Exact 7-step SMOK trajectory in terms of scaled atoms `f i = fin4Atom H (η * C) i`
  have hK : ∀ i j : Fin 4,
      stageKernel H 0 (prefixDataProj 0 (oneData i)) (prefixDataProj 0 (oneData j)) =
        s ^ 2 * ⟪vec4Unit i, vec4Unit j⟫_ℝ := by
    intro i j
    simp only [stageKernel_def, prefixDataProj_def, oneData]
    dsimp only [H]
    rw [Matrix.PosSemidef.rkhs_kernel_one (hk 0)]
    simp only [vec4, inner_smul_left, inner_smul_right, conj_trivial]
    ring
  obtain ⟨hstep5, hstep7⟩ := fin4_smok_step5_and_7 H hK hηlam hαs hε
  have hnot_sep : ¬ (smokIterateSeq H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S
      ⟨5, by omega⟩).dict.Pairwise
      (fun z₁ z₂ ↦ (r₀ : ℝ) < dist (kernelFeatureMap H z₁) (kernelFeatureMap H z₂)) := by
    rw [hstep5]
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
    rw [hr₀_coe, dist_kernelFeatureMap_eq_dist_vec (vec4 s) hk 0 2]
    have hsq : ‖vec4 s 0 - vec4 s 2‖ ^ 2 = (81 / 100 : ℝ) * s ^ 2 := by
      rw [vec4, vec4, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
      have h02 : ‖vec4Unit 0 - vec4Unit 2‖ ^ 2 = 81 / 100 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, vec4Unit, Real.norm_eq_abs, sq_abs]
        norm_num
      rw [h02]; ring
    intro hlt
    nlinarith [sq_pos_of_pos hs, norm_nonneg (vec4 s 0 - vec4 s 2)]
  have hsize3 :
      smokDictSize H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (Fin.last 7) = 3 := by
    rw [smokDictSize_def, hstep7]; rfl
  have hgt_cov :
      Metric.coveringNumber r₀ (kernelFeatureRange (X := Fin 4) (W := oneW) H) <
        (smokDictSize H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (Fin.last 7) : ℕ∞) := by
    rw [hsize3]; exact hcov.trans_lt (by norm_num : (2 : ℕ∞) < (3 : ℕ∞))
  have hgt_pack :
      Metric.packingNumber r₀ (kernelFeatureRange (X := Fin 4) (W := oneW) H) <
        (smokDictSize H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (Fin.last 7) : ℕ∞) := by
    rw [hsize3]; exact hpack.trans_lt (by norm_num : (2 : ℕ∞) < (3 : ℕ∞))
  have hgt_cov_half :
      Metric.coveringNumber (r₀ / 2) (kernelFeatureRange (X := Fin 4) (W := oneW) H) <
        (smokDictSize H L lam (fun _ ↦ η) (fun _ ↦ ε) (smokZeroInit H) S (Fin.last 7) : ℕ∞) := by
    rw [hsize3]; exact hcov_half.trans_lt (by norm_num : (2 : ℕ∞) < (3 : ℕ∞))
  exact ⟨hk, hA1, assumption2_neg_mul hC.le, assumption3_neg_mul C, hlam, by linarith, rfl,
    hcov_half, hext_half, hpack, hcov, hnot_sep, hsize3, hgt_cov, hgt_pack, hgt_cov_half⟩

end Section6Refutation

/-! ### Part 3: Standing-Hypothesis Non-Vacuity Witness for Section 6 -/

section Section6NonVacuity

/-- **Standing-hypothesis non-vacuity for Section 6 (`kernels.tex:438–440`)**:
on the genuine two-stage compact Gaussian RKHS over $[0, 1]$ from
`intended_domain_nonvacuity_unconstrained`, all standing and local hypotheses of Section 6
(`CompactSpace`, `Assumption1 H 1`, `Assumption2 c 3`, `Assumption3 c`, $0 < \lambda$, $0 < \eta$,
$\eta \lambda \le 1$, $0 < P_2$, $0 < C$, $\varepsilon = P_2 \eta^2$) hold jointly, and the
covering number of the kernel feature range at `pruningCoverRadius P₂ η C` is finite and
positive. -/
theorem section6_standing_hypotheses_nonvacuity :
    let X : Type := Set.Icc (0 : ℝ) 1
    let W : Fin 2 → Type := fun _ ↦ X
    let r : Fin 2 → ℕ := fun _ ↦ 1
    let K : (t : Fin 2) → PrefixData X W t → PrefixData X W t → ℝ :=
      fun t p q ↦
        Real.exp (-1 * ‖(p.1 : ℝ) - (q.1 : ℝ)‖ ^ 2) *
          ∏ s : Fin t.1, Real.exp (-1 * ‖(p.2 s : ℝ) - (q.2 s : ℝ)‖ ^ 2)
    let c : DecisionVec 2 r → FullData X W → ℝ :=
      fun v z ↦ √(1 + (v 0 0 - (z.1 : ℝ)) ^ 2) +
        √(1 + (v 0 0 + v 1 0 - (z.1 : ℝ) - (z.2 0 : ℝ)) ^ 2)
    ∃ (hk : ∀ t : Fin 2, Matrix.PosSemidef (K t)),
      let H : Fin 2 → Type := fun t ↦ (hk t).KolmogorovSpace
      let _ : ∀ t : Fin 2, RKHS ℝ (H t) (PrefixData X W t) ℝ := fun t ↦ (hk t).rkhs
      let lam : ℝ := 1 / 2
      let η : ℝ := 1
      let P₂ : ℝ := 1
      let C : ℝ := 3
      let ε : ℝ := P₂ * η ^ 2
      Assumption1 (X := X) (W := W) H 1 ∧
      Assumption2 c C ∧
      Assumption3 c ∧
      0 < lam ∧
      0 < η ∧
      η * lam ≤ 1 ∧
      0 < P₂ ∧
      0 < C ∧
      ε = P₂ * η ^ 2 ∧
      0 < Metric.coveringNumber (pruningCoverRadius P₂ η C)
            (kernelFeatureRange (X := X) (W := W) H) ∧
      Metric.coveringNumber (pruningCoverRadius P₂ η C)
        (kernelFeatureRange (X := X) (W := W) H) ≠ ⊤ := by
  rcases intended_domain_nonvacuity_unconstrained with
    ⟨hk, μ, hprob, uStar, lamSeq, _, hA1, hA2, hA3, _, _, _, _, hcov_ne_top, _, _⟩
  refine ⟨hk, hA1, hA2, hA3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl,
    ?_, hcov_ne_top⟩
  let X : Type := Set.Icc (0 : ℝ) 1
  let W : Fin 2 → Type := fun _ ↦ X
  let H : Fin 2 → Type := fun t ↦ (hk t).KolmogorovSpace
  let _ : ∀ t : Fin 2, RKHS ℝ (H t) (PrefixData X W t) ℝ := fun t ↦ (hk t).rkhs
  have hne : (kernelFeatureRange (X := X) (W := W) H).Nonempty := by
    rw [kernelFeatureRange_def]
    exact ⟨kernelFeatureMap H (⟨0, le_rfl, zero_le_one⟩, fun _ ↦ ⟨0, le_rfl, zero_le_one⟩),
      ⟨_, rfl⟩⟩
  exact Metric.coveringNumber_pos_iff.mpr hne

end Section6NonVacuity

end Papers.arxiv_2303_06515
